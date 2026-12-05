module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_12209.ClassicalGFDM
public import Papers.arxiv_2509_12209.PDE

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FinCases

/-!
# Stencil Scaling, Consistency Bounds, and Second-Derivative Order (`arxiv-2509.12209`)

Formalizes the star-stencil scaling laws, Lagrange Taylor remainder consistency bounds, and
second-derivative truncation order analysis from Section 2.1 (`\label{sec2.1}`, lines 155–161)
of Devank Mishra, Sheerin Kayenat, and Amit K. Verma,
*Generalized Non-Standard Finite Difference Method for Fractional PDEs on Non-Uniform Grids*
(`arXiv:2509.12209`, `Devank_Intern_2025.tex`).

## Main declarations

- `StarStencil.scale`, `StarStencil.isNonDegenerate_scale_iff`, `classicalMatrix_scale`,
  `classicalLambda_scale`, `discreteDeriv1_sub_deriv_eq_sum`,
  `discreteDeriv2_sub_iteratedDeriv_eq_sum`, `abs_discreteDeriv1_sub_deriv_le`,
  `abs_discreteDeriv2_sub_deriv2_le`, `abs_discreteDeriv2_sub_deriv2_le_symmetric`,
  `sum_classicalLambda_one_mul_offset_cube_eq_zero_of_symm`,
  `erratum1_second_deriv_linear_order_witness`, `erratum1_not_quadratic_order`,
  `erratum1_interior_twoSided_linear_order_witness`.

## Source correspondence

- `Devank_Intern_2025.tex`, Section 2.1
  (`\label{eq:discretizationX}`, lines 155–161).

## Formalization notes

In `arXiv:2509.12209`, Section 2.1, Eq. `\eqref{eq:discretizationX}` (line 159) states the
truncation error of the classical GFDM second spatial derivative approximation
$-U_0 \Lambda_{0,2} + \sum_{i=1}^s U_i \Lambda_{i,2}$ as $\mathcal{O}(h_i^2)$ on general
non-uniform stars. On asymmetric stars, $\Lambda_{i,2}$ scales as $h^{-2}$ while the cubic Taylor
remainder scales as $h^3$, yielding an $\mathcal{O}(h)$ error unless the third-moment symmetry
condition $\sum_{i=1}^s \Lambda_{i,2} h_i^3 = 0$ holds (verified by the explicit forward
two-neighbor and interior asymmetric witnesses).
-/

public section

namespace Papers.arxiv_2509_12209

open Filter Set Matrix
open scoped ContDiff Nat Topology

/-! ### Stencil Scaling, Consistency Bounds, and Second-Derivative Order Witness -/

section ScalingAndConsistency

/-- Rescale a star stencil `S` around its center $x_0$ by factor `h`, setting the $i$-th neighbor
to $x_0 + h (x_i - x_0)$ while keeping center and weights unchanged. -/
@[expose] def StarStencil.scale {s : ℕ} (S : StarStencil s) (h : ℝ) : StarStencil s where
  center := S.center
  nbr := fun i ↦ S.center + h * S.offset i
  weight := S.weight

/-- Definitional unfolding of `StarStencil.scale`. -/
lemma StarStencil.scale_def {s : ℕ} (S : StarStencil s) (h : ℝ) :
    S.scale h =
      { center := S.center
        nbr := fun i ↦ S.center + h * S.offset i
        weight := S.weight } :=
  rfl

/-- Center of a scaled star stencil. -/
@[simp]
theorem StarStencil.scale_center {s : ℕ} (S : StarStencil s) (h : ℝ) :
    (S.scale h).center = S.center :=
  rfl

/-- Neighbors of a scaled star stencil. -/
@[simp]
theorem StarStencil.scale_nbr {s : ℕ} (S : StarStencil s) (h : ℝ) (i : Fin s) :
    (S.scale h).nbr i = S.center + h * S.offset i :=
  rfl

/-- Weights of a scaled star stencil. -/
@[simp]
theorem StarStencil.scale_weight {s : ℕ} (S : StarStencil s) (h : ℝ) :
    (S.scale h).weight = S.weight :=
  rfl

/-- Offsets of a scaled star stencil scale linearly by `h`. -/
@[simp]
theorem StarStencil.scale_offset {s : ℕ} (S : StarStencil s) (h : ℝ) (i : Fin s) :
    (S.scale h).offset i = h * S.offset i := by
  rw [StarStencil.offset_def, StarStencil.scale_nbr, StarStencil.scale_center, add_sub_cancel_left]

/-- `S.scale h` is non-degenerate if and only if `h ≠ 0` and `S` is non-degenerate. -/
theorem StarStencil.isNonDegenerate_scale_iff {s : ℕ} (S : StarStencil s) (h : ℝ) :
    (S.scale h).IsNonDegenerate ↔ h ≠ 0 ∧ S.IsNonDegenerate := by
  simp only [StarStencil.isNonDegenerate_iff, StarStencil.scale_weight, StarStencil.scale_nbr,
    StarStencil.scale_center]
  constructor
  · rintro ⟨i, j, hij, hwi, hwj, hni, hnj, hnij⟩
    have hh : h ≠ 0 := by
      intro h0
      apply hni
      simp [h0]
    refine ⟨hh, i, j, hij, hwi, hwj, ?_, ?_, ?_⟩
    · intro heq
      apply hni
      rw [StarStencil.offset_def, heq, sub_self, mul_zero, add_zero]
    · intro heq
      apply hnj
      rw [StarStencil.offset_def, heq, sub_self, mul_zero, add_zero]
    · intro heq
      apply hnij
      rw [StarStencil.offset_def, StarStencil.offset_def, heq]
  · rintro ⟨hh, i, j, hij, hwi, hwj, hni, hnj, hnij⟩
    refine ⟨i, j, hij, hwi, hwj, ?_, ?_, ?_⟩
    · intro heq
      have h0 : h * S.offset i = 0 := by linarith
      exact hni ((StarStencil.offset_eq_zero_iff S i).mp ((mul_eq_zero.mp h0).resolve_left hh))
    · intro heq
      have h0 : h * S.offset j = 0 := by linarith
      exact hnj ((StarStencil.offset_eq_zero_iff S j).mp ((mul_eq_zero.mp h0).resolve_left hh))
    · intro heq
      have h0 : h * S.offset i = h * S.offset j := by linarith
      have hoff := mul_left_cancel₀ hh h0
      rw [StarStencil.offset_def, StarStencil.offset_def] at hoff
      exact hnij (by linarith)

private noncomputable def scaleDiag (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![h, h ^ 2]

private lemma scaleDiag_mulVec_cVec (h t : ℝ) :
    scaleDiag h *ᵥ cVec t = cVec (h * t) := by
  ext k
  fin_cases k
  · simp [scaleDiag, Matrix.mulVec_diagonal]
  · simp [scaleDiag, Matrix.mulVec_diagonal]
    ring

private lemma scaleDiag_mul_inv {h : ℝ} (hh : h ≠ 0) :
    scaleDiag h * scaleDiag h⁻¹ = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [scaleDiag, hh]

private lemma scaleDiag_inv_mul {h : ℝ} (hh : h ≠ 0) :
    scaleDiag h⁻¹ * scaleDiag h = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [scaleDiag, hh]

private lemma scaleDiag_det (h : ℝ) : (scaleDiag h).det = h ^ 3 := by
  simp [scaleDiag]
  ring

/-- Congruence identity for the normal matrix under stencil scaling:
`classicalMatrix (S.scale h) = diagonal ![h, h ^ 2] * classicalMatrix S * diagonal ![h, h ^ 2]`. -/
theorem classicalMatrix_scale {s : ℕ} (S : StarStencil s) (h : ℝ) :
    classicalMatrix (S.scale h) =
      Matrix.diagonal ![h, h ^ 2] * classicalMatrix S * Matrix.diagonal ![h, h ^ 2] := by
  change classicalMatrix (S.scale h) = scaleDiag h * classicalMatrix S * scaleDiag h
  rw [classicalMatrix_def, classicalMatrix_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [StarStencil.scale_weight, StarStencil.scale_offset, Matrix.mul_smul, smul_mul_assoc]
  congr 1
  ext j k
  fin_cases j <;> fin_cases k <;> simp [scaleDiag, Matrix.vecMulVec_apply] <;> ring

/-- Scaling law for the GFDM weights under `S.scale h`:
$\Lambda_{i, 1}(h) = h^{-1} \Lambda_{i, 1}(1)$ and
$\Lambda_{i, 2}(h) = h^{-2} \Lambda_{i, 2}(1)$. -/
theorem classicalLambda_scale {s : ℕ} (S : StarStencil s) (h : ℝ) (i : Fin s) :
    classicalLambda (S.scale h) i 0 = h⁻¹ * classicalLambda S i 0 ∧
      classicalLambda (S.scale h) i 1 = (h ^ 2)⁻¹ * classicalLambda S i 1 := by
  by_cases hh : h = 0
  · subst hh
    simp [classicalLambda_def]
  · have hmat : classicalMatrix (S.scale h) = scaleDiag h * classicalMatrix S * scaleDiag h :=
      classicalMatrix_scale S h
    have hdet_eq : (classicalMatrix (S.scale h)).det = h ^ 6 * (classicalMatrix S).det := by
      rw [hmat, Matrix.det_mul, Matrix.det_mul, scaleDiag_det]
      ring
    by_cases hunit : IsUnit (classicalMatrix S).det
    · have hinv : (classicalMatrix (S.scale h))⁻¹ =
          scaleDiag h⁻¹ * (classicalMatrix S)⁻¹ * scaleDiag h⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hmat]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (scaleDiag h) (scaleDiag h⁻¹), scaleDiag_mul_inv hh, Matrix.one_mul,
          ← Matrix.mul_assoc (classicalMatrix S) (classicalMatrix S)⁻¹,
          Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul, scaleDiag_mul_inv hh]
      have hvec : classicalLambda (S.scale h) i = scaleDiag h⁻¹ *ᵥ classicalLambda S i := by
        rw [classicalLambda_def, classicalLambda_def, StarStencil.scale_weight,
          StarStencil.scale_offset, hinv, ← scaleDiag_mulVec_cVec, Matrix.mulVec_smul]
        congr 1
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, scaleDiag_inv_mul hh, Matrix.mul_one]
      exact ⟨by rw [hvec, scaleDiag, Matrix.mulVec_diagonal]; simp,
        by rw [hvec, scaleDiag, Matrix.mulVec_diagonal]; simp [inv_pow]⟩
    · have hunit_scale : ¬ IsUnit (classicalMatrix (S.scale h)).det := by
        rw [hdet_eq]
        intro hprod
        have hdet0 : (classicalMatrix S).det = 0 := by
          by_contra hne
          exact hunit (IsUnit.mk0 _ hne)
        rw [hdet0, mul_zero] at hprod
        exact hprod.ne_zero rfl
      have hinv1 : (classicalMatrix S)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hunit
      have hinv2 : (classicalMatrix (S.scale h))⁻¹ = 0 :=
        Matrix.nonsing_inv_apply_not_isUnit _ hunit_scale
      simp [classicalLambda_def, hinv1, hinv2]

/-- Componentwise scaling law for the first-derivative GFDM weights. -/
theorem classicalLambda_scale_zero {s : ℕ} (S : StarStencil s) (h : ℝ) (i : Fin s) :
    classicalLambda (S.scale h) i 0 = h⁻¹ * classicalLambda S i 0 :=
  (classicalLambda_scale S h i).1

/-- Componentwise scaling law for the second-derivative GFDM weights. -/
theorem classicalLambda_scale_one {s : ℕ} (S : StarStencil s) (h : ℝ) (i : Fin s) :
    classicalLambda (S.scale h) i 1 = (h ^ 2)⁻¹ * classicalLambda S i 1 :=
  (classicalLambda_scale S h i).2

/-- Quadratic $O(h^2)$ scaling of the first-derivative consistency factor under `S.scale h`. -/
theorem sum_abs_classicalLambda_zero_mul_offset_cube_scale {s : ℕ} (S : StarStencil s)
    {h : ℝ} (hh : h ≠ 0) :
    ∑ i : Fin s, |classicalLambda (S.scale h) i 0| * |(S.scale h).offset i| ^ 3 =
      h ^ 2 * ∑ i : Fin s, |classicalLambda S i 0| * |S.offset i| ^ 3 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [classicalLambda_scale_zero, StarStencil.scale_offset, abs_mul, abs_mul, abs_inv, mul_pow]
  have habs_h : |h| ≠ 0 := abs_ne_zero.mpr hh
  calc
    |h|⁻¹ * |classicalLambda S i 0| * (|h| ^ 3 * |S.offset i| ^ 3)
        = |h| ^ 2 * (|classicalLambda S i 0| * |S.offset i| ^ 3) := by
          field_simp [habs_h]
    _ = h ^ 2 * (|classicalLambda S i 0| * |S.offset i| ^ 3) := by rw [sq_abs]

/-- Linear $O(|h|)$ scaling of the second-derivative cubic remainder factor under `S.scale h`. -/
theorem sum_abs_classicalLambda_one_mul_offset_cube_scale {s : ℕ} (S : StarStencil s)
    {h : ℝ} (hh : h ≠ 0) :
    ∑ i : Fin s, |classicalLambda (S.scale h) i 1| * |(S.scale h).offset i| ^ 3 =
      |h| * ∑ i : Fin s, |classicalLambda S i 1| * |S.offset i| ^ 3 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [classicalLambda_scale_one, StarStencil.scale_offset, abs_mul, abs_mul, abs_inv, abs_pow,
    mul_pow]
  have habs_h : |h| ≠ 0 := abs_ne_zero.mpr hh
  field_simp [habs_h]

/-- Quadratic $O(h^2)$ scaling of the symmetric second-derivative quartic remainder factor under
`S.scale h`. -/
theorem sum_abs_classicalLambda_one_mul_offset_pow_four_scale {s : ℕ} (S : StarStencil s)
    {h : ℝ} (hh : h ≠ 0) :
    ∑ i : Fin s, |classicalLambda (S.scale h) i 1| * |(S.scale h).offset i| ^ 4 =
      h ^ 2 * ∑ i : Fin s, |classicalLambda S i 1| * |S.offset i| ^ 4 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [classicalLambda_scale_one, StarStencil.scale_offset, abs_mul, abs_mul, abs_inv, abs_pow,
    mul_pow, sq_abs]
  have hpow4 : |h| ^ 4 = h ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [hpow4]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp [hh2]

private lemma sum_classicalLambda_mul_taylor2_rem {s : ℕ} (S : StarStencil s) (k : Fin 2)
    (u : ℝ → ℝ) :
    (∑ i : Fin s, classicalLambda S i k *
        (u (S.nbr i) - u S.center - deriv u S.center * S.offset i -
          iteratedDeriv 2 u S.center * S.offset i ^ 2 / 2)) =
      (∑ i : Fin s, classicalLambda S i k * (u (S.nbr i) - u S.center)) -
        deriv u S.center * (∑ i : Fin s, classicalLambda S i k * S.offset i) -
        iteratedDeriv 2 u S.center *
          (∑ i : Fin s, classicalLambda S i k * (S.offset i ^ 2 / 2)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact second-order Taylor remainder representation for `discreteDeriv1`:
`discreteDeriv1 S (u S.center) (fun i ↦ u (S.nbr i)) - deriv u S.center` equals the weighted sum
of second-order Taylor remainders across the star. -/
theorem discreteDeriv1_sub_deriv_eq_sum {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    (u : ℝ → ℝ) :
    discreteDeriv1 S (u S.center) (fun i ↦ u (S.nbr i)) - deriv u S.center =
      ∑ i : Fin s, classicalLambda S i 0 *
        (u (S.nbr i) - u S.center - deriv u S.center * S.offset i -
          iteratedDeriv 2 u S.center * S.offset i ^ 2 / 2) := by
  rw [discreteDeriv1_eq_sum_sub, sum_classicalLambda_mul_taylor2_rem,
    sum_classicalLambda_zero_mul_offset hS]
  have h2 : ∑ i : Fin s, classicalLambda S i 0 * (S.offset i ^ 2 / 2) = 0 := by
    have hsq := sum_classicalLambda_zero_mul_offset_sq hS
    have hfac : ∑ i : Fin s, classicalLambda S i 0 * S.offset i ^ 2 =
        2 * ∑ i : Fin s, classicalLambda S i 0 * (S.offset i ^ 2 / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [h2, mul_one, mul_zero, sub_zero]

/-- Exact second-order Taylor remainder representation for `discreteDeriv2`:
`discreteDeriv2 S (u S.center) (fun i ↦ u (S.nbr i)) - iteratedDeriv 2 u S.center` equals the
weighted sum of second-order Taylor remainders across the star. -/
theorem discreteDeriv2_sub_iteratedDeriv_eq_sum {s : ℕ} {S : StarStencil s}
    (hS : S.IsNonDegenerate) (u : ℝ → ℝ) :
    discreteDeriv2 S (u S.center) (fun i ↦ u (S.nbr i)) - iteratedDeriv 2 u S.center =
      ∑ i : Fin s, classicalLambda S i 1 *
        (u (S.nbr i) - u S.center - deriv u S.center * S.offset i -
          iteratedDeriv 2 u S.center * S.offset i ^ 2 / 2) := by
  rw [discreteDeriv2_eq_sum_sub, sum_classicalLambda_mul_taylor2_rem,
    sum_classicalLambda_one_mul_offset hS, sum_classicalLambda_one_mul_offset_sq_div_two hS,
    mul_zero, sub_zero, mul_one]

private lemma taylorWithinEval_two_eq {u : ℝ → ℝ} {x₀ x : ℝ} (hne : x₀ ≠ x)
    (hu : ContDiffAt ℝ 2 u x₀) :
    taylorWithinEval u 2 (uIcc x₀ x) x₀ x =
      u x₀ + deriv u x₀ * (x - x₀) + iteratedDeriv 2 u x₀ * (x - x₀) ^ 2 / 2 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hu_dom := uniqueDiffOn_uIcc hne
  have h0 : iteratedDerivWithin 0 u (uIcc x₀ x) x₀ = u x₀ := by simp
  have h1 : iteratedDerivWithin 1 u (uIcc x₀ x) x₀ = deriv u x₀ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu_dom (hu.of_le (by norm_num)) left_mem_uIcc,
      iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 u (uIcc x₀ x) x₀ = iteratedDeriv 2 u x₀ :=
    iteratedDerivWithin_eq_iteratedDeriv hu_dom hu left_mem_uIcc
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, one_mul, smul_eq_mul, h0, h1, h2]
  ring

private lemma taylorWithinEval_three_eq {u : ℝ → ℝ} {x₀ x : ℝ} (hne : x₀ ≠ x)
    (hu : ContDiffAt ℝ 3 u x₀) :
    taylorWithinEval u 3 (uIcc x₀ x) x₀ x =
      u x₀ + deriv u x₀ * (x - x₀) + iteratedDeriv 2 u x₀ * (x - x₀) ^ 2 / 2 +
        iteratedDeriv 3 u x₀ * (x - x₀) ^ 3 / 6 := by
  rw [taylorWithinEval_succ, taylorWithinEval_two_eq hne (hu.of_le (by norm_num))]
  have hu_dom := uniqueDiffOn_uIcc hne
  have h3 : iteratedDerivWithin 3 u (uIcc x₀ x) x₀ = iteratedDeriv 3 u x₀ :=
    iteratedDerivWithin_eq_iteratedDeriv hu_dom hu left_mem_uIcc
  rw [h3]
  simp only [Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul]
  ring

private lemma exists_lagrange_taylor3_remainder {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ interior I) (hx : x ∈ I) (hu : ContDiffOn ℝ 3 u I) :
    ∃ ξ ∈ uIcc x₀ x,
      u x - u x₀ - deriv u x₀ * (x - x₀) - iteratedDeriv 2 u x₀ * (x - x₀) ^ 2 / 2 =
        iteratedDeriv 3 u ξ * (x - x₀) ^ 3 / 6 := by
  by_cases hne : x₀ = x
  · subst hne
    refine ⟨x₀, left_mem_uIcc, ?_⟩
    simp
  · have hsub : uIcc x₀ x ⊆ I := hI.ordConnected.uIcc_subset (interior_subset hx₀) hx
    have hu_at : ContDiffAt ℝ 3 u x₀ := hu.contDiffAt (mem_interior_iff_mem_nhds.mp hx₀)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne (hu.mono hsub)
    refine ⟨ξ, uIoo_subset_uIcc_self hξ_mem, ?_⟩
    rw [taylorWithinEval_two_eq hne (hu_at.of_le (by norm_num))] at hξ_eq
    have hfact : ((3 : ℕ)! : ℝ) = 6 := by norm_num
    rw [show 2 + 1 = 3 from rfl, hfact] at hξ_eq
    linarith

private lemma exists_lagrange_taylor4_remainder {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ interior I) (hx : x ∈ I) (hu : ContDiffOn ℝ 4 u I) :
    ∃ ξ ∈ uIcc x₀ x,
      u x - u x₀ - deriv u x₀ * (x - x₀) - iteratedDeriv 2 u x₀ * (x - x₀) ^ 2 / 2 -
          iteratedDeriv 3 u x₀ * (x - x₀) ^ 3 / 6 =
        iteratedDeriv 4 u ξ * (x - x₀) ^ 4 / 24 := by
  by_cases hne : x₀ = x
  · subst hne
    refine ⟨x₀, left_mem_uIcc, ?_⟩
    simp
  · have hsub : uIcc x₀ x ⊆ I := hI.ordConnected.uIcc_subset (interior_subset hx₀) hx
    have hu_at : ContDiffAt ℝ 4 u x₀ := hu.contDiffAt (mem_interior_iff_mem_nhds.mp hx₀)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne (hu.mono hsub)
    refine ⟨ξ, uIoo_subset_uIcc_self hξ_mem, ?_⟩
    rw [taylorWithinEval_three_eq hne (hu_at.of_le (by norm_num))] at hξ_eq
    have hfact : ((4 : ℕ)! : ℝ) = 24 := by norm_num
    rw [show 3 + 1 = 4 from rfl, hfact] at hξ_eq
    linarith

private lemma abs_sum_taylor_remainder_le {s : ℕ} {S : StarStencil s} {I : Set ℝ}
    (hI : Convex ℝ I) (hcenter : S.center ∈ interior I) (hnbr : ∀ i : Fin s, S.nbr i ∈ I)
    (w : Fin s → ℝ) (ξ : Fin s → ℝ) (hξ : ∀ i : Fin s, ξ i ∈ uIcc S.center (S.nbr i))
    (k : ℕ) (f : ℝ → ℝ) {M : ℝ} (hM : ∀ x ∈ I, |f x| ≤ M) {d : ℝ} (hd : 0 < d) :
    |∑ i : Fin s, w i * (f (ξ i) * S.offset i ^ k / d)| ≤
      (M / d) * ∑ i : Fin s, |w i| * |S.offset i| ^ k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hξ_I : ξ i ∈ I :=
    hI.ordConnected.uIcc_subset (interior_subset hcenter) (hnbr i) (hξ i)
  have hbd : |f (ξ i)| ≤ M := hM (ξ i) hξ_I
  have hterm :
      |w i * (f (ξ i) * S.offset i ^ k / d)| =
        |w i| * (|f (ξ i)| / d * |S.offset i| ^ k) := by
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hd]
    ring
  rw [hterm]
  calc
    |w i| * (|f (ξ i)| / d * |S.offset i| ^ k)
        ≤ |w i| * (M / d * |S.offset i| ^ k) := by gcongr
    _ = M / d * (|w i| * |S.offset i| ^ k) := by ring

private lemma exists_star_lagrange_taylor3 {s : ℕ} (S : StarStencil s) {u : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hcenter : S.center ∈ interior I) (hnbr : ∀ i : Fin s, S.nbr i ∈ I)
    (hu : ContDiffOn ℝ 3 u I) :
    ∃ ξ : Fin s → ℝ, (∀ i : Fin s, ξ i ∈ uIcc S.center (S.nbr i)) ∧
      ∀ i : Fin s, u (S.nbr i) - u S.center - deriv u S.center * S.offset i -
        iteratedDeriv 2 u S.center * S.offset i ^ 2 / 2 =
          iteratedDeriv 3 u (ξ i) * S.offset i ^ 3 / 6 := by
  have hrem : ∀ i : Fin s, ∃ ξ ∈ uIcc S.center (S.nbr i),
      u (S.nbr i) - u S.center - deriv u S.center * S.offset i -
          iteratedDeriv 2 u S.center * S.offset i ^ 2 / 2 =
        iteratedDeriv 3 u ξ * S.offset i ^ 3 / 6 := fun i ↦ by
    simpa only [StarStencil.offset_def] using
      exists_lagrange_taylor3_remainder hI hcenter (hnbr i) hu
  choose ξ hξ_mem hξ_eq using hrem
  exact ⟨ξ, hξ_mem, hξ_eq⟩

/-- Lagrange third-order Taylor remainder representation for `discreteDeriv1` on a $C^3$
function `u`. -/
theorem exists_discreteDeriv1_sub_deriv_eq_sum_lagrange {s : ℕ} {S : StarStencil s}
    (hS : S.IsNonDegenerate) {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hcenter : S.center ∈ interior I) (hnbr : ∀ i : Fin s, S.nbr i ∈ I)
    (hu : ContDiffOn ℝ 3 u I) :
    ∃ ξ : Fin s → ℝ, (∀ i : Fin s, ξ i ∈ uIcc S.center (S.nbr i)) ∧
      discreteDeriv1 S (u S.center) (fun i ↦ u (S.nbr i)) - deriv u S.center =
        ∑ i : Fin s, classicalLambda S i 0 * (iteratedDeriv 3 u (ξ i) * S.offset i ^ 3 / 6) := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_star_lagrange_taylor3 S hI hcenter hnbr hu
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [discreteDeriv1_sub_deriv_eq_sum hS u]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hξ_eq i]

/-- Lagrange third-order Taylor remainder representation for `discreteDeriv2` on a $C^3$
function `u`. -/
theorem exists_discreteDeriv2_sub_iteratedDeriv_eq_sum_lagrange {s : ℕ} {S : StarStencil s}
    (hS : S.IsNonDegenerate) {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hcenter : S.center ∈ interior I) (hnbr : ∀ i : Fin s, S.nbr i ∈ I)
    (hu : ContDiffOn ℝ 3 u I) :
    ∃ ξ : Fin s → ℝ, (∀ i : Fin s, ξ i ∈ uIcc S.center (S.nbr i)) ∧
      discreteDeriv2 S (u S.center) (fun i ↦ u (S.nbr i)) - iteratedDeriv 2 u S.center =
        ∑ i : Fin s, classicalLambda S i 1 * (iteratedDeriv 3 u (ξ i) * S.offset i ^ 3 / 6) := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_star_lagrange_taylor3 S hI hcenter hnbr hu
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [discreteDeriv2_sub_iteratedDeriv_eq_sum hS u]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hξ_eq i]

/-- Consistency bound for the classical GFDM first spatial derivative on $C^3$ functions:
$|\widehat{\partial_x u}(x_0) - u'(x_0)| \le \frac{M_3}{6}\sum_i |\Lambda_{i,1}| |h_i|^3$, which
scales as $O(h^2)$ under uniform star scaling. -/
theorem abs_discreteDeriv1_sub_deriv_le {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (hcenter : S.center ∈ interior I)
    (hnbr : ∀ i : Fin s, S.nbr i ∈ I) (hu : ContDiffOn ℝ 3 u I) {M₃ : ℝ}
    (hM₃ : ∀ x ∈ I, |iteratedDeriv 3 u x| ≤ M₃) :
    |discreteDeriv1 S (u S.center) (fun i ↦ u (S.nbr i)) - deriv u S.center| ≤
      (M₃ / 6) * ∑ i : Fin s, |classicalLambda S i 0| * |S.offset i| ^ 3 := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_discreteDeriv1_sub_deriv_eq_sum_lagrange hS hI hcenter hnbr hu
  rw [hξ_eq]
  exact abs_sum_taylor_remainder_le hI hcenter hnbr (fun i ↦ classicalLambda S i 0) ξ hξ_mem 3
    (iteratedDeriv 3 u) hM₃ (by norm_num)

/-- General consistency bound for the classical GFDM second spatial derivative on $C^3$ functions:
$|\widehat{\partial_{xx} u}(x_0) - u''(x_0)| \le \frac{M_3}{6}\sum_i |\Lambda_{i,2}| |h_i|^3$,
which scales as $O(h)$ on general non-uniform stars. -/
theorem abs_discreteDeriv2_sub_deriv2_le {s : ℕ} {S : StarStencil s} (hS : S.IsNonDegenerate)
    {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (hcenter : S.center ∈ interior I)
    (hnbr : ∀ i : Fin s, S.nbr i ∈ I) (hu : ContDiffOn ℝ 3 u I) {M₃ : ℝ}
    (hM₃ : ∀ x ∈ I, |iteratedDeriv 3 u x| ≤ M₃) :
    |discreteDeriv2 S (u S.center) (fun i ↦ u (S.nbr i)) - iteratedDeriv 2 u S.center| ≤
      (M₃ / 6) * ∑ i : Fin s, |classicalLambda S i 1| * |S.offset i| ^ 3 := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_discreteDeriv2_sub_iteratedDeriv_eq_sum_lagrange hS hI hcenter hnbr hu
  rw [hξ_eq]
  exact abs_sum_taylor_remainder_le hI hcenter hnbr (fun i ↦ classicalLambda S i 1) ξ hξ_mem 3
    (iteratedDeriv 3 u) hM₃ (by norm_num)

/-- Quadratic $O(h^2)$ consistency bound for the classical GFDM second spatial derivative on $C^4$
functions when the third-moment symmetry condition $\sum_{i=1}^s \Lambda_{i,2} h_i^3 = 0$
holds. -/
theorem abs_discreteDeriv2_sub_deriv2_le_symmetric {s : ℕ} {S : StarStencil s}
    (hS : S.IsNonDegenerate) (hsym : ∑ i : Fin s, classicalLambda S i 1 * S.offset i ^ 3 = 0)
    {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (hcenter : S.center ∈ interior I)
    (hnbr : ∀ i : Fin s, S.nbr i ∈ I) (hu : ContDiffOn ℝ 4 u I) {M₄ : ℝ}
    (hM₄ : ∀ x ∈ I, |iteratedDeriv 4 u x| ≤ M₄) :
    |discreteDeriv2 S (u S.center) (fun i ↦ u (S.nbr i)) - iteratedDeriv 2 u S.center| ≤
      (M₄ / 24) * ∑ i : Fin s, |classicalLambda S i 1| * |S.offset i| ^ 4 := by
  have hrem : ∀ i : Fin s, ∃ ξ ∈ uIcc S.center (S.nbr i),
      u (S.nbr i) - u S.center - deriv u S.center * S.offset i -
          iteratedDeriv 2 u S.center * S.offset i ^ 2 / 2 -
          iteratedDeriv 3 u S.center * S.offset i ^ 3 / 6 =
        iteratedDeriv 4 u ξ * S.offset i ^ 4 / 24 := fun i ↦ by
    simpa only [StarStencil.offset_def] using
      exists_lagrange_taylor4_remainder hI hcenter (hnbr i) hu
  choose ξ hξ_mem hξ_eq using hrem
  have hdiff :
      discreteDeriv2 S (u S.center) (fun i ↦ u (S.nbr i)) - iteratedDeriv 2 u S.center =
        ∑ i : Fin s, classicalLambda S i 1 * (iteratedDeriv 4 u (ξ i) * S.offset i ^ 4 / 24) := by
    rw [discreteDeriv2_sub_iteratedDeriv_eq_sum hS u]
    have hcube :
        ∑ i : Fin s, classicalLambda S i 1 * (iteratedDeriv 3 u S.center * S.offset i ^ 3 / 6) =
          0 := by
      have hfac :
          ∑ i : Fin s, classicalLambda S i 1 * (iteratedDeriv 3 u S.center * S.offset i ^ 3 / 6) =
            (iteratedDeriv 3 u S.center / 6) *
              ∑ i : Fin s, classicalLambda S i 1 * S.offset i ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac, hsym, mul_zero]
    rw [← sub_zero (∑ i : Fin s, classicalLambda S i 1 * _), ← hcube, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hξ_eq i]
    ring
  rw [hdiff]
  exact abs_sum_taylor_remainder_le hI hcenter hnbr (fun i ↦ classicalLambda S i 1) ξ hξ_mem 4
    (iteratedDeriv 4 u) hM₄ (by norm_num)

private lemma sum_eq_zero_of_perm_neg {s : ℕ} (σ : Equiv.Perm (Fin s)) (f : Fin s → ℝ)
    (hneg : ∀ i : Fin s, f (σ i) = -f i) : ∑ i : Fin s, f i = 0 := by
  have h1 : ∑ i : Fin s, f (σ i) = -(∑ i : Fin s, f i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hneg i
  have h2 : ∑ i : Fin s, f (σ i) = ∑ i : Fin s, f i := Equiv.sum_comp σ f
  linarith

/-- Any star stencil admitting a reflection symmetry `σ : Equiv.Perm (Fin s)` with
`S.offset (σ i) = -S.offset i` and `|S.weight (σ i)| = |S.weight i|` satisfies the third-moment
symmetry condition $\sum_{i=1}^s \Lambda_{i, 2} h_i^3 = 0$. -/
theorem sum_classicalLambda_one_mul_offset_cube_eq_zero_of_symm {s : ℕ} (S : StarStencil s)
    (σ : Equiv.Perm (Fin s)) (hoff : ∀ i : Fin s, S.offset (σ i) = -S.offset i)
    (hw : ∀ i : Fin s, (S.weight (σ i)) ^ 2 = (S.weight i) ^ 2) :
    ∑ i : Fin s, classicalLambda S i 1 * S.offset i ^ 3 = 0 := by
  have hA01 : classicalMatrix S 0 1 = 0 := by
    have hsum := sum_eq_zero_of_perm_neg σ
      (fun i ↦ (S.weight i) ^ 2 * (S.offset i * ((S.offset i) ^ 2 / 2))) fun i ↦ by
        rw [hw i, hoff i]; ring
    simpa [classicalMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply] using hsum
  have hA10 : classicalMatrix S 1 0 = 0 := by
    rw [← (classicalMatrix_isSymm S).apply 1 0]
    exact hA01
  have hinv10 : (classicalMatrix S)⁻¹ 1 0 = 0 := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    have hadj : (classicalMatrix S).adjugate 1 0 = 0 := by
      rw [Matrix.adjugate_fin_two]; simp [hA10]
    rw [hadj, mul_zero]
  have hlam : ∀ i : Fin s,
      classicalLambda S i 1 =
        (S.weight i) ^ 2 * ((classicalMatrix S)⁻¹ 1 1 * (S.offset i ^ 2 / 2)) := fun i ↦ by
    rw [classicalLambda_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_two, cVec_zero, cVec_one, hinv10, zero_mul, zero_add]
  exact sum_eq_zero_of_perm_neg σ _ fun i ↦ by rw [hlam (σ i), hlam i, hw i, hoff i]; ring

/-- Symmetric two-neighbor star stencil $\{x_0 - h, x_0 + h\}$ around $x_0$ with equal weights
`w`. -/
@[expose] def symmetricTwoStar (x₀ h w : ℝ) : StarStencil 2 where
  center := x₀
  nbr := ![x₀ - h, x₀ + h]
  weight := ![w, w]

/-- Definitional unfolding of `symmetricTwoStar`. -/
lemma symmetricTwoStar_def (x₀ h w : ℝ) :
    symmetricTwoStar x₀ h w = { center := x₀, nbr := ![x₀ - h, x₀ + h], weight := ![w, w] } :=
  rfl

@[simp]
theorem symmetricTwoStar_center (x₀ h w : ℝ) : (symmetricTwoStar x₀ h w).center = x₀ :=
  rfl

@[simp]
theorem symmetricTwoStar_nbr (x₀ h w : ℝ) : (symmetricTwoStar x₀ h w).nbr = ![x₀ - h, x₀ + h] :=
  rfl

@[simp]
theorem symmetricTwoStar_weight (x₀ h w : ℝ) : (symmetricTwoStar x₀ h w).weight = ![w, w] :=
  rfl

/-- Every `symmetricTwoStar x₀ h w` with `h ≠ 0` and `w ≠ 0` is non-degenerate. -/
theorem symmetricTwoStar_isNonDegenerate {x₀ h w : ℝ} (hh : h ≠ 0) (hw : w ≠ 0) :
    (symmetricTwoStar x₀ h w).IsNonDegenerate := by
  rw [StarStencil.isNonDegenerate_iff]
  refine ⟨0, 1, by decide, hw, hw, ?_, ?_, ?_⟩
  · simp [symmetricTwoStar_nbr, symmetricTwoStar_center, hh]
  · simp [symmetricTwoStar_nbr, symmetricTwoStar_center, hh]
  · simp only [symmetricTwoStar_nbr, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro heq
    exact hh (by linarith)

/-- Every `symmetricTwoStar x₀ h w` satisfies the third-moment symmetry condition
$\sum_{i=1}^2 \Lambda_{i, 2} h_i^3 = 0$. -/
theorem symmetricTwoStar_third_moment_zero (x₀ h w : ℝ) :
    ∑ i : Fin 2, classicalLambda (symmetricTwoStar x₀ h w) i 1 *
      (symmetricTwoStar x₀ h w).offset i ^ 3 = 0 := by
  refine sum_classicalLambda_one_mul_offset_cube_eq_zero_of_symm _ (Equiv.swap 0 1) ?_ ?_
  · intro i
    fin_cases i <;> simp [symmetricTwoStar_nbr, symmetricTwoStar_center, StarStencil.offset_def]
  · intro i
    fin_cases i <;> simp [symmetricTwoStar_weight]

/-- Forward asymmetric two-neighbor star stencil centered at $0$ with neighbors $\{h, 2h\}$ and
unit weights. -/
@[expose] def forwardTwoStar (h : ℝ) : StarStencil 2 where
  center := 0
  nbr := ![h, 2 * h]
  weight := ![1, 1]

/-- Definitional unfolding of `forwardTwoStar`. -/
lemma forwardTwoStar_def (h : ℝ) :
    forwardTwoStar h = { center := 0, nbr := ![h, 2 * h], weight := ![1, 1] } :=
  rfl

@[simp]
theorem forwardTwoStar_center (h : ℝ) : (forwardTwoStar h).center = 0 :=
  rfl

@[simp]
theorem forwardTwoStar_nbr (h : ℝ) : (forwardTwoStar h).nbr = ![h, 2 * h] :=
  rfl

@[simp]
theorem forwardTwoStar_weight (h : ℝ) : (forwardTwoStar h).weight = ![1, 1] :=
  rfl

/-- For every `h ≠ 0`, `forwardTwoStar h` is non-degenerate. -/
theorem forwardTwoStar_isNonDegenerate {h : ℝ} (hh : h ≠ 0) :
    (forwardTwoStar h).IsNonDegenerate := by
  rw [StarStencil.isNonDegenerate_iff]
  refine ⟨0, 1, by decide, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
  · simp [forwardTwoStar_nbr, forwardTwoStar_center, hh]
  · simp [forwardTwoStar_nbr, forwardTwoStar_center, hh]
  · simp only [forwardTwoStar_nbr, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro heq
    exact hh (by linarith)

/-- For `0 ≤ h` and `2 * h ≤ 1`, `forwardTwoStar h` lies in $[0, 1]$. -/
theorem forwardTwoStar_inUnitInterval {h : ℝ} (hh0 : 0 ≤ h) (hh1 : 2 * h ≤ 1) :
    (forwardTwoStar h).InUnitInterval := by
  rw [StarStencil.inUnitInterval_iff]
  refine ⟨⟨le_rfl, zero_le_one⟩, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨by simpa [forwardTwoStar] using hh0,
      by simpa [forwardTwoStar] using (by linarith : h ≤ 1)⟩
  · exact ⟨by simpa [forwardTwoStar] using (by linarith : 0 ≤ 2 * h),
      by simpa [forwardTwoStar] using hh1⟩

/-- Explicit linear-order truncation-error witness for the classical GFDM second spatial
derivative: on `forwardTwoStar h` ($h > 0$) and $u(x) = x^3$, $u''(0) = 0$ while
`discreteDeriv2` evaluates to `6 * h`. -/
theorem erratum1_second_deriv_linear_order_witness {h : ℝ} (hh : 0 < h) :
    (forwardTwoStar h).IsNonDegenerate ∧
      iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3) 0 = 0 ∧
      discreteDeriv2 (forwardTwoStar h) ((fun x : ℝ ↦ x ^ 3) 0)
        (fun i ↦ (fun x : ℝ ↦ x ^ 3) ((forwardTwoStar h).nbr i)) = 6 * h := by
  have hnd := forwardTwoStar_isNonDegenerate hh.ne'
  refine ⟨hnd, ?_, ?_⟩
  · simp [iteratedDeriv_pow]
  · have hmin :
        discreteDerivVec (forwardTwoStar h) ((fun x : ℝ ↦ x ^ 3) 0)
            (fun i ↦ (fun x : ℝ ↦ x ^ 3) ((forwardTwoStar h).nbr i)) =
          ![-2 * h ^ 2, 6 * h] := by
      symm
      rw [← classicalResidual_min_unique hnd]
      intro d'
      have hres0 :
          classicalResidual (forwardTwoStar h) ((fun x : ℝ ↦ x ^ 3) 0)
              (fun i ↦ (fun x : ℝ ↦ x ^ 3) ((forwardTwoStar h).nbr i))
              ![-2 * h ^ 2, 6 * h] = 0 := by
        rw [classicalResidual_def, Fin.sum_univ_two]
        simp only [forwardTwoStar, StarStencil.offset_def, dotProduct_cVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        ring
      rw [hres0]
      exact classicalResidual_nonneg _ _ _ _
    rw [discreteDeriv2_def, hmin]
    rfl

/-- Negation of the $O(h^2)$ second-derivative truncation claim: no constant $C$ bounds the
second-derivative error on `forwardTwoStar h` by $C h^2$ for all $h \in (0, 1/2]$ (even within
$[0, 1]$). -/
theorem erratum1_not_quadratic_order :
    ¬ ∃ C : ℝ, ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 2),
      (forwardTwoStar h).IsNonDegenerate ∧
        (forwardTwoStar h).InUnitInterval ∧
        |discreteDeriv2 (forwardTwoStar h) ((fun x : ℝ ↦ x ^ 3) 0)
          (fun i ↦ (fun x : ℝ ↦ x ^ 3) ((forwardTwoStar h).nbr i)) -
          iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3) 0| ≤ C * h ^ 2 := by
  rintro ⟨C, hC⟩
  let h : ℝ := 1 / (max C 0 + 2)
  have hden_pos : 0 < max C 0 + 2 := by linarith [le_max_right C 0]
  have hden_ge : (2 : ℝ) ≤ max C 0 + 2 := by linarith [le_max_right C 0]
  have hh_pos : 0 < h := one_div_pos.mpr hden_pos
  have hh_le : h ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden_ge
  have hmem : h ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hh_pos, hh_le⟩
  obtain ⟨_, _, hbound⟩ := hC h hmem
  obtain ⟨_, hderiv2, hdisc2⟩ := erratum1_second_deriv_linear_order_witness hh_pos
  rw [hdisc2, hderiv2, sub_zero, abs_of_pos (mul_pos (by norm_num) hh_pos)] at hbound
  have hCh : C * h ≤ 1 := by
    have hle : C ≤ max C 0 + 2 := by linarith [le_max_left C 0]
    calc
      C * h ≤ (max C 0 + 2) * h := mul_le_mul_of_nonneg_right hle hh_pos.le
      _ = 1 := by
        dsimp [h]
        field_simp [hden_pos.ne']
  have hCh2 : C * h ^ 2 ≤ h := by
    calc
      C * h ^ 2 = (C * h) * h := by ring
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right hCh hh_pos.le
      _ = h := one_mul h
  linarith

/-- Interior two-sided witness on a genuine 5-node `NonUniformGrid 3` over $[0, 1]$: for
$0 < h < 1 / 4$, the asymmetric interior stencil $\{1/2 - h, 1/2, 1/2 + 2h\}$ with unit weights
is non-degenerate and contained in $[0, 1]$, and on $u(x) = (x - 1/2)^3$ has $u''(1/2) = 0$
while `discreteDeriv2` equals $2 h$. -/
theorem erratum1_interior_twoSided_linear_order_witness {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 4) :
    ∃ (G : NonUniformGrid 3) (S : StarStencil 2),
      S = StarStencil.twoSided G ⟨2, by omega⟩ (by decide) (by decide) (fun _ ↦ 1) ∧
      S.IsNonDegenerate ∧
      S.InUnitInterval ∧
      iteratedDeriv 2 (fun x : ℝ ↦ (x - 1 / 2) ^ 3) S.center = 0 ∧
      discreteDeriv2 S ((fun x : ℝ ↦ (x - 1 / 2) ^ 3) S.center)
        (fun i ↦ (fun x : ℝ ↦ (x - 1 / 2) ^ 3) (S.nbr i)) = 2 * h := by
  let G : NonUniformGrid 3 :=
    { node := ![0, 1 / 2 - h, 1 / 2, 1 / 2 + 2 * h, 1]
      strictMono := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i
        · simpa using (by linarith : (0 : ℝ) < 1 / 2 - h)
        · simpa using (by linarith : 1 / 2 - h < 1 / 2)
        · simpa using (by linarith : (1 / 2 : ℝ) < 1 / 2 + 2 * h)
        · simpa using (by linarith : 1 / 2 + 2 * h < 1)
      node_zero := by norm_num
      node_last := by simp [Fin.last] }
  let S := StarStencil.twoSided G ⟨2, by omega⟩ (by decide) (by decide) (fun _ ↦ 1)
  have hc : S.center = 1 / 2 := by simp [S, G]
  have hn0 : S.nbr 0 = 1 / 2 - h := by simp [S, G]
  have hn1 : S.nbr 1 = 1 / 2 + 2 * h := by simp [S, G]
  have hw0 : S.weight 0 = 1 := by simp [S]
  have hw1 : S.weight 1 = 1 := by simp [S]
  have hnd : S.IsNonDegenerate := (StarStencil.isNonDegenerate_iff S).mpr
    ⟨0, 1, by decide, by simp [hw0], by simp [hw1], by linarith, by linarith, by linarith⟩
  have hin : S.InUnitInterval := (StarStencil.inUnitInterval_iff S).mpr ⟨⟨by linarith, by linarith⟩,
    fun k ↦ by fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, hn0,
      hn1] <;> constructor <;> linarith⟩
  refine ⟨G, S, rfl, hnd, hin, ?_, ?_⟩
  · rw [hc]
    have hshift :
        iteratedDeriv 2 (fun x : ℝ ↦ (x - 1 / 2) ^ 3) (1 / 2) =
          iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3) (1 / 2 - 1 / 2) :=
      congr_fun (iteratedDeriv_comp_sub_const 2 (fun x : ℝ ↦ x ^ 3) (1 / 2)) (1 / 2)
    rw [hshift, sub_self]
    simp [iteratedDeriv_pow]
  · have hmin :
        discreteDerivVec S ((fun x : ℝ ↦ (x - 1 / 2) ^ 3) S.center)
            (fun i ↦ (fun x : ℝ ↦ (x - 1 / 2) ^ 3) (S.nbr i)) =
          ![2 * h ^ 2, 2 * h] := by
      symm
      rw [← classicalResidual_min_unique hnd]
      intro d'
      have hres0 :
          classicalResidual S ((fun x : ℝ ↦ (x - 1 / 2) ^ 3) S.center)
              (fun i ↦ (fun x : ℝ ↦ (x - 1 / 2) ^ 3) (S.nbr i))
              ![2 * h ^ 2, 2 * h] = 0 := by
        rw [classicalResidual_def, Fin.sum_univ_two, StarStencil.offset_def,
          StarStencil.offset_def, dotProduct_cVec, dotProduct_cVec, hc, hn0, hn1, hw0, hw1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        ring
      rw [hres0]
      exact classicalResidual_nonneg _ _ _ _
    rw [discreteDeriv2_def, hmin]
    rfl

end ScalingAndConsistency

end Papers.arxiv_2509_12209
