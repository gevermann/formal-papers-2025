module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Buchała, "Every expansive $ m
   $-concave operator has $ m $-isometric dilation", arXiv:2507.07252,
   https://arxiv.org/abs/2507.07252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07252.DilationMatrix
public import Papers.arxiv_2507_07252.RieszSesquilinear
public import PaperLib.Analysis.OperatorDilation.ConcaveOperator
public import PaperLib.Analysis.OperatorDilation.QIsometry
public import PaperLib.Analysis.OperatorDilation.WeightedShift
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# $m$-Isometric Dilations of Expansive $m$-Concave and $3$-Concave Operators

This module completes the formalization of Section 3 of Michał Buchała's paper *"Every expansive
$m$-concave operator has $m$-isometric dilation"* (`arXiv:2507.07252`) by defining the canonical
operator-valued polynomial `buchalaWeightPoly`, constructing $m$-isometric block-matrix dilations
for expansive $m$-concave operators (`m ≥ 2`), proving the remark characterizing strict
$m$-isometricity of the associated unilateral weighted shift and exact degree `m - 1` of the
realizing polynomial, and constructing $3$-isometric dilations for arbitrary $3$-concave operators
without expansivity.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_07252.buchalaWeightPoly`: the operator-valued polynomial
  `p(z) = ((m - 1)!)⁻¹ • (z (z - 1) ⋯ (z - m + 2) (-A)) + 1` in `Polynomial (H' →L[ℂ] H')`, with
  `buchalaWeightPoly_def`, `eval_buchalaWeightPoly_algebraMap`, `eval_buchalaWeightPoly_natCast`,
  `natDegree_buchalaWeightPoly_le`, `degree_buchalaWeightPoly_of_ne_zero`, and
  `natDegree_buchalaWeightPoly_of_ne_zero`.
* `Papers.arxiv_2507_07252.exists_polynomial_shift_of_nonpos`: constructs the $m$-isometric
  operator-weighted shift with strictly positive weights realizing `buchalaWeightPoly m A` for
  `A ≤ 0` and `2 ≤ m`, with `w j = 1` for `j < m - 2`, `w (m - 2) = (1 - A).posSqrt`,
  `w (m - 2) = 1 ↔ A = 0`, strict $m$-isometricity for `A ≠ 0`, and exact polynomial degree `m - 1`
  when `w (m - 2) ≠ 1`.
* `Papers.arxiv_2507_07252.exists_mConcave_dilation_of_qIsometry`: builds the $m$-isometric
  dilation of an $m$-concave operator `T` from any $Q$-isometry `Q ≥ T.betaOp (m - 1)`, together
  with the full Remark (`w (m - 2) = 1 ↔ T.IsMIsometric m`, strict $m$-isometricity of the shift
  when `¬ T.IsMIsometric m`, and the Riesz operator `A` with polynomial degree `m - 1` when
  `w (m - 2) ≠ 1`).
* `Papers.arxiv_2507_07252.ThmDilationOfMConcave`: existence of an $m$-isometric block-matrix
  dilation (`m ≥ 2`) for every expansive $m$-concave operator on a complex Hilbert space.
* `Papers.arxiv_2507_07252.threeConcaveDilation_spec` and
  `Papers.arxiv_2507_07252.ThmDilationOf3ConcaveWithoutExpansivity`: existence of a $3$-isometric
  block-matrix dilation for every $3$-concave operator without assuming expansivity.

## Source correspondence

Corresponds to `dilations.tex` (`arXiv:2507.07252`):
* `ThmDilationOfMConcave` (`dilations.tex:4-19`, proof `dilations.tex:92-165`, polynomial `p(z)`
  at `dilations.tex:115-119`, harmless missing second-slot `h` at `dilations.tex:151`):
  `buchalaWeightPoly`, `exists_polynomial_shift_of_nonpos`,
  `exists_mConcave_dilation_of_qIsometry`, and `ThmDilationOfMConcave`.
* Remark (`dilations.tex:166-172`): `degree_buchalaWeightPoly_of_ne_zero`,
  `natDegree_buchalaWeightPoly_of_ne_zero`, and the equivalence `w (m - 2) = 1 ↔ T.IsMIsometric m`,
  strict $m$-isometricity, and exact degree `m - 1` conclusions in
  `exists_mConcave_dilation_of_qIsometry`.
* `ThmDilationOf3ConcaveWithoutExpansivity` (`dilations.tex:174-203`, with `\ell^2(H')` shorthand
  for `\ell^2(\mathbb{N}, H')` at `dilations.tex:176` and harmless missing `g` in
  `\psi(\Delta^{1/2} f, \Delta^{1/2} g)` at `dilations.tex:181`): `threeConcaveDilation_spec` and
  `ThmDilationOf3ConcaveWithoutExpansivity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_07252

open ContinuousLinearMap Finset
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace fwdDiff

section Helpers

private lemma fwdDiff_iter_addMonoidHom {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) (f : ℕ → G₁) (k n : ℕ) :
    Δ_[1]^[k] (fun i ↦ φ (f i)) n = φ (Δ_[1]^[k] f n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (n + 1), ih n, ← map_sub,
      Function.iterate_succ_apply', fwdDiff]

private lemma fwdDiff_iter_const_eq_zero {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (c : G) : Δ_[1]^[m] (fun _ : ℕ ↦ c) = 0 := by
  rcases m with _ | m
  · omega
  · rw [Function.iterate_succ_apply, fwdDiff_const]
    clear hm
    induction m with
    | zero => rfl
    | succ k ih => ext n; simp [Function.iterate_succ_apply', fwdDiff, ih]

private lemma choose_succ_le_mul {m n : ℕ} (hm : 1 ≤ m) (hn : m - 1 ≤ n) :
    (n + 1).choose (m - 1) ≤ m * n.choose (m - 1) := by
  set k := m - 1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  have hm_eq : m = k + 1 := (Nat.sub_add_cancel hm).symm
  have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + d)
  have hfac' := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + d + 1)
  rw [show k + d - k = d by omega] at hfac
  rw [show k + d + 1 - k = d + 1 by omega, Nat.factorial_succ] at hfac'
  have hident : (d + 1) * (k + d + 1).choose k = (k + d + 1) * (k + d).choose k := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos d)) ?_
    calc (d + 1) * (k + d + 1).choose k * (Nat.factorial k * Nat.factorial d)
        = (k + d + 1).choose k * Nat.factorial k * ((d + 1) * Nat.factorial d) := by ring
      _ = Nat.factorial (k + d + 1) := hfac'
      _ = (k + d + 1) * Nat.factorial (k + d) := Nat.factorial_succ (k + d)
      _ = (k + d + 1) * ((k + d).choose k * Nat.factorial k * Nat.factorial d) := by rw [hfac]
      _ = (k + d + 1) * (k + d).choose k * (Nat.factorial k * Nat.factorial d) := by ring
  have hle : (d + 1) * (k + d + 1).choose k ≤ (d + 1) * ((k + 1) * (k + d).choose k) := by
    calc (d + 1) * (k + d + 1).choose k = (k + d + 1) * (k + d).choose k := hident
      _ ≤ (k + 1) * (d + 1) * (k + d).choose k := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (d + 1) * ((k + 1) * (k + d).choose k) := by ring
  simpa [hd, hm_eq] using Nat.le_of_mul_le_mul_left hle (Nat.succ_pos d)

private lemma sum_Icc_neg_one_pow_choose_mul {m : ℕ} (hm : 2 ≤ m) :
    ∑ l ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * (l : ℝ) = 0 := by
  have hbij : ∑ l ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * (l : ℝ) =
      ∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) :=
    Finset.sum_bij (fun l _ ↦ l - 1)
      (fun l hl ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega))
      (fun a₁ ha₁ a₂ ha₂ h ↦ by rw [Finset.mem_Icc] at ha₁ ha₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Nat.sub_add_cancel hl.1])
  rw [hbij]
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
  have hterm : ∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (m : ℝ) * ∑ j ∈ Finset.range ((m - 1) + 1),
        (1 : ℝ) ^ j * (-1 : ℝ) ^ ((m - 1) - j) * ((m - 1).choose j : ℝ) := by
    rw [hm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnat : m.choose (j + 1) * (j + 1) = m * (m - 1).choose j := by
      have h := (Nat.add_one_mul_choose_eq (m - 1) j).symm
      rwa [hm_eq] at h
    have hreal : (m.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (m : ℝ) * ((m - 1).choose j : ℝ) := by exact_mod_cast hnat
    rw [show m - (j + 1) = (m - 1) - j by omega, mul_assoc, hreal, one_pow, one_mul]
    ring
  rw [hterm, ← add_pow (1 : ℝ) (-1 : ℝ) (m - 1), add_neg_cancel,
    zero_pow (by omega : m - 1 ≠ 0), mul_zero]

private lemma norm_inner_le_posSqrt_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Δ : H →L[ℂ] H} (hP0 : 0 ≤ P) (hΔ0 : 0 ≤ Δ) (hPΔ : P ≤ Δ) (f g : H) :
    ‖⟪P f, g⟫_ℂ‖ ≤ ‖Δ.posSqrt f‖ * ‖Δ.posSqrt g‖ := by
  set z : ℂ := ⟪P f, g⟫_ℂ
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    positivity
  · set u : ℂ := z / (‖z‖ : ℂ)
    have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hu_norm : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, div_self hnz]
    have hre_rot : RCLike.re ⟪P (u • f), g⟫_ℂ = ‖z‖ := by
      have hstar : starRingEnd ℂ u * z = (‖z‖ : ℂ) := by
        have hof : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
        calc starRingEnd ℂ u * z = (starRingEnd ℂ z / (‖z‖ : ℂ)) * z := by simp [u]
          _ = (starRingEnd ℂ z * z) / (‖z‖ : ℂ) := div_mul_eq_mul_div _ _ _
          _ = (‖z‖ : ℂ) ^ 2 / (‖z‖ : ℂ) := by rw [Complex.conj_mul']
          _ = (‖z‖ : ℂ) := by field_simp [hof]
      rw [map_smul, inner_smul_left, hstar]
      exact RCLike.ofReal_re ‖z‖
    have hre_left : RCLike.re ⟪P (u • f), u • f⟫_ℂ = RCLike.re ⟪P f, f⟫_ℂ := by
      have huu : starRingEnd ℂ u * u = 1 := by
        rw [Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, huu, one_mul]
    have hcs := (nonneg_iff_isPositive.mp hP0).re_inner_sq_le_mul (u • f) g
    rw [hre_rot, hre_left] at hcs
    have hle (x : H) : RCLike.re ⟪P x, x⟫_ℂ ≤ ‖Δ.posSqrt x‖ ^ 2 := by
      rw [norm_posSqrt_apply_sq hΔ0 x]
      have hsub : 0 ≤ RCLike.re ⟪(Δ - P) x, x⟫_ℂ := (le_def.mp hPΔ).re_inner_nonneg_left x
      simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg] at hsub
      exact hsub
    have hsq : ‖z‖ ^ 2 ≤ (‖Δ.posSqrt f‖ * ‖Δ.posSqrt g‖) ^ 2 := by
      calc ‖z‖ ^ 2 ≤ RCLike.re ⟪P f, f⟫_ℂ * RCLike.re ⟪P g, g⟫_ℂ := hcs
        _ ≤ ‖Δ.posSqrt f‖ ^ 2 * ‖Δ.posSqrt g‖ ^ 2 :=
            mul_le_mul (hle f) (hle g)
              ((nonneg_iff_isPositive.mp hP0).re_inner_nonneg_left g) (sq_nonneg _)
        _ = (‖Δ.posSqrt f‖ * ‖Δ.posSqrt g‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

end Helpers

/-! ### Canonical operator-valued weight polynomial `buchalaWeightPoly` -/

section WeightPolynomial

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- Operator-valued polynomial
`p(z) = ((m - 1)!)⁻¹ • (z (z - 1) ⋯ (z - m + 2) (-A)) + 1` in `Polynomial (H' →L[ℂ] H')`
realizing the partial weight products of the unilateral shift in Buchała's dilation. -/
noncomputable def buchalaWeightPoly (m : ℕ) (A : H' →L[ℂ] H') : Polynomial (H' →L[ℂ] H') :=
  ((m - 1).factorial : ℂ)⁻¹ •
      (descPochhammer (H' →L[ℂ] H') (m - 1) * Polynomial.C (-A)) + 1

/-- Definitional formula for `buchalaWeightPoly`. -/
theorem buchalaWeightPoly_def (m : ℕ) (A : H' →L[ℂ] H') :
    buchalaWeightPoly m A =
      ((m - 1).factorial : ℂ)⁻¹ •
          (descPochhammer (H' →L[ℂ] H') (m - 1) * Polynomial.C (-A)) + 1 := by
  rfl

private lemma eval_smul_clm_poly (c : ℂ) (P : Polynomial (H' →L[ℂ] H')) (x : H' →L[ℂ] H') :
    (c • P).eval x = c • P.eval x := by
  have hsmul : c • P = Polynomial.C (algebraMap ℂ (H' →L[ℂ] H') c) * P := by
    ext d
    rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul, Algebra.smul_def]
  rw [hsmul, Polynomial.eval_C_mul, Algebra.smul_def]

private lemma coeff_buchalaWeightPoly_main (m : ℕ) (A : H' →L[ℂ] H') (d : ℕ) :
    (((m - 1).factorial : ℂ)⁻¹ •
        (descPochhammer (H' →L[ℂ] H') (m - 1) * Polynomial.C (-A))).coeff d =
      (((m - 1).factorial : ℂ)⁻¹ * (descPochhammer ℂ (m - 1)).coeff d) • (-A) := by
  rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_mul_C,
    ← descPochhammer_map (algebraMap ℂ (H' →L[ℂ] H')) (m - 1), Polynomial.coeff_map,
    ← Algebra.smul_def, smul_smul]

/-- Evaluation of `buchalaWeightPoly m A` at a scalar operator `algebraMap ℂ (H' →L[ℂ] H') z`. -/
theorem eval_buchalaWeightPoly_algebraMap (m : ℕ) (A : H' →L[ℂ] H') (z : ℂ) :
    (buchalaWeightPoly m A).eval (algebraMap ℂ (H' →L[ℂ] H') z) =
      1 + ((descPochhammer ℂ (m - 1)).eval z / ((m - 1).factorial : ℂ)) • (-A) := by
  rw [buchalaWeightPoly_def, Polynomial.eval_add, Polynomial.eval_one, eval_smul_clm_poly,
    Polynomial.eval_mul_C_of_commute (Algebra.commutes z (-A)).symm,
    ← descPochhammer_map (algebraMap ℂ (H' →L[ℂ] H')) (m - 1), Polynomial.eval_map_apply,
    ← Algebra.smul_def, smul_smul, div_eq_inv_mul, add_comm]

/-- Evaluation of `buchalaWeightPoly m A` at `(n : H' →L[ℂ] H')` yields
`1 + (n.choose (m - 1)) • (-A)`. -/
@[simp, grind =]
theorem eval_buchalaWeightPoly_natCast (m : ℕ) (A : H' →L[ℂ] H') (n : ℕ) :
    (buchalaWeightPoly m A).eval (n : H' →L[ℂ] H') =
      1 + ((n.choose (m - 1) : ℝ) : ℂ) • (-A) := by
  have hcast : (n : H' →L[ℂ] H') = algebraMap ℂ (H' →L[ℂ] H') (n : ℂ) :=
    (map_natCast (algebraMap ℂ (H' →L[ℂ] H')) n).symm
  have hfac_ne : ((m - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  rw [hcast, eval_buchalaWeightPoly_algebraMap, descPochhammer_eval_eq_descFactorial ℂ n (m - 1),
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ hfac_ne,
    Complex.ofReal_natCast]

/-- `buchalaWeightPoly m A` has degree at most `m - 1` (`p ∈ B(H')_{m-1}[z]`). -/
theorem natDegree_buchalaWeightPoly_le (m : ℕ) (A : H' →L[ℂ] H') :
    (buchalaWeightPoly m A).natDegree ≤ m - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  have hd0 : d ≠ 0 := by omega
  have hpoch : (descPochhammer ℂ (m - 1)).coeff d = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [descPochhammer_natDegree] using hd)
  rw [buchalaWeightPoly_def, Polynomial.coeff_add, coeff_buchalaWeightPoly_main, hpoch,
    mul_zero, zero_smul, zero_add, Polynomial.coeff_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h hd0]

/-- For `2 ≤ m` and `A ≠ 0`, `buchalaWeightPoly m A` has exact `WithBot ℕ`-degree `m - 1`. -/
theorem degree_buchalaWeightPoly_of_ne_zero {m : ℕ} (hm : 2 ≤ m) {A : H' →L[ℂ] H'} (hA : A ≠ 0) :
    (buchalaWeightPoly m A).degree = ((m - 1 : ℕ) : WithBot ℕ) := by
  have hm0 : m - 1 ≠ 0 := by omega
  have hpoch_top : (descPochhammer ℂ (m - 1)).coeff (m - 1) = 1 := by
    have hmon : (descPochhammer ℂ (m - 1)).Monic := monic_descPochhammer ℂ (m - 1)
    simpa [Polynomial.Monic, Polynomial.leadingCoeff, descPochhammer_natDegree] using hmon
  have hcoeff_ne : (buchalaWeightPoly m A).coeff (m - 1) ≠ 0 := by
    rw [buchalaWeightPoly_def, Polynomial.coeff_add, coeff_buchalaWeightPoly_main, hpoch_top,
      mul_one, Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hm0, add_zero]
    exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (neg_ne_zero.mpr hA)
  have hnat : (buchalaWeightPoly m A).natDegree = m - 1 :=
    le_antisymm (natDegree_buchalaWeightPoly_le m A)
      (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  have hp_ne : buchalaWeightPoly m A ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
  rw [Polynomial.degree_eq_natDegree hp_ne, hnat]

/-- For `2 ≤ m` and `A ≠ 0`, `buchalaWeightPoly m A` has exact `natDegree` equal to `m - 1`. -/
theorem natDegree_buchalaWeightPoly_of_ne_zero {m : ℕ} (hm : 2 ≤ m) {A : H' →L[ℂ] H'}
    (hA : A ≠ 0) :
    (buchalaWeightPoly m A).natDegree = m - 1 := by
  rw [Polynomial.natDegree_eq_of_degree_eq_some (degree_buchalaWeightPoly_of_ne_zero hm hA)]

end WeightPolynomial

/-! ### Polynomial shift realization for nonpositive operators -/

/-- Given `2 ≤ m` and `A ≤ 0` on a complex Hilbert space `H'`, there exists a bounded strictly
positive weight sequence `w` whose unilateral shift is `m`-isometric and realizes
`buchalaWeightPoly m A`, with `w j = 1` for `j < m - 2`, `w (m - 2) = (1 - A).posSqrt`,
`w (m - 2) = 1 ↔ A = 0`, strict `m`-isometricity whenever `A ≠ 0`, and exact polynomial degree
`m - 1` whenever `w (m - 2) ≠ 1`. -/
theorem exists_polynomial_shift_of_nonpos
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {m : ℕ} (hm : 2 ≤ m) {A : H' →L[ℂ] H'} (hA : A ≤ 0) :
    let B := (1 - A).posSqrt
    ∃ (w : ℕ → H' →L[ℂ] H') (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)),
      (∀ j, IsStrictlyPositive (w j)) ∧
      (OperatorDilation.weightedShift w hw).IsMIsometric m ∧
      (∀ n : ℕ,
        (OperatorDilation.partialWeightProd w n)† ∘L OperatorDilation.partialWeightProd w n =
          (buchalaWeightPoly m A).eval (n : H' →L[ℂ] H')) ∧
      (∀ j < m - 2, w j = 1) ∧
      w (m - 2) = B ∧
      (w (m - 2) = 1 ↔ A = 0) ∧
      (A ≠ 0 → (OperatorDilation.weightedShift w hw).IsStrictMIsometric m) ∧
      (w (m - 2) ≠ 1 →
        (buchalaWeightPoly m A).degree = ((m - 1 : ℕ) : WithBot ℕ) ∧
          (buchalaWeightPoly m A).natDegree = m - 1) := by
  let B : H' →L[ℂ] H' := (1 - A).posSqrt
  have hnegA : 0 ≤ -A := neg_nonneg.mpr hA
  have h1le : (1 : H' →L[ℂ] H') ≤ 1 - A := by
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_right hnegA
  have h1sub : 0 ≤ 1 - A := (nonneg_iff_isPositive.mpr isPositive_one).trans h1le
  have hB0 : 0 ≤ B := posSqrt_nonneg (1 - A)
  have hBB : B ∘L B = 1 - A := posSqrt_comp_posSqrt h1sub
  let p : ℕ → H' →L[ℂ] H' := fun n ↦ (buchalaWeightPoly m A).eval (n : H' →L[ℂ] H')
  have hp_val (n : ℕ) : p n = 1 + ((n.choose (m - 1) : ℝ) : ℂ) • (-A) :=
    eval_buchalaWeightPoly_natCast m A n
  have hp0 : p 0 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 1 := ⟨m - 2, by omega⟩
    simp [p, hk]
  have hp_pos : ∀ n : ℕ, IsStrictlyPositive (p n) := fun n ↦ by
    rw [hp_val]
    refine isStrictlyPositive_of_one_le ?_
    have hterm : 0 ≤ ((n.choose (m - 1) : ℝ) : ℂ) • (-A) := by
      rw [Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]
      exact nsmul_nonneg hnegA _
    exact le_add_of_nonneg_right hterm
  let ψ : ℝ →+ (H' →L[ℂ] H') :=
    { toFun := fun r ↦ (r : ℂ) • (-A)
      map_zero' := by simp
      map_add' := fun r s ↦ by push_cast; rw [add_smul] }
  have hp_eq_ψ : p = (fun _ ↦ (1 : H' →L[ℂ] H')) + fun n ↦ ψ (n.choose (m - 1) : ℝ) :=
    funext hp_val
  have hchoose_diff : Δ_[1]^[m - 1] (fun n : ℕ ↦ (n.choose (m - 1) : ℝ)) = fun _ ↦ 1 := by
    simpa using fwdDiff_iter_choose (R := ℝ) 0 (m - 1)
  have hp_diff : Δ_[1]^[m] p = 0 := by
    rw [hp_eq_ψ, fwdDiff_iter_add, fwdDiff_iter_const_eq_zero (by omega : 1 ≤ m) (1 : H' →L[ℂ] H'),
      zero_add]
    ext n x
    have hm_split : m = 1 + (m - 1) := by omega
    rw [fwdDiff_iter_addMonoidHom ψ (fun n : ℕ ↦ (n.choose (m - 1) : ℝ)) m n]
    nth_rw 1 [hm_split]
    rw [Function.iterate_add_apply, Function.iterate_one, fwdDiff, hchoose_diff]
    simp
  let C : ℝ := max (‖B‖ ^ 2) (m : ℝ)
  have hC0 : 0 ≤ C := le_max_of_le_left (sq_nonneg ‖B‖)
  have hp_bdd : ∀ n h, RCLike.re ⟪p (n + 1) h, h⟫_ℂ ≤ C * RCLike.re ⟪p n h, h⟫_ℂ := fun n h ↦ by
    have hre_negA : 0 ≤ RCLike.re ⟪(-A) h, h⟫_ℂ :=
      (nonneg_iff_isPositive.mp hnegA).re_inner_nonneg_left h
    have hre_p (k : ℕ) : RCLike.re ⟪p k h, h⟫_ℂ =
        ‖h‖ ^ 2 + (k.choose (m - 1) : ℝ) * RCLike.re ⟪(-A) h, h⟫_ℂ := by
      rw [hp_val, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) h]
      simp only [add_apply, one_apply_eq_self, smul_apply, inner_add_left,
        inner_smul_left, map_add, Complex.conj_ofReal]
      exact congrArg (RCLike.re ⟪h, h⟫_ℂ + ·) (Complex.re_ofReal_mul _ _)
    rw [hre_p (n + 1), hre_p n]
    have hm_le_C : (m : ℝ) ≤ C := le_max_right _ _
    have h1_le_m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    rcases lt_trichotomy n (m - 2) with hlt | heq | hgt
    · simp only [Nat.choose_eq_zero_of_lt (by omega : n < m - 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < m - 1), Nat.cast_zero, zero_mul, add_zero]
      nlinarith [sq_nonneg ‖h‖]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < m - 1),
        show n + 1 = m - 1 from by omega, Nat.choose_self]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
      have hquad : ‖h‖ ^ 2 + RCLike.re ⟪(-A) h, h⟫_ℂ = ‖B h‖ ^ 2 := by
        have hid : h + (-A) h = B (B h) := by
          have hBBh := congrArg (fun op : H' →L[ℂ] H' ↦ op h) hBB
          simp only [comp_apply, sub_apply, one_apply_eq_self] at hBBh
          rw [hBBh, neg_apply, sub_eq_add_neg]
        have hB_adj : B† = B := (nonneg_iff_isPositive.mp hB0).isSelfAdjoint.adjoint_eq
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← map_add, ← inner_add_left, hid]
        nth_rw 1 [← hB_adj]
        rw [adjoint_inner_left, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      rw [hquad]
      calc ‖B h‖ ^ 2 ≤ (‖B‖ * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm h) 2
        _ = ‖B‖ ^ 2 * ‖h‖ ^ 2 := mul_pow ‖B‖ ‖h‖ 2
        _ ≤ C * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖h‖)
    · have hchoose_le : ((n + 1).choose (m - 1) : ℝ) ≤ (m : ℝ) * (n.choose (m - 1) : ℝ) := by
        exact_mod_cast choose_succ_le_mul (by omega : 1 ≤ m) (by omega : m - 1 ≤ n)
      calc ‖h‖ ^ 2 + ((n + 1).choose (m - 1) : ℝ) * RCLike.re ⟪(-A) h, h⟫_ℂ
          ≤ (m : ℝ) * (‖h‖ ^ 2 + (n.choose (m - 1) : ℝ) * RCLike.re ⟪(-A) h, h⟫_ℂ) := by
            nlinarith [sq_nonneg ‖h‖]
        _ ≤ C * (‖h‖ ^ 2 + (n.choose (m - 1) : ℝ) * RCLike.re ⟪(-A) h, h⟫_ℂ) :=
            mul_le_mul_of_nonneg_right hm_le_C
              (add_nonneg (sq_nonneg ‖h‖) (mul_nonneg (Nat.cast_nonneg _) hre_negA))
  obtain ⟨w, hw, hw_pos, _, hpart, hmisom, hspec⟩ :=
    OperatorDilation.exists_weightedShift_of_polynomial (by omega : 1 ≤ m)
      hp_diff hp0 hp_pos hC0 hp_bdd
  have hp_lt : ∀ k < m - 1, p k = 1 := fun k hk ↦ by simp [p, Nat.choose_eq_zero_of_lt hk]
  have hpm : p (m - 1) = B ∘L B := by
    rw [hp_val, Nat.choose_self, Nat.cast_one, Complex.ofReal_one, one_smul, hBB]
    abel
  obtain ⟨hw_lt, hw_last⟩ := hspec hm hp_lt hB0 hpm
  have hw_one_iff : w (m - 2) = 1 ↔ A = 0 := by
    rw [hw_last]
    refine ⟨fun hB1 ↦ ?_, fun hA0 ↦ ?_⟩
    · have hsub : 1 - A = 1 := by
        rw [← hBB, hB1, ← ContinuousLinearMap.mul_def, one_mul]
      exact sub_eq_self.mp hsub
    · simp [B, hA0]
  have hw_strict : A ≠ 0 → (OperatorDilation.weightedShift w hw).IsStrictMIsometric m := by
    intro hAne
    refine isStrictMIsometric_iff.mpr ⟨hmisom, fun hbeta ↦ hAne ?_⟩
    have hdiag0 : OperatorDilation.shiftDiagBlock w (m - 1) 0 = 0 := by
      ext x
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ H') 2 ↦ f 0)
        (congrArg (fun op ↦ op (lp.single 2 0 x)) hbeta)
      rw [OperatorDilation.betaOp_weightedShift_apply, lp.single_apply_self] at h0
      simpa using h0
    have hdiff0 : Δ_[1]^[m - 1] p 0 = 0 := by
      rw [show p = fun k ↦ (OperatorDilation.partialWeightProd w k)† ∘L
          OperatorDilation.partialWeightProd w k from (funext hpart).symm,
        ← OperatorDilation.conj_partialWeightProd_shiftDiagBlock, hdiag0, zero_comp, comp_zero]
    have hdiff_eval : Δ_[1]^[m - 1] p 0 = -A := by
      rw [hp_eq_ψ, fwdDiff_iter_add, Pi.add_apply,
        fwdDiff_iter_const_eq_zero (by omega : 1 ≤ m - 1) (1 : H' →L[ℂ] H'), Pi.zero_apply,
        zero_add, fwdDiff_iter_addMonoidHom ψ (fun n : ℕ ↦ (n.choose (m - 1) : ℝ)) (m - 1) 0,
        fwdDiff_iter_choose_zero (m - 1) (m - 1)]
      simp [ψ]
    exact neg_eq_zero.mp (hdiff_eval ▸ hdiff0)
  have hw_deg : w (m - 2) ≠ 1 →
      (buchalaWeightPoly m A).degree = ((m - 1 : ℕ) : WithBot ℕ) ∧
        (buchalaWeightPoly m A).natDegree = m - 1 := fun hw_ne ↦ by
    have hAne : A ≠ 0 := mt hw_one_iff.mpr hw_ne
    exact ⟨degree_buchalaWeightPoly_of_ne_zero hm hAne,
      natDegree_buchalaWeightPoly_of_ne_zero hm hAne⟩
  exact ⟨w, hw, hw_pos, hmisom, hpart, hw_lt, hw_last, hw_one_iff, hw_strict, hw_deg⟩

/-! ### Dilation of $m$-concave operators from a $Q$-isometry -/

/-- Given `2 ≤ m`, an $m$-concave operator `T`, and a $Q$-isometry `Q ≥ T.betaOp (m - 1)`,
constructs the weight sequence `w` on `H' := Q.posSqrt.range.closure` so that
`W := dilationMatrixOp T (codRestrictClosureRange Q.posSqrt) w hw` is an $m$-isometric dilation
of `T` with `w j = 1` for `j < m - 2`, together with the full Remark: `w (m - 2) = 1 ↔
T.IsMIsometric m`, strict $m$-isometricity of `weightedShift w hw` when `¬ T.IsMIsometric m`, and
the nonpositive Riesz operator `A` whose weight polynomial `buchalaWeightPoly m A` has exact
degree `m - 1` whenever `w (m - 2) ≠ 1`. -/
theorem exists_mConcave_dilation_of_qIsometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {m : ℕ} (hm : 2 ≤ m) (hcon : T.IsMConcave m)
    {Q : H →L[ℂ] H} (hQiso : T.IsQIsometry Q) (hΔQ : T.betaOp (m - 1) ≤ Q) :
    let H' := Q.posSqrt.range.closure
    let U := codRestrictClosureRange Q.posSqrt
    ∃ (w : ℕ → H' →L[ℂ] H') (hw : BddAbove (Set.range fun j ↦ ‖w j‖)),
      (∀ j, IsStrictlyPositive (w j)) ∧
      (∀ j < m - 2, w j = 1) ∧
      OperatorDilation.IsDilation T (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) ∧
      (dilationMatrixOp T U w hw).IsMIsometric m ∧
      (w (m - 2) = 1 ↔ T.IsMIsometric m) ∧
      (¬ T.IsMIsometric m → (OperatorDilation.weightedShift w hw).IsStrictMIsometric m) ∧
      ∃ A : H' →L[ℂ] H',
        A ≤ 0 ∧
        (∀ f g : H, ⟪A (U f), U g⟫_ℂ = ⟪T.betaOp m f, g⟫_ℂ) ∧
        w (m - 2) = (1 - A).posSqrt ∧
        (∀ n : ℕ,
          (OperatorDilation.partialWeightProd w n)† ∘L OperatorDilation.partialWeightProd w n =
            (buchalaWeightPoly m A).eval (n : H' →L[ℂ] H')) ∧
        (w (m - 2) = 1 ↔ A = 0) ∧
        (w (m - 2) ≠ 1 →
          (buchalaWeightPoly m A).degree = ((m - 1 : ℕ) : WithBot ℕ) ∧
            (buchalaWeightPoly m A).natDegree = m - 1) := by
  let H' := Q.posSqrt.range.closure
  let U := codRestrictClosureRange Q.posSqrt
  let Δ := T.betaOp (m - 1)
  have hΔ : 0 ≤ Δ := hcon.betaOp_pred_nonneg
  have hQ0 : 0 ≤ Q := hQiso.nonneg
  have hnorm_Δ_le_Q (x : H) : ‖Δ.posSqrt x‖ ≤ ‖Q.posSqrt x‖ := by
    have hsq : ‖Δ.posSqrt x‖ ^ 2 ≤ ‖Q.posSqrt x‖ ^ 2 := by
      rw [norm_posSqrt_apply_sq hΔ x, norm_posSqrt_apply_sq hQ0 x]
      have hsub : 0 ≤ RCLike.re ⟪(Q - Δ) x, x⟫_ℂ := (le_def.mp hΔQ).re_inner_nonneg_left x
      simpa only [sub_apply, inner_sub_left, map_sub, sub_nonneg] using hsub
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hnorm_ΔT_le_Q (x : H) : ‖Δ.posSqrt (T x)‖ ≤ ‖Q.posSqrt x‖ :=
    (hnorm_Δ_le_Q (T x)).trans_eq (hQiso.norm_posSqrt_apply x)
  have hbeta_eq : T.betaOp m = T† ∘L Δ ∘L T - Δ := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), betaOp_succ]
  have hbdd (f g : H) : ‖⟪T.betaOp m f, g⟫_ℂ‖ ≤ 2 * ‖U f‖ * ‖U g‖ := by
    have hΔfg : ‖⟪Δ f, g⟫_ℂ‖ ≤ ‖Q.posSqrt f‖ * ‖Q.posSqrt g‖ := by
      calc ‖⟪Δ f, g⟫_ℂ‖ = ‖⟪Δ.posSqrt (Δ.posSqrt f), g⟫_ℂ‖ := by
            rw [posSqrt_posSqrt_apply hΔ]
        _ = ‖⟪Δ.posSqrt f, Δ.posSqrt g⟫_ℂ‖ := by
            nth_rw 1 [← adjoint_posSqrt Δ]
            rw [adjoint_inner_left]
        _ ≤ ‖Δ.posSqrt f‖ * ‖Δ.posSqrt g‖ := norm_inner_le_norm _ _
        _ ≤ ‖Q.posSqrt f‖ * ‖Q.posSqrt g‖ :=
            mul_le_mul (hnorm_Δ_le_Q f) (hnorm_Δ_le_Q g) (norm_nonneg _) (norm_nonneg _)
    have hTΔTfg : ‖⟪(T† ∘L Δ ∘L T) f, g⟫_ℂ‖ ≤ ‖Q.posSqrt f‖ * ‖Q.posSqrt g‖ := by
      calc ‖⟪(T† ∘L Δ ∘L T) f, g⟫_ℂ‖ = ‖⟪Δ (T f), T g⟫_ℂ‖ := by
            simp only [comp_apply, adjoint_inner_left]
        _ = ‖⟪Δ.posSqrt (Δ.posSqrt (T f)), T g⟫_ℂ‖ := by
            rw [posSqrt_posSqrt_apply hΔ]
        _ = ‖⟪Δ.posSqrt (T f), Δ.posSqrt (T g)⟫_ℂ‖ := by
            nth_rw 1 [← adjoint_posSqrt Δ]
            rw [adjoint_inner_left]
        _ ≤ ‖Δ.posSqrt (T f)‖ * ‖Δ.posSqrt (T g)‖ := norm_inner_le_norm _ _
        _ ≤ ‖Q.posSqrt f‖ * ‖Q.posSqrt g‖ :=
            mul_le_mul (hnorm_ΔT_le_Q f) (hnorm_ΔT_le_Q g) (norm_nonneg _) (norm_nonneg _)
    calc ‖⟪T.betaOp m f, g⟫_ℂ‖ = ‖⟪(T† ∘L Δ ∘L T) f, g⟫_ℂ - ⟪Δ f, g⟫_ℂ‖ := by
          rw [hbeta_eq, sub_apply, inner_sub_left]
      _ ≤ ‖⟪(T† ∘L Δ ∘L T) f, g⟫_ℂ‖ + ‖⟪Δ f, g⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖Q.posSqrt f‖ * ‖Q.posSqrt g‖ + ‖Q.posSqrt f‖ * ‖Q.posSqrt g‖ := add_le_add hTΔTfg hΔfg
      _ = 2 * ‖U f‖ * ‖U g‖ := by
          rw [norm_codRestrictClosureRange_apply, norm_codRestrictClosureRange_apply]
          ring
  obtain ⟨A, hA_inner, _, hA_unique⟩ :=
    riesz_bounded_sesquilinear_of_dense_range (denseRange_codRestrictClosureRange Q.posSqrt)
      (T.betaOp m) (by norm_num) hbdd
  have hA_nonpos : A ≤ 0 :=
    nonpos_of_denseRange_inner_eq (denseRange_codRestrictClosureRange Q.posSqrt) hA_inner
      hcon.betaOp_le_zero
  obtain ⟨w, hw, hw_pos, hw_misom, hw_poly, hw_lt, hw_last, hw_one_iff, hw_strict, hw_deg⟩ :=
    exists_polynomial_shift_of_nonpos hm hA_nonpos
  let B : H' →L[ℂ] H' := (1 - A).posSqrt
  have hBB : B ∘L B = 1 - A := posSqrt_comp_posSqrt
    ((nonneg_iff_isPositive.mpr isPositive_one).trans
      (sub_eq_add_neg 1 A ▸ le_add_of_nonneg_right (neg_nonneg.mpr hA_nonpos)))
  have hP_lt : ∀ k < m - 1, OperatorDilation.partialWeightProd w k = 1 := fun k hk ↦ by
    induction k with
    | zero => exact OperatorDilation.partialWeightProd_zero w
    | succ k ih =>
      rw [OperatorDilation.partialWeightProd_succ, ih (by omega), hw_lt k (by omega),
        ← ContinuousLinearMap.mul_def, one_mul]
  have hP_last : OperatorDilation.partialWeightProd w (m - 1) = B := by
    have hm_sub : m - 2 + 1 = m - 1 := by omega
    rw [← hm_sub, OperatorDilation.partialWeightProd_succ, hP_lt (m - 2) (by omega), hw_last,
      ← ContinuousLinearMap.mul_def, mul_one]
  have hU_pow (r : ℕ) (h : H) : ‖U ((T ^ r) h)‖ ^ 2 = ‖U h‖ ^ 2 := by
    rw [norm_codRestrictClosureRange_apply, norm_codRestrictClosureRange_apply,
      norm_posSqrt_apply_sq hQ0, norm_posSqrt_apply_sq hQ0]
    have hpow := congrArg (fun op : H →L[ℂ] H ↦ RCLike.re ⟪op h, h⟫_ℂ)
      (hQiso.pow_adjoint_conj_eq r)
    simpa only [comp_apply, adjoint_inner_left] using hpow
  have hW_misom : (dilationMatrixOp T U w hw).IsMIsometric m := by
    rw [isMIsometric_dilationMatrixOp_iff_re T U w hw (by omega : 1 ≤ m)]
    refine ⟨hw_misom, fun h ↦ ?_⟩
    have hinner_sum (l : ℕ) (hl : l ∈ Finset.Icc 1 m) :
        ∑ k ∈ Finset.Icc 1 l,
            ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) h))‖ ^ 2 =
          if l = m then (m : ℝ) * ‖U h‖ ^ 2 - ‖U h‖ ^ 2 + ‖B (U h)‖ ^ 2
          else (l : ℝ) * ‖U h‖ ^ 2 := by
      rw [Finset.mem_Icc] at hl
      split_ifs with hlm
      · subst l
        have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hm_not : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
        rw [hIcc, Finset.sum_insert hm_not, Nat.sub_self, pow_zero, one_apply_eq_self, hP_last]
        have hhead :
            ∑ k ∈ Finset.Icc 1 (m - 1),
                ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (m - k)) h))‖ ^ 2 =
              ((m - 1 : ℕ) : ℝ) * ‖U h‖ ^ 2 := by
          have hcongr : ∀ k ∈ Finset.Icc 1 (m - 1),
              ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (m - k)) h))‖ ^ 2 =
                ‖U h‖ ^ 2 := fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            rw [hP_lt (k - 1) (by omega), one_apply_eq_self, hU_pow]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc,
            show (m - 1) + 1 - 1 = m - 1 by omega, nsmul_eq_mul]
        rw [hhead, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        ring
      · have hcongr : ∀ k ∈ Finset.Icc 1 l,
            ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) h))‖ ^ 2 =
              ‖U h‖ ^ 2 := fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          rw [hP_lt (k - 1) (by omega), one_apply_eq_self, hU_pow]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc,
          show l + 1 - 1 = l by omega, nsmul_eq_mul]
    have hsplit :
        ∑ l ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
            ∑ k ∈ Finset.Icc 1 l,
              ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) h))‖ ^ 2 =
          (∑ l ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * (l : ℝ)) *
              ‖U h‖ ^ 2 -
            ‖U h‖ ^ 2 + ‖B (U h)‖ ^ 2 := by
      have hterm : ∀ l ∈ Finset.Icc 1 m,
          (-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) *
              ∑ k ∈ Finset.Icc 1 l,
                ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) h))‖ ^ 2 =
            ((-1 : ℝ) ^ (m - l) * (m.choose l : ℝ) * (l : ℝ)) * ‖U h‖ ^ 2 +
              if l = m then (-‖U h‖ ^ 2 + ‖B (U h)‖ ^ 2) else 0 := fun l hl ↦ by
        rw [hinner_sum l hl]
        split_ifs with hlm
        · subst l
          simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
          ring
        · ring
      have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd hm_mem hnot]
      ring
    have hB_diff : ‖B (U h)‖ ^ 2 - ‖U h‖ ^ 2 = -RCLike.re ⟪T.betaOp m h, h⟫_ℂ := by
      have hBsq : ‖B (U h)‖ ^ 2 = RCLike.re ⟪(1 - A) (U h), U h⟫_ℂ := by
        have hB_adj : B† = B := adjoint_posSqrt (1 - A)
        rw [← hBB, comp_apply, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
        nth_rw 1 [← hB_adj]
        rw [adjoint_inner_left, ← inner_conj_symm, RCLike.conj_re]
      rw [hBsq, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hA_inner h h]
      ring
    rw [hsplit, sum_Icc_neg_one_pow_choose_mul hm, zero_mul, zero_sub]
    linarith
  have hA_eq_zero_iff : A = 0 ↔ T.IsMIsometric m := by
    refine ⟨fun hA0 ↦ ?_, fun hisom ↦ ?_⟩
    · refine isMIsometric_iff.mpr ⟨by omega, (betaOp_eq_zero_iff T m).mpr fun x ↦ ?_⟩
      have hinner0 : ⟪T.betaOp m x, x⟫_ℂ = 0 := by
        rw [← hA_inner x x, hA0, zero_apply, inner_zero_left]
      rw [hinner0, map_zero]
    · exact (hA_unique 0 fun f g ↦ by simp [hisom.betaOp_eq_zero]).symm
  exact ⟨w, hw, hw_pos, hw_lt, isDilation_dilationMatrixOp T U w hw, hW_misom,
    hw_one_iff.trans hA_eq_zero_iff, fun hnot ↦ hw_strict (mt hA_eq_zero_iff.mp hnot),
    ⟨A, hA_nonpos, hA_inner, hw_last, hw_poly, hw_one_iff, hw_deg⟩⟩

/-- Every expansive $m$-concave operator (`m ≥ 2`) on a complex Hilbert space admits an
$m$-isometric block-matrix dilation `W` on `H ⊕ ℓ²(ℕ, H')` (`H' ⊆ H` closed), where `U ≥ 0`
satisfies `T† U² T = U²`, every shift weight `w j` is strictly positive, and `w j = 1` for all
`j < m - 2`. -/
theorem ThmDilationOfMConcave
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {m : ℕ} (hm : 2 ≤ m) (hexp : T.IsExpansive) (hcon : T.IsMConcave m) :
    ∃ (H' : ClosedSubmodule ℂ H) (U : H →L[ℂ] H') (w : ℕ → H' →L[ℂ] H')
      (hw : BddAbove (Set.range fun j ↦ ‖w j‖)),
      0 ≤ H'.toSubmodule.subtypeL ∘L U ∧
      T† ∘L ((H'.toSubmodule.subtypeL ∘L U) ^ 2) ∘L T = (H'.toSubmodule.subtypeL ∘L U) ^ 2 ∧
      (∀ j, IsStrictlyPositive (w j)) ∧
      (∀ j < m - 2, w j = 1) ∧
      OperatorDilation.IsDilation T (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) ∧
      (dilationMatrixOp T U w hw).IsMIsometric m := by
  obtain ⟨Q, hQiso, hΔQ⟩ := LemMConcaveAreQIsometries hexp hcon
  obtain ⟨w, hw, hw_pos, hw_lt, hdil, hmisom, -, -⟩ :=
    exists_mConcave_dilation_of_qIsometry hm hcon hQiso hΔQ
  let H' : ClosedSubmodule ℂ H := Q.posSqrt.range.closure
  let U : H →L[ℂ] H' := codRestrictClosureRange Q.posSqrt
  have hUeq : H'.toSubmodule.subtypeL ∘L U = Q.posSqrt :=
    subtypeL_comp_codRestrictClosureRange Q.posSqrt
  refine ⟨H', U, w, hw, hUeq ▸ posSqrt_nonneg Q, ?_, hw_pos, hw_lt, hdil, hmisom⟩
  rw [hUeq, sq, ContinuousLinearMap.mul_def, posSqrt_comp_posSqrt hQiso.nonneg,
    hQiso.adjoint_conj_eq]

/-! ### $3$-isometric dilation without expansivity -/

/-- Explicit block-matrix $3$-isometric dilation specification for any $3$-concave operator `T`
on `H' := (T.betaOp 2).posSqrt.range.closure` and
`U := codRestrictClosureRange (T.betaOp 2).posSqrt`, without any expansivity assumption. -/
theorem threeConcaveDilation_spec
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hcon : T.IsMConcave 3) :
    let Δ := T.betaOp 2
    let H' := Δ.posSqrt.range.closure
    let U := codRestrictClosureRange Δ.posSqrt
    ∃ (w : ℕ → H' →L[ℂ] H') (hw : BddAbove (Set.range fun j ↦ ‖w j‖)),
      (∀ j, IsStrictlyPositive (w j)) ∧
      w 0 = 1 ∧
      OperatorDilation.IsDilation T (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) ∧
      (dilationMatrixOp T U w hw).IsMIsometric 3 := by
  let Δ := T.betaOp 2
  let H' := Δ.posSqrt.range.closure
  let U := codRestrictClosureRange Δ.posSqrt
  have hΔ : 0 ≤ Δ := hcon.betaOp_pred_nonneg
  have hΔ_conj : T† ∘L Δ ∘L T ≤ Δ := hcon.betaOp_pred_conj_le
  have hbeta3 : T.betaOp 3 ≤ 0 := hcon.betaOp_le_zero
  have hbeta3_eq : T.betaOp 3 = T† ∘L Δ ∘L T - Δ := betaOp_succ T 2
  let M : H →L[ℂ] H := T† ∘L T.betaOp 3 ∘L T
  let P : H →L[ℂ] H := -M
  have hP_eq_conj : P = T† ∘L (-T.betaOp 3) ∘L T := by
    ext x
    simp [P, M]
  have hP0 : 0 ≤ P := by
    rw [hP_eq_conj, nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp (neg_nonneg.mpr hbeta3)).adjoint_conj T
  have hP_eq_diff : P = T† ∘L Δ ∘L T - (T ^ 2)† ∘L Δ ∘L (T ^ 2) := by
    ext x
    simp only [P, M, hbeta3_eq, neg_apply, sub_apply, comp_apply, map_sub, sq,
      ContinuousLinearMap.mul_def, adjoint_comp]
    abel
  have hPΔ : P ≤ Δ := by
    rw [le_def]
    have hsub : Δ - P = (Δ - T† ∘L Δ ∘L T) + (T ^ 2)† ∘L Δ ∘L (T ^ 2) := by
      rw [hP_eq_diff]
      abel
    rw [hsub]
    have h1 : (Δ - T† ∘L Δ ∘L T).IsPositive := le_def.mp hΔ_conj
    have h2 : ((T ^ 2)† ∘L Δ ∘L (T ^ 2)).IsPositive :=
      (nonneg_iff_isPositive.mp hΔ).adjoint_conj (T ^ 2)
    exact h1.add h2
  have hbdd (f g : H) : ‖⟪M f, g⟫_ℂ‖ ≤ 1 * ‖U f‖ * ‖U g‖ := by
    have hneg : ‖⟪M f, g⟫_ℂ‖ = ‖⟪P f, g⟫_ℂ‖ := by
      change ‖⟪M f, g⟫_ℂ‖ = ‖⟪(-M) f, g⟫_ℂ‖
      rw [neg_apply, inner_neg_left, norm_neg]
    rw [hneg, one_mul, norm_codRestrictClosureRange_apply, norm_codRestrictClosureRange_apply]
    exact norm_inner_le_posSqrt_mul hP0 hΔ hPΔ f g
  obtain ⟨A, hA_inner, _, _⟩ :=
    riesz_bounded_sesquilinear_of_dense_range (denseRange_codRestrictClosureRange Δ.posSqrt)
      M zero_le_one hbdd
  have hM_nonpos : M ≤ 0 := neg_nonneg.mp (show 0 ≤ -M from hP0)
  have hA_nonpos : A ≤ 0 :=
    nonpos_of_denseRange_inner_eq (denseRange_codRestrictClosureRange Δ.posSqrt) hA_inner
      hM_nonpos
  obtain ⟨w, hw, hw_pos, hw_misom, -, hw_lt, hw_last, -, -, -⟩ :=
    exists_polynomial_shift_of_nonpos (by norm_num : 2 ≤ 3) hA_nonpos
  have hw0 : w 0 = 1 := hw_lt 0 (by norm_num)
  have hw1 : w 1 = (1 - A).posSqrt := by simpa using hw_last
  let B : H' →L[ℂ] H' := (1 - A).posSqrt
  have hBB : B ∘L B = 1 - A := posSqrt_comp_posSqrt
    ((nonneg_iff_isPositive.mpr isPositive_one).trans
      (sub_eq_add_neg 1 A ▸ le_add_of_nonneg_right (neg_nonneg.mpr hA_nonpos)))
  have hP0_id : OperatorDilation.partialWeightProd w 0 = 1 :=
    OperatorDilation.partialWeightProd_zero w
  have hP1_id : OperatorDilation.partialWeightProd w 1 = 1 := by
    rw [OperatorDilation.partialWeightProd_succ, hP0_id, hw0, ← ContinuousLinearMap.mul_def,
      one_mul]
  have hP2_B : OperatorDilation.partialWeightProd w 2 = B := by
    rw [OperatorDilation.partialWeightProd_succ, hP1_id, hw1, ← ContinuousLinearMap.mul_def,
      mul_one]
  have hW_misom : (dilationMatrixOp T U w hw).IsMIsometric 3 := by
    rw [isMIsometric_dilationMatrixOp_iff_re T U w hw (by norm_num : 1 ≤ 3)]
    refine ⟨hw_misom, fun h ↦ ?_⟩
    have hU_sq (x : H) : ‖U x‖ ^ 2 = RCLike.re ⟪Δ x, x⟫_ℂ := by
      rw [norm_codRestrictClosureRange_apply, norm_posSqrt_apply_sq hΔ x]
    have hbeta3_h : RCLike.re ⟪T.betaOp 3 h, h⟫_ℂ = ‖U (T h)‖ ^ 2 - ‖U h‖ ^ 2 := by
      rw [hbeta3_eq, sub_apply, comp_apply, comp_apply, inner_sub_left, map_sub,
        adjoint_inner_left, ← hU_sq (T h), ← hU_sq h]
    have hMh : RCLike.re ⟪M h, h⟫_ℂ = ‖U ((T ^ 2) h)‖ ^ 2 - ‖U (T h)‖ ^ 2 := by
      change RCLike.re ⟪(T† ∘L T.betaOp 3 ∘L T) h, h⟫_ℂ = _
      rw [comp_apply, comp_apply, adjoint_inner_left, hbeta3_eq, sub_apply, comp_apply, comp_apply,
        inner_sub_left, map_sub, adjoint_inner_left,
        show T (T h) = (T ^ 2) h from by rw [sq, ContinuousLinearMap.mul_def, comp_apply],
        ← hU_sq ((T ^ 2) h), ← hU_sq (T h)]
    have hB_Uh : ‖B (U h)‖ ^ 2 = ‖U h‖ ^ 2 - (‖U ((T ^ 2) h)‖ ^ 2 - ‖U (T h)‖ ^ 2) := by
      have hBsq : ‖B (U h)‖ ^ 2 = RCLike.re ⟪(1 - A) (U h), U h⟫_ℂ := by
        have hB_adj : B† = B := adjoint_posSqrt (1 - A)
        rw [← hBB, comp_apply, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
        nth_rw 1 [← hB_adj]
        rw [adjoint_inner_left, ← inner_conj_symm, RCLike.conj_re]
      rw [hBsq, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hA_inner h h, hMh]
    have hsum13 :
        ∑ l ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (3 - l) * (Nat.choose 3 l : ℝ) *
            ∑ k ∈ Finset.Icc 1 l,
              ‖OperatorDilation.partialWeightProd w (k - 1) (U ((T ^ (l - k)) h))‖ ^ 2 =
          3 * ‖U h‖ ^ 2 - 3 * (‖U (T h)‖ ^ 2 + ‖U h‖ ^ 2) +
            (‖U ((T ^ 2) h)‖ ^ 2 + ‖U (T h)‖ ^ 2 + ‖B (U h)‖ ^ 2) := by
      have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
      have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [hIcc3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
      rw [hIcc1, hIcc2, hIcc3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hP0_id, hP1_id, hP2_B,
        one_apply_eq_self]
      norm_num [pow_zero, pow_one]
      ring
    rw [hbeta3_h, hsum13, hB_Uh]
    ring
  exact ⟨w, hw, hw_pos, hw0, isDilation_dilationMatrixOp T U w hw, hW_misom⟩

/-- Every $3$-concave operator on a complex Hilbert space admits a $3$-isometric block-matrix
dilation `W` on `H ⊕ ℓ²(ℕ, H')` (`H' ⊆ H` closed) with `U ≥ 0`, strictly positive shift weights
`w j`, and `w 0 = 1`, without requiring expansivity. -/
theorem ThmDilationOf3ConcaveWithoutExpansivity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hcon : T.IsMConcave 3) :
    ∃ (H' : ClosedSubmodule ℂ H) (U : H →L[ℂ] H') (w : ℕ → H' →L[ℂ] H')
      (hw : BddAbove (Set.range fun j ↦ ‖w j‖)),
      0 ≤ H'.toSubmodule.subtypeL ∘L U ∧
      (∀ j, IsStrictlyPositive (w j)) ∧
      w 0 = 1 ∧
      OperatorDilation.IsDilation T (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) ∧
      (dilationMatrixOp T U w hw).IsMIsometric 3 := by
  obtain ⟨w, hw, hw_pos, hw0, hdil, hmisom⟩ := threeConcaveDilation_spec hcon
  let Δ := T.betaOp 2
  let H' : ClosedSubmodule ℂ H := Δ.posSqrt.range.closure
  let U : H →L[ℂ] H' := codRestrictClosureRange Δ.posSqrt
  have hUeq : H'.toSubmodule.subtypeL ∘L U = Δ.posSqrt :=
    subtypeL_comp_codRestrictClosureRange Δ.posSqrt
  exact ⟨H', U, w, hw, hUeq ▸ posSqrt_nonneg Δ, hw_pos, hw0, hdil, hmisom⟩

end Papers.arxiv_2507_07252
