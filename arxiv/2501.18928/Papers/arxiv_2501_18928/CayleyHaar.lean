module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2501_18928.Defs
public import Papers.arxiv_2501_18928.LagrangeExtrapolation

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Toyama's Cayley Pullback of Haar Measure on `U(N)` (`arXiv:2501.18928`)

This module establishes the measure-theoretic foundations of the Cayley transform
`f(h) = (1 + i h) (1 - i h)⁻¹` on the unitary group `U(N)`, proved unconditionally under
standard Lean axioms:

* `volume_mvPolynomial_zeroLocus_eq_zero` and `volume_mvPolynomial_complex_zeroLocus_eq_zero`:
  the real zero locus of any non-vanishing multivariate polynomial has Lebesgue measure zero.
* `hermitianSubmodule`, `finrank_hermitianSubmodule`, and `det_congruence_hermitian`: the real
  vector space of `N × N` Hermitian matrices has dimension `N²`, and the real congruence map
  `X ↦ M X M†` has determinant `‖det M‖^(2 N)`.
* `toyama_measure_eq_smul_haarUnitary` and `haarUnitary_det_one_add_eq_zero`: Toyama's (1948)
  pullback formula for Haar measure under the Cayley transform, showing `det(1 + U) ≠ 0` almost
  surely under Haar measure.
-/

public section

open scoped NNReal ENNReal BigOperators Matrix ComplexConjugate
open MeasureTheory

namespace Papers.arxiv_2501_18928

/-! ### Zero Loci of Multivariate Real Polynomials -/

section MvPolyZeroLocus

/-- The evaluation of a multivariate real polynomial `p : MvPolynomial (Fin d) ℝ` is continuous. -/
private theorem continuous_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have heq : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (p + q)) =
        fun x ↦ MvPolynomial.eval x p + MvPolynomial.eval x q := by
      ext x; exact map_add _ _ _
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x p * x i := by
      ext x; simp
    rw [heq]; exact hp.mul (continuous_apply i)

private theorem eval_map_finSuccEquiv {d : ℕ} (p : MvPolynomial (Fin (d + 1)) ℝ)
    (t : ℝ) (y : Fin d → ℝ) :
    Polynomial.eval t ((MvPolynomial.finSuccEquiv ℝ d p).map (MvPolynomial.eval y)) =
      MvPolynomial.eval (Fin.cons t y) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

/-- The zero locus of any nonzero real multivariate polynomial in `d` variables has Lebesgue
measure zero in `Fin d → ℝ`. -/
theorem volume_mvPolynomial_zeroLocus_eq_zero :
    ∀ {d : ℕ} {p : MvPolynomial (Fin d) ℝ}, p ≠ 0 →
      (volume : Measure (Fin d → ℝ)) {x | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    have hconst_all : ∀ q : MvPolynomial (Fin 0) ℝ,
        q = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 ↦ Fin.elim0 i) q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | mul_X _ i _ => exact Fin.elim0 i
    have hconst := hconst_all p
    have hne : MvPolynomial.eval (fun i : Fin 0 ↦ Fin.elim0 i) p ≠ 0 := by
      intro h0
      apply hp
      rw [hconst, h0, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hx : x = fun i : Fin 0 ↦ Fin.elim0 i := Subsingleton.elim _ _
      rwa [hx]
    rw [hempty, measure_empty]
  | d + 1, p, hp => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let S : Set (Fin (d + 1) → ℝ) := {x | MvPolynomial.eval x p = 0}
    let T : Set (ℝ × (Fin d → ℝ)) := e.symm ⁻¹' S
    have hS_meas : MeasurableSet S :=
      (isClosed_eq (continuous_mvPolynomial_eval p) continuous_const).measurableSet
    have hT_meas : MeasurableSet T := e.symm.measurable hS_meas
    have hvol : (volume : Measure (Fin (d + 1) → ℝ)) S = (volume.prod volume) T := by
      have h1 := hmp.measure_preimage hT_meas.nullMeasurableSet
      have hpre : e ⁻¹' T = S := by
        ext x; simp [T]
      rwa [hpre] at h1
    rw [hvol, Measure.prod_apply_symm hT_meas]
    let q : Polynomial (MvPolynomial (Fin d) ℝ) := MvPolynomial.finSuccEquiv ℝ d p
    have hq_ne : q ≠ 0 := by
      intro h0
      exact hp ((MvPolynomial.finSuccEquiv ℝ d).injective (by simpa [q] using h0))
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hS0 : (volume : Measure (Fin d → ℝ))
        {y | MvPolynomial.eval y q.leadingCoeff = 0} = 0 :=
      volume_mvPolynomial_zeroLocus_eq_zero hlc_ne
    have hae : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)),
        (volume : Measure ℝ) ((fun t : ℝ ↦ (t, y)) ⁻¹' T) = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS0] with y hy
      have hy' : MvPolynomial.eval y q.leadingCoeff ≠ 0 := hy
      let qy : Polynomial ℝ := q.map (MvPolynomial.eval y)
      have hqy_ne : qy ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : Polynomial ℝ ↦ r.coeff q.natDegree) h0
        simp only [qy, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        exact hy' hc
      have hslice : ((fun t : ℝ ↦ (t, y)) ⁻¹' T) = {t : ℝ | qy.IsRoot t} := by
        ext t
        have he_symm : e.symm (t, y) = Fin.cons t y := by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
        change MvPolynomial.eval (e.symm (t, y)) p = 0 ↔
          Polynomial.eval t ((MvPolynomial.finSuccEquiv ℝ d p).map (MvPolynomial.eval y)) = 0
        rw [he_symm, eval_map_finSuccEquiv]
      rw [hslice]
      exact (Polynomial.finite_setOfPred_isRoot hqy_ne).measure_zero volume
    rw [lintegral_congr_ae hae, lintegral_zero]

/-- Real-part projection `MvPolynomial (Fin d) ℂ → MvPolynomial (Fin d) ℝ`. -/
private noncomputable def mvPolyRe {d : ℕ} (p : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s).re

/-- Imaginary-part projection `MvPolynomial (Fin d) ℂ → MvPolynomial (Fin d) ℝ`. -/
private noncomputable def mvPolyIm {d : ℕ} (p : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s).im

private theorem eval_mvPolyRe_im {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) p =
      (MvPolynomial.eval x (mvPolyRe p) : ℂ) +
        Complex.I * (MvPolynomial.eval x (mvPolyIm p) : ℂ) := by
  have heval_sum : MvPolynomial.eval (fun i ↦ (x i : ℂ)) p =
      ∑ s ∈ p.support, p.coeff s * ∏ i : Fin d, ((x i : ℂ) ^ s i) := by
    rw [MvPolynomial.eval_eq']
  have hprod_eq : ∀ s : Fin d →₀ ℕ,
      (s.prod fun i e ↦ x i ^ e) = ∏ i : Fin d, x i ^ s i := fun s ↦
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
  have hre : MvPolynomial.eval x (mvPolyRe p) =
      ∑ s ∈ p.support, (p.coeff s).re * ∏ i : Fin d, (x i) ^ s i := by
    simp only [mvPolyRe, map_sum, MvPolynomial.eval_monomial, hprod_eq]
  have him : MvPolynomial.eval x (mvPolyIm p) =
      ∑ s ∈ p.support, (p.coeff s).im * ∏ i : Fin d, (x i) ^ s i := by
    simp only [mvPolyIm, map_sum, MvPolynomial.eval_monomial, hprod_eq]
  rw [heval_sum, hre, him, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hprod : (∏ i : Fin d, (x i : ℂ) ^ s i) = ((∏ i : Fin d, (x i) ^ s i : ℝ) : ℂ) := by
    simp
  rw [hprod, Complex.ofReal_mul, Complex.ofReal_mul]
  have hz : p.coeff s = ((p.coeff s).re : ℂ) + Complex.I * ((p.coeff s).im : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im (p.coeff s)).symm
  conv_lhs => rw [hz]
  ring

/-- If a complex multivariate polynomial `p` in `d` variables does not vanish at every real point,
its real zero locus `{x : Fin d → ℝ | eval (fun i ↦ (x i : ℂ)) p = 0}` has Lebesgue measure zero. -/
theorem volume_mvPolynomial_complex_zeroLocus_eq_zero {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (hne : ∃ x₀ : Fin d → ℝ, MvPolynomial.eval (fun i ↦ (x₀ i : ℂ)) p ≠ 0) :
    (volume : Measure (Fin d → ℝ))
      {x : Fin d → ℝ | MvPolynomial.eval (fun i ↦ (x i : ℂ)) p = 0} = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [eval_mvPolyRe_im] at hx₀
  by_cases hre : mvPolyRe p ≠ 0
  · refine measure_mono_null (fun x hx ↦ ?_) (volume_mvPolynomial_zeroLocus_eq_zero hre)
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [eval_mvPolyRe_im] at hx
    have h := congrArg Complex.re hx
    simpa using h
  · push Not at hre
    have him : mvPolyIm p ≠ 0 := by
      intro h0
      apply hx₀
      simp [hre, h0]
    refine measure_mono_null (fun x hx ↦ ?_) (volume_mvPolynomial_zeroLocus_eq_zero him)
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [eval_mvPolyRe_im] at hx
    have h := congrArg Complex.im hx
    simpa using h

end MvPolyZeroLocus

/-! ### Hermitian Matrix Space and Congruence Determinant -/

section HermitianSpace

/-- The real vector space of `ι × ι` Hermitian complex matrices. -/
def hermitianSubmodule (ι : Type*) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {A : Matrix ι ι ℂ | A.IsHermitian}
  add_mem' := fun ha hb ↦ ha.add hb
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' := fun r _ ha ↦ isHermitian_smul_real ha r

theorem mem_hermitianSubmodule {ι : Type*} {A : Matrix ι ι ℂ} :
    A ∈ hermitianSubmodule ι ↔ A.IsHermitian := by
  rfl

/-- Real-linear isomorphism `Matrix ι ι ℂ ≃ₗ[ℝ] hermitianSubmodule ι × hermitianSubmodule ι`
splitting any matrix into its Hermitian and skew-Hermitian parts `A = X + i Y`. -/
noncomputable def matrixEquivHermProd (ι : Type*) :
    Matrix ι ι ℂ ≃ₗ[ℝ] hermitianSubmodule ι × hermitianSubmodule ι where
  toFun A :=
    (⟨(2⁻¹ : ℂ) • (A + star A), by
        rw [mem_hermitianSubmodule, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose,
          star_smul, star_add, star_star, add_comm]
        simp⟩,
     ⟨(-(Complex.I / 2)) • (A - star A), by
        rw [mem_hermitianSubmodule, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose,
          star_smul, star_sub, star_star, ← neg_sub A (star A), smul_neg]
        simp [neg_div]⟩)
  invFun p := p.1.val + Complex.I • p.2.val
  map_add' A B := by
    ext i j
    · simp only [Prod.fst_add, Submodule.coe_add, Matrix.add_apply, Matrix.smul_apply,
        Matrix.star_apply, smul_eq_mul, star_add]
      ring
    · simp only [Prod.snd_add, Submodule.coe_add, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.star_apply, smul_eq_mul, star_add]
      ring
  map_smul' r A := by
    ext i j
    · simp only [RingHom.id_apply, Prod.smul_fst, Submodule.coe_smul_of_tower, Matrix.smul_apply,
        Matrix.add_apply, Matrix.star_apply, Complex.real_smul, smul_eq_mul, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      ring
    · simp only [RingHom.id_apply, Prod.smul_snd, Submodule.coe_smul_of_tower, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.star_apply, Complex.real_smul, smul_eq_mul, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      ring
  left_inv A := by
    simp only [smul_smul]
    have h1 : Complex.I * -(Complex.I / 2) = (2⁻¹ : ℂ) := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(1 / 2 : ℂ) * hI
    rw [h1, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  right_inv p := by
    have h1 : star p.1.val = p.1.val := p.1.2.eq
    have h2 : star p.2.val = p.2.val := p.2.2.eq
    have hstar : star (p.1.val + Complex.I • p.2.val) = p.1.val - Complex.I • p.2.val := by
      rw [star_add, star_smul, h1, h2, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    ext i j
    · simp only [hstar, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · simp only [hstar, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(p.2.val i j) * hI

/-- The real vector space of `ι × ι` Hermitian matrices has real dimension `|ι|²`. -/
theorem finrank_hermitianSubmodule (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (hermitianSubmodule ι) = Fintype.card ι ^ 2 := by
  classical
  have h1 : Module.finrank ℝ (Matrix ι ι ℂ) =
      Module.finrank ℝ (hermitianSubmodule ι × hermitianSubmodule ι) :=
    (matrixEquivHermProd ι).finrank_eq
  rw [Module.finrank_prod] at h1
  have hmat : Module.finrank ℝ (Matrix ι ι ℂ) = 2 * Fintype.card ι ^ 2 := by
    have hC : Module.finrank ℂ (Matrix ι ι ℂ) = Fintype.card ι ^ 2 := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
    rw [← Module.finrank_mul_finrank ℝ ℂ (Matrix ι ι ℂ), Complex.finrank_real_complex, hC]
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-linear congruence operator `X ↦ M * X * star M` on `hermitianSubmodule ι`. -/
def hermitianCongruence (M : Matrix ι ι ℂ) :
    hermitianSubmodule ι →ₗ[ℝ] hermitianSubmodule ι where
  toFun X := ⟨M * X.val * star M, by
    rw [mem_hermitianSubmodule, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose,
      star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose, X.2.eq]
    exact (Matrix.mul_assoc M X.val (star M)).symm⟩
  map_add' X Y := by
    ext1; simp [mul_add, add_mul]
  map_smul' r X := by
    ext1; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Determinant of `X ↦ M * X` as a `ℂ`-linear endomorphism of `Matrix ι ι ℂ`. -/
private theorem det_mulLeft_matrix (M : Matrix ι ι ℂ) :
    LinearMap.det (LinearMap.mulLeft ℂ M : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) =
      M.det ^ Fintype.card ι := by
  let b : Module.Basis (ι × ι) ℂ (Matrix ι ι ℂ) := Matrix.stdBasis ℂ ι ι
  rw [← LinearMap.det_toMatrix b]
  have hrepr : ∀ (A : Matrix ι ι ℂ) (i j : ι), b.repr A (i, j) = A i j := by
    intro A i j
    simp [b, Matrix.stdBasis]
  have hmat : LinearMap.toMatrix b b (LinearMap.mulLeft ℂ M) =
      Matrix.blockDiagonal (fun _ : ι ↦ M) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, Matrix.blockDiagonal_apply, hrepr]
    rw [Matrix.stdBasis_eq_single, Matrix.mul_apply]
    have hsum : ∑ k : ι, M i₁ k * Matrix.single i₂ j₂ (1 : ℂ) k j₁ =
        if j₁ = j₂ then M i₁ i₂ else 0 := by
      simp only [Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · have hne : ∀ k : ι, ¬(i₂ = k ∧ j₂ = j₁) := fun k h ↦ hj h.2.symm
        simp [hj, hne]
    rw [hsum]
  rw [hmat, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ]

/-- Determinant of `X ↦ X * N` as a `ℂ`-linear endomorphism of `Matrix ι ι ℂ`. -/
private theorem det_mulRight_matrix (N : Matrix ι ι ℂ) :
    LinearMap.det (LinearMap.mulRight ℂ N : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) =
      N.det ^ Fintype.card ι := by
  let tr : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι ι ℂ := Matrix.transposeLinearEquiv ι ι ℂ ℂ
  have hconj : (LinearMap.mulRight ℂ N : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) =
      tr.symm.toLinearMap.comp ((LinearMap.mulLeft ℂ Nᵀ).comp tr.toLinearMap) := by
    ext X i j
    have h := congrFun (congrFun (Matrix.transpose_mul X N) j) i
    simpa [tr, Matrix.transpose_apply] using h
  rw [hconj]
  have hdet := LinearMap.det_conj (LinearMap.mulLeft ℂ Nᵀ) tr.symm
  simpa [LinearEquiv.symm_symm, det_mulLeft_matrix, Matrix.det_transpose] using hdet

/-- The real determinant of the Hermitian congruence map `X ↦ M * X * star M` on
`hermitianSubmodule ι` equals `‖M.det‖ ^ (2 * Fintype.card ι)`. -/
theorem det_congruence_hermitian (M : Matrix ι ι ℂ) :
    LinearMap.det (hermitianCongruence M) = ‖M.det‖ ^ (2 * Fintype.card ι) := by
  let d := Module.finrank ℝ (hermitianSubmodule ι)
  let b : Module.Basis (Fin d) ℝ (hermitianSubmodule ι) :=
    Module.finBasis ℝ (hermitianSubmodule ι)
  let v : Fin d → Matrix ι ι ℂ := fun k ↦ (b k).val
  have hcoe_sum : ∀ (f : Fin d → ℝ),
      (∑ k : Fin d, f k • b k : hermitianSubmodule ι).val = ∑ k : Fin d, (f k : ℂ) • (b k).val := by
    intro f
    simp
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let x : hermitianSubmodule ι := ∑ k, (c k).re • b k
    let y : hermitianSubmodule ι := ∑ k, (c k).im • b k
    have hxy : x.val + Complex.I • y.val = 0 := by
      rw [hcoe_sum, hcoe_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      convert hc using 2 with k
      rw [smul_smul, ← add_smul]
      congr 1
      simpa [mul_comm] using Complex.re_add_im (c k)
    have hzero : (matrixEquivHermProd ι).symm (x, y) = 0 := hxy
    have hpair : (x, y) = 0 := (matrixEquivHermProd ι).symm.injective (by simpa using hzero)
    have hx0 : x = 0 := congrArg Prod.fst hpair
    have hy0 : y = 0 := congrArg Prod.snd hpair
    intro k
    have hre : (c k).re = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hx0 k
    have him : (c k).im = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hy0 k
    exact Complex.ext hre him
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro A _
    obtain ⟨⟨x, y⟩, hxy⟩ : ∃ p, (matrixEquivHermProd ι).symm p = A :=
      ⟨matrixEquivHermProd ι A, (matrixEquivHermProd ι).left_inv A⟩
    rw [← hxy]
    change x.val + Complex.I • y.val ∈ Submodule.span ℂ (Set.range v)
    have hmem : ∀ z : hermitianSubmodule ι, z.val ∈ Submodule.span ℂ (Set.range v) := by
      intro z
      have hz := congrArg Subtype.val (b.sum_repr z)
      rw [← hz, hcoe_sum]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨k, rfl⟩
    exact Submodule.add_mem _ (hmem x) (Submodule.smul_mem _ _ (hmem y))
  let bC : Module.Basis (Fin d) ℂ (Matrix ι ι ℂ) := Module.Basis.mk hli hspan
  let L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    (LinearMap.mulLeft ℂ M).comp (LinearMap.mulRight ℂ (star M))
  have hmat : LinearMap.toMatrix bC bC L =
      (LinearMap.toMatrix b b (hermitianCongruence M)).map Complex.ofRealHom := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    have hLj : L (bC j) = (hermitianCongruence M (b j)).val := by
      simp [L, bC, v, hermitianCongruence, Matrix.mul_assoc]
    rw [hLj]
    have hval : (hermitianCongruence M (b j)).val =
        ∑ k : Fin d, ((b.repr (hermitianCongruence M (b j)) k : ℝ) : ℂ) • bC k := by
      have hz := congrArg Subtype.val (b.sum_repr (hermitianCongruence M (b j)))
      rw [← hz, hcoe_sum]
      simp [bC, v]
    rw [hval, map_sum]
    have hfs : ∀ (s : Finset (Fin d)) (g : Fin d → (Fin d →₀ ℂ)),
        (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ _ => simp
    rw [hfs]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdetC : ((LinearMap.det (hermitianCongruence M) : ℝ) : ℂ) = LinearMap.det L := by
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix bC, hmat]
    change Complex.ofRealHom _ = _
    rw [RingHom.map_det Complex.ofRealHom]
    rfl
  have hdetL : LinearMap.det L = ((‖M.det‖ ^ (2 * Fintype.card ι) : ℝ) : ℂ) := by
    rw [LinearMap.det_comp, det_mulLeft_matrix, det_mulRight_matrix,
      Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, ← mul_pow,
      Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← pow_mul, mul_comm 2]
  exact Complex.ofReal_injective (hdetC.trans hdetL)

end HermitianSpace

/-! ### Toyama's Theorem: Cayley Pullback of Haar Measure on `U(N)` -/

section ToyamaHaar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The open subset of `hermitianSubmodule ι` where `1 + V * cayley h` is invertible. -/
private def cayleyMobiusDom (V : Matrix.unitaryGroup ι ℂ) : Set (hermitianSubmodule ι) :=
  {h | IsUnit (1 + (V : Matrix ι ι ℂ) * Matrix.cayley h.val).det}

/-- The Cayley Möbius transformation `h ↦ invCayley (V * cayley h)` on `hermitianSubmodule ι`,
extended by `0` outside `cayleyMobiusDom V`. -/
private noncomputable def cayleyMobius (V : Matrix.unitaryGroup ι ℂ)
    (h : hermitianSubmodule ι) : hermitianSubmodule ι :=
  let _ := Classical.dec (h ∈ cayleyMobiusDom V)
  if hd : h ∈ cayleyMobiusDom V then
    ⟨invCayley ((V : Matrix ι ι ℂ) * Matrix.cayley h.val), by
      have hherm0 : h.val.IsHermitian := h.2
      have hmul : ((V * cayleyUnitary hherm0 : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
          (V : Matrix ι ι ℂ) * Matrix.cayley h.val := by
        rw [Submonoid.coe_mul, coe_cayleyUnitary hherm0]
      have hdet' : IsUnit (1 + ((V * cayleyUnitary hherm0 : Matrix.unitaryGroup ι ℂ) :
          Matrix ι ι ℂ)).det := by
        rw [hmul]; exact hd
      have hherm := isHermitian_invCayley (V * cayleyUnitary hherm0) hdet'
      rw [hmul] at hherm
      exact hherm⟩
  else 0

private theorem isOpen_cayleyMobiusDom (V : Matrix.unitaryGroup ι ℂ) :
    IsOpen (cayleyMobiusDom V) := by
  have hcont_cayley : Continuous (fun h : hermitianSubmodule ι ↦ Matrix.cayley h.val) := by
    have h1 : Continuous (fun h : hermitianSubmodule ι ↦ 1 + Complex.I • h.val) :=
      continuous_const.add (continuous_subtype_val.const_smul Complex.I)
    have h2 : Continuous (fun h : hermitianSubmodule ι ↦ (1 - Complex.I • h.val)⁻¹) := by
      have hsub : Continuous (fun h : hermitianSubmodule ι ↦ 1 - Complex.I • h.val) :=
        continuous_const.sub (continuous_subtype_val.const_smul Complex.I)
      have hdet_ne : ∀ h : hermitianSubmodule ι, (1 - Complex.I • h.val).det ≠ 0 :=
        fun h ↦ (h.2.isUnit_det_one_sub_I_smul).ne_zero
      have hinv : Continuous (fun h : hermitianSubmodule ι ↦
          ((1 - Complex.I • h.val).det)⁻¹ • (1 - Complex.I • h.val).adjugate) :=
        (hsub.matrix_det.inv₀ hdet_ne).smul hsub.matrix_adjugate
      refine hinv.congr fun h ↦ ?_
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (h1.mul h2).congr fun h ↦ (Matrix.cayley_def h.val).symm
  have hcont : Continuous (fun h : hermitianSubmodule ι ↦
      (1 + (V : Matrix ι ι ℂ) * Matrix.cayley h.val).det) :=
    (continuous_const.add (continuous_const.mul hcont_cayley)).matrix_det
  simpa [cayleyMobiusDom, isUnit_iff_ne_zero] using isOpen_ne.preimage hcont

/-- The singular set `(cayleyMobiusDom V)ᶜ` has `addHaar` measure zero in `hermitianSubmodule ι`. -/
private theorem addHaar_compl_cayleyMobiusDom_eq_zero (V : Matrix.unitaryGroup ι ℂ)
    (μ : Measure (hermitianSubmodule ι)) [μ.IsAddHaarMeasure] :
    μ (cayleyMobiusDom V)ᶜ = 0 := by
  let d := Module.finrank ℝ (hermitianSubmodule ι)
  let b : Module.Basis (Fin d) ℝ (hermitianSubmodule ι) := Module.finBasis ℝ (hermitianSubmodule ι)
  let A_poly : Matrix ι ι (MvPolynomial (Fin d) ℂ) :=
    Matrix.of fun i j ↦
      MvPolynomial.C ((1 + (V : Matrix ι ι ℂ)) i j) +
        ∑ k : Fin d, MvPolynomial.C ((Complex.I • (((V : Matrix ι ι ℂ) - 1) * (b k).val)) i j) *
          MvPolynomial.X k
  have hA_eval : ∀ h : hermitianSubmodule ι,
      A_poly.map (MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ))) =
        (1 + (V : Matrix ι ι ℂ)) + Complex.I • (((V : Matrix ι ι ℂ) - 1) * h.val) := by
    intro h
    ext i j
    simp only [A_poly, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    have hrepr : h.val = ∑ k : Fin d, (b.repr h k : ℂ) • (b k).val := by
      have hz := congrArg Subtype.val (b.sum_repr h)
      have hmap := map_sum (hermitianSubmodule ι).subtype
        (fun k : Fin d ↦ b.repr h k • b k) Finset.univ
      rw [← hz]
      simpa [Complex.real_smul] using hmap
    rw [hrepr, Matrix.mul_sum, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdet_iff : ∀ h : hermitianSubmodule ι,
      h ∉ cayleyMobiusDom V ↔
        MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)) A_poly.det = 0 := by
    intro h
    have hmul : (1 + (V : Matrix ι ι ℂ) * Matrix.cayley h.val) * (1 - Complex.I • h.val) =
        (1 + (V : Matrix ι ι ℂ)) + Complex.I • (((V : Matrix ι ι ℂ) - 1) * h.val) := by
      rw [add_mul, one_mul, Matrix.mul_assoc, Matrix.cayley_def, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ h.2.isUnit_det_one_sub_I_smul, Matrix.mul_one, mul_add, mul_one,
        Matrix.mul_smul, sub_mul, one_mul, smul_sub]
      abel
    have hdet_eq : MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)) A_poly.det =
        (1 + (V : Matrix ι ι ℂ) * Matrix.cayley h.val).det * (1 - Complex.I • h.val).det := by
      rw [RingHom.map_det (MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)))]
      change (A_poly.map (MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)))).det = _
      rw [hA_eval h, ← hmul, Matrix.det_mul]
    rw [cayleyMobiusDom, Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not, hdet_eq, mul_eq_zero]
    simp [h.2.isUnit_det_one_sub_I_smul.ne_zero]
  have hne : ∃ x₀ : Fin d → ℝ,
      MvPolynomial.eval (fun k ↦ (x₀ k : ℂ)) A_poly.det ≠ 0 := by
    by_contra h_all
    push Not at h_all
    let P : Polynomial ℂ :=
      (Matrix.of fun i j ↦
        Polynomial.C ((1 + (V : Matrix ι ι ℂ)) i j) +
          Polynomial.C (((V : Matrix ι ι ℂ) - 1) i j) * Polynomial.X).det
    have hP_eval : ∀ z : ℂ, P.eval z =
        ((1 + (V : Matrix ι ι ℂ)) + z • ((V : Matrix ι ι ℂ) - 1)).det := by
      intro z
      change Polynomial.evalRingHom z P = _
      rw [RingHom.map_det (Polynomial.evalRingHom z)]
      congr 1
      ext i j
      simp [mul_comm]
    have hroots : ∀ t : ℝ, P.IsRoot (Complex.I * t) := by
      intro t
      rw [Polynomial.IsRoot, hP_eval]
      let ht : hermitianSubmodule ι := ⟨(t : ℂ) • (1 : Matrix ι ι ℂ),
        isHermitian_smul_real Matrix.isHermitian_one t⟩
      have h0 := h_all (b.repr ht)
      have h1 : MvPolynomial.eval (fun k ↦ (b.repr ht k : ℂ)) A_poly.det =
          ((1 + (V : Matrix ι ι ℂ)) + Complex.I • (((V : Matrix ι ι ℂ) - 1) * ht.val)).det := by
        rw [RingHom.map_det (MvPolynomial.eval (fun k ↦ (b.repr ht k : ℂ)))]
        change (A_poly.map (MvPolynomial.eval (fun k ↦ (b.repr ht k : ℂ)))).det = _
        rw [hA_eval ht]
      rw [h1] at h0
      have h2 : Complex.I • (((V : Matrix ι ι ℂ) - 1) * ht.val) =
          (Complex.I * (t : ℂ)) • ((V : Matrix ι ι ℂ) - 1) := by
        change Complex.I • (((V : Matrix ι ι ℂ) - 1) * ((t : ℂ) • (1 : Matrix ι ι ℂ))) = _
        rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]
      rwa [h2] at h0
    have hinf : Set.Infinite {z : ℂ | P.IsRoot z} := by
      refine Set.Infinite.mono (s := Set.range (fun t : ℝ ↦ Complex.I * (t : ℂ))) ?_ ?_
      · rintro _ ⟨t, rfl⟩; exact hroots t
      · refine Set.infinite_range_of_injective fun t₁ t₂ h ↦ ?_
        have h' := mul_left_cancel₀ Complex.I_ne_zero h
        exact Complex.ofReal_injective h'
    have hP0 : P = 0 := by
      by_contra hneP
      exact hinf (Polynomial.finite_setOfPred_isRoot hneP)
    have hneg1 := hP_eval (-1)
    rw [hP0, Polynomial.eval_zero] at hneg1
    have htwo : (1 + (V : Matrix ι ι ℂ)) + (-1 : ℂ) • ((V : Matrix ι ι ℂ) - 1) =
        (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j; simp; ring
    rw [htwo, Matrix.det_smul, Matrix.det_one, mul_one] at hneg1
    exact pow_ne_zero _ (by norm_num) hneg1.symm
  have hvol0 : (volume : Measure (Fin d → ℝ))
      {x : Fin d → ℝ | MvPolynomial.eval (fun k ↦ (x k : ℂ)) A_poly.det = 0} = 0 :=
    volume_mvPolynomial_complex_zeroLocus_eq_zero A_poly.det hne
  let e : hermitianSubmodule ι ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  have he_meas : Measurable e := e.continuous.measurable
  have hinv_map : (μ.map e).IsAddLeftInvariant := by
    refine ⟨fun y ↦ ?_⟩
    have hcomp : (fun x ↦ y + x) ∘ e = e ∘ (fun h ↦ e.symm y + h) := by
      ext h; simp
    rw [Measure.map_map (continuous_const_add y).measurable he_meas, hcomp,
      ← Measure.map_map he_meas (continuous_const_add (e.symm y)).measurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
  have hfin_map : IsFiniteMeasureOnCompacts (μ.map e) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply he_meas hK.measurableSet]
    have hpre : e ⁻¹' K = e.symm '' K := by
      ext x
      exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (by simpa using hy)⟩
    rw [hpre]
    exact (hK.image e.symm.continuous).measure_lt_top
  have hsmul : μ.map e = Measure.addHaarScalarFactor (μ.map e) volume • volume :=
    Measure.isAddLeftInvariant_eq_smul (μ.map e) volume
  have hset : (cayleyMobiusDom V)ᶜ =
      e ⁻¹' {x : Fin d → ℝ | MvPolynomial.eval (fun k ↦ (x k : ℂ)) A_poly.det = 0} := by
    ext h
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, hdet_iff]
    rfl
  have hmeas_zero : MeasurableSet
      {x : Fin d → ℝ | MvPolynomial.eval (fun k ↦ (x k : ℂ)) A_poly.det = 0} := by
    have hcont : Continuous (fun x : Fin d → ℝ ↦
        MvPolynomial.eval (fun k ↦ (x k : ℂ)) A_poly.det) := by
      have hre := continuous_mvPolynomial_eval (mvPolyRe A_poly.det)
      have him := continuous_mvPolynomial_eval (mvPolyIm A_poly.det)
      refine ((Complex.continuous_ofReal.comp hre).add
        ((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp him))).congr
          fun x ↦ (eval_mvPolyRe_im A_poly.det x).symm
    exact (isClosed_eq hcont continuous_const).measurableSet
  rw [hset, ← Measure.map_apply he_meas hmeas_zero, hsmul, smul_apply, hvol0, smul_zero]

private theorem val_cayleyMobius {V : Matrix.unitaryGroup ι ℂ} {h : hermitianSubmodule ι}
    (hh : h ∈ cayleyMobiusDom V) :
    (cayleyMobius V h).val = invCayley ((V : Matrix ι ι ℂ) * Matrix.cayley h.val) := by
  dsimp only [cayleyMobius]
  split_ifs
  rfl

private theorem cayleyMobius_invol {V : Matrix.unitaryGroup ι ℂ} {h : hermitianSubmodule ι}
    (hh : h ∈ cayleyMobiusDom V) :
    cayleyMobius V h ∈ cayleyMobiusDom V⁻¹ ∧ cayleyMobius V⁻¹ (cayleyMobius V h) = h := by
  have hval : (cayleyMobius V h).val = invCayley ((V : Matrix ι ι ℂ) * Matrix.cayley h.val) :=
    val_cayleyMobius hh
  have hcay : Matrix.cayley (cayleyMobius V h).val = (V : Matrix ι ι ℂ) * Matrix.cayley h.val := by
    rw [hval, cayley_invCayley hh]
  have hmul : ((V⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
      Matrix.cayley (cayleyMobius V h).val = Matrix.cayley h.val := by
    rw [hcay, ← Matrix.mul_assoc]
    have hVi : ((V⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ) = 1 := by
      simp
    rw [hVi, Matrix.one_mul]
  have hdom' : cayleyMobius V h ∈ cayleyMobiusDom V⁻¹ := by
    rw [cayleyMobiusDom, Set.mem_ofPred_eq, hmul]
    exact isUnit_det_one_add_cayley h.2
  refine ⟨hdom', ?_⟩
  ext1
  rw [val_cayleyMobius hdom', hmul]
  exact invCayley_cayley h.2

private theorem cayleyMobius_injOn (V : Matrix.unitaryGroup ι ℂ) :
    Set.InjOn (cayleyMobius V) (cayleyMobiusDom V) := by
  intro h₁ hh₁ h₂ hh₂ heq
  have h1 := (cayleyMobius_invol hh₁).2
  have h2 := (cayleyMobius_invol hh₂).2
  rw [← h1, ← h2, heq]

private theorem cayleyMobius_image (V : Matrix.unitaryGroup ι ℂ) :
    cayleyMobius V '' cayleyMobiusDom V = cayleyMobiusDom V⁻¹ := by
  ext h'
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (cayleyMobius_invol hh).1
  · intro hh'
    have hVinv : (V⁻¹)⁻¹ = V := inv_inv V
    have hmem := (cayleyMobius_invol hh').1
    rw [hVinv] at hmem
    have hback := (cayleyMobius_invol hh').2
    rw [hVinv] at hback
    exact ⟨cayleyMobius V⁻¹ h', hmem, hback⟩

open scoped Matrix.Norms.L2Operator in
/-- Fréchet derivative of `cayleyMobius V` at `h ∈ cayleyMobiusDom V`, expressed as a real
congruence `X ↦ M * X * star M` whose determinant equals
`((1 + (T_V h)²).det.re / (1 + h²).det.re)^N`. -/
private theorem hasFDerivWithinAt_cayleyMobius (V : Matrix.unitaryGroup ι ℂ)
    {h : hermitianSubmodule ι} (hh : h ∈ cayleyMobiusDom V) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
    ∃ M : Matrix ι ι ℂ,
      HasFDerivWithinAt (cayleyMobius V)
        (hermitianCongruence M).toContinuousLinearMap (cayleyMobiusDom V) h ∧
      |(hermitianCongruence M).toContinuousLinearMap.det| =
        ((1 + (cayleyMobius V h).val ^ 2).det.re / (1 + h.val ^ 2).det.re) ^ Fintype.card ι := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  let uMat : Matrix ι ι ℂ := 1 - Complex.I • h.val
  have hu_det : IsUnit uMat.det := h.2.isUnit_det_one_sub_I_smul
  let u : (Matrix ι ι ℂ)ˣ := (Matrix.isUnit_iff_isUnit_det uMat).mpr hu_det |>.unit
  have hu_val : (u : Matrix ι ι ℂ) = uMat := IsUnit.unit_spec _
  have hu_inv : ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = uMat⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hu_val]; exact u.mul_inv
  let wMat : Matrix ι ι ℂ := 1 + (V : Matrix ι ι ℂ) * Matrix.cayley h.val
  have hw_det : IsUnit wMat.det := hh
  let w : (Matrix ι ι ℂ)ˣ := (Matrix.isUnit_iff_isUnit_det wMat).mpr hw_det |>.unit
  have hw_val : (w : Matrix ι ι ℂ) = wMat := IsUnit.unit_spec _
  have hw_inv : ((w⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = wMat⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hw_val]; exact w.mul_inv
  let M : Matrix ι ι ℂ := (2 : ℂ) • (wMat⁻¹ * (V : Matrix ι ι ℂ) * uMat⁻¹)
  refine ⟨M, ?_, ?_⟩
  · -- Compute ambient Fréchet derivative over `ℂ` without `NormedSpace ℝ` diamonds.
    let g₁ : Matrix ι ι ℂ → Matrix ι ι ℂ := fun A ↦ 1 - Complex.I • A
    have hg₁ := (hasFDerivAt_const (𝕜 := ℂ) (1 : Matrix ι ι ℂ) h.val).sub
      ((hasFDerivAt_id (𝕜 := ℂ) h.val).const_smul Complex.I)
    have hinv₁ := hasFDerivAt_ringInverse (𝕜 := ℂ) u
    have hinv₁' : HasFDerivAt (Ring.inverse : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (-ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ) (u⁻¹ : (Matrix ι ι ℂ)ˣ)
          (u⁻¹ : (Matrix ι ι ℂ)ˣ)) (g₁ h.val) := by
      have hg1_at : g₁ h.val = (u : Matrix ι ι ℂ) := hu_val.symm
      rw [hg1_at]
      exact hinv₁
    have hφ_comp := hinv₁'.comp h.val hg₁
    let φ : Matrix ι ι ℂ → Matrix ι ι ℂ := fun A ↦ -1 + (2 : ℂ) • Ring.inverse (g₁ A)
    have hφ := (hasFDerivAt_const (𝕜 := ℂ) (-1 : Matrix ι ι ℂ) h.val).add
      (hφ_comp.const_smul (2 : ℂ))
    have hφ_at : φ h.val = Matrix.cayley h.val := by
      have hri : Ring.inverse uMat = uMat⁻¹ := by
        rw [← hu_val, Ring.inverse_unit]
        exact hu_inv
      change -1 + (2 : ℂ) • Ring.inverse uMat = Matrix.cayley h.val
      rw [hri, Matrix.cayley_def]
      calc -1 + (2 : ℂ) • uMat⁻¹
          = -(uMat * uMat⁻¹) + (2 : ℂ) • uMat⁻¹ := by
            rw [Matrix.mul_nonsing_inv uMat hu_det]
        _ = (-uMat + (2 : ℂ) • 1) * uMat⁻¹ := by
            rw [add_mul, neg_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = (1 + Complex.I • h.val) * uMat⁻¹ := by
            congr 1; simp only [uMat]; ext i j; simp; ring
    let g₂ : Matrix ι ι ℂ → Matrix ι ι ℂ := fun U ↦ 1 + (V : Matrix ι ι ℂ) * U
    let L₂ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
      (LinearMap.mulLeft ℂ (V : Matrix ι ι ℂ)).toContinuousLinearMap
    have hg₂ := (hasFDerivAt_const (𝕜 := ℂ) (1 : Matrix ι ι ℂ) (φ h.val)).add
      (L₂.hasFDerivAt (x := φ h.val))
    have hinv₂ := hasFDerivAt_ringInverse (𝕜 := ℂ) w
    have hinv₂' : HasFDerivAt (Ring.inverse : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (-ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ) (w⁻¹ : (Matrix ι ι ℂ)ˣ)
          (w⁻¹ : (Matrix ι ι ℂ)ˣ)) (g₂ (φ h.val)) := by
      have hg2_at : g₂ (φ h.val) = (w : Matrix ι ι ℂ) := by
        rw [hw_val]; simp [g₂, hφ_at, wMat]
      rw [hg2_at]
      exact hinv₂
    let ψ : Matrix ι ι ℂ → Matrix ι ι ℂ := fun U ↦
      Complex.I • (-1 + (2 : ℂ) • Ring.inverse (g₂ U))
    have hψ := ((hasFDerivAt_const (𝕜 := ℂ) (-1 : Matrix ι ι ℂ) (φ h.val)).add
      ((hinv₂'.comp (φ h.val) hg₂).const_smul (2 : ℂ))).const_smul Complex.I
    have hcomp := hψ.comp h.val hφ
    -- Pointwise agreement `ψ (φ x.val) = (cayleyMobius V x).val` near `h`.
    have heq_ev : (fun x : hermitianSubmodule ι ↦ (cayleyMobius V x).val) =ᶠ[nhds h]
        fun x : hermitianSubmodule ι ↦ ψ (φ x.val) := by
      filter_upwards [(isOpen_cayleyMobiusDom V).mem_nhds hh] with x hx
      have hux_det : IsUnit (1 - Complex.I • x.val).det := x.2.isUnit_det_one_sub_I_smul
      have hux_ri : Ring.inverse (1 - Complex.I • x.val) = (1 - Complex.I • x.val)⁻¹ := by
        let ux := ((Matrix.isUnit_iff_isUnit_det _).mpr hux_det).unit
        have h1 : (ux : Matrix ι ι ℂ) = 1 - Complex.I • x.val := IsUnit.unit_spec _
        rw [← h1, Ring.inverse_unit]
        symm
        apply Matrix.inv_eq_right_inv
        exact ux.mul_inv
      have hφx : φ x.val = Matrix.cayley x.val := by
        change -1 + (2 : ℂ) • Ring.inverse (1 - Complex.I • x.val) = Matrix.cayley x.val
        rw [hux_ri, Matrix.cayley_def]
        calc -1 + (2 : ℂ) • (1 - Complex.I • x.val)⁻¹
            = -((1 - Complex.I • x.val) * (1 - Complex.I • x.val)⁻¹) +
                (2 : ℂ) • (1 - Complex.I • x.val)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hux_det]
          _ = (-(1 - Complex.I • x.val) + (2 : ℂ) • 1) * (1 - Complex.I • x.val)⁻¹ := by
              rw [add_mul, neg_mul, Matrix.smul_mul, Matrix.one_mul]
          _ = (1 + Complex.I • x.val) * (1 - Complex.I • x.val)⁻¹ := by
              congr 1; ext i j; simp; ring
      have hwx_det : IsUnit (1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val).det := hx
      have hwx_ri : Ring.inverse (1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val) =
          (1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val)⁻¹ := by
        let wx := ((Matrix.isUnit_iff_isUnit_det _).mpr hwx_det).unit
        have h1 : (wx : Matrix ι ι ℂ) = 1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val :=
          IsUnit.unit_spec _
        rw [← h1, Ring.inverse_unit]
        symm
        apply Matrix.inv_eq_right_inv
        exact wx.mul_inv
      have hmob_x : (cayleyMobius V x).val =
          invCayley ((V : Matrix ι ι ℂ) * Matrix.cayley x.val) := by
        dsimp only [cayleyMobius]
        split_ifs
        rfl
      rw [hmob_x, invCayley_eq]
      change Complex.I • ((1 - (V : Matrix ι ι ℂ) * Matrix.cayley x.val) *
            (1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val)⁻¹) =
          Complex.I • (-1 + (2 : ℂ) • Ring.inverse (1 + (V : Matrix ι ι ℂ) * φ x.val))
      rw [hφx, hwx_ri]
      congr 1
      calc (1 - (V : Matrix ι ι ℂ) * Matrix.cayley x.val) *
              (1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val)⁻¹
          = (-(1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val) + (2 : ℂ) • 1) *
              (1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val)⁻¹ := by
            congr 1; ext i j; simp; ring
        _ = -((1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val) *
              (1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val)⁻¹) +
              (2 : ℂ) • (1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val)⁻¹ := by
            rw [add_mul, neg_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = -1 + (2 : ℂ) • (1 + (V : Matrix ι ι ℂ) * Matrix.cayley x.val)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hwx_det]
    have hstarM : star M = (2 : ℂ) • (uMat⁻¹ * wMat⁻¹) := by
      have hstarU' : star ((V : Matrix ι ι ℂ) * Matrix.cayley h.val) *
          ((V : Matrix ι ι ℂ) * Matrix.cayley h.val) = 1 := by
        have hherm0 : h.val.IsHermitian := h.2
        have hmulU : ((V * cayleyUnitary hherm0 : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
            (V : Matrix ι ι ℂ) * Matrix.cayley h.val := by
          rw [Submonoid.coe_mul, coe_cayleyUnitary hherm0]
        have hs := Matrix.UnitaryGroup.star_mul_self (V * cayleyUnitary hherm0)
        rwa [hmulU] at hs
      have hstar_w_inv : star (wMat⁻¹) = ((V : Matrix ι ι ℂ) * Matrix.cayley h.val) * wMat⁻¹ := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
          ← Matrix.star_eq_conjTranspose]
        apply Matrix.inv_eq_right_inv
        have h1 : star wMat = star ((V : Matrix ι ι ℂ) * Matrix.cayley h.val) * wMat := by
          simp only [wMat, star_add, star_one, mul_add, mul_one, hstarU', add_comm]
        have hcomm_w : wMat * ((V : Matrix ι ι ℂ) * Matrix.cayley h.val) =
            ((V : Matrix ι ι ℂ) * Matrix.cayley h.val) * wMat := by
          simp only [wMat, add_mul, mul_add, one_mul, mul_one]
        rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc wMat, hcomm_w, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hw_det, Matrix.mul_one, hstarU']
      have hstar_u_inv : star (uMat⁻¹) = (1 + Complex.I • h.val)⁻¹ := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
          ← Matrix.star_eq_conjTranspose]
        congr 1
        simp only [uMat, star_sub, star_one, star_smul, Complex.star_def, Complex.conj_I,
          Matrix.star_eq_conjTranspose, h.2.eq, neg_smul, sub_neg_eq_add]
      have h1plus_det : IsUnit (1 + Complex.I • h.val).det := by
        have hstar_u : star uMat = 1 + Complex.I • h.val := by
          simp only [uMat, star_sub, star_one, star_smul, Complex.star_def, Complex.conj_I,
            Matrix.star_eq_conjTranspose, h.2.eq, neg_smul, sub_neg_eq_add]
        rw [← hstar_u, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
        exact hu_det.map (starRingEnd ℂ)
      have hstarV : star (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ) = 1 :=
        Matrix.UnitaryGroup.star_mul_self V
      simp only [M, star_smul, star_mul, hstar_u_inv, hstar_w_inv]
      have h2star : star (2 : ℂ) = (2 : ℂ) := by simp
      rw [h2star]
      congr 1
      calc (1 + Complex.I • h.val)⁻¹ * (star (V : Matrix ι ι ℂ) *
              ((V : Matrix ι ι ℂ) * Matrix.cayley h.val * wMat⁻¹))
          = (1 + Complex.I • h.val)⁻¹ * (star (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)) *
              (Matrix.cayley h.val * wMat⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (1 + Complex.I • h.val)⁻¹ * (1 + Complex.I • h.val) * uMat⁻¹ * wMat⁻¹ := by
            rw [hstarV, Matrix.mul_one, Matrix.cayley_def]; simp only [uMat, Matrix.mul_assoc]
        _ = uMat⁻¹ * wMat⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ h1plus_det, Matrix.one_mul]
    have hderiv_apply : ∀ X : hermitianSubmodule ι,
        ((Complex.I • (0 + (2 : ℂ) • ((-ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ)
          (w⁻¹ : (Matrix ι ι ℂ)ˣ) (w⁻¹ : (Matrix ι ι ℂ)ˣ)).comp (0 + L₂)))).comp
          (0 + (2 : ℂ) • ((-ContinuousLinearMap.mulLeftRight ℂ (Matrix ι ι ℂ)
            (u⁻¹ : (Matrix ι ι ℂ)ˣ) (u⁻¹ : (Matrix ι ι ℂ)ˣ)).comp
              (0 - Complex.I • ContinuousLinearMap.id ℂ (Matrix ι ι ℂ))))) X.val =
          (hermitianCongruence M X).val := by
      intro X
      ext i j
      simp only [L₂, zero_add, zero_sub, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
        FunLike.coe_neg, ContinuousLinearMap.id_apply, ContinuousLinearMap.mulLeftRight_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply, Pi.smul_apply, Pi.neg_apply,
        hu_inv, hw_inv, hermitianCongruence, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hstarM]
      simp only [M, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination
        -4 * (wMat⁻¹ * ((V : Matrix ι ι ℂ) * (uMat⁻¹ * (X.val * (uMat⁻¹ * wMat⁻¹))))) i j * hI
    have hsub : HasFDerivAt (cayleyMobius V)
        (hermitianCongruence M).toContinuousLinearMap h := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hcomp_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp hcomp
      have hval_tendsto : Filter.Tendsto (fun y : hermitianSubmodule ι ↦ y.val)
          (nhds 0) (nhds 0) :=
        continuous_subtype_val.tendsto 0
      have hcomp_y := hcomp_o.comp_tendsto hval_tendsto
      have hev0 : (fun y : hermitianSubmodule ι ↦ (cayleyMobius V (h + y)).val) =ᶠ[nhds 0]
          fun y : hermitianSubmodule ι ↦ ψ (φ (h.val + y.val)) := by
        have hadd_tendsto : Filter.Tendsto (fun y : hermitianSubmodule ι ↦ h + y)
            (nhds 0) (nhds h) := by
          simpa using (continuous_const_add h).tendsto 0
        exact heq_ev.comp_tendsto hadd_tendsto
      have hev_h : (cayleyMobius V h).val = ψ (φ h.val) := heq_ev.self_of_nhds
      rw [Asymptotics.isLittleO_iff] at hcomp_y ⊢
      intro c hc
      filter_upwards [hcomp_y hc, hev0] with y hy hy_eq
      change ‖(cayleyMobius V (h + y)).val - (cayleyMobius V h).val -
          (hermitianCongruence M y).val‖ ≤ c * ‖y.val‖
      rw [hy_eq, hev_h, ← hderiv_apply y]
      exact hy
    exact hsub.hasFDerivWithinAt
  · have hdetM := det_congruence_hermitian M
    change |LinearMap.det (hermitianCongruence M)| = _
    rw [hdetM, abs_of_nonneg (by positivity)]
    have h1 : (2 : ℂ) • wMat⁻¹ = 1 - Complex.I • (cayleyMobius V h).val := by
      have hval : (cayleyMobius V h).val =
          invCayley ((V : Matrix ι ι ℂ) * Matrix.cayley h.val) :=
        val_cayleyMobius hh
      rw [hval, invCayley_eq, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
      calc (2 : ℂ) • wMat⁻¹
          = ((2 : ℂ) • (1 : Matrix ι ι ℂ)) * wMat⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (wMat + (1 - (V : Matrix ι ι ℂ) * Matrix.cayley h.val)) * wMat⁻¹ := by
            congr 1; simp only [wMat]; ext i j; simp; ring
        _ = wMat * wMat⁻¹ + (1 - (V : Matrix ι ι ℂ) * Matrix.cayley h.val) * wMat⁻¹ := by
            rw [add_mul]
        _ = 1 + (1 - (V : Matrix ι ι ℂ) * Matrix.cayley h.val) * wMat⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hw_det]
    have hM_eq : M = (1 - Complex.I • (cayleyMobius V h).val) * (V : Matrix ι ι ℂ) * uMat⁻¹ := by
      simp only [M, ← Matrix.smul_mul, h1]
    have hnormV : ‖(V : Matrix ι ι ℂ).det‖ = 1 := by
      have hV1 : (V : Matrix ι ι ℂ) * star (V : Matrix ι ι ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp V.2
      have hd := congrArg Matrix.det hV1
      rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at hd
      have hsq : ‖(V : Matrix ι ι ℂ).det‖ ^ 2 = 1 := by
        exact_mod_cast congrArg Complex.re hd
      nlinarith [norm_nonneg (V : Matrix ι ι ℂ).det]
    have hnorm_inv : ‖uMat⁻¹.det‖ = ‖uMat.det‖⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]
    have hsqM : ‖M.det‖ ^ 2 =
        (1 + (cayleyMobius V h).val ^ 2).det.re / (1 + h.val ^ 2).det.re := by
      rw [hM_eq, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, hnormV, mul_one, hnorm_inv,
        mul_pow, inv_pow, ← div_eq_mul_inv]
      have hnum : ‖(1 - Complex.I • (cayleyMobius V h).val).det‖ ^ 2 =
          (1 + (cayleyMobius V h).val ^ 2).det.re := by
        simpa using norm_sq_det_one_sub_I_smul_eq_det_one_add_sq (cayleyMobius V h).2 1
      have hden : ‖uMat.det‖ ^ 2 = (1 + h.val ^ 2).det.re := by
        simpa [uMat] using norm_sq_det_one_sub_I_smul_eq_det_one_add_sq h.2 1
      rw [hnum, hden]
    rw [pow_mul, hsqM]

/-- The Cayley embedding `hermitianSubmodule ι → Matrix.unitaryGroup ι ℂ`. -/
noncomputable def cayleySub (h : hermitianSubmodule ι) : Matrix.unitaryGroup ι ℂ :=
  cayleyUnitary h.2

@[simp]
theorem coe_cayleySub (h : hermitianSubmodule ι) :
    ((cayleySub h : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = Matrix.cayley h.val :=
  coe_cayleyUnitary h.2

/-- Continuity of `cayleySub`. -/
theorem continuous_cayleySub : Continuous (cayleySub (ι := ι)) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun h : hermitianSubmodule ι ↦ 1 + Complex.I • h.val) :=
    continuous_const.add (continuous_subtype_val.const_smul Complex.I)
  have h2 : Continuous (fun h : hermitianSubmodule ι ↦ (1 - Complex.I • h.val)⁻¹) := by
    have hsub : Continuous (fun h : hermitianSubmodule ι ↦ 1 - Complex.I • h.val) :=
      continuous_const.sub (continuous_subtype_val.const_smul Complex.I)
    have hdet_ne : ∀ h : hermitianSubmodule ι, (1 - Complex.I • h.val).det ≠ 0 :=
      fun h ↦ h.2.isUnit_det_one_sub_I_smul.ne_zero
    exact ((hsub.matrix_det.inv₀ hdet_ne).smul hsub.matrix_adjugate).congr fun h ↦ by
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
  refine (h1.mul h2).congr fun h ↦ ?_
  change (1 + Complex.I • h.val) * (1 - Complex.I • h.val)⁻¹ = ((cayleySub h : _) : Matrix ι ι ℂ)
  rw [coe_cayleySub, Matrix.cayley_def]

theorem cayleySub_injective : Function.Injective (cayleySub (ι := ι)) := by
  intro h₁ h₂ heq
  have hval : Matrix.cayley h₁.val = Matrix.cayley h₂.val := by
    simpa [coe_cayleySub] using congrArg Subtype.val heq
  ext1
  rw [← invCayley_cayley h₁.2, ← invCayley_cayley h₂.2, hval]

/-- Toyama's density `((1 + h²).det.re ^ N)⁻¹` on `hermitianSubmodule ι`. -/
noncomputable def toyamaDensity (h : hermitianSubmodule ι) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 + h.val ^ 2).det.re ^ Fintype.card ι)⁻¹)

theorem toyamaDensity_eq (h : hermitianSubmodule ι) :
    toyamaDensity h = ENNReal.ofReal (((1 + h.val ^ 2).det.re ^ Fintype.card ι)⁻¹) := by
  rfl

theorem one_le_det_one_add_sq (h : hermitianSubmodule ι) :
    1 ≤ (1 + h.val ^ 2).det.re := by
  have heq := det_one_add_sq_eq_prod_eigenvalues h.2 1
  simp only [one_pow, Complex.ofReal_one, one_smul, one_mul] at heq
  rw [heq]
  calc (1 : ℝ) = ∏ _j : ι, (1 : ℝ) := by simp
    _ ≤ ∏ j : ι, (1 + h.2.eigenvalues j ^ 2) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ ?_
        linarith [sq_nonneg (h.2.eigenvalues j)]

theorem continuous_toyamaDensity : Continuous (toyamaDensity (ι := ι)) := by
  have hdet : Continuous (fun h : hermitianSubmodule ι ↦ (1 + h.val ^ 2).det.re) :=
    Complex.continuous_re.comp
      ((continuous_const.add (continuous_subtype_val.pow 2)).matrix_det)
  have hne : ∀ h : hermitianSubmodule ι, (1 + h.val ^ 2).det.re ^ Fintype.card ι ≠ 0 := by
    intro h
    exact pow_ne_zero _ (by linarith [one_le_det_one_add_sq h])
  exact ENNReal.continuous_ofReal.comp ((hdet.pow _).inv₀ hne)

open scoped Matrix.Norms.L2Operator in
/-- **Toyama's theorem (1948)**: the pushforward of Toyama's measure
`μH.withDensity (fun h ↦ ((1 + h²).det.re ^ N)⁻¹)` along `cayleySub` is a finite nonzero
constant multiple of `haarUnitary ι`. -/
theorem toyama_measure_eq_smul_haarUnitary
    (μH : Measure (hermitianSubmodule ι)) [μH.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      (μH.withDensity (toyamaDensity (ι := ι))).map cayleySub = c • haarUnitary ι := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  let μT : Measure (Matrix.unitaryGroup ι ℂ) :=
    (μH.withDensity (toyamaDensity (ι := ι))).map cayleySub
  have hmeas_cay : Measurable (cayleySub (ι := ι)) := continuous_cayleySub.measurable
  have hmeas_dens : Measurable (toyamaDensity (ι := ι)) := continuous_toyamaDensity.measurable
  have hinv : Measure.IsMulLeftInvariant μT := by
    refine ⟨fun V ↦ ?_⟩
    ext E hE
    rw [Measure.map_apply (continuous_const_mul V).measurable hE,
      Measure.map_apply hmeas_cay ((continuous_const_mul V).measurable hE),
      Measure.map_apply hmeas_cay hE,
      withDensity_apply _ (hmeas_cay ((continuous_const_mul V).measurable hE)),
      withDensity_apply _ (hmeas_cay hE)]
    let s := cayleyMobiusDom V
    let s' := cayleyMobiusDom V⁻¹
    have hs : MeasurableSet s := (isOpen_cayleyMobiusDom V).measurableSet
    have hs' : MeasurableSet s' := (isOpen_cayleyMobiusDom V⁻¹).measurableSet
    have hnull_s : μH sᶜ = 0 := addHaar_compl_cayleyMobiusDom_eq_zero V μH
    have hnull_s' : μH s'ᶜ = 0 := addHaar_compl_cayleyMobiusDom_eq_zero V⁻¹ μH
    have hlhs : ∫⁻ h in cayleySub ⁻¹' ((V * ·) ⁻¹' E), toyamaDensity h ∂μH =
        ∫⁻ h in s, Set.indicator (cayleySub ⁻¹' ((V * ·) ⁻¹' E)) toyamaDensity h ∂μH := by
      rw [← lintegral_indicator (hmeas_cay ((continuous_const_mul V).measurable hE)),
        ← setLIntegral_univ]
      symm
      exact setLIntegral_congr (ae_eq_univ.mpr hnull_s)
    have hrhs : ∫⁻ h' in cayleySub ⁻¹' E, toyamaDensity h' ∂μH =
        ∫⁻ h' in s', Set.indicator (cayleySub ⁻¹' E) toyamaDensity h' ∂μH := by
      rw [← lintegral_indicator (hmeas_cay hE), ← setLIntegral_univ]
      symm
      exact setLIntegral_congr (ae_eq_univ.mpr hnull_s')
    rw [hlhs, hrhs]
    have himg : cayleyMobius V '' s = s' := cayleyMobius_image V
    rw [← himg]
    have hf' : ∀ h ∈ s, ∃ f' : hermitianSubmodule ι →L[ℝ] hermitianSubmodule ι,
        HasFDerivWithinAt (cayleyMobius V) f' s h ∧
        |f'.det| = ((1 + (cayleyMobius V h).val ^ 2).det.re /
          (1 + h.val ^ 2).det.re) ^ Fintype.card ι := fun h hh ↦ by
      obtain ⟨M, hd, hdet⟩ := hasFDerivWithinAt_cayleyMobius V hh
      exact ⟨(hermitianCongruence M).toContinuousLinearMap, hd, hdet⟩
    choose f' hf'_deriv hf'_det using fun h : s ↦ hf' h.1 h.2
    let f'Full : hermitianSubmodule ι → hermitianSubmodule ι →L[ℝ] hermitianSubmodule ι :=
      fun h ↦ let _ := Classical.dec (h ∈ s)
        if hh : h ∈ s then f' ⟨h, hh⟩ else 0
    have hderiv_all : ∀ h ∈ s, HasFDerivWithinAt (cayleyMobius V) (f'Full h) s h := by
      intro h hh
      simpa [f'Full, hh] using hf'_deriv ⟨h, hh⟩
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μH hs hderiv_all (cayleyMobius_injOn V)]
    refine setLIntegral_congr_fun hs fun h hh ↦ ?_
    have hmem_iff : cayleyMobius V h ∈ cayleySub ⁻¹' E ↔ h ∈ cayleySub ⁻¹' ((V * ·) ⁻¹' E) := by
      simp only [Set.mem_preimage]
      have hcb : cayleySub (cayleyMobius V h) = V * cayleySub h := by
        apply Subtype.ext
        rw [coe_cayleySub, Submonoid.coe_mul, coe_cayleySub]
        rw [val_cayleyMobius hh]
        exact cayley_invCayley hh
      rw [hcb]
    by_cases hE_mem : h ∈ cayleySub ⁻¹' ((V * ·) ⁻¹' E)
    · have hE_mem' : cayleyMobius V h ∈ cayleySub ⁻¹' E := hmem_iff.mpr hE_mem
      rw [Set.indicator_of_mem hE_mem, Set.indicator_of_mem hE_mem']
      have hpos1 : (0 : ℝ) < (1 + (cayleyMobius V h).val ^ 2).det.re :=
        lt_of_lt_of_le zero_lt_one (one_le_det_one_add_sq (cayleyMobius V h))
      have hpos2 : (0 : ℝ) < (1 + h.val ^ 2).det.re :=
        lt_of_lt_of_le zero_lt_one (one_le_det_one_add_sq h)
      have hdet_h : |(f'Full h).det| =
          ((1 + (cayleyMobius V h).val ^ 2).det.re / (1 + h.val ^ 2).det.re) ^ Fintype.card ι := by
        simpa [f'Full, hh] using hf'_det ⟨h, hh⟩
      rw [hdet_h, toyamaDensity, toyamaDensity, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow]
      field_simp
    · have hE_mem' : cayleyMobius V h ∉ cayleySub ⁻¹' E := mt hmem_iff.mp hE_mem
      rw [Set.indicator_of_notMem hE_mem, Set.indicator_of_notMem hE_mem', mul_zero]
  let B : Set (hermitianSubmodule ι) := Metric.ball 0 1
  let U0 : Set (Matrix.unitaryGroup ι ℂ) := cayleySub '' B
  have hU0_open : IsOpen U0 := by
    let W : Set (Matrix.unitaryGroup ι ℂ) := {U | IsUnit (1 + (U : Matrix ι ι ℂ)).det}
    have hW_open : IsOpen W := by
      have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
          (1 + (U : Matrix ι ι ℂ)).det) :=
        (continuous_const.add continuous_subtype_val).matrix_det
      simpa [W, isUnit_iff_ne_zero] using isOpen_ne.preimage hcont
    have hcont_inv : ContinuousOn (fun U : Matrix.unitaryGroup ι ℂ ↦
        invCayley (U : Matrix ι ι ℂ)) W := by
      intro U hU
      have h1 : ContinuousAt (fun U : Matrix.unitaryGroup ι ℂ ↦
          1 - (U : Matrix ι ι ℂ)) U :=
        (continuous_const.sub continuous_subtype_val).continuousAt
      have h2 : ContinuousAt (fun U : Matrix.unitaryGroup ι ℂ ↦
          (1 + (U : Matrix ι ι ℂ))⁻¹) U := by
        have hadd : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦ 1 + (U : Matrix ι ι ℂ)) :=
          continuous_const.add continuous_subtype_val
        have hinv : ContinuousAt (fun U : Matrix.unitaryGroup ι ℂ ↦
            ((1 + (U : Matrix ι ι ℂ)).det)⁻¹ • (1 + (U : Matrix ι ι ℂ)).adjugate) U :=
          (hadd.matrix_det.continuousAt.inv₀ hU.ne_zero).smul hadd.matrix_adjugate.continuousAt
        exact hinv.congr (Filter.Eventually.of_forall fun X ↦ by
          simp [Matrix.inv_def, Ring.inverse_eq_inv'])
      have h3 : ContinuousAt (fun U : Matrix.unitaryGroup ι ℂ ↦ invCayley (U : Matrix ι ι ℂ)) U :=
        ((h1.mul h2).const_smul Complex.I).congr (Filter.Eventually.of_forall fun X ↦ by
          simp only [Pi.smul_apply, Pi.mul_apply, invCayley_eq])
      exact h3.continuousWithinAt
    have hU0_eq : U0 = W ∩ {U : Matrix.unitaryGroup ι ℂ | ‖invCayley (U : Matrix ι ι ℂ)‖ < 1} := by
      ext U
      constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨?_, ?_⟩
        · change IsUnit (1 + ((cayleySub h : _) : Matrix ι ι ℂ)).det
          rw [coe_cayleySub]
          exact isUnit_det_one_add_cayley h.2
        · change ‖invCayley ((cayleySub h : _) : Matrix ι ι ℂ)‖ < 1
          rw [coe_cayleySub, invCayley_cayley h.2]
          simpa [B, Metric.mem_ball, dist_zero_right] using hh
      · rintro ⟨hW, hnorm⟩
        let h : hermitianSubmodule ι := ⟨invCayley (U : Matrix ι ι ℂ), isHermitian_invCayley U hW⟩
        refine ⟨h, ?_, ?_⟩
        · simpa [B, Metric.mem_ball, dist_zero_right, h] using hnorm
        · apply Subtype.ext
          rw [coe_cayleySub]
          exact cayley_invCayley hW
    rw [hU0_eq]
    exact hcont_inv.isOpen_inter_preimage hW_open (isOpen_lt continuous_norm continuous_const)
  have h1_mem : (1 : Matrix.unitaryGroup ι ℂ) ∈ U0 := by
    refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
    apply Subtype.ext
    simp [coe_cayleySub, Matrix.cayley_zero]
  have hμT_U0_lt_top : μT U0 < ⊤ := by
    have hpre : cayleySub ⁻¹' U0 = B := Set.preimage_image_eq B cayleySub_injective
    rw [Measure.map_apply hmeas_cay hU0_open.measurableSet, hpre,
      withDensity_apply _ Metric.isOpen_ball.measurableSet]
    calc ∫⁻ h in B, toyamaDensity h ∂μH
        ≤ ∫⁻ _h in B, (1 : ℝ≥0∞) ∂μH := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun h _ ↦ ?_
          rw [toyamaDensity, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_det_one_add_sq h))
      _ = μH B := by simp
      _ < ⊤ := measure_ball_lt_top
  have hμT_univ_lt_top : μT Set.univ < ⊤ := by
    have hcov : Set.univ ⊆ ⋃ V : Matrix.unitaryGroup ι ℂ, (V * ·) '' U0 := by
      intro V _
      exact Set.mem_iUnion.mpr ⟨V, 1, h1_mem, mul_one V⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun V : Matrix.unitaryGroup ι ℂ ↦ (V * ·) '' U0)
      (fun V ↦ (Homeomorph.mulLeft V).isOpenMap _ hU0_open) hcov
    have hle : μT Set.univ ≤ ∑ V ∈ F, μT ((V * ·) '' U0) :=
      (measure_mono hF).trans (measure_biUnion_finset_le F _)
    refine lt_of_le_of_lt hle ?_
    have heq_each : ∀ V : Matrix.unitaryGroup ι ℂ, μT ((V * ·) '' U0) = μT U0 := by
      intro V
      have h1 := Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := μT) V
      have hmeas_im : MeasurableSet ((V * ·) '' U0) :=
        ((Homeomorph.mulLeft V).isOpenMap _ hU0_open).measurableSet
      have hpre : (V * ·) ⁻¹' ((V * ·) '' U0) = U0 :=
        Set.preimage_image_eq U0 (mul_right_injective V)
      calc μT ((V * ·) '' U0)
          = (μT.map (V * ·)) ((V * ·) '' U0) := by rw [h1]
        _ = μT U0 := by rw [Measure.map_apply (continuous_const_mul V).measurable hmeas_im, hpre]
    simp only [heq_each, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hμT_U0_lt_top
  have hμT_ne_zero : μT Set.univ ≠ 0 := by
    have hpos_B : 0 < μH B :=
      pos_iff_ne_zero.mpr (Measure.IsOpenPosMeasure.open_pos B Metric.isOpen_ball
        ⟨0, Metric.mem_ball_self zero_lt_one⟩)
    have hpos_dens : ∀ h : hermitianSubmodule ι, 0 < toyamaDensity h := by
      intro h
      rw [toyamaDensity, ENNReal.ofReal_pos]
      exact inv_pos.mpr (pow_pos (lt_of_lt_of_le zero_lt_one (one_le_det_one_add_sq h)) _)
    have hpos_U0 : 0 < μT U0 := by
      have hpre : cayleySub ⁻¹' U0 = B := Set.preimage_image_eq B cayleySub_injective
      rw [Measure.map_apply hmeas_cay hU0_open.measurableSet, hpre,
        withDensity_apply _ Metric.isOpen_ball.measurableSet]
      have hnz : (∫⁻ h in B, toyamaDensity h ∂μH) ≠ 0 := by
        intro h0
        have hae := (lintegral_eq_zero_iff hmeas_dens).mp h0
        have hB0 : μH B = 0 := by
          have : ∀ᵐ h ∂(μH.restrict B), False := by
            filter_upwards [hae] with h hh
            exact (hpos_dens h).ne' hh
          simpa [ae_iff, Measure.restrict_apply_univ] using this
        exact hpos_B.ne' hB0
      exact pos_iff_ne_zero.mpr hnz
    exact (lt_of_lt_of_le hpos_U0 (measure_mono (Set.subset_univ _))).ne'
  have _ : IsFiniteMeasure μT := ⟨hμT_univ_lt_top⟩
  have hsmul : μT = Measure.haarScalarFactor μT (haarUnitary ι) • haarUnitary ι :=
    Measure.isMulInvariant_eq_smul_of_compactSpace μT (haarUnitary ι)
  let c : ℝ≥0∞ := (Measure.haarScalarFactor μT (haarUnitary ι) : ℝ≥0∞)
  have hc_eq : μT Set.univ = c := by
    rw [hsmul, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [← hc_eq]; exact hμT_ne_zero
  · rw [← hc_eq]; exact hμT_univ_lt_top.ne
  · ext E _
    change μT E = (c • haarUnitary ι) E
    rw [hsmul, smul_apply, smul_apply, ENNReal.smul_def]

open scoped Matrix.Norms.L2Operator in
/-- The singular hypersurface `{U ∈ U(ι) | ¬ IsUnit (1 + U).det}` has Haar measure zero. -/
theorem haarUnitary_det_one_add_eq_zero :
    haarUnitary ι {U : Matrix.unitaryGroup ι ℂ | ¬ IsUnit (1 + (U : Matrix ι ι ℂ)).det} = 0 := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  let b := Module.finBasis ℝ (hermitianSubmodule ι)
  obtain ⟨c, hc0, _, hsmul⟩ := toyama_measure_eq_smul_haarUnitary (μH := b.addHaar) (ι := ι)
  let S : Set (Matrix.unitaryGroup ι ℂ) := {U | ¬ IsUnit (1 + (U : Matrix ι ι ℂ)).det}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦ (1 + (U : Matrix ι ι ℂ)).det) :=
      (continuous_const.add continuous_subtype_val).matrix_det
    simpa [S, isUnit_iff_ne_zero] using (isClosed_eq hcont continuous_const).measurableSet
  have hpre : cayleySub ⁻¹' S = ∅ := by
    ext h
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not,
      coe_cayleySub]
    exact isUnit_det_one_add_cayley h.2
  have h0 : (c • haarUnitary ι) S = 0 := by
    rw [← hsmul, Measure.map_apply continuous_cayleySub.measurable hS_meas, hpre, measure_empty]
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0
  exact h0.resolve_left hc0

end ToyamaHaar

end Papers.arxiv_2501_18928
