module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, "Smooth geometry of graded
   skew Clifford algebras", arXiv:2511.15113 (v1), https://arxiv.org/abs/2511.15113. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2511_15113.DifferentialSmoothness
public import Papers.arxiv_2511_15113.MatrixCriteria
public import Papers.arxiv_2511_15113.QuantumAffineRigidity
public import Papers.arxiv_2511_15113.TwistedExteriorCalculus

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Differential Smoothness Criteria, Obstructions, and Counterexamples for Skew Clifford Algebras

This module establishes under standard Lean axioms the differential smoothness of
multi-parameter quantum affine spaces, polynomial algebras, and two-variable quantum planes in
characteristic zero, analyzes the generator-scaling and twisted-Leibniz compatibility
obstructions on graded skew Clifford algebras, exhibits genuine-carrier counterexamples in
positive characteristic (`ZMod 3`) and characteristic zero (`ℂ[x, y] / ⟨x y⟩`), proves the
diagonal-matrix and congruence-diagonal differential smoothness theorems for graded skew
Clifford algebras and graded Clifford algebras, and instantiates them on non-diagonal symmetric
pencils and noncommutative skew-parameter witnesses.

## Main declarations

- `Papers.arxiv_2511_15113.isDifferentiallySmooth_quantumAffineSpace`,
  `Papers.arxiv_2511_15113.isDifferentiallySmooth_mvPolynomial`,
  `Papers.arxiv_2511_15113.not_isDifferentiallySmooth_zmod3_mvPolynomial`,
  `Papers.arxiv_2511_15113.isDifferentiallySmooth_quantumPlanePresented`: differential
  smoothness of `QuantumAffineSpace q`, `MvPolynomial (Fin n) k`, and the presented two-variable
  quantum plane in characteristic zero, contrasted with `MvPolynomial (Fin 1) (ZMod 3)`.
- `Papers.arxiv_2511_15113.scalingRelCoeff_eq_zero_iff_satisfiesTrueAutCond`,
  `Papers.arxiv_2511_15113.diff_sq_eq_zero_of_anticomm_dx`,
  `Papers.arxiv_2511_15113.not_isConnected_of_anticomm_dx`,
  `Papers.arxiv_2511_15113.not_isConnected_quantumAffineSpace_of_anticomm_dx`,
  `Papers.arxiv_2511_15113.exteriorDiff_skewRel_eq_zero`,
  `Papers.arxiv_2511_15113.exteriorDiff_sum_sq_eq_zero_iff_isDiag`,
  `Papers.arxiv_2511_15113.exteriorDiff_skewCliffordRel_eq_zero_iff_isDiag`: algebraic
  analysis of diagonal generator scalings, anticommuting self-differentials `x dx = -(dx) x`,
  and vanishing of the exterior differential on quadratic generator sums.
- `Papers.arxiv_2511_15113.isHomogeneous_coordCrossIdeal`,
  `Papers.arxiv_2511_15113.coordCrossNatGrading`,
  `Papers.arxiv_2511_15113.coordCrossGrading`,
  `Papers.arxiv_2511_15113.counterexample_theo1_cor32_pos_char`,
  `Papers.arxiv_2511_15113.counterexample_theo1_cor32_char_zero_quotient`:
  positive-characteristic universal counterexample over `ZMod 3` and characteristic-zero
  singular graded-quotient counterexample on `coordCrossQuotient ℂ`.
- `Papers.arxiv_2511_15113.diagSkewCliffordAlgEquiv`,
  `Papers.arxiv_2511_15113.isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_isDiag`,
  `Papers.arxiv_2511_15113.isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_finrank_Y`,
  `Papers.arxiv_2511_15113.isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_degOneSq`,
  `Papers.arxiv_2511_15113.isDifferentiallySmooth_diagGradedCliffordAlgebra`,
  `Papers.arxiv_2511_15113.isDifferentiallySmooth_congruenceDiag_gradedCliffordAlgebra`,
  `Papers.arxiv_2511_15113.isDifferentiallySmooth_of_isGradedCliffordAlgebra_isDiag`,
  `Papers.arxiv_2511_15113.isDifferentiallySmooth_example210`,
  `Papers.arxiv_2511_15113.nonvacuous_diagSkewClifford_rat`: isomorphism with quantum affine
  space, differential smoothness criteria in characteristic zero, congruence-diagonalizable
  graded Clifford smoothness, and concrete non-degenerate witnesses.

## Source correspondence

- `main.tex` (`arXiv:2511.15113v1`):
  - Section 2.1 (Example at lines 462–464): `isDifferentiallySmooth_mvPolynomial`,
    `not_isDifferentiallySmooth_zmod3_mvPolynomial`.
  - Section 2.2 (`\label{E1111}`, lines 485–498, 516–529):
    `isDifferentiallySmooth_quantumPlanePresented`, `isDifferentiallySmooth_example210`.
  - Section 3 (`\label{Theo1}`, and Corollary at lines 544–721):
    `isDifferentiallySmooth_quantumAffineSpace`,
    `scalingRelCoeff_eq_zero_iff_satisfiesTrueAutCond`, `diff_sq_eq_zero_of_anticomm_dx`,
    `not_isConnected_of_anticomm_dx`, `not_isConnected_quantumAffineSpace_of_anticomm_dx`,
    `exteriorDiff_skewRel_eq_zero`, `exteriorDiff_sum_sq_eq_zero_iff_isDiag`,
    `exteriorDiff_skewCliffordRel_eq_zero_iff_isDiag`,
    `counterexample_theo1_cor32_pos_char`, `counterexample_theo1_cor32_char_zero_quotient`,
    `diagSkewCliffordAlgEquiv`, `isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_isDiag`,
    `isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_finrank_Y`,
    `isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_degOneSq`,
    `isDifferentiallySmooth_diagGradedCliffordAlgebra`,
    `isDifferentiallySmooth_congruenceDiag_gradedCliffordAlgebra`,
    `isDifferentiallySmooth_of_isGradedCliffordAlgebra_isDiag`, `nonvacuous_diagSkewClifford_rat`.

## Formalization Notes

- In Section 2.1 (lines 462–464) and Section 3 (`\label{Theo1}`, lines 544–549, and the
  Corollary at lines 717–721), differential smoothness of polynomial algebras, graded skew
  Clifford algebras, and graded Clifford algebras requires characteristic zero (`[CharZero k]`):
  over `ZMod 3`, `MvPolynomial (Fin 1) (ZMod 3)` and
  `GradedCliffordAlgebra (ZMod 3) (diagTwoMatrix (ZMod 3))` satisfy all printed algebraic and
  matrix hypotheses yet are not differentially smooth
  (`not_isDifferentiallySmooth_zmod3_mvPolynomial`, `counterexample_theo1_cor32_pos_char`).
- Even over `ℂ`, the predicate `IsGradedCliffordAlgebra` / `IsGradedSkewCliffordAlgebra`
  together with all three conditions of `\label{lemmaindepent}` and the printed parameter
  condition does not imply differential smoothness without full Gelfand–Kirillov dimension
  `gkDim k C = n` (or the universal presentation): `coordCrossQuotient ℂ = ℂ[x, y] / ⟨x y⟩`
  satisfies every printed hypothesis at `n = 2` with diagonal `M_1, M_2`, yet has `gkDim = 1`
  and is not differentially smooth (`counterexample_theo1_cor32_char_zero_quotient`).
- In `\label{rel1}` (line 619), imposing `x_i dx_i = -(dx_i) x_i` forces `d(x_i^2) = 0` by the
  Leibniz rule (`diff_sq_eq_zero_of_anticomm_dx`), contradicting connectedness whenever
  `x_i^2 ∉ k · 1` (`not_isConnected_quantumAffineSpace_of_anticomm_dx`); the connected twisted
  exterior calculus uses `x_i dx_i = (dx_i) x_i` (`q_{ii} = 1`), under which the off-diagonal
  quadratic RHS `∑_l (M_l)_{ij} x_l^2` (`i < j`) is annihilated by `d` if and only if every `M_l`
  is diagonal (`exteriorDiff_sum_sq_eq_zero_iff_isDiag`).
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2511_15113

attribute [local instance] DifferentialCalculus.instRing DifferentialCalculus.instAlgebra
/-! ### 1. Differential Smoothness of Quantum Affine Spaces, Polynomials, and Quantum Planes -/

section QuantumAffineSmoothness

/-- Over a field `k` of characteristic zero, every multi-parameter quantum affine space
`QuantumAffineSpace q` associated to a multiplicatively antisymmetric matrix `q` is differentially
smooth under standard Lean axioms. -/
theorem isDifferentiallySmooth_quantumAffineSpace {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (hq : q.IsMultAntisymmetric) :
    IsDifferentiallySmooth k (QuantumAffineSpace q) :=
  isDifferentiallySmooth_iff.mpr
    ⟨finiteType_quantumAffineSpace q, n, gkDim_quantumAffineSpace q,
      twistedExteriorCalculus q hq, hasDimension_twistedExteriorCalculus q hq,
      isConnected_twistedExteriorCalculus q hq, isIntegrable_twistedExteriorCalculus q hq⟩

/-- Over a field `k` of characteristic zero, the polynomial algebra `MvPolynomial (Fin n) k` in
`n` variables is differentially smooth under standard Lean axioms. -/
theorem isDifferentiallySmooth_mvPolynomial (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    IsDifferentiallySmooth k (MvPolynomial (Fin n) k) :=
  (IsDifferentiallySmooth.congr (QuantumAffineSpace.allOnesAlgEquivMvPolynomial k n)).mp
    (isDifferentiallySmooth_quantumAffineSpace _ Matrix.isMultAntisymmetric_of_all_ones)

/-- Positive-characteristic sharpness counterexample: the univariate multivariate polynomial
algebra `MvPolynomial (Fin 1) (ZMod 3)` in characteristic `3` is not differentially smooth. -/
theorem not_isDifferentiallySmooth_zmod3_mvPolynomial :
    ¬ IsDifferentiallySmooth (ZMod 3) (MvPolynomial (Fin 1) (ZMod 3)) := fun h ↦
  not_isDifferentiallySmooth_zmod3_polynomial
    ((IsDifferentiallySmooth.congr (MvPolynomial.uniqueAlgEquiv (ZMod 3) (Fin 1))).mp h)

/-- Over a field `k` of characteristic zero, the two-variable quantum plane presented as
`k⟨x_0, x_1⟩ / ⟨x_0 x_1 + μ 0 1 • x_1 x_0⟩` for any skew parameter matrix `μ` is differentially
smooth under standard Lean axioms. -/
theorem isDifferentiallySmooth_quantumPlanePresented {k : Type*} [Field k] [CharZero k]
    {μ : Matrix (Fin 2) (Fin 2) k} (hμ : IsSkewParamMatrix μ) :
    IsDifferentiallySmooth k
      (FreeAlgebra k (Fin 2) ⧸
        (TwoSidedIdeal.span
          {FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 +
            μ 0 1 • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)}).asIdeal) :=
  (IsDifferentiallySmooth.congr (quantumPlanePresentedAlgEquiv hμ)).mpr
    (isDifferentiallySmooth_quantumAffineSpace _ (isMultAntisymmetric_cliffordToQuantumParam hμ))

end QuantumAffineSmoothness

/-! ### 2. Structural Analysis of Scaling Automorphisms and Differential Compatibility -/

section StructuralObstructions

/-- Over a field `k`, vanishing of the generator-scaling relation discrepancy
`M l i j * ((-μ i k') * (-μ j k') - (-μ l k') ^ 2)` under `x_r ↦ -μ_{r,k'} x_r` for all
`l, k', i, j` with `i < j` is equivalent to `SatisfiesTrueAutCond μ M`. -/
theorem scalingRelCoeff_eq_zero_iff_satisfiesTrueAutCond {k : Type*} [Field k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) (M : Fin n → Matrix (Fin n) (Fin n) k) :
    (∀ l k' i j : Fin n, i < j →
      M l i j * ((-μ i k') * (-μ j k') - (-μ l k') ^ 2) = 0) ↔
      SatisfiesTrueAutCond μ M := by
  rw [satisfiesTrueAutCond_iff]
  refine forall₄_congr fun l k' i j ↦ imp_congr_right fun _ ↦ ?_
  rw [neg_mul_neg, neg_sq, mul_eq_zero, sub_eq_zero, eq_comm (a := μ i k' * μ j k')]

/-- In any differential calculus `C` over a `k`-algebra `A`, if `x` anticommutes with its
differential (`ι x * d (ι x) = -(d (ι x) * ι x)`), then `d (ι (x ^ 2)) = 0`. -/
theorem diff_sq_eq_zero_of_anticomm_dx {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (C : DifferentialCalculus k A) {x : A}
    (h : C.ι x * C.d (C.ι x) = -(C.d (C.ι x) * C.ι x)) :
    C.d (C.ι (x ^ 2)) = 0 := by
  rw [sq, C.d_ι_mul, h, add_neg_cancel]

/-- In any differential calculus `C` over a `k`-algebra `A`, if `x` anticommutes with its
differential and `x ^ 2` does not lie in the scalar subalgebra `algebraMap k A`, then `C` is not
connected. -/
theorem not_isConnected_of_anticomm_dx {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (C : DifferentialCalculus k A) {x : A}
    (h : C.ι x * C.d (C.ι x) = -(C.d (C.ι x) * C.ι x))
    (hx : x ^ 2 ∉ Set.range (algebraMap k A)) :
    ¬ C.IsConnected := fun hconn ↦
  hx ((C.isConnected_iff.mp hconn (x ^ 2)).mp (diff_sq_eq_zero_of_anticomm_dx C h))

/-- Over any nontrivial commutative ring `k`, no differential calculus on `QuantumAffineSpace q`
in which a coordinate generator `gen i` anticommutes with `d (gen i)` can be connected. -/
theorem not_isConnected_quantumAffineSpace_of_anticomm_dx {k : Type*} [CommRing k] [Nontrivial k]
    {n : ℕ} (q : Matrix (Fin n) (Fin n) k) (i : Fin n)
    (C : DifferentialCalculus k (QuantumAffineSpace q))
    (h : C.ι (QuantumAffineSpace.gen i) * C.d (C.ι (QuantumAffineSpace.gen i)) =
      -(C.d (C.ι (QuantumAffineSpace.gen i)) * C.ι (QuantumAffineSpace.gen i))) :
    ¬ C.IsConnected := by
  refine not_isConnected_of_anticomm_dx C h ?_
  rintro ⟨c, hc⟩
  have hcoeff := congrArg (QuantumAffineSpace.coeff (Pi.single i 2)) hc
  have hne : (Pi.single i (2 : ℕ) : Fin n → ℕ) ≠ 0 := fun h0 ↦ by
    have hi := congrFun h0 i
    simp at hi
  rw [QuantumAffineSpace.coeff_algebraMap, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne),
    QuantumAffineSpace.gen_pow, QuantumAffineSpace.coeff_basis_self] at hcoeff
  exact zero_ne_one hcoeff

/-- On `QuantumAffineSpace (cliffordToQuantumParam μ)` for any skew parameter matrix `μ`, the
homogeneous skew-commutator `gen i * gen j + μ i j • (gen j * gen i)` (`i ≠ j`) vanishes in the
algebra and is therefore annihilated by `exteriorDiff`. -/
theorem exteriorDiff_skewRel_eq_zero {k : Type*} [CommRing k] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} (hμ : IsSkewParamMatrix μ) {i j : Fin n} (hij : i ≠ j) :
    exteriorDiff (cliffordToQuantumParam μ)
      (TwistedExteriorAlgebra.ιForm (cliffordToQuantumParam μ)
        (QuantumAffineSpace.gen i * QuantumAffineSpace.gen j +
          μ i j • (QuantumAffineSpace.gen j * QuantumAffineSpace.gen i))) = 0 := by
  let q := cliffordToQuantumParam μ
  have hq : q.IsMultAntisymmetric := isMultAntisymmetric_cliffordToQuantumParam hμ
  have hrel : (QuantumAffineSpace.gen i : QuantumAffineSpace q) * QuantumAffineSpace.gen j +
      μ i j • (QuantumAffineSpace.gen j * QuantumAffineSpace.gen i) = 0 := by
    rw [QuantumAffineSpace.gen_mul_gen hq i j, smul_smul,
      show q i j = -μ j i by simp [q, hij], mul_neg, hμ.mul_symm i j, neg_one_smul,
      add_neg_cancel]
  rw [hrel, map_zero, map_zero]

private lemma skewPartial_gen_sq {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (r l : Fin n) :
    skewPartial q r ((QuantumAffineSpace.gen l : QuantumAffineSpace q) ^ 2) =
      if r = l then (2 : k) • QuantumAffineSpace.gen l else 0 := by
  rw [QuantumAffineSpace.gen_pow, skewPartial_basis]
  by_cases hrl : r = l
  · subst hrl
    have hprod : (∏ s ∈ Finset.univ.filter (· < r),
        q r s ^ ((Pi.single r (2 : ℕ) : Fin n → ℕ) s)) = 1 :=
      Finset.prod_eq_one fun s hs ↦ by
        simp [Pi.single_eq_of_ne (ne_of_lt (Finset.mem_filter.mp hs).2)]
    have hupd : Function.update (Pi.single r (2 : ℕ) : Fin n → ℕ) r (2 - 1) = Pi.single r 1 := by
      ext s
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr]
    simp [hprod, hupd, QuantumAffineSpace.gen_def]
  · simp [hrl]

/-- Over a field `k` of characteristic not `2`, for `μ`-symmetric matrices `M l`, the exterior
differential on `QuantumAffineSpace (cliffordToQuantumParam μ)` annihilates every strict
upper-triangular quadratic combination `∑ l, M l i j • gen l ^ 2` (`i < j`) if and only if every
matrix `M l` is diagonal. -/
theorem exteriorDiff_sum_sq_eq_zero_iff_isDiag {k : Type*} [Field k] [NeZero (2 : k)] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    (hM : ∀ l : Fin n, IsMuSymmetric μ (M l)) :
    (∀ i j : Fin n, i < j →
      exteriorDiff (cliffordToQuantumParam μ)
        (TwistedExteriorAlgebra.ιForm (cliffordToQuantumParam μ)
          (∑ l : Fin n, M l i j • (QuantumAffineSpace.gen l) ^ 2)) = 0) ↔
      ∀ l : Fin n, (M l).IsDiag := by
  let q := cliffordToQuantumParam μ
  refine ⟨fun h l i j hij ↦ ?_, fun hDiag i j hij ↦ ?_⟩
  · change M l i j = 0
    have hupper : ∀ a b : Fin n, a < b → M l a b = 0 := fun a b hab ↦ by
      have hd := h a b hab
      rw [exteriorDiff_ιForm] at hd
      have hc := congrArg (fun ω : TwistedExteriorAlgebra q ↦ ω.coeffForm {l}) hd
      rw [TwistedExteriorAlgebra.coeffForm_zero, TwistedExteriorAlgebra.coeffForm_sum,
        Finset.sum_eq_single l
          (fun r _ hrl ↦ by simp [Finset.singleton_inj, Ne.symm hrl])
          (absurd (Finset.mem_univ l)),
        TwistedExteriorAlgebra.coeffForm_mkForm, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
        map_sum] at hc
      simp only [map_smul, skewPartial_gen_sq] at hc
      rw [Finset.sum_eq_single l (fun m _ hml ↦ by simp [Ne.symm hml])
        (absurd (Finset.mem_univ l))] at hc
      simp only [↓reduceIte, smul_smul] at hc
      have h1 := congrArg (QuantumAffineSpace.coeff (Pi.single l 1)) hc
      rw [QuantumAffineSpace.gen_def, map_smul, QuantumAffineSpace.coeff_basis_self,
        smul_eq_mul, mul_one, map_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right (NeZero.ne (2 : k))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hupper i j hlt
    · rw [hM l i j, hupper j i hgt, mul_zero]
  · have hsum : (∑ l : Fin n, M l i j •
        (QuantumAffineSpace.gen l : QuantumAffineSpace q) ^ 2) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [show M l i j = 0 from hDiag l (ne_of_lt hij), zero_smul]
    rw [hsum, map_zero, map_zero]

/-- Over a field `k` of characteristic not `2`, for any skew parameter matrix `μ` and
`μ`-symmetric matrices `M l`, the exterior differential on
`QuantumAffineSpace (cliffordToQuantumParam μ)` annihilates every off-diagonal skew-Clifford
relation `gen i * gen j + μ i j • (gen j * gen i) - ∑ l, M l i j • gen l ^ 2` (`i < j`) if and
only if every matrix `M l` is diagonal. -/
theorem exteriorDiff_skewCliffordRel_eq_zero_iff_isDiag {k : Type*} [Field k] [NeZero (2 : k)]
    {n : ℕ} {μ : Matrix (Fin n) (Fin n) k} (hμ : IsSkewParamMatrix μ)
    {M : Fin n → Matrix (Fin n) (Fin n) k} (hM : ∀ l : Fin n, IsMuSymmetric μ (M l)) :
    (∀ i j : Fin n, i < j →
      exteriorDiff (cliffordToQuantumParam μ)
        (TwistedExteriorAlgebra.ιForm (cliffordToQuantumParam μ)
          (QuantumAffineSpace.gen i * QuantumAffineSpace.gen j +
            μ i j • (QuantumAffineSpace.gen j * QuantumAffineSpace.gen i) -
            ∑ l : Fin n, M l i j • (QuantumAffineSpace.gen l) ^ 2)) = 0) ↔
      ∀ l : Fin n, (M l).IsDiag := by
  rw [← exteriorDiff_sum_sq_eq_zero_iff_isDiag hM]
  refine forall₂_congr fun i j ↦ imp_congr_right fun hij ↦ ?_
  rw [map_sub, map_sub, exteriorDiff_skewRel_eq_zero hμ (ne_of_lt hij), zero_sub, neg_eq_zero]

end StructuralObstructions

/-! ### 3. Counterexamples in Positive Characteristic and on Singular Graded Quotients -/

section Counterexamples

/-- **Positive-characteristic universal counterexample**: over `ZMod 3` at `n = 1` with
`M = diagTwoMatrix (ZMod 3)`, the universal algebra `C = GradedCliffordAlgebra (ZMod 3) M` is
both a graded Clifford algebra and a graded skew Clifford algebra, satisfies all three
conditions of the linear-independence lemma together with both `SatisfiesRubianoMatrixCond` and
`SatisfiesTrueAutCond`, and has Gelfand–Kirillov dimension `1`, yet is not differentially
smooth. -/
theorem counterexample_theo1_cor32_pos_char :
    let M := diagTwoMatrix (ZMod 3) (n := 1)
    let C := GradedCliffordAlgebra (ZMod 3) M
    IsGradedCliffordAlgebra (ZMod 3) M (gradedCliffordGrading (ZMod 3) M)
      (cliffordX (ZMod 3) M) (cliffordY (ZMod 3) M) ∧
    IsGradedSkewCliffordAlgebra (ZMod 3) (fun _ _ ↦ 1) M (gradedCliffordGrading (ZMod 3) M)
      (cliffordX (ZMod 3) M) (cliffordY (ZMod 3) M) ∧
    (∀ l : Fin 1,
      cliffordY (ZMod 3) M l ∈ degOneSqSubmodule (ZMod 3) (gradedCliffordGrading (ZMod 3) M)) ∧
    Module.finrank (ZMod 3)
      (Submodule.span (ZMod 3)
        {c : C | ∃ i j : Fin 1, c = skewCliffordYMatrix M (cliffordY (ZMod 3) M) i j}) = 1 ∧
    LinearIndependent (ZMod 3) M ∧
    SatisfiesRubianoMatrixCond (fun _ _ ↦ 1) M ∧
    SatisfiesTrueAutCond (fun _ _ ↦ 1) M ∧
    Algebra.gkDim (ZMod 3) C = 1 ∧
    ¬ IsDifferentiallySmooth (ZMod 3) C := by
  dsimp only
  let M := diagTwoMatrix (ZMod 3) (n := 1)
  let C := GradedCliffordAlgebra (ZMod 3) M
  have h2 : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have hDiag : ∀ l : Fin 1, (M l).IsDiag := isDiag_diagTwoMatrix (ZMod 3)
  have hGCA : IsGradedCliffordAlgebra (ZMod 3) M (gradedCliffordGrading (ZMod 3) M)
      (cliffordX (ZMod 3) M) (cliffordY (ZMod 3) M) :=
    isGradedCliffordAlgebra_universal (ZMod 3) M fun l ↦ (hDiag l).isSymm
  have hGSCA := hGCA.toIsGradedSkewCliffordAlgebra
  have hIndep : LinearIndependent (ZMod 3) M := linearIndependent_diagTwoMatrix (ZMod 3) 1
  let eDiag := diagGradedCliffordAlgEquiv M hDiag hIndep
  let q₁ := cliffordToQuantumParam (Matrix.of fun _ _ : Fin 1 ↦ (1 : ZMod 3))
  let qOnes := Matrix.of fun _ _ : Fin 1 ↦ (1 : ZMod 3)
  let eQ : QuantumAffineSpace q₁ ≃ₐ[ZMod 3] QuantumAffineSpace qOnes :=
    AlgEquiv.ofAlgHom
      (QuantumAffineSpace.lift QuantumAffineSpace.gen fun i j hij ↦
        absurd (Subsingleton.elim i j) (ne_of_lt hij))
      (QuantumAffineSpace.lift QuantumAffineSpace.gen fun i j hij ↦
        absurd (Subsingleton.elim i j) (ne_of_lt hij))
      (QuantumAffineSpace.algHom_ext fun _ ↦ by simp)
      (QuantumAffineSpace.algHom_ext fun _ ↦ by simp)
  have hRankY : Module.finrank (ZMod 3)
      (Submodule.span (ZMod 3)
        {c : C | ∃ i j : Fin 1, c = skewCliffordYMatrix M (cliffordY (ZMod 3) M) i j}) = 1 := by
    let u : C := skewCliffordYMatrix M (cliffordY (ZMod 3) M) 0 0
    have hset : {c : C | ∃ i j : Fin 1,
        c = skewCliffordYMatrix M (cliffordY (ZMod 3) M) i j} = {u} := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, j, h⟩ ↦ by fin_cases i; fin_cases j; exact h, fun h ↦ ⟨0, 0, h⟩⟩
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have hrel := cliffordX_anticomm (ZMod 3) M 0 0
      change cliffordX (ZMod 3) M 0 * cliffordX (ZMod 3) M 0 +
        cliffordX (ZMod 3) M 0 * cliffordX (ZMod 3) M 0 = u at hrel
      rw [hu0, ← sq, ← two_smul (ZMod 3)] at hrel
      have hsymm := congrArg eDiag.symm hrel
      rw [map_smul, map_pow, map_zero, diagGradedCliffordAlgEquiv_symm_cliffordX] at hsymm
      have hc := congrArg (QuantumAffineSpace.coeff (Pi.single 0 2)) hsymm
      rw [QuantumAffineSpace.gen_pow, map_smul, QuantumAffineSpace.coeff_basis_self,
        smul_eq_mul, mul_one, map_zero] at hc
      exact (NeZero.ne (2 : ZMod 3)) hc
    rw [hset, finrank_span_singleton hu_ne]
  have hNotSmooth : ¬ IsDifferentiallySmooth (ZMod 3) C := fun hC ↦ by
    let eMv : C ≃ₐ[ZMod 3] MvPolynomial (Fin 1) (ZMod 3) :=
      eDiag.symm.trans (eQ.trans (QuantumAffineSpace.allOnesAlgEquivMvPolynomial (ZMod 3) 1))
    exact not_isDifferentiallySmooth_zmod3_mvPolynomial ((IsDifferentiallySmooth.congr eMv).mp hC)
  exact ⟨hGCA, hGSCA, fun l ↦ y_mem_degOneSq_of_linearIndependent hGSCA hIndep l, hRankY, hIndep,
    satisfiesRubianoMatrixCond_one M, satisfiesTrueAutCond_one M,
    by simpa using gkDim_diagGradedCliffordAlgebra M hDiag hIndep, hNotSmooth⟩

section CoordCrossGrading

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The defining ideal `coordCrossIdeal k` of the coordinate cross is homogeneous with respect to
`MvPolynomial.homogeneousSubmodule (Fin 2) k`. -/
theorem isHomogeneous_coordCrossIdeal (k : Type*) [CommRing k] :
    (coordCrossIdeal k).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) k) := by
  rw [coordCrossIdeal_def]
  refine Ideal.homogeneous_span _ _ fun p hp ↦ ?_
  rcases Set.mem_singleton_iff.mp hp with rfl
  have hX : ∀ i : Fin 2,
      (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈
        MvPolynomial.homogeneousSubmodule (Fin 2) k 1 := fun i ↦ by
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact Submodule.subset_span (Set.mem_range_self i)
  exact ⟨2, MvPolynomial.homogeneousSubmodule_mul 1 1 (Submodule.mul_mem_mul (hX 0) (hX 1))⟩

/-- Descended `ℕ`-grading on the singular coordinate-cross quotient `coordCrossQuotient k`. -/
noncomputable def coordCrossNatGrading (k : Type*) [CommRing k] :
    ℕ → Submodule k (coordCrossQuotient k) :=
  TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Fin 2) k) (coordCrossIdeal k)

/-- Definitional unfolding of `coordCrossNatGrading`. -/
theorem coordCrossNatGrading_def (k : Type*) [CommRing k] :
    coordCrossNatGrading k =
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin 2) k) (coordCrossIdeal k) := by rfl

/-- Internal `ℕ`-graded `k`-algebra instance on `coordCrossQuotient k`. -/
noncomputable instance instGradedAlgebraCoordCrossNatGrading (k : Type*) [CommRing k] :
    GradedAlgebra (coordCrossNatGrading k) := by
  rw [coordCrossNatGrading_def]
  exact TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (MvPolynomial.homogeneousSubmodule (Fin 2) k) (coordCrossIdeal k)
    (isHomogeneous_coordCrossIdeal k)

/-- Descended `ℤ`-grading on the singular coordinate-cross quotient `coordCrossQuotient k`,
placing `coordCrossGen i` in degree `1` and `coordCrossGen i ^ 2` in degree `2`. -/
noncomputable abbrev coordCrossGrading (k : Type*) [CommRing k] :
    ℤ → Submodule k (coordCrossQuotient k) :=
  natToIntGrading (coordCrossNatGrading k)

private lemma coordCrossGen_mem_grade_one (k : Type*) [CommRing k] (i : Fin 2) :
    (coordCrossGen i : coordCrossQuotient k) ∈ coordCrossGrading k 1 := by
  change coordCrossGen i ∈ natToIntGrading (coordCrossNatGrading k) ((1 : ℕ) : ℤ)
  rw [natToIntGrading_natCast, coordCrossNatGrading_def, coordCrossGen_def, coordCrossMk_def,
    Ideal.Quotient.mkₐ_eq_mk]
  refine TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ?_
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span (Set.mem_range_self i)

end CoordCrossGrading

/-- **Characteristic-zero singular quotient counterexample**: over `ℂ`, the coordinate-cross
quotient `coordCrossQuotient ℂ = ℂ[x_0, x_1] / ⟨x_0 x_1⟩` with `M = diagTwoMatrix ℂ`,
`x = coordCrossGen`, and `y_l = x_l ^ 2` is a `ℤ`-graded Clifford algebra (and graded skew
Clifford algebra at `μ = 1`) satisfying linear independence of `y`, disjointness of strict
upper-triangular products from `span (range y)`, all three equivalent conditions of the
linear-independence lemma, and both `SatisfiesRubianoMatrixCond` and `SatisfiesTrueAutCond`, yet
is not differentially smooth. -/
theorem counterexample_theo1_cor32_char_zero_quotient :
    let M := diagTwoMatrix ℂ (n := 2)
    let x : Fin 2 → coordCrossQuotient ℂ := coordCrossGen
    let y : Fin 2 → coordCrossQuotient ℂ := fun l ↦ (coordCrossGen l : coordCrossQuotient ℂ) ^ 2
    ∃ (𝒜 : ℤ → Submodule ℂ (coordCrossQuotient ℂ)) (_ : GradedAlgebra 𝒜),
      IsGradedCliffordAlgebra ℂ M 𝒜 x y ∧
      IsGradedSkewCliffordAlgebra ℂ (fun _ _ ↦ 1) M 𝒜 x y ∧
      LinearIndependent ℂ y ∧
      Disjoint
        (Submodule.span ℂ {c : coordCrossQuotient ℂ | ∃ i j : Fin 2, i < j ∧ c = x i * x j})
        (Submodule.span ℂ (Set.range y)) ∧
      (∀ l : Fin 2, y l ∈ degOneSqSubmodule ℂ 𝒜) ∧
      Module.finrank ℂ
        (Submodule.span ℂ
          {c : coordCrossQuotient ℂ | ∃ i j : Fin 2, c = skewCliffordYMatrix M y i j}) = 2 ∧
      LinearIndependent ℂ M ∧
      SatisfiesRubianoMatrixCond (fun _ _ ↦ 1) M ∧
      SatisfiesTrueAutCond (fun _ _ ↦ 1) M ∧
      ¬ IsDifferentiallySmooth ℂ (coordCrossQuotient ℂ) := by
  dsimp only
  let M := diagTwoMatrix ℂ (n := 2)
  let x : Fin 2 → coordCrossQuotient ℂ := coordCrossGen
  let y : Fin 2 → coordCrossQuotient ℂ := fun l ↦ (coordCrossGen l : coordCrossQuotient ℂ) ^ 2
  let 𝒜 := coordCrossGrading ℂ
  have hGCA : IsGradedCliffordAlgebra ℂ M 𝒜 x y :=
    { isSymm := fun l ↦ (isDiag_diagTwoMatrix ℂ l).isSymm
      x_mem := coordCrossGen_mem_grade_one ℂ
      y_mem := fun l ↦ by
        change x l ^ 2 ∈ 𝒜 (1 + 1); rw [sq]
        exact SetLike.mul_mem_graded (coordCrossGen_mem_grade_one ℂ l)
          (coordCrossGen_mem_grade_one ℂ l)
      adjoin_eq_top := eq_top_iff.mpr <| by
        rw [← adjoin_coordCrossGen_eq_top ℂ]; exact Algebra.adjoin_mono Set.subset_union_left
      anticomm_rel := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; rw [← sq, ← two_smul ℂ]; symm
          rw [Finset.sum_eq_single i (fun _ _ hli ↦ by simp [M, Ne.symm hli])
            (absurd (Finset.mem_univ i))]
          simp [M, x, y]
        · rw [coordCrossGen_mul_eq_zero hij, coordCrossGen_mul_eq_zero (Ne.symm hij), add_zero]
          exact (Finset.sum_eq_zero fun l _ ↦ by
            rw [show M l i j = 0 from isDiag_diagTwoMatrix ℂ l hij, zero_smul]).symm
      y_central := fun l ↦ Subalgebra.mem_center_iff.mpr fun a ↦ mul_comm a (y l) }
  have hGSCA := hGCA.toIsGradedSkewCliffordAlgebra
  have hy_indep : LinearIndependent ℂ y := linearIndependent_coordCrossGen_sq ℂ
  have hquad_disj : Disjoint
      (Submodule.span ℂ {c : coordCrossQuotient ℂ | ∃ i j : Fin 2, i < j ∧ c = x i * x j})
      (Submodule.span ℂ (Set.range y)) := by
    have hbot : Submodule.span ℂ
        {c : coordCrossQuotient ℂ | ∃ i j : Fin 2, i < j ∧ c = x i * x j} = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨i, j, hij, rfl⟩
      exact coordCrossGen_mul_eq_zero (ne_of_lt hij)
    rw [hbot]; exact disjoint_bot_left
  have hIndepM : LinearIndependent ℂ M := linearIndependent_diagTwoMatrix ℂ 2
  have hDegOneSq : ∀ l : Fin 2, y l ∈ degOneSqSubmodule ℂ 𝒜 :=
    fun l ↦ y_mem_degOneSq_of_linearIndependent hGSCA hIndepM l
  have hRankY : Module.finrank ℂ
      (Submodule.span ℂ
        {c : coordCrossQuotient ℂ | ∃ i j : Fin 2, c = skewCliffordYMatrix M y i j}) = 2 :=
    ((tfae_skewClifford_independent hGSCA hy_indep hquad_disj).out 3 2).mp hIndepM
  exact ⟨𝒜, inferInstance, hGCA, hGSCA, hy_indep, hquad_disj, hDegOneSq, hRankY, hIndepM,
    satisfiesRubianoMatrixCond_one M, satisfiesTrueAutCond_one M,
    not_isDifferentiallySmooth_coordCrossQuotient_complex⟩

end Counterexamples

/-! ### 4. Diagonal and Congruence-Diagonal Smoothness Criteria and Non-Vacuity Witnesses -/

section SmoothnessTheorems

/-- Canonical `k`-algebra isomorphism from `QuantumAffineSpace (cliffordToQuantumParam μ)` onto
any nontrivial graded skew Clifford algebra `(C, μ, M, 𝒜, x, y)` of Gelfand–Kirillov dimension
`n` whose defining matrices `M l` are diagonal and `k`-linearly independent. -/
noncomputable def diagSkewCliffordAlgEquiv {k C : Type*} [Field k] [Ring C] [Algebra k C]
    [Nontrivial C] {n : ℕ} {μ : Matrix (Fin n) (Fin n) k}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {x y : Fin n → C} (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y)
    (hDiag : ∀ l : Fin n, (M l).IsDiag) (hIndep : LinearIndependent k M)
    (hGK : Algebra.gkDim k C = (n : EReal)) :
    QuantumAffineSpace (cliffordToQuantumParam μ) ≃ₐ[k] C :=
  AlgEquiv.ofBijective (diagSkewCliffordLift h hDiag)
    (bijective_of_surjective_quantumAffineSpace
      (isMultAntisymmetric_cliffordToQuantumParam h.isSkewParam)
      (diagSkewCliffordLift h hDiag)
      (diagSkewCliffordLift_surjective h hDiag hIndep)
      hGK)

@[simp, grind =]
theorem diagSkewCliffordAlgEquiv_gen {k C : Type*} [Field k] [Ring C] [Algebra k C]
    [Nontrivial C] {n : ℕ} {μ : Matrix (Fin n) (Fin n) k}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {x y : Fin n → C} (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y)
    (hDiag : ∀ l : Fin n, (M l).IsDiag) (hIndep : LinearIndependent k M)
    (hGK : Algebra.gkDim k C = (n : EReal)) (i : Fin n) :
    diagSkewCliffordAlgEquiv h hDiag hIndep hGK (QuantumAffineSpace.gen i) = x i := by
  change diagSkewCliffordLift h hDiag (QuantumAffineSpace.gen i) = x i
  exact diagSkewCliffordLift_gen h hDiag i

@[simp]
theorem diagSkewCliffordAlgEquiv_symm_x {k C : Type*} [Field k] [Ring C] [Algebra k C]
    [Nontrivial C] {n : ℕ} {μ : Matrix (Fin n) (Fin n) k}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {x y : Fin n → C} (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y)
    (hDiag : ∀ l : Fin n, (M l).IsDiag) (hIndep : LinearIndependent k M)
    (hGK : Algebra.gkDim k C = (n : EReal)) (i : Fin n) :
    (diagSkewCliffordAlgEquiv h hDiag hIndep hGK).symm (x i) = QuantumAffineSpace.gen i := by
  apply (diagSkewCliffordAlgEquiv h hDiag hIndep hGK).injective
  rw [AlgEquiv.apply_symm_apply, diagSkewCliffordAlgEquiv_gen]

/-- **Diagonal graded skew Clifford smoothness criterion (matrix-independence form)**: over a
field `k` of characteristic zero, every nontrivial `n`-generator graded skew Clifford algebra `C`
of Gelfand–Kirillov dimension `n` whose defining matrices `M l` are diagonal and `k`-linearly
independent is differentially smooth under standard Lean axioms. -/
theorem isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_isDiag {k C : Type*}
    [Field k] [CharZero k] [Ring C] [Algebra k C] [Nontrivial C] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y)
    (hDiag : ∀ l : Fin n, (M l).IsDiag) (hIndep : LinearIndependent k M)
    (hGK : Algebra.gkDim k C = (n : EReal)) :
    IsDifferentiallySmooth k C :=
  (IsDifferentiallySmooth.congr (diagSkewCliffordAlgEquiv h hDiag hIndep hGK)).mp
    (isDifferentiallySmooth_quantumAffineSpace _
      (isMultAntisymmetric_cliffordToQuantumParam h.isSkewParam))

/-- **Diagonal graded skew Clifford smoothness criterion (`Y`-span rank form)**: over a field `k`
of characteristic zero, every nontrivial `n`-generator graded skew Clifford algebra `C` of
Gelfand–Kirillov dimension `n` whose defining matrices `M l` are diagonal and whose `Y`-matrix
entries span an `n`-dimensional `k`-subspace is differentially smooth under standard Lean
axioms. -/
theorem isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_finrank_Y {k C : Type*}
    [Field k] [CharZero k] [Ring C] [Algebra k C] [Nontrivial C] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y)
    (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (hRank : Module.finrank k
      (Submodule.span k {c : C | ∃ i j : Fin n, c = skewCliffordYMatrix M y i j}) = n)
    (hGK : Algebra.gkDim k C = (n : EReal)) :
    IsDifferentiallySmooth k C :=
  isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_isDiag h hDiag
    (linearIndependent_of_finrank_span_Y hRank) hGK

/-- **Diagonal graded skew Clifford smoothness criterion (`(C_1)^2` membership form)**: over a
field `k` of characteristic zero, every nontrivial `n`-generator graded skew Clifford algebra `C`
of Gelfand–Kirillov dimension `n` with `k`-linearly independent `y`, strict upper-triangular
products disjoint from `span (range y)`, diagonal `M l`, and `y l ∈ degOneSqSubmodule k 𝒜` is
differentially smooth under standard Lean axioms. -/
theorem isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_degOneSq {k C : Type*}
    [Field k] [CharZero k] [Ring C] [Algebra k C] [Nontrivial C] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y)
    (hy_indep : LinearIndependent k y)
    (hquad_disj : Disjoint
      (Submodule.span k {c : C | ∃ i j : Fin n, i < j ∧ c = x i * x j})
      (Submodule.span k (Set.range y)))
    (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (hy_mem : ∀ l : Fin n, y l ∈ degOneSqSubmodule k 𝒜)
    (hGK : Algebra.gkDim k C = (n : EReal)) :
    IsDifferentiallySmooth k C :=
  isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_isDiag h hDiag
    (((tfae_skewClifford_independent h hy_indep hquad_disj).out 1 3).mp hy_mem) hGK

/-- Over a field `k` of characteristic zero, the universal `GradedCliffordAlgebra k M` associated
to any `k`-linearly independent family `M` of diagonal `n × n` matrices is differentially smooth
under standard Lean axioms. -/
theorem isDifferentiallySmooth_diagGradedCliffordAlgebra {k : Type*} [Field k] [CharZero k]
    {n : ℕ} {M : Fin n → Matrix (Fin n) (Fin n) k}
    (hDiag : ∀ l : Fin n, (M l).IsDiag) (hIndep : LinearIndependent k M) :
    IsDifferentiallySmooth k (GradedCliffordAlgebra k M) :=
  (IsDifferentiallySmooth.congr (diagGradedCliffordAlgEquiv M hDiag hIndep)).mp
    (isDifferentiallySmooth_quantumAffineSpace _
      (isMultAntisymmetric_cliffordToQuantumParam isSkewParamMatrix_one))

/-- **Congruence-diagonalizable graded Clifford smoothness criterion**: over a field `k` of
characteristic zero, if `M_1, …, M_n` are `k`-linearly independent `n × n` matrices simultaneously
diagonalized by congruence under `P ∈ GL_n(k)`, then `GradedCliffordAlgebra k M` has
Gelfand–Kirillov dimension `n` and is differentially smooth under standard Lean axioms. -/
theorem isDifferentiallySmooth_congruenceDiag_gradedCliffordAlgebra {k : Type*} [Field k]
    [CharZero k] {n : ℕ} {M : Fin n → Matrix (Fin n) (Fin n) k}
    (hIndep : LinearIndependent k M) (P : Matrix.GeneralLinearGroup (Fin n) k)
    (hDiag : ∀ l : Fin n, (congruentMatrices P M l).IsDiag) :
    Algebra.gkDim k (GradedCliffordAlgebra k M) = (n : EReal) ∧
      IsDifferentiallySmooth k (GradedCliffordAlgebra k M) := by
  have hIndepP : LinearIndependent k (congruentMatrices P M) :=
    (linearIndependent_congruentMatrices_iff P M).mpr hIndep
  let e := GradedCliffordAlgebra.congruenceAlgEquiv P M
  exact ⟨(Algebra.gkDim_congr e).symm.trans (gkDim_diagGradedCliffordAlgebra _ hDiag hIndepP),
    (IsDifferentiallySmooth.congr e).mp
      (isDifferentiallySmooth_diagGradedCliffordAlgebra hDiag hIndepP)⟩

/-- Over a field `k` of characteristic zero, every nontrivial `n`-generator graded Clifford
algebra `C` of Gelfand–Kirillov dimension `n` whose defining matrices `M l` are diagonal and
`k`-linearly independent is differentially smooth under standard Lean axioms. -/
theorem isDifferentiallySmooth_of_isGradedCliffordAlgebra_isDiag {k C : Type*}
    [Field k] [CharZero k] [Ring C] [Algebra k C] [Nontrivial C] {n : ℕ}
    {M : Fin n → Matrix (Fin n) (Fin n) k} {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜]
    {x y : Fin n → C} (h : IsGradedCliffordAlgebra k M 𝒜 x y)
    (hDiag : ∀ l : Fin n, (M l).IsDiag) (hIndep : LinearIndependent k M)
    (hGK : Algebra.gkDim k C = (n : EReal)) :
    IsDifferentiallySmooth k C :=
  isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_isDiag
    h.toIsGradedSkewCliffordAlgebra hDiag hIndep hGK

/-- Concrete non-diagonal graded Clifford instantiation: over any field `k` of characteristic zero
and for every parameter `lam : k` (including non-diagonal `lam ≠ 0`),
`GradedCliffordAlgebra k (example210M k lam)` has Gelfand–Kirillov dimension `2` and is
differentially smooth under standard Lean axioms. -/
theorem isDifferentiallySmooth_example210 (k : Type*) [Field k] [CharZero k] (lam : k) :
    Algebra.gkDim k (GradedCliffordAlgebra k (example210M k lam)) = 2 ∧
      IsDifferentiallySmooth k (GradedCliffordAlgebra k (example210M k lam)) := by
  simpa using isDifferentiallySmooth_congruenceDiag_gradedCliffordAlgebra
    (linearIndependent_example210M k lam) (example210Congruence lam)
    (isDiag_congruentMatrices_example210 lam).1

/-- Concrete joint-hypothesis non-vacuity witness over `ℚ` at `n = 2`: for the noncommutative skew
parameter matrix `μ` with `μ 0 1 = 2` and `μ 1 0 = 2⁻¹`, the algebra
`C = QuantumAffineSpace (cliffordToQuantumParam μ)` jointly satisfies
`IsGradedSkewCliffordAlgebra`, diagonality and `ℚ`-linear independence of `diagTwoMatrix ℚ`,
`gkDim ℚ C = 2`, noncommutativity `x 0 * x 1 ≠ x 1 * x 0`, and `IsDifferentiallySmooth ℚ C`. -/
theorem nonvacuous_diagSkewClifford_rat :
    let μ : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i < j then 2 else 2⁻¹
    let q := cliffordToQuantumParam μ
    let C := QuantumAffineSpace q
    let 𝒜 := natToIntGrading (QuantumAffineSpace.grade q)
    let x : Fin 2 → C := QuantumAffineSpace.gen
    let y : Fin 2 → C := fun l ↦ (QuantumAffineSpace.gen l) ^ 2
    IsGradedSkewCliffordAlgebra ℚ μ (diagTwoMatrix ℚ) 𝒜 x y ∧
      (∀ l : Fin 2, (diagTwoMatrix ℚ (n := 2) l).IsDiag) ∧
      LinearIndependent ℚ (diagTwoMatrix ℚ (n := 2)) ∧
      Algebra.gkDim ℚ C = 2 ∧
      x 0 * x 1 ≠ x 1 * x 0 ∧
      IsDifferentiallySmooth ℚ C := by
  dsimp only
  let μ : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i < j then 2 else 2⁻¹
  let q := cliffordToQuantumParam μ
  let C := QuantumAffineSpace q
  let 𝒜 := natToIntGrading (QuantumAffineSpace.grade q)
  let x : Fin 2 → C := QuantumAffineSpace.gen
  let y : Fin 2 → C := fun l ↦ (QuantumAffineSpace.gen l) ^ 2
  have hμ : IsSkewParamMatrix μ :=
    ⟨fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp only [μ, Matrix.of_apply] <;>
          exact isUnit_iff_ne_zero.mpr (by norm_num),
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [μ],
      fun i ↦ by fin_cases i <;> simp [μ]⟩
  have hGSCA : IsGradedSkewCliffordAlgebra ℚ μ (diagTwoMatrix ℚ) 𝒜 x y :=
    isGradedSkewCliffordAlgebra_quantumAffineSpace hμ
  have hDiag : ∀ l : Fin 2, (diagTwoMatrix ℚ (n := 2) l).IsDiag := isDiag_diagTwoMatrix ℚ
  have hIndep : LinearIndependent ℚ (diagTwoMatrix ℚ (n := 2)) :=
    linearIndependent_diagTwoMatrix ℚ 2
  have hGK : Algebra.gkDim ℚ C = ((2 : ℕ) : EReal) := gkDim_quantumAffineSpace q
  have hNoncomm : x 0 * x 1 ≠ x 1 * x 0 := fun hEq ↦ by
    have hq : q.IsMultAntisymmetric := isMultAntisymmetric_cliffordToQuantumParam hμ
    have h10 : x 1 * x 0 = (-2⁻¹ : ℚ) • (x 0 * x 1) := by
      change QuantumAffineSpace.gen 1 * QuantumAffineSpace.gen 0 = _
      rw [QuantumAffineSpace.gen_mul_gen hq 0 1]; simp [q, μ, x]
    rw [h10, show x 0 * x 1 = QuantumAffineSpace.basis (Pi.single 0 1 + Pi.single 1 1) from
      QuantumAffineSpace.gen_mul_gen_of_le (by decide : (0 : Fin 2) ≤ 1)] at hEq
    have hc := congrArg (QuantumAffineSpace.coeff (Pi.single 0 1 + Pi.single 1 1)) hEq
    rw [QuantumAffineSpace.coeff_basis_self, map_smul, QuantumAffineSpace.coeff_basis_self,
      smul_eq_mul, mul_one] at hc
    norm_num at hc
  exact ⟨hGSCA, hDiag, hIndep, by simpa using hGK, hNoncomm,
    isDifferentiallySmooth_of_isGradedSkewCliffordAlgebra_isDiag hGSCA hDiag hIndep hGK⟩

end SmoothnessTheorems

end Papers.arxiv_2511_15113
