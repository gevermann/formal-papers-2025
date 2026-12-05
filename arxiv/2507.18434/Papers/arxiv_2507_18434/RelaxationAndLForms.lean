module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Guessing
   sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
   convex sets", arXiv:2507.18434v1, https://arxiv.org/abs/2507.18434. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SchweighoferRelaxation
public import Papers.arxiv_2507_18434.DescentTopFormulas

import PaperLib.Optimization.Conic.RealZeroStability
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrahedral Relaxation, Real-Zero Liftings, and Eulerian $L$-Forms

Formalization of the rigidly convex sets of multivariate Pascal polynomials, Schweighofer's
spectrahedral relaxation bindings for multivariate Eulerian polynomials, the sign counterexample
for the degree-$(2,1)$ $L$-form formula, the real-zero property of the dehomogenized multivariate
Eulerian polynomials, explicit closed forms and diagonal sums for Eulerian $L$-forms up to
degree $3$, and the diagonal linear matrix pencil root-bounding procedure from Sections 1 and 4--7
of Alejandro González Nevado, *Guessing sequences of eigenvectors for LMPs defining spectrahedral
relaxations of Eulerian rigidly convex sets* (`arXiv:2507.18434v1`), under standard Lean axioms.

## Main declarations

* **Pascal rigidly convex set & Eulerian relaxation bindings**: `isRealZero_pascalMultivariate`,
  `openRigidlyConvexSet_pascalMultivariate`, `rigidlyConvexSet_pascalMultivariate`,
  `eulerianLForm`, `eulerianSpectrahedralMatrix₀`, `eulerianSpectrahedralMatrix`,
  `eulerianSpectrahedron`.
* **Erratum counterexample (`Computation 4.5`)**: `erratumLFormPoly`,
  `isRealZero_erratumLFormPoly`, `erratumLForm_counterexample`, `erratumLForm_paper_formula_eq`,
  `erratumLForm_paper_formula_ne`.
* **Real-zero property and spectrahedral inclusion**: `isRealZero_eulerianMultivariate`,
  `rigidlyConvexSet_eulerianMultivariate_subset_eulerianSpectrahedron`.
* **Eulerian $L$-form formulas and diagonal sums**: `eulerianLForm_one`, `eulerianLForm_X`,
  `eulerianLForm_X_sq`, `eulerianLForm_X_mul_X`, `eulerianLForm_X_cube`,
  `eulerianLForm_X_sq_mul_X_lt`, `eulerianLForm_X_sq_mul_X_gt`, `eulerianLForm_X_mul_X_mul_X`,
  `eulerianLForm_X_sq_mul_X_eq_mul`, `sum_eulerianLForm_X`, `sum_eulerianLForm_X_mul`,
  `sum_eulerianLForm_X_sq_mul`, `sum_eulerianLForm_X_mul_X_mul`.
* **Diagonal LMP and root-bounding procedure**: `eulerianDiagCoordMatrix`,
  `eulerianDiagPencil`, `diag_mem_eulerianSpectrahedron_iff`, `lmi_ray_quadratic_nonneg`,
  `lmi_ray_quadratic_ineq`, `dotProduct_eulerianSpectrahedralMatrix₀_mulVec`,
  `dotProduct_eulerianDiagCoordMatrix_mulVec`, `diag_root_mem_rigidlyConvexSet`,
  `diag_root_mem_eulerianSpectrahedron`,
  `dotProduct_eulerianSpectrahedralMatrix₀_pos_of_diag_pos`,
  `neg_div_le_rightmostEulerianRoot`, `div_le_abs_leftmostEulerianRoot`.

## Source correspondence

* `main.tex:220–236` (Definitions 1.2--1.3, Construction 1.4): `isRealZero_pascalMultivariate`,
  `openRigidlyConvexSet_pascalMultivariate`, `rigidlyConvexSet_pascalMultivariate`.
* `main.tex:284–341` (Section 4, Definition 4.6, Theorem 4.7): `eulerianLForm`,
  `eulerianSpectrahedralMatrix₀`, `eulerianSpectrahedralMatrix`, `eulerianSpectrahedron`.
* `main.tex:308–310` (Computation 4.5): `erratumLFormPoly`, `isRealZero_erratumLFormPoly`,
  `erratumLForm_counterexample`, `erratumLForm_paper_formula_ne`.
* `main.tex:345–365` (Section 5, Corollary 5.3): `isRealZero_eulerianMultivariate`,
  `rigidlyConvexSet_eulerianMultivariate_subset_eulerianSpectrahedron`.
* `main.tex:404–416` (Section 6, Computation 6.4): `eulerianLForm_one`, `eulerianLForm_X`,
  `eulerianLForm_X_sq`, `eulerianLForm_X_mul_X`, `eulerianLForm_X_cube`,
  `eulerianLForm_X_sq_mul_X_lt`, `eulerianLForm_X_sq_mul_X_gt`, `eulerianLForm_X_mul_X_mul_X`.
* `main.tex:430–445` (Section 7, Notations 7.1--7.2, Procedure `\label{procesobound}`):
  `eulerianDiagCoordMatrix`, `eulerianDiagPencil`, `diag_mem_eulerianSpectrahedron_iff`,
  `lmi_ray_quadratic_ineq`, `diag_root_mem_rigidlyConvexSet`, `neg_div_le_rightmostEulerianRoot`,
  `div_le_abs_leftmostEulerianRoot`.

## Formalization Notes

* `main.tex:310` (Computation 4.5): The formula for $L_p(x_i^2 x_j)$ ($i < j$) states
  $+ a_i a_{ij}$ in place of the true $- a_i a_{ij}$ sign (while the subsequent specialization in
  Computation 6.4 uses the true sign). Formalized and refuted on the real-zero polynomial
  `erratumLFormPoly = (1 + X_0)^2 (1 + X_1)` via `erratumLForm_counterexample` and
  `erratumLForm_paper_formula_ne`.
-/

public section

namespace Papers.arxiv_2507_18434

/-! ### 1. Pascal Orthant Rigidly Convex Set and Eulerian Relaxation Bindings -/

section PascalAndBindings

/-- Every multivariate Pascal polynomial $\prod_{j=0}^{n-1} (1 + X_j)$ is a real-zero
polynomial. -/
theorem isRealZero_pascalMultivariate (n : ℕ) : (pascalMultivariate n).IsRealZero := by
  rw [pascalMultivariate_def]
  exact MvPolynomial.isRealZero_prod Finset.univ _ fun j _ ↦ MvPolynomial.isRealZero_one_add_X j

/-- The open rigidly convex set of `pascalMultivariate n` is the shifted open positive orthant
`{x : Fin n → ℝ | ∀ i, -1 < x i}`. -/
theorem openRigidlyConvexSet_pascalMultivariate (n : ℕ) :
    (pascalMultivariate n).openRigidlyConvexSet = {x : Fin n → ℝ | ∀ i : Fin n, -1 < x i} := by
  ext x
  simp only [MvPolynomial.mem_openRigidlyConvexSet_iff, MvPolynomial.eval_rayPoly,
    Set.mem_ofPred_eq, pascalMultivariate_def, map_prod, map_add, map_one,
    MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies]
  refine ⟨fun h i ↦ ?_, fun hx r ⟨hr0, hr1⟩ i ↦ ?_⟩
  · by_contra hle
    push Not at hle
    have hxi_neg : x i < 0 := by linarith
    let r : ℝ := (-x i)⁻¹
    have hr0 : 0 ≤ r := inv_nonneg.mpr (by linarith)
    have hr1 : r ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
    refine h r ⟨hr0, hr1⟩ i ?_
    dsimp [r]
    have hne : x i ≠ 0 := hxi_neg.ne
    field_simp [hne]
    ring
  · have hxi := hx i
    rcases le_or_gt 0 (x i) with hnn | hneg
    · exact (by nlinarith : 0 < 1 + r * x i).ne'
    · exact (by nlinarith : 0 < 1 + r * x i).ne'

/-- The closed rigidly convex set of `pascalMultivariate n` is the shifted closed positive orthant
`{x : Fin n → ℝ | ∀ i, -1 ≤ x i}`. -/
theorem rigidlyConvexSet_pascalMultivariate (n : ℕ) :
    (pascalMultivariate n).rigidlyConvexSet = {x : Fin n → ℝ | ∀ i : Fin n, -1 ≤ x i} := by
  rw [← MvPolynomial.closure_openRigidlyConvexSet (isRealZero_pascalMultivariate n),
    openRigidlyConvexSet_pascalMultivariate]
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · have hclosed : IsClosed {y : Fin n → ℝ | ∀ i : Fin n, -1 ≤ y i} := by
      have heq : {y : Fin n → ℝ | ∀ i : Fin n, -1 ≤ y i} =
          ⋂ i : Fin n, {y : Fin n → ℝ | -1 ≤ y i} := by ext y; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    exact closure_minimal (fun y (hy : ∀ i, -1 < y i) i ↦ le_of_lt (hy i)) hclosed
  · let seq : ℕ → Fin n → ℝ := fun m i ↦ x i + ((m : ℝ) + 1)⁻¹
    have hmem : ∀ m : ℕ, seq m ∈ {y : Fin n → ℝ | ∀ i : Fin n, -1 < y i} := fun m i ↦ by
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith [hx i]
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have htend : Filter.Tendsto seq Filter.atTop (nhds x) := by
      rw [tendsto_pi_nhds]
      intro i
      simpa [seq] using (tendsto_const_nhds (x := x i)).add hinv
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Schweighofer's $L$-form associated with the dehomogenized multivariate Eulerian polynomial
`eulerianMultivariate n`. -/
noncomputable def eulerianLForm (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  MvPolynomial.schweighoferLForm (eulerianMultivariate n)

theorem eulerianLForm_def (n : ℕ) :
    eulerianLForm n = MvPolynomial.schweighoferLForm (eulerianMultivariate n) := by rfl

/-- Constant matrix $M_{n,0}$ of Schweighofer's LMP for `eulerianMultivariate n`. -/
noncomputable def eulerianSpectrahedralMatrix₀ (n : ℕ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  MvPolynomial.schweighoferConstMatrix (eulerianMultivariate n)

theorem eulerianSpectrahedralMatrix₀_def (n : ℕ) :
    eulerianSpectrahedralMatrix₀ n =
      MvPolynomial.schweighoferConstMatrix (eulerianMultivariate n) := by rfl

@[simp, grind =]
theorem eulerianSpectrahedralMatrix₀_apply (n : ℕ) (r s : Option (Fin n)) :
    eulerianSpectrahedralMatrix₀ n r s =
      MvPolynomial.schweighoferConstMatrix (eulerianMultivariate n) r s := by rfl

/-- Coordinate matrix $M_{n, i+1}$ (`i : Fin n`) of Schweighofer's LMP for
`eulerianMultivariate n`. -/
noncomputable def eulerianSpectrahedralMatrix (n : ℕ) (i : Fin n) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  MvPolynomial.schweighoferCoordMatrix (eulerianMultivariate n) i

theorem eulerianSpectrahedralMatrix_def (n : ℕ) (i : Fin n) :
    eulerianSpectrahedralMatrix n i =
      MvPolynomial.schweighoferCoordMatrix (eulerianMultivariate n) i := by rfl

@[simp, grind =]
theorem eulerianSpectrahedralMatrix_apply (n : ℕ) (i : Fin n) (r s : Option (Fin n)) :
    eulerianSpectrahedralMatrix n i r s =
      MvPolynomial.schweighoferCoordMatrix (eulerianMultivariate n) i r s := by rfl

/-- Spectrahedral relaxation $S(A_n(\mathbf{x}, \mathbf{1}))$ of the Eulerian rigidly convex
set in $\mathbb{R}^n$. -/
noncomputable def eulerianSpectrahedron (n : ℕ) : Set (Fin n → ℝ) :=
  MvPolynomial.schweighoferSpectrahedron (eulerianMultivariate n)

theorem eulerianSpectrahedron_def (n : ℕ) :
    eulerianSpectrahedron n =
      MvPolynomial.schweighoferSpectrahedron (eulerianMultivariate n) := by rfl

@[simp, grind =]
theorem mem_eulerianSpectrahedron_iff {n : ℕ} {a : Fin n → ℝ} :
    a ∈ eulerianSpectrahedron n ↔
      (MvPolynomial.schweighoferPencil (eulerianMultivariate n) a).PosSemidef := by
  rw [eulerianSpectrahedron_def, MvPolynomial.mem_schweighoferSpectrahedron_iff]

end PascalAndBindings

/-! ### 2. Erratum Counterexample for Computation 4.5 -/

section ErratumCounterexample

/-- Real-zero polynomial $(1 + X_0)^2 (1 + X_1) \in \mathbb{R}[X_0, X_1]$ refuting the
$+a_i a_{ij}$ sign candidate in Schweighofer's $(2,1)$ $L$-form formula. -/
noncomputable def erratumLFormPoly : MvPolynomial (Fin 2) ℝ :=
  (1 + MvPolynomial.X 0) ^ 2 * (1 + MvPolynomial.X 1)

theorem erratumLFormPoly_def :
    erratumLFormPoly = (1 + MvPolynomial.X 0) ^ 2 * (1 + MvPolynomial.X 1) := by rfl

/-- `erratumLFormPoly` is a genuine real-zero polynomial. -/
theorem isRealZero_erratumLFormPoly : erratumLFormPoly.IsRealZero := by
  rw [erratumLFormPoly_def, sq]
  exact ((MvPolynomial.isRealZero_one_add_X 0).mul
    (MvPolynomial.isRealZero_one_add_X 0)).mul (MvPolynomial.isRealZero_one_add_X 1)

private lemma eval_zero_erratumLFormPoly : MvPolynomial.eval 0 erratumLFormPoly = 1 := by
  simp [erratumLFormPoly_def]

private lemma erratumLFormPoly_eq_sum :
    erratumLFormPoly =
      MvPolynomial.monomial 0 (1 : ℝ) +
        MvPolynomial.monomial (Finsupp.single 0 1) (2 : ℝ) +
        MvPolynomial.monomial (Finsupp.single 1 1) (1 : ℝ) +
        MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℝ) +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (2 : ℝ) +
        MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (1 : ℝ) := by
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial 0 1 := by
    rw [← map_one MvPolynomial.C, MvPolynomial.monomial_zero']
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
  have hX0_2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 2) 1 := MvPolynomial.X_pow_eq_monomial
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [hX0, hX1, MvPolynomial.monomial_mul_monomial, mul_one]
  have hX001 : (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 := by
    rw [hX0_2, hX1, MvPolynomial.monomial_mul_monomial, mul_one]
  have hc2 : ∀ p : MvPolynomial (Fin 2) ℝ, ∀ α, p = MvPolynomial.monomial α 1 →
      (2 : MvPolynomial (Fin 2) ℝ) * p = MvPolynomial.monomial α 2 := fun p α hp ↦ by
    rw [hp, (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 2).symm,
      MvPolynomial.C_mul_monomial, mul_one]
  rw [← h1, ← hX1, ← hX0_2, ← hX001, ← hc2 _ _ hX0, ← hc2 _ _ hX01, erratumLFormPoly_def]
  ring

private lemma coeff_erratumLFormPoly_eq (α : Fin 2 →₀ ℕ) :
    erratumLFormPoly.coeff α =
      (if (0 : Fin 2 →₀ ℕ) = α then 1 else 0) +
        (if Finsupp.single 0 1 = α then 2 else 0) +
        (if Finsupp.single 1 1 = α then 1 else 0) +
        (if Finsupp.single 0 2 = α then 1 else 0) +
        (if Finsupp.single 0 1 + Finsupp.single 1 1 = α then 2 else 0) +
        (if Finsupp.single 0 2 + Finsupp.single 1 1 = α then 1 else 0) := by
  rw [erratumLFormPoly_eq_sum]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_monomial]

/-- True value of Schweighofer's $L$-form on `erratumLFormPoly` at `X 0 ^ 2 * X 1`: it vanishes
(`1 - 2*2 - 1*1 + 2^2*1 = 0`). -/
theorem erratumLForm_counterexample :
    MvPolynomial.schweighoferLForm erratumLFormPoly (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) =
      0 := by
  rw [MvPolynomial.schweighoferLForm_X_sq_mul_X eval_zero_erratumLFormPoly
    (by decide : (0 : Fin 2) ≠ 1)]
  simp [coeff_erratumLFormPoly_eq, Finsupp.ext_iff, Fin.forall_fin_two]
  norm_num

/-- The candidate signed formula $a_{001} + a_0 a_{01} - a_1 a_{00} + a_0^2 a_1$ evaluates to
$8$ on `erratumLFormPoly`. -/
theorem erratumLForm_paper_formula_eq :
    erratumLFormPoly.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) +
        erratumLFormPoly.coeff (Finsupp.single 0 1) *
          erratumLFormPoly.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) -
        erratumLFormPoly.coeff (Finsupp.single 1 1) *
          erratumLFormPoly.coeff (Finsupp.single 0 2) +
        erratumLFormPoly.coeff (Finsupp.single 0 1) ^ 2 *
          erratumLFormPoly.coeff (Finsupp.single 1 1) = 8 := by
  simp [coeff_erratumLFormPoly_eq, Finsupp.ext_iff, Fin.forall_fin_two]
  norm_num

/-- Refutation of the $+a_i a_{ij}$ sign candidate: $a_{001} + a_0 a_{01} - a_1 a_{00} + a_0^2 a_1$
evaluates to $8 \neq 0$ on `erratumLFormPoly`, disagreeing with `erratumLForm_counterexample`. -/
theorem erratumLForm_paper_formula_ne :
    erratumLFormPoly.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) +
        erratumLFormPoly.coeff (Finsupp.single 0 1) *
          erratumLFormPoly.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) -
        erratumLFormPoly.coeff (Finsupp.single 1 1) *
          erratumLFormPoly.coeff (Finsupp.single 0 2) +
        erratumLFormPoly.coeff (Finsupp.single 0 1) ^ 2 *
          erratumLFormPoly.coeff (Finsupp.single 1 1) ≠ 0 := by
  rw [erratumLForm_paper_formula_eq]
  norm_num

end ErratumCounterexample

/-! ### 3. Real-Zero Property of Dehomogenized Multivariate Eulerian Polynomials -/

section RealZeroEulerian

private lemma aeval_mul_eq_pow_mul {τ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {d : ℕ} {φ : MvPolynomial τ R} (hφ : φ.IsHomogeneous d) (t : S)
    (x : τ → S) :
    MvPolynomial.aeval (fun i ↦ t * x i) φ = t ^ d * MvPolynomial.aeval x φ := by
  classical
  rw [← φ.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  have hpow : ∏ a ∈ s.support, (t * x a) ^ s a =
      (∏ a ∈ s.support, t ^ s a) * ∏ a ∈ s.support, x a ^ s a := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ mul_pow t (x a) (s a)
  rw [hpow, Finset.prod_pow_eq_pow_sum, ← hφ.degree_eq_sum_deg_support hs]
  ring

private lemma natDegree_aeval_le_of_natDegree_le_one {σ : Type*} {d : ℕ}
    (F : MvPolynomial σ ℝ) (hF : F.totalDegree ≤ d)
    (f : σ → Polynomial ℝ) (hf : ∀ v, (f v).natDegree ≤ 1) :
    (MvPolynomial.aeval f F).natDegree ≤ d := by
  classical
  rw [← F.support_sum_monomial_coeff, map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Finsupp.prod]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hle_sum : (∑ v ∈ s.support, (f v ^ s v).natDegree) ≤ ∑ v ∈ s.support, s v := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    refine le_trans (Polynomial.natDegree_pow_le) ?_
    simpa only [mul_one] using Nat.mul_le_mul_left (s v) (hf v)
  exact le_trans hle_sum (le_trans (MvPolynomial.le_totalDegree hs) hF)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ} {l : ι → ℝ}
    (hg : ∀ i ∈ s, Filter.Tendsto (g i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ s, g i m) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma tendsto_coeff_mul {P Q : ℕ → Polynomial ℝ} {p q : Polynomial ℝ}
    (hP : ∀ k, Filter.Tendsto (fun m ↦ (P m).coeff k) Filter.atTop (nhds (p.coeff k)))
    (hQ : ∀ k, Filter.Tendsto (fun m ↦ (Q m).coeff k) Filter.atTop (nhds (q.coeff k)))
    (k : ℕ) :
    Filter.Tendsto (fun m ↦ (P m * Q m).coeff k) Filter.atTop (nhds ((p * q).coeff k)) := by
  simp_rw [Polynomial.coeff_mul]
  exact tendsto_finset_sum_real _ fun ab _ ↦ (hP ab.1).mul (hQ ab.2)

private lemma tendsto_coeff_aeval {σ : Type*} (F : MvPolynomial σ ℝ)
    (f : ℕ → σ → Polynomial ℝ) (fInf : σ → Polynomial ℝ)
    (hf : ∀ v k, Filter.Tendsto (fun m ↦ (f m v).coeff k) Filter.atTop
      (nhds ((fInf v).coeff k))) :
    ∀ k, Filter.Tendsto (fun m ↦ (MvPolynomial.aeval (f m) F).coeff k) Filter.atTop
      (nhds ((MvPolynomial.aeval fInf F).coeff k)) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    intro k
    simp_rw [MvPolynomial.aeval_C]
    exact tendsto_const_nhds
  | add p q hp hq =>
    intro k
    simp_rw [map_add, Polynomial.coeff_add]
    exact (hp k).add (hq k)
  | mul_X p v hp =>
    intro k
    simp_rw [map_mul, MvPolynomial.aeval_X]
    exact tendsto_coeff_mul hp (hf v) k

private lemma coeff_n_pInf_eulerian (n : ℕ) (b : Fin n → ℝ) :
    (MvPolynomial.aeval
        (Sum.elim (fun i : Fin n ↦ Polynomial.C (b i)) (fun _ : Fin n ↦ -Polynomial.X))
        (eulerianMultivariateHom n)).coeff n = (-1 : ℝ) ^ n := by
  classical
  let fInf : Fin n ⊕ Fin n → Polynomial ℝ :=
    Sum.elim (fun i : Fin n ↦ Polynomial.C (b i)) (fun _ : Fin n ↦ -Polynomial.X)
  have hhom := isHomogeneous_eulerianMultivariateHom n
  have hev0 := eval_zero_eulerianMultivariate n
  have hcomp :
      (MvPolynomial.aeval (0 : Fin n → ℝ)).comp
          (MvPolynomial.aeval
            (Sum.elim MvPolynomial.X (fun _ : Fin n ↦ (1 : MvPolynomial (Fin n) ℝ)))) =
        MvPolynomial.aeval (Sum.elim (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ 1)) := by
    ext v; rcases v with i | i <;> simp
  have hev_hom : MvPolynomial.eval (Sum.elim (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ 1))
      (eulerianMultivariateHom n) = 1 := by
    rw [← MvPolynomial.aeval_eq_eval]
    change MvPolynomial.aeval (Sum.elim (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ 1))
        (eulerianMultivariateHom n) = 1
    rw [← hcomp, AlgHom.comp_apply, ← eulerianMultivariate_def, MvPolynomial.aeval_eq_eval]
    exact hev0
  conv_lhs => rw [← (eulerianMultivariateHom n).support_sum_monomial_coeff, map_sum]
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ s ∈ (eulerianMultivariateHom n).support,
      (MvPolynomial.aeval fInf
          (MvPolynomial.monomial s ((eulerianMultivariateHom n).coeff s))).coeff n =
        (-1 : ℝ) ^ n *
          MvPolynomial.eval (Sum.elim (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ 1))
            (MvPolynomial.monomial s ((eulerianMultivariateHom n).coeff s)) := by
    intro s hs
    have hdeg_s : (∑ i : Fin n, s (Sum.inl i)) + ∑ i : Fin n, s (Sum.inr i) = n := by
      have hds := hhom.degree_eq_sum_deg_support hs
      rw [Finset.sum_subset (Finset.subset_univ s.support)
        (fun _ _ h ↦ Finsupp.notMem_support_iff.mp h), Fintype.sum_sum_type] at hds
      exact hds.symm
    have haev : MvPolynomial.aeval fInf
          (MvPolynomial.monomial s ((eulerianMultivariateHom n).coeff s)) =
        Polynomial.C ((eulerianMultivariateHom n).coeff s *
            (∏ i : Fin n, b i ^ s (Sum.inl i)) *
            (-1 : ℝ) ^ ∑ i : Fin n, s (Sum.inr i)) *
          Polynomial.X ^ (∑ i : Fin n, s (Sum.inr i)) := by
      rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fintype.prod_sum_type]
      simp only [fInf, Sum.elim_inl, Sum.elim_inr, ← Polynomial.C_pow, ← map_prod Polynomial.C]
      have hnegX : (∏ i : Fin n, (-Polynomial.X : Polynomial ℝ) ^ s (Sum.inr i)) =
          Polynomial.C ((-1 : ℝ) ^ ∑ i : Fin n, s (Sum.inr i)) *
            Polynomial.X ^ ∑ i : Fin n, s (Sum.inr i) := by
        have h1 : ∀ i : Fin n, (-Polynomial.X : Polynomial ℝ) ^ s (Sum.inr i) =
            Polynomial.C ((-1 : ℝ) ^ s (Sum.inr i)) * Polynomial.X ^ s (Sum.inr i) := fun i ↦ by
          rw [neg_eq_neg_one_mul, mul_pow,
            show (-1 : Polynomial ℝ) = Polynomial.C (-1) by rw [map_neg, map_one],
            ← Polynomial.C_pow]
        simp_rw [h1, Finset.prod_mul_distrib, ← map_prod Polynomial.C,
          Finset.prod_pow_eq_pow_sum]
      rw [hnegX]
      simp only [map_mul]
      ring
    have hev_s : MvPolynomial.eval (Sum.elim (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ 1))
          (MvPolynomial.monomial s ((eulerianMultivariateHom n).coeff s)) =
        (eulerianMultivariateHom n).coeff s * ∏ i : Fin n, (0 : ℝ) ^ s (Sum.inl i) := by
      rw [MvPolynomial.eval_monomial,
        Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fintype.prod_sum_type]
      simp
    rw [haev, hev_s, Polynomial.coeff_C_mul_X_pow]
    by_cases hsum : ∑ i : Fin n, s (Sum.inr i) = n
    · have hzero : ∀ i : Fin n, s (Sum.inl i) = 0 := by
        have hinl : ∑ i : Fin n, s (Sum.inl i) = 0 := by omega
        exact fun i ↦ Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hinl.le)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum.symm h)]
      simp only [hsum, hzero, pow_zero, Finset.prod_const_one, mul_one]
      ring
    · have hne : ∃ i : Fin n, s (Sum.inl i) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hinl : ∑ i : Fin n, s (Sum.inl i) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
        exact hsum (by omega)
      obtain ⟨i₀, hi₀⟩ := hne
      have hprod0 : (∏ i : Fin n, (0 : ℝ) ^ s (Sum.inl i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (zero_pow hi₀)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hsum), hprod0, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum,
    (eulerianMultivariateHom n).support_sum_monomial_coeff, hev_hom, mul_one]

/-- For every $n \in \mathbb{N}$, the dehomogenized multivariate Eulerian polynomial
`eulerianMultivariate n` is a real-zero polynomial. -/
theorem isRealZero_eulerianMultivariate (n : ℕ) : (eulerianMultivariate n).IsRealZero := by
  rw [MvPolynomial.isRealZero_iff_forall_aeval_im_eq_zero]
  refine ⟨by rw [eval_zero_eulerianMultivariate]; exact one_pos, ?_⟩
  intro b z hz
  by_cases hz0 : z = 0
  · rw [hz0, Complex.zero_im]
  have hhom := isHomogeneous_eulerianMultivariateHom n
  have hhyp : ∀ e : Fin n ⊕ Fin n → ℝ, (∀ v, 0 < e v) →
      (eulerianMultivariateHom n).IsHyperbolicInDir e :=
    (MvPolynomial.isHalfPlaneStable_map_real_iff_forall_pos_isHyperbolicInDir hhom).mp
      (isHalfPlaneStable_eulerianMultivariateHom n)
  let a : Fin n ⊕ Fin n → ℝ := Sum.elim b (fun _ : Fin n ↦ 0)
  let e : ℕ → Fin n ⊕ Fin n → ℝ :=
    fun m ↦ Sum.elim (fun _ : Fin n ↦ ((m : ℝ) + 1)⁻¹) (fun _ : Fin n ↦ 1)
  let f : ℕ → Fin n ⊕ Fin n → Polynomial ℝ :=
    fun m ↦ Sum.elim
      (fun i : Fin n ↦ Polynomial.C (b i) - Polynomial.C (((m : ℝ) + 1)⁻¹) * Polynomial.X)
      (fun _ : Fin n ↦ -Polynomial.X)
  let fInf : Fin n ⊕ Fin n → Polynomial ℝ :=
    Sum.elim (fun i : Fin n ↦ Polynomial.C (b i)) (fun _ : Fin n ↦ -Polynomial.X)
  let P : ℕ → Polynomial ℝ := fun m ↦ MvPolynomial.aeval (f m) (eulerianMultivariateHom n)
  let pInf : Polynomial ℝ := MvPolynomial.aeval fInf (eulerianMultivariateHom n)
  have hP_hyp : ∀ m, (P m).IsRealHyperbolic := fun m ↦ by
    refine Polynomial.isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun w hw hPw ↦ ?_
    have he_pos : ∀ v, 0 < e m v := fun v ↦ by rcases v with i | i <;> dsimp [e] <;> positivity
    have hdir := (MvPolynomial.isHyperbolicInDir_iff.mp (hhyp (e m) he_pos)).2 a w
    have hcomp :
        (Polynomial.aeval w).comp (MvPolynomial.aeval (f m)) =
          MvPolynomial.aeval (fun v ↦ (a v : ℂ) - w * (e m v : ℂ)) := by
      have hcoe : ∀ r : ℝ, algebraMap ℝ ℂ r = (r : ℂ) := fun _ ↦ rfl
      ext v
      rcases v with i | i
      · simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, f, a, e,
          Sum.elim_inl, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hcoe]
        ring
      · simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, f, a, e,
          Sum.elim_inr, map_neg, Polynomial.aeval_X, Complex.ofReal_zero, Complex.ofReal_one,
          zero_sub, mul_one]
    have hzero : MvPolynomial.aeval (fun v ↦ (a v : ℂ) - w * (e m v : ℂ))
        (eulerianMultivariateHom n) = 0 := by
      rw [← hcomp]
      exact hPw
    have him0 : w.im = 0 := hdir hzero
    linarith
  have hdeg_P : ∀ m, (P m).natDegree ≤ n := fun m ↦
    natDegree_aeval_le_of_natDegree_le_one (eulerianMultivariateHom n) hhom.totalDegree_le (f m)
      fun v ↦ by
        rcases v with i | i
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        · dsimp only [f, Sum.elim_inr]
          rw [Polynomial.natDegree_neg]
          exact Polynomial.natDegree_X_le
  have hdeg_pInf : pInf.natDegree ≤ n :=
    natDegree_aeval_le_of_natDegree_le_one (eulerianMultivariateHom n) hhom.totalDegree_le fInf
      fun v ↦ by
        rcases v with i | i
        · simp [fInf]
        · dsimp only [fInf, Sum.elim_inr]
          rw [Polynomial.natDegree_neg]
          exact Polynomial.natDegree_X_le
  have hinv_tend : Filter.Tendsto (fun m : ℕ ↦ -((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [one_div, neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hlim_f : ∀ v k,
      Filter.Tendsto (fun m ↦ (f m v).coeff k) Filter.atTop (nhds ((fInf v).coeff k)) := by
    intro v k
    rcases v with i | i
    · rcases k with _ | _ | k
      · simp [f, fInf]
      · simp only [f, fInf, Sum.elim_inl, Polynomial.coeff_sub, Polynomial.coeff_C_succ,
          Polynomial.coeff_C_mul_X, zero_sub]
        exact hinv_tend
      · simp [f, fInf, Polynomial.coeff_C_succ]
    · simp [f, fInf]
  have hpInf_hyp : pInf.IsRealHyperbolic :=
    Polynomial.isRealHyperbolic_of_tendsto_coeff hP_hyp hdeg_P hdeg_pInf
      (tendsto_coeff_aeval (eulerianMultivariateHom n) f fInf hlim_f)
  have hpInf_ne : pInf ≠ 0 := fun h0 ↦ by
    have hc := coeff_n_pInf_eulerian n b
    rw [show MvPolynomial.aeval fInf (eulerianMultivariateHom n) = pInf from rfl, h0,
      Polynomial.coeff_zero] at hc
    exact pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0) hc.symm
  have hpInf_root : Polynomial.aeval (-z⁻¹) pInf = 0 := by
    have hcomp1 :
        (Polynomial.aeval (-z⁻¹)).comp (MvPolynomial.aeval fInf) =
          MvPolynomial.aeval (Sum.elim (fun i : Fin n ↦ (b i : ℂ)) (fun _ : Fin n ↦ z⁻¹)) := by
      ext v
      rcases v with i | i <;> simp [fInf]
    have hcomp2 :
        (MvPolynomial.aeval (fun i : Fin n ↦ z * (b i : ℂ))).comp
            (MvPolynomial.aeval
              (Sum.elim MvPolynomial.X (fun _ : Fin n ↦ (1 : MvPolynomial (Fin n) ℝ)))) =
          MvPolynomial.aeval (Sum.elim (fun i : Fin n ↦ z * (b i : ℂ)) (fun _ : Fin n ↦ 1)) := by
      ext v
      rcases v with i | i <;> simp
    have hscaled : z ^ n * Polynomial.aeval (-z⁻¹) pInf = 0 := by
      change z ^ n * (Polynomial.aeval (-z⁻¹)).comp (MvPolynomial.aeval fInf)
          (eulerianMultivariateHom n) = 0
      rw [hcomp1, ← aeval_mul_eq_pow_mul hhom]
      have hfun : (fun v ↦ z * Sum.elim (fun i : Fin n ↦ (b i : ℂ)) (fun _ : Fin n ↦ z⁻¹) v) =
          Sum.elim (fun i : Fin n ↦ z * (b i : ℂ)) (fun _ : Fin n ↦ 1) := by
        ext v
        rcases v with i | i <;> simp [mul_inv_cancel₀ hz0]
      rw [hfun, ← hcomp2, AlgHom.comp_apply, ← eulerianMultivariate_def]
      exact hz
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero n hz0)
  have hinv_im : (-z⁻¹).im = 0 := by
    by_contra him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have hconj_root : Polynomial.aeval (star (-z⁻¹)) pInf = 0 := by
        rw [show star (-z⁻¹) = starRingEnd ℂ (-z⁻¹) from rfl, Polynomial.aeval_conj,
          hpInf_root, map_zero]
      have hconj_pos : 0 < (star (-z⁻¹)).im := by
        simp only [Complex.star_def, Complex.conj_im]
        linarith
      exact hpInf_hyp.aeval_ne_zero_of_im_pos hpInf_ne hconj_pos hconj_root
    · exact hpInf_hyp.aeval_ne_zero_of_im_pos hpInf_ne hpos hpInf_root
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg] at hinv_im
  have hnorm_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  exact (div_eq_zero_iff.mp hinv_im).resolve_right hnorm_pos.ne'

/-- The closed rigidly convex set of `eulerianMultivariate n` is contained in Schweighofer's
spectrahedral relaxation `eulerianSpectrahedron n`. -/
theorem rigidlyConvexSet_eulerianMultivariate_subset_eulerianSpectrahedron (n : ℕ) :
    (eulerianMultivariate n).rigidlyConvexSet ⊆ eulerianSpectrahedron n :=
  (isRealZero_eulerianMultivariate n).rigidlyConvexSet_subset_schweighoferSpectrahedron

end RealZeroEulerian

/-! ### 4. Eulerian $L$-Form Closed Formulas and Diagonal Sums (Section 6) -/

section EulerianLFormFormulas

private lemma coeff_eulerianMultivariate_single_two (n : ℕ) (i : Fin n) :
    (eulerianMultivariate n).coeff (Finsupp.single i 2) = 0 :=
  coeff_eulerianMultivariate_of_two_le n ⟨i, by simp⟩

private lemma coeff_eulerianMultivariate_single_three (n : ℕ) (i : Fin n) :
    (eulerianMultivariate n).coeff (Finsupp.single i 3) = 0 :=
  coeff_eulerianMultivariate_of_two_le n ⟨i, by simp⟩

private lemma coeff_eulerianMultivariate_sq_single (n : ℕ) (i j : Fin n) :
    (eulerianMultivariate n).coeff (Finsupp.single i 2 + Finsupp.single j 1) = 0 :=
  coeff_eulerianMultivariate_of_two_le n ⟨i, by simp⟩

/-- Constant Eulerian $L$-form evaluation: $L_p(1) = n$. -/
theorem eulerianLForm_one (n : ℕ) : eulerianLForm n 1 = (n : ℝ) := by
  rw [eulerianLForm_def, MvPolynomial.schweighoferLForm_one, totalDegree_eulerianMultivariate]

/-- Linear Eulerian $L$-form evaluation: $L_p(x_i) = 2^{i+1} - 1$ (in $0$-based coordinates
`i : Fin n`). -/
theorem eulerianLForm_X (n : ℕ) (i : Fin n) :
    eulerianLForm n (MvPolynomial.X i) = (2 : ℝ) ^ (i.val + 1) - 1 := by
  rw [eulerianLForm_def, MvPolynomial.schweighoferLForm_X (eval_zero_eulerianMultivariate n),
    coeff_eulerianMultivariate_single]

/-- Diagonal quadratic Eulerian $L$-form evaluation: $L_p(x_i^2) = (2^{i+1} - 1)^2$. -/
theorem eulerianLForm_X_sq (n : ℕ) (i : Fin n) :
    eulerianLForm n (MvPolynomial.X i ^ 2) = ((2 : ℝ) ^ (i.val + 1) - 1) ^ 2 := by
  rw [eulerianLForm_def, MvPolynomial.schweighoferLForm_X_sq (eval_zero_eulerianMultivariate n),
    coeff_eulerianMultivariate_single_two, coeff_eulerianMultivariate_single]
  ring

/-- Off-diagonal quadratic Eulerian $L$-form evaluation for `i < j`:
$L_p(x_i x_j) = 2^{i+j+2} - 2^{j-i} \cdot 3^{i+1}$ (in $0$-based coordinates). -/
theorem eulerianLForm_X_mul_X (n : ℕ) {i j : Fin n} (hij : i < j) :
    eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j) =
      (2 : ℝ) ^ (i.val + 1 + (j.val + 1)) -
        (2 : ℝ) ^ (j.val - i.val) * (3 : ℝ) ^ (i.val + 1) := by
  rw [eulerianLForm_def,
    MvPolynomial.schweighoferLForm_X_mul_X (eval_zero_eulerianMultivariate n) hij.ne,
    coeff_eulerianMultivariate_pair n hij, coeff_eulerianMultivariate_single,
    coeff_eulerianMultivariate_single, pow_add]
  ring

/-- Diagonal cubic Eulerian $L$-form evaluation: $L_p(x_i^3) = (2^{i+1} - 1)^3$. -/
theorem eulerianLForm_X_cube (n : ℕ) (i : Fin n) :
    eulerianLForm n (MvPolynomial.X i ^ 3) = ((2 : ℝ) ^ (i.val + 1) - 1) ^ 3 := by
  rw [eulerianLForm_def, MvPolynomial.schweighoferLForm_X_cube (eval_zero_eulerianMultivariate n),
    coeff_eulerianMultivariate_single_three, coeff_eulerianMultivariate_single_two,
    coeff_eulerianMultivariate_single]
  ring

/-- Multiplicative factorization $L_p(x_i^2 x_j) = L_p(x_i) L_p(x_i x_j)$ valid for all
$i, j \in [n]$ (`i = j` as well as `i ≠ j`). -/
theorem eulerianLForm_X_sq_mul_X_eq_mul (n : ℕ) (i j : Fin n) :
    eulerianLForm n (MvPolynomial.X i ^ 2 * MvPolynomial.X j) =
      eulerianLForm n (MvPolynomial.X i) *
        eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j) := by
  by_cases hij : i = j
  · subst hij
    rw [show MvPolynomial.X i ^ 2 * MvPolynomial.X i = MvPolynomial.X i ^ 3 by ring,
      ← sq (MvPolynomial.X i), eulerianLForm_X_cube, eulerianLForm_X, eulerianLForm_X_sq]
    ring
  · rw [eulerianLForm_def,
      MvPolynomial.schweighoferLForm_X_sq_mul_X (eval_zero_eulerianMultivariate n) hij,
      MvPolynomial.schweighoferLForm_X (eval_zero_eulerianMultivariate n),
      MvPolynomial.schweighoferLForm_X_mul_X (eval_zero_eulerianMultivariate n) hij,
      coeff_eulerianMultivariate_sq_single, coeff_eulerianMultivariate_single_two]
    ring

/-- Mixed $(2,1)$-cubic Eulerian $L$-form evaluation when `i < j`. -/
theorem eulerianLForm_X_sq_mul_X_lt (n : ℕ) {i j : Fin n} (hij : i < j) :
    eulerianLForm n (MvPolynomial.X i ^ 2 * MvPolynomial.X j) =
      (1 / 3 : ℝ) * (2 : ℝ) ^ ((-3 : ℤ) + (j.val : ℤ) - (i.val : ℤ)) *
        (-2 + (2 : ℝ) ^ (i.val + 2)) *
        (-4 * (3 : ℝ) ^ (i.val + 2) + 3 * (4 : ℝ) ^ (i.val + 2)) := by
  rw [eulerianLForm_X_sq_mul_X_eq_mul, eulerianLForm_X, eulerianLForm_X_mul_X n hij]
  have hsub_int : (-3 : ℤ) + (j.val : ℤ) - (i.val : ℤ) =
      (-3 : ℤ) + ((j.val - i.val : ℕ) : ℤ) := by
    have hij_nat : i.val ≤ j.val := hij.le
    omega
  have h2pow : (2 : ℝ) ^ ((-3 : ℤ) + (j.val : ℤ) - (i.val : ℤ)) =
      (1 / 8 : ℝ) * (2 : ℝ) ^ (j.val - i.val) := by
    rw [hsub_int, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  have h4pow : (4 : ℝ) ^ (i.val + 2) = 4 * ((2 : ℝ) ^ (i.val + 1)) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, pow_succ, ← pow_mul]
    ring
  have h2i2 : (2 : ℝ) ^ (i.val + 2) = 2 * (2 : ℝ) ^ (i.val + 1) := by rw [pow_succ']
  have h3i2 : (3 : ℝ) ^ (i.val + 2) = 3 * (3 : ℝ) ^ (i.val + 1) := by rw [pow_succ']
  have h2ij : (2 : ℝ) ^ (i.val + 1 + (j.val + 1)) =
      ((2 : ℝ) ^ (i.val + 1)) ^ 2 * (2 : ℝ) ^ (j.val - i.val) := by
    have hsplit : i.val + 1 + (j.val + 1) = 2 * (i.val + 1) + (j.val - i.val) := by
      have : i.val ≤ j.val := hij.le
      omega
    rw [hsplit, pow_add, pow_mul']
  rw [h2pow, h4pow, h2i2, h3i2, h2ij]
  ring

/-- Mixed $(2,1)$-cubic Eulerian $L$-form evaluation when `j < i`. -/
theorem eulerianLForm_X_sq_mul_X_gt (n : ℕ) {i j : Fin n} (hji : j < i) :
    eulerianLForm n (MvPolynomial.X i ^ 2 * MvPolynomial.X j) =
      (1 / 3 : ℝ) * (2 : ℝ) ^ ((-3 : ℤ) + (i.val : ℤ) - (j.val : ℤ)) *
        (-2 + (2 : ℝ) ^ (i.val + 2)) *
        (-4 * (3 : ℝ) ^ (j.val + 2) + 3 * (4 : ℝ) ^ (j.val + 2)) := by
  rw [eulerianLForm_X_sq_mul_X_eq_mul, eulerianLForm_X, mul_comm (MvPolynomial.X i),
    eulerianLForm_X_mul_X n hji]
  have hsub_int : (-3 : ℤ) + (i.val : ℤ) - (j.val : ℤ) =
      (-3 : ℤ) + ((i.val - j.val : ℕ) : ℤ) := by
    have hji_nat : j.val ≤ i.val := hji.le
    omega
  have h2pow : (2 : ℝ) ^ ((-3 : ℤ) + (i.val : ℤ) - (j.val : ℤ)) =
      (1 / 8 : ℝ) * (2 : ℝ) ^ (i.val - j.val) := by
    rw [hsub_int, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  have h4pow : (4 : ℝ) ^ (j.val + 2) = 4 * ((2 : ℝ) ^ (j.val + 1)) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, pow_succ, ← pow_mul]
    ring
  have h2i2 : (2 : ℝ) ^ (i.val + 2) = 2 * (2 : ℝ) ^ (i.val + 1) := by rw [pow_succ']
  have h3j2 : (3 : ℝ) ^ (j.val + 2) = 3 * (3 : ℝ) ^ (j.val + 1) := by rw [pow_succ']
  have h2ji : (2 : ℝ) ^ (j.val + 1 + (i.val + 1)) =
      ((2 : ℝ) ^ (j.val + 1)) ^ 2 * (2 : ℝ) ^ (i.val - j.val) := by
    have hsplit : j.val + 1 + (i.val + 1) = 2 * (j.val + 1) + (i.val - j.val) := by
      have : j.val ≤ i.val := hji.le
      omega
    rw [hsplit, pow_add, pow_mul']
  rw [h2pow, h4pow, h2i2, h3j2, h2ji]
  ring

/-- Squarefree cubic Eulerian $L$-form evaluation when `i < j` and `j < k`. -/
theorem eulerianLForm_X_mul_X_mul_X (n : ℕ) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) =
      (2 : ℝ) ^ (i.val + 1 + (j.val + 1) + (k.val + 1)) -
        (2 : ℝ) ^ (j.val + 1 + (k.val + 1) - (i.val + 1)) * (3 : ℝ) ^ (i.val + 1) -
        (2 : ℝ) ^ ((-2 : ℤ) + (i.val + 2 : ℤ) - (j.val + 2 : ℤ) + (k.val + 2 : ℤ)) *
          (3 : ℝ) ^ (j.val + 1) +
        (2 : ℝ) ^ ((-3 : ℤ) + 2 * (i.val + 2 : ℤ) - (j.val + 2 : ℤ) + (k.val + 2 : ℤ)) *
          (3 : ℝ) ^ (j.val - i.val) := by
  have hik : i < k := lt_trans hij hjk
  rw [eulerianLForm_def,
    MvPolynomial.schweighoferLForm_X_mul_X_mul_X (eval_zero_eulerianMultivariate n)
      hij.ne hik.ne hjk.ne,
    coeff_eulerianMultivariate_triple n hij hjk,
    coeff_eulerianMultivariate_pair n hjk,
    coeff_eulerianMultivariate_pair n hik,
    coeff_eulerianMultivariate_pair n hij,
    coeff_eulerianMultivariate_single, coeff_eulerianMultivariate_single,
    coeff_eulerianMultivariate_single]
  have hij_le : i.val ≤ j.val := hij.le
  have hjk_le : j.val ≤ k.val := hjk.le
  have hik_le : i.val ≤ k.val := hik.le
  have h2_ji : (2 : ℝ) ^ (j.val - i.val) * (2 : ℝ) ^ (i.val + 1) = (2 : ℝ) ^ (j.val + 1) := by
    rw [← pow_add, show j.val - i.val + (i.val + 1) = j.val + 1 by omega]
  have h2_kj : (2 : ℝ) ^ (k.val - j.val) * (2 : ℝ) ^ (j.val + 1) = (2 : ℝ) ^ (k.val + 1) := by
    rw [← pow_add, show k.val - j.val + (j.val + 1) = k.val + 1 by omega]
  have h2_ki : (2 : ℝ) ^ (k.val - i.val) * (2 : ℝ) ^ (i.val + 1) = (2 : ℝ) ^ (k.val + 1) := by
    rw [← pow_add, show k.val - i.val + (i.val + 1) = k.val + 1 by omega]
  have h3_ji : (3 : ℝ) ^ (j.val - i.val) * (3 : ℝ) ^ (i.val + 1) = (3 : ℝ) ^ (j.val + 1) := by
    rw [← pow_add, show j.val - i.val + (i.val + 1) = j.val + 1 by omega]
  have h4_i : (4 : ℝ) ^ (i.val + 1) = ((2 : ℝ) ^ (i.val + 1)) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (i.val + 1), pow_mul]
  have h2_ijk : (2 : ℝ) ^ (i.val + 1 + (j.val + 1) + (k.val + 1)) =
      (2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val + 1) * (2 : ℝ) ^ (k.val + 1) := by
    rw [pow_add, pow_add]
  have h2_jki : (2 : ℝ) ^ (j.val + 1 + (k.val + 1) - (i.val + 1)) * (2 : ℝ) ^ (i.val + 1) =
      (2 : ℝ) ^ (j.val + 1) * (2 : ℝ) ^ (k.val + 1) := by
    have hle : i.val + 1 ≤ j.val + 1 + (k.val + 1) := by omega
    rw [← pow_add, Nat.sub_add_cancel hle, pow_add]
  have hz1 : (2 : ℝ) ^ ((-2 : ℤ) + (i.val + 2 : ℤ) - (j.val + 2 : ℤ) + (k.val + 2 : ℤ)) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (k.val + 1) / (2 : ℝ) ^ (j.val + 1) := by
    have hexp : (-2 : ℤ) + (i.val + 2 : ℤ) - (j.val + 2 : ℤ) + (k.val + 2 : ℤ) =
        (-1 : ℤ) + ((i.val + 1 : ℕ) : ℤ) + ((k.val + 1 : ℕ) : ℤ) +
          (-((j.val + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    simp_rw [zpow_neg, zpow_natCast]
    norm_num; ring
  have hz2 : (2 : ℝ) ^ ((-3 : ℤ) + 2 * (i.val + 2 : ℤ) - (j.val + 2 : ℤ) + (k.val + 2 : ℤ)) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (i.val + 1)) ^ 2 * (2 : ℝ) ^ (k.val + 1) /
        (2 : ℝ) ^ (j.val + 1) := by
    have hexp : (-3 : ℤ) + 2 * (i.val + 2 : ℤ) - (j.val + 2 : ℤ) + (k.val + 2 : ℤ) =
        (-1 : ℤ) + ((2 * (i.val + 1) : ℕ) : ℤ) + ((k.val + 1 : ℕ) : ℤ) +
          (-((j.val + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    simp_rw [zpow_neg, zpow_natCast]
    rw [pow_mul']
    norm_num; ring
  rw [h2_ijk, hz1, hz2, h4_i]
  have h2i_ne : (2 : ℝ) ^ (i.val + 1) ≠ 0 := by positivity
  have h2j_ne : (2 : ℝ) ^ (j.val + 1) ≠ 0 := by positivity
  have hv_ji : (2 : ℝ) ^ (j.val - i.val) = (2 : ℝ) ^ (j.val + 1) / (2 : ℝ) ^ (i.val + 1) :=
    eq_div_of_mul_eq h2i_ne h2_ji
  have hv_kj : (2 : ℝ) ^ (k.val - j.val) = (2 : ℝ) ^ (k.val + 1) / (2 : ℝ) ^ (j.val + 1) :=
    eq_div_of_mul_eq h2j_ne h2_kj
  have hv_ki : (2 : ℝ) ^ (k.val - i.val) = (2 : ℝ) ^ (k.val + 1) / (2 : ℝ) ^ (i.val + 1) :=
    eq_div_of_mul_eq h2i_ne h2_ki
  have hv_jki : (2 : ℝ) ^ (j.val + 1 + (k.val + 1) - (i.val + 1)) =
      (2 : ℝ) ^ (j.val + 1) * (2 : ℝ) ^ (k.val + 1) / (2 : ℝ) ^ (i.val + 1) :=
    eq_div_of_mul_eq h2i_ne h2_jki
  have hv_3j : (3 : ℝ) ^ (j.val + 1) = (3 : ℝ) ^ (j.val - i.val) * (3 : ℝ) ^ (i.val + 1) :=
    h3_ji.symm
  rw [hv_ji, hv_kj, hv_ki, hv_jki, hv_3j]
  field_simp
  ring

private lemma sum_Ico_pow_succ {a b : ℕ} (hab : a ≤ b) (r : ℝ) (hr : r ≠ 1) :
    (∑ k ∈ Finset.Ico a b, r ^ (k + 1)) = (r ^ (b + 1) - r ^ (a + 1)) / (r - 1) := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h1 : (∑ k ∈ Finset.Ico a b, r ^ (k + 1)) = r * ∑ k ∈ Finset.Ico a b, r ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
  rw [h1]
  have h2 := geom_sum_Ico_mul r hab
  apply eq_div_of_mul_eq hr1
  rw [mul_assoc, h2]
  ring

/-- Sum of linear Eulerian $L$-forms across all $n$ variables:
$\sum_{k=0}^{n-1} L_p(x_k) = 2^{n+1} - 2 - n$. -/
theorem sum_eulerianLForm_X (n : ℕ) :
    (∑ k : Fin n, eulerianLForm n (MvPolynomial.X k)) = (2 : ℝ) ^ (n + 1) - 2 - (n : ℝ) := by
  simp_rw [eulerianLForm_X]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) - 1), Finset.sum_sub_distrib,
    ← Nat.Ico_zero_eq_range, sum_Ico_pow_succ (Nat.zero_le n) 2 (by norm_num)]
  simp only [Finset.sum_const, Nat.card_Ico, tsub_zero, nsmul_eq_mul, mul_one]
  norm_num

private lemma eulerianLForm_X_mul_X_of_lt (n : ℕ) {a b : Fin n} (hab : a < b) :
    eulerianLForm n (MvPolynomial.X a * MvPolynomial.X b) =
      ((2 : ℝ) ^ (a.val + 1) - (3 / 2 : ℝ) ^ (a.val + 1)) * (2 : ℝ) ^ (b.val + 1) := by
  rw [eulerianLForm_X_mul_X n hab]
  have h2ab : (2 : ℝ) ^ (a.val + 1 + (b.val + 1)) =
      (2 : ℝ) ^ (a.val + 1) * (2 : ℝ) ^ (b.val + 1) := pow_add _ _ _
  have h32 : (3 / 2 : ℝ) ^ (a.val + 1) * (2 : ℝ) ^ (b.val + 1) =
      (2 : ℝ) ^ (b.val - a.val) * (3 : ℝ) ^ (a.val + 1) := by
    rw [div_pow, div_mul_eq_mul_div]
    apply div_eq_of_eq_mul (by positivity)
    calc (3 : ℝ) ^ (a.val + 1) * (2 : ℝ) ^ (b.val + 1)
      _ = (3 : ℝ) ^ (a.val + 1) * ((2 : ℝ) ^ (b.val - a.val) * (2 : ℝ) ^ (a.val + 1)) := by
          rw [← pow_add, show b.val - a.val + (a.val + 1) = b.val + 1 by
            have : a.val ≤ b.val := hab.le; omega]
      _ = (2 : ℝ) ^ (b.val - a.val) * (3 : ℝ) ^ (a.val + 1) * (2 : ℝ) ^ (a.val + 1) := by ring
  rw [h2ab, sub_mul, h32]

/-- Row sum of quadratic Eulerian $L$-forms:
$\sum_{k=0}^{n-1} L_p(x_i x_k) = 2^{n+1}(2^{i+1} - (3/2)^{i+1}) - (2^{i+1} - 1)$. -/
theorem sum_eulerianLForm_X_mul (n : ℕ) (i : Fin n) :
    (∑ k : Fin n, eulerianLForm n (MvPolynomial.X i * MvPolynomial.X k)) =
      (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) -
        ((2 : ℝ) ^ (i.val + 1) - 1) := by
  let g : ℕ → ℝ := fun k ↦
    if h : k < n then eulerianLForm n (MvPolynomial.X i * MvPolynomial.X ⟨k, h⟩) else 0
  have hfin : (∑ k : Fin n, eulerianLForm n (MvPolynomial.X i * MvPolynomial.X k)) =
      ∑ k ∈ Finset.Ico 0 n, g k := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [g, k.isLt]
  have hsplit : ∑ k ∈ Finset.Ico 0 n, g k =
      (∑ k ∈ Finset.Ico 0 i.val, g k) + g i.val + ∑ k ∈ Finset.Ico (i.val + 1) n, g k := by
    rw [← Finset.sum_Ico_consecutive g (Nat.zero_le i.val) (Nat.le_of_lt i.isLt),
      ← Finset.sum_Ico_consecutive g (Nat.le_succ i.val) i.isLt,
      Finset.sum_Ico_succ_top (Nat.le_refl i.val), Finset.Ico_self, Finset.sum_empty, zero_add,
      add_assoc]
  have hlt_sum : (∑ k ∈ Finset.Ico 0 i.val, g k) =
      (∑ k ∈ Finset.Ico 0 i.val,
        ((2 : ℝ) ^ (k + 1) - (3 / 2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (i.val + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hki⟩ := Finset.mem_Ico.mp hk
    have hkn : k < n := lt_trans hki i.isLt
    simp only [g, hkn, ↓reduceDIte]
    rw [mul_comm (MvPolynomial.X i),
      eulerianLForm_X_mul_X_of_lt n (show (⟨k, hkn⟩ : Fin n) < i from hki)]
  have heq_val : g i.val = ((2 : ℝ) ^ (i.val + 1) - 1) ^ 2 := by
    simp only [g, i.isLt, ↓reduceDIte]
    rw [← sq, eulerianLForm_X_sq]
  have hgt_sum : (∑ k ∈ Finset.Ico (i.val + 1) n, g k) =
      ∑ k ∈ Finset.Ico (i.val + 1) n,
        ((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) * (2 : ℝ) ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hik, hkn⟩ := Finset.mem_Ico.mp hk
    simp only [g, hkn, ↓reduceDIte]
    exact eulerianLForm_X_mul_X_of_lt n (show i < (⟨k, hkn⟩ : Fin n) from hik)
  rw [hfin, hsplit, hlt_sum, heq_val, hgt_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
    sum_Ico_pow_succ (Nat.zero_le i.val) 2 (by norm_num),
    sum_Ico_pow_succ (Nat.zero_le i.val) (3 / 2) (by norm_num),
    ← Finset.mul_sum, sum_Ico_pow_succ i.isLt 2 (by norm_num)]
  simp only [pow_succ']
  norm_num
  ring

/-- Row sum of $(2,1)$-cubic Eulerian $L$-forms:
$\sum_{k=0}^{n-1} L_p(x_i^2 x_k) = (2^{i+1} - 1) \sum_{k=0}^{n-1} L_p(x_i x_k)$. -/
theorem sum_eulerianLForm_X_sq_mul (n : ℕ) (i : Fin n) :
    (∑ k : Fin n, eulerianLForm n (MvPolynomial.X i ^ 2 * MvPolynomial.X k)) =
      ((2 : ℝ) ^ (i.val + 1) - 1) *
        ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) -
          ((2 : ℝ) ^ (i.val + 1) - 1)) := by
  simp_rw [eulerianLForm_X_sq_mul_X_eq_mul, ← Finset.mul_sum, eulerianLForm_X,
    sum_eulerianLForm_X_mul]

private lemma eulerianLForm_X_mul_X_mul_X_sep (n : ℕ) {a b c : Fin n}
    (hab : a < b) (hbc : b < c) :
    eulerianLForm n (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c) =
      (((2 : ℝ) ^ (a.val + 1) - (3 / 2 : ℝ) ^ (a.val + 1)) * (2 : ℝ) ^ (b.val + 1) -
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (a.val + 1) - (4 / 3 : ℝ) ^ (a.val + 1)) *
          (3 / 2 : ℝ) ^ (b.val + 1)) * (2 : ℝ) ^ (c.val + 1) := by
  rw [eulerianLForm_X_mul_X_mul_X n hab hbc]
  have h2abc : (2 : ℝ) ^ (a.val + 1 + (b.val + 1) + (c.val + 1)) =
      (2 : ℝ) ^ (a.val + 1) * (2 : ℝ) ^ (b.val + 1) * (2 : ℝ) ^ (c.val + 1) := by
    rw [pow_add, pow_add]
  have h32 : (3 / 2 : ℝ) ^ (a.val + 1) * (2 : ℝ) ^ (b.val + 1) * (2 : ℝ) ^ (c.val + 1) =
      (2 : ℝ) ^ (b.val + 1 + (c.val + 1) - (a.val + 1)) * (3 : ℝ) ^ (a.val + 1) := by
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_eq_of_eq_mul (by positivity)
    have hle : a.val + 1 ≤ b.val + 1 + (c.val + 1) := by omega
    calc (3 : ℝ) ^ (a.val + 1) * (2 : ℝ) ^ (b.val + 1) * (2 : ℝ) ^ (c.val + 1)
      _ = (3 : ℝ) ^ (a.val + 1) * ((2 : ℝ) ^ (b.val + 1) * (2 : ℝ) ^ (c.val + 1)) := by ring
      _ = (3 : ℝ) ^ (a.val + 1) * (2 : ℝ) ^ (b.val + 1 + (c.val + 1)) := by
          rw [← pow_add]
      _ = (3 : ℝ) ^ (a.val + 1) *
            ((2 : ℝ) ^ (b.val + 1 + (c.val + 1) - (a.val + 1)) * (2 : ℝ) ^ (a.val + 1)) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
      _ = (2 : ℝ) ^ (b.val + 1 + (c.val + 1) - (a.val + 1)) * (3 : ℝ) ^ (a.val + 1) *
            (2 : ℝ) ^ (a.val + 1) := by ring
  have hz1 : (2 : ℝ) ^ ((-2 : ℤ) + (a.val + 2 : ℤ) - (b.val + 2 : ℤ) + (c.val + 2 : ℤ)) *
      (3 : ℝ) ^ (b.val + 1) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ (a.val + 1) * (3 / 2 : ℝ) ^ (b.val + 1) *
        (2 : ℝ) ^ (c.val + 1) := by
    have hexp : (-2 : ℤ) + (a.val + 2 : ℤ) - (b.val + 2 : ℤ) + (c.val + 2 : ℤ) =
        (-1 : ℤ) + ((a.val + 1 : ℕ) : ℤ) + ((c.val + 1 : ℕ) : ℤ) +
          (-((b.val + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    simp_rw [zpow_neg, zpow_natCast]
    rw [div_pow]
    norm_num; ring
  have hz2 : (2 : ℝ) ^ ((-3 : ℤ) + 2 * (a.val + 2 : ℤ) - (b.val + 2 : ℤ) + (c.val + 2 : ℤ)) *
      (3 : ℝ) ^ (b.val - a.val) =
      (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ (a.val + 1) * (3 / 2 : ℝ) ^ (b.val + 1) *
        (2 : ℝ) ^ (c.val + 1) := by
    have hexp : (-3 : ℤ) + 2 * (a.val + 2 : ℤ) - (b.val + 2 : ℤ) + (c.val + 2 : ℤ) =
        (-1 : ℤ) + ((2 * (a.val + 1) : ℕ) : ℤ) + ((c.val + 1 : ℕ) : ℤ) +
          (-((b.val + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    simp_rw [zpow_neg, zpow_natCast]
    rw [pow_mul, div_pow, div_pow]
    have h4pow : ((2 : ℝ) ^ 2) ^ (a.val + 1) = (4 : ℝ) ^ (a.val + 1) := by norm_num
    have h3ba : (3 : ℝ) ^ (b.val + 1) = (3 : ℝ) ^ (b.val - a.val) * (3 : ℝ) ^ (a.val + 1) := by
      rw [← pow_add, show b.val - a.val + (a.val + 1) = b.val + 1 by
        have : a.val ≤ b.val := hab.le; omega]
    have h2b_ne : (2 : ℝ) ^ (b.val + 1) ≠ 0 := by positivity
    have h3a_ne : (3 : ℝ) ^ (a.val + 1) ≠ 0 := by positivity
    rw [h4pow, h3ba]
    field_simp
  rw [h2abc, hz1, hz2, ← h32]
  ring

/-- Triple-sum formula for $(1, 1, 1)$-cubic Eulerian $L$-forms with `i < j`:
$\sum_{k=0}^{n-1} L_p(x_i x_j x_k) = (2 \cdot 2^n - 1) L_p(x_i x_j) -
2^n (2^{i+1} - (4/3)^{i+1}) (3/2)^{j+1}$. -/
theorem sum_eulerianLForm_X_mul_X_mul (n : ℕ) {i j : Fin n} (hij : i < j) :
    (∑ k : Fin n, eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)) =
      (2 * (2 : ℝ) ^ n - 1) * eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j) -
        (2 : ℝ) ^ n * ((2 : ℝ) ^ (i.val + 1) - (4 / 3 : ℝ) ^ (i.val + 1)) *
          (3 / 2 : ℝ) ^ (j.val + 1) := by
  let g : ℕ → ℝ := fun k ↦
    if h : k < n then
      eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X ⟨k, h⟩)
    else 0
  have hfin : (∑ k : Fin n,
        eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)) =
      ∑ k ∈ Finset.Ico 0 n, g k := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [g, k.isLt]
  have hsplit1 : ∑ k ∈ Finset.Ico 0 n, g k =
      (∑ k ∈ Finset.Ico 0 j.val, g k) + g j.val + ∑ k ∈ Finset.Ico (j.val + 1) n, g k := by
    rw [← Finset.sum_Ico_consecutive g (Nat.zero_le j.val) (Nat.le_of_lt j.isLt),
      ← Finset.sum_Ico_consecutive g (Nat.le_succ j.val) j.isLt,
      Finset.sum_Ico_succ_top (Nat.le_refl j.val), Finset.Ico_self, Finset.sum_empty, zero_add,
      add_assoc]
  have hsplit2 : ∑ k ∈ Finset.Ico 0 j.val, g k =
      (∑ k ∈ Finset.Ico 0 i.val, g k) + g i.val + ∑ k ∈ Finset.Ico (i.val + 1) j.val, g k := by
    rw [← Finset.sum_Ico_consecutive g (Nat.zero_le i.val) (Nat.le_of_lt hij),
      ← Finset.sum_Ico_consecutive g (Nat.le_succ i.val) hij,
      Finset.sum_Ico_succ_top (Nat.le_refl i.val), Finset.Ico_self, Finset.sum_empty, zero_add,
      add_assoc]
  have h1_sum : (∑ k ∈ Finset.Ico 0 i.val, g k) =
      (∑ k ∈ Finset.Ico 0 i.val,
        (((2 : ℝ) ^ (k + 1) - (3 / 2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (i.val + 1) -
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1) - (4 / 3 : ℝ) ^ (k + 1)) *
            (3 / 2 : ℝ) ^ (i.val + 1))) * (2 : ℝ) ^ (j.val + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hki⟩ := Finset.mem_Ico.mp hk
    have hkn : k < n := lt_trans (lt_trans hki hij) j.isLt
    simp only [g, hkn, ↓reduceDIte]
    rw [show MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X ⟨k, hkn⟩ =
        MvPolynomial.X ⟨k, hkn⟩ * MvPolynomial.X i * MvPolynomial.X j by ring]
    exact eulerianLForm_X_mul_X_mul_X_sep n (show (⟨k, hkn⟩ : Fin n) < i from hki) hij
  have hi_val : g i.val = ((2 : ℝ) ^ (i.val + 1) - 1) *
      ((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) * (2 : ℝ) ^ (j.val + 1) := by
    simp only [g, i.isLt, ↓reduceDIte]
    rw [show MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X i =
        MvPolynomial.X i ^ 2 * MvPolynomial.X j by ring,
      eulerianLForm_X_sq_mul_X_eq_mul, eulerianLForm_X, eulerianLForm_X_mul_X_of_lt n hij]
    ring
  have h3_sum : (∑ k ∈ Finset.Ico (i.val + 1) j.val, g k) =
      (∑ k ∈ Finset.Ico (i.val + 1) j.val,
        (((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) * (2 : ℝ) ^ (k + 1) -
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (i.val + 1) - (4 / 3 : ℝ) ^ (i.val + 1)) *
            (3 / 2 : ℝ) ^ (k + 1))) * (2 : ℝ) ^ (j.val + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hik, hkj⟩ := Finset.mem_Ico.mp hk
    have hkn : k < n := lt_trans hkj j.isLt
    simp only [g, hkn, ↓reduceDIte]
    rw [show MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X ⟨k, hkn⟩ =
        MvPolynomial.X i * MvPolynomial.X ⟨k, hkn⟩ * MvPolynomial.X j by ring]
    exact eulerianLForm_X_mul_X_mul_X_sep n (show i < (⟨k, hkn⟩ : Fin n) from hik)
      (show (⟨k, hkn⟩ : Fin n) < j from hkj)
  have hj_val : g j.val = ((2 : ℝ) ^ (j.val + 1) - 1) *
      ((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) * (2 : ℝ) ^ (j.val + 1) := by
    simp only [g, j.isLt, ↓reduceDIte]
    rw [show MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X j =
        MvPolynomial.X j ^ 2 * MvPolynomial.X i by ring,
      eulerianLForm_X_sq_mul_X_eq_mul, mul_comm (MvPolynomial.X j), eulerianLForm_X,
      eulerianLForm_X_mul_X_of_lt n hij]
    ring
  have h5_sum : (∑ k ∈ Finset.Ico (j.val + 1) n, g k) =
      (((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) * (2 : ℝ) ^ (j.val + 1) -
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (i.val + 1) - (4 / 3 : ℝ) ^ (i.val + 1)) *
          (3 / 2 : ℝ) ^ (j.val + 1)) * ∑ k ∈ Finset.Ico (j.val + 1) n, (2 : ℝ) ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hjk, hkn⟩ := Finset.mem_Ico.mp hk
    simp only [g, hkn, ↓reduceDIte]
    exact eulerianLForm_X_mul_X_mul_X_sep n hij (show j < (⟨k, hkn⟩ : Fin n) from hjk)
  have heval1 : (∑ k ∈ Finset.Ico 0 i.val,
        (((2 : ℝ) ^ (k + 1) - (3 / 2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (i.val + 1) -
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1) - (4 / 3 : ℝ) ^ (k + 1)) *
            (3 / 2 : ℝ) ^ (i.val + 1))) =
      ((2 : ℝ) ^ (i.val + 1) - 2 - (2 * (3 / 2 : ℝ) ^ (i.val + 1) - 3)) *
          (2 : ℝ) ^ (i.val + 1) -
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (i.val + 1) - 2 - (3 * (4 / 3 : ℝ) ^ (i.val + 1) - 4)) *
          (3 / 2 : ℝ) ^ (i.val + 1) := by
    have s2 := sum_Ico_pow_succ (Nat.zero_le i.val) 2 (by norm_num)
    have s32 := sum_Ico_pow_succ (Nat.zero_le i.val) (3 / 2) (by norm_num)
    have s43 := sum_Ico_pow_succ (Nat.zero_le i.val) (4 / 3) (by norm_num)
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, s2, s32, s43]
    norm_num
    ring
  have heval3 : (∑ k ∈ Finset.Ico (i.val + 1) j.val,
        (((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) * (2 : ℝ) ^ (k + 1) -
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (i.val + 1) - (4 / 3 : ℝ) ^ (i.val + 1)) *
            (3 / 2 : ℝ) ^ (k + 1))) =
      ((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) *
          ((2 : ℝ) ^ (j.val + 1) - 2 * (2 : ℝ) ^ (i.val + 1)) -
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (i.val + 1) - (4 / 3 : ℝ) ^ (i.val + 1)) *
          (2 * (3 / 2 : ℝ) ^ (j.val + 1) - 3 * (3 / 2 : ℝ) ^ (i.val + 1)) := by
    have hij1 : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_Ico_pow_succ hij1 2 (by norm_num),
      sum_Ico_pow_succ hij1 (3 / 2) (by norm_num),
      show (2 : ℝ) - 1 = 1 by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      pow_succ' (2 : ℝ) (i.val + 1), pow_succ' (3 / 2 : ℝ) (i.val + 1)]
    ring
  have heval5 : ∑ k ∈ Finset.Ico (j.val + 1) n, (2 : ℝ) ^ (k + 1) =
      (2 : ℝ) ^ (n + 1) - 2 * (2 : ℝ) ^ (j.val + 1) := by
    rw [sum_Ico_pow_succ j.isLt 2 (by norm_num), pow_succ' (2 : ℝ) (j.val + 1)]
    norm_num
  rw [hfin, hsplit1, hsplit2, h1_sum, hi_val, h3_sum, hj_val, h5_sum, heval1, heval3, heval5,
    eulerianLForm_X_mul_X_of_lt n hij]
  simp only [pow_succ']
  norm_num
  ring

end EulerianLFormFormulas

/-! ### 5. Diagonal Linear Matrix Pencil and Root-Bounding Procedure (Section 7) -/

section DiagonalLMP

/-- Diagonal coordinate matrix $M_{n,\Sigma} := \sum_{i=0}^{n-1} M_{n,i+1}$ of the spectrahedral
relaxation along the diagonal $x_0 = \cdots = x_{n-1} = x$. -/
noncomputable def eulerianDiagCoordMatrix (n : ℕ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  ∑ i : Fin n, eulerianSpectrahedralMatrix n i

theorem eulerianDiagCoordMatrix_def (n : ℕ) :
    eulerianDiagCoordMatrix n = ∑ i : Fin n, eulerianSpectrahedralMatrix n i := by rfl

@[simp, grind =]
theorem eulerianDiagCoordMatrix_apply (n : ℕ) (r s : Option (Fin n)) :
    eulerianDiagCoordMatrix n r s = ∑ i : Fin n, eulerianSpectrahedralMatrix n i r s := by
  simp [eulerianDiagCoordMatrix_def, Matrix.sum_apply]

/-- `eulerianDiagCoordMatrix n` is symmetric. -/
theorem isSymm_eulerianDiagCoordMatrix (n : ℕ) : (eulerianDiagCoordMatrix n).IsSymm := by
  ext r s
  simp only [Matrix.transpose_apply, eulerianDiagCoordMatrix_apply,
    eulerianSpectrahedralMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs := MvPolynomial.isSymm_schweighoferCoordMatrix (eulerianMultivariate n) i
  exact congrFun (congrFun hs r) s

/-- Diagonal linear matrix pencil $M_{n,0} + x M_{n,\Sigma}$ along $(x, \dots, x)$. -/
noncomputable def eulerianDiagPencil (n : ℕ) (x : ℝ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  eulerianSpectrahedralMatrix₀ n + x • eulerianDiagCoordMatrix n

theorem eulerianDiagPencil_def (n : ℕ) (x : ℝ) :
    eulerianDiagPencil n x = eulerianSpectrahedralMatrix₀ n + x • eulerianDiagCoordMatrix n := by
  rfl

@[simp, grind =]
theorem eulerianDiagPencil_apply (n : ℕ) (x : ℝ) (r s : Option (Fin n)) :
    eulerianDiagPencil n x r s =
      eulerianSpectrahedralMatrix₀ n r s + x * eulerianDiagCoordMatrix n r s := by
  simp [eulerianDiagPencil_def]

/-- `eulerianDiagPencil n x` equals Schweighofer's pencil evaluated on the diagonal point
`fun _ ↦ x`. -/
theorem eulerianDiagPencil_eq_schweighoferPencil (n : ℕ) (x : ℝ) :
    eulerianDiagPencil n x =
      MvPolynomial.schweighoferPencil (eulerianMultivariate n) (fun _ ↦ x) := by
  rw [eulerianDiagPencil_def, MvPolynomial.schweighoferPencil_def, Matrix.lmiEval_def,
    eulerianSpectrahedralMatrix₀_def, eulerianDiagCoordMatrix_def, Finset.smul_sum]
  rfl

/-- `eulerianDiagPencil n x` is symmetric. -/
theorem isSymm_eulerianDiagPencil (n : ℕ) (x : ℝ) : (eulerianDiagPencil n x).IsSymm := by
  rw [eulerianDiagPencil_eq_schweighoferPencil]
  exact MvPolynomial.isSymm_schweighoferPencil (eulerianMultivariate n) _

/-- Diagonal membership in `eulerianSpectrahedron n` is equivalent to positive semidefiniteness of
`eulerianDiagPencil n x`. -/
theorem diag_mem_eulerianSpectrahedron_iff {n : ℕ} {x : ℝ} :
    (fun _ : Fin n ↦ x) ∈ eulerianSpectrahedron n ↔ (eulerianDiagPencil n x).PosSemidef := by
  rw [mem_eulerianSpectrahedron_iff, eulerianDiagPencil_eq_schweighoferPencil]

/-- Quadratic evaluation of `eulerianSpectrahedralMatrix₀ n` via `eulerianLForm n`. -/
theorem dotProduct_eulerianSpectrahedralMatrix₀_mulVec (n : ℕ) (v : Option (Fin n) → ℝ) :
    dotProduct v ((eulerianSpectrahedralMatrix₀ n).mulVec v) =
      eulerianLForm n
        ((MvPolynomial.C (v none) + ∑ i : Fin n, MvPolynomial.C (v (some i)) * MvPolynomial.X i) ^
          2) := by
  have h := MvPolynomial.dotProduct_schweighoferPencil_mulVec (eulerianMultivariate n) 0 v
  rw [MvPolynomial.schweighoferPencil_zero] at h
  simpa [eulerianSpectrahedralMatrix₀_def, eulerianLForm_def] using h

/-- Quadratic evaluation of `eulerianDiagCoordMatrix n` via `eulerianLForm n`. -/
theorem dotProduct_eulerianDiagCoordMatrix_mulVec (n : ℕ) (v : Option (Fin n) → ℝ) :
    dotProduct v ((eulerianDiagCoordMatrix n).mulVec v) =
      eulerianLForm n
        ((∑ i : Fin n, MvPolynomial.X i) *
          (MvPolynomial.C (v none) +
            ∑ i : Fin n, MvPolynomial.C (v (some i)) * MvPolynomial.X i) ^ 2) := by
  have h1 := MvPolynomial.dotProduct_schweighoferPencil_mulVec
    (eulerianMultivariate n) (fun _ ↦ 1) v
  rw [← eulerianDiagPencil_eq_schweighoferPencil, eulerianDiagPencil_def, one_smul,
    Matrix.add_mulVec, dotProduct_add] at h1
  have h2 : (1 + ∑ i : Fin n, MvPolynomial.C (1 : ℝ) * MvPolynomial.X i) *
        (MvPolynomial.C (v none) +
          ∑ i : Fin n, MvPolynomial.C (v (some i)) * MvPolynomial.X i) ^ 2 =
      (MvPolynomial.C (v none) +
          ∑ i : Fin n, MvPolynomial.C (v (some i)) * MvPolynomial.X i) ^ 2 +
        (∑ i : Fin n, MvPolynomial.X i) *
          (MvPolynomial.C (v none) +
            ∑ i : Fin n, MvPolynomial.C (v (some i)) * MvPolynomial.X i) ^ 2 := by
    simp only [map_one, one_mul]; ring
  rw [h2, map_add, ← eulerianLForm_def] at h1
  rw [← dotProduct_eulerianSpectrahedralMatrix₀_mulVec] at h1
  linarith

/-- Quadratic nonnegativity along a linear matrix pencil ray: if `(A + x • B)` is positive
semidefinite, then `0 ≤ dotProduct v (A.mulVec v) + x * dotProduct v (B.mulVec v)` for all
vectors `v`. -/
theorem lmi_ray_quadratic_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x : ℝ}
    (hpsd : (A + x • B).PosSemidef) (v : ι → ℝ) :
    0 ≤ dotProduct v (A.mulVec v) + x * dotProduct v (B.mulVec v) := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at h
  exact h

/-- Ray lower bound from positive semidefiniteness of a linear matrix pencil: if `(A + x • B)` is
positive semidefinite and `0 < dotProduct v (B.mulVec v)`, then
`-(dotProduct v (A.mulVec v) / dotProduct v (B.mulVec v)) ≤ x`. -/
theorem lmi_ray_quadratic_ineq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x : ℝ}
    (hpsd : (A + x • B).PosSemidef) {v : ι → ℝ} (hb : 0 < dotProduct v (B.mulVec v)) :
    -(dotProduct v (A.mulVec v) / dotProduct v (B.mulVec v)) ≤ x := by
  have h := lmi_ray_quadratic_nonneg hpsd v
  rw [neg_le_iff_add_nonneg]
  have hdiv : 0 ≤ (dotProduct v (A.mulVec v) + x * dotProduct v (B.mulVec v)) /
      dotProduct v (B.mulVec v) := div_nonneg h hb.le
  rwa [add_div, mul_div_cancel_right₀ _ hb.ne', add_comm] at hdiv

private lemma eval_const_eq_eval_aeval_diag (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    MvPolynomial.eval (fun _ ↦ t) p =
      (MvPolynomial.aeval (fun _ : Fin n ↦ Polynomial.X) p).eval t := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i ih => rw [map_mul, map_mul, Polynomial.eval_mul, ih]; simp

/-- For $1 \le n$, the diagonal point `(q_n^{(n)}, ..., q_n^{(n)})` lies in the closed rigidly
convex set `(eulerianMultivariate n).rigidlyConvexSet`. -/
theorem diag_root_mem_rigidlyConvexSet {n : ℕ} (hn : 1 ≤ n) :
    (fun _ : Fin n ↦ rightmostEulerianRoot n) ∈ (eulerianMultivariate n).rigidlyConvexSet := by
  rw [← MvPolynomial.closure_openRigidlyConvexSet (isRealZero_eulerianMultivariate n)]
  let x₀ : ℝ := rightmostEulerianRoot n
  have hx₀_neg : x₀ < 0 := rightmostEulerianRoot_lt_zero hn
  let seq : ℕ → Fin n → ℝ := fun m _ ↦ (1 - ((m : ℝ) + 1)⁻¹) * x₀
  have hmem : ∀ m : ℕ, seq m ∈ (eulerianMultivariate n).openRigidlyConvexSet := fun m ↦ by
    rw [MvPolynomial.mem_openRigidlyConvexSet_iff]
    intro r ⟨hr0, hr1⟩
    rw [MvPolynomial.eval_rayPoly]
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    have hm_le : ((m : ℝ) + 1)⁻¹ ≤ 1 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      exact inv_le_one_of_one_le₀ hm1
    have hsmul : r • seq m = fun _ : Fin n ↦ r * (1 - ((m : ℝ) + 1)⁻¹) * x₀ := by
      ext i
      simp [seq, mul_assoc]
    rw [hsmul, eval_const_eq_eval_aeval_diag, aeval_diag_eulerianMultivariate]
    by_cases hr0' : r = 0
    · rw [hr0', zero_mul, zero_mul, eval_zero_eulerianUnivariate]
      exact one_ne_zero
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
      have hcoef_lt : r * (1 - ((m : ℝ) + 1)⁻¹) < 1 := by
        have h1 : 1 - ((m : ℝ) + 1)⁻¹ < 1 := by linarith
        nlinarith
      intro hroot
      have hle := le_rightmostEulerianRoot_of_eval_eq_zero hn hroot
      have hgt : x₀ < r * (1 - ((m : ℝ) + 1)⁻¹) * x₀ := by nlinarith
      exact absurd hle (not_le.mpr hgt)
  have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend : Filter.Tendsto seq Filter.atTop (nhds fun _ : Fin n ↦ x₀) := by
    rw [tendsto_pi_nhds]
    intro _
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 - ((m : ℝ) + 1)⁻¹) * x₀) Filter.atTop
        (nhds ((1 - 0) * x₀)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul (tendsto_const_nhds (x := x₀))
    simpa [seq] using h1
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- For $1 \le n$, the diagonal root point `(q_n^{(n)}, ..., q_n^{(n)})` lies in
`eulerianSpectrahedron n`. -/
theorem diag_root_mem_eulerianSpectrahedron {n : ℕ} (hn : 1 ≤ n) :
    (fun _ : Fin n ↦ rightmostEulerianRoot n) ∈ eulerianSpectrahedron n :=
  rigidlyConvexSet_eulerianMultivariate_subset_eulerianSpectrahedron n
    (diag_root_mem_rigidlyConvexSet hn)

/-- Whenever `0 < dotProduct v ((eulerianDiagCoordMatrix n).mulVec v)` ($1 \le n$), the constant
matrix quadratic form `dotProduct v ((eulerianSpectrahedralMatrix₀ n).mulVec v)` is strictly
positive. -/
theorem dotProduct_eulerianSpectrahedralMatrix₀_pos_of_diag_pos {n : ℕ} (hn : 1 ≤ n)
    {v : Option (Fin n) → ℝ} (hb : 0 < dotProduct v ((eulerianDiagCoordMatrix n).mulVec v)) :
    0 < dotProduct v ((eulerianSpectrahedralMatrix₀ n).mulVec v) := by
  have hpsd0 : (eulerianSpectrahedralMatrix₀ n).PosSemidef :=
    (isRealZero_eulerianMultivariate n).posSemidef_schweighoferConstMatrix
  have hnonneg : 0 ≤ dotProduct v ((eulerianSpectrahedralMatrix₀ n).mulVec v) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd0).2 v
    simpa [star_trivial] using h
  rcases lt_or_eq_of_le hnonneg with hpos | heq0
  · exact hpos
  · have hpsd_root : (eulerianDiagPencil n (rightmostEulerianRoot n)).PosSemidef :=
      diag_mem_eulerianSpectrahedron_iff.mp (diag_root_mem_eulerianSpectrahedron hn)
    have hle := lmi_ray_quadratic_ineq hpsd_root hb
    rw [← heq0, zero_div, neg_zero] at hle
    exact absurd hle (not_le.mpr (rightmostEulerianRoot_lt_zero hn))

/-- **Diagonal Linearization Rightmost Root Bound**: for any $1 \le n$ and any vector
`v : Option (Fin n) → ℝ` with `0 < dotProduct v ((eulerianDiagCoordMatrix n).mulVec v)`,
$-(v^\top M_{n,0} v) / (v^\top M_{n,\Sigma} v) \le q_n^{(n)}$. -/
theorem neg_div_le_rightmostEulerianRoot {n : ℕ} (hn : 1 ≤ n) {v : Option (Fin n) → ℝ}
    (hb : 0 < dotProduct v ((eulerianDiagCoordMatrix n).mulVec v)) :
    -(dotProduct v ((eulerianSpectrahedralMatrix₀ n).mulVec v) /
        dotProduct v ((eulerianDiagCoordMatrix n).mulVec v)) ≤ rightmostEulerianRoot n :=
  lmi_ray_quadratic_ineq
    (diag_mem_eulerianSpectrahedron_iff.mp (diag_root_mem_eulerianSpectrahedron hn)) hb

/-- **Diagonal Linearization Leftmost Root Bound** (by palindromic inversion): for any $1 \le n$
and any vector `v : Option (Fin n) → ℝ` with
`0 < dotProduct v ((eulerianDiagCoordMatrix n).mulVec v)`,
$(v^\top M_{n,\Sigma} v) / (v^\top M_{n,0} v) \le |q_1^{(n)}|$. -/
theorem div_le_abs_leftmostEulerianRoot {n : ℕ} (hn : 1 ≤ n) {v : Option (Fin n) → ℝ}
    (hb : 0 < dotProduct v ((eulerianDiagCoordMatrix n).mulVec v)) :
    dotProduct v ((eulerianDiagCoordMatrix n).mulVec v) /
        dotProduct v ((eulerianSpectrahedralMatrix₀ n).mulVec v) ≤
      |leftmostEulerianRoot n| := by
  have ha : 0 < dotProduct v ((eulerianSpectrahedralMatrix₀ n).mulVec v) :=
    dotProduct_eulerianSpectrahedralMatrix₀_pos_of_diag_pos hn hb
  have hrm_neg : rightmostEulerianRoot n < 0 := rightmostEulerianRoot_lt_zero hn
  have hlm_neg : leftmostEulerianRoot n < 0 := leftmostEulerianRoot_lt_zero hn
  have hneg_le := neg_div_le_rightmostEulerianRoot hn hb
  have hpos_le : -rightmostEulerianRoot n ≤
      dotProduct v ((eulerianSpectrahedralMatrix₀ n).mulVec v) /
        dotProduct v ((eulerianDiagCoordMatrix n).mulVec v) := by linarith
  have hinv := inv_anti₀ (by linarith) hpos_le
  rw [inv_div] at hinv
  have hinv_rm : (-rightmostEulerianRoot n)⁻¹ = |leftmostEulerianRoot n| := by
    rw [inv_neg, ← leftmostEulerianRoot_eq_inv_rightmostEulerianRoot hn, abs_of_neg hlm_neg]
  rwa [hinv_rm] at hinv

end DiagonalLMP

end Papers.arxiv_2507_18434
