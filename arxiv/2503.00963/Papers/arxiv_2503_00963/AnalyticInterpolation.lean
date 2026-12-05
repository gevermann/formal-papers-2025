module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Alvise Sommariva, Marco
   Vianello, "Unisolvence of randomized MultiQuadric Kansa collocation for convection-diffusion
   with mixed boundary conditions", arXiv:2503.00963, https://arxiv.org/abs/2503.00963. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real-Analytic Interpolation Unisolvence and Center Probability Laws

This module formalizes the general real-analytic interpolation unisolvence theory and concrete
multivariate center probability distributions for randomized MultiQuadric Kansa collocation under
standard Lean axioms:

1. **Interpolation matrices and subspace unisolvence**: for a finite family `f : Fin N → α → ℝ`
   and evaluation tuple `P : Fin N → α`, we define the interpolation matrix
   `interpolationMatrix f P` and the genuine subspace interpolation property
   `IsUnisolventForSpan A f P` requiring unique interpolation in
   `Submodule.span ℝ (Set.range fun j ↦ A.domRestrict (f j))` of every target vector
   `y : Fin N → ℝ`. When the restricted functions are linearly independent on `A` and `P` lies in
   `A`, unisolvence is equivalent to non-vanishing (and unit) determinant of
   `interpolationMatrix f P`, and at least one unisolvent `N`-tuple always exists in `A^N`.
2. **Null Lebesgue measure of non-unisolvent tuples**: when `A ⊆ ℝ^d` is open and connected and
   `f₁, …, f_N` are linearly independent real-analytic functions on `A`, the determinant
   `P ↦ (interpolationMatrix f P).det` is real-analytic and not identically zero on `A^N`, so both
   the singular locus and the non-unisolvent locus in `A^N` have Lebesgue measure zero.
3. **Concrete continuous center probability distributions**: we construct and verify both the
   local uniform perturbation center distribution around predetermined collocation nodes and a
   correlated two-box continuous center distribution whose coordinates are dependent and whose
   joint density admits no almost-everywhere product factorization.

## Main declarations

* `Papers.arxiv_2503_00963.interpolationMatrix`: the `N × N` evaluation matrix `[f_j(P_i)]`.
* `Papers.arxiv_2503_00963.IsUnisolventForSpan`: unique Lagrange interpolation in the span of the
  restricted basis functions on `A`.
* `Papers.arxiv_2503_00963.isUnisolventForSpan_iff_isUnit_det`,
  `Papers.arxiv_2503_00963.isUnisolventForSpan_iff_det_ne_zero`: equivalence between subspace
  unisolvence and invertibility of `interpolationMatrix f P`.
* `Papers.arxiv_2503_00963.exists_det_interpolationMatrix_ne_zero`: existence of an `N`-tuple in
  `A^N` with non-vanishing interpolation determinant for any linearly independent family on `A`.
* `Papers.arxiv_2503_00963.analyticOnNhd_det_interpolationMatrix`: real analyticity of the
  interpolation determinant on `A^N`.
* `Papers.arxiv_2503_00963.volume_det_interpolationMatrix_eq_zero`,
  `Papers.arxiv_2503_00963.volume_nonUnisolvent_eq_zero`,
  `Papers.arxiv_2503_00963.volume_det_interpolationMatrix_eq_zero_univ`: null Lebesgue measure of
  singular and non-unisolvent `N`-tuples.
* `Papers.arxiv_2503_00963.perturbedCenterBox`,
  `Papers.arxiv_2503_00963.perturbedUniformDensity`,
  `Papers.arxiv_2503_00963.perturbedUniformMeasure`: local uniform perturbation center law and
  its probability/density properties.
* `Papers.arxiv_2503_00963.correlatedTwoBoxSet`,
  `Papers.arxiv_2503_00963.correlatedTwoBoxDensity`,
  `Papers.arxiv_2503_00963.correlatedTwoBoxMeasure`,
  `Papers.arxiv_2503_00963.not_indepFun_correlatedTwoBoxMeasure`,
  `Papers.arxiv_2503_00963.not_exists_product_ae_correlatedTwoBoxDensity`: correlated continuous
  two-center law witnessing non-independence and absence of any almost-everywhere product density.

## Source correspondence

* Section 2, Lemma 1 (`main.tex`, lines 135–147):
  `interpolationMatrix`, `IsUnisolventForSpan`, `isUnisolventForSpan_iff_isUnit_det`,
  `isUnisolventForSpan_iff_det_ne_zero`, `exists_det_interpolationMatrix_ne_zero`,
  `analyticOnNhd_det_interpolationMatrix`, `volume_det_interpolationMatrix_eq_zero`,
  `volume_nonUnisolvent_eq_zero`, `volume_det_interpolationMatrix_eq_zero_univ`.
* Section 2, Remark 1 (`main.tex`, lines 189–194):
  `unitCubeBox`, `shiftedCubeBox`, `correlatedTwoBoxSet`, `correlatedTwoBoxDensity`,
  `correlatedTwoBoxMeasure`, `isProbabilityMeasure_correlatedTwoBoxMeasure`,
  `hasPDF_id_correlatedTwoBoxMeasure`, `not_indepFun_correlatedTwoBoxMeasure`,
  `not_exists_product_ae_correlatedTwoBoxDensity`.
* Section 3, local random perturbation centers (`main.tex`,
  lines 200–208): `perturbedCenterBox`, `perturbedUniformDensity`, `perturbedUniformMeasure`,
  `volume_perturbedCenterBox`, `integrable_perturbedUniformDensity`,
  `integral_perturbedUniformDensity`, `isProbabilityMeasure_perturbedUniformMeasure`,
  `hasPDF_id_perturbedUniformMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2503_00963

/-! ### Section 1: Interpolation Matrix and Subspace Unisolvence -/

/-- The `N × N` interpolation matrix `[f_j(P_i)]_{i, j}` associated with a family of real-valued
functions `f : Fin N → α → ℝ` and an `N`-tuple of evaluation points `P : Fin N → α`. -/
def interpolationMatrix {α : Type*} {N : ℕ} (f : Fin N → α → ℝ) (P : Fin N → α) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ f j (P i)

theorem interpolationMatrix_def {α : Type*} {N : ℕ} (f : Fin N → α → ℝ) (P : Fin N → α) :
    interpolationMatrix f P = Matrix.of fun i j ↦ f j (P i) := by
  rfl

@[simp, grind =]
theorem interpolationMatrix_apply {α : Type*} {N : ℕ} (f : Fin N → α → ℝ) (P : Fin N → α)
    (i j : Fin N) :
    interpolationMatrix f P i j = f j (P i) := by
  rfl

/-- An `N`-tuple `P : Fin N → α` is unisolvent for interpolation on `A` in the real linear span of
`f₁, …, f_N` if for every target vector `y : Fin N → ℝ` there exists a unique function `s` in
`Submodule.span ℝ (Set.range fun j ↦ A.domRestrict (f j))` taking the value `y i` at `P i`
whenever `P i ∈ A`. -/
def IsUnisolventForSpan {α : Type*} {N : ℕ} (A : Set α) (f : Fin N → α → ℝ) (P : Fin N → α) :
    Prop :=
  ∀ y : Fin N → ℝ,
    ∃! s : Submodule.span ℝ (Set.range fun j ↦ A.domRestrict (f j)),
      ∀ (i : Fin N) (hi : P i ∈ A), s.1 ⟨P i, hi⟩ = y i

theorem isUnisolventForSpan_def {α : Type*} {N : ℕ} (A : Set α) (f : Fin N → α → ℝ)
    (P : Fin N → α) :
    IsUnisolventForSpan A f P =
      ∀ y : Fin N → ℝ,
        ∃! s : Submodule.span ℝ (Set.range fun j ↦ A.domRestrict (f j)),
          ∀ (i : Fin N) (hi : P i ∈ A), s.1 ⟨P i, hi⟩ = y i := by
  rfl

@[simp, grind =]
theorem isUnisolventForSpan_iff {α : Type*} {N : ℕ} {A : Set α} {f : Fin N → α → ℝ}
    {P : Fin N → α} :
    IsUnisolventForSpan A f P ↔
      ∀ y : Fin N → ℝ,
        ∃! s : Submodule.span ℝ (Set.range fun j ↦ A.domRestrict (f j)),
          ∀ (i : Fin N) (hi : P i ∈ A), s.1 ⟨P i, hi⟩ = y i := by
  rfl

/-- Evaluating a linear combination of restricted basis functions at points of `A` computes the
matrix-vector product with `interpolationMatrix f P`. -/
private lemma eval_span_equivFun_symm {α : Type*} {N : ℕ} {A : Set α} {f : Fin N → α → ℝ}
    (hf_lin : LinearIndependent ℝ (fun j : Fin N ↦ A.domRestrict (f j)))
    {P : Fin N → α} (c : Fin N → ℝ) (i : Fin N) (hi : P i ∈ A) :
    (((Module.Basis.span hf_lin).equivFun.symm c).1) ⟨P i, hi⟩ =
      (interpolationMatrix f P).mulVec c i := by
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    Module.Basis.coe_span_apply, Set.domRestrict_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    interpolationMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (c j) (f j (P i))

/-- For a linearly independent family on `A` and an `N`-tuple `P` of points in `A`, subspace
interpolation unisolvence is equivalent to the determinant of `interpolationMatrix f P` being a
unit in `ℝ`. -/
theorem isUnisolventForSpan_iff_isUnit_det {α : Type*} {N : ℕ} {A : Set α} {f : Fin N → α → ℝ}
    {P : Fin N → α}
    (hf_lin : LinearIndependent ℝ (fun j : Fin N ↦ A.domRestrict (f j)))
    (hP : ∀ i, P i ∈ A) :
    IsUnisolventForSpan A f P ↔ IsUnit (interpolationMatrix f P).det := by
  let e := (Module.Basis.span hf_lin).equivFun.toEquiv
  have hcond : ∀ (c : Fin N → ℝ) (y : Fin N → ℝ),
      (∀ (i : Fin N) (hi : P i ∈ A), (e.symm c).1 ⟨P i, hi⟩ = y i) ↔
        (interpolationMatrix f P).mulVec c = y := by
    intro c y
    constructor
    · intro h
      ext i
      have hi : (((Module.Basis.span hf_lin).equivFun.symm c).1) ⟨P i, hP i⟩ = y i := h i (hP i)
      rwa [eval_span_equivFun_symm hf_lin c i (hP i)] at hi
    · intro h i hi
      change (((Module.Basis.span hf_lin).equivFun.symm c).1) ⟨P i, hP i⟩ = y i
      rw [eval_span_equivFun_symm hf_lin c i (hP i), ← h]
  have hbij : IsUnisolventForSpan A f P ↔ Function.Bijective (interpolationMatrix f P).mulVec := by
    rw [isUnisolventForSpan_iff, Function.bijective_iff_existsUnique]
    exact forall_congr' fun y ↦ e.existsUnique_congr' fun c ↦ hcond c y
  rw [hbij, Function.Bijective, Matrix.mulVec_injective_iff_isUnit,
    Matrix.mulVec_surjective_iff_isUnit, and_self, Matrix.isUnit_iff_isUnit_det]

/-- Over `ℝ`, subspace interpolation unisolvence for a linearly independent family on `A` at points
`P` in `A` holds if and only if `(interpolationMatrix f P).det ≠ 0`. -/
theorem isUnisolventForSpan_iff_det_ne_zero {α : Type*} {N : ℕ} {A : Set α} {f : Fin N → α → ℝ}
    {P : Fin N → α}
    (hf_lin : LinearIndependent ℝ (fun j : Fin N ↦ A.domRestrict (f j)))
    (hP : ∀ i, P i ∈ A) :
    IsUnisolventForSpan A f P ↔ (interpolationMatrix f P).det ≠ 0 := by
  rw [isUnisolventForSpan_iff_isUnit_det hf_lin hP, isUnit_iff_ne_zero]

/-- If `f₁, …, f_N` are linearly independent on `A`, then there exists an `N`-tuple `P` of points
in `A` whose interpolation matrix has non-zero determinant. -/
theorem exists_det_interpolationMatrix_ne_zero {α : Type*} {N : ℕ} {A : Set α}
    {f : Fin N → α → ℝ}
    (hf_lin : LinearIndependent ℝ (fun j : Fin N ↦ A.domRestrict (f j))) :
    ∃ P : Fin N → α, (∀ i, P i ∈ A) ∧ (interpolationMatrix f P).det ≠ 0 := by
  induction N with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  | succ n ih =>
    have hf_init : LinearIndependent ℝ (fun j : Fin n ↦ A.domRestrict (f j.castSucc)) :=
      hf_lin.comp Fin.castSucc (Fin.castSucc_injective n)
    obtain ⟨P₀, hP₀, hdet₀⟩ := ih hf_init
    let M : α → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      fun x ↦ interpolationMatrix f (Fin.snoc P₀ x)
    have hsub_indep : ∀ (x : α) (j : Fin (n + 1)),
        (M x).submatrix (Fin.last n).succAbove j.succAbove =
          Matrix.of fun i k : Fin n ↦ f (j.succAbove k) (P₀ i) := by
      intro x j
      ext i k
      simp [M, interpolationMatrix, Fin.succAbove_last, Fin.snoc_castSucc]
    let c : Fin (n + 1) → ℝ := fun j ↦
      (-1 : ℝ) ^ ((Fin.last n : ℕ) + (j : ℕ)) *
        (Matrix.of fun i k : Fin n ↦ f (j.succAbove k) (P₀ i)).det
    have hc_last : c (Fin.last n) ≠ 0 := by
      have hsub_last :
          (Matrix.of fun i k : Fin n ↦ f ((Fin.last n).succAbove k) (P₀ i)) =
            interpolationMatrix (fun k : Fin n ↦ f k.castSucc) P₀ := by
        ext i k
        simp [interpolationMatrix, Fin.succAbove_last]
      simp only [c, hsub_last]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet₀
    have hdet_expand : ∀ x : α, (M x).det = ∑ j : Fin (n + 1), c j * f j x := by
      intro x
      rw [Matrix.det_succ_row (M x) (Fin.last n)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsub_indep x j]
      simp only [M, interpolationMatrix_apply, Fin.snoc_last, c]
      ring
    have hex : ∃ x ∈ A, (M x).det ≠ 0 := by
      by_contra hall
      push Not at hall
      have hcomb : ∑ j : Fin (n + 1), c j • A.domRestrict (f j) = 0 := by
        ext ⟨x, hx⟩
        have hx0 := hall x hx
        rw [hdet_expand x] at hx0
        simpa [Set.domRestrict_apply, smul_eq_mul] using hx0
      exact hc_last (Fintype.linearIndependent_iff.mp hf_lin c hcomb (Fin.last n))
    obtain ⟨x, hxA, hx_ne⟩ := hex
    refine ⟨Fin.snoc P₀ x, ?_, hx_ne⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa using hxA
    · intro k
      simpa using hP₀ k

/-! ### Section 2: Null Lebesgue Measure of Non-Unisolvent `N`-Tuples -/

/-- If `f₁, …, f_N` are real-analytic on a neighborhood of every point of `A ⊆ ℝ^d`, then the
determinant `P ↦ (interpolationMatrix f P).det` is real-analytic on a neighborhood of every point
of `A^N`. -/
theorem analyticOnNhd_det_interpolationMatrix {d N : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ j, AnalyticOnNhd ℝ (f j) A) :
    AnalyticOnNhd ℝ
      (fun P : Fin N → EuclideanSpace ℝ (Fin d) ↦ (interpolationMatrix f P).det)
      (Set.univ.pi fun _ ↦ A) := by
  intro P hP
  simp_rw [Matrix.det_apply', interpolationMatrix_apply]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
  refine analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_
  exact AnalyticAt.comp (g := f i) (f := fun Q : Fin N → EuclideanSpace ℝ (Fin d) ↦ Q (σ i))
    (hf i (P (σ i)) (hP (σ i) trivial))
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) (σ i)).analyticAt P)

/-- For an open connected domain `A ⊆ ℝ^d` and linearly independent real-analytic functions
`f₁, …, f_N` on `A`, the set of `N`-tuples in `A^N` with vanishing interpolation determinant has
Lebesgue measure zero. -/
theorem volume_det_interpolationMatrix_eq_zero {d N : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_open : IsOpen A) (hA_conn : IsConnected A)
    (hf_an : ∀ j, AnalyticOn ℝ (f j) A)
    (hf_lin : LinearIndependent ℝ (fun j : Fin N ↦ A.domRestrict (f j))) :
    (volume : Measure (Fin N → EuclideanSpace ℝ (Fin d)))
      {P ∈ Set.univ.pi (fun _ : Fin N ↦ A) | (interpolationMatrix f P).det = 0} = 0 := by
  have hf_nhd : ∀ j, AnalyticOnNhd ℝ (f j) A :=
    fun j ↦ hA_open.analyticOn_iff_analyticOnNhd.mp (hf_an j)
  have hdet_an : AnalyticOnNhd ℝ
      (fun P : Fin N → EuclideanSpace ℝ (Fin d) ↦ (interpolationMatrix f P).det)
      (Set.univ.pi fun _ ↦ A) :=
    analyticOnNhd_det_interpolationMatrix hf_nhd
  have hpre : IsPreconnected (Set.univ.pi fun _ : Fin N ↦ A) :=
    isPreconnected_univ_pi fun _ ↦ hA_conn.isPreconnected
  obtain ⟨P₀, hP₀, hdet₀⟩ := exists_det_interpolationMatrix_ne_zero hf_lin
  have hne : ∃ P ∈ Set.univ.pi (fun _ : Fin N ↦ A), (interpolationMatrix f P).det ≠ 0 :=
    ⟨P₀, fun i _ ↦ hP₀ i, hdet₀⟩
  exact hdet_an.measure_setOf_eq_zero hpre hne

/-- For an open connected domain `A ⊆ ℝ^d` and linearly independent real-analytic functions
`f₁, …, f_N` on `A`, the set of non-unisolvent `N`-tuples in `A^N` for interpolation in
`span {f₁, …, f_N}` has Lebesgue measure zero. -/
theorem volume_nonUnisolvent_eq_zero {d N : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_open : IsOpen A) (hA_conn : IsConnected A)
    (hf_an : ∀ j, AnalyticOn ℝ (f j) A)
    (hf_lin : LinearIndependent ℝ (fun j : Fin N ↦ A.domRestrict (f j))) :
    (volume : Measure (Fin N → EuclideanSpace ℝ (Fin d)))
      {P ∈ Set.univ.pi (fun _ : Fin N ↦ A) | ¬ IsUnisolventForSpan A f P} = 0 := by
  have hset : {P ∈ Set.univ.pi (fun _ : Fin N ↦ A) | ¬ IsUnisolventForSpan A f P} =
      {P ∈ Set.univ.pi (fun _ : Fin N ↦ A) | (interpolationMatrix f P).det = 0} := by
    ext P
    simp only [mem_ofPred_eq, mem_univ_pi]
    refine and_congr_right fun hP ↦ ?_
    rw [isUnisolventForSpan_iff_det_ne_zero hf_lin hP, not_not]
  rw [hset]
  exact volume_det_interpolationMatrix_eq_zero hA_open hA_conn hf_an hf_lin

/-- Global form on all of `(ℝ^d)^N`: if `f₁, …, f_N` are linearly independent entire real-analytic
functions on `ℝ^d`, then the set of `N`-tuples `P` with `(interpolationMatrix f P).det = 0` has
Lebesgue measure zero. -/
theorem volume_det_interpolationMatrix_eq_zero_univ {d N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_an : ∀ j, AnalyticOnNhd ℝ (f j) Set.univ)
    (hf_lin : LinearIndependent ℝ f) :
    (volume : Measure (Fin N → EuclideanSpace ℝ (Fin d)))
      {P : Fin N → EuclideanSpace ℝ (Fin d) | (interpolationMatrix f P).det = 0} = 0 := by
  have hf_lin_univ : LinearIndependent ℝ
      (fun j : Fin N ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin d))).domRestrict (f j)) := by
    rw [Fintype.linearIndependent_iff] at hf_lin ⊢
    intro g hg
    apply hf_lin g
    ext x
    have hx := congrFun hg ⟨x, trivial⟩
    simpa [Set.domRestrict_apply] using hx
  have hset : {P : Fin N → EuclideanSpace ℝ (Fin d) | (interpolationMatrix f P).det = 0} =
      {P ∈ Set.univ.pi (fun _ : Fin N ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) |
        (interpolationMatrix f P).det = 0} := by
    ext P
    simp
  rw [hset]
  exact volume_det_interpolationMatrix_eq_zero isOpen_univ isConnected_univ
    (fun j ↦ (hf_an j).analyticOn) hf_lin_univ

/-! ### Section 3: Concrete Continuous Center Probability Distributions -/

/-- Measurability and Lebesgue volume of an open coordinate box in `EuclideanSpace ℝ (Fin d)`. -/
private lemma isOpen_coordBox {d : ℕ} (a b : Fin d → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ m : Fin d, x.ofLp m ∈ Set.Ioo (a m) (b m)} := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ m : Fin d, x.ofLp m ∈ Set.Ioo (a m) (b m)} =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun m ↦ Set.Ioo (a m) (b m)) := by
    ext x
    simp
  rw [hpre]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

private lemma volume_coordBox {d : ℕ} (a b : Fin d → ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {x : EuclideanSpace ℝ (Fin d) | ∀ m : Fin d, x.ofLp m ∈ Set.Ioo (a m) (b m)} =
      ∏ m : Fin d, ENNReal.ofReal (b m - a m) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ m : Fin d, x.ofLp m ∈ Set.Ioo (a m) (b m)} =
      e ⁻¹' (Set.univ.pi fun m ↦ Set.Ioo (a m) (b m)) := by
    ext x
    simp [e]
  rw [hpre, hmp.measure_preimage_emb e.measurableEmbedding, Real.volume_pi_Ioo]

/-! #### Subsection 3.1: Local Uniform Perturbation Center Distribution -/

/-- Open hypercube neighborhood of radius `δ` in `(ℝ^d)^N` around a fixed `N`-tuple of points `P`,
modeling local uniform random perturbations `X_j ∈ P_j + (-δ, δ)^d`. -/
def perturbedCenterBox {d N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
  Set.univ.pi fun j ↦
    {C : EuclideanSpace ℝ (Fin d) |
      ∀ m : Fin d, C.ofLp m ∈ Set.Ioo ((P j).ofLp m - δ) ((P j).ofLp m + δ)}

theorem perturbedCenterBox_def {d N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    perturbedCenterBox P δ =
      Set.univ.pi fun j ↦
        {C : EuclideanSpace ℝ (Fin d) |
          ∀ m : Fin d, C.ofLp m ∈ Set.Ioo ((P j).ofLp m - δ) ((P j).ofLp m + δ)} := by
  rfl

/-- Uniform probability density on `perturbedCenterBox P δ`. -/
def perturbedUniformDensity {d N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ :=
  (perturbedCenterBox P δ).indicator fun _ ↦ ((2 * δ) ^ (d * N))⁻¹

theorem perturbedUniformDensity_def {d N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    perturbedUniformDensity P δ =
      (perturbedCenterBox P δ).indicator fun _ ↦ ((2 * δ) ^ (d * N))⁻¹ := by
  rfl

/-- Continuous probability measure on `(ℝ^d)^N` with uniform density on `perturbedCenterBox P δ`. -/
def perturbedUniformMeasure {d N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun C ↦ ENNReal.ofReal (perturbedUniformDensity P δ C)

theorem perturbedUniformMeasure_def {d N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    perturbedUniformMeasure P δ =
      volume.withDensity fun C ↦ ENNReal.ofReal (perturbedUniformDensity P δ C) := by
  rfl

private lemma isOpen_perturbedCenterBox {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsOpen (perturbedCenterBox P δ) :=
  isOpen_set_pi Set.finite_univ fun j _ ↦
    isOpen_coordBox (fun m ↦ (P j).ofLp m - δ) (fun m ↦ (P j).ofLp m + δ)

/-- The local uniform perturbation density is everywhere non-negative when `0 < δ`. -/
theorem perturbedUniformDensity_nonneg {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ C, 0 ≤ perturbedUniformDensity P δ C := by
  intro C
  unfold perturbedUniformDensity
  apply Set.indicator_nonneg
  intro _ _
  positivity

/-- Exact Lebesgue volume `(2 * δ) ^ (d * N)` of `perturbedCenterBox P δ` for `0 < δ`. -/
theorem volume_perturbedCenterBox {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    (volume : Measure (Fin N → EuclideanSpace ℝ (Fin d))) (perturbedCenterBox P δ) =
      ENNReal.ofReal ((2 * δ) ^ (d * N)) := by
  have h2δ : 0 ≤ 2 * δ := by positivity
  rw [perturbedCenterBox, volume_pi_pi]
  have hfactor : ∀ j : Fin N,
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
        {C : EuclideanSpace ℝ (Fin d) |
          ∀ m : Fin d, C.ofLp m ∈ Set.Ioo ((P j).ofLp m - δ) ((P j).ofLp m + δ)} =
        ENNReal.ofReal ((2 * δ) ^ d) := by
    intro j
    rw [volume_coordBox]
    have hdiff : ∀ m : Fin d, ((P j).ofLp m + δ) - ((P j).ofLp m - δ) = 2 * δ := fun _ ↦ by ring
    simp_rw [hdiff]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow h2δ]
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (pow_nonneg h2δ d), ← pow_mul]

/-- The local uniform perturbation density is integrable on `(ℝ^d)^N` for `0 < δ`. -/
theorem integrable_perturbedUniformDensity {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (perturbedUniformDensity P δ) volume := by
  unfold perturbedUniformDensity
  refine (integrable_indicator_iff (isOpen_perturbedCenterBox P δ).measurableSet).mpr ?_
  rw [IntegrableOn]
  refine integrable_const_iff.mpr (Or.inr ⟨?_⟩)
  rw [Measure.restrict_apply_univ, volume_perturbedCenterBox P hδ]
  exact ENNReal.ofReal_lt_top

/-- The integral of `perturbedUniformDensity P δ` over `(ℝ^d)^N` equals `1` for `0 < δ`. -/
theorem integral_perturbedUniformDensity {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∫ C, perturbedUniformDensity P δ C = 1 := by
  have hpos : (0 : ℝ) < (2 * δ) ^ (d * N) := by positivity
  unfold perturbedUniformDensity
  rw [integral_indicator (isOpen_perturbedCenterBox P δ).measurableSet, setIntegral_const,
    Measure.real, volume_perturbedCenterBox P hδ, ENNReal.toReal_ofReal hpos.le, smul_eq_mul,
    mul_inv_cancel₀ hpos.ne']

/-- For `0 < δ`, `perturbedUniformMeasure P δ` is a probability measure on `(ℝ^d)^N`. -/
theorem isProbabilityMeasure_perturbedUniformMeasure {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (perturbedUniformMeasure P δ) := by
  constructor
  rw [perturbedUniformMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_perturbedUniformDensity P hδ)
      (Filter.Eventually.of_forall (perturbedUniformDensity_nonneg P hδ)),
    integral_perturbedUniformDensity P hδ, ENNReal.ofReal_one]

/-- The identity random vector on `(ℝ^d)^N` has a probability density function under
`perturbedUniformMeasure P δ` with respect to Lebesgue measure. -/
instance hasPDF_id_perturbedUniformMeasure {d N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    HasPDF id (perturbedUniformMeasure P δ) volume := by
  refine hasPDF_of_map_eq_withDensity measurable_id.aemeasurable
    (fun C ↦ ENNReal.ofReal (perturbedUniformDensity P δ C)) ?_ ?_
  · exact (measurable_const.indicator
      (isOpen_perturbedCenterBox P δ).measurableSet).ennreal_ofReal.aemeasurable
  · exact Measure.map_id

/-! #### Subsection 3.2: Correlated Non-Product Two-Center Distribution -/

/-- The open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCubeBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ∀ m : Fin d, x.ofLp m ∈ Set.Ioo (0 : ℝ) 1}

theorem unitCubeBox_def (d : ℕ) :
    unitCubeBox d =
      {x : EuclideanSpace ℝ (Fin d) | ∀ m : Fin d, x.ofLp m ∈ Set.Ioo (0 : ℝ) 1} := by
  rfl

/-- The shifted open unit cube `(2, 3)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def shiftedCubeBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ∀ m : Fin d, x.ofLp m ∈ Set.Ioo (2 : ℝ) 3}

theorem shiftedCubeBox_def (d : ℕ) :
    shiftedCubeBox d =
      {x : EuclideanSpace ℝ (Fin d) | ∀ m : Fin d, x.ofLp m ∈ Set.Ioo (2 : ℝ) 3} := by
  rfl

/-- Support of the correlated two-center distribution: both centers lie in `(0, 1)^d` or both
centers lie in `(2, 3)^d`. -/
def correlatedTwoBoxSet (d : ℕ) : Set (Fin 2 → EuclideanSpace ℝ (Fin d)) :=
  {C | (C 0 ∈ unitCubeBox d ∧ C 1 ∈ unitCubeBox d) ∨
    (C 0 ∈ shiftedCubeBox d ∧ C 1 ∈ shiftedCubeBox d)}

theorem correlatedTwoBoxSet_def (d : ℕ) :
    correlatedTwoBoxSet d =
      {C | (C 0 ∈ unitCubeBox d ∧ C 1 ∈ unitCubeBox d) ∨
        (C 0 ∈ shiftedCubeBox d ∧ C 1 ∈ shiftedCubeBox d)} := by
  rfl

/-- Piecewise-constant joint density equal to `1 / 2` on `correlatedTwoBoxSet d` and `0`
elsewhere. -/
def correlatedTwoBoxDensity (d : ℕ) : (Fin 2 → EuclideanSpace ℝ (Fin d)) → ℝ :=
  (correlatedTwoBoxSet d).indicator fun _ ↦ (1 / 2 : ℝ)

theorem correlatedTwoBoxDensity_def (d : ℕ) :
    correlatedTwoBoxDensity d = (correlatedTwoBoxSet d).indicator fun _ ↦ (1 / 2 : ℝ) := by
  rfl

/-- Continuous measure on `Fin 2 → EuclideanSpace ℝ (Fin d)` induced by
`correlatedTwoBoxDensity d`. -/
def correlatedTwoBoxMeasure (d : ℕ) : Measure (Fin 2 → EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun C ↦ ENNReal.ofReal (correlatedTwoBoxDensity d C)

theorem correlatedTwoBoxMeasure_def (d : ℕ) :
    correlatedTwoBoxMeasure d =
      volume.withDensity fun C ↦ ENNReal.ofReal (correlatedTwoBoxDensity d C) := by
  rfl

private lemma isOpen_unitCubeBox (d : ℕ) : IsOpen (unitCubeBox d) :=
  isOpen_coordBox (fun _ ↦ 0) (fun _ ↦ 1)

private lemma isOpen_shiftedCubeBox (d : ℕ) : IsOpen (shiftedCubeBox d) :=
  isOpen_coordBox (fun _ ↦ 2) (fun _ ↦ 3)

private lemma volume_unitCubeBox (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCubeBox d) = 1 := by
  rw [unitCubeBox, volume_coordBox]
  simp

private lemma volume_shiftedCubeBox (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (shiftedCubeBox d) = 1 := by
  rw [shiftedCubeBox, volume_coordBox]
  have h32 : (3 : ℝ) - 2 = 1 := by norm_num
  simp [h32]

private lemma disjoint_unitCubeBox_shiftedCubeBox {d : ℕ} (hd : 0 < d) :
    Disjoint (unitCubeBox d) (shiftedCubeBox d) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  let m₀ : Fin d := ⟨0, hd⟩
  have h0 := (hx0 m₀).2
  have h1 := (hx1 m₀).1
  linarith

private lemma correlatedTwoBoxSet_eq_union (d : ℕ) :
    correlatedTwoBoxSet d =
      (Set.univ.pi fun _ : Fin 2 ↦ unitCubeBox d) ∪
        (Set.univ.pi fun _ : Fin 2 ↦ shiftedCubeBox d) := by
  ext C
  simp [correlatedTwoBoxSet, Fin.forall_fin_two]

private lemma isOpen_correlatedTwoBoxSet (d : ℕ) : IsOpen (correlatedTwoBoxSet d) := by
  rw [correlatedTwoBoxSet_eq_union]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_unitCubeBox d).union
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_shiftedCubeBox d)

private lemma volume_correlatedTwoBoxSet {d : ℕ} (hd : 0 < d) :
    (volume : Measure (Fin 2 → EuclideanSpace ℝ (Fin d))) (correlatedTwoBoxSet d) = 2 := by
  rw [correlatedTwoBoxSet_eq_union]
  have hdisj : Disjoint
      (Set.univ.pi fun _ : Fin 2 ↦ unitCubeBox d)
      (Set.univ.pi fun _ : Fin 2 ↦ shiftedCubeBox d) := by
    rw [Set.disjoint_left]
    intro C hC0 hC1
    exact Set.disjoint_left.mp (disjoint_unitCubeBox_shiftedCubeBox hd)
      (hC0 0 trivial) (hC1 0 trivial)
  rw [measure_union hdisj
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_shiftedCubeBox d).measurableSet,
    volume_pi_pi, volume_pi_pi]
  simp [volume_unitCubeBox, volume_shiftedCubeBox, one_add_one_eq_two]

/-- The correlated two-box density is everywhere non-negative. -/
theorem correlatedTwoBoxDensity_nonneg (d : ℕ) :
    ∀ C, 0 ≤ correlatedTwoBoxDensity d C := by
  intro C
  unfold correlatedTwoBoxDensity
  apply Set.indicator_nonneg
  intro _ _
  norm_num

/-- The correlated two-box density is integrable with respect to Lebesgue measure on
`(ℝ^d)^2`. -/
theorem integrable_correlatedTwoBoxDensity (d : ℕ) :
    Integrable (correlatedTwoBoxDensity d) volume := by
  unfold correlatedTwoBoxDensity
  refine (integrable_indicator_iff (isOpen_correlatedTwoBoxSet d).measurableSet).mpr ?_
  rw [IntegrableOn]
  refine integrable_const_iff.mpr (Or.inr ⟨?_⟩)
  rw [Measure.restrict_apply_univ, correlatedTwoBoxSet_eq_union]
  refine lt_of_le_of_lt (measure_union_le _ _) ?_
  rw [volume_pi_pi, volume_pi_pi]
  simp [volume_unitCubeBox, volume_shiftedCubeBox]

/-- For `0 < d`, `correlatedTwoBoxMeasure d` is a probability measure on `(ℝ^d)^2`. -/
theorem isProbabilityMeasure_correlatedTwoBoxMeasure {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (correlatedTwoBoxMeasure d) := by
  constructor
  rw [correlatedTwoBoxMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfun : (fun C ↦ ENNReal.ofReal (correlatedTwoBoxDensity d C)) =
      (correlatedTwoBoxSet d).indicator fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ) := by
    ext C
    by_cases hC : C ∈ correlatedTwoBoxSet d <;> simp [correlatedTwoBoxDensity, hC]
  rw [hfun, lintegral_indicator (isOpen_correlatedTwoBoxSet d).measurableSet, lintegral_const,
    Measure.restrict_apply_univ, volume_correlatedTwoBoxSet hd]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [hhalf, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

/-- The identity random vector on `(ℝ^d)^2` has a probability density function under
`correlatedTwoBoxMeasure d` with respect to Lebesgue measure. -/
instance hasPDF_id_correlatedTwoBoxMeasure (d : ℕ) :
    HasPDF id (correlatedTwoBoxMeasure d) volume := by
  refine hasPDF_of_map_eq_withDensity measurable_id.aemeasurable
    (fun C ↦ ENNReal.ofReal (correlatedTwoBoxDensity d C)) ?_ ?_
  · exact (measurable_const.indicator
      (isOpen_correlatedTwoBoxSet d).measurableSet).ennreal_ofReal.aemeasurable
  · exact Measure.map_id

private lemma correlatedTwoBoxMeasure_apply {d : ℕ}
    {S : Set (Fin 2 → EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    correlatedTwoBoxMeasure d S =
      ENNReal.ofReal (1 / 2 : ℝ) * volume (correlatedTwoBoxSet d ∩ S) := by
  rw [correlatedTwoBoxMeasure, withDensity_apply _ hS]
  have hfun : (fun C ↦ ENNReal.ofReal (correlatedTwoBoxDensity d C)) =
      (correlatedTwoBoxSet d).indicator fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ) := by
    ext C
    by_cases hC : C ∈ correlatedTwoBoxSet d <;> simp [correlatedTwoBoxDensity, hC]
  rw [hfun, lintegral_indicator (isOpen_correlatedTwoBoxSet d).measurableSet, lintegral_const,
    Measure.restrict_restrict (isOpen_correlatedTwoBoxSet d).measurableSet,
    Measure.restrict_apply_univ]

/-- For `0 < d`, the two center coordinates `C ↦ C 0` and `C ↦ C 1` are not independent under
`correlatedTwoBoxMeasure d`. -/
theorem not_indepFun_correlatedTwoBoxMeasure {d : ℕ} (hd : 0 < d) :
    ¬ IndepFun (fun C : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ C 0)
      (fun C ↦ C 1) (correlatedTwoBoxMeasure d) := by
  intro hind
  let E₀ : Set (Fin 2 → EuclideanSpace ℝ (Fin d)) :=
    (fun C : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ C 0) ⁻¹' unitCubeBox d
  let E₁ : Set (Fin 2 → EuclideanSpace ℝ (Fin d)) :=
    (fun C : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ C 1) ⁻¹' shiftedCubeBox d
  have hE₀_comap : MeasurableSet[MeasurableSpace.comap (fun C ↦ C 0) inferInstance] E₀ :=
    ⟨unitCubeBox d, (isOpen_unitCubeBox d).measurableSet, rfl⟩
  have hE₁_comap : MeasurableSet[MeasurableSpace.comap (fun C ↦ C 1) inferInstance] E₁ :=
    ⟨shiftedCubeBox d, (isOpen_shiftedCubeBox d).measurableSet, rfl⟩
  have hprod := hind.meas_inter hE₀_comap hE₁_comap
  have hE₀_meas : MeasurableSet E₀ :=
    (isOpen_unitCubeBox d).measurableSet.preimage (measurable_pi_apply 0)
  have hE₁_meas : MeasurableSet E₁ :=
    (isOpen_shiftedCubeBox d).measurableSet.preimage (measurable_pi_apply 1)
  have hinter_empty : correlatedTwoBoxSet d ∩ (E₀ ∩ E₁) = ∅ := by
    ext C
    simp only [correlatedTwoBoxSet, E₀, E₁, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      mem_empty_iff_false, iff_false, not_and]
    rintro (⟨_, hC1⟩ | ⟨hC0, _⟩) h0 h1
    · exact Set.disjoint_left.mp (disjoint_unitCubeBox_shiftedCubeBox hd) hC1 h1
    · exact Set.disjoint_left.mp (disjoint_unitCubeBox_shiftedCubeBox hd) h0 hC0
  have hinter_zero : correlatedTwoBoxMeasure d (E₀ ∩ E₁) = 0 := by
    rw [correlatedTwoBoxMeasure_apply (hE₀_meas.inter hE₁_meas), hinter_empty, measure_empty,
      mul_zero]
  have hE₀_set : correlatedTwoBoxSet d ∩ E₀ = Set.univ.pi fun _ : Fin 2 ↦ unitCubeBox d := by
    ext C
    simp only [correlatedTwoBoxSet, E₀, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_univ_pi,
      Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨h0, h1⟩ | ⟨h0, _⟩, h0'⟩
      · exact ⟨h0, h1⟩
      · exact False.elim (Set.disjoint_left.mp (disjoint_unitCubeBox_shiftedCubeBox hd) h0' h0)
    · rintro ⟨h0, h1⟩
      exact ⟨Or.inl ⟨h0, h1⟩, h0⟩
  have hE₁_set : correlatedTwoBoxSet d ∩ E₁ = Set.univ.pi fun _ : Fin 2 ↦ shiftedCubeBox d := by
    ext C
    simp only [correlatedTwoBoxSet, E₁, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_univ_pi,
      Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨_, h1⟩ | ⟨h0, h1⟩, h1'⟩
      · exact False.elim (Set.disjoint_left.mp (disjoint_unitCubeBox_shiftedCubeBox hd) h1 h1')
      · exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨Or.inr ⟨h0, h1⟩, h1⟩
  have hhalf_ne : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := by
    simp
  have hE₀_val : correlatedTwoBoxMeasure d E₀ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [correlatedTwoBoxMeasure_apply hE₀_meas, hE₀_set, volume_pi_pi]
    simp [volume_unitCubeBox]
  have hE₁_val : correlatedTwoBoxMeasure d E₁ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [correlatedTwoBoxMeasure_apply hE₁_meas, hE₁_set, volume_pi_pi]
    simp [volume_shiftedCubeBox]
  rw [hinter_zero, hE₀_val, hE₁_val] at hprod
  exact mul_ne_zero hhalf_ne hhalf_ne hprod.symm

/-- For `0 < d`, `correlatedTwoBoxDensity d` does not agree Lebesgue-almost-everywhere on
`(ℝ^d)^2` with any product function `C ↦ σ₀ (C 0) * σ₁ (C 1)`. -/
theorem not_exists_product_ae_correlatedTwoBoxDensity {d : ℕ} (hd : 0 < d) :
    ¬ ∃ σ₀ σ₁ : EuclideanSpace ℝ (Fin d) → ℝ,
      correlatedTwoBoxDensity d =ᵐ[volume] fun C ↦ σ₀ (C 0) * σ₁ (C 1) := by
  rintro ⟨σ₀, σ₁, hae⟩
  let e : (Fin 2 → EuclideanSpace ℝ (Fin d)) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_finTwoArrow volume
  let ρ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ correlatedTwoBoxDensity d (e.symm p)
  have hae_prod : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume.prod volume,
      ρ p = σ₀ p.1 * σ₁ p.2 :=
    hmp.symm.quasiMeasurePreserving.ae hae
  have hae_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ρ (x, y) = σ₀ x * σ₁ y :=
    Measure.ae_ae_of_ae_prod hae_prod
  have hB₀_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCubeBox d) := by
    rw [volume_unitCubeBox]
    exact zero_lt_one
  have hB₁_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (shiftedCubeBox d) := by
    rw [volume_shiftedCubeBox]
    exact zero_lt_one
  have hex₀ : ∃ x₀ ∈ unitCubeBox d,
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ρ (x₀, y) = σ₀ x₀ * σ₁ y := by
    by_contra hno
    have hsub : unitCubeBox d ⊆
        {x | ¬ ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ρ (x, y) = σ₀ x * σ₁ y} :=
      fun x hx hxy ↦ hno ⟨x, hx, hxy⟩
    exact hB₀_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_ae))
  obtain ⟨x₀, hx₀, hy_x₀⟩ := hex₀
  have hex₁ : ∃ x₁ ∈ shiftedCubeBox d,
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ρ (x₁, y) = σ₀ x₁ * σ₁ y := by
    by_contra hno
    have hsub : shiftedCubeBox d ⊆
        {x | ¬ ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ρ (x, y) = σ₀ x * σ₁ y} :=
      fun x hx hxy ↦ hno ⟨x, hx, hxy⟩
    exact hB₁_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_ae))
  obtain ⟨x₁, hx₁, hy_x₁⟩ := hex₁
  have hy_both : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ρ (x₀, y) = σ₀ x₀ * σ₁ y ∧ ρ (x₁, y) = σ₀ x₁ * σ₁ y :=
    hy_x₀.and hy_x₁
  have hex_y₀ : ∃ y₀ ∈ unitCubeBox d,
      ρ (x₀, y₀) = σ₀ x₀ * σ₁ y₀ ∧ ρ (x₁, y₀) = σ₀ x₁ * σ₁ y₀ := by
    by_contra hno
    have hsub : unitCubeBox d ⊆
        {y | ¬ (ρ (x₀, y) = σ₀ x₀ * σ₁ y ∧ ρ (x₁, y) = σ₀ x₁ * σ₁ y)} :=
      fun y hy h ↦ hno ⟨y, hy, h⟩
    exact hB₀_pos.ne' (measure_mono_null hsub (ae_iff.mp hy_both))
  obtain ⟨y₀, hy₀, h00, h10⟩ := hex_y₀
  have hex_y₁ : ∃ y₁ ∈ shiftedCubeBox d,
      ρ (x₀, y₁) = σ₀ x₀ * σ₁ y₁ ∧ ρ (x₁, y₁) = σ₀ x₁ * σ₁ y₁ := by
    by_contra hno
    have hsub : shiftedCubeBox d ⊆
        {y | ¬ (ρ (x₀, y) = σ₀ x₀ * σ₁ y ∧ ρ (x₁, y) = σ₀ x₁ * σ₁ y)} :=
      fun y hy h ↦ hno ⟨y, hy, h⟩
    exact hB₁_pos.ne' (measure_mono_null hsub (ae_iff.mp hy_both))
  obtain ⟨y₁, hy₁, h01, h11⟩ := hex_y₁
  have hρ00 : ρ (x₀, y₀) = 1 / 2 := by
    have hmem : e.symm (x₀, y₀) ∈ correlatedTwoBoxSet d := Or.inl ⟨hx₀, hy₀⟩
    simp [ρ, correlatedTwoBoxDensity, hmem]
  have hρ11 : ρ (x₁, y₁) = 1 / 2 := by
    have hmem : e.symm (x₁, y₁) ∈ correlatedTwoBoxSet d := Or.inr ⟨hx₁, hy₁⟩
    simp [ρ, correlatedTwoBoxDensity, hmem]
  have hρ01 : ρ (x₀, y₁) = 0 := by
    have hnot : e.symm (x₀, y₁) ∉ correlatedTwoBoxSet d := by
      rintro (⟨_, h1⟩ | ⟨h0, _⟩)
      · exact Set.disjoint_left.mp (disjoint_unitCubeBox_shiftedCubeBox hd) h1 hy₁
      · exact Set.disjoint_left.mp (disjoint_unitCubeBox_shiftedCubeBox hd) hx₀ h0
    simp [ρ, correlatedTwoBoxDensity, hnot]
  rw [hρ00] at h00
  rw [hρ11] at h11
  rw [hρ01] at h01
  have hx₀_ne : σ₀ x₀ ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at h00
    norm_num at h00
  have hy₁_ne : σ₁ y₁ ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at h11
    norm_num at h11
  exact mul_ne_zero hx₀_ne hy₁_ne h01.symm

end Papers.arxiv_2503_00963
