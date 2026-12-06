module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Rinaldi, Alvise Sommariva, Marco
   Vianello, "Effective numerical integration on complex shaped elements by discrete signed
   measures", arXiv:2510.23069v1, https://arxiv.org/abs/2510.23069. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SimplexBernstein.PolyApprox
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Measure.Real

/-!
# Moment-Based Discrete Signed Measure Compression

Formalization of the measure compression theorem and stability corollaries (Section 2) of
*Effective numerical integration on complex shaped elements by discrete signed measures*
(arXiv:2510.23069) under standard Lean axioms. The cumulative error estimate, special cases,
counterexample to coefficient `1`, and remarks are formalized in
`Papers.arxiv_2510_23069.CompressionError`.

In the source paper, Theorem 2.1 also lists polynomial determination of `lam.support` (`hdet`),
the node-count lower bound `N ≤ M` (`hMN`), and finiteness of `μ` and `lam` as standing
hypotheses. These follow automatically: `isPolyDetermining_support_of_orthonormal` and
`card_nodes_ge_of_ortho` derive `hdet` and `hMN` from `hp`, `hortho`, and `hexact2n`, while
`isFiniteMeasure_of_integrable_polynomialsDegLE` and `isFiniteMeasure_of_ortho_exact` derive
finiteness of `μ` and `lam` from `hμ_int` and positive `(2n)`-exactness (and similarly from the
integrable densities in `cor_absCont_stability`). They are therefore proved as standalone
structural consequences and omitted as redundant hypotheses on `thm2_1_sum_weights`, `thm2_1`,
`cor_christoffel_bound_exists_max`, `cor_christoffel_bound`, and `cor_absCont_stability`, along
with node containment `x i ∈ lam.support` where it is not used.

## Main declarations

* `IsPolyDetermining`: polynomial-determining subsets of `EuclideanSpace ℝ (Fin d)`.
* `vandermondeMatrix`, `momentVec`, `cheapWeights`, `christoffelDiag`, `bestUniformPolyError`:
  Vandermonde evaluation matrix, moment vector, matrix-vector compression weights, reciprocal
  Christoffel diagonal, and best uniform polynomial approximation error on closed bounded supports.
* `isPolyDetermining_support_of_orthonormal`, `card_nodes_ge_of_ortho`,
  `isFiniteMeasure_of_integrable_polynomialsDegLE`, `isFiniteMeasure_of_ortho_exact`: automatic
  polynomial determination, node-count lower bound `(n + d).choose d ≤ Fintype.card ι`, and
  measure finiteness consequences.
* `thm2_1`, `thm2_1_moment_system`, `thm2_1_sum_weights`: moment-based discrete signed measure
  compression theorem, exactness on total-degree polynomials up to degree `n`, and weight `l^1`
  bound.
* `cor_christoffel_bound`, `cor_christoffel_bound_exists_max`, `cor_absCont_stability`:
  Christoffel-polynomial weight bound and density-ratio `L^2` stability via Bessel's inequality.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2510.23069v1`, Section 2, lines 103–190):
  - Theorem 2.1 (L106–144): `thm2_1`, `thm2_1_moment_system`, `thm2_1_sum_weights`,
    `isPolyDetermining_support_of_orthonormal`, `card_nodes_ge_of_ortho`.
  - Corollary 2.1, Eq. (5) (L148–154): `cor_christoffel_bound`, `cor_christoffel_bound_exists_max`.
  - Corollary 2.1, Eq. (6) (L155–190): `cor_absCont_stability`.

## Formalization Notes

* `thm2_1` explicitly assumes `hμ_int : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n, Integrable q μ`,
  which is implicit in `main_arxiv.tex:116` when `μ.support` may be unbounded and is discharged from
  boundedness in `cor_christoffel_bound` and `prop_errest_repaired`.
* `cor_absCont_stability` includes `h_pos : ∀ᵐ z ∂(volume.restrict μ.support), ω z ≠ 0 → 0 < σ z`
  to exclude Lean's `a / 0 = 0` totalization, matching the implicit a.e. finiteness of `ω^2 / σ` in
  `main_arxiv.tex:155–158`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Finset Matrix Real

namespace Papers.arxiv_2510_23069

/-! ### 1. Determining Supports, Vandermonde Matrix, Moments, and Compression Weights -/

section Definitions

/-- A subset `B` of `EuclideanSpace ℝ (Fin d)` is polynomial-determining of degree `n` if every
multivariate polynomial function of total degree at most `n` vanishing on `B` vanishes identically
on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsPolyDetermining (d n : ℕ) (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n, (∀ x ∈ B, q x = 0) → ∀ x, q x = 0

/-- Definitional equation for `IsPolyDetermining`. -/
theorem isPolyDetermining_def (d n : ℕ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    IsPolyDetermining d n B =
      (∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n, (∀ x ∈ B, q x = 0) → ∀ x, q x = 0) :=
  rfl

@[simp, grind =]
theorem isPolyDetermining_iff {d n : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} :
    IsPolyDetermining d n B ↔
      ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n, (∀ x ∈ B, q x = 0) → ∀ x, q x = 0 :=
  Iff.rfl

/-- Any superset of a degree-`n` polynomial-determining set is also degree-`n` determining. -/
theorem IsPolyDetermining.mono {d n : ℕ} {B₁ B₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsPolyDetermining d n B₁) (hsub : B₁ ⊆ B₂) : IsPolyDetermining d n B₂ :=
  fun q hq hvan ↦ hB q hq fun x hx ↦ hvan x (hsub hx)

/-- A degree-`n` polynomial-determining set is polynomial-determining for every lower degree
`m ≤ n`. -/
theorem IsPolyDetermining.antitone_deg {d m n : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsPolyDetermining d n B) (hmn : m ≤ n) : IsPolyDetermining d m B :=
  fun q hq hvan ↦ hB q (TauCeti.polynomialsDegLE_mono (Fin d) hmn hq) hvan

/-- Every polynomial-determining set is nonempty (since the constant polynomial `1` does not
vanish identically). -/
theorem IsPolyDetermining.nonempty {d n : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsPolyDetermining d n B) : B.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 := hB (fun _ ↦ 1) (TauCeti.const_mem_polynomialsDegLE (Fin d) n 1)
    (fun x hx ↦ by simp [hne] at hx) 0
  norm_num at h0

/-- Vandermonde-like evaluation matrix `V_{ij} = p_j(x_i)` for a family of functions `p` and
quadrature nodes `x`. -/
@[expose] def vandermondeMatrix {d : ℕ} {ι κ : Type*}
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ p j (x i)

theorem vandermondeMatrix_def {d : ℕ} {ι κ : Type*}
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    vandermondeMatrix p x = Matrix.of fun i j ↦ p j (x i) :=
  rfl

@[simp, grind =]
theorem vandermondeMatrix_apply {d : ℕ} {ι κ : Type*}
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) (j : κ) : vandermondeMatrix p x i j = p j (x i) :=
  rfl

/-- Moment vector `m_j = ∫ x in μ.support, p_j(x) ∂μ` of a measure `μ` against a family `p`. -/
@[expose] def momentVec {d : ℕ} {κ : Type*} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) : κ → ℝ :=
  fun j ↦ ∫ x in μ.support, p j x ∂μ

theorem momentVec_def {d : ℕ} {κ : Type*} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) :
    momentVec μ p = fun j ↦ ∫ x in μ.support, p j x ∂μ :=
  rfl

@[simp, grind =]
theorem momentVec_apply {d : ℕ} {κ : Type*} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) (j : κ) :
    momentVec μ p j = ∫ x in μ.support, p j x ∂μ :=
  rfl

/-- Compression weights `w_i = u_i * ∑ j, p_j(x_i) * m_j`, corresponding to `D(u) V m`. -/
@[expose] def cheapWeights {d : ℕ} {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ) (p : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (m : κ → ℝ) : ι → ℝ :=
  fun i ↦ u i * ∑ j, p j (x i) * m j

theorem cheapWeights_def {d : ℕ} {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ) (p : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (m : κ → ℝ) :
    cheapWeights u p x m = fun i ↦ u i * ∑ j, p j (x i) * m j :=
  rfl

@[simp, grind =]
theorem cheapWeights_apply {d : ℕ} {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ) (p : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (m : κ → ℝ) (i : ι) :
    cheapWeights u p x m i = u i * ∑ j, p j (x i) * m j :=
  rfl

theorem cheapWeights_eq_diagonal_mulVec {d : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (u : ι → ℝ) (p : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (m : κ → ℝ) :
    cheapWeights u p x m = Matrix.diagonal u *ᵥ (vandermondeMatrix p x *ᵥ m) := by
  ext i
  rw [cheapWeights_apply, Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct]

theorem cheapWeights_sub {d : ℕ} {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ) (p : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (m₁ m₂ : κ → ℝ) :
    cheapWeights u p x m₁ - cheapWeights u p x m₂ = cheapWeights u p x (m₁ - m₂) := by
  ext i
  simp [cheapWeights_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem cheapWeights_zero {d : ℕ} {ι κ : Type*} [Fintype κ]
    (u : ι → ℝ) (p : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    cheapWeights u p x 0 = 0 := by
  ext i
  simp

/-- Diagonal of the reproducing kernel (reciprocal Christoffel function)
`K_n(x, x) = ∑ j, p_j(x)^2`. -/
@[expose] def christoffelDiag {d : ℕ} {κ : Type*} [Fintype κ]
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, p j x ^ 2

theorem christoffelDiag_def {d : ℕ} {κ : Type*} [Fintype κ]
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    christoffelDiag p x = ∑ j, p j x ^ 2 :=
  rfl

@[simp, grind =]
theorem christoffelDiag_apply {d : ℕ} {κ : Type*} [Fintype κ]
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    christoffelDiag p x = ∑ j, p j x ^ 2 :=
  rfl

theorem christoffelDiag_nonneg {d : ℕ} {κ : Type*} [Fintype κ]
    (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ christoffelDiag p x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Best uniform approximation error of a function `f` continuous on a closed bounded subset `S`
by multivariate polynomials of total degree at most `n`. -/
@[expose] def bestUniformPolyError {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f S) : ℝ :=
  @MvPolynomial.bestPolyError (Fin d) S
    (isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩))
    n ⟨fun y ↦ f y.1, hf.domRestrict⟩

theorem bestUniformPolyError_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f S) :
    bestUniformPolyError S hS_closed hS_bdd n f hf =
      @MvPolynomial.bestPolyError (Fin d) S
        (isCompact_iff_compactSpace.mp
          (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩))
        n ⟨fun y ↦ f y.1, hf.domRestrict⟩ :=
  rfl

theorem bestUniformPolyError_eq_bestPolyError {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace S] (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f S) :
    bestUniformPolyError S hS_closed hS_bdd n f hf =
      MvPolynomial.bestPolyError S n ⟨fun y ↦ f y.1, hf.domRestrict⟩ :=
  rfl

theorem bestUniformPolyError_nonneg {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f S) :
    0 ≤ bestUniformPolyError S hS_closed hS_bdd n f hf := by
  let _ : CompactSpace S :=
    isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩)
  rw [bestUniformPolyError_eq_bestPolyError]
  exact MvPolynomial.bestPolyError_nonneg S n _

private lemma continuous_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun y : Fin d → ℝ ↦ MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p₁ p₂ ih₁ ih₂ =>
      simp only [MvPolynomial.eval_add]
      exact ih₁.add ih₂
  | mul_X p₀ i ih =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      exact ih.mul (continuous_apply i)

theorem bestUniformPolyError_le_of_mem {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f S)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ TauCeti.polynomialsDegLE (Fin d) n)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ y ∈ S, |f y - q y| ≤ C) :
    bestUniformPolyError S hS_closed hS_bdd n f hf ≤ C := by
  let _ : CompactSpace S :=
    isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩)
  rw [bestUniformPolyError_eq_bestPolyError]
  have hcont_q : Continuous (fun y : S ↦ q y.1) := by
    obtain ⟨p, -, rfl⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin d)).1 hq
    have hcoord : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ (fun i : Fin d ↦ z i)) :=
      continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i
    have hq_cont : Continuous (TauCeti.polynomialEvalₗ (Fin d) p) := by
      have hfn : TauCeti.polynomialEvalₗ (Fin d) p =
          fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ z i) p := by
        ext z
        rw [TauCeti.polynomialEvalₗ_apply]
      rw [hfn]
      exact (continuous_mvPolynomial_eval p).comp hcoord
    exact hq_cont.comp continuous_subtype_val
  let qC : C(S, ℝ) := ⟨fun y ↦ q y.1, hcont_q⟩
  have hqC_mem : qC ∈ MvPolynomial.polyRestrictionSubmodule S n := by
    rw [MvPolynomial.mem_polyRestrictionSubmodule_iff_exists_polynomialsDegLE]
    exact ⟨q, hq, fun _ ↦ rfl⟩
  refine (MvPolynomial.bestPolyError_le_of_mem _ hqC_mem).trans ?_
  rw [ContinuousMap.norm_le _ hC]
  intro y
  exact hbound y.1 y.2

end Definitions

/-! ### 2. Internal Euclidean Measure, Polynomial Basis, and Matrix Helpers -/

section Helpers

private lemma restrict_support_eq_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    μ.restrict μ.support = μ :=
  Measure.restrict_eq_self_of_ae_mem μ.support_mem_ae

/-- Integration over `μ.support` equals integration over the ambient space on
`EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem setIntegral_support_eq_integral {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in μ.support, f x ∂μ = ∫ x, f x ∂μ := by
  rw [restrict_support_eq_self]

/-- Moment vector entry rewritten as a full-space integral on `EuclideanSpace ℝ (Fin d)`. -/
theorem momentVec_apply_eq_integral {d : ℕ} {κ : Type*}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (p : κ → EuclideanSpace ℝ (Fin d) → ℝ) (j : κ) :
    momentVec μ p j = ∫ x, p j x ∂μ :=
  setIntegral_support_eq_integral μ (p j)

private lemma integrableOn_support_iff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IntegrableOn f μ.support μ ↔ Integrable f μ := by
  rw [IntegrableOn, restrict_support_eq_self]

/-- Dimension of `TauCeti.polynomialsDegLE (Fin d) n`. -/
theorem finrank_polynomialsDegLE_fin (d n : ℕ) :
    Module.finrank ℝ (TauCeti.polynomialsDegLE (Fin d) n) = (n + d).choose d := by
  simp [TauCeti.finrank_polynomialsDegLE]

/-- Every member of `TauCeti.polynomialsDegLE (Fin d) m` is continuous. -/
theorem continuous_of_mem_polynomialsDegLE {d m : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ TauCeti.polynomialsDegLE (Fin d) m) :
    Continuous q := by
  obtain ⟨p, -, rfl⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin d)).1 hq
  have hcoord : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ (fun i : Fin d ↦ z i)) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i
  have hfn : TauCeti.polynomialEvalₗ (Fin d) p =
      fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ z i) p := by
    ext z
    rw [TauCeti.polynomialEvalₗ_apply]
  rw [hfn]
  exact (continuous_mvPolynomial_eval p).comp hcoord

/-- Product of two polynomials of bounded total degree belongs to the sum-degree polynomial
space. -/
theorem mul_mem_polynomialsDegLE {d k₁ k₂ : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ TauCeti.polynomialsDegLE (Fin d) k₁)
    (hg : g ∈ TauCeti.polynomialsDegLE (Fin d) k₂) :
    (fun z ↦ f z * g z) ∈ TauCeti.polynomialsDegLE (Fin d) (k₁ + k₂) := by
  rw [TauCeti.mem_polynomialsDegLE_iff] at hf hg ⊢
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq),
    funext fun z ↦ by simp⟩

/-- Any finite measure with bounded support integrates all polynomials of every degree. -/
theorem integrable_of_isBounded_support {d m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hbdd : Bornology.IsBounded μ.support) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ TauCeti.polynomialsDegLE (Fin d) m) :
    Integrable q μ := by
  have hcomp : IsCompact μ.support :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨μ.isClosed_support, hbdd⟩
  have hcont : Continuous q := continuous_of_mem_polynomialsDegLE hq
  exact (integrableOn_support_iff μ q).mp (hcont.continuousOn.integrableOn_compact hcomp)

/-- Best uniform polynomial approximation exists in `TauCeti.polynomialsDegLE (Fin d) n` on a
closed bounded subset `S`. -/
theorem exists_bestUniformPolyApprox {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S) (n : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f S) :
    ∃ q ∈ TauCeti.polynomialsDegLE (Fin d) n,
      ∀ y ∈ S, |f y - q y| ≤ bestUniformPolyError S hS_closed hS_bdd n f hf := by
  have hcompS : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hcompS
  let fC : C(S, ℝ) := ⟨fun y ↦ f y.1, hf.domRestrict⟩
  obtain ⟨P, hP_mem, hP_norm⟩ := MvPolynomial.exists_bestPolyApprox S n fC
  obtain ⟨q, hq_deg, hq_eq⟩ :=
    MvPolynomial.mem_polyRestrictionSubmodule_iff_exists_polynomialsDegLE.mp hP_mem
  refine ⟨q, hq_deg, fun y hy ↦ ?_⟩
  rw [hq_eq ⟨y, hy⟩]
  change |(fC - P) ⟨y, hy⟩| ≤ _
  rw [bestUniformPolyError_eq_bestPolyError S hS_closed hS_bdd n f hf, ← hP_norm]
  exact (fC - P).norm_coe_le_norm ⟨y, hy⟩

/-- Pairwise products of `λ`-orthonormal polynomials of degree at most `n` are `λ`-integrable. -/
theorem integrable_mul_of_orthonormal {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    (j k : Fin ((n + d).choose d)) :
    Integrable (fun z ↦ p j z * p k z) lam := by
  have hsq : ∀ l, Integrable (fun z ↦ p l z * p l z) lam := fun l ↦ by
    by_contra hnot
    have h1 := hortho l l
    rw [integral_undef hnot] at h1
    simp at h1
  have hsum : Integrable (fun z ↦ (1 / 2 : ℝ) * (p j z * p j z + p k z * p k z)) lam :=
    ((hsq j).add (hsq k)).const_mul (1 / 2)
  have hmeas : AEStronglyMeasurable (fun z ↦ p j z * p k z) lam :=
    ((continuous_of_mem_polynomialsDegLE (hp j)).mul
      (continuous_of_mem_polynomialsDegLE (hp k))).measurable.aestronglyMeasurable
  refine hsum.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h2 := two_mul_le_add_sq |p j z| |p k z|
  simp only [sq_abs] at h2
  nlinarith [sq_nonneg (p j z), sq_nonneg (p k z)]

/-- Every polynomial of degree at most `n` has a unique expansion in a `λ`-orthonormal family of
`N = (n + d).choose d` polynomials in `TauCeti.polynomialsDegLE (Fin d) n`. -/
theorem exists_coords_of_orthonormal {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ TauCeti.polynomialsDegLE (Fin d) n) :
    ∃ c : Fin ((n + d).choose d) → ℝ, ∀ z, q z = ∑ j, c j * p j z := by
  let N := (n + d).choose d
  let bvec : Fin N → TauCeti.polynomialsDegLE (Fin d) n := fun j ↦ ⟨p j, hp j⟩
  have hlin : LinearIndependent ℝ bvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hfun : ∀ z, ∑ j, c j * p j z = 0 := fun z ↦ by
      have hz := congrArg (fun f : TauCeti.polynomialsDegLE (Fin d) n ↦
        (f : EuclideanSpace ℝ (Fin d) → ℝ) z) hc
      simpa [bvec, Finset.sum_apply, smul_eq_mul] using hz
    have hzero : ∫ z, (∑ j, c j * p j z) * p k z ∂lam = 0 := by
      simp_rw [hfun, zero_mul, integral_zero]
    have hsum : ∫ z, (∑ j, c j * p j z) * p k z ∂lam = c k := by
      have hterm : ∀ z, (∑ j, c j * p j z) * p k z = ∑ j, c j * (p j z * p k z) := fun z ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hterm]
      rw [integral_finsetSum _
        fun j _ ↦ (integrable_mul_of_orthonormal hp hortho j k).const_mul _]
      simp_rw [integral_const_mul, hortho]
      simp
    linarith
  have hpos : 0 < N := Nat.choose_pos (Nat.le_add_left d n)
  let _ : Nonempty (Fin N) := ⟨⟨0, hpos⟩⟩
  have hcard : Fintype.card (Fin N) =
      Module.finrank ℝ (TauCeti.polynomialsDegLE (Fin d) n) := by
    rw [Fintype.card_fin, finrank_polynomialsDegLE_fin]
  let B := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  refine ⟨fun j ↦ B.repr ⟨q, hq⟩ j, fun z ↦ ?_⟩
  have hrepr := B.sum_repr ⟨q, hq⟩
  have hz := congrArg (fun f : TauCeti.polynomialsDegLE (Fin d) n ↦
    (f : EuclideanSpace ℝ (Fin d) → ℝ) z) hrepr
  have hcoe : ∀ j, ((B j : TauCeti.polynomialsDegLE (Fin d) n) :
      EuclideanSpace ℝ (Fin d) → ℝ) z = p j z := fun j ↦ by
    change ((basisOfLinearIndependentOfCardEqFinrank hlin hcard j :
      TauCeti.polynomialsDegLE (Fin d) n) : EuclideanSpace ℝ (Fin d) → ℝ) z = p j z
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hcoe] at hz
  exact hz.symm

/-- A measure admitting an `N = (n + d).choose d`-element `λ`-orthonormal family in
`TauCeti.polynomialsDegLE (Fin d) n` automatically has a degree-`n` polynomial-determining
support. -/
theorem isPolyDetermining_support_of_orthonormal {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0) :
    IsPolyDetermining d n lam.support := by
  intro q hq hvan z
  obtain ⟨c, hc⟩ := exists_coords_of_orthonormal hp hortho hq
  have hae : ∀ᵐ y ∂lam, q y = 0 := by
    filter_upwards [lam.support_mem_ae] with y hy
    exact hvan y hy
  have hcoeff : ∀ k, c k = 0 := fun k ↦ by
    have h0 : ∫ y, q y * p k y ∂lam = 0 := by
      have hae' : (fun y ↦ q y * p k y) =ᵐ[lam] fun _ ↦ 0 := by
        filter_upwards [hae] with y hy
        rw [hy, zero_mul]
      rw [integral_congr_ae hae', integral_zero]
    have h1 : ∫ y, q y * p k y ∂lam = c k := by
      have hterm : ∀ y, q y * p k y = ∑ j, c j * (p j y * p k y) := fun y ↦ by
        rw [hc y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hterm]
      rw [integral_finsetSum _
        fun j _ ↦ (integrable_mul_of_orthonormal hp hortho j k).const_mul _]
      simp_rw [integral_const_mul, hortho]
      simp
    linarith
  rw [hc z]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [hcoeff k]

/-- Matrix identity `Vᵀ * D(u) * V = 1` from `(2n)`-exact quadrature of `λ`-orthonormal
polynomials. -/
theorem vandermonde_transpose_diagonal_mul {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i)) :
    (vandermondeMatrix p x)ᵀ * Matrix.diagonal u * vandermondeMatrix p x = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vandermondeMatrix_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  have hprod : (fun z ↦ p j z * p k z) ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n) := by
    rw [two_mul]
    exact mul_mem_polynomialsDegLE (hp j) (hp k)
  calc ∑ l, (∑ i, p j (x i) * if i = l then u i else 0) * p k (x l)
      = ∑ l, u l * (p j (x l) * p k (x l)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
    _ = ∫ z, p j z * p k z ∂lam := (hexact2n _ hprod).symm
    _ = if j = k then 1 else 0 := hortho j k

/-- Any `(2n)`-exact quadrature rule for `λ` supporting a `λ`-orthonormal basis of degree-`n`
polynomials has at least `N = (n + d).choose d` nodes. -/
theorem card_nodes_ge_of_ortho {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι] {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i)) :
    (n + d).choose d ≤ Fintype.card ι := by
  classical
  have hmat := vandermonde_transpose_diagonal_mul hp hortho hexact2n
  let V := vandermondeMatrix p x
  let D := Matrix.diagonal u
  let L : (Fin ((n + d).choose d) → ℝ) →ₗ[ℝ] (ι → ℝ) := V.mulVecLin
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 : ((Vᵀ * D * V) *ᵥ c) = c := by rw [hmat, Matrix.one_mulVec]
    have h2 : (Vᵀ * D * V) *ᵥ c = Vᵀ *ᵥ (D *ᵥ (V *ᵥ c)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hc' : V *ᵥ c = 0 := hc
    rw [h2, hc', Matrix.mulVec_zero, Matrix.mulVec_zero] at h1
    exact h1.symm
  simpa using L.finrank_le_finrank_of_injective hinj

/-- Discrete Cauchy-Schwarz `ℓ^1` bound on `cheapWeights u p x m` for any vector `m`. -/
theorem l1Norm_cheapWeights_le {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i)
    (hmat : (vandermondeMatrix p x)ᵀ * Matrix.diagonal u * vandermondeMatrix p x = 1)
    (hsum_u : ∑ i, u i = lam.real lam.support)
    (m : Fin ((n + d).choose d) → ℝ) :
    ∑ i, |cheapWeights u p x m i| ≤
      Real.sqrt (lam.real lam.support) * Real.sqrt (∑ j, m j ^ 2) := by
  let V := vandermondeMatrix p x
  let D := Matrix.diagonal u
  let v : ι → ℝ := V *ᵥ m
  have hw_eq : ∀ i, |cheapWeights u p x m i| = (Real.sqrt (u i) * |v i|) * Real.sqrt (u i) :=
    fun i ↦ by
      rw [cheapWeights_apply, abs_mul, abs_of_nonneg (hu i)]
      have hvm : |∑ j, p j (x i) * m j| = |v i| := by
        simp only [v, V, Matrix.mulVec, dotProduct, vandermondeMatrix_apply]
      rw [hvm]
      calc u i * |v i| = (Real.sqrt (u i) * Real.sqrt (u i)) * |v i| := by
            rw [Real.mul_self_sqrt (hu i)]
        _ = (Real.sqrt (u i) * |v i|) * Real.sqrt (u i) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ Real.sqrt (u i) * |v i|) (fun i ↦ Real.sqrt (u i))
  have hleft : ∑ i, |cheapWeights u p x m i| =
      ∑ i, (Real.sqrt (u i) * |v i|) * Real.sqrt (u i) :=
    Finset.sum_congr rfl fun i _ ↦ hw_eq i
  have hsq1 : ∑ i, (Real.sqrt (u i) * |v i|) ^ 2 = ∑ j, m j ^ 2 := by
    have hterm : ∀ i, (Real.sqrt (u i) * |v i|) ^ 2 = v i * (u i * v i) := fun i ↦ by
      rw [mul_pow, Real.sq_sqrt (hu i), sq_abs]
      ring
    simp_rw [hterm]
    have hdot : (∑ i, v i * (u i * v i)) = v ⬝ᵥ (D *ᵥ v) := by
      simp only [dotProduct, D, Matrix.mulVec_diagonal]
    rw [hdot]
    have hquad : v ⬝ᵥ (D *ᵥ v) = m ⬝ᵥ ((Vᵀ * D * V) *ᵥ m) := by
      calc v ⬝ᵥ (D *ᵥ v)
          = (V *ᵥ m) ⬝ᵥ (D *ᵥ (V *ᵥ m)) := rfl
        _ = (m ᵥ* Vᵀ) ⬝ᵥ (D *ᵥ (V *ᵥ m)) := by rw [← Matrix.vecMul_transpose]
        _ = m ⬝ᵥ (Vᵀ *ᵥ (D *ᵥ (V *ᵥ m))) := (Matrix.dotProduct_mulVec m Vᵀ (D *ᵥ (V *ᵥ m))).symm
        _ = m ⬝ᵥ ((Vᵀ * D * V) *ᵥ m) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hquad, hmat, Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hsq2 : ∑ i, (Real.sqrt (u i)) ^ 2 = lam.real lam.support := by
    calc ∑ i, (Real.sqrt (u i)) ^ 2 = ∑ i, u i :=
          Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hu i)
      _ = lam.real lam.support := hsum_u
  rw [← hleft, hsq1, hsq2] at hcs
  have hlam_nn : 0 ≤ lam.real lam.support := MeasureTheory.measureReal_nonneg
  have hm_nn : 0 ≤ ∑ j, m j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul hlam_nn]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- `ℓ^1` bound on the difference of compression weights
`‖w - wtilde‖₁ ≤ √(λ(B)) ‖m - mtilde‖₂`. -/
theorem l1Norm_cheapWeights_sub_le {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i)
    (hmat : (vandermondeMatrix p x)ᵀ * Matrix.diagonal u * vandermondeMatrix p x = 1)
    (hsum_u : ∑ i, u i = lam.real lam.support)
    (m mtilde : Fin ((n + d).choose d) → ℝ) :
    ∑ i, |cheapWeights u p x m i - cheapWeights u p x mtilde i| ≤
      Real.sqrt (lam.real lam.support) * Real.sqrt (∑ j, (m j - mtilde j) ^ 2) := by
  have hsub : ∀ i, cheapWeights u p x m i - cheapWeights u p x mtilde i =
      cheapWeights u p x (m - mtilde) i := fun i ↦ by
    simpa using congrFun (cheapWeights_sub u p x m mtilde) i
  simp_rw [hsub]
  exact l1Norm_cheapWeights_le hu hmat hsum_u (m - mtilde)

/-- A measure integrating all polynomials of degree at most `n` (in particular, the constant
function `1`) is finite. -/
theorem isFiniteMeasure_of_integrable_polynomialsDegLE {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_int : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n, Integrable q μ) :
    IsFiniteMeasure μ := by
  have h1 := hμ_int (fun _ ↦ 1) (TauCeti.const_mem_polynomialsDegLE (Fin d) n 1)
  rw [integrable_const_iff] at h1
  exact h1.resolve_left one_ne_zero

/-- A measure admitting a `λ`-orthonormal family of `N = (n + d).choose d` polynomials in `ℙ_n`
and a positive `(2n)`-exact quadrature rule `(X, u)` is automatically finite. -/
theorem isFiniteMeasure_of_ortho_exact {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι] {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i)) :
    IsFiniteMeasure lam := by
  have hcard := card_nodes_ge_of_ortho hp hortho hexact2n
  have hN : 0 < (n + d).choose d := Nat.choose_pos (Nat.le_add_left d n)
  have hpos_card : 0 < Fintype.card ι := lt_of_lt_of_le hN hcard
  let _ : Nonempty ι := Fintype.card_pos_iff.mp hpos_card
  have hsum_pos : 0 < ∑ i, u i :=
    Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty
  have h1 := hexact2n (fun _ ↦ 1) (TauCeti.const_mem_polynomialsDegLE (Fin d) (2 * n) 1)
  simp only [mul_one, integral_const, smul_eq_mul] at h1
  have hreal_pos : 0 < lam.real Set.univ := by linarith
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  simp [Measure.real, htop] at hreal_pos

end Helpers

/-! ### 3. Measure Compression Theorem -/

section Theorem21

/-- Total quadrature weight equality `∑ i, u i = λ(B)` for any quadrature exact on
constants. -/
theorem thm2_1_sum_weights {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} [Fintype ι] {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i)) :
    ∑ i, u i = lam.real lam.support := by
  have h1 := hexact2n (fun _ ↦ 1) (TauCeti.const_mem_polynomialsDegLE (Fin d) (2 * n) 1)
  simp only [mul_one, integral_const, smul_eq_mul] at h1
  have h2 : lam.real lam.support = lam.real Set.univ := by
    rw [Measure.real, Measure.real]
    congr 1
    rw [← Set.univ_inter lam.support, ← Measure.restrict_apply MeasurableSet.univ,
      restrict_support_eq_self]
  linarith

/-- Matrix orthogonality `Vᵀ D V = I` and moment system `Vᵀ w = m` for compression weights. -/
theorem thm2_1_moment_system {d n : ℕ}
    {lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (m : Fin ((n + d).choose d) → ℝ) :
    ((vandermondeMatrix p x)ᵀ * Matrix.diagonal u * vandermondeMatrix p x = 1) ∧
      (vandermondeMatrix p x)ᵀ *ᵥ cheapWeights u p x m = m := by
  have hmat := vandermonde_transpose_diagonal_mul hp hortho hexact2n
  refine ⟨hmat, ?_⟩
  rw [cheapWeights_eq_diagonal_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat,
    Matrix.one_mulVec]

/-- **Moment-based discrete signed measure compression**: given a measure `μ` integrating
polynomials up to degree `n`, a measure `λ`, a `λ`-orthonormal polynomial basis `{p_j}` of `ℙ_n`,
and a positive `(2n)`-exact quadrature rule `(X, u)` for `λ`, the discrete signed measure
`(X, w)` with `w = D(u) V m` integrates every polynomial in `ℙ_n` against `μ` exactly and
satisfies `‖w‖₁ ≤ √(λ(B)) ‖m‖₂`. -/
theorem thm2_1 {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (hμ_int : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n, Integrable q μ) :
    (∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n,
      ∫ z in μ.support, q z ∂μ = ∑ i, cheapWeights u p x (momentVec μ p) i * q (x i)) ∧
      ∑ i, |cheapWeights u p x (momentVec μ p) i| ≤
        Real.sqrt (lam.real lam.support) * Real.sqrt (∑ j, momentVec μ p j ^ 2) := by
  classical
  obtain ⟨hmat, hsys⟩ := thm2_1_moment_system hp hortho hexact2n (momentVec μ p)
  have hsum_u := thm2_1_sum_weights hexact2n
  refine ⟨fun q hq ↦ ?_, l1Norm_cheapWeights_le (fun i ↦ (hu i).le) hmat hsum_u _⟩
  obtain ⟨c, hc⟩ := exists_coords_of_orthonormal hp hortho hq
  have hfun : q = fun z ↦ ∑ j, c j * p j z := funext hc
  rw [setIntegral_support_eq_integral, hfun,
    integral_finsetSum _ fun j _ ↦ (hμ_int (p j) (hp j)).const_mul _]
  have hlhs : ∑ j, ∫ z, c j * p j z ∂μ = ∑ j, c j * momentVec μ p j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, momentVec_apply_eq_integral]
  have hrhs : ∑ i, cheapWeights u p x (momentVec μ p) i * (∑ j, c j * p j (x i)) =
      ∑ j, c j * momentVec μ p j := by
    calc ∑ i, cheapWeights u p x (momentVec μ p) i * (∑ j, c j * p j (x i))
        = ∑ i, ∑ j, c j * (p j (x i) * cheapWeights u p x (momentVec μ p) i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j, c j * ∑ i, p j (x i) * cheapWeights u p x (momentVec μ p) i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = ∑ j, c j * ((vandermondeMatrix p x)ᵀ *ᵥ cheapWeights u p x (momentVec μ p)) j := rfl
      _ = ∑ j, c j * momentVec μ p j := by rw [hsys]
  rw [hlhs, hrhs]

end Theorem21

/-! ### 4. Stability Corollaries: Christoffel Bound and Density-Ratio `L^2` Bound -/

section Corollaries

/-- Finite-measure Cauchy-Schwarz inequality `(∫ f ∂μ)^2 ≤ μ(Ω) * ∫ f^2 ∂μ` on `μ.support`. -/
theorem sq_integral_le_measure_mul_integral_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf1 : Integrable f μ)
    (hf2 : Integrable (fun z ↦ f z ^ 2) μ) :
    (∫ z in μ.support, f z ∂μ) ^ 2 ≤
      μ.real μ.support * ∫ z in μ.support, f z ^ 2 ∂μ := by
  simp_rw [setIntegral_support_eq_integral]
  have hmeas_univ : μ.real μ.support = μ.real Set.univ := by
    rw [Measure.real, Measure.real]
    congr 1
    rw [← Set.univ_inter μ.support, ← Measure.restrict_apply MeasurableSet.univ,
      restrict_support_eq_self]
  by_cases hμ0 : μ.real μ.support = 0
  · have hμ_zero : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      rw [hμ0] at hmeas_univ
      have h0 := hmeas_univ.symm
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top μ Set.univ)
    simp [hμ_zero]
  · have hμ_pos : 0 < μ.real μ.support :=
      lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm hμ0)
    let M := μ.real μ.support
    let c := (∫ z, f z ∂μ) / M
    have hnonneg : 0 ≤ ∫ z, (f z - c) ^ 2 ∂μ :=
      integral_nonneg fun z ↦ sq_nonneg _
    have hexpand : ∫ z, (f z - c) ^ 2 ∂μ =
        ∫ z, f z ^ 2 ∂μ - 2 * c * ∫ z, f z ∂μ + c ^ 2 * μ.real Set.univ := by
      have hfun : (fun z ↦ (f z - c) ^ 2) =
          fun z ↦ f z ^ 2 + (-(2 * c * f z) + c ^ 2) := funext fun z ↦ by ring
      have hlin1 : Integrable (fun z ↦ -(2 * c * f z)) μ := (hf1.const_mul (2 * c)).neg
      have hlin2 : Integrable (fun z ↦ -(2 * c * f z) + c ^ 2) μ :=
        hlin1.add (integrable_const (c ^ 2))
      rw [hfun, integral_add hf2 hlin2, integral_add hlin1 (integrable_const (c ^ 2)),
        integral_neg, integral_const_mul, integral_const, smul_eq_mul]
      ring
    rw [← hmeas_univ] at hexpand
    have hstep : 0 ≤ ∫ z, f z ^ 2 ∂μ - (∫ z, f z ∂μ) ^ 2 / M := by
      have hcalc : ∫ z, f z ^ 2 ∂μ - 2 * c * ∫ z, f z ∂μ + c ^ 2 * M =
          ∫ z, f z ^ 2 ∂μ - (∫ z, f z ∂μ) ^ 2 / M := by
        dsimp [c, M]
        field_simp [hμ_pos.ne']
        ring
      linarith
    rw [sub_nonneg, div_le_iff₀ hμ_pos] at hstep
    linarith

/-- **Christoffel bound (attained maximum form)**: when `Ω ⊆ B` and `B` is bounded, there
exists `x₀ ∈ B` maximizing `K_n(x, x) = ∑ j, p_j(x)^2` on `B`, and
`‖w‖₁ ≤ √(λ(B)) μ(Ω) √(K_n(x₀, x₀))`. -/
theorem cor_christoffel_bound_exists_max {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (hsub : μ.support ⊆ lam.support) (hbdd : Bornology.IsBounded lam.support) :
    ∃ x₀ ∈ lam.support, IsMaxOn (christoffelDiag p) lam.support x₀ ∧
      ∑ i, |cheapWeights u p x (momentVec μ p) i| ≤
        Real.sqrt (lam.real lam.support) * μ.real μ.support *
          Real.sqrt (christoffelDiag p x₀) := by
  have hcompB : IsCompact lam.support :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨lam.isClosed_support, hbdd⟩
  have hcontK : Continuous (christoffelDiag p) :=
    continuous_finsetSum _ fun j _ ↦ (continuous_of_mem_polynomialsDegLE (hp j)).pow 2
  have hne : lam.support.Nonempty :=
    (isPolyDetermining_support_of_orthonormal hp hortho).nonempty
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hcompB.exists_isMaxOn hne hcontK.continuousOn
  refine ⟨x₀, hx₀_mem, hx₀_max, ?_⟩
  have hbddΩ : Bornology.IsBounded μ.support := hbdd.subset hsub
  have hcompΩ : IsCompact μ.support :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨μ.isClosed_support, hbddΩ⟩
  have hμ_int : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n, Integrable q μ :=
    fun q hq ↦ integrable_of_isBounded_support hbddΩ hq
  have hthm := (thm2_1 hp hortho hu hexact2n hμ_int).2
  have hsq_int : ∀ j, Integrable (fun z ↦ p j z ^ 2) μ := fun j ↦
    (integrableOn_support_iff μ _).mp
      (((continuous_of_mem_polynomialsDegLE (hp j)).pow 2).continuousOn.integrableOn_compact
        hcompΩ)
  have hm_sq : ∑ j, momentVec μ p j ^ 2 ≤
      μ.real μ.support ^ 2 * christoffelDiag p x₀ := by
    calc ∑ j, momentVec μ p j ^ 2
        ≤ ∑ j, μ.real μ.support * ∫ z in μ.support, p j z ^ 2 ∂μ :=
          Finset.sum_le_sum fun j _ ↦
            sq_integral_le_measure_mul_integral_sq μ (hμ_int (p j) (hp j)) (hsq_int j)
      _ = μ.real μ.support * ∑ j, ∫ z in μ.support, p j z ^ 2 ∂μ := (Finset.mul_sum _ _ _).symm
      _ = μ.real μ.support * ∫ z in μ.support, christoffelDiag p z ∂μ := by
          congr 1
          simp_rw [setIntegral_support_eq_integral, christoffelDiag_def]
          exact (integral_finsetSum _ fun j _ ↦ hsq_int j).symm
      _ ≤ μ.real μ.support * ∫ _ in μ.support, christoffelDiag p x₀ ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
          refine setIntegral_mono_on (integrableOn_support_iff μ _ |>.mpr
              (integrable_finsetSum _ fun j _ ↦ hsq_int j))
            (integrableOn_const (C := christoffelDiag p x₀) (hs := measure_ne_top μ _))
            μ.isClosed_support.measurableSet fun z hz ↦ hx₀_max (hsub hz)
      _ = μ.real μ.support ^ 2 * christoffelDiag p x₀ := by
          rw [setIntegral_const, smul_eq_mul]
          ring
  have hm_sqrt : Real.sqrt (∑ j, momentVec μ p j ^ 2) ≤
      μ.real μ.support * Real.sqrt (christoffelDiag p x₀) := by
    have h1 := Real.sqrt_le_sqrt hm_sq
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq MeasureTheory.measureReal_nonneg] at h1
  calc ∑ i, |cheapWeights u p x (momentVec μ p) i|
      ≤ Real.sqrt (lam.real lam.support) * Real.sqrt (∑ j, momentVec μ p j ^ 2) := hthm
    _ ≤ Real.sqrt (lam.real lam.support) *
          (μ.real μ.support * Real.sqrt (christoffelDiag p x₀)) :=
        mul_le_mul_of_nonneg_left hm_sqrt (Real.sqrt_nonneg _)
    _ = Real.sqrt (lam.real lam.support) * μ.real μ.support *
          Real.sqrt (christoffelDiag p x₀) := by ring

/-- **Christoffel bound (`sSup` form)**: when `Ω ⊆ B` and `B` is bounded,
`‖w‖₁ ≤ √(λ(B)) μ(Ω) √(sup_{x ∈ B} K_n(x, x))`. -/
theorem cor_christoffel_bound {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (hsub : μ.support ⊆ lam.support) (hbdd : Bornology.IsBounded lam.support) :
    ∑ i, |cheapWeights u p x (momentVec μ p) i| ≤
      Real.sqrt (lam.real lam.support) * μ.real μ.support *
        Real.sqrt (sSup (christoffelDiag p '' lam.support)) := by
  obtain ⟨x₀, hx₀_mem, hx₀_max, hbound⟩ :=
    cor_christoffel_bound_exists_max hp hortho hu hexact2n hsub hbdd
  have hcompB : IsCompact lam.support :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨lam.isClosed_support, hbdd⟩
  have hcontK : Continuous (christoffelDiag p) :=
    continuous_finsetSum _ fun j _ ↦ (continuous_of_mem_polynomialsDegLE (hp j)).pow 2
  have hbdd_img : BddAbove (christoffelDiag p '' lam.support) :=
    (hcompB.image hcontK).bddAbove
  have hle_sup : christoffelDiag p x₀ ≤ sSup (christoffelDiag p '' lam.support) :=
    le_csSup hbdd_img ⟨x₀, hx₀_mem, rfl⟩
  have hsup_eq : christoffelDiag p x₀ = sSup (christoffelDiag p '' lam.support) := by
    refine le_antisymm hle_sup (csSup_le ⟨_, ⟨x₀, hx₀_mem, rfl⟩⟩ ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hx₀_max hy
  rwa [← hsup_eq]

/-- **Absolutely continuous `L^2` stability bound**: when `Ω ⊆ B`, `dμ = ω dx`, `dλ = σ dx`
with `ω ∈ L^1(Ω)`, `σ ∈ L^1(B)`, `σ > 0` almost everywhere on `Ω` where `ω ≠ 0`, and
`ω^2 / σ ∈ L^1(Ω)`, the compression weights satisfy
`‖w‖₁ ≤ √(λ(B)) √(∫_Ω ω(x)^2 / σ(x) dx)`. -/
theorem cor_absCont_stability {d n : ℕ}
    {μ lam : Measure (EuclideanSpace ℝ (Fin d))}
    {p : Fin ((n + d).choose d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ∀ j, p j ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hortho : ∀ j k, ∫ z, p j z * p k z ∂lam = if j = k then 1 else 0)
    {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {u : ι → ℝ}
    (hu : ∀ i, 0 < u i)
    (hexact2n : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n),
      ∫ z, q z ∂lam = ∑ i, u i * q (x i))
    (hsub : μ.support ⊆ lam.support)
    {ω σ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hω_nn : ∀ z ∈ μ.support, 0 ≤ ω z) (hσ_nn : ∀ z ∈ lam.support, 0 ≤ σ z)
    (hμ_dens : μ = (volume.restrict μ.support).withDensity fun z ↦ ENNReal.ofReal (ω z))
    (hlam_dens : lam = (volume.restrict lam.support).withDensity fun z ↦ ENNReal.ofReal (σ z))
    (hω_int : IntegrableOn ω μ.support volume) (hσ_int : IntegrableOn σ lam.support volume)
    (h_pos : ∀ᵐ z ∂(volume.restrict μ.support), ω z ≠ 0 → 0 < σ z)
    (h_ratio : IntegrableOn (fun z ↦ ω z ^ 2 / σ z) μ.support volume) :
    ∑ i, |cheapWeights u p x (momentVec μ p) i| ≤
      Real.sqrt (lam.real lam.support) * Real.sqrt (∫ z in μ.support, ω z ^ 2 / σ z) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := μ.support.indicator fun z ↦ ω z / σ z
  have hmeas_Ω : MeasurableSet μ.support := μ.isClosed_support.measurableSet
  have hmeas_B : MeasurableSet lam.support := lam.isClosed_support.measurableSet
  have hω_aem : AEMeasurable (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict μ.support) :=
    hω_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hσ_aem : AEMeasurable (fun z ↦ ENNReal.ofReal (σ z)) (volume.restrict lam.support) :=
    hσ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hω_top : ∀ᵐ z ∂(volume.restrict μ.support), ENNReal.ofReal (ω z) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hσ_top : ∀ᵐ z ∂(volume.restrict lam.support), ENNReal.ofReal (σ z) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hσ_aem_Ω : AEStronglyMeasurable σ (volume.restrict μ.support) :=
    hσ_int.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hres : (volume.restrict lam.support).restrict μ.support = volume.restrict μ.support := by
    rw [Measure.restrict_restrict hmeas_Ω, Set.inter_eq_left.mpr hsub]
  have hg_aem_volB : AEStronglyMeasurable g (volume.restrict lam.support) := by
    rw [aestronglyMeasurable_indicator_iff hmeas_Ω, hres]
    have hinv : AEStronglyMeasurable (fun z ↦ (σ z)⁻¹) (volume.restrict μ.support) :=
      hσ_aem_Ω.aemeasurable.inv.aestronglyMeasurable
    have hmul : AEStronglyMeasurable (fun z ↦ ω z * (σ z)⁻¹) (volume.restrict μ.support) :=
      hω_int.aestronglyMeasurable.mul hinv
    exact hmul.congr (Filter.Eventually.of_forall fun z ↦ (div_eq_mul_inv (ω z) (σ z)).symm)
  have hlam_ac : lam ≪ volume.restrict lam.support := by
    conv_lhs => rw [hlam_dens]
    exact withDensity_absolutelyContinuous (volume.restrict lam.support) _
  have hg_aem : AEStronglyMeasurable g lam := hg_aem_volB.mono_ac hlam_ac
  have h_pos_volB : ∀ᵐ z ∂(volume.restrict lam.support),
      z ∈ μ.support → ω z ≠ 0 → 0 < σ z := by
    rw [← hres] at h_pos
    exact (ae_restrict_iff' hmeas_Ω).mp h_pos
  have hae_sq_eq :
      (fun z ↦ (ENNReal.ofReal (σ z)).toReal • g z ^ 2) =ᵐ[volume.restrict lam.support]
        μ.support.indicator (fun z ↦ ω z ^ 2 / σ z) := by
    filter_upwards [ae_restrict_mem hmeas_B, h_pos_volB] with z hzB hzpos
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hσ_nn z hzB), g]
    by_cases hzΩ : z ∈ μ.support
    · simp only [Set.indicator_of_mem hzΩ]
      by_cases hω0 : ω z = 0
      · simp [hω0]
      · have hσ0 : σ z ≠ 0 := (hzpos hzΩ hω0).ne'
        field_simp [hσ0]
    · simp [hzΩ]
  have hint_ratio_volB :
      Integrable (μ.support.indicator fun z ↦ ω z ^ 2 / σ z) (volume.restrict lam.support) := by
    rw [integrable_indicator_iff hmeas_Ω, IntegrableOn, hres]
    exact h_ratio
  have hint_gsq_lam : Integrable (fun z ↦ g z ^ 2) lam := by
    rw [hlam_dens, integrable_withDensity_iff_integrable_smul₀' hσ_aem hσ_top]
    exact hint_ratio_volB.congr hae_sq_eq.symm
  have hg_memLp : MemLp g 2 lam := (memLp_two_iff_integrable_sq hg_aem).2 hint_gsq_lam
  have h_g_norm_sq : ∫ z, g z ^ 2 ∂lam = ∫ z in μ.support, ω z ^ 2 / σ z := by
    rw [hlam_dens, integral_withDensity_eq_integral_toReal_smul₀ hσ_aem hσ_top,
      integral_congr_ae hae_sq_eq, integral_indicator hmeas_Ω, hres]
  have hp_memLp : ∀ j, MemLp (p j) 2 lam := fun j ↦ by
    have hcont : AEStronglyMeasurable (p j) lam :=
      (continuous_of_mem_polynomialsDegLE (hp j)).measurable.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hcont]
    simpa [sq] using integrable_mul_of_orthonormal hp hortho j j
  have hp_g_int : ∀ j, Integrable (fun z ↦ p j z * g z) lam := fun j ↦
    (hp_memLp j).integrable_mul hg_memLp
  have hae_mul_eq : ∀ j,
      (fun z ↦ (ENNReal.ofReal (σ z)).toReal • (p j z * g z)) =ᵐ[volume.restrict lam.support]
        μ.support.indicator (fun z ↦ p j z * ω z) := fun j ↦ by
    filter_upwards [ae_restrict_mem hmeas_B, h_pos_volB] with z hzB hzpos
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hσ_nn z hzB), g]
    by_cases hzΩ : z ∈ μ.support
    · simp only [Set.indicator_of_mem hzΩ]
      by_cases hω0 : ω z = 0
      · simp [hω0]
      · have hσ0 : σ z ≠ 0 := (hzpos hzΩ hω0).ne'
        field_simp [hσ0]
    · simp [hzΩ]
  have hp_μ_int : ∀ j, Integrable (p j) μ := fun j ↦ by
    have h1 := hp_g_int j
    rw [hlam_dens, integrable_withDensity_iff_integrable_smul₀' hσ_aem hσ_top] at h1
    have h2 : Integrable (μ.support.indicator fun z ↦ p j z * ω z)
        (volume.restrict lam.support) := h1.congr (hae_mul_eq j)
    rw [integrable_indicator_iff hmeas_Ω, IntegrableOn, hres] at h2
    rw [hμ_dens, integrable_withDensity_iff_integrable_smul₀' hω_aem hω_top]
    refine h2.congr ?_
    filter_upwards [ae_restrict_mem hmeas_Ω] with z hzΩ
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hω_nn z hzΩ)]
    ring
  have hμ_int : ∀ q ∈ TauCeti.polynomialsDegLE (Fin d) n, Integrable q μ := fun q hq ↦ by
    obtain ⟨c, hc⟩ := exists_coords_of_orthonormal hp hortho hq
    have hfun : q = fun z ↦ ∑ j, c j * p j z := funext hc
    rw [hfun]
    exact integrable_finsetSum _ fun j _ ↦ (hp_μ_int j).const_mul _
  have hm_eq_inner : ∀ j, momentVec μ p j = ∫ z, p j z * g z ∂lam := fun j ↦ by
    rw [momentVec_apply_eq_integral, hμ_dens,
      integral_withDensity_eq_integral_toReal_smul₀ hω_aem hω_top, hlam_dens,
      integral_withDensity_eq_integral_toReal_smul₀ hσ_aem hσ_top, integral_congr_ae (hae_mul_eq j),
      integral_indicator hmeas_Ω, hres]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hmeas_Ω] with z hzΩ
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hω_nn z hzΩ)]
    ring
  let v : Fin ((n + d).choose d) → Lp ℝ 2 lam := fun j ↦ (hp_memLp j).toLp (p j)
  let G : Lp ℝ 2 lam := hg_memLp.toLp g
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [MeasureTheory.L2.inner_def]
    have hae_inner : (fun z ↦ inner ℝ ((v j) z) ((v k) z)) =ᵐ[lam]
        fun z ↦ p j z * p k z := by
      filter_upwards [(hp_memLp j).coeFn_toLp, (hp_memLp k).coeFn_toLp] with z hzj hzk
      rw [hzj, hzk, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      ring
    rw [integral_congr_ae hae_inner, hortho j k]
  have hinner_G : ∀ j, inner ℝ (v j) G = momentVec μ p j := fun j ↦ by
    rw [hm_eq_inner j, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hp_memLp j).coeFn_toLp, hg_memLp.coeFn_toLp] with z hzj hzG
    rw [hzj, hzG, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  have hG_norm : ‖G‖ ^ 2 = ∫ z in μ.support, ω z ^ 2 / σ z := by
    rw [← h_g_norm_sq, ← real_inner_self_eq_norm_sq G, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_memLp.coeFn_toLp] with z hzG
    rw [hzG, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  have hbessel : ∑ j, momentVec μ p j ^ 2 ≤ ∫ z in μ.support, ω z ^ 2 / σ z := by
    have hle := hv_ortho.sum_inner_products_le (s := Finset.univ) G
    simp_rw [hinner_G, Real.norm_eq_abs, sq_abs] at hle
    exact hle.trans_eq hG_norm
  have hthm := (thm2_1 hp hortho hu hexact2n hμ_int).2
  calc ∑ i, |cheapWeights u p x (momentVec μ p) i|
      ≤ Real.sqrt (lam.real lam.support) * Real.sqrt (∑ j, momentVec μ p j ^ 2) := hthm
    _ ≤ Real.sqrt (lam.real lam.support) * Real.sqrt (∫ z in μ.support, ω z ^ 2 / σ z) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbessel) (Real.sqrt_nonneg _)

end Corollaries

end Papers.arxiv_2510_23069

end
