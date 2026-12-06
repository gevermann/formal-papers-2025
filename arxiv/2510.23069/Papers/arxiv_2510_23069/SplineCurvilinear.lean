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

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.Order.Interval.Subdivision
public import Papers.arxiv_2510_23069.ChebyshevGreen
public import Papers.arxiv_2510_23069.ChebyshevProduct
public import Papers.arxiv_2510_23069.Compression
public import Papers.arxiv_2510_23069.CompressionError
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
public import TauCeti.Analysis.Green.Jordan
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.JordanCurve.Interval

/-!
# Planar Spline Curvilinear Elements and Bivariate Box Christoffel Bounds

Formalization of the bivariate product-Chebyshev Christoffel weight bound and the planar spline
curvilinear quadrature method (Section 3.1) of *Effective numerical integration on complex shaped
elements by discrete signed measures* (arXiv:2510.23069) under standard Lean axioms.

## Main declarations

* `remark1_chebyshev_christoffel_bound`, `remark1_unitSquare_christoffel_bound`: `O(n)`
  Christoffel weight bound on arbitrary 2D boxes and the reference square `[-1, 1]^2`.
* `IsSplineBoundaryCurve`, `SplineBoundaryCurve`: parametric planar Jordan boundary curves built
  from finitely many arcs subdivided into polynomial spline panels.
* `SplineBoundaryCurve.isPiecewiseC1On`, `SplineBoundaryCurve.absolutelyContinuousOnInterval`,
  `SplineBoundaryCurve.isOpen_domain`, `SplineBoundaryCurve.nonempty_domain`,
  `SplineBoundaryCurve.isBounded_domain`, `SplineBoundaryCurve.volume_real_domain_pos`: automatic
  piecewise-`C¹` and absolute-continuity regularity and domain geometry from the spline structure.
* `SplineBoundaryCurve.boxMin`, `SplineBoundaryCurve.boxMax`,
  `SplineBoundaryCurve.domain_subset_minBox`, `SplineBoundaryCurve.minBox_strict_lt`,
  `SplineBoundaryCurve.minBox_minimal_of_domain_subset`: minimal Cartesian bounding rectangle.
* `splineGreenMoment`, `splineGreenMoment_eq_momentVec`: Green–Gauss–Legendre–Chebyshev boundary
  moment formula and proof of exactness against area Chebyshev moments.
* `splineCheapWeights`, `splineCheap_exact`, `splineCheap_christoffel_bound`,
  `splineCheap_absCont_stability`, `splineCheap_errest_repaired`: exact degree-`n` quadrature,
  `O(n)` Christoffel bound, `n`-independent `L^2` stability bound, and cumulative error estimate.
  (Concrete nonconvex and convex element witnesses `omega1Witness`, `omega2Witness` are in
  `Papers.arxiv_2510_23069.SplineWitnesses`.)

## Source correspondence

* `main_arxiv.tex` (arXiv:2510.23069v1):
  - Section 2, Remark 2.1 (L196–199): `remark1_chebyshev_christoffel_bound`,
    `remark1_unitSquare_christoffel_bound`.
  - Section 3.1, Eq. (9) (L279–302, L295): `IsSplineBoundaryCurve`, `SplineBoundaryCurve`,
    `SplineBoundaryCurve.boxMin`, `SplineBoundaryCurve.boxMax`, `splineGreenMoment`,
    `splineGreenMoment_eq_momentVec`, `splineCheapWeights`, `splineCheap_exact`,
    `splineCheap_christoffel_bound`, `splineCheap_absCont_stability`,
    `splineCheap_errest_repaired`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Finset Polynomial Real

namespace Papers.arxiv_2510_23069

/-! ### Section 1: Bivariate Product-Chebyshev Christoffel Bounds -/

section RemarkOne

private lemma boxChebyshevMeasure_real_support {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    (boxChebyshevMeasure a b).real (boxChebyshevMeasure a b).support = Real.pi ^ d := by
  rw [support_boxChebyshevMeasure hab, Measure.real]
  have hres : (boxChebyshevMeasure a b).restrict (boxSet a b) = boxChebyshevMeasure a b :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_mem_boxSet_boxChebyshevMeasure (fun k ↦ (hab k).le))
  have heq : boxChebyshevMeasure a b (boxSet a b) = boxChebyshevMeasure a b Set.univ := by
    rw [← Measure.restrict_apply_univ, hres]
  rw [heq, boxChebyshevMeasure_univ, ENNReal.toReal_ofReal (by positivity)]

/-- For any non-degenerate 2D box `boxSet a b` (`a k < b k`) and any finite measure `μ` supported
inside `boxSet a b`, the `(n + 1)^2`-node product-Chebyshev compression weights satisfy
`∑ i, |w i| ≤ μ(supp μ) * √(2 n^2 + 2 n + 1)`. -/
theorem remark1_chebyshev_christoffel_bound {n : ℕ} {a b : Fin 2 → ℝ} (hab : ∀ k, a k < b k)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    (hsub : μ.support ⊆ boxSet a b) :
    ∑ i : Fin 2 → Fin (n + 1),
        |cheapWeights (gaussChebBoxWeight 2 n) (boxChebBasisFun 2 n a b)
          (gaussChebBoxNode a b n) (momentVec μ (boxChebBasisFun 2 n a b)) i| ≤
      μ.real μ.support * Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) := by
  let lam := boxChebyshevMeasure a b
  have hsupp : lam.support = boxSet a b := support_boxChebyshevMeasure hab
  have hbdd : Bornology.IsBounded lam.support := hsupp ▸ isBounded_boxSet a b
  obtain ⟨x₀, hx₀_mem, _, hbound⟩ := cor_christoffel_bound_exists_max
    (d := 2) (n := n) (μ := μ) (lam := lam)
    (boxChebBasisFun_mem_polynomialsDegLE 2 n a b)
    (integral_boxChebBasisFun_mul hab)
    (gaussChebBoxWeight_pos 2 n)
    (fun q hq ↦ integral_poly_eq_sum_gaussChebBox a b hq)
    (hsupp ▸ hsub) hbdd
  have hx₀_box : x₀ ∈ boxSet a b := hsupp ▸ hx₀_mem
  have hlam_real : lam.real lam.support = Real.pi ^ 2 := boxChebyshevMeasure_real_support hab
  have hsqrt_lam : Real.sqrt (lam.real lam.support) = Real.pi := by
    rw [hlam_real, Real.sqrt_sq Real.pi_pos.le]
  have hK_le : Real.sqrt (christoffelDiag (boxChebBasisFun 2 n a b) x₀) ≤
      Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi := by
    rw [christoffelDiag_def, ← boxChristoffelDiag_eq_sum_fin]
    exact sqrt_boxChristoffelDiag_le hab n hx₀_box
  calc ∑ i : Fin 2 → Fin (n + 1),
        |cheapWeights (gaussChebBoxWeight 2 n) (boxChebBasisFun 2 n a b)
          (gaussChebBoxNode a b n) (momentVec μ (boxChebBasisFun 2 n a b)) i|
      ≤ Real.sqrt (lam.real lam.support) * μ.real μ.support *
          Real.sqrt (christoffelDiag (boxChebBasisFun 2 n a b) x₀) := hbound
    _ ≤ Real.pi * μ.real μ.support *
          (Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi) := by
        rw [hsqrt_lam]
        exact mul_le_mul_of_nonneg_left hK_le (mul_nonneg Real.pi_pos.le measureReal_nonneg)
    _ = μ.real μ.support * Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) := by
        field_simp [Real.pi_pos.ne']

/-- Specialization of `remark1_chebyshev_christoffel_bound` to the unit square `[-1, 1]^2`. -/
theorem remark1_unitSquare_christoffel_bound {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    (hsub : μ.support ⊆ boxSet (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))) :
    ∑ i : Fin 2 → Fin (n + 1),
        |cheapWeights (gaussChebBoxWeight 2 n)
          (boxChebBasisFun 2 n (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))
          (gaussChebBoxNode (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) n)
          (momentVec μ (boxChebBasisFun 2 n
            (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))) i| ≤
      μ.real μ.support * Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) :=
  remark1_chebyshev_christoffel_bound (fun _ ↦ by norm_num) hsub

end RemarkOne

/-! ### Section 2: Planar Spline Curvilinear Elements and Minimal Bounding Box -/

section SplineElements

/-- Predicate characterizing a simple closed planar spline boundary curve on `[a, b]`: `γ` is
continuous on `[a, b]` (`a < b`), closed (`γ a = γ b`), injective on `[a, b)`, and along a
strict outer partition `t` (`0 < M`) each arc `k` has a strict subpartition `s k` (`0 < m k`)
on whose closed panels `[s k j.castSucc, s k j.succ]` the curve equals real polynomial pairs
`(φ k j, ψ k j)` of degree at most `δ k`. -/
@[expose] def IsSplineBoundaryCurve (a b : ℝ) (γ : ℝ → ℂ) (M : ℕ) (t : Fin (M + 1) → ℝ)
    (δ m : Fin M → ℕ) (s : ∀ k, Fin (m k + 1) → ℝ)
    (φ ψ : ∀ k, Fin (m k) → ℝ[X]) : Prop :=
  a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ γ a = γ b ∧ Set.InjOn γ (Set.Ico a b) ∧
    0 < M ∧ Order.IsStrictIntervalSubdivision t a b ∧
    (∀ k, 0 < m k) ∧
    (∀ k, Order.IsStrictIntervalSubdivision (s k) (t k.castSucc) (t k.succ)) ∧
    (∀ k j, (φ k j).natDegree ≤ δ k) ∧ (∀ k j, (ψ k j).natDegree ≤ δ k) ∧
    (∀ k j, ∀ u ∈ Set.Icc (s k j.castSucc) (s k j.succ),
      γ u = ⟨(φ k j).eval u, (ψ k j).eval u⟩)

theorem isSplineBoundaryCurve_def (a b : ℝ) (γ : ℝ → ℂ) (M : ℕ) (t : Fin (M + 1) → ℝ)
    (δ m : Fin M → ℕ) (s : ∀ k, Fin (m k + 1) → ℝ)
    (φ ψ : ∀ k, Fin (m k) → ℝ[X]) :
    IsSplineBoundaryCurve a b γ M t δ m s φ ψ =
      (a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ γ a = γ b ∧ Set.InjOn γ (Set.Ico a b) ∧
        0 < M ∧ Order.IsStrictIntervalSubdivision t a b ∧
        (∀ k, 0 < m k) ∧
        (∀ k, Order.IsStrictIntervalSubdivision (s k) (t k.castSucc) (t k.succ)) ∧
        (∀ k j, (φ k j).natDegree ≤ δ k) ∧ (∀ k j, (ψ k j).natDegree ≤ δ k) ∧
        (∀ k j, ∀ u ∈ Set.Icc (s k j.castSucc) (s k j.succ),
          γ u = ⟨(φ k j).eval u, (ψ k j).eval u⟩)) :=
  rfl

theorem isSplineBoundaryCurve_iff {a b : ℝ} {γ : ℝ → ℂ} {M : ℕ} {t : Fin (M + 1) → ℝ}
    {δ m : Fin M → ℕ} {s : ∀ k, Fin (m k + 1) → ℝ}
    {φ ψ : ∀ k, Fin (m k) → ℝ[X]} :
    IsSplineBoundaryCurve a b γ M t δ m s φ ψ ↔
      a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ γ a = γ b ∧ Set.InjOn γ (Set.Ico a b) ∧
        0 < M ∧ Order.IsStrictIntervalSubdivision t a b ∧
        (∀ k, 0 < m k) ∧
        (∀ k, Order.IsStrictIntervalSubdivision (s k) (t k.castSucc) (t k.succ)) ∧
        (∀ k j, (φ k j).natDegree ≤ δ k) ∧ (∀ k j, (ψ k j).natDegree ≤ δ k) ∧
        (∀ k j, ∀ u ∈ Set.Icc (s k j.castSucc) (s k j.succ),
          γ u = ⟨(φ k j).eval u, (ψ k j).eval u⟩) :=
  Iff.rfl

/-- A planar curvilinear element boundary parametrized by a simple closed spline curve. -/
structure SplineBoundaryCurve where
  /-- Left parameter endpoint. -/
  a : ℝ
  /-- Right parameter endpoint. -/
  b : ℝ
  /-- Planar parametrization in `ℂ`. -/
  γ : ℝ → ℂ
  /-- Number of boundary arcs (`0 < M`). -/
  M : ℕ
  /-- Strict partition of `[a, b]` into `M` arcs. -/
  t : Fin (M + 1) → ℝ
  /-- Polynomial degree bound on each arc. -/
  δ : Fin M → ℕ
  /-- Number of spline subintervals on each arc (`0 < m k`). -/
  m : Fin M → ℕ
  /-- Strict subpartition of `[t k.castSucc, t k.succ]` into `m k` panels. -/
  s : ∀ k, Fin (m k + 1) → ℝ
  /-- Univariate `x`-polynomial piece on each panel. -/
  φ : ∀ k, Fin (m k) → ℝ[X]
  /-- Univariate `y`-polynomial piece on each panel. -/
  ψ : ∀ k, Fin (m k) → ℝ[X]
  /-- Spline boundary curve specification. -/
  spec : IsSplineBoundaryCurve a b γ M t δ m s φ ψ

namespace SplineBoundaryCurve

theorem hab (S : SplineBoundaryCurve) : S.a < S.b := S.spec.1
theorem continuousOn_γ (S : SplineBoundaryCurve) : ContinuousOn S.γ (Set.Icc S.a S.b) :=
  S.spec.2.1
theorem closed (S : SplineBoundaryCurve) : S.γ S.a = S.γ S.b := S.spec.2.2.1
theorem injOn_Ico (S : SplineBoundaryCurve) : Set.InjOn S.γ (Set.Ico S.a S.b) := S.spec.2.2.2.1
theorem hM (S : SplineBoundaryCurve) : 0 < S.M := S.spec.2.2.2.2.1
theorem ht (S : SplineBoundaryCurve) : Order.IsStrictIntervalSubdivision S.t S.a S.b :=
  S.spec.2.2.2.2.2.1
theorem hm (S : SplineBoundaryCurve) (k : Fin S.M) : 0 < S.m k := S.spec.2.2.2.2.2.2.1 k
theorem hs (S : SplineBoundaryCurve) (k : Fin S.M) :
    Order.IsStrictIntervalSubdivision (S.s k) (S.t k.castSucc) (S.t k.succ) :=
  S.spec.2.2.2.2.2.2.2.1 k
theorem hφ_deg (S : SplineBoundaryCurve) (k : Fin S.M) (j : Fin (S.m k)) :
    (S.φ k j).natDegree ≤ S.δ k := S.spec.2.2.2.2.2.2.2.2.1 k j
theorem hψ_deg (S : SplineBoundaryCurve) (k : Fin S.M) (j : Fin (S.m k)) :
    (S.ψ k j).natDegree ≤ S.δ k := S.spec.2.2.2.2.2.2.2.2.2.1 k j
theorem hpanel (S : SplineBoundaryCurve) (k : Fin S.M) (j : Fin (S.m k))
    {u : ℝ} (hu : u ∈ Set.Icc (S.s k j.castSucc) (S.s k j.succ)) :
    S.γ u = ⟨(S.φ k j).eval u, (S.ψ k j).eval u⟩ :=
  S.spec.2.2.2.2.2.2.2.2.2.2 k j u hu

/-- Trace `γ '' [[a, b]]` of the spline boundary curve in `ℂ`. -/
@[expose] def trace (S : SplineBoundaryCurve) : Set ℂ := S.γ '' Set.uIcc S.a S.b

theorem trace_def (S : SplineBoundaryCurve) : S.trace = S.γ '' Set.uIcc S.a S.b := rfl

theorem trace_eq_image_Icc (S : SplineBoundaryCurve) : S.trace = S.γ '' Set.Icc S.a S.b := by
  rw [trace_def, Set.uIcc_of_le S.hab.le]

/-- Bounded Jordan interior `filledHull C \ C` in `ℂ`. -/
@[expose] def interiorℂ (S : SplineBoundaryCurve) : Set ℂ := TauCeti.filledHull S.trace \ S.trace

theorem interiorℂ_def (S : SplineBoundaryCurve) :
    S.interiorℂ = TauCeti.filledHull S.trace \ S.trace := rfl

/-- Open planar curvilinear domain `Ω ⊂ EuclideanSpace ℝ (Fin 2)` enclosed by `S`. -/
@[expose] def domain (S : SplineBoundaryCurve) : Set (EuclideanSpace ℝ (Fin 2)) :=
  complexToEuclidean2 '' S.interiorℂ

theorem domain_def (S : SplineBoundaryCurve) :
    S.domain = complexToEuclidean2 '' S.interiorℂ := rfl

private lemma contDiff_polyPair (p q : ℝ[X]) :
    ContDiff ℝ 1 (fun u : ℝ ↦ (⟨p.eval u, q.eval u⟩ : ℂ)) := by
  have heq : (fun u : ℝ ↦ (⟨p.eval u, q.eval u⟩ : ℂ)) =
      fun u : ℝ ↦ Complex.ofRealCLM (p.aeval u) + Complex.I * Complex.ofRealCLM (q.aeval u) := by
    ext u
    apply Complex.ext <;> simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp (p.contDiff_aeval 1)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (q.contDiff_aeval 1)))

private lemma isPiecewiseC1On_panel (S : SplineBoundaryCurve) (k : Fin S.M) (j : Fin (S.m k)) :
    TauCeti.IsPiecewiseC1On S.γ (S.s k j.castSucc) (S.s k j.succ) := by
  have hlt : S.s k j.castSucc < S.s k j.succ := (S.hs k).apply_castSucc_lt_succ j
  let piece : ℝ → ℂ := fun u ↦ ⟨(S.φ k j).eval u, (S.ψ k j).eval u⟩
  have hpc : TauCeti.IsPiecewiseC1On piece (S.s k j.castSucc) (S.s k j.succ) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_polyPair (S.φ k j) (S.ψ k j)).contDiffOn
  refine hpc.congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hlt.le] at hu
  exact S.hpanel k j hu

private def seqExtend {N : ℕ} (f : Fin (N + 1) → ℝ) : ℕ → ℝ :=
  fun i ↦ if h : i < N + 1 then f ⟨i, h⟩ else 0

private lemma seqExtend_zero {N : ℕ} (f : Fin (N + 1) → ℝ) : seqExtend f 0 = f 0 := by
  simp [seqExtend]

private lemma seqExtend_last {N : ℕ} (f : Fin (N + 1) → ℝ) :
    seqExtend f N = f (Fin.last N) := by
  simp [seqExtend, Fin.last]

private lemma seqExtend_castSucc {N : ℕ} (f : Fin (N + 1) → ℝ) {i : ℕ} (hi : i < N) :
    seqExtend f i = f (Fin.castSucc ⟨i, hi⟩) := by
  simp [seqExtend, show i < N + 1 by omega]

private lemma seqExtend_succ {N : ℕ} (f : Fin (N + 1) → ℝ) {i : ℕ} (hi : i < N) :
    seqExtend f (i + 1) = f (Fin.succ ⟨i, hi⟩) := by
  simp [seqExtend, show i + 1 < N + 1 by omega]

private lemma isPiecewiseC1On_arc (S : SplineBoundaryCurve) (k : Fin S.M) :
    TauCeti.IsPiecewiseC1On S.γ (S.t k.castSucc) (S.t k.succ) := by
  have hsub := (S.hs k).isIntervalSubdivision
  have htr : TauCeti.IsPiecewiseC1On S.γ (seqExtend (S.s k) 0) (seqExtend (S.s k) (S.m k)) :=
    TauCeti.IsPiecewiseC1On.trans_iterate fun i hi ↦ by
      rw [seqExtend_castSucc _ hi, seqExtend_succ _ hi]
      exact S.isPiecewiseC1On_panel k ⟨i, hi⟩
  rwa [seqExtend_zero, seqExtend_last, hsub.apply_zero, hsub.apply_last] at htr

/-- Every spline boundary curve is automatically piecewise `C¹` on `[a, b]`. -/
theorem isPiecewiseC1On (S : SplineBoundaryCurve) :
    TauCeti.IsPiecewiseC1On S.γ S.a S.b := by
  have hsub := S.ht.isIntervalSubdivision
  have htr : TauCeti.IsPiecewiseC1On S.γ (seqExtend S.t 0) (seqExtend S.t S.M) :=
    TauCeti.IsPiecewiseC1On.trans_iterate fun i hi ↦ by
      rw [seqExtend_castSucc _ hi, seqExtend_succ _ hi]
      exact S.isPiecewiseC1On_arc ⟨i, hi⟩
  rwa [seqExtend_zero, seqExtend_last, hsub.apply_zero, hsub.apply_last] at htr

/-- Every spline boundary curve is automatically absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval (S : SplineBoundaryCurve) :
    AbsolutelyContinuousOnInterval S.γ S.a S.b :=
  S.isPiecewiseC1On.absolutelyContinuousOnInterval

theorem isCompact_trace (S : SplineBoundaryCurve) : IsCompact S.trace := by
  rw [S.trace_eq_image_Icc]
  exact isCompact_Icc.image_of_continuousOn S.continuousOn_γ

theorem isClosed_trace (S : SplineBoundaryCurve) : IsClosed S.trace :=
  S.isCompact_trace.isClosed

theorem nonempty_trace (S : SplineBoundaryCurve) : S.trace.Nonempty :=
  ⟨S.γ S.a, S.a, Set.left_mem_uIcc, rfl⟩

theorem isJordanCurve_trace (S : SplineBoundaryCurve) : TauCeti.IsJordanCurve S.trace := by
  rw [S.trace_eq_image_Icc]
  exact TauCeti.isJordanCurve_image_Icc S.hab S.continuousOn_γ S.closed S.injOn_Ico

theorem isOpen_interiorℂ (S : SplineBoundaryCurve) : IsOpen S.interiorℂ :=
  S.isClosed_trace.isOpen_filledHull_sdiff

theorem nonempty_interiorℂ (S : SplineBoundaryCurve) : S.interiorℂ.Nonempty := by
  rcases S.absolutelyContinuousOnInterval.jordanSign_eq_one_or_neg_one S.hab S.closed S.injOn_Ico
    with h1 | hn1
  · exact (TauCeti.Contour.jordanSign_eq_one_iff.mp h1).1
  · exact (TauCeti.Contour.jordanSign_eq_neg_one_iff.mp hn1).1

theorem isBounded_filledHull (S : SplineBoundaryCurve) :
    Bornology.IsBounded (TauCeti.filledHull S.trace) :=
  TauCeti.isBounded_filledHull.mpr S.isCompact_trace.isBounded

theorem isCompact_filledHull (S : SplineBoundaryCurve) :
    IsCompact (TauCeti.filledHull S.trace) :=
  Metric.isCompact_of_isClosed_isBounded S.isClosed_trace.isClosed_filledHull S.isBounded_filledHull

theorem isOpen_domain (S : SplineBoundaryCurve) : IsOpen S.domain := by
  have heq : S.domain = complexToEuclidean2.symm ⁻¹' S.interiorℂ := by
    ext x
    simp only [domain_def, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa using hz,
      fun hx ↦ ⟨complexToEuclidean2.symm x, hx, complexToEuclidean2.apply_symm_apply x⟩⟩
  rw [heq]
  exact S.isOpen_interiorℂ.preimage continuous_complexToEuclidean2_symm

theorem nonempty_domain (S : SplineBoundaryCurve) : S.domain.Nonempty :=
  S.nonempty_interiorℂ.image _

theorem isBounded_domain (S : SplineBoundaryCurve) : Bornology.IsBounded S.domain := by
  have hcomp : IsCompact (complexToEuclidean2 '' TauCeti.filledHull S.trace) :=
    S.isCompact_filledHull.image continuous_complexToEuclidean2
  exact hcomp.isBounded.subset (Set.image_mono Set.sdiff_subset)

theorem closure_domain_subset (S : SplineBoundaryCurve) :
    closure S.domain ⊆ complexToEuclidean2 '' TauCeti.filledHull S.trace := by
  have hcomp : IsCompact (complexToEuclidean2 '' TauCeti.filledHull S.trace) :=
    S.isCompact_filledHull.image continuous_complexToEuclidean2
  exact closure_minimal (Set.image_mono Set.sdiff_subset) hcomp.isClosed

theorem closure_domain_eq (S : SplineBoundaryCurve) :
    closure S.domain = complexToEuclidean2 '' TauCeti.filledHull S.trace := by
  let h : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := complexToEuclidean2.toEquiv
      continuous_toFun := continuous_complexToEuclidean2
      continuous_invFun := continuous_complexToEuclidean2_symm }
  have he : (complexToEuclidean2 : ℂ → EuclideanSpace ℝ (Fin 2)) = h := rfl
  rw [domain_def, he, ← h.image_closure]
  exact congrArg (h '' ·) S.isJordanCurve_trace.closure_filledHull_sdiff

theorem volume_real_domain_pos (S : SplineBoundaryCurve) : 0 < volume.real S.domain := by
  have hpos : 0 < volume S.domain := S.isOpen_domain.measure_pos volume S.nonempty_domain
  have htop : volume S.domain < ⊤ := S.isBounded_domain.measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' htop.ne

instance isFiniteMeasure_volume_restrict_domain (S : SplineBoundaryCurve) :
    IsFiniteMeasure (volume.restrict S.domain) where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply_univ]
    exact S.isBounded_domain.measure_lt_top

/-- Lower-left corner `(x_min, y_min)` of the minimal Cartesian bounding box of `S`. -/
@[expose] def boxMin (S : SplineBoundaryCurve) : Fin 2 → ℝ :=
  ![sInf (Complex.re '' S.trace), sInf (Complex.im '' S.trace)]

/-- Upper-right corner `(x_max, y_max)` of the minimal Cartesian bounding box of `S`. -/
@[expose] def boxMax (S : SplineBoundaryCurve) : Fin 2 → ℝ :=
  ![sSup (Complex.re '' S.trace), sSup (Complex.im '' S.trace)]

theorem boxMin_def (S : SplineBoundaryCurve) :
    S.boxMin = ![sInf (Complex.re '' S.trace), sInf (Complex.im '' S.trace)] := rfl

theorem boxMax_def (S : SplineBoundaryCurve) :
    S.boxMax = ![sSup (Complex.re '' S.trace), sSup (Complex.im '' S.trace)] := rfl

@[simp, grind =]
theorem boxMin_zero (S : SplineBoundaryCurve) :
    S.boxMin 0 = sInf (Complex.re '' S.trace) := rfl

@[simp, grind =]
theorem boxMin_one (S : SplineBoundaryCurve) :
    S.boxMin 1 = sInf (Complex.im '' S.trace) := rfl

@[simp, grind =]
theorem boxMax_zero (S : SplineBoundaryCurve) :
    S.boxMax 0 = sSup (Complex.re '' S.trace) := rfl

@[simp, grind =]
theorem boxMax_one (S : SplineBoundaryCurve) :
    S.boxMax 1 = sSup (Complex.im '' S.trace) := rfl

private lemma trace_subset_minBox_complex (S : SplineBoundaryCurve) :
    S.trace ⊆ { z : ℂ | z.re ∈ Set.Icc (S.boxMin 0) (S.boxMax 0) ∧
      z.im ∈ Set.Icc (S.boxMin 1) (S.boxMax 1) } := by
  have hre_bddB : BddBelow (Complex.re '' S.trace) :=
    (S.isCompact_trace.image Complex.continuous_re).bddBelow
  have hre_bddA : BddAbove (Complex.re '' S.trace) :=
    (S.isCompact_trace.image Complex.continuous_re).bddAbove
  have him_bddB : BddBelow (Complex.im '' S.trace) :=
    (S.isCompact_trace.image Complex.continuous_im).bddBelow
  have him_bddA : BddAbove (Complex.im '' S.trace) :=
    (S.isCompact_trace.image Complex.continuous_im).bddAbove
  intro z hz
  exact ⟨⟨csInf_le hre_bddB ⟨z, hz, rfl⟩, le_csSup hre_bddA ⟨z, hz, rfl⟩⟩,
    ⟨csInf_le him_bddB ⟨z, hz, rfl⟩, le_csSup him_bddA ⟨z, hz, rfl⟩⟩⟩

theorem filledHull_subset_minBox (S : SplineBoundaryCurve) :
    complexToEuclidean2 '' TauCeti.filledHull S.trace ⊆ boxSet S.boxMin S.boxMax := by
  let Rℂ : Set ℂ := { z : ℂ | z.re ∈ Set.Icc (S.boxMin 0) (S.boxMax 0) ∧
    z.im ∈ Set.Icc (S.boxMin 1) (S.boxMax 1) }
  have hR_conv : Convex ℝ Rℂ := by
    intro x hx y hy u v hu hv huv
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc S.boxMin 0 = u * S.boxMin 0 + v * S.boxMin 0 := by linear_combination -S.boxMin 0 * huv
        _ ≤ u * x.re + v * y.re := add_le_add
            (mul_le_mul_of_nonneg_left hx.1.1 hu) (mul_le_mul_of_nonneg_left hy.1.1 hv)
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc u * x.re + v * y.re ≤ u * S.boxMax 0 + v * S.boxMax 0 := add_le_add
            (mul_le_mul_of_nonneg_left hx.1.2 hu) (mul_le_mul_of_nonneg_left hy.1.2 hv)
        _ = S.boxMax 0 := by linear_combination S.boxMax 0 * huv
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      calc S.boxMin 1 = u * S.boxMin 1 + v * S.boxMin 1 := by linear_combination -S.boxMin 1 * huv
        _ ≤ u * x.im + v * y.im := add_le_add
            (mul_le_mul_of_nonneg_left hx.2.1 hu) (mul_le_mul_of_nonneg_left hy.2.1 hv)
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      calc u * x.im + v * y.im ≤ u * S.boxMax 1 + v * S.boxMax 1 := add_le_add
            (mul_le_mul_of_nonneg_left hx.2.2 hu) (mul_le_mul_of_nonneg_left hy.2.2 hv)
        _ = S.boxMax 1 := by linear_combination S.boxMax 1 * huv
  have hR_closed : IsClosed Rℂ :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hsub : TauCeti.filledHull S.trace ⊆ Rℂ :=
    (TauCeti.filledHull_subset_closedConvexHull S.nonempty_trace).trans
      (closedConvexHull_min S.trace_subset_minBox_complex hR_conv hR_closed)
  rintro _ ⟨z, hz, rfl⟩
  exact (mem_boxSet_complexToEuclidean2_iff S.boxMin S.boxMax z).mpr (hsub hz)

theorem domain_subset_minBox (S : SplineBoundaryCurve) :
    S.domain ⊆ boxSet S.boxMin S.boxMax :=
  (Set.image_mono Set.sdiff_subset).trans S.filledHull_subset_minBox

theorem closure_domain_subset_minBox (S : SplineBoundaryCurve) :
    closure S.domain ⊆ boxSet S.boxMin S.boxMax :=
  S.closure_domain_subset.trans S.filledHull_subset_minBox

/-- Every spline curvilinear element has a minimal Cartesian bounding box of strictly positive
width in both coordinates. -/
theorem minBox_strict_lt (S : SplineBoundaryCurve) :
    ∀ k : Fin 2, S.boxMin k < S.boxMax k := by
  obtain ⟨z₀, hz₀⟩ := S.nonempty_interiorℂ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp S.isOpen_interiorℂ z₀ hz₀
  have hmem_box : ∀ w ∈ Metric.ball z₀ r, complexToEuclidean2 w ∈ boxSet S.boxMin S.boxMax :=
    fun w hw ↦ S.filledHull_subset_minBox ⟨w, (hball hw).1, rfl⟩
  have hz_left : z₀ - (r / 2 : ℝ) ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hz_right : z₀ + (r / 2 : ℝ) ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hz_down : z₀ - (r / 2 : ℝ) * Complex.I ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hz_up : z₀ + (r / 2 : ℝ) * Complex.I ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hx0 := (mem_boxSet_complexToEuclidean2_iff _ _ _).mp (hmem_box _ hz_left)
  have hx1 := (mem_boxSet_complexToEuclidean2_iff _ _ _).mp (hmem_box _ hz_right)
  have hy0 := (mem_boxSet_complexToEuclidean2_iff _ _ _).mp (hmem_box _ hz_down)
  have hy1 := (mem_boxSet_complexToEuclidean2_iff _ _ _).mp (hmem_box _ hz_up)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
    Complex.add_im] at hx0 hx1 hy0 hy1
  have h0 : S.boxMin 0 < S.boxMax 0 := by linarith [hx0.1.1, hx1.1.2]
  have h1 : S.boxMin 1 < S.boxMax 1 := by linarith [hy0.2.1, hy1.2.2]
  intro k
  fin_cases k
  · exact h0
  · exact h1

/-- Minimality of `[x_min, x_max] × [y_min, y_max]`: any closed Cartesian rectangle containing
`S.domain` contains `boxSet S.boxMin S.boxMax`. -/
theorem minBox_minimal_of_domain_subset (S : SplineBoundaryCurve) {a₀ b₀ : Fin 2 → ℝ}
    (hsub : S.domain ⊆ boxSet a₀ b₀) :
    boxSet S.boxMin S.boxMax ⊆ boxSet a₀ b₀ := by
  have hcl : complexToEuclidean2 '' TauCeti.filledHull S.trace ⊆ boxSet a₀ b₀ := by
    rw [← S.closure_domain_eq]
    exact closure_minimal hsub (isClosed_boxSet a₀ b₀)
  have hre_ne : (Complex.re '' S.trace).Nonempty := S.nonempty_trace.image Complex.re
  have him_ne : (Complex.im '' S.trace).Nonempty := S.nonempty_trace.image Complex.im
  have htrace_sub : complexToEuclidean2 '' S.trace ⊆ boxSet a₀ b₀ :=
    (Set.image_mono TauCeti.subset_filledHull).trans hcl
  have hx_min : a₀ 0 ≤ S.boxMin 0 := le_csInf hre_ne fun x ⟨z, hz, hzx⟩ ↦
    hzx ▸ ((mem_boxSet_complexToEuclidean2_iff a₀ b₀ z).mp (htrace_sub ⟨z, hz, rfl⟩)).1.1
  have hx_max : S.boxMax 0 ≤ b₀ 0 := csSup_le hre_ne fun x ⟨z, hz, hzx⟩ ↦
    hzx ▸ ((mem_boxSet_complexToEuclidean2_iff a₀ b₀ z).mp (htrace_sub ⟨z, hz, rfl⟩)).1.2
  have hy_min : a₀ 1 ≤ S.boxMin 1 := le_csInf him_ne fun y ⟨z, hz, hzy⟩ ↦
    hzy ▸ ((mem_boxSet_complexToEuclidean2_iff a₀ b₀ z).mp (htrace_sub ⟨z, hz, rfl⟩)).2.1
  have hy_max : S.boxMax 1 ≤ b₀ 1 := csSup_le him_ne fun y ⟨z, hz, hzy⟩ ↦
    hzy ▸ ((mem_boxSet_complexToEuclidean2_iff a₀ b₀ z).mp (htrace_sub ⟨z, hz, rfl⟩)).2.2
  refine boxSet_mono (fun k ↦ ?_) (fun k ↦ ?_) <;> fin_cases k <;> assumption

end SplineBoundaryCurve

end SplineElements

/-! ### Section 3: Green–Gauss–Legendre–Chebyshev Moments, Exactness & Stability -/

section SplineQuadrature

/-- Chebyshev moment vector on `S.domain` computed strictly on the boundary panels by
Green's theorem and Gauss–Legendre quadrature, oriented by `TauCeti.Contour.jordanSign`. -/
@[expose] def splineGreenMoment (S : SplineBoundaryCurve) (a₀ b₀ : Fin 2 → ℝ) (n : ℕ) :
    Fin ((n + 2).choose 2) → ℝ :=
  fun l ↦
    let α := (boundedDegreeFinEquiv 2 n l).1
    (TauCeti.Contour.jordanSign S.γ S.a S.b : ℝ) *
      ∑ k : Fin S.M, ∑ j : Fin (S.m k),
        (Quadrature.gaussLegendreUnitRule (((n + 2) * S.δ k) / 2)).evalInterval
          (S.s k j.castSucc) (S.s k j.succ - S.s k j.castSucc)
          fun t ↦ chebBoxAntideriv (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) (α 0) (α 1)
            ⟨(S.φ k j).eval t, (S.ψ k j).eval t⟩ * (S.ψ k j).derivative.eval t

theorem splineGreenMoment_def (S : SplineBoundaryCurve) (a₀ b₀ : Fin 2 → ℝ) (n : ℕ) :
    splineGreenMoment S a₀ b₀ n = fun l ↦
      let α := (boundedDegreeFinEquiv 2 n l).1
      (TauCeti.Contour.jordanSign S.γ S.a S.b : ℝ) *
        ∑ k : Fin S.M, ∑ j : Fin (S.m k),
          (Quadrature.gaussLegendreUnitRule (((n + 2) * S.δ k) / 2)).evalInterval
            (S.s k j.castSucc) (S.s k j.succ - S.s k j.castSucc)
            fun t ↦ chebBoxAntideriv (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) (α 0) (α 1)
              ⟨(S.φ k j).eval t, (S.ψ k j).eval t⟩ * (S.ψ k j).derivative.eval t :=
  rfl

@[simp, grind =]
theorem splineGreenMoment_apply (S : SplineBoundaryCurve) (a₀ b₀ : Fin 2 → ℝ) (n : ℕ)
    (l : Fin ((n + 2).choose 2)) :
    splineGreenMoment S a₀ b₀ n l =
      let α := (boundedDegreeFinEquiv 2 n l).1
      (TauCeti.Contour.jordanSign S.γ S.a S.b : ℝ) *
        ∑ k : Fin S.M, ∑ j : Fin (S.m k),
          (Quadrature.gaussLegendreUnitRule (((n + 2) * S.δ k) / 2)).evalInterval
            (S.s k j.castSucc) (S.s k j.succ - S.s k j.castSucc)
            fun t ↦ chebBoxAntideriv (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) (α 0) (α 1)
              ⟨(S.φ k j).eval t, (S.ψ k j).eval t⟩ * (S.ψ k j).derivative.eval t :=
  rfl

/-- Signed compression weights on `boxSet a₀ b₀` obtained from `splineGreenMoment`. -/
@[expose] def splineCheapWeights (S : SplineBoundaryCurve) (a₀ b₀ : Fin 2 → ℝ) (n : ℕ) :
    (Fin 2 → Fin (n + 1)) → ℝ :=
  cheapWeights (gaussChebBoxWeight 2 n) (boxChebBasisFun 2 n a₀ b₀)
    (gaussChebBoxNode a₀ b₀ n) (splineGreenMoment S a₀ b₀ n)

theorem splineCheapWeights_def (S : SplineBoundaryCurve) (a₀ b₀ : Fin 2 → ℝ) (n : ℕ) :
    splineCheapWeights S a₀ b₀ n =
      cheapWeights (gaussChebBoxWeight 2 n) (boxChebBasisFun 2 n a₀ b₀)
        (gaussChebBoxNode a₀ b₀ n) (splineGreenMoment S a₀ b₀ n) :=
  rfl

private lemma setIntegral_image_complexToEuclidean2 (D : Set ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hD : MeasurableSet D) :
    ∫ x in complexToEuclidean2 '' D, f x = ∫ z in D, f (complexToEuclidean2 z) := by
  have him : complexToEuclidean2 '' D = complexToEuclidean2.symm ⁻¹' D :=
    Equiv.image_eq_preimage_symm complexToEuclidean2.toEquiv D
  have hmeas_im : MeasurableSet (complexToEuclidean2 '' D) := by
    rw [him]
    exact hD.preimage complexToEuclidean2.symm.measurable
  rw [← integral_indicator hmeas_im, ← integral_indicator hD,
    ← volume_preserving_complexToEuclidean2.integral_comp']
  congr 1
  ext z
  by_cases hz : z ∈ D
  · rw [Set.indicator_of_mem (⟨z, hz, rfl⟩ : complexToEuclidean2 z ∈ complexToEuclidean2 '' D),
      Set.indicator_of_mem hz]
  · have hz_not : complexToEuclidean2 z ∉ complexToEuclidean2 '' D := by
      rintro ⟨w, hw, hweq⟩
      exact hz ((complexToEuclidean2.injective hweq) ▸ hw)
    rw [Set.indicator_of_notMem hz_not, Set.indicator_of_notMem hz]

private lemma intervalIntegral_subdivision_aux {g : ℝ → ℝ} :
    ∀ {N : ℕ} (t : Fin (N + 1) → ℝ), Monotone t →
      IntervalIntegrable g volume (t 0) (t (Fin.last N)) →
      ∫ x in t 0..t (Fin.last N), g x = ∑ i : Fin N, ∫ x in t i.castSucc..t i.succ, g x
  | 0, _, _, _ => by simp
  | N + 1, t, hmono, hg => by
      let m : ℝ := t (Fin.last N).castSucc
      have h0m : t 0 ≤ m := hmono (Fin.zero_le _)
      have hmb : m ≤ t (Fin.last (N + 1)) := hmono (Fin.le_last _)
      have h0b : t 0 ≤ t (Fin.last (N + 1)) := h0m.trans hmb
      have hg₁ : IntervalIntegrable g volume (t 0) m := hg.mono_set (by
        rw [Set.uIcc_of_le h0m, Set.uIcc_of_le h0b]
        exact Set.Icc_subset_Icc_right hmb)
      have hg₂ : IntervalIntegrable g volume m (t (Fin.last (N + 1))) := hg.mono_set (by
        rw [Set.uIcc_of_le hmb, Set.uIcc_of_le h0b]
        exact Set.Icc_subset_Icc_left h0m)
      rw [← intervalIntegral.integral_add_adjacent_intervals hg₁ hg₂]
      let t' : Fin (N + 1) → ℝ := fun k ↦ t k.castSucc
      have ht'_mono : Monotone t' := fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
      have ht'0 : t' 0 = t 0 := rfl
      have ht'last : t' (Fin.last N) = m := rfl
      have ih := intervalIntegral_subdivision_aux t' ht'_mono (ht'0 ▸ ht'last ▸ hg₁)
      rw [ht'0, ht'last] at ih
      rw [ih, Fin.sum_univ_castSucc, ← Fin.succ_last N]
      rfl

private lemma intervalIntegral_subdivision {N : ℕ} {t : Fin (N + 1) → ℝ} {a b : ℝ}
    (ht : Order.IsIntervalSubdivision t a b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, g x = ∑ i : Fin N, ∫ x in t i.castSucc..t i.succ, g x := by
  rw [← ht.apply_zero, ← ht.apply_last] at hg ⊢
  exact intervalIntegral_subdivision_aux t ht.monotone hg

private lemma intervalIntegral_panel_exact (S : SplineBoundaryCurve) (a₀ b₀ : Fin 2 → ℝ) (n : ℕ)
    (α : Fin 2 → ℕ) (k : Fin S.M) (j : Fin (S.m k)) (hα : α 0 + α 1 ≤ n) :
    ∫ t in S.s k j.castSucc..S.s k j.succ,
        TauCeti.Green.circulationFun (fun _ ↦ (0 : ℝ))
          (chebBoxAntideriv (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) (α 0) (α 1)) S.γ t =
      (Quadrature.gaussLegendreUnitRule (((n + 2) * S.δ k) / 2)).evalInterval
        (S.s k j.castSucc) (S.s k j.succ - S.s k j.castSucc)
        fun t ↦ chebBoxAntideriv (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) (α 0) (α 1)
          ⟨(S.φ k j).eval t, (S.ψ k j).eval t⟩ * (S.ψ k j).derivative.eval t := by
  let c := S.s k j.castSucc
  let d := S.s k j.succ
  have hcd : c < d := (S.hs k).apply_castSucc_lt_succ j
  let Qℂ := chebBoxAntideriv (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) (α 0) (α 1)
  let piece : ℝ → ℂ := fun u ↦ ⟨(S.φ k j).eval u, (S.ψ k j).eval u⟩
  have hderiv_Ioo : ∀ u ∈ Set.Ioo c d,
      deriv S.γ u = ⟨(S.φ k j).derivative.eval u, (S.ψ k j).derivative.eval u⟩ := by
    intro u hu
    have hpiece_deriv : HasDerivAt piece
        ⟨(S.φ k j).derivative.eval u, (S.ψ k j).derivative.eval u⟩ u := by
      have hre := ((S.φ k j).hasDerivAt u).ofReal_comp
      have him := ((S.ψ k j).hasDerivAt u).ofReal_comp.mul_const Complex.I
      have hd := hre.add him
      have hfun_eq : (fun v : ℝ ↦ (((S.φ k j).eval v : ℝ) : ℂ) +
          (((S.ψ k j).eval v : ℝ) : ℂ) * Complex.I) = piece := by
        ext v; exact (Complex.mk_eq_add_mul_I _ _).symm
      have hval_eq : (((S.φ k j).derivative.eval u : ℝ) : ℂ) +
          (((S.ψ k j).derivative.eval u : ℝ) : ℂ) * Complex.I =
          ⟨(S.φ k j).derivative.eval u, (S.ψ k j).derivative.eval u⟩ :=
        (Complex.mk_eq_add_mul_I _ _).symm
      simpa only [Pi.add_def, hfun_eq, hval_eq] using hd
    have hev : S.γ =ᶠ[𝓝 u] piece := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact S.hpanel k j (Set.Ioo_subset_Icc_self hv)
    exact (hpiece_deriv.congr_of_eventuallyEq hev).deriv
  have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc c d →
      TauCeti.Green.circulationFun (fun _ ↦ (0 : ℝ)) Qℂ S.γ u =
        Qℂ (piece u) * (S.ψ k j).derivative.eval u := by
    have hneq : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ d := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
    filter_upwards [hneq] with u hud huIoc
    rw [Set.uIoc_of_le hcd.le] at huIoc
    have huIoo : u ∈ Set.Ioo c d := ⟨huIoc.1, lt_of_le_of_ne huIoc.2 hud⟩
    rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.oneForm_apply, zero_mul, zero_add,
      S.hpanel k j (Set.Ioo_subset_Icc_self huIoo), hderiv_Ioo u huIoo]
  rw [intervalIntegral.integral_congr_ae hae]
  obtain ⟨P, hP_deg, hP_eq⟩ := exists_poly_chebBoxAntideriv_comp (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1)
    (α 0) (α 1) (S.φ k j) (S.ψ k j)
  let R : ℝ[X] := P * (S.ψ k j).derivative
  have hR_deg : R.natDegree ≤ 2 * (((n + 2) * S.δ k) / 2) + 1 := by
    have hP_le : P.natDegree ≤ (α 0 + 1 + α 1) * S.δ k := by
      calc P.natDegree ≤ (α 0 + 1) * (S.φ k j).natDegree + α 1 * (S.ψ k j).natDegree := hP_deg
        _ ≤ (α 0 + 1) * S.δ k + α 1 * S.δ k :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (S.hφ_deg k j))
              (Nat.mul_le_mul_left _ (S.hψ_deg k j))
        _ = (α 0 + 1 + α 1) * S.δ k := by ring
    have hP_le2 : P.natDegree ≤ (n + 1) * S.δ k :=
      hP_le.trans (Nat.mul_le_mul_right _ (by omega))
    by_cases hδ0 : S.δ k = 0
    · have hψ0 : (S.ψ k j).natDegree = 0 := Nat.le_zero.mp (hδ0 ▸ S.hψ_deg k j)
      have hderiv0 : (S.ψ k j).derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hψ0, Polynomial.derivative_C]
      simp [R, hderiv0]
    · have hderiv_le : (S.ψ k j).derivative.natDegree ≤ S.δ k - 1 :=
        (Polynomial.natDegree_derivative_le _).trans
          (Nat.sub_le_sub_right (S.hψ_deg k j) 1)
      have hmul : R.natDegree ≤ (n + 1) * S.δ k + (S.δ k - 1) :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP_le2 hderiv_le)
      have hsum_le : (n + 1) * S.δ k + (S.δ k - 1) ≤ (n + 2) * S.δ k := by
        calc (n + 1) * S.δ k + (S.δ k - 1) ≤ (n + 1) * S.δ k + S.δ k :=
              Nat.add_le_add_left (Nat.sub_le _ 1) _
          _ = (n + 2) * S.δ k := by ring
      have hdiv : (n + 2) * S.δ k ≤ 2 * (((n + 2) * S.δ k) / 2) + 1 := by omega
      exact hmul.trans (hsum_le.trans hdiv)
  have hfun : (fun t ↦ Qℂ (piece t) * (S.ψ k j).derivative.eval t) = fun t ↦ R.eval t := by
    ext t; simp [R, Qℂ, piece, hP_eq t]
  rw [hfun]
  have hexact := (Quadrature.isExactOfDegree_gaussLegendreUnitRule
    (((n + 2) * S.δ k) / 2)).evalInterval_poly c (d - c) hR_deg
  simpa [c, d, add_sub_cancel] using hexact.symm

/-- **Exact boundary-to-domain moment identity**: on any non-degenerate bounding box
`boxSet a₀ b₀` (`∀ k, a₀ k < b₀ k`), the boundary Gauss–Legendre–Chebyshev moment
`splineGreenMoment S a₀ b₀ n` equals the exact area Chebyshev moment of `volume.restrict S.domain`.
-/
theorem splineGreenMoment_eq_momentVec (S : SplineBoundaryCurve) {a₀ b₀ : Fin 2 → ℝ}
    (hab : ∀ k, a₀ k < b₀ k) (n : ℕ) :
    splineGreenMoment S a₀ b₀ n =
      momentVec (volume.restrict S.domain) (boxChebBasisFun 2 n a₀ b₀) := by
  ext l
  let α := (boundedDegreeFinEquiv 2 n l).1
  have hα : α 0 + α 1 ≤ n := by
    simpa [Fin.sum_univ_two] using (boundedDegreeFinEquiv 2 n l).2
  let Qℂ := chebBoxAntideriv (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) (α 0) (α 1)
  have hgreen := TauCeti.Green.green_ac_jordan S.hab S.absolutelyContinuousOnInterval
    S.closed S.injOn_Ico isOpen_univ (Set.subset_univ _)
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℂ ↦ (0 : ℝ)) Set.univ)
    (contDiff_chebBoxAntideriv (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) (α 0) (α 1) 1).contDiffOn
  have hσsq : (TauCeti.Contour.jordanSign S.γ S.a S.b : ℝ) *
      (TauCeti.Contour.jordanSign S.γ S.a S.b : ℝ) = 1 := by
    rcases S.absolutelyContinuousOnInterval.jordanSign_eq_one_or_neg_one S.hab S.closed
      S.injOn_Ico with h1 | hn1
    · simp [h1]
    · simp [hn1]
  have hD_meas : MeasurableSet S.interiorℂ := S.isOpen_interiorℂ.measurableSet
  have harea : momentVec (volume.restrict S.domain) (boxChebBasisFun 2 n a₀ b₀) l =
      ∫ z in S.interiorℂ, TauCeti.Green.curl (fun _ ↦ (0 : ℝ)) Qℂ z := by
    rw [momentVec_apply_eq_integral]
    have hres : ∫ x, boxChebBasisFun 2 n a₀ b₀ l x ∂(volume.restrict S.domain) =
        ∫ x in S.domain, boxChebBasisPoly a₀ b₀ α x := rfl
    rw [hres, SplineBoundaryCurve.domain_def,
      setIntegral_image_complexToEuclidean2 S.interiorℂ _ hD_meas]
    refine setIntegral_congr_fun hD_meas fun z _ ↦ ?_
    rw [← chebMode1D_mul_eq_boxChebBasisPoly_complexToEuclidean2 a₀ b₀ α z,
      curl_zero_chebBoxAntideriv (hab 0) (a₀ 1) (b₀ 1) (α 0) (α 1) z]
  have hcirc : ∫ z in S.interiorℂ, TauCeti.Green.curl (fun _ ↦ (0 : ℝ)) Qℂ z =
      (TauCeti.Contour.jordanSign S.γ S.a S.b : ℝ) *
        ∫ t in S.a..S.b, TauCeti.Green.circulationFun (fun _ ↦ (0 : ℝ)) Qℂ S.γ t := by
    dsimp only [Qℂ, SplineBoundaryCurve.interiorℂ_def, SplineBoundaryCurve.trace_def]
    change ∫ z in TauCeti.filledHull (S.γ '' Set.uIcc S.a S.b) \ S.γ '' Set.uIcc S.a S.b,
        TauCeti.Green.curl (fun _ ↦ (0 : ℝ))
          (chebBoxAntideriv (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) (α 0) (α 1)) z = _
    rw [hgreen.2.2, ← mul_assoc, hσsq, one_mul]
  have hsplit : ∫ t in S.a..S.b, TauCeti.Green.circulationFun (fun _ ↦ (0 : ℝ)) Qℂ S.γ t =
      ∑ k : Fin S.M, ∑ j : Fin (S.m k),
        ∫ t in S.s k j.castSucc..S.s k j.succ,
          TauCeti.Green.circulationFun (fun _ ↦ (0 : ℝ)) Qℂ S.γ t := by
    rw [intervalIntegral_subdivision S.ht.isIntervalSubdivision hgreen.1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_int : IntervalIntegrable (TauCeti.Green.circulationFun (fun _ ↦ (0 : ℝ)) Qℂ S.γ)
        volume (S.t k.castSucc) (S.t k.succ) := by
      refine hgreen.1.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
      · rw [Set.uIcc_of_le S.hab.le]; exact S.ht.isIntervalSubdivision.mem_Icc _
      · rw [Set.uIcc_of_le S.hab.le]; exact S.ht.isIntervalSubdivision.mem_Icc _
    exact intervalIntegral_subdivision (S.hs k).isIntervalSubdivision hk_int
  have hpanels : ∀ k : Fin S.M, ∀ j : Fin (S.m k),
      ∫ t in S.s k j.castSucc..S.s k j.succ,
          TauCeti.Green.circulationFun (fun _ ↦ (0 : ℝ)) Qℂ S.γ t =
        (Quadrature.gaussLegendreUnitRule (((n + 2) * S.δ k) / 2)).evalInterval
          (S.s k j.castSucc) (S.s k j.succ - S.s k j.castSucc)
          fun t ↦ Qℂ ⟨(S.φ k j).eval t, (S.ψ k j).eval t⟩ * (S.ψ k j).derivative.eval t :=
    fun k j ↦ intervalIntegral_panel_exact S a₀ b₀ n α k j hα
  rw [harea, hcirc, hsplit, splineGreenMoment_apply]
  dsimp only [α, Qℂ]
  exact (congrArg ((TauCeti.Contour.jordanSign S.γ S.a S.b : ℝ) * ·)
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hpanels k j)).symm

private lemma support_volume_restrict_domain (S : SplineBoundaryCurve) :
    (volume.restrict S.domain).support = closure S.domain :=
  Measure.support_restrict_of_isOpen volume S.isOpen_domain

private lemma integrable_poly_restrict_domain (S : SplineBoundaryCurve) {m : ℕ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : q ∈ TauCeti.polynomialsDegLE (Fin 2) m) :
    Integrable q (volume.restrict S.domain) :=
  integrable_of_isBounded_support
    ((support_volume_restrict_domain S ▸ S.isBounded_domain.closure)) hq

/-- **Exact degree-`n` quadrature on spline curvilinear elements (general box)**:
for any non-degenerate bounding box `boxSet a₀ b₀` (`∀ k, a₀ k < b₀ k`), the `(n + 1)^2`-node
rule with boundary-computed moments `splineCheapWeights S a₀ b₀ n` integrates every bivariate
polynomial of total degree at most `n` exactly over `S.domain`. -/
theorem splineCheap_exact_of_box (S : SplineBoundaryCurve) {a₀ b₀ : Fin 2 → ℝ}
    (hab : ∀ k, a₀ k < b₀ k) (n : ℕ) :
    ∀ q ∈ TauCeti.polynomialsDegLE (Fin 2) n,
      ∫ x in S.domain, q x =
        ∑ i : Fin 2 → Fin (n + 1),
          splineCheapWeights S a₀ b₀ n i * q (gaussChebBoxNode a₀ b₀ n i) := by
  intro q hq
  have hthm := (thm2_1 (d := 2) (n := n) (μ := volume.restrict S.domain)
    (lam := boxChebyshevMeasure a₀ b₀)
    (boxChebBasisFun_mem_polynomialsDegLE 2 n a₀ b₀)
    (integral_boxChebBasisFun_mul hab)
    (gaussChebBoxWeight_pos 2 n)
    (fun r hr ↦ integral_poly_eq_sum_gaussChebBox a₀ b₀ hr)
    (fun r hr ↦ integrable_poly_restrict_domain S hr)).1 q hq
  rw [setIntegral_support_eq_integral] at hthm
  rw [splineCheapWeights_def, splineGreenMoment_eq_momentVec S hab n]
  exact hthm

/-- **Exact degree-`n` quadrature on spline curvilinear elements (minimal box)**:
the `(n + 1)^2`-node rule on the minimal Cartesian bounding box `boxSet S.boxMin S.boxMax`
integrates every polynomial in `ℙ_n` exactly over `S.domain`. -/
theorem splineCheap_exact (S : SplineBoundaryCurve) (n : ℕ) :
    ∀ q ∈ TauCeti.polynomialsDegLE (Fin 2) n,
      ∫ x in S.domain, q x =
        ∑ i : Fin 2 → Fin (n + 1),
          splineCheapWeights S S.boxMin S.boxMax n i *
            q (gaussChebBoxNode S.boxMin S.boxMax n i) :=
  splineCheap_exact_of_box S S.minBox_strict_lt n

/-- **`O(n)` Christoffel weight bound on spline curvilinear elements (general box)**:
when `boxSet a₀ b₀` contains `complexToEuclidean2 '' filledHull S.trace`, the `ℓ¹` norm of
`splineCheapWeights S a₀ b₀ n` is bounded by `volume.real S.domain * √(2 n^2 + 2 n + 1)`. -/
theorem splineCheap_christoffel_bound_of_box (S : SplineBoundaryCurve) {a₀ b₀ : Fin 2 → ℝ}
    (hab : ∀ k, a₀ k < b₀ k)
    (hbox : complexToEuclidean2 '' TauCeti.filledHull S.trace ⊆ boxSet a₀ b₀) (n : ℕ) :
    ∑ i : Fin 2 → Fin (n + 1), |splineCheapWeights S a₀ b₀ n i| ≤
      volume.real S.domain * Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict S.domain
  have hsub : μ.support ⊆ boxSet a₀ b₀ := by
    rw [support_volume_restrict_domain S]
    exact S.closure_domain_subset.trans hbox
  have hbound := remark1_chebyshev_christoffel_bound (n := n) hab hsub
  have hμ_real : μ.real μ.support = volume.real S.domain := by
    rw [Measure.real, Measure.real]
    congr 1
    rw [← Measure.restrict_apply_univ,
      Measure.restrict_eq_self_of_ae_mem (Filter.eventually_mem_set.mpr μ.support_mem_ae),
      Measure.restrict_apply_univ]
  rw [splineCheapWeights_def, splineGreenMoment_eq_momentVec S hab n]
  simpa [μ, hμ_real] using hbound

/-- **`O(n)` Christoffel weight bound on spline curvilinear elements (minimal box)**:
`‖w‖₁ ≤ volume.real S.domain * √(2 n^2 + 2 n + 1)`. -/
theorem splineCheap_christoffel_bound (S : SplineBoundaryCurve) (n : ℕ) :
    ∑ i : Fin 2 → Fin (n + 1), |splineCheapWeights S S.boxMin S.boxMax n i| ≤
      volume.real S.domain * Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) :=
  splineCheap_christoffel_bound_of_box S S.minBox_strict_lt S.filledHull_subset_minBox n

private lemma ae_restrict_mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s ⊆ t) {p : α → Prop} (hp : ∀ᵐ x ∂(μ.restrict t), p x) :
    ∀ᵐ x ∂(μ.restrict s), p x := by
  rw [ae_iff] at hp ⊢
  exact nonpos_iff_eq_zero.mp ((Measure.restrict_mono hst le_rfl {x | ¬p x}).trans_eq hp)

/-- **`n`-independent `L²` density stability bound on spline curvilinear elements (general box)**:
when `boxSet a₀ b₀` contains `complexToEuclidean2 '' filledHull S.trace`, the `ℓ¹` norm of
`splineCheapWeights S a₀ b₀ n` satisfies
`‖w‖₁ ≤ π * √(volume.real S.domain * (((b₀ 0 - a₀ 0) / 2) * ((b₀ 1 - a₀ 1) / 2)))`. -/
theorem splineCheap_absCont_stability_of_box (S : SplineBoundaryCurve) {a₀ b₀ : Fin 2 → ℝ}
    (hab : ∀ k, a₀ k < b₀ k)
    (hbox : complexToEuclidean2 '' TauCeti.filledHull S.trace ⊆ boxSet a₀ b₀) (n : ℕ) :
    ∑ i : Fin 2 → Fin (n + 1), |splineCheapWeights S a₀ b₀ n i| ≤
      Real.pi * Real.sqrt (volume.real S.domain * (((b₀ 0 - a₀ 0) / 2) * ((b₀ 1 - a₀ 1) / 2))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict S.domain
  let lam : Measure (EuclideanSpace ℝ (Fin 2)) := boxChebyshevMeasure a₀ b₀
  let ω : EuclideanSpace ℝ (Fin 2) → ℝ := S.domain.indicator (fun _ ↦ 1)
  let σ : EuclideanSpace ℝ (Fin 2) → ℝ := boxChebyshevDensity a₀ b₀
  have hμ_supp : μ.support = closure S.domain := support_volume_restrict_domain S
  have hlam_supp : lam.support = boxSet a₀ b₀ := support_boxChebyshevMeasure hab
  have hsub : μ.support ⊆ lam.support := by
    rw [hμ_supp, hlam_supp]
    exact S.closure_domain_subset.trans hbox
  have hsub_box : μ.support ⊆ boxSet a₀ b₀ := hlam_supp ▸ hsub
  have hω_nn : ∀ z ∈ μ.support, 0 ≤ ω z := fun z _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hσ_nn : ∀ z ∈ lam.support, 0 ≤ σ z := fun z _ ↦ boxChebyshevDensity_nonneg a₀ b₀ z
  have hμ_dens : μ = (volume.restrict μ.support).withDensity fun z ↦ ENNReal.ofReal (ω z) := by
    rw [hμ_supp]
    have hofReal : (fun z ↦ ENNReal.ofReal (ω z)) = S.domain.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext z
      by_cases hz : z ∈ S.domain <;> simp [ω, hz]
    rw [hofReal, withDensity_indicator S.isOpen_domain.measurableSet]
    change μ = ((volume.restrict (closure S.domain)).restrict S.domain).withDensity 1
    rw [withDensity_one, Measure.restrict_restrict S.isOpen_domain.measurableSet,
      Set.inter_eq_left.mpr subset_closure]
  have hlam_dens : lam =
      (volume.restrict lam.support).withDensity fun z ↦ ENNReal.ofReal (σ z) := by
    rw [hlam_supp]
    exact boxChebyshevMeasure_eq_withDensity hab
  have hcomp_supp : IsCompact μ.support := by
    rw [hμ_supp]
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure S.isBounded_domain.closure
  have hfin_supp : IsFiniteMeasure (volume.restrict μ.support) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcomp_supp.measure_lt_top⟩
  have hω_int : IntegrableOn ω μ.support volume := by
    have hmeas : AEStronglyMeasurable ω (volume.restrict μ.support) :=
      (measurable_const.indicator S.isOpen_domain.measurableSet).aestronglyMeasurable
    exact (integrable_const (1 : ℝ)).mono' hmeas (ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ S.domain <;> simp [ω, hz])
  have hσ_int : IntegrableOn σ lam.support volume := by
    rw [IntegrableOn, hlam_supp]
    have hσ_aem : AEStronglyMeasurable σ (volume.restrict (boxSet a₀ b₀)) :=
      (measurable_boxChebyshevDensity a₀ b₀).aestronglyMeasurable
    have hlint : ∫⁻ z in boxSet a₀ b₀, ENNReal.ofReal (σ z) < ⊤ := by
      have hlam_eq := boxChebyshevMeasure_eq_withDensity hab
      have hlt : boxChebyshevMeasure a₀ b₀ Set.univ < ⊤ := measure_lt_top _ _
      rw [hlam_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hlt
      exact hlt
    exact ⟨hσ_aem, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      (boxChebyshevDensity_nonneg a₀ b₀))).2 hlint⟩
  have h_pos : ∀ᵐ z ∂(volume.restrict μ.support), ω z ≠ 0 → 0 < σ z :=
    (ae_restrict_mono hsub_box (ae_pos_boxChebyshevDensity a₀ b₀)).mono fun z hz _ ↦ hz
  let M_bound : ℝ := ((b₀ 0 - a₀ 0) / 2) * ((b₀ 1 - a₀ 1) / 2)
  have hM_eq : M_bound = ∏ k : Fin 2, (b₀ k - a₀ k) / 2 := by
    rw [Fin.prod_univ_two]
  have h_ratio_le : ∀ᵐ z ∂(volume.restrict μ.support), ω z ^ 2 / σ z ≤ M_bound := by
    have hae_mem : ∀ᵐ z ∂(volume.restrict μ.support), z ∈ boxSet a₀ b₀ :=
      (ae_restrict_mono hsub_box (ae_mem_pi_Ioo_boxSet a₀ b₀)).mono fun z hz k ↦
        Set.Ioo_subset_Icc_self (hz k)
    have hae_mul : ∀ᵐ z ∂(volume.restrict μ.support),
        boxChebyshevDensity a₀ b₀ z * boxChebyshevWeightRecip a₀ b₀ z = 1 :=
      ae_restrict_mono hsub_box (ae_boxChebyshevDensity_mul_recip a₀ b₀)
    have hae_pos : ∀ᵐ z ∂(volume.restrict μ.support), 0 < σ z :=
      ae_restrict_mono hsub_box (ae_pos_boxChebyshevDensity a₀ b₀)
    filter_upwards [hae_mem, hae_mul, hae_pos] with z hz_box hmul hσpos
    have hinv : (σ z)⁻¹ = boxChebyshevWeightRecip a₀ b₀ z := by
      have hne : σ z ≠ 0 := hσpos.ne'
      calc (σ z)⁻¹ = (σ z)⁻¹ * (σ z * boxChebyshevWeightRecip a₀ b₀ z) := by rw [hmul, mul_one]
        _ = boxChebyshevWeightRecip a₀ b₀ z := by field_simp [hne]
    have hrecip_le : boxChebyshevWeightRecip a₀ b₀ z ≤ M_bound := by
      rw [hM_eq]; exact boxChebyshevWeightRecip_le hz_box
    by_cases hz : z ∈ S.domain
    · simp only [ω, Set.indicator_of_mem hz, one_pow, one_div, hinv]
      exact hrecip_le
    · simp only [ω, Set.indicator_of_notMem hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div]
      rw [hM_eq]
      exact Finset.prod_nonneg fun k _ ↦ by linarith [(hab k).le]
  have h_ratio : IntegrableOn (fun z ↦ ω z ^ 2 / σ z) μ.support volume := by
    have hmeas : AEStronglyMeasurable (fun z ↦ ω z ^ 2 / σ z) (volume.restrict μ.support) := by
      have hσ_aem : AEStronglyMeasurable σ (volume.restrict μ.support) :=
        hσ_int.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
      have hinv : AEStronglyMeasurable (fun z ↦ (σ z)⁻¹) (volume.restrict μ.support) :=
        hσ_aem.aemeasurable.inv.aestronglyMeasurable
      exact ((hω_int.aestronglyMeasurable.pow 2).mul hinv).congr
        (Filter.Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)
    have hnn : ∀ z, 0 ≤ ω z ^ 2 / σ z := fun z ↦
      div_nonneg (sq_nonneg _) (boxChebyshevDensity_nonneg a₀ b₀ z)
    have hae_norm : ∀ᵐ z ∂(volume.restrict μ.support), ‖ω z ^ 2 / σ z‖ ≤ M_bound :=
      h_ratio_le.mono fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]
        exact hz
    exact (integrable_const M_bound).mono' hmeas hae_norm
  have hcor := cor_absCont_stability (d := 2) (n := n) (μ := μ) (lam := lam)
    (boxChebBasisFun_mem_polynomialsDegLE 2 n a₀ b₀)
    (integral_boxChebBasisFun_mul hab)
    (gaussChebBoxWeight_pos 2 n)
    (fun q hq ↦ integral_poly_eq_sum_gaussChebBox a₀ b₀ hq)
    hsub hω_nn hσ_nn hμ_dens hlam_dens hω_int hσ_int h_pos h_ratio
  have hlam_real : lam.real lam.support = Real.pi ^ 2 := boxChebyshevMeasure_real_support hab
  have hsqrt_lam : Real.sqrt (lam.real lam.support) = Real.pi := by
    rw [hlam_real, Real.sqrt_sq Real.pi_pos.le]
  have hint_le : ∫ z in μ.support, ω z ^ 2 / σ z ≤ volume.real S.domain * M_bound := by
    have h_eq_domain : ∫ z in μ.support, ω z ^ 2 / σ z = ∫ z in S.domain, (σ z)⁻¹ := by
      have hfn : (fun z ↦ ω z ^ 2 / σ z) = S.domain.indicator (fun z ↦ (σ z)⁻¹) := by
        ext z
        by_cases hz : z ∈ S.domain <;> simp [ω, hz, one_div]
      rw [hfn, setIntegral_indicator S.isOpen_domain.measurableSet, hμ_supp,
        Set.inter_eq_right.mpr subset_closure]
    have h_ratio_dom : ∀ᵐ z ∂(volume.restrict S.domain), (σ z)⁻¹ ≤ M_bound := by
      have hae_sub := ae_restrict_mono (hμ_supp ▸ subset_closure) h_ratio_le
      have hae_mem_dom : ∀ᵐ z ∂(volume.restrict S.domain), z ∈ S.domain :=
        ae_restrict_mem S.isOpen_domain.measurableSet
      filter_upwards [hae_sub, hae_mem_dom] with z hz hz_dom
      simpa [ω, hz_dom, one_div] using hz
    have hint_inv : IntegrableOn (fun z ↦ (σ z)⁻¹) S.domain volume := by
      have h_res : Integrable (fun z ↦ (σ z)⁻¹) (volume.restrict S.domain) := by
        have h1 := h_ratio.mono_set (hμ_supp ▸ subset_closure)
        exact h1.congr_fun (fun z hz ↦ by simp [ω, hz, one_div]) S.isOpen_domain.measurableSet
      exact h_res
    rw [h_eq_domain]
    calc ∫ z in S.domain, (σ z)⁻¹
        ≤ ∫ _ in S.domain, M_bound :=
          setIntegral_mono_ae_restrict hint_inv
            (integrableOn_const (hs := S.isBounded_domain.measure_lt_top.ne)) h_ratio_dom
      _ = volume.real S.domain * M_bound := by rw [setIntegral_const, smul_eq_mul]
  rw [splineCheapWeights_def, splineGreenMoment_eq_momentVec S hab n]
  calc ∑ i, |cheapWeights (gaussChebBoxWeight 2 n) (boxChebBasisFun 2 n a₀ b₀)
        (gaussChebBoxNode a₀ b₀ n) (momentVec μ (boxChebBasisFun 2 n a₀ b₀)) i|
      ≤ Real.sqrt (lam.real lam.support) * Real.sqrt (∫ z in μ.support, ω z ^ 2 / σ z) := hcor
    _ ≤ Real.pi * Real.sqrt (volume.real S.domain * M_bound) := by
        rw [hsqrt_lam]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_le) Real.pi_pos.le

/-- **`n`-independent `L²` density stability bound on spline curvilinear elements (minimal box)**:
`‖w‖₁ ≤ π * √(volume.real S.domain * (((x_max - x_min) / 2) * ((y_max - y_min) / 2)))`. -/
theorem splineCheap_absCont_stability (S : SplineBoundaryCurve) (n : ℕ) :
    ∑ i : Fin 2 → Fin (n + 1), |splineCheapWeights S S.boxMin S.boxMax n i| ≤
      Real.pi * Real.sqrt (volume.real S.domain *
        (((S.boxMax 0 - S.boxMin 0) / 2) * ((S.boxMax 1 - S.boxMin 1) / 2))) :=
  splineCheap_absCont_stability_of_box S S.minBox_strict_lt S.filledHull_subset_minBox n

/-- **Repaired cumulative error estimate on spline curvilinear elements**:
for any bounding box `boxSet a₀ b₀` containing `complexToEuclidean2 '' filledHull S.trace`,
any continuous integrand `f` on `boxSet a₀ b₀`, perturbed values `ftilde`, and perturbed moments
`mtilde`, bounds `|∫_Ω f - ⟨wtilde, ftilde⟩|` in terms of `E_n(f; B)`, `‖f - ftilde‖_∞`, and
`‖m - mtilde‖₂` (with coefficient `2` on `E_n(f; B)` in the moment-perturbation term). -/
theorem splineCheap_errest_repaired_of_box (S : SplineBoundaryCurve) {a₀ b₀ : Fin 2 → ℝ}
    (hab : ∀ k, a₀ k < b₀ k)
    (hbox : complexToEuclidean2 '' TauCeti.filledHull S.trace ⊆ boxSet a₀ b₀) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (boxSet a₀ b₀))
    (ftilde : (Fin 2 → Fin (n + 1)) → ℝ) (mtilde : Fin ((n + 2).choose 2) → ℝ) :
    |(∫ z in S.domain, f z) -
        ∑ i : Fin 2 → Fin (n + 1),
          cheapWeights (gaussChebBoxWeight 2 n) (boxChebBasisFun 2 n a₀ b₀)
            (gaussChebBoxNode a₀ b₀ n) mtilde i * ftilde i| ≤
      (volume.real S.domain + ∑ i : Fin 2 → Fin (n + 1), |splineCheapWeights S a₀ b₀ n i|) *
          bestUniformPolyError (boxSet a₀ b₀) (isClosed_boxSet a₀ b₀)
            (isBounded_boxSet a₀ b₀) n f hf +
        (∑ i : Fin 2 → Fin (n + 1), |splineCheapWeights S a₀ b₀ n i|) *
          ‖fun i ↦ f (gaussChebBoxNode a₀ b₀ n i) - ftilde i‖ +
        (Real.sqrt (∫ z in boxSet a₀ b₀, f z ^ 2 ∂boxChebyshevMeasure a₀ b₀) +
          Real.pi * (2 * bestUniformPolyError (boxSet a₀ b₀) (isClosed_boxSet a₀ b₀)
              (isBounded_boxSet a₀ b₀) n f hf +
            ‖fun i ↦ f (gaussChebBoxNode a₀ b₀ n i) - ftilde i‖)) *
          Real.sqrt (∑ j, (splineGreenMoment S a₀ b₀ n j - mtilde j) ^ 2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict S.domain
  let lam : Measure (EuclideanSpace ℝ (Fin 2)) := boxChebyshevMeasure a₀ b₀
  have hlam_supp : lam.support = boxSet a₀ b₀ := support_boxChebyshevMeasure hab
  have hsub : μ.support ⊆ lam.support := by
    rw [support_volume_restrict_domain S, hlam_supp]
    exact S.closure_domain_subset.trans hbox
  have hbdd : Bornology.IsBounded lam.support := hlam_supp ▸ isBounded_boxSet a₀ b₀
  have hf_lam : ContinuousOn f lam.support := by rwa [hlam_supp]
  have hx : ∀ i, gaussChebBoxNode a₀ b₀ n i ∈ lam.support := fun i ↦ by
    rw [hlam_supp]
    exact gaussChebBoxNode_mem_boxSet (fun k ↦ (hab k).le) n i
  have hrep := prop_errest_repaired (d := 2) (n := n) (μ := μ) (lam := lam)
    (boxChebBasisFun_mem_polynomialsDegLE 2 n a₀ b₀)
    (integral_boxChebBasisFun_mul hab)
    (gaussChebBoxWeight_pos 2 n)
    hx (fun q hq ↦ integral_poly_eq_sum_gaussChebBox a₀ b₀ hq)
    hsub hbdd hf_lam ftilde mtilde
  have hμ_real : μ.real μ.support = volume.real S.domain := by
    rw [Measure.real, Measure.real]
    congr 1
    rw [← Measure.restrict_apply_univ,
      Measure.restrict_eq_self_of_ae_mem (Filter.eventually_mem_set.mpr μ.support_mem_ae),
      Measure.restrict_apply_univ]
  have hlam_real : Real.sqrt (lam.real lam.support) = Real.pi := by
    rw [boxChebyshevMeasure_real_support hab, Real.sqrt_sq Real.pi_pos.le]
  have hE_eq : bestUniformPolyError lam.support lam.isClosed_support hbdd n f hf_lam =
      bestUniformPolyError (boxSet a₀ b₀) (isClosed_boxSet a₀ b₀)
        (isBounded_boxSet a₀ b₀) n f hf := by
    congr 1
  rw [setIntegral_support_eq_integral] at hrep
  have hint_eq : ∫ z in lam.support, f z ^ 2 ∂lam =
      ∫ z in boxSet a₀ b₀, f z ^ 2 ∂boxChebyshevMeasure a₀ b₀ := by
    rw [hlam_supp]
  rw [hμ_real, hlam_real, hE_eq, hint_eq] at hrep
  dsimp only [μ] at hrep
  rw [splineCheapWeights_def, splineGreenMoment_eq_momentVec S hab n]
  exact hrep

/-- Specialization of `splineCheap_errest_repaired_of_box` to the minimal Cartesian bounding box
`boxSet S.boxMin S.boxMax`. -/
theorem splineCheap_errest_repaired (S : SplineBoundaryCurve) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (boxSet S.boxMin S.boxMax))
    (ftilde : (Fin 2 → Fin (n + 1)) → ℝ) (mtilde : Fin ((n + 2).choose 2) → ℝ) :
    |(∫ z in S.domain, f z) -
        ∑ i : Fin 2 → Fin (n + 1),
          cheapWeights (gaussChebBoxWeight 2 n) (boxChebBasisFun 2 n S.boxMin S.boxMax)
            (gaussChebBoxNode S.boxMin S.boxMax n) mtilde i * ftilde i| ≤
      (volume.real S.domain +
          ∑ i : Fin 2 → Fin (n + 1), |splineCheapWeights S S.boxMin S.boxMax n i|) *
          bestUniformPolyError (boxSet S.boxMin S.boxMax) (isClosed_boxSet S.boxMin S.boxMax)
            (isBounded_boxSet S.boxMin S.boxMax) n f hf +
        (∑ i : Fin 2 → Fin (n + 1), |splineCheapWeights S S.boxMin S.boxMax n i|) *
          ‖fun i ↦ f (gaussChebBoxNode S.boxMin S.boxMax n i) - ftilde i‖ +
        (Real.sqrt
            (∫ z in boxSet S.boxMin S.boxMax, f z ^ 2 ∂boxChebyshevMeasure S.boxMin S.boxMax) +
          Real.pi * (2 * bestUniformPolyError (boxSet S.boxMin S.boxMax)
              (isClosed_boxSet S.boxMin S.boxMax) (isBounded_boxSet S.boxMin S.boxMax) n f hf +
            ‖fun i ↦ f (gaussChebBoxNode S.boxMin S.boxMax n i) - ftilde i‖)) *
          Real.sqrt (∑ j, (splineGreenMoment S S.boxMin S.boxMax n j - mtilde j) ^ 2) :=
  splineCheap_errest_repaired_of_box S S.minBox_strict_lt S.filledHull_subset_minBox n hf ftilde
    mtilde

end SplineQuadrature

end Papers.arxiv_2510_23069

end

end
