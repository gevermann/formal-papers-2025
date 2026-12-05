module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03025.Regression

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# KKT Lagrangian, Triangle Quadrature, and Fekete Triangles

Formalization of the KKT Lagrangian characterization (Section 2.2), exact degree-1 and degree-2
triangle quadrature rules, generalized Vandermonde change-of-basis scaling, Fekete triangles
(`\eqref{eq:FeketeDet}`), the Cramer–Lagrange Lebesgue bound
`\mathscr{L}_m(\mathcal{T}_M^{\mathrm{Fek}}) \le \dim(\mathbb{P}_m(\mathbb{R}^2))`
(`\eqref{eq:LebFek}`), discrete and continuous unisolvent existence, and non-attainment of
continuous unconstrained Fekete triangles on `[-1, 1]²` at `m = 1` from Ludovico Bruni Bruno,
Francesco Dell'Accio, Wolfgang Erb, and Federico Nudo, *Bivariate polynomial histopolation
techniques on Padua, Fekete and Leja triangles* (`arXiv:2506.03025v1`).

## Main declarations

* `kktLagrangian`, `hasDerivAt_kktLagrangian_a`, `hasDerivAt_kktLagrangian_z`,
  `kktLagrangian_critical_iff_kktBlockMatrix`, `kktLagrangian_critical_iff_kktCoeff`:
  Lagrangian function `\mathcal{F}(\mathbf{a}, \mathbf{z})` and equivalence between its
  stationarity equations and the KKT block system (`\eqref{LagrangeMultmethod}`).
* `triangleAvg_comp_simplexChart`, `triangleAvg_evalVec2_eq_barycenter`,
  `triangleAvg_evalVec2_eq_edgeMidpoint`: affine pullback invariance and exact degree-1
  (barycenter) and degree-2 (3-edge-midpoint) quadrature on arbitrary planar triangles.
* `generalizedVandermonde_changeOfBasis`, `abs_det_generalizedVandermonde_changeOfBasis`:
  basis-change scaling of the generalized Vandermonde determinant.
* `IsFeketeTrianglesOn`, `IsFeketeTriangles`, `isFeketeTrianglesOn_iff_forall_basis`,
  `exists_discrete_isFeketeTrianglesOn`, `exists_isHistopolationUnisolvent_of_triangle`:
  Fekete triangle characterizations and discrete/continuous existence.
* `abs_triangleAvg_histopolationLagrangeBasis_le_one`,
  `histopolationLebesgueSupTri_le_paduaDim_of_isFeketeTriangles`,
  `histopolationLebesgueConst_le_paduaDim_of_isFeketeTriangles`:
  Cramer–Lagrange proof of `\eqref{eq:LebFek}`.
* `not_exists_isFeketeTriangles_paduaSquare_one`: continuous `m = 1` non-attainment of
  unconstrained Fekete triangles on `[-1, 1]²` (`sup |det V| = 4` strictly unattained).

## Source correspondence

* `paper.tex` (`arXiv:2506.03025v1`):
  * Section 2.2 (`paper.tex:396-420`): `kktLagrangian`,
    `kktLagrangian_critical_iff_kktBlockMatrix`.
  * Eq. `\eqref{eq:FeketeDet}`: `IsFeketeTriangles`, `IsFeketeTrianglesOn`.
  * Eq. `\eqref{eq:LebFek}`: `histopolationLebesgueSupTri_le_paduaDim_of_isFeketeTriangles`,
    `histopolationLebesgueConst_le_paduaDim_of_isFeketeTriangles`.

## Formalization Notes

* Over unconstrained nondegenerate triangles in `Ω = [-1, 1]²`, `sup |det V|` in
  `\eqref{eq:FeketeDet}` is strictly unattained as triangles degenerate toward corners
  (`not_exists_isFeketeTriangles_paduaSquare_one`); maximization is attained over finite meshes
  (`exists_discrete_isFeketeTrianglesOn`) or compact families.
-/

public section

namespace Papers.arxiv_2506_03025

open MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. KKT Lagrangian Function and Stationarity Equivalence -/

/-- Lagrangian `ℱ(a, z) = ‖W a - b‖₂² + ∑_k z_k ((C a)_k - d_k)` for the constrained
least-squares histopolation-regression problem. -/
@[expose] def kktLagrangian {N M D : ℕ} (W : Matrix (Fin N) (Fin D) ℝ)
    (C : Matrix (Fin M) (Fin D) ℝ) (b : Fin N → ℝ) (d : Fin M → ℝ)
    (a : Fin D → ℝ) (z : Fin M → ℝ) : ℝ :=
  (∑ i : Fin N, (W *ᵥ a - b) i ^ 2) + ∑ k : Fin M, z k * ((C *ᵥ a) k - d k)

theorem kktLagrangian_def {N M D : ℕ} (W : Matrix (Fin N) (Fin D) ℝ)
    (C : Matrix (Fin M) (Fin D) ℝ) (b : Fin N → ℝ) (d : Fin M → ℝ)
    (a : Fin D → ℝ) (z : Fin M → ℝ) :
    kktLagrangian W C b d a z =
      (∑ i : Fin N, (W *ᵥ a - b) i ^ 2) + ∑ k : Fin M, z k * ((C *ᵥ a) k - d k) :=
  rfl

theorem kktLagrangian_eq_euclid_sq {N M D : ℕ} (W : Matrix (Fin N) (Fin D) ℝ)
    (C : Matrix (Fin M) (Fin D) ℝ) (b : Fin N → ℝ) (d : Fin M → ℝ)
    (a : Fin D → ℝ) (z : Fin M → ℝ) :
    kktLagrangian W C b d a z =
      ‖WithLp.toLp 2 (W *ᵥ a - b)‖ ^ 2 + z ⬝ᵥ (C *ᵥ a - d) := by
  rw [kktLagrangian_def, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct, Pi.sub_apply]

private lemma mulVec_add_smul_single {R C : ℕ} (M : Matrix (Fin R) (Fin C) ℝ)
    (a : Fin C → ℝ) (j₀ : Fin C) (t : ℝ) (i : Fin R) :
    (M *ᵥ (a + t • (Pi.single j₀ (1 : ℝ) : Fin C → ℝ))) i = (M *ᵥ a) i + t * M i j₀ := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']

private lemma hasDerivAt_sum_fin {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (t₀ : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
      have ha' : HasDerivAt (f a) (f' a) t₀ := hf a (Finset.mem_insert_self a s)
      have hs' : HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
        funext fun t ↦ Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha]
      exact ha'.fun_add hs'

/-- Coordinate partial derivative `∂_{a_{j₀}} ℱ(a, z)` at `(a, z)`. -/
theorem hasDerivAt_kktLagrangian_a {N M D : ℕ} (W : Matrix (Fin N) (Fin D) ℝ)
    (C : Matrix (Fin M) (Fin D) ℝ) (b : Fin N → ℝ) (d : Fin M → ℝ)
    (a : Fin D → ℝ) (z : Fin M → ℝ) (j₀ : Fin D) :
    HasDerivAt (fun t : ℝ ↦ kktLagrangian W C b d (a + t • Pi.single j₀ (1 : ℝ)) z)
      ((((2 : ℕ) • (Wᵀ * W)) *ᵥ a + Cᵀ *ᵥ z - (2 : ℕ) • (Wᵀ *ᵥ b) : Fin D → ℝ) j₀) 0 := by
  have hsq : ∀ i : Fin N,
      HasDerivAt
        (fun t : ℝ ↦ (W *ᵥ (a + t • (Pi.single j₀ (1 : ℝ) : Fin D → ℝ)) - b) i ^ 2)
        (2 * (W *ᵥ a - b) i * W i j₀) 0 := fun i ↦ by
    have hlin :
        HasDerivAt (fun t : ℝ ↦ (W *ᵥ (a + t • (Pi.single j₀ (1 : ℝ) : Fin D → ℝ)) - b) i)
          (W i j₀) 0 := by
      have heq :
          (fun t : ℝ ↦ (W *ᵥ (a + t • (Pi.single j₀ (1 : ℝ) : Fin D → ℝ)) - b) i) =
          fun t : ℝ ↦ (W *ᵥ a - b) i + t * W i j₀ := funext fun t ↦ by
        simp only [Pi.sub_apply, mulVec_add_smul_single]; ring
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (W i j₀)).const_add ((W *ᵥ a - b) i)
    have hpow := hlin.pow 2
    have hlin_pow :
        ((fun t : ℝ ↦ (W *ᵥ (a + t • (Pi.single j₀ (1 : ℝ) : Fin D → ℝ)) - b) i) ^ 2) =
        fun t : ℝ ↦ (W *ᵥ (a + t • (Pi.single j₀ (1 : ℝ) : Fin D → ℝ)) - b) i ^ 2 := rfl
    rw [hlin_pow] at hpow
    simpa [mul_assoc] using hpow
  have hcon : ∀ k : Fin M,
      HasDerivAt
        (fun t : ℝ ↦ z k * ((C *ᵥ (a + t • (Pi.single j₀ (1 : ℝ) : Fin D → ℝ))) k - d k))
        (z k * C k j₀) 0 := fun k ↦ by
    have heq :
        (fun t : ℝ ↦ z k * ((C *ᵥ (a + t • (Pi.single j₀ (1 : ℝ) : Fin D → ℝ))) k - d k)) =
        fun t : ℝ ↦ z k * ((C *ᵥ a) k - d k) + t * (z k * C k j₀) := funext fun t ↦ by
      simp only [mulVec_add_smul_single]; ring
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z k * C k j₀)).const_add
      (z k * ((C *ᵥ a) k - d k))
  have htot := (hasDerivAt_sum_fin Finset.univ _ _ 0 fun i _ ↦ hsq i).fun_add
    (hasDerivAt_sum_fin Finset.univ _ _ 0 fun k _ ↦ hcon k)
  have h1 : (((2 : ℕ) • (Wᵀ * W)) *ᵥ a) j₀ = ∑ i : Fin N, 2 * (W *ᵥ a) i * W i j₀ := by
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    change 2 * ∑ i : Fin N, Wᵀ j₀ i * (W *ᵥ a) i = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]; ring
  have h2 : (Cᵀ *ᵥ z) j₀ = ∑ k : Fin M, z k * C k j₀ := by
    change ∑ k : Fin M, Cᵀ j₀ k * z k = _
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply, mul_comm]
  have h3 : ((2 : ℕ) • (Wᵀ *ᵥ b)) j₀ = ∑ i : Fin N, 2 * b i * W i j₀ := by
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    change 2 * ∑ i : Fin N, Wᵀ j₀ i * b i = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]; ring
  have hval : (∑ i : Fin N, 2 * (W *ᵥ a - b) i * W i j₀) + ∑ k : Fin M, z k * C k j₀ =
      (((2 : ℕ) • (Wᵀ * W)) *ᵥ a + Cᵀ *ᵥ z - (2 : ℕ) • (Wᵀ *ᵥ b) : Fin D → ℝ) j₀ := by
    have hdiff : ∑ i : Fin N, 2 * (W *ᵥ a - b) i * W i j₀ =
        (∑ i : Fin N, 2 * (W *ᵥ a) i * W i j₀) - ∑ i : Fin N, 2 * b i * W i j₀ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.sub_apply]; ring
    rw [Pi.sub_apply, Pi.add_apply, h1, h2, h3, hdiff]; ring
  simpa only [kktLagrangian_def, hval] using htot

/-- Coordinate partial derivative `∂_{z_{k₀}} ℱ(a, z)` at `(a, z)`. -/
theorem hasDerivAt_kktLagrangian_z {N M D : ℕ} (W : Matrix (Fin N) (Fin D) ℝ)
    (C : Matrix (Fin M) (Fin D) ℝ) (b : Fin N → ℝ) (d : Fin M → ℝ)
    (a : Fin D → ℝ) (z : Fin M → ℝ) (k₀ : Fin M) :
    HasDerivAt (fun t : ℝ ↦ kktLagrangian W C b d a (z + t • Pi.single k₀ (1 : ℝ)))
      ((C *ᵥ a - d) k₀) 0 := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ ∑ i : Fin N, (W *ᵥ a - b) i ^ 2) 0 0 :=
    hasDerivAt_const _ _
  have h2 : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin M,
      (z + t • (Pi.single k₀ (1 : ℝ) : Fin M → ℝ)) k * ((C *ᵥ a) k - d k))
      ((C *ᵥ a - d) k₀) 0 := by
    have heq : (fun t : ℝ ↦ ∑ k : Fin M,
          (z + t • (Pi.single k₀ (1 : ℝ) : Fin M → ℝ)) k * ((C *ᵥ a) k - d k)) =
        fun t : ℝ ↦ (∑ k : Fin M, z k * ((C *ᵥ a) k - d k)) + t * ((C *ᵥ a) k₀ - d k₀) :=
      funext fun t ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
    rw [heq]
    simpa [Pi.sub_apply] using ((hasDerivAt_id (0 : ℝ)).mul_const ((C *ᵥ a) k₀ - d k₀)).const_add
      (∑ k : Fin M, z k * ((C *ᵥ a) k - d k))
  simpa only [kktLagrangian_def, zero_add] using h1.fun_add h2

/-- Stationarity of all partial derivatives of `ℱ(a, z)` is equivalent to the KKT linear block
system `kktBlockMatrix W C *ᵥ Sum.elim a z = Sum.elim (2 • (Wᵀ *ᵥ b)) d`. -/
theorem kktLagrangian_critical_iff_kktBlockMatrix {N M D : ℕ} (W : Matrix (Fin N) (Fin D) ℝ)
    (C : Matrix (Fin M) (Fin D) ℝ) (b : Fin N → ℝ) (d : Fin M → ℝ)
    (a : Fin D → ℝ) (z : Fin M → ℝ) :
    ((∀ j₀ : Fin D,
        deriv (fun t : ℝ ↦ kktLagrangian W C b d (a + t • Pi.single j₀ (1 : ℝ)) z) 0 = 0) ∧
      (∀ k₀ : Fin M,
        deriv (fun t : ℝ ↦ kktLagrangian W C b d a (z + t • Pi.single k₀ (1 : ℝ))) 0 = 0)) ↔
      kktBlockMatrix W C *ᵥ Sum.elim a z = Sum.elim (2 • (Wᵀ *ᵥ b)) d := by
  have hda : ∀ j₀ : Fin D,
      deriv (fun t : ℝ ↦ kktLagrangian W C b d (a + t • Pi.single j₀ (1 : ℝ)) z) 0 =
        (((2 : ℕ) • (Wᵀ * W)) *ᵥ a + Cᵀ *ᵥ z - (2 : ℕ) • (Wᵀ *ᵥ b) : Fin D → ℝ) j₀ :=
    fun j₀ ↦ (hasDerivAt_kktLagrangian_a W C b d a z j₀).deriv
  have hdz : ∀ k₀ : Fin M,
      deriv (fun t : ℝ ↦ kktLagrangian W C b d a (z + t • Pi.single k₀ (1 : ℝ))) 0 =
        (C *ᵥ a - d) k₀ :=
    fun k₀ ↦ (hasDerivAt_kktLagrangian_z W C b d a z k₀).deriv
  simp_rw [hda, hdz, Pi.sub_apply, sub_eq_zero]
  rw [kktBlockMatrix_def, Matrix.fromBlocks_mulVec]
  constructor
  · rintro ⟨ha, hz⟩
    ext (i | k)
    · exact ha i
    · simpa [Matrix.zero_mulVec] using hz k
  · intro h
    refine ⟨fun i ↦ congrFun h (Sum.inl i), fun k ↦ ?_⟩
    have hk := congrFun h (Sum.inr k)
    simpa [Matrix.zero_mulVec] using hk

/-- Under full column rank of `W` and full row rank of `C`, `(a, z)` is a critical point of the
Lagrangian `ℱ` if and only if `a = kktCoeff W C b d` and `z = kktMultiplier W C b d`. -/
theorem kktLagrangian_critical_iff_kktCoeff {N M D : ℕ} {W : Matrix (Fin N) (Fin D) ℝ}
    {C : Matrix (Fin M) (Fin D) ℝ} (hW : Function.Injective W.mulVec)
    (hC : Function.Surjective C.mulVec) (b : Fin N → ℝ) (d : Fin M → ℝ)
    (a : Fin D → ℝ) (z : Fin M → ℝ) :
    ((∀ j₀ : Fin D,
        deriv (fun t : ℝ ↦ kktLagrangian W C b d (a + t • Pi.single j₀ (1 : ℝ)) z) 0 = 0) ∧
      (∀ k₀ : Fin M,
        deriv (fun t : ℝ ↦ kktLagrangian W C b d a (z + t • Pi.single k₀ (1 : ℝ))) 0 = 0)) ↔
      a = kktCoeff W C b d ∧ z = kktMultiplier W C b d := by
  rw [kktLagrangian_critical_iff_kktBlockMatrix]
  constructor
  · intro h
    have heq := kktBlockMatrix_injective hW hC (h.trans (kktSol_mulVec hW hC b d).symm)
    exact ⟨funext fun i ↦ congrFun heq (Sum.inl i), funext fun k ↦ congrFun heq (Sum.inr k)⟩
  · rintro ⟨rfl, rfl⟩
    have hsol : Sum.elim (kktCoeff W C b d) (kktMultiplier W C b d) = kktSol W C b d := by
      ext (i | k) <;> rfl
    rw [hsol]
    exact kktSol_mulVec hW hC b d

/-! ### 2. Exact Degree-1 and Degree-2 Triangle Quadrature -/

/-- Pullback of `triangleAvg` along `FiniteElement.simplexChart t` onto `refSimplex 2`. -/
theorem triangleAvg_comp_simplexChart (t : Tri2) (f : Vec2 → ℝ) :
    triangleAvg t f =
      triangleAvg (FiniteElement.refSimplex 2) (f ∘ FiniteElement.simplexChart t) := by
  have hvol_ref : ∫ _u in (FiniteElement.refSimplex 2).closedInterior, (1 : ℝ) = 1 / 2 := by
    have h1 := FiniteElement.setIntegral_closedInterior_thinTriangle2D_const_one zero_lt_one
    simp only [one_pow, FiniteElement.thinTriangle2D_one_eq_refTriangle2D] at h1
    rwa [FiniteElement.refSimplex_two_eq_refTriangle2D]
  have harea_ref : triangleArea (FiniteElement.refSimplex 2) = 1 / 2 := by
    rw [triangleArea_def, ← hvol_ref]
    simp [smul_eq_mul]
  have harea_t : triangleArea t =
      |LinearMap.det (FiniteElement.simplexChart t).linear.toLinearMap| * (1 / 2 : ℝ) := by
    have h1 : ∫ _x in t.closedInterior, (1 : ℝ) =
        |LinearMap.det (FiniteElement.simplexChart t).linear.toLinearMap| * (1 / 2 : ℝ) := by
      rw [FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul t (fun _ ↦ 1),
        hvol_ref]
    rw [triangleArea_def, ← h1]
    simp [smul_eq_mul]
  have hdet_ne : |LinearMap.det (FiniteElement.simplexChart t).linear.toLinearMap| ≠ 0 :=
    (FiniteElement.abs_det_simplexChart_pos t).ne'
  rw [triangleAvg_def, triangleAvg_def,
    FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul t f, harea_t, harea_ref]
  change (|LinearMap.det (FiniteElement.simplexChart t).linear.toLinearMap| * (1 / 2 : ℝ))⁻¹ *
      (|LinearMap.det (FiniteElement.simplexChart t).linear.toLinearMap| *
        ∫ u in (FiniteElement.refSimplex 2).closedInterior,
          (f ∘ FiniteElement.simplexChart t) u) =
    (1 / 2 : ℝ)⁻¹ * ∫ u in (FiniteElement.refSimplex 2).closedInterior,
      (f ∘ FiniteElement.simplexChart t) u
  field_simp [hdet_ne]

private noncomputable def refHypotenuseIso (s : ℝ) : Vec2 :=
  WithLp.toLp 2 ![s / Real.sqrt 2, 1 - s / Real.sqrt 2]

private lemma refHypotenuseIso_zero (s : ℝ) : refHypotenuseIso s 0 = s / Real.sqrt 2 := rfl

private lemma refHypotenuseIso_one (s : ℝ) : refHypotenuseIso s 1 = 1 - s / Real.sqrt 2 := rfl

private lemma isometry_refHypotenuseIso : Isometry refHypotenuseIso := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  change Real.sqrt ((refHypotenuseIso s 0 - refHypotenuseIso t 0) ^ 2 +
      (refHypotenuseIso s 1 - refHypotenuseIso t 1) ^ 2) = |s - t|
  rw [refHypotenuseIso_zero, refHypotenuseIso_zero, refHypotenuseIso_one, refHypotenuseIso_one]
  have hsq : ((s / Real.sqrt 2 - t / Real.sqrt 2) ^ 2 +
      ((1 - s / Real.sqrt 2) - (1 - t / Real.sqrt 2)) ^ 2) = (s - t) ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2ne]
    rw [hs2]; ring
  rw [hsq, Real.sqrt_sq_eq_abs]

private lemma simplexFace_refTriangle2D_zero :
    FiniteElement.simplexFace FiniteElement.refTriangle2D 0 =
      refHypotenuseIso '' Set.Icc 0 (Real.sqrt 2) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  ext x; constructor
  · rintro ⟨hx_cl, hx_z⟩
    rw [← FiniteElement.thinTriangle2D_one_eq_refTriangle2D] at hx_cl hx_z
    have hxb := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg
      (FiniteElement.thinTriangle2D zero_lt_one) x).mp hx_cl
    have hx0 := (FiniteElement.barycentricCoord_thinTriangle2D zero_lt_one x).1
    have hx1 := (FiniteElement.barycentricCoord_thinTriangle2D zero_lt_one x).2.1
    have hx2 := (FiniteElement.barycentricCoord_thinTriangle2D zero_lt_one x).2.2
    simp only [inv_one, one_mul] at hx0 hx2
    have hmem0 : 0 ≤ x.ofLp 0 := by rw [← hx1]; exact hxb 1
    have hmem2 : 0 ≤ x.ofLp 1 := by rw [← hx2]; exact hxb 2
    have hsum1 : x.ofLp 0 + x.ofLp 1 = 1 := by
      have hz : 1 - x.ofLp 0 - x.ofLp 1 = 0 := by rw [← hx0]; exact hx_z
      linarith
    refine ⟨x.ofLp 0 * Real.sqrt 2, ⟨mul_nonneg hmem0 hs2.le, ?_⟩, ?_⟩
    · have hle1 : x.ofLp 0 ≤ 1 := by linarith
      simpa [one_mul] using mul_le_mul_of_nonneg_right hle1 hs2.le
    · ext c; fin_cases c
      · change refHypotenuseIso (x.ofLp 0 * Real.sqrt 2) 0 = x.ofLp 0
        rw [refHypotenuseIso_zero, mul_div_cancel_right₀ _ hs2.ne']
      · change refHypotenuseIso (x.ofLp 0 * Real.sqrt 2) 1 = x.ofLp 1
        rw [refHypotenuseIso_one, mul_div_cancel_right₀ _ hs2.ne']; linarith
  · rintro ⟨s, ⟨hs0, hss⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← FiniteElement.thinTriangle2D_one_eq_refTriangle2D,
        FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
      have hdiv_nn : 0 ≤ s / Real.sqrt 2 := div_nonneg hs0 hs2.le
      have hdiv_le : s / Real.sqrt 2 ≤ 1 := (div_le_one hs2).mpr hss
      have hb := FiniteElement.barycentricCoord_thinTriangle2D zero_lt_one (refHypotenuseIso s)
      simp only [inv_one, one_mul] at hb
      intro i; fin_cases i
      · change 0 ≤ FiniteElement.barycentricCoord (FiniteElement.thinTriangle2D zero_lt_one) 0 _
        rw [hb.1, refHypotenuseIso_zero, refHypotenuseIso_one]; ring_nf; exact le_rfl
      · change 0 ≤ FiniteElement.barycentricCoord (FiniteElement.thinTriangle2D zero_lt_one) 1 _
        rw [hb.2.1, refHypotenuseIso_zero]; exact hdiv_nn
      · change 0 ≤ FiniteElement.barycentricCoord (FiniteElement.thinTriangle2D zero_lt_one) 2 _
        rw [hb.2.2, refHypotenuseIso_one]; linarith
    · rw [Set.mem_ofPred_eq, ← FiniteElement.thinTriangle2D_one_eq_refTriangle2D]
      have hb0 := (FiniteElement.barycentricCoord_thinTriangle2D zero_lt_one
        (refHypotenuseIso s)).1
      simp only [inv_one, one_mul] at hb0
      rw [hb0, refHypotenuseIso_zero, refHypotenuseIso_one]; ring

private lemma setIntegral_simplexFace_refTriangle2D_zero {g : Vec2 → ℝ} (_hg : Continuous g) :
    ∫ x in FiniteElement.simplexFace FiniteElement.refTriangle2D 0, g x ∂μHE[2 - 1] =
      ∫ s in (0 : ℝ)..Real.sqrt 2, g (refHypotenuseIso s) := by
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [show (2 - 1 : ℕ) = 1 from rfl, simplexFace_refTriangle2D_zero]
  have hiso := isometry_refHypotenuseIso
  have hmem : MeasurableEmbedding refHypotenuseIso := hiso.isClosedEmbedding.measurableEmbedding
  have hmap : Measure.map refHypotenuseIso (volume : Measure ℝ) =
      (μHE[1] : Measure Vec2).restrict (Set.range refHypotenuseIso) := by
    have hvol : (volume : Measure ℝ) = (μHE[1] : Measure ℝ) := by
      have hdim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      rw [← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    rw [hvol, hiso.map_euclideanHausdorffMeasure]
  have hres : (μHE[1] : Measure Vec2).restrict (refHypotenuseIso '' Set.Icc 0 (Real.sqrt 2)) =
      (Measure.map refHypotenuseIso (volume : Measure ℝ)).restrict
        (refHypotenuseIso '' Set.Icc 0 (Real.sqrt 2)) := by
    rw [hmap, Measure.restrict_restrict (hmem.measurableSet_image.mpr measurableSet_Icc),
      Set.inter_eq_left.mpr (Set.image_subset_range _ _)]
  change ∫ x, g x ∂((μHE[1] : Measure Vec2).restrict
      (refHypotenuseIso '' Set.Icc 0 (Real.sqrt 2))) = _
  rw [hres, hmem.setIntegral_map, hmem.injective.preimage_image,
    intervalIntegral.integral_of_le hs2]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma simplexAltitude_refTriangle2D_zero :
    FiniteElement.simplexAltitude FiniteElement.refTriangle2D 0 = (Real.sqrt 2)⁻¹ := by
  rw [FiniteElement.simplexAltitude_def]
  have hgrad : FiniteElement.affineGrad (FiniteElement.barycentricCoord
      FiniteElement.refTriangle2D 0) = WithLp.toLp 2 ![-1, -1] := by
    have hdiff : ∀ c : Fin 2,
        (FiniteElement.affineGrad (FiniteElement.barycentricCoord
          FiniteElement.refTriangle2D 0)).ofLp c =
          FiniteElement.barycentricCoord FiniteElement.refTriangle2D 0
            (EuclideanSpace.single c (1 : ℝ)) -
            FiniteElement.barycentricCoord FiniteElement.refTriangle2D 0 0 := fun c ↦ by
      have h := FiniteElement.inner_affineGrad_sub
        (FiniteElement.barycentricCoord FiniteElement.refTriangle2D 0) 0
        (EuclideanSpace.single c (1 : ℝ))
      rw [sub_zero, EuclideanSpace.inner_single_right] at h
      simpa only [one_mul, RCLike.conj_to_real] using h
    ext c
    rw [hdiff c, ← FiniteElement.thinTriangle2D_one_eq_refTriangle2D,
      (FiniteElement.barycentricCoord_thinTriangle2D zero_lt_one _).1,
      (FiniteElement.barycentricCoord_thinTriangle2D zero_lt_one _).1]
    fin_cases c <;> simp
  rw [hgrad, EuclideanSpace.norm_eq]
  congr 1; simp [Fin.sum_univ_two]; norm_num

private lemma refTriangle2D_euler_rad {p : Vec2 → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_cont : Continuous p) :
    ∫ x in FiniteElement.refTriangle2D.closedInterior,
        (2 * p x ^ 2 + 2 * p x * fderiv ℝ p x x) =
      (Real.sqrt 2)⁻¹ * ∫ s in (0 : ℝ)..Real.sqrt 2, p (refHypotenuseIso s) ^ 2 := by
  have h := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq
    FiniteElement.refTriangle2D 0 hp
  have hpt0 : FiniteElement.refTriangle2D.points 0 = 0 := by
    rw [← FiniteElement.refSimplex_two_eq_refTriangle2D, FiniteElement.refSimplex_points_zero]
  simp_rw [hpt0, sub_zero] at h
  have hface := setIntegral_simplexFace_refTriangle2D_zero (hp_cont.pow 2)
  dsimp only [Pi.pow_apply] at hface
  rw [simplexAltitude_refTriangle2D_zero, hface] at h
  simpa using h.symm

private lemma intervalIntegral_quad_sqrt2 (a b c : ℝ) :
    ∫ s in (0 : ℝ)..Real.sqrt 2, (a + b * s + c * s ^ 2) =
      a * Real.sqrt 2 + b + c * (2 * Real.sqrt 2 / 3) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_cu : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2_sq]
  let F : ℝ → ℝ := fun s ↦ a * s + (b / 2) * s ^ 2 + (c / 3) * s ^ 3
  have hderiv : ∀ s ∈ Set.uIcc 0 (Real.sqrt 2),
      HasDerivAt F (a + b * s + c * s ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a s := by simpa using (hasDerivAt_id s).const_mul a
    have h2 : HasDerivAt (fun t : ℝ ↦ (b / 2) * t ^ 2) (b * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (b / 2) using 1
      norm_num; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ (c / 3) * t ^ 3) (c * s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).const_mul (c / 3) using 1
      norm_num; ring
    exact (h1.fun_add h2).fun_add h3
  have hint : IntervalIntegrable (fun s : ℝ ↦ a + b * s + c * s ^ 2) volume 0 (Real.sqrt 2) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [hs2_sq, hs2_cu]
  ring

private lemma refTriangle2D_integral_moments :
    (∫ _x in FiniteElement.refTriangle2D.closedInterior, (1 : ℝ) = 1 / 2) ∧
    (∫ x in FiniteElement.refTriangle2D.closedInterior, x 0 ^ 2 = 1 / 12) ∧
    (∫ x in FiniteElement.refTriangle2D.closedInterior, x 1 ^ 2 = 1 / 12) ∧
    (∫ x in FiniteElement.refTriangle2D.closedInterior, (x 0 + x 1) ^ 2 = 1 / 4) ∧
    (∫ x in FiniteElement.refTriangle2D.closedInterior, x 0 * x 1 = 1 / 24) ∧
    (∫ x in FiniteElement.refTriangle2D.closedInterior, x 0 = 1 / 6) ∧
    (∫ x in FiniteElement.refTriangle2D.closedInterior, x 1 = 1 / 6) := by
  let S := FiniteElement.refTriangle2D.closedInterior
  have hcomp : IsCompact S := FiniteElement.isCompact_closedInterior _
  have hvol : ∫ _x in S, (1 : ℝ) = 1 / 2 := by
    have h1 := FiniteElement.setIntegral_closedInterior_thinTriangle2D_const_one zero_lt_one
    simpa [S, FiniteElement.thinTriangle2D_one_eq_refTriangle2D] using h1
  have hc0 : Continuous (fun x : Vec2 ↦ x 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hc1 : Continuous (fun x : Vec2 ↦ x 1) :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hint_c0 : IntegrableOn (fun x : Vec2 ↦ x 0) S volume :=
    hc0.continuousOn.integrableOn_compact hcomp
  have hint_c1 : IntegrableOn (fun x : Vec2 ↦ x 1) S volume :=
    hc1.continuousOn.integrableOn_compact hcomp
  have hint_c0sq : IntegrableOn (fun x : Vec2 ↦ x 0 ^ 2) S volume :=
    (hc0.pow 2).continuousOn.integrableOn_compact hcomp
  have hint_c1sq : IntegrableOn (fun x : Vec2 ↦ x 1 ^ 2) S volume :=
    (hc1.pow 2).continuousOn.integrableOn_compact hcomp
  have hint_1 : IntegrableOn (fun _ : Vec2 ↦ (1 : ℝ)) S volume :=
    integrableOn_const hcomp.measure_lt_top.ne
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let P0 : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let P1 : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hL0 : ContDiff ℝ 1 (fun x : Vec2 ↦ x 0) := P0.contDiff
  have hL1 : ContDiff ℝ 1 (fun x : Vec2 ↦ x 1) := P1.contDiff
  have hL01 : ContDiff ℝ 1 (fun x : Vec2 ↦ x 0 + x 1) := hL0.add hL1
  have hL10 : ContDiff ℝ 1 (fun x : Vec2 ↦ 1 + x 0) := contDiff_const.add hL0
  have hL11 : ContDiff ℝ 1 (fun x : Vec2 ↦ 1 + x 1) := contDiff_const.add hL1
  have hfd0 : ∀ x : Vec2, fderiv ℝ (fun y : Vec2 ↦ y 0) x x = x 0 := fun x ↦
    P0.hasFDerivAt.fderiv ▸ rfl
  have hfd1 : ∀ x : Vec2, fderiv ℝ (fun y : Vec2 ↦ y 1) x x = x 1 := fun x ↦
    P1.hasFDerivAt.fderiv ▸ rfl
  have hfd01 : ∀ x : Vec2, fderiv ℝ (fun y : Vec2 ↦ y 0 + y 1) x x = x 0 + x 1 := fun x ↦
    (P0 + P1).hasFDerivAt.fderiv ▸ rfl
  have hfd10 : ∀ x : Vec2, fderiv ℝ (fun y : Vec2 ↦ 1 + y 0) x x = x 0 := fun x ↦ by
    have h := (hasFDerivAt_const (1 : ℝ) x).fun_add P0.hasFDerivAt
    change HasFDerivAt (fun y : Vec2 ↦ 1 + y 0) (0 + P0) x at h
    rw [zero_add] at h
    rw [h.fderiv]; rfl
  have hfd11 : ∀ x : Vec2, fderiv ℝ (fun y : Vec2 ↦ 1 + y 1) x x = x 1 := fun x ↦ by
    have h := (hasFDerivAt_const (1 : ℝ) x).fun_add P1.hasFDerivAt
    change HasFDerivAt (fun y : Vec2 ↦ 1 + y 1) (0 + P1) x at h
    rw [zero_add] at h
    rw [h.fderiv]; rfl
  have hx0sq : ∫ x in S, x 0 ^ 2 = 1 / 12 := by
    have hr := refTriangle2D_euler_rad hL0 hc0
    have hlhs : ∫ x in S, (2 * x 0 ^ 2 + 2 * x 0 * fderiv ℝ (fun y : Vec2 ↦ y 0) x x) =
        4 * ∫ x in S, x 0 ^ 2 := by
      simp_rw [hfd0, show ∀ x : Vec2, 2 * x 0 ^ 2 + 2 * x 0 * x 0 = 4 * x 0 ^ 2 from fun _ ↦
        by ring, integral_const_mul]
    have hrhs : ∫ s in (0 : ℝ)..Real.sqrt 2, (refHypotenuseIso s 0) ^ 2 = Real.sqrt 2 / 3 := by
      have heq : (fun s : ℝ ↦ (refHypotenuseIso s 0) ^ 2) =
          fun s : ℝ ↦ 0 + 0 * s + (1 / 2 : ℝ) * s ^ 2 := funext fun s ↦ by
        rw [refHypotenuseIso_zero, div_pow, hs2_sq]; ring
      rw [heq, intervalIntegral_quad_sqrt2]; ring
    rw [hlhs, hrhs] at hr
    have hmul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 / 3) = 1 / 3 := by field_simp [hs2]
    linarith
  have hx1sq : ∫ x in S, x 1 ^ 2 = 1 / 12 := by
    have hr := refTriangle2D_euler_rad hL1 hc1
    have hlhs : ∫ x in S, (2 * x 1 ^ 2 + 2 * x 1 * fderiv ℝ (fun y : Vec2 ↦ y 1) x x) =
        4 * ∫ x in S, x 1 ^ 2 := by
      simp_rw [hfd1, show ∀ x : Vec2, 2 * x 1 ^ 2 + 2 * x 1 * x 1 = 4 * x 1 ^ 2 from fun _ ↦
        by ring, integral_const_mul]
    have hrhs : ∫ s in (0 : ℝ)..Real.sqrt 2, (refHypotenuseIso s 1) ^ 2 = Real.sqrt 2 / 3 := by
      have heq : (fun s : ℝ ↦ (refHypotenuseIso s 1) ^ 2) =
          fun s : ℝ ↦ 1 + (-(2 / Real.sqrt 2)) * s + (1 / 2) * s ^ 2 := funext fun s ↦ by
        rw [refHypotenuseIso_one, show (1 - s / Real.sqrt 2) ^ 2 =
          1 - 2 * (s / Real.sqrt 2) + (s / Real.sqrt 2) ^ 2 by ring, div_pow, hs2_sq]; ring
      rw [heq, intervalIntegral_quad_sqrt2]
      field_simp [hs2]; rw [hs2_sq]; ring
    rw [hlhs, hrhs] at hr
    have hmul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 / 3) = 1 / 3 := by field_simp [hs2]
    linarith
  have hx01sq : ∫ x in S, (x 0 + x 1) ^ 2 = 1 / 4 := by
    have hr := refTriangle2D_euler_rad hL01 (hc0.add hc1)
    have hlhs : ∫ x in S, (2 * (x 0 + x 1) ^ 2 +
          2 * (x 0 + x 1) * fderiv ℝ (fun y : Vec2 ↦ y 0 + y 1) x x) =
        4 * ∫ x in S, (x 0 + x 1) ^ 2 := by
      simp_rw [hfd01, show ∀ x : Vec2, 2 * (x 0 + x 1) ^ 2 + 2 * (x 0 + x 1) * (x 0 + x 1) =
        4 * (x 0 + x 1) ^ 2 from fun _ ↦ by ring, integral_const_mul]
    have hrhs : ∫ s in (0 : ℝ)..Real.sqrt 2,
        (refHypotenuseIso s 0 + refHypotenuseIso s 1) ^ 2 = Real.sqrt 2 := by
      have heq : (fun s : ℝ ↦ (refHypotenuseIso s 0 + refHypotenuseIso s 1) ^ 2) = fun _ ↦ 1 :=
        funext fun s ↦ by rw [refHypotenuseIso_zero, refHypotenuseIso_one]; ring
      rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [hlhs, hrhs] at hr
    have hmul : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ hs2
    linarith
  have hx01 : ∫ x in S, x 0 * x 1 = 1 / 24 := by
    have hcomb : (fun x : Vec2 ↦ x 0 * x 1) =
        fun x : Vec2 ↦ (1 / 2 : ℝ) * ((x 0 + x 1) ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) :=
      funext fun x ↦ by ring
    have hc01 : Continuous (fun x : Vec2 ↦ (x 0 + x 1) ^ 2) := by fun_prop
    have hc01sq : IntegrableOn (fun x : Vec2 ↦ (x 0 + x 1) ^ 2) S volume :=
      hc01.continuousOn.integrableOn_compact hcomp
    have hsub := integral_sub hc01sq (hint_c0sq.add hint_c1sq)
    have hadd := integral_add hint_c0sq hint_c1sq
    simp only [Pi.add_apply] at hsub hadd
    rw [hcomb, integral_const_mul]
    erw [hsub, hadd]
    rw [hx01sq, hx0sq, hx1sq]
    norm_num
  have hx0 : ∫ x in S, x 0 = 1 / 6 := by
    have hr := refTriangle2D_euler_rad hL10 (continuous_const.add hc0)
    have hadd1 := integral_add (hint_1.const_mul 2)
      ((hint_c0.const_mul 6).add (hint_c0sq.const_mul 4))
    have hadd2 := integral_add (hint_c0.const_mul 6) (hint_c0sq.const_mul 4)
    simp only [Pi.add_apply] at hadd1 hadd2
    have hlhs : ∫ x in S, (2 * (1 + x 0) ^ 2 +
          2 * (1 + x 0) * fderiv ℝ (fun y : Vec2 ↦ 1 + y 0) x x) =
        2 * (∫ _x in S, (1 : ℝ)) + (6 * (∫ x in S, x 0) + 4 * (∫ x in S, x 0 ^ 2)) := by
      simp_rw [hfd10, show ∀ x : Vec2, 2 * (1 + x 0) ^ 2 + 2 * (1 + x 0) * x 0 =
        2 * (1 : ℝ) + (6 * x 0 + 4 * x 0 ^ 2) from fun _ ↦ by ring]
      erw [hadd1, hadd2]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have hrhs : ∫ s in (0 : ℝ)..Real.sqrt 2, (1 + refHypotenuseIso s 0) ^ 2 =
        7 * Real.sqrt 2 / 3 := by
      have heq : (fun s : ℝ ↦ (1 + refHypotenuseIso s 0) ^ 2) =
          fun s : ℝ ↦ 1 + (2 / Real.sqrt 2) * s + (1 / 2) * s ^ 2 := funext fun s ↦ by
        rw [refHypotenuseIso_zero, show (1 + s / Real.sqrt 2) ^ 2 =
          1 + 2 * (s / Real.sqrt 2) + (s / Real.sqrt 2) ^ 2 by ring, div_pow, hs2_sq]; ring
      rw [heq, intervalIntegral_quad_sqrt2]
      field_simp [hs2]; rw [hs2_sq]; ring
    rw [hlhs, hvol, hx0sq, hrhs] at hr
    have hmul : (Real.sqrt 2)⁻¹ * (7 * Real.sqrt 2 / 3) = 7 / 3 := by field_simp [hs2]
    linarith
  have hx1 : ∫ x in S, x 1 = 1 / 6 := by
    have hr := refTriangle2D_euler_rad hL11 (continuous_const.add hc1)
    have hadd1 := integral_add (hint_1.const_mul 2)
      ((hint_c1.const_mul 6).add (hint_c1sq.const_mul 4))
    have hadd2 := integral_add (hint_c1.const_mul 6) (hint_c1sq.const_mul 4)
    simp only [Pi.add_apply] at hadd1 hadd2
    have hlhs : ∫ x in S, (2 * (1 + x 1) ^ 2 +
          2 * (1 + x 1) * fderiv ℝ (fun y : Vec2 ↦ 1 + y 1) x x) =
        2 * (∫ _x in S, (1 : ℝ)) + (6 * (∫ x in S, x 1) + 4 * (∫ x in S, x 1 ^ 2)) := by
      simp_rw [hfd11, show ∀ x : Vec2, 2 * (1 + x 1) ^ 2 + 2 * (1 + x 1) * x 1 =
        2 * (1 : ℝ) + (6 * x 1 + 4 * x 1 ^ 2) from fun _ ↦ by ring]
      erw [hadd1, hadd2]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have hrhs : ∫ s in (0 : ℝ)..Real.sqrt 2, (1 + refHypotenuseIso s 1) ^ 2 =
        7 * Real.sqrt 2 / 3 := by
      have heq : (fun s : ℝ ↦ (1 + refHypotenuseIso s 1) ^ 2) =
          fun s : ℝ ↦ 4 + (-(4 / Real.sqrt 2)) * s + (1 / 2) * s ^ 2 := funext fun s ↦ by
        rw [refHypotenuseIso_one, show (1 + (1 - s / Real.sqrt 2)) ^ 2 =
          4 - 4 * (s / Real.sqrt 2) + (s / Real.sqrt 2) ^ 2 by ring, div_pow, hs2_sq]; ring
      rw [heq, intervalIntegral_quad_sqrt2]
      field_simp [hs2]; rw [hs2_sq]; ring
    rw [hlhs, hvol, hx1sq, hrhs] at hr
    have hmul : (Real.sqrt 2)⁻¹ * (7 * Real.sqrt 2 / 3) = 7 / 3 := by field_simp [hs2]
    linarith
  exact ⟨hvol, hx0sq, hx1sq, hx01sq, hx01, hx0, hx1⟩

private lemma triangleAvg_refSimplex_quadForm (c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ : ℝ) :
    let q : Vec2 → ℝ := fun u ↦
      c₀₀ + c₁₀ * u 0 + c₀₁ * u 1 + c₂₀ * u 0 ^ 2 + c₁₁ * (u 0 * u 1) + c₀₂ * u 1 ^ 2
    triangleAvg (FiniteElement.refSimplex 2) q =
      (q (vec2 (1 / 2) 0) + q (vec2 0 (1 / 2)) + q (vec2 (1 / 2) (1 / 2))) / 3 := by
  intro q
  obtain ⟨hvol, hx0sq, hx1sq, _, hx01, hx0, hx1⟩ := refTriangle2D_integral_moments
  let S := FiniteElement.refTriangle2D.closedInterior
  have hcomp : IsCompact S := FiniteElement.isCompact_closedInterior _
  have hc0 : Continuous (fun x : Vec2 ↦ x 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hc1 : Continuous (fun x : Vec2 ↦ x 1) :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hi1 : IntegrableOn (fun _ : Vec2 ↦ (1 : ℝ)) S volume :=
    integrableOn_const hcomp.measure_lt_top.ne
  have hi0 : IntegrableOn (fun x : Vec2 ↦ x 0) S volume :=
    hc0.continuousOn.integrableOn_compact hcomp
  have hi1c : IntegrableOn (fun x : Vec2 ↦ x 1) S volume :=
    hc1.continuousOn.integrableOn_compact hcomp
  have hi0sq : IntegrableOn (fun x : Vec2 ↦ x 0 ^ 2) S volume :=
    (hc0.pow 2).continuousOn.integrableOn_compact hcomp
  have hi01 : IntegrableOn (fun x : Vec2 ↦ x 0 * x 1) S volume :=
    (hc0.mul hc1).continuousOn.integrableOn_compact hcomp
  have hi1sq : IntegrableOn (fun x : Vec2 ↦ x 1 ^ 2) S volume :=
    (hc1.pow 2).continuousOn.integrableOn_compact hcomp
  have harea : triangleArea FiniteElement.refTriangle2D = 1 / 2 := by
    rw [triangleArea_def, ← hvol]; simp [smul_eq_mul]
  rw [FiniteElement.refSimplex_two_eq_refTriangle2D, triangleAvg_def, harea]
  have hsplit : ∫ x in S, q x =
      c₀₀ * (∫ _x in S, (1 : ℝ)) + c₁₀ * (∫ x in S, x 0) + c₀₁ * (∫ x in S, x 1) +
      c₂₀ * (∫ x in S, x 0 ^ 2) + c₁₁ * (∫ x in S, x 0 * x 1) + c₀₂ * (∫ x in S, x 1 ^ 2) := by
    dsimp only [q]
    have hadd1 := integral_add ((hi1.const_mul c₀₀).add (hi0.const_mul c₁₀) |>.add
      (hi1c.const_mul c₀₁) |>.add (hi0sq.const_mul c₂₀) |>.add (hi01.const_mul c₁₁))
      (hi1sq.const_mul c₀₂)
    have hadd2 := integral_add ((hi1.const_mul c₀₀).add (hi0.const_mul c₁₀) |>.add
      (hi1c.const_mul c₀₁) |>.add (hi0sq.const_mul c₂₀)) (hi01.const_mul c₁₁)
    have hadd3 := integral_add ((hi1.const_mul c₀₀).add (hi0.const_mul c₁₀) |>.add
      (hi1c.const_mul c₀₁)) (hi0sq.const_mul c₂₀)
    have hadd4 := integral_add ((hi1.const_mul c₀₀).add (hi0.const_mul c₁₀)) (hi1c.const_mul c₀₁)
    have hadd5 := integral_add (hi1.const_mul c₀₀) (hi0.const_mul c₁₀)
    have hfun : (fun x : Vec2 ↦ c₀₀ + c₁₀ * x 0 + c₀₁ * x 1 + c₂₀ * x 0 ^ 2 +
        c₁₁ * (x 0 * x 1) + c₀₂ * x 1 ^ 2) =
        fun x : Vec2 ↦ c₀₀ * (1 : ℝ) + c₁₀ * x 0 + c₀₁ * x 1 + c₂₀ * x 0 ^ 2 +
          c₁₁ * (x 0 * x 1) + c₀₂ * x 1 ^ 2 := funext fun x ↦ by ring
    change ∫ x in S, (fun x : Vec2 ↦ c₀₀ + c₁₀ * x 0 + c₀₁ * x 1 + c₂₀ * x 0 ^ 2 +
        c₁₁ * (x 0 * x 1) + c₀₂ * x 1 ^ 2) x = _
    rw [hfun]
    erw [hadd1, hadd2, hadd3, hadd4, hadd5]
    simp only [integral_const_mul]
  rw [hsplit, hvol, hx0, hx1, hx0sq, hx01, hx1sq]
  dsimp only [q]
  simp only [vec2_zero, vec2_one]
  ring

private lemma mem_restrictTotalDegree_two_decomp {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2) :
    ∃ c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ : ℝ, ∀ x : Vec2,
      evalVec2 p x =
        c₀₀ + c₁₀ * x 0 + c₀₁ * x 1 + c₂₀ * x 0 ^ 2 + c₁₁ * (x 0 * x 1) + c₀₂ * x 1 ^ 2 := by
  have hp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 p).mp hp
  have hsum := p.as_sum
  have hex : ∀ m ∈ p.support, ∃ c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ : ℝ, ∀ x : Vec2,
      evalVec2 (MvPolynomial.monomial m (p.coeff m)) x =
        c₀₀ + c₁₀ * x 0 + c₀₁ * x 1 + c₂₀ * x 0 ^ 2 + c₁₁ * (x 0 * x 1) + c₀₂ * x 1 ^ 2 := by
    intro m hm
    have hm_deg : m 0 + m 1 ≤ 2 := by
      have hd := (MvPolynomial.le_totalDegree hm).trans hp_deg
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
    have hev : ∀ x : Vec2, evalVec2 (MvPolynomial.monomial m (p.coeff m)) x =
        p.coeff m * (x 0 ^ m 0 * x 1 ^ m 1) := fun x ↦ by
      simp [evalVec2_def, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
    rcases h0 : m 0 with _ | _ | _ | _ <;> rcases h1 : m 1 with _ | _ | _ | _ <;> try omega
    · exact ⟨p.coeff m, 0, 0, 0, 0, 0, fun x ↦ by rw [hev]; simp [h0, h1]⟩
    · exact ⟨0, 0, p.coeff m, 0, 0, 0, fun x ↦ by rw [hev]; simp [h0, h1]⟩
    · exact ⟨0, 0, 0, 0, 0, p.coeff m, fun x ↦ by rw [hev]; simp [h0, h1]⟩
    · exact ⟨0, p.coeff m, 0, 0, 0, 0, fun x ↦ by rw [hev]; simp [h0, h1]⟩
    · exact ⟨0, 0, 0, 0, p.coeff m, 0, fun x ↦ by rw [hev]; simp [h0, h1]⟩
    · exact ⟨0, 0, 0, p.coeff m, 0, 0, fun x ↦ by rw [hev]; simp [h0, h1]⟩
  have hind : ∀ s : Finset (Fin 2 →₀ ℕ),
      (∀ m ∈ s, ∃ c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ : ℝ, ∀ x : Vec2,
        evalVec2 (MvPolynomial.monomial m (p.coeff m)) x =
          c₀₀ + c₁₀ * x 0 + c₀₁ * x 1 + c₂₀ * x 0 ^ 2 + c₁₁ * (x 0 * x 1) + c₀₂ * x 1 ^ 2) →
      ∃ c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ : ℝ, ∀ x : Vec2,
        evalVec2 (∑ m ∈ s, MvPolynomial.monomial m (p.coeff m)) x =
          c₀₀ + c₁₀ * x 0 + c₀₁ * x 1 + c₂₀ * x 0 ^ 2 + c₁₁ * (x 0 * x 1) + c₀₂ * x 1 ^ 2 := by
    intro s hs; induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, 0, 0, 0, 0, fun _ ↦ by simp⟩
    | insert a s ha ih =>
        obtain ⟨a00, a10, a01, a20, a11, a02, ha_eq⟩ := hs a (Finset.mem_insert_self _ _)
        obtain ⟨b00, b10, b01, b20, b11, b02, hb_eq⟩ :=
          ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
        exact ⟨a00 + b00, a10 + b10, a01 + b01, a20 + b20, a11 + b11, a02 + b02, fun x ↦ by
          rw [Finset.sum_insert ha, evalVec2_add, ha_eq x, hb_eq x]; ring⟩
  obtain ⟨c₀₀, c₁₀, c₀₁, c₂₀, c₁₁, c₀₂, heq⟩ := hind p.support hex
  exact ⟨c₀₀, c₁₀, c₀₁, c₂₀, c₁₁, c₀₂, fun x ↦ by conv_lhs => rw [hsum]; exact heq x⟩

/-- **Exact degree-2 edge-midpoint quadrature on any planar triangle**: for every `p ∈ ℙ_2(ℝ²)`
and every triangle `t : Tri2`, `triangleAvg t (evalVec2 p)` equals the average of `p` at the three
edge midpoints `(t.points 0 + t.points 1)/2`, `(t.points 1 + t.points 2)/2`, and
`(t.points 2 + t.points 0)/2`. -/
theorem triangleAvg_evalVec2_eq_edgeMidpoint (t : Tri2) {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2) :
    triangleAvg t (evalVec2 p) =
      (evalVec2 p ((2 : ℝ)⁻¹ • (t.points 0 + t.points 1)) +
        evalVec2 p ((2 : ℝ)⁻¹ • (t.points 1 + t.points 2)) +
        evalVec2 p ((2 : ℝ)⁻¹ • (t.points 2 + t.points 0))) / 3 := by
  obtain ⟨c₀₀, c₁₀, c₀₁, c₂₀, c₁₁, c₀₂, hp_eq⟩ := mem_restrictTotalDegree_two_decomp hp
  let A := FiniteElement.simplexChart t
  have href0 : (0 : Vec2) = (FiniteElement.refSimplex 2).points 0 :=
    (FiniteElement.refSimplex_points_zero 2).symm
  have href1 : vec2 1 0 = (FiniteElement.refSimplex 2).points 1 := by
    ext c; change _ = ((FiniteElement.refSimplex 2).points (Fin.succ 0)) c
    rw [FiniteElement.refSimplex_points_succ]; fin_cases c <;> simp
  have href2 : vec2 0 1 = (FiniteElement.refSimplex 2).points 2 := by
    ext c; change _ = ((FiniteElement.refSimplex 2).points (Fin.succ 1)) c
    rw [FiniteElement.refSimplex_points_succ]; fin_cases c <;> simp
  let v0 := t.points 0
  let e0 := t.points 1 - t.points 0
  let e1 := t.points 2 - t.points 0
  have hA_eq : ∀ u : Vec2, A u = v0 + u 0 • e0 + u 1 • e1 := fun u ↦ by
    have hlin_sub : ∀ x y : Vec2, A x - A y = A.linear (x - y) := fun x y ↦ by
      have h := A.toAffineMap.linear_apply_vsub x y
      exact h.symm
    have hA0 : A 0 = v0 := by
      dsimp only [A, v0]; rw [href0, FiniteElement.simplexChart_apply_vertex]
    have hAe0 : A.linear (vec2 1 0) = e0 := by
      have h := hlin_sub (vec2 1 0) 0
      rw [sub_zero, hA0, show A (vec2 1 0) = t.points 1 from by
        dsimp only [A]; rw [href1, FiniteElement.simplexChart_apply_vertex]] at h
      exact h.symm
    have hAe1 : A.linear (vec2 0 1) = e1 := by
      have h := hlin_sub (vec2 0 1) 0
      rw [sub_zero, hA0, show A (vec2 0 1) = t.points 2 from by
        dsimp only [A]; rw [href2, FiniteElement.simplexChart_apply_vertex]] at h
      exact h.symm
    have hu : u = u 0 • vec2 1 0 + u 1 • vec2 0 1 := vec2_ext (by simp) (by simp)
    have hsub := hlin_sub u 0
    rw [sub_zero, hA0] at hsub
    calc
      A u = v0 + (A u - v0) := by abel
      _ = v0 + A.linear u := by rw [hsub]
      _ = v0 + A.linear (u 0 • vec2 1 0 + u 1 • vec2 0 1) := by conv_lhs => rw [hu]
      _ = v0 + u 0 • e0 + u 1 • e1 := by rw [map_add, map_smul, map_smul, hAe0, hAe1]; abel
  let d00 :=
    c₀₀ + c₁₀ * v0 0 + c₀₁ * v0 1 + c₂₀ * v0 0 ^ 2 + c₁₁ * (v0 0 * v0 1) + c₀₂ * v0 1 ^ 2
  let d10 := c₁₀ * e0 0 + c₀₁ * e0 1 + 2 * c₂₀ * v0 0 * e0 0 +
    c₁₁ * (v0 0 * e0 1 + e0 0 * v0 1) + 2 * c₀₂ * v0 1 * e0 1
  let d01 := c₁₀ * e1 0 + c₀₁ * e1 1 + 2 * c₂₀ * v0 0 * e1 0 +
    c₁₁ * (v0 0 * e1 1 + e1 0 * v0 1) + 2 * c₀₂ * v0 1 * e1 1
  let d20 := c₂₀ * e0 0 ^ 2 + c₁₁ * (e0 0 * e0 1) + c₀₂ * e0 1 ^ 2
  let d11 := 2 * c₂₀ * e0 0 * e1 0 + c₁₁ * (e0 0 * e1 1 + e1 0 * e0 1) + 2 * c₀₂ * e0 1 * e1 1
  let d02 := c₂₀ * e1 0 ^ 2 + c₁₁ * (e1 0 * e1 1) + c₀₂ * e1 1 ^ 2
  have hpoly : (evalVec2 p ∘ A) = fun u : Vec2 ↦
      d00 + d10 * u 0 + d01 * u 1 + d20 * u 0 ^ 2 + d11 * (u 0 * u 1) + d02 * u 1 ^ 2 := by
    ext u
    change evalVec2 p (A u) = _
    rw [hA_eq u, hp_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d00, d10, d01, d20, d11, d02]
    ring
  rw [triangleAvg_comp_simplexChart, hpoly, triangleAvg_refSimplex_quadForm]
  have hm01 : A (vec2 (1 / 2) 0) = (2 : ℝ)⁻¹ • (t.points 0 + t.points 1) := by
    rw [hA_eq]; ext c
    simp only [v0, e0, vec2_zero, vec2_one, zero_smul, add_zero, one_div, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hm02 : A (vec2 0 (1 / 2)) = (2 : ℝ)⁻¹ • (t.points 2 + t.points 0) := by
    rw [hA_eq]; ext c
    simp only [v0, e1, vec2_zero, vec2_one, zero_smul, add_zero, one_div, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hm12 : A (vec2 (1 / 2) (1 / 2)) = (2 : ℝ)⁻¹ • (t.points 1 + t.points 2) := by
    rw [hA_eq]; ext c
    simp only [v0, e0, e1, vec2_zero, vec2_one, one_div, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]; ring
  have hq_ev : ∀ u : Vec2, evalVec2 p (A u) =
      d00 + d10 * u 0 + d01 * u 1 + d20 * u 0 ^ 2 + d11 * (u 0 * u 1) + d02 * u 1 ^ 2 :=
    fun u ↦ congrFun hpoly u
  dsimp only
  rw [← hq_ev, ← hq_ev, ← hq_ev, hm01, hm02, hm12]; ring

/-- **Exact degree-1 barycenter quadrature on any planar triangle**: for every `p ∈ ℙ_1(ℝ²)` and
every triangle `t : Tri2`, `triangleAvg t (evalVec2 p) =
evalVec2 p (FiniteElement.simplexBarycenter t)`. -/
theorem triangleAvg_evalVec2_eq_barycenter (t : Tri2) {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) :
    triangleAvg t (evalVec2 p) = evalVec2 p (FiniteElement.simplexBarycenter t) := by
  have hp2 : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 p).mpr
      (((MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 p).mp hp).trans (by omega))
  rw [triangleAvg_evalVec2_eq_edgeMidpoint t hp2]
  have hp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 p).mp hp
  have hlin : ∃ c₀ c₁ c₂ : ℝ, ∀ x : Vec2, evalVec2 p x = c₀ + c₁ * x 0 + c₂ * x 1 := by
    have hex : ∀ m ∈ p.support, ∃ c₀ c₁ c₂ : ℝ, ∀ x : Vec2,
        evalVec2 (MvPolynomial.monomial m (p.coeff m)) x = c₀ + c₁ * x 0 + c₂ * x 1 := by
      intro m hm
      have hm_deg : m 0 + m 1 ≤ 1 := by
        have hd := (MvPolynomial.le_totalDegree hm).trans hp_deg
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
      have hev : ∀ x : Vec2, evalVec2 (MvPolynomial.monomial m (p.coeff m)) x =
          p.coeff m * (x 0 ^ m 0 * x 1 ^ m 1) := fun x ↦ by
        simp [evalVec2_def, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
      rcases h0 : m 0 with _ | _ | _ <;> rcases h1 : m 1 with _ | _ | _ <;> try omega
      · exact ⟨p.coeff m, 0, 0, fun x ↦ by rw [hev]; simp [h0, h1]⟩
      · exact ⟨0, 0, p.coeff m, fun x ↦ by rw [hev]; simp [h0, h1]⟩
      · exact ⟨0, p.coeff m, 0, fun x ↦ by rw [hev]; simp [h0, h1]⟩
    have hind : ∀ s : Finset (Fin 2 →₀ ℕ),
        (∀ m ∈ s, ∃ c₀ c₁ c₂ : ℝ, ∀ x : Vec2,
          evalVec2 (MvPolynomial.monomial m (p.coeff m)) x = c₀ + c₁ * x 0 + c₂ * x 1) →
        ∃ c₀ c₁ c₂ : ℝ, ∀ x : Vec2,
          evalVec2 (∑ m ∈ s, MvPolynomial.monomial m (p.coeff m)) x =
            c₀ + c₁ * x 0 + c₂ * x 1 := by
      intro s hs; induction s using Finset.induction_on with
      | empty => exact ⟨0, 0, 0, fun _ ↦ by simp⟩
      | insert a s ha ih =>
          obtain ⟨a0, a1, a2, ha_eq⟩ := hs a (Finset.mem_insert_self _ _)
          obtain ⟨b0, b1, b2, hb_eq⟩ := ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
          exact ⟨a0 + b0, a1 + b1, a2 + b2, fun x ↦ by
            rw [Finset.sum_insert ha, evalVec2_add, ha_eq x, hb_eq x]; ring⟩
    obtain ⟨c₀, c₁, c₂, heq⟩ := hind p.support hex
    exact ⟨c₀, c₁, c₂, fun x ↦ by conv_lhs => rw [p.as_sum]; exact heq x⟩
  obtain ⟨c₀, c₁, c₂, hpc⟩ := hlin
  rw [hpc, hpc, hpc, hpc, FiniteElement.simplexBarycenter_eq_sum]
  simp only [Nat.cast_ofNat, PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  ring

/-! ### 3. Fekete Triangles, Existence, `\eqref{eq:LebFek}`, and `m = 1` Non-Attainment -/

/-- Change-of-basis factorization of the generalized Vandermonde matrix: if `B₁, B₂` are bases
of `ℙ_m(ℝ²)` and `T k j = B₁.repr (B₂ j) k`, then `V_{B₂}(t) = V_{B₁}(t) * T` with
`IsUnit T.det`. -/
theorem generalizedVandermonde_changeOfBasis {m : ℕ}
    (B₁ B₂ : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (t : Fin (paduaDim m) → Tri2) :
    let T : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ :=
      Matrix.of fun k j ↦ B₁.repr (B₂ j) k
    IsUnit T.det ∧
      generalizedVandermonde (fun j ↦ (B₂ j).1) t =
        generalizedVandermonde (fun k ↦ (B₁ k).1) t * T := by
  intro T
  let T' : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ :=
    Matrix.of fun j r ↦ B₂.repr (B₁ r) j
  have hTT' : T * T' = 1 := by
    ext k r
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ j : Fin (paduaDim m), (B₁.repr (B₂ j) k) * (B₂.repr (B₁ r) j) =
        (B₁.coord k) (∑ j : Fin (paduaDim m), B₂.repr (B₁ r) j • B₂ j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
    change ∑ j : Fin (paduaDim m), B₁.repr (B₂ j) k * B₂.repr (B₁ r) j = _
    rw [hsum, B₂.sum_repr (B₁ r), Module.Basis.coord_apply, B₁.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  have hdet : IsUnit T.det :=
    isUnit_iff_exists_inv.mpr ⟨T'.det, by rw [← Matrix.det_mul, hTT', Matrix.det_one]⟩
  refine ⟨hdet, ?_⟩
  ext i j
  rw [generalizedVandermonde_apply, Matrix.mul_apply]
  have hB₂ : (B₂ j).1 = ∑ k : Fin (paduaDim m), T k j • (B₁ k).1 := by
    simpa only [T, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (B₁.sum_repr (B₂ j)).symm
  rw [hB₂, ← histopolationFunctional_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, histopolationFunctional_apply, generalizedVandermonde_apply,
    mul_comm]

theorem abs_det_generalizedVandermonde_changeOfBasis {m : ℕ}
    (B₁ B₂ : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (t : Fin (paduaDim m) → Tri2) :
    let T : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ :=
      Matrix.of fun k j ↦ B₁.repr (B₂ j) k
    0 < |T.det| ∧
      |(generalizedVandermonde (fun j ↦ (B₂ j).1) t).det| =
        |T.det| * |(generalizedVandermonde (fun k ↦ (B₁ k).1) t).det| := by
  intro T
  obtain ⟨hT, hV⟩ := generalizedVandermonde_changeOfBasis B₁ B₂ t
  refine ⟨abs_pos.mpr hT.ne_zero, ?_⟩
  rw [hV, Matrix.det_mul, abs_mul, mul_comm]

/-- A triangle family `t ∈ 𝒮` is a Fekete family on `𝒮` if it is histopolation-unisolvent for
`ℙ_m(ℝ²)` and maximizes `|det V(s)|` over all `s ∈ 𝒮`. -/
@[expose] def IsFeketeTrianglesOn {m : ℕ} (𝒮 : Set (Fin (paduaDim m) → Tri2))
    (t : Fin (paduaDim m) → Tri2) : Prop :=
  t ∈ 𝒮 ∧ IsHistopolationUnisolvent m t ∧
    ∃ B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m),
      ∀ s ∈ 𝒮,
        |(generalizedVandermonde (fun j ↦ (B j).1) s).det| ≤
          |(generalizedVandermonde (fun j ↦ (B j).1) t).det|

/-- Continuous Fekete triangles in `Ω`: Fekete maximizers over all families of `paduaDim m`
nondegenerate triangles supported inside `Ω`. -/
@[expose] def IsFeketeTriangles (Ω : Set Vec2) (m : ℕ)
    (t : Fin (paduaDim m) → Tri2) : Prop :=
  IsFeketeTrianglesOn {s : Fin (paduaDim m) → Tri2 | ∀ i, (s i).closedInterior ⊆ Ω} t

theorem isFeketeTrianglesOn_iff_forall_basis {m : ℕ} {𝒮 : Set (Fin (paduaDim m) → Tri2)}
    {t : Fin (paduaDim m) → Tri2} :
    IsFeketeTrianglesOn 𝒮 t ↔
      t ∈ 𝒮 ∧ IsHistopolationUnisolvent m t ∧
        ∀ B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m),
          ∀ s ∈ 𝒮,
            |(generalizedVandermonde (fun j ↦ (B j).1) s).det| ≤
              |(generalizedVandermonde (fun j ↦ (B j).1) t).det| := by
  constructor
  · rintro ⟨ht, huni, B₀, hmax⟩
    refine ⟨ht, huni, fun B s hs ↦ ?_⟩
    obtain ⟨hT, hs_eq⟩ := abs_det_generalizedVandermonde_changeOfBasis B₀ B s
    obtain ⟨_, ht_eq⟩ := abs_det_generalizedVandermonde_changeOfBasis B₀ B t
    rw [hs_eq, ht_eq]
    exact mul_le_mul_of_nonneg_left (hmax s hs) hT.le
  · rintro ⟨ht, huni, hmax⟩
    let B₀ := (Module.finBasis ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)).reindex
      (finCongr (finrank_restrictTotalDegree_eq_paduaDim m))
    exact ⟨ht, huni, B₀, hmax B₀⟩

theorem isFeketeTrianglesOn_of_exists_isUnisolvent {m : ℕ} {𝒮 : Set (Fin (paduaDim m) → Tri2)}
    {t : Fin (paduaDim m) → Tri2} (ht : t ∈ 𝒮)
    (hs_uni : ∃ s ∈ 𝒮, IsHistopolationUnisolvent m s)
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (hmax : ∀ s ∈ 𝒮,
      |(generalizedVandermonde (fun j ↦ (B j).1) s).det| ≤
        |(generalizedVandermonde (fun j ↦ (B j).1) t).det|) :
    IsFeketeTrianglesOn 𝒮 t := by
  obtain ⟨s₀, hs₀, huni₀⟩ := hs_uni
  have hdet₀ : (generalizedVandermonde (fun j ↦ (B j).1) s₀).det ≠ 0 :=
    (isHistopolationUnisolvent_iff_det_ne_zero_generalizedVandermonde B s₀).mp huni₀
  have hpos : 0 < |(generalizedVandermonde (fun j ↦ (B j).1) t).det| :=
    lt_of_lt_of_le (abs_pos.mpr hdet₀) (hmax s₀ hs₀)
  have huni_t : IsHistopolationUnisolvent m t :=
    (isHistopolationUnisolvent_iff_det_ne_zero_generalizedVandermonde B t).mpr (abs_pos.mp hpos)
  exact ⟨ht, huni_t, B, hmax⟩

/-- Discrete Fekete existence: if `t : Fin N → Tri2` has full-column-rank collocation matrix on
`ℙ_m(ℝ²)`, then there exists an injective selection `ι : Fin (paduaDim m) ↪ Fin N` maximizing
`|det V|` over all selections `Fin (paduaDim m) → Fin N`. -/
theorem exists_discrete_isFeketeTrianglesOn {m N : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (t : Fin N → Tri2)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec) :
    ∃ ι : Fin (paduaDim m) ↪ Fin N,
      IsFeketeTrianglesOn (Set.range fun κ : Fin (paduaDim m) → Fin N ↦ t ∘ κ) (t ∘ ι) := by
  classical
  let W := collocationMatrix (fun j ↦ (B j).1) t
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have heq : (fun _ : Fin (paduaDim m) ↦ (0 : ℝ)) = fun _ ↦ 1 :=
      hW (funext fun i ↦ Fin.elim0 i)
    exact zero_ne_one (congrFun heq ⟨0, paduaDim_pos m⟩)
  have : Nonempty (Fin (paduaDim m) → Fin N) := ⟨fun _ ↦ ⟨0, hN_pos⟩⟩
  have hW_rank : W.rank = Fintype.card (Fin (paduaDim m)) :=
    (Matrix.rank_eq_card_iff_mulVec_injective W).mpr hW
  obtain ⟨ι₀, hι₀_det⟩ := Matrix.exists_row_submatrix_isUnit_det_of_col_rank_eq (A := W)
    (T := id) (by simpa using hW_rank)
  have hι₀_uni : IsHistopolationUnisolvent m (t ∘ ι₀) := by
    rw [isHistopolationUnisolvent_iff_isUnit_generalizedVandermonde B (t ∘ ι₀)]
    have hsub : generalizedVandermonde (fun j ↦ (B j).1) (t ∘ ι₀) = W.submatrix ι₀ id := by
      ext i j; simp [W]
    rwa [hsub]
  obtain ⟨κ, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (paduaDim m) → Fin N))
    (fun κ ↦ |(generalizedVandermonde (fun j ↦ (B j).1) (t ∘ κ)).det|) Finset.univ_nonempty
  have hfek : IsFeketeTrianglesOn (Set.range fun κ : Fin (paduaDim m) → Fin N ↦ t ∘ κ) (t ∘ κ) :=
    isFeketeTrianglesOn_of_exists_isUnisolvent ⟨κ, rfl⟩ ⟨t ∘ ι₀, ⟨ι₀, rfl⟩, hι₀_uni⟩ B
      (by rintro _ ⟨κ', rfl⟩; exact hmax κ' (Finset.mem_univ _))
  have hκ_inj : Function.Injective κ := by
    intro a b hab
    by_contra hne
    have hdet0 : (generalizedVandermonde (fun j ↦ (B j).1) (t ∘ κ)).det = 0 := by
      refine Matrix.det_zero_of_row_eq hne (funext fun j ↦ ?_)
      simp [generalizedVandermonde_apply, hab]
    have hdet_ne :=
      (isHistopolationUnisolvent_iff_det_ne_zero_generalizedVandermonde B (t ∘ κ)).mp hfek.2.1
    exact hdet_ne hdet0
  exact ⟨⟨κ, hκ_inj⟩, hfek⟩

/-- Any planar domain containing a single nondegenerate triangle `t₀` admits a
histopolation-unisolvent family of `paduaDim m` disjoint small triangles inside
`t₀.closedInterior`. -/
theorem exists_isHistopolationUnisolvent_of_triangle (m : ℕ) (t₀ : Tri2) :
    ∃ s : Fin (paduaDim m) → Tri2,
      (∀ i : Fin (paduaDim m), (s i).closedInterior ⊆ t₀.closedInterior) ∧
        IsHistopolationUnisolvent m s := by
  classical
  have hopen : IsOpen (interior t₀.closedInterior) := isOpen_interior
  obtain ⟨c, hc⟩ := FiniteElement.nonempty_interior_closedInterior t₀
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen c hc
  let eL := (Fintype.equivFinOfCardEq
    (by rw [MvPolynomial.card_principalLattice, add_comm 2 m, Nat.choose_symm_add,
      Nat.choose_two_right, paduaDim_def, show m + 2 - 1 = m + 1 by omega, Nat.mul_comm] :
      Fintype.card (MvPolynomial.PrincipalLattice 2 m) = paduaDim m)).symm
  let scale : ℝ := r / 4
  have hscale_pos : 0 < scale := by positivity
  let X : Fin (paduaDim m) → Vec2 := fun i ↦
    c + scale • WithLp.toLp 2 (MvPolynomial.refSimplexNode (eL i))
  have hX_ball : ∀ i : Fin (paduaDim m), X i ∈ Metric.ball c (r / 2) := fun i ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : X i - c = scale • WithLp.toLp 2 (MvPolynomial.refSimplexNode (eL i)) := by
      simp [X]
    rw [hsub, norm_smul, Real.norm_of_nonneg hscale_pos.le]
    have hnorm_le : ‖WithLp.toLp 2 (MvPolynomial.refSimplexNode (eL i))‖ ≤ Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0_nn : 0 ≤ MvPolynomial.refSimplexNode (eL i) 0 :=
        MvPolynomial.refSimplexNode_nonneg _ 0
      have h1_nn : 0 ≤ MvPolynomial.refSimplexNode (eL i) 1 :=
        MvPolynomial.refSimplexNode_nonneg _ 1
      have hsum :
          MvPolynomial.refSimplexNode (eL i) 0 + MvPolynomial.refSimplexNode (eL i) 1 ≤ 1 := by
        simpa [Fin.sum_univ_two] using MvPolynomial.sum_refSimplexNode_le_one (eL i)
      have hsq : MvPolynomial.refSimplexNode (eL i) 0 ^ 2 +
          MvPolynomial.refSimplexNode (eL i) 1 ^ 2 ≤ 2 := by nlinarith
      exact Real.sqrt_le_sqrt hsq
    have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    calc
      scale * ‖WithLp.toLp 2 (MvPolynomial.refSimplexNode (eL i))‖
          ≤ (r / 4) * Real.sqrt 2 := mul_le_mul_of_nonneg_left hnorm_le hscale_pos.le
      _ < (r / 4) * 2 := mul_lt_mul_of_pos_left hs2_lt hscale_pos
      _ = r / 2 := by ring
  have hX_uni : (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).IsUnisolvent
      (fun i : Fin (paduaDim m) ↦ MvPolynomial.leval (fun k ↦ X i k)) := by
    have hdim : Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) =
        Fintype.card (Fin (paduaDim m)) := by
      rw [finrank_restrictTotalDegree_eq_paduaDim, Fintype.card_fin]
    rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim]
    intro p hp hzero
    let ainv : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      fun k ↦ MvPolynomial.C (scale⁻¹) * (MvPolynomial.X k - MvPolynomial.C (c k))
    let g : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      fun k ↦ MvPolynomial.C (c k) + MvPolynomial.C scale * MvPolynomial.X k
    let q : MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval g p
    have hq_mem : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
      refine MvPolynomial.aeval_mem_restrictTotalDegree (fun k ↦ ?_) hp
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    have hq_zero : ∀ α : MvPolynomial.PrincipalLattice 2 m,
        MvPolynomial.leval (MvPolynomial.refSimplexNode α) q = 0 := fun α ↦ by
      have heval_comp : (MvPolynomial.eval (MvPolynomial.refSimplexNode α)).comp
          (MvPolynomial.aeval g).toRingHom =
          MvPolynomial.eval (fun k : Fin 2 ↦ X (eL.symm α) k) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro k
          simp [g, X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [MvPolynomial.leval_apply]
      have h1 := RingHom.congr_fun heval_comp p
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
        h1.trans (hzero (eL.symm α))
    have hq0 : q = 0 :=
      (MvPolynomial.isUnisolvent_restrictTotalDegree_refSimplexNode 2 m).eq_of_forall_apply_eq
        hq_mem (Submodule.zero_mem _) hq_zero
    have hp_back : p = MvPolynomial.aeval ainv q := by
      have hcomp : (MvPolynomial.aeval ainv).comp (MvPolynomial.aeval g) =
          AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
        apply MvPolynomial.algHom_ext
        intro k
        simp only [AlgHom.comp_apply, AlgHom.id_apply, ainv, g, map_add, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
        have hsc : MvPolynomial.C scale⁻¹ * MvPolynomial.C scale =
            (1 : MvPolynomial (Fin 2) ℝ) := by
          rw [← map_mul, inv_mul_cancel₀ hscale_pos.ne', map_one]
        calc
          MvPolynomial.C (c k) + MvPolynomial.C scale *
              (MvPolynomial.C scale⁻¹ * (MvPolynomial.X k - MvPolynomial.C (c k)))
              = MvPolynomial.C (c k) +
                  (MvPolynomial.C scale⁻¹ * MvPolynomial.C scale) *
                    (MvPolynomial.X k - MvPolynomial.C (c k)) := by ring
          _ = MvPolynomial.X k := by rw [hsc, one_mul]; ring
      exact (AlgHom.congr_fun hcomp p).symm
    rw [hp_back, hq0, map_zero]
  let B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) :=
    (Module.finBasis ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)).reindex
      (finCongr (finrank_restrictTotalDegree_eq_paduaDim m))
  let V₀ : (Fin (paduaDim m) → Fin (paduaDim m) → ℝ) :=
    fun i j ↦ evalVec2 (B j).1 (X i)
  have hV₀_unit : IsUnit (Matrix.of V₀).det := by
    let T := (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m).nodalEvalMap
      fun i ↦ MvPolynomial.leval (fun k ↦ X i k)
    have hcomp : T.comp B.equivFun.symm.toLinearMap = Matrix.toLin' (Matrix.of V₀) := by
      refine LinearMap.ext fun c ↦ funext fun i ↦ ?_
      simp [V₀, T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B.equivFun_symm_apply,
        evalVec2_eq_leval, mul_comm]
    have hbij : Function.Bijective (Matrix.toLin' (Matrix.of V₀)) := by
      rw [← hcomp]; exact hX_uni.comp B.equivFun.symm.bijective
    let e := LinearEquiv.ofBijective (Matrix.toLin' (Matrix.of V₀)) hbij
    let W := LinearMap.toMatrix' e.symm.toLinearMap
    have hW : W.mulVecLin = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
    have hWV : W * Matrix.of V₀ = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_mul, hW, ← Matrix.toLin'_apply',
        Matrix.toLin'_apply' 1, Matrix.mulVecLin_one]
      refine LinearMap.ext fun c ↦ ?_; simpa [e] using e.symm_apply_apply c
    exact isUnit_iff_exists_inv.mpr
      ⟨W.det, by rw [mul_comm, ← Matrix.det_mul, hWV, Matrix.det_one]⟩
  have hcont_det : Continuous (fun M : Fin (paduaDim m) → Fin (paduaDim m) → ℝ ↦
      (Matrix.of M).det) := by
    have hcont_of : Continuous (fun M : Fin (paduaDim m) → Fin (paduaDim m) → ℝ ↦
        Matrix.of M) := continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply j).comp (continuous_apply i)
    exact hcont_of.matrix_det
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp
    (hcont_det.continuousAt (x := V₀)) |(Matrix.of V₀).det|
    (abs_pos.mpr hV₀_unit.ne_zero)
  have hδ_i : ∀ i : Fin (paduaDim m), ∃ δ > 0, δ ≤ r / 2 ∧
      ∀ j : Fin (paduaDim m), ∀ y ∈ Metric.ball (X i) δ,
        |evalVec2 (B j).1 y - evalVec2 (B j).1 (X i)| < η := fun i ↦ by
    have hj : ∀ j : Fin (paduaDim m), ∃ δj > 0, ∀ y ∈ Metric.ball (X i) δj,
        |evalVec2 (B j).1 y - evalVec2 (B j).1 (X i)| < η := fun j ↦ by
      simpa [Real.dist_eq] using Metric.continuousAt_iff.mp
        ((continuous_evalVec2 (B j).1).continuousAt (x := X i)) η hη_pos
    choose δj hδj_pos hδj_bd using hj
    let δ := min (r / 2) ((Finset.univ : Finset (Fin (paduaDim m))).inf'
      ⟨⟨0, paduaDim_pos m⟩, Finset.mem_univ _⟩ δj)
    refine ⟨δ, lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hδj_pos j),
      min_le_left _ _, fun j y hy ↦ hδj_bd j y ?_⟩
    exact Metric.ball_subset_ball
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))) hy
  choose δ hδ_pos hδ_le hδ_bd using hδ_i
  have hs_i : ∀ i : Fin (paduaDim m), ∃ s : Tri2,
      s.closedInterior ⊆ t₀.closedInterior ∧ s.closedInterior ⊆ Metric.ball (X i) (δ i) :=
    fun i ↦ by
      have hXi_mem : X i ∈ t₀.closedInterior :=
        interior_subset (hr_ball (Metric.ball_subset_ball (by linarith) (hX_ball i)))
      obtain ⟨s, hs_sub, hs_ball⟩ := exists_subtriangle_subset_ball_of_mem_closedInterior
        t₀ hXi_mem (hδ_pos i)
      exact ⟨s, hs_sub, hs_ball⟩
  choose s hs_sub hs_ball using hs_i
  refine ⟨s, hs_sub, ?_⟩
  rw [isHistopolationUnisolvent_iff_det_ne_zero_generalizedVandermonde B]
  let V : Fin (paduaDim m) → Fin (paduaDim m) → ℝ :=
    fun i j ↦ generalizedVandermonde (fun j ↦ (B j).1) s i j
  have hdist : dist V V₀ < η := by
    rw [dist_pi_lt_iff hη_pos]; intro i
    rw [dist_pi_lt_iff hη_pos]; intro j
    rw [Real.dist_eq]
    change |triangleAvg (s i) (evalVec2 (B j).1) - evalVec2 (B j).1 (X i)| < η
    have hcomp_s := FiniteElement.isCompact_closedInterior (s i)
    have hsub_eq : triangleAvg (s i) (evalVec2 (B j).1) - evalVec2 (B j).1 (X i) =
        triangleAvg (s i) (fun y ↦ evalVec2 (B j).1 y - evalVec2 (B j).1 (X i)) := by
      have hadd := triangleAvg_add (s i)
        ((continuous_evalVec2 _).continuousOn.integrableOn_compact hcomp_s)
        (integrableOn_const hcomp_s.measure_lt_top.ne)
        (f := evalVec2 (B j).1) (g := fun _ ↦ -evalVec2 (B j).1 (X i))
      rw [triangleAvg_const] at hadd
      simpa [sub_eq_add_neg] using hadd.symm
    have hg_cont : ContinuousOn (fun y : Vec2 ↦ evalVec2 (B j).1 y - evalVec2 (B j).1 (X i))
        (s i).closedInterior :=
      ((continuous_evalVec2 (B j).1).sub continuous_const).continuousOn
    obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_closedInterior_triangleAvg_eq (s i) hg_cont
    rw [hsub_eq, ← hy_eq]
    exact hδ_bd i j y (hs_ball i hy_mem)
  have hdet_dist := hη_ball hdist
  have hV_eq : Matrix.of V = generalizedVandermonde (fun j ↦ (B j).1) s := rfl
  rw [Real.dist_eq, hV_eq] at hdet_dist
  intro h0
  rw [h0, zero_sub, abs_neg] at hdet_dist
  exact (lt_irrefl _) hdet_dist

/-- Cramer–Lagrange entrywise bound: if `t` maximizes `|det V_B|` over a set `𝒮` containing
`Function.update t i s`, then `|μ_s(ℓ_{t_i})| ≤ 1`. -/
theorem abs_triangleAvg_histopolationLagrangeBasis_le_one {m : ℕ}
    {𝒮 : Set (Fin (paduaDim m) → Tri2)} {t : Fin (paduaDim m) → Tri2}
    (hfek : IsFeketeTrianglesOn 𝒮 t) (i : Fin (paduaDim m)) (s : Tri2)
    (hs_upd : Function.update t i s ∈ 𝒮) :
    |triangleAvg s (evalVec2 (histopolationLagrangeBasis hfek.2.1 i).1)| ≤ 1 := by
  obtain ⟨B, hmax⟩ := hfek.2.2
  let V := generalizedVandermonde (fun j ↦ (B j).1) t
  have hdet_unit : IsUnit V.det :=
    (isHistopolationUnisolvent_iff_isUnit_generalizedVandermonde B t).mp hfek.2.1
  let A : Matrix (Unit ⊕ Fin (paduaDim m)) (Fin (paduaDim m)) ℝ := Matrix.of fun r j ↦
    match r with
    | Sum.inl () => triangleAvg s (evalVec2 (B j).1)
    | Sum.inr k => V k j
  have hsub_V : A.submatrix Sum.inr id = V := by ext k j; rfl
  have hcramer := Matrix.submatrix_mul_inv_apply (A := A) (S := Sum.inr) (T := id)
    (by rw [hsub_V]; exact hdet_unit) (Sum.inl ()) i
  have hlhs : (A.submatrix id id * (A.submatrix Sum.inr id)⁻¹) (Sum.inl ()) i =
      triangleAvg s (evalVec2 (histopolationLagrangeBasis hfek.2.1 i).1) := by
    rw [histopolationLagrangeBasis_eq_sum_inv_generalizedVandermonde B hfek.2.1 i,
      ← histopolationFunctional_apply, map_sum, Matrix.mul_apply, hsub_V]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, histopolationFunctional_apply]
    change triangleAvg s (evalVec2 (B k).1) * V⁻¹ k i =
      V⁻¹ k i * triangleAvg s (evalVec2 (B k).1)
    ring
  have hupd_eq : A.submatrix (Function.update Sum.inr i (Sum.inl ())) id =
      generalizedVandermonde (fun j ↦ (B j).1) (Function.update t i s) := by
    ext r j
    by_cases hri : r = i
    · subst hri; simp [A]
    · simp [A, V, hri]
  rw [hlhs, hupd_eq, hsub_V] at hcramer
  rw [hcramer, abs_div, div_le_one (abs_pos.mpr hdet_unit.ne_zero)]
  exact hmax (Function.update t i s) hs_upd

/-- Fekete Lebesgue bound (average-supremum form): if `IsFeketeTriangles Ω m t` and `Ω` contains at
least one triangle, then `histopolationLebesgueSupTri Ω m t huni ≤ paduaDim m`. -/
theorem histopolationLebesgueSupTri_le_paduaDim_of_isFeketeTriangles {Ω : Set Vec2} {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (hfek : IsFeketeTriangles Ω m t)
    (hΩ_tri : ∃ s₀ : Tri2, s₀.closedInterior ⊆ Ω) :
    histopolationLebesgueSupTri Ω m t hfek.2.1 ≤ (paduaDim m : ℝ) := by
  obtain ⟨s₀, hs₀⟩ := hΩ_tri
  have hne : {r : ℝ | ∃ s : Tri2, s.closedInterior ⊆ Ω ∧ r = ∑ i : Fin (paduaDim m),
      |triangleAvg s (evalVec2 (histopolationLagrangeBasis hfek.2.1 i).1)|}.Nonempty :=
    ⟨_, ⟨s₀, hs₀, rfl⟩⟩
  rw [histopolationLebesgueSupTri_def]
  refine csSup_le hne ?_
  rintro _ ⟨s, hs, rfl⟩
  calc
    ∑ i : Fin (paduaDim m),
          |triangleAvg s (evalVec2 (histopolationLagrangeBasis hfek.2.1 i).1)|
        ≤ ∑ _i : Fin (paduaDim m), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ abs_triangleAvg_histopolationLagrangeBasis_le_one hfek i s
            fun k ↦ by
              by_cases hki : k = i
              · subst hki; simpa using hs
              · simpa [hki] using hfek.1 k
    _ = (paduaDim m : ℝ) := by simp

/-- Fekete Lebesgue bound (pointwise and operator-norm form): if `IsFeketeTriangles Ω m t` and `Ω`
admits a planar triangulation `𝒯`, then `histopolationLebesgueConst Ω m t huni ≤ dim(ℙ_m(ℝ²))`. -/
theorem histopolationLebesgueConst_le_paduaDim_of_isFeketeTriangles {Ω : Set Vec2} {N : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hΩn : Ω.Nonempty) {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (hfek : IsFeketeTriangles Ω m t) :
    histopolationLebesgueConst Ω m t hfek.2.1 ≤ (paduaDim m : ℝ) := by
  obtain ⟨⟨_, hmem⟩⟩ := hΩn.to_subtype
  obtain ⟨i₀, _⟩ := 𝒯.exists_mem_cell hmem
  rw [← histopolationLebesgueSupTri_eq_const_of_triangulation 𝒯 hΩn hfek.2.1]
  exact histopolationLebesgueSupTri_le_paduaDim_of_isFeketeTriangles hfek
    ⟨𝒯.cells i₀, 𝒯.closedInterior_subset i₀⟩

/-- Exact degree-1 Vandermonde determinant in terms of triangle barycenters for basis
`1, X₀, X₁`. -/
private lemma det_generalizedVandermonde_deg_one (B : Module.Basis (Fin 3) ℝ
    (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1))
    (hB0 : (B 0).1 = 1) (hB1 : (B 1).1 = MvPolynomial.X 0) (hB2 : (B 2).1 = MvPolynomial.X 1)
    (t : Fin 3 → Tri2) :
    (generalizedVandermonde (fun j : Fin 3 ↦ (B j).1) t).det =
      let g := fun i : Fin 3 ↦ FiniteElement.simplexBarycenter (t i)
      ((g 1 0 - g 0 0) * (g 2 1 - g 0 1) - (g 2 0 - g 0 0) * (g 1 1 - g 0 1)) := by
  have hrow : ∀ i : Fin 3,
      generalizedVandermonde (fun j : Fin 3 ↦ (B j).1) t i 0 = 1 ∧
      generalizedVandermonde (fun j : Fin 3 ↦ (B j).1) t i 1 =
        FiniteElement.simplexBarycenter (t i) 0 ∧
      generalizedVandermonde (fun j : Fin 3 ↦ (B j).1) t i 2 =
        FiniteElement.simplexBarycenter (t i) 1 := fun i ↦
    ⟨by rw [generalizedVandermonde_apply, triangleAvg_evalVec2_eq_barycenter (t i) (B 0).2, hB0,
          evalVec2_one],
     by rw [generalizedVandermonde_apply, triangleAvg_evalVec2_eq_barycenter (t i) (B 1).2, hB1,
          evalVec2_X],
     by rw [generalizedVandermonde_apply, triangleAvg_evalVec2_eq_barycenter (t i) (B 2).2, hB2,
          evalVec2_X]⟩
  rw [Matrix.det_fin_three, (hrow 0).1, (hrow 0).2.1, (hrow 0).2.2, (hrow 1).1, (hrow 1).2.1,
    (hrow 1).2.2, (hrow 2).1, (hrow 2).2.1, (hrow 2).2.2]; ring

private lemma abs_barycenter_coord_lt_one_of_subset_paduaSquare (t : Tri2)
    (ht : t.closedInterior ⊆ paduaSquare) (c : Fin 2) :
    |FiniteElement.simplexBarycenter t c| < 1 := by
  have hmem : ∀ j : Fin 3, -1 ≤ t.points j c ∧ t.points j c ≤ 1 := fun j ↦ by
    have hj := (mem_paduaSquare_iff.mp (ht (t.point_mem_closedInterior j)))
    fin_cases c <;> [exact hj.1; exact hj.2]
  have hnot_all_eq : ¬ (t.points 0 c = t.points 1 c ∧ t.points 1 c = t.points 2 c) := by
    rintro ⟨h01, h12⟩
    have hc : ∀ j : Fin 3, t.points j c = t.points 0 c := fun j ↦ by
      fin_cases j <;> [rfl; exact h01.symm; exact (h01.trans h12).symm]
    let d : Fin 2 := if c = 0 then 1 else 0
    have hv : ∀ j : Fin 3, (t.points j -ᵥ t.points 0) c = 0 := fun j ↦ by
      rw [vsub_eq_sub, PiLp.sub_apply, hc j, sub_self]
    have hind := (affineIndependent_iff_linearIndependent_vsub ℝ t.points 0).mp t.independent
    rw [Fintype.linearIndependent_iff] at hind
    let i1 : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
    let i2 : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
    let w : {j : Fin 3 // j ≠ 0} → ℝ := fun j ↦
      if j.1 = 1 then (t.points 2 -ᵥ t.points 0) d else -(t.points 1 -ᵥ t.points 0) d
    have hsum : ∑ j : {j : Fin 3 // j ≠ 0}, w j • (t.points j -ᵥ t.points 0) = 0 := by
      have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) = {i1, i2} := by
        ext ⟨j, hj⟩; fin_cases j <;> simp [i1, i2] at hj ⊢
      rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)]; ext k
      by_cases hkc : k = c
      · subst hkc
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        have h10 : (t.points ↑i1 -ᵥ t.points 0).ofLp k = 0 := hv 1
        have h20 : (t.points ↑i2 -ᵥ t.points 0).ofLp k = 0 := hv 2
        rw [h10, h20]; ring
      · have hkd : k = d := by fin_cases c <;> fin_cases k <;> simp_all [d]
        subst hkd; simp [w, i1, i2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hw0 := hind w hsum
    have h1 : (t.points 2 -ᵥ t.points 0) d = 0 := by simpa [w, i1] using hw0 i1
    have h2 : (t.points 1 -ᵥ t.points 0) d = 0 := by
      have h' := hw0 i2; dsimp only [w, i2] at h'; exact neg_eq_zero.mp h'
    have h12_eq : t.points 1 = t.points 2 := by
      ext k; by_cases hkc : k = c
      · subst hkc; exact h12
      · have hkd : k = d := by fin_cases c <;> fin_cases k <;> simp_all [d]
        subst hkd; exact (sub_eq_zero.mp h2).trans (sub_eq_zero.mp h1).symm
    exact t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2) h12_eq
  rw [FiniteElement.simplexBarycenter_eq_sum]
  simp only [Nat.cast_ofNat, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [abs_lt]; constructor
  · by_contra hle; push Not at hle; rw [Fin.sum_univ_three] at hle
    exact hnot_all_eq ⟨by linarith [(hmem 0).1, (hmem 1).1, (hmem 2).1],
      by linarith [(hmem 0).1, (hmem 1).1, (hmem 2).1]⟩
  · by_contra hle; push Not at hle; rw [Fin.sum_univ_three] at hle
    exact hnot_all_eq ⟨by linarith [(hmem 0).2, (hmem 1).2, (hmem 2).2],
      by linarith [(hmem 0).2, (hmem 1).2, (hmem 2).2]⟩

private lemma abs_det_three_points_lt_four {p : Fin 3 → Vec2}
    (hp : ∀ i : Fin 3, ∀ c : Fin 2, |p i c| < 1) :
    |(p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 2 0 - p 0 0) * (p 1 1 - p 0 1)| < 4 := by
  have hord : ∀ (a b c : Fin 3), p a 0 ≤ p b 0 → p b 0 ≤ p c 0 →
      |(p a 0 - p c 0) * (p b 1 - p c 1) - (p b 0 - p c 0) * (p a 1 - p c 1)| < 4 :=
    fun a b c hab hbc ↦ by
      have hrew : |(p a 0 - p c 0) * (p b 1 - p c 1) - (p b 0 - p c 0) * (p a 1 - p c 1)| =
          |(p b 0 - p a 0) * (p c 1 - p b 1) - (p c 0 - p b 0) * (p b 1 - p a 1)| := by
        congr 1; ring
      have ha1 := abs_lt.mp (hp a 1); have hb1 := abs_lt.mp (hp b 1)
      have hc1 := abs_lt.mp (hp c 1)
      have ha0 := abs_lt.mp (hp a 0); have hc0 := abs_lt.mp (hp c 0)
      have hcb1 : |p c 1 - p b 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have hba1 : |p b 1 - p a 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have h1 : 0 ≤ p b 0 - p a 0 := sub_nonneg.mpr hab
      have h2 : 0 ≤ p c 0 - p b 0 := sub_nonneg.mpr hbc
      rw [hrew]
      calc
        |(p b 0 - p a 0) * (p c 1 - p b 1) - (p c 0 - p b 0) * (p b 1 - p a 1)|
            ≤ (p b 0 - p a 0) * |p c 1 - p b 1| + (p c 0 - p b 0) * |p b 1 - p a 1| := by
              refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
              · rw [abs_mul, abs_of_nonneg (by assumption)]
        _ ≤ (p b 0 - p a 0) * 2 + (p c 0 - p b 0) * 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hcb1 h1) (mul_le_mul_of_nonneg_left hba1 h2)
        _ = 2 * (p c 0 - p a 0) := by ring
        _ < 4 := by linarith
  rcases le_total (p 0 0) (p 1 0) with h01 | h10 <;>
    rcases le_total (p 1 0) (p 2 0) with h12 | h21 <;>
    rcases le_total (p 0 0) (p 2 0) with h02 | h20
  · exact (hord 0 1 2 h01 h12).trans_eq' (by congr 1; ring)
  · exact (hord 0 1 2 h01 h12).trans_eq' (by congr 1; ring)
  · exact (hord 0 2 1 h02 h21).trans_eq' (by rw [← abs_neg]; congr 1; ring)
  · exact (hord 2 0 1 h20 h01).trans_eq' (by congr 1; ring)
  · exact (hord 1 0 2 h10 h02).trans_eq' (by rw [← abs_neg]; congr 1; ring)
  · exact hord 1 2 0 h12 h20
  · exact (hord 0 2 1 h02 h21).trans_eq' (by rw [← abs_neg]; congr 1; ring)
  · exact (hord 2 1 0 h21 h10).trans_eq' (by rw [← abs_neg]; congr 1; ring)

/-- **Continuous `m = 1` Fekete non-attainment on `[-1, 1]²`**: over the unrestricted space of
nondegenerate planar triangles contained in `paduaSquare = [-1, 1]²`, `sup |det V| = 4` is never
attained (`|det V(t)| < 4` strictly for every nondegenerate triple, yet `4 - ε` is attained), so
no unconstrained continuous Fekete triangle family exists at `m = 1`. -/
theorem not_exists_isFeketeTriangles_paduaSquare_one :
    ¬ ∃ t : Fin (paduaDim 1) → Tri2, IsFeketeTriangles paduaSquare 1 t := by
  rintro ⟨t, ht⟩
  rcases isFeketeTrianglesOn_iff_forall_basis.mp ht with ⟨ht_sub, _, hmax⟩
  have hdim1 : paduaDim 1 = 3 := rfl
  let f : Fin 3 → MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := ![
    ⟨1, by rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]; omega⟩,
    ⟨MvPolynomial.X 0, by rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]⟩,
    ⟨MvPolynomial.X 1, by rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]⟩]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hp : (c 0 • (1 : MvPolynomial (Fin 2) ℝ) + c 1 • MvPolynomial.X 0 +
        c 2 • MvPolynomial.X 1) = 0 := by
      simpa [f, Fin.sum_univ_three, add_assoc] using congrArg Subtype.val hc
    have h00 := congrArg (fun q ↦ evalVec2 q (vec2 0 0)) hp
    have h10 := congrArg (fun q ↦ evalVec2 q (vec2 1 0)) hp
    have h01 := congrArg (fun q ↦ evalVec2 q (vec2 0 1)) hp
    simp only [evalVec2_add, evalVec2_smul, evalVec2_one, evalVec2_X, evalVec2_zero,
      vec2_zero, vec2_one] at h00 h10 h01
    fin_cases i <;> [exact (by change c 0 = 0; linarith);
      exact (by change c 1 = 0; linarith); exact (by change c 2 = 0; linarith)]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ
      (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) := by
    rw [Fintype.card_fin, finrank_restrictTotalDegree_eq_paduaDim]; rfl
  let B : Module.Basis (Fin 3) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB0 : (B 0).1 = 1 := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank, f]
  have hB1 : (B 1).1 = MvPolynomial.X 0 := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank, f]
  have hB2 : (B 2).1 = MvPolynomial.X 1 := by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank, f]
  let B' : Module.Basis (Fin (paduaDim 1)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) := B
  have hdet_lt : |(generalizedVandermonde (fun j : Fin 3 ↦ (B j).1) t).det| < 4 := by
    rw [det_generalizedVandermonde_deg_one B hB0 hB1 hB2 t]
    exact abs_det_three_points_lt_four fun i c ↦
      abs_barycenter_coord_lt_one_of_subset_paduaSquare (t i) (ht_sub i) c
  set D : ℝ := |(generalizedVandermonde (fun j : Fin 3 ↦ (B j).1) t).det|
  set ε : ℝ := (4 - D) / 16
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  set δ : ℝ := min (1 / 2 : ℝ) ε
  have hδ_pos : 0 < δ := lt_min (by norm_num) hε_pos
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  let mkRightTri : ∀ (x₀ y₀ dx dy : ℝ), dx ≠ 0 → dy ≠ 0 → Tri2 := fun x₀ y₀ dx dy hdx hdy ↦
    { points := fun k ↦
        if k = 0 then vec2 x₀ y₀ else if k = 1 then vec2 (x₀ + dx) y₀ else vec2 x₀ (y₀ + dy)
      independent := by
        rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
        intro a ha j
        let i1 : {k : Fin 3 // k ≠ 0} := ⟨1, by decide⟩
        let i2 : {k : Fin 3 // k ≠ 0} := ⟨2, by decide⟩
        have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) = {i1, i2} := by
          ext ⟨k, hk⟩; fin_cases k <;> simp [i1, i2] at hk ⊢
        rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at ha
        have hc0 := congrArg (fun u : Vec2 ↦ u 0) ha
        have hc1 := congrArg (fun u : Vec2 ↦ u 1) ha
        simp only [i1, i2, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
          vec2_zero, vec2_one, add_sub_cancel_left, sub_self, mul_zero,
          add_zero, zero_add] at hc0 hc1
        rcases j with ⟨k, hk⟩; fin_cases k
        · exact absurd rfl hk
        · exact (mul_eq_zero.mp hc0).resolve_right hdx
        · exact (mul_eq_zero.mp hc1).resolve_right hdy }
  have hmk_sub : ∀ (x₀ y₀ dx dy : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0),
      vec2 x₀ y₀ ∈ paduaSquare → vec2 (x₀ + dx) y₀ ∈ paduaSquare →
      vec2 x₀ (y₀ + dy) ∈ paduaSquare →
      (mkRightTri x₀ y₀ dx dy hdx hdy).closedInterior ⊆ paduaSquare := by
    intro x₀ y₀ dx dy hdx hdy h0 h1 h2
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convexHull_min (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption) convex_paduaSquare
  have hmk_bary : ∀ (x₀ y₀ dx dy : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0),
      FiniteElement.simplexBarycenter (mkRightTri x₀ y₀ dx dy hdx hdy) 0 = x₀ + dx / 3 ∧
      FiniteElement.simplexBarycenter (mkRightTri x₀ y₀ dx dy hdx hdy) 1 = y₀ + dy / 3 := by
    intro x₀ y₀ dx dy hdx hdy; rw [FiniteElement.simplexBarycenter_eq_sum]
    constructor <;>
    · simp only [mkRightTri, Nat.cast_ofNat, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
        smul_eq_mul]
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, vec2_zero, vec2_one]; ring
  have h3δ : 3 * δ ≠ 0 := mul_ne_zero (by norm_num) hδ_pos.ne'
  have hn3δ : -(3 * δ) ≠ 0 := neg_ne_zero.mpr h3δ
  let s : Fin 3 → Tri2 := fun i ↦
    if i = 0 then mkRightTri (-1) (-1) (3 * δ) (3 * δ) h3δ h3δ
    else if i = 1 then mkRightTri 1 (-1) (-(3 * δ)) (3 * δ) hn3δ h3δ
    else mkRightTri (-1) 1 (3 * δ) (-(3 * δ)) h3δ hn3δ
  have hs_sub : ∀ i : Fin 3, (s i).closedInterior ⊆ paduaSquare := fun i ↦ by
    have hpt : ∀ x y : ℝ, (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) → vec2 x y ∈ paduaSquare :=
      fun x y h ↦ by simpa [mem_paduaSquare_iff, Set.mem_Icc] using h
    fin_cases i
    · exact hmk_sub (-1) (-1) (3 * δ) (3 * δ) h3δ h3δ
        (hpt _ _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (hpt _ _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (hpt _ _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    · exact hmk_sub 1 (-1) (-(3 * δ)) (3 * δ) hn3δ h3δ
        (hpt _ _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (hpt _ _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (hpt _ _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    · exact hmk_sub (-1) 1 (3 * δ) (-(3 * δ)) h3δ hn3δ
        (hpt _ _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (hpt _ _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (hpt _ _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  have h0b := hmk_bary (-1) (-1) (3 * δ) (3 * δ) h3δ h3δ
  have h1b := hmk_bary 1 (-1) (-(3 * δ)) (3 * δ) hn3δ h3δ
  have h2b := hmk_bary (-1) 1 (3 * δ) (-(3 * δ)) h3δ hn3δ
  have hdet_s : (generalizedVandermonde (fun j : Fin 3 ↦ (B j).1) s).det = 4 * (1 - δ) ^ 2 := by
    rw [det_generalizedVandermonde_deg_one B hB0 hB1 hB2 s]
    simp only [s, Fin.isValue, ↓reduceIte, one_ne_zero, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, h0b.1, h0b.2, h1b.1, h1b.2, h2b.1, h2b.2]; ring
  have hmax_s : |(generalizedVandermonde (fun j : Fin 3 ↦ (B j).1) s).det| ≤ D := hmax B' s hs_sub
  rw [hdet_s, abs_of_nonneg (by positivity)] at hmax_s
  have hδ_le_eps : δ ≤ ε := min_le_right _ _
  have h8δ : 8 * δ ≤ (4 - D) / 2 := by dsimp [ε] at hδ_le_eps; linarith
  have hδsq_pos : 0 < 4 * δ ^ 2 := by positivity
  nlinarith

end Papers.arxiv_2506_03025
end
