module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2511_19163.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Euclidean Matrix Operators and Bregman Set Distance

This module formalizes the Euclidean matrix-vector operators, Moore–Penrose pseudoinverse
action, Hadamard product, Bregman divergence generators, Bregman set distance, and
vanishing-divergence convergence from Section 2 of Wanqin Nie, Kai Tu, Minglu Ye, and Shuqin
Sun, *"A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
models"*, `arXiv:2511.19163v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_19163.rowVec`, `matVecLp`, `pinvVec`, `hadamard`:
  Euclidean row extraction, continuous linear matrix-vector multiplication with adjoint/transpose
  and full-row-rank surjectivity/row-independence, Moore–Penrose pseudoinverse right-inverse
  action `A (A^† b) = b`, and entrywise Hadamard multiplication.
- `Papers.arxiv_2511_19163.IsBregmanGenerator`, `bregmanSetDist`:
  continuously differentiable strictly convex Bregman generators on `EuclideanSpace ℝ (Fin n)`,
  radial sphere bounds, sublevel boundedness, closed-set attainment of `D_f(C, x)`, squared-norm
  specialization `D_{‖·‖^2}(C, x) = dist(x, C)^2`, and convergence `D_f(x^k, 0) → 0 ⇒ x^k → 0`.

## Source correspondence

- Section 2 Euclidean matrix/vector operations (`main.tex:300,323-326,486`):
  `rowVec`, `matVecLp`, `pinvVec`, `matVecLp_pinvVec`, `hadamard`.
- Definition 1 (`\label{def1}`, `main.tex:359-382`): `IsBregmanGenerator`,
  `bregmanDivergence_eq_gradient`, `bregmanSetDist`, `isBregmanGenerator_norm_sq`,
  `bregmanDivergence_norm_sq`, `bregmanSetDist_norm_sq_eq_infDist_sq`.
- Fact 1 (`\label{helptoxi0}`, `main.tex:385-391`):
  `tendsto_of_tendsto_bregmanDivergence_zero`, `tendsto_zero_of_tendsto_bregmanDivergence_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix

noncomputable section

/-! ### Euclidean matrix-vector operators, pseudoinverse action, and Hadamard product -/

/-- Extraction of the `i`-th row of `A : Matrix (Fin m) (Fin n) ℝ` as a vector in
`EuclideanSpace ℝ (Fin n)`. -/
def rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)

theorem rowVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec A i = WithLp.toLp 2 (A i) := by
  rfl

@[simp, grind =]
theorem rowVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rowVec A i j = A i j := by
  rfl

/-- Matrix-vector multiplication bundled as a continuous linear map between finite-dimensional
Euclidean spaces. -/
def matVecLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

theorem matVecLp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matVecLp A = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) := by
  rfl

private lemma ofLp_matVecLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (matVecLp A x).ofLp = A *ᵥ x.ofLp := by
  rfl

/-- Coordinate evaluation of `matVecLp A x` equals the inner product with the `i`-th row vector. -/
@[simp]
theorem matVecLp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    matVecLp A x i = ⟪rowVec A i, x⟫_ℝ := by
  change (A *ᵥ x.ofLp) i = ⟪rowVec A i, x⟫_ℝ
  rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Matrix multiplication corresponds to composition of `matVecLp` operators. -/
theorem matVecLp_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    matVecLp (A * B) = (matVecLp A).comp (matVecLp B) := by
  ext x i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Pointwise composition law `matVecLp (A * B) x = matVecLp A (matVecLp B x)`. -/
theorem matVecLp_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matVecLp (A * B) x = matVecLp A (matVecLp B x) := by
  rw [matVecLp_mul, ContinuousLinearMap.comp_apply]

@[simp]
theorem matVecLp_one {n : ℕ} :
    matVecLp (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i
  change ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) i = x i
  simp

@[simp]
theorem matVecLp_zero {m n : ℕ} :
    matVecLp (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext x i
  change ((0 : Matrix (Fin m) (Fin n) ℝ) *ᵥ x.ofLp) i = 0
  simp

/-- The Hilbert-space adjoint of `matVecLp A` is `matVecLp Aᵀ`. -/
@[simp]
theorem matVecLp_adjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (matVecLp A).adjoint = matVecLp Aᵀ := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  simp only [matVecLp_apply, PiLp.inner_apply, rowVec_apply, Matrix.transpose_apply,
    RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Action of `matVecLp Aᵀ` expanded as a linear combination of the rows of `A`. -/
theorem matVecLp_transpose_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    matVecLp Aᵀ y = ∑ i : Fin m, y i • rowVec A i := by
  ext j
  rw [matVecLp_apply, PiLp.inner_apply]
  have hsum : (∑ i : Fin m, y i • rowVec A i) j = ∑ i : Fin m, y i * A i j := by
    change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) (∑ i : Fin m, y i • rowVec A i)) j = _
    rw [map_sum]
    simp [rowVec_def]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.transpose_apply]

/-- If `A : Matrix (Fin m) (Fin n) ℝ` has full row rank `m`, then `A * A.pinv = 1`. -/
theorem mul_pinv_eq_one_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = m) :
    A * A.pinv = 1 := by
  have hcard : A.rank = Fintype.card (Fin m) := by simpa using hA
  have hinj : Function.Injective A.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective (B := A)).mp hcard
  have hunit : IsUnit (A * Aᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr hcard)
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact (A * Aᴴ).mul_nonsing_inv hunit

/-- Action of the Moore–Penrose pseudoinverse `A.pinv` on `b : EuclideanSpace ℝ (Fin m)`. -/
def pinvVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  matVecLp A.pinv b

theorem pinvVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    pinvVec A b = matVecLp A.pinv b := by
  rfl

@[simp]
theorem pinvVec_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    pinvVec A 0 = 0 := by
  rw [pinvVec_def, map_zero]

/-- Right-inverse identity `A (A^† b) = b` when `A` has full row rank `m`. -/
theorem matVecLp_pinvVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m)) :
    matVecLp A (pinvVec A b) = b := by
  rw [pinvVec_def, ← matVecLp_mul_apply, mul_pinv_eq_one_of_rank_eq hA, matVecLp_one,
    ContinuousLinearMap.id_apply]

/-- Full row rank `A.rank = m` implies surjectivity of `matVecLp A`. -/
theorem surjective_matVecLp_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = m) :
    Function.Surjective (matVecLp A) :=
  fun b ↦ ⟨pinvVec A b, matVecLp_pinvVec hA b⟩

/-- Full row rank `A.rank = m` implies linear independence of the row vectors `rowVec A`. -/
theorem linearIndependent_rowVec_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = m) :
    LinearIndependent ℝ (rowVec A) := by
  have hcard : A.rank = Fintype.card (Fin m) := by simpa using hA
  have hinj : Function.Injective A.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective (B := A)).mp hcard
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : A.vecMul c = A.vecMul 0 := by
    ext j
    have hj : (∑ i : Fin m, c i • rowVec A i) j = 0 := by simp [hc]
    have hsum : (∑ i : Fin m, c i • rowVec A i) j = ∑ i : Fin m, c i * A i j := by
      change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) (∑ i : Fin m, c i • rowVec A i)) j = _
      rw [map_sum]
      simp [rowVec_def]
    rw [hsum] at hj
    simpa [Matrix.vecMul, dotProduct] using hj
  exact congrFun (hinj hvec)

/-- Entrywise Hadamard product `u ∘ v` on `EuclideanSpace ℝ (Fin k)`. -/
def hadamard {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ u i * v i)

theorem hadamard_def {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    hadamard u v = WithLp.toLp 2 (fun i ↦ u i * v i) := by
  rfl

@[simp, grind =]
theorem hadamard_apply {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    hadamard u v i = u i * v i := by
  rfl

@[simp]
theorem hadamard_zero_left {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    hadamard 0 v = 0 := by
  ext i; simp

@[simp]
theorem hadamard_zero_right {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    hadamard u 0 = 0 := by
  ext i; simp

theorem hadamard_comm {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    hadamard u v = hadamard v u := by
  ext i; simp [mul_comm]

/-! ### Bregman generators, Bregman set distance, and vanishing-divergence convergence -/

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is a Bregman generator if it is continuously
differentiable (`C^1`) and strictly convex on all of `EuclideanSpace ℝ (Fin n)`. -/
def IsBregmanGenerator {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ StrictConvexOn ℝ Set.univ f

theorem isBregmanGenerator_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBregmanGenerator f = (ContDiff ℝ 1 f ∧ StrictConvexOn ℝ Set.univ f) := by
  rfl

@[simp, grind =]
theorem isBregmanGenerator_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsBregmanGenerator f ↔ ContDiff ℝ 1 f ∧ StrictConvexOn ℝ Set.univ f := by
  rfl

/-- Every Bregman generator is differentiable everywhere. -/
theorem IsBregmanGenerator.differentiable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsBregmanGenerator f) : Differentiable ℝ f :=
  hf.1.differentiable one_ne_zero

/-- Every Bregman generator is continuous everywhere. -/
theorem IsBregmanGenerator.continuous {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsBregmanGenerator f) : Continuous f :=
  hf.1.continuous

/-- Every Bregman generator is convex on `Set.univ`. -/
theorem IsBregmanGenerator.convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsBregmanGenerator f) : ConvexOn ℝ Set.univ f :=
  hf.2.convexOn

/-- Gradient representation `D_f(x, x₀) = f(x) - f(x₀) - ⟪∇f(x₀), x - x₀⟫` of the Bregman
divergence on `EuclideanSpace ℝ (Fin n)`. -/
theorem bregmanDivergence_eq_gradient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence f x x₀ = f x - f x₀ - ⟪gradient f x₀, x - x₀⟫_ℝ := by
  rw [bregmanDivergence_def, ← toDual_gradient, toDual_apply_apply]

/-- Gradient representation of `bregmanDivergence` for a Bregman generator `f`. -/
theorem IsBregmanGenerator.bregmanDivergence_eq_gradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (_hf : IsBregmanGenerator f)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence f x x₀ = f x - f x₀ - ⟪gradient f x₀, x - x₀⟫_ℝ :=
  Papers.arxiv_2511_19163.bregmanDivergence_eq_gradient f x x₀

/-- Nonnegativity of the Bregman divergence associated with a Bregman generator. -/
theorem IsBregmanGenerator.bregmanDivergence_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsBregmanGenerator f) (x x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bregmanDivergence f x x₀ :=
  (convexOn_univ_iff_bregmanDivergence_nonneg hf.differentiable).mp hf.convexOn x x₀

/-- Strict positivity of `bregmanDivergence f x x₀` whenever `x ≠ x₀`. -/
theorem IsBregmanGenerator.bregmanDivergence_pos_of_ne {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hne : x ≠ x₀) :
    0 < bregmanDivergence f x x₀ :=
  (strictConvexOn_univ_iff_bregmanDivergence_pos hf.differentiable).mp hf.2 x x₀ hne

/-- Identity of indiscernibles for the Bregman divergence of a Bregman generator:
`bregmanDivergence f x x₀ = 0 ↔ x = x₀`. -/
theorem IsBregmanGenerator.bregmanDivergence_eq_zero_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f)
    {x x₀ : EuclideanSpace ℝ (Fin n)} :
    bregmanDivergence f x x₀ = 0 ↔ x = x₀ := by
  constructor
  · intro h0
    by_contra hne
    linarith [hf.bregmanDivergence_pos_of_ne hne]
  · rintro rfl
    exact bregmanDivergence_self f x

/-- Strict convexity of `x ↦ bregmanDivergence f x x₀` on `Set.univ`. -/
theorem IsBregmanGenerator.strictConvexOn_bregmanDivergence {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (fun x ↦ bregmanDivergence f x x₀) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hstrict := hf.2.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  simp only [smul_eq_mul] at hstrict
  simp only [bregmanDivergence_def, smul_eq_mul]
  have hcomb : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc
      a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
  rw [hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hfx₀ : a * f x₀ + b * f x₀ = f x₀ := by linear_combination f x₀ * hab
  linarith

/-- Continuity of `x ↦ bregmanDivergence f x x₀` in its first argument. -/
theorem IsBregmanGenerator.continuous_bregmanDivergence_left {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun x ↦ bregmanDivergence f x x₀) := by
  simp only [bregmanDivergence_def]
  exact (hf.continuous.sub continuous_const).sub
    ((fderiv ℝ f x₀).continuous.comp (continuous_id.sub continuous_const))

/-- Joint continuity of `(x, y) ↦ bregmanDivergence f x y` for a `C^1` Bregman generator. -/
theorem IsBregmanGenerator.continuous_bregmanDivergence {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      bregmanDivergence f p.1 p.2) := by
  simp only [bregmanDivergence_def]
  have hfderiv : Continuous (fderiv ℝ f) := hf.1.continuous_fderiv one_ne_zero
  have happ : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ f p.2 (p.1 - p.2)) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((hfderiv.comp continuous_snd).prodMk (continuous_fst.sub continuous_snd))
  exact ((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)).sub happ

private lemma sphere_nonempty_of_n_pos {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (Metric.sphere x₀ r).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨x₀ + r • e₀, ?_⟩
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀,
    Real.norm_of_nonneg hr.le, mul_one]

/-- Minimum positivity and radial lower bound on spheres around any base point `x₀`:
for `n > 0` and `r > 0`, `bregmanDivergence f · x₀` has a strictly positive minimum `m` on
`Metric.sphere x₀ r`, and `m * (‖x - x₀‖ / r) ≤ bregmanDivergence f x x₀` whenever
`r ≤ ‖x - x₀‖`. -/
theorem IsBregmanGenerator.exists_pos_sphere_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsBregmanGenerator f) (hn : 0 < n) (x₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    ∃ m > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      r ≤ ‖x - x₀‖ → m * (‖x - x₀‖ / r) ≤ bregmanDivergence f x x₀ := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ bregmanDivergence f u x₀
  have hcomp : IsCompact (Metric.sphere x₀ r) := isCompact_sphere x₀ r
  have hne : (Metric.sphere x₀ r).Nonempty := sphere_nonempty_of_n_pos hn x₀ hr
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    hcomp.exists_isMinOn hne (hf.continuous_bregmanDivergence_left x₀).continuousOn
  have hu₀_ne : u₀ ≠ x₀ := by
    intro h_eq
    rw [h_eq, Metric.mem_sphere, dist_self] at hu₀_mem
    linarith
  have hm_pos : 0 < g u₀ := hf.bregmanDivergence_pos_of_ne hu₀_ne
  refine ⟨g u₀, hm_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le hr hx
  let t : ℝ := r / ‖x - x₀‖
  have ht_pos : 0 < t := div_pos hr hx_pos
  have ht_le : t ≤ 1 := (div_le_one hx_pos).mpr hx
  let u : EuclideanSpace ℝ (Fin n) := (1 - t) • x₀ + t • x
  have hu_sub : u - x₀ = t • (x - x₀) := by
    dsimp [u]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hu_mem : u ∈ Metric.sphere x₀ r := by
    rw [Metric.mem_sphere, dist_eq_norm, hu_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]
    exact div_mul_cancel₀ r hx_pos.ne'
  have hmin_le : g u₀ ≤ g u := hu₀_min hu_mem
  have hconv := (hf.strictConvexOn_bregmanDivergence x₀).convexOn.2
    (Set.mem_univ x₀) (Set.mem_univ x) (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hg0 : g x₀ = 0 := bregmanDivergence_self f x₀
  have hgu_le : g u ≤ t * g x := by
    simpa [g, u, hg0, smul_eq_mul] using hconv
  have hbound : g u₀ ≤ (r / ‖x - x₀‖) * g x := le_trans hmin_le hgu_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hx_pos] at hbound
  rw [← mul_div_assoc, div_le_iff₀ hr]
  linarith

/-- Radial coercivity of `x ↦ bregmanDivergence f x 0` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`):
there exists `c > 0` such that `c * ‖x‖ ≤ bregmanDivergence f x 0` whenever `1 ≤ ‖x‖`. -/
theorem IsBregmanGenerator.exists_pos_mul_norm_le_bregmanDivergence_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f) (hn : 0 < n) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → c * ‖x‖ ≤ bregmanDivergence f x 0 := by
  obtain ⟨c, hc_pos, hc⟩ := hf.exists_pos_sphere_bound hn 0 zero_lt_one
  refine ⟨c, hc_pos, fun x hx ↦ ?_⟩
  simpa using hc x (by simpa using hx)

/-- Every sublevel set `{y | bregmanDivergence f y x₀ ≤ R}` of a Bregman generator is bounded. -/
theorem IsBregmanGenerator.isBounded_sublevel {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsBregmanGenerator f) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Bornology.IsBounded {y : EuclideanSpace ℝ (Fin n) | bregmanDivergence f y x₀ ≤ R} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨1, fun y _ ↦ ?_⟩
    rw [Subsingleton.elim y x₀, Metric.mem_closedBall, dist_self]
    exact zero_le_one
  · obtain ⟨c, hc_pos, hc⟩ := hf.exists_pos_sphere_bound hn x₀ zero_lt_one
    rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨max 1 (R / c), fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hy1 : 1 ≤ ‖y - x₀‖
    · have hcy : c * ‖y - x₀‖ ≤ R :=
        le_trans (by simpa using hc y hy1) hy
      exact le_trans ((le_div_iff₀' hc_pos).mpr hcy) (le_max_right _ _)
    · exact le_trans (le_of_not_ge hy1) (le_max_left _ _)

/-- Bregman distance `D_f(C, x) = ⨅ y ∈ C, D_f(y, x)` from a point `x` to a subset `C` of
`EuclideanSpace ℝ (Fin n)`, taking the value `⊤` when `C = ∅`. -/
def bregmanSetDist {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ y ∈ C, (bregmanDivergence f y x : EReal)

theorem bregmanSetDist_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    bregmanSetDist f C x = ⨅ y ∈ C, (bregmanDivergence f y x : EReal) := by
  rfl

@[simp]
theorem bregmanSetDist_empty {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    bregmanSetDist f ∅ x = ⊤ := by
  simp [bregmanSetDist]

/-- For every `y ∈ C`, `bregmanSetDist f C x ≤ bregmanDivergence f y x`. -/
theorem bregmanSetDist_le_of_mem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {C : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    bregmanSetDist f C x ≤ (bregmanDivergence f y x : EReal) := by
  rw [bregmanSetDist_def]
  exact iInf₂_le y hy

/-- Nonnegativity of `bregmanSetDist f C x` for any Bregman generator `f`. -/
theorem IsBregmanGenerator.bregmanSetDist_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsBregmanGenerator f) (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bregmanSetDist f C x := by
  rw [bregmanSetDist_def]
  refine le_iInf₂ fun y _ ↦ ?_
  exact EReal.coe_nonneg.mpr (hf.bregmanDivergence_nonneg y x)

/-- On any nonempty closed set `C`, the Bregman set distance `bregmanSetDist f C x` is attained
at some point `y₀ ∈ C`. -/
theorem IsBregmanGenerator.exists_mem_eq_bregmanSetDist {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y₀ ∈ C, (bregmanDivergence f y₀ x : EReal) = bregmanSetDist f C x := by
  obtain ⟨y₁, hy₁⟩ := hC_ne
  let R : ℝ := bregmanDivergence f y₁ x
  let K : Set (EuclideanSpace ℝ (Fin n)) := C ∩ {y | bregmanDivergence f y x ≤ R}
  have hK_ne : K.Nonempty := ⟨y₁, hy₁, le_refl R⟩
  have hK_cl : IsClosed K :=
    hC_cl.inter (isClosed_le (hf.continuous_bregmanDivergence_left x) continuous_const)
  have hK_bdd : Bornology.IsBounded K :=
    (hf.isBounded_sublevel x R).subset Set.inter_subset_right
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_cl hK_bdd
  obtain ⟨y₀, hy₀_K, hy₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (hf.continuous_bregmanDivergence_left x).continuousOn
  refine ⟨y₀, hy₀_K.1, le_antisymm ?_ (bregmanSetDist_le_of_mem f hy₀_K.1 x)⟩
  rw [bregmanSetDist_def]
  refine le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
  by_cases hyR : bregmanDivergence f y x ≤ R
  · exact hy₀_min ⟨hy, hyR⟩
  · exact le_trans hy₀_K.2 (le_of_not_ge hyR)

/-- If `C` is closed and `bregmanSetDist f C x ≤ (ε : EReal)` for a real `ε`, then `C` contains a
point `y` satisfying `bregmanDivergence f y x ≤ ε`. -/
theorem IsBregmanGenerator.exists_mem_bregmanDivergence_le_of_isClosed {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_cl : IsClosed C)
    {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : bregmanSetDist f C x ≤ (ε : EReal)) :
    ∃ y ∈ C, bregmanDivergence f y x ≤ ε := by
  have hC_ne : C.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    subst h_empty
    simp at hε
  obtain ⟨y₀, hy₀, heq⟩ := hf.exists_mem_eq_bregmanSetDist hC_ne hC_cl x
  refine ⟨y₀, hy₀, EReal.coe_le_coe_iff.mp ?_⟩
  exact heq.trans_le hε

/-- Bregman divergence of `z ↦ ‖z‖^2` equals the squared Euclidean distance `‖y - x‖^2`. -/
@[simp]
theorem bregmanDivergence_norm_sq {n : ℕ} (y x : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) y x = ‖y - x‖ ^ 2 := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) =
      fun z : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z
    ring
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]
  ring

/-- The squared Euclidean norm `z ↦ ‖z‖^2` is a Bregman generator on `EuclideanSpace ℝ (Fin n)`. -/
theorem isBregmanGenerator_norm_sq {n : ℕ} :
    IsBregmanGenerator (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) := by
  refine ⟨contDiff_norm_sq ℝ, ?_⟩
  rw [strictConvexOn_univ_iff_bregmanDivergence_pos (contDiff_norm_sq ℝ).differentiable_one]
  intro x y hxy
  rw [bregmanDivergence_norm_sq]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  positivity

/-- For `f(z) = ‖z‖^2` and any nonempty set `C`, the Bregman set distance `D_f(C, x)` reduces to
the squared Euclidean distance `(Metric.infDist x C)^2`. -/
theorem bregmanSetDist_norm_sq_eq_infDist_sq {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : C.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    bregmanSetDist (fun z ↦ ‖z‖ ^ 2) C x = (((Metric.infDist x C) ^ 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · have ⟨y₀, hy₀⟩ := hC
    have hne_top : bregmanSetDist (fun z ↦ ‖z‖ ^ 2) C x ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _)
        (bregmanSetDist_le_of_mem (fun z ↦ ‖z‖ ^ 2) hy₀ x)
    have hne_bot : bregmanSetDist (fun z ↦ ‖z‖ ^ 2) C x ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
        (isBregmanGenerator_norm_sq.bregmanSetDist_nonneg C x))
    rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let η : ℝ := Real.sqrt (Metric.infDist x C ^ 2 + δ) - Metric.infDist x C
    have hη_pos : 0 < η := by
      dsimp [η]
      rw [sub_pos]
      refine Real.lt_sqrt_of_sq_lt ?_
      linarith
    have hlt : Metric.infDist x C < Metric.infDist x C + η := by linarith
    obtain ⟨y, hyC, hydist⟩ := (Metric.infDist_lt_iff hC).mp hlt
    have hle_y : (bregmanSetDist (fun z ↦ ‖z‖ ^ 2) C x).toReal ≤ ‖y - x‖ ^ 2 := by
      have h1 := bregmanSetDist_le_of_mem (fun z ↦ ‖z‖ ^ 2) hyC x
      rw [← EReal.coe_toReal hne_top hne_bot, bregmanDivergence_norm_sq,
        EReal.coe_le_coe_iff] at h1
      exact h1
    rw [← dist_eq_norm, dist_comm] at hle_y
    have hsq_le : dist x y ^ 2 ≤ (Metric.infDist x C + η) ^ 2 := by
      nlinarith [dist_nonneg (x := x) (y := y), hydist]
    have hη_eq : (Metric.infDist x C + η) ^ 2 = Metric.infDist x C ^ 2 + δ := by
      dsimp [η]
      rw [add_sub_cancel, Real.sq_sqrt (by positivity)]
    linarith
  · rw [bregmanSetDist_def]
    refine le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [bregmanDivergence_norm_sq, ← dist_eq_norm, dist_comm]
    have hle : Metric.infDist x C ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    nlinarith [Metric.infDist_nonneg (x := x) (s := C), hle]

/-- If `bregmanDivergence f (xSeq k) x₀ → 0` for a Bregman generator `f`, then `xSeq k → x₀`. -/
theorem tendsto_of_tendsto_bregmanDivergence_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hlim : Tendsto (fun k ↦ bregmanDivergence f (xSeq k) x₀) atTop (𝓝 0)) :
    Tendsto xSeq atTop (𝓝 x₀) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hfn : xSeq = fun _ ↦ x₀ := by
      ext k i
      exact Fin.elim0 i
    rw [hfn]
    exact tendsto_const_nhds
  · rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨m, hm_pos, hm_bound⟩ := hf.exists_pos_sphere_bound hn x₀ hr
    filter_upwards [hlim.eventually (Iio_mem_nhds hm_pos)] with k hk
    rw [dist_eq_norm]
    by_contra hnot
    have hr_le : r ≤ ‖xSeq k - x₀‖ := not_lt.mp hnot
    have hdiv_ge : 1 ≤ ‖xSeq k - x₀‖ / r := (one_le_div hr).mpr hr_le
    have hm_le : m ≤ m * (‖xSeq k - x₀‖ / r) := le_mul_of_one_le_right hm_pos.le hdiv_ge
    linarith [hm_bound (xSeq k) hr_le, hk]

/-- Convergence to zero from vanishing Bregman divergence to `0`: for any Bregman generator `f`
on `EuclideanSpace ℝ (Fin n)`, `lim_{k → ∞} D_f(x^k, 0) = 0` implies `lim_{k → ∞} x^k = 0`. -/
theorem tendsto_zero_of_tendsto_bregmanDivergence_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsBregmanGenerator f)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hlim : Tendsto (fun k ↦ bregmanDivergence f (xSeq k) 0) atTop (𝓝 0)) :
    Tendsto xSeq atTop (𝓝 0) :=
  tendsto_of_tendsto_bregmanDivergence_zero hf hlim

end

end Papers.arxiv_2511_19163
