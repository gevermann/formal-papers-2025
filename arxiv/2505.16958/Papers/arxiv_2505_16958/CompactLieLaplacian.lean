module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Continuous.CharacterFaithfulness
public import PaperLib.RepresentationTheory.Continuous.CompactLieAhlfors
public import PaperLib.RepresentationTheory.Continuous.CompactLieTrace
public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import TauCeti.Geometry.Lie.Adjoint.Compact
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FiniteAtlas
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.RepresentationTheory.Continuous.Schur

/-!
# Smooth Matrix Coefficients, Casimir Eigenvalues, and Weyl Counting on Compact Lie Groups

This module develops the smooth harmonic-analytic foundations on compact smooth Lie groups needed
for the characterization of global hypoellipticity of systems of Fourier multipliers:
1. Complex Fréchet `ℂ`-module structure (`SMul ℂ`, `Module ℂ`, `IsScalarTower ℝ ℂ`,
   `ContinuousSMul ℂ`) on `C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯` under `TauCeti.ManifoldWeakWhitney` and
   continuous `ℂ`-linear coordinate maps `smoothCoordProj` and `smoothCoordIncl`.
2. Global $C^\infty$ smoothness `IrrepModel.contMDiff_rep` of irreducible unitary representations,
   smooth matrix coefficients `repEntrySmooth` and `conjRepEntrySmooth`, unitary matrix laws for
   `repMatrix`, and continuous `ℂ`-linear left-invariant derivations `lieDerivC` with integration
   by parts against `TauCeti.haarProb G`.
3. Positive Laplace–Beltrami operator `posLaplaceBeltrami`, infinitesimal representations
   `infinitesimalRep`, Casimir operator `casimirOp`, nonnegative Schur eigenvalues
   `laplaceEigenvalue`, metric-independence equivalence across arbitrary positive-definite bilinear
   forms, and the Japanese bracket `japaneseBracket`.
4. Compact chart $C^k$-seminorm polynomial bounds on matrix coefficients and Weyl eigenvalue
   counting, polynomial dimension bounds, level-set finiteness, and dyadic-shell summability.

## Main declarations

* `Papers.«arxiv-2505.16958».smoothCoordProj`, `Papers.«arxiv-2505.16958».smoothCoordIncl`
* `Papers.«arxiv-2505.16958».IrrepModel.contMDiff_rep`, `Papers.«arxiv-2505.16958».repMatrix`,
  `Papers.«arxiv-2505.16958».repEntrySmooth`, `Papers.«arxiv-2505.16958».conjSmooth`,
  `Papers.«arxiv-2505.16958».conjRepEntrySmooth`, `Papers.«arxiv-2505.16958».lieDerivC`
* `Papers.«arxiv-2505.16958».lieOrthoBasis`, `Papers.«arxiv-2505.16958».posLaplaceBeltrami`,
  `Papers.«arxiv-2505.16958».infinitesimalRep`, `Papers.«arxiv-2505.16958».casimirOp`,
  `Papers.«arxiv-2505.16958».laplaceEigenvalue`, `Papers.«arxiv-2505.16958».japaneseBracket`

## Source correspondence

* `main.tex`: Section 2.1 (Preliminaries: coordinate decomposition
  on line 320, Laplace–Beltrami eigenvalues and $\langle \xi \rangle = (1 + \nu_\xi)^{1/2}$ on
  line 382) and Section 3 ($d_\xi \le C_G \langle \xi \rangle^{d/2}$ on line 655).
-/

public section

open Filter Finset Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal TauCeti.ManifoldWeakWhitney

namespace Papers.arxiv_2505_16958

/-! ### 1. Complex Fréchet Structure and Coordinate Maps on Smooth Vector-Valued Maps -/

section ComplexFrechetStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

section FiberModule

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

/-- Pointwise complex scalar multiplication on smooth vector-valued maps `C^∞(M, V)`. -/
scoped instance instSMulComplexContMDiffMap :
    SMul ℂ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯ where
  smul c f := ⟨fun x ↦ c • f x,
    ((ContinuousLinearMap.lsmul ℂ ℂ c : V →L[ℂ] V).restrictScalars ℝ).contMDiff.comp f.contMDiff⟩

@[simp]
theorem complex_smul_apply (c : ℂ) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯) (x : M) :
    (c • f) x = c • f x := by rfl

/-- Complex module structure on smooth vector-valued maps `C^∞(M, V)`. -/
scoped instance instModuleComplexContMDiffMap :
    Module ℂ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯ where
  one_smul f := by ext x; exact one_smul ℂ (f x)
  mul_smul c₁ c₂ f := by ext x; exact mul_smul c₁ c₂ (f x)
  smul_zero c := by ext x; exact smul_zero c
  smul_add c f₁ f₂ := by ext x; exact smul_add c (f₁ x) (f₂ x)
  add_smul c₁ c₂ f := by ext x; exact add_smul c₁ c₂ (f x)
  zero_smul f := by ext x; exact zero_smul ℂ (f x)

/-- Scalar tower compatibility between `ℝ` and `ℂ` actions on `C^∞(M, V)`. -/
scoped instance instIsScalarTowerRealComplexContMDiffMap :
    IsScalarTower ℝ ℂ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯ where
  smul_assoc r c f := by ext x; exact smul_assoc r c (f x)

/-- Joint continuity of complex scalar multiplication on `C^∞(M, V)` for
`TauCeti.ManifoldWeakWhitney`. -/
scoped instance instContinuousSMulComplexContMDiffMap [IsManifold 𝓘(ℝ, E) ∞ M] :
    ContinuousSMul ℂ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯ where
  continuous_smul := by
    let mulI : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V →L[ℝ] V), V →L[ℝ] V⟯ :=
      ⟨fun _ ↦ ((ContinuousLinearMap.lsmul ℂ ℂ Complex.I : V →L[ℂ] V).restrictScalars ℝ),
        contMDiff_const⟩
    have hI_cont : Continuous (ContMDiffMap.clmApplyLinearMap mulI) :=
      ContMDiffMap.continuous_clmApplyLinearMap mulI
    have heq : (fun p : ℂ × C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯ ↦ p.1 • p.2) =
        fun p ↦ p.1.re • p.2 + p.1.im • ContMDiffMap.clmApplyLinearMap mulI p.2 := by
      ext ⟨c, f⟩ x
      simp only [complex_smul_apply, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_smul,
        Pi.smul_apply, ContMDiffMap.clmApplyLinearMap_apply]
      have hI_app : mulI x (f x) = Complex.I • f x := rfl
      rw [hI_app]
      have hre : c.re • f x = (c.re : ℂ) • f x := (algebraMap_smul ℂ c.re (f x)).symm
      have him : c.im • (Complex.I • f x) = ((c.im : ℂ) * Complex.I) • f x := by
        rw [← algebraMap_smul ℂ c.im (Complex.I • f x), smul_smul]; rfl
      rw [hre, him, ← add_smul]
      change c • f x = (↑c.re + ↑c.im * Complex.I) • f x
      rw [Complex.re_add_im]
    rw [heq]
    exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
      ((Complex.continuous_im.comp continuous_fst).smul (hI_cont.comp continuous_snd))

end FiberModule

section PostcompositionAndCoords

variable [IsManifold 𝓘(ℝ, E) ∞ M]

private noncomputable def smoothPostcompCLM
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] (T : V →L[ℂ] W) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯ →L[ℂ] C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, W), W⟯ :=
  let A : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V →L[ℝ] W), V →L[ℝ] W⟯ :=
    ⟨fun _ ↦ T.restrictScalars ℝ, contMDiff_const⟩
  { toFun := ContMDiffMap.clmApplyLinearMap A
    map_add' f g := map_add _ f g
    map_smul' c f := by
      ext x; simp only [ContMDiffMap.clmApplyLinearMap_apply, complex_smul_apply, RingHom.id_apply]
      exact T.map_smul c (f x)
    cont := ContMDiffMap.continuous_clmApplyLinearMap A }

@[simp]
private lemma smoothPostcompCLM_apply
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] (T : V →L[ℂ] W)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯) (x : M) :
    smoothPostcompCLM T f x = T (f x) := by
  let A : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V →L[ℝ] W), V →L[ℝ] W⟯ :=
    ⟨fun _ ↦ T.restrictScalars ℝ, contMDiff_const⟩
  change ContMDiffMap.clmApplyLinearMap A f x = T (f x)
  rw [ContMDiffMap.clmApplyLinearMap_apply]; rfl

/-- Continuous `ℂ`-linear coordinate projection `C^∞(M, ℂⁿ) →L[ℂ] C^∞(M, ℂ)` sending `f` to
`x ↦ (f x).ofLp i = ⟪EuclideanSpace.single i 1, f x⟫_ℂ`. -/
noncomputable def smoothCoordProj {n : ℕ} (i : Fin n) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n)⟯ →L[ℂ]
      C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  smoothPostcompCLM (EuclideanSpace.proj i)

theorem smoothCoordProj_def {n : ℕ} (i : Fin n)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n)⟯) (x : M) :
    smoothCoordProj i f x = (f x).ofLp i := by simp [smoothCoordProj]

@[simp]
theorem smoothCoordProj_apply {n : ℕ} (i : Fin n)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n)⟯) (x : M) :
    smoothCoordProj i f x = (f x).ofLp i := smoothCoordProj_def i f x

theorem smoothCoordProj_apply_eq_inner {n : ℕ} (i : Fin n)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n)⟯) (x : M) :
    smoothCoordProj i f x = ⟪EuclideanSpace.single i (1 : ℂ), f x⟫_ℂ := by
  simp [EuclideanSpace.inner_single_left]

/-- Continuous `ℂ`-linear coordinate inclusion `C^∞(M, ℂ) →L[ℂ] C^∞(M, ℂⁿ)` sending `f` to
`x ↦ f x • EuclideanSpace.single i 1`. -/
noncomputable def smoothCoordIncl {n : ℕ} (i : Fin n) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ]
      C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n)⟯ :=
  smoothPostcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i (1 : ℂ)))

theorem smoothCoordIncl_def {n : ℕ} (i : Fin n) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    smoothCoordIncl i f x = f x • EuclideanSpace.single i (1 : ℂ) := by simp [smoothCoordIncl]

@[simp]
theorem smoothCoordIncl_apply {n : ℕ} (i : Fin n) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    smoothCoordIncl i f x = f x • EuclideanSpace.single i (1 : ℂ) := smoothCoordIncl_def i f x

@[simp]
theorem smoothCoordProj_smoothCoordIncl {n : ℕ} (i j : Fin n)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    smoothCoordProj i (smoothCoordIncl j f) = if i = j then f else 0 := by
  ext x
  simp only [smoothCoordProj_apply, smoothCoordIncl_apply, WithLp.ofLp_smul, Pi.smul_apply,
    PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

@[simp]
theorem sum_smoothCoordIncl_smoothCoordProj {n : ℕ}
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n)⟯) :
    ∑ i : Fin n, smoothCoordIncl i (smoothCoordProj i f) = f := by
  apply ContMDiffMap.ext; intro x
  have hsum : (∑ i : Fin n, smoothCoordIncl i (smoothCoordProj i f)) x =
      ∑ i : Fin n, smoothCoordIncl i (smoothCoordProj i f) x := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]; ext j; simp [WithLp.ofLp_sum, Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]

end PostcompositionAndCoords

end ComplexFrechetStructure

/-! ### 2. Global Smoothness of Irrep Matrix Coefficients & Left-Invariant Derivations -/

section MatrixEntriesAndLieDeriv

section RepMatrixAlgebraic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Unitary representation matrix `repMatrix m x ∈ ℂ^{d_m × d_m}` with entries
`repMatrix m x α β = ⟪m.basis α, m.rep x (m.basis β)⟫_ℂ`. -/
noncomputable def repMatrix (m : TauCeti.IrrepModel ℂ G) (x : G) :
    Matrix (Fin m.dim) (Fin m.dim) ℂ :=
  fun α β ↦ ⟪m.basis α, m.rep x (m.basis β)⟫_ℂ

theorem repMatrix_def (m : TauCeti.IrrepModel ℂ G) (x : G) :
    repMatrix m x = fun α β ↦ ⟪m.basis α, m.rep x (m.basis β)⟫_ℂ := by rfl

@[simp]
theorem repMatrix_apply (m : TauCeti.IrrepModel ℂ G) (x : G) (α β : Fin m.dim) :
    repMatrix m x α β = ⟪m.basis α, m.rep x (m.basis β)⟫_ℂ := by rfl

@[simp]
theorem repMatrix_one (m : TauCeti.IrrepModel ℂ G) : repMatrix m 1 = 1 := by
  ext α β; simp only [repMatrix_apply, map_one, one_apply_eq_self, Matrix.one_apply]
  exact orthonormal_iff_ite.mp m.basis.orthonormal α β

@[simp]
theorem repMatrix_mul (m : TauCeti.IrrepModel ℂ G) (x y : G) :
    repMatrix m (x * y) = repMatrix m x * repMatrix m y := by
  ext α β; simp only [repMatrix_apply, Matrix.mul_apply, map_mul, mul_apply_eq_comp]
  conv_lhs => rw [← m.basis.sum_repr (m.rep y (m.basis β))]
  change ⟪m.basis α,
    (m.rep x) (∑ i, (m.basis.repr ((m.rep y) (m.basis β))).ofLp i • m.basis i)⟫_ℂ = _
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_smul, inner_smul_right, OrthonormalBasis.repr_apply_apply, mul_comm]

@[simp]
theorem repMatrix_inv (m : TauCeti.IrrepModel ℂ G) (x : G) :
    repMatrix m x⁻¹ = (repMatrix m x)ᴴ := by
  ext α β; simp only [repMatrix_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [inner_conj_symm]; simpa using (m.isUnitary.inner_map_left x (m.basis α) (m.basis β)).symm

end RepMatrixAlgebraic

section SmoothConj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]

private noncomputable def smoothScalarLiftCLM
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W) :
    C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, V), V⟯ →L[ℝ] C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, W), W⟯ :=
  let A : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, V →L[ℝ] W), V →L[ℝ] W⟯ := ⟨fun _ ↦ T, contMDiff_const⟩
  { toLinearMap := ContMDiffMap.clmApplyLinearMap A
    cont := ContMDiffMap.continuous_clmApplyLinearMap A }

@[simp]
private lemma smoothScalarLiftCLM_apply
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W)
    (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, V), V⟯) (x : G) :
    smoothScalarLiftCLM T f x = T (f x) := by
  let A : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, V →L[ℝ] W), V →L[ℝ] W⟯ := ⟨fun _ ↦ T, contMDiff_const⟩
  change ContMDiffMap.clmApplyLinearMap A f x = T (f x)
  rw [ContMDiffMap.clmApplyLinearMap_apply]; rfl

/-- Continuous `ℝ`-linear complex conjugation map `f ↦ (x ↦ starRingEnd ℂ (f x))` on `C^∞(G, ℂ)`. -/
noncomputable def conjSmooth :
    C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℝ] C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  smoothScalarLiftCLM Complex.conjCLE.toContinuousLinearMap

theorem conjSmooth_def (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    conjSmooth f x = starRingEnd ℂ (f x) := by simp [conjSmooth]

@[simp]
theorem conjSmooth_apply (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    conjSmooth f x = starRingEnd ℂ (f x) := conjSmooth_def f x

@[simp]
theorem conjSmooth_conjSmooth (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) :
    conjSmooth (conjSmooth f) = f := by ext x; simp

end SmoothConj

section SmoothCompactLie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

/-- Global $C^\infty$ smoothness of every finite-dimensional irreducible continuous unitary
representation `m : TauCeti.IrrepModel ℂ G` on a compact smooth Lie group `G`. -/
theorem IrrepModel.contMDiff_rep (m : TauCeti.IrrepModel ℂ G) :
    ContMDiff 𝓘(ℝ, E)
      𝓘(ℝ, EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) ∞ m.rep := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have h1 : ContMDiffAt 𝓘(ℝ, E)
      𝓘(ℝ, EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) ∞ m.rep 1 := by
    let ψ : G → E := fun y ↦ extChartAt 𝓘(ℝ, E) (1 : G) y - extChartAt 𝓘(ℝ, E) (1 : G) 1
    have hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ 1 :=
      (contMDiffAt_extChartAt' (mem_chart_source E (1 : G))).sub contMDiffAt_const
    have hloc : ContMDiffAt 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) ∞
        (fun v : E ↦ m.rep (LieGroup.localChartInv G E v)) (ψ 1) := by
      rw [show ψ 1 = 0 from sub_self _]
      exact (m.contDiffAt_rep_comp_localChartInv (E := E)).contMDiffAt
    refine (hloc.comp 1 hψ).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E (1 : G)).open_source.mem_nhds (mem_chart_source E (1 : G))]
      with y hy
    symm
    change m.rep ((chartAt E (1 : G)).symm (chartAt E (1 : G) 1 +
      (chartAt E (1 : G) y - chartAt E (1 : G) 1))) = m.rep y
    rw [add_sub_cancel, (chartAt E (1 : G)).left_inv hy]
  intro x₀
  let V := EuclideanSpace ℂ (Fin m.dim)
  let mulLeft : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
    (ContinuousLinearMap.compL ℂ V V V (m.rep x₀)).restrictScalars ℝ
  have hshift : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : G ↦ x₀⁻¹ * x) x₀ :=
    (contMDiff_const.mul contMDiff_id).contMDiffAt
  have h1_shift : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) ∞
      m.rep (x₀⁻¹ * x₀) := by rw [inv_mul_cancel]; exact h1
  refine (mulLeft.contDiff.contMDiff.contMDiffAt.comp x₀
    (h1_shift.comp x₀ hshift)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  symm
  change m.rep x₀ ∘L m.rep (x₀⁻¹ * x) = m.rep x
  rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel_left]

/-- Smooth matrix-coefficient function `x ↦ ⟪m.basis α, m.rep x (m.basis β)⟫_ℂ` in `C^∞(G, ℂ)`. -/
noncomputable def repEntrySmooth (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim) :
    C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let proj : (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) →L[ℝ] ℂ :=
    ((innerSL ℂ (m.basis α)).comp (ContinuousLinearMap.apply ℂ _ (m.basis β))).restrictScalars ℝ
  ⟨fun x ↦ ⟪m.basis α, m.rep x (m.basis β)⟫_ℂ, proj.contMDiff.comp (IrrepModel.contMDiff_rep m)⟩

theorem repEntrySmooth_def (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim) (x : G) :
    repEntrySmooth (E := E) m α β x = ⟪m.basis α, m.rep x (m.basis β)⟫_ℂ := by rfl

@[simp]
theorem repEntrySmooth_apply (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim) (x : G) :
    repEntrySmooth (E := E) m α β x = ⟪m.basis α, m.rep x (m.basis β)⟫_ℂ := by rfl

theorem repMatrix_apply_eq_repEntrySmooth (m : TauCeti.IrrepModel ℂ G) (x : G)
    (α β : Fin m.dim) :
    repMatrix m x α β = repEntrySmooth (E := E) m α β x := by rfl

/-- Conjugated smooth matrix-coefficient function `conjSmooth (repEntrySmooth m α β)`. -/
noncomputable def conjRepEntrySmooth (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim) :
    C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  conjSmooth (repEntrySmooth m α β)

theorem conjRepEntrySmooth_def (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim) :
    conjRepEntrySmooth (E := E) m α β = conjSmooth (repEntrySmooth m α β) := by rfl

@[simp]
theorem conjRepEntrySmooth_apply (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim) (x : G) :
    conjRepEntrySmooth (E := E) m α β x = starRingEnd ℂ (repEntrySmooth (E := E) m α β x) := by
  rw [conjRepEntrySmooth_def, conjSmooth_apply]

theorem conjRepEntrySmooth_apply_eq_inv (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim) (x : G) :
    conjRepEntrySmooth (E := E) m α β x = repEntrySmooth (E := E) m β α x⁻¹ := by
  have h := congrArg (fun M : Matrix (Fin m.dim) (Fin m.dim) ℂ ↦ M β α) (repMatrix_inv m x)
  simpa [repMatrix_apply_eq_repEntrySmooth (E := E), Matrix.conjTranspose_apply,
    RCLike.star_def] using h.symm

omit [CompactSpace G] in
private lemma continuous_leftInvariantDerivation_real
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    Continuous (X : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯ → C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯) := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  have : ContMDiffMul 𝓘(ℝ, E) 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 G := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let v : GroupLieAlgebra 𝓘(ℝ, E) G :=
    leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint X
  have hX_eq : X = tangentToLeftInvariantDerivation v := by
    rw [← leftInvariantDerivationEquivGroupLieAlgebra_symm_apply
      BoundarylessManifold.isInteriorPoint, LinearEquiv.symm_apply_apply]
  apply WithSeminorms.continuous_of_continuous_comp
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney
      (I := 𝓘(ℝ, E)) (M := G) (F := ℝ) (n := ∞)) X.toLinearMap
  rintro ⟨x₀, ⟨m, hm⟩, K⟩
  let U : Set E := (extChartAt 𝓘(ℝ, E) x₀).target
  have hU_open : IsOpen U := isOpen_extChartAt_target x₀
  have hU_ud : UniqueDiffOn ℝ U := hU_open.uniqueDiffOn
  let W : E → E :=
    VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (mulInvariantVectorField v)
  have hW_smooth : ContDiffOn ℝ ∞ W U := by
    have hsec : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
        (fun y : G ↦ (⟨y, mulInvariantVectorField v y⟩ : TangentBundle 𝓘(ℝ, E) G)) Set.univ :=
      (contMDiff_mulInvariantVectorField_infty v).contMDiffOn
    simpa [U, W, (chartAt E x₀).open_target.interior_eq] using
      hsec.contDiffOn_mpullback_extChartAt_symm (x := x₀) (n := ∞) (by simp)
  have hW_bdd : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧
      ∀ z ∈ K, ‖iteratedFDerivWithin ℝ j W U z‖ ≤ Mj := fun j ↦ by
    by_cases hK : (K : Set U).Nonempty
    · have hcont_j : ContinuousOn (fun z : E ↦ ‖iteratedFDerivWithin ℝ j W U z‖)
          (Subtype.val '' (K : Set U)) :=
        continuous_norm.comp_continuousOn
          ((hW_smooth.continuousOn_iteratedFDerivWithin (by simp : (j : ℕ∞ω) ≤ ∞) hU_ud).mono
            fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.2)
      obtain ⟨z_m, _, hmax⟩ :=
        (K.isCompact.image continuous_subtype_val).exists_isMaxOn (hK.image _) hcont_j
      exact ⟨‖iteratedFDerivWithin ℝ j W U z_m‖, norm_nonneg _,
        fun z hz ↦ isMaxOn_iff.mp hmax z ⟨z, hz, rfl⟩⟩
    · exact ⟨0, le_rfl, fun z hz ↦ False.elim (hK ⟨z, hz⟩)⟩
  choose MW hMW_nn hMW using hW_bdd
  let M_tot : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * MW (m - i)
  have hM_nn : 0 ≤ M_tot := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hMW_nn _)
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : ℕ∞ω) := by simp
  let c₀ : ℝ≥0 := ⟨M_tot, hM_nn⟩
  let q : Seminorm ℝ C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯ :=
    c₀ • ContMDiffMap.chartCkSeminorm x₀ K (m + 1) hm1
  have hq_cont : Continuous q :=
    (ContMDiffMap.continuous_chartCkSeminorm (F := ℝ) x₀ K (m + 1) hm1).const_smul c₀
  apply Seminorm.continuous_of_le hq_cont; intro f
  rw [ContMDiffMap.chartSeminormFamily_apply, Seminorm.comp_apply]
  change ContMDiffMap.chartDerivativeSeminorm x₀ K m hm (X f) ≤
    M_tot * ContMDiffMap.chartCkSeminorm x₀ K (m + 1) hm1 f
  refine (ContMDiffMap.chartDerivativeSeminorm_le_iff x₀ K m hm (X f)
    (mul_nonneg hM_nn (apply_nonneg _ _))).mpr fun z hz ↦ ?_
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
  have hfc : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) U :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  have hfun_eq : EqOn ((X f) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (fun y : E ↦ fderivWithin ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) U y (W y)) U := fun y hy ↦ by
    have hpull :
        fderivWithin ℝ (⇑f ∘ ↑(extChartAt 𝓘(ℝ, E) x₀).symm) (Set.range ↑𝓘(ℝ, E)) y
          (VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (↑(extChartAt 𝓘(ℝ, E) x₀).symm)
            (mulInvariantVectorField v) (Set.range ↑𝓘(ℝ, E)) y) =
          mvfderiv 𝓘(ℝ, E) (⇑f) ((extChartAt 𝓘(ℝ, E) x₀).symm y)
            (mulInvariantVectorField v ((extChartAt 𝓘(ℝ, E) x₀).symm y)) :=
      TauCeti.fderivWithin_chart_apply_mpullbackWithin
        (I := 𝓘(ℝ, E)) (U := mulInvariantVectorField v) hy
    simp only [(𝓘(ℝ, E)).range_eq_univ, VectorField.mpullbackWithin_univ] at hpull
    change X f ((extChartAt 𝓘(ℝ, E) x₀).symm y) = _
    rw [hX_eq, tangentToLeftInvariantDerivation_apply]
    change (mvfderiv 𝓘(ℝ, E) f ((extChartAt 𝓘(ℝ, E) x₀).symm y))
        (mulInvariantVectorField v ((extChartAt 𝓘(ℝ, E) x₀).symm y)) = _
    rw [← hpull, fderivWithin_univ, ← fderivWithin_of_isOpen hU_open hy]
  rw [iteratedFDerivWithin_congr hfun_eq z.2]
  refine (norm_iteratedFDerivWithin_clm_apply
    (hfc.fderivWithin hU_ud (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))) hW_smooth hU_ud z.2
    (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))).trans ?_
  have hf_bound := (ContMDiffMap.chartCkSeminorm_le_iff x₀ K (m + 1) hm1 f
    (apply_nonneg _ _)).mp le_rfl
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [norm_iteratedFDerivWithin_fderivWithin hU_ud z.2]
  have hfi := hf_bound (i + 1) (Nat.succ_le_succ (Finset.mem_range_succ_iff.mp hi)) z hz
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at hfi
  have hWi := hMW (m - i) z hz
  calc (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ (i + 1)
          (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) U z‖ * ‖iteratedFDerivWithin ℝ (m - i) W U z‖
      ≤ (m.choose i : ℝ) * ContMDiffMap.chartCkSeminorm x₀ K (m + 1) hm1 f * MW (m - i) := by
        gcongr
    _ = (m.choose i : ℝ) * MW (m - i) * ContMDiffMap.chartCkSeminorm x₀ K (m + 1) hm1 f := by ring

private noncomputable def reSmoothCLM :
    C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℝ] C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯ :=
  smoothScalarLiftCLM Complex.reCLM

private noncomputable def imSmoothCLM :
    C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℝ] C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯ :=
  smoothScalarLiftCLM Complex.imCLM

private noncomputable def ofRealSmoothCLM :
    C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯ →L[ℝ] C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  smoothScalarLiftCLM Complex.ofRealCLM

omit [FiniteDimensional ℝ E] [CompactSpace G] in
@[simp]
private lemma reSmoothCLM_apply (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    reSmoothCLM f x = (f x).re := by simp [reSmoothCLM]

omit [FiniteDimensional ℝ E] [CompactSpace G] in
@[simp]
private lemma imSmoothCLM_apply (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    imSmoothCLM f x = (f x).im := by simp [imSmoothCLM]

omit [FiniteDimensional ℝ E] [CompactSpace G] in
@[simp]
private lemma ofRealSmoothCLM_apply (u : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯) (x : G) :
    ofRealSmoothCLM u x = (u x : ℂ) := by simp [ofRealSmoothCLM]

omit [CompactSpace G] in
/-- Complexified left-invariant derivation `lieDerivC X : C^∞(G, ℂ) →L[ℂ] C^∞(G, ℂ)` acting on
real and imaginary parts and continuous for `TauCeti.ManifoldWeakWhitney`. -/
noncomputable def lieDerivC (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun f := ofRealSmoothCLM (X (reSmoothCLM f)) + Complex.I • ofRealSmoothCLM (X (imSmoothCLM f))
  map_add' f g := by
    ext x; simp only [map_add, smul_add, ContMDiffMap.coe_add, Pi.add_apply, complex_smul_apply,
      ofRealSmoothCLM_apply]; ring
  map_smul' c f := by
    ext x
    have hre : reSmoothCLM (c • f) = c.re • reSmoothCLM f - c.im • imSmoothCLM f := by
      ext y; simp [Complex.mul_re]
    have him : imSmoothCLM (c • f) = c.re • imSmoothCLM f + c.im • reSmoothCLM f := by
      ext y
      simp only [imSmoothCLM_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply,
        Pi.smul_apply, reSmoothCLM_apply, complex_smul_apply, smul_eq_mul, Complex.mul_im]
    rw [hre, him]
    simp only [map_sub, map_add, map_smul, RingHom.id_apply, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      complex_smul_apply, ofRealSmoothCLM_apply, smul_eq_mul]
    apply Complex.ext <;> simp
  cont := by
    have hX := continuous_leftInvariantDerivation_real X
    have h1 := ofRealSmoothCLM.continuous.comp (hX.comp reSmoothCLM.continuous)
    have hI : Continuous fun _ : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ ↦ (Complex.I : ℂ) := continuous_const
    exact h1.add (hI.smul (ofRealSmoothCLM.continuous.comp (hX.comp imSmoothCLM.continuous)))

omit [CompactSpace G] in
private lemma lieDerivC_apply_aux (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    lieDerivC X f x =
      (X (reSmoothCLM f) x : ℂ) + Complex.I * (X (imSmoothCLM f) x : ℂ) := by
  change (ofRealSmoothCLM (X (reSmoothCLM f)) +
    Complex.I • ofRealSmoothCLM (X (imSmoothCLM f))) x = _
  simp

omit [CompactSpace G] in
theorem lieDerivC_def (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    lieDerivC X f x =
      (X ⟨fun y ↦ (f y).re, Complex.reCLM.contMDiff.comp f.contMDiff⟩ x : ℂ) +
        Complex.I * (X ⟨fun y ↦ (f y).im, Complex.imCLM.contMDiff.comp f.contMDiff⟩ x : ℂ) := by
  rw [lieDerivC_apply_aux]
  have hre : reSmoothCLM f = ⟨fun y ↦ (f y).re, Complex.reCLM.contMDiff.comp f.contMDiff⟩ := by
    ext y; rw [reSmoothCLM_apply]; rfl
  have him : imSmoothCLM f = ⟨fun y ↦ (f y).im, Complex.imCLM.contMDiff.comp f.contMDiff⟩ := by
    ext y; rw [imSmoothCLM_apply]; rfl
  rw [hre, him]

omit [CompactSpace G] in
/-- Pointwise Leibniz product rule for `lieDerivC`. -/
theorem lieDerivC_mul_apply (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (f ψ : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G)
    (hprod : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun y ↦ f y * ψ y) :
    lieDerivC X ⟨fun y ↦ f y * ψ y, hprod⟩ x =
      lieDerivC X f x * ψ x + f x * lieDerivC X ψ x := by
  let fg : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨fun y ↦ f y * ψ y, hprod⟩
  have hre : reSmoothCLM fg = reSmoothCLM f * reSmoothCLM ψ - imSmoothCLM f * imSmoothCLM ψ := by
    ext y; simp only [reSmoothCLM_apply, imSmoothCLM_apply, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply]; exact Complex.mul_re (f y) (ψ y)
  have him : imSmoothCLM fg = reSmoothCLM f * imSmoothCLM ψ + imSmoothCLM f * reSmoothCLM ψ := by
    ext y; simp only [reSmoothCLM_apply, imSmoothCLM_apply, ContMDiffMap.coe_add,
      ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]; exact Complex.mul_im (f y) (ψ y)
  change lieDerivC X fg x = _
  rw [lieDerivC_apply_aux, lieDerivC_apply_aux, lieDerivC_apply_aux, hre, him]
  simp only [map_sub, map_add, LeftInvariantDerivation.leibniz, ContMDiffMap.coe_add,
    ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  change ((reSmoothCLM f x * X (reSmoothCLM ψ) x + reSmoothCLM ψ x * X (reSmoothCLM f) x -
      (imSmoothCLM f x * X (imSmoothCLM ψ) x + imSmoothCLM ψ x * X (imSmoothCLM f) x) : ℝ) : ℂ) +
      Complex.I * ((reSmoothCLM f x * X (imSmoothCLM ψ) x + imSmoothCLM ψ x * X (reSmoothCLM f) x +
      (imSmoothCLM f x * X (reSmoothCLM ψ) x + reSmoothCLM ψ x * X (imSmoothCLM f) x) : ℝ) : ℂ) = _
  rw [reSmoothCLM_apply, imSmoothCLM_apply, reSmoothCLM_apply, imSmoothCLM_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

omit [CompactSpace G] in
@[simp]
theorem lieDerivC_conjSmooth (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) :
    lieDerivC X (conjSmooth f) = conjSmooth (lieDerivC X f) := by
  have hre : reSmoothCLM (conjSmooth f) = reSmoothCLM f := by
    ext y; rw [reSmoothCLM_apply, reSmoothCLM_apply, conjSmooth_apply, Complex.conj_re]
  have him : imSmoothCLM (conjSmooth f) = -imSmoothCLM f := by
    ext y
    rw [imSmoothCLM_apply, ContMDiffMap.coe_neg, Pi.neg_apply, imSmoothCLM_apply, conjSmooth_apply,
      Complex.conj_im]
  ext x; rw [lieDerivC_apply_aux, conjSmooth_apply, lieDerivC_apply_aux, hre, him, map_neg]
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply]; apply Complex.ext <;> simp

omit [CompactSpace G] in
theorem lieDerivC_comp_smoothLeftMul (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (g : G) (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) :
    lieDerivC X (f.comp (smoothLeftMul 𝓘(ℝ, E) g)) =
      (lieDerivC X f).comp (smoothLeftMul 𝓘(ℝ, E) g) := by
  have hre : reSmoothCLM (f.comp (smoothLeftMul 𝓘(ℝ, E) g)) =
      (reSmoothCLM f).comp (smoothLeftMul 𝓘(ℝ, E) g) := by ext y; simp
  have him : imSmoothCLM (f.comp (smoothLeftMul 𝓘(ℝ, E) g)) =
      (imSmoothCLM f).comp (smoothLeftMul 𝓘(ℝ, E) g) := by ext y; simp
  ext x
  rw [lieDerivC_apply_aux, ContMDiffMap.comp_apply, lieDerivC_apply_aux, hre, him,
    ← X.comp_L, ← X.comp_L]
  rfl

omit [CompactSpace G] in
theorem hasDerivAt_lieDerivC_mul_lieExp_smul (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) (t : ℝ) :
    let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    HasDerivAt (fun s : ℝ ↦ f (x * lieExp (s • X)))
      (lieDerivC X f (x * lieExp (t • X))) t := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  dsimp only; rw [lieDerivC_apply_aux]
  have hre := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (X.hasDerivAt_apply_mul_lieExp_smul (reSmoothCLM f) x t)
  have him := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (X.hasDerivAt_apply_mul_lieExp_smul (imSmoothCLM f) x t)
  refine (hre.add (him.const_mul Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  change f (x * lieExp (s • X)) =
    (reSmoothCLM f (x * lieExp (s • X)) : ℂ) + Complex.I * (imSmoothCLM f (x * lieExp (s • X)) : ℂ)
  rw [reSmoothCLM_apply, imSmoothCLM_apply, mul_comm Complex.I, Complex.re_add_im]

omit [CompactSpace G] in
/-- Exponential-line characterization
`lieDerivC X f x = deriv (fun t ↦ f (x * lieExp (t • X))) 0`. -/
theorem lieDerivC_apply_eq_deriv (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    lieDerivC X f x = deriv (fun t : ℝ ↦ f (x * lieExp (t • X))) 0 := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  dsimp only
  have h0 := hasDerivAt_lieDerivC_mul_lieExp_smul X f x 0
  simp only [zero_smul, lieExp_zero, mul_one] at h0; exact h0.deriv.symm

private lemma integral_leftInvariantDerivation_real_eq_zero [MeasurableSpace G] [BorelSpace G]
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (u : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    ∫ x, X u x ∂TauCeti.haarProb G = 0 := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  dsimp only
  let μ := TauCeti.haarProb G
  let XuC : C(G, ℝ) := ⟨X u, (X u).contMDiff.continuous⟩
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable (fun x : G ↦ u (x * lieExp (t • X))) μ :=
    Eventually.of_forall fun _ ↦
      (u.contMDiff.continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (fun x : G ↦ u (x * lieExp ((0 : ℝ) • X))) μ := by
    simpa using TauCeti.integrable_continuousMap G ⟨u, u.contMDiff.continuous⟩
  have hF'_meas : AEStronglyMeasurable (fun x : G ↦ XuC x) μ := XuC.continuous.aestronglyMeasurable
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 zero_lt_one)
    hF_meas hF_int
    (by simpa [zero_smul, lieExp_zero, mul_one] using hF'_meas)
    (Eventually.of_forall fun x _ _ ↦ XuC.norm_coe_le_norm _)
    (integrable_const ‖XuC‖)
    (Eventually.of_forall fun x t _ ↦ X.hasDerivAt_apply_mul_lieExp_smul u x t)).2
  simp only [zero_smul, lieExp_zero, mul_one] at hparam
  have hconst : (fun t : ℝ ↦ ∫ x : G, u (x * lieExp (t • X)) ∂μ) = fun _ ↦ ∫ x : G, u x ∂μ :=
    funext fun t ↦ integral_mul_right_eq_self (μ := μ) u (lieExp (t • X))
  rw [hconst] at hparam
  exact hparam.unique (hasDerivAt_const (0 : ℝ) (∫ x : G, u x ∂μ))

/-- Normalized Haar integral of `lieDerivC X h` vanishes on a compact Lie group. -/
theorem integral_lieDerivC_eq_zero [MeasurableSpace G] [BorelSpace G]
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (h : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    ∫ x, lieDerivC X h x ∂TauCeti.haarProb G = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  dsimp only
  have hre_int : Integrable (fun x : G ↦ (X (reSmoothCLM h) x : ℂ)) (TauCeti.haarProb G) :=
    Complex.ofRealCLM.integrable_comp
      (TauCeti.integrable_continuousMap G ⟨_, (X (reSmoothCLM h)).contMDiff.continuous⟩)
  have him_int : Integrable (fun x : G ↦ Complex.I * (X (imSmoothCLM h) x : ℂ))
      (TauCeti.haarProb G) :=
    (Complex.ofRealCLM.integrable_comp (TauCeti.integrable_continuousMap G
      ⟨_, (X (imSmoothCLM h)).contMDiff.continuous⟩)).const_mul Complex.I
  simp_rw [lieDerivC_apply_aux]
  rw [integral_add hre_int him_int, integral_const_mul]
  have hr1 : ∫ a : G, ((X (reSmoothCLM h) a : ℝ) : ℂ) ∂TauCeti.haarProb G =
      ((∫ a : G, X (reSmoothCLM h) a ∂TauCeti.haarProb G : ℝ) : ℂ) := integral_ofReal
  have hr2 : ∫ a : G, ((X (imSmoothCLM h) a : ℝ) : ℂ) ∂TauCeti.haarProb G =
      ((∫ a : G, X (imSmoothCLM h) a ∂TauCeti.haarProb G : ℝ) : ℂ) := integral_ofReal
  rw [hr1, hr2, integral_leftInvariantDerivation_real_eq_zero,
    integral_leftInvariantDerivation_real_eq_zero]
  simp

/-- Integration by parts for `lieDerivC X` against `TauCeti.haarProb G`. -/
theorem integral_lieDerivC_mul [MeasurableSpace G] [BorelSpace G]
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (f ψ : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    ∫ x, lieDerivC X f x * ψ x ∂TauCeti.haarProb G =
      -∫ x, f x * lieDerivC X ψ x ∂TauCeti.haarProb G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  dsimp only
  have hprod : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun y ↦ f y * ψ y :=
    (ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.contMDiff.comp
      (f.contMDiff.prodMk_space ψ.contMDiff)
  have h0 : ∫ x, lieDerivC X ⟨fun y ↦ f y * ψ y, hprod⟩ x ∂TauCeti.haarProb G = 0 :=
    integral_lieDerivC_eq_zero X ⟨fun y ↦ f y * ψ y, hprod⟩
  have h1_int : Integrable (fun x : G ↦ lieDerivC X f x * ψ x) (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G
      ⟨_, (lieDerivC X f).contMDiff.continuous.mul ψ.contMDiff.continuous⟩
  have h2_int : Integrable (fun x : G ↦ f x * lieDerivC X ψ x) (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G
      ⟨_, f.contMDiff.continuous.mul (lieDerivC X ψ).contMDiff.continuous⟩
  have hleib : (fun x : G ↦ lieDerivC X ⟨fun y ↦ f y * ψ y, hprod⟩ x) =
      fun x : G ↦ lieDerivC X f x * ψ x + f x * lieDerivC X ψ x :=
    funext fun x ↦ lieDerivC_mul_apply X f ψ x hprod
  rw [hleib, integral_add h1_int h2_int] at h0
  exact eq_neg_of_add_eq_zero_left h0

end SmoothCompactLie
end MatrixEntriesAndLieDeriv

/-! ### 3. Positive Laplace–Beltrami Operator, Schur Eigenvalues, and Japanese Bracket -/

section LaplaceBeltramiAndCasimir
section BilinOrthonormalBasis

private structure BilinSpace {L : Type*} [AddCommGroup L] [Module ℝ L]
    (B : LinearMap.BilinForm ℝ L) where
  ofVal ::
  val : L

namespace BilinSpace

variable {L : Type*} [AddCommGroup L] [Module ℝ L] (B : LinearMap.BilinForm ℝ L)

private lemma val_injective : Function.Injective (val : BilinSpace B → L) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ofVal h

private instance : Zero (BilinSpace B) := ⟨⟨0⟩⟩
private instance : Add (BilinSpace B) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private instance : Neg (BilinSpace B) := ⟨fun x ↦ ⟨-x.val⟩⟩
private instance : Sub (BilinSpace B) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
private instance : SMul ℕ (BilinSpace B) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
private instance : SMul ℤ (BilinSpace B) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
private instance : SMul ℝ (BilinSpace B) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

private instance : AddCommGroup (BilinSpace B) :=
  (val_injective B).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def valAddHom : BilinSpace B →+ L := ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩

private instance : Module ℝ (BilinSpace B) :=
  (val_injective B).module ℝ (valAddHom B) fun _ _ ↦ rfl

private def valEquiv : BilinSpace B ≃ₗ[ℝ] L :=
  { valAddHom B with invFun := ofVal, left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl,
                     map_smul' := fun _ _ ↦ rfl }

@[instance_reducible]
private def core (hsymm : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    InnerProductSpace.Core ℝ (BilinSpace B) where
  inner x y := B x.val y.val
  conj_inner_symm x y := by simpa using hsymm.eq y.val x.val
  re_inner_nonneg x := by
    classical
    dsimp only [RCLike.re_to_real]
    exact if hx : x.val = 0 then by simp [hx] else (hpos x.val hx).le
  definite x hx := (val_injective B) <| by by_contra hne; exact (hpos x.val hne).ne' hx
  add_left x y z := by
    change B (x.val + y.val) z.val = B x.val z.val + B y.val z.val
    simp
  smul_left x y r := by change B (r • x.val) y.val = r * B x.val y.val; simp

private noncomputable def orthonormalBasis [FiniteDimensional ℝ L]
    (hsymm : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    Module.Basis (Fin (Module.finrank ℝ L)) ℝ L := by
  have : FiniteDimensional ℝ (BilinSpace B) := Module.Finite.equiv (valEquiv B).symm
  let c := core B hsymm hpos
  let normInst : NormedAddCommGroup (BilinSpace B) := c.toNormedAddCommGroup
  let innerInst : InnerProductSpace ℝ (BilinSpace B) := InnerProductSpace.ofCore c.toCore
  let std := stdOrthonormalBasis ℝ (BilinSpace B)
  exact (std.reindex (finCongr (valEquiv B).finrank_eq)).toBasis.map (valEquiv B)

private lemma orthonormalBasis_apply_bilin [FiniteDimensional ℝ L]
    (hsymm : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x) (j k : Fin (Module.finrank ℝ L)) :
    B (orthonormalBasis B hsymm hpos j) (orthonormalBasis B hsymm hpos k) =
      if j = k then 1 else 0 := by
  have : FiniteDimensional ℝ (BilinSpace B) := Module.Finite.equiv (valEquiv B).symm
  let c := core B hsymm hpos
  let normInst : NormedAddCommGroup (BilinSpace B) := c.toNormedAddCommGroup
  let innerInst : InnerProductSpace ℝ (BilinSpace B) := InnerProductSpace.ofCore c.toCore
  let std := stdOrthonormalBasis ℝ (BilinSpace B)
  let onb := std.reindex (finCongr (valEquiv B).finrank_eq)
  have hortho := orthonormal_iff_ite.mp onb.orthonormal j k
  exact hortho

end BilinSpace

end BilinOrthonormalBasis

private lemma exists_adInvariant_posDef_bilinForm (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] :
    ∃ B : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G), B.IsSymm ∧
      (∀ X, X ≠ 0 → 0 < B X X) ∧
      TauCeti.Representation.IsInvariantForm
        (TauCeti.Lie.continuousAdjointRepresentation (I := 𝓘(ℝ, E)) (G := G)).toRepresentation
        B :=
  TauCeti.Lie.exists_isSymm_bilinForm_Ad_invariant (I := 𝓘(ℝ, E)) (G := G)

/-- Chosen `Ad`-invariant symmetric positive-definite bilinear form on
`LeftInvariantDerivation 𝓘(ℝ, E) G`. -/
noncomputable def lieBilinForm (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] :
    LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  Classical.choose (exists_adInvariant_posDef_bilinForm E G)

section BilinFrameDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

theorem isSymm_lieBilinForm : (lieBilinForm E G).IsSymm :=
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  (Classical.choose_spec (exists_adInvariant_posDef_bilinForm E G)).1

theorem pos_lieBilinForm {X : LeftInvariantDerivation 𝓘(ℝ, E) G} (hX : X ≠ 0) :
    0 < lieBilinForm E G X X :=
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  (Classical.choose_spec (exists_adInvariant_posDef_bilinForm E G)).2.1 X hX

theorem adInvariant_lieBilinForm (g : G) (X Y : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    lieBilinForm E G (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g X)
      (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g Y) = lieBilinForm E G X Y := by
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have hinv := (Classical.choose_spec (exists_adInvariant_posDef_bilinForm E G)).2.2
  rw [← TauCeti.Lie.continuousAdjointRepresentation_apply,
    ← TauCeti.Lie.continuousAdjointRepresentation_apply]
  exact hinv.apply g X Y

end BilinFrameDefs

/-- Bundled `Module.Basis` of `LeftInvariantDerivation 𝓘(ℝ, E) G` orthonormal for
`lieBilinForm E G`. -/
noncomputable def lieOrthoBasisModel (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] :
    Module.Basis (Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) ℝ
      (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  BilinSpace.orthonormalBasis (lieBilinForm E G) isSymm_lieBilinForm fun _ hX ↦ pos_lieBilinForm hX

/-- Orthonormal frame `lieOrthoBasis E G` of `LeftInvariantDerivation 𝓘(ℝ, E) G`. -/
noncomputable def lieOrthoBasis (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] :
    Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) →
      LeftInvariantDerivation 𝓘(ℝ, E) G :=
  ⇑(lieOrthoBasisModel E G)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

theorem lieBilinForm_lieOrthoBasis
    (j k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) :
    lieBilinForm E G (lieOrthoBasis E G j) (lieOrthoBasis E G k) = if j = k then 1 else 0 := by
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  exact BilinSpace.orthonormalBasis_apply_bilin (lieBilinForm E G) isSymm_lieBilinForm
    (fun _ hX ↦ pos_lieBilinForm hX) j k

/-- Positive Laplace–Beltrami / Casimir operator acting continuously on `C^∞(G, ℂ)`. -/
noncomputable def posLaplaceBeltrami :
    C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  -∑ k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)),
    (lieDerivC (lieOrthoBasis E G k)).comp (lieDerivC (lieOrthoBasis E G k))

theorem posLaplaceBeltrami_def :
    posLaplaceBeltrami (E := E) (G := G) =
      -∑ k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)),
        (lieDerivC (lieOrthoBasis E G k)).comp (lieDerivC (lieOrthoBasis E G k)) := by rfl

theorem posLaplaceBeltrami_apply (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    posLaplaceBeltrami f x =
      -∑ k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)),
        lieDerivC (lieOrthoBasis E G k) (lieDerivC (lieOrthoBasis E G k) f) x := by
  rw [posLaplaceBeltrami_def, neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply, sum_apply]
  congr 1
  induction (Finset.univ :
      Finset (Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))))
    using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ContMDiffMap.coe_add, Pi.add_apply,
      ContinuousLinearMap.comp_apply]
    congr 1

@[simp]
theorem posLaplaceBeltrami_conjSmooth (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) :
    posLaplaceBeltrami (conjSmooth f) = conjSmooth (posLaplaceBeltrami f) := by
  ext x; rw [posLaplaceBeltrami_apply, conjSmooth_apply, posLaplaceBeltrami_apply, map_neg, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lieDerivC_conjSmooth, lieDerivC_conjSmooth, conjSmooth_apply]

theorem posLaplaceBeltrami_comp_smoothLeftMul (g : G) (f : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) :
    posLaplaceBeltrami (f.comp (smoothLeftMul 𝓘(ℝ, E) g)) =
      (posLaplaceBeltrami f).comp (smoothLeftMul 𝓘(ℝ, E) g) := by
  ext x; rw [posLaplaceBeltrami_apply, ContMDiffMap.comp_apply, posLaplaceBeltrami_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lieDerivC_comp_smoothLeftMul, lieDerivC_comp_smoothLeftMul, ContMDiffMap.comp_apply]

/-- Symmetry of `posLaplaceBeltrami` against `TauCeti.haarProb G`. -/
theorem integral_posLaplaceBeltrami_mul [MeasurableSpace G] [BorelSpace G]
    (f ψ : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    ∫ x, posLaplaceBeltrami f x * ψ x ∂TauCeti.haarProb G =
      ∫ x, f x * posLaplaceBeltrami ψ x ∂TauCeti.haarProb G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  dsimp only
  simp_rw [posLaplaceBeltrami_apply, neg_mul, mul_neg, integral_neg, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [integral_finsetSum Finset.univ (f := fun k x ↦ lieDerivC (lieOrthoBasis E G k)
      (lieDerivC (lieOrthoBasis E G k) f) x * ψ x)
    fun k _ ↦ TauCeti.integrable_continuousMap G
      ⟨_, (lieDerivC _ (lieDerivC _ f)).contMDiff.continuous.mul ψ.contMDiff.continuous⟩]
  rw [integral_finsetSum Finset.univ (f := fun k x ↦ f x * lieDerivC (lieOrthoBasis E G k)
      (lieDerivC (lieOrthoBasis E G k) ψ) x)
    fun k _ ↦ TauCeti.integrable_continuousMap G
      ⟨_, f.contMDiff.continuous.mul (lieDerivC _ (lieDerivC _ ψ)).contMDiff.continuous⟩]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_lieDerivC_mul, integral_lieDerivC_mul, neg_neg]

/-- Infinitesimal representation `dπ_m(X) := deriv (fun t ↦ m.rep (lieExp (t • X))) 0`. -/
noncomputable def infinitesimalRep (m : TauCeti.IrrepModel ℂ G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim) :=
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  deriv (fun t : ℝ ↦ m.rep (lieExp (t • X))) 0

omit [CompactSpace G] in
theorem infinitesimalRep_def (m : TauCeti.IrrepModel ℂ G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    infinitesimalRep m X = deriv (fun t : ℝ ↦ m.rep (lieExp (t • X))) 0 := by rfl

private lemma hasDerivAt_rep_lieExp_mfderiv (m : TauCeti.IrrepModel ℂ G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
    HasDerivAt (fun t : ℝ ↦ m.rep (lieExp (t • X)))
      (mfderiv 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) m.rep 1
        (leftInvariantDerivationEquivGroupLieAlgebra
          BoundarylessManifold.isInteriorPoint X)) 0 := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  dsimp only
  let v := leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint X
  have hf := ((IrrepModel.contMDiff_rep (E := E) m).mdifferentiable
    (by simp)).mdifferentiableAt.hasMFDerivAt (x := (1 : G))
  have hexp : (fun t : ℝ ↦ m.rep (lieExp (t • X))) = fun t : ℝ ↦ m.rep (mulInvariantExp (t • v)) :=
    funext fun t ↦ by rw [lieExp_eq_mulInvariantExp, map_smul]
  rw [hexp]; exact hf.hasDerivAt_comp_mulInvariantExp_smul_zero v

theorem hasDerivAt_rep_lieExp_smul_zero (m : TauCeti.IrrepModel ℂ G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    HasDerivAt (fun t : ℝ ↦ m.rep (lieExp (t • X))) (infinitesimalRep m X) 0 := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  dsimp only
  have hd := hasDerivAt_rep_lieExp_mfderiv m X
  dsimp only at hd
  rw [infinitesimalRep_def, hd.deriv]; exact hd

theorem infinitesimalRep_eq_mfderiv (m : TauCeti.IrrepModel ℂ G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
    infinitesimalRep m X =
      mfderiv 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) m.rep 1
        (leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint X) := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  dsimp only
  exact (hasDerivAt_rep_lieExp_smul_zero m X).unique (hasDerivAt_rep_lieExp_mfderiv m X)

@[simp]
theorem infinitesimalRep_zero (m : TauCeti.IrrepModel ℂ G) :
    infinitesimalRep (E := E) m 0 = 0 := by
  rw [infinitesimalRep_eq_mfderiv, map_zero, map_zero]; rfl

theorem infinitesimalRep_add (m : TauCeti.IrrepModel ℂ G)
    (X Y : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    infinitesimalRep m (X + Y) = infinitesimalRep m X + infinitesimalRep m Y := by
  rw [infinitesimalRep_eq_mfderiv, infinitesimalRep_eq_mfderiv, infinitesimalRep_eq_mfderiv,
    map_add, map_add]; rfl

theorem infinitesimalRep_smul (m : TauCeti.IrrepModel ℂ G) (r : ℝ)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    infinitesimalRep m (r • X) = r • infinitesimalRep m X := by
  rw [infinitesimalRep_eq_mfderiv, infinitesimalRep_eq_mfderiv, map_smul, map_smul]; rfl

theorem infinitesimalRep_sum {ι : Type*} (m : TauCeti.IrrepModel ℂ G) (s : Finset ι)
    (f : ι → LeftInvariantDerivation 𝓘(ℝ, E) G) :
    infinitesimalRep m (∑ i ∈ s, f i) = ∑ i ∈ s, infinitesimalRep m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, infinitesimalRep_add, ih, Finset.sum_insert ha]

/-- Skew-adjointness `(infinitesimalRep m X).adjoint = -infinitesimalRep m X` for unitary models. -/
@[simp]
theorem adjoint_infinitesimalRep (m : TauCeti.IrrepModel ℂ G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    (infinitesimalRep m X).adjoint = -infinitesimalRep m X := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hd_op : HasDerivAt (fun t : ℝ ↦ m.rep (lieExp (t • X))) (infinitesimalRep m X) 0 :=
    hasDerivAt_rep_lieExp_smul_zero m X
  let evalVec (w : EuclideanSpace ℂ (Fin m.dim)) :
      (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) →L[ℝ]
        EuclideanSpace ℂ (Fin m.dim) :=
    (ContinuousLinearMap.apply ℂ _ w).restrictScalars ℝ
  have hd_u : HasDerivAt (fun t : ℝ ↦ m.rep (lieExp (t • X)) u) (infinitesimalRep m X u) 0 :=
    (evalVec u).hasFDerivAt.comp_hasDerivAt 0 hd_op
  have hd_v : HasDerivAt (fun t : ℝ ↦ m.rep (lieExp (t • X)) v) (infinitesimalRep m X v) 0 :=
    (evalVec v).hasFDerivAt.comp_hasDerivAt 0 hd_op
  have hinner := HasDerivAt.inner ℂ hd_u hd_v
  simp only [zero_smul, lieExp_zero, map_one, one_apply_eq_self] at hinner
  have hconst : (fun t : ℝ ↦ ⟪m.rep (lieExp (t • X)) u, m.rep (lieExp (t • X)) v⟫_ℂ) =
      fun _ ↦ ⟪u, v⟫_ℂ := funext fun t ↦ m.isUnitary.inner_map_map (lieExp (t • X)) u v
  rw [hconst] at hinner
  have h0 : ⟪u, infinitesimalRep m X v⟫_ℂ + ⟪infinitesimalRep m X u, v⟫_ℂ = 0 :=
    hinner.unique (hasDerivAt_const 0 ⟪u, v⟫_ℂ)
  rw [neg_apply, inner_neg_right]
  exact eq_neg_of_add_eq_zero_right h0

/-- Conjugating `infinitesimalRep m X` by `m.rep g` intertwines with `TauCeti.Lie.Ad g X`. -/
theorem rep_comp_infinitesimalRep_comp_inv (m : TauCeti.IrrepModel ℂ G) (g : G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    m.rep g ∘L infinitesimalRep m X ∘L m.rep g⁻¹ =
      infinitesimalRep m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g X) := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let V := EuclideanSpace ℂ (Fin m.dim)
  let Φ : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
    ((ContinuousLinearMap.compL ℂ V V V (m.rep g)).comp
      ((ContinuousLinearMap.compL ℂ V V V).flip (m.rep g⁻¹))).restrictScalars ℝ
  have hd_op : HasDerivAt (fun t : ℝ ↦ m.rep (lieExp (t • X))) (infinitesimalRep m X) 0 :=
    hasDerivAt_rep_lieExp_smul_zero m X
  have hΦ_deriv := Φ.hasFDerivAt.comp_hasDerivAt 0 hd_op
  have hcurve : (Φ ∘ fun t : ℝ ↦ m.rep (lieExp (t • X))) =
      fun t : ℝ ↦ m.rep (lieExp (t • TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g X)) := by
    funext t; apply ContinuousLinearMap.ext; intro v
    change (m.rep g ∘L (m.rep (lieExp (t • X)) ∘L m.rep g⁻¹)) v = _
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← mul_assoc, TauCeti.Lie.conj_lieExp]
    exact congrArg (fun Z ↦ m.rep (lieExp Z) v)
      ((TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g).toLinearEquiv.map_smul t X)
  rw [hcurve] at hΦ_deriv
  exact hΦ_deriv.unique (hasDerivAt_rep_lieExp_smul_zero m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g X))

theorem rep_comp_infinitesimalRep (m : TauCeti.IrrepModel ℂ G) (g : G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    m.rep g ∘L infinitesimalRep m X =
      infinitesimalRep m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g X) ∘L m.rep g := by
  have h := congrArg (fun T ↦ T ∘L m.rep g) (rep_comp_infinitesimalRep_comp_inv m g X)
  have hrhs : (m.rep g ∘L infinitesimalRep m X ∘L m.rep g⁻¹) ∘L m.rep g =
      m.rep g ∘L infinitesimalRep m X := by
    apply ContinuousLinearMap.ext; intro v
    change (m.rep g) ((infinitesimalRep m X) ((m.rep g⁻¹) ((m.rep g) v))) =
      (m.rep g) ((infinitesimalRep m X) v)
    rw [← ContinuousLinearMap.comp_apply (m.rep g⁻¹) (m.rep g) v, ← ContinuousLinearMap.mul_def,
      ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rwa [hrhs] at h

private lemma lieDerivC_inner_rep_apply (m : TauCeti.IrrepModel ℂ G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (u w : EuclideanSpace ℂ (Fin m.dim)) (x : G)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun y ↦ ⟪u, m.rep y w⟫_ℂ) :
    lieDerivC X ⟨fun y ↦ ⟪u, m.rep y w⟫_ℂ, hf⟩ x =
      ⟪u, m.rep x (infinitesimalRep m X w)⟫_ℂ := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let fC : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨fun y ↦ ⟪u, m.rep y w⟫_ℂ, hf⟩
  change lieDerivC X fC x = _
  rw [lieDerivC_apply_eq_deriv]
  let L : (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) →L[ℝ] ℂ :=
    ((innerSL ℂ u).comp ((m.rep x).comp (ContinuousLinearMap.apply ℂ _ w))).restrictScalars ℝ
  have hd_op : HasDerivAt (fun t : ℝ ↦ m.rep (lieExp (t • X))) (infinitesimalRep m X) 0 :=
    hasDerivAt_rep_lieExp_smul_zero m X
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 hd_op
  have hfun : (fun t : ℝ ↦ ⟪u, m.rep (x * lieExp (t • X)) w⟫_ℂ) =
      (L ∘ fun t : ℝ ↦ m.rep (lieExp (t • X))) := by ext t; simp [L, map_mul]
  change deriv (fun t : ℝ ↦ ⟪u, m.rep (x * lieExp (t • X)) w⟫_ℂ) 0 = _
  rw [hfun, hd.deriv]; rfl

theorem lieDerivC_repEntrySmooth (m : TauCeti.IrrepModel ℂ G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (α β : Fin m.dim) (x : G) :
    lieDerivC X (repEntrySmooth m α β) x =
      ⟪m.basis α, m.rep x (infinitesimalRep m X (m.basis β))⟫_ℂ :=
  lieDerivC_inner_rep_apply m X (m.basis α) (m.basis β) x (repEntrySmooth m α β).contMDiff

omit [CompactSpace G] in
/-- Positive Casimir operator `∑ k, (dπ_m(Y_k))† ∘L dπ_m(Y_k)` for a finite family `Y`. -/
noncomputable def casimirOpOfBasis {ι : Type*} [Fintype ι] (m : TauCeti.IrrepModel ℂ G)
    (Y : ι → LeftInvariantDerivation 𝓘(ℝ, E) G) :
    EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim) :=
  ∑ k : ι, (infinitesimalRep m (Y k)).adjoint ∘L infinitesimalRep m (Y k)

omit [CompactSpace G] in
theorem casimirOpOfBasis_def {ι : Type*} [Fintype ι] (m : TauCeti.IrrepModel ℂ G)
    (Y : ι → LeftInvariantDerivation 𝓘(ℝ, E) G) :
    casimirOpOfBasis (E := E) m Y =
      ∑ k : ι, (infinitesimalRep m (Y k)).adjoint ∘L infinitesimalRep m (Y k) := by rfl

/-- Canonical positive Casimir operator on `EuclideanSpace ℂ (Fin m.dim)`. -/
noncomputable def casimirOp (m : TauCeti.IrrepModel ℂ G) :
    EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim) :=
  casimirOpOfBasis m (lieOrthoBasis E G)

theorem casimirOp_def (m : TauCeti.IrrepModel ℂ G) :
    casimirOp (E := E) m =
      ∑ k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)),
        (infinitesimalRep m (lieOrthoBasis E G k)).adjoint ∘L
          infinitesimalRep m (lieOrthoBasis E G k) := by rfl

theorem casimirOpOfBasis_eq_neg_sum_sq {ι : Type*} [Fintype ι] (m : TauCeti.IrrepModel ℂ G)
    (Y : ι → LeftInvariantDerivation 𝓘(ℝ, E) G) :
    casimirOpOfBasis (E := E) m Y =
      -∑ k : ι, infinitesimalRep m (Y k) ∘L infinitesimalRep m (Y k) := by
  simp [casimirOpOfBasis, adjoint_infinitesimalRep, Finset.sum_neg_distrib]

/-- For any `Ad`-invariant symmetric bilinear form `B` and `B`-orthonormal basis `Y`,
`casimirOpOfBasis m Y` commutes with `m.rep g` for every `g : G`. -/
theorem casimirOpOfBasis_comm_rep
    (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) (hsymm : B.IsSymm)
    (hAd : ∀ (g : G) (X Z : LeftInvariantDerivation 𝓘(ℝ, E) G),
      B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g X) (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g Z) = B X Z)
    {d : ℕ} (Y : Module.Basis (Fin d) ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    (hortho : ∀ j k : Fin d, B (Y j) (Y k) = if j = k then 1 else 0)
    (m : TauCeti.IrrepModel ℂ G) (g : G) :
    m.rep g ∘L casimirOpOfBasis (E := E) m Y = casimirOpOfBasis (E := E) m Y ∘L m.rep g := by
  have hrepr : ∀ X : LeftInvariantDerivation 𝓘(ℝ, E) G, ∀ j : Fin d, Y.repr X j = B X (Y j) := by
    intro X j
    conv_rhs => rw [← Y.sum_repr X]
    change (Y.repr X) j = B (∑ i, (Y.repr X) i • Y i) (Y j)
    rw [hsymm.eq (∑ i, (Y.repr X) i • Y i), map_sum (B (Y j))]
    have hterm : ∀ i : Fin d, B (Y j) ((Y.repr X) i • Y i) = (Y.repr X) i * B (Y j) (Y i) :=
      fun i ↦ by rw [map_smul, smul_eq_mul]
    simp_rw [hterm, hortho]
    simp
  have hparseval : ∀ U V : LeftInvariantDerivation 𝓘(ℝ, E) G,
      (∑ k : Fin d, Y.repr U k * Y.repr V k) = B U V := fun U V ↦ by
    conv_rhs => rw [← Y.sum_repr V]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← hrepr U k, mul_comm]
  have hortho_row : ∀ j l : Fin d,
      (∑ k : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) *
        B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y l)) = if j = l then 1 else 0 := by
    intro j l
    have hflip : ∀ (Z : LeftInvariantDerivation 𝓘(ℝ, E) G) (k : Fin d),
        B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) Z =
          Y.repr (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g⁻¹ Z) k := fun Z k ↦ by
      rw [hrepr]
      have h1 := hAd g⁻¹ (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) Z
      rw [TauCeti.Lie.Ad_inv, LieEquiv.symm_apply_apply, ← TauCeti.Lie.Ad_inv] at h1
      exact h1.symm.trans (hsymm.eq _ _)
    simp_rw [hflip (Y j), hflip (Y l)]
    rw [hparseval, hAd g⁻¹ (Y j) (Y l), hortho j l]
  rw [casimirOpOfBasis_eq_neg_sum_sq m ⇑Y, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp]
  congr 1
  have hcomp_sum : m.rep g ∘L ∑ k : Fin d, infinitesimalRep m (Y k) ∘L infinitesimalRep m (Y k) =
      ∑ k : Fin d, m.rep g ∘L (infinitesimalRep m (Y k) ∘L infinitesimalRep m (Y k)) := by
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  have hsum_comp : (∑ k : Fin d, infinitesimalRep m (Y k) ∘L infinitesimalRep m (Y k)) ∘L m.rep g =
      ∑ k : Fin d, (infinitesimalRep m (Y k) ∘L infinitesimalRep m (Y k)) ∘L m.rep g := by
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.comp_apply, sum_apply]
  rw [hcomp_sum, hsum_comp]
  have hterm : ∀ k : Fin d,
      m.rep g ∘L (infinitesimalRep m (Y k) ∘L infinitesimalRep m (Y k)) =
        (infinitesimalRep m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) ∘L
          infinitesimalRep m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k))) ∘L m.rep g := fun k ↦ by
    rw [← ContinuousLinearMap.comp_assoc, rep_comp_infinitesimalRep,
      ContinuousLinearMap.comp_assoc, rep_comp_infinitesimalRep, ← ContinuousLinearMap.comp_assoc]
  simp_rw [hterm]
  have hsum_comp_ad :
      (∑ k : Fin d, infinitesimalRep m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) ∘L
        infinitesimalRep m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k))) ∘L m.rep g =
      ∑ k : Fin d, (infinitesimalRep m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) ∘L
        infinitesimalRep m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k))) ∘L m.rep g := by
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.comp_apply, sum_apply]
  rw [← hsum_comp_ad]
  have hexp_Ad : ∀ k : Fin d,
      infinitesimalRep m (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) =
        ∑ j : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) •
          infinitesimalRep m (Y j) := fun k ↦ by
    conv_lhs => rw [← Y.sum_repr (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)), infinitesimalRep_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [infinitesimalRep_smul, hrepr]
  apply ContinuousLinearMap.ext; intro v
  simp only [sum_apply, ContinuousLinearMap.comp_apply, hexp_Ad, smul_apply, map_sum]
  have hterm_smul : ∀ (k : Fin d) (r : ℝ) (w : EuclideanSpace ℂ (Fin m.dim)),
      infinitesimalRep m (Y k) (r • w) = r • infinitesimalRep m (Y k) w :=
    fun k r w ↦ ((infinitesimalRep m (Y k)).restrictScalars ℝ).map_smul r w
  have hinner_rewrite : ∀ k : Fin d,
      (∑ j : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) •
        infinitesimalRep m (Y j)
          (∑ l : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y l) •
            infinitesimalRep m (Y l) (m.rep g v))) =
      ∑ j : Fin d, ∑ l : Fin d,
        (B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) *
          B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y l)) •
            infinitesimalRep m (Y j) (infinitesimalRep m (Y l) (m.rep g v)) := fun k ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hterm_smul, smul_smul]
  have houter_rw :
      (∑ k : Fin d, ∑ j : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) •
        (infinitesimalRep m (Y j))
          (∑ l : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y l) •
            (infinitesimalRep m (Y l)) (m.rep g v))) =
      ∑ k : Fin d, ∑ j : Fin d, ∑ l : Fin d,
        (B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) *
          B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y l)) •
            (infinitesimalRep m (Y j)) ((infinitesimalRep m (Y l)) (m.rep g v)) :=
    Finset.sum_congr rfl fun k _ ↦ hinner_rewrite k
  have hlhs_eq :
      (∑ i : Fin d, ∑ x : Fin d, ∑ x_1 : Fin d,
        B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y i)) (Y x_1) •
          infinitesimalRep m (Y x_1)
            (B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y i)) (Y x) •
              infinitesimalRep m (Y x) (m.rep g v))) =
      ∑ k : Fin d, ∑ j : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) •
        infinitesimalRep m (Y j)
          (∑ l : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y l) •
            infinitesimalRep m (Y l) (m.rep g v)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
  rw [hlhs_eq, houter_rw, Finset.sum_comm]
  have hswap2 : (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) *
          B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y l)) •
            infinitesimalRep m (Y j) (infinitesimalRep m (Y l) (m.rep g v))) =
      ∑ j : Fin d, ∑ l : Fin d,
        (∑ k : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) *
          B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y l)) •
            infinitesimalRep m (Y j) (infinitesimalRep m (Y l) (m.rep g v)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_smul.symm
  rw [hswap2]
  have hsimp : (∑ j : Fin d, ∑ l : Fin d,
        (∑ k : Fin d, B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y j) *
          B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (Y k)) (Y l)) •
            infinitesimalRep m (Y j) (infinitesimalRep m (Y l) (m.rep g v))) =
      ∑ j : Fin d, ∑ l : Fin d, (if j = l then (1 : ℝ) else 0) •
        infinitesimalRep m (Y j) (infinitesimalRep m (Y l) (m.rep g v)) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hortho_row j l]
  rw [hsimp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj; simp [Ne.symm hlj]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem casimirOp_comm_rep (m : TauCeti.IrrepModel ℂ G) (g : G) :
    m.rep g ∘L casimirOp (E := E) m = casimirOp (E := E) m ∘L m.rep g :=
  casimirOpOfBasis_comm_rep (lieBilinForm E G) isSymm_lieBilinForm adInvariant_lieBilinForm
    (lieOrthoBasisModel E G) lieBilinForm_lieOrthoBasis m g

omit [CompactSpace G] in
/-- Normalized trace / quadratic Casimir value for a finite family `Y`. -/
noncomputable def casimirValueOfBasis {ι : Type*} [Fintype ι] (m : TauCeti.IrrepModel ℂ G)
    (Y : ι → LeftInvariantDerivation 𝓘(ℝ, E) G) : ℝ :=
  (m.dim : ℝ)⁻¹ * ∑ k : ι, ∑ i : Fin m.dim, ‖infinitesimalRep m (Y k) (m.basis i)‖ ^ 2

omit [CompactSpace G] in
theorem casimirValueOfBasis_def {ι : Type*} [Fintype ι] (m : TauCeti.IrrepModel ℂ G)
    (Y : ι → LeftInvariantDerivation 𝓘(ℝ, E) G) :
    casimirValueOfBasis (E := E) m Y =
      (m.dim : ℝ)⁻¹ * ∑ k : ι, ∑ i : Fin m.dim, ‖infinitesimalRep m (Y k) (m.basis i)‖ ^ 2 := by
  rfl

/-- Nonnegative Casimir / Laplace–Beltrami Schur eigenvalue `ν_m ≥ 0` of `m`. -/
noncomputable def laplaceEigenvalue (m : TauCeti.IrrepModel ℂ G) : ℝ :=
  casimirValueOfBasis m (lieOrthoBasis E G)

theorem laplaceEigenvalue_def (m : TauCeti.IrrepModel ℂ G) :
    laplaceEigenvalue (E := E) m =
      (m.dim : ℝ)⁻¹ * ∑ k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)),
        ∑ i : Fin m.dim, ‖infinitesimalRep m (lieOrthoBasis E G k) (m.basis i)‖ ^ 2 := by rfl

theorem laplaceEigenvalue_nonneg (m : TauCeti.IrrepModel ℂ G) :
    0 ≤ laplaceEigenvalue (E := E) m := by rw [laplaceEigenvalue_def]; positivity

/-- Schur's lemma identifies `casimirOpOfBasis m Y` with `(casimirValueOfBasis m Y : ℂ) • id`
for every `Ad`-invariant symmetric bilinear form `B` and `B`-orthonormal basis `Y`. -/
theorem casimirOpOfBasis_eq_smul_id
    (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) (hsymm : B.IsSymm)
    (hAd : ∀ (g : G) (X Z : LeftInvariantDerivation 𝓘(ℝ, E) G),
      B (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g X) (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g Z) = B X Z)
    {d : ℕ} (Y : Module.Basis (Fin d) ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    (hortho : ∀ j k : Fin d, B (Y j) (Y k) = if j = k then 1 else 0)
    (m : TauCeti.IrrepModel ℂ G) :
    casimirOpOfBasis (E := E) m Y =
      (casimirValueOfBasis (E := E) m Y : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)) := by
  let fInt : ContIntertwiningMap m.rep m.rep :=
    { toContinuousLinearMap := casimirOpOfBasis (E := E) m Y
      isIntertwining' g := (casimirOpOfBasis_comm_rep B hsymm hAd Y hortho m g).symm }
  have hdim_ne : (Module.finrank ℂ (EuclideanSpace ℂ (Fin m.dim)) : ℂ) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]; exact Nat.cast_ne_zero.mpr m.dim_pos.ne'
  have hschur := m.rep.eq_finrank_inv_mul_trace_smul_id_of_isIrreducible
    hdim_ne m.isIrreducible fInt
  change casimirOpOfBasis (E := E) m Y = _ at hschur
  rw [hschur, finrank_euclideanSpace_fin]; congr 1
  have htr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
      (casimirOpOfBasis (E := E) m Y).toLinearMap =
      ∑ i : Fin m.dim, ⟪m.basis i, casimirOpOfBasis (E := E) m Y (m.basis i)⟫_ℂ :=
    (LinearMap.trace_eq_matrix_trace ℂ m.basis.toBasis _).trans <| by
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]
  rw [htr]
  simp only [casimirOpOfBasis, sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  rw [Finset.sum_comm]; simp [casimirValueOfBasis]

theorem casimirOp_eq_laplaceEigenvalue_smul_id (m : TauCeti.IrrepModel ℂ G) :
    casimirOp (E := E) m =
      (laplaceEigenvalue (E := E) m : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)) :=
  casimirOpOfBasis_eq_smul_id (lieBilinForm E G) isSymm_lieBilinForm adInvariant_lieBilinForm
    (lieOrthoBasisModel E G) lieBilinForm_lieOrthoBasis m

theorem existsUnique_casimirOp_eq_smul_id (m : TauCeti.IrrepModel ℂ G) :
    ∃! ν : ℝ, casimirOp (E := E) m =
      (ν : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)) := by
  refine ⟨laplaceEigenvalue (E := E) m, casimirOp_eq_laplaceEigenvalue_smul_id m, fun ν hν ↦ ?_⟩
  let i0 : Fin m.dim := ⟨0, m.dim_pos⟩
  have h1 := ContinuousLinearMap.ext_iff.mp
    (hν.symm.trans (casimirOp_eq_laplaceEigenvalue_smul_id m)) (m.basis i0)
  simp only [smul_apply, ContinuousLinearMap.id_apply] at h1
  have heq : ((ν : ℂ) - (laplaceEigenvalue (E := E) m : ℂ)) • m.basis i0 = 0 := by
    rw [sub_smul, h1, sub_self]
  exact Complex.ofReal_injective
    (sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right (m.basis.orthonormal.ne_zero i0)))

/-- Smooth matrix entries `repEntrySmooth m α β` are eigenfunctions of `posLaplaceBeltrami`
with eigenvalue `laplaceEigenvalue m`. -/
theorem posLaplaceBeltrami_repEntrySmooth (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim) :
    posLaplaceBeltrami (repEntrySmooth (E := E) m α β) =
      (laplaceEigenvalue (E := E) m : ℂ) • repEntrySmooth (E := E) m α β := by
  ext x; rw [posLaplaceBeltrami_apply, complex_smul_apply, repEntrySmooth_apply, smul_eq_mul]
  have h2 : ∀ k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)),
      lieDerivC (lieOrthoBasis E G k)
        (lieDerivC (lieOrthoBasis E G k) (repEntrySmooth (E := E) m α β)) x =
      ⟪m.basis α, m.rep x (infinitesimalRep m (lieOrthoBasis E G k)
        (infinitesimalRep m (lieOrthoBasis E G k) (m.basis β)))⟫_ℂ := fun k ↦ by
    let Xk := lieOrthoBasis E G k
    let proj : (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) →L[ℝ] ℂ :=
      ((innerSL ℂ (m.basis α)).comp
        (ContinuousLinearMap.apply ℂ _ (infinitesimalRep m Xk (m.basis β)))).restrictScalars ℝ
    have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        fun y ↦ ⟪m.basis α, m.rep y (infinitesimalRep m Xk (m.basis β))⟫_ℂ :=
      proj.contMDiff.comp (IrrepModel.contMDiff_rep m)
    have h1 : lieDerivC Xk (repEntrySmooth (E := E) m α β) =
        ⟨fun y ↦ ⟪m.basis α, m.rep y (infinitesimalRep m Xk (m.basis β))⟫_ℂ, hsm⟩ := by
      ext y; exact lieDerivC_repEntrySmooth m Xk α β y
    rw [h1]
    exact lieDerivC_inner_rep_apply m Xk (m.basis α)
      (infinitesimalRep m Xk (m.basis β)) x hsm
  simp_rw [h2, ← inner_sum, ← map_sum, ← inner_neg_right, ← map_neg]
  have hcas : -(∑ k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)),
      infinitesimalRep m (lieOrthoBasis E G k)
        (infinitesimalRep m (lieOrthoBasis E G k) (m.basis β))) =
      casimirOp (E := E) m (m.basis β) := by
    rw [casimirOp, casimirOpOfBasis_eq_neg_sum_sq]; simp
  rw [hcas, casimirOp_eq_laplaceEigenvalue_smul_id, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, inner_smul_right]

private lemma casimirValueOfBasis_le_mul {d₁ d₂ : ℕ}
    (B₁ : Module.Basis (Fin d₁) ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    (B₂ : Module.Basis (Fin d₂) ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    (m : TauCeti.IrrepModel ℂ G) :
    casimirValueOfBasis (E := E) m B₁ ≤
      (∑ k : Fin d₁, ∑ j : Fin d₂, (B₂.repr (B₁ k) j) ^ 2) *
        casimirValueOfBasis (E := E) m B₂ := by
  have hvec : ∀ (k : Fin d₁) (v : EuclideanSpace ℂ (Fin m.dim)),
      ‖infinitesimalRep m (B₁ k) v‖ ^ 2 ≤
        (∑ j : Fin d₂, (B₂.repr (B₁ k) j) ^ 2) *
          ∑ j : Fin d₂, ‖infinitesimalRep m (B₂ j) v‖ ^ 2 :=
    fun k v ↦ by
      conv_lhs => rw [← B₂.sum_repr (B₁ k), infinitesimalRep_sum]
      simp only [sum_apply, infinitesimalRep_smul, smul_apply]
      have htri : ‖∑ j, B₂.repr (B₁ k) j • infinitesimalRep m (B₂ j) v‖ ≤
          ∑ j, |B₂.repr (B₁ k) j| * ‖infinitesimalRep m (B₂ j) v‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
      simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ |B₂.repr (B₁ k) j|) (fun j ↦ ‖infinitesimalRep m (B₂ j) v‖)
  rw [casimirValueOfBasis, casimirValueOfBasis, mul_left_comm]
  gcongr
  calc (∑ k : Fin d₁, ∑ i : Fin m.dim, ‖infinitesimalRep m (B₁ k) (m.basis i)‖ ^ 2)
      ≤ ∑ k : Fin d₁, ∑ i : Fin m.dim,
          (∑ j : Fin d₂, (B₂.repr (B₁ k) j) ^ 2) *
            ∑ j : Fin d₂, ‖infinitesimalRep m (B₂ j) (m.basis i)‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hvec k (m.basis i)
    _ = ∑ k : Fin d₁, (∑ j : Fin d₂, (B₂.repr (B₁ k) j) ^ 2) *
          ∑ i : Fin m.dim, ∑ j : Fin d₂, ‖infinitesimalRep m (B₂ j) (m.basis i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ k : Fin d₁, ∑ j : Fin d₂, (B₂.repr (B₁ k) j) ^ 2) *
          ∑ j : Fin d₂, ∑ i : Fin m.dim, ‖infinitesimalRep m (B₂ j) (m.basis i)‖ ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun i j ↦ ‖infinitesimalRep m (B₂ j) (m.basis i)‖ ^ 2)]

/-- Equivalence of `1 + ν_m` across any other symmetric positive-definite bilinear form `B'` and
orthonormal basis `Y` of `LeftInvariantDerivation 𝓘(ℝ, E) G` with constants independent of `m`. -/
theorem exists_casimirValueOfBasis_equiv {d : ℕ}
    (Y : Module.Basis (Fin d) ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ m : TauCeti.IrrepModel ℂ G,
      c₁ * (1 + laplaceEigenvalue (E := E) m) ≤ 1 + casimirValueOfBasis (E := E) m Y ∧
        1 + casimirValueOfBasis (E := E) m Y ≤ c₂ * (1 + laplaceEigenvalue (E := E) m) := by
  let X := lieOrthoBasisModel E G
  let M₁ : ℝ := ∑ j, ∑ k : Fin d, (Y.repr (X j) k) ^ 2
  let M₂ : ℝ := ∑ k : Fin d, ∑ j, (X.repr (Y k) j) ^ 2
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hM₂_nn : 0 ≤ M₂ := by positivity
  refine ⟨(1 + M₁)⁻¹, 1 + M₂, by positivity, ?_, fun m ↦ ?_⟩
  · linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + M₁)]
  · have hub : casimirValueOfBasis (E := E) m Y ≤ M₂ * laplaceEigenvalue (E := E) m :=
      casimirValueOfBasis_le_mul Y X m
    have hlb : laplaceEigenvalue (E := E) m ≤ M₁ * casimirValueOfBasis (E := E) m Y :=
      casimirValueOfBasis_le_mul X Y m
    have hν_nn : 0 ≤ laplaceEigenvalue (E := E) m := laplaceEigenvalue_nonneg m
    have hν'_nn : 0 ≤ casimirValueOfBasis (E := E) m Y := by rw [casimirValueOfBasis]; positivity
    exact ⟨(inv_mul_le_iff₀ (by positivity)).mpr (by nlinarith), by nlinarith⟩

/-- Japanese bracket $\langle \xi \rangle := (1 + \nu_\xi)^{1/2}$ on `TauCeti.IrrepClass ℂ G`. -/
noncomputable def japaneseBracket (ξ : TauCeti.IrrepClass ℂ G) : ℝ :=
  Real.sqrt (1 + laplaceEigenvalue (E := E) ξ.model)

theorem japaneseBracket_def (ξ : TauCeti.IrrepClass ℂ G) :
    japaneseBracket (E := E) ξ = Real.sqrt (1 + laplaceEigenvalue (E := E) ξ.model) := by rfl

theorem one_le_japaneseBracket (ξ : TauCeti.IrrepClass ℂ G) :
    1 ≤ japaneseBracket (E := E) ξ := by
  rw [japaneseBracket_def]
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (laplaceEigenvalue_nonneg ξ.model))

theorem japaneseBracket_pos (ξ : TauCeti.IrrepClass ℂ G) :
    0 < japaneseBracket (E := E) ξ :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket ξ)

@[simp]
theorem sq_japaneseBracket (ξ : TauCeti.IrrepClass ℂ G) :
    japaneseBracket (E := E) ξ ^ 2 = 1 + laplaceEigenvalue (E := E) ξ.model :=
  Real.sq_sqrt (by linarith [laplaceEigenvalue_nonneg (E := E) ξ.model])

end LaplaceBeltramiAndCasimir

end Papers.arxiv_2505_16958
