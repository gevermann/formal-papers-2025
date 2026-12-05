module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan-Hung Kuan, Jr-Shin Li, "EBIF: Exact
   Bilinearization Iterative Form for Control-Affine Nonlinear Systems", arXiv:2512.17036v1,
   https://arxiv.org/abs/2512.17036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17036.Defs
public import Papers.arxiv_2512_17036.EBIF
public import Papers.arxiv_2512_17036.LieRank
public import Papers.arxiv_2512_17036.Reachability

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Worked Examples and Section V Formulas for EBIF

This module formalizes the concrete worked examples, Lie-algebra rank calculation, domain erratum
verification, and Section V trajectory/propagation formulas from Kuan and Li (`arXiv:2512.17036`).
All results are proved under standard Lean axioms.

## Main declarations

- **Example 1 (`ex:unicycle_derive`)**: `unicycleSystem`, `unicycleEmbedding`, `unicycleBilinear`,
  `unicycleEmbedding_isSmoothEmbedding`, `unicycle_isExactBilinearizationPair`,
  `unicycle_isExactBilinearizable`.
- **Example 2 (`ex:ebif`)**:
  - Coordinate-initialized EBIF sequence: `unicycleSpan6`, `unicycle_ebifSeq_one`,
    `unicycle_ebifSeq_two`, `unicycle_ebifModule_eq`, `unicycle_ebifModule_finrank`.
  - Alternative 4D initialization and domain erratum: `unicycleSpan4`, `unicycle_tilde_ebifSeq_one`,
    `unicycle_tilde_ebifModule_eq`, `unicycle_tilde_ebifModule_finrank`, `unicyclePsiTilde`,
    `unicycleBilinear4`, `unicyclePsiTilde_isPsiRelated`, `unicyclePsiTilde_isImmersion`,
    `unicyclePsiTilde_not_injective`, `unicyclePsiTilde_not_isSmoothEmbedding`,
    `unicyclePsiTilde_injOn_strip`.
- **Section IV Unicycle Lie Rank**: `unicycle_lieBracket_apply`, `unicycle_lieAlgebraAt_finrank`,
  `unicycleBilinear_lieAlgebraAt_finrank`.
- **Example 3 (`ex:liftingexample`)**: `liftingSystem`, `liftingEmbedding`, `liftingInhomBilinear`,
  `liftingSystem_controllable`, `liftingEmbedding_isSmoothEmbedding`,
  `liftingEmbedding_isPsiRelated`, `lifting_isExactBilinearizationPair`,
  `lifting_target_not_in_range`.
- **Section V.A Explicit Koopman Example (`eq:simulation1`)**: `koopmanSystem`, `koopmanSol`,
  `koopmanBilinear`, `koopmanFlowMatrix`, `koopmanFlowMatrix_eq_exp`, `koopmanSol_eq_proj_exp`,
  `koopmanEmbeddingTilde`, `koopmanBilinearTilde`, `koopmanProjTilde`,
  `koopmanTilde_isExactBilinearizationPair`, `koopmanSol_eq_projTilde_exp`.
- **Section V.C Piecewise-Constant Control Formula (`eq:piecewisecontrol`)**:
  `bilinearStepMatrix`, `piecewiseFlowMatrix`, `piecewiseFlowMatrix_eq_list_prod`,
  `bilinear_constant_control_flow`, `bilinear_piecewise_constant_flow`,
  `exactBilinearization_piecewise_constant_flow`.
-/

@[expose] public section

namespace Papers.arxiv_2512_17036

open scoped Manifold ContDiff Matrix Matrix.Norms.Operator
open Set Filter

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Auxiliary Lie-derivative and calculus lemmas -/

private theorem lieDeriv_coord_apply {n : ℕ} (τ : (Fin n → ℝ) → (Fin n → ℝ))
    (i : Fin n) (x : Fin n → ℝ) :
    Dynamics.lieDeriv τ (fun y : Fin n → ℝ ↦ y i) x = τ x i := by
  have hproj :
      fderiv ℝ (fun y : Fin n → ℝ ↦ y i) x =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.fderiv
  rw [Dynamics.lieDeriv_def, hproj]
  rfl

private theorem lieDeriv_const_apply {n : ℕ} (τ : (Fin n → ℝ) → (Fin n → ℝ))
    (c : ℝ) (x : Fin n → ℝ) :
    Dynamics.lieDeriv τ (fun _ : Fin n → ℝ ↦ c) x = 0 := by
  rw [Dynamics.lieDeriv_def, (hasFDerivAt_const c x).fderiv]
  rfl

private theorem lieDeriv_cos_coord_apply {n : ℕ} (τ : (Fin n → ℝ) → (Fin n → ℝ))
    (i : Fin n) (x : Fin n → ℝ) :
    Dynamics.lieDeriv τ (fun y : Fin n → ℝ ↦ Real.cos (y i)) x =
      -Real.sin (x i) * τ x i := by
  have hfd := (Real.hasDerivAt_cos (x i)).comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  rw [Dynamics.lieDeriv_def,
    show (fun y : Fin n → ℝ ↦ Real.cos (y i)) =
      Real.cos ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) from rfl,
    hfd.fderiv]
  simp

private theorem lieDeriv_sin_coord_apply {n : ℕ} (τ : (Fin n → ℝ) → (Fin n → ℝ))
    (i : Fin n) (x : Fin n → ℝ) :
    Dynamics.lieDeriv τ (fun y : Fin n → ℝ ↦ Real.sin (y i)) x =
      Real.cos (x i) * τ x i := by
  have hfd := (Real.hasDerivAt_sin (x i)).comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  rw [Dynamics.lieDeriv_def,
    show (fun y : Fin n → ℝ ↦ Real.sin (y i)) =
      Real.sin ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) from rfl,
    hfd.fderiv]
  simp

private theorem lieDeriv_sq_coord_apply {n : ℕ} (τ : (Fin n → ℝ) → (Fin n → ℝ))
    (i : Fin n) (x : Fin n → ℝ) :
    Dynamics.lieDeriv τ (fun y : Fin n → ℝ ↦ (y i) ^ 2) x =
      2 * x i * τ x i := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x i) (x i) := by
    simpa using hasDerivAt_pow 2 (x i)
  have hfd := hpow.comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  rw [Dynamics.lieDeriv_def,
    show (fun y : Fin n → ℝ ↦ (y i) ^ 2) =
      (fun t : ℝ ↦ t ^ 2) ∘
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) from rfl,
    hfd.fderiv]
  simp

private theorem smoothFun_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SmoothFun n) (x : Fin n → ℝ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (f a x + ·) ih

private theorem hasDerivAt_matrix_of {r : ℕ} {Φ : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {Φ' : Matrix (Fin r) (Fin r) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ Φ s i j) (Φ' i j) t) :
    HasDerivAt Φ Φ' t := by
  let toMat : (Fin r → Fin r → ℝ) →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact toMat.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j)

/-! ### 1. Example 1 (`ex:unicycle_derive`): Unicycle Dynamics and 6D Bilinearization -/

/-- **Example 1 (`ex:unicycle_derive`)**: The unicycle control-affine nonlinear system on
$\mathbb{R}^3$ with zero drift and control vector fields
$g_1(x) = (\cos x_3, \sin x_3, 0)'$ and $g_2(x) = (0, 0, 1)'$. -/
noncomputable def unicycleSystem : ControlAffineSystem 3 2 where
  drift := fun _ ↦ 0
  controls := ![fun x ↦ ![Real.cos (x 2), Real.sin (x 2), 0], fun _ ↦ ![0, 0, 1]]
  contDiff_drift := contDiff_const
  contDiff_controls := by
    intro i
    fin_cases i
    · refine contDiff_pi.mpr fun j ↦ ?_
      fin_cases j
      · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)
      · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)
      · exact contDiff_const
    · exact contDiff_const

@[simp]
theorem unicycleSystem_drift (x : Fin 3 → ℝ) :
    unicycleSystem.drift x = 0 :=
  rfl

@[simp]
theorem unicycleSystem_controls_zero (x : Fin 3 → ℝ) :
    unicycleSystem.controls 0 x = ![Real.cos (x 2), Real.sin (x 2), 0] :=
  rfl

@[simp]
theorem unicycleSystem_controls_one (x : Fin 3 → ℝ) :
    unicycleSystem.controls 1 x = ![0, 0, 1] :=
  rfl

/-- **Example 1 (`ex:unicycle_derive`)**: The smooth embedding
$\Psi : \mathbb{R}^3 \hookrightarrow \mathbb{R}^6$,
$x \mapsto (x_1, x_2, x_3, \cos x_3, \sin x_3, 1)'$. -/
noncomputable def unicycleEmbedding (x : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![x 0, x 1, x 2, Real.cos (x 2), Real.sin (x 2), 1]

/-- **Example 1 (`ex:unicycle_derive`)**: The 6-dimensional homogeneous bilinear representation
$\dot{z} = u_1 B_1 z + u_2 B_2 z$ of the unicycle with $B_1 = e_1 e_4' + e_2 e_5'$ and
$B_2 = e_3 e_6' - e_4 e_5' + e_5 e_4'$. -/
def unicycleBilinear : BilinearSystem 6 2 where
  A := 0
  B := fun i ↦
    match i with
    | ⟨0, _⟩ => Matrix.of fun a b ↦
        if (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4) then (1 : ℝ) else 0
    | ⟨1, _⟩ => Matrix.of fun a b ↦
        if (a = 2 ∧ b = 5) ∨ (a = 4 ∧ b = 3) then (1 : ℝ)
        else if a = 3 ∧ b = 4 then -1 else 0

/-- Smoothness of the 6D unicycle lifting map `unicycleEmbedding`. -/
theorem unicycleEmbedding_contDiff : ContDiff ℝ ∞ unicycleEmbedding := by
  refine contDiff_pi.mpr fun j ↦ ?_
  fin_cases j
  · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
  · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
  · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2
  · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)
  · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)
  · exact contDiff_const

/-- **Example 1 (`ex:unicycle_derive`)**: The map `unicycleEmbedding` is a smooth embedding
$\mathbb{R}^3 \hookrightarrow \mathbb{R}^6$. -/
theorem unicycleEmbedding_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 6 → ℝ) ∞ unicycleEmbedding := by
  let π : (Fin 6 → ℝ) → (Fin 3 → ℝ) := fun z ↦ ![z 0, z 1, z 2]
  have hπ : ContDiff ℝ ∞ π := by
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 0
    · exact contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 1
    · exact contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 2
  exact isSmoothEmbedding_of_smooth_leftInverse unicycleEmbedding_contDiff hπ fun x ↦ by
    ext j; fin_cases j <;> rfl

/-- **Example 1 (`ex:unicycle_derive`)**: `(unicycleSystem, unicycleBilinear, unicycleEmbedding)`
forms an exact bilinearization pair. -/
theorem unicycle_isExactBilinearizationPair :
    IsExactBilinearizationPair unicycleSystem unicycleBilinear unicycleEmbedding := by
  rw [isExactBilinearizationPair_iff_isPsiRelated]
  have hdiff : Differentiable ℝ unicycleEmbedding :=
    unicycleEmbedding_contDiff.differentiable (by simp)
  refine ⟨unicycleEmbedding_isSmoothEmbedding, ?_, ?_⟩
  · intro x; ext j
    rw [(pushforward_coord_eq hdiff unicycleSystem.drift x j).1]
    simp [unicycleBilinear, unicycleSystem, Dynamics.lieDeriv_def]
  · intro i x; ext j
    rw [(pushforward_coord_eq hdiff (unicycleSystem.controls i) x j).1]
    fin_cases i <;> fin_cases j <;>
      simp [unicycleEmbedding, unicycleBilinear, unicycleSystem, Matrix.mulVec, dotProduct,
        lieDeriv_cos_coord_apply, lieDeriv_sin_coord_apply]

/-- **Example 1 (`ex:unicycle_derive`)**: The unicycle system is exactly bilinearizable. -/
theorem unicycle_isExactBilinearizable : IsExactBilinearizable unicycleSystem :=
  isExactBilinearizable_of_isExactBilinearizationPair unicycle_isExactBilinearizationPair

/-! ### 2. Example 2 (`ex:ebif`): EBIF Sequences for the Unicycle and Domain Erratum -/

/-- The smooth function $x \mapsto \cos(x_3)$ on $\mathbb{R}^3$. -/
noncomputable def cosCoord : SmoothFun 3 :=
  SmoothFun.ofContDiff (fun x : Fin 3 → ℝ ↦ Real.cos (x 2))
    (Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2))

/-- The smooth function $x \mapsto \sin(x_3)$ on $\mathbb{R}^3$. -/
noncomputable def sinCoord : SmoothFun 3 :=
  SmoothFun.ofContDiff (fun x : Fin 3 → ℝ ↦ Real.sin (x 2))
    (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2))

/-- The constant function $x \mapsto 1$ on $\mathbb{R}^3$. -/
def oneCoord : SmoothFun 3 :=
  SmoothFun.ofContDiff (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) contDiff_const

@[simp] theorem cosCoord_apply (x : Fin 3 → ℝ) : cosCoord x = Real.cos (x 2) := rfl
@[simp] theorem sinCoord_apply (x : Fin 3 → ℝ) : sinCoord x = Real.sin (x 2) := rfl
@[simp] theorem oneCoord_apply (x : Fin 3 → ℝ) : oneCoord x = 1 := rfl

/-- The 6-dimensional subspace $\mathrm{span}\{x_1, x_2, x_3, \cos x_3, \sin x_3, 1\}$ from
Example 2 (`ex:ebif`). -/
noncomputable def unicycleSpan6 : Submodule ℝ (SmoothFun 3) :=
  Submodule.span ℝ
    {coordSmoothFun 3 0, coordSmoothFun 3 1, coordSmoothFun 3 2, cosCoord, sinCoord, oneCoord}

/-- The 4-dimensional subspace
$\widetilde{\Gamma}_0 = \mathrm{span}\{x_1, x_2, \cos x_3, \sin x_3\}$ from Example 2
(`ex:ebif`). -/
noncomputable def unicycleSpan4 : Submodule ℝ (SmoothFun 3) :=
  Submodule.span ℝ {coordSmoothFun 3 0, coordSmoothFun 3 1, cosCoord, sinCoord}

private theorem lieDeriv_unicycle_g1_coord0 :
    lieDerivLinearMap (unicycleSystem.contDiff_vectorFields (some 0)) (coordSmoothFun 3 0) =
      cosCoord := by
  ext x; exact lieDeriv_coord_apply (unicycleSystem.controls 0) 0 x

private theorem lieDeriv_unicycle_g1_coord1 :
    lieDerivLinearMap (unicycleSystem.contDiff_vectorFields (some 0)) (coordSmoothFun 3 1) =
      sinCoord := by
  ext x; exact lieDeriv_coord_apply (unicycleSystem.controls 0) 1 x

private theorem lieDeriv_unicycle_g2_coord2 :
    lieDerivLinearMap (unicycleSystem.contDiff_vectorFields (some 1)) (coordSmoothFun 3 2) =
      oneCoord := by
  ext x; exact lieDeriv_coord_apply (unicycleSystem.controls 1) 2 x

private theorem lieDeriv_unicycle_g2_cos :
    lieDerivLinearMap (unicycleSystem.contDiff_vectorFields (some 1)) cosCoord = -sinCoord := by
  ext x
  change Dynamics.lieDeriv (unicycleSystem.controls 1) (fun y : Fin 3 → ℝ ↦ Real.cos (y 2)) x =
    -Real.sin (x 2)
  rw [lieDeriv_cos_coord_apply]; simp

private theorem lieDeriv_unicycle_g2_sin :
    lieDerivLinearMap (unicycleSystem.contDiff_vectorFields (some 1)) sinCoord = cosCoord := by
  ext x
  change Dynamics.lieDeriv (unicycleSystem.controls 1) (fun y : Fin 3 → ℝ ↦ Real.sin (y 2)) x =
    Real.cos (x 2)
  rw [lieDeriv_sin_coord_apply]; simp

private theorem unicycleSpan6_isFamilyLieInvariant :
    IsFamilyLieInvariant unicycleSystem.contDiff_vectorFields unicycleSpan6 := by
  intro i
  rw [isLieInvariant_def, unicycleSpan6, lieDerivSubmodule_span, Submodule.span_le]
  rintro _ ⟨γ, hγ, rfl⟩
  have hmem : ∀ v ∈ ({coordSmoothFun 3 0, coordSmoothFun 3 1, coordSmoothFun 3 2,
      cosCoord, sinCoord, oneCoord} : Set (SmoothFun 3)), v ∈ unicycleSpan6 :=
    fun _ hv ↦ Submodule.subset_span hv
  have hzero : ∀ {f : SmoothFun 3}, f = 0 → f ∈ unicycleSpan6 := fun h ↦
    h ▸ unicycleSpan6.zero_mem
  cases i with
  | none =>
      exact hzero (by ext x; simp [lieDerivLinearMap_apply, Dynamics.lieDeriv_def])
  | some j =>
      fin_cases j
      · rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [lieDeriv_unicycle_g1_coord0]; exact hmem _ (by simp)
        · rw [lieDeriv_unicycle_g1_coord1]; exact hmem _ (by simp)
        · exact hzero (by ext x; exact lieDeriv_coord_apply (unicycleSystem.controls 0) 2 x)
        · exact hzero (by
            ext x
            change Dynamics.lieDeriv (unicycleSystem.controls 0)
              (fun y : Fin 3 → ℝ ↦ Real.cos (y 2)) x = 0
            rw [lieDeriv_cos_coord_apply]; simp)
        · exact hzero (by
            ext x
            change Dynamics.lieDeriv (unicycleSystem.controls 0)
              (fun y : Fin 3 → ℝ ↦ Real.sin (y 2)) x = 0
            rw [lieDeriv_sin_coord_apply]; simp)
        · exact hzero (by
            ext x
            change Dynamics.lieDeriv (unicycleSystem.controls 0) (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) x = 0
            exact lieDeriv_const_apply _ 1 x)
      · rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hzero (by ext x; exact lieDeriv_coord_apply (unicycleSystem.controls 1) 0 x)
        · exact hzero (by ext x; exact lieDeriv_coord_apply (unicycleSystem.controls 1) 1 x)
        · rw [lieDeriv_unicycle_g2_coord2]; exact hmem _ (by simp)
        · rw [lieDeriv_unicycle_g2_cos]; exact unicycleSpan6.neg_mem (hmem _ (by simp))
        · rw [lieDeriv_unicycle_g2_sin]; exact hmem _ (by simp)
        · exact hzero (by
            ext x
            change Dynamics.lieDeriv (unicycleSystem.controls 1) (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) x = 0
            exact lieDeriv_const_apply _ 1 x)

/-- **Example 2 (`ex:ebif`, Part (a))**: For $\Gamma_0 = \mathrm{span}\{x_1, x_2, x_3\}$, the
first EBIF iterate equals $\mathrm{span}\{x_1, x_2, x_3, \cos x_3, \sin x_3, 1\}$. -/
theorem unicycle_ebifSeq_one :
    ebifSeq unicycleSystem.contDiff_vectorFields (coordSubmodule 3) 1 = unicycleSpan6 := by
  have hcoord_le : coordSubmodule 3 ≤ unicycleSpan6 := by
    rw [coordSubmodule_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> exact Submodule.subset_span (by simp)
  refine le_antisymm ?_ ?_
  · rw [ebifSeq_succ, ebifSeq_zero]
    exact sup_le hcoord_le (iSup_le fun i ↦
      (lieDerivSubmodule_mono _ hcoord_le).trans (unicycleSpan6_isFamilyLieInvariant i))
  · rw [unicycleSpan6, Submodule.span_le]
    intro γ hγ
    have h01 :
        coordSubmodule 3 ≤ ebifSeq unicycleSystem.contDiff_vectorFields (coordSubmodule 3) 1 :=
      ebifSeq_le_succ _ _ 0
    rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h01 (coordSmoothFun_mem_coordSubmodule 0)
    · exact h01 (coordSmoothFun_mem_coordSubmodule 1)
    · exact h01 (coordSmoothFun_mem_coordSubmodule 2)
    · rw [← lieDeriv_unicycle_g1_coord0]
      exact lieDerivSubmodule_ebifSeq_le _ _ (some 0) 0
        (lieDeriv_mem_lieDerivSubmodule _ (coordSmoothFun_mem_coordSubmodule 0))
    · rw [← lieDeriv_unicycle_g1_coord1]
      exact lieDerivSubmodule_ebifSeq_le _ _ (some 0) 0
        (lieDeriv_mem_lieDerivSubmodule _ (coordSmoothFun_mem_coordSubmodule 1))
    · rw [← lieDeriv_unicycle_g2_coord2]
      exact lieDerivSubmodule_ebifSeq_le _ _ (some 1) 0
        (lieDeriv_mem_lieDerivSubmodule _ (coordSmoothFun_mem_coordSubmodule 2))

private theorem unicycle_ebifSeq_succ (k : ℕ) :
    ebifSeq unicycleSystem.contDiff_vectorFields (coordSubmodule 3) (k + 1) = unicycleSpan6 := by
  induction k with
  | zero => exact unicycle_ebifSeq_one
  | succ k ih =>
      rw [ebifSeq_succ, ih]
      exact sup_eq_left.mpr (iSup_le fun i ↦ unicycleSpan6_isFamilyLieInvariant i)

/-- **Example 2 (`ex:ebif`, Part (a))**: The coordinate-initialized EBIF sequence stabilizes at
step 1: $\Gamma_2 = \Gamma_1$. -/
theorem unicycle_ebifSeq_two :
    ebifSeq unicycleSystem.contDiff_vectorFields (coordSubmodule 3) 2 = unicycleSpan6 :=
  unicycle_ebifSeq_succ 1

/-- **Example 2 (`ex:ebif`, Part (a))**: The coordinate-initialized EBIF module equals
$\Gamma^* = \mathrm{span}\{x_1, x_2, x_3, \cos x_3, \sin x_3, 1\}$. -/
theorem unicycle_ebifModule_eq :
    ebifModule unicycleSystem.contDiff_vectorFields (coordSubmodule 3) = unicycleSpan6 := by
  refine le_antisymm ?_ (unicycle_ebifSeq_one ▸ ebifSeq_le_ebifModule _ _ 1)
  rw [ebifModule_def]
  refine iSup_le fun k ↦ ?_
  cases k with
  | zero => exact unicycle_ebifSeq_one ▸ ebifSeq_le_succ _ _ 0
  | succ k => exact (unicycle_ebifSeq_succ k).le

private noncomputable def unicycleBasis6Vec : Fin 6 → SmoothFun 3 :=
  ![coordSmoothFun 3 0, coordSmoothFun 3 1, coordSmoothFun 3 2, cosCoord, sinCoord, oneCoord]

private theorem unicycleBasis6Vec_linearIndependent :
    LinearIndependent ℝ unicycleBasis6Vec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval : ∀ x : Fin 3 → ℝ,
      c 0 * x 0 + c 1 * x 1 + c 2 * x 2 +
        c 3 * Real.cos (x 2) + c 4 * Real.sin (x 2) + c 5 = 0 := by
    intro x
    have h0 : (∑ i : Fin 6, c i • unicycleBasis6Vec i) x = 0 := by rw [hc]; rfl
    rw [smoothFun_sum_apply, Fin.sum_univ_six] at h0
    change c 0 * x 0 + c 1 * x 1 + c 2 * x 2 +
      c 3 * Real.cos (x 2) + c 4 * Real.sin (x 2) + c 5 * 1 = 0 at h0
    linarith
  have h000 := heval ![0, 0, 0]
  have h100 := heval ![1, 0, 0]
  have h010 := heval ![0, 1, 0]
  have hpi := heval ![0, 0, Real.pi]
  have h2pi := heval ![0, 0, 2 * Real.pi]
  have hpi2 := heval ![0, 0, Real.pi / 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_zero,
    Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.sin_two_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h000 h100 h010 hpi h2pi hpi2
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 :=
    (mul_eq_zero.mp (show 2 * Real.pi * c 2 = 0 by linarith)).resolve_left (by positivity)
  have hc3 : c 3 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  intro i; fin_cases i <;> assumption

/-- **Example 2 (`ex:ebif`, Part (a))**: The coordinate-initialized EBIF module of the unicycle
has dimension $6$. -/
theorem unicycle_ebifModule_finrank :
    Module.finrank ℝ (ebifModule unicycleSystem.contDiff_vectorFields (coordSubmodule 3)) = 6 := by
  rw [unicycle_ebifModule_eq]
  have hrange :
      Set.range unicycleBasis6Vec =
        {coordSmoothFun 3 0, coordSmoothFun 3 1, coordSmoothFun 3 2,
          cosCoord, sinCoord, oneCoord} := by
    ext γ
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [unicycleBasis6Vec],
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl
                 · exact ⟨0, rfl⟩
                 · exact ⟨1, rfl⟩
                 · exact ⟨2, rfl⟩
                 · exact ⟨3, rfl⟩
                 · exact ⟨4, rfl⟩
                 · exact ⟨5, rfl⟩⟩
  rw [unicycleSpan6, ← hrange, finrank_span_eq_card unicycleBasis6Vec_linearIndependent]
  simp

private theorem unicycleSpan4_isFamilyLieInvariant :
    IsFamilyLieInvariant unicycleSystem.contDiff_vectorFields unicycleSpan4 := by
  intro i
  rw [isLieInvariant_def, unicycleSpan4, lieDerivSubmodule_span, Submodule.span_le]
  rintro _ ⟨γ, hγ, rfl⟩
  have hmem : ∀ v ∈ ({coordSmoothFun 3 0, coordSmoothFun 3 1, cosCoord, sinCoord} :
      Set (SmoothFun 3)), v ∈ unicycleSpan4 :=
    fun _ hv ↦ Submodule.subset_span hv
  have hzero : ∀ {f : SmoothFun 3}, f = 0 → f ∈ unicycleSpan4 := fun h ↦
    h ▸ unicycleSpan4.zero_mem
  cases i with
  | none =>
      exact hzero (by ext x; simp [lieDerivLinearMap_apply, Dynamics.lieDeriv_def])
  | some j =>
      fin_cases j
      · rcases hγ with rfl | rfl | rfl | rfl
        · rw [lieDeriv_unicycle_g1_coord0]; exact hmem _ (by simp)
        · rw [lieDeriv_unicycle_g1_coord1]; exact hmem _ (by simp)
        · exact hzero (by
            ext x
            change Dynamics.lieDeriv (unicycleSystem.controls 0)
              (fun y : Fin 3 → ℝ ↦ Real.cos (y 2)) x = 0
            rw [lieDeriv_cos_coord_apply]; simp)
        · exact hzero (by
            ext x
            change Dynamics.lieDeriv (unicycleSystem.controls 0)
              (fun y : Fin 3 → ℝ ↦ Real.sin (y 2)) x = 0
            rw [lieDeriv_sin_coord_apply]; simp)
      · rcases hγ with rfl | rfl | rfl | rfl
        · exact hzero (by ext x; exact lieDeriv_coord_apply (unicycleSystem.controls 1) 0 x)
        · exact hzero (by ext x; exact lieDeriv_coord_apply (unicycleSystem.controls 1) 1 x)
        · rw [lieDeriv_unicycle_g2_cos]; exact unicycleSpan4.neg_mem (hmem _ (by simp))
        · rw [lieDeriv_unicycle_g2_sin]; exact hmem _ (by simp)

/-- **Example 2 (`ex:ebif`, Part (b))**: For $\widetilde{\Gamma}_0 =
\mathrm{span}\{x_1, x_2, \cos x_3, \sin x_3\}$, the EBIF sequence stabilizes immediately at
$\widetilde{\Gamma}_1 = \widetilde{\Gamma}_0$. -/
theorem unicycle_tilde_ebifSeq_one :
    ebifSeq unicycleSystem.contDiff_vectorFields unicycleSpan4 1 = unicycleSpan4 :=
  ebifSeq_eq_of_isFamilyLieInvariant _ unicycleSpan4_isFamilyLieInvariant 1

/-- **Example 2 (`ex:ebif`, Part (b))**: The alternative EBIF module equals
$\widetilde{\Gamma}^* = \widetilde{\Gamma}_0$. -/
theorem unicycle_tilde_ebifModule_eq :
    ebifModule unicycleSystem.contDiff_vectorFields unicycleSpan4 = unicycleSpan4 :=
  ebifModule_eq_of_isFamilyLieInvariant _ unicycleSpan4_isFamilyLieInvariant

/-- **Example 2 (`ex:ebif`, Part (b))**: The alternative EBIF module $\widetilde{\Gamma}^*$ has
dimension $4$. -/
theorem unicycle_tilde_ebifModule_finrank :
    Module.finrank ℝ (ebifModule unicycleSystem.contDiff_vectorFields unicycleSpan4) = 4 := by
  rw [unicycle_tilde_ebifModule_eq]
  let idx : Fin 4 → Fin 6 := ![0, 1, 3, 4]
  have hidx : Function.Injective idx := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [idx] at hab ⊢
  have hli4 : LinearIndependent ℝ (unicycleBasis6Vec ∘ idx) :=
    unicycleBasis6Vec_linearIndependent.comp idx hidx
  have hrange :
      Set.range (unicycleBasis6Vec ∘ idx) =
        {coordSmoothFun 3 0, coordSmoothFun 3 1, cosCoord, sinCoord} := by
    ext γ
    simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [idx, unicycleBasis6Vec],
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl
                 · exact ⟨0, rfl⟩
                 · exact ⟨1, rfl⟩
                 · exact ⟨2, rfl⟩
                 · exact ⟨3, rfl⟩⟩
  rw [unicycleSpan4, ← hrange, finrank_span_eq_card hli4]
  simp

/-- **Example 2 (`ex:ebif`, Part (b))**: The 4-dimensional lifting map
$\widetilde{\Psi} : \mathbb{R}^3 \to \mathbb{R}^4$,
$x \mapsto (x_1, x_2, \cos x_3, \sin x_3)'$. -/
noncomputable def unicyclePsiTilde (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![x 0, x 1, Real.cos (x 2), Real.sin (x 2)]

/-- **Example 2 (`ex:ebif`, Part (b))**: The 4-dimensional bilinear subsystem
$\dot{z} = u_1 B_1 z + u_2 B_2 z$ corresponding to $\widetilde{\Psi}$. -/
def unicycleBilinear4 : BilinearSystem 4 2 where
  A := 0
  B := fun i ↦
    match i with
    | ⟨0, _⟩ => Matrix.of fun a b ↦
        if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) then (1 : ℝ) else 0
    | ⟨1, _⟩ => Matrix.of fun a b ↦
        if a = 3 ∧ b = 2 then (1 : ℝ) else if a = 2 ∧ b = 3 then -1 else 0

/-- Smoothness of `unicyclePsiTilde`. -/
theorem unicyclePsiTilde_contDiff : ContDiff ℝ ∞ unicyclePsiTilde := by
  refine contDiff_pi.mpr fun j ↦ ?_
  fin_cases j
  · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
  · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
  · exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)
  · exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)

/-- **Example 2 (`ex:ebif`, Part (b))**: The drift and control vector fields of `unicycleSystem`
and `unicycleBilinear4` are $\widetilde{\Psi}$-related. -/
theorem unicyclePsiTilde_isPsiRelated :
    IsPsiRelated unicyclePsiTilde unicycleSystem.drift unicycleBilinear4.drift ∧
      ∀ i : Fin 2,
        IsPsiRelated unicyclePsiTilde (unicycleSystem.controls i)
          (unicycleBilinear4.controls i) := by
  have hdiff : Differentiable ℝ unicyclePsiTilde :=
    unicyclePsiTilde_contDiff.differentiable (by simp)
  refine ⟨?_, ?_⟩
  · intro x; ext j
    rw [(pushforward_coord_eq hdiff unicycleSystem.drift x j).1]
    simp [unicycleBilinear4, unicycleSystem, Dynamics.lieDeriv_def]
  · intro i x; ext j
    rw [(pushforward_coord_eq hdiff (unicycleSystem.controls i) x j).1]
    fin_cases i <;> fin_cases j <;>
      simp [unicyclePsiTilde, unicycleBilinear4, unicycleSystem, Matrix.mulVec, dotProduct,
        lieDeriv_cos_coord_apply, lieDeriv_sin_coord_apply]

/-- **Example 2 (`ex:ebif`, Part (b))**: $\widetilde{\Psi} : \mathbb{R}^3 \to \mathbb{R}^4$ is
a smooth immersion everywhere on $\mathbb{R}^3$. -/
theorem unicyclePsiTilde_isImmersion :
    Manifold.IsImmersion 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ unicyclePsiTilde := by
  rw [TauCeti.isImmersion_iff_forall_isImmersionAt]
  intro x
  rw [ContDiffOn.isImmersionAt_iff_injective_fderiv
    unicyclePsiTilde_contDiff.contDiffOn isOpen_univ (mem_univ x) (by simp)]
  have hdiff : Differentiable ℝ unicyclePsiTilde :=
    unicyclePsiTilde_contDiff.differentiable (by simp)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hcomp : ∀ j : Fin 4,
      Dynamics.lieDeriv (fun _ ↦ v) (fun y ↦ unicyclePsiTilde y j) x = 0 := fun j ↦ by
    have h1 := (pushforward_coord_eq hdiff (fun _ ↦ v) x j).1
    rw [hv] at h1; exact h1.symm
  have hv0 : v 0 = 0 := by simpa [unicyclePsiTilde, lieDeriv_coord_apply] using hcomp 0
  have hv1 : v 1 = 0 := by simpa [unicyclePsiTilde, lieDeriv_coord_apply] using hcomp 1
  have hsin : -Real.sin (x 2) * v 2 = 0 := by
    simpa [unicyclePsiTilde, lieDeriv_cos_coord_apply] using hcomp 2
  have hcos : Real.cos (x 2) * v 2 = 0 := by
    simpa [unicyclePsiTilde, lieDeriv_sin_coord_apply] using hcomp 3
  have hv2 : v 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq (x 2)])
  ext j; fin_cases j <;> assumption

/-- **Domain erratum for Example 2 (`ex:ebif`)**: $\widetilde{\Psi}$ is not injective on
$\mathbb{R}^3$ because $x_3 \mapsto (\cos x_3, \sin x_3)$ is $2\pi$-periodic. -/
theorem unicyclePsiTilde_not_injective : ¬ Function.Injective unicyclePsiTilde := by
  intro hinj
  have heq : unicyclePsiTilde ![0, 0, 0] = unicyclePsiTilde ![0, 0, 2 * Real.pi] := by
    ext j; fin_cases j <;> simp [unicyclePsiTilde]
  have h2 := congrFun (hinj heq) 2
  simp only [Matrix.cons_val] at h2
  linarith [Real.pi_pos]

/-- **Domain erratum for Example 2 (`ex:ebif`)**: Consequently, $\widetilde{\Psi}$ is not a
smooth embedding of $\mathbb{R}^3$ into $\mathbb{R}^4$. -/
theorem unicyclePsiTilde_not_isSmoothEmbedding :
    ¬ Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ unicyclePsiTilde :=
  fun hEmb ↦ unicyclePsiTilde_not_injective hEmb.isEmbedding.injective

/-- On the fundamental angle strip $\mathbb{R}^2 \times (-\pi, \pi]$ (modeling
$\mathbb{R}^2 \times \mathbb{S}^1$), $\widetilde{\Psi}$ is injective. -/
theorem unicyclePsiTilde_injOn_strip :
    Set.InjOn unicyclePsiTilde {x : Fin 3 → ℝ | x 2 ∈ Set.Ioc (-Real.pi) Real.pi} := by
  intro x hx y hy hxy
  have h0 : x 0 = y 0 := congrFun hxy 0
  have h1 : x 1 = y 1 := congrFun hxy 1
  have hcos : Real.cos (x 2) = Real.cos (y 2) := congrFun hxy 2
  have hsin : Real.sin (x 2) = Real.sin (y 2) := congrFun hxy 3
  have hexp : Complex.exp (↑(x 2) * Complex.I) = Complex.exp (↑(y 2) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : x 2 = y 2 + (k : ℝ) * (2 * Real.pi) := by
    have hI := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, add_zero, sub_zero] at hI
    linarith
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk_lt : (k : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : -1 < k := by exact_mod_cast hk_gt
    omega
  have h2 : x 2 = y 2 := by rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk_real; exact hk_real
  ext j; fin_cases j <;> assumption

/-! ### 3. Section IV: Unicycle Pointwise Lie Algebra Dimension Check -/

/-- Explicit Lie bracket computation $[g_1, g_2](x) = (\sin x_3, -\cos x_3, 0)'$ for the unicycle
control vector fields (Section IV). -/
theorem unicycle_lieBracket_apply (x : Fin 3 → ℝ) :
    VectorField.lieBracket ℝ (unicycleSystem.controls 0) (unicycleSystem.controls 1) x =
      ![Real.sin (x 2), -Real.cos (x 2), 0] := by
  have hg1_diff : Differentiable ℝ (unicycleSystem.controls 0) :=
    (unicycleSystem.contDiff_controls 0).differentiable (by simp)
  ext j
  change (fderiv ℝ (unicycleSystem.controls 1) x (unicycleSystem.controls 0 x) -
      fderiv ℝ (unicycleSystem.controls 0) x (unicycleSystem.controls 1 x)) j = _
  rw [Pi.sub_apply,
    show fderiv ℝ (unicycleSystem.controls 1) x = 0 from
      (hasFDerivAt_const (![0, 0, 1] : Fin 3 → ℝ) x).fderiv,
    zero_apply, Pi.zero_apply, zero_sub,
    (pushforward_coord_eq hg1_diff (unicycleSystem.controls 1) x j).1]
  fin_cases j <;> simp [unicycleSystem, lieDeriv_cos_coord_apply, lieDeriv_sin_coord_apply]

/-- **Section IV Unicycle Lie Rank**: At every point $x \in \mathbb{R}^3$, the pointwise Lie
algebra generated by the unicycle vector fields has dimension $3$. -/
theorem unicycle_lieAlgebraAt_finrank (x : Fin 3 → ℝ) :
    Module.finrank ℝ (lieAlgebraAt unicycleSystem.smoothVectorFieldSet x) = 3 := by
  let V₁ : SmoothVectorField 3 := ⟨unicycleSystem.controls 0, unicycleSystem.contDiff_controls 0⟩
  let V₂ : SmoothVectorField 3 := ⟨unicycleSystem.controls 1, unicycleSystem.contDiff_controls 1⟩
  have hV₁ : V₁ ∈ LieSubalgebra.lieSpan ℝ (SmoothVectorField 3)
      unicycleSystem.smoothVectorFieldSet :=
    LieSubalgebra.subset_lieSpan ⟨some 0, rfl⟩
  have hV₂ : V₂ ∈ LieSubalgebra.lieSpan ℝ (SmoothVectorField 3)
      unicycleSystem.smoothVectorFieldSet :=
    LieSubalgebra.subset_lieSpan ⟨some 1, rfl⟩
  have hmem₁ : ![Real.cos (x 2), Real.sin (x 2), 0] ∈
      lieAlgebraAt unicycleSystem.smoothVectorFieldSet x := ⟨V₁, hV₁, rfl⟩
  have hmem₂ : (![0, 0, 1] : Fin 3 → ℝ) ∈
      lieAlgebraAt unicycleSystem.smoothVectorFieldSet x := ⟨V₂, hV₂, rfl⟩
  have hmem₁₂ : ![Real.sin (x 2), -Real.cos (x 2), 0] ∈
      lieAlgebraAt unicycleSystem.smoothVectorFieldSet x :=
    ⟨⁅V₁, V₂⁆, LieSubalgebra.lie_mem _ hV₁ hV₂, unicycle_lieBracket_apply x⟩
  have htop : lieAlgebraAt unicycleSystem.smoothVectorFieldSet x = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hdecomp :
        w = (Real.cos (x 2) * w 0 + Real.sin (x 2) * w 1) • ![Real.cos (x 2), Real.sin (x 2), 0] +
          w 2 • (![0, 0, 1] : Fin 3 → ℝ) +
          (Real.sin (x 2) * w 0 - Real.cos (x 2) * w 1) •
            ![Real.sin (x 2), -Real.cos (x 2), 0] := by
      ext j
      have htrig := Real.sin_sq_add_cos_sq (x 2)
      fin_cases j
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, mul_zero, add_zero]
        linear_combination -w 0 * htrig
      · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, add_zero]
        linear_combination -w 1 * htrig
      · simp
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hmem₁) (Submodule.smul_mem _ _ hmem₂))
      (Submodule.smul_mem _ _ hmem₁₂)
  rw [htop, finrank_top]
  simp

/-- **Section IV Unicycle Lie Rank (Lifted System)**: By Lemma 2 (`finrank_lieAlgebraAt_eq`), the
6-dimensional bilinearized unicycle has pointwise Lie algebra dimension $3$ at every point
$\Psi(x) \in \Psi(\mathbb{R}^3)$. -/
theorem unicycleBilinear_lieAlgebraAt_finrank (x : Fin 3 → ℝ) :
    Module.finrank ℝ
      (lieAlgebraAt unicycleBilinear.toControlAffine.smoothVectorFieldSet
        (unicycleEmbedding x)) = 3 :=
  (finrank_lieAlgebraAt_eq unicycle_isExactBilinearizationPair x).symm.trans
    (unicycle_lieAlgebraAt_finrank x)

/-! ### 4. Example 3 (`ex:liftingexample`): Controllable 2D System Lifted to 3D Bilinear System -/

/-- **Example 3 (`ex:liftingexample`)**: The controllable 2-dimensional control-affine system
$\dot{x}_1 = x_1 + u_1$, $\dot{x}_2 = x_2 - x_1^2 + u_2$. -/
def liftingSystem : ControlAffineSystem 2 2 where
  drift := fun x ↦ ![x 0, x 1 - (x 0) ^ 2]
  controls := ![fun _ ↦ ![1, 0], fun _ ↦ ![0, 1]]
  contDiff_drift := by
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).sub
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2)
  contDiff_controls := by intro i; fin_cases i <;> exact contDiff_const

/-- **Example 3 (`ex:liftingexample`)**: The smooth embedding
$\Psi : \mathbb{R}^2 \hookrightarrow \mathbb{R}^3$, $(x_1, x_2)' \mapsto (x_1, x_2, x_1^2)'$. -/
def liftingEmbedding (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1, (x 0) ^ 2]

/-- **Example 3 (`ex:liftingexample`)**: The 3-dimensional inhomogeneous bilinear system
$\dot{z} = A z + u_1 B_1 z + D u$ lifted from `liftingSystem`. -/
def liftingInhomBilinear : InhomogeneousBilinearSystem 3 2 where
  B₀ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then (1 : ℝ)
    else if i = 1 ∧ j = 2 then -1
    else if i = 2 ∧ j = 2 then 2 else 0
  D₀ := 0
  B := fun i ↦
    match i with
    | ⟨0, _⟩ => Matrix.of fun a b ↦ if a = 2 ∧ b = 0 then (2 : ℝ) else 0
    | ⟨1, _⟩ => 0
  D := fun i ↦
    match i with
    | ⟨0, _⟩ => ![1, 0, 0]
    | ⟨1, _⟩ => ![0, 1, 0]

/-- **Example 3 (`ex:liftingexample`)**: The original nonlinear system `liftingSystem` is
globally controllable on $\mathbb{R}^2$ in any positive time $T > 0$. -/
theorem liftingSystem_controllable {T : ℝ} (hT : 0 < T) (x₀ x₁ : Fin 2 → ℝ) :
    x₁ ∈ reachableSet liftingSystem T x₀ := by
  let x : ℝ → Fin 2 → ℝ := fun t ↦ x₀ + (t / T) • (x₁ - x₀)
  let u : ℝ → Fin 2 → ℝ := fun t ↦ T⁻¹ • (x₁ - x₀) - liftingSystem.drift (x t)
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (T⁻¹ • (x₁ - x₀)) t := fun t ↦ by
    have h2 : HasDerivAt (fun τ : ℝ ↦ (τ / T) • (x₁ - x₀)) ((1 / T) • (x₁ - x₀)) t :=
      ((hasDerivAt_id t).div_const T).smul_const (x₁ - x₀)
    have h3 : HasDerivAt (fun τ : ℝ ↦ x₀ + (τ / T) • (x₁ - x₀))
        (0 + (1 / T) • (x₁ - x₀)) t := (hasDerivAt_const t x₀).add h2
    simpa [x, one_div] using h3
  have hu_cont : ContinuousOn u (Icc 0 T) := by
    have hx_cont : Continuous x :=
      continuous_const.add ((continuous_id.div_const T).smul continuous_const)
    exact (continuous_const.sub (liftingSystem.contDiff_drift.continuous.comp hx_cont)).continuousOn
  refine ⟨u, x, hu_cont, by simp [x], by simp [x, div_self hT.ne'], fun t _ ↦ ?_⟩
  have hrhs : liftingSystem.rhs (u t) (x t) = T⁻¹ • (x₁ - x₀) := by
    ext j
    fin_cases j <;>
      simp [ControlAffineSystem.rhs_apply, liftingSystem, u, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail]
  rw [hrhs]
  exact (hx_deriv t).hasDerivWithinAt

/-- Smoothness of `liftingEmbedding`. -/
theorem liftingEmbedding_contDiff : ContDiff ℝ ∞ liftingEmbedding := by
  refine contDiff_pi.mpr fun j ↦ ?_
  fin_cases j
  · exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  · exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2

/-- **Example 3 (`ex:liftingexample`)**: `liftingEmbedding` is a smooth embedding
$\mathbb{R}^2 \hookrightarrow \mathbb{R}^3$. -/
theorem liftingEmbedding_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ liftingEmbedding := by
  let π : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![z 0, z 1]
  have hπ : ContDiff ℝ ∞ π := by
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
    · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
  exact isSmoothEmbedding_of_smooth_leftInverse liftingEmbedding_contDiff hπ fun x ↦ by
    ext j; fin_cases j <;> rfl

/-- **Example 3 (`ex:liftingexample`)**: The drift and control vector fields of `liftingSystem`
and `liftingInhomBilinear.toControlAffine` are `liftingEmbedding`-related. -/
theorem liftingEmbedding_isPsiRelated :
    IsPsiRelated liftingEmbedding liftingSystem.drift
        liftingInhomBilinear.toControlAffine.drift ∧
      ∀ i : Fin 2,
        IsPsiRelated liftingEmbedding (liftingSystem.controls i)
          (liftingInhomBilinear.toControlAffine.controls i) := by
  have hdiff : Differentiable ℝ liftingEmbedding :=
    liftingEmbedding_contDiff.differentiable (by simp)
  refine ⟨?_, ?_⟩
  · intro x; ext j
    rw [(pushforward_coord_eq hdiff liftingSystem.drift x j).1]
    change _ = (liftingInhomBilinear.B₀.mulVec (liftingEmbedding x) + liftingInhomBilinear.D₀) j
    fin_cases j <;>
      simp [liftingEmbedding, liftingSystem, liftingInhomBilinear, Matrix.vecHead, Matrix.vecTail,
        lieDeriv_sq_coord_apply] <;> ring
  · intro i x; ext j
    rw [(pushforward_coord_eq hdiff (liftingSystem.controls i) x j).1]
    change _ = ((liftingInhomBilinear.B i).mulVec (liftingEmbedding x) + liftingInhomBilinear.D i) j
    fin_cases i <;> fin_cases j <;>
      simp [liftingEmbedding, liftingSystem, liftingInhomBilinear, Matrix.vecHead, Matrix.vecTail,
        lieDeriv_sq_coord_apply]
    ring

/-- **Example 3 (`ex:liftingexample`)**: The homogeneous 4D augmentation
`liftingInhomBilinear.augment` forms an exact bilinearization pair with `liftingSystem` under
`augmentState ∘ liftingEmbedding`. -/
theorem lifting_isExactBilinearizationPair :
    IsExactBilinearizationPair liftingSystem liftingInhomBilinear.augment
      (InhomogeneousBilinearSystem.augmentState ∘ liftingEmbedding) := by
  have hΨ_cd : ContDiff ℝ ∞ (InhomogeneousBilinearSystem.augmentState ∘ liftingEmbedding) := by
    refine contDiff_pi.mpr fun j ↦ ?_
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hlast :
          (fun x : Fin 2 → ℝ ↦
            InhomogeneousBilinearSystem.augmentState (liftingEmbedding x) (Fin.last 3)) =
          fun _ ↦ (1 : ℝ) := funext fun x ↦ Fin.snoc_last _ _
      change ContDiff ℝ ∞
        (fun x : Fin 2 → ℝ ↦
          InhomogeneousBilinearSystem.augmentState (liftingEmbedding x) (Fin.last 3))
      rw [hlast]; exact contDiff_const
    · have hcast :
          (fun x : Fin 2 → ℝ ↦
            InhomogeneousBilinearSystem.augmentState (liftingEmbedding x) j'.castSucc) =
          fun x ↦ liftingEmbedding x j' := funext fun x ↦ Fin.snoc_castSucc _ _ _
      change ContDiff ℝ ∞
        (fun x : Fin 2 → ℝ ↦
          InhomogeneousBilinearSystem.augmentState (liftingEmbedding x) j'.castSucc)
      rw [hcast]
      exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j').comp liftingEmbedding_contDiff
  let π : (Fin 4 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![z 0, z 1]
  have hπ : ContDiff ℝ ∞ π := by
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0
    · exact contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1
  have hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (InhomogeneousBilinearSystem.augmentState ∘ liftingEmbedding) :=
    isSmoothEmbedding_of_smooth_leftInverse hΨ_cd hπ fun x ↦ by ext j; fin_cases j <;> rfl
  refine ⟨hEmb, fun u x s hx ↦ liftingInhomBilinear.isTrajectoryOn_augment fun t ht ↦ ?_⟩
  have hdiff : Differentiable ℝ liftingEmbedding :=
    liftingEmbedding_contDiff.differentiable (by simp)
  obtain ⟨hdrift, hctrl⟩ := liftingEmbedding_isPsiRelated
  have hcomp := (hdiff (x t)).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  have hrhs :
      fderiv ℝ liftingEmbedding (x t) (liftingSystem.rhs (u t) (x t)) =
        liftingInhomBilinear.toControlAffine.rhs (u t) (liftingEmbedding (x t)) := by
    simp only [ControlAffineSystem.rhs_apply, map_add, map_sum, map_smul]
    rw [hdrift (x t)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hctrl i (x t)]
  rwa [hrhs] at hcomp

/-- **Example 3 (`ex:liftingexample`)**: The point $(0, 0, 1)' \in \mathbb{R}^3$ does not lie on
the embedded submanifold $\Psi(\mathbb{R}^2)$, so no lifted trajectory evolving on
$\Psi(\mathbb{R}^2)$ can reach it. -/
theorem lifting_target_not_in_range :
    (![0, 0, 1] : Fin 3 → ℝ) ∉ Set.range liftingEmbedding := by
  rintro ⟨x, hx⟩
  have h0 : x 0 = 0 := congrFun hx 0
  have h2 : (x 0) ^ 2 = 1 := congrFun hx 2
  rw [h0] at h2
  norm_num at h2

/-! ### 5. Section V.A Explicit Koopman Example (`eq:simulation1`) -/

private theorem matrix_exp_eq_of_hasDerivAt {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (Φ : ℝ → Matrix (Fin r) (Fin r) ℝ) (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (A * Φ t) t) (t : ℝ) :
    Φ t = NormedSpace.exp (t • A) := by
  let w : ℝ → Matrix (Fin r) (Fin r) ℝ := fun τ ↦ NormedSpace.exp ((-τ) • A) * Φ τ
  have hw : ∀ τ : ℝ, HasDerivAt w 0 τ := fun τ ↦ by
    have hE : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
        (-(NormedSpace.exp ((-τ) • A) * A)) τ := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hasDerivAt_exp_smul_const A (-τ)).scomp τ (hasDerivAt_neg τ)
    exact (hE.mul (hΦ τ)).congr_deriv (by noncomm_ring)
  have hconst : w t = w 0 :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hw τ).differentiableAt) (fun τ ↦ (hw τ).deriv) t 0
  have hcancel : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc
    Φ t = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * Φ t := by
          rw [hcancel, one_mul]
    _ = NormedSpace.exp (t • A) * w t := by rw [Matrix.mul_assoc]
    _ = NormedSpace.exp (t • A) := by
          rw [hconst]; simp [w, hΦ0, NormedSpace.exp_zero]

/-- **Section V.A (`eq:simulation1`)**: The autonomous Koopman benchmark nonlinear system
$\dot{x}_1 = \lambda_1 x_1$, $\dot{x}_2 = \lambda_2 x_2 + (2\lambda_1 - \lambda_2)\lambda_3 x_1^2$
on $\mathbb{R}^2$. -/
def koopmanSystem (l₁ l₂ l₃ : ℝ) : ControlAffineSystem 2 0 where
  drift := fun x ↦ ![l₁ * x 0, l₂ * x 1 + (2 * l₁ - l₂) * l₃ * (x 0) ^ 2]
  controls := Fin.elim0
  contDiff_drift := by
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
    · exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).add
        (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2))
  contDiff_controls := fun i ↦ Fin.elim0 i

/-- **Section V.A (`eq:simulation1`)**: Explicit closed-form solution of `koopmanSystem`
starting from $x_0 \in \mathbb{R}^2$. -/
noncomputable def koopmanSol (l₁ l₂ l₃ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (l₁ * t) * x₀ 0,
    Real.exp (l₂ * t) * x₀ 1 + l₃ * (Real.exp (2 * l₁ * t) - Real.exp (l₂ * t)) * (x₀ 0) ^ 2]

@[simp]
theorem koopmanSol_zero (l₁ l₂ l₃ : ℝ) (x₀ : Fin 2 → ℝ) :
    koopmanSol l₁ l₂ l₃ x₀ 0 = x₀ := by
  ext j; fin_cases j <;> simp [koopmanSol]

/-- **Section V.A (`eq:simulation1`)**: `koopmanSol` satisfies the nonlinear ODE
$\dot{x}(t) = f(x(t))$ for all $t \in \mathbb{R}$. -/
theorem koopmanSol_hasDerivAt (l₁ l₂ l₃ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (koopmanSol l₁ l₂ l₃ x₀)
      ((koopmanSystem l₁ l₂ l₃).drift (koopmanSol l₁ l₂ l₃ x₀ t)) t := by
  rw [hasDerivAt_pi]
  intro j
  fin_cases j
  · have hlin : HasDerivAt (fun τ : ℝ ↦ l₁ * τ) l₁ t := by
      simpa using (hasDerivAt_id t).const_mul l₁
    refine ((hlin.exp).mul_const (x₀ 0)).congr_deriv ?_
    simp [koopmanSystem, koopmanSol]; ring
  · have hlin2 : HasDerivAt (fun τ : ℝ ↦ l₂ * τ) l₂ t := by
      simpa using (hasDerivAt_id t).const_mul l₂
    have hlin21 : HasDerivAt (fun τ : ℝ ↦ 2 * l₁ * τ) (2 * l₁) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * l₁)
    have h1 := (hlin2.exp).mul_const (x₀ 1)
    have h2 := ((hlin21.exp.sub hlin2.exp).const_mul l₃).mul_const ((x₀ 0) ^ 2)
    refine (h1.add h2).congr_deriv ?_
    have hexp2 : (Real.exp (l₁ * t)) ^ 2 = Real.exp (2 * l₁ * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    simp only [koopmanSystem, koopmanSol, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [mul_pow, hexp2]
    ring

/-- **Section V.A (`eq:simulation1`)**: First linear lifted system $\dot{z} = A z$ associated
with $\Psi(x) = (x_1, x_2, x_1^2)'$. -/
def koopmanBilinear (l₁ l₂ l₃ : ℝ) : BilinearSystem 3 0 where
  A := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then l₁
    else if i = 1 ∧ j = 1 then l₂
    else if i = 1 ∧ j = 2 then (2 * l₁ - l₂) * l₃
    else if i = 2 ∧ j = 2 then 2 * l₁
    else 0
  B := Fin.elim0

/-- Explicit fundamental matrix $e^{At}$ of `koopmanBilinear`. -/
noncomputable def koopmanFlowMatrix (l₁ l₂ l₃ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Real.exp (l₁ * t)
    else if i = 1 ∧ j = 1 then Real.exp (l₂ * t)
    else if i = 1 ∧ j = 2 then l₃ * (Real.exp (2 * l₁ * t) - Real.exp (l₂ * t))
    else if i = 2 ∧ j = 2 then Real.exp (2 * l₁ * t)
    else 0

/-- **Section V.A (`eq:simulation1`)**: `(koopmanSystem, koopmanBilinear, liftingEmbedding)`
forms an exact bilinearization pair. -/
theorem koopman_isExactBilinearizationPair (l₁ l₂ l₃ : ℝ) :
    IsExactBilinearizationPair (koopmanSystem l₁ l₂ l₃) (koopmanBilinear l₁ l₂ l₃)
      liftingEmbedding := by
  rw [isExactBilinearizationPair_iff_isPsiRelated]
  have hdiff : Differentiable ℝ liftingEmbedding :=
    liftingEmbedding_contDiff.differentiable (by simp)
  refine ⟨liftingEmbedding_isSmoothEmbedding, ?_, fun i ↦ Fin.elim0 i⟩
  intro x; ext j
  rw [(pushforward_coord_eq hdiff (koopmanSystem l₁ l₂ l₃).drift x j).1]
  fin_cases j <;>
    simp [liftingEmbedding, koopmanSystem, koopmanBilinear, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, lieDeriv_sq_coord_apply]
  ring

/-- **Section V.A (`eq:simulation1`)**: The explicit matrix `koopmanFlowMatrix` equals
`NormedSpace.exp (t • (koopmanBilinear l₁ l₂ l₃).A)`. -/
theorem koopmanFlowMatrix_eq_exp (l₁ l₂ l₃ t : ℝ) :
    koopmanFlowMatrix l₁ l₂ l₃ t = NormedSpace.exp (t • (koopmanBilinear l₁ l₂ l₃).A) := by
  refine matrix_exp_eq_of_hasDerivAt (koopmanBilinear l₁ l₂ l₃).A
    (koopmanFlowMatrix l₁ l₂ l₃) ?_ ?_ t
  · ext i j; fin_cases i <;> fin_cases j <;> simp [koopmanFlowMatrix]
  · intro τ
    refine hasDerivAt_matrix_of fun i j ↦ ?_
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (l₁ * s)) (Real.exp (l₁ * τ) * l₁) τ :=
      (by simpa using (hasDerivAt_id τ).const_mul l₁ : HasDerivAt (fun s ↦ l₁ * s) l₁ τ).exp
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (l₂ * s)) (Real.exp (l₂ * τ) * l₂) τ :=
      (by simpa using (hasDerivAt_id τ).const_mul l₂ : HasDerivAt (fun s ↦ l₂ * s) l₂ τ).exp
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * l₁ * s))
        (Real.exp (2 * l₁ * τ) * (2 * l₁)) τ :=
      (by simpa using (hasDerivAt_id τ).const_mul (2 * l₁) :
        HasDerivAt (fun s ↦ 2 * l₁ * s) (2 * l₁) τ).exp
    fin_cases i <;> fin_cases j <;>
      simp only [koopmanFlowMatrix, koopmanBilinear, Matrix.of_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        and_self, and_false, and_true, false_and, true_and, ↓reduceIte, zero_mul, mul_zero,
        add_zero, zero_add]
    · exact hd1.congr_deriv (by ring)
    · exact hasDerivAt_const τ 0
    · exact hasDerivAt_const τ 0
    · exact hasDerivAt_const τ 0
    · exact hd2.congr_deriv (by ring)
    · exact ((hd3.sub hd2).const_mul l₃).congr_deriv (by ring)
    · exact hasDerivAt_const τ 0
    · exact hasDerivAt_const τ 0
    · exact hd3.congr_deriv (by ring)

/-- **Section V.A (`eq:simulation1`)**: Projecting the first lifted flow
$e^{At} \Psi(x_0)$ recovers the exact nonlinear solution `koopmanSol`. -/
theorem koopmanSol_eq_proj_exp (l₁ l₂ l₃ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    koopmanSol l₁ l₂ l₃ x₀ t =
      (fun z : Fin 3 → ℝ ↦ ![z 0, z 1])
        (NormedSpace.exp (t • (koopmanBilinear l₁ l₂ l₃).A) *ᵥ liftingEmbedding x₀) := by
  rw [← koopmanFlowMatrix_eq_exp]
  ext j
  fin_cases j <;>
    simp [koopmanSol, koopmanFlowMatrix, liftingEmbedding, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- **Section V.A (`eq:simulation1`)**: Alternative lifting map
$\widetilde{\Psi}(x) = (x_1, x_2 - \lambda_3 x_1^2, x_1^2)'$. -/
def koopmanEmbeddingTilde (l₃ : ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1 - l₃ * (x 0) ^ 2, (x 0) ^ 2]

/-- **Section V.A (`eq:simulation1`)**: Submersion left inverse
$\widetilde{\mathcal{P}}_n(\tilde{z}) = (\tilde{z}_1, \tilde{z}_2 + \lambda_3 \tilde{z}_3)'$. -/
def koopmanProjTilde (l₃ : ℝ) (z : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![z 0, z 1 + l₃ * z 2]

/-- **Section V.A (`eq:simulation1`)**: Diagonal lifted linear system
$\dot{\tilde{z}} = \widetilde{A} \tilde{z}$ with $\widetilde{A} = \mathrm{diag}(\lambda_1,
\lambda_2, 2\lambda_1)$. -/
def koopmanBilinearTilde (l₁ l₂ : ℝ) : BilinearSystem 3 0 where
  A := Matrix.diagonal ![l₁, l₂, 2 * l₁]
  B := Fin.elim0

/-- Smoothness of `koopmanEmbeddingTilde`. -/
theorem koopmanEmbeddingTilde_contDiff (l₃ : ℝ) :
    ContDiff ℝ ∞ (koopmanEmbeddingTilde l₃) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  fin_cases j
  · exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).sub
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2))
  · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2

/-- `koopmanEmbeddingTilde` is a smooth embedding with smooth left inverse `koopmanProjTilde`. -/
theorem koopmanEmbeddingTilde_isSmoothEmbedding (l₃ : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (koopmanEmbeddingTilde l₃) := by
  have hπ : ContDiff ℝ ∞ (koopmanProjTilde l₃) := by
    refine contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
    · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).add
        (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2))
  exact isSmoothEmbedding_of_smooth_leftInverse (koopmanEmbeddingTilde_contDiff l₃) hπ fun x ↦ by
    ext j; fin_cases j <;> simp [koopmanProjTilde, koopmanEmbeddingTilde]

/-- **Section V.A (`eq:simulation1`)**: `(koopmanSystem, koopmanBilinearTilde,
koopmanEmbeddingTilde)` forms a second exact bilinearization pair for the same nonlinear system. -/
theorem koopmanTilde_isExactBilinearizationPair (l₁ l₂ l₃ : ℝ) :
    IsExactBilinearizationPair (koopmanSystem l₁ l₂ l₃) (koopmanBilinearTilde l₁ l₂)
      (koopmanEmbeddingTilde l₃) := by
  rw [isExactBilinearizationPair_iff_isPsiRelated]
  have hdiff : Differentiable ℝ (koopmanEmbeddingTilde l₃) :=
    (koopmanEmbeddingTilde_contDiff l₃).differentiable (by simp)
  refine ⟨koopmanEmbeddingTilde_isSmoothEmbedding l₃, ?_, fun i ↦ Fin.elim0 i⟩
  intro x; ext j
  rw [(pushforward_coord_eq hdiff (koopmanSystem l₁ l₂ l₃).drift x j).1]
  fin_cases j
  · simp [koopmanEmbeddingTilde, koopmanSystem, koopmanBilinearTilde, Matrix.mulVec_diagonal]
  · have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 0) (x 0) := by
      simpa using hasDerivAt_pow 2 (x 0)
    have hsq := hpow.comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hfd :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.sub
        (hsq.const_smul l₃)
    change Dynamics.lieDeriv (koopmanSystem l₁ l₂ l₃).drift
      (fun y : Fin 2 → ℝ ↦ y 1 - l₃ * (y 0) ^ 2) x = _
    rw [Dynamics.lieDeriv_def,
      show (fun y : Fin 2 → ℝ ↦ y 1 - l₃ * (y 0) ^ 2) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) -
          l₃ • ((fun t : ℝ ↦ t ^ 2) ∘
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) from rfl,
      hfd.fderiv]
    simp [koopmanEmbeddingTilde, koopmanSystem, koopmanBilinearTilde, Matrix.mulVec_diagonal]
    ring
  · simp [koopmanEmbeddingTilde, koopmanSystem, koopmanBilinearTilde, Matrix.mulVec_diagonal,
      lieDeriv_sq_coord_apply]
    ring

/-- **Section V.A (`eq:simulation1`)**: Projecting the diagonal lifted flow
$e^{\widetilde{A} t} \widetilde{\Psi}(x_0)$ through $\widetilde{\mathcal{P}}_n$ recovers the
identical nonlinear solution `koopmanSol`. -/
theorem koopmanSol_eq_projTilde_exp (l₁ l₂ l₃ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    koopmanSol l₁ l₂ l₃ x₀ t =
      koopmanProjTilde l₃
        (NormedSpace.exp (t • (koopmanBilinearTilde l₁ l₂).A) *ᵥ koopmanEmbeddingTilde l₃ x₀) := by
  have hexp_diag :
      Matrix.diagonal ![Real.exp (l₁ * t), Real.exp (l₂ * t), Real.exp (2 * l₁ * t)] =
        NormedSpace.exp (t • (koopmanBilinearTilde l₁ l₂).A) := by
    refine matrix_exp_eq_of_hasDerivAt (koopmanBilinearTilde l₁ l₂).A
      (fun s ↦ Matrix.diagonal ![Real.exp (l₁ * s), Real.exp (l₂ * s), Real.exp (2 * l₁ * s)])
      ?_ ?_ t
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    · intro τ
      refine hasDerivAt_matrix_of fun i j ↦ ?_
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (l₁ * s)) (Real.exp (l₁ * τ) * l₁) τ :=
        (by simpa using (hasDerivAt_id τ).const_mul l₁ : HasDerivAt (fun s ↦ l₁ * s) l₁ τ).exp
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (l₂ * s)) (Real.exp (l₂ * τ) * l₂) τ :=
        (by simpa using (hasDerivAt_id τ).const_mul l₂ : HasDerivAt (fun s ↦ l₂ * s) l₂ τ).exp
      have hd3 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * l₁ * s))
          (Real.exp (2 * l₁ * τ) * (2 * l₁)) τ :=
        (by simpa using (hasDerivAt_id τ).const_mul (2 * l₁) :
          HasDerivAt (fun s ↦ 2 * l₁ * s) (2 * l₁) τ).exp
      fin_cases i <;> fin_cases j <;>
        simp only [koopmanBilinearTilde, Matrix.diagonal, Matrix.of_apply, Matrix.mul_apply,
          Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_mul, mul_zero, add_zero, zero_add]
      · exact hd1.congr_deriv (by ring)
      · exact hasDerivAt_const τ 0
      · exact hasDerivAt_const τ 0
      · exact hasDerivAt_const τ 0
      · exact hd2.congr_deriv (by ring)
      · exact hasDerivAt_const τ 0
      · exact hasDerivAt_const τ 0
      · exact hasDerivAt_const τ 0
      · exact hd3.congr_deriv (by ring)
  rw [← hexp_diag]
  ext j
  fin_cases j <;>
    simp [koopmanSol, koopmanProjTilde, koopmanEmbeddingTilde, Matrix.mulVec_diagonal]
  ring

/-! ### 6. Section V.C Piecewise-Constant Control Formula (`eq:piecewisecontrol`) -/

/-- The single-interval exponential transition matrix
$\Phi(\mathfrak{u}_k) = \exp\bigl(\delta_k (A + \sum_{i=1}^m \mathfrak{u}_{ik} B_i)\bigr)$
for a bilinear system driven by constant control $\mathfrak{u}_k$ over duration $\delta_k$
(`eq:piecewisecontrol`). -/
noncomputable def bilinearStepMatrix {r m : ℕ} (bsys : BilinearSystem r m)
    (δ : ℝ) (u₀ : Fin m → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  NormedSpace.exp (δ • (bsys.A + ∑ i : Fin m, u₀ i • bsys.B i))

/-- The reverse-ordered product $\Phi(\mathfrak{u}_{s-1}) \cdots \Phi(\mathfrak{u}_1)
\Phi(\mathfrak{u}_0)$ over a time partition $t_0 \le t_1 \le \cdots \le t_s$ with piecewise-constant
controls $\mathfrak{u}_0, \dots, \mathfrak{u}_{s-1}$ (`eq:piecewisecontrol`). -/
noncomputable def piecewiseFlowMatrix {r m : ℕ} (bsys : BilinearSystem r m) :
    ∀ {s : ℕ}, (Fin (s + 1) → ℝ) → (Fin s → Fin m → ℝ) → Matrix (Fin r) (Fin r) ℝ
  | 0, _, _ => 1
  | s + 1, t, u =>
      bilinearStepMatrix bsys (t (Fin.last (s + 1)) - t (Fin.last s).castSucc) (u (Fin.last s)) *
        piecewiseFlowMatrix bsys (fun j ↦ t j.castSucc) (fun k ↦ u k.castSucc)

@[simp]
theorem piecewiseFlowMatrix_zero {r m : ℕ} (bsys : BilinearSystem r m)
    (t : Fin 1 → ℝ) (u : Fin 0 → Fin m → ℝ) :
    piecewiseFlowMatrix bsys t u = 1 :=
  rfl

theorem piecewiseFlowMatrix_succ {r m s : ℕ} (bsys : BilinearSystem r m)
    (t : Fin (s + 2) → ℝ) (u : Fin (s + 1) → Fin m → ℝ) :
    piecewiseFlowMatrix bsys t u =
      bilinearStepMatrix bsys (t (Fin.last (s + 1)) - t (Fin.last s).castSucc) (u (Fin.last s)) *
        piecewiseFlowMatrix bsys (fun j ↦ t j.castSucc) (fun k ↦ u k.castSucc) :=
  rfl

/-- `piecewiseFlowMatrix` coincides with the reverse-ordered list product of the per-interval
transition matrices $\Phi(\mathfrak{u}_{s-1}) \cdots \Phi(\mathfrak{u}_0)$. -/
theorem piecewiseFlowMatrix_eq_list_prod {r m : ℕ} (bsys : BilinearSystem r m) :
    ∀ {s : ℕ} (t : Fin (s + 1) → ℝ) (u : Fin s → Fin m → ℝ),
      piecewiseFlowMatrix bsys t u =
        ((List.finRange s).reverse.map fun k : Fin s ↦
          bilinearStepMatrix bsys (t k.succ - t k.castSucc) (u k)).prod
  | 0, _, _ => by simp [piecewiseFlowMatrix]
  | s + 1, t, u => by
      rw [piecewiseFlowMatrix_succ, piecewiseFlowMatrix_eq_list_prod bsys
        (fun j ↦ t j.castSucc) (fun k ↦ u k.castSucc)]
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map]
      rfl

/-- **Single-interval constant-control flow**: on any interval $[t_0, t_1]$ with $t_0 \le t_1$,
every trajectory $z$ of a bilinear system driven by constant control $u_0$ satisfies
$z(t_1) = \exp\bigl((t_1 - t_0)(A + \sum_i u_{0,i} B_i)\bigr) z(t_0)$. -/
theorem bilinear_constant_control_flow {r m : ℕ} (bsys : BilinearSystem r m)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (u₀ : Fin m → ℝ) {z : ℝ → Fin r → ℝ}
    (hz : bsys.toControlAffine.IsTrajectoryOn (fun _ ↦ u₀) z (Icc t₀ t₁)) :
    z t₁ = bilinearStepMatrix bsys (t₁ - t₀) u₀ *ᵥ z t₀ := by
  let M : Matrix (Fin r) (Fin r) ℝ := bsys.A + ∑ i : Fin m, u₀ i • bsys.B i
  let ΦL : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (Matrix.mulVecLin A).toContinuousLinearMap
        map_add' := fun A B ↦ by ext v i; simp
        map_smul' := fun c A ↦ by ext v i; simp }
  let E : ℝ → Matrix (Fin r) (Fin r) ℝ := fun τ ↦ NormedSpace.exp ((t₀ - τ) • M)
  let w : ℝ → Fin r → ℝ := fun τ ↦ E τ *ᵥ z τ
  have hw_deriv : ∀ τ ∈ Icc t₀ t₁, HasDerivWithinAt w 0 (Icc t₀ t₁) τ := fun τ hτ ↦ by
    have hE : HasDerivAt E (-(E τ * M)) τ := by
      simpa only [Function.comp_def, neg_one_smul, E] using
        (hasDerivAt_exp_smul_const M (t₀ - τ)).scomp τ ((hasDerivAt_id τ).const_sub t₀)
    have hprod := (ΦL.hasFDerivAt.comp_hasDerivAt τ hE).hasDerivWithinAt.clm_apply (hz τ hτ)
    have hrhs : bsys.toControlAffine.rhs u₀ (z τ) = M *ᵥ z τ := by
      simp only [ControlAffineSystem.rhs_apply, BilinearSystem.toControlAffine_drift,
        BilinearSystem.toControlAffine_controls, BilinearSystem.drift_apply,
        BilinearSystem.controls_apply, M, Matrix.add_mulVec, Matrix.sum_mulVec,
        Matrix.smul_mulVec]
    refine hprod.congr_deriv ?_
    rw [hrhs]
    change (-(E τ * M)) *ᵥ z τ + E τ *ᵥ (M *ᵥ z τ) = 0
    rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
  have hwt : w t₁ = w t₀ := by
    rcases ht.eq_or_lt with rfl | hlt
    · rfl
    · have huniq := uniqueDiffOn_Icc hlt
      exact ((convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero
        (fun τ hτ ↦ (hw_deriv τ hτ).differentiableWithinAt)
        (fun τ hτ ↦ by rw [(hw_deriv τ hτ).hasFDerivWithinAt.fderivWithin (huniq τ hτ)]; simp)
        (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)).symm
  have hcancel : NormedSpace.exp ((t₁ - t₀) • M) * NormedSpace.exp ((t₀ - t₁) • M) = 1 := by
    rw [← NormedSpace.exp_add_of_commute
      (((Commute.refl M).smul_left (t₁ - t₀)).smul_right (t₀ - t₁)),
      ← add_smul, show (t₁ - t₀) + (t₀ - t₁) = 0 by ring, zero_smul, NormedSpace.exp_zero]
  calc
    z t₁ = (NormedSpace.exp ((t₁ - t₀) • M) * NormedSpace.exp ((t₀ - t₁) • M)) *ᵥ z t₁ := by
          rw [hcancel, Matrix.one_mulVec]
    _ = NormedSpace.exp ((t₁ - t₀) • M) *ᵥ w t₁ := by rw [← Matrix.mulVec_mulVec]
    _ = bilinearStepMatrix bsys (t₁ - t₀) u₀ *ᵥ z t₀ := by
          rw [hwt]; simp [w, E, NormedSpace.exp_zero, bilinearStepMatrix, M]

/-- **Section V.C (`eq:piecewisecontrol`, bilinear form)**: For a piecewise-constant control on a
partition $t_0 \le t_1 \le \cdots \le t_s$, any bilinear trajectory satisfies
$z(t_s) = \Phi(\mathfrak{u}_{s-1}) \cdots \Phi(\mathfrak{u}_0) z(t_0)$. -/
theorem bilinear_piecewise_constant_flow {r m : ℕ} (bsys : BilinearSystem r m) :
    ∀ {s : ℕ} {t : Fin (s + 1) → ℝ} (_ : ∀ k : Fin s, t k.castSucc ≤ t k.succ)
      (u : Fin s → Fin m → ℝ) {z : ℝ → Fin r → ℝ}
      (_ : ∀ k : Fin s, bsys.toControlAffine.IsTrajectoryOn (fun _ ↦ u k) z
        (Icc (t k.castSucc) (t k.succ))),
      z (t (Fin.last s)) = piecewiseFlowMatrix bsys t u *ᵥ z (t 0)
  | 0, _, _, _, _, _ => by simp [piecewiseFlowMatrix]
  | s + 1, t, ht, u, z, hz => by
      rw [piecewiseFlowMatrix_succ, ← Matrix.mulVec_mulVec]
      have hlast := bilinear_constant_control_flow bsys (ht (Fin.last s)) (u (Fin.last s))
        (hz (Fin.last s))
      have hprev := bilinear_piecewise_constant_flow bsys
        (t := fun j ↦ t j.castSucc) (fun k ↦ ht k.castSucc)
        (fun k ↦ u k.castSucc) (fun k ↦ hz k.castSucc)
      change z (t (Fin.last (s + 1))) = _
      rw [← Fin.succ_last, hlast, hprev]
      rfl

/-- **Section V.C (`eq:piecewisecontrol`)**: For any exact bilinearization pair
$(\Sigma, \Sigma_b, \Psi)$ with left inverse $\mathcal{P}_n$, any trajectory $x$ of $\Sigma$
driven by piecewise-constant controls $\mathfrak{u}_0, \dots, \mathfrak{u}_{s-1}$ on a partition
$t_0 \le t_1 \le \cdots \le t_s$ satisfies
$$x(t_s) = \mathcal{P}_n\bigl(\Phi(\mathfrak{u}_{s-1}) \cdots \Phi(\mathfrak{u}_0)
\Psi(x(t_0))\bigr).$$ -/
theorem exactBilinearization_piecewise_constant_flow {n r m s : ℕ}
    {sys : ControlAffineSystem n m} {bsys : BilinearSystem r m}
    {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    (hpair : IsExactBilinearizationPair sys bsys Ψ)
    {P : (Fin r → ℝ) → (Fin n → ℝ)} (hP : ∀ x, P (Ψ x) = x)
    {t : Fin (s + 1) → ℝ} (ht : ∀ k : Fin s, t k.castSucc ≤ t k.succ)
    (u : Fin s → Fin m → ℝ) {x : ℝ → Fin n → ℝ}
    (hx : ∀ k : Fin s,
      sys.IsTrajectoryOn (fun _ ↦ u k) x (Icc (t k.castSucc) (t k.succ))) :
    x (t (Fin.last s)) = P (piecewiseFlowMatrix bsys t u *ᵥ Ψ (x (t 0))) := by
  have hz : ∀ k : Fin s,
      bsys.toControlAffine.IsTrajectoryOn (fun _ ↦ u k) (Ψ ∘ x)
        (Icc (t k.castSucc) (t k.succ)) :=
    fun k ↦ hpair.2 (fun _ ↦ u k) x (Icc (t k.castSucc) (t k.succ)) (hx k)
  simpa only [Function.comp_apply, hP] using
    congrArg P (bilinear_piecewise_constant_flow bsys ht u hz)

end Papers.arxiv_2512_17036
