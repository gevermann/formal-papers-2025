module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Papers.arxiv_2511_03347.NoiseConversion
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Induced Riemannian Metric, Volume Density, and Christoffel Calculus

This module formalizes the Riemannian geometry induced by a smooth uniformly elliptic diffusion
tensor $M(x) = \sigma(x)\sigma(x)^\top$ from Sections 1.2 and 2.4 of Ayala, Dirr, Pavliotis, and
Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms:

1. **Inverse diffusion metric**: `invMetricMatrix`, `invMetricBilin`, and the $C^\infty$ metric
   `diffusionRiemannianMetric` on $\mathbb{R}^d$ (`Fin d → ℝ`).
2. **Riemannian volume density and Gibbs measure**: `omegaM` ($\omega_M = \det M^{-1}$),
   `riemannianVolDensity` ($\sqrt{\omega_M}$), exact identification of the pushed-forward
   `TauCeti.riemannianVolume` on `TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)` with
   `volume.withDensity (fun x ↦ ENNReal.ofReal (riemannianVolDensity σ x))`, and
   `diffusionGibbsMeasure`.
3. **Christoffel symbols, metric compatibility, and trace formula**: coordinate expression for
   `TauCeti.Manifold.christoffelSecondKind (invMetricBilin σ)`, connection to
   `CovariantDerivative.leviCivitaConnection` on `WithMetric`, compatibility with both $g$ and $M$,
   and the Christoffel trace identity $\sum_k \Gamma^k_{kj} = \frac{1}{2}\partial_j \log \omega_M
   = \omega_M^{-1/2}\partial_j(\sqrt{\omega_M})$.

## Main declarations

* `Papers.arxiv_2511_03347.invMetricMatrix`, `Papers.arxiv_2511_03347.invMetricBilin`,
  `Papers.arxiv_2511_03347.diffusionRiemannianMetric`
* `Papers.arxiv_2511_03347.omegaM`, `Papers.arxiv_2511_03347.riemannianVolDensity`,
  `Papers.arxiv_2511_03347.map_ofWithMetric_riemannianVolume`,
  `Papers.arxiv_2511_03347.diffusionGibbsMeasure`
* `Papers.arxiv_2511_03347.christoffelSecondKind_invMetricBilin_coord`,
  `Papers.arxiv_2511_03347.leviCivitaConnection_withMetric_eq_fderiv_add_christoffelSecondKind`,
  `Papers.arxiv_2511_03347.coordPartial_invMetricMatrix_sub_christoffel`,
  `Papers.arxiv_2511_03347.coordPartial_diffusionMatrix_add_christoffel`,
  `christoffelSecondKind_invMetricBilin_trace_eq_half_coordPartial_log_omegaM`,
  `christoffelSecondKind_invMetricBilin_trace_eq_inv_sqrt_mul_coordPartial`.

## Source correspondence

Corresponds to `main.tex`:
* Section 1.2 (`main.tex:141-155`): `invMetricMatrix`, `invMetricBilin`,
  `diffusionRiemannianMetric`, `omegaM`, `riemannianVolDensity`,
  `map_ofWithMetric_riemannianVolume`, `diffusionGibbsMeasure`.
* Section 2.4 (`main.tex:365-408`): `christoffelSecondKind_invMetricBilin_coord`,
  `leviCivitaConnection_withMetric_eq_fderiv_add_christoffelSecondKind`,
  `coordPartial_invMetricMatrix_sub_christoffel`, `coordPartial_diffusionMatrix_add_christoffel`,
  `christoffelSecondKind_invMetricBilin_trace_eq_half_coordPartial_log_omegaM`,
  `christoffelSecondKind_invMetricBilin_trace_eq_inv_sqrt_mul_coordPartial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03347

open Bundle Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold Matrix Matrix.Norms.Operator

/-! ### Inverse diffusion metric and smooth Riemannian structure -/

/-- Inverse diffusion (Riemannian metric) matrix $g(x) := M(x)^{-1} =
(\sigma(x)\sigma(x)^\top)^{-1}$ associated with a volatility matrix field
$\sigma : \mathbb{R}^d \to \mathbb{R}^{d \times m}$. -/
noncomputable def invMetricMatrix {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (diffusionMatrix σ x)⁻¹

/-- Definitional function equality for `invMetricMatrix`. -/
theorem invMetricMatrix_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    invMetricMatrix σ = fun x ↦ (diffusionMatrix σ x)⁻¹ := by rfl

/-- Pointwise evaluation of `invMetricMatrix`. -/
@[simp, grind =] theorem invMetricMatrix_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    invMetricMatrix σ x = (diffusionMatrix σ x)⁻¹ := by rfl

/-- Every inverse diffusion matrix $g(x) = M(x)^{-1}$ is symmetric. -/
theorem invMetricMatrix_isSymm {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) : (invMetricMatrix σ x).IsSymm := by
  rw [invMetricMatrix_apply, Matrix.IsSymm, Matrix.transpose_nonsing_inv,
    (diffusionMatrix_isSymm σ x).eq]

/-- Left inverse identity $g(x)\,M(x) = I$ when $M(x)$ is positive definite. -/
theorem invMetricMatrix_mul_diffusionMatrix {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hpos : (diffusionMatrix σ x).PosDef) :
    invMetricMatrix σ x * diffusionMatrix σ x = 1 :=
  Matrix.nonsing_inv_mul _ hpos.det_pos.ne'.isUnit

/-- Right inverse identity $M(x)\,g(x) = I$ when $M(x)$ is positive definite. -/
theorem diffusionMatrix_mul_invMetricMatrix {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hpos : (diffusionMatrix σ x).PosDef) :
    diffusionMatrix σ x * invMetricMatrix σ x = 1 :=
  Matrix.mul_nonsing_inv _ hpos.det_pos.ne'.isUnit

/-- Positive definiteness of $M(x)$ implies positive definiteness of $g(x) = M(x)^{-1}$. -/
theorem invMetricMatrix_posDef {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hpos : (diffusionMatrix σ x).PosDef) : (invMetricMatrix σ x).PosDef :=
  hpos.inv

private noncomputable def matrixToBilinCLMOp {d : ℕ} :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦
              LinearMap.toContinuousLinearMap
                { toFun := fun w ↦ dotProduct v (A *ᵥ w)
                  map_add' := fun w₁ w₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add]
                  map_smul' := fun c w ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
            map_add' := fun v₁ v₂ ↦ by ext w; simp [add_dotProduct]
            map_smul' := fun c v ↦ by ext w; simp [smul_dotProduct] }
      map_add' := fun A B ↦ by
        ext v w
        simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by
        ext v w
        simp [Matrix.smul_mulVec, dotProduct_smul] }

/-- Continuous bilinear form $g_x(v, w) = v^\top M(x)^{-1} w$ on $\mathbb{R}^d$. -/
noncomputable def invMetricBilin {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  matrixToBilinCLMOp (invMetricMatrix σ x)

/-- Pointwise evaluation of `invMetricBilin`: $g_x(v, w) = v \cdot (M(x)^{-1} w)$. -/
@[simp, grind =] theorem invMetricBilin_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x v w : Fin d → ℝ) :
    invMetricBilin σ x v w = dotProduct v (invMetricMatrix σ x *ᵥ w) := by
  simp [invMetricBilin, matrixToBilinCLMOp]

/-- On standard basis vectors, `invMetricBilin` recovers the matrix entry $g_{ij}(x)$. -/
theorem invMetricBilin_basis {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    invMetricBilin σ x (Pi.single i 1) (Pi.single j 1) = invMetricMatrix σ x i j := by
  simp [invMetricBilin_apply, Matrix.mulVec_single]

/-- Symmetry of the bilinear form `invMetricBilin`. -/
theorem invMetricBilin_symm {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x v w : Fin d → ℝ) : invMetricBilin σ x v w = invMetricBilin σ x w v := by
  rw [invMetricBilin_apply, invMetricBilin_apply, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (invMetricMatrix_isSymm σ x).eq, dotProduct_comm]

/-- `invMetricBilin σ x` is symmetric as a bilinear form. -/
theorem isSymm_toBilinForm_invMetricBilin {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    (invMetricBilin σ x).toBilinForm.IsSymm :=
  ⟨fun v w ↦ invMetricBilin_symm σ x v w⟩

/-- Strict positivity of `invMetricBilin σ x` on nonzero vectors when $M(x)$ is positive definite.
-/
theorem invMetricBilin_pos {d m : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {x : Fin d → ℝ} (hpos : (diffusionMatrix σ x).PosDef) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < invMetricBilin σ x v v := by
  simpa [invMetricBilin_apply, star_trivial] using
    (invMetricMatrix_posDef hpos).dotProduct_mulVec_pos hv

/-- Nondegeneracy of `invMetricBilin σ x` when $M(x)$ is positive definite. -/
theorem nondegenerate_toBilinForm_invMetricBilin {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hpos : (diffusionMatrix σ x).PosDef) :
    (invMetricBilin σ x).toBilinForm.Nondegenerate := by
  refine LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (isSymm_toBilinForm_invMetricBilin σ x).isRefl |>.2 fun v hv ↦ ?_
  by_contra hv0
  have h0 := hv v
  rw [ContinuousLinearMap.toBilinForm_apply] at h0
  exact (invMetricBilin_pos hpos hv0).ne' h0

private noncomputable def matrixEntryCLM {d₁ d₂ : ℕ} (i : Fin d₁) (j : Fin d₂) :
    Matrix (Fin d₁) (Fin d₂) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma contDiff_matrix_of_entries {d d₁ d₂ : ℕ} {n : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hA : ∀ i j, ContDiff ℝ n (fun x ↦ A x i j)) : ContDiff ℝ n A := by
  let L : (Fin d₁ → Fin d₂ → ℝ) →L[ℝ] Matrix (Fin d₁) (Fin d₂) ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hcomp : A = L ∘ fun x i j ↦ A x i j := by
    ext x i j; rfl
  rw [hcomp]
  exact L.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hA i j)

private lemma differentiableAt_matrix_of_entries {d d₁ d₂ : ℕ} {x : Fin d → ℝ}
    {A : (Fin d → ℝ) → Matrix (Fin d₁) (Fin d₂) ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) : DifferentiableAt ℝ A x := by
  let L : (Fin d₁ → Fin d₂ → ℝ) →L[ℝ] Matrix (Fin d₁) (Fin d₂) ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hcomp : A = L ∘ fun y i j ↦ A y i j := by
    ext y i j; rfl
  rw [hcomp]
  exact L.differentiableAt.comp x
    (differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ hA i j)

private lemma contDiff_adjugate_of_entries {d : ℕ} {n : ℕ∞ω}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, ContDiff ℝ n (fun x ↦ A x i j)) :
    ContDiff ℝ n (fun x ↦ (A x).adjugate) := by
  classical
  refine contDiff_matrix_of_entries fun i j ↦ ?_
  have hexp : (fun x ↦ (A x).adjugate i j) =
      fun x ↦ ((A x).updateRow j (Pi.single i (1 : ℝ))).det :=
    funext fun x ↦ Matrix.adjugate_apply _ _ _
  rw [hexp]
  refine Matrix.contDiff_det.comp (contDiff_matrix_of_entries fun k l ↦ ?_)
  by_cases hkj : k = j
  · subst k
    simpa only [Matrix.updateRow_self] using contDiff_const
  · simpa only [Matrix.updateRow_apply, hkj, ite_false] using hA k l

private lemma differentiableAt_adjugate_of_entries {d : ℕ} {x : Fin d → ℝ}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ (fun y ↦ (A y).adjugate) x := by
  classical
  refine differentiableAt_matrix_of_entries fun i j ↦ ?_
  have hexp : (fun y ↦ (A y).adjugate i j) =
      fun y ↦ ((A y).updateRow j (Pi.single i (1 : ℝ))).det :=
    funext fun y ↦ Matrix.adjugate_apply _ _ _
  rw [hexp]
  refine (Matrix.differentiable_det _).comp x (differentiableAt_matrix_of_entries fun k l ↦ ?_)
  by_cases hkj : k = j
  · subst k
    simpa only [Matrix.updateRow_self] using differentiableAt_const _
  · simpa only [Matrix.updateRow_apply, hkj, ite_false] using hA k l

/-- Entrywise differentiability of $\sigma$ at $x$ implies differentiability of `diffusionMatrix σ`
at $x$. -/
theorem differentiableAt_diffusionMatrix {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x) :
    DifferentiableAt ℝ (diffusionMatrix σ) x := by
  refine differentiableAt_matrix_of_entries fun i j ↦ ?_
  simp_rw [diffusionMatrix_entry]
  exact DifferentiableAt.fun_sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)

/-- Entrywise $C^n$ regularity of $\sigma$ implies $C^n$ regularity of `diffusionMatrix σ`. -/
theorem contDiff_diffusionMatrix {d m : ℕ} {n : ℕ∞ω}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ n (fun x ↦ σ x i j)) :
    ContDiff ℝ n (diffusionMatrix σ) := by
  refine contDiff_matrix_of_entries fun i j ↦ ?_
  simp_rw [diffusionMatrix_entry]
  exact ContDiff.sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)

/-- Differentiability of `invMetricMatrix σ` at $x$ from entrywise differentiability of $\sigma$
and positive definiteness of $M(x)$. -/
theorem differentiableAt_invMetricMatrix {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) :
    DifferentiableAt ℝ (invMetricMatrix σ) x := by
  have hM := differentiableAt_diffusionMatrix hσ
  have hM_entry : ∀ i j, DifferentiableAt ℝ (fun y ↦ diffusionMatrix σ y i j) x := fun i j ↦ by
    simp_rw [diffusionMatrix_entry]
    exact DifferentiableAt.fun_sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)
  have hdet : DifferentiableAt ℝ (fun y ↦ (diffusionMatrix σ y).det) x :=
    (Matrix.differentiable_det _).comp x hM
  have hadj : DifferentiableAt ℝ (fun y ↦ (diffusionMatrix σ y).adjugate) x :=
    differentiableAt_adjugate_of_entries hM_entry
  have hinv_eq : invMetricMatrix σ =
      fun y ↦ ((diffusionMatrix σ y).det)⁻¹ • (diffusionMatrix σ y).adjugate := funext fun y ↦ by
    rw [invMetricMatrix_apply, Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv_eq]
  exact (hdet.inv hpos.det_pos.ne').smul hadj

/-- Smoothness ($C^n$) of `invMetricMatrix σ` from entrywise $C^n$ regularity of $\sigma$ and
pointwise positive definiteness of $M$. -/
theorem contDiff_invMetricMatrix {d m : ℕ} {n : ℕ∞ω}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ n (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    ContDiff ℝ n (invMetricMatrix σ) := by
  have hM := contDiff_diffusionMatrix hσ
  have hM_entry : ∀ i j, ContDiff ℝ n (fun x ↦ diffusionMatrix σ x i j) := fun i j ↦ by
    simp_rw [diffusionMatrix_entry]
    exact ContDiff.sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)
  have hdet : ContDiff ℝ n (fun x ↦ (diffusionMatrix σ x).det) :=
    Matrix.contDiff_det.comp hM
  have hadj : ContDiff ℝ n (fun x ↦ (diffusionMatrix σ x).adjugate) :=
    contDiff_adjugate_of_entries hM_entry
  have hinv_eq : invMetricMatrix σ =
      fun x ↦ ((diffusionMatrix σ x).det)⁻¹ • (diffusionMatrix σ x).adjugate := funext fun x ↦ by
    rw [invMetricMatrix_apply, Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv_eq]
  exact (hdet.inv fun x ↦ (hpos x).det_pos.ne').smul hadj

/-- Differentiability of `invMetricBilin σ` at $x$. -/
theorem differentiableAt_invMetricBilin {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) :
    DifferentiableAt ℝ (invMetricBilin σ) x := by
  have heq : invMetricBilin σ = matrixToBilinCLMOp ∘ invMetricMatrix σ := by
    ext y v w
    simp [matrixToBilinCLMOp]
  rw [heq]
  exact (matrixToBilinCLMOp (d := d)).differentiableAt.comp x
    (differentiableAt_invMetricMatrix hσ hpos)

/-- Smoothness ($C^n$) of `invMetricBilin σ`. -/
theorem contDiff_invMetricBilin {d m : ℕ} {n : ℕ∞ω}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ n (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    ContDiff ℝ n (invMetricBilin σ) := by
  have heq : invMetricBilin σ = matrixToBilinCLMOp ∘ invMetricMatrix σ := by
    ext y v w
    simp [matrixToBilinCLMOp]
  rw [heq]
  exact (matrixToBilinCLMOp (d := d)).contDiff.comp (contDiff_invMetricMatrix hσ hpos)

private noncomputable def tangentBilinToModel {d : ℕ} (y : Fin d → ℝ)
    (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) :
    TangentSpace 𝓘(ℝ, Fin d → ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℝ) y →L[ℝ] ℝ :=
  let e := VectorBundle.continuousLinearEquivAt ℝ (Fin d → ℝ)
    (fun z : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) z) y
  let _ : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, Fin d → ℝ) y) := e.isNormableSpace
  B.bilinearComp
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) y).toContinuousLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) y).toContinuousLinearMap

private lemma tangentBilinToModel_apply {d : ℕ} (y : Fin d → ℝ)
    (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :
    tangentBilinToModel y B v w = B v w := by
  let e := VectorBundle.continuousLinearEquivAt ℝ (Fin d → ℝ)
    (fun z : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) z) y
  let _ : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, Fin d → ℝ) y) := e.isNormableSpace
  rw [tangentBilinToModel, ContinuousLinearMap.bilinearComp_apply]
  rfl

private noncomputable def invMetricBilinearSection {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    BilinearSection 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)
      (fun x : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) x) ℝ ∞ where
  toFun x := tangentBilinToModel x (invMetricBilin σ x)
  contMDiff_toFun := fun x ↦ by
    rw [contMDiffAt_section_iff]
    have hcont : ContMDiffAt 𝓘(ℝ, Fin d → ℝ)
        𝓘(ℝ, (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) ∞ (invMetricBilin σ) x :=
      (contDiff_invMetricBilin (n := ∞) (fun i j ↦ hσ i j) hpos).contDiffAt.contMDiffAt
    refine hcont.congr_of_eventuallyEq ?_
    refine Filter.Eventually.of_forall fun y ↦ ?_
    ext v w
    rw [trivializationAt_bilinearForm_apply (by simp : y ∈ (chartAt (Fin d → ℝ) x).source)]
    have htc : ∀ u : Fin d → ℝ, tangentCoordChange 𝓘(ℝ, Fin d → ℝ) x y y u = u := fun u ↦ by
      simp [tangentCoordChange]
    rw [htc v, htc w]
    exact tangentBilinToModel_apply y (invMetricBilin σ y) v w

/-- Smooth ($C^\infty$) Riemannian metric on $\mathbb{R}^d$ induced by $g(x) = M(x)^{-1}$ for a
smooth uniformly elliptic volatility matrix field $\sigma$. -/
noncomputable def diffusionRiemannianMetric {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun x : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) x) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (invMetricBilinearSection hσ hell.posDef)
    ((mem_positiveDefiniteBilinearSections _).2
      ⟨(mem_symmetricBilinearSections _).2 fun x v w ↦ by
        change tangentBilinToModel x (invMetricBilin σ x) v w =
          tangentBilinToModel x (invMetricBilin σ x) w v
        rw [tangentBilinToModel_apply, tangentBilinToModel_apply]
        exact invMetricBilin_symm σ x v w,
       fun x v hv ↦ by
        change 0 < tangentBilinToModel x (invMetricBilin σ x) v v
        rw [tangentBilinToModel_apply]
        exact invMetricBilin_pos (hell.posDef x) hv⟩)

/-- Pointwise inner product of `diffusionRiemannianMetric` is `invMetricBilin`. -/
@[simp] theorem diffusionRiemannianMetric_inner {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ) (x : Fin d → ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) x) :
    (diffusionRiemannianMetric hσ hell).inner x v w = invMetricBilin σ x v w :=
  (Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x v w).trans
    (tangentBilinToModel_apply x (invMetricBilin σ x) v w)

/-! ### Riemannian volume density and Gibbs measure -/

/-- Determinant of the Riemannian metric tensor, $\omega_M(x) := \det(M(x)^{-1})$. -/
noncomputable def omegaM {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (invMetricMatrix σ x).det

/-- Definitional function equality for `omegaM`. -/
theorem omegaM_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    omegaM σ = fun x ↦ (invMetricMatrix σ x).det := by rfl

/-- Pointwise evaluation of `omegaM`. -/
@[simp, grind =] theorem omegaM_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    omegaM σ x = (invMetricMatrix σ x).det := by rfl

/-- $\omega_M(x) = (\det M(x))^{-1}$. -/
theorem omegaM_eq_det_inv {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) : omegaM σ x = ((diffusionMatrix σ x).det)⁻¹ := by
  rw [omegaM_apply, invMetricMatrix_apply, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

/-- Nonnegativity of $\omega_M(x)$ for any volatility matrix field $\sigma$. -/
theorem omegaM_nonneg {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    0 ≤ omegaM σ x := by
  rw [omegaM_eq_det_inv]
  exact inv_nonneg.mpr (diffusionMatrix_posSemidef σ x).det_nonneg

/-- Strict positivity of $\omega_M(x)$ when $M(x)$ is positive definite. -/
theorem omegaM_pos {d m : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hpos : (diffusionMatrix σ x).PosDef) : 0 < omegaM σ x :=
  (invMetricMatrix_posDef hpos).det_pos

/-- Differentiability of $\omega_M$ at $x$. -/
theorem differentiableAt_omegaM {d m : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) :
    DifferentiableAt ℝ (omegaM σ) x :=
  (Matrix.differentiable_det _).comp x (differentiableAt_invMetricMatrix hσ hpos)

/-- Smoothness ($C^n$) of $\omega_M$. -/
theorem contDiff_omegaM {d m : ℕ} {n : ℕ∞ω} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ n (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    ContDiff ℝ n (omegaM σ) :=
  Matrix.contDiff_det.comp (contDiff_invMetricMatrix hσ hpos)

/-- Riemannian volume density $\sqrt{\omega_M(x)} = \sqrt{\det(M(x)^{-1})}$ in Euclidean
coordinates. -/
noncomputable def riemannianVolDensity {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (omegaM σ x)

/-- Definitional function equality for `riemannianVolDensity`. -/
theorem riemannianVolDensity_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    riemannianVolDensity σ = fun x ↦ Real.sqrt (omegaM σ x) := by rfl

/-- Pointwise evaluation of `riemannianVolDensity`. -/
@[simp, grind =] theorem riemannianVolDensity_apply {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    riemannianVolDensity σ x = Real.sqrt (omegaM σ x) := by rfl

/-- Nonnegativity of `riemannianVolDensity`. -/
theorem riemannianVolDensity_nonneg {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    0 ≤ riemannianVolDensity σ x :=
  Real.sqrt_nonneg _

/-- Strict positivity of `riemannianVolDensity` when $M(x)$ is positive definite. -/
theorem riemannianVolDensity_pos {d m : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {x : Fin d → ℝ} (hpos : (diffusionMatrix σ x).PosDef) :
    0 < riemannianVolDensity σ x :=
  Real.sqrt_pos.mpr (omegaM_pos hpos)

/-- Squaring `riemannianVolDensity` recovers $\omega_M$. -/
theorem riemannianVolDensity_sq {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    riemannianVolDensity σ x ^ 2 = omegaM σ x :=
  Real.sq_sqrt (omegaM_nonneg σ x)

/-- Differentiability of `riemannianVolDensity` at $x$. -/
theorem differentiableAt_riemannianVolDensity {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) :
    DifferentiableAt ℝ (riemannianVolDensity σ) x :=
  (Real.hasDerivAt_sqrt (omegaM_pos hpos).ne').differentiableAt.comp x
    (differentiableAt_omegaM hσ hpos)

/-- Smoothness ($C^n$) of `riemannianVolDensity`. -/
theorem contDiff_riemannianVolDensity {d m : ℕ} {n : ℕ∞ω}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ n (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) :
    ContDiff ℝ n (riemannianVolDensity σ) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (Real.contDiffAt_sqrt (omegaM_pos (hpos x)).ne').comp x
      (contDiff_omegaM hσ hpos).contDiffAt

private lemma lintegral_extChartAt_finBasis_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [m : MeasurableSpace E] [BorelSpace E]
    (s : Set E) (f : E → ℝ≥0∞) :
    @lintegral E extChartAtMeasurableSpaceE (@Measure.restrict E extChartAtMeasurableSpaceE
        (@Module.Basis.addHaar _ E _ _ _ extChartAtMeasurableSpaceE
          extChartAtBorelSpaceE (Module.finBasis ℝ E)) s) f =
      ∫⁻ y in s, f y ∂(Module.finBasis ℝ E).addHaar := by
  obtain rfl : m = extChartAtMeasurableSpaceE := BorelSpace.measurable_eq
  congr!

/-- The pushed-forward Riemannian volume measure of `TauCeti.WithMetric (diffusionRiemannianMetric
hσ hell)` agrees identically with Lebesgue measure weighted by `riemannianVolDensity σ`: the
change-of-basis factor $|\det T|$ between `Module.finBasis ℝ (Fin d → ℝ)` and `Pi.basisFun ℝ
(Fin d)` cancels between `TauCeti.chartVolumeDensity` and `(Module.finBasis ℝ (Fin d →
ℝ)).addHaar`. -/
theorem map_ofWithMetric_riemannianVolume {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ) :
    Measure.map
        (TauCeti.WithMetric.ofWithMetric :
          TauCeti.WithMetric (diffusionRiemannianMetric hσ hell) → Fin d → ℝ)
        (TauCeti.riemannianVolume 𝓘(ℝ, Fin d → ℝ)
          (TauCeti.WithMetric (diffusionRiemannianMetric hσ hell))) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (riemannianVolDensity σ x)) := by
  let g := diffusionRiemannianMetric hσ hell
  let _ : RiemannianBundle (fun x : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (Fin d → ℝ)
      (fun x : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hmap : Measure.map (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → Fin d → ℝ)
      (TauCeti.riemannianVolume 𝓘(ℝ, Fin d → ℝ) (TauCeti.WithMetric g)) =
      TauCeti.riemannianVolume 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) :=
    (TauCeti.WithMetric.measurePreserving_ofWithMetric g).map_eq
  rw [hmap]
  set b := Module.finBasis ℝ (Fin d → ℝ)
  let e : Fin (Module.finrank ℝ (Fin d → ℝ)) ≃ Fin d :=
    finCongr (Module.finrank_fin_fun ℝ)
  let b' : Module.Basis (Fin d) ℝ (Fin d → ℝ) := b.reindex e
  let T : Matrix (Fin d) (Fin d) ℝ := Matrix.of b'
  have hT_det : T.det ≠ 0 := by
    have hunit : IsUnit ((Pi.basisFun ℝ (Fin d)).det b') := (Pi.basisFun ℝ (Fin d)).isUnit_det b'
    rw [Pi.basisFun_det_apply] at hunit
    exact hunit.ne_zero
  have hb_addHaar : b.addHaar = (|T.det|⁻¹).toNNReal • (volume : Measure (Fin d → ℝ)) := by
    rw [← b.addHaar_reindex e]
    change b'.addHaar = _
    rw [Module.Basis.addHaar_eq_iff]
    have hvol : (volume : Measure (Fin d → ℝ)) b'.parallelepiped = ENNReal.ofReal |T.det| := by
      have hpi : (Pi.basisFun ℝ (Fin d)).addHaar = (volume : Measure (Fin d → ℝ)) := by
        rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
          addHaarMeasure_eq_volume_pi]
      rw [← hpi, Module.Basis.coe_parallelepiped, Measure.addHaar_parallelepiped,
        Pi.basisFun_det_apply]
    rw [smul_apply, hvol]
    change ENNReal.ofReal |T.det|⁻¹ * ENNReal.ofReal |T.det| = 1
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (abs_ne_zero.mpr hT_det),
      ENNReal.ofReal_one]
  have hdens : ∀ y : Fin d → ℝ,
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ, Fin d → ℝ)) (0 : Fin d → ℝ) y =
        |T.det| * riemannianVolDensity σ y := fun y ↦ by
    have hgram : ((Riemannian.Tensor.chartGramMatrix
        (I := 𝓘(ℝ, Fin d → ℝ)) (0 : Fin d → ℝ) y).submatrix e.symm e.symm) =
        T * invMetricMatrix σ y * Tᵀ := by
      ext i j
      have hframe : ∀ k, Riemannian.Tensor.chartLocalFrame
          (I := 𝓘(ℝ, Fin d → ℝ)) (0 : Fin d → ℝ) k y = b k := fun k ↦ by
        rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, TangentBundle.symmL_model_space]
        rfl
      simp only [Matrix.submatrix_apply, Riemannian.Tensor.chartGramMatrix_apply]
      rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle, diffusionRiemannianMetric_inner,
        hframe, hframe]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, T, Matrix.of_apply, b',
        Module.Basis.reindex_apply, invMetricBilin_apply, dotProduct, Matrix.mulVec]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hdet : (Riemannian.Tensor.chartGramMatrix
        (I := 𝓘(ℝ, Fin d → ℝ)) (0 : Fin d → ℝ) y).det = T.det ^ 2 * omegaM σ y := by
      have hsub := Matrix.det_submatrix_equiv_self e.symm
        (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, Fin d → ℝ)) (0 : Fin d → ℝ) y)
      rw [← hsub, hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, omegaM_apply]
      ring
    rw [TauCeti.chartVolumeDensity_def, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      riemannianVolDensity_apply]
  ext s hs
  have hchart : (TauCeti.riemannianVolume 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)) s =
      TauCeti.chartRiemannianVolume (I := 𝓘(ℝ, Fin d → ℝ)) (0 : Fin d → ℝ) s := by
    rw [← TauCeti.riemannianVolume_restrict_source (I := 𝓘(ℝ, Fin d → ℝ)) (0 : Fin d → ℝ),
      Measure.restrict_eq_self _ (fun x _ ↦ mem_chart_source (Fin d → ℝ) x)]
  rw [hchart, TauCeti.chartRiemannianVolume_apply (0 : Fin d → ℝ) hs]
  have himage : extChartAt 𝓘(ℝ, Fin d → ℝ) (0 : Fin d → ℝ) ''
      (s ∩ (extChartAt 𝓘(ℝ, Fin d → ℝ) (0 : Fin d → ℝ)).source) = s := by
    ext y
    simp
  rw [himage, lintegral_extChartAt_finBasis_eq, hb_addHaar, Measure.restrict_smul,
    lintegral_smul_measure]
  change (ENNReal.ofReal |T.det|⁻¹ : ℝ≥0∞) * _ = _
  rw [withDensity_apply _ hs,
    ← lintegral_const_mul' (ENNReal.ofReal |T.det|⁻¹) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  have hsymm_y : (extChartAt 𝓘(ℝ, Fin d → ℝ) (0 : Fin d → ℝ)).symm y = y := rfl
  rw [hsymm_y, hdens y, ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (abs_ne_zero.mpr hT_det),
    ENNReal.ofReal_one, one_mul]

/-- Integration against `TauCeti.riemannianVolume` on
`TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)` reduces to Euclidean Lebesgue integration
weighted by `riemannianVolDensity σ`. -/
theorem integral_ofWithMetric_riemannianVolume {d m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ) (φ : (Fin d → ℝ) → F) :
    ∫ x, φ x.ofWithMetric
        ∂TauCeti.riemannianVolume 𝓘(ℝ, Fin d → ℝ)
          (TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)) =
      ∫ x, riemannianVolDensity σ x • φ x ∂(volume : Measure (Fin d → ℝ)) := by
  have hemb : MeasurableEmbedding
      (TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric (diffusionRiemannianMetric hσ hell) → Fin d → ℝ) := by
    simpa only [TauCeti.WithMetric.coe_homeomorph] using
      (TauCeti.WithMetric.homeomorph (diffusionRiemannianMetric hσ hell)).measurableEmbedding
  rw [← hemb.integral_map, map_ofWithMetric_riemannianVolume hσ hell]
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (riemannianVolDensity σ x)) :=
    ENNReal.measurable_ofReal.comp
      (contDiff_riemannianVolDensity (n := ∞) (fun i j ↦ hσ i j) hell.posDef).continuous.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (riemannianVolDensity_nonneg σ x)]

/-- Riemannian Gibbs measure (`eq.gibbs-g`):
$G(dx) = Z_V^{-1} e^{-V(x)} \sqrt{\omega_M(x)}\,dx$ on $\mathbb{R}^d$. -/
noncomputable def diffusionGibbsMeasure {d m : ℕ} (Z_V : ℝ) (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) : Measure (Fin d → ℝ) :=
  (volume : Measure (Fin d → ℝ)).withDensity
    fun x ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x) * riemannianVolDensity σ x)

/-- Definitional equality for `diffusionGibbsMeasure`. -/
theorem diffusionGibbsMeasure_def {d m : ℕ} (Z_V : ℝ) (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    diffusionGibbsMeasure Z_V V σ =
      (volume : Measure (Fin d → ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x) * riemannianVolDensity σ x) := by rfl

/-- `diffusionGibbsMeasure` equals $Z_V^{-1} e^{-V}$ weighting the pushed-forward Riemannian
volume measure. -/
theorem diffusionGibbsMeasure_eq_withDensity_riemannianVolume {d m : ℕ} (Z_V : ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : Measurable V) {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ) :
    diffusionGibbsMeasure Z_V V σ =
      (Measure.map
        (TauCeti.WithMetric.ofWithMetric :
          TauCeti.WithMetric (diffusionRiemannianMetric hσ hell) → Fin d → ℝ)
        (TauCeti.riemannianVolume 𝓘(ℝ, Fin d → ℝ)
          (TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)))).withDensity
        (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x))) := by
  rw [map_ofWithMetric_riemannianVolume hσ hell, diffusionGibbsMeasure_def]
  have hmeas₁ : Measurable (fun x ↦ ENNReal.ofReal (riemannianVolDensity σ x)) :=
    ENNReal.measurable_ofReal.comp
      (contDiff_riemannianVolDensity (n := ∞) (fun i j ↦ hσ i j) hell.posDef).continuous.measurable
  have hmeas₂ : Measurable (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (hV.neg.exp)))
  rw [← withDensity_mul _ hmeas₁ hmeas₂]
  congr 1
  ext x
  rw [Pi.mul_apply, mul_comm (ENNReal.ofReal (riemannianVolDensity σ x)),
    ← ENNReal.ofReal_mul' (riemannianVolDensity_nonneg σ x)]

/-- When $Z_V = \int_{\mathbb{R}^d} e^{-V(x)}\sqrt{\omega_M(x)}\,dx > 0$ with $e^{-V}\sqrt{\omega_M}
\in L^1(\mathbb{R}^d)$, `diffusionGibbsMeasure` is a probability measure. -/
theorem isProbabilityMeasure_diffusionGibbsMeasure {d m : ℕ} {Z_V : ℝ}
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hint : Integrable (fun x ↦ Real.exp (-V x) * riemannianVolDensity σ x)
      (volume : Measure (Fin d → ℝ)))
    (hZ : Z_V = ∫ x, Real.exp (-V x) * riemannianVolDensity σ x ∂(volume : Measure (Fin d → ℝ)))
    (hZ_pos : 0 < Z_V) :
    IsProbabilityMeasure (diffusionGibbsMeasure Z_V V σ) := by
  refine ⟨?_⟩
  rw [diffusionGibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint' : Integrable (fun x ↦ Z_V⁻¹ * Real.exp (-V x) * riemannianVolDensity σ x)
      (volume : Measure (Fin d → ℝ)) := by
    simpa only [mul_assoc] using hint.const_mul Z_V⁻¹
  have hnn : ∀ x, 0 ≤ Z_V⁻¹ * Real.exp (-V x) * riemannianVolDensity σ x := fun x ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_pos _).le)
      (riemannianVolDensity_nonneg σ x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint' (Filter.Eventually.of_forall hnn)]
  have heq : ∫ x, Z_V⁻¹ * Real.exp (-V x) * riemannianVolDensity σ x
      ∂(volume : Measure (Fin d → ℝ)) = 1 := by
    simp_rw [mul_assoc, integral_const_mul, ← hZ, inv_mul_cancel₀ hZ_pos.ne']
  rw [heq, ENNReal.ofReal_one]

/-! ### Christoffel symbols, metric compatibility, and trace identity (§2.4) -/

private lemma fderiv_invMetricBilin_basis {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (a b c : Fin d) :
    fderiv ℝ (invMetricBilin σ) x (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) =
      coordPartial a (fun y ↦ invMetricMatrix σ y b c) x := by
  have hg : DifferentiableAt ℝ (invMetricBilin σ) x :=
    differentiableAt_invMetricBilin hσ hpos
  have h1 : fderiv ℝ (invMetricBilin σ) x (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) =
      fderiv ℝ (fun y ↦ invMetricBilin σ y (Pi.single b 1) (Pi.single c 1)) x (Pi.single a 1) := by
    rw [fderiv_clm_apply_const_apply (hg.clm_apply (differentiableAt_const _)),
      fderiv_clm_apply_const_apply hg]
  have h2 : (fun y ↦ invMetricBilin σ y (Pi.single b 1) (Pi.single c 1)) =
      fun y ↦ invMetricMatrix σ y b c := funext fun y ↦ invMetricBilin_basis σ y b c
  have hdiff : DifferentiableAt ℝ (fun y ↦ invMetricMatrix σ y b c) x := by
    rw [← h2]
    exact ((hg.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _))
  rw [h1, h2, coordPartial_apply, hdiff.lineDeriv_eq_fderiv]

/-- Coordinate formula for the Christoffel symbols of the second kind of `invMetricBilin σ`
in the standard basis `Pi.basisFun ℝ (Fin d)`:
$\Gamma^k_{ij} = \frac{1}{2}\sum_\ell M^{k\ell}(\partial_i g_{j\ell} + \partial_j g_{i\ell} -
\partial_\ell g_{ij})$. -/
theorem christoffelSecondKind_invMetricBilin_coord {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (i j k : Fin d) :
    christoffelSecondKind (invMetricBilin σ) x (Pi.single i 1) (Pi.single j 1) k =
      (1 / 2 : ℝ) * ∑ l : Fin d, diffusionMatrix σ x k l *
        (coordPartial i (fun y ↦ invMetricMatrix σ y j l) x +
          coordPartial j (fun y ↦ invMetricMatrix σ y i l) x -
          coordPartial l (fun y ↦ invMetricMatrix σ y i j) x) := by
  let b := Pi.basisFun ℝ (Fin d)
  have hb_eq : ∀ a : Fin d, b a = Pi.single a (1 : ℝ) := fun a ↦ Pi.basisFun_apply ℝ (Fin d) a
  have hrepr : ∀ v : Fin d → ℝ, b.repr v k = v k := fun v ↦ Pi.basisFun_repr ℝ (Fin d) v k
  have hmat : LinearMap.toMatrix₂ b b (invMetricBilin σ x).toBilinForm = invMetricMatrix σ x := by
    ext a c
    simp [LinearMap.toMatrix₂_apply, hb_eq]
  have hmat_inv : (LinearMap.toMatrix₂ b b (invMetricBilin σ x).toBilinForm)⁻¹ =
      diffusionMatrix σ x := by
    rw [hmat, invMetricMatrix_apply, Matrix.nonsing_inv_nonsing_inv _ hpos.det_pos.ne'.isUnit]
  have h := repr_christoffelSecondKind (isSymm_toBilinForm_invMetricBilin σ x)
    (nondegenerate_toBilinForm_invMetricBilin hpos) b i j k
  rw [hrepr, hb_eq i, hb_eq j, hmat_inv, ← one_div] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hb_eq l, fderiv_invMetricBilin_basis hσ hpos i j l,
    fderiv_invMetricBilin_basis hσ hpos j i l,
    fderiv_invMetricBilin_basis hσ hpos l i j]

/-- Torsion-freeness (lower-index symmetry) of `christoffelSecondKind (invMetricBilin σ)`. -/
theorem christoffelSecondKind_invMetricBilin_comm {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x u v : Fin d → ℝ) :
    christoffelSecondKind (invMetricBilin σ) x u v =
      christoffelSecondKind (invMetricBilin σ) x v u :=
  christoffelSecondKind_comm (Filter.Eventually.of_forall (isSymm_toBilinForm_invMetricBilin σ)) u v

/-- Connection between Mathlib's `CovariantDerivative.leviCivitaConnection` on
`TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)` and
`TauCeti.Manifold.leviCivitaConnection_model_space_eq_fderiv_add_christoffelSecondKind`:
$\nabla_u V = D V(u) + \Gamma(u, V)$ in global Euclidean coordinates. -/
theorem leviCivitaConnection_withMetric_eq_fderiv_add_christoffelSecondKind {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ σ x i j))
    (hell : IsUniformlyElliptic σ)
    {V : Π x : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell),
      TangentSpace 𝓘(ℝ, Fin d → ℝ) x}
    {x : TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)}
    (hV : DifferentiableAt ℝ
      (fun y : Fin d → ℝ ↦
        V (TauCeti.WithMetric.toWithMetric (diffusionRiemannianMetric hσ hell) y))
      x.ofWithMetric)
    (u : Fin d → ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ)
          (TauCeti.WithMetric (diffusionRiemannianMetric hσ hell)) V x
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm u)) =
      fderiv ℝ
          (fun y : Fin d → ℝ ↦
            V (TauCeti.WithMetric.toWithMetric (diffusionRiemannianMetric hσ hell) y))
          x.ofWithMetric u +
        christoffelSecondKind (invMetricBilin σ) x.ofWithMetric u
          (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x (V x)) := by
  let g := diffusionRiemannianMetric hσ hell
  let _ : RiemannianBundle (fun y : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun y : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) 1 (Fin d → ℝ)
      (fun y : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) 1 (Fin d → ℝ)
      (fun y : TauCeti.WithMetric g ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :=
    IsContMDiffRiemannianBundle.of_le (WithTop.coe_le_coe.mpr le_top)
  let W : Π y : Fin d → ℝ, TangentSpace 𝓘(ℝ, Fin d → ℝ) y :=
    fun y ↦ V (TauCeti.WithMetric.toWithMetric g y)
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → Fin d → ℝ) := by
    refine ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, fun y ↦ ?_, fun y a b ↦ ?_⟩
    · rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · exact (TauCeti.WithMetric.inner_def y a b).symm
  have hW_diff := (mdifferentiableAt_vectorSpace_iff_differentiableAt
    (E := Fin d → ℝ) (V := W)).2 hV
  have hmp : VectorField.mpullback 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      TauCeti.WithMetric.ofWithMetric W = V := by
    funext y
    change (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      TauCeti.WithMetric.ofWithMetric y).inverse (W y.ofWithMetric) = V y
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
    change (ContinuousLinearMap.id ℝ (Fin d → ℝ)).inverse (W y.ofWithMetric) = V y
    rw [ContinuousLinearMap.inverse_id]
    rfl
  have hpull := hiso.mfderiv_leviCivitaConnection_mpullback hW_diff
    ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm u)
  rw [hmp] at hpull
  have hid1 : ∀ v, mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → Fin d → ℝ) x v = v :=
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply x
  have hmodel := leviCivitaConnection_model_space_eq_fderiv_add_christoffelSecondKind
    (F := Fin d → ℝ) (g := invMetricBilin σ)
    (fun y v w ↦ by
      rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle, diffusionRiemannianMetric_inner]
      rfl)
    hV u
  change tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ) (TauCeti.WithMetric g) V x
        ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm u)) = _
  calc
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ) (TauCeti.WithMetric g) V x
          ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm u))
      = tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x.ofWithMetric
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
            (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → Fin d → ℝ) x
            (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ) (TauCeti.WithMetric g) V x
              ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm u))) := by
        rw [hid1]; rfl
    _ = tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x.ofWithMetric
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) W x.ofWithMetric
            (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
              (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → Fin d → ℝ) x
              ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x).symm u))) :=
        congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x.ofWithMetric) hpull
    _ = tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x.ofWithMetric
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) W x.ofWithMetric
            ((tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) x.ofWithMetric).symm u)) := by
        rw [hid1]; rfl
    _ = _ := hmodel

/-- Metric compatibility (`metcompact`) in Euclidean coordinates:
$\partial_\ell g_{ij} - \Gamma^k_{\ell i} g_{kj} - \Gamma^k_{\ell j} g_{ik} = 0$. -/
theorem coordPartial_invMetricMatrix_sub_christoffel {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (l i j : Fin d) :
    coordPartial l (fun y ↦ invMetricMatrix σ y i j) x -
        ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
            (Pi.single l 1) (Pi.single i 1) k * invMetricMatrix σ x k j -
        ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
            (Pi.single l 1) (Pi.single j 1) k * invMetricMatrix σ x i k = 0 := by
  have hcomp := fderiv_apply_eq_christoffelSecondKind_add
    (Filter.Eventually.of_forall (isSymm_toBilinForm_invMetricBilin σ))
    (nondegenerate_toBilinForm_invMetricBilin hpos)
    (Pi.single l (1 : ℝ)) (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  rw [fderiv_invMetricBilin_basis hσ hpos l i j] at hcomp
  have hexpand : ∀ (u v : Fin d → ℝ),
      invMetricBilin σ x u v = ∑ k : Fin d, u k * invMetricBilin σ x (Pi.single k 1) v := by
    intro u v
    conv_lhs => rw [← (Pi.basisFun ℝ (Fin d)).sum_repr u]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, Pi.basisFun_repr,
      Pi.basisFun_apply, map_smul, smul_apply, smul_eq_mul]
  have hexpand_r : ∀ (u v : Fin d → ℝ),
      invMetricBilin σ x u v = ∑ k : Fin d, v k * invMetricBilin σ x u (Pi.single k 1) := by
    intro u v
    conv_lhs => rw [← (Pi.basisFun ℝ (Fin d)).sum_repr v]
    simp only [map_sum, Pi.basisFun_repr, Pi.basisFun_apply, map_smul, smul_eq_mul]
  rw [hexpand _ (Pi.single j 1), hexpand_r (Pi.single i 1) _] at hcomp
  simp only [invMetricBilin_basis] at hcomp
  rw [hcomp]
  ring

private lemma coordPartial_finset_sum_rm {d : ℕ} {ι : Type*} (s : Finset ι) (l : Fin d)
    {F : ι → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    coordPartial l (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, coordPartial l (F k) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [coordPartial_const]
  | @insert a s ha ih =>
    have ha_diff : LineDifferentiableAt ℝ (F a) x (Pi.single l (1 : ℝ)) :=
      (hF a (Finset.mem_insert_self a s)).lineDifferentiableAt
    have hs_diff : LineDifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, F k y) x (Pi.single l (1 : ℝ)) :=
      (DifferentiableAt.fun_sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)).lineDifferentiableAt
    simp only [Finset.sum_insert ha]
    have hadd := vecFieldAct_add_of_lineDifferentiableAt
      (fun _ : Fin d → ℝ ↦ Pi.single l (1 : ℝ)) ha_diff hs_diff
    simp only [vecFieldAct_apply, ← coordPartial_apply] at hadd
    rw [hadd, ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

private lemma coordPartial_mul_at_rm {d : ℕ} (l : Fin d) {F G : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial l (fun y ↦ F y * G y) x =
      coordPartial l F x * G x + F x * coordPartial l G x := by
  simpa [coordPartial_apply, vecFieldAct_apply] using
    vecFieldAct_mul (fun _ ↦ Pi.single l (1 : ℝ)) hF hG

/-- Inverse metric compatibility (`eq: inv metric comp`) in Euclidean coordinates:
$\partial_\ell M^{ij} + \Gamma^i_{\ell k} M^{kj} + \Gamma^j_{\ell k} M^{ik} = 0$. -/
theorem coordPartial_diffusionMatrix_add_christoffel {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (l i j : Fin d) :
    coordPartial l (fun y ↦ diffusionMatrix σ y i j) x +
        ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
            (Pi.single l 1) (Pi.single k 1) i * diffusionMatrix σ x k j +
        ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
            (Pi.single l 1) (Pi.single k 1) j * diffusionMatrix σ x i k = 0 := by
  have hM_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ diffusionMatrix σ y a b) x := fun a b ↦ by
    simp_rw [diffusionMatrix_entry]
    exact DifferentiableAt.fun_sum fun ℓ _ ↦ (hσ a ℓ).mul (hσ b ℓ)
  have hg_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ invMetricMatrix σ y a b) x := fun a b ↦
    (matrixEntryCLM a b).differentiableAt.comp x (differentiableAt_invMetricMatrix hσ hpos)
  have hdet_pos : ∀ᶠ y in 𝓝 x, 0 < (diffusionMatrix σ y).det :=
    (Matrix.differentiable_det.continuous.continuousAt.comp
      (differentiableAt_diffusionMatrix hσ).continuousAt).eventually (Ioi_mem_nhds hpos.det_pos)
  have hprod_deriv : ∀ r : Fin d,
      ∑ c : Fin d,
        (coordPartial l (fun y ↦ diffusionMatrix σ y i c) x * invMetricMatrix σ x c r +
          diffusionMatrix σ x i c * coordPartial l (fun y ↦ invMetricMatrix σ y c r) x) = 0 := by
    intro r
    have hev : (fun y ↦ ∑ c : Fin d, diffusionMatrix σ y i c * invMetricMatrix σ y c r) =ᶠ[𝓝 x]
        fun _ ↦ if i = r then (1 : ℝ) else 0 := by
      refine hdet_pos.mono fun y hy ↦ ?_
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv _ hy.ne'.isUnit) i) r
      simpa [Matrix.mul_apply, Matrix.one_apply, invMetricMatrix_apply] using hmul
    have h0 : coordPartial l
        (fun y ↦ ∑ c : Fin d, diffusionMatrix σ y i c * invMetricMatrix σ y c r) x = 0 := by
      rw [coordPartial_apply, hev.lineDeriv_eq, ← coordPartial_apply, coordPartial_const]
    rw [coordPartial_finset_sum_rm Finset.univ l
      (F := fun c y ↦ diffusionMatrix σ y i c * invMetricMatrix σ y c r)
      fun c _ ↦ (hM_diff i c).fun_mul (hg_diff c r)] at h0
    simpa only [coordPartial_mul_at_rm l (hM_diff i _) (hg_diff _ r)] using h0
  have hsum_r :
      ∑ r : Fin d, (∑ c : Fin d,
        (coordPartial l (fun y ↦ diffusionMatrix σ y i c) x * invMetricMatrix σ x c r +
          diffusionMatrix σ x i c * coordPartial l (fun y ↦ invMetricMatrix σ y c r) x)) *
        diffusionMatrix σ x r j = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hprod_deriv r, zero_mul]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib] at hsum_r
  have hpart1 :
      (∑ r : Fin d, ∑ c : Fin d,
        coordPartial l (fun y ↦ diffusionMatrix σ y i c) x * invMetricMatrix σ x c r *
          diffusionMatrix σ x r j) =
      coordPartial l (fun y ↦ diffusionMatrix σ y i j) x := by
    rw [Finset.sum_comm]
    have hinv : ∀ c : Fin d,
        ∑ r : Fin d, invMetricMatrix σ x c r * diffusionMatrix σ x r j =
          if c = j then 1 else 0 := fun c ↦ by
      have hmul := congrFun (congrFun (invMetricMatrix_mul_diffusionMatrix hpos) c) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    calc
      ∑ c : Fin d, ∑ r : Fin d,
          coordPartial l (fun y ↦ diffusionMatrix σ y i c) x * invMetricMatrix σ x c r *
            diffusionMatrix σ x r j
        = ∑ c : Fin d, coordPartial l (fun y ↦ diffusionMatrix σ y i c) x *
            ∑ r : Fin d, invMetricMatrix σ x c r * diffusionMatrix σ x r j := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ c : Fin d, coordPartial l (fun y ↦ diffusionMatrix σ y i c) x *
            (if c = j then 1 else 0) := by
          exact Finset.sum_congr rfl fun c _ ↦ by rw [hinv c]
      _ = coordPartial l (fun y ↦ diffusionMatrix σ y i j) x := by simp
  have hg_compat : ∀ c r : Fin d,
      coordPartial l (fun y ↦ invMetricMatrix σ y c r) x =
        ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
            (Pi.single l 1) (Pi.single c 1) k * invMetricMatrix σ x k r +
          ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
            (Pi.single l 1) (Pi.single r 1) k * invMetricMatrix σ x c k := fun c r ↦ by
    linarith [coordPartial_invMetricMatrix_sub_christoffel hσ hpos l c r]
  have hinv_left : ∀ k : Fin d,
      ∑ r : Fin d, invMetricMatrix σ x k r * diffusionMatrix σ x r j =
        if k = j then 1 else 0 := fun k ↦ by
    have hmul := congrFun (congrFun (invMetricMatrix_mul_diffusionMatrix hpos) k) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hinv_right : ∀ k : Fin d,
      ∑ c : Fin d, diffusionMatrix σ x i c * invMetricMatrix σ x c k =
        if i = k then 1 else 0 := fun k ↦ by
    have hmul := congrFun (congrFun (diffusionMatrix_mul_invMetricMatrix hpos) i) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hpart2 :
      (∑ r : Fin d, ∑ c : Fin d,
        diffusionMatrix σ x i c * coordPartial l (fun y ↦ invMetricMatrix σ y c r) x *
          diffusionMatrix σ x r j) =
      ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
          (Pi.single l 1) (Pi.single k 1) j * diffusionMatrix σ x i k +
        ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
          (Pi.single l 1) (Pi.single k 1) i * diffusionMatrix σ x k j := by
    simp_rw [hg_compat, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ c : Fin d,
          (∑ r : Fin d, ∑ k : Fin d, diffusionMatrix σ x i c *
            (christoffelSecondKind (invMetricBilin σ) x (Pi.single l 1) (Pi.single c 1) k *
              invMetricMatrix σ x k r) * diffusionMatrix σ x r j) =
          ∑ k : Fin d, diffusionMatrix σ x i c *
            christoffelSecondKind (invMetricBilin σ) x (Pi.single l 1) (Pi.single c 1) k *
            (if k = j then 1 else 0) := fun c ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc
          ∑ r : Fin d, diffusionMatrix σ x i c *
              (christoffelSecondKind (invMetricBilin σ) x (Pi.single l 1) (Pi.single c 1) k *
                invMetricMatrix σ x k r) * diffusionMatrix σ x r j
            = diffusionMatrix σ x i c *
                christoffelSecondKind (invMetricBilin σ) x (Pi.single l 1) (Pi.single c 1) k *
                ∑ r : Fin d, invMetricMatrix σ x k r * diffusionMatrix σ x r j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = _ := by rw [hinv_left k]
      simp_rw [h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_comm]
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      have h2 : ∀ r : Fin d,
          (∑ c : Fin d, ∑ k : Fin d, diffusionMatrix σ x i c *
            (christoffelSecondKind (invMetricBilin σ) x (Pi.single l 1) (Pi.single r 1) k *
              invMetricMatrix σ x c k) * diffusionMatrix σ x r j) =
          ∑ k : Fin d,
            christoffelSecondKind (invMetricBilin σ) x (Pi.single l 1) (Pi.single r 1) k *
              diffusionMatrix σ x r j * (if i = k then 1 else 0) := fun r ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc
          ∑ c : Fin d, diffusionMatrix σ x i c *
              (christoffelSecondKind (invMetricBilin σ) x (Pi.single l 1) (Pi.single r 1) k *
                invMetricMatrix σ x c k) * diffusionMatrix σ x r j
            = christoffelSecondKind (invMetricBilin σ) x (Pi.single l 1) (Pi.single r 1) k *
                diffusionMatrix σ x r j *
                ∑ c : Fin d, diffusionMatrix σ x i c * invMetricMatrix σ x c k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ ↦ by ring
          _ = _ := by rw [hinv_right k]
      simp_rw [h2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
  rw [hpart1, hpart2] at hsum_r
  linarith

/-- Contracted Christoffel trace identity (first form):
$\sum_k \Gamma^k_{kj}(x) = \frac{1}{2} \sum_{k,\ell} M^{k\ell}(x)\,\partial_j g_{k\ell}(x)$. -/
theorem christoffelSecondKind_invMetricBilin_trace_eq_half_trace_mul {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (j : Fin d) :
    ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
        (Pi.single k 1) (Pi.single j 1) k =
      (1 / 2 : ℝ) * ∑ k : Fin d, ∑ l : Fin d,
        diffusionMatrix σ x k l * coordPartial j (fun y ↦ invMetricMatrix σ y k l) x := by
  have hcoord : ∀ k : Fin d,
      christoffelSecondKind (invMetricBilin σ) x (Pi.single k 1) (Pi.single j 1) k =
        (1 / 2 : ℝ) * ∑ l : Fin d, diffusionMatrix σ x k l *
          (coordPartial k (fun y ↦ invMetricMatrix σ y j l) x +
            coordPartial j (fun y ↦ invMetricMatrix σ y k l) x -
            coordPartial l (fun y ↦ invMetricMatrix σ y k j) x) :=
    fun k ↦ christoffelSecondKind_invMetricBilin_coord hσ hpos k j k
  simp_rw [hcoord, ← Finset.mul_sum]
  congr 1
  have hcancel :
      (∑ k : Fin d, ∑ l : Fin d,
        diffusionMatrix σ x k l * coordPartial k (fun y ↦ invMetricMatrix σ y j l) x) =
      ∑ k : Fin d, ∑ l : Fin d,
        diffusionMatrix σ x k l * coordPartial l (fun y ↦ invMetricMatrix σ y k j) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hMsym : diffusionMatrix σ x l k = diffusionMatrix σ x k l := by
      have h := congrFun (congrFun (diffusionMatrix_isSymm σ x).eq k) l
      simpa using h
    have hgsym : (fun y ↦ invMetricMatrix σ y j k) = fun y ↦ invMetricMatrix σ y k j :=
      funext fun y ↦ by
        have h := congrFun (congrFun (invMetricMatrix_isSymm σ y).eq k) j
        simpa using h
    rw [hMsym, hgsym]
  have hsplit :
      (∑ k : Fin d, ∑ l : Fin d, diffusionMatrix σ x k l *
        (coordPartial k (fun y ↦ invMetricMatrix σ y j l) x +
          coordPartial j (fun y ↦ invMetricMatrix σ y k l) x -
          coordPartial l (fun y ↦ invMetricMatrix σ y k j) x)) =
      (∑ k : Fin d, ∑ l : Fin d,
        diffusionMatrix σ x k l * coordPartial k (fun y ↦ invMetricMatrix σ y j l) x) +
      (∑ k : Fin d, ∑ l : Fin d,
        diffusionMatrix σ x k l * coordPartial j (fun y ↦ invMetricMatrix σ y k l) x) -
      (∑ k : Fin d, ∑ l : Fin d,
        diffusionMatrix σ x k l * coordPartial l (fun y ↦ invMetricMatrix σ y k j) x) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit, hcancel, add_sub_cancel_left]

private lemma coordPartial_omegaM_eq_mul_trace {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (j : Fin d) :
    coordPartial j (omegaM σ) x =
      omegaM σ x * ∑ k : Fin d, ∑ l : Fin d,
        diffusionMatrix σ x k l * coordPartial j (fun y ↦ invMetricMatrix σ y k l) x := by
  have hg_diff := differentiableAt_invMetricMatrix hσ hpos
  have hdet_u : IsUnit (invMetricMatrix σ x).det := (omegaM_pos hpos).ne'.isUnit
  have hcomp := (Matrix.hasFDerivAt_det hdet_u).comp x hg_diff.hasFDerivAt
  have hfd : coordPartial j (omegaM σ) x =
      (invMetricMatrix σ x).det *
        Matrix.trace
          ((invMetricMatrix σ x)⁻¹ * fderiv ℝ (invMetricMatrix σ) x (Pi.single j 1)) := by
    rw [coordPartial_apply, (differentiableAt_omegaM hσ hpos).lineDeriv_eq_fderiv,
      omegaM_def]
    change (fderiv ℝ (Matrix.det ∘ invMetricMatrix σ) x) (Pi.single j 1) = _
    rw [hcomp.fderiv]
    rfl
  have hinv : (invMetricMatrix σ x)⁻¹ = diffusionMatrix σ x := by
    rw [invMetricMatrix_apply, Matrix.nonsing_inv_nonsing_inv _ hpos.det_pos.ne'.isUnit]
  have hentry : ∀ l k : Fin d,
      (fderiv ℝ (invMetricMatrix σ) x (Pi.single j 1)) l k =
        coordPartial j (fun y ↦ invMetricMatrix σ y k l) x := fun l k ↦ by
    have h1 := ((matrixEntryCLM l k).hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
    have heq :
        (fun y ↦ invMetricMatrix σ y l k) = fun y ↦ invMetricMatrix σ y k l :=
      funext fun y ↦ by
        have h := congrFun (congrFun (invMetricMatrix_isSymm σ y).eq k) l
        simpa using h
    have hdiff_lk : DifferentiableAt ℝ (fun y ↦ invMetricMatrix σ y l k) x :=
      (matrixEntryCLM l k).differentiableAt.comp x hg_diff
    rw [coordPartial_apply, ← heq, hdiff_lk.lineDeriv_eq_fderiv]
    change (fderiv ℝ (invMetricMatrix σ) x) (Pi.single j 1) l k =
      (fderiv ℝ (matrixEntryCLM l k ∘ invMetricMatrix σ) x) (Pi.single j 1)
    rw [h1]
    rfl
  rw [hfd, ← omegaM_apply, hinv]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hentry]

/-- Proposition `prop:gamma-trace` (log-determinant form):
$\sum_k \Gamma^k_{kj}(x) = \frac{1}{2} \partial_j \log \omega_M(x)$. -/
theorem christoffelSecondKind_invMetricBilin_trace_eq_half_coordPartial_log_omegaM {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (j : Fin d) :
    ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
        (Pi.single k 1) (Pi.single j 1) k =
      (1 / 2 : ℝ) * coordPartial j (fun y ↦ Real.log (omegaM σ y)) x := by
  have hω_pos : 0 < omegaM σ x := omegaM_pos hpos
  have hω_diff : DifferentiableAt ℝ (omegaM σ) x := differentiableAt_omegaM hσ hpos
  have hlog : coordPartial j (fun y ↦ Real.log (omegaM σ y)) x =
      (omegaM σ x)⁻¹ * coordPartial j (omegaM σ) x := by
    have hcomp := ((Real.hasDerivAt_log hω_pos.ne').hasFDerivAt).comp x hω_diff.hasFDerivAt
    have hdiff_log : DifferentiableAt ℝ (fun y ↦ Real.log (omegaM σ y)) x :=
      hcomp.differentiableAt
    rw [coordPartial_apply, hdiff_log.lineDeriv_eq_fderiv]
    change (fderiv ℝ (Real.log ∘ omegaM σ) x) (Pi.single j 1) = _
    rw [hcomp.fderiv]
    simp [coordPartial_apply, hω_diff.lineDeriv_eq_fderiv, mul_comm]
  rw [christoffelSecondKind_invMetricBilin_trace_eq_half_trace_mul hσ hpos j,
    hlog, coordPartial_omegaM_eq_mul_trace hσ hpos j,
    ← mul_assoc (omegaM σ x)⁻¹, inv_mul_cancel₀ hω_pos.ne', one_mul]

/-- Proposition `prop:gamma-trace` (volume-density form):
$\sum_k \Gamma^k_{kj}(x) = \frac{1}{\sqrt{\omega_M(x)}} \partial_j(\sqrt{\omega_M(x)})$. -/
theorem christoffelSecondKind_invMetricBilin_trace_eq_inv_sqrt_mul_coordPartial {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i j) x)
    (hpos : (diffusionMatrix σ x).PosDef) (j : Fin d) :
    ∑ k : Fin d, christoffelSecondKind (invMetricBilin σ) x
        (Pi.single k 1) (Pi.single j 1) k =
      (riemannianVolDensity σ x)⁻¹ * coordPartial j (riemannianVolDensity σ) x := by
  have hω_pos : 0 < omegaM σ x := omegaM_pos hpos
  have hω_diff : DifferentiableAt ℝ (omegaM σ) x := differentiableAt_omegaM hσ hpos
  have hsqrt : coordPartial j (riemannianVolDensity σ) x =
      (2 * riemannianVolDensity σ x)⁻¹ * coordPartial j (omegaM σ) x := by
    have hcomp := ((Real.hasDerivAt_sqrt hω_pos.ne').hasFDerivAt).comp x hω_diff.hasFDerivAt
    have hdiff_sq : DifferentiableAt ℝ (riemannianVolDensity σ) x :=
      hcomp.differentiableAt
    rw [coordPartial_apply, hdiff_sq.lineDeriv_eq_fderiv]
    change (fderiv ℝ ((fun y ↦ √y) ∘ omegaM σ) x) (Pi.single j 1) = _
    rw [hcomp.fderiv]
    simp [coordPartial_apply, hω_diff.lineDeriv_eq_fderiv, riemannianVolDensity_apply, mul_comm]
  rw [christoffelSecondKind_invMetricBilin_trace_eq_half_trace_mul hσ hpos j,
    hsqrt, coordPartial_omegaM_eq_mul_trace hσ hpos j]
  have hr_ne : riemannianVolDensity σ x ≠ 0 := (riemannianVolDensity_pos hpos).ne'
  field_simp [hr_ne]
  rw [riemannianVolDensity_sq]

end Papers.arxiv_2511_03347
end
