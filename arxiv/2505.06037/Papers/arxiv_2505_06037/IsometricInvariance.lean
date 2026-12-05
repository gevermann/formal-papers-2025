module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Pedrini, Epifanio G. Virga, "Surface
   Nematic Uniformity", arXiv:2505.06037 (v1), https://arxiv.org/abs/2505.06037v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06037.SurfaceUniformity
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# `SO(3)` Frame Rotations and Isometric Invariance of Surface Uniformity

This module formalizes Section 3.2 (`\label{sec:uniform}`, lines 446–515) of Pedrini and Virga,
*Surface Nematic Uniformity* (`arXiv:2505.06037v1`):

1. **`SO(3)` frame rotations**: `frameRotation` (`R = f₁ ⊗ e₁ + f₂ ⊗ e₂ + μ ⊗ ν`), membership in
   `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, preservation of inner and cross products
   (`crossProduct_mulVec_of_mem_specialOrthogonalGroup`), and tangential projector intertwining
   `P(μ) R = R P(ν)`.
2. **Surface chain rule and integrability reduction**: `∇_s (u* ∘ y) = (∇_s* u*) R P(ν)`,
   expansion of `∇_s H` for `H = ∇_s y = R P(ν)`, and equivalence of `VecIntegrabilityCond` with
   `n × P(ν)(c - Rᵀ c*) = 0`, `n_perp × P(ν)(c - Rᵀ c*) = 0`, and `n_perp · Rᵀ d₁* = n · Rᵀ d₂*`.
3. **Isometric invariance of surface uniformity**: `c* = R *ᵥ c` and preservation of
   `IsUniformNematicFieldWith` and `IsUniformNematicField` with identical `(b_perp, S)`.

## Main declarations

* `Papers.arxiv_2505_06037.frameRotation`,
  `Papers.arxiv_2505_06037.crossProduct_mulVec_of_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2505_06037.frameRotation_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2505_06037.frameRotation_eq_of_mem_specialOrthogonalGroup`.
* `Papers.arxiv_2505_06037.dirVecSurfaceGrad_comp_isometry`,
  `Papers.arxiv_2505_06037.dirTensorSurfaceGrad_isometry`,
  `Papers.arxiv_2505_06037.vecIntegrabilityCond_isometry_iff`,
  `Papers.arxiv_2505_06037.vecIntegrabilityCond_isometry_iff_of_symm`.
* `Papers.arxiv_2505_06037.c_ast_eq_frameRotation_mulVec_c`,
  `Papers.arxiv_2505_06037.isUniformNematicFieldWith_of_isometry`,
  `Papers.arxiv_2505_06037.isUniformNematicField_of_isometry`,
  `Papers.arxiv_2505_06037.isUniformNematicFieldWith_of_contDiff_isometry`,
  `Papers.arxiv_2505_06037.isUniformNematicField_of_contDiff_isometry`.

## Source correspondence

* `Surface_uniformity.tex` `\label{sec:uniform}` (lines 446–515):
  - `\label{eq:isometry_gradient}`, `\label{eq:R_representation}`: `frameRotation`,
    `frameRotation_mem_specialOrthogonalGroup`,
    `frameRotation_eq_of_mem_specialOrthogonalGroup`, `frameRotation_mul_tangentProj`.
  - `\label{eq:H_definition}`,
    `\label{eq:H_integrability_right}`: `dirVecSurfaceGrad_comp_isometry`,
    `dirTensorSurfaceGrad_isometry`, `matTriadRight_isometry_weingarten`.
  - `\label{eq:integrability_condition_reduced}`,
    `\label{eq:c_ast=R_c}`: `vecIntegrabilityCond_isometry_iff`,
    `vecIntegrabilityCond_isometry_iff_of_symm`,
    `c_sub_transpose_mulVec_c_ast_eq_smul_normal`, `c_ast_eq_frameRotation_mulVec_c`,
    `isUniformNematicFieldWith_of_isometry`, `isUniformNematicField_of_isometry`,
    `isUniformNematicFieldWith_of_contDiff_isometry`,
    `isUniformNematicField_of_contDiff_isometry`.

## Formalization notes

None in Section 3.2.
-/

public section

open Matrix TangentialCalculus
open scoped Matrix Topology

noncomputable section

namespace Papers.arxiv_2505_06037

/-! ### Private algebraic, skew-tensor, and differentiability helpers -/

section Helpers

private lemma vecMulVec_mul_right (a b : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.vecMulVec a b * M = Matrix.vecMulVec a (Mᵀ *ᵥ b) := by
  rw [Matrix.vecMulVec_mul, ← mulVec_transpose]

private lemma axialVec_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec (A - B) = axialVec A - axialVec B := by
  ext i; fin_cases i <;> simp [axialVec_def] <;> ring

private lemma skew_eq_zero_iff_axialVec_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    A = 0 ↔ axialVec A = 0 := by
  have hskw : skw2 A = A := by
    ext i j
    have hij : A j i = -A i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
    simp only [skw2_apply, hij]; ring
  rw [← skw2_eq_zero_iff_axialVec_eq_zero A, hskw]

private def skwDyad (a b : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec a b - Matrix.vecMulVec b a

@[simp] private lemma skwDyad_apply (a b : Fin 3 → ℝ) (i j : Fin 3) :
    skwDyad a b i j = a i * b j - b i * a j := rfl

private lemma skwDyad_self (a : Fin 3 → ℝ) : skwDyad a a = 0 := sub_self _
private lemma skwDyad_swap (a b : Fin 3 → ℝ) : skwDyad b a = -skwDyad a b := by
  ext i j; simp [skwDyad_apply]
private lemma transpose_skwDyad (a b : Fin 3 → ℝ) : (skwDyad a b)ᵀ = -skwDyad a b := by
  ext i j; simp [skwDyad_apply]; ring
private lemma skwDyad_smul (r : ℝ) (a b : Fin 3 → ℝ) : skwDyad a (r • b) = r • skwDyad a b := by
  ext i j; simp [skwDyad_apply]; ring
private lemma skwDyad_add (a b₁ b₂ : Fin 3 → ℝ) :
    skwDyad a (b₁ + b₂) = skwDyad a b₁ + skwDyad a b₂ := by
  ext i j; simp [skwDyad_apply]; ring

private lemma axialVec_skwDyad (a b : Fin 3 → ℝ) :
    axialVec (skwDyad a b) = (2 : ℝ) • crossProduct b a := by
  rw [skwDyad, axialVec_sub, axialVec_vecMulVec, axialVec_vecMulVec, ← cross_anticomm b a,
    sub_neg_eq_add, ← two_smul ℝ]

private lemma skwDyad_eq_zero_iff (a b : Fin 3 → ℝ) :
    skwDyad a b = 0 ↔ crossProduct a b = 0 := by
  rw [skew_eq_zero_iff_axialVec_eq_zero (transpose_skwDyad a b), axialVec_skwDyad,
    smul_eq_zero, or_iff_right two_ne_zero, ← cross_anticomm a b, neg_eq_zero]

private lemma two_mul_skw3_eq_iff (T₁ T₂ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    skw3 T₁ = skw3 T₂ ↔ ∀ i j k : Fin 3, 2 * skw3 T₁ i j k = 2 * skw3 T₂ i j k :=
  ⟨fun h i j k ↦ by rw [h], fun h ↦ by ext i j k; linarith [h i j k]⟩

private lemma frame_tensor_eq_zero_iff {f₁ f₂ f₃ : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame f₁ f₂ f₃) (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ i j k : Fin 3, f₁ i * A j k + f₂ i * B j k + f₃ i * C j k = 0) ↔
      A = 0 ∧ B = 0 ∧ C = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩ i j k; simp⟩
  have extract (u : Fin 3 → ℝ) (c₁ c₂ c₃ : ℝ)
      (h1 : dotProduct u f₁ = c₁) (h2 : dotProduct u f₂ = c₂) (h3 : dotProduct u f₃ = c₃) :
      ∀ j k : Fin 3, c₁ * A j k + c₂ * B j k + c₃ * C j k = 0 := fun j k ↦ by
    have hs := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦
      show u i * (f₁ i * A j k + f₂ i * B j k + f₃ i * C j k) = 0 by rw [h i j k, mul_zero]
    simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul] at hs
    change dotProduct u f₁ * A j k + dotProduct u f₂ * B j k + dotProduct u f₃ * C j k = 0 at hs
    rwa [h1, h2, h3] at hs
  refine ⟨Matrix.ext fun j k ↦ ?_, Matrix.ext fun j k ↦ ?_, Matrix.ext fun j k ↦ ?_⟩
  · simpa using extract f₁ 1 0 0 hf.unit_e₁.dotProduct_self hf.orth_e₁_e₂
      (by rw [dotProduct_comm]; exact hf.orth_ν_e₁) j k
  · simpa using extract f₂ 0 1 0 hf.orth_e₂_e₁ hf.unit_e₂.dotProduct_self
      (by rw [dotProduct_comm]; exact hf.orth_ν_e₂) j k
  · simpa using extract f₃ 0 0 1 hf.orth_ν_e₁ hf.orth_ν_e₂ hf.unit_ν.dotProduct_self j k

private lemma vecIntegrabilityCond_iff_of_frame_decomp
    {f₁ f₂ f₃ : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame f₁ f₂ f₃)
    {νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (A B C : Matrix (Fin 3) (Fin 3) ℝ)
    (hdiff : ∀ i j k : Fin 3,
      2 * skw3 (dirTensorSurfaceGrad (νField x) H x) i j k -
        2 * skw3 (matTriadRight (H x * weingartenMap νField x) (νField x)) i j k =
      f₁ i * A j k + f₂ i * B j k + f₃ i * C j k) :
    VecIntegrabilityCond νField H x ↔ A = 0 ∧ B = 0 ∧ C = 0 := by
  rw [vecIntegrabilityCond_def, two_mul_skw3_eq_iff]
  have hsub : (∀ i j k : Fin 3,
      2 * skw3 (dirTensorSurfaceGrad (νField x) H x) i j k =
        2 * skw3 (matTriadRight (H x * weingartenMap νField x) (νField x)) i j k) ↔
      ∀ i j k : Fin 3, f₁ i * A j k + f₂ i * B j k + f₃ i * C j k = 0 :=
    forall₃_congr fun i j k ↦ by rw [← sub_eq_zero, hdiff i j k]
  rw [hsub, frame_tensor_eq_zero_iff hf A B C]

private lemma dirVecSurfaceGrad_eq_of_eventuallyEq {n : Fin 3 → ℝ}
    {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (h : u =ᶠ[𝓝 x] v) :
    dirVecSurfaceGrad n u x = dirVecSurfaceGrad n v x := by
  rw [dirVecSurfaceGrad_def, dirVecSurfaceGrad_def]; congr 1; ext i j
  rw [ambientJacobian_apply, ambientJacobian_apply]
  have hfi : (fun z ↦ u z i) =ᶠ[𝓝 x] (fun z ↦ v z i) := h.mono fun z hz ↦ congrFun hz i
  exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hfi.fderiv_eq

private lemma dirTensorSurfaceGrad_eq_of_eventuallyEq {n : Fin 3 → ℝ}
    {H₁ H₂ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ} (h : H₁ =ᶠ[𝓝 x] H₂) :
    dirTensorSurfaceGrad n H₁ x = dirTensorSurfaceGrad n H₂ x := by
  ext i j k; simp only [dirTensorSurfaceGrad_apply]
  have hMi : (fun z ↦ H₁ z i) =ᶠ[𝓝 x] (fun z ↦ H₂ z i) := h.mono fun z hz ↦ congrFun hz i
  exact congrFun (congrFun (dirVecSurfaceGrad_eq_of_eventuallyEq hMi) j) k

private lemma differentiableAt_row_vecMulVec {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ Matrix.vecMulVec (u y) (v y) i) x :=
  DifferentiableAt.smul (differentiableAt_pi.mp hu i) hv

private lemma dirTensorSurfaceGrad_add_of_rows {n : Fin 3 → ℝ}
    {A B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hA : ∀ i, DifferentiableAt ℝ (fun y ↦ A y i) x)
    (hB : ∀ i, DifferentiableAt ℝ (fun y ↦ B y i) x) :
    dirTensorSurfaceGrad n (fun y ↦ A y + B y) x =
      fun i j k ↦ dirTensorSurfaceGrad n A x i j k + dirTensorSurfaceGrad n B x i j k := by
  ext i j k; simp only [dirTensorSurfaceGrad_apply]
  exact congrFun (congrFun (dirVecSurfaceGrad_add n (hA i) (hB i)) j) k

private lemma dirTensorSurfaceGrad_vecMulVec_apply {n : Fin 3 → ℝ}
    {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i j k : Fin 3) :
    dirTensorSurfaceGrad n (fun y ↦ Matrix.vecMulVec (u y) (v y)) x i j k =
      u x i * dirVecSurfaceGrad n v x j k + dirVecSurfaceGrad n u x i k * v x j := by
  simp only [dirTensorSurfaceGrad_apply]
  change dirVecSurfaceGrad n (fun y ↦ u y i • v y) x j k = _
  rw [dirVecSurfaceGrad_scalar_mul n (differentiableAt_pi.mp hu i) hv, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ← dirVecSurfaceGrad_apply]
  ring

end Helpers

/-! ### 2. `SO(3)` frame rotations and isometric invariance of surface uniformity -/

section IsometricInvariance

/-- `Rᵀ` lies in `SO(3)` whenever `R` lies in `SO(3)`. -/
theorem transpose_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hR ⊢
  exact ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hR.1, by rw [Matrix.det_transpose, hR.2]⟩

/-- Any `R ∈ SO(3)` preserves the Euclidean inner product (`dotProduct`). -/
theorem dotProduct_mulVec_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    dotProduct (R *ᵥ u) (R *ᵥ v) = dotProduct u v := by
  have horth : Rᵀ * R = 1 := hR.1.1
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, horth, one_mulVec]

/-- The transpose of `R ∈ SO(3)` preserves the Euclidean inner product (`dotProduct`). -/
theorem dotProduct_transpose_mulVec_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    dotProduct (Rᵀ *ᵥ u) (Rᵀ *ᵥ v) = dotProduct u v :=
  dotProduct_mulVec_of_mem_specialOrthogonalGroup (transpose_mem_specialOrthogonalGroup hR) u v

/-- Any `R ∈ SO(3)` preserves the cross product: `(R *ᵥ u) × (R *ᵥ v) = R *ᵥ (u × v)`. -/
theorem crossProduct_mulVec_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    crossProduct (R *ᵥ u) (R *ᵥ v) = R *ᵥ crossProduct u v :=
  Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR u v

/-- The rotation tensor mapping an oriented frame `(e₁, e₂, ν)` to `(f₁, f₂, μ)` (Eq. 32):
`R = f₁ ⊗ e₁ + f₂ ⊗ e₂ + μ ⊗ ν`. -/
@[expose] def frameRotation (e₁ e₂ ν f₁ f₂ μ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec f₁ e₁ + Matrix.vecMulVec f₂ e₂ + Matrix.vecMulVec μ ν

theorem frameRotation_mulVec_e₁ {e₁ e₂ ν f₁ f₂ μ : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame e₁ e₂ ν) : frameRotation e₁ e₂ ν f₁ f₂ μ *ᵥ e₁ = f₁ := by
  dsimp only [frameRotation]
  rw [add_mulVec, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, hf.unit_e₁.dotProduct_self, hf.orth_e₂_e₁, hf.orth_ν_e₁,
    one_smul, zero_smul, zero_smul, add_zero, add_zero]

theorem frameRotation_mulVec_e₂ {e₁ e₂ ν f₁ f₂ μ : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame e₁ e₂ ν) : frameRotation e₁ e₂ ν f₁ f₂ μ *ᵥ e₂ = f₂ := by
  dsimp only [frameRotation]
  rw [add_mulVec, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, hf.orth_e₁_e₂, hf.unit_e₂.dotProduct_self, hf.orth_ν_e₂,
    zero_smul, one_smul, zero_smul, zero_add, add_zero]

theorem frameRotation_mulVec_ν {e₁ e₂ ν f₁ f₂ μ : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame e₁ e₂ ν) : frameRotation e₁ e₂ ν f₁ f₂ μ *ᵥ ν = μ := by
  dsimp only [frameRotation]
  rw [add_mulVec, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, dotProduct_comm e₁ ν, hf.orth_ν_e₁, dotProduct_comm e₂ ν, hf.orth_ν_e₂,
    hf.unit_ν.dotProduct_self, zero_smul, zero_smul, one_smul, zero_add, zero_add]

theorem transpose_frameRotation_mulVec_f₁ {e₁ e₂ ν f₁ f₂ μ : Fin 3 → ℝ}
    (hf' : IsOrientedSurfaceFrame f₁ f₂ μ) : (frameRotation e₁ e₂ ν f₁ f₂ μ)ᵀ *ᵥ f₁ = e₁ := by
  dsimp only [frameRotation]
  rw [transpose_add, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
    transpose_vecMulVec, add_mulVec, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, hf'.unit_e₁.dotProduct_self, hf'.orth_e₂_e₁, hf'.orth_ν_e₁,
    one_smul, zero_smul, zero_smul, add_zero, add_zero]

theorem transpose_frameRotation_mulVec_f₂ {e₁ e₂ ν f₁ f₂ μ : Fin 3 → ℝ}
    (hf' : IsOrientedSurfaceFrame f₁ f₂ μ) : (frameRotation e₁ e₂ ν f₁ f₂ μ)ᵀ *ᵥ f₂ = e₂ := by
  dsimp only [frameRotation]
  rw [transpose_add, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
    transpose_vecMulVec, add_mulVec, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, hf'.orth_e₁_e₂, hf'.unit_e₂.dotProduct_self, hf'.orth_ν_e₂,
    zero_smul, one_smul, zero_smul, zero_add, add_zero]

theorem transpose_frameRotation_mulVec_μ {e₁ e₂ ν f₁ f₂ μ : Fin 3 → ℝ}
    (hf' : IsOrientedSurfaceFrame f₁ f₂ μ) : (frameRotation e₁ e₂ ν f₁ f₂ μ)ᵀ *ᵥ μ = ν := by
  dsimp only [frameRotation]
  rw [transpose_add, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
    transpose_vecMulVec, add_mulVec, add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    vecMulVec_mulVec_real, dotProduct_comm f₁ μ, hf'.orth_ν_e₁, dotProduct_comm f₂ μ,
    hf'.orth_ν_e₂, hf'.unit_ν.dotProduct_self, zero_smul, zero_smul, one_smul, zero_add,
    zero_add]

/-- The frame rotation `frameRotation e₁ e₂ ν f₁ f₂ μ` between two oriented surface frames belongs
to `SO(3)` (Eq. 32). -/
theorem frameRotation_mem_specialOrthogonalGroup {e₁ e₂ ν f₁ f₂ μ : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame e₁ e₂ ν) (hf' : IsOrientedSurfaceFrame f₁ f₂ μ) :
    frameRotation e₁ e₂ ν f₁ f₂ μ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let R := frameRotation e₁ e₂ ν f₁ f₂ μ
  have horth : R * Rᵀ = 1 := by
    dsimp only [R, frameRotation]
    rw [transpose_add, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_vecMulVec]
    simp only [Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec_real,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.unit_ν.dotProduct_self,
      hf.orth_e₁_e₂, hf.orth_e₂_e₁,
      show dotProduct e₁ ν = 0 by rw [dotProduct_comm]; exact hf.orth_ν_e₁,
      show dotProduct e₂ ν = 0 by rw [dotProduct_comm]; exact hf.orth_ν_e₂,
      hf.orth_ν_e₁, hf.orth_ν_e₂, one_smul, zero_smul, add_zero, zero_add]
    exact orthonormal_triad_sum_vecMulVec hf'.unit_ν hf'.unit_e₁ hf'.unit_e₂ hf'.orth_e₁_e₂
      hf'.tang_e₁ hf'.tang_e₂
  have hdet : R.det = 1 := by
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e₁, e₂, ν]
    let B' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![f₁, f₂, μ]
    have hBR : B * Rᵀ = B' := by
      ext i j
      have hrow (v : Fin 3 → ℝ) : ∑ k, v k * R j k = (R *ᵥ v) j := by
        simp only [mulVec, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      fin_cases i
      · simpa [B, B', Matrix.mul_apply, hrow e₁] using
          congrFun (frameRotation_mulVec_e₁ (f₁ := f₁) (f₂ := f₂) (μ := μ) hf) j
      · simpa [B, B', Matrix.mul_apply, hrow e₂] using
          congrFun (frameRotation_mulVec_e₂ (f₁ := f₁) (f₂ := f₂) (μ := μ) hf) j
      · simpa [B, B', Matrix.mul_apply, hrow ν] using
          congrFun (frameRotation_mulVec_ν (f₁ := f₁) (f₂ := f₂) (μ := μ) hf) j
    have frame_det {a b c : Fin 3 → ℝ} (h : IsOrientedSurfaceFrame a b c) :
        Matrix.det (Matrix.of ![a, b, c]) = 1 := by
      change Matrix.det ![a, b, c] = 1
      rw [← triple_product_eq_det a b c, dotProduct_comm, ← h.cross_e₁_e₂,
        cross_cross_eq_smul_sub_smul', h.orth_e₁_e₂, h.unit_e₂.dotProduct_self]
      simp [h.unit_e₁.dotProduct_self]
    have hdet' := congrArg Matrix.det hBR
    rw [Matrix.det_mul, Matrix.det_transpose, frame_det hf, frame_det hf', one_mul] at hdet'
    exact hdet'
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨Matrix.mem_unitaryGroup_iff.mpr horth, hdet⟩

/-- Any `R ∈ SO(3)` mapping `(e₁, ν)` to `(f₁, μ)` maps `e₂` to `f₂ = μ × f₁` and equals
`frameRotation e₁ e₂ ν f₁ f₂ μ` (Eq. 32). -/
theorem frameRotation_eq_of_mem_specialOrthogonalGroup {e₁ e₂ ν f₁ μ : Fin 3 → ℝ}
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hf : IsOrientedSurfaceFrame e₁ e₂ ν)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hf₁ : R *ᵥ e₁ = f₁) (hμ : R *ᵥ ν = μ) :
    let f₂ := crossProduct μ f₁
    R *ᵥ e₂ = f₂ ∧ IsOrientedSurfaceFrame f₁ f₂ μ ∧ R = frameRotation e₁ e₂ ν f₁ f₂ μ := by
  intro f₂
  have hf₂_eq : R *ᵥ e₂ = f₂ := by
    rw [← hf.cross_ν_e₁, ← crossProduct_mulVec_of_mem_specialOrthogonalGroup hR, hμ, hf₁]
  have hf' : IsOrientedSurfaceFrame f₁ f₂ μ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hf₁, isUnitNormal_def, dotProduct_mulVec_of_mem_specialOrthogonalGroup hR]
      exact hf.unit_e₁
    · rw [← hf₂_eq, isUnitNormal_def, dotProduct_mulVec_of_mem_specialOrthogonalGroup hR]
      exact hf.unit_e₂
    · rw [← hμ, isUnitNormal_def, dotProduct_mulVec_of_mem_specialOrthogonalGroup hR]
      exact hf.unit_ν
    · rw [dotProduct_comm, ← hf₂_eq, ← hf₁, dotProduct_mulVec_of_mem_specialOrthogonalGroup hR]
      exact hf.orth_e₂_e₁
    · dsimp only [f₂]
      rw [cross_cross_eq_smul_sub_smul',
        show dotProduct μ f₁ = 0 by
          rw [← hμ, ← hf₁, dotProduct_mulVec_of_mem_specialOrthogonalGroup hR]; exact hf.orth_ν_e₁,
        show dotProduct f₁ f₁ = 1 by
          rw [← hf₁, dotProduct_mulVec_of_mem_specialOrthogonalGroup hR]
          exact hf.unit_e₁.dotProduct_self,
        zero_smul, one_smul, sub_zero]
  have hR_eq : R = frameRotation e₁ e₂ ν f₁ f₂ μ := by
    calc R = R * (Matrix.vecMulVec e₁ e₁ + Matrix.vecMulVec e₂ e₂ + Matrix.vecMulVec ν ν) := by
          rw [orthonormal_triad_sum_vecMulVec hf.unit_ν hf.unit_e₁ hf.unit_e₂ hf.orth_e₁_e₂
            hf.tang_e₁ hf.tang_e₂, Matrix.mul_one]
      _ = Matrix.vecMulVec (R *ᵥ e₁) e₁ + Matrix.vecMulVec (R *ᵥ e₂) e₂ +
            Matrix.vecMulVec (R *ᵥ ν) ν := by
          simp only [Matrix.mul_add, Matrix.mul_vecMulVec]
      _ = frameRotation e₁ e₂ ν f₁ f₂ μ := by
          rw [hf₁, hf₂_eq, hμ]; rfl
  exact ⟨hf₂_eq, hf', hR_eq⟩

/-- Projection identity for the isometry gradient `H := R P(ν) = f₁ ⊗ e₁ + f₂ ⊗ e₂` (Eq. 36). -/
theorem frameRotation_mul_tangentProj {e₁ e₂ ν f₁ f₂ μ : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame e₁ e₂ ν) :
    frameRotation e₁ e₂ ν f₁ f₂ μ * tangentProj ν =
      Matrix.vecMulVec f₁ e₁ + Matrix.vecMulVec f₂ e₂ := by
  rw [tangentProj_eq_vecMulVec_add_vecMulVec hf.unit_ν hf.unit_e₁ hf.unit_e₂ hf.orth_e₁_e₂
    hf.tang_e₁ hf.tang_e₂, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec,
    frameRotation_mulVec_e₁ hf, frameRotation_mulVec_e₂ hf]

/-- Orthogonal intertwining of tangential projectors: `P(μ) * R = R * P(ν)` when `R *ᵥ ν = μ`. -/
theorem tangentProj_mul_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    {ν μ : Fin 3 → ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hν : R *ᵥ ν = μ) :
    tangentProj μ * R = R * tangentProj ν := by
  have horth : Rᵀ * R = 1 := hR.1.1
  have hRTν : Rᵀ *ᵥ μ = ν := by rw [← hν, mulVec_mulVec, horth, one_mulVec]
  rw [tangentProj_def, tangentProj_def, sub_mul, mul_sub, one_mul, mul_one,
    vecMulVec_mul_right, hRTν, Matrix.mul_vecMulVec, hν]

/-- Chain rule for surface gradients under a surface isometry (Eq. 38):
`∇_s (u* ∘ y)(x) = (∇_s* u*)(y x) R P(ν(x))`. -/
theorem dirVecSurfaceGrad_comp_isometry
    {ν ν_ast : Fin 3 → ℝ} {y u_ast : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hν : IsUnitNormal ν) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRν : R *ᵥ ν = ν_ast) (hy : DifferentiableAt ℝ y x) (hu : DifferentiableAt ℝ u_ast (y x))
    (hgrad_y : dirVecSurfaceGrad ν y x = R * tangentProj ν) :
    dirVecSurfaceGrad ν (u_ast ∘ y) x =
      dirVecSurfaceGrad ν_ast u_ast (y x) * R * tangentProj ν := by
  have hjac :
      ambientJacobian (u_ast ∘ y) x = ambientJacobian u_ast (y x) * ambientJacobian y x := by
    ext i j
    have hui : DifferentiableAt ℝ (fun w ↦ u_ast w i) (y x) := differentiableAt_pi.mp hu i
    have hcomp : HasFDerivAt (fun z ↦ u_ast (y z) i)
        ((fderiv ℝ (fun w ↦ u_ast w i) (y x)).comp (fderiv ℝ y x)) x :=
      hui.hasFDerivAt.comp x hy.hasFDerivAt
    change fderiv ℝ (fun z ↦ u_ast (y z) i) x (Pi.single j 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_apply_eq_ambientJacobian_mulVec hy, fderiv_apply_eq_dotProduct_ambientGrad]
    simp only [Matrix.mul_apply, ambientJacobian_apply, ambientGrad_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Pi.single_apply, eq_comm]
  calc dirVecSurfaceGrad ν (u_ast ∘ y) x
      = ambientJacobian u_ast (y x) * (ambientJacobian y x * tangentProj ν) := by
          rw [dirVecSurfaceGrad_def, hjac, Matrix.mul_assoc]
    _ = ambientJacobian u_ast (y x) * (R * tangentProj ν) := by
          rw [← dirVecSurfaceGrad_def, hgrad_y]
    _ = ambientJacobian u_ast (y x) * (R * (tangentProj ν * tangentProj ν)) := by
          rw [tangentProj_mul_tangentProj hν]
    _ = ambientJacobian u_ast (y x) * ((tangentProj ν_ast * R) * tangentProj ν) := by
          rw [← Matrix.mul_assoc R, tangentProj_mul_of_mem_specialOrthogonalGroup hR hRν]
    _ = (ambientJacobian u_ast (y x) * tangentProj ν_ast) * R * tangentProj ν := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = dirVecSurfaceGrad ν_ast u_ast (y x) * R * tangentProj ν := by rw [← dirVecSurfaceGrad_def]

/-- Surface gradient `∇_s H` of the isometry tensor `H = n* ⊗ n + n_perp* ⊗ n_perp` (Eq. 37). -/
theorem dirTensorSurfaceGrad_isometry
    {n n_perp νField n_ast n_perp_ast νField_ast y : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {c d₁ d₂ c_ast d₁_ast d₂_ast x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hf_ast : IsOrientedSurfaceFrame (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x)
    (hg_ast : HasGlidingLaws n_ast n_perp_ast νField_ast c_ast d₁_ast d₂_ast (y x))
    (hy : DifferentiableAt ℝ y x) (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hna : DifferentiableAt ℝ n_ast (y x)) (hnpa : DifferentiableAt ℝ n_perp_ast (y x))
    (hgrad_y : dirVecSurfaceGrad (νField x) y x =
      frameRotation (n x) (n_perp x) (νField x)
        (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)) * tangentProj (νField x))
    (hH_ev : H =ᶠ[𝓝 x] fun z ↦
      Matrix.vecMulVec (n_ast (y z)) (n z) + Matrix.vecMulVec (n_perp_ast (y z)) (n_perp z)) :
    let R := frameRotation (n x) (n_perp x) (νField x)
      (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x))
    let w := tangentProj (νField x) *ᵥ (c - Rᵀ *ᵥ c_ast)
    let u₁ := tangentProj (νField x) *ᵥ (Rᵀ *ᵥ d₁_ast)
    let u₂ := tangentProj (νField x) *ᵥ (Rᵀ *ᵥ d₂_ast)
    ∀ i j k : Fin 3,
      dirTensorSurfaceGrad (νField x) H x i j k =
        (triad (n_ast (y x)) (n_perp x) w i j k + triad (n_ast (y x)) (νField x) d₁ i j k) +
        (triad (n_perp_ast (y x)) (n x) (-w) i j k +
          triad (n_perp_ast (y x)) (νField x) d₂ i j k) +
        (triad (νField_ast (y x)) (n x) u₁ i j k +
          triad (νField_ast (y x)) (n_perp x) u₂ i j k) := by
  intro R w u₁ u₂ i j k
  have hR := frameRotation_mem_specialOrthogonalGroup hf hf_ast
  have hRν : R *ᵥ νField x = νField_ast (y x) := frameRotation_mulVec_ν hf
  have hRP_T : (R * tangentProj (νField x))ᵀ = tangentProj (νField x) * Rᵀ := by
    rw [transpose_mul, transpose_tangentProj]
  have hgrad_na : dirVecSurfaceGrad (νField x) (n_ast ∘ y) x =
      Matrix.vecMulVec (n_perp_ast (y x)) (tangentProj (νField x) *ᵥ (Rᵀ *ᵥ c_ast)) +
        Matrix.vecMulVec (νField_ast (y x)) u₁ := by
    rw [dirVecSurfaceGrad_comp_isometry hf.unit_ν hR hRν hy hna hgrad_y, hg_ast.grad_e₁,
      Matrix.mul_assoc, Matrix.add_mul, vecMulVec_mul_right, vecMulVec_mul_right, hRP_T,
      ← mulVec_mulVec, ← mulVec_mulVec]
  have hgrad_npa : dirVecSurfaceGrad (νField x) (n_perp_ast ∘ y) x =
      -Matrix.vecMulVec (n_ast (y x)) (tangentProj (νField x) *ᵥ (Rᵀ *ᵥ c_ast)) +
        Matrix.vecMulVec (νField_ast (y x)) u₂ := by
    rw [dirVecSurfaceGrad_comp_isometry hf.unit_ν hR hRν hy hnpa hgrad_y, hg_ast.grad_e₂,
      Matrix.mul_assoc, Matrix.add_mul, Matrix.neg_mul, vecMulVec_mul_right,
      vecMulVec_mul_right, hRP_T, ← mulVec_mulVec, ← mulVec_mulVec]
  have hw_eq : w = c - tangentProj (νField x) *ᵥ (Rᵀ *ᵥ c_ast) := by
    rw [show w = tangentProj (νField x) *ᵥ (c - Rᵀ *ᵥ c_ast) from rfl, mulVec_sub,
      tangentProj_mulVec_eq_self hg.tang_c]
  rw [dirTensorSurfaceGrad_eq_of_eventuallyEq hH_ev]
  change dirTensorSurfaceGrad (νField x) (fun z ↦
    Matrix.vecMulVec ((n_ast ∘ y) z) (n z) + Matrix.vecMulVec ((n_perp_ast ∘ y) z) (n_perp z))
    x i j k = _
  rw [dirTensorSurfaceGrad_add_of_rows (differentiableAt_row_vecMulVec (hna.comp x hy) hn)
      (differentiableAt_row_vecMulVec (hnpa.comp x hy) hnp)]
  dsimp only
  rw [dirTensorSurfaceGrad_vecMulVec_apply (hna.comp x hy) hn i j k,
    dirTensorSurfaceGrad_vecMulVec_apply (hnpa.comp x hy) hnp i j k,
    hg.grad_e₁, hg.grad_e₂, hgrad_na, hgrad_npa, hw_eq]
  simp only [Function.comp_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
    triad_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- Contraction term `H (∇_s ν) ⊗ ν` in the vector integrability condition for `H = ∇_s y`
(Eq. 39). -/
theorem matTriadRight_isometry_weingarten
    {n n_perp νField n_ast n_perp_ast y : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {c d₁ d₂ x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x)
    (hHx : H x = Matrix.vecMulVec (n_ast (y x)) (n x) +
      Matrix.vecMulVec (n_perp_ast (y x)) (n_perp x)) :
    ∀ i j k : Fin 3,
      matTriadRight (H x * weingartenMap νField x) (νField x) i j k =
        -(triad (n_ast (y x)) d₁ (νField x) i j k) -
          triad (n_perp_ast (y x)) d₂ (νField x) i j k := by
  intro i j k
  have hHW : H x * weingartenMap νField x =
      -Matrix.vecMulVec (n_ast (y x)) d₁ - Matrix.vecMulVec (n_perp_ast (y x)) d₂ := by
    rw [hHx, hg.grad_ν]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_neg, vecMulVec_mul_vecMulVec_real,
      hf.unit_e₁.dotProduct_self, hf.unit_e₂.dotProduct_self, hf.orth_e₁_e₂, hf.orth_e₂_e₁,
      one_smul, zero_smul]
    abel
  simp only [matTriadRight_apply, hHW, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.vecMulVec_apply, triad_apply]
  ring

/-- Reduction of the vector integrability condition for `H = ∇_s y` to Eqs. (40)–(42). -/
theorem vecIntegrabilityCond_isometry_iff
    {n n_perp νField n_ast n_perp_ast νField_ast y : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {c d₁ d₂ c_ast d₁_ast d₂_ast x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hf_ast : IsOrientedSurfaceFrame (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x)
    (hg_ast : HasGlidingLaws n_ast n_perp_ast νField_ast c_ast d₁_ast d₂_ast (y x))
    (hy : DifferentiableAt ℝ y x) (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hna : DifferentiableAt ℝ n_ast (y x)) (hnpa : DifferentiableAt ℝ n_perp_ast (y x))
    (hgrad_y : dirVecSurfaceGrad (νField x) y x =
      frameRotation (n x) (n_perp x) (νField x)
        (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)) * tangentProj (νField x))
    (hH_ev : H =ᶠ[𝓝 x] fun z ↦
      Matrix.vecMulVec (n_ast (y z)) (n z) + Matrix.vecMulVec (n_perp_ast (y z)) (n_perp z)) :
    let R := frameRotation (n x) (n_perp x) (νField x)
      (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x))
    VecIntegrabilityCond νField H x ↔
      crossProduct (n x) (tangentProj (νField x) *ᵥ (c - Rᵀ *ᵥ c_ast)) = 0 ∧
        crossProduct (n_perp x) (tangentProj (νField x) *ᵥ (c - Rᵀ *ᵥ c_ast)) = 0 ∧
        dotProduct (n_perp x) (Rᵀ *ᵥ d₁_ast) = dotProduct (n x) (Rᵀ *ᵥ d₂_ast) := by
  intro R
  set w := tangentProj (νField x) *ᵥ (c - Rᵀ *ᵥ c_ast)
  set u₁ := tangentProj (νField x) *ᵥ (Rᵀ *ᵥ d₁_ast)
  set u₂ := tangentProj (νField x) *ᵥ (Rᵀ *ᵥ d₂_ast)
  have hLHS := dirTensorSurfaceGrad_isometry hf hf_ast hg hg_ast hy hn hnp hna hnpa hgrad_y hH_ev
  have hRHS := matTriadRight_isometry_weingarten (y := y) hf hg hH_ev.self_of_nhds
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ := skwDyad (n x) u₁ + skwDyad (n_perp x) u₂
  have hM₃_eq : M₃ = (dotProduct (n_perp x) (Rᵀ *ᵥ d₁_ast) -
      dotProduct (n x) (Rᵀ *ᵥ d₂_ast)) • skwDyad (n x) (n_perp x) := by
    have hd1 : dotProduct u₁ (n_perp x) = dotProduct (n_perp x) (Rᵀ *ᵥ d₁_ast) := by
      rw [dotProduct_comm, show u₁ = tangentProj (νField x) *ᵥ (Rᵀ *ᵥ d₁_ast) from rfl,
        dotProduct_tangentProj_mulVec, tangentProj_mulVec_eq_self hf.tang_e₂]
    have hd2 : dotProduct u₂ (n x) = dotProduct (n x) (Rᵀ *ᵥ d₂_ast) := by
      rw [dotProduct_comm, show u₂ = tangentProj (νField x) *ᵥ (Rᵀ *ᵥ d₂_ast) from rfl,
        dotProduct_tangentProj_mulVec, tangentProj_mulVec_eq_self hf.tang_e₁]
    have hu1_exp : u₁ = dotProduct u₁ (n x) • n x + dotProduct u₁ (n_perp x) • n_perp x :=
      hf.tangential_expansion (isTangentialVec_tangentProj_mulVec hf.unit_ν (Rᵀ *ᵥ d₁_ast))
    have hu2_exp : u₂ = dotProduct u₂ (n x) • n x + dotProduct u₂ (n_perp x) • n_perp x :=
      hf.tangential_expansion (isTangentialVec_tangentProj_mulVec hf.unit_ν (Rᵀ *ᵥ d₂_ast))
    calc M₃ = skwDyad (n x) (dotProduct u₁ (n x) • n x + dotProduct u₁ (n_perp x) • n_perp x) +
          skwDyad (n_perp x) (dotProduct u₂ (n x) • n x + dotProduct u₂ (n_perp x) • n_perp x) := by
          dsimp only [M₃]; rw [← hu1_exp, ← hu2_exp]
      _ = (dotProduct (n_perp x) (Rᵀ *ᵥ d₁_ast) - dotProduct (n x) (Rᵀ *ᵥ d₂_ast)) •
            skwDyad (n x) (n_perp x) := by
          rw [skwDyad_add, skwDyad_smul, skwDyad_smul, skwDyad_self, smul_zero, zero_add,
            skwDyad_add, skwDyad_smul, skwDyad_smul, skwDyad_self, smul_zero, add_zero,
            skwDyad_swap (n_perp x) (n x), hd1, hd2]
          module
  have hM₃_zero : M₃ = 0 ↔ dotProduct (n_perp x) (Rᵀ *ᵥ d₁_ast) = dotProduct (n x) (Rᵀ *ᵥ d₂_ast) :=
    by
    rw [hM₃_eq, smul_eq_zero, sub_eq_zero]
    exact or_iff_left fun h0 ↦ hf.unit_ν.ne_zero <| by
      simpa [hf.cross_e₁_e₂] using (skwDyad_eq_zero_iff (n x) (n_perp x)).mp h0
  rw [vecIntegrabilityCond_iff_of_frame_decomp hf_ast (skwDyad (n_perp x) w) (skwDyad w (n x)) M₃
      fun i j k ↦ by
        simp only [skw3_apply, hLHS i j k, hLHS i k j, hRHS i j k, hRHS i k j, triad_apply,
          skwDyad_apply, M₃, Matrix.add_apply, Pi.neg_apply]; ring,
    skwDyad_eq_zero_iff, skwDyad_eq_zero_iff, hM₃_zero, ← cross_anticomm (n x) w, neg_eq_zero]
  exact ⟨fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩

/-- When `∇_s* ν*` is symmetric on `S*`, Eq. (42) holds automatically (`d₁* · n_perp* = d₂* · n*`),
so `VecIntegrabilityCond νField H x` reduces to Eqs. (40)–(41). -/
theorem vecIntegrabilityCond_isometry_iff_of_symm
    {n n_perp νField n_ast n_perp_ast νField_ast y : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {c d₁ d₂ c_ast d₁_ast d₂_ast x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hf_ast : IsOrientedSurfaceFrame (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)))
    (hg : HasGlidingLaws n n_perp νField c d₁ d₂ x)
    (hg_ast : HasGlidingLaws n_ast n_perp_ast νField_ast c_ast d₁_ast d₂_ast (y x))
    (hsymm_ast : (weingartenMap νField_ast (y x))ᵀ = weingartenMap νField_ast (y x))
    (hy : DifferentiableAt ℝ y x) (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hna : DifferentiableAt ℝ n_ast (y x)) (hnpa : DifferentiableAt ℝ n_perp_ast (y x))
    (hgrad_y : dirVecSurfaceGrad (νField x) y x =
      frameRotation (n x) (n_perp x) (νField x)
        (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)) * tangentProj (νField x))
    (hH_ev : H =ᶠ[𝓝 x] fun z ↦
      Matrix.vecMulVec (n_ast (y z)) (n z) + Matrix.vecMulVec (n_perp_ast (y z)) (n_perp z)) :
    let R := frameRotation (n x) (n_perp x) (νField x)
      (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x))
    VecIntegrabilityCond νField H x ↔
      crossProduct (n x) (tangentProj (νField x) *ᵥ (c - Rᵀ *ᵥ c_ast)) = 0 ∧
        crossProduct (n_perp x) (tangentProj (νField x) *ᵥ (c - Rᵀ *ᵥ c_ast)) = 0 := by
  intro R
  have hR := frameRotation_mem_specialOrthogonalGroup hf hf_ast
  have horth : R * Rᵀ = 1 := hR.1.2
  have h42 : dotProduct (n_perp x) (Rᵀ *ᵥ d₁_ast) = dotProduct (n x) (Rᵀ *ᵥ d₂_ast) := by
    calc dotProduct (n_perp x) (Rᵀ *ᵥ d₁_ast)
        = dotProduct (R *ᵥ n_perp x) (R *ᵥ (Rᵀ *ᵥ d₁_ast)) :=
            (dotProduct_mulVec_of_mem_specialOrthogonalGroup hR _ _).symm
      _ = dotProduct (n_perp_ast (y x)) d₁_ast := by
            rw [frameRotation_mulVec_e₂ hf, mulVec_mulVec, horth, one_mulVec]
      _ = dotProduct d₂_ast (n_ast (y x)) := by
            rw [dotProduct_comm]; exact hg_ast.connector_symmetry hf_ast hsymm_ast
      _ = dotProduct (R *ᵥ n x) (R *ᵥ (Rᵀ *ᵥ d₂_ast)) := by
            rw [frameRotation_mulVec_e₁ hf, mulVec_mulVec, horth, one_mulVec, dotProduct_comm]
      _ = dotProduct (n x) (Rᵀ *ᵥ d₂_ast) :=
            dotProduct_mulVec_of_mem_specialOrthogonalGroup hR _ _
  exact (vecIntegrabilityCond_isometry_iff hf hf_ast hg hg_ast hy hn hnp hna hnpa hgrad_y
    hH_ev).trans ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h42⟩⟩

/-- From `n × P(ν)(c - Rᵀ c*) = 0` and `n_perp × P(ν)(c - Rᵀ c*) = 0`, we deduce
`c - Rᵀ c* = λ ν` (Eq. 43). -/
theorem c_sub_transpose_mulVec_c_ast_eq_smul_normal
    {n n_perp ν : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} {c c_ast : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν)
    (hc_cross₁ : crossProduct n (tangentProj ν *ᵥ (c - Rᵀ *ᵥ c_ast)) = 0)
    (hc_cross₂ : crossProduct n_perp (tangentProj ν *ᵥ (c - Rᵀ *ᵥ c_ast)) = 0) :
    ∃ l : ℝ, c - Rᵀ *ᵥ c_ast = l • ν := by
  set w := tangentProj ν *ᵥ (c - Rᵀ *ᵥ c_ast)
  have hw_tang : IsTangentialVec ν w := isTangentialVec_tangentProj_mulVec hf.unit_ν _
  have hdot1 : dotProduct w n_perp = 0 := by
    have h0 := congrArg (dotProduct · ν) hc_cross₁
    rw [hf.tangential_expansion hw_tang, map_add, map_smul, map_smul, cross_self, smul_zero,
      zero_add, hf.cross_e₁_e₂, smul_dotProduct, smul_eq_mul, hf.unit_ν.dotProduct_self,
      zero_dotProduct, mul_one] at h0
    exact h0
  have hdot2 : dotProduct w n = 0 := by
    have h0 := congrArg (dotProduct · ν) hc_cross₂
    have hc21 : crossProduct n_perp n = -ν := by rw [← cross_anticomm n n_perp, hf.cross_e₁_e₂]
    rw [hf.tangential_expansion hw_tang, map_add, map_smul, map_smul, cross_self, smul_zero,
      add_zero, hc21, smul_neg, neg_dotProduct, smul_dotProduct, smul_eq_mul,
      hf.unit_ν.dotProduct_self, zero_dotProduct, mul_one, neg_eq_zero] at h0
    exact h0
  have hw_zero : w = 0 := by
    rw [hf.tangential_expansion hw_tang, hdot2, hdot1, zero_smul, zero_smul, add_zero]
  refine ⟨dotProduct ν (c - Rᵀ *ᵥ c_ast), ?_⟩
  have hsum := tangentProj_mulVec_add_normalProj_mulVec ν (c - Rᵀ *ᵥ c_ast)
  rw [show tangentProj ν *ᵥ (c - Rᵀ *ᵥ c_ast) = w from rfl, hw_zero, zero_add,
    normalProj_mulVec] at hsum
  exact hsum.symm

/-- Spin connector transformation law under a surface isometry (Eqs. 44–45): `c* = R *ᵥ c`. -/
theorem c_ast_eq_frameRotation_mulVec_c
    {n n_perp ν n_ast n_perp_ast ν_ast c c_ast : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν)
    (hf_ast : IsOrientedSurfaceFrame n_ast n_perp_ast ν_ast)
    (hc : IsTangentialVec ν c) (hc_ast : IsTangentialVec ν_ast c_ast)
    (hc_cross₁ : crossProduct n
      (tangentProj ν *ᵥ (c - (frameRotation n n_perp ν n_ast n_perp_ast ν_ast)ᵀ *ᵥ c_ast)) = 0)
    (hc_cross₂ : crossProduct n_perp
      (tangentProj ν *ᵥ (c - (frameRotation n n_perp ν n_ast n_perp_ast ν_ast)ᵀ *ᵥ c_ast)) = 0) :
    c_ast = frameRotation n n_perp ν n_ast n_perp_ast ν_ast *ᵥ c := by
  set R := frameRotation n n_perp ν n_ast n_perp_ast ν_ast
  have hR := frameRotation_mem_specialOrthogonalGroup hf hf_ast
  obtain ⟨l, hl⟩ := c_sub_transpose_mulVec_c_ast_eq_smul_normal hf hc_cross₁ hc_cross₂
  have hdot : dotProduct ν (c - Rᵀ *ᵥ c_ast) = l := by
    rw [hl, dotProduct_smul, smul_eq_mul, hf.unit_ν.dotProduct_self, mul_one]
  have hl0 : l = 0 := by
    have hRT_c_ast : dotProduct ν (Rᵀ *ᵥ c_ast) = 0 := by
      have hRν : R *ᵥ ν = ν_ast := frameRotation_mulVec_ν hf
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hRν]
      exact hc_ast
    rw [dotProduct_sub, hc, hRT_c_ast, sub_zero] at hdot
    exact hdot.symm
  rw [hl0, zero_smul, sub_eq_zero] at hl
  have horth2 : R * Rᵀ = 1 := hR.1.2
  calc c_ast = (R * Rᵀ) *ᵥ c_ast := by rw [horth2, one_mulVec]
    _ = R *ᵥ (Rᵀ *ᵥ c_ast) := by rw [← mulVec_mulVec]
    _ = R *ᵥ c := by rw [← hl]

/-- **Isometric invariance of surface uniformity (Section 3, Eqs. 31–46)**. -/
theorem isUniformNematicFieldWith_of_isometry
    {n n_perp νField n_ast n_perp_ast νField_ast y : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {U : Set (Fin 3 → ℝ)} {b_perp S : ℝ}
    (hunif : IsUniformNematicFieldWith n n_perp νField U b_perp S)
    (hy_diff : ∀ x ∈ U, DifferentiableAt ℝ y x)
    (hn_diff : ∀ x ∈ U, DifferentiableAt ℝ n x) (hnp_diff : ∀ x ∈ U, DifferentiableAt ℝ n_perp x)
    (hf_ast :
      ∀ x ∈ U, IsOrientedSurfaceFrame (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)))
    (hg_ast :
      ∀ x ∈ U, ∃ c' d₁' d₂', HasGlidingLaws n_ast n_perp_ast νField_ast c' d₁' d₂' (y x))
    (hna_diff : ∀ x ∈ U, DifferentiableAt ℝ n_ast (y x))
    (hnpa_diff : ∀ x ∈ U, DifferentiableAt ℝ n_perp_ast (y x))
    (hiso_ev : ∀ x ∈ U, ∀ᶠ z in 𝓝 x, dirVecSurfaceGrad (νField z) y z =
      frameRotation (n z) (n_perp z) (νField z)
        (n_ast (y z)) (n_perp_ast (y z)) (νField_ast (y z)) * tangentProj (νField z) ∧
      IsOrientedSurfaceFrame (n z) (n_perp z) (νField z))
    (hint : ∀ x ∈ U, VecIntegrabilityCond νField (fun z ↦ dirVecSurfaceGrad (νField z) y z) x) :
    IsUniformNematicFieldWith n_ast n_perp_ast νField_ast (y '' U) b_perp S := by
  rintro w ⟨x, hx, rfl⟩
  obtain ⟨hf, _, _, _, c, d₁, d₂, hg, hc⟩ := hunif x hx
  obtain ⟨c_ast, d₁_ast, d₂_ast, hg_ast_x⟩ := hg_ast x hx
  have hfast_x := hf_ast x hx
  have hH_ev : (fun z ↦ dirVecSurfaceGrad (νField z) y z) =ᶠ[𝓝 x] fun z ↦
      Matrix.vecMulVec (n_ast (y z)) (n z) + Matrix.vecMulVec (n_perp_ast (y z)) (n_perp z) :=
    (hiso_ev x hx).mono fun z ⟨hgrad, hfz⟩ ↦ by
      dsimp only; rw [hgrad, frameRotation_mul_tangentProj hfz]
  have hred := (vecIntegrabilityCond_isometry_iff hf hfast_x hg hg_ast_x (hy_diff x hx)
    (hn_diff x hx) (hnp_diff x hx) (hna_diff x hx) (hnpa_diff x hx)
    (hiso_ev x hx).self_of_nhds.1 hH_ev).mp (hint x hx)
  refine ⟨hfast_x, hna_diff x hx, hnpa_diff x hx, hg_ast_x.diff_ν,
    c_ast, d₁_ast, d₂_ast, hg_ast_x, ?_⟩
  rw [c_ast_eq_frameRotation_mulVec_c hf hfast_x hg.tang_c hg_ast_x.tang_c hred.1 hred.2.1, hc,
    mulVec_add, mulVec_smul, mulVec_smul, frameRotation_mulVec_e₁ hf, frameRotation_mulVec_e₂ hf]

/-- **Isometric invariance of `IsUniformNematicField` (Section 3, line 512)**. -/
theorem isUniformNematicField_of_isometry
    {n n_perp νField n_ast n_perp_ast νField_ast y : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {U : Set (Fin 3 → ℝ)} (hunif : IsUniformNematicField n n_perp νField U)
    (hy_diff : ∀ x ∈ U, DifferentiableAt ℝ y x)
    (hn_diff : ∀ x ∈ U, DifferentiableAt ℝ n x) (hnp_diff : ∀ x ∈ U, DifferentiableAt ℝ n_perp x)
    (hf_ast :
      ∀ x ∈ U, IsOrientedSurfaceFrame (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)))
    (hg_ast :
      ∀ x ∈ U, ∃ c' d₁' d₂', HasGlidingLaws n_ast n_perp_ast νField_ast c' d₁' d₂' (y x))
    (hna_diff : ∀ x ∈ U, DifferentiableAt ℝ n_ast (y x))
    (hnpa_diff : ∀ x ∈ U, DifferentiableAt ℝ n_perp_ast (y x))
    (hiso_ev : ∀ x ∈ U, ∀ᶠ z in 𝓝 x, dirVecSurfaceGrad (νField z) y z =
      frameRotation (n z) (n_perp z) (νField z)
        (n_ast (y z)) (n_perp_ast (y z)) (νField_ast (y z)) * tangentProj (νField z) ∧
      IsOrientedSurfaceFrame (n z) (n_perp z) (νField z))
    (hint : ∀ x ∈ U, VecIntegrabilityCond νField (fun z ↦ dirVecSurfaceGrad (νField z) y z) x) :
    IsUniformNematicField n_ast n_perp_ast νField_ast (y '' U) := by
  obtain ⟨b_perp, S, hbS⟩ := hunif
  exact ⟨b_perp, S, isUniformNematicFieldWith_of_isometry hbS hy_diff hn_diff hnp_diff hf_ast
    hg_ast hna_diff hnpa_diff hiso_ev hint⟩

/-- **Isometric invariance of `IsUniformNematicFieldWith` for `C²` isometries (Section 3,
Eqs. 31–46)**: when `y` is `C²` on `U`, `νField` is differentiable, and `weingartenMap νField` is
symmetric on `U`, `VecIntegrabilityCond` holds automatically via
`vecIntegrabilityCond_dirVecSurfaceGrad`. -/
theorem isUniformNematicFieldWith_of_contDiff_isometry
    {n n_perp νField n_ast n_perp_ast νField_ast y : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {U : Set (Fin 3 → ℝ)} {b_perp S : ℝ}
    (hunif : IsUniformNematicFieldWith n n_perp νField U b_perp S)
    (hy_cd : ∀ x ∈ U, ContDiffAt ℝ 2 y x)
    (hν_diff : ∀ x ∈ U, DifferentiableAt ℝ νField x)
    (hsymm : ∀ x ∈ U, (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hn_diff : ∀ x ∈ U, DifferentiableAt ℝ n x) (hnp_diff : ∀ x ∈ U, DifferentiableAt ℝ n_perp x)
    (hf_ast :
      ∀ x ∈ U, IsOrientedSurfaceFrame (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)))
    (hg_ast :
      ∀ x ∈ U, ∃ c' d₁' d₂', HasGlidingLaws n_ast n_perp_ast νField_ast c' d₁' d₂' (y x))
    (hna_diff : ∀ x ∈ U, DifferentiableAt ℝ n_ast (y x))
    (hnpa_diff : ∀ x ∈ U, DifferentiableAt ℝ n_perp_ast (y x))
    (hiso_ev : ∀ x ∈ U, ∀ᶠ z in 𝓝 x, dirVecSurfaceGrad (νField z) y z =
      frameRotation (n z) (n_perp z) (νField z)
        (n_ast (y z)) (n_perp_ast (y z)) (νField_ast (y z)) * tangentProj (νField z) ∧
      IsOrientedSurfaceFrame (n z) (n_perp z) (νField z)) :
    IsUniformNematicFieldWith n_ast n_perp_ast νField_ast (y '' U) b_perp S :=
  isUniformNematicFieldWith_of_isometry hunif
    (fun x hx ↦ (hy_cd x hx).differentiableAt (by norm_num)) hn_diff hnp_diff hf_ast hg_ast
    hna_diff hnpa_diff hiso_ev
    (fun x hx ↦ vecIntegrabilityCond_dirVecSurfaceGrad (hy_cd x hx) (hν_diff x hx)
      ((hiso_ev x hx).mono fun _ hz ↦ hz.2.unit_ν) (hsymm x hx))

/-- **Isometric invariance of `IsUniformNematicField` for `C²` isometries (Section 3,
line 512)**. -/
theorem isUniformNematicField_of_contDiff_isometry
    {n n_perp νField n_ast n_perp_ast νField_ast y : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {U : Set (Fin 3 → ℝ)} (hunif : IsUniformNematicField n n_perp νField U)
    (hy_cd : ∀ x ∈ U, ContDiffAt ℝ 2 y x)
    (hν_diff : ∀ x ∈ U, DifferentiableAt ℝ νField x)
    (hsymm : ∀ x ∈ U, (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hn_diff : ∀ x ∈ U, DifferentiableAt ℝ n x) (hnp_diff : ∀ x ∈ U, DifferentiableAt ℝ n_perp x)
    (hf_ast :
      ∀ x ∈ U, IsOrientedSurfaceFrame (n_ast (y x)) (n_perp_ast (y x)) (νField_ast (y x)))
    (hg_ast :
      ∀ x ∈ U, ∃ c' d₁' d₂', HasGlidingLaws n_ast n_perp_ast νField_ast c' d₁' d₂' (y x))
    (hna_diff : ∀ x ∈ U, DifferentiableAt ℝ n_ast (y x))
    (hnpa_diff : ∀ x ∈ U, DifferentiableAt ℝ n_perp_ast (y x))
    (hiso_ev : ∀ x ∈ U, ∀ᶠ z in 𝓝 x, dirVecSurfaceGrad (νField z) y z =
      frameRotation (n z) (n_perp z) (νField z)
        (n_ast (y z)) (n_perp_ast (y z)) (νField_ast (y z)) * tangentProj (νField z) ∧
      IsOrientedSurfaceFrame (n z) (n_perp z) (νField z)) :
    IsUniformNematicField n_ast n_perp_ast νField_ast (y '' U) := by
  obtain ⟨b_perp, S, hbS⟩ := hunif
  exact ⟨b_perp, S, isUniformNematicFieldWith_of_contDiff_isometry hbS hy_cd hν_diff hsymm
    hn_diff hnp_diff hf_ast hg_ast hna_diff hnpa_diff hiso_ev⟩

end IsometricInvariance

end Papers.arxiv_2505_06037
