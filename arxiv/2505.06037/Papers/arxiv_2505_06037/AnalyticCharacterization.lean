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
import Papers.arxiv_2505_06037.Pseudosphere
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Analytic Characterization of Surface Uniformity and Niv–Efrati Condition

This module formalizes Appendix A (`\label{sec:conditions}`, lines 880–937) of Pedrini and Virga,
*Surface Nematic Uniformity* (`arXiv:2505.06037v1`), deriving the first-order connector PDEs and
the Niv–Efrati constant negative Gaussian curvature condition from the vector integrability
condition `skw(∇_s H) = skw(H (∇_s ν) ⊗ ν)`:

1. **Rotated spin connector and second-order skew-symmetrizations**: `cPerp = ν × c`,
   `two_mul_skw3_dirTensorSurfaceGrad_grad_n`, and
   `two_mul_skw3_grad_n_mul_weingarten_triad`.
2. **Connector PDEs and Niv–Efrati necessary condition**: `vecIntegrabilityCond_grad_n_iff`
   (`\label{eq:pre_Gaussian}` and repaired `\label{eq:d_1_pde}`), `nivEfrati_gaussianCurvature_eq`
   (`b_perp^2 + S^2 = -K` and `K ≤ 0`),
   `vecIntegrabilityCond_weingartenMap_iff` (repaired `\label{eq:d_1_pde}` and
   `\label{eq:d_2_pde}`), and redundancy of `∇_s n_perp` integrability
   (`vecIntegrabilityCond_grad_n_perp_of_grad_n_and_weingarten`, line 928).
3. **Weingarten inversion and Appendix A counterexample**: repaired connector-to-director
   relations `(∇_s ν) n = -d₁` and `(∇_s ν) n_perp = -d₂` and
   `exists_uniformField_counterexample_appendixA`, which refutes the commuted PDE terms and
   unsigned Weingarten inversion on an explicit `K = -1`, `H ≠ 0` pseudosphere uniform field.

## Main declarations

* `Papers.arxiv_2505_06037.cPerp`,
  `Papers.arxiv_2505_06037.cPerp_eq_neg_splay_smul_sub_bendPerp_smul`.
* `Papers.arxiv_2505_06037.two_mul_skw3_dirTensorSurfaceGrad_grad_n`,
  `Papers.arxiv_2505_06037.two_mul_skw3_grad_n_mul_weingarten_triad`.
* `Papers.arxiv_2505_06037.vecIntegrabilityCond_grad_n_iff`,
  `Papers.arxiv_2505_06037.nivEfrati_gaussianCurvature_eq`,
  `Papers.arxiv_2505_06037.nivEfrati_gaussianCurvature_eq_of_contDiff`,
  `Papers.arxiv_2505_06037.vecIntegrabilityCond_weingartenMap_iff`,
  `Papers.arxiv_2505_06037.vecIntegrabilityCond_grad_n_perp_iff`,
  `Papers.arxiv_2505_06037.vecIntegrabilityCond_grad_n_perp_of_grad_n_and_weingarten`.
* `Papers.arxiv_2505_06037.HasGlidingLaws.weingartenMap_mulVec_e₁`,
  `Papers.arxiv_2505_06037.HasGlidingLaws.weingartenMap_mulVec_e₂`,
  `Papers.arxiv_2505_06037.HasGlidingLaws.weingartenMap_tangential_inj`,
  `Papers.arxiv_2505_06037.HasGlidingLaws.eq_e₁_iff_weingartenMap_mulVec_eq_neg_d₁`,
  `Papers.arxiv_2505_06037.HasGlidingLaws.eq_e₂_iff_weingartenMap_mulVec_eq_neg_d₂`,
  `Papers.arxiv_2505_06037.exists_uniformField_counterexample_appendixA`.

## Source correspondence

* `Surface_uniformity.tex` `\label{sec:conditions}` (lines 880–937):
  - `\label{eq:c_uniform}`: `HasGlidingLaws.c_eq_neg_bendPerp_smul_add_splay_smul`.
  - `\label{eq:integrability_a}`, `\label{eq:integrability_b}`:
    `two_mul_skw3_dirTensorSurfaceGrad_grad_n`, `two_mul_skw3_grad_n_mul_weingarten_triad`.
  - `\label{eq:pre_Gaussian}`,
    `\label{eq:d_2_pde}`: `cPerp`, `vecIntegrabilityCond_grad_n_iff`,
    `nivEfrati_gaussianCurvature_eq`, `nivEfrati_gaussianCurvature_eq_of_contDiff`,
    `vecIntegrabilityCond_weingartenMap_iff`,
    `vecIntegrabilityCond_grad_n_perp_of_grad_n_and_weingarten`.
  - `\label{eq:n_n_perp_d_1_d_2}`: `HasGlidingLaws.weingartenMap_mulVec_e₁`,
    `HasGlidingLaws.weingartenMap_mulVec_e₂`,
    `HasGlidingLaws.eq_e₁_iff_weingartenMap_mulVec_eq_neg_d₁`,
    `HasGlidingLaws.eq_e₂_iff_weingartenMap_mulVec_eq_neg_d₂`.

## Formalization notes

1. In `Surface_uniformity.tex` (`arXiv:2505.06037v1`, Appendix A, lines 914 and 926,
   `\label{eq:d_1_pde}` and `\label{eq:d_2_pde}`), the PDEs write `-(d₁ ⊗ d₁ + d₂ ⊗ d₂) n_perp`
   and `+(d₁ ⊗ d₁ + d₂ ⊗ d₂) n`, implicitly commuting `ν × ·` with `d₁ ⊗ d₁ + d₂ ⊗ d₂`. The true
   terms from `2 skw((∇_s n)(∇_s ν) ⊗ ν)` and `2 skw((∇_s ν)² ⊗ ν)` are
   `-ν × ((d₁ ⊗ d₁ + d₂ ⊗ d₂) n)` and `-ν × ((d₁ ⊗ d₁ + d₂ ⊗ d₂) n_perp)`.
2. In line 923, vector integrability for `H = ∇_s ν` (`vecIntegrabilityCond_weingartenMap_iff`)
   yields the two Codazzi PDEs for `curl_s d₁` and `curl_s d₂`, whereas `b_perp² + S² = -K`
   (`nivEfrati_gaussianCurvature_eq`) comes from `∇_s n` (`vecIntegrabilityCond_grad_n_iff`).
3. In line 932, the paper writes `n = (∇_s ν)⁻¹ d₁` and
   `n_perp = (∇_s ν)⁻¹ d₂`, omitting the minus signs required by `∇_s ν = -n ⊗ d₁ - n_perp ⊗ d₂`:
   the true identities are `(∇_s ν) n = -d₁` and `(∇_s ν) n_perp = -d₂`.
   `exists_uniformField_counterexample_appendixA` refutes the commuted PDE terms and unsigned
   Weingarten inversion on an explicit `K = -1`, `H ≠ 0` pseudosphere uniform field
   (`b_perp = -1`, `S = 0`).
-/

public section

open Matrix TangentialCalculus
open scoped Matrix Topology

noncomputable section

namespace Papers.arxiv_2505_06037

/-! ### Private skew-tensor and third-rank surface-gradient helpers -/

section Helpers

private lemma vecMulVec_add_right (a b₁ b₂ : Fin 3 → ℝ) :
    Matrix.vecMulVec a (b₁ + b₂) = Matrix.vecMulVec a b₁ + Matrix.vecMulVec a b₂ := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_add]

private lemma axialVec_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec (A + B) = axialVec A + axialVec B := by
  ext i; fin_cases i <;> simp [axialVec_def] <;> ring

private lemma axialVec_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec (A - B) = axialVec A - axialVec B := by
  ext i; fin_cases i <;> simp [axialVec_def] <;> ring

private lemma axialVec_smul (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec (r • A) = r • axialVec A := by
  ext i; fin_cases i <;> simp [axialVec_def] <;> ring

private lemma axialVec_transpose (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVec Aᵀ = -axialVec A := by
  ext i; fin_cases i <;> simp [axialVec_def]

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

private lemma transpose_skwDyad (a b : Fin 3 → ℝ) : (skwDyad a b)ᵀ = -skwDyad a b := by
  ext i j; simp [skwDyad_apply]; ring

private lemma axialVec_skwDyad (a b : Fin 3 → ℝ) :
    axialVec (skwDyad a b) = (2 : ℝ) • crossProduct b a := by
  rw [skwDyad, axialVec_sub, axialVec_vecMulVec, axialVec_vecMulVec, ← cross_anticomm b a,
    sub_neg_eq_add, ← two_smul ℝ]

private lemma two_mul_skw3_eq_iff (T₁ T₂ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    skw3 T₁ = skw3 T₂ ↔ ∀ i j k : Fin 3, 2 * skw3 T₁ i j k = 2 * skw3 T₂ i j k :=
  ⟨fun h i j k ↦ by rw [h], fun h ↦ by ext i j k; linarith [h i j k]⟩

private lemma two_mul_skw3_add (T₁ T₂ : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) :
    2 * skw3 (fun a b c ↦ T₁ a b c + T₂ a b c) i j k =
      2 * skw3 T₁ i j k + 2 * skw3 T₂ i j k := by simp only [skw3_apply]; ring

private lemma two_mul_skw3_smul (r : ℝ) (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) :
    2 * skw3 (fun a b c ↦ r * T a b c) i j k = r * (2 * skw3 T i j k) := by
  simp only [skw3_apply]; ring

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

private lemma dirTensorSurfaceGrad_smul_of_rows {n : Fin 3 → ℝ} (c : ℝ)
    {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hA : ∀ i, DifferentiableAt ℝ (fun y ↦ A y i) x) :
    dirTensorSurfaceGrad n (fun y ↦ c • A y) x =
      fun i j k ↦ c * dirTensorSurfaceGrad n A x i j k := by
  ext i j k; simp only [dirTensorSurfaceGrad_apply]
  exact congrFun (congrFun (dirVecSurfaceGrad_smul n c (hA i)) j) k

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

private lemma two_mul_skw3_dirTensorSurfaceGrad_vecMulVec {n : Fin 3 → ℝ}
    {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i j k : Fin 3) :
    2 * skw3 (dirTensorSurfaceGrad n (fun y ↦ Matrix.vecMulVec (u y) (v y)) x) i j k =
      u x i * (dirVecSurfaceGrad n v x j k - dirVecSurfaceGrad n v x k j) +
        (dirVecSurfaceGrad n u x i k * v x j - dirVecSurfaceGrad n u x i j * v x k) := by
  rw [skw3_apply, dirTensorSurfaceGrad_vecMulVec_apply hu hv,
    dirTensorSurfaceGrad_vecMulVec_apply hu hv]; ring

private lemma two_mul_skw3_lin_comb_vecMulVec {n : Fin 3 → ℝ}
    {u₁ v₁ u₂ v₂ u₃ v₃ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (c₁ c₂ : ℝ)
    (hu₁ : DifferentiableAt ℝ u₁ x) (hv₁ : DifferentiableAt ℝ v₁ x)
    (hu₂ : DifferentiableAt ℝ u₂ x) (hv₂ : DifferentiableAt ℝ v₂ x)
    (hu₃ : DifferentiableAt ℝ u₃ x) (hv₃ : DifferentiableAt ℝ v₃ x) (i j k : Fin 3) :
    2 * skw3 (dirTensorSurfaceGrad n (fun y ↦
      c₁ • Matrix.vecMulVec (u₁ y) (v₁ y) + c₂ • Matrix.vecMulVec (u₂ y) (v₂ y) +
        Matrix.vecMulVec (u₃ y) (v₃ y)) x) i j k =
      c₁ * (2 * skw3 (dirTensorSurfaceGrad n (fun y ↦ Matrix.vecMulVec (u₁ y) (v₁ y)) x) i j k) +
      c₂ * (2 * skw3 (dirTensorSurfaceGrad n (fun y ↦ Matrix.vecMulVec (u₂ y) (v₂ y)) x) i j k) +
      2 * skw3 (dirTensorSurfaceGrad n (fun y ↦ Matrix.vecMulVec (u₃ y) (v₃ y)) x) i j k := by
  have hr1 : ∀ r, DifferentiableAt ℝ (fun y ↦ (c₁ • Matrix.vecMulVec (u₁ y) (v₁ y)) r) x :=
    fun r ↦ (differentiableAt_const c₁).fun_smul (differentiableAt_row_vecMulVec hu₁ hv₁ r)
  have hr2 : ∀ r, DifferentiableAt ℝ (fun y ↦ (c₂ • Matrix.vecMulVec (u₂ y) (v₂ y)) r) x :=
    fun r ↦ (differentiableAt_const c₂).fun_smul (differentiableAt_row_vecMulVec hu₂ hv₂ r)
  have h12 : ∀ r, DifferentiableAt ℝ
      (fun y ↦ (c₁ • Matrix.vecMulVec (u₁ y) (v₁ y) +
        c₂ • Matrix.vecMulVec (u₂ y) (v₂ y)) r) x :=
    fun r ↦ (hr1 r).fun_add (hr2 r)
  rw [dirTensorSurfaceGrad_add_of_rows h12 (differentiableAt_row_vecMulVec hu₃ hv₃),
    dirTensorSurfaceGrad_add_of_rows hr1 hr2,
    dirTensorSurfaceGrad_smul_of_rows c₁ (differentiableAt_row_vecMulVec hu₁ hv₁),
    dirTensorSurfaceGrad_smul_of_rows c₂ (differentiableAt_row_vecMulVec hu₂ hv₂),
    two_mul_skw3_add, two_mul_skw3_add, two_mul_skw3_smul, two_mul_skw3_smul]

end Helpers

/-! ### 1. Connector PDEs, Niv–Efrati condition, and Weingarten inversion (Appendix A) -/

section AppendixA

/-- The rotated spin connector `c_perp := ν × c` (Appendix A, line 916). -/
@[expose] def cPerp (ν c : Fin 3 → ℝ) : Fin 3 → ℝ := crossProduct ν c

theorem cPerp_def (ν c : Fin 3 → ℝ) : cPerp ν c = crossProduct ν c := rfl

@[simp]
theorem cPerp_apply (ν c : Fin 3 → ℝ) (i : Fin 3) :
    cPerp ν c i = crossProduct ν c i := rfl

/-- When `c = -b_perp • n + S • n_perp`, `c_perp = ν × c = -S • n - b_perp • n_perp`
(Appendix A, line 916). -/
theorem cPerp_eq_neg_splay_smul_sub_bendPerp_smul
    {n n_perp ν : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame n n_perp ν) (b_perp S : ℝ) :
    cPerp ν ((-b_perp) • n + S • n_perp) = (-S) • n - b_perp • n_perp := by
  have hνnp : crossProduct ν n_perp = -n := by rw [← cross_anticomm n_perp ν, hf.cross_e₂_ν]
  dsimp only [cPerp]
  rw [map_add, map_smul, map_smul, hf.cross_ν_e₁, hνnp]
  module

/-- Second-order skew-symmetrization `2 skw(∇_s(∇_s n))` for a uniform nematic field
`c = -b_perp • n + S • n_perp` (Eq. A2a). -/
theorem two_mul_skw3_dirTensorSurfaceGrad_grad_n
    {n n_perp νField d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {b_perp S : ℝ}
    (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hν : DifferentiableAt ℝ νField x) (hd₁ : DifferentiableAt ℝ d₁ x)
    (hg_ev : ∀ᶠ z in 𝓝 x, HasGlidingLaws n n_perp νField
      ((-b_perp) • n z + S • n_perp z) (d₁ z) (d₂ z) z) :
    ∀ i j k : Fin 3,
      2 * skw3 (dirTensorSurfaceGrad (νField x) (fun z ↦ dirVecSurfaceGrad (νField z) n z) x)
        i j k =
      n_perp x i * ((b_perp ^ 2 + S ^ 2) *
          (Matrix.vecMulVec (n_perp x) (n x) - Matrix.vecMulVec (n x) (n_perp x)) j k +
          b_perp * (Matrix.vecMulVec (d₁ x) (νField x) - Matrix.vecMulVec (νField x) (d₁ x)) j k -
          S * (Matrix.vecMulVec (d₂ x) (νField x) - Matrix.vecMulVec (νField x) (d₂ x)) j k +
          (Matrix.vecMulVec (d₂ x) (d₁ x) - Matrix.vecMulVec (d₁ x) (d₂ x)) j k) +
        νField x i * (b_perp *
            (Matrix.vecMulVec (d₂ x) (n x) - Matrix.vecMulVec (n x) (d₂ x)) j k -
          S * (Matrix.vecMulVec (d₂ x) (n_perp x) - Matrix.vecMulVec (n_perp x) (d₂ x)) j k +
          (dirVecSurfaceGrad (νField x) d₁ x j k - dirVecSurfaceGrad (νField x) d₁ x k j)) := by
  intro i j k
  have hgrad_ev : (fun z ↦ dirVecSurfaceGrad (νField z) n z) =ᶠ[𝓝 x] fun z ↦
      (-b_perp) • Matrix.vecMulVec (n_perp z) (n z) +
        S • Matrix.vecMulVec (n_perp z) (n_perp z) + Matrix.vecMulVec (νField z) (d₁ z) :=
    hg_ev.mono fun z hgz ↦ by
      dsimp only; rw [hgz.grad_e₁, vecMulVec_add_right, vecMulVec_smul, vecMulVec_smul]
  have hgx := hg_ev.self_of_nhds
  rw [dirTensorSurfaceGrad_eq_of_eventuallyEq hgrad_ev,
    two_mul_skw3_lin_comb_vecMulVec (-b_perp) S hnp hn hnp hnp hν hd₁ i j k,
    two_mul_skw3_dirTensorSurfaceGrad_vecMulVec hnp hn i j k,
    two_mul_skw3_dirTensorSurfaceGrad_vecMulVec hnp hnp i j k,
    two_mul_skw3_dirTensorSurfaceGrad_vecMulVec hν hd₁ i j k,
    hgx.grad_e₁, hgx.grad_e₂, ← weingartenMap_def, hgx.grad_ν]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Second-order skew-symmetrization `2 skw((∇_s n)(∇_s ν) ⊗ ν)` for a uniform nematic field
`c = -b_perp • n + S • n_perp` with symmetric `∇_s ν` (Eq. A2b). -/
theorem two_mul_skw3_grad_n_mul_weingarten_triad
    {n n_perp νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {d₁ d₂ : Fin 3 → ℝ} {x : Fin 3 → ℝ}
    {b_perp S : ℝ} (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hg : HasGlidingLaws n n_perp νField ((-b_perp) • n x + S • n_perp x) d₁ d₂ x)
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x) :
    ∀ i j k : Fin 3,
      2 * skw3 (matTriadRight (dirVecSurfaceGrad (νField x) n x * weingartenMap νField x)
          (νField x)) i j k =
        n_perp x i * (b_perp *
            (Matrix.vecMulVec d₁ (νField x) - Matrix.vecMulVec (νField x) d₁) j k -
          S * (Matrix.vecMulVec d₂ (νField x) - Matrix.vecMulVec (νField x) d₂) j k) -
          νField x i * (dotProduct d₁ (n x) *
              (Matrix.vecMulVec d₁ (νField x) - Matrix.vecMulVec (νField x) d₁) j k +
            dotProduct d₂ (n x) *
              (Matrix.vecMulVec d₂ (νField x) - Matrix.vecMulVec (νField x) d₂) j k) := by
  intro i j k
  have hc1 : dotProduct ((-b_perp) • n x + S • n_perp x) (n x) = -b_perp := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.unit_e₁.dotProduct_self,
      hf.orth_e₂_e₁]; ring
  have hc2 : dotProduct ((-b_perp) • n x + S • n_perp x) (n_perp x) = S := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.orth_e₁_e₂,
      hf.unit_e₂.dotProduct_self]; ring
  have hprod : dirVecSurfaceGrad (νField x) n x * weingartenMap νField x =
      b_perp • Matrix.vecMulVec (n_perp x) d₁ - S • Matrix.vecMulVec (n_perp x) d₂ -
        dotProduct d₁ (n x) • Matrix.vecMulVec (νField x) d₁ -
        dotProduct d₂ (n x) • Matrix.vecMulVec (νField x) d₂ := by
    rw [hg.grad_e₁, hg.grad_ν, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_neg,
      Matrix.mul_neg, vecMulVec_mul_vecMulVec_real, vecMulVec_mul_vecMulVec_real,
      vecMulVec_mul_vecMulVec_real, vecMulVec_mul_vecMulVec_real, hc1, hc2,
      hg.connector_symmetry hf hsymm]
    module
  simp only [skw3_apply, matTriadRight_apply, hprod, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  ring

private lemma preGaussian_skew_iff {n n_perp ν d₁ d₂ : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν) (b_perp S : ℝ) :
    (b_perp ^ 2 + S ^ 2) • skwDyad n_perp n + skwDyad d₂ d₁ = 0 ↔
      (b_perp ^ 2 + S ^ 2) • ν + crossProduct d₁ d₂ = 0 := by
  set M := (b_perp ^ 2 + S ^ 2) • skwDyad n_perp n + skwDyad d₂ d₁
  have hskew : Mᵀ = -M := by
    ext a b; simp only [M, Matrix.transpose_add, Matrix.transpose_smul, transpose_skwDyad,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, skwDyad_apply]; ring
  have hax : axialVec M = (2 : ℝ) • ((b_perp ^ 2 + S ^ 2) • ν + crossProduct d₁ d₂) := by
    simp only [M, axialVec_add, axialVec_smul, axialVec_skwDyad, hf.cross_e₁_e₂]; module
  rw [skew_eq_zero_iff_axialVec_eq_zero hskew, hax, smul_eq_zero, or_iff_right two_ne_zero]

private lemma dotProduct_cPerp_eq {n n_perp ν u : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν) (b_perp S : ℝ) :
    dotProduct (cPerp ν ((-b_perp) • n + S • n_perp)) u =
      -S * dotProduct u n - b_perp * dotProduct u n_perp := by
  rw [cPerp_eq_neg_splay_smul_sub_bendPerp_smul hf, dotProduct_comm]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]

private lemma curls_d₁_matrix_eq_zero_iff {n n_perp ν : Fin 3 → ℝ}
    {d₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {d₂ : Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν) (hd₂_tang : IsTangentialVec ν d₂) (b_perp S : ℝ) :
    b_perp • skwDyad d₂ n - S • skwDyad d₂ n_perp +
        (dirVecSurfaceGrad ν d₁ x - (dirVecSurfaceGrad ν d₁ x)ᵀ) +
        (dotProduct (d₁ x) n • skwDyad (d₁ x) ν + dotProduct d₂ n • skwDyad d₂ ν) = 0 ↔
      curls ν d₁ x = dotProduct (cPerp ν ((-b_perp) • n + S • n_perp)) d₂ • ν -
        crossProduct ν ((Matrix.vecMulVec (d₁ x) (d₁ x) + Matrix.vecMulVec d₂ d₂) *ᵥ n) := by
  set M := b_perp • skwDyad d₂ n - S • skwDyad d₂ n_perp +
    (dirVecSurfaceGrad ν d₁ x - (dirVecSurfaceGrad ν d₁ x)ᵀ) +
    (dotProduct (d₁ x) n • skwDyad (d₁ x) ν + dotProduct d₂ n • skwDyad d₂ ν)
  have hskew : Mᵀ = -M := by
    ext a b; simp only [M, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_transpose, transpose_skwDyad, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, skwDyad_apply]; ring
  have hc21 : crossProduct n_perp n = -ν := by rw [← cross_anticomm n n_perp, hf.cross_e₁_e₂]
  have h1 : S • crossProduct n_perp d₂ - b_perp • crossProduct n d₂ =
      dotProduct (cPerp ν ((-b_perp) • n + S • n_perp)) d₂ • ν := by
    rw [dotProduct_cPerp_eq hf]
    conv_lhs => rw [hf.tangential_expansion hd₂_tang]
    simp only [map_add, map_smul, cross_self, smul_zero, add_zero, zero_add, hf.cross_e₁_e₂, hc21]
    module
  have h2 : dotProduct (d₁ x) n • crossProduct ν (d₁ x) + dotProduct d₂ n • crossProduct ν d₂ =
      crossProduct ν ((Matrix.vecMulVec (d₁ x) (d₁ x) + Matrix.vecMulVec d₂ d₂) *ᵥ n) := by
    rw [add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real, map_add, map_smul, map_smul]
  have hax : axialVec M = (2 : ℝ) • (curls ν d₁ x -
      (dotProduct (cPerp ν ((-b_perp) • n + S • n_perp)) d₂ • ν -
        crossProduct ν ((Matrix.vecMulVec (d₁ x) (d₁ x) + Matrix.vecMulVec d₂ d₂) *ᵥ n))) := by
    simp only [M, axialVec_add, axialVec_sub, axialVec_smul, axialVec_skwDyad, axialVec_transpose]
    rw [← curls_def, ← h1, ← h2]; module
  rw [skew_eq_zero_iff_axialVec_eq_zero hskew, hax, smul_eq_zero, or_iff_right two_ne_zero,
    sub_eq_zero]

private lemma curls_d₂_matrix_eq_zero_iff {n n_perp ν d₁ : Fin 3 → ℝ}
    {d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame n n_perp ν) (hd₁_tang : IsTangentialVec ν d₁)
    (hconn : dotProduct d₁ n_perp = dotProduct (d₂ x) n) (b_perp S : ℝ) :
    (dirVecSurfaceGrad ν d₂ x - (dirVecSurfaceGrad ν d₂ x)ᵀ) +
        (-b_perp • skwDyad d₁ n + S • skwDyad d₁ n_perp) +
        (dotProduct (d₂ x) n • skwDyad d₁ ν + dotProduct (d₂ x) n_perp • skwDyad (d₂ x) ν) = 0 ↔
      curls ν d₂ x = -(dotProduct (cPerp ν ((-b_perp) • n + S • n_perp)) d₁) • ν -
        crossProduct ν ((Matrix.vecMulVec d₁ d₁ + Matrix.vecMulVec (d₂ x) (d₂ x)) *ᵥ n_perp) := by
  set M := (dirVecSurfaceGrad ν d₂ x - (dirVecSurfaceGrad ν d₂ x)ᵀ) +
    (-b_perp • skwDyad d₁ n + S • skwDyad d₁ n_perp) +
    (dotProduct (d₂ x) n • skwDyad d₁ ν + dotProduct (d₂ x) n_perp • skwDyad (d₂ x) ν)
  have hskew : Mᵀ = -M := by
    ext a b; simp only [M, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_transpose, transpose_skwDyad, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, skwDyad_apply]; ring
  have hc21 : crossProduct n_perp n = -ν := by rw [← cross_anticomm n n_perp, hf.cross_e₁_e₂]
  have h1 : b_perp • crossProduct n d₁ - S • crossProduct n_perp d₁ =
      -(dotProduct (cPerp ν ((-b_perp) • n + S • n_perp)) d₁) • ν := by
    rw [dotProduct_cPerp_eq hf]
    conv_lhs => rw [hf.tangential_expansion hd₁_tang]
    simp only [map_add, map_smul, cross_self, smul_zero, add_zero, zero_add, hf.cross_e₁_e₂, hc21]
    module
  have h2 :
      dotProduct (d₂ x) n • crossProduct ν d₁ + dotProduct (d₂ x) n_perp • crossProduct ν (d₂ x) =
        crossProduct ν ((Matrix.vecMulVec d₁ d₁ + Matrix.vecMulVec (d₂ x) (d₂ x)) *ᵥ n_perp) := by
    rw [add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real, hconn, map_add, map_smul,
      map_smul]
  have hax : axialVec M = (2 : ℝ) • (curls ν d₂ x -
      (-(dotProduct (cPerp ν ((-b_perp) • n + S • n_perp)) d₁) • ν -
        crossProduct ν
          ((Matrix.vecMulVec d₁ d₁ + Matrix.vecMulVec (d₂ x) (d₂ x)) *ᵥ n_perp))) := by
    simp only [M, axialVec_add, axialVec_sub, axialVec_smul, axialVec_skwDyad, axialVec_transpose]
    rw [← curls_def, ← h1, ← h2]; module
  rw [skew_eq_zero_iff_axialVec_eq_zero hskew, hax, smul_eq_zero, or_iff_right two_ne_zero,
    sub_eq_zero]

/-- Analytic characterization of `∇_s n` integrability for a uniform field (Eqs. A3 and
repaired Eq. A4). -/
theorem vecIntegrabilityCond_grad_n_iff
    {n n_perp νField d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {b_perp S : ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hν : DifferentiableAt ℝ νField x) (hd₁ : DifferentiableAt ℝ d₁ x)
    (hg_ev : ∀ᶠ z in 𝓝 x, HasGlidingLaws n n_perp νField
      ((-b_perp) • n z + S • n_perp z) (d₁ z) (d₂ z) z) :
    VecIntegrabilityCond νField (fun z ↦ dirVecSurfaceGrad (νField z) n z) x ↔
      (b_perp ^ 2 + S ^ 2) • νField x + crossProduct (d₁ x) (d₂ x) = 0 ∧
        curls (νField x) d₁ x =
          dotProduct (cPerp (νField x) ((-b_perp) • n x + S • n_perp x)) (d₂ x) • νField x -
            crossProduct (νField x)
              ((Matrix.vecMulVec (d₁ x) (d₁ x) + Matrix.vecMulVec (d₂ x) (d₂ x)) *ᵥ n x) := by
  have hgx := hg_ev.self_of_nhds
  have hLHS := two_mul_skw3_dirTensorSurfaceGrad_grad_n hn hnp hν hd₁ hg_ev
  have hRHS := two_mul_skw3_grad_n_mul_weingarten_triad hf hgx hsymm
  set A₁ := (b_perp ^ 2 + S ^ 2) • skwDyad (n_perp x) (n x) + skwDyad (d₂ x) (d₁ x)
  set A₂ := b_perp • skwDyad (d₂ x) (n x) - S • skwDyad (d₂ x) (n_perp x) +
    (dirVecSurfaceGrad (νField x) d₁ x - (dirVecSurfaceGrad (νField x) d₁ x)ᵀ) +
    (dotProduct (d₁ x) (n x) • skwDyad (d₁ x) (νField x) +
      dotProduct (d₂ x) (n x) • skwDyad (d₂ x) (νField x))
  rw [vecIntegrabilityCond_iff_of_frame_decomp hf (0 : Matrix (Fin 3) (Fin 3) ℝ) A₁ A₂
      fun i j k ↦ by
        rw [hLHS i j k, hRHS i j k]
        simp only [A₁, A₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, skwDyad_apply, Matrix.transpose_apply, Matrix.zero_apply]; ring,
    preGaussian_skew_iff hf b_perp S, curls_d₁_matrix_eq_zero_iff hf hgx.tang_d₂ b_perp S]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨rfl, h1, h2⟩⟩

/-- **Niv–Efrati necessary condition (Eq. A5 / Eq. 47)**: `b_perp^2 + S^2 = -K` and `K ≤ 0`. -/
theorem nivEfrati_gaussianCurvature_eq
    {n n_perp νField d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {b_perp S : ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hν : DifferentiableAt ℝ νField x) (hd₁ : DifferentiableAt ℝ d₁ x)
    (hg_ev : ∀ᶠ z in 𝓝 x, HasGlidingLaws n n_perp νField
      ((-b_perp) • n z + S • n_perp z) (d₁ z) (d₂ z) z)
    (hint : VecIntegrabilityCond νField (fun z ↦ dirVecSurfaceGrad (νField z) n z) x) :
    b_perp ^ 2 + S ^ 2 = -gaussianCurvatureFromConnectors (νField x) (d₁ x) (d₂ x) ∧
      gaussianCurvatureFromConnectors (νField x) (d₁ x) (d₂ x) ≤ 0 := by
  have hpre := ((vecIntegrabilityCond_grad_n_iff hf hsymm hn hnp hν hd₁ hg_ev).mp hint).1
  have hdot := congrArg (dotProduct · (νField x)) hpre
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.unit_ν.dotProduct_self, mul_one,
    zero_dotProduct, ← gaussianCurvatureFromConnectors_def] at hdot
  exact ⟨eq_neg_of_add_eq_zero_left hdot, by nlinarith [sq_nonneg b_perp, sq_nonneg S]⟩

/-- **Niv–Efrati necessary condition for `C²` directors (Eq. A5 / Eq. 47)**: when `n` is `C²`
at `x` and `νField` is a differentiable local unit normal field with symmetric Weingarten map,
`VecIntegrabilityCond` holds automatically via `vecIntegrabilityCond_dirVecSurfaceGrad`, yielding
`b_perp^2 + S^2 = -K` and `K ≤ 0`. -/
theorem nivEfrati_gaussianCurvature_eq_of_contDiff
    {n n_perp νField d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {b_perp S : ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hn2 : ContDiffAt ℝ 2 n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hν : DifferentiableAt ℝ νField x) (hν_unit : ∀ᶠ z in 𝓝 x, IsUnitNormal (νField z))
    (hd₁ : DifferentiableAt ℝ d₁ x)
    (hg_ev : ∀ᶠ z in 𝓝 x, HasGlidingLaws n n_perp νField
      ((-b_perp) • n z + S • n_perp z) (d₁ z) (d₂ z) z) :
    b_perp ^ 2 + S ^ 2 = -gaussianCurvatureFromConnectors (νField x) (d₁ x) (d₂ x) ∧
      gaussianCurvatureFromConnectors (νField x) (d₁ x) (d₂ x) ≤ 0 :=
  nivEfrati_gaussianCurvature_eq hf hsymm (hn2.differentiableAt (by norm_num)) hnp hν hd₁ hg_ev
    (vecIntegrabilityCond_dirVecSurfaceGrad hn2 hν hν_unit hsymm)

/-- Analytic characterization of `∇_s ν` integrability (repaired Eqs. A4 and A6). -/
theorem vecIntegrabilityCond_weingartenMap_iff
    {n n_perp νField d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {b_perp S : ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hd₁ : DifferentiableAt ℝ d₁ x) (hd₂ : DifferentiableAt ℝ d₂ x)
    (hg_ev : ∀ᶠ z in 𝓝 x, HasGlidingLaws n n_perp νField
      ((-b_perp) • n z + S • n_perp z) (d₁ z) (d₂ z) z) :
    VecIntegrabilityCond νField (weingartenMap νField) x ↔
      curls (νField x) d₁ x =
        dotProduct (cPerp (νField x) ((-b_perp) • n x + S • n_perp x)) (d₂ x) • νField x -
          crossProduct (νField x)
            ((Matrix.vecMulVec (d₁ x) (d₁ x) + Matrix.vecMulVec (d₂ x) (d₂ x)) *ᵥ n x) ∧
      curls (νField x) d₂ x =
        -(dotProduct (cPerp (νField x) ((-b_perp) • n x + S • n_perp x)) (d₁ x)) • νField x -
          crossProduct (νField x)
            ((Matrix.vecMulVec (d₁ x) (d₁ x) + Matrix.vecMulVec (d₂ x) (d₂ x)) *ᵥ n_perp x) := by
  have hgx := hg_ev.self_of_nhds
  have hconn := hgx.connector_symmetry hf hsymm
  have h0 : Matrix.vecMulVec (0 : Fin 3 → ℝ) (0 : Fin 3 → ℝ) = 0 := zero_vecMulVec _
  have hW_ev : weingartenMap νField =ᶠ[𝓝 x] fun z ↦
      (-1 : ℝ) • Matrix.vecMulVec (n z) (d₁ z) + (-1 : ℝ) • Matrix.vecMulVec (n_perp z) (d₂ z) +
        Matrix.vecMulVec (0 : Fin 3 → ℝ) (0 : Fin 3 → ℝ) :=
    hg_ev.mono fun z hgz ↦ by
      dsimp only; rw [hgz.grad_ν, h0, add_zero, sub_eq_add_neg, neg_one_smul, neg_one_smul]
  have hLHS : ∀ i j k : Fin 3,
      2 * skw3 (dirTensorSurfaceGrad (νField x) (weingartenMap νField) x) i j k =
        n x i * (-(dirVecSurfaceGrad (νField x) d₁ x j k -
            dirVecSurfaceGrad (νField x) d₁ x k j) -
            b_perp * skwDyad (d₂ x) (n x) j k + S * skwDyad (d₂ x) (n_perp x) j k) +
          n_perp x i * (-(dirVecSurfaceGrad (νField x) d₂ x j k -
            dirVecSurfaceGrad (νField x) d₂ x k j) -
            (-b_perp * skwDyad (d₁ x) (n x) j k + S * skwDyad (d₁ x) (n_perp x) j k)) := by
    intro i j k
    rw [dirTensorSurfaceGrad_eq_of_eventuallyEq hW_ev,
      two_mul_skw3_lin_comb_vecMulVec (-1 : ℝ) (-1 : ℝ) hn hd₁ hnp hd₂
        (differentiableAt_const (0 : Fin 3 → ℝ)) (differentiableAt_const (0 : Fin 3 → ℝ)) i j k,
      two_mul_skw3_dirTensorSurfaceGrad_vecMulVec hn hd₁ i j k,
      two_mul_skw3_dirTensorSurfaceGrad_vecMulVec hnp hd₂ i j k,
      two_mul_skw3_dirTensorSurfaceGrad_vecMulVec (differentiableAt_const (0 : Fin 3 → ℝ))
        (differentiableAt_const (0 : Fin 3 → ℝ)) i j k, hgx.grad_e₁, hgx.grad_e₂]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, skwDyad_apply, Pi.zero_apply]; ring
  have hRHS : ∀ i j k : Fin 3,
      2 * skw3 (matTriadRight (weingartenMap νField x * weingartenMap νField x)
          (νField x)) i j k =
        n x i * (dotProduct (d₁ x) (n x) * skwDyad (d₁ x) (νField x) j k +
            dotProduct (d₁ x) (n_perp x) * skwDyad (d₂ x) (νField x) j k) +
          n_perp x i * (dotProduct (d₂ x) (n x) * skwDyad (d₁ x) (νField x) j k +
            dotProduct (d₂ x) (n_perp x) * skwDyad (d₂ x) (νField x) j k) := by
    intro i j k
    have hW2 : weingartenMap νField x * weingartenMap νField x =
        dotProduct (d₁ x) (n x) • Matrix.vecMulVec (n x) (d₁ x) +
          dotProduct (d₁ x) (n_perp x) • Matrix.vecMulVec (n x) (d₂ x) +
          dotProduct (d₂ x) (n x) • Matrix.vecMulVec (n_perp x) (d₁ x) +
          dotProduct (d₂ x) (n_perp x) • Matrix.vecMulVec (n_perp x) (d₂ x) := by
      rw [hgx.grad_ν]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
        vecMulVec_mul_vecMulVec_real]; abel
    simp only [skw3_apply, matTriadRight_apply, hW2, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply, skwDyad_apply]; ring
  set A₂ := b_perp • skwDyad (d₂ x) (n x) - S • skwDyad (d₂ x) (n_perp x) +
    (dirVecSurfaceGrad (νField x) d₁ x - (dirVecSurfaceGrad (νField x) d₁ x)ᵀ) +
    (dotProduct (d₁ x) (n x) • skwDyad (d₁ x) (νField x) +
      dotProduct (d₂ x) (n x) • skwDyad (d₂ x) (νField x))
  set C₂ := (dirVecSurfaceGrad (νField x) d₂ x - (dirVecSurfaceGrad (νField x) d₂ x)ᵀ) +
    (-b_perp • skwDyad (d₁ x) (n x) + S • skwDyad (d₁ x) (n_perp x)) +
    (dotProduct (d₂ x) (n x) • skwDyad (d₁ x) (νField x) +
      dotProduct (d₂ x) (n_perp x) • skwDyad (d₂ x) (νField x))
  rw [vecIntegrabilityCond_iff_of_frame_decomp hf (-A₂) (-C₂) (0 : Matrix (Fin 3) (Fin 3) ℝ)
      fun i j k ↦ by
        rw [hLHS i j k, hRHS i j k, hconn]
        simp only [A₂, C₂, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul, skwDyad_apply, Matrix.transpose_apply, Matrix.zero_apply]; ring,
    neg_eq_zero, neg_eq_zero, curls_d₁_matrix_eq_zero_iff hf hgx.tang_d₂ b_perp S,
    curls_d₂_matrix_eq_zero_iff hf hgx.tang_d₁ hconn b_perp S]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, rfl⟩⟩

/-- Analytic characterization of `∇_s n_perp` integrability (Appendix A, line 928). -/
theorem vecIntegrabilityCond_grad_n_perp_iff
    {n n_perp νField d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {b_perp S : ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hν : DifferentiableAt ℝ νField x) (hd₂ : DifferentiableAt ℝ d₂ x)
    (hg_ev : ∀ᶠ z in 𝓝 x, HasGlidingLaws n n_perp νField
      ((-b_perp) • n z + S • n_perp z) (d₁ z) (d₂ z) z) :
    VecIntegrabilityCond νField (fun z ↦ dirVecSurfaceGrad (νField z) n_perp z) x ↔
      (b_perp ^ 2 + S ^ 2) • νField x + crossProduct (d₁ x) (d₂ x) = 0 ∧
        curls (νField x) d₂ x =
          -(dotProduct (cPerp (νField x) ((-b_perp) • n x + S • n_perp x)) (d₁ x)) • νField x -
            crossProduct (νField x)
              ((Matrix.vecMulVec (d₁ x) (d₁ x) + Matrix.vecMulVec (d₂ x) (d₂ x)) *ᵥ n_perp x) := by
  have hgx := hg_ev.self_of_nhds
  have hconn := hgx.connector_symmetry hf hsymm
  have hgrad_ev : (fun z ↦ dirVecSurfaceGrad (νField z) n_perp z) =ᶠ[𝓝 x] fun z ↦
      b_perp • Matrix.vecMulVec (n z) (n z) + (-S) • Matrix.vecMulVec (n z) (n_perp z) +
        Matrix.vecMulVec (νField z) (d₂ z) :=
    hg_ev.mono fun z hgz ↦ by
      dsimp only; rw [hgz.grad_e₂, vecMulVec_add_right, vecMulVec_smul, vecMulVec_smul]
      ext i j; simp [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply]; ring
  have hLHS : ∀ i j k : Fin 3,
      2 * skw3 (dirTensorSurfaceGrad (νField x)
          (fun z ↦ dirVecSurfaceGrad (νField z) n_perp z) x) i j k =
        n x i * (-(b_perp ^ 2 + S ^ 2) * skwDyad (n_perp x) (n x) j k +
            skwDyad (d₁ x) (d₂ x) j k +
            b_perp * skwDyad (νField x) (d₁ x) j k - S * skwDyad (νField x) (d₂ x) j k) +
          νField x i * ((dirVecSurfaceGrad (νField x) d₂ x j k -
              dirVecSurfaceGrad (νField x) d₂ x k j) +
            (-b_perp * skwDyad (d₁ x) (n x) j k + S * skwDyad (d₁ x) (n_perp x) j k)) := by
    intro i j k
    rw [dirTensorSurfaceGrad_eq_of_eventuallyEq hgrad_ev,
      two_mul_skw3_lin_comb_vecMulVec b_perp (-S) hn hn hn hnp hν hd₂ i j k,
      two_mul_skw3_dirTensorSurfaceGrad_vecMulVec hn hn i j k,
      two_mul_skw3_dirTensorSurfaceGrad_vecMulVec hn hnp i j k,
      two_mul_skw3_dirTensorSurfaceGrad_vecMulVec hν hd₂ i j k,
      hgx.grad_e₁, hgx.grad_e₂, ← weingartenMap_def, hgx.grad_ν]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, skwDyad_apply]; ring
  have hRHS : ∀ i j k : Fin 3,
      2 * skw3 (matTriadRight (dirVecSurfaceGrad (νField x) n_perp x * weingartenMap νField x)
          (νField x)) i j k =
        n x i * (b_perp * skwDyad (νField x) (d₁ x) j k - S * skwDyad (νField x) (d₂ x) j k) -
          νField x i * (dotProduct (d₂ x) (n x) * skwDyad (d₁ x) (νField x) j k +
            dotProduct (d₂ x) (n_perp x) * skwDyad (d₂ x) (νField x) j k) := by
    intro i j k
    have hc1 : dotProduct ((-b_perp) • n x + S • n_perp x) (n x) = -b_perp := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.unit_e₁.dotProduct_self,
        hf.orth_e₂_e₁]; ring
    have hc2 : dotProduct ((-b_perp) • n x + S • n_perp x) (n_perp x) = S := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf.orth_e₁_e₂,
        hf.unit_e₂.dotProduct_self]; ring
    have hprod : dirVecSurfaceGrad (νField x) n_perp x * weingartenMap νField x =
        (-b_perp) • Matrix.vecMulVec (n x) (d₁ x) + S • Matrix.vecMulVec (n x) (d₂ x) -
          dotProduct (d₂ x) (n x) • Matrix.vecMulVec (νField x) (d₁ x) -
          dotProduct (d₂ x) (n_perp x) • Matrix.vecMulVec (νField x) (d₂ x) := by
      rw [hgx.grad_e₂, hgx.grad_ν, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.mul_neg, Matrix.mul_neg, vecMulVec_mul_vecMulVec_real, vecMulVec_mul_vecMulVec_real,
        vecMulVec_mul_vecMulVec_real, vecMulVec_mul_vecMulVec_real, hc1, hc2]
      module
    simp only [skw3_apply, matTriadRight_apply, hprod, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, skwDyad_apply]; ring
  set A₁ := (b_perp ^ 2 + S ^ 2) • skwDyad (n_perp x) (n x) + skwDyad (d₂ x) (d₁ x)
  set C₂ := (dirVecSurfaceGrad (νField x) d₂ x - (dirVecSurfaceGrad (νField x) d₂ x)ᵀ) +
    (-b_perp • skwDyad (d₁ x) (n x) + S • skwDyad (d₁ x) (n_perp x)) +
    (dotProduct (d₂ x) (n x) • skwDyad (d₁ x) (νField x) +
      dotProduct (d₂ x) (n_perp x) • skwDyad (d₂ x) (νField x))
  rw [vecIntegrabilityCond_iff_of_frame_decomp hf (-A₁) (0 : Matrix (Fin 3) (Fin 3) ℝ) C₂
      fun i j k ↦ by
        rw [hLHS i j k, hRHS i j k]
        simp only [A₁, C₂, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul, skwDyad_apply, Matrix.transpose_apply, Matrix.zero_apply]; ring,
    neg_eq_zero, preGaussian_skew_iff hf b_perp S,
    curls_d₂_matrix_eq_zero_iff hf hgx.tang_d₁ hconn b_perp S]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, rfl, h2⟩⟩

/-- Redundancy of `∇_s n_perp` integrability (Appendix A, line 928). -/
theorem vecIntegrabilityCond_grad_n_perp_of_grad_n_and_weingarten
    {n n_perp νField d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {b_perp S : ℝ}
    (hf : IsOrientedSurfaceFrame (n x) (n_perp x) (νField x))
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hn : DifferentiableAt ℝ n x) (hnp : DifferentiableAt ℝ n_perp x)
    (hν : DifferentiableAt ℝ νField x) (hd₁ : DifferentiableAt ℝ d₁ x)
    (hd₂ : DifferentiableAt ℝ d₂ x)
    (hg_ev : ∀ᶠ z in 𝓝 x, HasGlidingLaws n n_perp νField
      ((-b_perp) • n z + S • n_perp z) (d₁ z) (d₂ z) z)
    (hint_n : VecIntegrabilityCond νField (fun z ↦ dirVecSurfaceGrad (νField z) n z) x)
    (hint_ν : VecIntegrabilityCond νField (weingartenMap νField) x) :
    VecIntegrabilityCond νField (fun z ↦ dirVecSurfaceGrad (νField z) n_perp z) x := by
  have h1 := ((vecIntegrabilityCond_grad_n_iff hf hsymm hn hnp hν hd₁ hg_ev).mp hint_n).1
  have h2 := ((vecIntegrabilityCond_weingartenMap_iff hf hsymm hn hnp hd₁ hd₂ hg_ev).mp hint_ν).2
  exact (vecIntegrabilityCond_grad_n_perp_iff hf hsymm hn hnp hν hd₂ hg_ev).mpr ⟨h1, h2⟩

/-- Repaired Weingarten action on `e₁` (cf. Eq. A7): `(∇_s ν) e₁ = -d₁`. -/
theorem HasGlidingLaws.weingartenMap_mulVec_e₁ {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x)
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x) :
    weingartenMap νField x *ᵥ e₁ x = -d₁ := by
  rw [← hsymm, hg.grad_ν, transpose_sub, transpose_neg, transpose_vecMulVec,
    transpose_vecMulVec, sub_mulVec, neg_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    hf.unit_e₁.dotProduct_self, hf.orth_e₂_e₁, one_smul, zero_smul, sub_zero]

/-- Repaired Weingarten action on `e₂` (cf. Eq. A7): `(∇_s ν) e₂ = -d₂`. -/
theorem HasGlidingLaws.weingartenMap_mulVec_e₂ {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {c d₁ d₂ x : Fin 3 → ℝ} (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x)
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x) :
    weingartenMap νField x *ᵥ e₂ x = -d₂ := by
  rw [← hsymm, hg.grad_ν, transpose_sub, transpose_neg, transpose_vecMulVec,
    transpose_vecMulVec, sub_mulVec, neg_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real,
    hf.orth_e₁_e₂, hf.unit_e₂.dotProduct_self, zero_smul, neg_zero, one_smul, zero_sub]

/-- Tangential injectivity of `∇_s ν` when Gaussian curvature `K = (d₁ × d₂) · ν ≠ 0`. -/
theorem HasGlidingLaws.weingartenMap_tangential_inj
    {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x v : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x)
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hK : gaussianCurvatureFromConnectors (νField x) d₁ d₂ ≠ 0)
    (hv : IsTangentialVec (νField x) v) (hwv : weingartenMap νField x *ᵥ v = 0) :
    v = 0 := by
  have hv_exp := hf.tangential_expansion hv
  have hmv : (-dotProduct v (e₁ x)) • d₁ - dotProduct v (e₂ x) • d₂ = 0 := by
    calc (-dotProduct v (e₁ x)) • d₁ - dotProduct v (e₂ x) • d₂
        = dotProduct v (e₁ x) • (weingartenMap νField x *ᵥ e₁ x) +
            dotProduct v (e₂ x) • (weingartenMap νField x *ᵥ e₂ x) := by
          rw [hg.weingartenMap_mulVec_e₁ hf hsymm, hg.weingartenMap_mulVec_e₂ hf hsymm,
            smul_neg, smul_neg, neg_smul, sub_eq_add_neg]
      _ = weingartenMap νField x *ᵥ v := by
          conv_rhs => rw [hv_exp]; rw [mulVec_add, mulVec_smul, mulVec_smul]
      _ = 0 := hwv
  have hcross_ne : crossProduct d₁ d₂ ≠ 0 := fun h0 ↦ hK <| by
    rw [gaussianCurvatureFromConnectors_def, h0, zero_dotProduct]
  have hc2 := congrArg (crossProduct · d₂) hmv
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    cross_self, smul_zero, sub_zero, map_zero, smul_eq_zero] at hc2
  have ha1 : dotProduct v (e₁ x) = 0 := by have h := hc2.resolve_right hcross_ne; linarith
  have hc1 := congrArg (crossProduct d₁ ·) hmv
  simp only [map_sub, map_smul, map_neg, cross_self, smul_zero, neg_zero, zero_sub, neg_smul,
    map_zero, neg_eq_zero, smul_eq_zero] at hc1
  have ha2 : dotProduct v (e₂ x) = 0 := hc1.resolve_right hcross_ne
  rw [hv_exp, ha1, ha2, zero_smul, zero_smul, add_zero]

/-- Repaired Weingarten inversion for `n` (Eq. A7): `(∇_s ν) v = -d₁ ↔ v = n` on `T_x S`. -/
theorem HasGlidingLaws.eq_e₁_iff_weingartenMap_mulVec_eq_neg_d₁
    {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x v : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x)
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hK : gaussianCurvatureFromConnectors (νField x) d₁ d₂ ≠ 0)
    (hv : IsTangentialVec (νField x) v) :
    weingartenMap νField x *ᵥ v = -d₁ ↔ v = e₁ x := by
  constructor
  · intro h
    have hdiff : weingartenMap νField x *ᵥ (v + -e₁ x) = 0 := by
      rw [mulVec_add, mulVec_neg, h, hg.weingartenMap_mulVec_e₁ hf hsymm, add_neg_cancel]
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using
      hg.weingartenMap_tangential_inj hf hsymm hK (hv.add hf.tang_e₁.neg) hdiff)
  · rintro rfl; exact hg.weingartenMap_mulVec_e₁ hf hsymm

/-- Repaired Weingarten inversion for `n_perp` (Eq. A7):
`(∇_s ν) v = -d₂ ↔ v = n_perp` on `T_x S`. -/
theorem HasGlidingLaws.eq_e₂_iff_weingartenMap_mulVec_eq_neg_d₂
    {e₁ e₂ νField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {c d₁ d₂ x v : Fin 3 → ℝ}
    (hf : IsOrientedSurfaceFrame (e₁ x) (e₂ x) (νField x))
    (hg : HasGlidingLaws e₁ e₂ νField c d₁ d₂ x)
    (hsymm : (weingartenMap νField x)ᵀ = weingartenMap νField x)
    (hK : gaussianCurvatureFromConnectors (νField x) d₁ d₂ ≠ 0)
    (hv : IsTangentialVec (νField x) v) :
    weingartenMap νField x *ᵥ v = -d₂ ↔ v = e₂ x := by
  constructor
  · intro h
    have hdiff : weingartenMap νField x *ᵥ (v + -e₂ x) = 0 := by
      rw [mulVec_add, mulVec_neg, h, hg.weingartenMap_mulVec_e₂ hf hsymm, add_neg_cancel]
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using
      hg.weingartenMap_tangential_inj hf hsymm hK (hv.add hf.tang_e₂.neg) hdiff)
  · rintro rfl; exact hg.weingartenMap_mulVec_e₂ hf hsymm

/-! #### Explicit `K = -1, H ≠ 0` pseudosphere counterexample to Appendix A discrepancies -/

private lemma differentiableAt_psAmbientCurv {p : Fin 3 → ℝ} (hp : p ∈ psShell) :
    DifferentiableAt ℝ psAmbientCurvU p ∧ DifferentiableAt ℝ psAmbientCurvV p := by
  have hp' := (mem_psShell_iff p).mp hp
  have h0 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0) p :=
    differentiableAt_pi.mp differentiableAt_id 0
  have h1 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 1) p :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hr2 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2) p :=
    (h0.pow 2).add (h1.pow 2)
  have hr : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) p :=
    hr2.sqrt hp'.1.ne'
  have hs : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2))) p :=
    ((differentiableAt_const (1 : ℝ)).sub hr2).sqrt (sub_pos.mpr hp'.2).ne'
  obtain ⟨heu, hev, _⟩ := contDiffAt_psAmbientFrame hp
  have hr_ne : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp'.1).ne'
  have hs_ne : Real.sqrt (1 - (p 0 ^ 2 + p 1 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hp'.2)).ne'
  have hU_eq : psAmbientCurvU = fun q ↦
      -(Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)) * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) •
        psAmbientEu q := by
    ext q i; simp [psAmbientCurvU_def, div_eq_mul_inv]
  have hV_eq : psAmbientCurvV = fun q ↦
      (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * (Real.sqrt (1 - (q 0 ^ 2 + q 1 ^ 2)))⁻¹) •
        psAmbientEv q := by
    ext q i; simp [psAmbientCurvV_def, div_eq_mul_inv]
  rw [hU_eq, hV_eq]
  exact ⟨((hs.mul (hr.inv hr_ne)).neg).smul (heu.differentiableAt (by norm_num)),
    (hr.mul (hs.inv hs_ne)).smul (hev.differentiableAt (by norm_num))⟩

/-- **Source Discrepancy Counterexample** (`Surface_uniformity.tex`, Appendix A, lines 914, 926,
932): on Beltrami's pseudosphere inside the open cylindrical shell `psShell` (`K ≡ -1`) with
implicit level-set `Φ = psImplicitPhi`, `C²` moving frame `(n, n_perp, νField) =
(psAmbientEu, psAmbientEv, psAmbientNormal)` (`νField = implicitUnitNormal (ambientGrad Φ)`),
and uniform nematic field `b_perp = -1`, `S = 0` (`b_perp² + S² = 1 = -K`), evaluated at
`x = pseudosphereR 0 2 = (1 / 2, 0, ln(2 + √3) - √3 / 2)` where `d₁ x = -√3 e_u`,
`d₂ x = (1 / √3) e_v`, `H = 1 / √3 ≠ 0`, and `d₁ x ⊗ d₁ x + d₂ x ⊗ d₂ x` has unequal eigenvalues
`3 ≠ 1 / 3` along `(n x, n_perp x)`:
1. `curl_s d₁` at `x` (which equals `(c_perp · d₂) ν - ν × ((d₁ ⊗ d₁ + d₂ ⊗ d₂) n)` by
   `vecIntegrabilityCond_weingartenMap_iff`) differs from the source formula
   `(c_perp · d₂) ν - (d₁ ⊗ d₁ + d₂ ⊗ d₂) n_perp` in `\label{eq:d_1_pde}`;
2. `curl_s d₂` at `x` (which equals `-(c_perp · d₁) ν - ν × ((d₁ ⊗ d₁ + d₂ ⊗ d₂) n_perp)`)
   differs from the source formula `-(c_perp · d₁) ν + (d₁ ⊗ d₁ + d₂ ⊗ d₂) n` in
   `\label{eq:d_2_pde}`;
3. `(∇_s ν) n = -d₁ ≠ d₁` and `(∇_s ν) n_perp = -d₂ ≠ d₂`, refuting `n = (∇_s ν)⁻¹ d₁` and
   `n_perp = (∇_s ν)⁻¹ d₂` in `\label{eq:n_n_perp_d_1_d_2}`. -/
theorem exists_uniformField_counterexample_appendixA :
    ∃ (Φ : (Fin 3 → ℝ) → ℝ) (n n_perp νField d₁ d₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (U : Set (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (b_perp S : ℝ),
      IsOpen U ∧ x ∈ U ∧ Φ x = 0 ∧
      DifferentiableAt ℝ Φ x ∧ ambientGrad Φ x ≠ 0 ∧
      (∀ z ∈ U, νField z = implicitUnitNormal (ambientGrad Φ z)) ∧
      ContDiffAt ℝ 2 n x ∧ ContDiffAt ℝ 2 n_perp x ∧ ContDiffAt ℝ 2 νField x ∧
      DifferentiableAt ℝ d₁ x ∧ DifferentiableAt ℝ d₂ x ∧
      IsUniformNematicFieldWith n n_perp νField U b_perp S ∧
      (∀ z ∈ U, (weingartenMap νField z)ᵀ = weingartenMap νField z ∧
        HasGlidingLaws n n_perp νField ((-b_perp) • n z + S • n_perp z) (d₁ z) (d₂ z) z ∧
        gaussianCurvatureFromConnectors (νField z) (d₁ z) (d₂ z) = -1) ∧
      b_perp ^ 2 + S ^ 2 = -gaussianCurvatureFromConnectors (νField x) (d₁ x) (d₂ x) ∧
      meanCurvatureFromConnectors (n x) (n_perp x) (d₁ x) (d₂ x) ≠ 0 ∧
      curls (νField x) d₁ x ≠
        dotProduct (cPerp (νField x) ((-b_perp) • n x + S • n_perp x)) (d₂ x) • νField x -
          (Matrix.vecMulVec (d₁ x) (d₁ x) + Matrix.vecMulVec (d₂ x) (d₂ x)) *ᵥ n_perp x ∧
      curls (νField x) d₂ x ≠
        -(dotProduct (cPerp (νField x) ((-b_perp) • n x + S • n_perp x)) (d₁ x)) • νField x +
          (Matrix.vecMulVec (d₁ x) (d₁ x) + Matrix.vecMulVec (d₂ x) (d₂ x)) *ᵥ n x ∧
      weingartenMap νField x *ᵥ n x = -d₁ x ∧
      weingartenMap νField x *ᵥ n x ≠ d₁ x ∧
      weingartenMap νField x *ᵥ n_perp x = -d₂ x ∧
      weingartenMap νField x *ᵥ n_perp x ≠ d₂ x := by
  let x : Fin 3 → ℝ := ![1 / 2, 0, Real.log (2 + Real.sqrt 3) - Real.sqrt 3 / 2]
  obtain ⟨hx, hΦx⟩ := psImplicitPhi_witness
  change x ∈ psShell at hx
  change psImplicitPhi x = 0 at hΦx
  obtain ⟨hΦ_diff, hΦ_ne, _⟩ := psImplicitPhi_grad_normal hx
  have hν_imp : ∀ z ∈ psShell,
      psAmbientNormal z = implicitUnitNormal (ambientGrad psImplicitPhi z) :=
    fun z hz ↦ (psImplicitPhi_grad_normal hz).2.2.symm
  obtain ⟨hn_cd, hnp_cd, hν_cd⟩ := contDiffAt_psAmbientFrame hx
  obtain ⟨hd₁_diff, hd₂_diff⟩ := differentiableAt_psAmbientCurv hx
  have hc_eq (z : Fin 3 → ℝ) :
      (-(-1 : ℝ)) • psAmbientEu z + (0 : ℝ) • psAmbientEv z = psAmbientEu z := by simp
  have hunif :
      IsUniformNematicFieldWith psAmbientEu psAmbientEv psAmbientNormal psShell (-1) 0 := by
    intro z hz
    obtain ⟨hcd_u, hcd_v, hcd_n⟩ := contDiffAt_psAmbientFrame hz
    exact ⟨isOrientedSurfaceFrame_psAmbientFrame hz, hcd_u.differentiableAt (by norm_num),
      hcd_v.differentiableAt (by norm_num), hcd_n.differentiableAt (by norm_num),
      psAmbientEu z, psAmbientCurvU z, psAmbientCurvV z,
      (hasGlidingLaws_psAmbientFrame hz).2.2.2, (hc_eq z).symm⟩
  have hfield : ∀ z ∈ psShell,
      (weingartenMap psAmbientNormal z)ᵀ = weingartenMap psAmbientNormal z ∧
        HasGlidingLaws psAmbientEu psAmbientEv psAmbientNormal
          ((-(-1 : ℝ)) • psAmbientEu z + (0 : ℝ) • psAmbientEv z)
          (psAmbientCurvU z) (psAmbientCurvV z) z ∧
        gaussianCurvatureFromConnectors (psAmbientNormal z)
          (psAmbientCurvU z) (psAmbientCurvV z) = -1 :=
    fun z hz ↦ ⟨transpose_weingartenMap_psAmbientNormal hz,
      by rw [hc_eq z]; exact (hasGlidingLaws_psAmbientFrame hz).2.2.2,
      gaussianCurvatureFromConnectors_psAmbientFrame hz⟩
  have hf := isOrientedSurfaceFrame_psAmbientFrame hx
  have hsymm := transpose_weingartenMap_psAmbientNormal hx
  have hgx := (hasGlidingLaws_psAmbientFrame hx).2.2.2
  have hKx := gaussianCurvatureFromConnectors_psAmbientFrame hx
  have hNE : (-1 : ℝ) ^ 2 + 0 ^ 2 =
      -gaussianCurvatureFromConnectors (psAmbientNormal x)
        (psAmbientCurvU x) (psAmbientCurvV x) := by
    rw [hKx]; norm_num
  have hx_eq : x = pseudosphereR 0 2 := by
    ext i; fin_cases i <;> simp [x, pseudosphereR_apply]
    norm_num
  have hs3_pos : 0 < Real.sqrt (2 ^ 2 - 1) := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt (2 ^ 2 - 1) ^ 2 = 3 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hH : meanCurvatureFromConnectors (psAmbientEu x) (psAmbientEv x)
      (psAmbientCurvU x) (psAmbientCurvV x) ≠ 0 := by
    rw [hx_eq, psAmbientEu_pseudosphereR 0 one_lt_two, psAmbientEv_pseudosphereR 0 one_lt_two,
      psAmbientCurvU_pseudosphereR 0 one_lt_two, psAmbientCurvV_pseudosphereR 0 one_lt_two,
      meanCurvatureFromConnectors_psFrame 0 one_lt_two]
    intro h0
    field_simp [hs3_pos.ne'] at h0
    nlinarith [hs3_sq]
  have hg_ev : ∀ᶠ z in 𝓝 x, HasGlidingLaws psAmbientEu psAmbientEv psAmbientNormal
      ((-(-1 : ℝ)) • psAmbientEu z + (0 : ℝ) • psAmbientEv z)
      (psAmbientCurvU z) (psAmbientCurvV z) z := by
    filter_upwards [isOpen_psShell.mem_nhds hx] with z hz
    rw [hc_eq z]
    exact (hasGlidingLaws_psAmbientFrame hz).2.2.2
  have hν_unit : ∀ᶠ z in 𝓝 x, IsUnitNormal (psAmbientNormal z) := by
    filter_upwards [isOpen_psShell.mem_nhds hx] with z hz
    exact (isOrientedSurfaceFrame_psAmbientFrame hz).unit_ν
  have hint_ν : VecIntegrabilityCond psAmbientNormal (weingartenMap psAmbientNormal) x := by
    have h := vecIntegrabilityCond_dirVecSurfaceGrad hν_cd
      (hν_cd.differentiableAt (by norm_num)) hν_unit hsymm
    rwa [show (fun y ↦ dirVecSurfaceGrad (psAmbientNormal y) psAmbientNormal y) =
        weingartenMap psAmbientNormal from funext fun y ↦ (weingartenMap_def _ y).symm] at h
  obtain ⟨hcurls_d1, hcurls_d2⟩ := (vecIntegrabilityCond_weingartenMap_iff hf hsymm
    (hn_cd.differentiableAt (by norm_num)) (hnp_cd.differentiableAt (by norm_num))
    hd₁_diff hd₂_diff hg_ev).mp hint_ν
  have hf0 := isOrientedSurfaceFrame_psFrame 0 one_lt_two
  have hU_eu : dotProduct (psCurvConnectorU 0 2) (psEu 0) = -Real.sqrt (2 ^ 2 - 1) := by
    rw [psCurvConnectorU_def, smul_dotProduct, smul_eq_mul, hf0.unit_e₁.dotProduct_self, mul_one]
  have hV_eu : dotProduct (psCurvConnectorV 0 2) (psEu 0) = 0 := by
    rw [psCurvConnectorV_def, smul_dotProduct, smul_eq_mul, hf0.orth_e₂_e₁, mul_zero]
  have hU_ev : dotProduct (psCurvConnectorU 0 2) (psEv 0 2) = 0 := by
    rw [psCurvConnectorU_def, smul_dotProduct, smul_eq_mul, hf0.orth_e₁_e₂, mul_zero]
  have hV_ev : dotProduct (psCurvConnectorV 0 2) (psEv 0 2) = 1 / Real.sqrt (2 ^ 2 - 1) := by
    rw [psCurvConnectorV_def, smul_dotProduct, smul_eq_mul, hf0.unit_e₂.dotProduct_self, mul_one]
  have hM_eu : (Matrix.vecMulVec (psAmbientCurvU x) (psAmbientCurvU x) +
      Matrix.vecMulVec (psAmbientCurvV x) (psAmbientCurvV x)) *ᵥ psAmbientEu x =
      (3 : ℝ) • psAmbientEu x := by
    rw [hx_eq, psAmbientEu_pseudosphereR 0 one_lt_two,
      psAmbientCurvU_pseudosphereR 0 one_lt_two, psAmbientCurvV_pseudosphereR 0 one_lt_two,
      add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real, hU_eu, hV_eu, zero_smul, add_zero,
      psCurvConnectorU_def, smul_smul, neg_mul_neg, ← sq, hs3_sq]
  have hM_ev : (Matrix.vecMulVec (psAmbientCurvU x) (psAmbientCurvU x) +
      Matrix.vecMulVec (psAmbientCurvV x) (psAmbientCurvV x)) *ᵥ psAmbientEv x =
      (1 / 3 : ℝ) • psAmbientEv x := by
    rw [hx_eq, psAmbientEv_pseudosphereR 0 one_lt_two,
      psAmbientCurvU_pseudosphereR 0 one_lt_two, psAmbientCurvV_pseudosphereR 0 one_lt_two,
      add_mulVec, vecMulVec_mulVec_real, vecMulVec_mulVec_real, hU_ev, hV_ev, zero_smul, zero_add,
      psCurvConnectorV_def, smul_smul, one_div_mul_one_div, ← sq, hs3_sq]
  have hnot_d1 : curls (psAmbientNormal x) psAmbientCurvU x ≠
      dotProduct (cPerp (psAmbientNormal x)
          ((-(-1 : ℝ)) • psAmbientEu x + (0 : ℝ) • psAmbientEv x))
        (psAmbientCurvV x) • psAmbientNormal x -
        (Matrix.vecMulVec (psAmbientCurvU x) (psAmbientCurvU x) +
          Matrix.vecMulVec (psAmbientCurvV x) (psAmbientCurvV x)) *ᵥ psAmbientEv x := by
    intro heq
    rw [hcurls_d1, sub_eq_add_neg, sub_eq_add_neg] at heq
    have hcross := neg_inj.mp (add_left_cancel heq)
    rw [hM_eu, hM_ev, map_smul, hf.cross_ν_e₁] at hcross
    have hdot := congrArg (dotProduct · (psAmbientEv x)) hcross
    simp only [smul_dotProduct, smul_eq_mul, hf.unit_e₂.dotProduct_self, mul_one] at hdot
    norm_num at hdot
  have hnot_d2 : curls (psAmbientNormal x) psAmbientCurvV x ≠
      -(dotProduct (cPerp (psAmbientNormal x)
          ((-(-1 : ℝ)) • psAmbientEu x + (0 : ℝ) • psAmbientEv x))
        (psAmbientCurvU x)) • psAmbientNormal x +
        (Matrix.vecMulVec (psAmbientCurvU x) (psAmbientCurvU x) +
          Matrix.vecMulVec (psAmbientCurvV x) (psAmbientCurvV x)) *ᵥ psAmbientEu x := by
    intro heq
    rw [hcurls_d2, sub_eq_add_neg] at heq
    have hcross := add_left_cancel heq
    have hνev : crossProduct (psAmbientNormal x) (psAmbientEv x) = -psAmbientEu x := by
      rw [← cross_anticomm (psAmbientEv x) (psAmbientNormal x), hf.cross_e₂_ν]
    rw [hM_ev, hM_eu, map_smul, hνev, smul_neg, neg_neg] at hcross
    have hdot := congrArg (dotProduct · (psAmbientEu x)) hcross
    simp only [smul_dotProduct, smul_eq_mul, hf.unit_e₁.dotProduct_self, mul_one] at hdot
    norm_num at hdot
  have hW1 : weingartenMap psAmbientNormal x *ᵥ psAmbientEu x = -psAmbientCurvU x :=
    hgx.weingartenMap_mulVec_e₁ hf hsymm
  have hW1_ne : weingartenMap psAmbientNormal x *ᵥ psAmbientEu x ≠ psAmbientCurvU x := by
    rw [hW1]
    intro heq
    have hdot := congrArg (dotProduct · (psAmbientEu x)) heq
    rw [hx_eq, psAmbientEu_pseudosphereR 0 one_lt_two,
      psAmbientCurvU_pseudosphereR 0 one_lt_two, neg_dotProduct, hU_eu] at hdot
    linarith
  have hW2 : weingartenMap psAmbientNormal x *ᵥ psAmbientEv x = -psAmbientCurvV x :=
    hgx.weingartenMap_mulVec_e₂ hf hsymm
  have hW2_ne : weingartenMap psAmbientNormal x *ᵥ psAmbientEv x ≠ psAmbientCurvV x := by
    rw [hW2]
    intro heq
    have hdot := congrArg (dotProduct · (psAmbientEv x)) heq
    rw [hx_eq, psAmbientEv_pseudosphereR 0 one_lt_two,
      psAmbientCurvV_pseudosphereR 0 one_lt_two, neg_dotProduct, hV_ev] at hdot
    have hinv_pos : 0 < 1 / Real.sqrt (2 ^ 2 - 1) := by positivity
    linarith
  exact ⟨psImplicitPhi, psAmbientEu, psAmbientEv, psAmbientNormal,
    psAmbientCurvU, psAmbientCurvV, psShell, x, -1, 0,
    isOpen_psShell, hx, hΦx, hΦ_diff, hΦ_ne, hν_imp,
    hn_cd, hnp_cd, hν_cd, hd₁_diff, hd₂_diff,
    hunif, hfield, hNE, hH, hnot_d1, hnot_d2, hW1, hW1_ne, hW2, hW2_ne⟩

end AppendixA

end Papers.arxiv_2505_06037
