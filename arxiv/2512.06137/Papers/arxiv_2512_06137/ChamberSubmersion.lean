module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06137.Submersion

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Singular-Value Chamber Submersion and Kato Perturbation

Riemannian structures on `(ℝ_{>0}^d, g^N_σ)`, `(𝒮_d^∘, g^N_σ)`, and `(𝔐_reg, g^N)`, Kato
first-order perturbation and `C^∞` smoothness of simple singular values, and the Riemannian
submersion `σ : (𝔐_reg, g^N) → (𝒮_d^∘, g^N_σ)` (Lemma 2.3) (`arXiv:2512.06137v1`), proved under
standard Lean axioms. (Boundary extension, infinite-depth metric limits, and gradient flow
pushforward appear in `ChamberGradientFlow.lean`.)

## Main declarations

* `Papers.arxiv_2512_06137.PosOrthantManifold`, `Papers.arxiv_2512_06137.SvChamberManifold`,
  `Papers.arxiv_2512_06137.RegularMatricesManifold`: smooth `C^∞` Riemannian manifolds for the
  positive orthant, open singular-value chamber, and regular matrix locus `𝔐_reg`.
* `Papers.arxiv_2512_06137.contDiffOn_singularValues`,
  `Papers.arxiv_2512_06137.hasFDerivAt_singularValues_coord`: `C^∞` smoothness and Kato
  derivative `dσ_k(X)[Z] = (Uᵀ Z V)_{kk}` of ordered singular values on `𝔐_reg`.
* `Papers.arxiv_2512_06137.svdHorizontalSubspace`,
  `Papers.arxiv_2512_06137.svdVerticalSubspace`,
  `Papers.arxiv_2512_06137.regularSingularValuesMap`,
  `Papers.arxiv_2512_06137.isRiemannianSubmersion_regularSingularValuesMap`: `g^N`-orthogonal
  splitting and Riemannian submersion `σ : (𝔐_reg, g^N) → (𝒮_d^∘, g^N_σ)`.

## Source correspondence

* Section 2 (`\label{sec:geometry}`, `chen_kotwal_menon-v2.tex`, lines 519–600): Subsection 2.3
  (Lemma 2.3 `\label{lem:SV-submersion}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Bundle Filter Function Manifold Matrix TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix.Norms.Frobenius Topology

/-! ### 1. Open Riemannian Manifolds `(ℝ_{>0}^d, g^N_σ)`, `(𝒮_d^∘, g^N_σ)`, and `(𝔐_reg, g^N)` -/

/-- Openness of the positive orthant `{σ : Fin d → ℝ | ∀ i, 0 < σ i}`. -/
theorem isOpen_posOrthant (d : ℕ) : IsOpen {σ : Fin d → ℝ | ∀ i : Fin d, 0 < σ i} := by
  rw [show {σ : Fin d → ℝ | ∀ i : Fin d, 0 < σ i} = ⋂ i : Fin d, {σ | 0 < σ i} by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- The open positive orthant `ℝ_{>0}^d` as an open subset of `Fin d → ℝ`. -/
def posOrthantOpen (d : ℕ) : Opens (Fin d → ℝ) :=
  ⟨{σ | ∀ i : Fin d, 0 < σ i}, isOpen_posOrthant d⟩

@[simp]
theorem mem_posOrthantOpen_iff {d : ℕ} {σ : Fin d → ℝ} :
    σ ∈ posOrthantOpen d ↔ ∀ i : Fin d, 0 < σ i := by rfl

/-- The open singular-value chamber `𝒮_d^∘` lies inside the positive orthant `ℝ_{>0}^d`. -/
theorem svChamberOpen_subset_posOrthant (d : ℕ) :
    svChamberOpen d ⊆ (posOrthantOpen d : Set (Fin d → ℝ)) :=
  fun _ h ↦ (mem_svChamberOpen_iff.mp h).2

/-- Continuous bilinear form on `Fin d → ℝ` representing `chamberMetric N d σ`. -/
def chamberMetricBilin (N d : ℕ) (σ : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d,
    (((N : ℝ)⁻¹ * σ i ^ ((2 : ℝ) / N - 2)) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)

@[simp]
theorem chamberMetricBilin_apply (N d : ℕ) (σ v w : Fin d → ℝ) :
    chamberMetricBilin N d σ v w = chamberMetric N d σ v w := by
  rw [chamberMetric_def]
  simp only [chamberMetricBilin, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

private lemma contDiffOn_rpow_const_Ioi (r : ℝ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun t : ℝ ↦ t ^ r) (Set.Ioi 0) :=
  ((Real.contDiff_exp (n := k)).comp_contDiffOn
    ((Real.contDiffOn_log.mono (fun _ ht ↦ ne_of_gt ht)).mul contDiffOn_const)).congr
    fun _ ht ↦ Real.rpow_def_of_pos ht r

/-- Smoothness (`C^k` for all `k`) of `chamberMetricBilin N d` on the positive orthant. -/
theorem contDiffOn_chamberMetricBilin (N d : ℕ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (chamberMetricBilin N d) (posOrthantOpen d : Set (Fin d → ℝ)) := by
  refine ContDiffOn.sum fun i _ ↦ ?_
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hcoeff : ContDiffOn ℝ k (fun σ : Fin d → ℝ ↦ (N : ℝ)⁻¹ * σ i ^ ((2 : ℝ) / N - 2))
      (posOrthantOpen d : Set (Fin d → ℝ)) :=
    contDiffOn_const.mul ((contDiffOn_rpow_const_Ioi ((2 : ℝ) / N - 2)).comp
      pr.contDiff.contDiffOn fun σ hσ ↦ mem_posOrthantOpen_iff.mp hσ i)
  have heq : (fun σ : Fin d → ℝ ↦ (((N : ℝ)⁻¹ * σ i ^ ((2 : ℝ) / N - 2)) • pr).smulRight pr) =
      fun σ ↦ ((N : ℝ)⁻¹ * σ i ^ ((2 : ℝ) / N - 2)) • (pr.smulRight pr) := by
    funext σ; ext v w; simp [mul_assoc]
  rw [heq]
  exact hcoeff.smul contDiffOn_const

private def chamberOpenRiemannianMetric (N d : ℕ) (hN : 1 ≤ N) (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ))) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : U ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  openSubmanifoldRiemannianMetric U (chamberMetricBilin N d)
    ((contDiffOn_chamberMetricBilin N d).mono hU)
    (fun _ _ v w ↦ by simp only [chamberMetricBilin_apply]; exact chamberMetric_symm N d _ v w)
    (fun _ hσ v hv ↦ by
      rw [chamberMetricBilin_apply]; exact chamberMetric_pos hN (hU hσ) hv)

private lemma chamberOpenRiemannianMetric_inner {N d : ℕ} (hN : 1 ≤ N)
    (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ))) (σ : U)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :
    (chamberOpenRiemannianMetric N d hN U hU).inner σ v w =
      chamberMetric N d σ.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ w) :=
  (openSubmanifoldRiemannianMetric_inner _ _ _ _ _ σ v w).trans
    (chamberMetricBilin_apply N d σ.1 _ _)

private lemma inner_withMetric_chamberOpen {N d : ℕ} (hN : 1 ≤ N)
    (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ)))
    (p : TauCeti.WithMetric (chamberOpenRiemannianMetric N d hN U hU))
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    ⟪v, w⟫_ℝ = chamberMetric N d p.ofWithMetric.1
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w) := by
  rw [TauCeti.WithMetric.inner_def, chamberOpenRiemannianMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

/-- The `C^∞` chamber Riemannian metric `g^N_σ` on the open positive orthant (`1 ≤ N`). -/
def posOrthantRiemannianMetric (N d : ℕ) (hN : 1 ≤ N) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : posOrthantOpen d ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  chamberOpenRiemannianMetric N d hN (posOrthantOpen d) (fun _ h ↦ h)

@[simp]
theorem posOrthantRiemannianMetric_inner {N d : ℕ} (hN : 1 ≤ N) (σ : posOrthantOpen d)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :
    (posOrthantRiemannianMetric N d hN).inner σ v w =
      chamberMetric N d σ.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ w) :=
  chamberOpenRiemannianMetric_inner hN _ _ σ v w

/-- The open positive orthant `(ℝ_{>0}^d, g^N_σ)` equipped with the `C^∞` chamber metric. -/
abbrev PosOrthantManifold (N d : ℕ) (hN : 1 ≤ N) : Type :=
  TauCeti.WithMetric (posOrthantRiemannianMetric N d hN)

/-- Construct a point of `PosOrthantManifold N d hN` from `σ : Fin d → ℝ` with `∀ i, 0 < σ i`. -/
def toPosOrthantManifold {N d : ℕ} (hN : 1 ≤ N) (σ : Fin d → ℝ) (hσ : ∀ i : Fin d, 0 < σ i) :
    PosOrthantManifold N d hN :=
  TauCeti.WithMetric.toWithMetric (posOrthantRiemannianMetric N d hN) ⟨σ, hσ⟩

@[simp]
theorem ofWithMetric_toPosOrthantManifold {N d : ℕ} (hN : 1 ≤ N) (σ : Fin d → ℝ)
    (hσ : ∀ i : Fin d, 0 < σ i) :
    (toPosOrthantManifold hN σ hσ).ofWithMetric.1 = σ := by rfl

/-- Riemannian inner product on `PosOrthantManifold N d hN` via `tangentSpaceCastModel`. -/
theorem inner_posOrthantManifold {N d : ℕ} (hN : 1 ≤ N) (p : PosOrthantManifold N d hN)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    ⟪v, w⟫_ℝ =
      chamberMetric N d p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w) :=
  inner_withMetric_chamberOpen hN _ _ p v w

/-- Squared Riemannian norm on `PosOrthantManifold N d hN` via `tangentSpaceCastModel`. -/
theorem norm_sq_posOrthantManifold {N d : ℕ} (hN : 1 ≤ N) (p : PosOrthantManifold N d hN)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    ‖v‖ ^ 2 =
      chamberMetric N d p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v) := by
  rw [← real_inner_self_eq_norm_sq, inner_posOrthantManifold]

/-- The open singular-value chamber `𝒮_d^∘` as an open subset of `Fin d → ℝ`. -/
def svChamberOpenManifold (d : ℕ) : Opens (Fin d → ℝ) :=
  ⟨svChamberOpen d, isOpen_svChamberOpen d⟩

@[simp]
theorem mem_svChamberOpenManifold_iff {d : ℕ} {σ : Fin d → ℝ} :
    σ ∈ svChamberOpenManifold d ↔ σ ∈ svChamberOpen d := by rfl

/-- The `C^∞` chamber Riemannian metric `g^N_σ` on `svChamberOpenManifold d` (`1 ≤ N`). -/
def svChamberRiemannianMetric (N d : ℕ) (hN : 1 ≤ N) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : svChamberOpenManifold d ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  chamberOpenRiemannianMetric N d hN (svChamberOpenManifold d) (svChamberOpen_subset_posOrthant d)

@[simp]
theorem svChamberRiemannianMetric_inner {N d : ℕ} (hN : 1 ≤ N) (σ : svChamberOpenManifold d)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :
    (svChamberRiemannianMetric N d hN).inner σ v w =
      chamberMetric N d σ.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ w) :=
  chamberOpenRiemannianMetric_inner hN _ _ σ v w

/-- The open singular-value chamber Riemannian manifold `(𝒮_d^∘, g^N_σ)` (`1 ≤ N`). -/
abbrev SvChamberManifold (N d : ℕ) (hN : 1 ≤ N) : Type :=
  TauCeti.WithMetric (svChamberRiemannianMetric N d hN)

/-- Construct a point of `SvChamberManifold N d hN` from `σ ∈ svChamberOpen d`. -/
def toSvChamberManifold {N d : ℕ} (hN : 1 ≤ N) (σ : Fin d → ℝ) (hσ : σ ∈ svChamberOpen d) :
    SvChamberManifold N d hN :=
  TauCeti.WithMetric.toWithMetric (svChamberRiemannianMetric N d hN) ⟨σ, hσ⟩

@[simp]
theorem ofWithMetric_toSvChamberManifold {N d : ℕ} (hN : 1 ≤ N) (σ : Fin d → ℝ)
    (hσ : σ ∈ svChamberOpen d) :
    (toSvChamberManifold hN σ hσ).ofWithMetric.1 = σ := by rfl

/-- Riemannian inner product on `SvChamberManifold N d hN` via `tangentSpaceCastModel`. -/
theorem inner_svChamberManifold {N d : ℕ} (hN : 1 ≤ N) (p : SvChamberManifold N d hN)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    ⟪v, w⟫_ℝ =
      chamberMetric N d p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w) :=
  inner_withMetric_chamberOpen hN _ _ p v w

/-- Squared Riemannian norm on `SvChamberManifold N d hN` via `tangentSpaceCastModel`. -/
theorem norm_sq_svChamberManifold {N d : ℕ} (hN : 1 ≤ N) (p : SvChamberManifold N d hN)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    ‖v‖ ^ 2 =
      chamberMetric N d p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v) := by
  rw [← real_inner_self_eq_norm_sq, inner_svChamberManifold]

private lemma continuous_sum_finset {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `singularValues : Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ)` via Weyl's
perturbation bound. -/
theorem continuous_singularValues (d : ℕ) : Continuous (singularValues (d := d)) := by
  refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun A ↦ ?_
  let bound : Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun B ↦ Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (B r c - A r c) ^ 2)
  have hcont_b : Continuous bound := Real.continuous_sqrt.comp <|
    continuous_sum_finset Finset.univ fun r _ ↦ continuous_sum_finset Finset.univ fun c _ ↦ by
      have hEntry : Continuous (fun B : Matrix (Fin d) (Fin d) ℝ ↦ B r c) := by
        rw [show (fun B : Matrix (Fin d) (Fin d) ℝ ↦ B r c) = (matrixEntryCLM d r c) from
          funext fun B ↦ (matrixEntryCLM_apply d r c B).symm]
        exact (matrixEntryCLM d r c).continuous
      exact (hEntry.sub continuous_const).pow 2
  have hlim : ∀ s : ℝ, Tendsto (fun B ↦ singularValues A i + s * bound B)
      (𝓝 A) (𝓝 (singularValues A i)) := fun s ↦ by
    simpa [show bound A = 0 by simp [bound]] using
      (tendsto_const_nhds (x := singularValues A i)).add
        (tendsto_const_nhds.mul (hcont_b.tendsto A))
  have habs : ∀ B, |singularValues B i - singularValues A i| ≤ bound B := fun B ↦ by
    have hw := (Matrix.isFullSVD_canonicalFullSVD B).toOrderedThinSVD.abs_sub_le_frobenius
      (Matrix.isFullSVD_canonicalFullSVD A).toOrderedThinSVD (Fin.cast (min_self d).symm i)
    rw [Matrix.FullSVD.toThin_s, Matrix.FullSVD.toThin_s] at hw
    simpa only [singularValues_def, Function.comp_apply, Matrix.sub_apply] using hw
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim (-1))
    (by simpa using hlim 1) (fun B ↦ by linarith [(abs_le.mp (habs B)).1])
    (fun B ↦ by linarith [(abs_le.mp (habs B)).2])

private lemma isUnit_det_of_mem_orthogonalGroup {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) : IsUnit Q.det :=
  isUnit_iff_exists_inv.mpr ⟨Q.det, by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h⟩

private lemma isUnit_det_of_singularValues_pos {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hpos : ∀ i : Fin d, 0 < singularValues X i) : IsUnit X.det := by
  let D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  have hSigma : D.sigmaMatrix = Matrix.diagonal (singularValues X) := by
    ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact singularValues_eq_of_isFullSVD hD i
    · simp [hij, Fin.val_ne_of_ne hij]
  have hSdet : IsUnit D.sigmaMatrix.det := by
    rw [hSigma, Matrix.det_diagonal]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne')
  rw [show X = D.U * D.sigmaMatrix * D.Vᵀ by rw [hD.2.2.2.2, Matrix.FullSVD.eval_def],
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact ((isUnit_det_of_mem_orthogonalGroup hD.1).mul hSdet).mul
    (isUnit_det_of_mem_orthogonalGroup hD.2.1)

/-- The regular matrix locus `𝔐_reg = {X ∈ 𝕄_d : σ_1(X) > ⋯ > σ_d(X) > 0}`. -/
def regularMatricesSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {X | ∃ hX : IsUnit X.det, Matrix.nonsingInvUnit X hX ∈ regularMatrices d}

/-- Characterization of `regularMatricesSet d` via `singularValues X ∈ svChamberOpen d`. -/
theorem mem_regularMatricesSet_iff {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} :
    X ∈ regularMatricesSet d ↔ singularValues X ∈ svChamberOpen d :=
  ⟨fun ⟨_, hreg⟩ ↦ (mem_regularMatrices_iff.mp hreg),
   fun hσ ↦ ⟨isUnit_det_of_singularValues_pos (mem_svChamberOpen_iff.mp hσ).2,
     mem_regularMatrices_iff.mpr hσ⟩⟩

/-- Every regular matrix in `regularMatricesSet d` is invertible (`IsUnit X.det`). -/
theorem isUnit_det_of_mem_regularMatricesSet {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X ∈ regularMatricesSet d) : IsUnit X.det :=
  isUnit_det_of_singularValues_pos (mem_svChamberOpen_iff.mp (mem_regularMatricesSet_iff.mp hX)).2

/-- Openness of `regularMatricesSet d` in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem regularMatricesSet_isOpen (d : ℕ) : IsOpen (regularMatricesSet d) := by
  rw [show regularMatricesSet d = singularValues ⁻¹' svChamberOpen d by
    ext X; exact mem_regularMatricesSet_iff]
  exact (isOpen_svChamberOpen d).preimage (continuous_singularValues d)

/-- The open regular matrix submanifold `𝔐_reg` of `Matrix (Fin d) (Fin d) ℝ`. -/
def regularMatricesOpen (d : ℕ) : Opens (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨regularMatricesSet d, regularMatricesSet_isOpen d⟩

@[simp]
theorem mem_regularMatricesOpen_iff {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} :
    X ∈ regularMatricesOpen d ↔ X ∈ regularMatricesSet d := by rfl

private def regularToInvertible (d : ℕ) (X : regularMatricesOpen d) : invertibleMatricesOpen d :=
  ⟨X.1, mem_invertibleMatricesOpen_iff.mpr
    (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp X.2))⟩

private lemma contMDiff_regularToInvertible (d : ℕ) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) k
      (regularToInvertible d) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (invertibleMatricesOpen d)]
  exact contMDiff_subtype_val (U := regularMatricesOpen d)

private lemma mfderiv_regularToInvertible_apply (d : ℕ) (X : regularMatricesOpen d)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      (regularToInvertible d) X v = v := by
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply
    (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)) (J := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ))
    (U := invertibleMatricesOpen d) (f := regularToInvertible d) (x := X) v
  rw [show (Subtype.val : invertibleMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) ∘
      regularToInvertible d = (Subtype.val : regularMatricesOpen d → Matrix (Fin d) (Fin d) ℝ)
      from rfl, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h1
  exact h1.symm

private lemma mfderiv_regularToInvertible_injective (d : ℕ) (X : regularMatricesOpen d) :
    Function.Injective (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) (regularToInvertible d) X) := fun v w hvw ↦ by
  rwa [mfderiv_regularToInvertible_apply, mfderiv_regularToInvertible_apply] at hvw

/-- The `C^∞` DLN Riemannian metric `g^N` restricted to the open regular matrix locus
`regularMatricesOpen d` (`1 ≤ N`). -/
def regularDlnRiemannianMetric (N d : ℕ) (hN : 1 ≤ N) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ (Matrix (Fin d) (Fin d) ℝ)
      (fun X : regularMatricesOpen d ↦ TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :=
  (dlnRiemannianMetric N d hN).pullback (regularToInvertible d)
    (contMDiff_regularToInvertible d) (mfderiv_regularToInvertible_injective d)

@[simp]
theorem regularDlnRiemannianMetric_inner {N d : ℕ} (hN : 1 ≤ N) (X : regularMatricesOpen d)
    (v w : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    (regularDlnRiemannianMetric N d hN).inner X v w =
      dlnMetric N d
        (Matrix.nonsingInvUnit X.1
          (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp X.2)))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X w) := by
  rw [regularDlnRiemannianMetric,
    (dlnRiemannianMetric N d hN).pullback_inner (regularToInvertible d)
      (contMDiff_regularToInvertible d) (mfderiv_regularToInvertible_injective d) X v w,
    dlnRiemannianMetric_inner, mfderiv_regularToInvertible_apply,
    mfderiv_regularToInvertible_apply]; rfl

/-- The regular matrix Riemannian manifold `(𝔐_reg, g^N)` (`1 ≤ N`). -/
abbrev RegularMatricesManifold (N d : ℕ) (hN : 1 ≤ N) : Type :=
  TauCeti.WithMetric (regularDlnRiemannianMetric N d hN)

/-- Construct a point of `RegularMatricesManifold N d hN` from `X ∈ regularMatricesSet d`. -/
def toRegularMatricesManifold {N d : ℕ} (hN : 1 ≤ N) (X : Matrix (Fin d) (Fin d) ℝ)
    (hX : X ∈ regularMatricesSet d) : RegularMatricesManifold N d hN :=
  TauCeti.WithMetric.toWithMetric (regularDlnRiemannianMetric N d hN) ⟨X, hX⟩

@[simp]
theorem ofWithMetric_toRegularMatricesManifold {N d : ℕ} (hN : 1 ≤ N)
    (X : Matrix (Fin d) (Fin d) ℝ) (hX : X ∈ regularMatricesSet d) :
    (toRegularMatricesManifold hN X hX).ofWithMetric.1 = X := by rfl

/-- Riemannian inner product on `RegularMatricesManifold N d hN` via `tangentSpaceCastModel`. -/
theorem inner_regularMatricesManifold {N d : ℕ} (hN : 1 ≤ N)
    (p : RegularMatricesManifold N d hN)
    (v w : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p) :
    ⟪v, w⟫_ℝ =
      dlnMetric N d (Matrix.nonsingInvUnit p.ofWithMetric.1
        (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp p.ofWithMetric.2)))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p w) := by
  rw [TauCeti.WithMetric.inner_def, regularDlnRiemannianMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

/-- Squared Riemannian norm on `RegularMatricesManifold N d hN` via `tangentSpaceCastModel`. -/
theorem norm_sq_regularMatricesManifold {N d : ℕ} (hN : 1 ≤ N)
    (p : RegularMatricesManifold N d hN)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p) :
    ‖v‖ ^ 2 =
      dlnMetric N d (Matrix.nonsingInvUnit p.ofWithMetric.1
        (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp p.ofWithMetric.2)))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v) := by
  rw [← real_inner_self_eq_norm_sq, inner_regularMatricesManifold]

/-! ### 2. Kato First-Order Perturbation and `C^∞` Regularity on `𝔐_reg` -/

/-- Continuous linear functional `Z ↦ (Uᵀ * Z * V) k k` on `Matrix (Fin d) (Fin d) ℝ`. -/
def svdCoordCLM {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ∑ j : Fin d, ∑ i : Fin d, (U i k * V j k) • matrixEntryCLM d i j

@[simp]
theorem svdCoordCLM_apply {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) (k : Fin d)
    (Z : Matrix (Fin d) (Fin d) ℝ) :
    svdCoordCLM U V k Z = (Uᵀ * Z * V) k k := by
  simp only [svdCoordCLM, FunLike.coe_sum, Finset.sum_apply, smul_apply, matrixEntryCLM_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Vector-form expression `u_k ⬝ᵥ (Z *ᵥ v_k)` for `svdCoordCLM U V k Z`. -/
theorem svdCoordCLM_eq_dotProduct_mulVec {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) (k : Fin d)
    (Z : Matrix (Fin d) (Fin d) ℝ) :
    svdCoordCLM U V k Z = (fun i ↦ U i k) ⬝ᵥ (Z *ᵥ (fun j ↦ V j k)) := by
  rw [svdCoordCLM_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma castLE_cast_min_self {d : ℕ} (l : Fin d) {h : min d d ≤ d} :
    Fin.castLE h (Fin.cast (min_self d).symm l) = l := Fin.ext rfl

private lemma toThin_s_cast {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} {D : Matrix.FullSVD d d}
    (hD : D.IsFullSVD X) (l : Fin d) :
    D.toThin.s (Fin.cast (min_self d).symm l) = singularValues X l := by
  rw [Matrix.FullSVD.toThin_s]; exact singularValues_eq_of_isFullSVD hD l

private lemma isFullSVD_transpose_mul_self_mulVec_col_V {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X) (l : Fin d) :
    (Xᵀ * X) *ᵥ (fun j ↦ D.V j l) = (singularValues X l ^ 2) • (fun j ↦ D.V j l) := by
  have hl := hD.toOrderedThinSVD.1.transpose_mul_self_mulVec_col_V (Fin.cast (min_self d).symm l)
  simpa only [Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, id_eq, castLE_cast_min_self,
    toThin_s_cast hD l] using hl

private lemma isFullSVD_mulVec_col_V {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X) (l : Fin d) :
    X *ᵥ (fun j ↦ D.V j l) = singularValues X l • (fun i ↦ D.U i l) := by
  have hl := hD.toOrderedThinSVD.1.mulVec_col_V (Fin.cast (min_self d).symm l)
  simpa only [Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V, Matrix.submatrix_apply,
    id_eq, castLE_cast_min_self, toThin_s_cast hD l] using hl

private lemma isFullSVD_dotProduct_col_V {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X) (l : Fin d) :
    (fun j ↦ D.V j l) ⬝ᵥ (fun j ↦ D.V j l) = 1 := by
  have hn := hD.toOrderedThinSVD.1.dotProduct_col_V
    (Fin.cast (min_self d).symm l) (Fin.cast (min_self d).symm l)
  simpa only [Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, id_eq, castLE_cast_min_self,
    ↓reduceIte] using hn

private lemma dotProduct_transpose_mul_self_mulVec {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ)
    (u w : Fin d → ℝ) :
    u ⬝ᵥ ((Xᵀ * X) *ᵥ w) = ((Xᵀ * X) *ᵥ u) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    show (Xᵀ * X)ᵀ = Xᵀ * X by simp only [Matrix.transpose_mul, Matrix.transpose_transpose],
    dotProduct_comm]

private lemma mulVec_eq_zero_of_transpose_mulVec_eq_zero {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) {w : Fin d → ℝ} (hw : Vᵀ *ᵥ w = 0) : w = 0 := by
  rw [← Matrix.one_mulVec w, ← (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hV,
    ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]

private abbrev KatoDom (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℝ × ((Fin d → ℝ) × ℝ)

private def katoTransposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }

private def katoMulVecBilin (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (Matrix.mulVecLin A).toContinuousLinearMap,
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }

private def katoDotBilin (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := dotProduct u, map_add' := dotProduct_add u,
          map_smul' := fun c v ↦ by simp [dotProduct_smul] },
      map_add' := fun _ _ ↦ by ext; simp [add_dotProduct],
      map_smul' := fun _ _ ↦ by ext; simp [smul_dotProduct] }

private def katoMap (d : ℕ) (p : KatoDom d) : (Fin d → ℝ) × ℝ :=
  ((p.1ᵀ * p.1) *ᵥ p.2.1 - p.2.2 • p.2.1, p.2.1 ⬝ᵥ p.2.1 - 1)

private lemma contDiff_katoMap (d : ℕ) : ContDiff ℝ ∞ (katoMap d) := by
  have hX : ContDiff ℝ ∞ (fun p : KatoDom d ↦ p.1) := contDiff_fst
  have hXt : ContDiff ℝ ∞ (fun p : KatoDom d ↦ p.1ᵀ) := (katoTransposeCLM d).contDiff.comp hX
  have hw : ContDiff ℝ ∞ (fun p : KatoDom d ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hmu : ContDiff ℝ ∞ (fun p : KatoDom d ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  exact (((katoMulVecBilin d).isBoundedBilinearMap.contDiff.comp ((hXt.mul hX).prodMk hw)).sub
    (isBoundedBilinearMap_smul.contDiff.comp (hmu.prodMk hw))).prodMk
    (((katoDotBilin d).isBoundedBilinearMap.contDiff.comp (hw.prodMk hw)).sub contDiff_const)

private def katoFDeriv (d : ℕ) (X₀ : Matrix (Fin d) (Fin d) ℝ) (v₀ : Fin d → ℝ) (μ₀ : ℝ) :
    KatoDom d →L[ℝ] ((Fin d → ℝ) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦
        ((X₀ᵀ * q.1 + q.1ᵀ * X₀) *ᵥ v₀ + ((X₀ᵀ * X₀) *ᵥ q.2.1 - μ₀ • q.2.1 - q.2.2 • v₀),
         (2 : ℝ) * (v₀ ⬝ᵥ q.2.1))
      map_add' := fun ⟨X₁, w₁, μ₁⟩ ⟨X₂, w₂, μ₂⟩ ↦ by
        ext i <;> simp only [Prod.mk_add_mk, Matrix.transpose_add, Matrix.add_mul,
          Matrix.add_mulVec, Matrix.mulVec_add, smul_add, add_smul, Pi.add_apply, Pi.sub_apply,
          dotProduct_add, mul_add]
        ring
      map_smul' := fun c ⟨X₁, w₁, μ₁⟩ ↦ by
        ext i <;> simp only [Prod.smul_mk, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.transpose_smul, ← smul_add, Matrix.smul_mulVec, Matrix.mulVec_smul,
          smul_smul, mul_comm c μ₁, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
          dotProduct_smul] <;> ring }

private lemma hasFDerivAt_katoMap (d : ℕ) (X₀ : Matrix (Fin d) (Fin d) ℝ)
    (v₀ : Fin d → ℝ) (μ₀ : ℝ) :
    HasFDerivAt (katoMap d) (katoFDeriv d X₀ v₀ μ₀) (X₀, (v₀, μ₀)) := by
  let p₀ : KatoDom d := (X₀, (v₀, μ₀))
  have hX : HasFDerivAt (fun p : KatoDom d ↦ p.1) (ContinuousLinearMap.fst ℝ _ _) p₀ :=
    hasFDerivAt_fst
  have hXtX := (isBoundedBilinearMap_mul.hasFDerivAt (X₀ᵀ, X₀)).comp p₀
    (((katoTransposeCLM d).hasFDerivAt.comp p₀ hX).prodMk hX)
  have hw : HasFDerivAt (fun p : KatoDom d ↦ p.2.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) p₀ :=
    hasFDerivAt_fst.comp p₀ hasFDerivAt_snd
  have hmu : HasFDerivAt (fun p : KatoDom d ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) p₀ :=
    hasFDerivAt_snd.comp p₀ hasFDerivAt_snd
  have hmv := ((katoMulVecBilin d).isBoundedBilinearMap.hasFDerivAt (X₀ᵀ * X₀, v₀)).comp p₀
    (hXtX.prodMk hw)
  have hsm := (isBoundedBilinearMap_smul.hasFDerivAt (μ₀, v₀)).comp p₀ (hmu.prodMk hw)
  have hdt := ((katoDotBilin d).isBoundedBilinearMap.hasFDerivAt (v₀, v₀)).comp p₀ (hw.prodMk hw)
  refine ((hmv.sub hsm).prodMk (hdt.sub (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p₀))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨Z, δw, δμ⟩ ↦ Prod.ext ?_ ?_)
  · simp [IsBoundedBilinearMap.deriv_apply, katoMulVecBilin, katoTransposeCLM, katoFDeriv]
    abel
  · simp [IsBoundedBilinearMap.deriv_apply, katoDotBilin, katoFDeriv, dotProduct_comm δw v₀,
      two_mul]

private lemma isInvertible_katoFDeriv_inr {d : ℕ} {X₀ : Matrix (Fin d) (Fin d) ℝ}
    (hX₀ : X₀ ∈ regularMatricesSet d) {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X₀)
    (k : Fin d) :
    ((katoFDeriv d X₀ (fun j ↦ D.V j k) (singularValues X₀ k ^ 2)) ∘L
      ContinuousLinearMap.inr ℝ (Matrix (Fin d) (Fin d) ℝ) ((Fin d → ℝ) × ℝ)).IsInvertible := by
  let v₀ : Fin d → ℝ := fun j ↦ D.V j k
  let σ₀ := singularValues X₀
  let μ₀ := σ₀ k ^ 2
  let L₂ := (katoFDeriv d X₀ v₀ μ₀) ∘L
    ContinuousLinearMap.inr ℝ (Matrix (Fin d) (Fin d) ℝ) ((Fin d → ℝ) × ℝ)
  have hcham := mem_svChamberOpen_iff.mp (mem_regularMatricesSet_iff.mp hX₀)
  have hinj : Function.Injective L₂.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨δw, δμ⟩ hker
    rw [LinearMap.mem_ker] at hker; change L₂ (δw, δμ) = 0 at hker
    have h1 : (X₀ᵀ * X₀) *ᵥ δw - μ₀ • δw - δμ • v₀ = 0 := by
      simpa [L₂, katoFDeriv] using congrArg Prod.fst hker
    have h2 : v₀ ⬝ᵥ δw = 0 := by
      simpa [L₂, katoFDeriv] using congrArg Prod.snd hker
    have hdot_eig (l : Fin d) :
        (fun j ↦ D.V j l) ⬝ᵥ ((X₀ᵀ * X₀) *ᵥ δw) = (σ₀ l ^ 2) * ((fun j ↦ D.V j l) ⬝ᵥ δw) := by
      rw [dotProduct_transpose_mul_self_mulVec, isFullSVD_transpose_mul_self_mulVec_col_V hD l,
        smul_dotProduct, smul_eq_mul]
    have hδμ : δμ = 0 := by
      have hdot := congrArg (dotProduct v₀) h1
      rw [dotProduct_zero, dotProduct_sub, dotProduct_sub, hdot_eig k, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, h2, isFullSVD_dotProduct_col_V hD k] at hdot
      linarith
    have hδw_eig : (X₀ᵀ * X₀) *ᵥ δw = μ₀ • δw := by
      rw [hδμ, zero_smul, sub_zero] at h1; exact sub_eq_zero.mp h1
    have hV_zero : D.Vᵀ *ᵥ δw = 0 := by
      ext l; simp only [Pi.zero_apply]
      by_cases hlk : l = k
      · subst hlk; exact h2
      · have hdot := congrArg (dotProduct (fun j ↦ D.V j l)) hδw_eig
        rw [hdot_eig l, dotProduct_smul, smul_eq_mul] at hdot
        have hsq_ne : σ₀ l ^ 2 ≠ μ₀ := fun heq ↦
          hlk (hcham.1.injective ((sq_eq_sq₀ (hcham.2 l).le (hcham.2 k).le).mp heq))
        have hfac : (σ₀ l ^ 2 - μ₀) * ((fun j ↦ D.V j l) ⬝ᵥ δw) = 0 := by linarith
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hsq_ne)
    exact Prod.ext (mulVec_eq_zero_of_transpose_mulVec_eq_zero hD.2.1 hV_zero) hδμ
  exact ⟨(LinearEquiv.ofInjectiveEndo L₂.toLinearMap hinj).toContinuousLinearEquiv, rfl⟩

private lemma exists_implicit_sv_sq {d : ℕ} {X₀ : Matrix (Fin d) (Fin d) ℝ}
    (hX₀ : X₀ ∈ regularMatricesSet d) {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X₀)
    (k : Fin d) :
    ∃ ψ : Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) × ℝ,
      ContDiffAt ℝ ∞ ψ X₀ ∧ ψ X₀ = (fun j ↦ D.V j k, singularValues X₀ k ^ 2) ∧
      (∀ᶠ X in 𝓝 X₀, (Xᵀ * X) *ᵥ (ψ X).1 = (ψ X).2 • (ψ X).1 ∧
        (ψ X).1 ⬝ᵥ (ψ X).1 = 1 ∧ singularValues X k ^ 2 = (ψ X).2) := by
  let v₀ : Fin d → ℝ := fun j ↦ D.V j k
  let σ₀ := singularValues X₀
  let p₀ : KatoDom d := (X₀, (v₀, σ₀ k ^ 2))
  have hcham := mem_svChamberOpen_iff.mp (mem_regularMatricesSet_iff.mp hX₀)
  have cdf : ContDiffAt ℝ ∞ (katoMap d) p₀ := (contDiff_katoMap d).contDiffAt
  have if₂ : (fderiv ℝ (katoMap d) p₀ ∘L
      ContinuousLinearMap.inr ℝ (Matrix (Fin d) (Fin d) ℝ) ((Fin d → ℝ) × ℝ)).IsInvertible := by
    rw [(hasFDerivAt_katoMap d X₀ v₀ (σ₀ k ^ 2)).fderiv]
    exact isInvertible_katoFDeriv_inr hX₀ hD k
  let ψ := cdf.implicitFunction (by simp) if₂
  have hψ_self : ψ X₀ = (v₀, σ₀ k ^ 2) := cdf.implicitFunction_apply_self (by simp) if₂
  have hp₀_val : katoMap d p₀ = (0, 0) :=
    Prod.ext (sub_eq_zero.mpr (isFullSVD_transpose_mul_self_mulVec_col_V hD k))
      (sub_eq_zero.mpr (isFullSVD_dotProduct_col_V hD k))
  have hψ_cont_mu : ContinuousAt (fun X ↦ (ψ X).2) X₀ :=
    continuous_snd.continuousAt.comp (cdf.contDiffAt_implicitFunction (by simp) if₂).continuousAt
  have hsep_all : ∀ᶠ X in 𝓝 X₀, ∀ j : Fin d, j ≠ k → (ψ X).2 ≠ singularValues X j ^ 2 := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    by_cases hjk : j = k
    · subst hjk; exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h rfl)
    · have hne0 : (fun X ↦ (ψ X).2 - singularValues X j ^ 2) X₀ ≠ 0 := by
        dsimp only; rw [hψ_self]
        exact sub_ne_zero.mpr fun heq ↦
          hjk (hcham.1.injective ((sq_eq_sq₀ (hcham.2 k).le (hcham.2 j).le).mp heq).symm)
      exact ((hψ_cont_mu.sub (((continuous_apply j).comp
        (continuous_singularValues d)).pow 2).continuousAt).eventually_ne hne0).mono
        fun _ h _ ↦ sub_ne_zero.mp h
  refine ⟨ψ, cdf.contDiffAt_implicitFunction (by simp) if₂, hψ_self, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction (by simp) if₂, hsep_all] with X hFX hsepX
  rw [hp₀_val] at hFX
  have heigX : (Xᵀ * X) *ᵥ (ψ X).1 = (ψ X).2 • (ψ X).1 := sub_eq_zero.mp (congrArg Prod.fst hFX)
  have hnormX : (ψ X).1 ⬝ᵥ (ψ X).1 = 1 := sub_eq_zero.mp (congrArg Prod.snd hFX)
  refine ⟨heigX, hnormX, ?_⟩
  let DX := Matrix.canonicalFullSVD X
  have hDX : DX.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, (DX.Vᵀ *ᵥ (ψ X).1) j ≠ 0 := Function.ne_iff.mp fun h0 ↦
    (fun h ↦ by simp [h] at hnormX) (mulVec_eq_zero_of_transpose_mulVec_eq_zero hDX.2.1 h0)
  have hdot := congrArg (dotProduct (fun r ↦ DX.V r j₀)) heigX
  rw [dotProduct_transpose_mul_self_mulVec, isFullSVD_transpose_mul_self_mulVec_col_V hDX j₀,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  have hmu_eq : (ψ X).2 = singularValues X j₀ ^ 2 := mul_right_cancel₀ hj₀ hdot.symm
  rw [hmu_eq, show j₀ = k by by_contra hne; exact hsepX j₀ hne hmu_eq]

/-- Pointwise `C^∞` smoothness of the `k`-th ordered singular value at any
`X₀ ∈ regularMatricesSet d`. -/
theorem contDiffAt_singularValues_coord {d : ℕ} {X₀ : Matrix (Fin d) (Fin d) ℝ}
    (hX₀ : X₀ ∈ regularMatricesSet d) (k : Fin d) :
    ContDiffAt ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ singularValues X k) X₀ := by
  obtain ⟨ψ, hψ_cont, hψ_self, hψ_ev⟩ :=
    exists_implicit_sv_sq hX₀ (Matrix.isFullSVD_canonicalFullSVD X₀) k
  have hpos : 0 < singularValues X₀ k :=
    (mem_svChamberOpen_iff.mp (mem_regularMatricesSet_iff.mp hX₀)).2 k
  have hmu_pos : (ψ X₀).2 ≠ 0 := by rw [hψ_self]; exact (sq_pos_of_pos hpos).ne'
  refine ((Real.contDiffAt_sqrt hmu_pos).comp X₀
    (contDiffAt_snd.comp X₀ hψ_cont)).congr_of_eventuallyEq ?_
  filter_upwards [hψ_ev] with X ⟨_, _, hsq⟩
  dsimp only [Function.comp_apply]; rw [← hsq, Real.sqrt_sq (singularValues_nonneg X k)]

/-- Global `C^∞` smoothness of `singularValues` on `regularMatricesSet d`. -/
theorem contDiffOn_singularValues (d : ℕ) :
    ContDiffOn ℝ ∞ (singularValues (d := d)) (regularMatricesSet d) :=
  contDiffOn_pi.mpr fun k _ hX ↦ (contDiffAt_singularValues_coord hX k).contDiffWithinAt

/-- Kato's first-order perturbation formula for simple singular values: at
`X ∈ regularMatricesSet d` with any full SVD `D`, `dσ_k(X)[Z] = (D.Uᵀ * Z * D.V) k k`. -/
theorem hasFDerivAt_singularValues_coord {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X ∈ regularMatricesSet d) {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X)
    (k : Fin d) :
    HasFDerivAt (fun Y : Matrix (Fin d) (Fin d) ℝ ↦ singularValues Y k)
      (svdCoordCLM D.U D.V k) X := by
  let u₀ : Fin d → ℝ := fun i ↦ D.U i k
  let v₀ : Fin d → ℝ := fun j ↦ D.V j k
  let σ₀ := singularValues X
  let μ₀ := σ₀ k ^ 2
  obtain ⟨ψ, hψ_cont, hψ_self, hψ_ev⟩ := exists_implicit_sv_sq hX hD k
  have hpos : 0 < σ₀ k := (mem_svChamberOpen_iff.mp (mem_regularMatricesSet_iff.mp hX)).2 k
  have hψ_diff : DifferentiableAt ℝ ψ X := hψ_cont.differentiableAt (by simp)
  have hk := hasFDerivAt_katoMap d X v₀ μ₀
  rw [show (X, (v₀, μ₀)) = (X, ψ X) from Prod.ext rfl hψ_self.symm] at hk
  have hcomp :
      HasFDerivAt (fun Y ↦ katoMap d (Y, ψ Y))
        ((katoFDeriv d X v₀ μ₀).comp
          ((ContinuousLinearMap.id ℝ (Matrix (Fin d) (Fin d) ℝ)).prod (fderiv ℝ ψ X))) X :=
    (hk.comp X ((hasFDerivAt_id X).prodMk hψ_diff.hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hzero : HasFDerivAt (fun Y ↦ katoMap d (Y, ψ Y)) 0 X :=
    (hasFDerivAt_const (𝕜 := ℝ) ((0 : Fin d → ℝ), (0 : ℝ)) X).congr_of_eventuallyEq
      (hψ_ev.mono fun Y ⟨heigY, hnormY, _⟩ ↦
        Prod.ext (sub_eq_zero.mpr heigY) (sub_eq_zero.mpr hnormY))
  have hderiv_eq := hcomp.unique hzero
  have hmul_V : X *ᵥ v₀ = σ₀ k • u₀ := isFullSVD_mulVec_col_V hD k
  have hmu_deriv (Z : Matrix (Fin d) (Fin d) ℝ) :
      fderiv ℝ (fun Y ↦ (ψ Y).2) X Z = 2 * σ₀ k * (u₀ ⬝ᵥ (Z *ᵥ v₀)) := by
    have hZ := congrArg (fun L ↦ (L Z).1) hderiv_eq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, Prod.fst_zero, katoFDeriv,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] at hZ
    have hdot := congrArg (dotProduct v₀) hZ
    rw [dotProduct_zero, dotProduct_add, dotProduct_sub, dotProduct_sub] at hdot
    have hterm1 : v₀ ⬝ᵥ ((Xᵀ * Z + Zᵀ * X) *ᵥ v₀) = 2 * σ₀ k * (u₀ ⬝ᵥ (Z *ᵥ v₀)) := by
      have h1 : v₀ ⬝ᵥ ((Xᵀ * Z) *ᵥ v₀) = σ₀ k * (u₀ ⬝ᵥ (Z *ᵥ v₀)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hmul_V,
          smul_dotProduct, smul_eq_mul]
      have h2 : v₀ ⬝ᵥ ((Zᵀ * X) *ᵥ v₀) = σ₀ k * (u₀ ⬝ᵥ (Z *ᵥ v₀)) := by
        rw [← Matrix.mulVec_mulVec, hmul_V, Matrix.mulVec_smul, dotProduct_smul,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm _ u₀, smul_eq_mul]
      rw [Matrix.add_mulVec, dotProduct_add, h1, h2]; ring
    have hterm2 : v₀ ⬝ᵥ ((Xᵀ * X) *ᵥ (fderiv ℝ ψ X Z).1) = μ₀ * (v₀ ⬝ᵥ (fderiv ℝ ψ X Z).1) := by
      rw [dotProduct_transpose_mul_self_mulVec, isFullSVD_transpose_mul_self_mulVec_col_V hD k,
        smul_dotProduct, smul_eq_mul]
    rw [hterm1, hterm2, dotProduct_smul, dotProduct_smul, isFullSVD_dotProduct_col_V hD k,
      smul_eq_mul, smul_eq_mul, mul_one] at hdot
    have hsnd := (hasFDerivAt_snd (𝕜 := ℝ) (p := ψ X)).comp X hψ_diff.hasFDerivAt
    have h2 : fderiv ℝ (fun Y ↦ (ψ Y).2) X Z = ((fderiv ℝ ψ X) Z).2 := by
      rw [show (fun Y ↦ (ψ Y).2) = Prod.snd ∘ ψ from rfl, hsnd.fderiv]; rfl
    rw [h2]
    linarith
  have hmu_pos : (ψ X).2 ≠ 0 := by rw [hψ_self]; exact (sq_pos_of_pos hpos).ne'
  have hsqrt : HasFDerivAt (fun Y ↦ Real.sqrt (ψ Y).2)
      ((1 / (2 * Real.sqrt (ψ X).2)) • fderiv ℝ (fun Y ↦ (ψ Y).2) X) X :=
    (Real.hasDerivAt_sqrt hmu_pos).comp_hasFDerivAt X
      (differentiableAt_snd.comp X hψ_diff).hasFDerivAt
  refine (hsqrt.congr_of_eventuallyEq (hψ_ev.mono fun Y ⟨_, _, hsq⟩ ↦ by
    dsimp only; rw [← hsq, Real.sqrt_sq (singularValues_nonneg Y k)])).congr_fderiv ?_
  ext Z; simp only [smul_apply, smul_eq_mul]
  rw [hmu_deriv Z, svdCoordCLM_eq_dotProduct_mulVec, hψ_self, Real.sqrt_sq hpos.le]
  dsimp only [u₀, v₀]; field_simp [hpos.ne']

/-- Full Fréchet derivative of `singularValues` on `regularMatricesSet d`. -/
theorem hasFDerivAt_singularValues {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X ∈ regularMatricesSet d) {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X) :
    HasFDerivAt (singularValues (d := d))
      (ContinuousLinearMap.pi fun k : Fin d ↦ svdCoordCLM D.U D.V k) X :=
  hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_singularValues_coord hX hD k

/-! ### 3. Horizontal/Vertical Splitting and Chamber Riemannian Submersion (Lemma 2.3) -/

/-- Horizontal SVD subspace `ℋ_X = span {u_k v_kᵀ}_{k=1}^d` associated with a full SVD `D`. -/
def svdHorizontalSubspace {d : ℕ} (D : Matrix.FullSVD d d) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin d ↦ svdBasisElem D k k)

/-- Definitional expansion of `svdHorizontalSubspace`. -/
theorem svdHorizontalSubspace_def {d : ℕ} (D : Matrix.FullSVD d d) :
    svdHorizontalSubspace D =
      Submodule.span ℝ (Set.range fun k : Fin d ↦ svdBasisElem D k k) := by rfl

/-- Vertical SVD subspace `𝒱_X = span {u_k v_lᵀ : k ≠ l}` associated with a full SVD `D`. -/
def svdVerticalSubspace {d : ℕ} (D : Matrix.FullSVD d d) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  Submodule.span ℝ {M | ∃ k l : Fin d, k ≠ l ∧ M = svdBasisElem D k l}

/-- Definitional expansion of `svdVerticalSubspace`. -/
theorem svdVerticalSubspace_def {d : ℕ} (D : Matrix.FullSVD d d) :
    svdVerticalSubspace D =
      Submodule.span ℝ {M | ∃ k l : Fin d, k ≠ l ∧ M = svdBasisElem D k l} := by rfl

/-- Each diagonal basis element `svdBasisElem D k k` belongs to `svdHorizontalSubspace D`. -/
theorem svdBasisElem_mem_svdHorizontalSubspace {d : ℕ} (D : Matrix.FullSVD d d) (k : Fin d) :
    svdBasisElem D k k ∈ svdHorizontalSubspace D :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Each off-diagonal basis element `svdBasisElem D k l` (`k ≠ l`) belongs to
`svdVerticalSubspace D`. -/
theorem svdBasisElem_mem_svdVerticalSubspace {d : ℕ} (D : Matrix.FullSVD d d)
    {k l : Fin d} (hkl : k ≠ l) :
    svdBasisElem D k l ∈ svdVerticalSubspace D :=
  Submodule.subset_span ⟨k, l, hkl, rfl⟩

private lemma transpose_mul_svdBasisElem_mul {d : ℕ} {D : Matrix.FullSVD d d}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a b k l : Fin d) :
    (D.Uᵀ * svdBasisElem D a b * D.V) k l = if a = k ∧ b = l then 1 else 0 := by
  have hmul : D.Uᵀ * (D.U * Matrix.single a b (1 : ℝ) * D.Vᵀ) * D.V = Matrix.single a b 1 := by
    calc D.Uᵀ * (D.U * Matrix.single a b (1 : ℝ) * D.Vᵀ) * D.V
        = (D.Uᵀ * D.U) * Matrix.single a b 1 * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.single a b 1 := by
        rw [(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU,
          (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV, Matrix.one_mul, Matrix.mul_one]
  rw [svdBasisElem_eq_mul_single, hmul, Matrix.single_apply]

private def svdZeroEntrySubmodule {d : ℕ} (D : Matrix.FullSVD d d) (P : Fin d → Fin d → Prop) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {M | ∀ k l, P k l → (D.Uᵀ * M * D.V) k l = 0}
  zero_mem' _ _ _ := by simp
  add_mem' hA hB k l h := by simp [Matrix.mul_add, Matrix.add_mul, hA k l h, hB k l h]
  smul_mem' c M hM k l h := by simp [hM k l h]

/-- Coordinate characterization of `svdHorizontalSubspace D`: vanishing of off-diagonal entries
`(D.Uᵀ * Z * D.V) k l` for `k ≠ l`. -/
theorem mem_svdHorizontalSubspace_iff {d : ℕ} {D : Matrix.FullSVD d d}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    Z ∈ svdHorizontalSubspace D ↔ ∀ k l : Fin d, k ≠ l → (D.Uᵀ * Z * D.V) k l = 0 := by
  constructor
  · intro hZ
    have hle : svdHorizontalSubspace D ≤ svdZeroEntrySubmodule D (· ≠ ·) := by
      rw [svdHorizontalSubspace_def, Submodule.span_le]
      rintro _ ⟨a, rfl⟩ k l hkl
      change (D.Uᵀ * svdBasisElem D a a * D.V) k l = 0
      rw [transpose_mul_svdBasisElem_mul hU hV]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hkl (h.1.symm.trans h.2))
    exact hle hZ
  · intro hZ
    rw [eq_sum_svdBasisElem hU hV Z]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by rw [hZ k l hlk.symm, zero_smul])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
    exact Submodule.smul_mem _ _ (svdBasisElem_mem_svdHorizontalSubspace D k)

/-- Coordinate characterization of `svdVerticalSubspace D`: vanishing of diagonal entries
`(D.Uᵀ * Z * D.V) k k`. -/
theorem mem_svdVerticalSubspace_iff {d : ℕ} {D : Matrix.FullSVD d d}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    Z ∈ svdVerticalSubspace D ↔ ∀ k : Fin d, (D.Uᵀ * Z * D.V) k k = 0 := by
  constructor
  · intro hZ
    have hle : svdVerticalSubspace D ≤ svdZeroEntrySubmodule D (· = ·) := by
      rw [svdVerticalSubspace_def, Submodule.span_le]
      rintro _ ⟨a, b, hab, rfl⟩ k l rfl
      rw [transpose_mul_svdBasisElem_mul hU hV]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hab (h.1.trans h.2.symm))
    exact fun k ↦ hle hZ k k rfl
  · intro hZ
    rw [eq_sum_svdBasisElem hU hV Z]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦ ?_
    by_cases hkl : k = l
    · subst hkl; rw [hZ k, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (svdBasisElem_mem_svdVerticalSubspace D hkl)

/-- Sign-invariance of rank-one diagonal SVD components `svdBasisElem D k k` on
`regularMatricesSet d`: any two full SVDs of a regular matrix `X` yield identical `u_k v_kᵀ`. -/
theorem svdBasisElem_diag_eq_of_isFullSVD {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X ∈ regularMatricesSet d) {D₁ D₂ : Matrix.FullSVD d d}
    (h₁ : D₁.IsFullSVD X) (h₂ : D₂.IsFullSVD X) (k : Fin d) :
    svdBasisElem D₁ k k = svdBasisElem D₂ k k := by
  have hcham := mem_svChamberOpen_iff.mp (mem_regularMatricesSet_iff.mp hX)
  have hs1 : ∀ i : Fin (min d d), D₁.toThin.s i = singularValues X (Fin.cast (min_self d) i) := by
    intro i
    nth_rw 1 [← show Fin.cast (min_self d).symm (Fin.cast (min_self d) i) = i from Fin.ext rfl]
    exact toThin_s_cast h₁ _
  have hstrict1 : StrictAnti D₁.toThin.s := fun i j hij ↦ by rw [hs1 i, hs1 j]; exact hcham.1 hij
  have hvec := h₁.toOrderedThinSVD.vecMulVec_col_eq_of_strictAnti h₂.toOrderedThinSVD hstrict1
    (Fin.cast (min_self d).symm k) (by rw [toThin_s_cast h₁ k]; exact hcham.2 k)
  simpa only [svdBasisElem_def, Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V,
    Matrix.submatrix_apply, id_eq, castLE_cast_min_self] using hvec.symm

/-- Choice-independence of `svdHorizontalSubspace` across all full SVDs of
`X ∈ regularMatricesSet d`. -/
theorem svdHorizontalSubspace_eq_of_isFullSVD {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X ∈ regularMatricesSet d) {D₁ D₂ : Matrix.FullSVD d d}
    (h₁ : D₁.IsFullSVD X) (h₂ : D₂.IsFullSVD X) :
    svdHorizontalSubspace D₁ = svdHorizontalSubspace D₂ := by
  simp_rw [svdHorizontalSubspace_def, svdBasisElem_diag_eq_of_isFullSVD hX h₁ h₂]

/-- Choice-independence of `svdVerticalSubspace` across all full SVDs of
`X ∈ regularMatricesSet d`. -/
theorem svdVerticalSubspace_eq_of_isFullSVD {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X ∈ regularMatricesSet d) {D₁ D₂ : Matrix.FullSVD d d}
    (h₁ : D₁.IsFullSVD X) (h₂ : D₂.IsFullSVD X) :
    svdVerticalSubspace D₁ = svdVerticalSubspace D₂ := by
  ext Z
  rw [mem_svdVerticalSubspace_iff h₁.1 h₁.2.1, mem_svdVerticalSubspace_iff h₂.1 h₂.2.1]
  refine forall_congr' fun k ↦ ?_
  have hcoord : (D₁.Uᵀ * Z * D₁.V) k k = (D₂.Uᵀ * Z * D₂.V) k k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij := congrFun (congrFun (svdBasisElem_diag_eq_of_isFullSVD hX h₁ h₂ k) i) j
    simp only [svdBasisElem_def, Matrix.vecMulVec_apply] at hij
    calc D₁.U i k * Z i j * D₁.V j k = (D₁.U i k * D₁.V j k) * Z i j := by ring
      _ = (D₂.U i k * D₂.V j k) * Z i j := by rw [hij]
      _ = D₂.U i k * Z i j * D₂.V j k := by ring
  rw [hcoord]

/-- Direct-sum complementarity `𝕄_d = ℋ_X ⊕ 𝒱_X` for any orthogonal SVD frame `D`. -/
theorem isCompl_svdHorizontal_svdVertical {d : ℕ} {D : Matrix.FullSVD d d}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IsCompl (svdHorizontalSubspace D) (svdVerticalSubspace D) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro Z hZ
    rcases Submodule.mem_inf.mp hZ with ⟨hH, hV'⟩
    rw [mem_svdHorizontalSubspace_iff hU hV] at hH
    rw [mem_svdVerticalSubspace_iff hU hV] at hV'
    rw [eq_sum_svdBasisElem hU hV Z]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hkl : k = l
    · subst hkl; rw [hV' k, zero_smul]
    · rw [hH k l hkl, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro Z _
    let ZH := ∑ k : Fin d, (D.Uᵀ * Z * D.V) k k • svdBasisElem D k k
    let ZV := ∑ k : Fin d, ∑ l ∈ Finset.univ.erase k, (D.Uᵀ * Z * D.V) k l • svdBasisElem D k l
    have hsum : ZH + ZV = Z := by
      conv_rhs => rw [eq_sum_svdBasisElem hU hV Z]
      dsimp only [ZH, ZV]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    rw [← hsum]
    exact Submodule.add_mem_sup
      (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (svdBasisElem_mem_svdHorizontalSubspace D k))
      (Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l hl ↦
        Submodule.smul_mem _ _ (svdBasisElem_mem_svdVerticalSubspace D
          (Finset.ne_of_mem_erase hl).symm))

/-- `g^N_X`-orthogonality of `svdHorizontalSubspace D` and `svdVerticalSubspace D`. -/
theorem dlnMetric_eq_zero_of_mem_horizontal_vertical {N d : ℕ} (hN : 1 ≤ N)
    {X : GL (Fin d) ℝ} {D : Matrix.FullSVD d d}
    (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ))
    {ZH ZV : Matrix (Fin d) (Fin d) ℝ}
    (hZH : ZH ∈ svdHorizontalSubspace D) (hZV : ZV ∈ svdVerticalSubspace D) :
    dlnMetric N d X ZH ZV = 0 := by
  have hH := (mem_svdHorizontalSubspace_iff hD.1 hD.2.1 ZH).mp hZH
  have hV := (mem_svdVerticalSubspace_iff hD.1 hD.2.1 ZV).mp hZV
  rw [dlnMetric_svd_eq_of_isFullSVD hN hD ZH ZV]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hkl : k = l
  · subst hkl; rw [hV k, mul_zero]
  · rw [hH k l hkl, mul_zero, zero_mul]

/-- The ordered singular-value map `σ : (𝔐_reg, g^N) → (𝒮_d^∘, g^N_σ)` on the regular matrix
manifold (`1 ≤ N`). -/
def regularSingularValuesMap (N d : ℕ) (hN : 1 ≤ N) (X : RegularMatricesManifold N d hN) :
    SvChamberManifold N d hN :=
  TauCeti.WithMetric.toWithMetric (svChamberRiemannianMetric N d hN)
    ⟨singularValues X.ofWithMetric.1,
      mem_regularMatricesSet_iff.mp (mem_regularMatricesOpen_iff.mp X.ofWithMetric.2)⟩

@[simp]
theorem ofWithMetric_regularSingularValuesMap {N d : ℕ} (hN : 1 ≤ N)
    (X : RegularMatricesManifold N d hN) :
    (regularSingularValuesMap N d hN X).ofWithMetric.1 = singularValues X.ofWithMetric.1 := by rfl

/-- `C^∞` smoothness of `regularSingularValuesMap N d hN`. -/
theorem contMDiff_regularSingularValuesMap (N d : ℕ) (hN : 1 ≤ N) :
    ContMDiff 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ) ∞
      (regularSingularValuesMap N d hN) := by
  refine TauCeti.WithMetric.contMDiff_toWithMetric.comp ?_
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (svChamberOpenManifold d)]
  intro X
  have hsv : ContMDiffAt 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ) ∞
      (singularValues (d := d)) X.ofWithMetric.1 :=
    ((contDiffOn_singularValues d).contDiffAt ((regularMatricesSet_isOpen d).mem_nhds
      (mem_regularMatricesOpen_iff.mp X.ofWithMetric.2))).contMDiffAt
  have hdom : ContMDiffAt 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞
      ((Subtype.val : regularMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) ∘
        TauCeti.WithMetric.ofWithMetric) X :=
    ((contMDiff_subtype_val (n := ∞) (U := regularMatricesOpen d)).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric).contMDiffAt
  exact hsv.comp (f := (Subtype.val : regularMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) ∘
    TauCeti.WithMetric.ofWithMetric) X hdom

/-- Differential of `regularSingularValuesMap N d hN` read in model coordinates via any full SVD
`D` of `X`. -/
theorem tangentSpaceCastModel_mfderiv_regularSingularValuesMap {N d : ℕ} (hN : 1 ≤ N)
    (X : RegularMatricesManifold N d hN) {D : Matrix.FullSVD d d}
    (hD : D.IsFullSVD X.ofWithMetric.1)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) (k : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesMap N d hN X)
      (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
        (regularSingularValuesMap N d hN) X v) k =
      (D.Uᵀ * tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v * D.V) k k := by
  let φAmb : RegularMatricesManifold N d hN → (Fin d → ℝ) :=
    singularValues ∘ (Subtype.val : regularMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) ∘
      TauCeti.WithMetric.ofWithMetric
  have hf_diff := (contMDiff_regularSingularValuesMap N d hN X).mdifferentiableAt (by simp)
  have h_of := (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric
    (regularSingularValuesMap N d hN X)).mdifferentiableAt
  have h_sub := (contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)
    (U := svChamberOpenManifold d)
    (regularSingularValuesMap N d hN X).ofWithMetric).mdifferentiableAt (by simp)
  have hlhs : mvfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) φAmb X v =
      tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesMap N d hN X)
        (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
          (regularSingularValuesMap N d hN) X v) := by
    rw [show φAmb = (Subtype.val : svChamberOpenManifold d → (Fin d → ℝ)) ∘
        TauCeti.WithMetric.ofWithMetric ∘ regularSingularValuesMap N d hN from rfl,
      mvfderiv, mfderiv_comp X h_sub (h_of.comp X hf_diff), mfderiv_comp X h_of hf_diff]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.mfderiv_subtype_val, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      NormedSpace.fromTangentSpace_apply]
    exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, Fin d → ℝ))
      (regularSingularValuesMap N d hN X).ofWithMetric _
  have hX_reg := mem_regularMatricesOpen_iff.mp X.ofWithMetric.2
  have hsub_diff := (contMDiff_subtype_val (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)) (n := ∞)
    (U := regularMatricesOpen d) X.ofWithMetric).mdifferentiableAt (by simp)
  have hrhs : mvfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) φAmb X v =
      (ContinuousLinearMap.pi fun j : Fin d ↦ svdCoordCLM D.U D.V j)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v) := by
    change mvfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      ((singularValues ∘ (Subtype.val : regularMatricesOpen d → Matrix (Fin d) (Fin d) ℝ)) ∘
        TauCeti.WithMetric.ofWithMetric) X v = _
    rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt
        (hasFDerivAt_singularValues hX_reg hD).differentiableAt hsub_diff,
      (hasFDerivAt_singularValues hX_reg hD).fderiv,
      TauCeti.Manifold.mvfderiv_subtype_val_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; rfl
  simpa only [ContinuousLinearMap.pi_apply, svdCoordCLM_apply] using
    congrFun (hlhs.symm.trans hrhs) k

/-- Kernel characterization: `v ∈ ker(dσ_X)` iff `v` lies in `svdVerticalSubspace D`. -/
theorem ker_mfderiv_regularSingularValuesMap_iff {N d : ℕ} (hN : 1 ≤ N)
    (X : RegularMatricesManifold N d hN) {D : Matrix.FullSVD d d}
    (hD : D.IsFullSVD X.ofWithMetric.1)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    v ∈ (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesMap N d hN) X).ker ↔
      tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v ∈ svdVerticalSubspace D := by
  let L := mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
    (regularSingularValuesMap N d hN) X
  change v ∈ L.ker ↔ _
  rw [mem_svdVerticalSubspace_iff hD.1 hD.2.1]
  refine ⟨fun hv k ↦ ?_, fun hvert ↦ ?_⟩
  · have hv0 : L v = 0 := LinearMap.mem_ker.mp hv
    rw [← tangentSpaceCastModel_mfderiv_regularSingularValuesMap hN X hD v k]
    change tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesMap N d hN X) (L v) k = 0
    rw [hv0, map_zero, Pi.zero_apply]
  · rw [LinearMap.mem_ker]
    apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesMap N d hN X)).injective
    rw [map_zero]; ext k
    exact (tangentSpaceCastModel_mfderiv_regularSingularValuesMap hN X hD v k).trans (hvert k)

private lemma transpose_mul_diagProj_mul {d : ℕ} {D : Matrix.FullSVD d d}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c : Fin d → ℝ) (k : Fin d) :
    (D.Uᵀ * (∑ a : Fin d, c a • svdBasisElem D a a) * D.V) k k = c k := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_eq_single k]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      transpose_mul_svdBasisElem_mul hU hV]; simp
  · intro b _ hbk
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      transpose_mul_svdBasisElem_mul hU hV,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hbk h.1)), smul_zero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Horizontal space characterization: `v ∈ ker(dσ_X)ᗮ` iff `v` lies in `svdHorizontalSubspace D`.
-/
theorem orthogonal_ker_mfderiv_regularSingularValuesMap_iff {N d : ℕ} (hN : 1 ≤ N)
    (X : RegularMatricesManifold N d hN) {D : Matrix.FullSVD d d}
    (hD : D.IsFullSVD X.ofWithMetric.1)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    v ∈ (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesMap N d hN) X).kerᗮ ↔
      tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v ∈ svdHorizontalSubspace D := by
  let L := mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
    (regularSingularValuesMap N d hN) X
  let e := tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X
  let Xgl := Matrix.nonsingInvUnit X.ofWithMetric.1
    (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp X.ofWithMetric.2))
  refine ⟨fun hv ↦ ?_, fun hH ↦ ?_⟩
  · let ZH := ∑ k : Fin d, (D.Uᵀ * e v * D.V) k k • svdBasisElem D k k
    let ZV := e v - ZH
    have hZH : ZH ∈ svdHorizontalSubspace D :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (svdBasisElem_mem_svdHorizontalSubspace D k)
    have hZV : ZV ∈ svdVerticalSubspace D := by
      rw [mem_svdVerticalSubspace_iff hD.1 hD.2.1]; intro k; dsimp only [ZV, ZH]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
        transpose_mul_diagProj_mul hD.1 hD.2.1 (fun a ↦ (D.Uᵀ * e v * D.V) a a) k, sub_self]
    have huV_ker : e.symm ZV ∈ L.ker := by
      rw [ker_mfderiv_regularSingularValuesMap_iff hN X hD]
      simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using hZV
    have hmetric0 : dlnMetric N d Xgl ZV ZV = 0 := by
      have h0 : ⟪e.symm ZV, v⟫_ℝ = 0 := (L.ker.mem_orthogonal v).mp hv (e.symm ZV) huV_ker
      rw [inner_regularMatricesManifold hN X (e.symm ZV) v,
        ContinuousLinearEquiv.apply_symm_apply] at h0
      change dlnMetric N d Xgl ZV (e v) = 0 at h0
      rwa [show e v = ZH + ZV by simp [ZV], dlnMetric_def, map_add, Matrix.mul_add,
        Matrix.trace_add, ← dlnMetric_def, ← dlnMetric_def, dlnMetric_symm N d Xgl ZV ZH,
        dlnMetric_eq_zero_of_mem_horizontal_vertical hN hD hZH hZV, zero_add] at h0
    have hZV0 : ZV = 0 := by by_contra hne; exact (dlnMetric_pos hN Xgl hne).ne' hmetric0
    rwa [sub_eq_zero.mp hZV0]
  · rw [L.ker.mem_orthogonal]; intro u hu
    rw [inner_regularMatricesManifold hN X u v, dlnMetric_symm]
    exact dlnMetric_eq_zero_of_mem_horizontal_vertical hN hD hH
      ((ker_mfderiv_regularSingularValuesMap_iff hN X hD u).mp hu)

/-- **Lemma 2.3** (`\label{lem:SV-submersion}`): For `1 ≤ N`, the ordered singular-value map
`σ : (𝔐_reg, g^N) → (𝒮_d^∘, g^N_σ)` (`regularSingularValuesMap N d hN`) is a `C^∞` Riemannian
submersion. -/
theorem isRiemannianSubmersion_regularSingularValuesMap (N d : ℕ) (hN : 1 ≤ N) :
    TauCeti.IsRiemannianSubmersion 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesMap N d hN) := by
  have hsurj : ∀ X : RegularMatricesManifold N d hN,
      Function.Surjective (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
        (regularSingularValuesMap N d hN) X) := fun X w ↦ by
    let D := Matrix.canonicalFullSVD X.ofWithMetric.1
    have hD : D.IsFullSVD X.ofWithMetric.1 := Matrix.isFullSVD_canonicalFullSVD _
    let ξ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesMap N d hN X) w
    refine ⟨(tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X).symm
      (∑ k : Fin d, ξ k • svdBasisElem D k k), ?_⟩
    apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesMap N d hN X)).injective
    ext k
    rw [tangentSpaceCastModel_mfderiv_regularSingularValuesMap hN X hD _ k,
      ContinuousLinearEquiv.apply_symm_apply]
    exact transpose_mul_diagProj_mul hD.1 hD.2.1 ξ k
  refine ⟨((contMDiff_regularSingularValuesMap N d hN)
    |>.isSubmersionOfComplement_of_surjective_mfderiv (by simp) hsurj).isSubmersion, ?_⟩
  intro X v hv
  let D := Matrix.canonicalFullSVD X.ofWithMetric.1
  have hD : D.IsFullSVD X.ofWithMetric.1 := Matrix.isFullSVD_canonicalFullSVD _
  let Xgl := Matrix.nonsingInvUnit X.ofWithMetric.1
    (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp X.ofWithMetric.2))
  let eX := tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X
  let eS := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesMap N d hN X)
  let L := mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
    (regularSingularValuesMap N d hN) X
  have hv_off : ∀ k l : Fin d, k ≠ l → (D.Uᵀ * eX v * D.V) k l = 0 :=
    (mem_svdHorizontalSubspace_iff hD.1 hD.2.1 (eX v)).mp
      ((orthogonal_ker_mfderiv_regularSingularValuesMap_iff hN X hD v).mp hv)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlhs :
      ‖L v‖ ^ 2 = chamberMetric N d (singularValues X.ofWithMetric.1) (eS (L v)) (eS (L v)) := by
    rw [norm_sq_svChamberManifold hN]; rfl
  have hrhs :
      ‖v‖ ^ 2 = chamberMetric N d (singularValues X.ofWithMetric.1) (eS (L v)) (eS (L v)) := by
    rw [norm_sq_regularMatricesManifold hN X v, dlnMetric_svd_eq_of_isFullSVD hN hD (eX v) (eX v),
      chamberMetric_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hv_off k l hlk.symm])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
    have hdiag : (D.Uᵀ * eX v * D.V) k k = eS (L v) k :=
      (tangentSpaceCastModel_mfderiv_regularSingularValuesMap hN X hD v k).symm
    change (phiN N (singularValues X.ofWithMetric.1 k ^ ((1 : ℝ) / N))
        (singularValues X.ofWithMetric.1 k ^ ((1 : ℝ) / N)))⁻¹ *
      (D.Uᵀ * eX v * D.V) k k * (D.Uᵀ * eX v * D.V) k k = _
    rw [hdiag, phiN_diag hN]
    have hpos_k : 0 < singularValues X.ofWithMetric.1 k := singularValues_pos_of_gl Xgl k
    have hpow : (singularValues X.ofWithMetric.1 k ^ ((1 : ℝ) / N)) ^ (2 * N - 2) =
        singularValues X.ofWithMetric.1 k ^ (2 - (2 : ℝ) / N) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_k.le]
      congr 1; rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]; push_cast; field_simp [hN0]
    rw [hpow, mul_inv, ← Real.rpow_neg hpos_k.le,
      show -(2 - (2 : ℝ) / N) = (2 : ℝ) / N - 2 by ring]
  nlinarith [hlhs.trans hrhs.symm, norm_nonneg (L v), norm_nonneg v]

end Papers.arxiv_2512_06137
