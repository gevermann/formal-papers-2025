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

public import Papers.arxiv_2512_06137.ChamberSubmersion
public import Papers.arxiv_2512_06137.LocalRates

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Riemannian Hessian and Non-Concavity of DLN Entropy in `g^N_σ`

Coordinate formula and continuity for the Riemannian Hessian `∇²_{g^N_σ} f` on the chamber
geometry `(ℝ_{>0}^d, g^N_σ)` and `(𝒮_d^∘, g^N_σ)` (Lemma 5.1), explicit spectral decomposition
of `∇²_{g^N_σ} S_N(σ_⋆ 1)` at equal singular values with `θ_1(S_N) < 0 < θ_⊥(S_N)` (Lemma 5.2),
and non-concavity / indefiniteness of `S_N` (Theorem 1.10), together with the `N = 1` and `d = 1`
zero-Hessian boundary cases (`arXiv:2512.06137v1`).

## Main declarations

* `Papers.arxiv_2512_06137.chamberRiemannianHessian`,
  `Papers.arxiv_2512_06137.entropyRiemannianHessian`: coordinate Riemannian Hessian matrices
  `(∇²_{g^N_σ} f)_{ij} = ∂_{σ_i σ_j} f + δ_{ij} ((N - 1)/N) σ_i⁻¹ ∂_{σ_i} f`.
* `Papers.arxiv_2512_06137.hessian_posOrthantManifold_eq`,
  `Papers.arxiv_2512_06137.hessian_svChamberManifold_eq`,
  `Papers.arxiv_2512_06137.continuousOn_entropyRiemannianHessian_svChamber`: identification of
  `TauCeti.Manifold.hessian` on `(ℝ_{>0}^d, g^N_σ)` and `(𝒮_d^∘, g^N_σ)` with
  `chamberRiemannianHessian`, and continuous extension across coincidences (Lemma 5.1).
* `Papers.arxiv_2512_06137.chiN`, `Papers.arxiv_2512_06137.riemThetaOneEntropy`,
  `Papers.arxiv_2512_06137.riemThetaPerpEntropy`,
  `Papers.arxiv_2512_06137.entropyRiemannianHessian_vecDiag_entries`,
  `Papers.arxiv_2512_06137.riemThetaOneEntropy_neg`,
  `Papers.arxiv_2512_06137.riemThetaPerpEntropy_pos`: constant-entry formulas and opposite-sign
  eigenvalues `θ_1(S_N) < 0` and `θ_⊥(S_N) > 0` at `vecDiag d s` (`2 ≤ N`, `2 ≤ d`) (Lemma 5.2).
* `Papers.arxiv_2512_06137.hessian_dlnEntropy_indefinite_posOrthant`,
  `Papers.arxiv_2512_06137.hessian_dlnEntropy_indefinite_svChamber_near_diag`,
  `Papers.arxiv_2512_06137.not_posSemidef_neg_entropyRiemannianHessian_vecDiag`: indefiniteness
  on `PosOrthantManifold` at `vecDiag d s` and on `SvChamberManifold` arbitrarily close to
  `vecDiag d s` (Theorem 1.10).
* `Papers.arxiv_2512_06137.entropyRiemannianHessian_one`,
  `Papers.arxiv_2512_06137.entropyRiemannianHessian_dim_one`: boundary vanishing at `N = 1` or
  `d = 1`.

## Source correspondence

* Section 1 (`\label{subsec:results}`, `chen_kotwal_menon-v2.tex`, lines 458–461):
  - Theorem 1.10 (`\label{thm:concavity-gap2}`): `hessian_dlnEntropy_indefinite_posOrthant`,
    `hessian_dlnEntropy_indefinite_svChamber_near_diag`,
    `not_posSemidef_neg_entropyRiemannianHessian_vecDiag`.
* Section 5 (`\label{sec:riem-nonconcavity}`, `chen_kotwal_menon-v2.tex`, lines 1242–1406):
  - Lemma 5.1 (`\label{lem:riem-hess-entropy}`, `\label{eq:riem-hess-general}`):
    `chamberRiemannianHessian`, `hessian_posOrthantManifold_eq`, `hessian_svChamberManifold_eq`,
    `continuousOn_chamberRiemannianHessian`, `continuousOn_entropyRiemannianHessian_svChamber`.
  - Lemma 5.2 (`\label{lem:riem-equal-sv}`, `\label{eq:riem-equal-entries}`–`\label{eq:eig-perp}`):
    `chiN`, `riemThetaOneEntropy`, `riemThetaPerpEntropy`,
    `entropyRiemannianHessian_vecDiag_entries`, `riemThetaOneEntropy_eq`, `riemThetaOneEntropy_neg`,
    `riemThetaPerpEntropy_eq`, `riemThetaPerpEntropy_pos`,
    `hessian_dlnEntropy_posOrthant_vecDiag_ones`,
    `hessian_dlnEntropy_posOrthant_vecDiag_of_sum_eq_zero`.

## Formalization notes

* In Lemma 5.2 (`\label{lem:riem-equal-sv}`) and Theorem 1.10 (`\label{thm:concavity-gap2}`),
  strict signs `θ_1(S_N) < 0 < θ_⊥(S_N)` and indefiniteness require `2 ≤ N` and `2 ≤ d` (when
  `N = 1` or `d = 1`, `entropyRiemannianHessian` vanishes identically:
  `entropyRiemannianHessian_one`, `entropyRiemannianHessian_dim_one`). Moreover, `vecDiag d s` lies
  on the boundary of `svChamber d` rather than the smooth chamber interior `SvChamberManifold`;
  exact evaluation holds at `vecDiag d s` on `PosOrthantManifold` and extends by continuity to
  arbitrarily nearby regular points in `SvChamberManifold`
  (`hessian_dlnEntropy_indefinite_svChamber_near_diag`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Bundle Filter Function Manifold Matrix TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Coordinate Riemannian Hessian Matrix and Continuity (Lemma 5.1) -/

/-- Coordinate matrix of the Riemannian Hessian `∇²_{g^N_σ} f` on `(ℝ_{>0}^d, g^N_σ)`:
`(∇²_{g^N_σ} f)_{ij} = ∂²f/(∂σ_i ∂σ_j) + δ_{ij} ((N - 1)/N) σ_i⁻¹ ∂f/∂σ_i`. -/
def chamberRiemannianHessian (N d : ℕ) (f : (Fin d → ℝ) → ℝ) (σ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ f) σ (Pi.single i 1) (Pi.single j 1) +
      if i = j then ((N : ℝ) - 1) / (N : ℝ) * (σ i)⁻¹ * fderiv ℝ f σ (Pi.single i 1) else 0

/-- Definitional expansion of `chamberRiemannianHessian`. -/
theorem chamberRiemannianHessian_def (N d : ℕ) (f : (Fin d → ℝ) → ℝ) (σ : Fin d → ℝ) :
    chamberRiemannianHessian N d f σ = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ f) σ (Pi.single i 1) (Pi.single j 1) +
        if i = j then ((N : ℝ) - 1) / (N : ℝ) * (σ i)⁻¹ * fderiv ℝ f σ (Pi.single i 1) else 0 :=
  by rfl

/-- Entrywise evaluation of `chamberRiemannianHessian`. -/
@[simp]
theorem chamberRiemannianHessian_apply (N d : ℕ) (f : (Fin d → ℝ) → ℝ) (σ : Fin d → ℝ)
    (i j : Fin d) :
    chamberRiemannianHessian N d f σ i j =
      fderiv ℝ (fderiv ℝ f) σ (Pi.single i 1) (Pi.single j 1) +
        if i = j then ((N : ℝ) - 1) / (N : ℝ) * (σ i)⁻¹ * fderiv ℝ f σ (Pi.single i 1) else 0 :=
  by rfl

/-- Coordinate Riemannian Hessian `∇²_{g^N_σ} S_N(σ)` of `dlnEntropyChamber N d`. -/
def entropyRiemannianHessian (N d : ℕ) (σ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  chamberRiemannianHessian N d (dlnEntropyChamber N d) σ

/-- Definitional expansion of `entropyRiemannianHessian`. -/
theorem entropyRiemannianHessian_def (N d : ℕ) (σ : Fin d → ℝ) :
    entropyRiemannianHessian N d σ = chamberRiemannianHessian N d (dlnEntropyChamber N d) σ := by
  rfl

/-- Decomposition of `entropyRiemannianHessian` into Euclidean Hessian plus diagonal Christoffel
correction. -/
theorem entropyRiemannianHessian_eq_euclidean_add_diag (N d : ℕ) (σ : Fin d → ℝ) :
    entropyRiemannianHessian N d σ =
      entropyEuclideanHessian N d σ + Matrix.diagonal fun i : Fin d ↦
        ((N : ℝ) - 1) / (N : ℝ) * (σ i)⁻¹ * fderiv ℝ (dlnEntropyChamber N d) σ (Pi.single i 1) := by
  ext i j
  simp only [entropyRiemannianHessian_def, chamberRiemannianHessian_apply, Matrix.add_apply,
    entropyEuclideanHessian_apply, Matrix.diagonal_apply]

/-- Continuity of `chamberRiemannianHessian` on any set `S ⊆ {σ | ∀ i, 0 < σ i}` where `Df` and
`D²f` are continuous (Lemma 5.1 continuity statement). -/
theorem continuousOn_chamberRiemannianHessian {N d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {S : Set (Fin d → ℝ)} (hS : ∀ σ ∈ S, ∀ i : Fin d, 0 < σ i)
    (hf1 : ContinuousOn (fun σ : Fin d → ℝ ↦ fderiv ℝ f σ) S)
    (hf2 : ContinuousOn (fun σ : Fin d → ℝ ↦ fderiv ℝ (fderiv ℝ f) σ) S)
    (i j : Fin d) :
    ContinuousOn (fun σ : Fin d → ℝ ↦ chamberRiemannianHessian N d f σ i j) S := by
  have h2 : ContinuousOn
      (fun σ : Fin d → ℝ ↦ fderiv ℝ (fderiv ℝ f) σ (Pi.single i 1) (Pi.single j 1)) S :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ)
        (Pi.single i (1 : ℝ))).continuous.comp_continuousOn hf2)).congr fun _ _ ↦ rfl
  by_cases hij : i = j
  · subst hij
    have h1 : ContinuousOn (fun σ : Fin d → ℝ ↦ fderiv ℝ f σ (Pi.single i 1)) S :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp_continuousOn
        hf1).congr fun _ _ ↦ rfl
    have hinv : ContinuousOn (fun σ : Fin d → ℝ ↦ (σ i)⁻¹) S :=
      ((continuous_apply i).continuousOn).inv₀ fun σ hσ ↦ (hS σ hσ i).ne'
    have hcorr : ContinuousOn (fun σ : Fin d → ℝ ↦
        ((N : ℝ) - 1) / (N : ℝ) * (σ i)⁻¹ * fderiv ℝ f σ (Pi.single i 1)) S :=
      (continuousOn_const.mul hinv).mul h1
    simpa [chamberRiemannianHessian_apply] using h2.fun_add hcorr
  · simpa [chamberRiemannianHessian_apply, hij] using h2

private lemma continuousOn_sum_finset {α X F : Type*} [TopologicalSpace X]
    [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F] (s : Finset α)
    {f : α → X → F} {S : Set X} (hf : ∀ a ∈ s, ContinuousOn (f a) S) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `entropyRiemannianHessian N d` across repeated singular values on `svChamber d`
(`1 ≤ N`, Lemma 5.1). -/
theorem continuousOn_entropyRiemannianHessian_svChamber {N d : ℕ} (hN : 1 ≤ N) (i j : Fin d) :
    ContinuousOn (fun σ : Fin d → ℝ ↦ entropyRiemannianHessian N d σ i j) (svChamber d) := by
  have hf1 : ContinuousOn (fun σ : Fin d → ℝ ↦ fderiv ℝ (dlnEntropyChamber N d) σ)
      (svChamber d) :=
    fun σ hσ ↦ (hasFDerivAt_fderiv_dlnEntropyChamber hN
      (mem_svChamber_iff.mp hσ).2).continuousAt.continuousWithinAt
  have hf2 : ContinuousOn (fun σ : Fin d → ℝ ↦
      fderiv ℝ (fderiv ℝ (dlnEntropyChamber N d)) σ) (svChamber d) := by
    have hmat : ContinuousOn (fun σ : Fin d → ℝ ↦
        ∑ a : Fin d, ∑ b : Fin d, entropyEuclideanHessian N d σ a b •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a).smulRight
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b)) (svChamber d) :=
      continuousOn_sum_finset Finset.univ fun a _ ↦
        continuousOn_sum_finset Finset.univ fun b _ ↦
          ((continuousOn_pi.mp ((continuousOn_pi.mp
            (continuousOn_entropyEuclideanHessian_svChamber hN)) a)) b).smul continuousOn_const
    refine hmat.congr fun σ _ ↦ ?_
    ext u v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [fderiv_fderiv_dlnEntropyChamber_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  exact continuousOn_chamberRiemannianHessian (fun _ h ↦ (mem_svChamber_iff.mp h).2) hf1 hf2 i j

/-! ### 2. Smooth Ambient Extension and Identification of `TauCeti.Manifold.hessian` -/

private def clampPos (c t : ℝ) : ℝ :=
  c + Real.smoothTransition (t / c - 1) * (t - c)

private lemma clampPos_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 < clampPos c t := by
  dsimp only [clampPos]
  rcases le_or_gt t c with htc | hct
  · have harg : t / c - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hc).mpr htc)
    rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul, add_zero]
    exact hc
  · have hnonneg := mul_nonneg (Real.smoothTransition.nonneg (t / c - 1)) (sub_pos.mpr hct).le
    linarith

private lemma clampPos_eq_self {c t : ℝ} (hc : 0 < c) (ht : 2 * c ≤ t) :
    clampPos c t = t := by
  have harg : 1 ≤ t / c - 1 := by
    have : 2 ≤ t / c := (le_div_iff₀ hc).mpr (by linarith)
    linarith
  dsimp only [clampPos]
  rw [Real.smoothTransition.one_of_one_le harg, one_mul]
  ring

private lemma contDiff_clampPos (c : ℝ) : ContDiff ℝ ∞ (clampPos c) := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  exact contDiff_const.add
    ((hst.comp ((contDiff_id.div_const c).sub contDiff_const)).mul (contDiff_id.sub contDiff_const))

private def gExtBilin (N d : ℕ) (c : ℝ) (σ : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  chamberMetricBilin N d (fun i ↦ clampPos c (σ i))

private lemma gExtBilin_eq_chamberMetricBilin {N d : ℕ} {c : ℝ} (hc : 0 < c)
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 2 * c ≤ σ i) :
    gExtBilin N d c σ = chamberMetricBilin N d σ := by
  dsimp only [gExtBilin]
  congr 1; funext i; exact clampPos_eq_self hc (hσ i)

private lemma gExtBilin_eqOn {N d : ℕ} {c : ℝ} (hc : 0 < c) :
    Set.EqOn (gExtBilin N d c) (chamberMetricBilin N d) {σ : Fin d → ℝ | ∀ i, 2 * c < σ i} :=
  fun _ hσ ↦ gExtBilin_eq_chamberMetricBilin hc fun i ↦ (hσ i).le

private lemma contDiff_gExtBilin (N d : ℕ) {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ ∞ (gExtBilin N d c) := by
  have hcomp : ContDiff ℝ ∞ (fun σ : Fin d → ℝ ↦ fun i ↦ clampPos c (σ i)) :=
    contDiff_pi.mpr fun i ↦
      (contDiff_clampPos c).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff
  refine (contDiffOn_chamberMetricBilin N d (k := ∞)).comp_contDiff hcomp fun σ ↦ ?_
  exact mem_posOrthantOpen_iff.mpr fun j ↦ clampPos_pos hc (σ j)

private lemma gExtBilin_symm (N d : ℕ) (c : ℝ) (σ v w : Fin d → ℝ) :
    gExtBilin N d c σ v w = gExtBilin N d c σ w v := by
  simp only [gExtBilin, chamberMetricBilin_apply]
  exact chamberMetric_symm N d _ v w

private lemma gExtBilin_pos {N d : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) (σ v : Fin d → ℝ)
    (hv : v ≠ 0) : 0 < gExtBilin N d c σ v v := by
  simp only [gExtBilin, chamberMetricBilin_apply]
  exact chamberMetric_pos hN (fun i ↦ clampPos_pos hc (σ i)) hv

private def gExtTopMetric (N d : ℕ) (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : (⊤ : Opens (Fin d → ℝ)) ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  openSubmanifoldRiemannianMetric (⊤ : Opens (Fin d → ℝ)) (gExtBilin N d c)
    (contDiff_gExtBilin N d hc).contDiffOn (fun _ _ ↦ gExtBilin_symm N d c _)
    (fun _ _ ↦ gExtBilin_pos hN hc _)

private def toTopOpen {F : Type*} [TopologicalSpace F] (x : F) : (⊤ : Opens F) :=
  ⟨x, Set.mem_univ x⟩

private lemma contMDiff_toTopOpen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) k (toTopOpen (F := F)) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (⊤ : Opens F)]
  exact contMDiff_id

private lemma mfderiv_toTopOpen_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (toTopOpen (F := F)) x v = v := by
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply
    (I := 𝓘(ℝ, F)) (J := 𝓘(ℝ, F)) (U := (⊤ : Opens F)) (f := toTopOpen) (x := x) v
  rw [show (Subtype.val : (⊤ : Opens F) → F) ∘ toTopOpen = id from rfl, mfderiv_id,
    ContinuousLinearMap.id_apply] at h1
  exact h1.symm

private lemma mfderiv_toTopOpen_injective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : F) : Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (toTopOpen (F := F)) x) :=
  fun v w h ↦ by rwa [mfderiv_toTopOpen_apply, mfderiv_toTopOpen_apply] at h

private def gExtMetric (N d : ℕ) (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  (gExtTopMetric N d hN hc).pullback toTopOpen contMDiff_toTopOpen mfderiv_toTopOpen_injective

private lemma gExtMetric_inner {N d : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c)
    (y : Fin d → ℝ) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :
    (gExtMetric N d hN hc).inner y v w = gExtBilin N d c y
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) y v)
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) y w) := by
  rw [gExtMetric, ContMDiffRiemannianMetric.pullback_inner, gExtTopMetric,
    openSubmanifoldRiemannianMetric_inner, mfderiv_toTopOpen_apply, mfderiv_toTopOpen_apply]
  rfl

private lemma fderiv_chamberMetricBilin_apply {N d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i : Fin d, 0 < σ i) (u v w : Fin d → ℝ) :
    fderiv ℝ (chamberMetricBilin N d) σ u v w =
      ∑ i : Fin d, (N : ℝ)⁻¹ * (((2 : ℝ) / N - 2) * σ i ^ ((2 : ℝ) / N - 3)) *
        u i * v i * w i := by
  have hdiff : DifferentiableAt ℝ (chamberMetricBilin N d) σ :=
    ((contDiffOn_chamberMetricBilin N d (k := 1)).contDiffAt
      ((posOrthantOpen d).isOpen.mem_nhds (mem_posOrthantOpen_iff.mpr hpos))).differentiableAt
      (by simp)
  let ev : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) v)
  have hev : HasFDerivAt (fun τ : Fin d → ℝ ↦ chamberMetricBilin N d τ v w)
      (ev.comp (fderiv ℝ (chamberMetricBilin N d) σ)) σ :=
    ev.hasFDerivAt.comp σ hdiff.hasFDerivAt
  have hterm : ∀ i : Fin d, HasFDerivAt
      (fun τ : Fin d → ℝ ↦ ((N : ℝ)⁻¹ * τ i ^ ((2 : ℝ) / N - 2)) * v i * w i)
      (((N : ℝ)⁻¹ * (((2 : ℝ) / N - 2) * σ i ^ ((2 : ℝ) / N - 3)) * v i * w i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := fun i ↦ by
    have hd := (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / N - 2)
      (Or.inl (hpos i).ne')).const_mul (N : ℝ)⁻¹
    have hm := (hd.mul_const (v i)).mul_const (w i)
    have hc := hm.comp_hasFDerivAt σ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
    refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext z; simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [show (2 : ℝ) / N - 2 - 1 = (2 : ℝ) / N - 3 by ring]
  have hsum : HasFDerivAt (fun τ : Fin d → ℝ ↦ chamberMetricBilin N d τ v w)
      (∑ i : Fin d, ((N : ℝ)⁻¹ * (((2 : ℝ) / N - 2) * σ i ^ ((2 : ℝ) / N - 3)) * v i * w i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only
    rw [chamberMetricBilin_apply, chamberMetric_def]
  have heq := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L u) (hev.unique hsum)
  simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul] at heq
  rw [heq]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma christoffelSecondKind_gExtBilin {N d : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c)
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 2 * c < σ i) (u v : Fin d → ℝ) (i : Fin d) :
    TauCeti.Manifold.christoffelSecondKind (gExtBilin N d c) σ u v i =
      -(((N : ℝ) - 1) / (N : ℝ) * (σ i)⁻¹) * u i * v i := by
  have hpos : ∀ j : Fin d, 0 < σ j := fun j ↦ lt_trans (by positivity) (hσ j)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ∑ m : Fin d,
      ((-(((N : ℝ) - 1) / (N : ℝ) * (σ m)⁻¹)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m).smulRight
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m).smulRight
          (Pi.single m (1 : ℝ)))
  have hA_apply : ∀ a b : Fin d → ℝ, ∀ m : Fin d, A a b m =
      -(((N : ℝ) - 1) / (N : ℝ) * (σ m)⁻¹) * a m * b m := fun a b m ↦ by
    simp only [A, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.smul_apply]
    rw [Finset.sum_eq_single m]
    · simp only [Pi.single_eq_same]; ring
    · intro k _ hkm; simp [Pi.single_eq_of_ne hkm.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  have hsymm : (gExtBilin N d c σ).toBilinForm.IsSymm :=
    ContinuousLinearMap.isSymm_toBilinForm_iff.mpr fun a b ↦ gExtBilin_symm N d c σ a b
  have hnd : (gExtBilin N d c σ).toBilinForm.Nondegenerate :=
    ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.mp
      (ContinuousLinearMap.isInvertible_of_pos fun a ha ↦ gExtBilin_pos hN hc σ a ha)
  have hA_symm : ∀ a b, A a b = A b a := fun a b ↦ by
    ext m; rw [hA_apply, hA_apply]; ring
  have hf_eq : fderiv ℝ (gExtBilin N d c) σ = fderiv ℝ (chamberMetricBilin N d) σ := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    refine Filter.eventually_of_mem ?_ fun y hy ↦ gExtBilin_eqOn hc hy
    rw [show {τ : Fin d → ℝ | ∀ j, 2 * c < τ j} =
        ⋂ j : Fin d, {τ : Fin d → ℝ | 2 * c < τ j} by ext; simp]
    exact (isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (continuous_apply j)).mem_nhds (Set.mem_iInter.mpr hσ)
  have hcomp : ∀ a b d' : Fin d → ℝ,
      fderiv ℝ (gExtBilin N d c) σ a b d' =
        gExtBilin N d c σ (A a b) d' + gExtBilin N d c σ b (A a d') := fun a b d' ↦ by
    rw [hf_eq, fderiv_chamberMetricBilin_apply hpos,
      gExtBilin_eq_chamberMetricBilin hc fun j ↦ (hσ j).le,
      chamberMetricBilin_apply, chamberMetricBilin_apply, chamberMetric_def, chamberMetric_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hA_apply a b m, hA_apply a d' m]
    have hpow : σ m ^ ((2 : ℝ) / N - 2) * (σ m)⁻¹ = σ m ^ ((2 : ℝ) / N - 3) := by
      rw [← Real.rpow_neg_one (σ m), ← Real.rpow_add (hpos m)]
      congr 1; ring
    calc
      (N : ℝ)⁻¹ * (((2 : ℝ) / N - 2) * σ m ^ ((2 : ℝ) / N - 3)) * a m * b m * d' m
          = (N : ℝ)⁻¹ * (-2 * (((N : ℝ) - 1) / (N : ℝ))) *
              (σ m ^ ((2 : ℝ) / N - 2) * (σ m)⁻¹) * a m * b m * d' m := by
            rw [hpow]; field_simp [hN0]; ring
      _ = (N : ℝ)⁻¹ * σ m ^ ((2 : ℝ) / N - 2) *
            (-(((N : ℝ) - 1) / (N : ℝ) * (σ m)⁻¹) * a m * b m) * d' m +
          (N : ℝ)⁻¹ * σ m ^ ((2 : ℝ) / N - 2) * b m *
            (-(((N : ℝ) - 1) / (N : ℝ) * (σ m)⁻¹) * a m * d' m) := by ring
  rw [← TauCeti.Manifold.eq_christoffelSecondKind_of_fderiv_apply_eq hsymm hnd hA_symm hcomp]
  exact hA_apply u v i

private lemma hessian_chamberOpen_eq {N d : ℕ} (hN : 1 ≤ N) (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ)))
    (gU : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : U ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ))
    (hgU_inner : ∀ (q : U) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) q),
      gU.inner q v w = chamberMetric N d q.1
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) q v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) q w))
    {f : (Fin d → ℝ) → ℝ} (p : TauCeti.WithMetric gU)
    (hf : ContDiffAt ℝ 2 f p.ofWithMetric.1)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (f ∘ (Subtype.val : U → (Fin d → ℝ)) ∘ TauCeti.WithMetric.ofWithMetric) p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        chamberRiemannianHessian N d f p.ofWithMetric.1 i j *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w j := by
  by_cases hd0 : d = 0
  · subst hd0
    have hv0 : v = 0 :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin 0 → ℝ) p).injective (Subsingleton.elim _ _)
    subst hv0
    simp only [TauCeti.Manifold.hessian_zero_left, Finset.univ_eq_empty, Finset.sum_empty]
  let _ : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  let σ₀ := p.ofWithMetric.1
  have hσ₀_pos : ∀ i : Fin d, 0 < σ₀ i := mem_posOrthantOpen_iff.mp (hU p.ofWithMetric.2)
  let c : ℝ := (Finset.univ.inf' Finset.univ_nonempty σ₀) / 4
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty σ₀ := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty σ₀
    rw [hk]; exact hσ₀_pos k
  have hc_pos : 0 < c := div_pos hinf_pos (by norm_num)
  have hσ₀_gt : ∀ i : Fin d, 2 * c < σ₀ i := fun i ↦ by
    have hle := Finset.inf'_le σ₀ (Finset.mem_univ i)
    dsimp only [c]
    linarith
  let Wset : Set (Fin d → ℝ) := (U : Set (Fin d → ℝ)) ∩ {σ | ∀ i : Fin d, 2 * c < σ i}
  have hW_open : IsOpen Wset := by
    refine U.isOpen.inter ?_
    rw [show {σ : Fin d → ℝ | ∀ i : Fin d, 2 * c < σ i} =
        ⋂ i : Fin d, {σ : Fin d → ℝ | 2 * c < σ i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  let W : Opens (Fin d → ℝ) := ⟨Wset, hW_open⟩
  let pW : W := ⟨σ₀, ⟨p.ofWithMetric.2, hσ₀_gt⟩⟩
  let gE := gExtMetric N d hN hc_pos
  have hu_cont : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) 2
      (f ∘ (Subtype.val : U → Fin d → ℝ)) p.ofWithMetric :=
    (contMDiffAt_iff_contDiffAt.mpr hf).comp p.ofWithMetric
      ((contMDiff_subtype_val (n := ∞) (U := U) p.ofWithMetric).of_le (by simp))
  let _ : RiemannianBundle (fun σ : U ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
    ⟨gU.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) 1 (Fin d → ℝ)
      (fun σ : U ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
    ⟨gU.inner, gU.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
  let v₀ : TangentSpace 𝓘(ℝ, Fin d → ℝ) p.ofWithMetric :=
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v
  let w₀ : TangentSpace 𝓘(ℝ, Fin d → ℝ) p.ofWithMetric :=
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w
  have hv_to : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (TauCeti.WithMetric.toWithMetric gU) p.ofWithMetric v₀ = v := by
    rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply]; rfl
  have hw_to : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (TauCeti.WithMetric.toWithMetric gU) p.ofWithMetric w₀ = w := by
    rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply]; rfl
  have hStep1 :
      TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
          (f ∘ (Subtype.val : U → (Fin d → ℝ)) ∘ TauCeti.WithMetric.ofWithMetric) p v w =
        TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
          (f ∘ (Subtype.val : U → Fin d → ℝ)) p.ofWithMetric v₀ w₀ := by
    have hcomp := TauCeti.WithMetric.hessian_comp_ofWithMetric (g := gU) (n := ∞)
      (by simp) hu_cont v₀ w₀
    simp only [hv_to, hw_to] at hcomp
    exact hcomp
  let _ : RiemannianBundle (fun σ : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
    ⟨gE.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) 1 (Fin d → ℝ)
      (fun σ : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
    ⟨gE.inner, gE.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
  let _ : RiemannianBundle (fun q : W ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) q) :=
    TauCeti.Manifold.instRiemannianBundleOpen W
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin d → ℝ) 1 (Fin d → ℝ)
      (fun q : W ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) q) :=
    TauCeti.Manifold.instIsContMDiffRiemannianBundleOpen W
  let inclU : W → U := fun q ↦ ⟨q.1, q.2.1⟩
  have hinclU_smooth : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ inclU := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff U]
    exact contMDiff_subtype_val
  have hinclU_mfderiv (q : W) (a : TangentSpace 𝓘(ℝ, Fin d → ℝ) q) :
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) (inclU q)
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) inclU q a) =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) q a := by
    have h := TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply
      (I := 𝓘(ℝ, Fin d → ℝ)) (I' := 𝓘(ℝ, Fin d → ℝ))
      (show (Subtype.val : U → Fin d → ℝ) ∘ inclU = id ∘ Subtype.val from rfl) a
    simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using h
  have hinclU_cast (q : W) (a : TangentSpace 𝓘(ℝ, Fin d → ℝ) q) :
      tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (inclU q)
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) inclU q a) =
        tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) q a := by
    have h := hinclU_mfderiv q a
    simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h
    exact h
  have hIsoU : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) inclU := by
    refine ⟨hinclU_smooth, fun q ↦ ?_, fun q a b ↦ ?_⟩
    · let eW := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) q
      let eU := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) (inclU q)).symm
      refine ⟨eW.trans eU, ?_⟩
      ext a
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply, eW, eU]
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ))
        (inclU q)).symm_apply_eq.mpr (hinclU_mfderiv q a).symm
    · change gU.inner (inclU q) _ _ = inner ℝ a b
      rw [hgU_inner, hinclU_cast q a, hinclU_cast q b,
        TauCeti.Manifold.inner_tangentSpace_open W q a b]
      change _ = gE.inner q.1 _ _
      rw [gExtMetric_inner, gExtBilin_eqOn hc_pos q.2.2, chamberMetricBilin_apply]
      simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
      rfl
  have hIsoVal : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      (Subtype.val : W → Fin d → ℝ) := by
    refine ⟨contMDiff_subtype_val, fun q ↦ ?_, fun q a b ↦ ?_⟩
    · rw [TauCeti.Manifold.mfderiv_subtype_val]
      exact ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) q, rfl⟩
    · rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      exact (TauCeti.Manifold.inner_tangentSpace_open W q a b).symm
  let vAmb : TangentSpace 𝓘(ℝ, Fin d → ℝ) σ₀ :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ₀).symm
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
  let wAmb : TangentSpace 𝓘(ℝ, Fin d → ℝ) σ₀ :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ₀).symm
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w)
  let vW : TangentSpace 𝓘(ℝ, Fin d → ℝ) pW :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) pW).symm vAmb
  let wW : TangentSpace 𝓘(ℝ, Fin d → ℝ) pW :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) pW).symm wAmb
  have hvVal : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (Subtype.val : W → _) pW vW = vAmb := by
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hwVal : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (Subtype.val : W → _) pW wW = wAmb := by
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hvU : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) inclU pW vW = v₀ := by
    apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (inclU pW)).injective
    have hA : tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) pW vW =
        tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ₀
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) pW vW) := by
      simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
    rw [hinclU_cast pW vW, hA, ContinuousLinearEquiv.apply_symm_apply]
    simp only [vAmb, v₀, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hwU : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) inclU pW wW = w₀ := by
    apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (inclU pW)).injective
    have hA : tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) pW wW =
        tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ₀
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) pW wW) := by
      simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
    rw [hinclU_cast pW wW, hA, ContinuousLinearEquiv.apply_symm_apply]
    simp only [wAmb, w₀, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hStep2 :
      TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
          (f ∘ (Subtype.val : U → Fin d → ℝ)) p.ofWithMetric v₀ w₀ =
        TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
          ((f ∘ (Subtype.val : U → Fin d → ℝ)) ∘ inclU) pW vW wW := by
    have hpU : inclU pW = p.ofWithMetric := Subtype.ext rfl
    have hc := hIsoU.hessian_comp (u := f ∘ (Subtype.val : U → Fin d → ℝ)) (x := pW)
      (hpU.symm ▸ hu_cont) vW wW
    rw [hvU, hwU] at hc
    simpa only [hpU] using hc.symm
  have hStep3 :
      TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
          ((f ∘ (Subtype.val : U → Fin d → ℝ)) ∘ inclU) pW vW wW =
        TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ) f σ₀ vAmb wAmb := by
    have hc := hIsoVal.hessian_comp (u := f) (x := pW) (contMDiffAt_iff_contDiffAt.mpr hf) vW wW
    rw [hvVal, hwVal] at hc
    exact hc
  have hStep4 :
      TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ) f σ₀ vAmb wAmb =
        fderiv ℝ (fderiv ℝ f) σ₀
          (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
          (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w) -
          fderiv ℝ f σ₀
            (TauCeti.Manifold.christoffelSecondKind (gExtBilin N d c) σ₀
              (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
              (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w)) :=
    TauCeti.Manifold.hessian_model_space_eq_fderiv_sub_christoffelSecondKind
      (g := gExtBilin N d c) (fun y a b ↦ gExtMetric_inner hN hc_pos y a b) hf _ _
  rw [hStep1, hStep2, hStep3, hStep4]
  let ξ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v
  let η := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w
  have hξ : ξ = ∑ i : Fin d, ξ i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hη : η = ∑ j : Fin d, η j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hΓ : TauCeti.Manifold.christoffelSecondKind (gExtBilin N d c) σ₀ ξ η =
      ∑ i : Fin d, (-(((N : ℝ) - 1) / (N : ℝ) * (σ₀ i)⁻¹) * ξ i * η i) • Pi.single i (1 : ℝ) := by
    ext i
    rw [christoffelSecondKind_gExtBilin hN hc_pos hσ₀_gt ξ η i, Finset.sum_apply,
      Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hD2 : fderiv ℝ (fderiv ℝ f) σ₀ ξ η =
      ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fderiv ℝ f) σ₀ (Pi.single i 1) (Pi.single j 1) * ξ i * η j := by
    conv_lhs => rw [hξ]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hη]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hD1 : fderiv ℝ f σ₀ (TauCeti.Manifold.christoffelSecondKind (gExtBilin N d c) σ₀ ξ η) =
      ∑ i : Fin d,
        (-(((N : ℝ) - 1) / (N : ℝ) * (σ₀ i)⁻¹) * fderiv ℝ f σ₀ (Pi.single i 1)) * ξ i * η i := by
    rw [hΓ, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [hD2, hD1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [chamberRiemannianHessian_apply, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change _ - _ = _ + ((N : ℝ) - 1) / (N : ℝ) * (σ₀ i)⁻¹ * fderiv ℝ f σ₀ (Pi.single i 1) * ξ i * η i
  ring

/-- `dlnEntropyChamber N d` is `C²` at any strictly positive `σ : Fin d → ℝ` (`1 ≤ N`). -/
theorem contDiffAt_dlnEntropyChamber_two {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i : Fin d, 0 < σ i) :
    ContDiffAt ℝ 2 (dlnEntropyChamber N d) σ :=
  (analyticAt_dlnEntropyChamber hN hpos).contDiffAt

/-- **Lemma 5.1** (`\label{lem:riem-hess-entropy}`, Eq. `\label{eq:riem-hess-general}`):
Riemannian Hessian of a `C²` function `f` on `PosOrthantManifold N d hN` in coordinates. -/
theorem hessian_posOrthantManifold_eq {N d : ℕ} (hN : 1 ≤ N) {f : (Fin d → ℝ) → ℝ}
    (p : PosOrthantManifold N d hN) (hf : ContDiffAt ℝ 2 f p.ofWithMetric.1)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (f ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘ TauCeti.WithMetric.ofWithMetric)
        p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        chamberRiemannianHessian N d f p.ofWithMetric.1 i j *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w j :=
  hessian_chamberOpen_eq hN (posOrthantOpen d) (fun _ h ↦ h) (posOrthantRiemannianMetric N d hN)
    (fun q a b ↦ posOrthantRiemannianMetric_inner hN q a b) p hf v w

/-- **Lemma 5.1** (`\label{lem:riem-hess-entropy}`, Eq. `\label{eq:riem-hess-general}`):
Riemannian Hessian of a `C²` function `f` on `SvChamberManifold N d hN` in coordinates. -/
theorem hessian_svChamberManifold_eq {N d : ℕ} (hN : 1 ≤ N) {f : (Fin d → ℝ) → ℝ}
    (p : SvChamberManifold N d hN) (hf : ContDiffAt ℝ 2 f p.ofWithMetric.1)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (f ∘ (Subtype.val : svChamberOpenManifold d → Fin d → ℝ) ∘ TauCeti.WithMetric.ofWithMetric)
        p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        chamberRiemannianHessian N d f p.ofWithMetric.1 i j *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w j :=
  hessian_chamberOpen_eq hN (svChamberOpenManifold d)
    (fun _ h ↦ svChamberOpen_subset_posOrthant d (mem_svChamberOpenManifold_iff.mp h))
    (svChamberRiemannianMetric N d hN) (fun q a b ↦ svChamberRiemannianMetric_inner hN q a b)
    p hf v w

/-- Riemannian Hessian of `dlnEntropyChamber N d` on `PosOrthantManifold N d hN`. -/
theorem hessian_dlnEntropy_posOrthantManifold_eq {N d : ℕ} (hN : 1 ≤ N)
    (p : PosOrthantManifold N d hN) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyChamber N d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        entropyRiemannianHessian N d p.ofWithMetric.1 i j *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w j :=
  hessian_posOrthantManifold_eq hN p
    (contDiffAt_dlnEntropyChamber_two hN (mem_posOrthantOpen_iff.mp p.ofWithMetric.2)) v w

/-- Riemannian Hessian of `dlnEntropyChamber N d` on `SvChamberManifold N d hN`. -/
theorem hessian_dlnEntropy_svChamberManifold_eq {N d : ℕ} (hN : 1 ≤ N)
    (p : SvChamberManifold N d hN) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyChamber N d ∘ (Subtype.val : svChamberOpenManifold d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        entropyRiemannianHessian N d p.ofWithMetric.1 i j *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w j :=
  hessian_svChamberManifold_eq hN p
    (contDiffAt_dlnEntropyChamber_two hN (mem_posOrthantOpen_iff.mp
      (svChamberOpen_subset_posOrthant d (mem_svChamberOpenManifold_iff.mp p.ofWithMetric.2))))
    v w

/-! ### 3. Explicit Spectrum at Equal Singular Values (`Lemma 5.2`) -/

/-- Christoffel correction coefficient `χ_N = (N - 1)^2 / (2 N^2 s^2)` in `∇²_{g^N_σ} S_N(s 1)`. -/
def chiN (N : ℕ) (s : ℝ) : ℝ :=
  ((N : ℝ) - 1) ^ 2 / (2 * (N : ℝ) ^ 2 * s ^ 2)

/-- Definitional expansion of `chiN`. -/
theorem chiN_def (N : ℕ) (s : ℝ) :
    chiN N s = ((N : ℝ) - 1) ^ 2 / (2 * (N : ℝ) ^ 2 * s ^ 2) := by rfl

/-- Radial eigenvalue `θ_1^{Riem}(S_N) = (d - 1)(q_⋆ + p_⋆ + χ_N)` of `∇²_{g^N_σ} S_N(s 1)`. -/
def riemThetaOneEntropy (N d : ℕ) (s : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (qStar N s + pStar N s + chiN N s)

/-- Definitional expansion of `riemThetaOneEntropy`. -/
theorem riemThetaOneEntropy_def (N d : ℕ) (s : ℝ) :
    riemThetaOneEntropy N d s = ((d : ℝ) - 1) * (qStar N s + pStar N s + chiN N s) := by rfl

/-- Orthogonal-complement eigenvalue `θ_⊥^{Riem}(S_N) = (d - 1)(q_⋆ + χ_N) - p_⋆` of
`∇²_{g^N_σ} S_N(s 1)` on `{w | ∑ w_i = 0}`. -/
def riemThetaPerpEntropy (N d : ℕ) (s : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (qStar N s + chiN N s) - pStar N s

/-- Definitional expansion of `riemThetaPerpEntropy`. -/
theorem riemThetaPerpEntropy_def (N d : ℕ) (s : ℝ) :
    riemThetaPerpEntropy N d s = ((d : ℝ) - 1) * (qStar N s + chiN N s) - pStar N s := by rfl

/-- **Lemma 5.2** (`\label{eq:riem-equal-entries}`): diagonal entry of `∇²_{g^N_σ} S_N` at
`vecDiag d s` (`1 ≤ N`, `1 ≤ d`, `0 < s`). -/
theorem entropyRiemannianHessian_vecDiag_diag {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) (i : Fin d) :
    entropyRiemannianHessian N d (vecDiag d s) i i =
      ((d : ℝ) - 1) * qStar N s + ((d : ℝ) - 1) * chiN N s := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [entropyRiemannianHessian_eq_euclidean_add_diag, Matrix.add_apply,
    entropyEuclideanHessian_vecDiag_diag hN hd hs i, Matrix.diagonal_apply_eq, vecDiag_apply,
    partial_dlnEntropyChamber_vecDiag hN hd hs i]
  rw [chiN_def]
  field_simp [hN0, hs.ne']

/-- **Lemma 5.2** (`\label{eq:riem-equal-entries}`): off-diagonal entry of `∇²_{g^N_σ} S_N` at
`vecDiag d s` (`1 ≤ N`, `0 < s`, `i ≠ j`). -/
theorem entropyRiemannianHessian_vecDiag_offDiag {N d : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s)
    {i j : Fin d} (hij : i ≠ j) :
    entropyRiemannianHessian N d (vecDiag d s) i j = pStar N s := by
  rw [entropyRiemannianHessian_eq_euclidean_add_diag, Matrix.add_apply,
    entropyEuclideanHessian_vecDiag_offDiag hN hs hij, Matrix.diagonal_apply_ne _ hij, add_zero]

/-- **Lemma 5.2** (`\label{eq:riem-equal-entries}`): constant-entry formula for
`entropyRiemannianHessian N d (vecDiag d s)`. -/
theorem entropyRiemannianHessian_vecDiag_entries {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) (i j : Fin d) :
    entropyRiemannianHessian N d (vecDiag d s) i j =
      if i = j then ((d : ℝ) - 1) * qStar N s + ((d : ℝ) - 1) * chiN N s else pStar N s := by
  split_ifs with hij
  · subst hij; exact entropyRiemannianHessian_vecDiag_diag hN hd hs i
  · exact entropyRiemannianHessian_vecDiag_offDiag hN hs hij

/-- **Lemma 5.2** (`\label{eq:eig-one}`): explicit closed form for `riemThetaOneEntropy`. -/
theorem riemThetaOneEntropy_eq {N d : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≠ 0) :
    riemThetaOneEntropy N d s =
      -(((d : ℝ) - 1) / (2 * s ^ 2)) * (((N : ℝ) - 1) / (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [riemThetaOneEntropy_def, qStar_add_pStar hN hs, chiN_def]
  field_simp [hN0, hs]
  ring

/-- **Lemma 5.2** (`\label{eq:eig-one}`): strict negativity `θ_1^{Riem}(S_N) < 0` for `2 ≤ N`,
`2 ≤ d`, and `0 < s`. -/
theorem riemThetaOneEntropy_neg {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    riemThetaOneEntropy N d s < 0 := by
  rw [riemThetaOneEntropy_eq (by omega) hs.ne']
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  have hfrac : 0 < (((d : ℝ) - 1) / (2 * s ^ 2)) * (((N : ℝ) - 1) / (N : ℝ) ^ 2) :=
    mul_pos (div_pos hd1 (by positivity)) (div_pos hN1 (by positivity))
  linarith

/-- **Lemma 5.2** (`\label{eq:eig-perp}`): explicit closed form for `riemThetaPerpEntropy`. -/
theorem riemThetaPerpEntropy_eq {N d : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≠ 0) :
    riemThetaPerpEntropy N d s =
      (1 / s ^ 2) *
        ((d : ℝ) / 6 - ((d : ℝ) - 1) / (2 * (N : ℝ)) + (2 * (d : ℝ) - 3) / (6 * (N : ℝ) ^ 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [riemThetaPerpEntropy_def, qStar_def, pStar_def, chiN_def]
  field_simp [hN0, hs]
  ring

/-- Factored form `θ_⊥^{Riem}(S_N) = (N - 1)(d (N - 2) + 3) / (6 N^2 s^2)` (`1 ≤ N`, `s ≠ 0`). -/
theorem riemThetaPerpEntropy_eq_factored {N d : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≠ 0) :
    riemThetaPerpEntropy N d s =
      (((N : ℝ) - 1) * ((d : ℝ) * ((N : ℝ) - 2) + 3)) / (6 * (N : ℝ) ^ 2 * s ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [riemThetaPerpEntropy_eq hN hs]
  field_simp [hN0, hs]
  ring

/-- **Lemma 5.2** (`\label{eq:eig-perp}`): strict positivity `0 < θ_⊥^{Riem}(S_N)` for `2 ≤ N`
and `0 < s`. -/
theorem riemThetaPerpEntropy_pos {N : ℕ} (hN : 2 ≤ N) (d : ℕ) {s : ℝ} (hs : 0 < s) :
    0 < riemThetaPerpEntropy N d s := by
  rw [riemThetaPerpEntropy_eq_factored (by omega) hs.ne']
  have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hnum : 0 < ((N : ℝ) - 1) * ((d : ℝ) * ((N : ℝ) - 2) + 3) :=
    mul_pos hN1 (by nlinarith)
  exact div_pos hnum (by positivity)

/-- **Lemma 5.2**: `vecDiag d 1` is an eigenvector of `entropyRiemannianHessian N d (vecDiag d s)`
with eigenvalue `riemThetaOneEntropy N d s` (`1 ≤ N`, `1 ≤ d`, `0 < s`). -/
theorem entropyRiemannianHessian_vecDiag_mulVec_ones {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) :
    entropyRiemannianHessian N d (vecDiag d s) *ᵥ vecDiag d 1 =
      riemThetaOneEntropy N d s • vecDiag d 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecDiag_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    entropyRiemannianHessian_vecDiag_diag hN hd hs i]
  have hsum : ∑ j ∈ Finset.univ.erase i, entropyRiemannianHessian N d (vecDiag d s) i j =
      ((d : ℝ) - 1) * pStar N s := by
    rw [Finset.sum_congr rfl fun j hj ↦
        entropyRiemannianHessian_vecDiag_offDiag hN hs (Finset.mem_erase.mp hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  rw [hsum, riemThetaOneEntropy_def]
  ring

/-- **Lemma 5.2**: every zero-sum vector `w` (`∑ i, w i = 0`) is an eigenvector of
`entropyRiemannianHessian N d (vecDiag d s)` with eigenvalue `riemThetaPerpEntropy N d s`. -/
theorem entropyRiemannianHessian_vecDiag_mulVec_of_sum_eq_zero {N d : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    entropyRiemannianHessian N d (vecDiag d s) *ᵥ w =
      riemThetaPerpEntropy N d s • w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    entropyRiemannianHessian_vecDiag_diag hN hd hs i]
  have hw_erase : ∑ j ∈ Finset.univ.erase i, w j = -w i := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    linarith
  have hsum : ∑ j ∈ Finset.univ.erase i,
      entropyRiemannianHessian N d (vecDiag d s) i j * w j = -pStar N s * w i := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [entropyRiemannianHessian_vecDiag_offDiag hN hs (Finset.mem_erase.mp hj).1.symm],
      ← Finset.mul_sum, hw_erase]
    ring
  rw [hsum, riemThetaPerpEntropy_def]
  ring

/-- Quadratic form of the intrinsic Riemannian Hessian `TauCeti.Manifold.hessian` of
`dlnEntropyChamber N d` on `PosOrthantManifold` along `vecDiag d 1` at `vecDiag d s`. -/
theorem hessian_dlnEntropy_posOrthant_vecDiag_ones {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) :
    let p := toPosOrthantManifold hN (vecDiag d s) (fun _ ↦ by simpa using hs)
    let v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm (vecDiag d 1)
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyChamber N d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v v =
      (d : ℝ) * riemThetaOneEntropy N d s := by
  intro p v
  rw [hessian_dlnEntropy_posOrthantManifold_eq hN p v v]
  simp only [v, ContinuousLinearEquiv.apply_symm_apply]
  have hdot : ∑ i : Fin d, ∑ j : Fin d,
        entropyRiemannianHessian N d p.ofWithMetric.1 i j * vecDiag d 1 i * vecDiag d 1 j =
      vecDiag d 1 ⬝ᵥ (entropyRiemannianHessian N d (vecDiag d s) *ᵥ vecDiag d 1) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ofWithMetric_toPosOrthantManifold, p]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot, entropyRiemannianHessian_vecDiag_mulVec_ones hN hd hs, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, vecDiag_apply, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Quadratic form of the intrinsic Riemannian Hessian `TauCeti.Manifold.hessian` of
`dlnEntropyChamber N d` on `PosOrthantManifold` along any `w` with `∑ i, w i = 0` at `vecDiag d s`.
-/
theorem hessian_dlnEntropy_posOrthant_vecDiag_of_sum_eq_zero {N d : ℕ} (hN : 1 ≤ N)
    (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    let p := toPosOrthantManifold hN (vecDiag d s) (fun _ ↦ by simpa using hs)
    let v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm w
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyChamber N d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v v =
      (∑ i : Fin d, w i ^ 2) * riemThetaPerpEntropy N d s := by
  intro p v
  rw [hessian_dlnEntropy_posOrthantManifold_eq hN p v v]
  simp only [v, ContinuousLinearEquiv.apply_symm_apply]
  have hdot : ∑ i : Fin d, ∑ j : Fin d,
        entropyRiemannianHessian N d p.ofWithMetric.1 i j * w i * w j =
      w ⬝ᵥ (entropyRiemannianHessian N d (vecDiag d s) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ofWithMetric_toPosOrthantManifold, p]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot, entropyRiemannianHessian_vecDiag_mulVec_of_sum_eq_zero hN hd hs hw,
    dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, sq]; ring

/-! ### 4. Indefiniteness (`Theorem 1.10`) and Boundary Vanishing (`N = 1` or `d = 1`) -/

private noncomputable def contrastVec (d : ℕ) (hd : 2 ≤ d) : Fin d → ℝ :=
  Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single ⟨1, by omega⟩ (1 : ℝ)

private lemma contrastVec_sum {d : ℕ} (hd : 2 ≤ d) : ∑ i : Fin d, contrastVec d hd i = 0 := by
  dsimp only [contrastVec]
  simp [Finset.sum_sub_distrib]

private lemma contrastVec_norm_sq {d : ℕ} (hd : 2 ≤ d) :
    ∑ i : Fin d, contrastVec d hd i ^ 2 = 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hterm : ∀ i : Fin d, contrastVec d hd i ^ 2 =
      (if i = i₀ then (1 : ℝ) else 0) + (if i = i₁ then 1 else 0) := fun i ↦ by
    change ((Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i - (Pi.single i₁ (1 : ℝ) : Fin d → ℝ) i) ^ 2 = _
    by_cases hi0 : i = i₀
    · subst hi0; simp [h01]
    · by_cases hi1 : i = i₁
      · subst hi1; simp [h01.symm]
      · simp [hi0, hi1]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp; norm_num

/-- **Theorem 1.10** (`\label{thm:concavity-gap2}`, isotropic orthant locus): at every equal
singular-value point `vecDiag d s` (`2 ≤ N`, `2 ≤ d`, `0 < s`), the intrinsic Riemannian Hessian
`TauCeti.Manifold.hessian` on `PosOrthantManifold N d hN` takes both strictly negative and
strictly positive values. -/
theorem hessian_dlnEntropy_indefinite_posOrthant {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {s : ℝ} (hs : 0 < s) :
    let p := toPosOrthantManifold (by omega : 1 ≤ N) (vecDiag d s) (fun _ ↦ by simpa using hs)
    ∃ v₁ v₂ : TangentSpace 𝓘(ℝ, Fin d → ℝ) p,
      TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyChamber N d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v₁ v₁ < 0 ∧
      0 < TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyChamber N d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v₂ v₂ := by
  intro p
  let v₁ : TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm (vecDiag d 1)
  let v₂ : TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm (contrastVec d hd)
  refine ⟨v₁, v₂, ?_, ?_⟩
  · rw [hessian_dlnEntropy_posOrthant_vecDiag_ones (N := N) (d := d) (by omega) (by omega) hs]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (by omega)) (riemThetaOneEntropy_neg hN hd hs)
  · rw [hessian_dlnEntropy_posOrthant_vecDiag_of_sum_eq_zero (N := N) (d := d)
      (by omega) (by omega) hs (contrastVec_sum hd), contrastVec_norm_sq hd]
    exact mul_pos zero_lt_two (riemThetaPerpEntropy_pos hN d hs)

/-- **Theorem 1.10** (`\label{thm:concavity-gap2}`, regular chamber interior): arbitrarily close to
every equal singular-value point `vecDiag d s` (`2 ≤ N`, `2 ≤ d`, `0 < s`), there exist points
`σ ∈ svChamberOpen d` at which the intrinsic Riemannian Hessian `TauCeti.Manifold.hessian` on
`SvChamberManifold N d hN` is indefinite. -/
theorem hessian_dlnEntropy_indefinite_svChamber_near_diag {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ (σ : Fin d → ℝ) (hσ : σ ∈ svChamberOpen d), ‖σ - vecDiag d s‖ < ε ∧
      let p := toSvChamberManifold (by omega : 1 ≤ N) σ hσ
      ∃ v₁ v₂ : TangentSpace 𝓘(ℝ, Fin d → ℝ) p,
        TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
          (dlnEntropyChamber N d ∘ (Subtype.val : svChamberOpenManifold d → Fin d → ℝ) ∘
            TauCeti.WithMetric.ofWithMetric) p v₁ v₁ < 0 ∧
        0 < TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
          (dlnEntropyChamber N d ∘ (Subtype.val : svChamberOpenManifold d → Fin d → ℝ) ∘
            TauCeti.WithMetric.ofWithMetric) p v₂ v₂ := by
  let σCurve : ℝ → Fin d → ℝ := fun δ i ↦ s + δ * ((d : ℝ) - (i : ℝ))
  have hCurve_mem : ∀ δ : ℝ, 0 < δ → σCurve δ ∈ svChamberOpen d := fun δ hδ ↦ by
    refine mem_svChamberOpen_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      dsimp only [σCurve]
      nlinarith
    · have hi_lt : (i : ℝ) < (d : ℝ) := Nat.cast_lt.mpr i.2
      dsimp only [σCurve]
      nlinarith
  have hCurve_tendsto : Tendsto σCurve (𝓝[>] (0 : ℝ)) (𝓝 (vecDiag d s)) := by
    have hcont : Continuous σCurve :=
      continuous_pi fun i ↦ continuous_const.add (continuous_id.mul continuous_const)
    have h0 : σCurve 0 = vecDiag d s := by ext i; simp [σCurve, vecDiag_apply]
    rw [← h0]
    exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  let Q : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun u σ ↦
    ∑ i : Fin d, ∑ j : Fin d, entropyRiemannianHessian N d σ i j * u i * u j
  have hQ_cont : ∀ u : Fin d → ℝ, ContinuousOn (Q u) (svChamber d) := fun u ↦
    continuousOn_sum_finset Finset.univ fun i _ ↦ continuousOn_sum_finset Finset.univ fun j _ ↦
      ((continuousOn_entropyRiemannianHessian_svChamber (by omega) i j).mul
        continuousOn_const).mul continuousOn_const
  have hQ_tendsto : ∀ u : Fin d → ℝ,
      Tendsto (fun δ ↦ Q u (σCurve δ)) (𝓝[>] (0 : ℝ)) (𝓝 (Q u (vecDiag d s))) := fun u ↦ by
    have hmaps : Filter.Tendsto σCurve (𝓝[>] (0 : ℝ)) (𝓝[svChamber d] (vecDiag d s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hCurve_tendsto
        (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
          svChamberOpen_subset_svChamber d (hCurve_mem δ (Set.mem_Ioi.mp hδ)))
    exact ((hQ_cont u) (vecDiag d s) (vecDiag_mem_svChamber hs)).tendsto.comp hmaps
  have hQ1_neg : Q (vecDiag d 1) (vecDiag d s) < 0 := by
    have hdot : Q (vecDiag d 1) (vecDiag d s) =
        vecDiag d 1 ⬝ᵥ (entropyRiemannianHessian N d (vecDiag d s) *ᵥ vecDiag d 1) := by
      simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot, entropyRiemannianHessian_vecDiag_mulVec_ones (by omega) (by omega) hs,
      dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, vecDiag_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_neg_of_neg_of_pos
      (riemThetaOneEntropy_neg hN hd hs) (Nat.cast_pos.mpr (by omega))
  have hQ2_pos : 0 < Q (contrastVec d hd) (vecDiag d s) := by
    have hdot : Q (contrastVec d hd) (vecDiag d s) =
        contrastVec d hd ⬝ᵥ (entropyRiemannianHessian N d (vecDiag d s) *ᵥ contrastVec d hd) := by
      simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot, entropyRiemannianHessian_vecDiag_mulVec_of_sum_eq_zero (by omega) (by omega) hs
      (contrastVec_sum hd), dotProduct_smul, smul_eq_mul]
    simp_rw [dotProduct, ← sq, contrastVec_norm_sq hd]
    exact mul_pos (riemThetaPerpEntropy_pos hN d hs) zero_lt_two
  have hdist_tendsto :
      Tendsto (fun δ : ℝ ↦ ‖σCurve δ - vecDiag d s‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hCurve_tendsto.sub (tendsto_const_nhds (x := vecDiag d s))).norm
    simpa only [sub_self, norm_zero] using h
  have hev_dist : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖σCurve δ - vecDiag d s‖ < ε :=
    hdist_tendsto.eventually (Iio_mem_nhds hε)
  have hev_Q1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Q (vecDiag d 1) (σCurve δ) < 0 :=
    (hQ_tendsto (vecDiag d 1)).eventually (Iio_mem_nhds hQ1_neg)
  have hev_Q2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < Q (contrastVec d hd) (σCurve δ) :=
    (hQ_tendsto (contrastVec d hd)).eventually (Ioi_mem_nhds hQ2_pos)
  obtain ⟨δ, hδ_pos, hδ_dist, hδ_Q1, hδ_Q2⟩ :=
    (eventually_mem_nhdsWithin.and (hev_dist.and (hev_Q1.and hev_Q2))).exists
  let σ := σCurve δ
  have hσ_mem : σ ∈ svChamberOpen d := hCurve_mem δ (Set.mem_Ioi.mp hδ_pos)
  refine ⟨σ, hσ_mem, hδ_dist, ?_⟩
  intro p
  let v₁ : TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm (vecDiag d 1)
  let v₂ : TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm (contrastVec d hd)
  refine ⟨v₁, v₂, ?_, ?_⟩
  · rw [hessian_dlnEntropy_svChamberManifold_eq (by omega) p v₁ v₁]
    simpa [v₁, Q, p] using hδ_Q1
  · rw [hessian_dlnEntropy_svChamberManifold_eq (by omega) p v₂ v₂]
    simpa [v₂, Q, p] using hδ_Q2

/-- **Theorem 1.10** (`\label{thm:concavity-gap2}`, matrix form): for `2 ≤ N`, `2 ≤ d`, and
`0 < s`, `-entropyRiemannianHessian N d (vecDiag d s)` is not positive semidefinite. -/
theorem not_posSemidef_neg_entropyRiemannianHessian_vecDiag {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    {s : ℝ} (hs : 0 < s) :
    ¬ (-entropyRiemannianHessian N d (vecDiag d s)).PosSemidef := by
  intro hpsd
  have hnonneg := hpsd.dotProduct_mulVec_nonneg (contrastVec d hd)
  rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial,
    entropyRiemannianHessian_vecDiag_mulVec_of_sum_eq_zero (by omega) (by omega) hs
      (contrastVec_sum hd),
    dotProduct_smul, smul_eq_mul] at hnonneg
  simp_rw [dotProduct, ← sq, contrastVec_norm_sq hd] at hnonneg
  have hneg : -(riemThetaPerpEntropy N d s * 2) < 0 :=
    neg_lt_zero.mpr (mul_pos (riemThetaPerpEntropy_pos hN d hs) zero_lt_two)
  linarith

/-- Boundary degeneracy at depth `N = 1`: `dlnEntropyChamber 1 d` vanishes identically, so
`entropyRiemannianHessian 1 d σ = 0` for every `σ : Fin d → ℝ`. -/
theorem entropyRiemannianHessian_one (d : ℕ) (σ : Fin d → ℝ) :
    entropyRiemannianHessian 1 d σ = 0 := by
  have hzero : dlnEntropyChamber 1 d = 0 := by
    funext τ
    simp [dlnEntropyChamber_def, phiN_def]
  ext i j
  simp [entropyRiemannianHessian_def, chamberRiemannianHessian_apply, hzero]

/-- Boundary degeneracy at depth `N = 1` for `TauCeti.Manifold.hessian` on `PosOrthantManifold`. -/
theorem hessian_dlnEntropy_posOrthant_one (d : ℕ) (p : PosOrthantManifold 1 d le_rfl)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyChamber 1 d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v w = 0 := by
  rw [hessian_dlnEntropy_posOrthantManifold_eq le_rfl p v w, entropyRiemannianHessian_one]
  simp

/-- Boundary degeneracy at width `d = 1`: `dlnEntropyChamber N 1` is constant, so
`entropyRiemannianHessian N 1 σ = 0` for every `N : ℕ` and `σ : Fin 1 → ℝ`. -/
theorem entropyRiemannianHessian_dim_one (N : ℕ) (σ : Fin 1 → ℝ) :
    entropyRiemannianHessian N 1 σ = 0 := by
  have hconst : dlnEntropyChamber N 1 = fun _ ↦
      ((N : ℝ) - 1) * TauCeti.orthogonalGroupVolume 1 := by
    funext τ
    simp [dlnEntropyChamber_def]
  ext i j
  simp [entropyRiemannianHessian_def, chamberRiemannianHessian_apply, hconst]

end Papers.arxiv_2512_06137
