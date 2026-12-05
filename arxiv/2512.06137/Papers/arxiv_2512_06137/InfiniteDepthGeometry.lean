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

public import Papers.arxiv_2512_06137.InfiniteDepthSubmersion

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Infinite-Depth Riemannian Geometry of `S_∞` and Refutation of Remark 1.4 for `thm:concavity-gap2`

Coordinate formula for the intrinsic Riemannian Hessian `∇²_{g^∞_σ} f` on the infinite-depth
chamber manifolds `(ℝ_{>0}^d, g^∞_σ)` and `(𝒮_d^∘, g^∞_σ)` (Remark 1.4 counterpart of Lemma 5.1),
its exact `2 × 2` positive-semidefinite block decomposition proving global geodesic convexity
`∇²_{g^∞_σ} S_∞(σ) ⪰ 0` everywhere on `(ℝ_{>0}^d, g^∞_σ)` and `(𝒮_d^∘, g^∞_σ)`, its equal-SV
spectrum (`θ_1^{Riem}(S_∞) = 0`, `θ_⊥^{Riem}(S_∞) = d / (6 s^2) > 0`), and a verified
standard-Lean-axioms refutation of Remark 1.4 (`:308`) for `thm:concavity-gap2`
(`arXiv:2512.06137v1`).

## Main declarations

* `Papers.arxiv_2512_06137.chamberInfRiemannianHessian`,
  `Papers.arxiv_2512_06137.entropyInfRiemannianHessian`: coordinate Riemannian Hessian matrices
  `(∇²_{g^∞_σ} f)_{ij} = ∂_{σ_i σ_j} f + δ_{ij} σ_i⁻¹ ∂_{σ_i} f`.
* `Papers.arxiv_2512_06137.hessian_posOrthantInfManifold_eq`,
  `Papers.arxiv_2512_06137.hessian_svChamberInfManifold_eq`,
  `Papers.arxiv_2512_06137.continuousOn_entropyInfRiemannianHessian_svChamber`: identification of
  `TauCeti.Manifold.hessian` on `PosOrthantInfManifold` and `SvChamberInfManifold` and continuity
  across coincidences.
* `Papers.arxiv_2512_06137.posSemidef_entropyInfRiemannianHessian`,
  `Papers.arxiv_2512_06137.hessian_dlnEntropyInf_posOrthant_nonneg`,
  `Papers.arxiv_2512_06137.hessian_dlnEntropyInf_svChamber_nonneg`: global positive
  semidefiniteness (geodesic convexity of `S_∞` in `g^∞_σ`).
* `Papers.arxiv_2512_06137.riemThetaOneEntropyInf`,
  `Papers.arxiv_2512_06137.riemThetaPerpEntropyInf`,
  `Papers.arxiv_2512_06137.remark_inf_concavity_gap2_false`: exact equal-SV eigenvalues `0` and
  `d / (6 s^2) > 0`, proving that `thm:concavity-gap2` does NOT extend to `S_∞` as claimed in
  Remark 1.4 (`chen_kotwal_menon-v2.tex:308`).

## Source correspondence

* Remark 1.4 (`chen_kotwal_menon-v2.tex`, lines 296–309) applied to:
  - Lemma 5.1 (`\label{lem:riem-hess-entropy}`): `chamberInfRiemannianHessian`,
    `hessian_posOrthantInfManifold_eq`, `hessian_svChamberInfManifold_eq`,
    `continuousOn_entropyInfRiemannianHessian_svChamber`.
  - Lemma 5.2 (`\label{lem:riem-equal-sv}`): `riemThetaOneEntropyInf`, `riemThetaPerpEntropyInf`,
    `entropyInfRiemannianHessian_vecDiag_entries`.
  - Theorem 1.10 (`\label{thm:concavity-gap2}`): refuted for `S_∞` by
    `posSemidef_entropyInfRiemannianHessian`, `hessian_dlnEntropyInf_posOrthant_nonneg`,
    `hessian_dlnEntropyInf_svChamber_nonneg`, and `remark_inf_concavity_gap2_false`.

## Formalization notes

* Remark 1.4 (`chen_kotwal_menon-v2.tex:308`) asserts that *"All the theorems in this paper
  continue to hold with these modifications in the infinite-depth regime."* This is false for
  Theorem 1.10 (`\label{thm:concavity-gap2}`, `lines 458–461`): `g^∞_σ = ∑ σ_i^{-2} dσ_i^2`
  flattens under `x_i = log σ_i`, turning `S_∞` globally geodesically convex
  (`∇²_{g^∞_σ} S_∞(σ) ⪰ 0` everywhere, with equal-SV eigenvalues `θ_1(S_∞) = 0` and
  `θ_⊥(S_∞) = d/(6 s^2) > 0`), rather than indefinite near equal singular values. See
  `README.md#formalization-notes`
  §5 (`remark_inf_concavity_gap2_false`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Bundle Filter Function Manifold Matrix TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Coordinate Infinite-Depth Riemannian Hessian and Continuity -/

/-- Coordinate matrix of the infinite-depth Riemannian Hessian `∇²_{g^∞_σ} f` on
`(ℝ_{>0}^d, g^∞_σ)`: `(∇²_{g^∞_σ} f)_{ij} = ∂²f/(∂σ_i ∂σ_j) + δ_{ij} σ_i⁻¹ ∂f/∂σ_i`. -/
def chamberInfRiemannianHessian (d : ℕ) (f : (Fin d → ℝ) → ℝ) (σ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ f) σ (Pi.single i 1) (Pi.single j 1) +
      if i = j then (σ i)⁻¹ * fderiv ℝ f σ (Pi.single i 1) else 0

theorem chamberInfRiemannianHessian_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) (σ : Fin d → ℝ) :
    chamberInfRiemannianHessian d f σ = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ f) σ (Pi.single i 1) (Pi.single j 1) +
        if i = j then (σ i)⁻¹ * fderiv ℝ f σ (Pi.single i 1) else 0 := by rfl

@[simp]
theorem chamberInfRiemannianHessian_apply (d : ℕ) (f : (Fin d → ℝ) → ℝ) (σ : Fin d → ℝ)
    (i j : Fin d) :
    chamberInfRiemannianHessian d f σ i j =
      fderiv ℝ (fderiv ℝ f) σ (Pi.single i 1) (Pi.single j 1) +
        if i = j then (σ i)⁻¹ * fderiv ℝ f σ (Pi.single i 1) else 0 := by rfl

/-- Coordinate Riemannian Hessian `∇²_{g^∞_σ} S_∞(σ)` of `dlnEntropyInfChamber d`. -/
def entropyInfRiemannianHessian (d : ℕ) (σ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  chamberInfRiemannianHessian d (dlnEntropyInfChamber d) σ

theorem entropyInfRiemannianHessian_def (d : ℕ) (σ : Fin d → ℝ) :
    entropyInfRiemannianHessian d σ = chamberInfRiemannianHessian d (dlnEntropyInfChamber d) σ := by
  rfl

theorem entropyInfRiemannianHessian_eq_euclidean_add_diag (d : ℕ) (σ : Fin d → ℝ) :
    entropyInfRiemannianHessian d σ =
      entropyInfEuclideanHessian d σ + Matrix.diagonal fun i : Fin d ↦
        (σ i)⁻¹ * fderiv ℝ (dlnEntropyInfChamber d) σ (Pi.single i 1) := by
  ext i j
  simp only [entropyInfRiemannianHessian_def, chamberInfRiemannianHessian_apply, Matrix.add_apply,
    entropyInfEuclideanHessian_apply, Matrix.diagonal_apply]

theorem continuousOn_chamberInfRiemannianHessian {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {S : Set (Fin d → ℝ)} (hS : ∀ σ ∈ S, ∀ i : Fin d, 0 < σ i)
    (hf1 : ContinuousOn (fun σ : Fin d → ℝ ↦ fderiv ℝ f σ) S)
    (hf2 : ContinuousOn (fun σ : Fin d → ℝ ↦ fderiv ℝ (fderiv ℝ f) σ) S)
    (i j : Fin d) :
    ContinuousOn (fun σ : Fin d → ℝ ↦ chamberInfRiemannianHessian d f σ i j) S := by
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
    simpa [chamberInfRiemannianHessian_apply] using h2.fun_add (hinv.mul h1)
  · simpa [chamberInfRiemannianHessian_apply, hij] using h2

private lemma continuousOn_sum_finset_geomInf {α X F : Type*} [TopologicalSpace X]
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

theorem continuousOn_entropyInfRiemannianHessian_svChamber (d : ℕ) (i j : Fin d) :
    ContinuousOn (fun σ : Fin d → ℝ ↦ entropyInfRiemannianHessian d σ i j) (svChamber d) := by
  have hf1 : ContinuousOn (fun σ : Fin d → ℝ ↦ fderiv ℝ (dlnEntropyInfChamber d) σ)
      (svChamber d) :=
    fun σ hσ ↦ (hasFDerivAt_fderiv_dlnEntropyInfChamber
      (mem_svChamber_iff.mp hσ).2).continuousAt.continuousWithinAt
  have hf2 : ContinuousOn (fun σ : Fin d → ℝ ↦
      fderiv ℝ (fderiv ℝ (dlnEntropyInfChamber d)) σ) (svChamber d) := by
    have hmat : ContinuousOn (fun σ : Fin d → ℝ ↦
        ∑ a : Fin d, ∑ b : Fin d, entropyInfEuclideanHessian d σ a b •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a).smulRight
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b)) (svChamber d) :=
      continuousOn_sum_finset_geomInf Finset.univ fun a _ ↦
        continuousOn_sum_finset_geomInf Finset.univ fun b _ ↦
          ((continuousOn_pi.mp ((continuousOn_pi.mp
            (continuousOn_entropyInfEuclideanHessian_svChamber d)) a)) b).smul
            continuousOn_const
    refine hmat.congr fun σ _ ↦ ?_
    ext u v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [fderiv_fderiv_dlnEntropyInfChamber_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  exact continuousOn_chamberInfRiemannianHessian (fun _ h ↦ (mem_svChamber_iff.mp h).2)
    hf1 hf2 i j

/-! ### 2. Smooth Ambient Extension and Identification of `TauCeti.Manifold.hessian` -/

private def clampPosInf (c t : ℝ) : ℝ :=
  c + Real.smoothTransition (t / c - 1) * (t - c)

private lemma clampPosInf_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 < clampPosInf c t := by
  dsimp only [clampPosInf]
  rcases le_or_gt t c with htc | hct
  · have harg : t / c - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hc).mpr htc)
    rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul, add_zero]; exact hc
  · have hnonneg := mul_nonneg (Real.smoothTransition.nonneg (t / c - 1)) (sub_pos.mpr hct).le
    linarith

private lemma clampPosInf_eq_self {c t : ℝ} (hc : 0 < c) (ht : 2 * c ≤ t) :
    clampPosInf c t = t := by
  have harg : 1 ≤ t / c - 1 := by
    have : 2 ≤ t / c := (le_div_iff₀ hc).mpr (by linarith)
    linarith
  dsimp only [clampPosInf]
  rw [Real.smoothTransition.one_of_one_le harg, one_mul]; ring

private lemma contDiff_clampPosInf (c : ℝ) : ContDiff ℝ ∞ (clampPosInf c) := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  exact contDiff_const.add
    ((hst.comp ((contDiff_id.div_const c).sub contDiff_const)).mul (contDiff_id.sub contDiff_const))

private def gInfExtBilin (d : ℕ) (c : ℝ) (σ : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  chamberMetricInfBilin d (fun i ↦ clampPosInf c (σ i))

private lemma gInfExtBilin_eq_chamberMetricInfBilin {d : ℕ} {c : ℝ} (hc : 0 < c)
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 2 * c ≤ σ i) :
    gInfExtBilin d c σ = chamberMetricInfBilin d σ := by
  dsimp only [gInfExtBilin]
  congr 1; funext i; exact clampPosInf_eq_self hc (hσ i)

private lemma gInfExtBilin_eqOn {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Set.EqOn (gInfExtBilin d c) (chamberMetricInfBilin d) {σ : Fin d → ℝ | ∀ i, 2 * c < σ i} :=
  fun _ hσ ↦ gInfExtBilin_eq_chamberMetricInfBilin hc fun i ↦ (hσ i).le

private lemma contDiff_gInfExtBilin (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ ∞ (gInfExtBilin d c) := by
  have hcomp : ContDiff ℝ ∞ (fun σ : Fin d → ℝ ↦ fun i ↦ clampPosInf c (σ i)) :=
    contDiff_pi.mpr fun i ↦
      (contDiff_clampPosInf c).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff
  refine (contDiffOn_chamberMetricInfBilin d (k := ∞)).comp_contDiff hcomp fun σ ↦ ?_
  exact mem_posOrthantOpen_iff.mpr fun j ↦ clampPosInf_pos hc (σ j)

private lemma gInfExtBilin_symm (d : ℕ) (c : ℝ) (σ v w : Fin d → ℝ) :
    gInfExtBilin d c σ v w = gInfExtBilin d c σ w v := by
  simp only [gInfExtBilin, chamberMetricInfBilin_apply]
  exact chamberMetricInf_symm d _ v w

private lemma gInfExtBilin_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (σ v : Fin d → ℝ)
    (hv : v ≠ 0) : 0 < gInfExtBilin d c σ v v := by
  simp only [gInfExtBilin, chamberMetricInfBilin_apply]
  exact chamberMetricInf_pos (fun i ↦ clampPosInf_pos hc (σ i)) hv

private def gInfExtTopMetric (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : (⊤ : Opens (Fin d → ℝ)) ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  openSubmanifoldRiemannianMetric (⊤ : Opens (Fin d → ℝ)) (gInfExtBilin d c)
    (contDiff_gInfExtBilin d hc).contDiffOn (fun _ _ ↦ gInfExtBilin_symm d c _)
    (fun _ _ ↦ gInfExtBilin_pos hc _)

private def toTopOpenInf {F : Type*} [TopologicalSpace F] (x : F) : (⊤ : Opens F) :=
  ⟨x, Set.mem_univ x⟩

private lemma contMDiff_toTopOpenInf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) k (toTopOpenInf (F := F)) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (⊤ : Opens F)]
  exact contMDiff_id

private lemma mfderiv_toTopOpenInf_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (toTopOpenInf (F := F)) x v = v := by
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply
    (I := 𝓘(ℝ, F)) (J := 𝓘(ℝ, F)) (U := (⊤ : Opens F)) (f := toTopOpenInf) (x := x) v
  rw [show (Subtype.val : (⊤ : Opens F) → F) ∘ toTopOpenInf = id from rfl, mfderiv_id,
    ContinuousLinearMap.id_apply] at h1
  exact h1.symm

private lemma mfderiv_toTopOpenInf_injective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : F) : Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (toTopOpenInf (F := F)) x) :=
  fun v w h ↦ by rwa [mfderiv_toTopOpenInf_apply, mfderiv_toTopOpenInf_apply] at h

private def gInfExtMetric (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : Fin d → ℝ ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  (gInfExtTopMetric d hc).pullback toTopOpenInf contMDiff_toTopOpenInf
    mfderiv_toTopOpenInf_injective

private lemma gInfExtMetric_inner {d : ℕ} {c : ℝ} (hc : 0 < c)
    (y : Fin d → ℝ) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :
    (gInfExtMetric d hc).inner y v w = gInfExtBilin d c y
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) y v)
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) y w) := by
  rw [gInfExtMetric, ContMDiffRiemannianMetric.pullback_inner, gInfExtTopMetric,
    openSubmanifoldRiemannianMetric_inner, mfderiv_toTopOpenInf_apply, mfderiv_toTopOpenInf_apply]
  rfl

private lemma fderiv_chamberMetricInfBilin_apply {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i : Fin d, 0 < σ i) (u v w : Fin d → ℝ) :
    fderiv ℝ (chamberMetricInfBilin d) σ u v w =
      ∑ i : Fin d, (-2 : ℝ) * σ i ^ (-3 : ℝ) * u i * v i * w i := by
  have hdiff : DifferentiableAt ℝ (chamberMetricInfBilin d) σ :=
    ((contDiffOn_chamberMetricInfBilin d (k := 1)).contDiffAt
      ((posOrthantOpen d).isOpen.mem_nhds (mem_posOrthantOpen_iff.mpr hpos))).differentiableAt
      (by simp)
  let ev : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) v)
  have hev : HasFDerivAt (fun τ : Fin d → ℝ ↦ chamberMetricInfBilin d τ v w)
      (ev.comp (fderiv ℝ (chamberMetricInfBilin d) σ)) σ :=
    ev.hasFDerivAt.comp σ hdiff.hasFDerivAt
  have hterm : ∀ i : Fin d, HasFDerivAt
      (fun τ : Fin d → ℝ ↦ τ i ^ (-2 : ℝ) * v i * w i)
      (((-2 : ℝ) * σ i ^ (-3 : ℝ) * v i * w i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := fun i ↦ by
    have hd := Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl (hpos i).ne')
    have hm := (hd.mul_const (v i)).mul_const (w i)
    have hc := hm.comp_hasFDerivAt σ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
    refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext z; simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [show (-2 : ℝ) - 1 = -3 by ring]
  have hsum : HasFDerivAt (fun τ : Fin d → ℝ ↦ chamberMetricInfBilin d τ v w)
      (∑ i : Fin d, ((-2 : ℝ) * σ i ^ (-3 : ℝ) * v i * w i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) σ := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only; rw [chamberMetricInfBilin_apply, chamberMetricInf_def]
  have heq := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L u) (hev.unique hsum)
  simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul] at heq
  rw [heq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma christoffelSecondKind_gInfExtBilin {d : ℕ} {c : ℝ} (hc : 0 < c)
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 2 * c < σ i) (u v : Fin d → ℝ) (i : Fin d) :
    TauCeti.Manifold.christoffelSecondKind (gInfExtBilin d c) σ u v i =
      -(σ i)⁻¹ * u i * v i := by
  have hpos : ∀ j : Fin d, 0 < σ j := fun j ↦ lt_trans (by positivity) (hσ j)
  let A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ∑ m : Fin d,
      ((-(σ m)⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m).smulRight
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m).smulRight
          (Pi.single m (1 : ℝ)))
  have hA_apply : ∀ a b : Fin d → ℝ, ∀ m : Fin d, A a b m = -(σ m)⁻¹ * a m * b m := fun a b m ↦ by
    simp only [A, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.smul_apply]
    rw [Finset.sum_eq_single m]
    · simp only [Pi.single_eq_same]; ring
    · intro k _ hkm; simp [Pi.single_eq_of_ne hkm.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  have hsymm : (gInfExtBilin d c σ).toBilinForm.IsSymm :=
    ContinuousLinearMap.isSymm_toBilinForm_iff.mpr fun a b ↦ gInfExtBilin_symm d c σ a b
  have hnd : (gInfExtBilin d c σ).toBilinForm.Nondegenerate :=
    ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.mp
      (ContinuousLinearMap.isInvertible_of_pos fun a ha ↦ gInfExtBilin_pos hc σ a ha)
  have hA_symm : ∀ a b, A a b = A b a := fun a b ↦ by
    ext m; rw [hA_apply, hA_apply]; ring
  have hf_eq : fderiv ℝ (gInfExtBilin d c) σ = fderiv ℝ (chamberMetricInfBilin d) σ := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    refine Filter.eventually_of_mem ?_ fun y hy ↦ gInfExtBilin_eqOn hc hy
    rw [show {τ : Fin d → ℝ | ∀ j, 2 * c < τ j} =
        ⋂ j : Fin d, {τ : Fin d → ℝ | 2 * c < τ j} by ext; simp]
    exact (isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (continuous_apply j)).mem_nhds (Set.mem_iInter.mpr hσ)
  have hcomp : ∀ a b d' : Fin d → ℝ,
      fderiv ℝ (gInfExtBilin d c) σ a b d' =
        gInfExtBilin d c σ (A a b) d' + gInfExtBilin d c σ b (A a d') := fun a b d' ↦ by
    rw [hf_eq, fderiv_chamberMetricInfBilin_apply hpos,
      gInfExtBilin_eq_chamberMetricInfBilin hc fun j ↦ (hσ j).le,
      chamberMetricInfBilin_apply, chamberMetricInfBilin_apply, chamberMetricInf_def,
      chamberMetricInf_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hA_apply a b m, hA_apply a d' m]
    have hpow : σ m ^ (-2 : ℝ) * (σ m)⁻¹ = σ m ^ (-3 : ℝ) := by
      rw [← Real.rpow_neg_one (σ m), ← Real.rpow_add (hpos m)]
      congr 1; norm_num
    calc
      (-2 : ℝ) * σ m ^ (-3 : ℝ) * a m * b m * d' m
          = (-2 : ℝ) * (σ m ^ (-2 : ℝ) * (σ m)⁻¹) * a m * b m * d' m := by rw [hpow]
      _ = σ m ^ (-2 : ℝ) * (-(σ m)⁻¹ * a m * b m) * d' m +
          σ m ^ (-2 : ℝ) * b m * (-(σ m)⁻¹ * a m * d' m) := by ring
  rw [← TauCeti.Manifold.eq_christoffelSecondKind_of_fderiv_apply_eq hsymm hnd hA_symm hcomp]
  exact hA_apply u v i

private lemma hessian_chamberInfOpen_eq {d : ℕ} (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ)))
    (gU : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : U ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ))
    (hgU_inner : ∀ (q : U) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) q),
      gU.inner q v w = chamberMetricInf d q.1
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) q v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) q w))
    {f : (Fin d → ℝ) → ℝ} (p : TauCeti.WithMetric gU)
    (hf : ContDiffAt ℝ 2 f p.ofWithMetric.1)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (f ∘ (Subtype.val : U → (Fin d → ℝ)) ∘ TauCeti.WithMetric.ofWithMetric) p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        chamberInfRiemannianHessian d f p.ofWithMetric.1 i j *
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
    have hle := Finset.inf'_le σ₀ (Finset.mem_univ i); dsimp only [c]; linarith
  let Wset : Set (Fin d → ℝ) := (U : Set (Fin d → ℝ)) ∩ {σ | ∀ i : Fin d, 2 * c < σ i}
  have hW_open : IsOpen Wset := by
    refine U.isOpen.inter ?_
    rw [show {σ : Fin d → ℝ | ∀ i : Fin d, 2 * c < σ i} =
        ⋂ i : Fin d, {σ : Fin d → ℝ | 2 * c < σ i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  let W : Opens (Fin d → ℝ) := ⟨Wset, hW_open⟩
  let pW : W := ⟨σ₀, ⟨p.ofWithMetric.2, hσ₀_gt⟩⟩
  let gE := gInfExtMetric d hc_pos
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
      rw [gInfExtMetric_inner, gInfExtBilin_eqOn hc_pos q.2.2, chamberMetricInfBilin_apply]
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
            (TauCeti.Manifold.christoffelSecondKind (gInfExtBilin d c) σ₀
              (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
              (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w)) :=
    TauCeti.Manifold.hessian_model_space_eq_fderiv_sub_christoffelSecondKind
      (g := gInfExtBilin d c) (fun y a b ↦ gInfExtMetric_inner hc_pos y a b)
      hf _ _
  rw [hStep1, hStep2, hStep3, hStep4]
  let ξ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v
  let η := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w
  have hξ : ξ = ∑ i : Fin d, ξ i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hη : η = ∑ j : Fin d, η j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hΓ : TauCeti.Manifold.christoffelSecondKind (gInfExtBilin d c) σ₀ ξ η =
      ∑ i : Fin d, (-(σ₀ i)⁻¹ * ξ i * η i) • Pi.single i (1 : ℝ) := by
    ext i
    rw [christoffelSecondKind_gInfExtBilin hc_pos hσ₀_gt ξ η i, Finset.sum_apply,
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
  have hD1 : fderiv ℝ f σ₀ (TauCeti.Manifold.christoffelSecondKind (gInfExtBilin d c) σ₀ ξ η) =
      ∑ i : Fin d, (-(σ₀ i)⁻¹ * fderiv ℝ f σ₀ (Pi.single i 1)) * ξ i * η i := by
    rw [hΓ, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [hD2, hD1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [chamberInfRiemannianHessian_apply, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change _ - _ = _ + (σ₀ i)⁻¹ * fderiv ℝ f σ₀ (Pi.single i 1) * ξ i * η i
  ring

theorem contDiffAt_dlnEntropyInfChamber_two {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i : Fin d, 0 < σ i) :
    ContDiffAt ℝ 2 (dlnEntropyInfChamber d) σ :=
  (analyticAt_dlnEntropyInfChamber hpos).contDiffAt

/-- **Lemma 5.1 infinite-depth counterpart**: Riemannian Hessian of a `C²` function `f` on
`PosOrthantInfManifold d` in coordinates. -/
theorem hessian_posOrthantInfManifold_eq {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (p : PosOrthantInfManifold d) (hf : ContDiffAt ℝ 2 f p.ofWithMetric.1)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (f ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘ TauCeti.WithMetric.ofWithMetric)
        p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        chamberInfRiemannianHessian d f p.ofWithMetric.1 i j *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w j :=
  hessian_chamberInfOpen_eq (posOrthantOpen d) (fun _ h ↦ h) (posOrthantInfRiemannianMetric d)
    (fun q a b ↦ posOrthantInfRiemannianMetric_inner q a b) p hf v w

/-- **Lemma 5.1 infinite-depth counterpart**: Riemannian Hessian of a `C²` function `f` on
`SvChamberInfManifold d` in coordinates. -/
theorem hessian_svChamberInfManifold_eq {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (p : SvChamberInfManifold d) (hf : ContDiffAt ℝ 2 f p.ofWithMetric.1)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (f ∘ (Subtype.val : svChamberOpenManifold d → Fin d → ℝ) ∘ TauCeti.WithMetric.ofWithMetric)
        p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        chamberInfRiemannianHessian d f p.ofWithMetric.1 i j *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w j :=
  hessian_chamberInfOpen_eq (svChamberOpenManifold d)
    (fun _ h ↦ svChamberOpen_subset_posOrthant d (mem_svChamberOpenManifold_iff.mp h))
    (svChamberInfRiemannianMetric d) (fun q a b ↦ svChamberInfRiemannianMetric_inner q a b)
    p hf v w

/-- Intrinsic Riemannian Hessian of `dlnEntropyInfChamber d` on `PosOrthantInfManifold d`. -/
theorem hessian_dlnEntropyInf_posOrthantManifold_eq {d : ℕ}
    (p : PosOrthantInfManifold d) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyInfChamber d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        entropyInfRiemannianHessian d p.ofWithMetric.1 i j *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w j :=
  hessian_posOrthantInfManifold_eq p
    (contDiffAt_dlnEntropyInfChamber_two (mem_posOrthantOpen_iff.mp p.ofWithMetric.2)) v w

/-- Intrinsic Riemannian Hessian of `dlnEntropyInfChamber d` on `SvChamberInfManifold d`. -/
theorem hessian_dlnEntropyInf_svChamberManifold_eq {d : ℕ}
    (p : SvChamberInfManifold d) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyInfChamber d ∘ (Subtype.val : svChamberOpenManifold d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v w =
      ∑ i : Fin d, ∑ j : Fin d,
        entropyInfRiemannianHessian d p.ofWithMetric.1 i j *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i *
          tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w j :=
  hessian_svChamberInfManifold_eq p
    (contDiffAt_dlnEntropyInfChamber_two (mem_posOrthantOpen_iff.mp
      (svChamberOpen_subset_posOrthant d (mem_svChamberOpenManifold_iff.mp p.ofWithMetric.2))))
    v w

/-! ### 3. Global Geodesic Convexity of `S_∞` in `g^∞_σ` (`∇²_{g^∞_σ} S_∞(σ) ⪰ 0`) -/

private lemma qInf_add_inv_mul_rInf_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    qInf a b + a⁻¹ * rInf a b = -(b / a) * pInf a b := by
  by_cases hab : a = b
  · subst hab
    simp only [qInf_self, rInf_self, pInf_self, div_self ha.ne']
    field_simp [ha.ne']; ring
  · rw [qInf_of_ne hab, rInf_of_ne hab, pInf_of_ne hab]
    have hlog : Real.log (a ^ 2) - Real.log (b ^ 2) = 2 * Real.log (a / b) := by
      rw [Real.log_pow, Real.log_pow, Real.log_div ha.ne' hb.ne']; push_cast; ring
    have ha2b2 : a ^ 2 - b ^ 2 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    have hlog_ne : Real.log (a / b) ≠ 0 := fun h0 ↦ by
      have heq := Real.exp_log (div_pos ha hb)
      rw [h0, Real.exp_zero] at heq
      exact hab ((div_eq_one_iff_eq hb.ne').mp heq.symm)
    rw [hlog]
    field_simp [ha.ne', hb.ne', ha2b2, hlog_ne]
    ring

/-- Rank-1 positive-semidefinite `2 × 2` Riemannian block of `∇²_{g^∞_σ} S_∞(σ)`. -/
def riemBlockInf {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-pInf (σ i) (σ j)) • ![![σ j / σ i, (-1 : ℝ)], ![(-1 : ℝ), σ i / σ j]]

private lemma riemBlockInf_entries {d : ℕ} {i j : Fin d} {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    riemBlockInf i j σ 0 0 = qInf (σ i) (σ j) + (σ i)⁻¹ * rInf (σ i) (σ j) ∧
      riemBlockInf i j σ 0 1 = pInf (σ i) (σ j) ∧
      riemBlockInf i j σ 1 0 = pInf (σ i) (σ j) ∧
      riemBlockInf i j σ 1 1 = qInf (σ j) (σ i) + (σ j)⁻¹ * rInf (σ j) (σ i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [riemBlockInf, smul_eq_mul, qInf_add_inv_mul_rInf_eq hi hj]; ring
  · simp [riemBlockInf]
  · simp [riemBlockInf]
  · simp [riemBlockInf, smul_eq_mul, qInf_add_inv_mul_rInf_eq hj hi, pInf_symm hi hj]; ring

/-- Exact `2 × 2` rank-1 positive-semidefinite block decomposition of
`entropyInfRiemannianHessian d σ`. -/
theorem entropyInfRiemannianHessian_eq_sum_blocks {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) :
    entropyInfRiemannianHessian d σ =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, iotaPair i j * riemBlockInf i j σ * (iotaPair i j)ᵀ := by
  have hdiag_split : Matrix.diagonal (fun i : Fin d ↦
      (σ i)⁻¹ * fderiv ℝ (dlnEntropyInfChamber d) σ (Pi.single i 1)) =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        iotaPair i j *
          Matrix.diagonal ![(σ i)⁻¹ * rInf (σ i) (σ j), (σ j)⁻¹ * rInf (σ j) (σ i)] *
          (iotaPair i j)ᵀ := by
    have hdiag_entry : ∀ i j k l : Fin d,
        (iotaPair i j *
          Matrix.diagonal ![(σ i)⁻¹ * rInf (σ i) (σ j), (σ j)⁻¹ * rInf (σ j) (σ i)] *
          (iotaPair i j)ᵀ) k l =
          (if k = i ∧ l = i then (σ i)⁻¹ * rInf (σ i) (σ j) else 0) +
          (if k = j ∧ l = j then (σ j)⁻¹ * rInf (σ j) (σ i) else 0) := fun i j k l ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.transpose_apply, iotaPair_apply_zero, iotaPair_apply_one,
        Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, eq_self, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, add_zero, zero_add]
      congr 1
      · by_cases h1 : k = i <;> by_cases h2 : l = i <;> simp [h1, h2]
      · by_cases h1 : k = j <;> by_cases h2 : l = j <;> simp [h1, h2]
    ext k l; rw [Matrix.diagonal_apply, Matrix.sum_apply]; simp_rw [Matrix.sum_apply, hdiag_entry]
    by_cases hkl : k = l
    · subst hkl
      simp only [eq_self, ↓reduceIte, and_self]
      rw [partial_dlnEntropyInfChamber_eq hpos k, Finset.mul_sum]
      have h1 : (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          if k = i then (σ i)⁻¹ * rInf (σ i) (σ j) else 0) =
          ∑ j ∈ Finset.Ioi k, (σ k)⁻¹ * rInf (σ k) (σ j) := by
        rw [Finset.sum_eq_single k]; · simp
        · intro i _ hik; simp [Ne.symm hik]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      have h2 : (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          if k = j then (σ j)⁻¹ * rInf (σ j) (σ i) else 0) =
          ∑ i ∈ Finset.Iio k, (σ k)⁻¹ * rInf (σ k) (σ i) := by
        have hinner : ∀ i : Fin d,
            (∑ j ∈ Finset.Ioi i, if k = j then (σ j)⁻¹ * rInf (σ j) (σ i) else 0) =
              if i < k then (σ k)⁻¹ * rInf (σ k) (σ i) else 0 := fun i ↦ by
          by_cases hik : i < k
          · rw [Finset.sum_eq_single k]; · simp [hik]
            · intro j _ hjk; simp [Ne.symm hjk]
            · intro hk; exact False.elim (hk (Finset.mem_Ioi.mpr hik))
          · simp only [hik, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
              simp [show k ≠ j from fun h ↦ hik (h ▸ Finset.mem_Ioi.mp hj)]
        simp_rw [hinner, ← Finset.sum_filter]; congr 1; ext i; simp
      have hunion : Finset.Ioi k ∪ Finset.Iio k = Finset.univ.erase k := by
        ext m; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
      have hdisj : Disjoint (Finset.Ioi k) (Finset.Iio k) :=
        Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
          lt_asymm (Finset.mem_Ioi.mp hm1) (Finset.mem_Iio.mp hm2)
      simp_rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_union hdisj, hunion]
    · simp only [hkl, ↓reduceIte]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [show ¬ (k = i ∧ l = i) from fun h ↦ hkl (h.1.trans h.2.symm),
          show ¬ (k = j ∧ l = j) from fun h ↦ hkl (h.1.trans h.2.symm)]
  rw [entropyInfRiemannianHessian_eq_euclidean_add_diag,
    entropyInfEuclideanHessian_eq_sum_blocks hpos, hdiag_split, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  rcases riemBlockInf_entries (hpos i) (hpos j) with ⟨h00, h01, h10, h11⟩
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [hessianBlockInf_zero_zero, hessianBlockInf_zero_one,
      hessianBlockInf_one_zero, hessianBlockInf_one_one, h00, h01, h10, h11]

/-- Rank-1 outer-product form of `riemBlockInf`:
`riemBlockInf i j σ = -(σ_i σ_j p_∞(σ_i, σ_j)) [σ_i⁻¹, -σ_j⁻¹] [σ_i⁻¹, -σ_j⁻¹]ᵀ`. -/
theorem riemBlockInf_eq_vecMulVec {d : ℕ} (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    riemBlockInf i j σ =
      (-(σ i * σ j * pInf (σ i) (σ j))) •
        Matrix.vecMulVec ![(σ i)⁻¹, -(σ j)⁻¹] ![(σ i)⁻¹, -(σ j)⁻¹] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [riemBlockInf] <;> field_simp [hi.ne', hj.ne']

/-- Symmetry (`IsHermitian` over `ℝ`) of `riemBlockInf i j σ`. -/
theorem isHermitian_riemBlockInf {d : ℕ} (i j : Fin d) (σ : Fin d → ℝ) :
    (riemBlockInf i j σ).IsHermitian := by
  ext r c
  rw [Matrix.conjTranspose_apply, star_trivial]
  fin_cases r <;> fin_cases c <;> simp [riemBlockInf]

/-- Every `2 × 2` Riemannian block `riemBlockInf i j σ` (`0 < σ i, σ j`) is positive
semidefinite. -/
theorem posSemidef_riemBlockInf {d : ℕ} (i j : Fin d) {σ : Fin d → ℝ}
    (hi : 0 < σ i) (hj : 0 < σ j) :
    (riemBlockInf i j σ).PosSemidef := by
  rw [riemBlockInf_eq_vecMulVec i j hi hj]
  have hpsd :
      (Matrix.vecMulVec (![(σ i)⁻¹, -(σ j)⁻¹] : Fin 2 → ℝ)
        (star (![(σ i)⁻¹, -(σ j)⁻¹] : Fin 2 → ℝ))).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  rw [star_trivial] at hpsd
  have hp : pInf (σ i) (σ j) < 0 := pInf_neg hi hj
  exact hpsd.smul (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hj).le hp.le))

/-- Exact sum-of-squares quadratic form of `entropyInfRiemannianHessian d σ`:
`v ⬝ᵥ (∇²_{g^∞_σ} S_∞(σ) *ᵥ v) = ∑_{i < j} (-σ_i σ_j p_∞(σ_i, σ_j)) (v_i / σ_i - v_j / σ_j)^2`.
-/
theorem entropyInfRiemannianHessian_quadForm_eq {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (v : Fin d → ℝ) :
    v ⬝ᵥ (entropyInfRiemannianHessian d σ *ᵥ v) =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        (-(σ i * σ j * pInf (σ i) (σ j))) * (v i / σ i - v j / σ j) ^ 2 := by
  rw [entropyInfRiemannianHessian_eq_sum_blocks hpos, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvi := (hpos i).ne'; have hvj := (hpos j).ne'
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    iotaPair_transpose_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
    iotaPair_transpose_mulVec]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp [riemBlockInf]
  field_simp [hvi, hvj]
  ring

/-- Symmetry (`IsHermitian` over `ℝ`) of `entropyInfRiemannianHessian d σ`. -/
theorem isHermitian_entropyInfRiemannianHessian {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) : (entropyInfRiemannianHessian d σ).IsHermitian := by
  rw [entropyInfRiemannianHessian_eq_euclidean_add_diag]
  refine (isHermitian_entropyInfEuclideanHessian hpos).add ?_
  ext i j; rw [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Global geodesic convexity matrix inequality: `∇²_{g^∞_σ} S_∞(σ)` is positive semidefinite
everywhere on `(0, ∞)^d`. -/
theorem posSemidef_entropyInfRiemannianHessian {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) :
    (entropyInfRiemannianHessian d σ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_entropyInfRiemannianHessian hpos) fun v ↦ ?_
  rw [star_trivial, entropyInfRiemannianHessian_quadForm_eq hpos v]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hp : pInf (σ i) (σ j) < 0 := pInf_neg (hpos i) (hpos j)
  exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (hpos i) (hpos j)).le hp.le)) (sq_nonneg _)

/-- Strict positivity of `v ⬝ᵥ (∇²_{g^∞_σ} S_∞(σ) *ᵥ v)` whenever `v` is not proportional to `σ`.
-/
theorem entropyInfRiemannianHessian_quadForm_pos {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) {v : Fin d → ℝ} {i₀ j₀ : Fin d}
    (hne : v i₀ / σ i₀ ≠ v j₀ / σ j₀) :
    0 < v ⬝ᵥ (entropyInfRiemannianHessian d σ *ᵥ v) := by
  have hij : i₀ ≠ j₀ := fun h ↦ hne (by rw [h])
  let a : Fin d := min i₀ j₀
  let b : Fin d := max i₀ j₀
  have hab : a < b := min_lt_max.mpr hij
  have hne_ab : v a / σ a ≠ v b / σ b := by
    rcases lt_or_gt_of_ne hij with h | h
    · rwa [show a = i₀ from min_eq_left h.le, show b = j₀ from max_eq_right h.le]
    · exact Ne.symm (by rwa [show a = j₀ from min_eq_right h.le,
        show b = i₀ from max_eq_left h.le])
  rw [entropyInfRiemannianHessian_quadForm_eq hpos v]
  have hterm_nn : ∀ i j : Fin d,
      0 ≤ (-(σ i * σ j * pInf (σ i) (σ j))) * (v i / σ i - v j / σ j) ^ 2 := fun i j ↦
    mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (hpos i) (hpos j)).le (pInf_neg (hpos i) (hpos j)).le)) (sq_nonneg _)
  have hterm_pos : 0 < (-(σ a * σ b * pInf (σ a) (σ b))) * (v a / σ a - v b / σ b) ^ 2 :=
    mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (hpos a) (hpos b))
      (pInf_neg (hpos a) (hpos b)))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_ab))
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
    ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun j _ ↦ hterm_nn a j)
      ⟨b, Finset.mem_Ioi.mpr hab, hterm_pos⟩⟩

/-- Global geodesic convexity of `S_∞` on `PosOrthantInfManifold d`:
`0 ≤ TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ) (S_∞ ∘ ...) p v v` everywhere. -/
theorem hessian_dlnEntropyInf_posOrthant_nonneg (d : ℕ) (p : PosOrthantInfManifold d)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    0 ≤ TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
      (dlnEntropyInfChamber d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
        TauCeti.WithMetric.ofWithMetric) p v v := by
  rw [hessian_dlnEntropyInf_posOrthantManifold_eq p v v]
  let ξ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v
  have hdot : ∑ i : Fin d, ∑ j : Fin d,
        entropyInfRiemannianHessian d p.ofWithMetric.1 i j * ξ i * ξ j =
      star ξ ⬝ᵥ (entropyInfRiemannianHessian d p.ofWithMetric.1 *ᵥ ξ) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change _ ≤ ∑ i : Fin d, ∑ j : Fin d,
    entropyInfRiemannianHessian d p.ofWithMetric.1 i j * ξ i * ξ j
  rw [hdot]
  exact (posSemidef_entropyInfRiemannianHessian
    (mem_posOrthantOpen_iff.mp p.ofWithMetric.2)).dotProduct_mulVec_nonneg ξ

/-- Global geodesic convexity of `S_∞` on `SvChamberInfManifold d`:
`0 ≤ TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ) (S_∞ ∘ ...) p v v` everywhere. -/
theorem hessian_dlnEntropyInf_svChamber_nonneg (d : ℕ) (p : SvChamberInfManifold d)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    0 ≤ TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
      (dlnEntropyInfChamber d ∘ (Subtype.val : svChamberOpenManifold d → Fin d → ℝ) ∘
        TauCeti.WithMetric.ofWithMetric) p v v := by
  rw [hessian_dlnEntropyInf_svChamberManifold_eq p v v]
  let ξ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v
  have hdot : ∑ i : Fin d, ∑ j : Fin d,
        entropyInfRiemannianHessian d p.ofWithMetric.1 i j * ξ i * ξ j =
      star ξ ⬝ᵥ (entropyInfRiemannianHessian d p.ofWithMetric.1 *ᵥ ξ) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change _ ≤ ∑ i : Fin d, ∑ j : Fin d,
    entropyInfRiemannianHessian d p.ofWithMetric.1 i j * ξ i * ξ j
  rw [hdot]
  have hpos : ∀ i, 0 < p.ofWithMetric.1 i := mem_posOrthantOpen_iff.mp
    (svChamberOpen_subset_posOrthant d (mem_svChamberOpenManifold_iff.mp p.ofWithMetric.2))
  exact (posSemidef_entropyInfRiemannianHessian hpos).dotProduct_mulVec_nonneg ξ

/-- Strict positivity of `TauCeti.Manifold.hessian` of `S_∞` on `SvChamberInfManifold d` whenever
the tangent vector `v` is not proportional to `p`. -/
theorem hessian_dlnEntropyInf_svChamber_pos {d : ℕ} (p : SvChamberInfManifold d)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) {i₀ j₀ : Fin d}
    (hne : tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v i₀ / p.ofWithMetric.1 i₀ ≠
      tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v j₀ / p.ofWithMetric.1 j₀) :
    0 < TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
      (dlnEntropyInfChamber d ∘ (Subtype.val : svChamberOpenManifold d → Fin d → ℝ) ∘
        TauCeti.WithMetric.ofWithMetric) p v v := by
  rw [hessian_dlnEntropyInf_svChamberManifold_eq p v v]
  let ξ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v
  have hdot : ∑ i : Fin d, ∑ j : Fin d,
        entropyInfRiemannianHessian d p.ofWithMetric.1 i j * ξ i * ξ j =
      ξ ⬝ᵥ (entropyInfRiemannianHessian d p.ofWithMetric.1 *ᵥ ξ) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change 0 < ∑ i : Fin d, ∑ j : Fin d,
    entropyInfRiemannianHessian d p.ofWithMetric.1 i j * ξ i * ξ j
  rw [hdot]
  have hpos : ∀ i, 0 < p.ofWithMetric.1 i := mem_posOrthantOpen_iff.mp
    (svChamberOpen_subset_posOrthant d (mem_svChamberOpenManifold_iff.mp p.ofWithMetric.2))
  exact entropyInfRiemannianHessian_quadForm_pos hpos hne

/-! ### 4. Equal-SV Spectrum of `∇²_{g^∞_σ} S_∞` (`Lemma 5.2` Counterpart) -/

/-- Radial eigenvalue `θ_1^{Riem}(S_∞) = (d - 1)(q_∞(s, s) + p_∞(s, s) + 1 / (2 s^2))` of
`∇²_{g^∞_σ} S_∞(s 1)`. -/
def riemThetaOneEntropyInf (d : ℕ) (s : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (qInf s s + pInf s s + 1 / (2 * s ^ 2))

theorem riemThetaOneEntropyInf_def (d : ℕ) (s : ℝ) :
    riemThetaOneEntropyInf d s = ((d : ℝ) - 1) * (qInf s s + pInf s s + 1 / (2 * s ^ 2)) := by
  rfl

/-- Exact vanishing `θ_1^{Riem}(S_∞) = 0` for all `d` and `s`. -/
theorem riemThetaOneEntropyInf_eq_zero (d : ℕ) (s : ℝ) :
    riemThetaOneEntropyInf d s = 0 := by
  rw [riemThetaOneEntropyInf_def, qInf_self, pInf_self]
  by_cases hs : s = 0
  · subst hs; simp
  · have hsum : -(1 / (3 * s ^ 2)) + -(1 / (6 * s ^ 2)) + 1 / (2 * s ^ 2) = 0 := by
      field_simp [hs]; ring
    rw [hsum, mul_zero]

/-- Orthogonal-complement eigenvalue
`θ_⊥^{Riem}(S_∞) = (d - 1)(q_∞(s, s) + 1 / (2 s^2)) - p_∞(s, s)` of `∇²_{g^∞_σ} S_∞(s 1)` on
`{w | ∑ w_i = 0}`. -/
def riemThetaPerpEntropyInf (d : ℕ) (s : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (qInf s s + 1 / (2 * s ^ 2)) - pInf s s

theorem riemThetaPerpEntropyInf_def (d : ℕ) (s : ℝ) :
    riemThetaPerpEntropyInf d s = ((d : ℝ) - 1) * (qInf s s + 1 / (2 * s ^ 2)) - pInf s s := by
  rfl

/-- Closed form `θ_⊥^{Riem}(S_∞) = d / (6 s^2)`. -/
theorem riemThetaPerpEntropyInf_eq (d : ℕ) (s : ℝ) :
    riemThetaPerpEntropyInf d s = (d : ℝ) / (6 * s ^ 2) := by
  rw [riemThetaPerpEntropyInf_def, qInf_self, pInf_self]
  by_cases hs : s = 0
  · subst hs; simp
  · field_simp [hs]; ring

/-- Strict positivity `0 < θ_⊥^{Riem}(S_∞)` for `1 ≤ d` and `0 < s`. -/
theorem riemThetaPerpEntropyInf_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    0 < riemThetaPerpEntropyInf d s := by
  rw [riemThetaPerpEntropyInf_eq]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  positivity

/-- Diagonal entry `(∇²_{g^∞_σ} S_∞(vecDiag d s))_{ii} = (d - 1) / (6 s^2)` (`1 ≤ d`, `0 < s`). -/
theorem entropyInfRiemannianHessian_vecDiag_diag {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (i : Fin d) :
    entropyInfRiemannianHessian d (vecDiag d s) i i = ((d : ℝ) - 1) * (1 / (6 * s ^ 2)) := by
  rw [entropyInfRiemannianHessian_eq_euclidean_add_diag, Matrix.add_apply,
    entropyInfEuclideanHessian_vecDiag_diag hd hs i, Matrix.diagonal_apply_eq, vecDiag_apply,
    partial_dlnEntropyInfChamber_vecDiag hd hs i]
  field_simp [hs.ne']; ring

/-- Off-diagonal entry `(∇²_{g^∞_σ} S_∞(vecDiag d s))_{ij} = -1 / (6 s^2)` (`0 < s`, `i ≠ j`). -/
theorem entropyInfRiemannianHessian_vecDiag_offDiag {d : ℕ} {s : ℝ} (hs : 0 < s)
    {i j : Fin d} (hij : i ≠ j) :
    entropyInfRiemannianHessian d (vecDiag d s) i j = -(1 / (6 * s ^ 2)) := by
  rw [entropyInfRiemannianHessian_eq_euclidean_add_diag, Matrix.add_apply,
    entropyInfEuclideanHessian_vecDiag_offDiag hs hij, Matrix.diagonal_apply_ne _ hij, add_zero]

/-- Constant-entry formula for `entropyInfRiemannianHessian d (vecDiag d s)`. -/
theorem entropyInfRiemannianHessian_vecDiag_entries {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s)
    (i j : Fin d) :
    entropyInfRiemannianHessian d (vecDiag d s) i j =
      if i = j then ((d : ℝ) - 1) * (1 / (6 * s ^ 2)) else -(1 / (6 * s ^ 2)) := by
  split_ifs with hij
  · subst hij; exact entropyInfRiemannianHessian_vecDiag_diag hd hs i
  · exact entropyInfRiemannianHessian_vecDiag_offDiag hs hij

/-- `vecDiag d 1` lies in the kernel of `entropyInfRiemannianHessian d (vecDiag d s)`. -/
theorem entropyInfRiemannianHessian_vecDiag_mulVec_ones {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : 0 < s) :
    entropyInfRiemannianHessian d (vecDiag d s) *ᵥ vecDiag d 1 = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecDiag_apply, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    entropyInfRiemannianHessian_vecDiag_diag hd hs i]
  have hsum : ∑ j ∈ Finset.univ.erase i, entropyInfRiemannianHessian d (vecDiag d s) i j =
      ((d : ℝ) - 1) * -(1 / (6 * s ^ 2)) := by
    rw [Finset.sum_congr rfl fun j hj ↦
        entropyInfRiemannianHessian_vecDiag_offDiag hs (Finset.mem_erase.mp hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  rw [hsum]; ring

/-- Every zero-sum vector `w` (`∑ i, w i = 0`) is an eigenvector of
`entropyInfRiemannianHessian d (vecDiag d s)` with positive eigenvalue
`riemThetaPerpEntropyInf d s = d / (6 s^2)`. -/
theorem entropyInfRiemannianHessian_vecDiag_mulVec_of_sum_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    entropyInfRiemannianHessian d (vecDiag d s) *ᵥ w = riemThetaPerpEntropyInf d s • w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    entropyInfRiemannianHessian_vecDiag_diag hd hs i]
  have hw_erase : ∑ j ∈ Finset.univ.erase i, w j = -w i := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    linarith
  have hsum : ∑ j ∈ Finset.univ.erase i,
      entropyInfRiemannianHessian d (vecDiag d s) i j * w j = (1 / (6 * s ^ 2)) * w i := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [entropyInfRiemannianHessian_vecDiag_offDiag hs (Finset.mem_erase.mp hj).1.symm],
      ← Finset.mul_sum, hw_erase]
    ring
  rw [hsum, riemThetaPerpEntropyInf_eq]
  ring

/-- Positive semidefiniteness of `entropyInfRiemannianHessian d (vecDiag d s)`. -/
theorem posSemidef_entropyInfRiemannianHessian_vecDiag (d : ℕ) {s : ℝ} (hs : 0 < s) :
    (entropyInfRiemannianHessian d (vecDiag d s)).PosSemidef :=
  posSemidef_entropyInfRiemannianHessian fun _ ↦ by simpa using hs

/-- Intrinsic Riemannian Hessian of `S_∞` on `PosOrthantInfManifold d` vanishes radially at
`vecDiag d s`. -/
theorem hessian_dlnEntropyInf_posOrthant_vecDiag_ones {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : 0 < s) :
    let p := toPosOrthantInfManifold (vecDiag d s) (fun _ ↦ by simpa using hs)
    let v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm (vecDiag d 1)
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyInfChamber d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v v = 0 := by
  intro p v
  rw [hessian_dlnEntropyInf_posOrthantManifold_eq p v v]
  simp only [v, ContinuousLinearEquiv.apply_symm_apply]
  have hdot : ∑ i : Fin d, ∑ j : Fin d,
        entropyInfRiemannianHessian d p.ofWithMetric.1 i j * vecDiag d 1 i * vecDiag d 1 j =
      vecDiag d 1 ⬝ᵥ (entropyInfRiemannianHessian d (vecDiag d s) *ᵥ vecDiag d 1) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ofWithMetric_toPosOrthantInfManifold, p]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot, entropyInfRiemannianHessian_vecDiag_mulVec_ones hd hs, dotProduct_zero]

/-- Intrinsic Riemannian Hessian of `S_∞` on `PosOrthantInfManifold d` at `vecDiag d s` along
any zero-sum vector `w` equals `(∑ w_i^2) * riemThetaPerpEntropyInf d s`. -/
theorem hessian_dlnEntropyInf_posOrthant_vecDiag_of_sum_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {s : ℝ} (hs : 0 < s) {w : Fin d → ℝ} (hw : ∑ i : Fin d, w i = 0) :
    let p := toPosOrthantInfManifold (vecDiag d s) (fun _ ↦ by simpa using hs)
    let v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm w
    TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
        (dlnEntropyInfChamber d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v v =
      (∑ i : Fin d, w i ^ 2) * riemThetaPerpEntropyInf d s := by
  intro p v
  rw [hessian_dlnEntropyInf_posOrthantManifold_eq p v v]
  simp only [v, ContinuousLinearEquiv.apply_symm_apply]
  have hdot : ∑ i : Fin d, ∑ j : Fin d,
        entropyInfRiemannianHessian d p.ofWithMetric.1 i j * w i * w j =
      w ⬝ᵥ (entropyInfRiemannianHessian d (vecDiag d s) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ofWithMetric_toPosOrthantInfManifold, p]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot, entropyInfRiemannianHessian_vecDiag_mulVec_of_sum_eq_zero hd hs hw,
    dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, sq]; ring

/-! ### 5. Refutation of Remark 1.4 (`:308`) for Theorem 1.10 (`\label{thm:concavity-gap2}`) -/

private noncomputable def contrastVecInf (d : ℕ) (hd : 2 ≤ d) : Fin d → ℝ :=
  Pi.single ⟨0, by omega⟩ (1 : ℝ) - Pi.single ⟨1, by omega⟩ (1 : ℝ)

private lemma contrastVecInf_sum {d : ℕ} (hd : 2 ≤ d) :
    ∑ i : Fin d, contrastVecInf d hd i = 0 := by
  dsimp only [contrastVecInf]
  simp [Finset.sum_sub_distrib]

private lemma contrastVecInf_norm_sq {d : ℕ} (hd : 2 ≤ d) :
    ∑ i : Fin d, contrastVecInf d hd i ^ 2 = 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hterm : ∀ i : Fin d, contrastVecInf d hd i ^ 2 =
      (if i = i₀ then (1 : ℝ) else 0) + (if i = i₁ then 1 else 0) := fun i ↦ by
    change ((Pi.single i₀ (1 : ℝ) : Fin d → ℝ) i - (Pi.single i₁ (1 : ℝ) : Fin d → ℝ) i) ^ 2 = _
    by_cases hi0 : i = i₀
    · subst hi0; simp [h01]
    · by_cases hi1 : i = i₁
      · subst hi1; simp [h01.symm]
      · simp [hi0, hi1]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp; norm_num

/-- **Refutation of Remark 1.4 (`chen_kotwal_menon-v2.tex:308`) for Theorem 1.10
(`\label{thm:concavity-gap2}`, `:458–460`)**:
In the infinite-depth metric `g^∞_σ = ∑ σ_i^{-2} dσ_i^2`, the coordinate log map flattens `g^∞_σ`,
so `S_∞` is globally geodesically convex (`∇²_{g^∞_σ} S_∞(σ) ⪰ 0` everywhere on both
`PosOrthantInfManifold d` and `SvChamberInfManifold d`, with `θ_1(S_∞) = 0` and
`θ_⊥(S_∞) = d / (6 s^2) > 0`), admitting zero negative Hessian directions while taking strictly
positive values on non-radial perturbations (witnessed concretely on both `PosOrthantInfManifold`
and `SvChamberInfManifold 2`). -/
theorem remark_inf_concavity_gap2_false :
    (∀ (d : ℕ) (p : PosOrthantInfManifold d) (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p),
      ¬ TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
          (dlnEntropyInfChamber d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
            TauCeti.WithMetric.ofWithMetric) p v v < 0) ∧
    (∀ (d : ℕ) (p : SvChamberInfManifold d) (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p),
      ¬ TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
          (dlnEntropyInfChamber d ∘ (Subtype.val : svChamberOpenManifold d → Fin d → ℝ) ∘
            TauCeti.WithMetric.ofWithMetric) p v v < 0) ∧
    (∀ (d : ℕ) (s : ℝ), riemThetaOneEntropyInf d s = 0) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ s : ℝ, ∀ hs : 0 < s,
      0 < riemThetaPerpEntropyInf d s ∧
        let p := toPosOrthantInfManifold (vecDiag d s) (fun _ ↦ by simpa using hs)
        ∃ v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p,
          0 < TauCeti.Manifold.hessian 𝓘(ℝ, Fin d → ℝ)
            (dlnEntropyInfChamber d ∘ (Subtype.val : posOrthantOpen d → Fin d → ℝ) ∘
              TauCeti.WithMetric.ofWithMetric) p v v) ∧
    (∃ (p : SvChamberInfManifold 2) (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) p),
      0 < TauCeti.Manifold.hessian 𝓘(ℝ, Fin 2 → ℝ)
        (dlnEntropyInfChamber 2 ∘ (Subtype.val : svChamberOpenManifold 2 → Fin 2 → ℝ) ∘
          TauCeti.WithMetric.ofWithMetric) p v v) := by
  refine ⟨fun d p v hneg ↦ ?_, fun d p v hneg ↦ ?_, riemThetaOneEntropyInf_eq_zero, ?_, ?_⟩
  · exact absurd (hessian_dlnEntropyInf_posOrthant_nonneg d p v) (not_le_of_gt hneg)
  · exact absurd (hessian_dlnEntropyInf_svChamber_nonneg d p v) (not_le_of_gt hneg)
  · intro d hd s hs
    refine ⟨riemThetaPerpEntropyInf_pos (by omega) hs, ?_⟩
    intro p
    let v₂ : TangentSpace 𝓘(ℝ, Fin d → ℝ) p :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm (contrastVecInf d hd)
    refine ⟨v₂, ?_⟩
    rw [hessian_dlnEntropyInf_posOrthant_vecDiag_of_sum_eq_zero (by omega) hs
      (contrastVecInf_sum hd), contrastVecInf_norm_sq hd]
    exact mul_pos zero_lt_two (riemThetaPerpEntropyInf_pos (by omega) hs)
  · have hσ : (![(2 : ℝ), 1] : Fin 2 → ℝ) ∈ svChamberOpen 2 := by
      refine mem_svChamberOpen_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · fin_cases i <;> norm_num
    let p : SvChamberInfManifold 2 := toSvChamberInfManifold ![2, 1] hσ
    let v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) p :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin 2 → ℝ) p).symm ![1, -1]
    refine ⟨p, v, hessian_dlnEntropyInf_svChamber_pos p v (i₀ := 0) (j₀ := 1) ?_⟩
    simp only [v, p, ContinuousLinearEquiv.apply_symm_apply, ofWithMetric_toSvChamberInfManifold]
    norm_num

end Papers.arxiv_2512_06137
