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

public import Papers.arxiv_2512_06137.InfiniteDepthMetric

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Infinite-Depth Riemannian Submersion and Gradient-Flow Pushforward

Limiting `C^∞` Riemannian manifolds `(𝔐_d, g^∞)`, `(𝔐_reg, g^∞)`, `(ℝ_{>0}^d, g^∞_σ)`, and
`(𝒮_d^∘, g^∞_σ)`, the ordered singular-value Riemannian submersion
`σ : (𝔐_reg, g^∞) → (𝒮_d^∘, g^∞_σ)`, and infinite-depth gradient-flow pushforward
(`arXiv:2512.06137v1`, Remark 1.4 counterparts of Lemma 2.3 and Lemma 2.5).

## Main declarations

* `Papers.«arxiv-2512.06137».dlnRiemannianInfMetric`,
  `Papers.«arxiv-2512.06137».InvertibleMatricesInfManifold`,
  `Papers.«arxiv-2512.06137».regularDlnRiemannianInfMetric`,
  `Papers.«arxiv-2512.06137».RegularMatricesInfManifold`,
  `Papers.«arxiv-2512.06137».posOrthantInfRiemannianMetric`,
  `Papers.«arxiv-2512.06137».PosOrthantInfManifold`,
  `Papers.«arxiv-2512.06137».svChamberInfRiemannianMetric`,
  `Papers.«arxiv-2512.06137».SvChamberInfManifold`: limiting `C^∞` Riemannian structures.
* `Papers.«arxiv-2512.06137».regularSingularValuesInfMap`,
  `Papers.«arxiv-2512.06137».isRiemannianSubmersion_regularSingularValuesInfMap`: infinite-depth
  singular-value Riemannian submersion (`Lemma 2.3` counterpart).
* `Papers.«arxiv-2512.06137».mgradient_posOrthantInfManifold_coord`,
  `Papers.«arxiv-2512.06137».neg_mgradient_freeEnergyInfChamber_coord`,
  `Papers.«arxiv-2512.06137».mfderiv_mgradient_regularInf_comp_singularValues`,
  `Papers.«arxiv-2512.06137».mgradient_invertibleMatricesInfManifold_eq`,
  `Papers.«arxiv-2512.06137».neg_mgradient_freeEnergyInfMatrix_eq`: infinite-depth Riemannian
  gradient formulas and pushforward (`Lemma 2.5` counterpart).

## Source correspondence

* Remark 1.4 (`chen_kotwal_menon-v2.tex`, lines 296–309) applied to:
  - Lemma 2.3 (`\label{lem:SV-submersion}`): `PosOrthantInfManifold`, `SvChamberInfManifold`,
    `RegularMatricesInfManifold`, `isRiemannianSubmersion_regularSingularValuesInfMap`.
  - Lemma 2.5 (`\label{lem:GF-pushforward}`): `neg_mgradient_freeEnergyInfChamber_coord`,
    `diagonal_neg_mgradient_freeEnergyInfChamber`,
    `mfderiv_mgradient_regularInf_comp_singularValues`, `neg_mgradient_freeEnergyInfMatrix_eq`.

## Formalization notes

None in this module (the Remark 1.4 counterexample to `thm:concavity-gap2` is proved in
`InfiniteDepthGeometry.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Bundle Filter Function Manifold Matrix TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix.Norms.Frobenius Topology

/-! ### 1. Infinite-Depth Riemannian Matrix and Chamber Manifolds -/

private lemma matrix_eq_sum_entry_single_inf {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro r _ hr; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma isInvertible_dlnMetricInfOpCLM {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) : (dlnMetricInfOpCLM d X).IsInvertible := by
  let Xgl := Matrix.nonsingInvUnit X hX
  refine ⟨LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (dlnMetricInfOpCLM d X).toLinearMap, invFun := dlnMetricInfInvOp d Xgl
      left_inv := dlnMetricInfInvOp_dlnMetricInfOpCLM d Xgl
      right_inv := dlnMetricInfOpCLM_dlnMetricInfInvOp d Xgl }, ?_⟩
  ext P; rfl

private lemma dlnMetricInfOpCLM_inverse_eq {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) :
    (dlnMetricInfOpCLM d X).inverse =
      (dlnMetricInfInvOp d (Matrix.nonsingInvUnit X hX)).toContinuousLinearMap := by
  have hcoe : ((Matrix.nonsingInvUnit X hX : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = X :=
    rfl
  exact ContinuousLinearMap.inverse_eq
    (ContinuousLinearMap.ext fun Z ↦ by
      simpa only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_id',
        Function.comp_apply, id_eq, LinearMap.coe_toContinuousLinearMap', hcoe] using
        dlnMetricInfOpCLM_dlnMetricInfInvOp d (Matrix.nonsingInvUnit X hX) Z)
    (ContinuousLinearMap.ext fun P ↦ by
      simpa only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_id',
        Function.comp_apply, id_eq, LinearMap.coe_toContinuousLinearMap', hcoe] using
        dlnMetricInfInvOp_dlnMetricInfOpCLM d (Matrix.nonsingInvUnit X hX) P)

private def dlnMetricInfBilinRaw (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
    ((dlnMetricInfOpCLM d X).inverse (Matrix.single a b 1) i j) •
      ((matrixEntryCLM d i j).smulRight (matrixEntryCLM d a b))

private lemma dlnMetricInfBilinRaw_apply_of_isUnit_det {d : ℕ}
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det)
    (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInfBilinRaw d X Z₁ Z₂ =
      dlnMetricInf d (Matrix.nonsingInvUnit X hX) Z₁ Z₂ := by
  let L := dlnMetricInfInvOp d (Matrix.nonsingInvUnit X hX)
  have hinv : ∀ M, (dlnMetricInfOpCLM d X).inverse M = L M := fun M ↦ by
    rw [dlnMetricInfOpCLM_inverse_eq hX]; rfl
  simp only [dlnMetricInfBilinRaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, matrixEntryCLM_apply, hinv, smul_eq_mul]
  rw [dlnMetricInf_eq_trace_dlnMetricInfInvOp, Matrix.trace]
  change _ = ∑ j : Fin d, (Z₁ᵀ * L Z₂) j j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hLZ₂ : L Z₂ = ∑ a : Fin d, ∑ b : Fin d, Z₂ a b • L (Matrix.single a b 1) := by
    conv_lhs => rw [matrix_eq_sum_entry_single_inf Z₂]
    simp only [map_sum, map_smul]
  rw [hLZ₂, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring

private lemma contDiffOn_dlnMetricInfBilinRaw (d : ℕ) :
    ContDiffOn ℝ ∞ (dlnMetricInfBilinRaw d) (invertibleMatricesOpen d : Set _) := by
  have hinv : ContDiffOn ℝ ∞ (fun X ↦ (dlnMetricInfOpCLM d X).inverse)
      (invertibleMatricesOpen d : Set _) := fun X hX ↦
    ((isInvertible_dlnMetricInfOpCLM (mem_invertibleMatricesOpen_iff.mp hX)).contDiffAt_map_inverse
      |>.comp X ((contDiffOn_dlnMetricInfOpCLM d).contDiffAt
        ((invertibleMatricesOpen d).isOpen.mem_nhds hX))).contDiffWithinAt
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  let evalAB : (Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ) →L[ℝ] ℝ :=
    (matrixEntryCLM d i j).comp
      (ContinuousLinearMap.apply ℝ (Matrix (Fin d) (Fin d) ℝ) (Matrix.single a b (1 : ℝ)))
  have hscalar : ContDiffOn ℝ ∞
      (fun X ↦ (dlnMetricInfOpCLM d X).inverse (Matrix.single a b 1) i j)
      (invertibleMatricesOpen d : Set _) :=
    (evalAB.contDiff.comp_contDiffOn hinv).congr fun X _ ↦ by
      change (dlnMetricInfOpCLM d X).inverse (Matrix.single a b 1) i j =
        evalAB ((dlnMetricInfOpCLM d X).inverse)
      simp only [evalAB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        matrixEntryCLM_apply]
  exact hscalar.smul contDiffOn_const

/-- The `C^∞` infinite-depth DLN Riemannian metric `g^∞` on `invertibleMatricesOpen d`. -/
def dlnRiemannianInfMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ (Matrix (Fin d) (Fin d) ℝ)
      (fun X : invertibleMatricesOpen d ↦ TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :=
  openSubmanifoldRiemannianMetric (invertibleMatricesOpen d) (dlnMetricInfBilinRaw d)
    (contDiffOn_dlnMetricInfBilinRaw d)
    (fun _ hX Z₁ Z₂ ↦ by
      have hX' := mem_invertibleMatricesOpen_iff.mp hX
      rw [dlnMetricInfBilinRaw_apply_of_isUnit_det hX',
        dlnMetricInfBilinRaw_apply_of_isUnit_det hX', dlnMetricInf_symm])
    (fun _ hX Z hZ ↦ by
      rw [dlnMetricInfBilinRaw_apply_of_isUnit_det (mem_invertibleMatricesOpen_iff.mp hX)]
      exact dlnMetricInf_pos _ hZ)

@[simp]
theorem dlnRiemannianInfMetric_inner {d : ℕ} (X : invertibleMatricesOpen d)
    (v w : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    (dlnRiemannianInfMetric d).inner X v w =
      dlnMetricInf d (Matrix.nonsingInvUnit X.1 (mem_invertibleMatricesOpen_iff.mp X.2))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X w) := by
  rw [dlnRiemannianInfMetric, openSubmanifoldRiemannianMetric_inner,
    dlnMetricInfBilinRaw_apply_of_isUnit_det (mem_invertibleMatricesOpen_iff.mp X.2)]

/-- The infinite-depth Riemannian manifold `(𝔐_d, g^∞)`. -/
abbrev InvertibleMatricesInfManifold (d : ℕ) : Type :=
  TauCeti.WithMetric (dlnRiemannianInfMetric d)

theorem inner_invertibleMatricesInfManifold {d : ℕ} (p : InvertibleMatricesInfManifold d)
    (v w : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p) :
    ⟪v, w⟫_ℝ =
      dlnMetricInf d
        (Matrix.nonsingInvUnit p.ofWithMetric.1
          (mem_invertibleMatricesOpen_iff.mp p.ofWithMetric.2))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p w) := by
  rw [TauCeti.WithMetric.inner_def, dlnRiemannianInfMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

private def regularToInvertibleInf (d : ℕ) (X : regularMatricesOpen d) :
    invertibleMatricesOpen d :=
  ⟨X.1, mem_invertibleMatricesOpen_iff.mpr
    (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp X.2))⟩

private lemma contMDiff_regularToInvertibleInf (d : ℕ) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) k
      (regularToInvertibleInf d) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (invertibleMatricesOpen d)]
  exact contMDiff_subtype_val (U := regularMatricesOpen d)

private lemma mfderiv_regularToInvertibleInf_apply (d : ℕ) (X : regularMatricesOpen d)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      (regularToInvertibleInf d) X v = v := by
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply
    (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)) (J := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ))
    (U := invertibleMatricesOpen d) (f := regularToInvertibleInf d) (x := X) v
  rw [show (Subtype.val : invertibleMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) ∘
      regularToInvertibleInf d =
      (Subtype.val : regularMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) from rfl,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h1
  exact h1.symm

private lemma mfderiv_regularToInvertibleInf_injective (d : ℕ) (X : regularMatricesOpen d) :
    Function.Injective (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) (regularToInvertibleInf d) X) := fun v w hvw ↦ by
  rwa [mfderiv_regularToInvertibleInf_apply, mfderiv_regularToInvertibleInf_apply] at hvw

/-- The `C^∞` infinite-depth DLN metric `g^∞` restricted to `regularMatricesOpen d`. -/
def regularDlnRiemannianInfMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ (Matrix (Fin d) (Fin d) ℝ)
      (fun X : regularMatricesOpen d ↦ TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :=
  (dlnRiemannianInfMetric d).pullback (regularToInvertibleInf d)
    (contMDiff_regularToInvertibleInf d) (mfderiv_regularToInvertibleInf_injective d)

@[simp]
theorem regularDlnRiemannianInfMetric_inner {d : ℕ} (X : regularMatricesOpen d)
    (v w : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    (regularDlnRiemannianInfMetric d).inner X v w =
      dlnMetricInf d
        (Matrix.nonsingInvUnit X.1
          (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp X.2)))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X w) := by
  rw [regularDlnRiemannianInfMetric,
    (dlnRiemannianInfMetric d).pullback_inner (regularToInvertibleInf d)
      (contMDiff_regularToInvertibleInf d) (mfderiv_regularToInvertibleInf_injective d) X v w,
    dlnRiemannianInfMetric_inner, mfderiv_regularToInvertibleInf_apply,
    mfderiv_regularToInvertibleInf_apply]; rfl

/-- The regular matrix Riemannian manifold `(𝔐_reg, g^∞)`. -/
abbrev RegularMatricesInfManifold (d : ℕ) : Type :=
  TauCeti.WithMetric (regularDlnRiemannianInfMetric d)

/-- Lift a regular matrix `X ∈ regularMatricesSet d` to `RegularMatricesInfManifold d`. -/
def toRegularMatricesInfManifold {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ)
    (hX : X ∈ regularMatricesSet d) : RegularMatricesInfManifold d :=
  TauCeti.WithMetric.toWithMetric (regularDlnRiemannianInfMetric d)
    ⟨X, mem_regularMatricesOpen_iff.mpr hX⟩

@[simp]
theorem ofWithMetric_toRegularMatricesInfManifold {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ)
    (hX : X ∈ regularMatricesSet d) :
    (toRegularMatricesInfManifold X hX).ofWithMetric.1 = X := by rfl

theorem inner_regularMatricesInfManifold {d : ℕ} (p : RegularMatricesInfManifold d)
    (v w : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p) :
    ⟪v, w⟫_ℝ =
      dlnMetricInf d (Matrix.nonsingInvUnit p.ofWithMetric.1
        (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp p.ofWithMetric.2)))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p w) := by
  rw [TauCeti.WithMetric.inner_def, regularDlnRiemannianInfMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

theorem norm_sq_regularMatricesInfManifold {d : ℕ} (p : RegularMatricesInfManifold d)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p) :
    ‖v‖ ^ 2 =
      dlnMetricInf d (Matrix.nonsingInvUnit p.ofWithMetric.1
        (isUnit_det_of_mem_regularMatricesSet (mem_regularMatricesOpen_iff.mp p.ofWithMetric.2)))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v) := by
  rw [← real_inner_self_eq_norm_sq, inner_regularMatricesInfManifold]

/-- Continuous bilinear form on `Fin d → ℝ` representing `chamberMetricInf d σ`. -/
def chamberMetricInfBilin (d : ℕ) (σ : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d,
    ((σ i ^ (-2 : ℝ)) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)

@[simp]
theorem chamberMetricInfBilin_apply (d : ℕ) (σ v w : Fin d → ℝ) :
    chamberMetricInfBilin d σ v w = chamberMetricInf d σ v w := by
  rw [chamberMetricInf_def]
  simp only [chamberMetricInfBilin, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

private lemma contDiffOn_rpow_const_Ioi_inf (r : ℝ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun t : ℝ ↦ t ^ r) (Set.Ioi 0) :=
  ((Real.contDiff_exp (n := k)).comp_contDiffOn
    ((Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht).mul contDiffOn_const)).congr
    fun _ ht ↦ Real.rpow_def_of_pos ht r

theorem contDiffOn_chamberMetricInfBilin (d : ℕ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (chamberMetricInfBilin d) (posOrthantOpen d : Set (Fin d → ℝ)) := by
  refine ContDiffOn.sum fun i _ ↦ ?_
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
  have hcoeff : ContDiffOn ℝ k (fun σ : Fin d → ℝ ↦ σ i ^ (-2 : ℝ))
      (posOrthantOpen d : Set (Fin d → ℝ)) :=
    (contDiffOn_rpow_const_Ioi_inf (-2 : ℝ)).comp
      pr.contDiff.contDiffOn fun σ hσ ↦ mem_posOrthantOpen_iff.mp hσ i
  have heq : (fun σ : Fin d → ℝ ↦ ((σ i ^ (-2 : ℝ)) • pr).smulRight pr) =
      fun σ ↦ (σ i ^ (-2 : ℝ)) • (pr.smulRight pr) := by
    funext σ; ext v w; simp [mul_assoc]
  rw [heq]; exact hcoeff.smul contDiffOn_const

theorem continuousOn_chamberMetricInfBilin_svChamber (d : ℕ) :
    ContinuousOn (chamberMetricInfBilin d) (svChamber d) :=
  (contDiffOn_chamberMetricInfBilin d (k := 1)).continuousOn.mono
    fun _ h ↦ mem_posOrthantOpen_iff.mpr (mem_svChamber_iff.mp h).2

theorem continuousOn_chamberMetricInf_svChamber (d : ℕ) (v w : Fin d → ℝ) :
    ContinuousOn (fun σ : Fin d → ℝ ↦ chamberMetricInf d σ v w) (svChamber d) :=
  (((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
    (ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) v).continuous).comp_continuousOn
      (continuousOn_chamberMetricInfBilin_svChamber d)).congr
    fun σ _ ↦ (chamberMetricInfBilin_apply d σ v w).symm

theorem chamberMetricInf_symm (d : ℕ) (σ v w : Fin d → ℝ) :
    chamberMetricInf d σ v w = chamberMetricInf d σ w v := by
  simp only [chamberMetricInf_def]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem chamberMetricInf_pos {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < chamberMetricInf d σ v v := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  rw [chamberMetricInf_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (Real.rpow_nonneg (hpos i).le _) (mul_self_nonneg _))
    (Finset.mem_univ i₀))
  rw [mul_assoc]
  exact mul_pos (Real.rpow_pos_of_pos (hpos i₀) _) (mul_self_pos.mpr hi₀)

private def chamberOpenInfRiemannianMetric (d : ℕ) (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ))) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : U ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  openSubmanifoldRiemannianMetric U (chamberMetricInfBilin d)
    ((contDiffOn_chamberMetricInfBilin d).mono hU)
    (fun _ _ v w ↦ by simp only [chamberMetricInfBilin_apply]; exact chamberMetricInf_symm d _ v w)
    (fun _ hσ v hv ↦ by
      rw [chamberMetricInfBilin_apply]
      exact chamberMetricInf_pos (mem_posOrthantOpen_iff.mp (hU hσ)) hv)

private lemma chamberOpenInfRiemannianMetric_inner {d : ℕ} (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ))) (σ : U)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :
    (chamberOpenInfRiemannianMetric d U hU).inner σ v w =
      chamberMetricInf d σ.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ w) :=
  (openSubmanifoldRiemannianMetric_inner _ _ _ _ _ σ v w).trans
    (chamberMetricInfBilin_apply d σ.1 _ _)

private lemma inner_withMetric_chamberInfOpen {d : ℕ} (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ)))
    (p : TauCeti.WithMetric (chamberOpenInfRiemannianMetric d U hU))
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    ⟪v, w⟫_ℝ = chamberMetricInf d p.ofWithMetric.1
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
      (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w) := by
  rw [TauCeti.WithMetric.inner_def, chamberOpenInfRiemannianMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

/-- The `C^∞` infinite-depth chamber metric `g^∞_σ` on `posOrthantOpen d`. -/
def posOrthantInfRiemannianMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : posOrthantOpen d ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  chamberOpenInfRiemannianMetric d (posOrthantOpen d) (fun _ h ↦ h)

@[simp]
theorem posOrthantInfRiemannianMetric_inner {d : ℕ} (σ : posOrthantOpen d)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :
    (posOrthantInfRiemannianMetric d).inner σ v w =
      chamberMetricInf d σ.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ w) :=
  chamberOpenInfRiemannianMetric_inner _ _ σ v w

/-- The open positive orthant `(ℝ_{>0}^d, g^∞_σ)`. -/
abbrev PosOrthantInfManifold (d : ℕ) : Type :=
  TauCeti.WithMetric (posOrthantInfRiemannianMetric d)

/-- Lift a positive vector `σ` to `PosOrthantInfManifold d`. -/
def toPosOrthantInfManifold {d : ℕ} (σ : Fin d → ℝ) (hσ : ∀ i : Fin d, 0 < σ i) :
    PosOrthantInfManifold d :=
  TauCeti.WithMetric.toWithMetric (posOrthantInfRiemannianMetric d)
    ⟨σ, mem_posOrthantOpen_iff.mpr hσ⟩

@[simp]
theorem ofWithMetric_toPosOrthantInfManifold {d : ℕ} (σ : Fin d → ℝ)
    (hσ : ∀ i : Fin d, 0 < σ i) :
    (toPosOrthantInfManifold σ hσ).ofWithMetric.1 = σ := by rfl

theorem inner_posOrthantInfManifold {d : ℕ} (p : PosOrthantInfManifold d)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    ⟪v, w⟫_ℝ =
      chamberMetricInf d p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w) :=
  inner_withMetric_chamberInfOpen _ _ p v w

/-- The `C^∞` infinite-depth chamber metric `g^∞_σ` on `svChamberOpenManifold d`. -/
def svChamberInfRiemannianMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : svChamberOpenManifold d ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :=
  chamberOpenInfRiemannianMetric d (svChamberOpenManifold d)
    (fun _ h ↦ svChamberOpen_subset_posOrthant d (mem_svChamberOpenManifold_iff.mp h))

@[simp]
theorem svChamberInfRiemannianMetric_inner {d : ℕ} (σ : svChamberOpenManifold d)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) σ) :
    (svChamberInfRiemannianMetric d).inner σ v w =
      chamberMetricInf d σ.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) σ w) :=
  chamberOpenInfRiemannianMetric_inner _ _ σ v w

/-- The open singular-value chamber Riemannian manifold `(𝒮_d^∘, g^∞_σ)`. -/
abbrev SvChamberInfManifold (d : ℕ) : Type :=
  TauCeti.WithMetric (svChamberInfRiemannianMetric d)

/-- Lift an interior chamber point `σ ∈ svChamberOpen d` to `SvChamberInfManifold d`. -/
def toSvChamberInfManifold {d : ℕ} (σ : Fin d → ℝ) (hσ : σ ∈ svChamberOpen d) :
    SvChamberInfManifold d :=
  TauCeti.WithMetric.toWithMetric (svChamberInfRiemannianMetric d)
    ⟨σ, mem_svChamberOpenManifold_iff.mpr hσ⟩

@[simp]
theorem ofWithMetric_toSvChamberInfManifold {d : ℕ} (σ : Fin d → ℝ)
    (hσ : σ ∈ svChamberOpen d) :
    (toSvChamberInfManifold σ hσ).ofWithMetric.1 = σ := by rfl

theorem inner_svChamberInfManifold {d : ℕ} (p : SvChamberInfManifold d)
    (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    ⟪v, w⟫_ℝ =
      chamberMetricInf d p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p w) :=
  inner_withMetric_chamberInfOpen _ _ p v w

theorem norm_sq_svChamberInfManifold {d : ℕ} (p : SvChamberInfManifold d)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℝ) p) :
    ‖v‖ ^ 2 =
      chamberMetricInf d p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v) := by
  rw [← real_inner_self_eq_norm_sq, inner_svChamberInfManifold]

/-! ### 2. Infinite-Depth Singular-Value Submersion (`lem:SV-submersion`) -/

private lemma dlnMetricInf_eq_zero_of_mem_horizontal_vertical {d : ℕ}
    {X : GL (Fin d) ℝ} {D : Matrix.FullSVD d d}
    (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ))
    {ZH ZV : Matrix (Fin d) (Fin d) ℝ}
    (hZH : ZH ∈ svdHorizontalSubspace D) (hZV : ZV ∈ svdVerticalSubspace D) :
    dlnMetricInf d X ZH ZV = 0 := by
  have hH := (mem_svdHorizontalSubspace_iff hD.1 hD.2.1 ZH).mp hZH
  have hV := (mem_svdVerticalSubspace_iff hD.1 hD.2.1 ZV).mp hZV
  rw [dlnMetricInf_eq_of_isFullSVD d hD ZH ZV]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hkl : k = l
  · subst hkl; rw [hV k, mul_zero]
  · rw [hH k l hkl, mul_zero, zero_mul]

/-- The ordered singular-value map `σ : (𝔐_reg, g^∞) → (𝒮_d^∘, g^∞_σ)`. -/
def regularSingularValuesInfMap (d : ℕ) (X : RegularMatricesInfManifold d) :
    SvChamberInfManifold d :=
  TauCeti.WithMetric.toWithMetric (svChamberInfRiemannianMetric d)
    ⟨singularValues X.ofWithMetric.1,
      mem_svChamberOpenManifold_iff.mpr
        (mem_regularMatricesSet_iff.mp (mem_regularMatricesOpen_iff.mp X.ofWithMetric.2))⟩

@[simp]
theorem ofWithMetric_regularSingularValuesInfMap {d : ℕ} (X : RegularMatricesInfManifold d) :
    (regularSingularValuesInfMap d X).ofWithMetric.1 = singularValues X.ofWithMetric.1 := by rfl

theorem contMDiff_regularSingularValuesInfMap (d : ℕ) :
    ContMDiff 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ) ∞
      (regularSingularValuesInfMap d) := by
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

theorem tangentSpaceCastModel_mfderiv_regularSingularValuesInfMap {d : ℕ}
    (X : RegularMatricesInfManifold d) {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X.ofWithMetric.1)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) (k : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesInfMap d X)
      (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
        (regularSingularValuesInfMap d) X v) k =
      (D.Uᵀ * tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v * D.V) k k := by
  let φAmb : RegularMatricesInfManifold d → (Fin d → ℝ) :=
    singularValues ∘ (Subtype.val : regularMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) ∘
      TauCeti.WithMetric.ofWithMetric
  have hf_diff := (contMDiff_regularSingularValuesInfMap d X).mdifferentiableAt (by simp)
  have h_of := (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric
    (regularSingularValuesInfMap d X)).mdifferentiableAt
  have h_sub := (contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)
    (U := svChamberOpenManifold d)
    (regularSingularValuesInfMap d X).ofWithMetric).mdifferentiableAt (by simp)
  have hlhs : mvfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) φAmb X v =
      tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesInfMap d X)
        (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
          (regularSingularValuesInfMap d) X v) := by
    rw [show φAmb = (Subtype.val : svChamberOpenManifold d → (Fin d → ℝ)) ∘
        TauCeti.WithMetric.ofWithMetric ∘ regularSingularValuesInfMap d from rfl,
      mvfderiv, mfderiv_comp X h_sub (h_of.comp X hf_diff), mfderiv_comp X h_of hf_diff]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.mfderiv_subtype_val, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      NormedSpace.fromTangentSpace_apply]
    exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, Fin d → ℝ))
      (regularSingularValuesInfMap d X).ofWithMetric _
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

theorem ker_mfderiv_regularSingularValuesInfMap_iff {d : ℕ}
    (X : RegularMatricesInfManifold d) {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X.ofWithMetric.1)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    v ∈ (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesInfMap d) X).ker ↔
      tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v ∈ svdVerticalSubspace D := by
  let L := mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
    (regularSingularValuesInfMap d) X
  change v ∈ L.ker ↔ _
  rw [mem_svdVerticalSubspace_iff hD.1 hD.2.1]
  refine ⟨fun hv k ↦ ?_, fun hvert ↦ ?_⟩
  · have hv0 : L v = 0 := LinearMap.mem_ker.mp hv
    rw [← tangentSpaceCastModel_mfderiv_regularSingularValuesInfMap X hD v k]
    change tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesInfMap d X) (L v) k = 0
    rw [hv0, map_zero, Pi.zero_apply]
  · rw [LinearMap.mem_ker]
    apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesInfMap d X)).injective
    rw [map_zero]; ext k
    exact (tangentSpaceCastModel_mfderiv_regularSingularValuesInfMap X hD v k).trans (hvert k)

private lemma transpose_mul_svdBasisElem_mul_inf {d : ℕ} {D : Matrix.FullSVD d d}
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

private lemma transpose_mul_diagProj_mul_inf {d : ℕ} {D : Matrix.FullSVD d d}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (c : Fin d → ℝ) (k : Fin d) :
    (D.Uᵀ * (∑ a : Fin d, c a • svdBasisElem D a a) * D.V) k k = c k := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_eq_single k]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      transpose_mul_svdBasisElem_mul_inf hU hV]; simp
  · intro b _ hbk
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      transpose_mul_svdBasisElem_mul_inf hU hV,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hbk h.1)), smul_zero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

theorem orthogonal_ker_mfderiv_regularSingularValuesInfMap_iff {d : ℕ}
    (X : RegularMatricesInfManifold d) {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X.ofWithMetric.1)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    v ∈ (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesInfMap d) X).kerᗮ ↔
      tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v ∈ svdHorizontalSubspace D := by
  let L := mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
    (regularSingularValuesInfMap d) X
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
        transpose_mul_diagProj_mul_inf hD.1 hD.2.1 (fun a ↦ (D.Uᵀ * e v * D.V) a a) k, sub_self]
    have huV_ker : e.symm ZV ∈ L.ker := by
      rw [ker_mfderiv_regularSingularValuesInfMap_iff X hD]
      simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using hZV
    have hmetric0 : dlnMetricInf d Xgl ZV ZV = 0 := by
      have h0 : ⟪e.symm ZV, v⟫_ℝ = 0 := (L.ker.mem_orthogonal v).mp hv (e.symm ZV) huV_ker
      rw [inner_regularMatricesInfManifold X (e.symm ZV) v,
        ContinuousLinearEquiv.apply_symm_apply] at h0
      change dlnMetricInf d Xgl ZV (e v) = 0 at h0
      rwa [show e v = ZH + ZV by simp [ZV], dlnMetricInf_def, ← dlnMetricInf_def,
        dlnMetricInf_eq_trace_dlnMetricInfInvOp, map_add, Matrix.mul_add, Matrix.trace_add,
        ← dlnMetricInf_eq_trace_dlnMetricInfInvOp, ← dlnMetricInf_eq_trace_dlnMetricInfInvOp,
        dlnMetricInf_symm d Xgl ZV ZH,
        dlnMetricInf_eq_zero_of_mem_horizontal_vertical hD hZH hZV, zero_add] at h0
    have hZV0 : ZV = 0 := by by_contra hne; exact (dlnMetricInf_pos Xgl hne).ne' hmetric0
    rwa [sub_eq_zero.mp hZV0]
  · rw [L.ker.mem_orthogonal]; intro u hu
    rw [inner_regularMatricesInfManifold X u v, dlnMetricInf_symm]
    exact dlnMetricInf_eq_zero_of_mem_horizontal_vertical hD hH
      ((ker_mfderiv_regularSingularValuesInfMap_iff X hD u).mp hu)

/-- **Lemma 2.3 infinite-depth counterpart** (`\label{lem:SV-submersion}`): the ordered
singular-value map `σ : (𝔐_reg, g^∞) → (𝒮_d^∘, g^∞_σ)` is a `C^∞` Riemannian submersion. -/
theorem isRiemannianSubmersion_regularSingularValuesInfMap (d : ℕ) :
    TauCeti.IsRiemannianSubmersion 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesInfMap d) := by
  have hsurj : ∀ X : RegularMatricesInfManifold d,
      Function.Surjective (mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
        (regularSingularValuesInfMap d) X) := fun X w ↦ by
    let D := Matrix.canonicalFullSVD X.ofWithMetric.1
    have hD : D.IsFullSVD X.ofWithMetric.1 := Matrix.isFullSVD_canonicalFullSVD _
    let ξ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesInfMap d X) w
    refine ⟨(tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X).symm
      (∑ k : Fin d, ξ k • svdBasisElem D k k), ?_⟩
    apply (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesInfMap d X)).injective
    ext k
    rw [tangentSpaceCastModel_mfderiv_regularSingularValuesInfMap X hD _ k,
      ContinuousLinearEquiv.apply_symm_apply]
    exact transpose_mul_diagProj_mul_inf hD.1 hD.2.1 ξ k
  refine ⟨((contMDiff_regularSingularValuesInfMap d)
    |>.isSubmersionOfComplement_of_surjective_mfderiv (by simp) hsurj).isSubmersion, ?_⟩
  intro X v hv
  let D := Matrix.canonicalFullSVD X.ofWithMetric.1
  have hD : D.IsFullSVD X.ofWithMetric.1 := Matrix.isFullSVD_canonicalFullSVD _
  let eX := tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X
  let eS := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) (regularSingularValuesInfMap d X)
  let L := mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
    (regularSingularValuesInfMap d) X
  have hv_off : ∀ k l : Fin d, k ≠ l → (D.Uᵀ * eX v * D.V) k l = 0 :=
    (mem_svdHorizontalSubspace_iff hD.1 hD.2.1 (eX v)).mp
      ((orthogonal_ker_mfderiv_regularSingularValuesInfMap_iff X hD v).mp hv)
  have hlhs : ‖L v‖ ^ 2 =
      chamberMetricInf d (singularValues X.ofWithMetric.1) (eS (L v)) (eS (L v)) := by
    rw [norm_sq_svChamberInfManifold]; rfl
  have hrhs : ‖v‖ ^ 2 =
      chamberMetricInf d (singularValues X.ofWithMetric.1) (eS (L v)) (eS (L v)) := by
    rw [norm_sq_regularMatricesInfManifold X v, dlnMetricInf_eq_of_isFullSVD d hD (eX v) (eX v),
      chamberMetricInf_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hv_off k l hlk.symm])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
    have hdiag : (D.Uᵀ * eX v * D.V) k k = eS (L v) k :=
      (tangentSpaceCastModel_mfderiv_regularSingularValuesInfMap X hD v k).symm
    have hXcoe : ((Matrix.nonsingInvUnit X.ofWithMetric.1 (isUnit_det_of_mem_regularMatricesSet
        (mem_regularMatricesOpen_iff.mp X.ofWithMetric.2)) : GL (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) = X.ofWithMetric.1 := rfl
    rw [hdiag, dlnMetricInfWeight_self, hXcoe]
  nlinarith [hlhs.trans hrhs.symm, norm_nonneg (L v), norm_nonneg v]

/-! ### 3. Infinite-Depth Riemannian Gradients and Pushforward (`lem:GF-pushforward`) -/

private lemma mvfderiv_pullback_open_withMetric_inf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : Opens E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : U ↦ TangentSpace 𝓘(ℝ, E) x))
    (f : E → ℝ) (p : TauCeti.WithMetric g) (hf : DifferentiableAt ℝ f p.ofWithMetric.1)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    mvfderiv 𝓘(ℝ, E) (f ∘ (Subtype.val : U → E) ∘ TauCeti.WithMetric.ofWithMetric) p v =
      fderiv ℝ f p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, E) p v) := by
  have hsub : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) p.ofWithMetric :=
    (contMDiff_subtype_val (n := ∞) (U := U) p.ofWithMetric).mdifferentiableAt (by simp)
  change mvfderiv 𝓘(ℝ, E) ((f ∘ (Subtype.val : U → E)) ∘ TauCeti.WithMetric.ofWithMetric) p v = _
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hf hsub,
    TauCeti.Manifold.mvfderiv_subtype_val_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; rfl

private lemma mgradient_chamberInfOpen_coord {d : ℕ} (U : Opens (Fin d → ℝ))
    (hU : (U : Set (Fin d → ℝ)) ⊆ (posOrthantOpen d : Set (Fin d → ℝ)))
    (gMetric : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) ∞ (Fin d → ℝ)
      (fun σ : U ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) σ))
    (hg_inner : ∀ (q : TauCeti.WithMetric gMetric) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) q),
      ⟪v, w⟫_ℝ = chamberMetricInf d q.ofWithMetric.1
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) q v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) q w))
    {f : (Fin d → ℝ) → ℝ} (p : TauCeti.WithMetric gMetric)
    (hf : DifferentiableAt ℝ f p.ofWithMetric.1) (i : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i =
      (p.ofWithMetric.1 i) ^ 2 * fderiv ℝ f p.ofWithMetric.1 (Pi.single i 1) := by
  let σ₀ := p.ofWithMetric.1
  have hσ₀ : ∀ k : Fin d, 0 < σ₀ k := mem_posOrthantOpen_iff.mp (hU p.ofWithMetric.2)
  let g : Fin d → ℝ := fun k ↦ σ₀ k ^ 2 * fderiv ℝ f σ₀ (Pi.single k 1)
  have hw : (tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p).symm g =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p := by
    rw [TauCeti.Manifold.eq_mgradient_iff]
    intro v
    rw [hg_inner p _ v, ContinuousLinearEquiv.apply_symm_apply, chamberMetricInf_def,
      mvfderiv_pullback_open_withMetric_inf U _ f p hf v]
    let ξ := tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v
    have hξ : ξ = ∑ k : Fin d, ξ k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_rhs => rw [show tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p v = ξ from rfl, hξ, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]; dsimp only [g, σ₀, ξ]
    have hexp : σ₀ k ^ (-2 : ℝ) * σ₀ k ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hσ₀ k), Nat.cast_two, neg_add_cancel,
        Real.rpow_zero]
    calc σ₀ k ^ (-2 : ℝ) * (σ₀ k ^ 2 * fderiv ℝ f σ₀ (Pi.single k 1)) * ξ k
        = (σ₀ k ^ (-2 : ℝ) * σ₀ k ^ 2) * (ξ k * fderiv ℝ f σ₀ (Pi.single k 1)) := by ring
      _ = ξ k * fderiv ℝ f σ₀ (Pi.single k 1) := by rw [hexp, one_mul]
  rw [← hw, ContinuousLinearEquiv.apply_symm_apply]

/-- Coordinate formula for `mgradient` on `PosOrthantInfManifold d`:
`(grad_{g^∞_σ} f(σ))_i = σ_i^2 ∂_{σ_i} f(σ)`. -/
theorem mgradient_posOrthantInfManifold_coord {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (p : PosOrthantInfManifold d)
    (hf : DifferentiableAt ℝ f p.ofWithMetric.1) (i : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i =
      (p.ofWithMetric.1 i) ^ 2 * fderiv ℝ f p.ofWithMetric.1 (Pi.single i 1) :=
  mgradient_chamberInfOpen_coord (posOrthantOpen d) (fun _ h ↦ h)
    (posOrthantInfRiemannianMetric d) (inner_posOrthantInfManifold) p hf i

/-- Coordinate formula for `mgradient` on `SvChamberInfManifold d`. -/
theorem mgradient_svChamberInfManifold_coord {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (p : SvChamberInfManifold d)
    (hf : DifferentiableAt ℝ f p.ofWithMetric.1) (i : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i =
      (p.ofWithMetric.1 i) ^ 2 * fderiv ℝ f p.ofWithMetric.1 (Pi.single i 1) :=
  mgradient_chamberInfOpen_coord (svChamberOpenManifold d)
    (fun _ h ↦ svChamberOpen_subset_posOrthant d (mem_svChamberOpenManifold_iff.mp h))
    (svChamberInfRiemannianMetric d) (inner_svChamberInfManifold) p hf i

/-- **Lemma 2.5 infinite-depth counterpart** (`\label{lem:GF-pushforward}`): negative Riemannian
gradient `-grad_{g^∞_σ} F_β^∞(σ)` in coordinates on `(𝒮_d^∘, g^∞_σ)`. -/
theorem neg_mgradient_freeEnergyInfChamber_coord {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (p : SvChamberInfManifold d)
    (hf : DifferentiableAt ℝ (freeEnergyInfChamber E d β) p.ofWithMetric.1) (i : Fin d) :
    tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (-TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (freeEnergyInfChamber E d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i =
      -(p.ofWithMetric.1 i ^ 2) *
        fderiv ℝ (freeEnergyInfChamber E d β) p.ofWithMetric.1 (Pi.single i 1) := by
  rw [map_neg, Pi.neg_apply, mgradient_svChamberInfManifold_coord p hf i]; ring

private lemma posSemidefRpow_diagonal_two_of_pos {d : ℕ} {σ : Fin d → ℝ}
    (hpos : ∀ i : Fin d, 0 < σ i) :
    Matrix.posSemidefRpow 2 (Matrix.diagonal σ) = Matrix.diagonal (fun i ↦ σ i ^ 2) := by
  have hdiag : Matrix.diagonal σ =
      (1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (Real.sqrt (σ i)) ^ 2) *
        (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    congr 1; funext i; exact (Real.sq_sqrt (hpos i).le).symm
  rw [hdiag, posSemidefRpow_orthogonal_conj_diagonal_sq (Submonoid.one_mem _)
    (fun i ↦ Real.sqrt_pos.mpr (hpos i)) 2, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  congr 1; funext i
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hpos i).le]
  norm_num

/-- Diagonal matrix form of `-grad_{g^∞_σ} F_β^∞(σ)` on `(𝒮_d^∘, g^∞_σ)`. -/
theorem diagonal_neg_mgradient_freeEnergyInfChamber {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (p : SvChamberInfManifold d)
    (hf : DifferentiableAt ℝ (freeEnergyInfChamber E d β) p.ofWithMetric.1) :
    Matrix.diagonal (fun i : Fin d ↦ tangentSpaceCastModel 𝓘(ℝ, Fin d → ℝ) p
      (-TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (freeEnergyInfChamber E d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p) i) =
      -(Matrix.posSemidefRpow 2 (Matrix.diagonal p.ofWithMetric.1) *
        Matrix.diagonal (fun i : Fin d ↦
          fderiv ℝ (freeEnergyInfChamber E d β) p.ofWithMetric.1 (Pi.single i 1))) := by
  rw [posSemidefRpow_diagonal_two_of_pos
    (mem_svChamberOpen_iff.mp (mem_svChamberOpenManifold_iff.mp p.ofWithMetric.2)).2,
    Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.neg_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, neg_mgradient_freeEnergyInfChamber_coord β p hf i]; ring
  · simp [hij]

/-- Riemannian gradient pushforward under `regularSingularValuesInfMap d`. -/
theorem mfderiv_mgradient_regularInf_comp {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (X : RegularMatricesInfManifold d)
    (hg : DifferentiableAt ℝ g (singularValues X.ofWithMetric.1)) :
    mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesInfMap d) X
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        ((g ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) ∘
          regularSingularValuesInfMap d) X) =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (g ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (regularSingularValuesInfMap d X) := by
  have hdom : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      ((Subtype.val : svChamberOpenManifold d → (Fin d → ℝ)) ∘ TauCeti.WithMetric.ofWithMetric)
      (regularSingularValuesInfMap d X) :=
    ((contMDiff_subtype_val (n := ∞) (U := svChamberOpenManifold d)
      (regularSingularValuesInfMap d X).ofWithMetric).mdifferentiableAt (by simp)).comp
      (regularSingularValuesInfMap d X)
      (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt
  have hg' : DifferentiableAt ℝ g (regularSingularValuesInfMap d X).ofWithMetric.1 := by
    rwa [ofWithMetric_regularSingularValuesInfMap X]
  exact (isRiemannianSubmersion_regularSingularValuesInfMap d).mfderiv_mgradient_comp
    (hg'.mdifferentiableAt.comp (regularSingularValuesInfMap d X) hdom)

/-- Pushforward of the infinite-depth free-energy Riemannian gradient under `σ`. -/
theorem mfderiv_mgradient_regularInf_comp_singularValues {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (X : RegularMatricesInfManifold d)
    (hf : DifferentiableAt ℝ (freeEnergyInfChamber E d β) (singularValues X.ofWithMetric.1)) :
    mfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) 𝓘(ℝ, Fin d → ℝ)
      (regularSingularValuesInfMap d) X
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (freeEnergyInfMatrix E d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X) =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
        (freeEnergyInfChamber E d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
        (regularSingularValuesInfMap d X) := by
  have hcomp :
      ((freeEnergyInfChamber E d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) ∘
        regularSingularValuesInfMap d) =
      (freeEnergyInfMatrix E d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) :=
    funext fun Y ↦ by
      dsimp only [Function.comp_apply]
      rw [ofWithMetric_regularSingularValuesInfMap]
      exact (freeEnergyInfMatrix_eq_freeEnergyInfChamber E d β Y.ofWithMetric.1).symm
  rw [← hcomp]
  exact mfderiv_mgradient_regularInf_comp (freeEnergyInfChamber E d β) X hf

/-- Infinite-depth Riemannian gradient on `InvertibleMatricesInfManifold d`:
`grad_{g^∞} f(X) = 𝒜_{∞, X}(d f(X))`. -/
theorem mgradient_invertibleMatricesInfManifold_eq {d : ℕ} {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (X : InvertibleMatricesInfManifold d) (hf : DifferentiableAt ℝ f X.ofWithMetric.1) :
    tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X
      (TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X) =
      dlnMetricInfOpCLM d X.ofWithMetric.1 (frobeniusGrad f X.ofWithMetric.1) := by
  let X₀ := X.ofWithMetric.1
  let hX₀ : IsUnit X₀.det := mem_invertibleMatricesOpen_iff.mp X.ofWithMetric.2
  let Xgl := Matrix.nonsingInvUnit X₀ hX₀
  let G := dlnMetricInfOpCLM d X₀ (frobeniusGrad f X₀)
  have hsub : MDifferentiableAt 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      (Subtype.val : invertibleMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) X.ofWithMetric :=
    (contMDiff_subtype_val (n := ∞) (U := invertibleMatricesOpen d)
      X.ofWithMetric).mdifferentiableAt (by simp)
  have hw : (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X).symm G =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (f ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X := by
    rw [TauCeti.Manifold.eq_mgradient_iff]
    intro v
    have hinv : dlnMetricInfInvOp d Xgl G = frobeniusGrad f X₀ :=
      dlnMetricInfInvOp_dlnMetricInfOpCLM d Xgl (frobeniusGrad f X₀)
    rw [inner_invertibleMatricesInfManifold X _ v, ContinuousLinearEquiv.apply_symm_apply]
    change dlnMetricInf d Xgl G (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v) = _
    rw [dlnMetricInf_symm, dlnMetricInf_eq_trace_dlnMetricInfInvOp, hinv,
      ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      trace_transpose_frobeniusGrad_mul]
    change fderiv ℝ f X₀ (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v) =
      mvfderiv 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        ((f ∘ (Subtype.val : invertibleMatricesOpen d → Matrix (Fin d) (Fin d) ℝ)) ∘
          TauCeti.WithMetric.ofWithMetric) X v
    rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hf hsub,
      TauCeti.Manifold.mvfderiv_subtype_val_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  rw [← hw, ContinuousLinearEquiv.apply_symm_apply]

/-- Negative Riemannian gradient identification
`-grad_{g^∞} F_β^∞(X) = matrixFlowInfRHS E d β X`. -/
theorem neg_mgradient_freeEnergyInfMatrix_eq {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (X : InvertibleMatricesInfManifold d)
    (hF : DifferentiableAt ℝ (freeEnergyInfMatrix E d β) X.ofWithMetric.1) :
    tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X
      (-TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (freeEnergyInfMatrix E d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X) =
      matrixFlowInfRHS E d β X.ofWithMetric.1 := by
  rw [map_neg, mgradient_invertibleMatricesInfManifold_eq X hF, matrixFlowInfRHS_def]

end Papers.arxiv_2512_06137
