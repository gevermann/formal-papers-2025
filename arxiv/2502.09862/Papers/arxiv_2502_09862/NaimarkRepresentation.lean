module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Geetika Verma, Ram
   Narayan Mohapatra, "Robustness of infinite frames and Besselian structures",
   arXiv:2502.09862, https://arxiv.org/abs/2502.09862. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09862.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Naimark Dilation, Frame Norm Identity, and Unitary Representation

Formalization of the Naimark dilation representation, the frame-element norm identity, and the
unitary representation proposition (Section 4.1 of Mondal–Verma–Mohapatra, `arXiv:2502.09862`),
using standard Lean axioms.

## Main declarations

- Positive square roots and canonical Parseval frame: `frameSqrtCLM`, `frameInvSqrtCLM`,
  `frameSqrtCLM_comp_frameInvSqrtCLM`, `frameInvSqrtCLM_comp_frameSqrtCLM`, `canonicalParseval`,
  `isParsevalFrame_canonicalParseval`.
- Naimark dilation: `hasOrthogonalProjection_range_linearIsometry`,
  `naimarkDilation_of_isParsevalFrame`, `naimarkDilation_of_isHilbertFrame`,
  `isParsevalFrame_of_starProjection_hilbertBasis`.
- Frame norm identity: `norm_sq_eq_tsum_naimark_inner_sq`,
  `hasSum_canonicalParseval_hilbertBasis`, `inner_naimark_eq_tsum_hilbertBasis`,
  `norm_sq_eq_tsum_hilbertBasis_naimark`.
- Unitary representation (repairs and counterexample):
  `parsevalFrame_unitarily_equivalent_naimark_expansion`,
  `exists_naimarkDilation_unitarily_equivalent_of_isParsevalFrame`,
  `canonicalParseval_unitarily_equivalent_naimark_expansion`,
  `exists_naimarkDilation_unitarily_equivalent_canonicalParseval`,
  `counterexample_prop4_10_non_parseval`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2502_09862

/-! ### Square roots of the frame operator and canonical Parseval frame -/

section CanonicalParseval

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- The positive square root `S_F^{1/2}` of the frame operator of a Hilbert frame `f`. -/
def frameSqrtCLM {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) : H →L[𝕜] H :=
  hf.isBesselFamily.frameCLM.posSqrt

/-- Definitional equation for `frameSqrtCLM`. -/
theorem frameSqrtCLM_def {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    frameSqrtCLM hf = hf.isBesselFamily.frameCLM.posSqrt := by rfl

/-- Evaluation formula for `frameSqrtCLM`. -/
@[simp] theorem frameSqrtCLM_apply {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) (x : H) :
    frameSqrtCLM hf x = hf.isBesselFamily.frameCLM.posSqrt x := by rfl

/-- The positive square root `S_F^{-1/2}` of the inverse frame operator of a Hilbert frame `f`. -/
def frameInvSqrtCLM {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) : H →L[𝕜] H :=
  (hf.frameEquiv.symm : H →L[𝕜] H).posSqrt

/-- Definitional equation for `frameInvSqrtCLM`. -/
theorem frameInvSqrtCLM_def {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    frameInvSqrtCLM hf = (hf.frameEquiv.symm : H →L[𝕜] H).posSqrt := by rfl

/-- Evaluation formula for `frameInvSqrtCLM`. -/
@[simp] theorem frameInvSqrtCLM_apply {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) (x : H) :
    frameInvSqrtCLM hf x = (hf.frameEquiv.symm : H →L[𝕜] H).posSqrt x := by rfl

/-- `frameSqrtCLM hf` is nonnegative in the Loewner order. -/
theorem frameSqrtCLM_nonneg {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    0 ≤ frameSqrtCLM hf :=
  ContinuousLinearMap.posSqrt_nonneg _

/-- `frameInvSqrtCLM hf` is nonnegative in the Loewner order. -/
theorem frameInvSqrtCLM_nonneg {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    0 ≤ frameInvSqrtCLM hf :=
  ContinuousLinearMap.posSqrt_nonneg _

/-- `frameSqrtCLM hf` is self-adjoint. -/
theorem isSelfAdjoint_frameSqrtCLM {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    IsSelfAdjoint (frameSqrtCLM hf) :=
  ContinuousLinearMap.isSelfAdjoint_posSqrt _

/-- `frameInvSqrtCLM hf` is self-adjoint. -/
theorem isSelfAdjoint_frameInvSqrtCLM {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    IsSelfAdjoint (frameInvSqrtCLM hf) :=
  ContinuousLinearMap.isSelfAdjoint_posSqrt _

/-- The square of `frameSqrtCLM hf` equals the frame operator `S_F`. -/
theorem frameSqrtCLM_comp_self {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    frameSqrtCLM hf ∘L frameSqrtCLM hf = hf.isBesselFamily.frameCLM :=
  ContinuousLinearMap.posSqrt_comp_posSqrt
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr hf.isBesselFamily.isPositive_frameCLM)

/-- The square of `frameInvSqrtCLM hf` equals the inverse frame operator `S_F⁻¹`. -/
theorem frameInvSqrtCLM_comp_self {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    frameInvSqrtCLM hf ∘L frameInvSqrtCLM hf = (hf.frameEquiv.symm : H →L[𝕜] H) :=
  ContinuousLinearMap.posSqrt_comp_posSqrt
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr hf.isPositive_frameEquiv_symm)

private theorem frameSqrtCLM_eq_frameCLM_comp_frameInvSqrtCLM {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) :
    frameSqrtCLM hf = hf.isBesselFamily.frameCLM ∘L frameInvSqrtCLM hf ∧
      hf.isBesselFamily.frameCLM ∘L frameInvSqrtCLM hf =
        frameInvSqrtCLM hf ∘L hf.isBesselFamily.frameCLM := by
  let S : H →L[𝕜] H := hf.isBesselFamily.frameCLM
  let Sinv : H →L[𝕜] H := (hf.frameEquiv.symm : H →L[𝕜] H)
  let R : H →L[𝕜] H := frameInvSqrtCLM hf
  have hR2 : R ∘L R = Sinv := frameInvSqrtCLM_comp_self hf
  have hSSinv : S ∘L Sinv = ContinuousLinearMap.id 𝕜 H := by
    ext x; exact hf.frameCLM_frameEquiv_symm x
  have hSinvS : Sinv ∘L S = ContinuousLinearMap.id 𝕜 H := by
    ext x; exact hf.frameEquiv_symm_frameCLM x
  let Q : H →L[𝕜] H := S ∘L R
  let Q' : H →L[𝕜] H := R ∘L S
  have hQR : Q ∘L R = ContinuousLinearMap.id 𝕜 H := by
    change (S ∘L R) ∘L R = ContinuousLinearMap.id 𝕜 H
    rw [ContinuousLinearMap.comp_assoc, hR2, hSSinv]
  have hRQ' : R ∘L Q' = ContinuousLinearMap.id 𝕜 H := by
    change R ∘L (R ∘L S) = ContinuousLinearMap.id 𝕜 H
    rw [← ContinuousLinearMap.comp_assoc, hR2, hSinvS]
  have hQQ' : Q = Q' := by
    calc Q = Q ∘L ContinuousLinearMap.id 𝕜 H := (ContinuousLinearMap.comp_id Q).symm
      _ = Q ∘L (R ∘L Q') := by rw [hRQ']
      _ = (Q ∘L R) ∘L Q' := (ContinuousLinearMap.comp_assoc Q R Q').symm
      _ = ContinuousLinearMap.id 𝕜 H ∘L Q' := by rw [hQR]
      _ = Q' := ContinuousLinearMap.id_comp Q'
  have hRQ : R ∘L Q = ContinuousLinearMap.id 𝕜 H := by rw [hQQ']; exact hRQ'
  have hQ2 : Q ∘L Q = S := by
    calc Q ∘L Q = Q ∘L Q' := by rw [← hQQ']
      _ = (S ∘L R) ∘L (R ∘L S) := rfl
      _ = S ∘L ((R ∘L R) ∘L S) := by
          rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
      _ = S ∘L (Sinv ∘L S) := by rw [hR2]
      _ = S ∘L ContinuousLinearMap.id 𝕜 H := by rw [hSinvS]
      _ = S := ContinuousLinearMap.comp_id S
  have hRadj : R.adjoint = R := (isSelfAdjoint_frameInvSqrtCLM hf).adjoint_eq
  have hQadj : Q.adjoint = Q := by
    change (S ∘L R).adjoint = Q
    rw [ContinuousLinearMap.adjoint_comp, hRadj,
      hf.isBesselFamily.isSelfAdjoint_frameCLM.adjoint_eq]
    exact hQQ'.symm
  have hQpos : Q.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · calc ⟪Q x, y⟫_𝕜
          = ⟪x, Q.adjoint y⟫_𝕜 := (ContinuousLinearMap.adjoint_inner_right Q x y).symm
        _ = ⟪x, Q y⟫_𝕜 := by rw [hQadj]
    · have hRQx : R (Q x) = x := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : H →L[𝕜] H ↦ L x) hRQ
      have hEq : ⟪Q x, x⟫_𝕜 = ⟪R (Q x), Q x⟫_𝕜 := by
        calc ⟪Q x, x⟫_𝕜
            = ⟪Q x, R (Q x)⟫_𝕜 := by rw [hRQx]
          _ = ⟪Q x, R.adjoint (Q x)⟫_𝕜 := by rw [hRadj]
          _ = ⟪R (Q x), Q x⟫_𝕜 := ContinuousLinearMap.adjoint_inner_right R (Q x) (Q x)
      rw [hEq]
      exact ((ContinuousLinearMap.isPositive_iff _).mp
        (ContinuousLinearMap.isPositive_posSqrt Sinv)).2 (Q x)
  have hSnonneg : 0 ≤ S :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr hf.isBesselFamily.isPositive_frameCLM
  have hQnonneg : 0 ≤ Q := ContinuousLinearMap.nonneg_iff_isPositive.mpr hQpos
  have hQeq : Q = frameSqrtCLM hf :=
    (ContinuousLinearMap.eq_posSqrt_iff hSnonneg).mpr ⟨hQnonneg, hQ2⟩
  exact ⟨hQeq.symm, hQQ'⟩

/-- `S_F^{1/2} ∘ S_F^{-1/2} = id`. -/
theorem frameSqrtCLM_comp_frameInvSqrtCLM {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    frameSqrtCLM hf ∘L frameInvSqrtCLM hf = ContinuousLinearMap.id 𝕜 H := by
  rw [(frameSqrtCLM_eq_frameCLM_comp_frameInvSqrtCLM hf).1, ContinuousLinearMap.comp_assoc,
    frameInvSqrtCLM_comp_self hf]
  ext x
  exact hf.frameCLM_frameEquiv_symm x

/-- `S_F^{-1/2} ∘ S_F^{1/2} = id`. -/
theorem frameInvSqrtCLM_comp_frameSqrtCLM {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    frameInvSqrtCLM hf ∘L frameSqrtCLM hf = ContinuousLinearMap.id 𝕜 H := by
  rw [(frameSqrtCLM_eq_frameCLM_comp_frameInvSqrtCLM hf).1,
    (frameSqrtCLM_eq_frameCLM_comp_frameInvSqrtCLM hf).2,
    ← ContinuousLinearMap.comp_assoc, frameInvSqrtCLM_comp_self hf]
  ext x
  exact hf.frameEquiv_symm_frameCLM x

/-- Pointwise right-inverse identity `S_F^{1/2} (S_F^{-1/2} x) = x`. -/
theorem frameSqrtCLM_frameInvSqrtCLM {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    (x : H) : frameSqrtCLM hf (frameInvSqrtCLM hf x) = x := by
  simpa [ContinuousLinearMap.comp_apply] using
    congrArg (fun L : H →L[𝕜] H ↦ L x) (frameSqrtCLM_comp_frameInvSqrtCLM hf)

/-- Pointwise left-inverse identity `S_F^{-1/2} (S_F^{1/2} x) = x`. -/
theorem frameInvSqrtCLM_frameSqrtCLM {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    (x : H) : frameInvSqrtCLM hf (frameSqrtCLM hf x) = x := by
  simpa [ContinuousLinearMap.comp_apply] using
    congrArg (fun L : H →L[𝕜] H ↦ L x) (frameInvSqrtCLM_comp_frameSqrtCLM hf)

/-- Conjugation of the frame operator by `S_F^{-1/2}` yields the identity operator. -/
theorem frameInvSqrtCLM_comp_frameCLM_comp_frameInvSqrtCLM {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) :
    frameInvSqrtCLM hf ∘L hf.isBesselFamily.frameCLM ∘L frameInvSqrtCLM hf =
      ContinuousLinearMap.id 𝕜 H := by
  rw [← (frameSqrtCLM_eq_frameCLM_comp_frameInvSqrtCLM hf).1]
  exact frameInvSqrtCLM_comp_frameSqrtCLM hf

/-- The canonical Parseval frame `S_F^{-1/2} F` associated to a Hilbert frame `f`. -/
def canonicalParseval {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) : ι → H :=
  fun i ↦ frameInvSqrtCLM hf (f i)

/-- Definitional equation for `canonicalParseval`. -/
theorem canonicalParseval_def {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    canonicalParseval hf = fun i ↦ frameInvSqrtCLM hf (f i) := by rfl

/-- Evaluation formula for `canonicalParseval`. -/
@[simp] theorem canonicalParseval_apply {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    (i : ι) : canonicalParseval hf i = frameInvSqrtCLM hf (f i) := by rfl

/-- Applying `S_F^{1/2}` recovers the original frame from its canonical Parseval frame. -/
theorem frameSqrtCLM_canonicalParseval {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    (i : ι) : frameSqrtCLM hf (canonicalParseval hf i) = f i :=
  frameSqrtCLM_frameInvSqrtCLM hf (f i)

/-- The canonical Parseval family `S_F^{-1/2} F` is a Parseval frame for `H`. -/
theorem isParsevalFrame_canonicalParseval {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    IsParsevalFrame 𝕜 (canonicalParseval hf) := by
  rw [isParsevalFrame_iff, isHilbertFrame_iff]
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
  have hRadj : (frameInvSqrtCLM hf).adjoint = frameInvSqrtCLM hf :=
    (isSelfAdjoint_frameInvSqrtCLM hf).adjoint_eq
  have hinner : (fun i ↦ ‖⟪canonicalParseval hf i, x⟫_𝕜‖ ^ 2) =
      fun i ↦ ‖⟪f i, frameInvSqrtCLM hf x⟫_𝕜‖ ^ 2 := by
    ext i
    rw [canonicalParseval_apply]
    congr 2
    calc ⟪frameInvSqrtCLM hf (f i), x⟫_𝕜
        = ⟪f i, (frameInvSqrtCLM hf).adjoint x⟫_𝕜 :=
          (ContinuousLinearMap.adjoint_inner_right (frameInvSqrtCLM hf) (f i) x).symm
      _ = ⟪f i, frameInvSqrtCLM hf x⟫_𝕜 := by rw [hRadj]
  rw [hinner]
  have heq : ∑' i, ‖⟪f i, frameInvSqrtCLM hf x⟫_𝕜‖ ^ 2 = 1 * ‖x‖ ^ 2 := by
    rw [← hf.isBesselFamily.re_inner_frameCLM_self (frameInvSqrtCLM hf x)]
    have hmove : ⟪hf.isBesselFamily.frameCLM (frameInvSqrtCLM hf x), frameInvSqrtCLM hf x⟫_𝕜 =
        ⟪frameInvSqrtCLM hf (hf.isBesselFamily.frameCLM (frameInvSqrtCLM hf x)), x⟫_𝕜 := by
      calc ⟪hf.isBesselFamily.frameCLM (frameInvSqrtCLM hf x), frameInvSqrtCLM hf x⟫_𝕜
          = ⟪hf.isBesselFamily.frameCLM (frameInvSqrtCLM hf x),
              (frameInvSqrtCLM hf).adjoint x⟫_𝕜 := by rw [hRadj]
        _ = ⟪frameInvSqrtCLM hf (hf.isBesselFamily.frameCLM (frameInvSqrtCLM hf x)), x⟫_𝕜 :=
            ContinuousLinearMap.adjoint_inner_right (frameInvSqrtCLM hf) _ x
    have hid : frameInvSqrtCLM hf (hf.isBesselFamily.frameCLM (frameInvSqrtCLM hf x)) = x := by
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun L : H →L[𝕜] H ↦ L x)
          (frameInvSqrtCLM_comp_frameCLM_comp_frameInvSqrtCLM hf)
    rw [hmove, hid, inner_self_eq_norm_sq, one_mul]
  exact ⟨hf.isBesselFamily.summable (frameInvSqrtCLM hf x), le_of_eq heq.symm, le_of_eq heq⟩

end CanonicalParseval

/-! ### Naimark dilation theorem -/

section NaimarkDilation

variable {𝕜 H H' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- The range of a linear isometry from a complete Hilbert space admits an orthogonal projection.
-/
theorem hasOrthogonalProjection_range_linearIsometry (ιMap : H →ₗᵢ[𝕜] H') :
    (LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection := by
  have hcomp : IsComplete (LinearMap.range ιMap.toLinearMap : Set H') := by
    change IsComplete (Set.range ιMap)
    exact ιMap.isometry.isUniformInducing.isComplete_range
  have : CompleteSpace (LinearMap.range ιMap.toLinearMap) := hcomp.completeSpace_coe
  infer_instance

/-- **Naimark Dilation Theorem** for Parseval frames: every Parseval frame `v : ι → H` dilates to
the standard orthonormal basis of `ℓ²(ι)` via an isometric embedding `H →ₗᵢ[𝕜] ℓ²(ι)` whose
orthogonal projection maps each basis vector `e i` to `ιMap (v i)`. -/
theorem naimarkDilation_of_isParsevalFrame {v : ι → H} (hp : IsParsevalFrame 𝕜 v) :
    ∃ (ιMap : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
      (e : HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2))
      (_ : (LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection),
      ∀ i : ι, (LinearMap.range ιMap.toLinearMap).starProjection (e i) = ιMap (v i) := by
  have hframe : IsHilbertFrame 𝕜 v 1 1 := isParsevalFrame_iff.mp hp
  have hnorm : ∀ x : H, ‖hframe.isBesselFamily.analysisCLM x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖hframe.isBesselFamily.analysisCLM x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hframe.isBesselFamily.norm_analysisCLM_apply_sq x]
      have hb := (isHilbertFrame_iff.mp hframe).2.2 x
      linarith [hb.2.1, hb.2.2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let ιMap : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
    { toLinearMap := hframe.isBesselFamily.analysisCLM.toLinearMap
      norm_map' := hnorm }
  let e : HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 (lp (fun _ : ι ↦ 𝕜) 2))
  have hproj : (LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_range_linearIsometry ιMap
  refine ⟨ιMap, e, hproj, fun i ↦ ?_⟩
  let M : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := LinearMap.range ιMap.toLinearMap
  have hmem : ιMap (v i) ∈ M := ⟨v i, rfl⟩
  have horth : e i - ιMap (v i) ∈ Mᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro y ⟨x, rfl⟩
    rw [inner_sub_right, sub_eq_zero]
    have h1 : ⟪ιMap x, e i⟫_𝕜 = starRingEnd 𝕜 (⟪v i, x⟫_𝕜) := by
      rw [← inner_conj_symm]
      congr 1
      have hrepr : ⟪e i, ιMap x⟫_𝕜 = (e.repr (ιMap x)) i := (e.repr_apply_apply (ιMap x) i).symm
      rw [hrepr]
      change (hframe.isBesselFamily.analysisCLM x : ι → 𝕜) i = ⟪v i, x⟫_𝕜
      exact hframe.isBesselFamily.analysisCLM_apply x i
    have h2 : ⟪ιMap x, ιMap (v i)⟫_𝕜 = starRingEnd 𝕜 (⟪v i, x⟫_𝕜) := by
      rw [ιMap.inner_map_map, inner_conj_symm]
    change ⟪ιMap x, e i⟫_𝕜 = ⟪ιMap x, ιMap (v i)⟫_𝕜
    rw [h1, h2]
  have hsplit : e i = ιMap (v i) + (e i - ιMap (v i)) := (add_sub_cancel _ _).symm
  have hP1 : M.starProjection (ιMap (v i)) = ιMap (v i) :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have hP2 : M.starProjection (e i - ιMap (v i)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff M).mpr horth
  calc M.starProjection (e i)
      = M.starProjection (ιMap (v i) + (e i - ιMap (v i))) := by rw [← hsplit]
    _ = M.starProjection (ιMap (v i)) + M.starProjection (e i - ιMap (v i)) := map_add _ _ _
    _ = ιMap (v i) := by rw [hP1, hP2, add_zero]

/-- **Naimark Dilation Theorem** for a general Hilbert frame: every Hilbert frame `f : ι → H`
admits a Naimark dilation of its canonical Parseval frame `S_F^{-1/2} F` inside `ℓ²(ι)`. -/
theorem naimarkDilation_of_isHilbertFrame {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    ∃ (ιMap : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
      (e : HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2))
      (_ : (LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection),
      ∀ i : ι,
        (LinearMap.range ιMap.toLinearMap).starProjection (e i) =
          ιMap (canonicalParseval hf i) :=
  naimarkDilation_of_isParsevalFrame (isParsevalFrame_canonicalParseval hf)

end NaimarkDilation

/-! ### Frame norm identity via Naimark dilation -/

section NormIdentity

variable {𝕜 H H' ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

omit [CompleteSpace H] in
/-- Helper lemma: inner product of an embedded vector with a dilated basis vector equals the inner
product with the projected vector. -/
private theorem inner_map_eq_inner_of_starProjection {ιMap : H →ₗᵢ[𝕜] H'}
    [(LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection] {u : H} {w : H'}
    (hP : (LinearMap.range ιMap.toLinearMap).starProjection w = ιMap u) (x : H) :
    ⟪ιMap x, w⟫_𝕜 = ⟪x, u⟫_𝕜 := by
  let M : Submodule 𝕜 H' := LinearMap.range ιMap.toLinearMap
  have hx : M.starProjection (ιMap x) = ιMap x :=
    Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  calc ⟪ιMap x, w⟫_𝕜
      = ⟪M.starProjection (ιMap x), w⟫_𝕜 := by rw [hx]
    _ = ⟪ιMap x, M.starProjection w⟫_𝕜 :=
        Submodule.inner_starProjection_left_eq_right M (ιMap x) w
    _ = ⟪ιMap x, ιMap u⟫_𝕜 := by rw [hP]
    _ = ⟪x, u⟫_𝕜 := ιMap.inner_map_map x u

/-- Norm identity for any Hilbert frame `f : ι → H` and any Naimark dilation `(H', ιMap, e)` of
its canonical Parseval frame `S_F^{-1/2} F`: for every index `j`,
`‖f j‖² = ∑' i, ‖⟪ιMap (f i), e j⟫‖²`. -/
theorem norm_sq_eq_tsum_naimark_inner_sq {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    (ιMap : H →ₗᵢ[𝕜] H') [(LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection]
    (e : HilbertBasis ι 𝕜 H')
    (hP : ∀ i : ι,
      (LinearMap.range ιMap.toLinearMap).starProjection (e i) = ιMap (canonicalParseval hf i))
    (j : ι) :
    ‖f j‖ ^ 2 = ∑' i : ι, ‖⟪ιMap (f i), e j⟫_𝕜‖ ^ 2 := by
  have hSnonneg : 0 ≤ hf.isBesselFamily.frameCLM :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr hf.isBesselFamily.isPositive_frameCLM
  calc ‖f j‖ ^ 2
      = ‖frameSqrtCLM hf (canonicalParseval hf j)‖ ^ 2 := by
        rw [frameSqrtCLM_canonicalParseval]
    _ = RCLike.re ⟪hf.isBesselFamily.frameCLM (canonicalParseval hf j),
          canonicalParseval hf j⟫_𝕜 :=
        ContinuousLinearMap.norm_posSqrt_apply_sq hSnonneg (canonicalParseval hf j)
    _ = ∑' i : ι, ‖⟪f i, canonicalParseval hf j⟫_𝕜‖ ^ 2 :=
        hf.isBesselFamily.re_inner_frameCLM_self (canonicalParseval hf j)
    _ = ∑' i : ι, ‖⟪ιMap (f i), e j⟫_𝕜‖ ^ 2 := by
        congr 1; ext i
        rw [inner_map_eq_inner_of_starProjection (hP j) (f i)]

/-- Expansion of the projected Naimark basis vector `S_F^{-1/2} f_j` in any orthonormal basis
`φ : HilbertBasis κ 𝕜 H`. -/
theorem hasSum_canonicalParseval_hilbertBasis {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    (ιMap : H →ₗᵢ[𝕜] H') [(LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection]
    (e : HilbertBasis ι 𝕜 H') (φ : HilbertBasis κ 𝕜 H)
    (hP : ∀ i : ι,
      (LinearMap.range ιMap.toLinearMap).starProjection (e i) = ιMap (canonicalParseval hf i))
    (j : ι) :
    HasSum (fun k : κ ↦ ⟪ιMap (φ k), e j⟫_𝕜 • φ k) (canonicalParseval hf j) := by
  refine (φ.hasSum_repr (canonicalParseval hf j)).congr_fun fun k ↦ ?_
  rw [φ.repr_apply_apply, inner_map_eq_inner_of_starProjection (hP j) (φ k)]

/-- Expansion of the Naimark inner product `⟪ιMap (f i), e j⟫` in an orthonormal basis `φ` of `H`.
-/
theorem inner_naimark_eq_tsum_hilbertBasis {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    (ιMap : H →ₗᵢ[𝕜] H') [(LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection]
    (e : HilbertBasis ι 𝕜 H') (φ : HilbertBasis κ 𝕜 H)
    (hP : ∀ i : ι,
      (LinearMap.range ιMap.toLinearMap).starProjection (e i) = ιMap (canonicalParseval hf i))
    (i j : ι) :
    ⟪ιMap (f i), e j⟫_𝕜 = ∑' k : κ, ⟪ιMap (φ k), e j⟫_𝕜 * ⟪f i, φ k⟫_𝕜 := by
  have hsum := (innerSL 𝕜 (f i)).hasSum (hasSum_canonicalParseval_hilbertBasis hf ιMap e φ hP j)
  have hsum' : HasSum (fun k : κ ↦ ⟪ιMap (φ k), e j⟫_𝕜 * ⟪f i, φ k⟫_𝕜)
      ⟪f i, canonicalParseval hf j⟫_𝕜 := by
    simpa [innerSL_apply_apply, inner_smul_right] using hsum
  rw [inner_map_eq_inner_of_starProjection (hP j) (f i)]
  exact hsum'.tsum_eq.symm

/-- Orthonormal-basis form of the frame norm identity: expressing `S_F^{-1/2} f_j` in an
orthonormal basis `φ` yields `‖f j‖² = ∑' i, ‖∑' k, ⟪ιMap (φ k), e j⟫ * ⟪f i, φ k⟫‖²` and
equals `∑' i, ‖⟪ιMap (f i), e j⟫‖²`. -/
theorem norm_sq_eq_tsum_hilbertBasis_naimark {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B)
    (ιMap : H →ₗᵢ[𝕜] H') [(LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection]
    (e : HilbertBasis ι 𝕜 H') (φ : HilbertBasis κ 𝕜 H)
    (hP : ∀ i : ι,
      (LinearMap.range ιMap.toLinearMap).starProjection (e i) = ιMap (canonicalParseval hf i))
    (j : ι) :
    ‖f j‖ ^ 2 = ∑' i : ι, ‖∑' k : κ, ⟪ιMap (φ k), e j⟫_𝕜 * ⟪f i, φ k⟫_𝕜‖ ^ 2 ∧
      ‖f j‖ ^ 2 = ∑' i : ι, ‖⟪ιMap (f i), e j⟫_𝕜‖ ^ 2 := by
  have hnorm := norm_sq_eq_tsum_naimark_inner_sq hf ιMap e hP j
  refine ⟨?_, hnorm⟩
  rw [hnorm]
  congr 1; ext i
  rw [inner_naimark_eq_tsum_hilbertBasis hf ιMap e φ hP i j]

end NormIdentity

/-! ### Unitary representation via Naimark dilation (sharp repairs and counterexample) -/

section UnitaryRepresentation

variable {𝕜 H H' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

omit [CompleteSpace H] in
/-- Converse of Naimark dilation: if an orthonormal basis `e` of `H'` projects orthogonally onto
an isometrically embedded family `ιMap ∘ f`, then `f` is automatically a Parseval frame for `H`. -/
theorem isParsevalFrame_of_starProjection_hilbertBasis {f : ι → H}
    (ιMap : H →ₗᵢ[𝕜] H') [(LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection]
    (e : HilbertBasis ι 𝕜 H')
    (hP : ∀ i : ι, (LinearMap.range ιMap.toLinearMap).starProjection (e i) = ιMap (f i)) :
    IsParsevalFrame 𝕜 f := by
  rw [isParsevalFrame_iff, isHilbertFrame_iff]
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
  have hinner : (fun i : ι ↦ ‖⟪f i, x⟫_𝕜‖ ^ 2) = fun i : ι ↦ ‖⟪e i, ιMap x⟫_𝕜‖ ^ 2 := by
    ext i
    have h1 : ⟪f i, x⟫_𝕜 = starRingEnd 𝕜 ⟪x, f i⟫_𝕜 := (inner_conj_symm _ _).symm
    have h2 : ⟪e i, ιMap x⟫_𝕜 = starRingEnd 𝕜 ⟪ιMap x, e i⟫_𝕜 := (inner_conj_symm _ _).symm
    rw [h1, h2, inner_map_eq_inner_of_starProjection (hP i) x]
  rw [hinner]
  have he := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp e.isParsevalFrame)).2.2 (ιMap x)
  rw [ιMap.norm_map] at he
  exact he

omit [CompleteSpace H] in
/-- Sharp repair (a) for Parseval frames: given an orthonormal basis `φ : HilbertBasis ι 𝕜 H` and
any Naimark dilation `(H', ιMap, e)` with `P (e i) = ιMap (f i)`, the family `f` is a Parseval
frame and the unitary operator `T = e.repr.symm ∘ φ.repr : H ≃ₗᵢ[𝕜] H'` maps `φ j ↦ e j` and
satisfies `T (f i) = ∑' j, ⟪ιMap (φ j), e i⟫ • e j` for every `i`. -/
theorem parsevalFrame_unitarily_equivalent_naimark_expansion {f : ι → H}
    (φ : HilbertBasis ι 𝕜 H) (ιMap : H →ₗᵢ[𝕜] H')
    [(LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection]
    (e : HilbertBasis ι 𝕜 H')
    (hP : ∀ i : ι, (LinearMap.range ιMap.toLinearMap).starProjection (e i) = ιMap (f i)) :
    let T : H ≃ₗᵢ[𝕜] H' := φ.repr.trans e.repr.symm
    IsParsevalFrame 𝕜 f ∧ (∀ j : ι, T (φ j) = e j) ∧
      ∀ i : ι, HasSum (fun j : ι ↦ ⟪ιMap (φ j), e i⟫_𝕜 • e j) (T (f i)) := by
  classical
  let T : H ≃ₗᵢ[𝕜] H' := φ.repr.trans e.repr.symm
  have hTφ : ∀ j : ι, T (φ j) = e j := fun j ↦ by
    change e.repr.symm (φ.repr (φ j)) = e j
    rw [φ.repr_self j]
    exact e.repr_symm_single j
  refine ⟨isParsevalFrame_of_starProjection_hilbertBasis ιMap e hP, hTφ, fun i ↦ ?_⟩
  have hsumφ : HasSum (fun j : ι ↦ ⟪ιMap (φ j), e i⟫_𝕜 • φ j) (f i) := by
    refine (φ.hasSum_repr (f i)).congr_fun fun j ↦ ?_
    rw [φ.repr_apply_apply, inner_map_eq_inner_of_starProjection (hP i) (φ j)]
  have hTsum := T.toContinuousLinearEquiv.toContinuousLinearMap.hasSum hsumφ
  refine hTsum.congr_fun fun j ↦ ?_
  change ⟪ιMap (φ j), e i⟫_𝕜 • e j = T (⟪ιMap (φ j), e i⟫_𝕜 • φ j)
  rw [map_smul, hTφ j]

/-- Existential form of the Parseval-frame unitary representation using the canonical Naimark
dilation into `ℓ²(ι)`. -/
theorem exists_naimarkDilation_unitarily_equivalent_of_isParsevalFrame {f : ι → H}
    (hp : IsParsevalFrame 𝕜 f) (φ : HilbertBasis ι 𝕜 H) :
    ∃ (ιMap : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
      (e : HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2))
      (_ : (LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection)
      (T : H ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2),
      (∀ i : ι, (LinearMap.range ιMap.toLinearMap).starProjection (e i) = ιMap (f i)) ∧
      (∀ j : ι, T (φ j) = e j) ∧
      ∀ i : ι, HasSum (fun j : ι ↦ ⟪ιMap (φ j), e i⟫_𝕜 • e j) (T (f i)) := by
  obtain ⟨ιMap, e, hproj, hP⟩ := naimarkDilation_of_isParsevalFrame hp
  have hrep := parsevalFrame_unitarily_equivalent_naimark_expansion φ ιMap e hP
  exact ⟨ιMap, e, hproj, φ.repr.trans e.repr.symm, hP, hrep.2.1, hrep.2.2⟩

/-- Sharp repair (b) for general Hilbert frames: the canonical Parseval frame `S_F^{-1/2} F` of
any Hilbert frame `f : ι → H` is unitarily equivalent via `T = e.repr.symm ∘ φ.repr` to the
Naimark expansion `{∑' j, ⟪ιMap (φ j), e i⟫ • e j}`. -/
theorem canonicalParseval_unitarily_equivalent_naimark_expansion {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (φ : HilbertBasis ι 𝕜 H)
    (ιMap : H →ₗᵢ[𝕜] H') [(LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection]
    (e : HilbertBasis ι 𝕜 H')
    (hP : ∀ i : ι,
      (LinearMap.range ιMap.toLinearMap).starProjection (e i) = ιMap (canonicalParseval hf i)) :
    let T : H ≃ₗᵢ[𝕜] H' := φ.repr.trans e.repr.symm
    (∀ j : ι, T (φ j) = e j) ∧
      ∀ i : ι, HasSum (fun j : ι ↦ ⟪ιMap (φ j), e i⟫_𝕜 • e j)
        (T (canonicalParseval hf i)) :=
  (parsevalFrame_unitarily_equivalent_naimark_expansion φ ιMap e hP).2

/-- Existential form of the canonical Parseval unitary representation for any Hilbert frame. -/
theorem exists_naimarkDilation_unitarily_equivalent_canonicalParseval {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (φ : HilbertBasis ι 𝕜 H) :
    ∃ (ιMap : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
      (e : HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2))
      (_ : (LinearMap.range ιMap.toLinearMap).HasOrthogonalProjection)
      (T : H ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2),
      (∀ i : ι,
        (LinearMap.range ιMap.toLinearMap).starProjection (e i) =
          ιMap (canonicalParseval hf i)) ∧
      (∀ j : ι, T (φ j) = e j) ∧
      ∀ i : ι, HasSum (fun j : ι ↦ ⟪ιMap (φ j), e i⟫_𝕜 • e j)
        (T (canonicalParseval hf i)) :=
  exists_naimarkDilation_unitarily_equivalent_of_isParsevalFrame
    (isParsevalFrame_canonicalParseval hf) φ

/-- Counterexample to the literal non-Parseval unitary equivalence claim: on `ℓ²(ℕ, ℂ)` with its
standard Hilbert basis `φ`, the scaled orthonormal basis `f i = 2 • φ i` is a Besselian frame
(with frame bounds `A = B = 4`), yet for every Hilbert space `H'`, every isometric embedding
`ιMap : ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] H'`, every Hilbert basis `e : HilbertBasis ℕ ℂ H'`, and every unitary
operator `T : ℓ²(ℕ, ℂ) ≃ₗᵢ[ℂ] H'`, the expansion `T (f i) = ∑' j, ⟪ιMap (φ j), e i⟫ • e j`
fails (since `‖T (f 0)‖² = 4` whereas `∑' j, ‖⟪ιMap (φ j), e 0⟫‖² ≤ ‖e 0‖² = 1`). -/
theorem counterexample_prop4_10_non_parseval.{u} :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let φ : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    let f : ℕ → H := fun i ↦ (2 : ℂ) • φ i
    IsHilbertFrame ℂ f 4 4 ∧
      IsBesselianFrame ℂ f ∧
      ∀ (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
        (ιMap : H →ₗᵢ[ℂ] H') (e : HilbertBasis ℕ ℂ H') (T : H ≃ₗᵢ[ℂ] H'),
        ¬ ∀ i : ℕ, HasSum (fun j : ℕ ↦ ⟪ιMap (φ j), e i⟫_ℂ • e j) (T (f i)) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let φ : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
  let f : ℕ → H := fun i ↦ (2 : ℂ) • φ i
  have hframe : IsHilbertFrame ℂ f 4 4 := by
    rw [isHilbertFrame_iff]
    refine ⟨by norm_num, le_rfl, fun x ↦ ?_⟩
    have hparse := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp φ.isParsevalFrame)).2.2 x
    have hterm : (fun i ↦ ‖⟪f i, x⟫_ℂ‖ ^ 2) = fun i ↦ 4 * ‖⟪φ i, x⟫_ℂ‖ ^ 2 := by
      ext i
      simp only [f, inner_smul_left, Complex.conj_ofNat, norm_mul, Complex.norm_ofNat, mul_pow]
      norm_num
    rw [hterm]
    refine ⟨hparse.1.mul_left 4, ?_, ?_⟩
    · rw [tsum_mul_left]; linarith [hparse.2.1]
    · rw [tsum_mul_left]; linarith [hparse.2.2]
  have hbess : IsBesselianFrame ℂ f := by
    rw [isBesselianFrame_iff]
    refine ⟨isFrame_of_isHilbertFrame hframe, fun a ⟨x, hx⟩ ↦ ?_⟩
    have hcoeff : ∀ k : ℕ, (2 : ℂ) * a k = ⟪φ k, x⟫_ℂ := fun k ↦ by
      have hlim : Tendsto (fun N ↦ ⟪φ k, ∑ i ∈ Finset.range N, a i • f i⟫_ℂ)
          atTop (𝓝 ⟪φ k, x⟫_ℂ) :=
        ((innerSL ℂ (φ k)).continuous.tendsto x).comp hx
      have hev : ∀ᶠ N in atTop,
          ⟪φ k, ∑ i ∈ Finset.range N, a i • f i⟫_ℂ = (2 : ℂ) * a k := by
        refine Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩
        rw [inner_sum]
        have hk : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_succ_le hN)
        rw [Finset.sum_eq_single k]
        · have hφkk : ⟪φ k, φ k⟫_ℂ = 1 := by simpa using orthonormal_iff_ite.mp φ.orthonormal k k
          simp only [f, inner_smul_right, hφkk]
          ring
        · intro i _ hik
          simp only [f, inner_smul_right, φ.orthonormal.2 (Ne.symm hik), mul_zero]
        · intro hnot; exact absurd hk hnot
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hlim
    have ha_eq : a = fun k ↦ ⟪φ k, (2 : ℂ)⁻¹ • x⟫_ℂ := by
      ext k
      rw [inner_smul_right, ← hcoeff k]
      ring
    rw [ha_eq]
    exact (isParsevalFrame_iff.mp φ.isParsevalFrame).isBesselFamily.memℓp ((2 : ℂ)⁻¹ • x)
  refine ⟨hframe, hbess, ?_⟩
  intro H' _ _ _ ιMap e T hsum
  have h0 : HasSum (fun j : ℕ ↦ ⟪ιMap (φ j), e 0⟫_ℂ • e j) (T (f 0)) := hsum 0
  have hnorm_Tf0 : ‖T (f 0)‖ ^ 2 = 4 := by
    rw [T.norm_map]
    simp only [f, norm_smul, Complex.norm_ofNat, φ.orthonormal.1 0, mul_one]
    norm_num
  have hinner_eq : ∀ k : ℕ, ⟪e k, T (f 0)⟫_ℂ = ⟪ιMap (φ k), e 0⟫_ℂ := fun k ↦ by
    have h1 : HasSum (fun j : ℕ ↦ ⟪ιMap (φ j), e 0⟫_ℂ * ⟪e k, e j⟫_ℂ) ⟪e k, T (f 0)⟫_ℂ := by
      simpa [innerSL_apply_apply, inner_smul_right] using (innerSL ℂ (e k)).hasSum h0
    have h2 : HasSum (fun j : ℕ ↦ ⟪ιMap (φ j), e 0⟫_ℂ * ⟪e k, e j⟫_ℂ) ⟪ιMap (φ k), e 0⟫_ℂ := by
      have hsingle : HasSum (fun j : ℕ ↦ ⟪ιMap (φ j), e 0⟫_ℂ * ⟪e k, e j⟫_ℂ)
          (⟪ιMap (φ k), e 0⟫_ℂ * ⟪e k, e k⟫_ℂ) :=
        hasSum_single k fun j hjk ↦ by rw [e.orthonormal.2 (Ne.symm hjk), mul_zero]
      have hekk : ⟪e k, e k⟫_ℂ = 1 := by simpa using orthonormal_iff_ite.mp e.orthonormal k k
      rw [hekk, mul_one] at hsingle
      exact hsingle
    exact h1.unique h2
  have htsum_eq : ∑' k : ℕ, ‖⟪ιMap (φ k), e 0⟫_ℂ‖ ^ 2 = 4 := by
    have he := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp e.isParsevalFrame)).2.2 (T (f 0))
    have hparse_eq : ∑' k : ℕ, ‖⟪e k, T (f 0)⟫_ℂ‖ ^ 2 = ‖T (f 0)‖ ^ 2 := by
      linarith [he.2.1, he.2.2]
    have hcongr : (fun k : ℕ ↦ ‖⟪ιMap (φ k), e 0⟫_ℂ‖ ^ 2) =
        fun k : ℕ ↦ ‖⟪e k, T (f 0)⟫_ℂ‖ ^ 2 := by
      ext k; rw [hinner_eq k]
    rw [hcongr, hparse_eq, hnorm_Tf0]
  have horth : Orthonormal ℂ (fun k : ℕ ↦ ιMap (φ k)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [ιMap.inner_map_map, orthonormal_iff_ite.mp φ.orthonormal i j]
  have hbessel_le : ∑' k : ℕ, ‖⟪ιMap (φ k), e 0⟫_ℂ‖ ^ 2 ≤ 1 := by
    have hle := horth.isBesselFamily.tsum_le (e 0)
    simpa [e.orthonormal.1 0] using hle
  linarith

end UnitaryRepresentation

end Papers.arxiv_2502_09862
