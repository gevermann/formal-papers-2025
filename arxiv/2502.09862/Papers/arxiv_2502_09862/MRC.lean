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

/-!
# Minimal Redundancy Condition (MRC) for Infinite Frames

Formalization of Section 3 of Mondal–Verma–Mohapatra, *Robustness of infinite frames and
Besselian structures* (`arXiv:2502.09862`), proved under standard Lean axioms.

## Main results

- **Theorem 3.1**: `dualFamily_complFrameCLM_eq` and `satisfiesMRC_dualFamily_iff` — a finite
  erasure set `Λ` satisfies MRC for a frame `f` iff it satisfies MRC for its canonical dual
  `S_F⁻¹ f`.
- **Theorem 3.2**: `unitary_complFrameCLM_eq` and `satisfiesMRC_unitary_iff` — MRC is invariant
  under unitary operators `U : H ≃ₗᵢ[𝕜] H`.
- **Proposition 3.3**: `dual_complFrameCLM_eq` and `satisfiesMRC_dual_iff_isUnit_perturbation` —
  exact operator decomposition (eq. (3.2)) and invertibility criterion for MRC on an arbitrary
  dual frame `g = S_F⁻¹ f + h`.
- **Corollary 3.4**: `satisfiesMRC_dualFamily_iff_isUnit_sub` — `Λ` satisfies MRC for the
  canonical dual `S_F⁻¹ f` iff `I - Θ_{(S_F⁻¹ f)_Λ}^* ∘ Θ_{f_Λ}` is invertible.
- **Non-vacuity & sharpness**: concrete infinite-dimensional Hilbert frame `dupFirstFrame` on
  `ℓ²(ℕ, ℂ)` together with a non-canonical Parseval dual `dupFirstNonCanonDual`, witnessing
  MRC satisfaction, MRC failure, canonical-dual invariance, and perturbation sensitivity.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2502_09862

section MRCTheorems

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-! ### Private invertibility and zero-family helpers -/

omit [CompleteSpace H] in
private theorem isUnit_comp_iff_right {A B : H →L[𝕜] H} (hA : IsUnit A) :
    IsUnit (A.comp B) ↔ IsUnit B := by
  rw [← ContinuousLinearMap.mul_def]
  rcases hA with ⟨u, rfl⟩
  constructor
  · intro h
    have h1 : IsUnit ((u⁻¹ : (H →L[𝕜] H)ˣ) * (u * B)) := u⁻¹.isUnit.mul h
    simpa [← mul_assoc] using h1
  · exact u.isUnit.mul

omit [CompleteSpace H] in
private theorem isUnit_comp_iff_left {A B : H →L[𝕜] H} (hB : IsUnit B) :
    IsUnit (A.comp B) ↔ IsUnit A := by
  rw [← ContinuousLinearMap.mul_def]
  rcases hB with ⟨u, rfl⟩
  constructor
  · intro h
    have h1 : IsUnit ((A * u) * (u⁻¹ : (H →L[𝕜] H)ˣ)) := h.mul u⁻¹.isUnit
    simpa [mul_assoc] using h1
  · intro hA
    exact hA.mul u.isUnit

private theorem isUnit_frameEquiv_symm {f : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 f A B) :
    IsUnit hf.frameEquiv.symm.toContinuousLinearMap := by
  refine ⟨⟨hf.frameEquiv.symm.toContinuousLinearMap, hf.frameEquiv.toContinuousLinearMap,
    ?_, ?_⟩, rfl⟩
  · ext x; exact hf.frameEquiv.symm_apply_apply x
  · ext x; exact hf.frameEquiv.apply_symm_apply x

omit [CompleteSpace H] in
private theorem isUnit_linearIsometryEquiv (U : H ≃ₗᵢ[𝕜] H) :
    IsUnit U.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ⟨⟨U.toContinuousLinearEquiv.toContinuousLinearMap,
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · ext x; exact U.apply_symm_apply x
  · ext x; exact U.symm_apply_apply x

omit [CompleteSpace H] in
private theorem isBesselFamily_zero : IsBesselFamily 𝕜 (fun _ : ι ↦ (0 : H)) 0 := by
  rw [isBesselFamily_iff]
  refine ⟨le_rfl, fun x ↦ ?_⟩
  simp

omit [CompleteSpace H] in
private theorem analysisCLM_eq_zero_of_zero {ι' : Type*} {B : ℝ}
    (hv : IsBesselFamily 𝕜 (fun _ : ι' ↦ (0 : H)) B) :
    hv.analysisCLM = 0 := by
  ext x i
  simp [IsBesselFamily.analysisCLM_apply]

private theorem synthesisCLM_eq_zero_of_zero {ι' : Type*} {B : ℝ}
    (hv : IsBesselFamily 𝕜 (fun _ : ι' ↦ (0 : H)) B) :
    hv.synthesisCLM = 0 := by
  rw [hv.synthesisCLM_def, analysisCLM_eq_zero_of_zero hv, map_zero]

/-! ### Theorem 3.1: Canonical dual invariance of MRC -/

/-- The restricted frame operator of the canonical dual `S_F⁻¹ f` on `Λᶜ` equals
`S_F⁻¹ ∘ (Θ_{f_{Λᶜ}}^* ∘ Θ_{f_{Λᶜ}}) ∘ S_F⁻¹`. -/
theorem dualFamily_complFrameCLM_eq {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (Λ : Finset ι) :
    (bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∉ Λ)).frameCLM =
      hf.frameEquiv.symm.toContinuousLinearMap.comp
        ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM.comp
          hf.frameEquiv.symm.toContinuousLinearMap) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hL : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪hf.dualFamily i.1, x⟫_𝕜 • hf.dualFamily i.1)
      ((bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∉ Λ)).frameCLM x) := by
    simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
      (bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∉ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∉ Λ)).analysisCLM x)
  have hbase : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪f i.1, hf.frameEquiv.symm x⟫_𝕜 • f i.1)
      ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM (hf.frameEquiv.symm x)) := by
    simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
      (bessel_restrict hf.isBesselFamily (· ∉ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).analysisCLM (hf.frameEquiv.symm x))
  have hR : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪hf.dualFamily i.1, x⟫_𝕜 • hf.dualFamily i.1)
      (hf.frameEquiv.symm
        ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM (hf.frameEquiv.symm x))) := by
    have h1 := hf.frameEquiv.symm.toContinuousLinearMap.hasSum hbase
    refine h1.congr_fun fun i ↦ ?_
    rw [hf.inner_dualFamily_left, hf.dualFamily_apply]
    exact (map_smul hf.frameEquiv.symm.toContinuousLinearMap _ _).symm
  exact hL.unique hR

/-- A finite erasure set `Λ` satisfies the Minimal Redundancy Condition for a Hilbert frame `f`
if and only if it satisfies the Minimal Redundancy Condition for the canonical dual `S_F⁻¹ f`. -/
theorem satisfiesMRC_dualFamily_iff {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (Λ : Finset ι) :
    SatisfiesMRC 𝕜 f Λ ↔ SatisfiesMRC 𝕜 hf.dualFamily Λ := by
  rw [satisfiesMRC_iff_isUnit_complFrameCLM hf Λ,
    satisfiesMRC_iff_isUnit_complFrameCLM hf.isHilbertFrame_dualFamily Λ,
    dualFamily_complFrameCLM_eq hf Λ]
  have hSinv := isUnit_frameEquiv_symm hf
  rw [isUnit_comp_iff_right hSinv, isUnit_comp_iff_left hSinv]

/-! ### Theorem 3.2: Unitary invariance of MRC -/

/-- For a unitary operator `U : H ≃ₗᵢ[𝕜] H`, the restricted frame operator of `U ∘ f` on `Λᶜ`
is `U ∘ (Θ_{f_{Λᶜ}}^* ∘ Θ_{f_{Λᶜ}}) ∘ U⁻¹`. -/
theorem unitary_complFrameCLM_eq {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (U : H ≃ₗᵢ[𝕜] H) (Λ : Finset ι) :
    (bessel_restrict ((isHilbertFrame_map_linearIsometryEquiv_iff U).mpr hf).isBesselFamily
        (· ∉ Λ)).frameCLM =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM.comp
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  have hfU := (isHilbertFrame_map_linearIsometryEquiv_iff U).mpr hf
  have hL : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪U (f i.1), x⟫_𝕜 • U (f i.1))
      ((bessel_restrict hfU.isBesselFamily (· ∉ Λ)).frameCLM x) := by
    simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
      (bessel_restrict hfU.isBesselFamily (· ∉ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hfU.isBesselFamily (· ∉ Λ)).analysisCLM x)
  have hbase : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪f i.1, U.symm x⟫_𝕜 • f i.1)
      ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM (U.symm x)) := by
    simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
      (bessel_restrict hf.isBesselFamily (· ∉ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).analysisCLM (U.symm x))
  have hR : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪U (f i.1), x⟫_𝕜 • U (f i.1))
      (U ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM (U.symm x))) := by
    have h1 := U.toContinuousLinearEquiv.toContinuousLinearMap.hasSum hbase
    refine h1.congr_fun fun i ↦ ?_
    have hinner : ⟪U (f i.1), x⟫_𝕜 = ⟪f i.1, U.symm x⟫_𝕜 := by
      calc ⟪U (f i.1), x⟫_𝕜 = ⟪U (f i.1), U (U.symm x)⟫_𝕜 := by rw [U.apply_symm_apply]
        _ = ⟪f i.1, U.symm x⟫_𝕜 := U.inner_map_map _ _
    rw [hinner]
    exact (map_smul U.toContinuousLinearEquiv.toContinuousLinearMap _ _).symm
  exact hL.unique hR

/-- A finite erasure set `Λ` satisfies the Minimal Redundancy Condition for a Hilbert frame `f`
if and only if it satisfies the Minimal Redundancy Condition for `U ∘ f`, for any unitary
operator `U : H ≃ₗᵢ[𝕜] H`. -/
theorem satisfiesMRC_unitary_iff {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (U : H ≃ₗᵢ[𝕜] H) (Λ : Finset ι) :
    SatisfiesMRC 𝕜 f Λ ↔ SatisfiesMRC 𝕜 (fun i ↦ U (f i)) Λ := by
  have hfU := (isHilbertFrame_map_linearIsometryEquiv_iff U).mpr hf
  rw [satisfiesMRC_iff_isUnit_complFrameCLM hf Λ,
    satisfiesMRC_iff_isUnit_complFrameCLM hfU Λ,
    unitary_complFrameCLM_eq hf U Λ]
  rw [isUnit_comp_iff_right (isUnit_linearIsometryEquiv U),
    isUnit_comp_iff_left (isUnit_linearIsometryEquiv U.symm)]

/-! ### Proposition 3.3: Operator decomposition and MRC criterion for dual frames -/

private theorem synthesisCLM_comp_analysisCLM_eq_zero_of_dual {f g h : ι → H} {Af Bf Bh : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hdual : IsDualFrame 𝕜 f g)
    (hh : IsBesselFamily 𝕜 h Bh) (hgh : ∀ i, g i = hf.dualFamily i + h i) :
    hh.synthesisCLM.comp hf.isBesselFamily.analysisCLM = 0 ∧
      hf.isBesselFamily.synthesisCLM.comp hh.analysisCLM = 0 := by
  have hcomp : hh.synthesisCLM.comp hf.isBesselFamily.analysisCLM = 0 := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    have h1 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) x := (isDualFrame_iff.mp hdual).2.2 x
    have h2 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • hf.dualFamily i) x :=
      hf.hasSum_inner_smul_dualFamily x
    have h3 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • h i) (x - x) := by
      have hsub := h1.sub h2
      refine hsub.congr_fun fun i ↦ ?_
      rw [hgh i, smul_add, add_sub_cancel_left]
    have h4 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • h i)
        (hh.synthesisCLM (hf.isBesselFamily.analysisCLM x)) := by
      simpa [IsBesselFamily.analysisCLM_apply] using
        hh.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM x)
    simpa [sub_self] using h4.unique h3
  have hcomp' : hf.isBesselFamily.synthesisCLM.comp hh.analysisCLM = 0 := by
    have hadj := congrArg ContinuousLinearMap.adjoint hcomp
    rw [ContinuousLinearMap.adjoint_comp, hh.adjoint_synthesisCLM,
      ← hf.isBesselFamily.synthesisCLM_def, map_zero] at hadj
    exact hadj
  exact ⟨hcomp, hcomp'⟩

/-- Exact operator decomposition for the restricted frame operator of a dual frame
`g = S_F⁻¹ f + h` on the complement of a finite erasure set `Λ`. -/
theorem dual_complFrameCLM_eq {f g h : ι → H} {Af Bf Ag Bg Bh : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg)
    (hdual : IsDualFrame 𝕜 f g) (hh : IsBesselFamily 𝕜 h Bh)
    (hgh : ∀ i, g i = hf.dualFamily i + h i) (Λ : Finset ι) :
    (bessel_restrict hg.isBesselFamily (· ∉ Λ)).frameCLM =
      (ContinuousLinearMap.id 𝕜 H -
          hf.frameEquiv.symm.toContinuousLinearMap.comp
            ((bessel_restrict hf.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
              (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM)).comp
        hf.frameEquiv.symm.toContinuousLinearMap -
      ((bessel_restrict hh (· ∈ Λ)).synthesisCLM.comp
          (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM).comp
        hf.frameEquiv.symm.toContinuousLinearMap -
      hf.frameEquiv.symm.toContinuousLinearMap.comp
        ((bessel_restrict hf.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
          (bessel_restrict hh (· ∈ Λ)).analysisCLM) +
      (bessel_restrict hh (· ∉ Λ)).synthesisCLM.comp
        (bessel_restrict hh (· ∉ Λ)).analysisCLM := by
  let Sinv : H →L[𝕜] H := hf.frameEquiv.symm.toContinuousLinearMap
  obtain ⟨horth1, horth2⟩ := synthesisCLM_comp_analysisCLM_eq_zero_of_dual hf hdual hh hgh
  have h1_op :
      (bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∉ Λ)).frameCLM =
        (ContinuousLinearMap.id 𝕜 H -
            Sinv.comp ((bessel_restrict hf.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
              (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM)).comp Sinv := by
    rw [dualFamily_complFrameCLM_eq hf Λ]
    have hsplit : (bessel_restrict hf.isBesselFamily (· ∈ Λ)).frameCLM +
        (bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM = hf.isBesselFamily.frameCLM :=
      frameCLM_restrict_add_compl hf.isBesselFamily Λ
    have hleft : Sinv.comp (bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM =
        ContinuousLinearMap.id 𝕜 H -
          Sinv.comp ((bessel_restrict hf.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
            (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM) := by
      rw [← IsBesselFamily.frameCLM_def]
      ext x
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
        Sinv, ContinuousLinearEquiv.coe_coe]
      have hx := congrArg (fun L : H →L[𝕜] H ↦ L x) hsplit
      simp only [add_apply] at hx
      have hinv : hf.frameEquiv.symm
          ((bessel_restrict hf.isBesselFamily (· ∈ Λ)).frameCLM x +
            (bessel_restrict hf.isBesselFamily (· ∉ Λ)).frameCLM x) = x := by
        rw [hx]; exact hf.frameEquiv_symm_frameCLM x
      rw [map_add] at hinv
      exact eq_sub_of_add_eq' hinv
    rw [← ContinuousLinearMap.comp_assoc, hleft]
  have h2_op :
      (bessel_restrict hh (· ∉ Λ)).synthesisCLM.comp
          (bessel_restrict hf.isBesselFamily (· ∉ Λ)).analysisCLM =
        -((bessel_restrict hh (· ∈ Λ)).synthesisCLM.comp
          (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM) := by
    have hsp := synthesisCLM_comp_analysisCLM_split hh hf.isBesselFamily Λ
    rw [horth1] at hsp
    exact eq_neg_of_add_eq_zero_right hsp
  have h3_op :
      (bessel_restrict hf.isBesselFamily (· ∉ Λ)).synthesisCLM.comp
          (bessel_restrict hh (· ∉ Λ)).analysisCLM =
        -((bessel_restrict hf.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
          (bessel_restrict hh (· ∈ Λ)).analysisCLM) := by
    have hsp := synthesisCLM_comp_analysisCLM_split hf.isBesselFamily hh Λ
    rw [horth2] at hsp
    exact eq_neg_of_add_eq_zero_right hsp
  ext x
  have hL : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪g i.1, x⟫_𝕜 • g i.1)
      ((bessel_restrict hg.isBesselFamily (· ∉ Λ)).frameCLM x) := by
    simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
      (bessel_restrict hg.isBesselFamily (· ∉ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hg.isBesselFamily (· ∉ Λ)).analysisCLM x)
  have hT1 : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪hf.dualFamily i.1, x⟫_𝕜 • hf.dualFamily i.1)
      ((bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∉ Λ)).frameCLM x) := by
    simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
      (bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∉ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∉ Λ)).analysisCLM x)
  have hT2 : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪hf.dualFamily i.1, x⟫_𝕜 • h i.1)
      (((bessel_restrict hh (· ∉ Λ)).synthesisCLM.comp
          (bessel_restrict hf.isBesselFamily (· ∉ Λ)).analysisCLM).comp Sinv x) := by
    have hbase : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪f i.1, Sinv x⟫_𝕜 • h i.1)
        ((bessel_restrict hh (· ∉ Λ)).synthesisCLM
          ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).analysisCLM (Sinv x))) := by
      simpa [IsBesselFamily.analysisCLM_apply] using
        (bessel_restrict hh (· ∉ Λ)).hasSum_synthesisCLM
          ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).analysisCLM (Sinv x))
    refine hbase.congr_fun fun i ↦ ?_
    rw [hf.inner_dualFamily_left]; rfl
  have hT3 : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪h i.1, x⟫_𝕜 • hf.dualFamily i.1)
      (Sinv.comp ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).synthesisCLM.comp
        (bessel_restrict hh (· ∉ Λ)).analysisCLM) x) := by
    have hbase : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪h i.1, x⟫_𝕜 • f i.1)
        ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).synthesisCLM
          ((bessel_restrict hh (· ∉ Λ)).analysisCLM x)) := by
      simpa [IsBesselFamily.analysisCLM_apply] using
        (bessel_restrict hf.isBesselFamily (· ∉ Λ)).hasSum_synthesisCLM
          ((bessel_restrict hh (· ∉ Λ)).analysisCLM x)
    have hmapped := Sinv.hasSum hbase
    refine hmapped.congr_fun fun i ↦ ?_
    rw [hf.dualFamily_apply]
    exact (map_smul Sinv _ _).symm
  have hT4 : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪h i.1, x⟫_𝕜 • h i.1)
      (((bessel_restrict hh (· ∉ Λ)).synthesisCLM.comp
        (bessel_restrict hh (· ∉ Λ)).analysisCLM) x) := by
    simpa [IsBesselFamily.analysisCLM_apply, ContinuousLinearMap.comp_apply] using
      (bessel_restrict hh (· ∉ Λ)).hasSum_synthesisCLM
        ((bessel_restrict hh (· ∉ Λ)).analysisCLM x)
  have hsum := ((hT1.add hT2).add hT3).add hT4
  have hR : HasSum (fun i : {i : ι // i ∉ Λ} ↦ ⟪g i.1, x⟫_𝕜 • g i.1)
      (((bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∉ Λ)).frameCLM x +
          (((bessel_restrict hh (· ∉ Λ)).synthesisCLM.comp
            (bessel_restrict hf.isBesselFamily (· ∉ Λ)).analysisCLM).comp Sinv) x) +
        (Sinv.comp ((bessel_restrict hf.isBesselFamily (· ∉ Λ)).synthesisCLM.comp
          (bessel_restrict hh (· ∉ Λ)).analysisCLM)) x +
        ((bessel_restrict hh (· ∉ Λ)).synthesisCLM.comp
          (bessel_restrict hh (· ∉ Λ)).analysisCLM) x) := by
    refine hsum.congr_fun fun i ↦ ?_
    rw [hgh i.1, inner_add_left, add_smul, smul_add, smul_add]
    abel
  have heq := hL.unique hR
  rw [heq, h1_op, h2_op, h3_op]
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, map_neg, sub_eq_add_neg, Sinv]

/-- A finite erasure set `Λ` satisfies the Minimal Redundancy Condition for a dual frame
`g = S_F⁻¹ f + h` of `f` if and only if the perturbed frame operator from the dual decomposition
is invertible. Note that this characterization holds for every finite set `Λ`, without needing
to assume `SatisfiesMRC 𝕜 f Λ`. -/
theorem satisfiesMRC_dual_iff_isUnit_perturbation {f g h : ι → H} {Af Bf Ag Bg Bh : ℝ}
    (hf : IsHilbertFrame 𝕜 f Af Bf) (hg : IsHilbertFrame 𝕜 g Ag Bg)
    (hdual : IsDualFrame 𝕜 f g) (hh : IsBesselFamily 𝕜 h Bh)
    (hgh : ∀ i, g i = hf.dualFamily i + h i) (Λ : Finset ι) :
    SatisfiesMRC 𝕜 g Λ ↔
      IsUnit
        ((ContinuousLinearMap.id 𝕜 H -
            hf.frameEquiv.symm.toContinuousLinearMap.comp
              ((bessel_restrict hf.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
                (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM)).comp
          hf.frameEquiv.symm.toContinuousLinearMap -
        ((bessel_restrict hh (· ∈ Λ)).synthesisCLM.comp
            (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM).comp
          hf.frameEquiv.symm.toContinuousLinearMap -
        hf.frameEquiv.symm.toContinuousLinearMap.comp
          ((bessel_restrict hf.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
            (bessel_restrict hh (· ∈ Λ)).analysisCLM) +
        (bessel_restrict hh (· ∉ Λ)).synthesisCLM.comp
          (bessel_restrict hh (· ∉ Λ)).analysisCLM) := by
  rw [satisfiesMRC_iff_isUnit_complFrameCLM hg Λ, dual_complFrameCLM_eq hf hg hdual hh hgh Λ]

/-! ### Corollary 3.4: Invertibility criterion for canonical dual MRC -/

/-- Factoring the finite-section cross-gramian `Θ_{(S_F⁻¹ f)_Λ}^* ∘ Θ_{f_Λ}` through `S_F⁻¹`. -/
theorem dualFamily_synthesisCLM_comp_analysisCLM_restrict_eq {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (Λ : Finset ι) :
    (bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
        (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM =
      hf.frameEquiv.symm.toContinuousLinearMap.comp
        ((bessel_restrict hf.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
          (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [synthesisCLM_comp_analysisCLM_restrict_finset_apply
        hf.isHilbertFrame_dualFamily.isBesselFamily hf.isBesselFamily Λ x,
    synthesisCLM_comp_analysisCLM_restrict_finset_apply
        hf.isBesselFamily hf.isBesselFamily Λ x,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hf.dualFamily_apply]

/-- A finite erasure set `Λ` satisfies the Minimal Redundancy Condition for the canonical dual
`S_F⁻¹ f` if and only if `I - Θ_{(S_F⁻¹ f)_Λ}^* ∘ Θ_{f_Λ}` is invertible. -/
theorem satisfiesMRC_dualFamily_iff_isUnit_sub {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) (Λ : Finset ι) :
    SatisfiesMRC 𝕜 hf.dualFamily Λ ↔
      IsUnit (ContinuousLinearMap.id 𝕜 H -
        (bessel_restrict hf.isHilbertFrame_dualFamily.isBesselFamily (· ∈ Λ)).synthesisCLM.comp
          (bessel_restrict hf.isBesselFamily (· ∈ Λ)).analysisCLM) := by
  have h0 : IsBesselFamily 𝕜 (fun _ : ι ↦ (0 : H)) 0 := isBesselFamily_zero
  have hiff := satisfiesMRC_dual_iff_isUnit_perturbation hf hf.isHilbertFrame_dualFamily
    (isDualFrame_dualFamily hf) h0 (fun i ↦ (add_zero _).symm) Λ
  have hzero1 : (bessel_restrict h0 (· ∈ Λ)).synthesisCLM = 0 :=
    synthesisCLM_eq_zero_of_zero (bessel_restrict h0 (· ∈ Λ))
  have hzero2 : (bessel_restrict h0 (· ∈ Λ)).analysisCLM = 0 :=
    analysisCLM_eq_zero_of_zero (bessel_restrict h0 (· ∈ Λ))
  have hzero3 : (bessel_restrict h0 (· ∉ Λ)).synthesisCLM = 0 :=
    synthesisCLM_eq_zero_of_zero (bessel_restrict h0 (· ∉ Λ))
  rw [hzero1, hzero2, hzero3, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_comp, sub_zero, sub_zero, add_zero,
    ← dualFamily_synthesisCLM_comp_analysisCLM_restrict_eq hf Λ,
    isUnit_comp_iff_left (isUnit_frameEquiv_symm hf)] at hiff
  exact hiff

end MRCTheorems

/-! ### Non-vacuity and sharpness witness on `ℓ²(ℕ, ℂ)` -/

section Witness

/-- Standard orthonormal basis vector `e_n` duplicated at index `0`: `f 0 = e_0` and
`f (n + 1) = e_n` in `ℓ²(ℕ, ℂ)`. -/
def dupFirstFrame : ℕ → lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => lp.single 2 0 (1 : ℂ)
  | n + 1 => lp.single 2 n (1 : ℂ)

/-- Definitional equation for `dupFirstFrame`. -/
theorem dupFirstFrame_def : dupFirstFrame = fun n ↦ match n with
    | 0 => lp.single 2 0 (1 : ℂ)
    | k + 1 => lp.single 2 k (1 : ℂ) := by rfl

/-- Evaluation of `dupFirstFrame` at `0`. -/
@[simp] theorem dupFirstFrame_zero : dupFirstFrame 0 = lp.single 2 0 (1 : ℂ) := by rfl

/-- Evaluation of `dupFirstFrame` at `n + 1`. -/
@[simp] theorem dupFirstFrame_succ (n : ℕ) :
    dupFirstFrame (n + 1) = lp.single 2 n (1 : ℂ) := by rfl

/-- Non-canonical Parseval dual of `dupFirstFrame`: `g 0 = e_0`, `g 1 = 0`, and
`g (n + 2) = e_{n+1}`. -/
def dupFirstNonCanonDual : ℕ → lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => lp.single 2 0 (1 : ℂ)
  | 1 => 0
  | n + 2 => lp.single 2 (n + 1) (1 : ℂ)

/-- Definitional equation for `dupFirstNonCanonDual`. -/
theorem dupFirstNonCanonDual_def : dupFirstNonCanonDual = fun n ↦ match n with
    | 0 => lp.single 2 0 (1 : ℂ)
    | 1 => 0
    | k + 2 => lp.single 2 (k + 1) (1 : ℂ) := by rfl

/-- Evaluation of `dupFirstNonCanonDual` at `0`. -/
@[simp] theorem dupFirstNonCanonDual_zero :
    dupFirstNonCanonDual 0 = lp.single 2 0 (1 : ℂ) := by rfl

/-- Evaluation of `dupFirstNonCanonDual` at `1`. -/
@[simp] theorem dupFirstNonCanonDual_one : dupFirstNonCanonDual 1 = 0 := by rfl

/-- Evaluation of `dupFirstNonCanonDual` at `n + 2`. -/
@[simp] theorem dupFirstNonCanonDual_succ_succ (n : ℕ) :
    dupFirstNonCanonDual (n + 2) = lp.single 2 (n + 1) (1 : ℂ) := by rfl

/-- Perturbation sequence `h = g - S_F⁻¹ f` for `dupFirstFrame` and `dupFirstNonCanonDual`. -/
def dupFirstPerturb : ℕ → lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => (2 : ℂ)⁻¹ • lp.single 2 0 (1 : ℂ)
  | 1 => -((2 : ℂ)⁻¹ • lp.single 2 0 (1 : ℂ))
  | _ + 2 => 0

/-- Definitional equation for `dupFirstPerturb`. -/
theorem dupFirstPerturb_def : dupFirstPerturb = fun n ↦ match n with
    | 0 => (2 : ℂ)⁻¹ • lp.single 2 0 (1 : ℂ)
    | 1 => -((2 : ℂ)⁻¹ • lp.single 2 0 (1 : ℂ))
    | _ + 2 => 0 := by rfl

/-- Evaluation of `dupFirstPerturb` at `0`. -/
@[simp] theorem dupFirstPerturb_zero :
    dupFirstPerturb 0 = (2 : ℂ)⁻¹ • lp.single 2 0 (1 : ℂ) := by rfl

/-- Evaluation of `dupFirstPerturb` at `1`. -/
@[simp] theorem dupFirstPerturb_one :
    dupFirstPerturb 1 = -((2 : ℂ)⁻¹ • lp.single 2 0 (1 : ℂ)) := by rfl

/-- Evaluation of `dupFirstPerturb` at `n + 2`. -/
@[simp] theorem dupFirstPerturb_succ_succ (n : ℕ) : dupFirstPerturb (n + 2) = 0 := by rfl

private theorem inner_lp_single_one (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪lp.single 2 n (1 : ℂ), x⟫_ℂ = x n := by
  simpa using lp.inner_single_left (𝕜 := ℂ) n (1 : ℂ) x

private theorem summable_norm_sq_lp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
  simpa [Real.rpow_two] using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private theorem tsum_norm_sq_lp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∑' n : ℕ, ‖x n‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simpa [Real.rpow_two] using h.symm

private theorem hasSum_smul_lp_single (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ x n • lp.single 2 n (1 : ℂ)) x := by
  have horth : Orthonormal ℂ (fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_lp_single_one]
    simp [lp.single_apply, Pi.single_apply]
  have htot : Submodule.topologicalClosure
      (Submodule.span ℂ (Set.range (fun n : ℕ ↦ lp.single 2 n (1 : ℂ)))) = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top, dense_span_iff_forall_inner_eq_zero]
    intro y hy
    ext n
    simpa [inner_lp_single_one] using hy (lp.single 2 n (1 : ℂ)) ⟨n, rfl⟩
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := HilbertBasis.mk horth htot.ge
  have h := b.hasSum_repr x
  refine h.congr_fun fun n ↦ ?_
  simp [b, HilbertBasis.repr_apply_apply, HilbertBasis.coe_mk, inner_lp_single_one]

/-- `dupFirstFrame` is a Hilbert frame for `ℓ²(ℕ, ℂ)` with frame bounds `A = 1` and `B = 2`. -/
theorem isHilbertFrame_dupFirstFrame : IsHilbertFrame ℂ dupFirstFrame 1 2 := by
  rw [isHilbertFrame_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have hsum : Summable (fun n : ℕ ↦ ‖⟪dupFirstFrame n, x⟫_ℂ‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    simpa [dupFirstFrame_succ, inner_lp_single_one] using summable_norm_sq_lp x
  have htsum : ∑' n : ℕ, ‖⟪dupFirstFrame n, x⟫_ℂ‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x‖ ^ 2 := by
    rw [hsum.tsum_eq_zero_add]
    simp only [dupFirstFrame_zero, dupFirstFrame_succ, inner_lp_single_one, tsum_norm_sq_lp]
  have h0le : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← tsum_norm_sq_lp x]
    exact (summable_norm_sq_lp x).le_tsum 0 fun _ _ ↦ sq_nonneg _
  refine ⟨hsum, ?_, ?_⟩ <;> rw [htsum] <;> nlinarith [sq_nonneg ‖x 0‖]

/-- `dupFirstNonCanonDual` is a Parseval frame for `ℓ²(ℕ, ℂ)` (`A = B = 1`). -/
theorem isHilbertFrame_dupFirstNonCanonDual : IsHilbertFrame ℂ dupFirstNonCanonDual 1 1 := by
  rw [isHilbertFrame_iff]
  refine ⟨by norm_num, le_rfl, fun x ↦ ?_⟩
  have htail : Summable (fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr (summable_norm_sq_lp x)
  have hsum : Summable (fun n : ℕ ↦ ‖⟪dupFirstNonCanonDual n, x⟫_ℂ‖ ^ 2) := by
    rw [← summable_nat_add_iff 2]
    simpa [dupFirstNonCanonDual_succ_succ, inner_lp_single_one] using htail
  have htsum : ∑' n : ℕ, ‖⟪dupFirstNonCanonDual n, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
    simp only [dupFirstNonCanonDual_zero, dupFirstNonCanonDual_one,
      dupFirstNonCanonDual_succ_succ, inner_zero_left, norm_zero, zero_pow two_ne_zero, zero_add,
      inner_lp_single_one]
    rw [← (summable_norm_sq_lp x).tsum_eq_zero_add, tsum_norm_sq_lp]
  refine ⟨hsum, ?_, ?_⟩ <;> rw [htsum] <;> linarith

/-- `dupFirstNonCanonDual` is a dual frame of `dupFirstFrame`. -/
theorem isDualFrame_dupFirstFrame_nonCanonDual :
    IsDualFrame ℂ dupFirstFrame dupFirstNonCanonDual := by
  rw [isDualFrame_iff]
  refine ⟨isFrame_of_isHilbertFrame isHilbertFrame_dupFirstFrame,
    isFrame_of_isHilbertFrame isHilbertFrame_dupFirstNonCanonDual, fun x ↦ ?_⟩
  let σ : ℕ → ℕ := fun n ↦ match n with | 0 => 0 | k + 1 => k + 2
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    cases a <;> cases b <;> dsimp [σ] at hab <;> omega
  have hzero : ∀ m ∉ Set.range σ, ⟪dupFirstFrame m, x⟫_ℂ • dupFirstNonCanonDual m = 0 := by
    intro m hm
    match m with
    | 0 => exact absurd ⟨0, rfl⟩ hm
    | 1 => simp [dupFirstNonCanonDual_one]
    | k + 2 => exact absurd ⟨k + 1, rfl⟩ hm
  rw [← hσ_inj.hasSum_iff hzero]
  refine (hasSum_smul_lp_single x).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp [σ, dupFirstFrame_zero, dupFirstNonCanonDual_zero, inner_lp_single_one]
  | succ k => simp [σ, dupFirstFrame_succ, dupFirstNonCanonDual_succ_succ, inner_lp_single_one]

/-- `dupFirstPerturb` is a Bessel family with Bessel bound `1 / 2`. -/
theorem isBesselFamily_dupFirstPerturb : IsBesselFamily ℂ dupFirstPerturb (1 / 2) := by
  rw [isBesselFamily_iff]
  refine ⟨by norm_num, fun x ↦ ?_⟩
  have hsum : Summable (fun n : ℕ ↦ ‖⟪dupFirstPerturb n, x⟫_ℂ‖ ^ 2) := by
    rw [← summable_nat_add_iff 2]
    simp [dupFirstPerturb_succ_succ]
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
  have htail0 : ∑' n : ℕ, ‖⟪dupFirstPerturb (n + 2), x⟫_ℂ‖ ^ 2 = 0 := by
    simp [dupFirstPerturb_succ_succ]
  rw [htail0, add_zero]
  have h0le : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← tsum_norm_sq_lp x]
    exact (summable_norm_sq_lp x).le_tsum 0 fun _ _ ↦ sq_nonneg _
  have hterm : ‖⟪dupFirstPerturb 0, x⟫_ℂ‖ ^ 2 = (1 / 4) * ‖x 0‖ ^ 2 := by
    rw [dupFirstPerturb_zero, inner_smul_left, inner_lp_single_one, norm_mul, mul_pow]
    have hnorm : ‖(starRingEnd ℂ) (2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by norm_num
    rw [hnorm]; ring
  have hterm1 : ‖⟪dupFirstPerturb 1, x⟫_ℂ‖ ^ 2 = (1 / 4) * ‖x 0‖ ^ 2 := by
    rw [dupFirstPerturb_one, inner_neg_left, norm_neg]
    simpa [dupFirstPerturb_zero] using hterm
  rw [hterm, hterm1]
  linarith

private theorem dupFirstFrame_frameCLM_single_zero :
    isHilbertFrame_dupFirstFrame.isBesselFamily.frameCLM (lp.single 2 0 (1 : ℂ)) =
      (2 : ℂ) • lp.single 2 0 (1 : ℂ) := by
  have hhas : HasSum (fun n : ℕ ↦ ⟪dupFirstFrame n, lp.single 2 0 (1 : ℂ)⟫_ℂ • dupFirstFrame n)
      (isHilbertFrame_dupFirstFrame.isBesselFamily.frameCLM (lp.single 2 0 (1 : ℂ))) := by
    simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
      isHilbertFrame_dupFirstFrame.isBesselFamily.hasSum_synthesisCLM
        (isHilbertFrame_dupFirstFrame.isBesselFamily.analysisCLM (lp.single 2 0 (1 : ℂ)))
  have hfin : HasSum (fun n : ℕ ↦ ⟪dupFirstFrame n, lp.single 2 0 (1 : ℂ)⟫_ℂ • dupFirstFrame n)
      ((2 : ℂ) • lp.single 2 0 (1 : ℂ)) := by
    have hsum2 : ∑ i ∈ Finset.range 2,
        ⟪dupFirstFrame i, lp.single 2 0 (1 : ℂ)⟫_ℂ • dupFirstFrame i =
        (2 : ℂ) • lp.single 2 0 (1 : ℂ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [dupFirstFrame_zero, dupFirstFrame_succ, two_smul]
    rw [← hsum2]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by
      have : ¬ n < 2 := by simpa [Finset.mem_range] using hn
      omega⟩
    simp [dupFirstFrame_succ, inner_lp_single_one, lp.single_apply]
  exact hhas.unique hfin

private theorem dupFirstFrame_frameCLM_single_succ (k : ℕ) :
    isHilbertFrame_dupFirstFrame.isBesselFamily.frameCLM (lp.single 2 (k + 1) (1 : ℂ)) =
      lp.single 2 (k + 1) (1 : ℂ) := by
  have hhas : HasSum
      (fun n : ℕ ↦ ⟪dupFirstFrame n, lp.single 2 (k + 1) (1 : ℂ)⟫_ℂ • dupFirstFrame n)
      (isHilbertFrame_dupFirstFrame.isBesselFamily.frameCLM (lp.single 2 (k + 1) (1 : ℂ))) := by
    simpa [IsBesselFamily.frameCLM_apply, IsBesselFamily.analysisCLM_apply] using
      isHilbertFrame_dupFirstFrame.isBesselFamily.hasSum_synthesisCLM
        (isHilbertFrame_dupFirstFrame.isBesselFamily.analysisCLM (lp.single 2 (k + 1) (1 : ℂ)))
  have hsingle : HasSum
      (fun n : ℕ ↦ ⟪dupFirstFrame n, lp.single 2 (k + 1) (1 : ℂ)⟫_ℂ • dupFirstFrame n)
      (lp.single 2 (k + 1) (1 : ℂ)) := by
    have h := hasSum_single (k + 2) (f := fun n : ℕ ↦
      ⟪dupFirstFrame n, lp.single 2 (k + 1) (1 : ℂ)⟫_ℂ • dupFirstFrame n) fun n hn ↦ by
      cases n with
      | zero => simp [dupFirstFrame_zero, inner_lp_single_one, lp.single_apply]
      | succ m =>
        have hmk : m ≠ k + 1 := fun h ↦ hn (by omega)
        simp [dupFirstFrame_succ, inner_lp_single_one, lp.single_apply, hmk]
    simpa [dupFirstFrame_succ, inner_lp_single_one, lp.single_apply] using h
  exact hhas.unique hsingle

/-- Exact decomposition `dupFirstNonCanonDual n = S_F⁻¹ (dupFirstFrame n) + dupFirstPerturb n`
showing `dupFirstNonCanonDual` is a genuine non-canonical dual frame. -/
theorem dupFirstNonCanonDual_eq_dualFamily_add_perturb (n : ℕ) :
    dupFirstNonCanonDual n =
      isHilbertFrame_dupFirstFrame.dualFamily n + dupFirstPerturb n := by
  have hinv0 : isHilbertFrame_dupFirstFrame.frameEquiv.symm (lp.single 2 0 (1 : ℂ)) =
      (2 : ℂ)⁻¹ • lp.single 2 0 (1 : ℂ) := by
    have h1 := congrArg isHilbertFrame_dupFirstFrame.frameEquiv.symm
      dupFirstFrame_frameCLM_single_zero
    rw [isHilbertFrame_dupFirstFrame.frameEquiv_symm_frameCLM, map_smul] at h1
    have h2 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (2 : ℂ)⁻¹ • v) h1.symm
    simpa [smul_smul] using h2
  have hinvS : ∀ k : ℕ, isHilbertFrame_dupFirstFrame.frameEquiv.symm (lp.single 2 (k + 1) (1 : ℂ)) =
      lp.single 2 (k + 1) (1 : ℂ) := fun k ↦ by
    have h1 := congrArg isHilbertFrame_dupFirstFrame.frameEquiv.symm
      (dupFirstFrame_frameCLM_single_succ k)
    rw [isHilbertFrame_dupFirstFrame.frameEquiv_symm_frameCLM] at h1
    exact h1.symm
  match n with
  | 0 =>
    rw [dupFirstNonCanonDual_zero, isHilbertFrame_dupFirstFrame.dualFamily_apply,
      dupFirstFrame_zero, hinv0, dupFirstPerturb_zero, ← add_smul]
    norm_num
  | 1 =>
    rw [dupFirstNonCanonDual_one, isHilbertFrame_dupFirstFrame.dualFamily_apply,
      dupFirstFrame_succ, hinv0, dupFirstPerturb_one, add_neg_cancel]
  | k + 2 =>
    rw [dupFirstNonCanonDual_succ_succ, isHilbertFrame_dupFirstFrame.dualFamily_apply,
      dupFirstFrame_succ, hinvS k, dupFirstPerturb_succ_succ, add_zero]

/-- `dupFirstNonCanonDual` is distinct from the canonical dual of `dupFirstFrame`. -/
theorem dupFirstNonCanonDual_ne_dualFamily :
    dupFirstNonCanonDual ≠ isHilbertFrame_dupFirstFrame.dualFamily := by
  intro heq
  have h1 := congrFun heq 1
  have h2 := dupFirstNonCanonDual_eq_dualFamily_add_perturb 1
  rw [h1, left_eq_add] at h2
  have hval := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h2
  rw [dupFirstPerturb_one, lp.coeFn_neg, lp.coeFn_smul, Pi.neg_apply, Pi.smul_apply,
    lp.single_apply] at hval
  simp at hval

/-- The singleton erasure `{0}` satisfies MRC for `dupFirstFrame`. -/
theorem satisfiesMRC_dupFirstFrame_singleton_zero :
    SatisfiesMRC ℂ dupFirstFrame {0} := by
  rw [satisfiesMRC_iff, dense_span_iff_forall_inner_eq_zero]
  intro x hx
  ext n
  have hmem : dupFirstFrame (n + 1) ∈ dupFirstFrame '' (({0} : Finset ℕ) : Set ℕ)ᶜ :=
    ⟨n + 1, by simp, rfl⟩
  simpa [dupFirstFrame_succ, inner_lp_single_one] using hx _ hmem

/-- The singleton erasure `{0}` satisfies MRC for the canonical dual of `dupFirstFrame`. -/
theorem satisfiesMRC_dupFirstFrame_dualFamily_singleton_zero :
    SatisfiesMRC ℂ isHilbertFrame_dupFirstFrame.dualFamily {0} :=
  (satisfiesMRC_dualFamily_iff isHilbertFrame_dupFirstFrame {0}).mp
    satisfiesMRC_dupFirstFrame_singleton_zero

/-- The two-element erasure `{0, 1}` fails MRC for `dupFirstFrame`. -/
theorem not_satisfiesMRC_dupFirstFrame_pair_zero_one :
    ¬ SatisfiesMRC ℂ dupFirstFrame {0, 1} := by
  rw [satisfiesMRC_iff, dense_span_iff_forall_inner_eq_zero]
  push Not
  refine ⟨lp.single 2 0 (1 : ℂ), ?_, ?_⟩
  · rintro v ⟨n, hn, rfl⟩
    have hn0 : n ≠ 0 := by simpa using fun h ↦ hn (by simp [h])
    have hn1 : n ≠ 1 := by simpa using fun h ↦ hn (by simp [h])
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp [dupFirstFrame_succ, inner_lp_single_one, lp.single_apply]
  · intro h0
    have := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h0
    simp [lp.single_apply] at this

/-- The singleton erasure `{0}` fails MRC for the non-canonical dual `dupFirstNonCanonDual`,
demonstrating that MRC does not transfer automatically to arbitrary dual frames. -/
theorem not_satisfiesMRC_dupFirstNonCanonDual_singleton_zero :
    ¬ SatisfiesMRC ℂ dupFirstNonCanonDual {0} := by
  rw [satisfiesMRC_iff, dense_span_iff_forall_inner_eq_zero]
  push Not
  refine ⟨lp.single 2 0 (1 : ℂ), ?_, ?_⟩
  · rintro v ⟨n, hn, rfl⟩
    have hn0 : n ≠ 0 := by simpa using hn
    match n with
    | 0 => exact absurd rfl hn0
    | 1 => simp [dupFirstNonCanonDual_one]
    | k + 2 => simp [dupFirstNonCanonDual_succ_succ, inner_lp_single_one, lp.single_apply]
  · intro h0
    have := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h0
    simp [lp.single_apply] at this

/-- The singleton erasure `{1}` satisfies MRC for the non-canonical dual `dupFirstNonCanonDual`,
positively inhabiting the dual-frame invertibility criterion on a non-canonical dual. -/
theorem satisfiesMRC_dupFirstNonCanonDual_singleton_one :
    SatisfiesMRC ℂ dupFirstNonCanonDual {1} := by
  rw [satisfiesMRC_iff, dense_span_iff_forall_inner_eq_zero]
  intro x hx
  ext n
  cases n with
  | zero =>
    have hmem : dupFirstNonCanonDual 0 ∈ dupFirstNonCanonDual '' (({1} : Finset ℕ) : Set ℕ)ᶜ :=
      ⟨0, by simp, rfl⟩
    simpa [dupFirstNonCanonDual_zero, inner_lp_single_one] using hx _ hmem
  | succ k =>
    have hmem : dupFirstNonCanonDual (k + 2) ∈
        dupFirstNonCanonDual '' (({1} : Finset ℕ) : Set ℕ)ᶜ :=
      ⟨k + 2, by simp, rfl⟩
    simpa [dupFirstNonCanonDual_succ_succ, inner_lp_single_one] using hx _ hmem

end Witness

end Papers.arxiv_2502_09862
