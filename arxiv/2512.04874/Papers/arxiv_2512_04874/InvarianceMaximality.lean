module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Shorting Dynamics and
   Structured Kernel Regularization", arXiv:2512.04874 (v1), https://arxiv.org/abs/2512.04874.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Papers.arxiv_2512_04874.KernelDynamics

/-!
# Invariance and Maximality of the Limit Kernel

Formalization of Section 3 of James Tian, *Shorting Dynamics and Structured Kernel
Regularization* (`arXiv:2512.04874v1`):

1. **Subspace reduction and preservation on `Uᗮ`**:
   when `T_n = P_U T_n P_U` for all `n ≥ 1` on a closed subspace `U`, both `U` and `Uᗮ` reduce
   every iterate `R_n` (`P_U R_n = R_n P_U`), `R_n|_{Uᗮ} = I_{Uᗮ}`, and `R_∞|_{Uᗮ} = I_{Uᗮ}`.
2. **Subspace exhaustion and limit projection**:
   under the exhaustion hypothesis `⟪x, R_n x⟫ → 0` for all `x ∈ U`, `R_∞ = P_{Uᗮ}` and
   `K_∞(s, t) = V(s)† P_{Uᗮ} V(t)`.
3. **Radon–Nikodym contraction correspondence**:
   every positive kernel `Ktilde ⪯ K_0` admits a unique positive contraction `0 ≤ Q ≤ 1` on
   `RKHS.OfKernel K_0` with `Ktilde(s, t) = V(s)† Q V(t)`.
4. **Invariance and Loewner maximality**:
   `K_∞` is positive and dominated by `K_0`, dominates every `Ktilde ⪯ K_0` whose Radon–Nikodym
   contraction annihilates `U`, and is the unique Loewner-maximal kernel in that class.

## Main declarations

* `Papers.«arxiv-2512.04874».commute_starProjection_shortingSeq`,
  `Papers.«arxiv-2512.04874».commute_starProjection_orthogonal_shortingSeq`,
  `Papers.«arxiv-2512.04874».shortingSeq_comp_starProjection_orthogonal`,
  `Papers.«arxiv-2512.04874».shortingSeq_block_decomp`,
  `Papers.«arxiv-2512.04874».shortingSeq_mem_of_mem`,
  `Papers.«arxiv-2512.04874».shortingSeq_mem_orthogonal_of_mem`,
  `Papers.«arxiv-2512.04874».shortingSeq_apply_of_mem_orthogonal`,
  `Papers.«arxiv-2512.04874».shortingSeq_restrict_orthogonal_eq_one`,
  `Papers.«arxiv-2512.04874».commute_starProjection_shortingLimit`,
  `Papers.«arxiv-2512.04874».shortingLimit_comp_starProjection_orthogonal`,
  `Papers.«arxiv-2512.04874».shortingLimit_apply_of_mem_orthogonal`,
  `Papers.«arxiv-2512.04874».shortingLimit_restrict_orthogonal_eq_one`.
* `Papers.«arxiv-2512.04874».shortingLimit_apply_eq_zero_of_mem`,
  `Papers.«arxiv-2512.04874».shortingLimit_eq_starProjection_orthogonal`,
  `Papers.«arxiv-2512.04874».shortingLimitKernel_eq_starProjection_orthogonal`.
* `Papers.«arxiv-2512.04874».existsUnique_contraction_of_kernel_le`,
  `Papers.«arxiv-2512.04874».existsUnique_contraction_of_kernel_le_canonical`.
* `Papers.«arxiv-2512.04874».annihilates_iff_posSqrt_annihilates`,
  `Papers.«arxiv-2512.04874».annihilates_iff_posSqrt_range_le_orthogonal`,
  `Papers.«arxiv-2512.04874».annihilates_iff_posSqrt_canonicalFeatureMap_mem_orthogonal`,
  `Papers.«arxiv-2512.04874».shortingLimitKernel_posSemidef_and_le`,
  `Papers.«arxiv-2512.04874».kernel_le_shortingLimitKernel_of_annihilates`,
  `Papers.«arxiv-2512.04874».kernel_le_shortingLimitKernel_of_le_of_annihilates`,
  `Papers.«arxiv-2512.04874».shortingLimitKernel_mem_annihilating_class`,
  `Papers.«arxiv-2512.04874».eq_shortingLimitKernel_of_isMax_annihilating`.

## Source correspondence

* `skernel.tex` (`arXiv:2512.04874v1`, `\label{sec:3}`):
  - Lemma 3.1 (`skernel.tex:466-479`, `\label{lem:3-1}`):
    `commute_starProjection_shortingSeq`, `commute_starProjection_orthogonal_shortingSeq`,
    `shortingSeq_comp_starProjection_orthogonal`, `shortingSeq_block_decomp`,
    `shortingSeq_mem_of_mem`, `shortingSeq_mem_orthogonal_of_mem`,
    `shortingSeq_apply_of_mem_orthogonal`, `shortingSeq_restrict_orthogonal_eq_one`,
    `commute_starProjection_shortingLimit`, `shortingLimit_comp_starProjection_orthogonal`,
    `shortingLimit_apply_of_mem_orthogonal`, `shortingLimit_restrict_orthogonal_eq_one`.
  - Lemma 3.2 (`skernel.tex:528-564`, `\label{lem:3-2}`, `\label{eq:c-1}`):
    `shortingLimit_apply_eq_zero_of_mem`, `shortingLimit_eq_starProjection_orthogonal`,
    `shortingLimitKernel_eq_starProjection_orthogonal`.
  - Lemma 3.3 (`skernel.tex:571-585`, `\label{lem:rn}`):
    `existsUnique_contraction_of_kernel_le`, `existsUnique_contraction_of_kernel_le_canonical`.
  - Theorem 3.4 (`skernel.tex:598-622`, `\label{thm:c-4}`):
    `annihilates_iff_posSqrt_annihilates`, `annihilates_iff_posSqrt_range_le_orthogonal`,
    `annihilates_iff_posSqrt_canonicalFeatureMap_mem_orthogonal`,
    `shortingLimitKernel_posSemidef_and_le`,
    `kernel_le_shortingLimitKernel_of_annihilates`,
    `kernel_le_shortingLimitKernel_of_le_of_annihilates`,
    `shortingLimitKernel_mem_annihilating_class`,
    `eq_shortingLimitKernel_of_isMax_annihilating`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2512_04874

/-! ### 1. Subspace reduction and exhaustion on a Hilbert space `ℋ` -/

section SubspaceReduction

variable {𝕜 ℋ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ]

private lemma one_comp_op (f : ℋ →L[𝕜] ℋ) : (1 : ℋ →L[𝕜] ℋ) ∘L f = f := by
  ext x; simp

private lemma comp_one_op (f : ℋ →L[𝕜] ℋ) : f ∘L (1 : ℋ →L[𝕜] ℋ) = f := by
  ext x; simp

private lemma starProjection_comp_self (V : Submodule 𝕜 ℋ) [V.HasOrthogonalProjection] :
    V.starProjection ∘L V.starProjection = V.starProjection :=
  V.isIdempotentElem_starProjection.eq

private lemma starProjection_eq_zero_of_orthogonal (V : Submodule 𝕜 ℋ) [V.HasOrthogonalProjection]
    {x : ℋ} (hx : x ∈ Vᗮ) : V.starProjection x = 0 := by
  rw [Submodule.starProjection_apply, V.orthogonalProjectionOnto_eq_zero_iff.mpr hx,
    Submodule.coe_zero]

private lemma starProjection_comp_orthogonal (U : Submodule 𝕜 ℋ) [U.HasOrthogonalProjection] :
    U.starProjection ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection = 0 := by
  ext x; simp only [ContinuousLinearMap.comp_apply, zero_apply]
  exact starProjection_eq_zero_of_orthogonal U ((Uᗮ : Submodule 𝕜 ℋ).starProjection_apply_mem x)

private lemma starProjection_add_orthogonal (U : Submodule 𝕜 ℋ) [U.HasOrthogonalProjection] :
    U.starProjection + (Uᗮ : Submodule 𝕜 ℋ).starProjection = 1 := by
  ext x; simp

private lemma orthogonalProjectionOnto_comp_subtypeL (U : Submodule 𝕜 ℋ)
    [U.HasOrthogonalProjection] :
    U.orthogonalProjectionOnto ∘L U.subtypeL = 1 := by
  ext u; simp

private lemma subtypeL_comp_orthogonalProjectionOnto (U : Submodule 𝕜 ℋ)
    [U.HasOrthogonalProjection] :
    U.subtypeL ∘L U.orthogonalProjectionOnto = U.starProjection := rfl

variable [CompleteSpace ℋ]

private lemma isSelfAdjoint_starProjection_sub (V : Submodule 𝕜 ℋ)
    [V.HasOrthogonalProjection] :
    IsSelfAdjoint V.starProjection := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  have h1 : ⟪V.starProjection x, y - V.starProjection y⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem x)
      (V.sub_starProjection_mem_orthogonal y)
  have h2 : ⟪x - V.starProjection x, V.starProjection y⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal (V.starProjection_apply_mem y)
      (V.sub_starProjection_mem_orthogonal x)
  rw [inner_sub_right, sub_eq_zero] at h1
  rw [inner_sub_left, sub_eq_zero] at h2
  exact h1.trans h2.symm

private lemma isStarProjection_sub (V : Submodule 𝕜 ℋ) [V.HasOrthogonalProjection] :
    IsStarProjection V.starProjection :=
  ⟨V.isIdempotentElem_starProjection, isSelfAdjoint_starProjection_sub V⟩

private lemma subtypeL_adjoint_eq (U : Submodule 𝕜 ℋ) [CompleteSpace U] :
    U.subtypeL.adjoint = U.orthogonalProjectionOnto := by
  rw [← U.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.adjoint_adjoint]

private lemma posSqrt_reduction_decomp (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    {R : ℋ →L[𝕜] ℋ} (hR : 0 ≤ R)
    (hcomm : U.starProjection ∘L R = R ∘L U.starProjection)
    (horth : R ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection = (Uᗮ : Submodule 𝕜 ℋ).starProjection) :
    let RU : U →L[𝕜] U := U.orthogonalProjectionOnto ∘L R ∘L U.subtypeL
    R.posSqrt = U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto +
      (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
  intro RU
  set Porth : ℋ →L[𝕜] ℋ := (Uᗮ : Submodule 𝕜 ℋ).starProjection
  set S : ℋ →L[𝕜] ℋ := U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto + Porth
  have hS0 : 0 ≤ S := by
    refine add_nonneg ?_ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection
        (isStarProjection_sub (Uᗮ : Submodule 𝕜 ℋ))))
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have h1 := (ContinuousLinearMap.isPositive_posSqrt RU).adjoint_conj U.orthogonalProjectionOnto
    rw [U.adjoint_orthogonalProjectionOnto] at h1
    simpa only [ContinuousLinearMap.comp_assoc] using h1
  have hRU0 : 0 ≤ RU := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR).adjoint_conj
      (U.subtypeL : U →L[𝕜] ℋ)
    rw [subtypeL_adjoint_eq] at h1
    simpa only [ContinuousLinearMap.comp_assoc] using h1
  have hS_sq : S ∘L S = R := by
    have h11 : (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) ∘L
        (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) =
        U.starProjection ∘L R ∘L U.starProjection := by
      have honeU : (1 : U →L[𝕜] U) ∘L (RU.posSqrt ∘L U.orthogonalProjectionOnto) =
          RU.posSqrt ∘L U.orthogonalProjectionOnto := by ext x; simp
      calc (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) ∘L
            (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto)
          = U.subtypeL ∘L RU.posSqrt ∘L (U.orthogonalProjectionOnto ∘L U.subtypeL) ∘L
              RU.posSqrt ∘L U.orthogonalProjectionOnto := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = U.subtypeL ∘L (RU.posSqrt ∘L RU.posSqrt) ∘L U.orthogonalProjectionOnto := by
            rw [orthogonalProjectionOnto_comp_subtypeL, honeU]
            simp only [ContinuousLinearMap.comp_assoc]
        _ = U.subtypeL ∘L (U.orthogonalProjectionOnto ∘L R ∘L U.subtypeL) ∘L
              U.orthogonalProjectionOnto := by
            rw [ContinuousLinearMap.posSqrt_comp_posSqrt hRU0]
        _ = (U.subtypeL ∘L U.orthogonalProjectionOnto) ∘L R ∘L
              (U.subtypeL ∘L U.orthogonalProjectionOnto) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = U.starProjection ∘L R ∘L U.starProjection := by
            rw [subtypeL_comp_orthogonalProjectionOnto]
    have h12 : (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) ∘L Porth = 0 := by
      calc (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) ∘L Porth
          = U.subtypeL ∘L RU.posSqrt ∘L (U.orthogonalProjectionOnto ∘L Porth) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = 0 := by
            have h0 : U.orthogonalProjectionOnto ∘L Porth = 0 :=
              ContinuousLinearMap.ext fun x ↦ U.orthogonalProjectionOnto_eq_zero_iff.mpr
                ((Uᗮ : Submodule 𝕜 ℋ).starProjection_apply_mem x)
            rw [h0, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    have h21 : Porth ∘L (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) = 0 := by
      calc Porth ∘L (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto)
          = (Porth ∘L U.subtypeL) ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = 0 := by
            have h0 : Porth ∘L U.subtypeL = 0 := by
              ext u
              exact starProjection_eq_zero_of_orthogonal (Uᗮ : Submodule 𝕜 ℋ)
                (U.le_orthogonal_orthogonal u.2)
            rw [h0, ContinuousLinearMap.zero_comp]
    have h22 : Porth ∘L Porth = Porth := starProjection_comp_self (Uᗮ : Submodule 𝕜 ℋ)
    calc S ∘L S
        = (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) ∘L
            (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) +
          (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) ∘L Porth +
          (Porth ∘L (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) + Porth ∘L Porth) := by
          simp only [S, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
          abel
      _ = U.starProjection ∘L R ∘L U.starProjection + Porth := by
          rw [h11, h12, h21, h22, add_zero, zero_add]
      _ = (U.starProjection ∘L U.starProjection) ∘L R + R ∘L Porth := by
          rw [← hcomm, ← ContinuousLinearMap.comp_assoc, horth]
      _ = U.starProjection ∘L R + R ∘L Porth := by
          rw [starProjection_comp_self U]
      _ = R ∘L U.starProjection + R ∘L Porth := by rw [hcomm]
      _ = R ∘L (U.starProjection + Porth) := by
          rw [← ContinuousLinearMap.comp_add]
      _ = R := by
          rw [starProjection_add_orthogonal U, comp_one_op]
  exact ((ContinuousLinearMap.eq_posSqrt_iff hR).mpr ⟨hS0, hS_sq⟩).symm

private lemma reduction_step (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    {R T' : ℋ →L[𝕜] ℋ} (hR : 0 ≤ R)
    (hcomm : U.starProjection ∘L R = R ∘L U.starProjection)
    (horth : R ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection = (Uᗮ : Submodule 𝕜 ℋ).starProjection)
    (hT' : T' = U.starProjection ∘L T' ∘L U.starProjection) :
    U.starProjection ∘L shortingStep R T' = shortingStep R T' ∘L U.starProjection ∧
      shortingStep R T' ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection =
        (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
  set RU : U →L[𝕜] U := U.orthogonalProjectionOnto ∘L R ∘L U.subtypeL
  set Porth : ℋ →L[𝕜] ℋ := (Uᗮ : Submodule 𝕜 ℋ).starProjection
  have hsqrt := posSqrt_reduction_decomp U hR hcomm horth
  dsimp only at hsqrt
  have hsqrt_orth : R.posSqrt ∘L Porth = Porth := by
    rw [hsqrt, ContinuousLinearMap.add_comp, starProjection_comp_self (Uᗮ : Submodule 𝕜 ℋ)]
    have h0 : (U.subtypeL ∘L RU.posSqrt ∘L U.orthogonalProjectionOnto) ∘L Porth = 0 := by
      ext x
      simp only [Porth, ContinuousLinearMap.comp_apply, zero_apply]
      rw [U.orthogonalProjectionOnto_eq_zero_iff.mpr
        ((Uᗮ : Submodule 𝕜 ℋ).starProjection_apply_mem x), map_zero, map_zero]
    rw [h0, zero_add]
  have horth_sqrt : Porth ∘L R.posSqrt = Porth := by
    have hadj := congrArg ContinuousLinearMap.adjoint hsqrt_orth
    have hPorth_adj : Porth.adjoint = Porth :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp
        (isSelfAdjoint_starProjection_sub (Uᗮ : Submodule 𝕜 ℋ))
    rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_posSqrt, hPorth_adj] at hadj
  have hsqrt_comm : U.starProjection ∘L R.posSqrt = R.posSqrt ∘L U.starProjection := by
    calc U.starProjection ∘L R.posSqrt
        = (1 - Porth) ∘L R.posSqrt := by
          rw [eq_sub_of_add_eq (starProjection_add_orthogonal U)]
      _ = R.posSqrt - Porth := by
          rw [ContinuousLinearMap.sub_comp, one_comp_op, horth_sqrt]
      _ = R.posSqrt ∘L (1 - Porth) := by
          rw [ContinuousLinearMap.comp_sub, comp_one_op, hsqrt_orth]
      _ = R.posSqrt ∘L U.starProjection := by
          rw [eq_sub_of_add_eq (starProjection_add_orthogonal U)]
  have hTU_assoc : U.starProjection ∘L T' = T' := by
    rw [hT']
    simp only [← ContinuousLinearMap.comp_assoc, starProjection_comp_self U]
  have hUT_assoc : T' ∘L U.starProjection = T' := by
    rw [hT']
    simp only [ContinuousLinearMap.comp_assoc, starProjection_comp_self U]
  have hT'_comm : U.starProjection ∘L T' = T' ∘L U.starProjection :=
    hTU_assoc.trans hUT_assoc.symm
  have hT'_orth : T' ∘L Porth = 0 := by
    rw [← hUT_assoc, ContinuousLinearMap.comp_assoc, starProjection_comp_orthogonal U,
      ContinuousLinearMap.comp_zero]
  refine ⟨?_, ?_⟩
  · rw [shortingStep_def]
    calc U.starProjection ∘L (R.posSqrt ∘L (1 - T') ∘L R.posSqrt)
        = (U.starProjection ∘L R.posSqrt) ∘L (1 - T') ∘L R.posSqrt := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = R.posSqrt ∘L (U.starProjection ∘L (1 - T')) ∘L R.posSqrt := by
          rw [hsqrt_comm]; simp only [ContinuousLinearMap.comp_assoc]
      _ = R.posSqrt ∘L ((1 - T') ∘L U.starProjection) ∘L R.posSqrt := by
          have h1 : U.starProjection ∘L (1 - T') = (1 - T') ∘L U.starProjection := by
            rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, comp_one_op,
              one_comp_op, hT'_comm]
          rw [h1]
      _ = R.posSqrt ∘L (1 - T') ∘L (U.starProjection ∘L R.posSqrt) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (R.posSqrt ∘L (1 - T') ∘L R.posSqrt) ∘L U.starProjection := by
          rw [hsqrt_comm]; simp only [ContinuousLinearMap.comp_assoc]
  · rw [shortingStep_def]
    calc (R.posSqrt ∘L (1 - T') ∘L R.posSqrt) ∘L Porth
        = R.posSqrt ∘L (1 - T') ∘L (R.posSqrt ∘L Porth) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = R.posSqrt ∘L ((1 - T') ∘L Porth) := by rw [hsqrt_orth]
      _ = R.posSqrt ∘L Porth := by
          rw [ContinuousLinearMap.sub_comp, one_comp_op, hT'_orth, sub_zero]
      _ = Porth := hsqrt_orth

private theorem reduction_all (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) :
    ∀ n : ℕ,
      U.starProjection ∘L shortingSeq T n = shortingSeq T n ∘L U.starProjection ∧
        shortingSeq T n ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection =
          (Uᗮ : Submodule 𝕜 ℋ).starProjection
  | 0 => ⟨by rw [shortingSeq_zero, comp_one_op, one_comp_op],
      by rw [shortingSeq_zero, one_comp_op]⟩
  | n + 1 => by
      obtain ⟨hc, ho⟩ := reduction_all U T hT hTU n
      rw [shortingSeq_succ]
      exact reduction_step U (shortingSeq_nonneg T hT n) hc ho (hTU (n + 1) (Nat.succ_pos n))

/-- When `T_n = P_U T_n P_U` for all `n ≥ 1`, the closed subspace `U` (and `Uᗮ`) reduces every
iterate `R_n`: `P_U R_n = R_n P_U`. -/
theorem commute_starProjection_shortingSeq (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) (n : ℕ) :
    U.starProjection ∘L shortingSeq T n = shortingSeq T n ∘L U.starProjection :=
  (reduction_all U T hT hTU n).1

/-- When `T_n = P_U T_n P_U` for all `n ≥ 1`, the orthogonal complement `Uᗮ` reduces every
iterate `R_n`: `P_{Uᗮ} R_n = R_n P_{Uᗮ}`. -/
theorem commute_starProjection_orthogonal_shortingSeq (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) (n : ℕ) :
    (Uᗮ : Submodule 𝕜 ℋ).starProjection ∘L shortingSeq T n =
      shortingSeq T n ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
  have hP : (Uᗮ : Submodule 𝕜 ℋ).starProjection = 1 - U.starProjection :=
    eq_sub_of_add_eq' (starProjection_add_orthogonal U)
  rw [hP, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, one_comp_op, comp_one_op,
    commute_starProjection_shortingSeq U T hT hTU n]

/-- On `Uᗮ`, every iterate acts as the identity: `R_n ∘L P_{Uᗮ} = P_{Uᗮ}`. -/
theorem shortingSeq_comp_starProjection_orthogonal (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) (n : ℕ) :
    shortingSeq T n ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection =
      (Uᗮ : Submodule 𝕜 ℋ).starProjection :=
  (reduction_all U T hT hTU n).2

/-- Block-diagonal decomposition of `R_n` on `U ⊕ Uᗮ`:
`R_n = P_U R_n P_U + P_{Uᗮ} R_n P_{Uᗮ}`. -/
theorem shortingSeq_block_decomp (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) (n : ℕ) :
    shortingSeq T n =
      U.starProjection ∘L shortingSeq T n ∘L U.starProjection +
        (Uᗮ : Submodule 𝕜 ℋ).starProjection ∘L
          shortingSeq T n ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
  have hc := commute_starProjection_shortingSeq U T hT hTU n
  have ho := shortingSeq_comp_starProjection_orthogonal U T hT hTU n
  calc shortingSeq T n
      = shortingSeq T n ∘L (U.starProjection + (Uᗮ : Submodule 𝕜 ℋ).starProjection) := by
        rw [starProjection_add_orthogonal U, comp_one_op]
    _ = shortingSeq T n ∘L (U.starProjection ∘L U.starProjection) +
          (Uᗮ : Submodule 𝕜 ℋ).starProjection ∘L
            (shortingSeq T n ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection) := by
        rw [ContinuousLinearMap.comp_add, starProjection_comp_self U, ho,
          starProjection_comp_self (Uᗮ : Submodule 𝕜 ℋ)]
    _ = U.starProjection ∘L shortingSeq T n ∘L U.starProjection +
          (Uᗮ : Submodule 𝕜 ℋ).starProjection ∘L
            shortingSeq T n ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
        conv_lhs => rw [← ContinuousLinearMap.comp_assoc, ← hc, ContinuousLinearMap.comp_assoc]

/-- The subspace `U` is invariant under every iterate `R_n`. -/
theorem shortingSeq_mem_of_mem (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) (n : ℕ)
    {x : ℋ} (hx : x ∈ U) : shortingSeq T n x ∈ U := by
  have h1 := congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L x)
    (commute_starProjection_shortingSeq U T hT hTU n)
  simp only [ContinuousLinearMap.comp_apply, U.starProjection_eq_self_iff.mpr hx] at h1
  rw [← h1]
  exact U.starProjection_apply_mem _

/-- Every vector `v ∈ Uᗮ` is fixed by `R_n` when `T_n = P_U T_n P_U` for all `n ≥ 1`. -/
theorem shortingSeq_apply_of_mem_orthogonal (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) (n : ℕ)
    {v : ℋ} (hv : v ∈ Uᗮ) : shortingSeq T n v = v := by
  have h1 := congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L v)
    (shortingSeq_comp_starProjection_orthogonal U T hT hTU n)
  simpa [(Uᗮ : Submodule 𝕜 ℋ).starProjection_eq_self_iff.mpr hv] using h1

/-- The orthogonal complement `Uᗮ` is invariant under every iterate `R_n`. -/
theorem shortingSeq_mem_orthogonal_of_mem (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) (n : ℕ)
    {v : ℋ} (hv : v ∈ Uᗮ) : shortingSeq T n v ∈ Uᗮ := by
  rwa [shortingSeq_apply_of_mem_orthogonal U T hT hTU n hv]

/-- Compression of `R_n` to `Uᗮ` is the identity operator `I_{Uᗮ}`. -/
theorem shortingSeq_restrict_orthogonal_eq_one (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) (n : ℕ) :
    (Uᗮ : Submodule 𝕜 ℋ).orthogonalProjectionOnto ∘L shortingSeq T n ∘L
      (Uᗮ : Submodule 𝕜 ℋ).subtypeL = 1 := by
  ext v; simp [shortingSeq_apply_of_mem_orthogonal U T hT hTU n v.2]

/-- The strong limit `R_∞` commutes with `P_U`. -/
theorem commute_starProjection_shortingLimit (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) :
    U.starProjection ∘L shortingLimit T hT = shortingLimit T hT ∘L U.starProjection := by
  ext x
  have h1 : Tendsto (fun n ↦ U.starProjection (shortingSeq T n x))
      atTop (𝓝 (U.starProjection (shortingLimit T hT x))) :=
    (U.starProjection.continuous.tendsto _).comp (tendsto_shortingSeq_apply T hT x)
  have h2 : Tendsto (fun n ↦ U.starProjection (shortingSeq T n x))
      atTop (𝓝 (shortingLimit T hT (U.starProjection x))) := by
    have hrew : (fun n ↦ U.starProjection (shortingSeq T n x)) =
        fun n ↦ shortingSeq T n (U.starProjection x) := by
      ext n
      simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L x)
        (commute_starProjection_shortingSeq U T hT hTU n)
    rw [hrew]
    exact tendsto_shortingSeq_apply T hT (U.starProjection x)
  exact tendsto_nhds_unique h1 h2

/-- On `Uᗮ`, the strong limit `R_∞` satisfies `R_∞ ∘L P_{Uᗮ} = P_{Uᗮ}`. -/
theorem shortingLimit_comp_starProjection_orthogonal (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) :
    shortingLimit T hT ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection =
      (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
  ext x
  have hconst : Tendsto (fun n ↦ shortingSeq T n ((Uᗮ : Submodule 𝕜 ℋ).starProjection x))
      atTop (𝓝 ((Uᗮ : Submodule 𝕜 ℋ).starProjection x)) := by
    have hrew : (fun n ↦ shortingSeq T n ((Uᗮ : Submodule 𝕜 ℋ).starProjection x)) =
        fun _ ↦ (Uᗮ : Submodule 𝕜 ℋ).starProjection x := by
      ext n
      exact shortingSeq_apply_of_mem_orthogonal U T hT hTU n
        ((Uᗮ : Submodule 𝕜 ℋ).starProjection_apply_mem x)
    rw [hrew]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique
    (tendsto_shortingSeq_apply T hT ((Uᗮ : Submodule 𝕜 ℋ).starProjection x)) hconst

/-- Every `v ∈ Uᗮ` satisfies `R_∞ v = v`. -/
theorem shortingLimit_apply_of_mem_orthogonal (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection)
    {v : ℋ} (hv : v ∈ Uᗮ) : shortingLimit T hT v = v := by
  have h1 := congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L v)
    (shortingLimit_comp_starProjection_orthogonal U T hT hTU)
  simpa [(Uᗮ : Submodule 𝕜 ℋ).starProjection_eq_self_iff.mpr hv] using h1

/-- Compression of the strong limit `R_∞` to `Uᗮ` is the identity operator `I_{Uᗮ}`. -/
theorem shortingLimit_restrict_orthogonal_eq_one (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection) :
    (Uᗮ : Submodule 𝕜 ℋ).orthogonalProjectionOnto ∘L shortingLimit T hT ∘L
      (Uᗮ : Submodule 𝕜 ℋ).subtypeL = 1 := by
  ext v; simp [shortingLimit_apply_of_mem_orthogonal U T hT hTU v.2]

/-- Under exhaustion `⟪x, R_n x⟫ → 0` for `x ∈ U`, `R_∞` vanishes identically on `U`. -/
theorem shortingLimit_apply_eq_zero_of_mem (U : Submodule 𝕜 ℋ)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hexh : ∀ x ∈ U, Tendsto (fun n ↦ ⟪x, shortingSeq T n x⟫_𝕜) atTop (𝓝 0))
    {x : ℋ} (hx : x ∈ U) : shortingLimit T hT x = 0 := by
  have hinner : ⟪x, shortingLimit T hT x⟫_𝕜 = 0 :=
    tendsto_nhds_unique (tendsto_inner_shortingSeq T hT x x) (hexh x hx)
  have hR : 0 ≤ shortingLimit T hT := shortingLimit_nonneg T hT
  have hsq : ‖(shortingLimit T hT).posSqrt x‖ ^ 2 = 0 := by
    rw [ContinuousLinearMap.norm_posSqrt_apply_sq hR, inner_re_symm, hinner, map_zero]
  have h0 : (shortingLimit T hT).posSqrt x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [← ContinuousLinearMap.posSqrt_posSqrt_apply hR, h0, map_zero]

/-- If `T_n = P_U T_n P_U` for all `n ≥ 1` and `⟪x, R_n x⟫_𝕜 → 0` for all `x ∈ U`, then
`R_∞ = P_{Uᗮ}`. -/
theorem shortingLimit_eq_starProjection_orthogonal (U : Submodule 𝕜 ℋ) [CompleteSpace U]
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection)
    (hexh : ∀ x ∈ U, Tendsto (fun n ↦ ⟪x, shortingSeq T n x⟫_𝕜) atTop (𝓝 0)) :
    shortingLimit T hT = (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
  ext v
  have hv : v = U.starProjection v + (Uᗮ : Submodule 𝕜 ℋ).starProjection v :=
    (U.starProjection_add_starProjection_orthogonal v).symm
  conv_lhs => rw [hv]
  rw [map_add, shortingLimit_apply_eq_zero_of_mem U T hT hexh (U.starProjection_apply_mem v),
    zero_add, shortingLimit_apply_of_mem_orthogonal U T hT hTU
      ((Uᗮ : Submodule 𝕜 ℋ).starProjection_apply_mem v)]

/-- A positive operator `Q` vanishes on `U` if and only if its positive square root `Q.posSqrt`
vanishes on `U`. -/
theorem annihilates_iff_posSqrt_annihilates (U : Submodule 𝕜 ℋ)
    {Q : ℋ →L[𝕜] ℋ} (hQ : 0 ≤ Q) :
    (∀ u ∈ U, Q u = 0) ↔ (∀ u ∈ U, Q.posSqrt u = 0) :=
  ⟨fun h u hu ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [ContinuousLinearMap.norm_posSqrt_apply_sq hQ, inner_re_symm, h u hu, inner_zero_right,
        map_zero])),
    fun h u hu ↦ by rw [← ContinuousLinearMap.posSqrt_posSqrt_apply hQ, h u hu, map_zero]⟩

/-- For a subspace `U` and positive operator `0 ≤ Q`, `Q` vanishes on `U` if and only if the
range of `Q.posSqrt` lies inside `Uᗮ`. -/
theorem annihilates_iff_posSqrt_range_le_orthogonal (U : Submodule 𝕜 ℋ)
    {Q : ℋ →L[𝕜] ℋ} (hQ : 0 ≤ Q) :
    (∀ u ∈ U, Q u = 0) ↔ ∀ x : ℋ, Q.posSqrt x ∈ Uᗮ := by
  rw [annihilates_iff_posSqrt_annihilates U hQ]
  refine ⟨fun h x ↦ (Submodule.mem_orthogonal U _).mpr fun u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_posSqrt,
      h u hu, inner_zero_left]
  · have h2 : Q.posSqrt u ∈ (Uᗮ)ᗮ := (Submodule.mem_orthogonal (Uᗮ) _).mpr fun v _ ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_posSqrt]
      exact Submodule.inner_left_of_mem_orthogonal hu (h v)
    exact Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint (Uᗮ)) (Q.posSqrt u) (h u) h2

end SubspaceReduction

/-! ### 2. Kernel invariance, Radon–Nikodym correspondence, and maximality -/

section KernelMaximality

variable {𝕜 S H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Explicit projection form of the limiting kernel under subspace support and exhaustion:
`shortingLimitKernel K T hT s t = V(s)† ∘L P_{Uᗮ} ∘L V(t)`. -/
theorem shortingLimitKernel_eq_starProjection_orthogonal
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection)
    (hexh : ∀ x ∈ U, Tendsto (fun n ↦ ⟪x, shortingSeq T n x⟫_𝕜) atTop (𝓝 0))
    (s t : S) :
    shortingLimitKernel K T hT s t =
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection ∘L
          RKHS.canonicalFeatureMap K t := by
  rw [shortingLimitKernel_apply, shortingLimit_eq_starProjection_orthogonal U T hT hTU hexh]

/-- For a subspace `U ⊆ RKHS.OfKernel K` and positive operator `0 ≤ Q`, `Q` vanishes on `U` if
and only if `Q.posSqrt (V(s) h) ∈ Uᗮ` for all `s : S` and `h : H`. -/
theorem annihilates_iff_posSqrt_canonicalFeatureMap_mem_orthogonal
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K))
    {Q : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K} (hQ : 0 ≤ Q) :
    (∀ u ∈ U, Q u = 0) ↔
      ∀ (s : S) (h : H), Q.posSqrt (RKHS.canonicalFeatureMap K s h) ∈ Uᗮ := by
  rw [annihilates_iff_posSqrt_range_le_orthogonal U hQ]
  refine ⟨fun h s h' ↦ h _, fun h x ↦ ?_⟩
  let E : (S →₀ H) →ₗ[𝕜] RKHS.OfKernel K :=
    Finsupp.lsum 𝕜 fun s ↦ (RKHS.canonicalFeatureMap K s).toLinearMap
  have hclosed : IsClosed {z : RKHS.OfKernel K | Q.posSqrt z ∈ Uᗮ} :=
    (Submodule.isClosed_orthogonal U).preimage Q.posSqrt.continuous
  refine hclosed.closure_subset_iff.mpr ?_ (RKHS.denseRange_finsuppLsum_canonicalFeatureMap K x)
  rintro _ ⟨vv, rfl⟩
  change Q.posSqrt (E vv) ∈ Uᗮ
  have hEvv : E vv = ∑ s ∈ vv.support, RKHS.canonicalFeatureMap K s (vv s) := by
    simp [E, Finsupp.lsum_apply, Finsupp.sum]
  rw [hEvv, map_sum]
  exact Submodule.sum_mem Uᗮ fun s _ ↦ h s (vv s)

/-- Radon–Nikodym positive-contraction factorization for any positive kernel `Ktilde ⪯ K₀`
relative to any minimal Hilbert-space feature realization `(ℋ, V)` of `K₀`. -/
theorem existsUnique_contraction_of_kernel_le
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ]
    (V : S → H →L[𝕜] ℋ)
    (hdense : DenseRange (Finsupp.lsum 𝕜 fun s : S ↦ (V s).toLinearMap))
    {Ktilde : Matrix S S (H →L[𝕜] H)} (hKtilde : Ktilde.PosSemidef)
    (hKle : (Matrix.of (fun s t : S ↦ (V s).adjoint ∘L V t) - Ktilde).PosSemidef) :
    ∃! Q : ℋ →L[𝕜] ℋ, 0 ≤ Q ∧ Q ≤ 1 ∧ ∀ s t, Ktilde s t = (V s).adjoint ∘L Q ∘L V t :=
  RKHS.existsUnique_contraction_of_kernel_le V hdense hKtilde hKle

/-- Radon–Nikodym positive-contraction factorization for any positive kernel `Ktilde ⪯ K`
relative to `RKHS.OfKernel K`. -/
theorem existsUnique_contraction_of_kernel_le_canonical
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {Ktilde : Matrix S S (H →L[𝕜] H)} (hKtilde : Ktilde.PosSemidef)
    (hKle : (K - Ktilde).PosSemidef) :
    ∃! Q : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K,
      0 ≤ Q ∧ Q ≤ 1 ∧ ∀ s t, Ktilde s t =
        (RKHS.canonicalFeatureMap K s).adjoint ∘L Q ∘L RKHS.canonicalFeatureMap K t := by
  have hK0 : (Matrix.of fun s t : S ↦
      (RKHS.canonicalFeatureMap K s).adjoint ∘L RKHS.canonicalFeatureMap K t) = K := by
    ext s t h
    simp [RKHS.canonicalFeatureMap_adjoint_comp]
  refine existsUnique_contraction_of_kernel_le (RKHS.canonicalFeatureMap K)
    (RKHS.denseRange_finsuppLsum_canonicalFeatureMap K) hKtilde ?_
  rwa [hK0]

private lemma le_starProjection_orthogonal_of_annihilates {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ]
    (U : Submodule 𝕜 ℋ) [CompleteSpace U] {Q : ℋ →L[𝕜] ℋ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hQU : ∀ u ∈ U, Q u = 0) :
    Q ≤ (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
  set Porth : ℋ →L[𝕜] ℋ := (Uᗮ : Submodule 𝕜 ℋ).starProjection
  have hQsa : IsSelfAdjoint Q :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ0).isSelfAdjoint
  have hPsa : IsSelfAdjoint Porth :=
    isSelfAdjoint_starProjection_sub (Uᗮ : Submodule 𝕜 ℋ)
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hPsa.sub hQsa, fun v ↦ ?_⟩
  set u := U.starProjection v
  set w := Porth v
  have hv : v = u + w := (U.starProjection_add_starProjection_orthogonal v).symm
  have hQu : Q u = 0 := hQU u (U.starProjection_apply_mem v)
  have huw : ⟪u, Q w⟫_𝕜 = 0 := by
    calc ⟪u, Q w⟫_𝕜 = ⟪Q u, w⟫_𝕜 := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hQsa.adjoint_eq]
      _ = ⟪0, w⟫_𝕜 := by rw [hQu]
      _ = 0 := inner_zero_left w
  have hvQv : ⟪v, Q v⟫_𝕜 = ⟪w, Q w⟫_𝕜 := by
    calc ⟪v, Q v⟫_𝕜 = ⟪u + w, Q u + Q w⟫_𝕜 := by
          conv_lhs => rw [hv, map_add]
      _ = ⟪u + w, 0 + Q w⟫_𝕜 := by rw [hQu]
      _ = ⟪u, Q w⟫_𝕜 + ⟪w, Q w⟫_𝕜 := by rw [zero_add, inner_add_left]
      _ = ⟪w, Q w⟫_𝕜 := by rw [huw, zero_add]
  have hQw_le : RCLike.re ⟪w, Q w⟫_𝕜 ≤ ‖w‖ ^ 2 := by
    have hpos : 0 ≤ RCLike.re ⟪(1 - Q) w, w⟫_𝕜 :=
      (ContinuousLinearMap.le_def.mp hQ1).re_inner_nonneg_left w
    rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, inner_re_symm] at hpos
    linarith
  have hvPv : RCLike.re ⟪v, Porth v⟫_𝕜 = ‖w‖ ^ 2 := by
    have hPv : Porth v = w := rfl
    have huw0 : ⟪u, w⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal
      (U.starProjection_apply_mem v) ((Uᗮ : Submodule 𝕜 ℋ).starProjection_apply_mem v)
    calc RCLike.re ⟪v, Porth v⟫_𝕜
        = RCLike.re ⟪u + w, w⟫_𝕜 := by rw [hPv]; conv_lhs => rw [hv]
      _ = RCLike.re (⟪u, w⟫_𝕜 + ⟪w, w⟫_𝕜) := by rw [inner_add_left]
      _ = ‖w‖ ^ 2 := by
          rw [huw0, zero_add, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  change 0 ≤ RCLike.re ⟪(Porth - Q) v, v⟫_𝕜
  rw [sub_apply, inner_sub_left, map_sub, inner_re_symm (Porth v) v,
    inner_re_symm (Q v) v, hvQv, hvPv]
  linarith

/-- `K_∞` is positive semidefinite and dominated by `K_0 = K` (`K_∞ ⪯ K`). -/
theorem shortingLimitKernel_posSemidef_and_le
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) :
    (shortingLimitKernel K T hT).PosSemidef ∧ (K - shortingLimitKernel K T hT).PosSemidef := by
  refine ⟨?_, ?_⟩
  · rw [shortingLimitKernel_def]
    exact RKHS.posSemidef_featureConj (RKHS.canonicalFeatureMap K) (shortingLimit_nonneg T hT)
  · have hK0 : K = Matrix.of fun s t : S ↦
        (RKHS.canonicalFeatureMap K s).adjoint ∘L
          (1 : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) ∘L RKHS.canonicalFeatureMap K t := by
      ext s t h
      simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
      exact (congrArg (fun L : H →L[𝕜] H ↦ L h)
        (RKHS.canonicalFeatureMap_adjoint_comp K s t)).symm
    rw (occs := .pos [1]) [hK0]
    rw [shortingLimitKernel_def]
    exact RKHS.featureConj_loewner_mono (RKHS.canonicalFeatureMap K) (shortingLimit_le_one T hT)

/-- Under `T_n = P_U T_n P_U` and exhaustion of `U`, any positive kernel `Ktilde ⪯ K` whose
Radon–Nikodym contraction `Q` vanishes on `U` satisfies `Ktilde ⪯ K_∞`. -/
theorem kernel_le_shortingLimitKernel_of_annihilates
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection)
    (hexh : ∀ x ∈ U, Tendsto (fun n ↦ ⟪x, shortingSeq T n x⟫_𝕜) atTop (𝓝 0))
    {Ktilde : Matrix S S (H →L[𝕜] H)} {Q : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hQker : ∀ s t,
      Ktilde s t = (RKHS.canonicalFeatureMap K s).adjoint ∘L Q ∘L RKHS.canonicalFeatureMap K t)
    (hQU : ∀ u ∈ U, Q u = 0) :
    (shortingLimitKernel K T hT - Ktilde).PosSemidef := by
  have hQ_le_P : Q ≤ (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection :=
    le_starProjection_orthogonal_of_annihilates U hQ0 hQ1 hQU
  have hKtilde_eq : Ktilde = Matrix.of fun s t : S ↦
      (RKHS.canonicalFeatureMap K s).adjoint ∘L Q ∘L RKHS.canonicalFeatureMap K t := by
    ext s t h
    simp [hQker s t]
  have hKinf_eq : shortingLimitKernel K T hT = Matrix.of fun s t : S ↦
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection ∘L
          RKHS.canonicalFeatureMap K t := by
    ext s t h
    rw [shortingLimitKernel_eq_starProjection_orthogonal K U T hT hTU hexh s t, Matrix.of_apply]
  rw [hKinf_eq, hKtilde_eq]
  exact RKHS.featureConj_loewner_mono (RKHS.canonicalFeatureMap K) hQ_le_P

/-- Direct Loewner-dominance form of kernel maximality: if `Ktilde` is positive semidefinite with
`Ktilde ⪯ K` and its Radon–Nikodym contraction annihilates `U`, then `Ktilde ⪯ K_∞`. -/
theorem kernel_le_shortingLimitKernel_of_le_of_annihilates
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection)
    (hexh : ∀ x ∈ U, Tendsto (fun n ↦ ⟪x, shortingSeq T n x⟫_𝕜) atTop (𝓝 0))
    {Ktilde : Matrix S S (H →L[𝕜] H)} (hKtilde : Ktilde.PosSemidef)
    (hKle : (K - Ktilde).PosSemidef)
    (hKtilde_ann : ∃ Q : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K,
      0 ≤ Q ∧ Q ≤ 1 ∧
      (∀ s t, Ktilde s t =
        (RKHS.canonicalFeatureMap K s).adjoint ∘L Q ∘L RKHS.canonicalFeatureMap K t) ∧
      ∀ u ∈ U, Q u = 0) :
    (shortingLimitKernel K T hT - Ktilde).PosSemidef := by
  obtain ⟨Q₀, ⟨hQ₀0, hQ₀1, hQ₀ker⟩, hQ₀uniq⟩ :=
    existsUnique_contraction_of_kernel_le_canonical K hKtilde hKle
  obtain ⟨Q, hQ0, hQ1, hQker, hQU⟩ := hKtilde_ann
  have hQQ₀ : Q = Q₀ := hQ₀uniq Q ⟨hQ0, hQ1, hQker⟩
  have hQ₀U : ∀ u ∈ U, Q₀ u = 0 := fun u hu ↦ hQQ₀ ▸ hQU u hu
  exact kernel_le_shortingLimitKernel_of_annihilates K U T hT hTU hexh hQ₀0 hQ₀1 hQ₀ker hQ₀U

/-- `shortingLimitKernel K T hT` itself belongs to the class of kernels dominated by `K` whose
Radon–Nikodym contraction annihilates `U`. -/
theorem shortingLimitKernel_mem_annihilating_class
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection)
    (hexh : ∀ x ∈ U, Tendsto (fun n ↦ ⟪x, shortingSeq T n x⟫_𝕜) atTop (𝓝 0)) :
    (shortingLimitKernel K T hT).PosSemidef ∧
      (K - shortingLimitKernel K T hT).PosSemidef ∧
      ∃ Q : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K,
        0 ≤ Q ∧ Q ≤ 1 ∧
        (∀ s t, shortingLimitKernel K T hT s t =
          (RKHS.canonicalFeatureMap K s).adjoint ∘L Q ∘L RKHS.canonicalFeatureMap K t) ∧
        ∀ u ∈ U, Q u = 0 := by
  refine ⟨(shortingLimitKernel_posSemidef_and_le K T hT).1,
    (shortingLimitKernel_posSemidef_and_le K T hT).2,
    (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection, ?_, ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection
        (isStarProjection_sub (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K))))
  · rw [ContinuousLinearMap.le_def]
    have h1 : (1 : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) -
        (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection = U.starProjection :=
      sub_eq_of_eq_add (add_comm U.starProjection
        (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection ▸
        (starProjection_add_orthogonal U).symm)
    rw [h1]
    exact ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_sub U)
  · exact shortingLimitKernel_eq_starProjection_orthogonal K U T hT hTU hexh
  · exact fun u hu ↦ starProjection_eq_zero_of_orthogonal
      (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)) (U.le_orthogonal_orthogonal hu)

/-- `K_∞` is the unique Loewner-maximal kernel among all positive kernels `Ktilde ⪯ K` whose
Radon–Nikodym contraction annihilates `U`. -/
theorem eq_shortingLimitKernel_of_isMax_annihilating
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection)
    (hexh : ∀ x ∈ U, Tendsto (fun n ↦ ⟪x, shortingSeq T n x⟫_𝕜) atTop (𝓝 0))
    {Ktilde : Matrix S S (H →L[𝕜] H)} (hKtilde : Ktilde.PosSemidef)
    (hKle : (K - Ktilde).PosSemidef)
    (hKmax : ∀ K' : Matrix S S (H →L[𝕜] H),
      K'.PosSemidef → (K - K').PosSemidef →
      (∃ Q' : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K,
        0 ≤ Q' ∧ Q' ≤ 1 ∧
        (∀ s t, K' s t =
          (RKHS.canonicalFeatureMap K s).adjoint ∘L Q' ∘L RKHS.canonicalFeatureMap K t) ∧
        ∀ u ∈ U, Q' u = 0) →
      (K' - Ktilde).PosSemidef → (Ktilde - K').PosSemidef)
    (hKtilde_ann : ∃ Q : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K,
      0 ≤ Q ∧ Q ≤ 1 ∧
      (∀ s t, Ktilde s t =
        (RKHS.canonicalFeatureMap K s).adjoint ∘L Q ∘L RKHS.canonicalFeatureMap K t) ∧
      ∀ u ∈ U, Q u = 0) :
    Ktilde = shortingLimitKernel K T hT := by
  have hle1 : (shortingLimitKernel K T hT - Ktilde).PosSemidef :=
    kernel_le_shortingLimitKernel_of_le_of_annihilates K U T hT hTU hexh hKtilde hKle hKtilde_ann
  obtain ⟨hInf_psd, hInf_le, hInf_ann⟩ :=
    shortingLimitKernel_mem_annihilating_class K U T hT hTU hexh
  have hle2 : (Ktilde - shortingLimitKernel K T hT).PosSemidef :=
    hKmax (shortingLimitKernel K T hT) hInf_psd hInf_le hInf_ann hle1
  exact RKHS.eq_of_posSemidef_sub_and_posSemidef_sub hle1 hle2

end KernelMaximality

end Papers.arxiv_2512_04874

end
