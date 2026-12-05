module

public import PaperLib.Analysis.GeneralizedFrame.Operators

import PaperLib.Analysis.InnerProductSpace.MinimalFrame

/-!
# Fusion Frames, Information Packets, and Weaving

Operator-theoretic formalization of fusion frames, information packets of closed subspaces of a
Hilbert space, and weaving of Hilbert frames and information packets over `𝕜` (`[RCLike 𝕜]`).

## Main declarations

- Bijective operator pushforward of closed subspaces: `mapBijective`, `mapBijective_def`,
  `toSubmodule_mapBijective`, `coe_mapBijective`, `mem_mapBijective_iff`.
- Fusion frames and g-frame bridge: `IsFusionFrameWithBounds`, `IsFusionFrame`, `fusionGFamily`,
  `isSelfAdjoint_fusionGFamily`, `adjoint_fusionGFamily_apply_self`, `norm_fusionGFamily_apply_sq`,
  `isFusionFrame_iff_isGFrame`, `IsFusionFrame.isGFrame`, `fusionFrameCLM`,
  `IsFusionFrame.hasSum_fusionFrameCLM`, `IsFusionFrame.bijective_fusionFrameCLM`,
  `IsFusionFrame.fusionFrameEquiv`, `IsFusionFrame.hasSum_fusionFrame_decomp`,
  `isFusionFrameWithBounds_span_singleton_of_hilbertBasis`,
  `isFusionFrame_span_singleton_of_hilbertBasis`.
- Information packets: `IsInformationPacket`, `isInformationPacket_comp_equiv_iff`,
  `IsInformationPacket.mapEquiv`, `isInformationPacket_mapEquiv_iff`,
  `isInformationPacket_map_linearIsometryEquiv_iff`, `IsInformationPacket.iSup_eq_top`,
  `IsInformationPacket.mono`, `toSubmodule_closure_span_singleton`,
  `isInformationPacket_span_singleton_of_isHilbertFrame`,
  `isInformationPacket_closure_span_cover_of_hasSum`,
  `isInformationPacket_closure_span_cover_of_isHilbertFrame`,
  `isInformationPacket_closure_span_fiber_of_isHilbertFrame`, `IsInformationPacket.map_bijective`,
  `IsFusionFrame.isInformationPacket_symm_mapEquiv`, `IsFusionFrame.isInformationPacket`.
- Information packets vs. fusion frames: `onbPairSubspace`, `toSubmodule_onbPairSubspace`,
  `isInformationPacket_onbPairSubspace`, `norm_starProjection_onbPairSubspace_zero`,
  `norm_starProjection_onbPairSubspace_succ`, `hasSum_proj_onbPairSubspace_succ`,
  `tsum_proj_onbPairSubspace_zero`, `not_isFusionFrame_onbPairSubspace`,
  `exists_informationPacket_not_isFusionFrame_l2Nat`.
- Weaving of frames and information packets: `IsSetPartition`, `IsSetPartition.sigmaEquiv`,
  `mixedPacket`, `AreWovenInformationPackets`, `areWovenInformationPackets_iff_forall_choice`,
  `AreWovenFrames`, `areWovenFrames_iff_forall_choice`,
  `AreWovenFrames.areWovenInformationPackets_span_singleton`, `not_isInformationPacket_bot`,
  `isInformationPacket_const_top`, `exists_areWovenInformationPackets_distinct_l2Nat`,
  `exists_not_areWovenInformationPackets_of_packets_l2Nat`.

## Source correspondence

From `2025Wavelets-arXive-Version.tex` (`arXiv:2509.07503v1`):

- Section 1 introduction (lines 694–698, weaving frames): `AreWovenFrames`,
  `areWovenFrames_iff_forall_choice`, `AreWovenFrames.areWovenInformationPackets_span_singleton`.
- `\label{251801c}` (Subsection 1.1, Definition 1.1, lines 719–720): `IsFusionFrameWithBounds`,
  `IsFusionFrame`, `fusionGFamily`, `isFusionFrame_iff_isGFrame`.
- `\label{241901e}` (Subsection 1.1, Equation (1.1), lines 723–728): `fusionFrameCLM`,
  `IsFusionFrame.hasSum_fusionFrameCLM`, `IsFusionFrame.bijective_fusionFrameCLM`,
  `IsFusionFrame.fusionFrameEquiv`, `IsFusionFrame.hasSum_fusionFrame_decomp`.
- `\label{251701a}`, `\label{241908a}` (Section 2, Definition 2.1,
  lines 774–780): `IsInformationPacket`, `isInformationPacket_comp_equiv_iff`,
  `isInformationPacket_map_linearIsometryEquiv_iff`, `IsInformationPacket.iSup_eq_top`.
- `\label{251801a}` (Remark 2.2, lines 781–784): `IsInformationPacket.mono`.
- `\label{251801b}` (Example 2.3, lines 786–793): `toSubmodule_closure_span_singleton`,
  `isInformationPacket_span_singleton_of_isHilbertFrame`,
  `isInformationPacket_closure_span_cover_of_hasSum`,
  `isInformationPacket_closure_span_cover_of_isHilbertFrame`,
  `isInformationPacket_closure_span_fiber_of_isHilbertFrame`.
- `\label{251801g}` (Lemma 2.4, lines 797–802): `mapBijective`,
  `IsInformationPacket.mapEquiv`, `IsInformationPacket.map_bijective`.
- `\label{251801f}` (Lemma 2.5, lines 804–809): `IsFusionFrame.isInformationPacket_symm_mapEquiv`,
  `IsFusionFrame.isInformationPacket`.
- Section 2, Example 2.6 (lines 815–827): `onbPairSubspace`, `toSubmodule_onbPairSubspace`,
  `isInformationPacket_onbPairSubspace`, `norm_starProjection_onbPairSubspace_zero`,
  `norm_starProjection_onbPairSubspace_succ`, `hasSum_proj_onbPairSubspace_succ`,
  `tsum_proj_onbPairSubspace_zero`, `not_isFusionFrame_onbPairSubspace`,
  `exists_informationPacket_not_isFusionFrame_l2Nat`.
- `\label{251901s}`, `\label{241908b}` (Section 3, Definition 3.1,
  lines 829–840): `IsSetPartition`, `mixedPacket`, `AreWovenInformationPackets`.
- `\label{251901q}` (Remark 3.2, lines 842–845): `areWovenInformationPackets_iff_forall_choice`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_07503

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace ClosedSubmodule
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### Image of a closed submodule under a bijective bounded linear operator -/

section MapBijective

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Pushforward of a closed submodule `K : ClosedSubmodule 𝕜 H` along a bijective continuous
linear operator `T : H →L[𝕜] H`, which is closed by the Banach open mapping theorem. -/
def mapBijective (T : H →L[𝕜] H) (hT : Function.Bijective T) (K : ClosedSubmodule 𝕜 H) :
    ClosedSubmodule 𝕜 H :=
  K.mapEquiv (ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hT.1) (LinearMap.range_eq_top.mpr hT.2))

/-- Definitional equation for `mapBijective`. -/
theorem mapBijective_def (T : H →L[𝕜] H) (hT : Function.Bijective T) (K : ClosedSubmodule 𝕜 H) :
    mapBijective T hT K = K.mapEquiv (ContinuousLinearEquiv.ofBijective T
      (LinearMap.ker_eq_bot.mpr hT.1) (LinearMap.range_eq_top.mpr hT.2)) := by rfl

@[simp]
theorem toSubmodule_mapBijective (T : H →L[𝕜] H) (hT : Function.Bijective T)
    (K : ClosedSubmodule 𝕜 H) :
    (mapBijective T hT K).toSubmodule = K.toSubmodule.map T.toLinearMap := by
  ext y
  simp only [mapBijective_def, mapEquiv_apply, Submodule.mem_map, ContinuousLinearMap.coe_coe]
  rfl

@[simp]
theorem coe_mapBijective (T : H →L[𝕜] H) (hT : Function.Bijective T) (K : ClosedSubmodule 𝕜 H) :
    ((mapBijective T hT K : ClosedSubmodule 𝕜 H) : Set H) = T '' (K : Set H) := by
  rw [← coe_toSubmodule, toSubmodule_mapBijective, Submodule.map_coe, ContinuousLinearMap.coe_coe,
    coe_toSubmodule]

@[simp, grind =]
theorem mem_mapBijective_iff {T : H →L[𝕜] H} {hT : Function.Bijective T} {K : ClosedSubmodule 𝕜 H}
    {y : H} : y ∈ mapBijective T hT K ↔ ∃ x ∈ K, T x = y := by
  rw [← SetLike.mem_coe, coe_mapBijective, Set.mem_image]
  simp_rw [SetLike.mem_coe]

end MapBijective

/-! ### Fusion frames and generalized-frame operator decomposition -/

section FusionFrames

variable {𝕜 H J : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A weighted family `(W, ω)` of closed subspaces `W : J → ClosedSubmodule 𝕜 H` and real weights
`ω : J → ℝ` is a fusion frame with bounds `A, B` if `0 < A`, `0 < B`, `0 < ω j` for all `j`, and
for every `f : H` the weighted projection energies `ω j ^ 2 * ‖P_j f‖ ^ 2` are summable with sum
in `[A * ‖f‖ ^ 2, B * ‖f‖ ^ 2]`. -/
def IsFusionFrameWithBounds (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ (∀ j, 0 < ω j) ∧
    ∀ f : H, Summable (fun j ↦ ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ (∑' j, ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2) ∧
      (∑' j, ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `IsFusionFrameWithBounds`. -/
theorem isFusionFrameWithBounds_def (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) (A B : ℝ) :
    IsFusionFrameWithBounds W ω A B =
      (0 < A ∧ 0 < B ∧ (∀ j, 0 < ω j) ∧
        ∀ f : H, Summable (fun j ↦ ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2) ∧
          A * ‖f‖ ^ 2 ≤ (∑' j, ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2) ∧
          (∑' j, ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2) := by rfl

@[simp, grind =]
theorem isFusionFrameWithBounds_iff {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ} {A B : ℝ} :
    IsFusionFrameWithBounds W ω A B ↔
      0 < A ∧ 0 < B ∧ (∀ j, 0 < ω j) ∧
        ∀ f : H, Summable (fun j ↦ ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2) ∧
          A * ‖f‖ ^ 2 ≤ (∑' j, ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2) ∧
          (∑' j, ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by rfl

/-- A weighted family `(W, ω)` of closed subspaces is a fusion frame if it satisfies
`IsFusionFrameWithBounds W ω A B` for some bounds `A, B`. -/
def IsFusionFrame (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) : Prop :=
  ∃ A B, IsFusionFrameWithBounds W ω A B

/-- Definitional equation for `IsFusionFrame`. -/
theorem isFusionFrame_def (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) :
    IsFusionFrame W ω = ∃ A B, IsFusionFrameWithBounds W ω A B := by rfl

@[simp, grind =]
theorem isFusionFrame_iff {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ} :
    IsFusionFrame W ω ↔ ∃ A B, IsFusionFrameWithBounds W ω A B := by rfl

/-- Any `(A, B)`-fusion frame is a fusion frame. -/
theorem IsFusionFrameWithBounds.isFusionFrame {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ}
    {A B : ℝ} (hf : IsFusionFrameWithBounds W ω A B) : IsFusionFrame W ω := ⟨A, B, hf⟩

/-- Generalized-frame operator family `j ↦ (ω j : 𝕜) • P_{W_j}` associated with subspaces `W`
and weights `ω`. -/
def fusionGFamily (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) (j : J) : H →L[𝕜] H :=
  (ω j : 𝕜) • (W j).toSubmodule.starProjection

/-- Definitional equation for `fusionGFamily`. -/
theorem fusionGFamily_def (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) (j : J) :
    fusionGFamily W ω j = (ω j : 𝕜) • (W j).toSubmodule.starProjection := by rfl

@[simp, grind =]
theorem fusionGFamily_apply (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) (j : J) (f : H) :
    fusionGFamily W ω j f = (ω j : 𝕜) • (W j).toSubmodule.starProjection f := by rfl

/-- Each weighted orthogonal projection `fusionGFamily W ω j` is self-adjoint. -/
theorem isSelfAdjoint_fusionGFamily (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) (j : J) :
    IsSelfAdjoint (fusionGFamily W ω j) := by
  rw [fusionGFamily_def, IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal,
    (isSelfAdjoint_starProjection (W j).toSubmodule).star_eq]

/-- Self-composition `(Λ_j)^* (Λ_j f)` of `fusionGFamily W ω j` equals `(ω j ^ 2 : 𝕜) • P_j f`
via self-adjointness and idempotence of `(W j).toSubmodule.starProjection`. -/
theorem adjoint_fusionGFamily_apply_self (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) (j : J)
    (f : H) :
    (fusionGFamily W ω j).adjoint (fusionGFamily W ω j f) =
      ((ω j ^ 2 : ℝ) : 𝕜) • (W j).toSubmodule.starProjection f := by
  rw [(isSelfAdjoint_fusionGFamily W ω j).adjoint_eq, fusionGFamily_apply, fusionGFamily_apply,
    map_smul, (W j).toSubmodule.starProjection_eq_self_iff.mpr
      ((W j).toSubmodule.starProjection_apply_mem f),
    smul_smul, ← RCLike.ofReal_mul, ← sq]

/-- Squared fiber norm identity `‖fusionGFamily W ω j f‖ ^ 2 = ω j ^ 2 * ‖P_j f‖ ^ 2`. -/
theorem norm_fusionGFamily_apply_sq (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) (j : J) (f : H) :
    ‖fusionGFamily W ω j f‖ ^ 2 = ω j ^ 2 * ‖(W j).toSubmodule.starProjection f‖ ^ 2 := by
  rw [fusionGFamily_apply, norm_smul, mul_pow, RCLike.norm_ofReal, sq_abs]

/-- Characterization of `IsFusionFrame W ω` as positivity of weights together with the generalized
frame property `IsGFrame (fusionGFamily W ω)`. -/
theorem isFusionFrame_iff_isGFrame {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ} :
    IsFusionFrame W ω ↔ (∀ j, 0 < ω j) ∧ IsGFrame (fusionGFamily W ω) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hA, hB, hω, hf⟩
    refine ⟨hω, isGFrame_iff.mpr ⟨min A B, B, isGFrameWithBounds_iff.mpr
      ⟨lt_min hA hB, min_le_right A B, fun f ↦ ?_⟩⟩⟩
    simp_rw [norm_fusionGFamily_apply_sq]
    exact ⟨(hf f).1,
      (mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg ‖f‖)).trans (hf f).2.1,
      (hf f).2.2⟩
  · rintro ⟨hω, hG⟩
    obtain ⟨A, B, hAB⟩ := isGFrame_iff.mp hG
    refine ⟨A, B, hAB.lower_pos, hAB.upper_pos, hω, fun f ↦ ?_⟩
    have hsum := hAB.summable f
    have hlow := hAB.lower_le f
    have hupp := hAB.le_upper f
    simp_rw [norm_fusionGFamily_apply_sq] at hsum hlow hupp
    exact ⟨hsum, hlow, hupp⟩

/-- Every fusion frame induces a generalized frame `fusionGFamily W ω`. -/
theorem IsFusionFrame.isGFrame {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ}
    (hf : IsFusionFrame W ω) : IsGFrame (fusionGFamily W ω) :=
  (isFusionFrame_iff_isGFrame.mp hf).2

/-- Bounded linear fusion frame operator `S : H →L[𝕜] H` defined as `gFrameCLM (fusionGFamily W ω)`.
-/
def fusionFrameCLM (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) : H →L[𝕜] H :=
  gFrameCLM (fusionGFamily W ω)

/-- Definitional equation for `fusionFrameCLM`. -/
theorem fusionFrameCLM_def (W : J → ClosedSubmodule 𝕜 H) (ω : J → ℝ) :
    fusionFrameCLM W ω = gFrameCLM (fusionGFamily W ω) := by rfl

/-- Unconditional series representation `S f = ∑' j, (ω j ^ 2 : 𝕜) • P_j f` of the fusion frame
operator. -/
theorem IsFusionFrame.hasSum_fusionFrameCLM {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ}
    (hf : IsFusionFrame W ω) (f : H) :
    HasSum (fun j ↦ ((ω j ^ 2 : ℝ) : 𝕜) • (W j).toSubmodule.starProjection f)
      (fusionFrameCLM W ω f) := by
  simpa only [adjoint_fusionGFamily_apply_self, fusionFrameCLM_def] using
    hasSum_gFrameCLM hf.isGFrame.isGBessel f

/-- Bijectivity of the fusion frame operator `fusionFrameCLM W ω` for a fusion frame `(W, ω)`. -/
theorem IsFusionFrame.bijective_fusionFrameCLM {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ}
    (hf : IsFusionFrame W ω) : Function.Bijective (fusionFrameCLM W ω) :=
  ContinuousLinearMap.isUnit_iff_bijective.mp (isGFrame_iff_isUnit_gFrameCLM.mp hf.isGFrame)

/-- Topological linear isomorphism `H ≃L[𝕜] H` induced by the fusion frame operator. -/
def IsFusionFrame.fusionFrameEquiv {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ}
    (hf : IsFusionFrame W ω) : H ≃L[𝕜] H :=
  gFrameEquiv hf.isGFrame

@[simp]
theorem IsFusionFrame.coe_fusionFrameEquiv {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ}
    (hf : IsFusionFrame W ω) :
    (hf.fusionFrameEquiv : H →L[𝕜] H) = fusionFrameCLM W ω :=
  coe_gFrameEquiv hf.isGFrame

@[simp]
theorem IsFusionFrame.fusionFrameEquiv_apply {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ}
    (hf : IsFusionFrame W ω) (f : H) :
    hf.fusionFrameEquiv f = fusionFrameCLM W ω f :=
  DFunLike.congr_fun hf.coe_fusionFrameEquiv f

@[simp]
theorem IsFusionFrame.fusionFrameEquiv_symm_fusionFrameCLM {W : J → ClosedSubmodule 𝕜 H}
    {ω : J → ℝ} (hf : IsFusionFrame W ω) (f : H) :
    hf.fusionFrameEquiv.symm (fusionFrameCLM W ω f) = f := by
  rw [← hf.fusionFrameEquiv_apply]
  exact hf.fusionFrameEquiv.symm_apply_apply f

@[simp]
theorem IsFusionFrame.fusionFrameCLM_fusionFrameEquiv_symm {W : J → ClosedSubmodule 𝕜 H}
    {ω : J → ℝ} (hf : IsFusionFrame W ω) (f : H) :
    fusionFrameCLM W ω (hf.fusionFrameEquiv.symm f) = f := by
  rw [← hf.fusionFrameEquiv_apply]
  exact hf.fusionFrameEquiv.apply_symm_apply f

/-- Unconditional fusion frame decomposition `f = ∑' j, (ω j ^ 2 : 𝕜) • S⁻¹ (P_j f)` in `H`. -/
theorem IsFusionFrame.hasSum_fusionFrame_decomp {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ}
    (hf : IsFusionFrame W ω) (f : H) :
    HasSum
      (fun j ↦ ((ω j ^ 2 : ℝ) : 𝕜) • hf.fusionFrameEquiv.symm ((W j).toSubmodule.starProjection f))
      f := by
  have h := (hf.fusionFrameEquiv.symm : H →L[𝕜] H).hasSum (hf.hasSum_fusionFrameCLM f)
  simpa only [ContinuousLinearEquiv.coe_coe, map_smul, hf.fusionFrameEquiv_symm_fusionFrameCLM]
    using h

end FusionFrames

/-! ### Information packets of closed subspaces -/

section InformationPacketDefs

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An indexed family `W : J → ClosedSubmodule 𝕜 H` of closed subspaces of `H` is an information
packet if every `f : H` admits an unconditionally convergent series `f = ∑' j, g j` with
`g j ∈ W j` for each `j : J`. -/
def IsInformationPacket {J : Type*} (W : J → ClosedSubmodule 𝕜 H) : Prop :=
  ∀ f : H, ∃ g : J → H, (∀ j, g j ∈ W j) ∧ HasSum g f

/-- Definitional equation for `IsInformationPacket`. -/
theorem isInformationPacket_def {J : Type*} (W : J → ClosedSubmodule 𝕜 H) :
    IsInformationPacket W = ∀ f : H, ∃ g : J → H, (∀ j, g j ∈ W j) ∧ HasSum g f := by rfl

@[simp, grind =]
theorem isInformationPacket_iff {J : Type*} {W : J → ClosedSubmodule 𝕜 H} :
    IsInformationPacket W ↔ ∀ f : H, ∃ g : J → H, (∀ j, g j ∈ W j) ∧ HasSum g f := by rfl

/-- Invariance of `IsInformationPacket` under index reparametrization by `σ : J' ≃ J`. -/
theorem isInformationPacket_comp_equiv_iff {J J' : Type*} {W : J → ClosedSubmodule 𝕜 H}
    (σ : J' ≃ J) : IsInformationPacket (W ∘ σ) ↔ IsInformationPacket W := by
  refine ⟨fun hW f ↦ ?_, fun hW f ↦ ?_⟩
  · obtain ⟨g', hg'mem, hg'sum⟩ := hW f
    refine ⟨g' ∘ σ.symm, fun j ↦ by simpa using hg'mem (σ.symm j), ?_⟩
    exact (σ.hasSum_iff (f := g' ∘ σ.symm)).mp (by simpa [Function.comp_def] using hg'sum)
  · obtain ⟨g, hgmem, hgsum⟩ := hW f
    exact ⟨g ∘ σ, fun j' ↦ hgmem (σ j'), σ.hasSum_iff.mpr hgsum⟩

/-- Pushforward of an information packet along a continuous linear equivalence `e : H ≃L[𝕜] H'`. -/
theorem IsInformationPacket.mapEquiv {H' J : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {W : J → ClosedSubmodule 𝕜 H} (hW : IsInformationPacket W)
    (e : H ≃L[𝕜] H') : IsInformationPacket (fun j ↦ (W j).mapEquiv e) := fun y ↦ by
  obtain ⟨g, hgmem, hgsum⟩ := hW (e.symm y)
  refine ⟨fun j ↦ e (g j), fun j ↦ (ClosedSubmodule.mem_mapEquiv_iff' e (W j) (g j)).mpr (hgmem j),
    ?_⟩
  simpa only [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using (e : H →L[𝕜] H').hasSum hgsum

/-- Equivalence of `IsInformationPacket` under a continuous linear equivalence `e : H ≃L[𝕜] H'`. -/
theorem isInformationPacket_mapEquiv_iff {H' J : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {W : J → ClosedSubmodule 𝕜 H} (e : H ≃L[𝕜] H') :
    IsInformationPacket (fun j ↦ (W j).mapEquiv e) ↔ IsInformationPacket W :=
  ⟨fun h ↦ by
    have h' := h.mapEquiv e.symm
    simpa [ClosedSubmodule.mapEquiv_symm] using h',
   fun h ↦ h.mapEquiv e⟩

/-- Equivalence of `IsInformationPacket` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isInformationPacket_map_linearIsometryEquiv_iff {H' J : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {W : J → ClosedSubmodule 𝕜 H} (e : H ≃ₗᵢ[𝕜] H') :
    IsInformationPacket (fun j ↦ (W j).mapEquiv e.toContinuousLinearEquiv) ↔
      IsInformationPacket W :=
  isInformationPacket_mapEquiv_iff e.toContinuousLinearEquiv

/-- The closed linear span `⨆ j, W j` of any information packet equals `⊤`. -/
theorem IsInformationPacket.iSup_eq_top {J : Type*} {W : J → ClosedSubmodule 𝕜 H}
    (hW : IsInformationPacket W) : (⨆ j, W j) = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  obtain ⟨g, hgmem, hgsum⟩ := hW f
  rw [ClosedSubmodule.mem_iSup]
  refine mem_closure_of_tendsto hgsum (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun j _ ↦
    le_iSup (fun i ↦ (W i).toSubmodule) j (hgmem j)

/-- Monotonicity of `IsInformationPacket`: enlarging each subspace `W j ≤ U j` preserves the
information-packet property. -/
theorem IsInformationPacket.mono {J : Type*} {W U : J → ClosedSubmodule 𝕜 H}
    (hW : IsInformationPacket W) (hWU : ∀ j, W j ≤ U j) : IsInformationPacket U :=
  fun f ↦ let ⟨g, hg, hsum⟩ := hW f; ⟨g, fun j ↦ hWU j (hg j), hsum⟩

/-- Underlying submodule of `(Submodule.span 𝕜 {w}).closure` equals the algebraic span
`Submodule.span 𝕜 {w}` by finite-dimensional closedness. -/
theorem toSubmodule_closure_span_singleton (w : H) :
    ((Submodule.span 𝕜 ({w} : Set H)).closure).toSubmodule = Submodule.span 𝕜 ({w} : Set H) := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({w} : Set H)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton w)
  exact congrArg ClosedSubmodule.toSubmodule
    (Submodule.closure_eq' (Submodule.isClosed_of_finiteDimensional _))

/-- Two-generator closed subspace `span {b 0, b j}` built from a `ℕ`-indexed `HilbertBasis`. -/
def onbPairSubspace (b : HilbertBasis ℕ 𝕜 H) (j : ℕ) : ClosedSubmodule 𝕜 H :=
  (Submodule.span 𝕜 ({b 0, b j} : Set H)).closure

/-- Definitional equation for `onbPairSubspace`. -/
theorem onbPairSubspace_def (b : HilbertBasis ℕ 𝕜 H) (j : ℕ) :
    onbPairSubspace b j = (Submodule.span 𝕜 ({b 0, b j} : Set H)).closure := by rfl

@[simp]
theorem toSubmodule_onbPairSubspace (b : HilbertBasis ℕ 𝕜 H) (j : ℕ) :
    (onbPairSubspace b j).toSubmodule = Submodule.span 𝕜 ({b 0, b j} : Set H) := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({b 0, b j} : Set H)) :=
    FiniteDimensional.span_of_finite 𝕜 ((Set.finite_singleton (b j)).insert (b 0))
  exact congrArg ClosedSubmodule.toSubmodule
    (Submodule.closure_eq' (Submodule.isClosed_of_finiteDimensional _))

/-- On a nontrivial inner product space, no family of trivial subspaces `⊥` is an information
packet. -/
theorem not_isInformationPacket_bot [Nontrivial H] (J : Type*) :
    ¬ IsInformationPacket (fun _ : J ↦ (⊥ : ClosedSubmodule 𝕜 H)) := by
  intro h
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  obtain ⟨g, hgmem, hgsum⟩ := h f
  have hg0 : g = fun _ ↦ 0 := funext fun j ↦ ClosedSubmodule.mem_bot.mp (hgmem j)
  rw [hg0] at hgsum
  exact hf (hgsum.unique hasSum_zero)

/-- Over a nonempty index type `J`, the constant family `⊤` is an information packet. -/
theorem isInformationPacket_const_top {J : Type*} [Nonempty J] :
    IsInformationPacket (fun _ : J ↦ (⊤ : ClosedSubmodule 𝕜 H)) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact fun f ↦ ⟨fun j ↦ if j = j₀ then f else 0, fun _ ↦ ClosedSubmodule.mem_top,
    hasSum_ite_eq j₀ f⟩

private lemma starProjection_congr {U V : Submodule 𝕜 H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) : U.starProjection = V.starProjection := by
  subst h; rfl

end InformationPacketDefs

/-! ### Information packets from Hilbert frames, bijective operators, and fusion frames -/

section InformationPacketFramesAndFusion

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Any family `v : I → H` admitting unconditional series expansions `f = ∑' i, c f i • v i`
(such as a frame or unconditional Schauder basis) generates an information packet for every
index cover `⋃ j, σ j = Set.univ`. -/
theorem isInformationPacket_closure_span_cover_of_hasSum {I J : Type*} {v : I → H}
    {c : H → I → 𝕜} (hexp : ∀ f : H, HasSum (fun i : I ↦ c f i • v i) f)
    {σ : J → Set I} (hcov : (⋃ j, σ j) = Set.univ) :
    IsInformationPacket (fun j : J ↦ (Submodule.span 𝕜 (v '' σ j)).closure) := by
  classical
  have hex : ∀ i : I, ∃ j : J, i ∈ σ j := fun i ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ i)
  let ι : I → J := fun i ↦ (hex i).choose
  have hι : ∀ i : I, i ∈ σ (ι i) := fun i ↦ (hex i).choose_spec
  intro f
  let u : I → H := fun i ↦ c f i • v i
  refine ⟨fun j : J ↦ ∑' b : ι ⁻¹' {j}, u b.1, fun j ↦ ?_,
    (hexp f).tsum_fiberwise ι⟩
  refine tsum_mem ((Submodule.span 𝕜 (v '' σ j)).closure).isClosed ?_
  rintro ⟨i, hi⟩
  change ι i = j at hi
  subst hi
  exact Submodule.le_topologicalClosure _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hι i, rfl⟩))

/-- Every Hilbert frame `v : I → H` generates an information packet of one-dimensional spans
`i ↦ (Submodule.span 𝕜 {v i}).closure`. -/
theorem isInformationPacket_span_singleton_of_isHilbertFrame {I : Type*} {v : I → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsInformationPacket (fun i : I ↦ (Submodule.span 𝕜 ({v i} : Set H)).closure) := fun f ↦
  ⟨fun i ↦ ⟪hf.dualFamily i, f⟫_𝕜 • v i,
    fun i ↦ Submodule.le_topologicalClosure _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (v i))),
    hf.hasSum_dualFamily_inner f⟩

/-- Every covering `⋃ j, σ j = Set.univ` of the index set of a Hilbert frame `v : I → H` yields an
information packet of closed linear spans `j ↦ (Submodule.span 𝕜 (v '' σ j)).closure`. -/
theorem isInformationPacket_closure_span_cover_of_isHilbertFrame {I J : Type*} {v : I → H}
    {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) {σ : J → Set I} (hcov : (⋃ j, σ j) = Set.univ) :
    IsInformationPacket (fun j : J ↦ (Submodule.span 𝕜 (v '' σ j)).closure) :=
  isInformationPacket_closure_span_cover_of_hasSum hf.hasSum_dualFamily_inner hcov

/-- Product-indexed specialization of `isInformationPacket_closure_span_cover_of_isHilbertFrame`: if
`v : J × K → H` is a Hilbert frame, the fiberwise closed spans
`j ↦ (Submodule.span 𝕜 (Set.range fun k : K ↦ v (j, k))).closure` form an information packet. -/
theorem isInformationPacket_closure_span_fiber_of_isHilbertFrame {J K : Type*} {v : J × K → H}
    {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) :
    IsInformationPacket
      (fun j : J ↦ (Submodule.span 𝕜 (Set.range fun k : K ↦ v (j, k))).closure) := by
  have hcov : (⋃ j : J, Prod.fst ⁻¹' ({j} : Set J)) = (Set.univ : Set (J × K)) :=
    Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.mpr ⟨p.1, rfl⟩
  have himg : ∀ j : J, v '' (Prod.fst ⁻¹' ({j} : Set J)) = Set.range fun k : K ↦ v (j, k) :=
    fun j ↦ by
      ext y
      refine ⟨?_, fun ⟨k, hy⟩ ↦ ⟨(j, k), rfl, hy⟩⟩
      rintro ⟨⟨j', k⟩, hj', hy⟩
      change j' = j at hj'
      subst hj'
      exact ⟨k, hy⟩
  simpa only [himg] using isInformationPacket_closure_span_cover_of_isHilbertFrame hf hcov

/-- Every Hilbert basis generates a `(1, 1)`-fusion frame of one-dimensional spans with unit
weights. -/
theorem isFusionFrameWithBounds_span_singleton_of_hilbertBasis {ι : Type*}
    (b : HilbertBasis ι 𝕜 H) :
    IsFusionFrameWithBounds (fun i : ι ↦ (Submodule.span 𝕜 ({b i} : Set H)).closure)
      (fun _ ↦ 1) 1 1 := by
  have hp := isHilbertFrame_iff.mp (isParsevalFrame_iff.mp b.isParsevalFrame)
  refine ⟨zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, fun f ↦ ?_⟩
  have hterm : (fun i : ι ↦ (1 : ℝ) ^ 2 *
      ‖((Submodule.span 𝕜 ({b i} : Set H)).closure).toSubmodule.starProjection f‖ ^ 2) =
      fun i : ι ↦ ‖⟪b i, f⟫_𝕜‖ ^ 2 := by
    funext i
    rw [one_pow, one_mul, starProjection_congr (toSubmodule_closure_span_singleton (b i)),
      Submodule.starProjection_unit_singleton 𝕜 (b.orthonormal.1 i), norm_smul, b.orthonormal.1 i,
      mul_one]
  simp_rw [hterm]
  exact hp.2.2 f

/-- Every Hilbert basis generates a unit-weight fusion frame of one-dimensional spans. -/
theorem isFusionFrame_span_singleton_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 H) :
    IsFusionFrame (fun i : ι ↦ (Submodule.span 𝕜 ({b i} : Set H)).closure) (fun _ ↦ 1) :=
  (isFusionFrameWithBounds_span_singleton_of_hilbertBasis b).isFusionFrame

/-- Pushforward of an information packet `W` under a bijective bounded linear operator
`T : H →L[𝕜] H`. -/
theorem IsInformationPacket.map_bijective {J : Type*} {W : J → ClosedSubmodule 𝕜 H}
    (hW : IsInformationPacket W) (T : H →L[𝕜] H) (hT : Function.Bijective T) :
    IsInformationPacket (fun j ↦ mapBijective T hT (W j)) :=
  hW.mapEquiv (ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hT.1) (LinearMap.range_eq_top.mpr hT.2))

/-- For a fusion frame `(W, ω)` with frame isomorphism `S`, the inverse images `{S⁻¹(W_j)}` form an
information packet via the unconditional fusion frame decomposition. -/
theorem IsFusionFrame.isInformationPacket_symm_mapEquiv {J : Type*}
    {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ} (hf : IsFusionFrame W ω) :
    IsInformationPacket (fun j ↦ (W j).mapEquiv hf.fusionFrameEquiv.symm) := fun f ↦
  ⟨fun j ↦ ((ω j ^ 2 : ℝ) : 𝕜) • hf.fusionFrameEquiv.symm ((W j).toSubmodule.starProjection f),
    fun j ↦ SMulMemClass.smul_mem _
      ((ClosedSubmodule.mem_mapEquiv_iff' hf.fusionFrameEquiv.symm (W j) _).mpr
        ((W j).toSubmodule.starProjection_apply_mem f)),
    hf.hasSum_fusionFrame_decomp f⟩

/-- Every fusion frame `(W, ω)` is an information packet. -/
theorem IsFusionFrame.isInformationPacket {J : Type*} {W : J → ClosedSubmodule 𝕜 H} {ω : J → ℝ}
    (hf : IsFusionFrame W ω) : IsInformationPacket W := by
  have himg := hf.isInformationPacket_symm_mapEquiv.map_bijective
    (fusionFrameCLM W ω) hf.bijective_fusionFrameCLM
  have heq : (fun j ↦ mapBijective (fusionFrameCLM W ω) hf.bijective_fusionFrameCLM
      ((W j).mapEquiv hf.fusionFrameEquiv.symm)) = W := by
    funext j
    refine SetLike.ext fun y ↦ ?_
    rw [mem_mapBijective_iff]
    simp_rw [ClosedSubmodule.mem_mapEquiv_iff, ContinuousLinearEquiv.symm_symm,
      hf.fusionFrameEquiv_apply]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
      fun hy ↦ ⟨hf.fusionFrameEquiv.symm y, by rwa [hf.fusionFrameCLM_fusionFrameEquiv_symm],
        hf.fusionFrameCLM_fusionFrameEquiv_symm y⟩⟩
  rwa [heq] at himg

/-! ### Information packet that is not a fusion frame for any weight sequence -/

/-- For any `HilbertBasis ℕ 𝕜 H`, `onbPairSubspace b` is an information packet. -/
theorem isInformationPacket_onbPairSubspace (b : HilbertBasis ℕ 𝕜 H) :
    IsInformationPacket (onbPairSubspace b) :=
  (isInformationPacket_span_singleton_of_isHilbertFrame
    (isParsevalFrame_iff.mp b.isParsevalFrame)).mono fun j ↦ by
    rw [onbPairSubspace_def, Submodule.closure_le]
    exact (Submodule.span_mono (Set.subset_insert (b 0) {b j})).trans
      (Submodule.le_topologicalClosure _)

/-- Orthogonal projection of `b 0` onto `onbPairSubspace b j` has norm `1` for every `j : ℕ`. -/
theorem norm_starProjection_onbPairSubspace_zero (b : HilbertBasis ℕ 𝕜 H) (j : ℕ) :
    ‖(onbPairSubspace b j).toSubmodule.starProjection (b 0)‖ = 1 := by
  have hmem : b 0 ∈ (onbPairSubspace b j).toSubmodule := by
    rw [toSubmodule_onbPairSubspace]
    exact Submodule.subset_span (Set.mem_insert (b 0) {b j})
  rw [(onbPairSubspace b j).toSubmodule.starProjection_eq_self_iff.mpr hmem]
  exact b.orthonormal.1 0

/-- Orthogonal projection of `b (k + 1)` onto `onbPairSubspace b j` has norm `1` when `j = k + 1`
and `0` otherwise. -/
theorem norm_starProjection_onbPairSubspace_succ (b : HilbertBasis ℕ 𝕜 H) (k j : ℕ) :
    ‖(onbPairSubspace b j).toSubmodule.starProjection (b (k + 1))‖ =
      if j = k + 1 then 1 else 0 := by
  split_ifs with hjk
  · subst hjk
    have hmem : b (k + 1) ∈ (onbPairSubspace b (k + 1)).toSubmodule := by
      rw [toSubmodule_onbPairSubspace]
      exact Submodule.subset_span (Set.mem_insert_of_mem (b 0) rfl)
    rw [(onbPairSubspace b (k + 1)).toSubmodule.starProjection_eq_self_iff.mpr hmem]
    exact b.orthonormal.1 (k + 1)
  · have horth : b (k + 1) ∈ (onbPairSubspace b j).toSubmoduleᗮ := by
      rw [toSubmodule_onbPairSubspace, Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxj
      · exact b.orthonormal.2 (Nat.zero_ne_add_one k)
      · rw [Set.mem_singleton_iff.mp hxj]
        exact b.orthonormal.2 hjk
    rw [(onbPairSubspace b j).toSubmodule.starProjection_apply_eq_zero_iff.mpr horth, norm_zero]

/-- Weighted projection energy series of `b (k + 1)` over `onbPairSubspace b` sums to
`ω (k + 1) ^ 2`. -/
theorem hasSum_proj_onbPairSubspace_succ (b : HilbertBasis ℕ 𝕜 H) (ω : ℕ → ℝ) (k : ℕ) :
    HasSum
      (fun j : ℕ ↦ ω j ^ 2 * ‖(onbPairSubspace b j).toSubmodule.starProjection (b (k + 1))‖ ^ 2)
      (ω (k + 1) ^ 2) := by
  have hterm : (fun j : ℕ ↦
      ω j ^ 2 * ‖(onbPairSubspace b j).toSubmodule.starProjection (b (k + 1))‖ ^ 2) =
      fun j : ℕ ↦ if j = k + 1 then ω (k + 1) ^ 2 else 0 := by
    funext j
    rw [norm_starProjection_onbPairSubspace_succ]
    split_ifs with hjk
    · subst hjk; ring
    · ring
  rw [hterm]
  exact hasSum_ite_eq (k + 1) (ω (k + 1) ^ 2)

/-- Weighted projection energy sum of `b 0` over `onbPairSubspace b` equals `∑' j, ω j ^ 2`. -/
theorem tsum_proj_onbPairSubspace_zero (b : HilbertBasis ℕ 𝕜 H) (ω : ℕ → ℝ) :
    (∑' j : ℕ, ω j ^ 2 * ‖(onbPairSubspace b j).toSubmodule.starProjection (b 0)‖ ^ 2) =
      ∑' j : ℕ, ω j ^ 2 := by
  simp_rw [norm_starProjection_onbPairSubspace_zero, one_pow, mul_one]

/-- For every `HilbertBasis ℕ 𝕜 H` and every weight sequence `ω : ℕ → ℝ`, `onbPairSubspace b` is
not a fusion frame. -/
theorem not_isFusionFrame_onbPairSubspace (b : HilbertBasis ℕ 𝕜 H) (ω : ℕ → ℝ) :
    ¬ IsFusionFrame (onbPairSubspace b) ω := by
  rintro ⟨A, B, hA, _, _, hf⟩
  have hA_le : ∀ k : ℕ, A ≤ ω (k + 1) ^ 2 := fun k ↦ by
    have hlow := (hf (b (k + 1))).2.1
    rw [b.orthonormal.1 (k + 1), one_pow, mul_one,
      (hasSum_proj_onbPairSubspace_succ b ω k).tsum_eq] at hlow
    exact hlow
  have hsum0 : Summable (fun j : ℕ ↦ ω j ^ 2) := by
    have hs := (hf (b 0)).1
    simpa only [norm_starProjection_onbPairSubspace_zero, one_pow, mul_one] using hs
  have htend : Tendsto (fun k : ℕ ↦ ω (k + 1) ^ 2) atTop (𝓝 0) :=
    hsum0.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hle0 : A ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall hA_le)
  linarith

end InformationPacketFramesAndFusion

/-! ### Weaving of frames and information packets -/

section Weaving

/-- A finite family `σ : Fin N → Set J` is a set partition of `J` if its members are pairwise
disjoint and their union is `Set.univ`. -/
def IsSetPartition {J : Type*} {N : ℕ} (σ : Fin N → Set J) : Prop :=
  Pairwise (Function.onFun Disjoint σ) ∧ (⋃ k, σ k) = Set.univ

/-- Definitional equation for `IsSetPartition`. -/
theorem isSetPartition_def {J : Type*} {N : ℕ} (σ : Fin N → Set J) :
    IsSetPartition σ = (Pairwise (Function.onFun Disjoint σ) ∧ (⋃ k, σ k) = Set.univ) := by rfl

@[simp, grind =]
theorem isSetPartition_iff {J : Type*} {N : ℕ} {σ : Fin N → Set J} :
    IsSetPartition σ ↔ Pairwise (Function.onFun Disjoint σ) ∧ (⋃ k, σ k) = Set.univ := by rfl

/-- Canonical equivalence `(Σ k : Fin N, ↥(σ k)) ≃ J` induced by a set partition `σ` of `J`. -/
def IsSetPartition.sigmaEquiv {J : Type*} {N : ℕ} {σ : Fin N → Set J} (hσ : IsSetPartition σ) :
    (Σ k : Fin N, ↥(σ k)) ≃ J :=
  Equiv.ofBijective (fun p ↦ p.2.1)
    ⟨fun ⟨k₁, j₁, hj₁⟩ ⟨k₂, j₂, hj₂⟩ h ↦ by
      dsimp only at h
      subst h
      have hk : k₁ = k₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hσ.1 hne) hj₁ hj₂
      subst hk
      rfl,
    fun j ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hσ.2.symm ▸ Set.mem_univ j)
      exact ⟨⟨k, ⟨j, hk⟩⟩, rfl⟩⟩

@[simp, grind =]
theorem IsSetPartition.sigmaEquiv_apply {J : Type*} {N : ℕ} {σ : Fin N → Set J}
    (hσ : IsSetPartition σ) (p : Σ k : Fin N, ↥(σ k)) :
    hσ.sigmaEquiv p = p.2.1 := by rfl

private theorem isSetPartition_fiber {J : Type*} {N : ℕ} (ℓ : J → Fin N) :
    IsSetPartition (fun k : Fin N ↦ {j : J | ℓ j = k}) :=
  ⟨fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂),
    Set.eq_univ_of_forall fun j ↦ Set.mem_iUnion.mpr ⟨ℓ j, rfl⟩⟩

section WeavingPackets

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Mixed subspace family `(Σ k : Fin N, ↥(σ k)) → ClosedSubmodule 𝕜 H` obtained from `N` families
`W : Fin N → J → ClosedSubmodule 𝕜 H` along `σ : Fin N → Set J`. -/
def mixedPacket {J : Type*} {N : ℕ} (W : Fin N → J → ClosedSubmodule 𝕜 H) (σ : Fin N → Set J) :
    (Σ k : Fin N, ↥(σ k)) → ClosedSubmodule 𝕜 H :=
  fun p ↦ W p.1 p.2.1

/-- Definitional equation for `mixedPacket`. -/
theorem mixedPacket_def {J : Type*} {N : ℕ} (W : Fin N → J → ClosedSubmodule 𝕜 H)
    (σ : Fin N → Set J) : mixedPacket W σ = fun p ↦ W p.1 p.2.1 := by rfl

@[simp, grind =]
theorem mixedPacket_apply {J : Type*} {N : ℕ} (W : Fin N → J → ClosedSubmodule 𝕜 H)
    (σ : Fin N → Set J) (p : Σ k : Fin N, ↥(σ k)) :
    mixedPacket W σ p = W p.1 p.2.1 := by rfl

/-- `N` families `W : Fin N → J → ClosedSubmodule 𝕜 H` are woven information packets if each `W ℓ`
is an information packet and, for every set partition `σ : Fin N → Set J`, `mixedPacket W σ` is an
information packet. -/
def AreWovenInformationPackets {J : Type*} {N : ℕ} (W : Fin N → J → ClosedSubmodule 𝕜 H) : Prop :=
  (∀ ℓ : Fin N, IsInformationPacket (W ℓ)) ∧
    ∀ σ : Fin N → Set J, IsSetPartition σ → IsInformationPacket (mixedPacket W σ)

/-- Definitional equation for `AreWovenInformationPackets`. -/
theorem areWovenInformationPackets_def {J : Type*} {N : ℕ} (W : Fin N → J → ClosedSubmodule 𝕜 H) :
    AreWovenInformationPackets W =
      ((∀ ℓ : Fin N, IsInformationPacket (W ℓ)) ∧
        ∀ σ : Fin N → Set J, IsSetPartition σ → IsInformationPacket (mixedPacket W σ)) := by rfl

@[simp, grind =]
theorem areWovenInformationPackets_iff {J : Type*} {N : ℕ} {W : Fin N → J → ClosedSubmodule 𝕜 H} :
    AreWovenInformationPackets W ↔
      (∀ ℓ : Fin N, IsInformationPacket (W ℓ)) ∧
        ∀ σ : Fin N → Set J, IsSetPartition σ → IsInformationPacket (mixedPacket W σ) := by rfl

/-- Characterization of woven information packets via pointwise index selections: `W` consists of
woven information packets if and only if `fun j ↦ W (ℓ j) j` is an information packet for every
choice `ℓ : J → Fin N`. -/
theorem areWovenInformationPackets_iff_forall_choice {J : Type*} {N : ℕ}
    {W : Fin N → J → ClosedSubmodule 𝕜 H} :
    AreWovenInformationPackets W ↔
      ∀ ℓ : J → Fin N, IsInformationPacket (fun j : J ↦ W (ℓ j) j) := by
  refine ⟨fun hw ℓ ↦ ?_, fun hchoice ↦ ⟨fun k ↦ hchoice (fun _ ↦ k), fun σ hσ ↦ ?_⟩⟩
  · have hpart := isSetPartition_fiber ℓ
    have hm := hw.2 _ hpart
    have heq : mixedPacket W (fun k : Fin N ↦ {j : J | ℓ j = k}) =
        (fun j : J ↦ W (ℓ j) j) ∘ hpart.sigmaEquiv := by
      funext ⟨k, j, hj⟩
      rw [mixedPacket_apply, Function.comp_apply, hpart.sigmaEquiv_apply, hj]
    rw [heq] at hm
    exact (isInformationPacket_comp_equiv_iff hpart.sigmaEquiv).mp hm
  · let ℓ : J → Fin N := fun j ↦ (hσ.sigmaEquiv.symm j).1
    have hm : IsInformationPacket ((fun j : J ↦ W (ℓ j) j) ∘ hσ.sigmaEquiv) :=
      (isInformationPacket_comp_equiv_iff hσ.sigmaEquiv).mpr (hchoice ℓ)
    have heq : ((fun j : J ↦ W (ℓ j) j) ∘ hσ.sigmaEquiv) = mixedPacket W σ := by
      funext p
      dsimp only [Function.comp_apply, ℓ]
      rw [hσ.sigmaEquiv.symm_apply_apply p, hσ.sigmaEquiv_apply, mixedPacket_apply]
    rwa [heq] at hm

variable (𝕜) in
/-- `N` indexed vector families `F : Fin N → I → H` are woven Hilbert frames if each `F ℓ` is a
Hilbert frame and, for every set partition `σ : Fin N → Set I`, the mixed family
`(k, i) ↦ F k i` is a Hilbert frame. -/
def AreWovenFrames {I : Type*} {N : ℕ} (F : Fin N → I → H) : Prop :=
  (∀ ℓ : Fin N, ∃ A B, IsHilbertFrame 𝕜 (F ℓ) A B) ∧
    ∀ σ : Fin N → Set I, IsSetPartition σ →
      ∃ A B, IsHilbertFrame 𝕜 (fun p : Σ k : Fin N, ↥(σ k) ↦ F p.1 p.2.1) A B

variable (𝕜) in
/-- Definitional equation for `AreWovenFrames`. -/
theorem areWovenFrames_def {I : Type*} {N : ℕ} (F : Fin N → I → H) :
    AreWovenFrames 𝕜 F =
      ((∀ ℓ : Fin N, ∃ A B, IsHilbertFrame 𝕜 (F ℓ) A B) ∧
        ∀ σ : Fin N → Set I, IsSetPartition σ →
          ∃ A B, IsHilbertFrame 𝕜 (fun p : Σ k : Fin N, ↥(σ k) ↦ F p.1 p.2.1) A B) := by rfl

@[simp, grind =]
theorem areWovenFrames_iff {I : Type*} {N : ℕ} {F : Fin N → I → H} :
    AreWovenFrames 𝕜 F ↔
      (∀ ℓ : Fin N, ∃ A B, IsHilbertFrame 𝕜 (F ℓ) A B) ∧
        ∀ σ : Fin N → Set I, IsSetPartition σ →
          ∃ A B, IsHilbertFrame 𝕜 (fun p : Σ k : Fin N, ↥(σ k) ↦ F p.1 p.2.1) A B := by rfl

/-- Characterization of woven Hilbert frames via pointwise index selections: `F` consists of woven
frames if and only if `fun i ↦ F (ℓ i) i` is a Hilbert frame for every choice `ℓ : I → Fin N`. -/
theorem areWovenFrames_iff_forall_choice {I : Type*} {N : ℕ} {F : Fin N → I → H} :
    AreWovenFrames 𝕜 F ↔
      ∀ ℓ : I → Fin N, ∃ A B, IsHilbertFrame 𝕜 (fun i : I ↦ F (ℓ i) i) A B := by
  refine ⟨fun hw ℓ ↦ ?_, fun hchoice ↦ ⟨fun k ↦ hchoice (fun _ ↦ k), fun σ hσ ↦ ?_⟩⟩
  · have hpart := isSetPartition_fiber ℓ
    obtain ⟨A, B, hm⟩ := hw.2 _ hpart
    have heq : (fun p : Σ k : Fin N, ↥({i : I | ℓ i = k}) ↦ F p.1 p.2.1) =
        (fun i : I ↦ F (ℓ i) i) ∘ hpart.sigmaEquiv := by
      funext ⟨k, i, hi⟩
      rw [Function.comp_apply, hpart.sigmaEquiv_apply, hi]
    rw [heq] at hm
    exact ⟨A, B, (isHilbertFrame_comp_equiv_iff hpart.sigmaEquiv).mp hm⟩
  · let ℓ : I → Fin N := fun i ↦ (hσ.sigmaEquiv.symm i).1
    obtain ⟨A, B, hℓ⟩ := hchoice ℓ
    have hm : IsHilbertFrame 𝕜 ((fun i : I ↦ F (ℓ i) i) ∘ hσ.sigmaEquiv) A B :=
      (isHilbertFrame_comp_equiv_iff hσ.sigmaEquiv).mpr hℓ
    have heq : ((fun i : I ↦ F (ℓ i) i) ∘ hσ.sigmaEquiv) =
        fun p : Σ k : Fin N, ↥(σ k) ↦ F p.1 p.2.1 := by
      funext p
      dsimp only [Function.comp_apply, ℓ]
      rw [hσ.sigmaEquiv.symm_apply_apply p, hσ.sigmaEquiv_apply]
    rw [heq] at hm
    exact ⟨A, B, hm⟩

/-- Woven Hilbert frames induce woven information packets of one-dimensional spans in any complete
Hilbert space. -/
theorem AreWovenFrames.areWovenInformationPackets_span_singleton [CompleteSpace H]
    {I : Type*} {N : ℕ} {F : Fin N → I → H} (hF : AreWovenFrames 𝕜 F) :
    AreWovenInformationPackets
      (fun (ℓ : Fin N) (i : I) ↦ (Submodule.span 𝕜 ({F ℓ i} : Set H)).closure) := by
  refine areWovenInformationPackets_iff_forall_choice.mpr fun ℓ ↦ ?_
  obtain ⟨_, _, hf⟩ := areWovenFrames_iff_forall_choice.mp hF ℓ
  exact isInformationPacket_span_singleton_of_isHilbertFrame hf

end WeavingPackets

end Weaving

/-! ### Infinite-dimensional non-vacuity and separation witnesses on `ℓ²(ℕ, ℂ)` -/

section L2NatWitnesses

/-- Infinite-dimensional separation witness on `lp (fun _ : ℕ ↦ ℂ) 2`: there exists an information
packet `W : ℕ → ClosedSubmodule ℂ ℓ²(ℕ, ℂ)` that is not a fusion frame for any weight sequence
`ω : ℕ → ℝ`, while `ℓ²(ℕ, ℂ)` also admits a unit-weight `(1, 1)`-fusion frame. -/
theorem exists_informationPacket_not_isFusionFrame_l2Nat :
    (∃ W : ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      IsInformationPacket W ∧ ∀ ω : ℕ → ℝ, ¬ IsFusionFrame W ω) ∧
    (∃ U : ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      IsFusionFrameWithBounds U (fun _ ↦ 1) 1 1) := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  exact ⟨⟨onbPairSubspace b, isInformationPacket_onbPairSubspace b,
      not_isFusionFrame_onbPairSubspace b⟩,
    ⟨fun j ↦ (Submodule.span ℂ ({b j} : Set _)).closure,
      isFusionFrameWithBounds_span_singleton_of_hilbertBasis b⟩⟩

/-- Infinite-dimensional positive witness on `lp (fun _ : ℕ ↦ ℂ) 2`: two distinct information
packets `W 0 ≠ W 1` that are woven. -/
theorem exists_areWovenInformationPackets_distinct_l2Nat :
    ∃ W : Fin 2 → ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      W 0 ≠ W 1 ∧ AreWovenInformationPackets W := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  let W : Fin 2 → ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun k j ↦ if k = 0 then (Submodule.span ℂ ({b j} : Set _)).closure else onbPairSubspace b j
  refine ⟨W, ?_, ?_⟩
  · intro h01
    have hj1 := congrFun h01 1
    have hmem0 : b 0 ∈ W 1 1 := by
      change b 0 ∈ onbPairSubspace b 1
      rw [← ClosedSubmodule.mem_toSubmodule_iff, toSubmodule_onbPairSubspace]
      exact Submodule.subset_span (Set.mem_insert (b 0) {b 1})
    rw [← hj1] at hmem0
    have hspan : b 0 ∈ Submodule.span ℂ ({b 1} : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
      change b 0 ∈ (W 0 1).toSubmodule at hmem0
      simpa [W, toSubmodule_closure_span_singleton] using hmem0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    have h0 : ⟪b 0, b 0⟫_ℂ = 0 := by
      nth_rw 2 [← hc]
      rw [inner_smul_right, b.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), mul_zero]
    have hb0 : b 0 = 0 := inner_self_eq_zero.mp h0
    have h1 := b.orthonormal.1 0
    rw [hb0, norm_zero] at h1
    norm_num at h1
  · refine areWovenInformationPackets_iff_forall_choice.mpr fun ℓ ↦ ?_
    refine (isInformationPacket_span_singleton_of_isHilbertFrame
      (isParsevalFrame_iff.mp b.isParsevalFrame)).mono fun j ↦ ?_
    dsimp only [W]
    split_ifs
    · exact le_rfl
    · rw [onbPairSubspace_def, Submodule.closure_le]
      exact (Submodule.span_mono (Set.subset_insert (b 0) {b j})).trans
        (Submodule.le_topologicalClosure _)

/-- Infinite-dimensional non-tautology witness on `lp (fun _ : ℕ ↦ ℂ) 2`: two information packets
`W 0` and `W 1` (coming from reindexed orthonormal bases) that fail to be woven. -/
theorem exists_not_areWovenInformationPackets_of_packets_l2Nat :
    ∃ W : Fin 2 → ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ k : Fin 2, IsInformationPacket (W k)) ∧ ¬ AreWovenInformationPackets W := by
  classical
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  let W₀ : ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun j ↦ (Submodule.span ℂ ({b j} : Set _)).closure
  let W : Fin 2 → ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun k ↦ if k = 0 then W₀ else W₀ ∘ Equiv.swap 0 1
  have hW₀ : IsInformationPacket W₀ :=
    isInformationPacket_span_singleton_of_isHilbertFrame
      (isParsevalFrame_iff.mp b.isParsevalFrame)
  refine ⟨W, fun k ↦ ?_, fun hw ↦ ?_⟩
  · fin_cases k
    · simpa [W] using hW₀
    · simpa [W] using (isInformationPacket_comp_equiv_iff (Equiv.swap (0 : ℕ) 1)).mpr hW₀
  · let ℓ : ℕ → Fin 2 := fun j ↦ if j = 0 then 1 else 0
    have hmixed := (areWovenInformationPackets_iff_forall_choice.mp hw) ℓ
    let K : ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
      (⊥ : ClosedSubmodule ℂ ℂ).comap (innerSL ℂ (b 0))
    have hle : (⨆ j : ℕ, W (ℓ j) j) ≤ K := iSup_le fun j ↦ by
      have hidx_ne : (if j = 0 then Equiv.swap 0 1 j else j) ≠ 0 := by
        by_cases hj : j = 0
        · subst hj; decide
        · simp [hj]
      have hWj : W (ℓ j) j =
          (Submodule.span ℂ ({b (if j = 0 then Equiv.swap 0 1 j else j)} : Set _)).closure := by
        by_cases hj : j = 0
        · subst hj; rfl
        · simp [W, ℓ, W₀, hj]
      rw [hWj, Submodule.closure_le]
      intro y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      change innerSL ℂ (b 0) (c • b (if j = 0 then Equiv.swap 0 1 j else j)) = 0
      rw [innerSL_apply_apply, inner_smul_right, b.orthonormal.2 hidx_ne.symm, mul_zero]
    rw [hmixed.iSup_eq_top] at hle
    have hb0_mem : b 0 ∈ K := hle ClosedSubmodule.mem_top
    have hb0_orth : ⟪b 0, b 0⟫_ℂ = 0 := hb0_mem
    have hb0 : b 0 = 0 := inner_self_eq_zero.mp hb0_orth
    have h1 := b.orthonormal.1 0
    rw [hb0, norm_zero] at h1
    norm_num at h1

end L2NatWitnesses

end

end Papers.arxiv_2509_07503
