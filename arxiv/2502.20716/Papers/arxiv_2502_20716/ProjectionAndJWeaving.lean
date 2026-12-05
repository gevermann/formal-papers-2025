module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Animesh Bhandari, "Study
   of weaving frames in Krein spaces", arXiv:2502.20716, https://arxiv.org/abs/2502.20716, DOI:
   https://doi.org/10.4153/S0008439525101264. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.InnerProductSpace.WeavingFrame

/-!
# Orthogonal Projections and $J$-Weaving Frames (Section 2, Part 2)

Formalization of the second part of Section 2 of Avinash Bhardwaj and Animesh Bhandari,
*Study of weaving frames in Krein spaces*, under standard Lean axioms:

- **Theorem 2.11** (`theorem_2_11_forward`, `theorem_2_11_converse`,
  `theorem_2_11_counterexample_proj_restriction`): orthogonal-projection characterization of
  Krein weaving frames onto `K_σ := kreinOrthogonal J (closedSpanOn 𝕜 z σ)` and
  `(closedSpanOn 𝕜 z σ)ᗮ`, sharp converse under uniform subspace frame bounds, and a finite
  counterexample in `(ℂ², diag(1, -1))` showing `P (z' 1) ∉ closedSpanOn ℂ z' σᶜ`.
- **Definition 2.12 & Remark 2.13** (`posSynthesisRange`, `negSynthesisRange`, `isJFrame_iff`,
  `remark_2_13_span_le_pos`, `remark_2_13_span_le_neg`, `remark_2_13_range_synthesis_eq_sup`):
  `$J$-frames` and the positive/negative synthesis range decomposition.
- **Definition 2.14, Example 2.15 & Example 2.16** (`areJWeavingFrames_iff`,
  `areJWeavingFrames_sup_eq_top`, `example_2_15`, `example_2_16`): `$J$-weaving frames`,
  positive/negative closed-span direct-sum decomposition, a `(2, 1)`-signature `$J$-weaving`
  pair in `ℝ³`, and a `(2, 1)`-signature Krein weaving pair in `ℂ³` that fails to be `$J$-weaving`.
- **Proposition 2.17 & Theorem 2.18** (`proposition_2_17`, `theorem_2_18`): subspace Krein-form
  frame bounds on `closedSpanOn 𝕜 w (kreinPosSet J w)` and `closedSpanOn 𝕜 w (kreinNegSet J w)`,
  and equivalence with `$J$-weaving` under `$J$-nondegeneracy`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2502_20716

/-! ### Series and closed-range helpers -/
section Helpers

variable {ι : Type*}

private lemma summable_subtype_of_summable {f : ι → ℝ} (hf : Summable f) (S : Set ι) :
    Summable (fun i : ↑S ↦ f i) :=
  hf.subtype fun i ↦ i ∈ S

private lemma tsum_subtype_eq_of_eq_zero {f : ι → ℝ} (S : Set ι)
    (h0 : ∀ i ∉ S, f i = 0) : (∑' i : ↑S, f i) = ∑' i : ι, f i := by
  rw [tsum_subtype S f]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, h0 i hi]

private lemma tsum_subtype_add_compl {f : ι → ℝ} (hf : Summable f) (S : Set ι) :
    (∑' i : ↑S, f i) + (∑' i : ↑Sᶜ, f i) = ∑' i : ι, f i := by
  rw [tsum_subtype S f, tsum_subtype Sᶜ f, ← (hf.indicator S).tsum_add (hf.indicator Sᶜ)]
  exact tsum_congr fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]

private lemma tsum_subtype_le_of_nonneg {f : ι → ℝ} (hf : Summable f)
    (hnn : ∀ i : ι, 0 ≤ f i) (S : Set ι) :
    (∑' i : ↑S, f i) ≤ ∑' i : ι, f i := by
  rw [tsum_subtype S f]
  refine (hf.indicator S).tsum_le_tsum (fun i ↦ ?_) hf
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, hnn i]

private lemma surjective_adjoint_bounded_below {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (U : E →L[𝕜] F) (hsurj : Function.Surjective U) :
    ∃ α > 0, ∀ x : F, α * ‖x‖ ^ 2 ≤ ‖U.adjoint x‖ ^ 2 := by
  let kerU : Submodule 𝕜 E := LinearMap.ker (U : E →ₗ[𝕜] F)
  have hcomp_ker : CompleteSpace ↥kerU := U.isClosed_ker.completeSpace_coe
  have : kerU.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ kerU hcomp_ker
  let U₀ : kerUᗮ →L[𝕜] F := U.comp kerUᗮ.subtypeL
  have hU₀_inj : Function.Injective U₀ := by
    change Function.Injective (U₀ : kerUᗮ →ₗ[𝕜] F)
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc_ker
    rw [LinearMap.mem_ker] at hc_ker
    have hmem : (c : E) ∈ kerU ⊓ kerUᗮ := ⟨hc_ker, c.2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hmem
    exact (Submodule.mem_bot 𝕜).mpr (Subtype.ext ((Submodule.mem_bot 𝕜).mp hmem))
  have hU₀_surj : Function.Surjective U₀ := fun x ↦ by
    obtain ⟨c, rfl⟩ := hsurj x
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := kerU) c
    refine ⟨⟨z, hz⟩, ?_⟩
    change U z = U (y + z)
    rw [map_add, show U y = 0 from hy, zero_add]
  let eU : kerUᗮ ≃L[𝕜] F := ContinuousLinearEquiv.ofBijective U₀
    (LinearMap.ker_eq_bot.mpr hU₀_inj) (LinearMap.range_eq_top.mpr hU₀_surj)
  let C : ℝ := ‖(eU.symm : F →L[𝕜] kerUᗮ)‖ + 1
  have hC_pos : 0 < C := by positivity [norm_nonneg (eU.symm : F →L[𝕜] kerUᗮ)]
  refine ⟨(C ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hC_pos), fun x ↦ ?_⟩
  let c : E := (eU.symm x : E)
  have hc_le : ‖c‖ ≤ C * ‖x‖ :=
    ((eU.symm : F →L[𝕜] kerUᗮ).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
  have hsq1 : ‖x‖ ^ 2 ≤ ‖c‖ * ‖U.adjoint x‖ := by
    calc ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_𝕜 := (inner_self_eq_norm_sq x).symm
      _ = RCLike.re ⟪U c, x⟫_𝕜 := by rw [show U c = x from eU.apply_symm_apply x]
      _ = RCLike.re ⟪c, U.adjoint x⟫_𝕜 := by rw [U.adjoint_inner_right]
      _ ≤ ‖c‖ * ‖U.adjoint x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx0 : x = 0
  · simp [hx0]
  have hlin : ‖x‖ ≤ C * ‖U.adjoint x‖ := by
    have h1 : ‖x‖ * ‖x‖ ≤ ‖x‖ * (C * ‖U.adjoint x‖) := by
      have := hsq1.trans (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)); linarith [sq ‖x‖]
    exact le_of_mul_le_mul_left h1 (norm_pos_iff.mpr hx0)
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hC_pos)).mpr
    ((pow_le_pow_left₀ (norm_nonneg x) hlin 2).trans_eq (mul_pow _ _ 2))
end Helpers

/-! ### Closed linear span on index subsets and Krein-orthogonal complements -/
section ClosedSpanHelpers

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

variable (𝕜) in
/-- Topological closure of the `𝕜`-linear span of `{z i | i ∈ σ}` in `K`. -/
def closedSpanOn (z : ι → K) (σ : Set ι) : Submodule 𝕜 K :=
  (Submodule.span 𝕜 (z '' σ)).topologicalClosure

theorem closedSpanOn_def (z : ι → K) (σ : Set ι) :
    closedSpanOn 𝕜 z σ = (Submodule.span 𝕜 (z '' σ)).topologicalClosure := rfl

theorem mem_closedSpanOn_of_mem {z : ι → K} {σ : Set ι} {i : ι} (hi : i ∈ σ) :
    z i ∈ closedSpanOn 𝕜 z σ :=
  (Submodule.span 𝕜 (z '' σ)).le_topologicalClosure (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem isClosed_closedSpanOn (z : ι → K) (σ : Set ι) :
    IsClosed (closedSpanOn 𝕜 z σ : Set K) :=
  (Submodule.span 𝕜 (z '' σ)).isClosed_topologicalClosure
end ClosedSpanHelpers
section ClosedSpanComplete

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

theorem kreinOrthogonal_eq_preimage_orthogonal {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (M : Submodule 𝕜 K) :
    (kreinOrthogonal J M : Set K) = (J : K → K) ⁻¹' (Mᗮ : Set K) := by
  ext x
  simp only [SetLike.mem_coe, mem_kreinOrthogonal_iff, Set.mem_preimage, Submodule.mem_orthogonal,
    kreinInner_apply]
  refine ⟨fun h y hyM ↦ ?_, fun h y hyM ↦ ?_⟩
  · rw [← hJ.inner_left]; exact h y hyM
  · rw [hJ.inner_left]; exact h y hyM

theorem isClosed_kreinOrthogonal {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (M : Submodule 𝕜 K) :
    IsClosed (kreinOrthogonal J M : Set K) := by
  rw [kreinOrthogonal_eq_preimage_orthogonal hJ M]
  exact M.isClosed_orthogonal.preimage J.continuous

theorem mem_kreinOrthogonal_closedSpanOn_iff {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (z : ι → K) (σ : Set ι) (x : K) :
    x ∈ kreinOrthogonal J (closedSpanOn 𝕜 z σ) ↔ ∀ i ∈ σ, kreinInner J x (z i) = 0 := by
  refine ⟨fun h i hi ↦ h (z i) (mem_closedSpanOn_of_mem hi), fun h y hy ↦ ?_⟩
  have hcl : closedSpanOn 𝕜 z σ ≤ kreinOrthogonal J (Submodule.span 𝕜 {x}) := by
    refine (Submodule.span 𝕜 (z '' σ)).topologicalClosure_minimal ?_
      (isClosed_kreinOrthogonal hJ _)
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩ w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [kreinInner_smul_right, ← hJ.star_kreinInner, h i hi, star_zero, mul_zero]
  have hx_in : x ∈ Submodule.span 𝕜 {x} := Submodule.subset_span (Set.mem_singleton x)
  have hyx := hcl hy x hx_in
  rw [← hJ.star_kreinInner, hyx, star_zero]
end ClosedSpanComplete

/-! ### Theorem 2.11: Orthogonal projections and Krein weaving frames -/
section Theorem211

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- **Theorem 2.11 (Forward direction)**: if `z` and `z'` are Krein weaving frames with universal
bounds `(α, β)`, then for every `σ : Set ι`, the projected families `{P_{K_σ} (J z'_i) | i ∈ σᶜ}`
on `K_σ := kreinOrthogonal J (closedSpanOn 𝕜 z σ)` and `{P_{Z_σᗮ} (z'_i) | i ∈ σᶜ}` on
`(closedSpanOn 𝕜 z σ)ᗮ` are `(α, β)`-Hilbert frames. -/
theorem theorem_2_11_forward {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {α β : ℝ}
    (hw : ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z z') α β) (σ : Set ι) :
    let Z_σ : Submodule 𝕜 K := closedSpanOn 𝕜 z σ
    let K_σ : Submodule 𝕜 K := kreinOrthogonal J Z_σ
    have : K_σ.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ K_σ
        (isClosed_kreinOrthogonal hJ Z_σ).completeSpace_coe
    have : Z_σᗮ.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ Z_σᗮ
        Z_σ.isClosed_orthogonal.completeSpace_coe
    IsHilbertFrame 𝕜 (fun i : ↑σᶜ ↦ K_σ.orthogonalProjectionOnto (J (z' i))) α β ∧
      IsHilbertFrame 𝕜 (fun i : ↑σᶜ ↦ Z_σᗮ.orthogonalProjectionOnto (z' i)) α β := by
  intro Z_σ K_σ
  have hK_cl : IsClosed (K_σ : Set K) := isClosed_kreinOrthogonal hJ Z_σ
  have : K_σ.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ K_σ hK_cl.completeSpace_coe
  have : Z_σᗮ.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ Z_σᗮ
      Z_σ.isClosed_orthogonal.completeSpace_coe
  obtain ⟨hα, hαβ, hwf⟩ := isKreinFrame_iff.mp (hw σ)
  refine ⟨?_, ?_⟩
  · rw [isHilbertFrame_iff]
    refine ⟨hα, hαβ, fun x ↦ ?_⟩
    have hx_orth : ∀ i ∈ σ, kreinInner J (x : K) (z i) = 0 :=
      (mem_kreinOrthogonal_closedSpanOn_iff hJ z σ x).mp x.2
    have hinner : ∀ i : ↑σᶜ,
        ⟪K_σ.orthogonalProjectionOnto (J (z' i)), x⟫_𝕜 =
          kreinInner J (x : K) (z' i) := fun i ↦ by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, kreinInner_apply]
    let g : ι → ℝ := fun i ↦ ‖kreinInner J (x : K) (weaveFamily σ z z' i)‖ ^ 2
    have hg_sum : Summable g := (hwf (x : K)).1
    have hg_sub : ∀ i : ↑σᶜ,
        ‖⟪K_σ.orthogonalProjectionOnto (J (z' i)), x⟫_𝕜‖ ^ 2 = g i := fun i ↦ by
      simp only [g, hinner i, weaveFamily_apply_of_notMem z z' i.2]
    have hsum_sub : Summable
        (fun i : ↑σᶜ ↦ ‖⟪K_σ.orthogonalProjectionOnto (J (z' i)), x⟫_𝕜‖ ^ 2) := by
      simp_rw [hg_sub]; exact summable_subtype_of_summable hg_sum σᶜ
    have htsum_eq :
        (∑' i : ↑σᶜ, ‖⟪K_σ.orthogonalProjectionOnto (J (z' i)), x⟫_𝕜‖ ^ 2) =
          ∑' i : ι, g i := by
      simp_rw [hg_sub]
      refine tsum_subtype_eq_of_eq_zero σᶜ fun i hi ↦ ?_
      rw [Set.notMem_compl_iff] at hi
      dsimp only [g]
      rw [weaveFamily_apply_of_mem z z' hi, hx_orth i hi, norm_zero, sq, mul_zero]
    refine ⟨hsum_sub, ?_, ?_⟩
    · rw [htsum_eq]; exact (hwf (x : K)).2.1
    · rw [htsum_eq]; exact (hwf (x : K)).2.2
  · rw [isHilbertFrame_iff]
    have hhilb := isHilbertFrame_iff.mp
      ((hJ.isKreinFrame_iff_isHilbertFrame).mp (hw σ))
    refine ⟨hα, hαβ, fun x ↦ ?_⟩
    have hx_orth : ∀ i ∈ σ, ⟪z i, (x : K)⟫_𝕜 = 0 := fun i hi ↦
      (Submodule.mem_orthogonal Z_σ (x : K)).mp x.2 (z i) (mem_closedSpanOn_of_mem hi)
    have hinner : ∀ i : ↑σᶜ,
        ⟪Z_σᗮ.orthogonalProjectionOnto (z' i), x⟫_𝕜 = ⟪z' i, (x : K)⟫_𝕜 := fun i ↦
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right x (z' i)
    let g : ι → ℝ := fun i ↦ ‖⟪weaveFamily σ z z' i, (x : K)⟫_𝕜‖ ^ 2
    have hg_sum : Summable g := (hhilb.2.2 (x : K)).1
    have hg_sub : ∀ i : ↑σᶜ,
        ‖⟪Z_σᗮ.orthogonalProjectionOnto (z' i), x⟫_𝕜‖ ^ 2 = g i := fun i ↦ by
      simp only [g, hinner i, weaveFamily_apply_of_notMem z z' i.2]
    have hsum_sub : Summable
        (fun i : ↑σᶜ ↦ ‖⟪Z_σᗮ.orthogonalProjectionOnto (z' i), x⟫_𝕜‖ ^ 2) := by
      simp_rw [hg_sub]; exact summable_subtype_of_summable hg_sum σᶜ
    have htsum_eq :
        (∑' i : ↑σᶜ, ‖⟪Z_σᗮ.orthogonalProjectionOnto (z' i), x⟫_𝕜‖ ^ 2) =
          ∑' i : ι, g i := by
      simp_rw [hg_sub]
      refine tsum_subtype_eq_of_eq_zero σᶜ fun i hi ↦ ?_
      rw [Set.notMem_compl_iff] at hi
      simp [g, weaveFamily_apply_of_mem z z' hi, hx_orth i hi]
    refine ⟨hsum_sub, ?_, ?_⟩
    · rw [htsum_eq]; exact (hhilb.2.2 (x : K)).2.1
    · rw [htsum_eq]; exact (hhilb.2.2 (x : K)).2.2

private lemma kreinOrthogonal_orthogonal_eq_map_J {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) (Z : Submodule 𝕜 K) (hZ : IsClosed (Z : Set K)) :
    (kreinOrthogonal J Z)ᗮ = Z.map (J : K →ₗ[𝕜] K) := by
  have hmap_cl : IsClosed ((Z.map (J : K →ₗ[𝕜] K) : Submodule 𝕜 K) : Set K) := by
    have heq :
        ((Z.map (J : K →ₗ[𝕜] K) : Submodule 𝕜 K) : Set K) = (J : K → K) ⁻¹' (Z : Set K) := by
      ext x
      simp only [SetLike.mem_coe, Submodule.mem_map, ContinuousLinearMap.coe_coe, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          have hyx' : J y = x := hyx
          rw [← hyx', hJ.involutive]; exact hy,
        fun hx ↦ ⟨J x, hx, hJ.involutive x⟩⟩
    rw [heq]; exact hZ.preimage J.continuous
  have : (Z.map (J : K →ₗ[𝕜] K)).HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ _ hmap_cl.completeSpace_coe
  have hK : kreinOrthogonal J Z = (Z.map (J : K →ₗ[𝕜] K))ᗮ := by
    ext x; simp only [mem_kreinOrthogonal_iff, Submodule.mem_orthogonal, Submodule.mem_map,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun h u ⟨y, hy, hyu⟩ ↦ hyu ▸ h y hy, fun h y hy ↦ h (J y) ⟨y, hy, rfl⟩⟩
  rw [hK, Submodule.orthogonal_orthogonal]

/-- **Theorem 2.11 (Sharp converse)**: if `z` and `z'` are Bessel families and there exist uniform
bounds `0 < α₁ ≤ β₁` and `0 < α₂ ≤ β₂` such that for every `σ : Set ι`, `{z_i | i ∈ σ}` is an
`(α₁, β₁)`-Hilbert frame for `Z_σ := closedSpanOn 𝕜 z σ` and `{P_{K_σ} (J z'_i) | i ∈ σᶜ}` is an
`(α₂, β₂)`-Hilbert frame for `K_σ := kreinOrthogonal J Z_σ`, then `z` and `z'` are Krein weaving
frames. -/
theorem theorem_2_11_converse {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz : IsBesselFamily 𝕜 z B₁) (hz' : IsBesselFamily 𝕜 z' B₂)
    {α₁ β₁ α₂ β₂ : ℝ}
    (hZ : ∀ σ : Set ι,
      IsHilbertFrame 𝕜
        (fun i : ↑σ ↦ (⟨z i, mem_closedSpanOn_of_mem i.2⟩ : closedSpanOn 𝕜 z σ)) α₁ β₁)
    (hK : ∀ σ : Set ι,
      let Z_σ : Submodule 𝕜 K := closedSpanOn 𝕜 z σ
      let K_σ : Submodule 𝕜 K := kreinOrthogonal J Z_σ
      have : K_σ.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ K_σ
          (isClosed_kreinOrthogonal hJ Z_σ).completeSpace_coe
      IsHilbertFrame 𝕜 (fun i : ↑σᶜ ↦ K_σ.orthogonalProjectionOnto (J (z' i))) α₂ β₂) :
    AreKreinWeavingFrames J z z' := by
  obtain ⟨hα₁, _, _⟩ := isHilbertFrame_iff.mp (hZ ∅)
  obtain ⟨hα₂, _, _⟩ := isHilbertFrame_iff.mp (hK Set.univ)
  have hB₂ : 0 ≤ B₂ := hz'.nonneg
  let δ : ℝ := α₂ / (4 * (B₂ + 1))
  have hδ_pos : 0 < δ := by positivity
  let α_star : ℝ := min (α₁ * δ / (1 + δ)) (α₂ / (4 * (1 + δ)))
  have hα_star_pos : 0 < α_star := lt_min (by positivity) (by positivity)
  let β_star : ℝ := max (B₁ + B₂) α_star
  refine ⟨α_star, β_star, hα_star_pos, le_max_right _ _, fun σ ↦ ?_⟩
  let Z_σ : Submodule 𝕜 K := closedSpanOn 𝕜 z σ
  let K_σ : Submodule 𝕜 K := kreinOrthogonal J Z_σ
  have hK_cl : IsClosed (K_σ : Set K) := isClosed_kreinOrthogonal hJ Z_σ
  have : K_σ.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ K_σ hK_cl.completeSpace_coe
  have hZσ_frame := (isHilbertFrame_iff.mp (hZ σ)).2.2
  have hKσ_frame := (isHilbertFrame_iff.mp (hK σ)).2.2
  have hw_bessel := (hz.weaveFamily hz' σ).mono (le_max_left (B₁ + B₂) α_star)
  rw [isKreinFrame_iff]
  refine ⟨hα_star_pos, le_max_right _ _, fun k ↦ ?_⟩
  have hnorm_eq : ∀ i : ι,
      ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2 =
        ‖⟪weaveFamily σ z z' i, J k⟫_𝕜‖ ^ 2 := fun i ↦ by
    rw [kreinInner_apply, hJ.inner_left]
  have hsum_k : Summable (fun i : ι ↦ ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) := by
    simp_rw [hnorm_eq]; exact hw_bessel.summable (J k)
  have hup_k : (∑' i : ι, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) ≤ β_star * ‖k‖ ^ 2 := by
    simp_rw [hnorm_eq]; exact (hw_bessel.tsum_le (J k)).trans_eq (by rw [hJ.norm_map])
  refine ⟨hsum_k, ?_, hup_k⟩
  obtain ⟨u, huK, v, hvKorth, huv_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K_σ) k
  have hk_pyth : ‖k‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v (hvKorth u huK)
    rw [← huv_eq] at hp; simpa only [sq] using hp
  have hv_map : v ∈ Z_σ.map (J : K →ₗ[𝕜] K) := by
    rw [← kreinOrthogonal_orthogonal_eq_map_J hJ Z_σ (isClosed_closedSpanOn z σ)]
    exact hvKorth
  obtain ⟨w₀, hw₀Z, hw₀_eq⟩ := Submodule.mem_map.mp hv_map
  have hw₀J : J w₀ = v := hw₀_eq
  have hw₀_norm : ‖w₀‖ = ‖v‖ := by rw [← hw₀J, hJ.norm_map]
  let w : Z_σ := ⟨w₀, hw₀Z⟩
  let u₀ : K_σ := ⟨u, huK⟩
  have hsplit :
      (∑' i : ι, ‖kreinInner J k (weaveFamily σ z z' i)‖ ^ 2) =
        (∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2) +
          (∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2) := by
    rw [← tsum_subtype_add_compl hsum_k σ]
    congr 1
    · exact tsum_congr fun i ↦ by rw [weaveFamily_apply_of_mem z z' i.2]
    · exact tsum_congr fun i ↦ by rw [weaveFamily_apply_of_notMem z z' i.2]
  have hsigma_low : α₁ * ‖v‖ ^ 2 ≤ ∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2 := by
    have hu_orth : ∀ i ∈ σ, kreinInner J u (z i) = 0 :=
      (mem_kreinOrthogonal_closedSpanOn_iff hJ z σ u).mp huK
    have hterm : ∀ i : ↑σ,
        ‖kreinInner J k (z i)‖ ^ 2 =
          ‖⟪(⟨z i, mem_closedSpanOn_of_mem i.2⟩ : Z_σ), w⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [huv_eq, kreinInner_add_left, hu_orth i i.2, zero_add, ← hw₀J, hJ.kreinInner_J_left]
      rfl
    simp_rw [hterm]
    simpa [w, hw₀_norm] using (hZσ_frame w).2.1
  by_cases hcase : δ * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2
  · have hk_le : ‖k‖ ^ 2 ≤ ((1 + δ) / δ) * ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      nlinarith [hk_pyth, hcase]
    have hlow1 : (α₁ * δ / (1 + δ)) * ‖k‖ ^ 2 ≤ ∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2 := by
      calc (α₁ * δ / (1 + δ)) * ‖k‖ ^ 2
          ≤ (α₁ * δ / (1 + δ)) * (((1 + δ) / δ) * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hk_le (by positivity)
        _ = α₁ * ‖v‖ ^ 2 := by field_simp
        _ ≤ ∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2 := hsigma_low
    have hnonneg_c : 0 ≤ ∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (hlow1.trans (le_add_of_nonneg_right hnonneg_c))
  · push Not at hcase
    have hu_sum_low : α₂ * ‖u‖ ^ 2 ≤ ∑' i : ↑σᶜ, ‖kreinInner J u (z' i)‖ ^ 2 := by
      have hterm : ∀ i : ↑σᶜ,
          ‖kreinInner J u (z' i)‖ ^ 2 =
            ‖⟪K_σ.orthogonalProjectionOnto (J (z' i)), u₀⟫_𝕜‖ ^ 2 := fun i ↦ by
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, kreinInner_apply]
      simp_rw [hterm]
      simpa [u₀] using (hKσ_frame u₀).2.1
    have hv_sum_all : Summable (fun i : ι ↦ ‖kreinInner J v (z' i)‖ ^ 2) := by
      have h1 : ∀ i : ι, ‖kreinInner J v (z' i)‖ ^ 2 = ‖⟪z' i, J v⟫_𝕜‖ ^ 2 := fun i ↦ by
        rw [kreinInner_apply, hJ.inner_left]
      simp_rw [h1]; exact hz'.summable (J v)
    have hv_sum_up : (∑' i : ↑σᶜ, ‖kreinInner J v (z' i)‖ ^ 2) ≤ B₂ * ‖v‖ ^ 2 := by
      have h1 : ∀ i : ι, ‖kreinInner J v (z' i)‖ ^ 2 = ‖⟪z' i, J v⟫_𝕜‖ ^ 2 := fun i ↦ by
        rw [kreinInner_apply, hJ.inner_left]
      calc (∑' i : ↑σᶜ, ‖kreinInner J v (z' i)‖ ^ 2)
          ≤ ∑' i : ι, ‖kreinInner J v (z' i)‖ ^ 2 :=
              tsum_subtype_le_of_nonneg hv_sum_all (fun _ ↦ sq_nonneg _) σᶜ
        _ = ∑' i : ι, ‖⟪z' i, J v⟫_𝕜‖ ^ 2 := tsum_congr h1
        _ ≤ B₂ * ‖J v‖ ^ 2 := hz'.tsum_le (J v)
        _ = B₂ * ‖v‖ ^ 2 := by rw [hJ.norm_map]
    have hu_sum_sub : Summable (fun i : ↑σᶜ ↦ ‖kreinInner J u (z' i)‖ ^ 2) := by
      have h1 : ∀ i : ι, ‖kreinInner J u (z' i)‖ ^ 2 = ‖⟪z' i, J u⟫_𝕜‖ ^ 2 := fun i ↦ by
        rw [kreinInner_apply, hJ.inner_left]
      have hs : Summable (fun i : ι ↦ ‖kreinInner J u (z' i)‖ ^ 2) := by
        simp_rw [h1]; exact hz'.summable (J u)
      exact summable_subtype_of_summable hs σᶜ
    have hv_sum_sub : Summable (fun i : ↑σᶜ ↦ ‖kreinInner J v (z' i)‖ ^ 2) :=
      summable_subtype_of_summable hv_sum_all σᶜ
    have hk_sum_sub : Summable (fun i : ↑σᶜ ↦ ‖kreinInner J k (z' i)‖ ^ 2) := by
      have hs := summable_subtype_of_summable hsum_k σᶜ
      exact hs.congr fun i ↦ by rw [weaveFamily_apply_of_notMem z z' i.2]
    have hpt_mink : ∀ i : ↑σᶜ,
        ‖kreinInner J u (z' i)‖ ^ 2 ≤
          2 * ‖kreinInner J k (z' i)‖ ^ 2 + 2 * ‖kreinInner J v (z' i)‖ ^ 2 := fun i ↦ by
      have heq : kreinInner J u (z' i) = kreinInner J k (z' i) - kreinInner J v (z' i) := by
        rw [huv_eq, kreinInner_add_left]; ring
      rw [heq]
      have hn : ‖kreinInner J k (z' i) - kreinInner J v (z' i)‖ ≤
          ‖kreinInner J k (z' i)‖ + ‖kreinInner J v (z' i)‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖kreinInner J k (z' i)‖ - ‖kreinInner J v (z' i)‖),
        norm_nonneg (kreinInner J k (z' i) - kreinInner J v (z' i))]
    have htsum_mink :
        (∑' i : ↑σᶜ, ‖kreinInner J u (z' i)‖ ^ 2) ≤
          2 * (∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2) +
            2 * (∑' i : ↑σᶜ, ‖kreinInner J v (z' i)‖ ^ 2) := by
      have h1 := hu_sum_sub.tsum_le_tsum hpt_mink
        ((hk_sum_sub.mul_left 2).add (hv_sum_sub.mul_left 2))
      rwa [(hk_sum_sub.mul_left 2).tsum_add (hv_sum_sub.mul_left 2),
        tsum_mul_left, tsum_mul_left] at h1
    have hB₂v : B₂ * ‖v‖ ^ 2 ≤ (α₂ / 4) * ‖u‖ ^ 2 := by
      have h1 : B₂ * ‖v‖ ^ 2 ≤ B₂ * (δ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hcase.le hB₂
      have h2 : B₂ * δ ≤ α₂ / 4 := by
        simp only [δ]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hα₂, hB₂]
      nlinarith [sq_nonneg ‖u‖]
    have hcomp_low : (α₂ / 4) * ‖u‖ ^ 2 ≤ ∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2 := by
      linarith [hu_sum_low, hv_sum_up, htsum_mink, hB₂v]
    have hk_le_u : ‖k‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 := by nlinarith [hk_pyth, hcase]
    have hlow2 : (α₂ / (4 * (1 + δ))) * ‖k‖ ^ 2 ≤ ∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2 := by
      calc (α₂ / (4 * (1 + δ))) * ‖k‖ ^ 2
          ≤ (α₂ / (4 * (1 + δ))) * ((1 + δ) * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hk_le_u (by positivity)
        _ = (α₂ / 4) * ‖u‖ ^ 2 := by field_simp
        _ ≤ ∑' i : ↑σᶜ, ‖kreinInner J k (z' i)‖ ^ 2 := hcomp_low
    have hnonneg_s : 0 ≤ ∑' i : ↑σ, ‖kreinInner J k (z i)‖ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (hlow2.trans (le_add_of_nonneg_left hnonneg_s))

/-- First family `[(1, 0), (0, 1)]` in `EuclideanSpace ℂ (Fin 2)` for the Theorem 2.11
projection-restriction counterexample. -/
def thm211CounterZ : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]

/-- Second family `[(1, 0), (1, 1)]` in `EuclideanSpace ℂ (Fin 2)` for the Theorem 2.11
projection-restriction counterexample. -/
def thm211CounterZ' : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 1]

/-- **Theorem 2.11 (Counterexample to `P|_{Z_{σᶜ}}` projection claim)**: on
`EuclideanSpace ℂ (Fin 2)` with `kreinDiagFinTwoComplex`, `thm211CounterZ = [(1, 0), (0, 1)]` and
`thm211CounterZ' = [(1, 0), (1, 1)]` form Krein weaving frames, yet at `σ = {0}`,
`P (z' 1) = (0, 1) ∉ closedSpanOn ℂ thm211CounterZ' σᶜ = span{(1, 1)}`. -/
theorem theorem_2_11_counterexample_proj_restriction :
    AreKreinWeavingFrames kreinDiagFinTwoComplex thm211CounterZ thm211CounterZ' ∧
      let σ : Set (Fin 2) := {0}
      let Z_σ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := closedSpanOn ℂ thm211CounterZ σ
      let K_σ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
        kreinOrthogonal kreinDiagFinTwoComplex Z_σ
      have : K_σ.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _ K_σ
          (isClosed_kreinOrthogonal isFundamentalSymmetry_kreinDiagFinTwoComplex
            Z_σ).completeSpace_coe
      (K_σ.orthogonalProjectionOnto (thm211CounterZ' 1) : EuclideanSpace ℂ (Fin 2)) ∉
        closedSpanOn ℂ thm211CounterZ' σᶜ := by
  refine ⟨?_, ?_⟩
  · rw [IsFundamentalSymmetry.areKreinWeavingFrames_iff_areHilbertWeavingFrames
      isFundamentalSymmetry_kreinDiagFinTwoComplex]
    refine ⟨1 / 3, 3, by norm_num, by norm_num, fun σ ↦ ?_⟩
    rw [isHilbertFrame_iff]
    refine ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ⟪weaveFamily σ thm211CounterZ thm211CounterZ' 0, x⟫_ℂ = x 0 := by
      by_cases h : (0 : Fin 2) ∈ σ <;>
        simp [h, thm211CounterZ, thm211CounterZ', PiLp.inner_apply, Fin.sum_univ_two]
    rw [h0]
    by_cases h1 : (1 : Fin 2) ∈ σ
    · have hw1 : ⟪weaveFamily σ thm211CounterZ thm211CounterZ' 1, x⟫_ℂ = x 1 := by
        simp [h1, thm211CounterZ, PiLp.inner_apply, Fin.sum_univ_two]
      rw [hw1]
      constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    · have hw1 : ⟪weaveFamily σ thm211CounterZ thm211CounterZ' 1, x⟫_ℂ = x 0 + x 1 := by
        simp [h1, thm211CounterZ', PiLp.inner_apply, Fin.sum_univ_two]
      rw [hw1]
      have htri1 : ‖x 0 + x 1‖ ^ 2 ≤ 2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
        have hn := norm_add_le (x 0) (x 1)
        nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖), norm_nonneg (x 0 + x 1)]
      have htri2 : ‖x 1‖ ^ 2 ≤ 2 * (‖x 0 + x 1‖ ^ 2 + ‖x 0‖ ^ 2) := by
        have hn : ‖x 1‖ ≤ ‖x 0 + x 1‖ + ‖x 0‖ := by
          simpa using norm_sub_le (x 0 + x 1) (x 0)
        nlinarith [sq_nonneg (‖x 0 + x 1‖ - ‖x 0‖), norm_nonneg (x 1)]
      change (1 / 3 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ ‖x 0‖ ^ 2 + ‖x 0 + x 1‖ ^ 2 ∧
        ‖x 0‖ ^ 2 + ‖x 0 + x 1‖ ^ 2 ≤ 3 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
      constructor <;> linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 0 + x 1‖]
  · intro σ Z_σ K_σ _ hmem
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁_in : e₁ ∈ K_σ := by
      change e₁ ∈ kreinOrthogonal kreinDiagFinTwoComplex (closedSpanOn ℂ thm211CounterZ σ)
      rw [mem_kreinOrthogonal_closedSpanOn_iff isFundamentalSymmetry_kreinDiagFinTwoComplex]
      intro i hi
      have hi0 : i = 0 := by simpa [σ] using hi
      subst hi0
      simp [e₁, thm211CounterZ, kreinInner_apply, PiLp.inner_apply]
    have hdiff_orth : thm211CounterZ' 1 - e₁ ∈ K_σᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u huK
      have hu0 : u 0 = 0 := by
        have horth := (mem_kreinOrthogonal_closedSpanOn_iff
          isFundamentalSymmetry_kreinDiagFinTwoComplex thm211CounterZ σ u).mp huK 0
          (by simp [σ])
        simpa [thm211CounterZ, kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_two] using horth
      simp [e₁, thm211CounterZ', PiLp.inner_apply, Fin.sum_univ_two, hu0]
    have hproj :
        (K_σ.orthogonalProjectionOnto (thm211CounterZ' 1) : EuclideanSpace ℂ (Fin 2)) = e₁ := by
      have hdecomp : thm211CounterZ' 1 = e₁ + (thm211CounterZ' 1 - e₁) := (add_sub_cancel _ _).symm
      have h1 : K_σ.orthogonalProjectionOnto (thm211CounterZ' 1) = ⟨e₁, he₁_in⟩ := by
        rw [hdecomp, map_add, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hdiff_orth,
          add_zero]
        exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e₁, he₁_in⟩
      exact congrArg Subtype.val h1
    rw [hproj] at hmem
    have hcl_eq : closedSpanOn ℂ thm211CounterZ' σᶜ = Submodule.span ℂ {thm211CounterZ' 1} := by
      have himg : thm211CounterZ' '' σᶜ = {thm211CounterZ' 1} := by
        ext y; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, σ]
        exact ⟨fun ⟨i, hi, hy⟩ ↦ by fin_cases i <;> simp_all,
          fun hy ↦ ⟨1, by simp, hy.symm⟩⟩
      simp only [closedSpanOn, himg]
      exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
    rw [hcl_eq, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c * 1 = 0 := by
      simpa [e₁, thm211CounterZ'] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc
    have hc1 : c * 1 = 1 := by
      simpa [e₁, thm211CounterZ'] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
    rw [mul_one] at hc0 hc1
    exact one_ne_zero (hc1.symm.trans hc0)
end Theorem211

/-! ### Definition 2.12 and Remark 2.13: $J$-frames and positive/negative synthesis ranges -/
section Def212AndRem213

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Range `R(T_z P_+)` of the synthesis operator of a Bessel family `z` restricted to the
nonnegative index set `kreinPosSet J z` (Remark 2.13). -/
def posSynthesisRange (J : K →L[𝕜] K) {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) : Submodule 𝕜 K :=
  LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinPosSet J z))) :
    lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)

/-- Range `R(T_z P_-)` of the synthesis operator of a Bessel family `z` restricted to the
negative index set `kreinNegSet J z` (Remark 2.13). -/
def negSynthesisRange (J : K →L[𝕜] K) {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) : Submodule 𝕜 K :=
  LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 (kreinNegSet J z))) :
    lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)

/-- **Definition 2.12**: characterization of `$J$-frames` in terms of `posSynthesisRange` and
`negSynthesisRange`. -/
theorem isJFrame_iff {J : K →L[𝕜] K} {z : ι → K} :
    IsJFrame J z ↔
      ∃ (B : ℝ) (hz : IsBesselFamily 𝕜 z B),
        IsMaxUniformlyKreinPos J (posSynthesisRange J hz) ∧
        IsMaxUniformlyKreinNeg J (negSynthesisRange J hz) :=
  InnerProductSpace.isJFrame_iff

private lemma span_le_range_synthesis_indicator {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) (S : Set ι) :
    Submodule.span 𝕜 (z '' S) ≤
      LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) := by
  classical
  rw [Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨lp.single 2 i (1 : 𝕜), ?_⟩
  change hz.synthesisCLM (lpIndicatorProj 𝕜 S (lp.single 2 i (1 : 𝕜))) = z i
  rw [lpIndicatorProj_single_of_mem 𝕜 hi (1 : 𝕜), hz.synthesisCLM_single, one_smul]

private lemma topClosure_range_synthesis_indicator {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) (S : Set ι) :
    (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
      lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)).topologicalClosure = closedSpanOn 𝕜 z S := by
  apply le_antisymm
  · refine (LinearMap.range ((hz.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
      lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)).topologicalClosure_minimal ?_
      (isClosed_closedSpanOn z S)
    rintro _ ⟨c, rfl⟩
    change hz.synthesisCLM (lpIndicatorProj 𝕜 S c) ∈ closedSpanOn 𝕜 z S
    have hsum := hz.hasSum_synthesisCLM (lpIndicatorProj 𝕜 S c)
    refine (isClosed_closedSpanOn z S).mem_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · exact Submodule.smul_mem _ _ (mem_closedSpanOn_of_mem hi)
    · simp [lpIndicatorProj_apply_of_notMem 𝕜 c hi]
  · exact Submodule.topologicalClosure_mono (span_le_range_synthesis_indicator hz S)

/-- **Remark 2.13 (Positive component)**: `span {z_i | i ∈ σ_+} ≤ R(T_z P_+)` and
`closure R(T_z P_+) = closedSpanOn 𝕜 z (kreinPosSet J z)`. -/
theorem remark_2_13_span_le_pos (J : K →L[𝕜] K) {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) :
    Submodule.span 𝕜 (z '' kreinPosSet J z) ≤ posSynthesisRange J hz ∧
      (posSynthesisRange J hz).topologicalClosure = closedSpanOn 𝕜 z (kreinPosSet J z) :=
  ⟨span_le_range_synthesis_indicator hz (kreinPosSet J z),
    topClosure_range_synthesis_indicator hz (kreinPosSet J z)⟩

/-- **Remark 2.13 (Negative component)**: `span {z_i | i ∈ σ_-} ≤ R(T_z P_-)` and
`closure R(T_z P_-) = closedSpanOn 𝕜 z (kreinNegSet J z)`. -/
theorem remark_2_13_span_le_neg (J : K →L[𝕜] K) {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) :
    Submodule.span 𝕜 (z '' kreinNegSet J z) ≤ negSynthesisRange J hz ∧
      (negSynthesisRange J hz).topologicalClosure = closedSpanOn 𝕜 z (kreinNegSet J z) :=
  ⟨span_le_range_synthesis_indicator hz (kreinNegSet J z),
    topClosure_range_synthesis_indicator hz (kreinNegSet J z)⟩

/-- **Remark 2.13 (Synthesis range sum)**: `R(T_z) = R(T_z P_+) ⊔ R(T_z P_-)`. -/
theorem remark_2_13_range_synthesis_eq_sup (J : K →L[𝕜] K) {z : ι → K} {B : ℝ}
    (hz : IsBesselFamily 𝕜 z B) :
    LinearMap.range (hz.synthesisCLM : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) =
      posSynthesisRange J hz ⊔ negSynthesisRange J hz := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    have hsplit := DFunLike.congr_fun (lpIndicatorProj_add_compl 𝕜 (kreinPosSet J z)) c
    rw [add_apply, id_apply, compl_kreinPosSet] at hsplit
    have hvec : hz.synthesisCLM c =
        hz.synthesisCLM (lpIndicatorProj 𝕜 (kreinPosSet J z) c) +
          hz.synthesisCLM (lpIndicatorProj 𝕜 (kreinNegSet J z) c) := by
      rw [← map_add, hsplit]
    change hz.synthesisCLM c ∈ posSynthesisRange J hz ⊔ negSynthesisRange J hz
    rw [hvec]
    exact Submodule.add_mem_sup ⟨c, rfl⟩ ⟨c, rfl⟩
  · refine sup_le ?_ ?_
    · rintro _ ⟨c, rfl⟩; exact ⟨lpIndicatorProj 𝕜 (kreinPosSet J z) c, rfl⟩
    · rintro _ ⟨c, rfl⟩; exact ⟨lpIndicatorProj 𝕜 (kreinNegSet J z) c, rfl⟩
end Def212AndRem213

/-! ### Definition 2.14, Example 2.15, and Example 2.16: $J$-weaving frames -/
section Def214AndExamples

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- **Definition 2.14**: characterization of `$J$-weaving frames`. -/
theorem areJWeavingFrames_iff {J : K →L[𝕜] K} {z z' : ι → K} :
    AreJWeavingFrames J z z' ↔ ∀ σ : Set ι, IsJFrame J (weaveFamily σ z z') :=
  InnerProductSpace.areJWeavingFrames_iff

/-- **Definition 2.14 (Subspace decomposition)**: if `z` and `z'` are `$J$-weaving frames` for
`(K, J)`, then for every `σ : Set ι` with `w := weaveFamily σ z z'`,
`closedSpanOn 𝕜 w (kreinPosSet J w) ⊔ closedSpanOn 𝕜 w (kreinNegSet J w) = ⊤`. -/
theorem areJWeavingFrames_sup_eq_top {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} (hw : AreJWeavingFrames J z z') (σ : Set ι) :
    let w := weaveFamily σ z z'
    closedSpanOn 𝕜 w (kreinPosSet J w) ⊔ closedSpanOn 𝕜 w (kreinNegSet J w) = ⊤ := by
  intro w
  obtain ⟨B, hwB, hpos, hneg⟩ := isJFrame_iff.mp (hw σ)
  have hpos_eq : closedSpanOn 𝕜 w (kreinPosSet J w) = posSynthesisRange J hwB := by
    rw [← (remark_2_13_span_le_pos J hwB).2]
    exact hpos.isClosed.submodule_topologicalClosure_eq
  have hneg_eq : closedSpanOn 𝕜 w (kreinNegSet J w) = negSynthesisRange J hwB := by
    rw [← (remark_2_13_span_le_neg J hwB).2]
    exact hneg.isClosed.submodule_topologicalClosure_eq
  rw [hpos_eq, hneg_eq]
  exact hJ.sup_eq_top_of_isMaxUniformlyKreinPos_isMaxUniformlyKreinNeg hpos hneg

/-- First frame of Example 2.15 in `(EuclideanSpace ℝ (Fin 3), kreinDiagFinThreeReal)`, obtained
from the paper's `diag(1, -1, 1)` vectors via the signature-preserving coordinate swap
`(x₁, x₂, x₃) ↦ (x₁, x₃, x₂)`. -/
def ex215Z : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![100 / 216, 0, 0]
  | 1 => WithLp.toLp 2 ![0, 200 / 217, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 100 / 218]

/-- Second frame of Example 2.15 in `(EuclideanSpace ℝ (Fin 3), kreinDiagFinThreeReal)`. -/
def ex215Z' : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![100 / √2, 101 / √2, 0]
  | 1 => WithLp.toLp 2 ![102 / √3, 103 / √2, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 100 / 219]

/-- **Example 2.15**: `ex215Z` and `ex215Z'` are `$J$-weaving frames` for
`(EuclideanSpace ℝ (Fin 3), kreinDiagFinThreeReal)`. -/
theorem example_2_15 :
    AreJWeavingFrames kreinDiagFinThreeReal ex215Z ex215Z' := by
  intro σ
  let w := weaveFamily σ ex215Z ex215Z'
  have hw0_pos : 0 < (w 0) 0 ^ 2 + (w 0) 1 ^ 2 ∧ (w 0) 2 = 0 := by
    by_cases h0 : (0 : Fin 3) ∈ σ
    · simp only [w, weaveFamily_apply_of_mem _ _ h0, ex215Z, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by norm_num, rfl⟩
    · simp only [w, weaveFamily_apply_of_notMem _ _ h0, ex215Z', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by positivity, rfl⟩
  have hw1_pos : 0 < (w 1) 0 ^ 2 + (w 1) 1 ^ 2 ∧ (w 1) 2 = 0 := by
    by_cases h1 : (1 : Fin 3) ∈ σ
    · simp only [w, weaveFamily_apply_of_mem _ _ h1, ex215Z, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by norm_num, rfl⟩
    · simp only [w, weaveFamily_apply_of_notMem _ _ h1, ex215Z', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by positivity, rfl⟩
  have hw2_coord : (w 2) 0 = 0 ∧ (w 2) 1 = 0 ∧ 0 < (w 2) 2 := by
    by_cases h2 : (2 : Fin 3) ∈ σ
    · simp only [w, weaveFamily_apply_of_mem _ _ h2, ex215Z, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨trivial, trivial, by norm_num⟩
    · simp only [w, weaveFamily_apply_of_notMem _ _ h2, ex215Z', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨trivial, trivial, by norm_num⟩
  have hdet_ne : (w 0) 0 * (w 1) 1 - (w 0) 1 * (w 1) 0 ≠ 0 := by
    by_cases h0 : (0 : Fin 3) ∈ σ <;> by_cases h1 : (1 : Fin 3) ∈ σ
    · simp only [w, weaveFamily_apply_of_mem _ _ h0, weaveFamily_apply_of_mem _ _ h1, ex215Z,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [w, weaveFamily_apply_of_mem _ _ h0, weaveFamily_apply_of_notMem _ _ h1, ex215Z,
        ex215Z', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero]
      exact mul_ne_zero (by norm_num)
        (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne')
    · simp only [w, weaveFamily_apply_of_notMem _ _ h0, weaveFamily_apply_of_mem _ _ h1, ex215Z,
        ex215Z', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      exact mul_ne_zero
        (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne') (by norm_num)
    · simp only [w, weaveFamily_apply_of_notMem _ _ h0, weaveFamily_apply_of_notMem _ _ h1,
        ex215Z', Matrix.cons_val_zero, Matrix.cons_val_one]
      intro heq
      have h1' : (100 / √2) * (103 / √2) = (101 / √2) * (102 / √3) := sub_eq_zero.mp heq
      have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h1'
      simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
      norm_num at hsq
  set a₀ : ℝ := (w 0) 0
  set b₀ : ℝ := (w 0) 1
  set a₁ : ℝ := (w 1) 0
  set b₁ : ℝ := (w 1) 1
  set d₂ : ℝ := (w 2) 2
  set Δ : ℝ := a₀ * b₁ - b₀ * a₁
  have hΔ : Δ ≠ 0 := hdet_ne
  let B : ℝ := ∑ i : Fin 3, ‖w i‖ ^ 2
  have hB_pos : 0 < B := by
    have h2pos : 0 < ‖w 2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hd : 0 < ‖d₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw2_coord.2.2.ne')
      nlinarith [sq_nonneg ‖(w 2) 0‖, sq_nonneg ‖(w 2) 1‖]
    have hle : ‖w 2‖ ^ 2 ≤ B :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i‖) (Finset.mem_univ (2 : Fin 3))
    linarith
  let M : ℝ := 2 * (a₀ ^ 2 + b₀ ^ 2 + a₁ ^ 2 + b₁ ^ 2) / Δ ^ 2 + 1 / d₂ ^ 2 + 1
  have hM_pos : 0 < M := by positivity [hw2_coord.2.2]
  have hf_hilb : IsHilbertFrame ℝ w M⁻¹ (max B M⁻¹) := by
    rw [isHilbertFrame_iff]
    refine ⟨inv_pos.mpr hM_pos, le_max_right _ _, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
    · set c₀ : ℝ := (x 0 * b₁ - x 1 * a₁) / Δ
      set c₁ : ℝ := (a₀ * x 1 - b₀ * x 0) / Δ
      set c₂ : ℝ := x 2 / d₂
      have hx_comb : c₀ • w 0 + c₁ • w 1 + c₂ • w 2 = x := by
        ext j; fin_cases j
        · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change c₀ * a₀ + c₁ * a₁ + c₂ * (w 2) 0 = x 0
          rw [hw2_coord.1, mul_zero, add_zero]
          simp only [c₀, c₁]; field_simp [hΔ]; ring
        · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change c₀ * b₀ + c₁ * b₁ + c₂ * (w 2) 1 = x 1
          rw [hw2_coord.2.1, mul_zero, add_zero]
          simp only [c₀, c₁]; field_simp [hΔ]; ring
        · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change c₀ * (w 0) 2 + c₁ * (w 1) 2 + c₂ * d₂ = x 2
          rw [hw0_pos.2, hw1_pos.2, mul_zero, mul_zero, zero_add, zero_add]
          simp only [c₂]; exact div_mul_cancel₀ _ hw2_coord.2.2.ne'
      have hc01_sq : c₀ ^ 2 + c₁ ^ 2 ≤
          (2 * (a₀ ^ 2 + b₀ ^ 2 + a₁ ^ 2 + b₁ ^ 2) / Δ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
        have hnum0 : (x 0 * b₁ - x 1 * a₁) ^ 2 ≤ 2 * (b₁ ^ 2 + a₁ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
          nlinarith [sq_nonneg (x 0 * a₁ + x 1 * b₁)]
        have hnum1 : (a₀ * x 1 - b₀ * x 0) ^ 2 ≤ 2 * (a₀ ^ 2 + b₀ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
          nlinarith [sq_nonneg (a₀ * x 0 + b₀ * x 1)]
        simp only [c₀, c₁, div_pow]
        rw [← add_div, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg Δ)
      have hc2_sq : c₂ ^ 2 ≤ (1 / d₂ ^ 2) * x 2 ^ 2 := by
        simp only [c₂, div_pow]; ring_nf; exact le_rfl
      have hc_tot : c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 ≤ M * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have hpos1 : 0 ≤ 2 * (a₀ ^ 2 + b₀ ^ 2 + a₁ ^ 2 + b₁ ^ 2) / Δ ^ 2 := by positivity
        have hpos2 : 0 ≤ 1 / d₂ ^ 2 := by positivity
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have hinner_x : ‖x‖ ^ 2 = c₀ * ⟪w 0, x⟫_ℝ + c₁ * ⟪w 1, x⟫_ℝ + c₂ * ⟪w 2, x⟫_ℝ := by
        calc ‖x‖ ^ 2 = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
          _ = ⟪c₀ • w 0 + c₁ • w 1 + c₂ • w 2, x⟫_ℝ := by rw [hx_comb]
          _ = c₀ * ⟪w 0, x⟫_ℝ + c₁ * ⟪w 1, x⟫_ℝ + c₂ * ⟪w 2, x⟫_ℝ := by
              simp [inner_add_left, inner_smul_left]
      have hcs : (‖x‖ ^ 2) ^ 2 ≤
          (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) * (∑' i : Fin 3, ‖⟪w i, x⟫_ℝ‖ ^ 2) := by
        rw [hinner_x, tsum_fintype, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (c₀ * ⟪w 1, x⟫_ℝ - c₁ * ⟪w 0, x⟫_ℝ),
          sq_nonneg (c₀ * ⟪w 2, x⟫_ℝ - c₂ * ⟪w 0, x⟫_ℝ),
          sq_nonneg (c₁ * ⟪w 2, x⟫_ℝ - c₂ * ⟪w 1, x⟫_ℝ)]
      rw [inv_mul_le_iff₀ hM_pos]
      by_cases hx0 : x = 0
      · simp [hx0]
      have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      have hmul : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * (M * ∑' i : Fin 3, ‖⟪w i, x⟫_ℝ‖ ^ 2) := by
        have hnonneg_sum : 0 ≤ ∑' i : Fin 3, ‖⟪w i, x⟫_ℝ‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
        calc ‖x‖ ^ 2 * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ 2 := (sq _).symm
          _ ≤ (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) * (∑' i : Fin 3, ‖⟪w i, x⟫_ℝ‖ ^ 2) := hcs
          _ ≤ (M * ‖x‖ ^ 2) * (∑' i : Fin 3, ‖⟪w i, x⟫_ℝ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hc_tot hnonneg_sum
          _ = ‖x‖ ^ 2 * (M * ∑' i : Fin 3, ‖⟪w i, x⟫_ℝ‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left hmul hx_pos
    · rw [tsum_fintype]
      calc ∑ i : Fin 3, ‖⟪w i, x⟫_ℝ‖ ^ 2
          ≤ ∑ i : Fin 3, ‖w i‖ ^ 2 * ‖x‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ by
                calc ‖⟪w i, x⟫_ℝ‖ ^ 2 ≤ (‖w i‖ * ‖x‖) ^ 2 :=
                      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
                  _ = ‖w i‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
        _ = B * ‖x‖ ^ 2 := by rw [← Finset.sum_mul]
        _ ≤ max B M⁻¹ * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hfk :=
    isFundamentalSymmetry_kreinDiagFinThreeReal.isKreinFrame_iff_isHilbertFrame.mpr hf_hilb
  refine isFundamentalSymmetry_kreinDiagFinThreeReal.isJFrame_of_isKreinFrame_of_mem_range_proj
    hfk (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · refine ⟨w i, ?_⟩; change kreinPosProj kreinDiagFinThreeReal (w i) = w i
    fin_cases i
    · ext j; fin_cases j <;> simp [kreinPosProj_apply, hw0_pos.2] <;> ring
    · ext j; fin_cases j <;> simp [kreinPosProj_apply, hw1_pos.2] <;> ring
    · exfalso
      rw [mem_kreinPosSet_iff, kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_three] at hi
      simp only [RCLike.re_to_real, kreinDiagFinThreeReal_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, RCLike.inner_apply, conj_trivial] at hi
      change 0 ≤ (w 2) 0 * (w 2) 0 + (w 2) 1 * (w 2) 1 + (w 2) 2 * -(w 2) 2 at hi
      nlinarith [hw2_coord.2.2]
  · refine ⟨w i, ?_⟩; change kreinNegProj kreinDiagFinThreeReal (w i) = w i
    fin_cases i
    · exfalso
      rw [mem_kreinNegSet_iff, kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_three] at hi
      simp only [RCLike.re_to_real, kreinDiagFinThreeReal_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, RCLike.inner_apply, conj_trivial] at hi
      change (w 0) 0 * (w 0) 0 + (w 0) 1 * (w 0) 1 + (w 0) 2 * -(w 0) 2 < 0 at hi
      rw [hw0_pos.2] at hi; nlinarith [hw0_pos.1]
    · exfalso
      rw [mem_kreinNegSet_iff, kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_three] at hi
      simp only [RCLike.re_to_real, kreinDiagFinThreeReal_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, RCLike.inner_apply, conj_trivial] at hi
      change (w 1) 0 * (w 1) 0 + (w 1) 1 * (w 1) 1 + (w 1) 2 * -(w 1) 2 < 0 at hi
      rw [hw1_pos.2] at hi; nlinarith [hw1_pos.1]
    · ext j; fin_cases j <;> simp [kreinNegProj_apply, hw2_coord.1, hw2_coord.2.1]; ring

/-- Signature-`(2, 1)` diagonal fundamental symmetry `diag(1, 1, -1)` on
`EuclideanSpace ℂ (Fin 3)`. -/
def kreinDiagFinThreeComplex : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, -x 2]
     map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
     map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)).mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp

@[simp] theorem kreinDiagFinThreeComplex_apply (x : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    kreinDiagFinThreeComplex x i = if i = 2 then -x 2 else x i := by
  change (WithLp.toLp 2 ![x 0, x 1, -x 2] : EuclideanSpace ℂ (Fin 3)) i = _; fin_cases i <;> rfl

/-- `kreinDiagFinThreeComplex` is a fundamental symmetry on `EuclideanSpace ℂ (Fin 3)`. -/
theorem isFundamentalSymmetry_kreinDiagFinThreeComplex :
    IsFundamentalSymmetry kreinDiagFinThreeComplex := by
  refine ⟨?_, by ext x i; fin_cases i <;> simp⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  rw [PiLp.inner_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
  change y.ofLp 0 * starRingEnd ℂ ((kreinDiagFinThreeComplex x).ofLp 0) +
      y.ofLp 1 * starRingEnd ℂ ((kreinDiagFinThreeComplex x).ofLp 1) +
      y.ofLp 2 * starRingEnd ℂ ((kreinDiagFinThreeComplex x).ofLp 2) =
    (kreinDiagFinThreeComplex y).ofLp 0 * starRingEnd ℂ (x.ofLp 0) +
      (kreinDiagFinThreeComplex y).ofLp 1 * starRingEnd ℂ (x.ofLp 1) +
      (kreinDiagFinThreeComplex y).ofLp 2 * starRingEnd ℂ (x.ofLp 2)
  have h : (kreinDiagFinThreeComplex x).ofLp 0 = x.ofLp 0 ∧
      (kreinDiagFinThreeComplex x).ofLp 1 = x.ofLp 1 ∧
      (kreinDiagFinThreeComplex x).ofLp 2 = -x.ofLp 2 ∧
      (kreinDiagFinThreeComplex y).ofLp 0 = y.ofLp 0 ∧
      (kreinDiagFinThreeComplex y).ofLp 1 = y.ofLp 1 ∧
      (kreinDiagFinThreeComplex y).ofLp 2 = -y.ofLp 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, map_neg]; ring

/-- First frame `[(3, 0, 3/√2), (0, 2/√3, 0), (0, 0, 1/√3)]` of Example 2.16 in
`EuclideanSpace ℂ (Fin 3)`. -/
def ex216Z : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => WithLp.toLp 2 ![3, 0, 3 / (√2 : ℂ)]
  | 1 => WithLp.toLp 2 ![0, 2 / (√3 : ℂ), 0]
  | 2 => WithLp.toLp 2 ![0, 0, 1 / (√3 : ℂ)]

/-- Second frame `[(1, 0, 0), (0, 3, 3/√2), (0, 0, 1)]` of Example 2.16 in
`EuclideanSpace ℂ (Fin 3)`. -/
def ex216Z' : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![0, 3, 3 / (√2 : ℂ)]
  | 2 => WithLp.toLp 2 ![0, 0, 1]

/-- **Example 2.16**: `ex216Z` and `ex216Z'` form Krein weaving frames in
`(EuclideanSpace ℂ (Fin 3), kreinDiagFinThreeComplex)`, yet fail to be `$J$-weaving frames`
(witnessed at `σ = {0}` by the nonzero neutral vector `(3, 3, 6/√2)`). -/
theorem example_2_16 :
    AreKreinWeavingFrames kreinDiagFinThreeComplex ex216Z ex216Z' ∧
      ¬ AreJWeavingFrames kreinDiagFinThreeComplex ex216Z ex216Z' := by
  refine ⟨?_, fun hJw ↦ ?_⟩
  · rw [isFundamentalSymmetry_kreinDiagFinThreeComplex
      |>.areKreinWeavingFrames_iff_areHilbertWeavingFrames]
    refine ⟨1 / 57, 41, by norm_num, by norm_num, fun σ ↦ ?_⟩
    rw [isHilbertFrame_iff]
    refine ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    let w := weaveFamily σ ex216Z ex216Z'
    have hs2 : ‖(√2 : ℂ)‖ = √2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hs3 : ‖(√3 : ℂ)‖ = √3 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
    have h2 :
        (1 / 3 : ℝ) * ‖x 2‖ ^ 2 ≤ ‖⟪w 2, x⟫_ℂ‖ ^ 2 ∧
          ‖⟪w 2, x⟫_ℂ‖ ^ 2 ≤ 1 * ‖x 2‖ ^ 2 := by
      by_cases h2mem : (2 : Fin 3) ∈ σ
      · have hw2 : ⟪w 2, x⟫_ℂ = (1 / (√3 : ℂ)) * x 2 := by
          simp [w, h2mem, ex216Z, PiLp.inner_apply, Fin.sum_univ_three]; ring
        rw [hw2, norm_mul, norm_div, norm_one, hs3, mul_pow, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        constructor <;> nlinarith [sq_nonneg ‖x 2‖]
      · have hw2 : ⟪w 2, x⟫_ℂ = x 2 := by
          simp [w, h2mem, ex216Z', PiLp.inner_apply, Fin.sum_univ_three]
        rw [hw2]
        constructor <;> nlinarith [sq_nonneg ‖x 2‖]
    have h0 :
        ‖x 0‖ ^ 2 ≤ 2 * ‖⟪w 0, x⟫_ℂ‖ ^ 2 + 9 * ‖x 2‖ ^ 2 ∧
          ‖⟪w 0, x⟫_ℂ‖ ^ 2 ≤ 18 * ‖x 0‖ ^ 2 + 9 * ‖x 2‖ ^ 2 := by
      by_cases h0mem : (0 : Fin 3) ∈ σ
      · have hw0 : ⟪w 0, x⟫_ℂ = 3 * x 0 + (3 / (√2 : ℂ)) * x 2 := by
          simp [w, h0mem, ex216Z, PiLp.inner_apply, Fin.sum_univ_three, map_ofNat, map_div₀]; ring
        rw [hw0]
        set a : ℂ := 3 * x 0
        set b : ℂ := (3 / (√2 : ℂ)) * x 2
        have ha : ‖a‖ ^ 2 = 9 * ‖x 0‖ ^ 2 := by
          simp only [a, norm_mul, RCLike.norm_ofNat, mul_pow]; ring
        have hb : ‖b‖ ^ 2 = (9 / 2) * ‖x 2‖ ^ 2 := by
          simp only [b, norm_mul, norm_div, RCLike.norm_ofNat, hs2, mul_pow, div_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        have htri1 : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
          have hn := norm_add_le a b
          nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]
        have htri2 : ‖a‖ ^ 2 ≤ 2 * (‖a + b‖ ^ 2 + ‖b‖ ^ 2) := by
          have hn : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by simpa using norm_sub_le (a + b) b
          nlinarith [sq_nonneg (‖a + b‖ - ‖b‖), norm_nonneg a]
        constructor <;> linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 2‖]
      · have hw0 : ⟪w 0, x⟫_ℂ = x 0 := by
          simp [w, h0mem, ex216Z', PiLp.inner_apply, Fin.sum_univ_three]
        rw [hw0]
        constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 2‖]
    have h1 :
        ‖x 1‖ ^ 2 ≤ 2 * ‖⟪w 1, x⟫_ℂ‖ ^ 2 + 9 * ‖x 2‖ ^ 2 ∧
          ‖⟪w 1, x⟫_ℂ‖ ^ 2 ≤ 18 * ‖x 1‖ ^ 2 + 9 * ‖x 2‖ ^ 2 := by
      by_cases h1mem : (1 : Fin 3) ∈ σ
      · have hw1 : ⟪w 1, x⟫_ℂ = (2 / (√3 : ℂ)) * x 1 := by
          simp [w, h1mem, ex216Z, PiLp.inner_apply, Fin.sum_univ_three, map_ofNat, map_div₀]
          ring
        rw [hw1, norm_mul, norm_div, RCLike.norm_ofNat, hs3, mul_pow, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        constructor <;> nlinarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
      · have hw1 : ⟪w 1, x⟫_ℂ = 3 * x 1 + (3 / (√2 : ℂ)) * x 2 := by
          simp [w, h1mem, ex216Z', PiLp.inner_apply, Fin.sum_univ_three, map_ofNat, map_div₀]
          ring
        rw [hw1]
        set a : ℂ := 3 * x 1
        set b : ℂ := (3 / (√2 : ℂ)) * x 2
        have ha : ‖a‖ ^ 2 = 9 * ‖x 1‖ ^ 2 := by
          simp only [a, norm_mul, RCLike.norm_ofNat, mul_pow]; ring
        have hb : ‖b‖ ^ 2 = (9 / 2) * ‖x 2‖ ^ 2 := by
          simp only [b, norm_mul, norm_div, RCLike.norm_ofNat, hs2, mul_pow, div_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        have htri1 : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
          have hn := norm_add_le a b
          nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]
        have htri2 : ‖a‖ ^ 2 ≤ 2 * (‖a + b‖ ^ 2 + ‖b‖ ^ 2) := by
          have hn : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by simpa using norm_sub_le (a + b) b
          nlinarith [sq_nonneg (‖a + b‖ - ‖b‖), norm_nonneg a]
        constructor <;> linarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
    rw [tsum_fintype, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    refine ⟨?_, ?_⟩
    · linarith [h0.1, h1.1, h2.1, sq_nonneg ‖⟪w 0, x⟫_ℂ‖, sq_nonneg ‖⟪w 1, x⟫_ℂ‖]
    · linarith [h0.2, h1.2, h2.2, sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
  · let σ : Set (Fin 3) := {0}
    let w := weaveFamily σ ex216Z ex216Z'
    obtain ⟨B, hwB, hpos, _⟩ := isJFrame_iff.mp (hJw σ)
    have h0_pos : (0 : Fin 3) ∈ kreinPosSet kreinDiagFinThreeComplex w := by
      rw [mem_kreinPosSet_iff, kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_three]
      have hw0 : w 0 = ex216Z 0 := weaveFamily_apply_of_mem _ _ (by simp [σ])
      have hval : RCLike.re (⟪(kreinDiagFinThreeComplex (w 0)) 0, (w 0) 0⟫_ℂ +
          ⟪(kreinDiagFinThreeComplex (w 0)) 1, (w 0) 1⟫_ℂ +
          ⟪(kreinDiagFinThreeComplex (w 0)) 2, (w 0) 2⟫_ℂ) = 9 - 9 / 2 := by
        rw [hw0]
        have hc0 : (ex216Z 0) 0 = ((3 : ℝ) : ℂ) := by simp [ex216Z]
        have hc1 : (ex216Z 0) 1 = ((0 : ℝ) : ℂ) := by simp [ex216Z]
        have hc2 : (ex216Z 0) 2 = ((3 / √2 : ℝ) : ℂ) := by simp [ex216Z]
        simp only [kreinDiagFinThreeComplex_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          hc0, hc1, hc2, RCLike.inner_apply, map_neg, mul_neg, Complex.conj_ofReal,
          ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.add_re, Complex.neg_re,
          Complex.ofReal_re]
        have hsq2 : (3 / √2) * (3 / √2) = 9 / 2 := by
          rw [← sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        linarith
      linarith
    have h1_pos : (1 : Fin 3) ∈ kreinPosSet kreinDiagFinThreeComplex w := by
      rw [mem_kreinPosSet_iff, kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_three]
      have hw1 : w 1 = ex216Z' 1 := weaveFamily_apply_of_notMem _ _ (by simp [σ])
      have hval : RCLike.re (⟪(kreinDiagFinThreeComplex (w 1)) 0, (w 1) 0⟫_ℂ +
          ⟪(kreinDiagFinThreeComplex (w 1)) 1, (w 1) 1⟫_ℂ +
          ⟪(kreinDiagFinThreeComplex (w 1)) 2, (w 1) 2⟫_ℂ) = 9 - 9 / 2 := by
        rw [hw1]
        have hc0 : (ex216Z' 1) 0 = ((0 : ℝ) : ℂ) := by simp [ex216Z']
        have hc1 : (ex216Z' 1) 1 = ((3 : ℝ) : ℂ) := by simp [ex216Z']
        have hc2 : (ex216Z' 1) 2 = ((3 / √2 : ℝ) : ℂ) := by simp [ex216Z']
        simp only [kreinDiagFinThreeComplex_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          hc0, hc1, hc2, RCLike.inner_apply, map_neg, mul_neg, Complex.conj_ofReal,
          ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.add_re, Complex.neg_re,
          Complex.ofReal_re]
        have hsq2 : (3 / √2) * (3 / √2) = 9 / 2 := by
          rw [← sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        linarith
      linarith
    let v : EuclideanSpace ℂ (Fin 3) := w 0 + w 1
    have hv_in : v ∈ posSynthesisRange kreinDiagFinThreeComplex hwB :=
      (remark_2_13_span_le_pos kreinDiagFinThreeComplex hwB).1
        (Submodule.add_mem _ (Submodule.subset_span ⟨0, h0_pos, rfl⟩)
          (Submodule.subset_span ⟨1, h1_pos, rfl⟩))
    have hv_neutral : kreinInner kreinDiagFinThreeComplex v v = 0 := by
      have hw0 : w 0 = ex216Z 0 := weaveFamily_apply_of_mem _ _ (by simp [σ])
      have hw1 : w 1 = ex216Z' 1 := weaveFamily_apply_of_notMem _ _ (by simp [σ])
      have hv0 : v 0 = 3 := by simp [v, hw0, hw1, ex216Z, ex216Z']
      have hv1 : v 1 = 3 := by simp [v, hw0, hw1, ex216Z, ex216Z']
      have hv2 : v 2 = 6 / (√2 : ℂ) := by
        simp [v, hw0, hw1, ex216Z, ex216Z']
        ring
      rw [kreinInner_apply, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [kreinDiagFinThreeComplex_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, hv0, hv1,
        hv2, RCLike.inner_apply, map_ofNat, map_neg, map_div₀, Complex.conj_ofReal]
      have hsq2 : ((√2 : ℂ)) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
      calc 3 * 3 + 3 * 3 + 6 / (√2 : ℂ) * -(6 / (√2 : ℂ))
          = 18 - 36 / ((√2 : ℂ) ^ 2) := by ring
        _ = 18 - 36 / 2 := by rw [hsq2]
        _ = 0 := by norm_num
    have hv_zero : v = 0 := hpos.1.eq_zero_of_kreinInner_self_eq_zero hv_in hv_neutral
    have hv0 : v 0 = 3 := by
      have hw0 : w 0 = ex216Z 0 := weaveFamily_apply_of_mem _ _ (by simp [σ])
      have hw1 : w 1 = ex216Z' 1 := weaveFamily_apply_of_notMem _ _ (by simp [σ])
      simp [v, hw0, hw1, ex216Z, ex216Z']
    have h0eq := congrArg (fun z : EuclideanSpace ℂ (Fin 3) ↦ z 0) hv_zero
    simp [hv0] at h0eq
end Def214AndExamples

/-! ### Proposition 2.17 and Theorem 2.18: Subspace Krein-form bounds and $J$-weaving -/
section Prop217AndThm218

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma isBesselFamily_subtype {z : ι → K} {B : ℝ} (hz : IsBesselFamily 𝕜 z B) (S : Set ι) :
    IsBesselFamily 𝕜 (fun i : ↑S ↦ z i) B := by
  rw [isBesselFamily_iff]
  refine ⟨hz.nonneg, fun x ↦ ⟨summable_subtype_of_summable (hz.summable x) S, ?_⟩⟩
  exact (tsum_subtype_le_of_nonneg (hz.summable x) (fun _ ↦ sq_nonneg _) S).trans (hz.tsum_le x)

private lemma posSubspace_frame_bounds {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {w : ι → K} {B : ℝ} (hwB : IsBesselFamily 𝕜 w B) (S : Set ι)
    (hmax : IsMaxUniformlyKreinPos J
      (LinearMap.range ((hwB.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K))) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
      ∀ k ∈ closedSpanOn 𝕜 w S,
        α * RCLike.re (kreinInner J k k) ≤ (∑' i : ↑S, ‖kreinInner J k (w i)‖ ^ 2) ∧
          (∑' i : ↑S, ‖kreinInner J k (w i)‖ ^ 2) ≤ β * RCLike.re (kreinInner J k k) := by
  let M : Submodule 𝕜 K := closedSpanOn 𝕜 w S
  have hM_eq : closedSpanOn 𝕜 w S = LinearMap.range ((hwB.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
      lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) := by
    rw [← topClosure_range_synthesis_indicator hwB S]
    exact hmax.isClosed.submodule_topologicalClosure_eq
  have hM_pos : IsUniformlyKreinPos J M :=
    show IsUniformlyKreinPos J (closedSpanOn 𝕜 w S) from hM_eq ▸ hmax.1
  obtain ⟨c, hc_pos, hc_bound⟩ := hM_pos
  have hM_comp : CompleteSpace ↥M := (isClosed_closedSpanOn w S).completeSpace_coe
  have : M.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ M hM_comp
  let wS : ↑S → K := fun i ↦ w i
  have hwS : IsBesselFamily 𝕜 wS B := isBesselFamily_subtype hwB S
  have hU_mem : ∀ d : lp (fun _ : ↑S ↦ 𝕜) 2, hwS.synthesisCLM d ∈ M := fun d ↦ by
    have hs := hwS.hasSum_synthesisCLM d
    refine (isClosed_closedSpanOn w S).mem_of_tendsto hs (Eventually.of_forall fun s ↦ ?_)
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (mem_closedSpanOn_of_mem i.2)
  let U : lp (fun _ : ↑S ↦ 𝕜) 2 →L[𝕜] M := hwS.synthesisCLM.codRestrict M hU_mem
  have hU_surj : Function.Surjective U := fun u ↦ by
    have hu_rng : (u : K) ∈ LinearMap.range ((hwB.synthesisCLM.comp (lpIndicatorProj 𝕜 S)) :
        lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) := hM_eq ▸ u.2
    obtain ⟨e, he⟩ := hu_rng
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have he_sum : Summable (fun i : ι ↦ ‖(e : ι → 𝕜) i‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp e).summable (by rw [h2]; positivity)
    have hd_mem : Memℓp (fun i : ↑S ↦ (e : ι → 𝕜) i) 2 := by
      refine memℓp_gen ?_; rw [h2]; simp_rw [Real.rpow_two]
      exact summable_subtype_of_summable he_sum S
    let d : lp (fun _ : ↑S ↦ 𝕜) 2 := ⟨fun i : ↑S ↦ (e : ι → 𝕜) i, hd_mem⟩
    refine ⟨d, Subtype.ext ?_⟩
    change hwS.synthesisCLM d = (u : K)
    rw [← he]; change hwS.synthesisCLM d = hwB.synthesisCLM (lpIndicatorProj 𝕜 S e)
    refine ext_inner_left 𝕜 fun y ↦ ?_
    have hs1 := ((innerSL 𝕜 y).hasSum (hwS.hasSum_synthesisCLM d)).tsum_eq
    have hs2 := ((innerSL 𝕜 y).hasSum (hwB.hasSum_synthesisCLM (lpIndicatorProj 𝕜 S e))).tsum_eq
    simp only [innerSL_apply_apply] at hs1 hs2
    have hd_apply : ∀ i : ↑S, d i = (lpIndicatorProj 𝕜 S e) i := fun i ↦ by
      simp [d, lpIndicatorProj_apply_of_mem 𝕜 e i.2]
    rw [← hs1, ← hs2]
    simp_rw [hd_apply]
    rw [tsum_subtype S (fun i : ι ↦ ⟪y, ((lpIndicatorProj 𝕜 S e) i) • w i⟫_𝕜)]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : i ∈ S
    · simp [hi, lpIndicatorProj_apply_of_mem 𝕜 e hi]
    · simp [hi, lpIndicatorProj_apply_of_notMem 𝕜 e hi]
  obtain ⟨a, ha_pos, ha_low⟩ := surjective_adjoint_bounded_below U hU_surj
  have hUadj_sq : ∀ u : M, ‖U.adjoint u‖ ^ 2 = ∑' i : ↑S, ‖⟪w i, (u : K)⟫_𝕜‖ ^ 2 := fun u ↦ by
    have hcoord : ∀ i : ↑S, (U.adjoint u : ↑S → 𝕜) i = ⟪w i, (u : K)⟫_𝕜 := fun i ↦ by
      classical
      have h1 : ⟪lp.single 2 i (1 : 𝕜), U.adjoint u⟫_𝕜 = (U.adjoint u : ↑S → 𝕜) i := by
        rw [lp.inner_single_left]; simp
      rw [← h1, U.adjoint_inner_right]
      change ⟪(U (lp.single 2 i (1 : 𝕜)) : K), (u : K)⟫_𝕜 = _
      have hsing : (U (lp.single 2 i (1 : 𝕜)) : K) = w i := by
        change hwS.synthesisCLM (lp.single 2 i (1 : 𝕜)) = w i
        rw [hwS.synthesisCLM_single, one_smul]
      rw [hsing]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (U.adjoint u)
    rw [h2] at hn; simp_rw [Real.rpow_two, hcoord] at hn; exact hn
  let β : ℝ := (B + 1) / c
  have hβ_pos : 0 < β := by positivity [hwB.nonneg]
  let α : ℝ := min (a * c ^ 2) β
  have hα_pos : 0 < α := lt_min (by positivity) hβ_pos
  refine ⟨α, β, hα_pos, min_le_right _ _, fun k hkM ↦ ⟨?_, ?_⟩⟩
  · let u : M := M.orthogonalProjectionOnto (J k)
    have hu_inner : ∀ i : ↑S, ⟪w i, (u : K)⟫_𝕜 = kreinInner J k (w i) := fun i ↦ by
      have h1 : ⟪(u : K), ((⟨w i, mem_closedSpanOn_of_mem i.2⟩ : M) : K)⟫_𝕜 =
          kreinInner J (w i) k :=
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
          (⟨w i, mem_closedSpanOn_of_mem i.2⟩ : M) (J k)).trans (kreinInner_apply J (w i) k)
      rw [← inner_conj_symm, h1, ← RCLike.star_def, hJ.star_kreinInner]
    have hproj_norm : c * ‖k‖ ≤ ‖u‖ := by
      by_cases hk0 : k = 0
      · simp [hk0]
      have hre : c * ‖k‖ ^ 2 ≤ RCLike.re ⟪(u : K), k⟫_𝕜 := by
        have h1 : ⟪(u : K), k⟫_𝕜 = kreinInner J k k :=
          (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
            (⟨k, hkM⟩ : M) (J k)).trans (kreinInner_apply J k k)
        rw [h1]; exact hc_bound k hkM
      have hcs : RCLike.re ⟪(u : K), k⟫_𝕜 ≤ ‖u‖ * ‖k‖ :=
        (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h1 : ‖k‖ * (c * ‖k‖) ≤ ‖k‖ * ‖u‖ := by linarith [sq ‖k‖]
      exact le_of_mul_le_mul_left h1 (norm_pos_iff.mpr hk0)
    have hre_le_norm : RCLike.re (kreinInner J k k) ≤ ‖k‖ ^ 2 :=
      (RCLike.re_le_norm _).trans (hJ.norm_kreinInner_self_le k)
    have hsum_eq : (∑' i : ↑S, ‖kreinInner J k (w i)‖ ^ 2) = ‖U.adjoint u‖ ^ 2 := by
      rw [hUadj_sq u]; exact tsum_congr fun i ↦ by rw [hu_inner i]
    calc α * RCLike.re (kreinInner J k k)
        ≤ (a * c ^ 2) * RCLike.re (kreinInner J k k) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (hc_bound k hkM |>.trans' (by positivity))
      _ ≤ (a * c ^ 2) * ‖k‖ ^ 2 := mul_le_mul_of_nonneg_left hre_le_norm (by positivity)
      _ = a * (c * ‖k‖) ^ 2 := by ring
      _ ≤ a * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hproj_norm 2) ha_pos.le
      _ ≤ ‖U.adjoint u‖ ^ 2 := ha_low u
      _ = ∑' i : ↑S, ‖kreinInner J k (w i)‖ ^ 2 := hsum_eq.symm
  · have hnorm_all : ∀ i : ι, ‖kreinInner J k (w i)‖ ^ 2 = ‖⟪w i, J k⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [kreinInner_apply, hJ.inner_left]
    have hsum_all : Summable (fun i : ι ↦ ‖kreinInner J k (w i)‖ ^ 2) := by
      simp_rw [hnorm_all]; exact hwB.summable (J k)
    calc (∑' i : ↑S, ‖kreinInner J k (w i)‖ ^ 2)
        ≤ ∑' i : ι, ‖kreinInner J k (w i)‖ ^ 2 :=
            tsum_subtype_le_of_nonneg hsum_all (fun _ ↦ sq_nonneg _) S
      _ = ∑' i : ι, ‖⟪w i, J k⟫_𝕜‖ ^ 2 := tsum_congr hnorm_all
      _ ≤ B * ‖J k‖ ^ 2 := hwB.tsum_le (J k)
      _ ≤ (B + 1) * ‖k‖ ^ 2 := by rw [hJ.norm_map]; linarith [sq_nonneg ‖k‖]
      _ = β * (c * ‖k‖ ^ 2) := by
          simp only [β]
          rw [div_mul_eq_mul_div, mul_comm (B + 1), mul_div_assoc,
            mul_div_cancel_left₀ _ hc_pos.ne', mul_comm]
      _ ≤ β * RCLike.re (kreinInner J k k) := mul_le_mul_of_nonneg_left (hc_bound k hkM) hβ_pos.le

/-- **Proposition 2.17**: if `z` and `z'` are `$J$-weaving frames` for `(K, J)`, then for every
`σ : Set ι` with `w := weaveFamily σ z z'`, there exist `β₋ ≤ α₋ < 0 < α₊ ≤ β₊` giving
two-sided Krein-form frame bounds on `closedSpanOn 𝕜 w (kreinPosSet J w)` and
`closedSpanOn 𝕜 w (kreinNegSet J w)`. -/
theorem proposition_2_17 {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} (hw : AreJWeavingFrames J z z') (σ : Set ι) :
    let w := weaveFamily σ z z'
    ∃ β_neg α_neg α_pos β_pos : ℝ,
      β_neg ≤ α_neg ∧ α_neg < 0 ∧ 0 < α_pos ∧ α_pos ≤ β_pos ∧
      (∀ k ∈ closedSpanOn 𝕜 w (kreinPosSet J w),
        α_pos * RCLike.re (kreinInner J k k) ≤
          (∑' i : ↑(kreinPosSet J w), ‖kreinInner J k (w i)‖ ^ 2) ∧
        (∑' i : ↑(kreinPosSet J w), ‖kreinInner J k (w i)‖ ^ 2) ≤
          β_pos * RCLike.re (kreinInner J k k)) ∧
      (∀ k ∈ closedSpanOn 𝕜 w (kreinNegSet J w),
        α_neg * RCLike.re (kreinInner J k k) ≤
          (∑' i : ↑(kreinNegSet J w), ‖kreinInner J k (w i)‖ ^ 2) ∧
        (∑' i : ↑(kreinNegSet J w), ‖kreinInner J k (w i)‖ ^ 2) ≤
          β_neg * RCLike.re (kreinInner J k k)) := by
  intro w
  obtain ⟨B, hwB, hpos, hneg⟩ := isJFrame_iff.mp (hw σ)
  obtain ⟨α_pos, β_pos, hα_pos, hαβ_pos, hbound_pos⟩ :=
    posSubspace_frame_bounds hJ hwB (kreinPosSet J w) hpos
  obtain ⟨a_neg, b_neg, ha_neg, hab_neg, hbound_neg⟩ :=
    posSubspace_frame_bounds hJ.neg hwB (kreinNegSet J w)
      (isMaxUniformlyKreinPos_neg_iff.mpr hneg)
  refine ⟨-b_neg, -a_neg, α_pos, β_pos, neg_le_neg hab_neg, neg_lt_zero.mpr ha_neg,
    hα_pos, hαβ_pos, hbound_pos, fun k hk ↦ ?_⟩
  have h1 := hbound_neg k hk
  simp only [kreinInner_neg_op, map_neg, norm_neg] at h1
  refine ⟨?_, ?_⟩ <;> linarith [h1.1, h1.2]

private lemma isUniformlyKreinPos_of_nondegenerate_and_frame_bound
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {w : ι → K} {B : ℝ} (hwB : IsBesselFamily 𝕜 w B) (S : Set ι)
    (hnd : IsKreinNondegenerate J (closedSpanOn 𝕜 w S))
    {α β : ℝ} (hα : 0 < α) (_hαβ : α ≤ β)
    (hbound : ∀ k ∈ closedSpanOn 𝕜 w S,
      α * RCLike.re (kreinInner J k k) ≤ (∑' i : ↑S, ‖kreinInner J k (w i)‖ ^ 2) ∧
      (∑' i : ↑S, ‖kreinInner J k (w i)‖ ^ 2) ≤ β * RCLike.re (kreinInner J k k)) :
    IsUniformlyKreinPos J (closedSpanOn 𝕜 w S) := by
  let M : Submodule 𝕜 K := closedSpanOn 𝕜 w S
  have hM_comp : CompleteSpace ↥M := (isClosed_closedSpanOn w S).completeSpace_coe
  have : M.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ M hM_comp
  let : Algebra ℝ (M →L[𝕜] M) := Algebra.compHom (M →L[𝕜] M) (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 (M →L[𝕜] M) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change (algebraMap 𝕜 (M →L[𝕜] M)) (algebraMap ℝ 𝕜 r) = _; rfl
  let G : M →L[𝕜] M := M.orthogonalProjectionOnto.comp (J.comp M.subtypeL)
  have hG_inner : ∀ x y : M, ⟪G x, y⟫_𝕜 = kreinInner J (y : K) (x : K) := fun x y ↦ by
    change ⟪M.orthogonalProjectionOnto (J (x : K)), y⟫_𝕜 = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, kreinInner_apply]
  have hG_sa : IsSelfAdjoint G := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    change ⟪G x, y⟫_𝕜 = ⟪x, G y⟫_𝕜
    rw [hG_inner x y, ← hJ.star_kreinInner, ← inner_conj_symm, hG_inner y x, RCLike.star_def]
  have hG_pos : G.IsPositive := by
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hG_sa, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hG_inner x x]
    have hup := (hbound (x : K) x.2).2
    have hnn : 0 ≤ ∑' i : ↑S, ‖kreinInner J (x : K) (w i)‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    nlinarith [hα.trans_le _hαβ]
  have hG_nonneg : 0 ≤ G := ContinuousLinearMap.nonneg_iff_isPositive.mpr hG_pos
  let R : M →L[𝕜] M := CFC.sqrt G
  have hR_sq : R.comp R = G := CFC.sqrt_mul_sqrt_self G hG_nonneg
  have hR_sa : IsSelfAdjoint R := (CFC.sqrt_nonneg G).isSelfAdjoint
  have hR_inj : ∀ x : M, R x = 0 → x = 0 := fun x hx ↦ by
    have hGx : G x = 0 := by
      have h1 := DFunLike.congr_fun hR_sq x
      rw [comp_apply, hx, map_zero] at h1; exact h1.symm
    have horth : (x : K) ∈ M ⊓ kreinOrthogonal J M := by
      refine ⟨x.2, fun y hyM ↦ ?_⟩
      have h1 := hG_inner x ⟨y, hyM⟩
      rw [hGx, inner_zero_left] at h1
      rw [← hJ.star_kreinInner, ← h1, star_zero]
    rw [hnd, Submodule.mem_bot] at horth
    exact Subtype.ext horth
  have hR_dense : Dense (LinearMap.range (R : M →ₗ[𝕜] M) : Set M) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    let clR : Submodule 𝕜 M := (LinearMap.range (R : M →ₗ[𝕜] M)).topologicalClosure
    have : clR.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace 𝕜 _ _ _ _ clR
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    intro z _
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := clR) z
    have hv_orth : ∀ x : M, ⟪R x, v⟫_𝕜 = 0 := fun x ↦
      (Submodule.mem_orthogonal _ v).mp hv (R x) (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
    have hRv : ⟪R v, R v⟫_𝕜 = 0 :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR_sa (R v) v).symm.trans
        (hv_orth (R v))
    have hv0 : v = 0 := hR_inj v (inner_self_eq_zero.mp hRv)
    rw [hv0, add_zero]; exact hu
  let B' : ℝ := B + 1
  have hB'_pos : 0 < B' := by positivity [hwB.nonneg]
  have hR_range_bound : ∀ k : M, (α / B') * ‖R k‖ ^ 2 ≤ ‖R (R k)‖ ^ 2 := fun k ↦ by
    have hRk_norm : ‖R k‖ ^ 2 = RCLike.re (kreinInner J (k : K) (k : K)) := by
      calc ‖R k‖ ^ 2 = RCLike.re ⟪R k, R k⟫_𝕜 := (inner_self_eq_norm_sq (R k)).symm
        _ = RCLike.re ⟪R (R k), k⟫_𝕜 :=
            (congrArg RCLike.re
              (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR_sa (R k) k)).symm
        _ = RCLike.re ⟪G k, k⟫_𝕜 := by rw [← comp_apply, hR_sq]
        _ = RCLike.re (kreinInner J (k : K) (k : K)) := by rw [hG_inner k k]
    have hRRk : (R (R k) : K) = (G k : K) :=
      congrArg Subtype.val (DFunLike.congr_fun hR_sq k)
    have hinner_w : ∀ i : ↑S,
        ‖kreinInner J (k : K) (w i)‖ ^ 2 = ‖⟪w i, (R (R k) : K)⟫_𝕜‖ ^ 2 := fun i ↦ by
      calc ‖kreinInner J (k : K) (w i)‖ ^ 2
          = ‖⟪(w i : K), J (k : K)⟫_𝕜‖ ^ 2 := by rw [kreinInner_apply, hJ.inner_left]
        _ = ‖⟪(⟨w i, mem_closedSpanOn_of_mem i.2⟩ : M),
              M.orthogonalProjectionOnto (J (k : K))⟫_𝕜‖ ^ 2 := by
            rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
        _ = ‖⟪w i, (R (R k) : K)⟫_𝕜‖ ^ 2 := by rw [hRRk]; rfl
    have hsum_all : Summable (fun i : ι ↦ ‖⟪w i, (R (R k) : K)⟫_𝕜‖ ^ 2) :=
      hwB.summable (R (R k) : K)
    have hsub_le : (∑' i : ↑S, ‖kreinInner J (k : K) (w i)‖ ^ 2) ≤ B' * ‖R (R k)‖ ^ 2 := by
      calc (∑' i : ↑S, ‖kreinInner J (k : K) (w i)‖ ^ 2)
          = ∑' i : ↑S, ‖⟪w i, (R (R k) : K)⟫_𝕜‖ ^ 2 := tsum_congr hinner_w
        _ ≤ ∑' i : ι, ‖⟪w i, (R (R k) : K)⟫_𝕜‖ ^ 2 :=
            tsum_subtype_le_of_nonneg hsum_all (fun _ ↦ sq_nonneg _) S
        _ ≤ B * ‖(R (R k) : K)‖ ^ 2 := hwB.tsum_le (R (R k) : K)
        _ ≤ B' * ‖R (R k)‖ ^ 2 := by
            change B * ‖R (R k)‖ ^ 2 ≤ (B + 1) * ‖R (R k)‖ ^ 2
            nlinarith [sq_nonneg ‖R (R k)‖]
    have hlow := (hbound (k : K) k.2).1
    rw [hRk_norm, div_mul_eq_mul_div, div_le_iff₀ hB'_pos]
    nlinarith [hB'_pos, hlow, hsub_le]
  have hR_all_bound : ∀ u : M, (α / B') * ‖u‖ ^ 2 ≤ ‖R u‖ ^ 2 := by
    have hcl : IsClosed {u : M | (α / B') * ‖u‖ ^ 2 ≤ ‖R u‖ ^ 2} :=
      isClosed_le (continuous_const.mul (continuous_norm.pow 2))
        ((continuous_norm.comp R.continuous).pow 2)
    have hsub : (LinearMap.range (R : M →ₗ[𝕜] M) : Set M) ⊆
        {u : M | (α / B') * ‖u‖ ^ 2 ≤ ‖R u‖ ^ 2} := by
      rintro _ ⟨k, rfl⟩; exact hR_range_bound k
    intro u
    exact (hR_dense.closure_eq ▸ hcl.closure_subset_iff.mpr hsub) (Set.mem_univ u)
  refine ⟨α / B', by positivity, fun x hxM ↦ ?_⟩
  let u : M := ⟨x, hxM⟩
  have h1 := hR_all_bound u
  have hRu_sq : ‖R u‖ ^ 2 = RCLike.re (kreinInner J x x) := by
    calc ‖R u‖ ^ 2 = RCLike.re ⟪R u, R u⟫_𝕜 := (inner_self_eq_norm_sq (R u)).symm
      _ = RCLike.re ⟪R (R u), u⟫_𝕜 :=
          (congrArg RCLike.re
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR_sa (R u) u)).symm
      _ = RCLike.re ⟪G u, u⟫_𝕜 := by rw [← comp_apply, hR_sq]
      _ = RCLike.re (kreinInner J x x) := by rw [hG_inner u u]
  rw [hRu_sq] at h1; exact h1

/-- **Theorem 2.18**: for Krein weaving frames `z` and `z'` on `(K, J)`, `AreJWeavingFrames J z z'`
is equivalent to: for every `σ : Set ι` with `w := weaveFamily σ z z'`, both
`closedSpanOn 𝕜 w (kreinPosSet J w)` and `closedSpanOn 𝕜 w (kreinNegSet J w)` are `J`-nondegenerate
and satisfy the two-sided subspace Krein-form frame bounds of Proposition 2.17. -/
theorem theorem_2_18 {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J)
    {z z' : ι → K} (hw : AreKreinWeavingFrames J z z') :
    AreJWeavingFrames J z z' ↔
      ∀ σ : Set ι,
        let w := weaveFamily σ z z'
        IsKreinNondegenerate J (closedSpanOn 𝕜 w (kreinPosSet J w)) ∧
        IsKreinNondegenerate J (closedSpanOn 𝕜 w (kreinNegSet J w)) ∧
        ∃ β_neg α_neg α_pos β_pos : ℝ,
          β_neg ≤ α_neg ∧ α_neg < 0 ∧ 0 < α_pos ∧ α_pos ≤ β_pos ∧
          (∀ k ∈ closedSpanOn 𝕜 w (kreinPosSet J w),
            α_pos * RCLike.re (kreinInner J k k) ≤
              (∑' i : ↑(kreinPosSet J w), ‖kreinInner J k (w i)‖ ^ 2) ∧
            (∑' i : ↑(kreinPosSet J w), ‖kreinInner J k (w i)‖ ^ 2) ≤
              β_pos * RCLike.re (kreinInner J k k)) ∧
          (∀ k ∈ closedSpanOn 𝕜 w (kreinNegSet J w),
            α_neg * RCLike.re (kreinInner J k k) ≤
              (∑' i : ↑(kreinNegSet J w), ‖kreinInner J k (w i)‖ ^ 2) ∧
            (∑' i : ↑(kreinNegSet J w), ‖kreinInner J k (w i)‖ ^ 2) ≤
              β_neg * RCLike.re (kreinInner J k k)) := by
  refine ⟨fun hJw σ ↦ ?_, fun hcond σ ↦ ?_⟩
  · intro w
    obtain ⟨B, hwB, hpos, hneg⟩ := isJFrame_iff.mp (hJw σ)
    have hpos_eq : closedSpanOn 𝕜 w (kreinPosSet J w) = posSynthesisRange J hwB := by
      rw [← (remark_2_13_span_le_pos J hwB).2]
      exact hpos.isClosed.submodule_topologicalClosure_eq
    have hneg_eq : closedSpanOn 𝕜 w (kreinNegSet J w) = negSynthesisRange J hwB := by
      rw [← (remark_2_13_span_le_neg J hwB).2]
      exact hneg.isClosed.submodule_topologicalClosure_eq
    refine ⟨?_, ?_, proposition_2_17 hJ hJw σ⟩
    · rw [hpos_eq]; exact hpos.1.isKreinNondegenerate
    · rw [hneg_eq]; exact hneg.1.isKreinNondegenerate
  · obtain ⟨α, β, _, _, hwf⟩ := hw
    let w := weaveFamily σ z z'
    have hf := hwf σ
    have hwB := hf.isBesselFamily hJ
    obtain ⟨hnd_pos, hnd_neg, β_neg, α_neg, α_pos, β_pos, hβα_neg, hα_neg, hα_pos, hαβ_pos,
      hbound_pos, hbound_neg⟩ := hcond σ
    let Mpos : Submodule 𝕜 K := closedSpanOn 𝕜 w (kreinPosSet J w)
    let Mneg : Submodule 𝕜 K := closedSpanOn 𝕜 w (kreinNegSet J w)
    have hMpos_upos : IsUniformlyKreinPos J Mpos :=
      isUniformlyKreinPos_of_nondegenerate_and_frame_bound hJ hwB (kreinPosSet J w)
        hnd_pos hα_pos hαβ_pos hbound_pos
    have hMneg_uneg : IsUniformlyKreinNeg J Mneg := by
      rw [← isUniformlyKreinPos_neg_iff]
      refine isUniformlyKreinPos_of_nondegenerate_and_frame_bound hJ.neg hwB (kreinNegSet J w)
        (isKreinNondegenerate_neg_iff.mpr hnd_neg) (neg_pos.mpr hα_neg) (neg_le_neg hβα_neg) ?_
      intro k hk
      simp only [kreinInner_neg_op, map_neg, norm_neg]
      have h1 := hbound_neg k hk
      refine ⟨?_, ?_⟩ <;> linarith [h1.1, h1.2]
    have hM_disj : Mpos ⊓ Mneg = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩; rw [Submodule.mem_bot]
      obtain ⟨c₁, hc₁_pos, hc₁⟩ := hMpos_upos
      obtain ⟨c₂, hc₂_pos, hc₂⟩ := hMneg_uneg
      have h1 := hc₁ x hx1
      have h2 := hc₂ x hx2
      have h0 : ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    have hsynth_top :
        LinearMap.range (hwB.synthesisCLM : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K) = ⊤ := by
      have hfh := hJ.isKreinFrame_iff_isHilbertFrame.mp hf
      rw [eq_top_iff]; intro x _
      refine ⟨hwB.analysisCLM (hfh.frameEquiv.symm x), ?_⟩
      have hframe_eq :
          (hwB.synthesisCLM : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] K)
            (hwB.analysisCLM (hfh.frameEquiv.symm x)) =
          hwB.frameCLM (hfh.frameEquiv.symm x) :=
        (hwB.frameCLM_apply (hfh.frameEquiv.symm x)).symm
      rw [hframe_eq, hfh.frameCLM_frameEquiv_symm x]
    have hrng_sup : posSynthesisRange J hwB ⊔ negSynthesisRange J hwB = ⊤ := by
      rw [← remark_2_13_range_synthesis_eq_sup, hsynth_top]
    have hpos_le : posSynthesisRange J hwB ≤ Mpos := by
      change posSynthesisRange J hwB ≤ closedSpanOn 𝕜 w (kreinPosSet J w)
      rw [← (remark_2_13_span_le_pos J hwB).2]
      exact (posSynthesisRange J hwB).le_topologicalClosure
    have hneg_le : negSynthesisRange J hwB ≤ Mneg := by
      change negSynthesisRange J hwB ≤ closedSpanOn 𝕜 w (kreinNegSet J w)
      rw [← (remark_2_13_span_le_neg J hwB).2]
      exact (negSynthesisRange J hwB).le_topologicalClosure
    have hpos_eq : posSynthesisRange J hwB = Mpos := by
      refine le_antisymm hpos_le fun x hxM ↦ ?_
      have hx_top : x ∈ posSynthesisRange J hwB ⊔ negSynthesisRange J hwB := by
        rw [hrng_sup]; exact Submodule.mem_top
      rw [Submodule.mem_sup] at hx_top
      obtain ⟨u, huP, v, hvN, huv⟩ := hx_top
      have hv_bot : v ∈ Mpos ⊓ Mneg := by
        refine ⟨?_, hneg_le hvN⟩
        have hv_sub : v = x - u := by rw [← huv]; abel
        rw [hv_sub]; exact Mpos.sub_mem hxM (hpos_le huP)
      rw [hM_disj, Submodule.mem_bot] at hv_bot
      rw [← huv, hv_bot, add_zero]; exact huP
    have hneg_eq : negSynthesisRange J hwB = Mneg := by
      refine le_antisymm hneg_le fun x hxM ↦ ?_
      have hx_top : x ∈ posSynthesisRange J hwB ⊔ negSynthesisRange J hwB := by
        rw [hrng_sup]; exact Submodule.mem_top
      rw [Submodule.mem_sup] at hx_top
      obtain ⟨u, huP, v, hvN, huv⟩ := hx_top
      have hu_bot : u ∈ Mpos ⊓ Mneg := by
        refine ⟨hpos_le huP, ?_⟩
        have hu_sub : u = x - v := by rw [← huv]; abel
        rw [hu_sub]; exact Mneg.sub_mem hxM (hneg_le hvN)
      rw [hM_disj, Submodule.mem_bot] at hu_bot
      rw [← huv, hu_bot, zero_add]; exact hvN
    have hM_sup : Mpos ⊔ Mneg = ⊤ := by rw [← hpos_eq, ← hneg_eq, hrng_sup]
    have hMpos_max : IsMaxUniformlyKreinPos J Mpos := by
      refine ⟨hMpos_upos, fun N hsub hN ↦ le_antisymm (fun y hyN ↦ ?_) hsub⟩
      obtain ⟨u, huP, v, hvN, huv⟩ := Submodule.mem_sup.mp (hM_sup ▸ Submodule.mem_top (x := y))
      have hv_in_N : v ∈ N := (show v = y - u by rw [← huv]; abel) ▸ N.sub_mem hyN (hsub huP)
      obtain ⟨cN, hcN_pos, hcN⟩ := hN; obtain ⟨c₂, hc₂_pos, hc₂⟩ := hMneg_uneg
      have h1 := hcN v hv_in_N; have h2 := hc₂ v hvN
      have hv0 : v = 0 := norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg ‖v‖]) (sq_nonneg _)))
      rw [← huv, hv0, add_zero]; exact huP
    have hMneg_max : IsMaxUniformlyKreinNeg J Mneg := by
      refine ⟨hMneg_uneg, fun N hsub hN ↦ le_antisymm (fun y hyN ↦ ?_) hsub⟩
      obtain ⟨u, huP, v, hvN, huv⟩ := Submodule.mem_sup.mp (hM_sup ▸ Submodule.mem_top (x := y))
      have hu_in_N : u ∈ N := (show u = y - v by rw [← huv]; abel) ▸ N.sub_mem hyN (hsub hvN)
      obtain ⟨cN, hcN_pos, hcN⟩ := hN; obtain ⟨c₁, hc₁_pos, hc₁⟩ := hMpos_upos
      have h1 := hcN u hu_in_N; have h2 := hc₁ u huP
      have hu0 : u = 0 := norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg ‖u‖]) (sq_nonneg _)))
      rw [← huv, hu0, zero_add]; exact hvN
    rw [isJFrame_iff]
    exact ⟨β, hwB, hpos_eq.symm ▸ hMpos_max, hneg_eq.symm ▸ hMneg_max⟩
end Prop217AndThm218
end Papers.arxiv_2502_20716
