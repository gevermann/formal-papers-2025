module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.NystromPerturbation
public import Papers.arxiv_2503_11569.DEStripVolterra
public import Papers.arxiv_2503_11569.Regularity

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Double-Exponential Riemann-Surface Regularity and Fredholm Solvability

This module formalizes the double-exponential Riemann-surface counterpart of Section 6.2
(`\label{sec:regularity}`, lines 1257–1350) of Okayama (`arXiv:2503.11569v3`) on the Banach
space `StripHCSpace d` ($\mathbf{HC}(\psi^{\mathrm{DE}}(\mathscr{D}_d))$):

1. **Compactness on `StripHCSpace d`**:
   `isCompactOperator_volterraStripCLM`, `isCompactOperator_fredholmStripCLM`, and
   `isCompactOperator_volterraStripCLM_add_fredholmStripCLM`.
2. **Identity-theorem kernel bridge and unique solvability (Theorem 6.3 on `StripHCSpace d`)**:
   `trivial_kernel_stripHCSpace_of_icc`, `oneSubVFIEStripCLE`, `oneSubVFIEStripCLEOfIcc`,
   `existsUnique_vfie_stripHCSpace`, `existsUnique_vfie_stripHCSpace_of_icc`,
   `restrictDEIccCLM_eq_unique_vfie_icc`, and `restrictDEIccCLM_oneSubVFIEStripCLEOfIcc_symm`.
3. **Endpoint-Hölder $\mathbf{M}_\alpha(\psi^{\mathrm{DE}}(\mathscr{D}_d))$ regularity
   (Theorem 6.4 on `StripHCSpace d`)**:
   `memDEMAlpha_of_vfie_strip_eq`, `existsUnique_vfie_stripDEMAlpha`, and
   `existsUnique_vfie_stripDEMAlpha_of_icc`.

## Main declarations

* `Papers.arxiv_2503_11569.isCompactOperator_volterraStripCLM`,
  `Papers.arxiv_2503_11569.isCompactOperator_fredholmStripCLM`,
  `Papers.arxiv_2503_11569.isCompactOperator_volterraStripCLM_add_fredholmStripCLM`.
* `Papers.arxiv_2503_11569.trivial_kernel_stripHCSpace_of_icc`,
  `Papers.arxiv_2503_11569.oneSubVFIEStripCLE`,
  `Papers.arxiv_2503_11569.oneSubVFIEStripCLEOfIcc`,
  `Papers.arxiv_2503_11569.existsUnique_vfie_stripHCSpace`,
  `Papers.arxiv_2503_11569.existsUnique_vfie_stripHCSpace_of_icc`,
  `Papers.arxiv_2503_11569.restrictDEIccCLM_eq_unique_vfie_icc`,
  `Papers.arxiv_2503_11569.restrictDEIccCLM_oneSubVFIEStripCLEOfIcc_symm`.
* `Papers.arxiv_2503_11569.memDEMAlpha_of_vfie_strip_eq`,
  `Papers.arxiv_2503_11569.existsUnique_vfie_stripDEMAlpha`,
  `Papers.arxiv_2503_11569.existsUnique_vfie_stripDEMAlpha_of_icc`.
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2503_11569

/-! ### 1. Compactness of `volterraStripCLM` and `fredholmStripCLM` on `StripHCSpace d` -/

private lemma equicontinuous_of_uniform_modulus_strip {α : Type*} [PseudoMetricSpace α]
    {ι : Type*} (F : ι → α → ℂ)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ x y : α, dist x y < δ → ∀ i : ι, dist (F i x) (F i y) < ε) :
    Equicontinuous F := by
  intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, h⟩ := hmod ε hε
  exact ⟨δ, hδ, fun y hy i ↦ by rw [dist_comm]; exact h y x hy i⟩

private lemma isCompactOperator_stripHCSpace_of_arzela_ascoli {d : ℝ} (hd0 : 0 < d)
    (T : StripHCSpace d →L[ℂ] StripHCSpace d)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ p₁ p₂ : StripClosure d, dist p₁ p₂ < δ →
      ∀ u : StripHCSpace d, ‖u‖ ≤ 1 →
        ‖(T u : StripClosure d →ᵇ ℂ) p₁ - (T u : StripClosure d →ᵇ ℂ) p₂‖ < ε) :
    IsCompactOperator T := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
    (zero_lt_one : (0 : ℝ) < 1)).mpr ?_
  let ι : StripHCSpace d → (StripClosure d →ᵇ ℂ) := Subtype.val
  have hι_closed : IsClosedEmbedding ι :=
    (isClosed_stripHCSubmodule d).isClosedEmbedding_subtypeVal
  have hK_img : IsCompact (closure (ι '' (⇑T '' Metric.closedBall 0 1))) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : ℂ) ‖T‖) (isCompact_closedBall 0 ‖T‖) _ ?_ ?_
    · rintro _ x ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have h1 : ‖(T u : StripClosure d →ᵇ ℂ) x‖ ≤ ‖T u‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (T u : StripClosure d →ᵇ ℂ) x
      exact h1.trans ((T.le_opNorm u).trans (by nlinarith [norm_nonneg T]))
    · refine equicontinuous_of_uniform_modulus_strip _ fun ε hε ↦ ?_
      obtain ⟨δ, hδ, h⟩ := hmod ε hε
      refine ⟨δ, hδ, fun x y hxy f ↦ ?_⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hfeq⟩ := f.2
      have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      rw [dist_eq_norm, ← hfeq]
      exact h x y hxy u hu1
  have hsub : ι '' closure (⇑T '' Metric.closedBall 0 1) ⊆
      closure (ι '' (⇑T '' Metric.closedBall 0 1)) :=
    image_closure_subset_closure_image continuous_subtype_val
  have hcl_img : IsClosed (ι '' closure (⇑T '' Metric.closedBall 0 1)) :=
    hι_closed.isClosed_iff_image_isClosed.mp isClosed_closure
  have hpre := hι_closed.isCompact_preimage (hK_img.of_isClosed_subset hcl_img hsub)
  simpa [ι, Set.preimage_image_eq _ Subtype.val_injective] using hpre

/-- Compactness of `volterraStripCLM` on `StripHCSpace d`. -/
theorem isCompactOperator_volterraStripCLM {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) :
    IsCompactOperator (volterraStripCLM hab hd0 hdπ hk₁) := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨K, hK0, hK⟩ := hk₁.exists_norm_le hd0
  obtain ⟨C_v, hCv, hnorm_v⟩ := exists_norm_stripVolterraIntegral_le hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  refine isCompactOperator_stripHCSpace_of_arzela_ascoli hd0 _ fun ε hε ↦ ?_
  let η : ℝ := ε / (2 * (C_v * (b - a) + 1))
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hk₁.continuous_uncurry) η (div_pos hε
      (by positivity))
  obtain ⟨δ₂, hδ₂, hV_δ⟩ := exists_delta_stripVolterraIntegral_sub_lt hd0 hdπ hab hK0 (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p₁ p₂ hdist u hu1 ↦ ?_⟩
  rw [volterraStripCLM_apply, volterraStripCLM_apply]
  have hG₁ : IsMemStripHC d (fun q ↦ k₁ p₁ q * (u : StripClosure d →ᵇ ℂ) q) :=
    (hk₁.isMemStripHC_right p₁).mul (isMemStripHC_coe u)
  have hG₂ : IsMemStripHC d (fun q ↦ k₁ p₂ q * (u : StripClosure d →ᵇ ℂ) q) :=
    (hk₁.isMemStripHC_right p₂).mul (isMemStripHC_coe u)
  have hdecomp : stripVolterraIntegral a b d (fun q ↦ k₁ p₁ q * (u : StripClosure d →ᵇ ℂ) q) p₁ -
      stripVolterraIntegral a b d (fun q ↦ k₁ p₂ q * (u : StripClosure d →ᵇ ℂ) q) p₂ =
      stripVolterraIntegral a b d (fun q ↦ (k₁ p₁ q - k₁ p₂ q) * (u : StripClosure d →ᵇ ℂ) q) p₁ +
        (stripVolterraIntegral a b d (fun q ↦ k₁ p₂ q * (u : StripClosure d →ᵇ ℂ) q) p₁ -
          stripVolterraIntegral a b d (fun q ↦ k₁ p₂ q * (u : StripClosure d →ᵇ ℂ) q) p₂) := by
    have hsub := stripVolterraIntegral_sub hab hd0 hdπ hG₁ hG₂ p₁
    rw [show (fun q ↦ (k₁ p₁ q - k₁ p₂ q) * (u : StripClosure d →ᵇ ℂ) q) =
        (fun q ↦ k₁ p₁ q * (u : StripClosure d →ᵇ ℂ) q) -
          (fun q ↦ k₁ p₂ q * (u : StripClosure d →ᵇ ℂ) q) from funext fun _ ↦ sub_mul _ _ _,
      hsub]
    ring
  rw [hdecomp]
  have hterm1 : ‖stripVolterraIntegral a b d
      (fun q ↦ (k₁ p₁ q - k₁ p₂ q) * (u : StripClosure d →ᵇ ℂ) q) p₁‖ < ε / 2 := by
    have hdiff_hc : IsMemStripHC d (fun q ↦ (k₁ p₁ q - k₁ p₂ q) * (u : StripClosure d →ᵇ ℂ) q) :=
      ((hk₁.isMemStripHC_right p₁).sub (hk₁.isMemStripHC_right p₂)).mul (isMemStripHC_coe u)
    have hbd_q : ∀ q, ‖(k₁ p₁ q - k₁ p₂ q) * (u : StripClosure d →ᵇ ℂ) q‖ ≤ η := fun q ↦ by
      rw [norm_mul]
      have hkd : ‖k₁ p₁ q - k₁ p₂ q‖ ≤ η := by
        rw [← dist_eq_norm]
        exact (huc_δ (by simpa [Prod.dist_eq] using hdist.trans_le (min_le_left _ _) :
          dist (p₁, q) (p₂, q) < δ₁)).le
      exact (mul_le_mul hkd (((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm q).trans hu1)
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hle := hnorm_v hab hdiff_hc (M := η) (by positivity) hbd_q p₁
    refine hle.trans_lt ?_
    calc C_v * (b - a) * η < (C_v * (b - a) + 1) * η :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε / 2 := by dsimp [η]; field_simp [show C_v * (b - a) + 1 ≠ 0 by positivity]
  have hterm2 : ‖stripVolterraIntegral a b d (fun q ↦ k₁ p₂ q * (u : StripClosure d →ᵇ ℂ) q) p₁ -
      stripVolterraIntegral a b d (fun q ↦ k₁ p₂ q * (u : StripClosure d →ᵇ ℂ) q) p₂‖ < ε / 2 :=
    hV_δ p₁ p₂ (hdist.trans_le (min_le_right _ _)) _ hG₂ fun q ↦ by
      rw [norm_mul]
      exact (mul_le_mul (hK p₂ q) (((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm q).trans hu1)
        (norm_nonneg _) hK0).trans_eq (mul_one _)
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma fredholmStripCLM_apply_eq_stripVolterraRight {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₂ : IsUniformDEKernelHC d k₂) (u : StripHCSpace d) (p : StripClosure d) :
    (fredholmStripCLM hab hd0 hdπ hk₂ u : StripClosure d →ᵇ ℂ) p =
      stripVolterraIntegral a b d (fun q ↦ k₂ p q * (u : StripClosure d →ᵇ ℂ) q) .right := by
  rw [fredholmStripCLM_apply, stripVolterraIntegral_right]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have ht : (t : ℂ) ∈ Quadrature.closedStrip d := by
    simpa [Quadrature.mem_closedStrip_iff] using hd0.le
  dsimp only; rw [stripEval_of_mem _ ht, stripEval_of_mem _ ht]

/-- Compactness of `fredholmStripCLM` on `StripHCSpace d`. -/
theorem isCompactOperator_fredholmStripCLM {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₂ : IsUniformDEKernelHC d k₂) :
    IsCompactOperator (fredholmStripCLM hab hd0 hdπ hk₂) := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨C_v, hCv, hnorm_v⟩ := exists_norm_stripVolterraIntegral_le hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  refine isCompactOperator_stripHCSpace_of_arzela_ascoli hd0 _ fun ε hε ↦ ?_
  let η : ℝ := ε / (C_v * (b - a) + 1)
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hk₂.continuous_uncurry) η (div_pos hε
      (by positivity))
  refine ⟨δ, hδ, fun p₁ p₂ hdist u hu1 ↦ ?_⟩
  rw [fredholmStripCLM_apply_eq_stripVolterraRight hab hd0 hdπ hk₂ u p₁,
    fredholmStripCLM_apply_eq_stripVolterraRight hab hd0 hdπ hk₂ u p₂,
    ← stripVolterraIntegral_sub hab hd0 hdπ
      ((hk₂.isMemStripHC_right p₁).mul (isMemStripHC_coe u))
      ((hk₂.isMemStripHC_right p₂).mul (isMemStripHC_coe u)) .right,
    ← show (fun q ↦ (k₂ p₁ q - k₂ p₂ q) * (u : StripClosure d →ᵇ ℂ) q) =
        (fun q ↦ k₂ p₁ q * (u : StripClosure d →ᵇ ℂ) q) -
          (fun q ↦ k₂ p₂ q * (u : StripClosure d →ᵇ ℂ) q) from funext fun _ ↦ sub_mul _ _ _]
  have hdiff_hc : IsMemStripHC d (fun q ↦ (k₂ p₁ q - k₂ p₂ q) * (u : StripClosure d →ᵇ ℂ) q) :=
    ((hk₂.isMemStripHC_right p₁).sub (hk₂.isMemStripHC_right p₂)).mul (isMemStripHC_coe u)
  have hbd_q : ∀ q, ‖(k₂ p₁ q - k₂ p₂ q) * (u : StripClosure d →ᵇ ℂ) q‖ ≤ η := fun q ↦ by
    rw [norm_mul]
    have hkd : ‖k₂ p₁ q - k₂ p₂ q‖ ≤ η := by
      rw [← dist_eq_norm]
      exact (huc_δ (by simpa [Prod.dist_eq] using hdist : dist (p₁, q) (p₂, q) < δ)).le
    exact (mul_le_mul hkd (((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm q).trans hu1)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hle := hnorm_v hab hdiff_hc (M := η) (by positivity) hbd_q .right
  refine hle.trans_lt ?_
  calc C_v * (b - a) * η < (C_v * (b - a) + 1) * η :=
        mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = ε := by dsimp [η]; field_simp [show C_v * (b - a) + 1 ≠ 0 by positivity]

/-- Compactness of `volterraStripCLM + fredholmStripCLM` on `StripHCSpace d`. -/
theorem isCompactOperator_volterraStripCLM_add_fredholmStripCLM {a b d : ℝ} (hab : a < b)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂) :
    IsCompactOperator (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) :=
  (isCompactOperator_volterraStripCLM hab hd0 hdπ hk₁).add
    (isCompactOperator_fredholmStripCLM hab hd0 hdπ hk₂)

/-! ### 2. Identity-Theorem Kernel Bridge and Theorem 6.3 on `StripHCSpace d` -/

/-- Triviality of the homogeneous Volterra–Fredholm kernel on `C(Set.Icc a b, ℂ)` implies
triviality of the homogeneous Volterra–Fredholm kernel on `StripHCSpace d`. -/
theorem trivial_kernel_stripHCSpace_of_icc {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0) :
    ∀ u : StripHCSpace d,
      u - (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) u = 0 → u = 0 := by
  intro u hu
  apply restrictDEIccCLM_injective hab hd0
  rw [map_zero]
  apply hinj_icc
  have h := congr_arg (restrictDEIccCLM hab hd0.le) hu
  simpa [map_sub, map_add, restrictDEIccCLM_volterraStripCLM,
    restrictDEIccCLM_fredholmStripCLM] using h

/-- Bounded inverse on `StripHCSpace d`: under triviality of the homogeneous kernel on
`StripHCSpace d`, `I - (volterraStripCLM + fredholmStripCLM)` is a continuous `ℂ`-linear
equivalence `StripHCSpace d ≃L[ℂ] StripHCSpace d`. -/
noncomputable def oneSubVFIEStripCLE {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj : ∀ u : StripHCSpace d,
      u - (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) u = 0 → u = 0) :
    StripHCSpace d ≃L[ℂ] StripHCSpace d :=
  have _ : CompleteSpace (StripHCSpace d) := completeSpace_stripHCSpace d
  ContinuousLinearMap.oneSubCLEOfCompactInjective
    (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂)
    (isCompactOperator_volterraStripCLM_add_fredholmStripCLM hab hd0 hdπ hk₁ hk₂) hinj

/-- Definitional expansion of `oneSubVFIEStripCLE`. -/
theorem oneSubVFIEStripCLE_def {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj : ∀ u : StripHCSpace d,
      u - (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) u = 0 → u = 0) :
    oneSubVFIEStripCLE hab hd0 hdπ hk₁ hk₂ hinj =
      @ContinuousLinearMap.oneSubCLEOfCompactInjective ℂ (StripHCSpace d) _ _ _
        (completeSpace_stripHCSpace d)
        (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂)
        (isCompactOperator_volterraStripCLM_add_fredholmStripCLM hab hd0 hdπ hk₁ hk₂) hinj := by
  rfl

@[simp, grind =] theorem oneSubVFIEStripCLE_apply {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj : ∀ u : StripHCSpace d,
      u - (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) u = 0 → u = 0)
    (u : StripHCSpace d) :
    oneSubVFIEStripCLE hab hd0 hdπ hk₁ hk₂ hinj u =
      u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u := by
  have _ : CompleteSpace (StripHCSpace d) := completeSpace_stripHCSpace d
  rw [oneSubVFIEStripCLE_def, ContinuousLinearMap.oneSubCLEOfCompactInjective_apply,
    add_apply, sub_sub]

@[simp, grind =] theorem oneSubVFIEStripCLE_toContinuousLinearMap {a b d : ℝ} (hab : a < b)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj : ∀ u : StripHCSpace d,
      u - (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) u = 0 → u = 0) :
    (oneSubVFIEStripCLE hab hd0 hdπ hk₁ hk₂ hinj : StripHCSpace d →L[ℂ] StripHCSpace d) =
      ContinuousLinearMap.id ℂ (StripHCSpace d) -
        (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) := by
  ext u; simp [sub_sub]

/-- Continuous `ℂ`-linear equivalence `StripHCSpace d ≃L[ℂ] StripHCSpace d` induced by
triviality of the homogeneous kernel on `C(Set.Icc a b, ℂ)`. -/
noncomputable def oneSubVFIEStripCLEOfIcc {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0) :
    StripHCSpace d ≃L[ℂ] StripHCSpace d :=
  oneSubVFIEStripCLE hab hd0 hdπ hk₁ hk₂
    (trivial_kernel_stripHCSpace_of_icc hab hd0 hdπ hk₁ hk₂ hinj_icc)

/-- Definitional expansion of `oneSubVFIEStripCLEOfIcc`. -/
theorem oneSubVFIEStripCLEOfIcc_def {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0) :
    oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj_icc =
      oneSubVFIEStripCLE hab hd0 hdπ hk₁ hk₂
        (trivial_kernel_stripHCSpace_of_icc hab hd0 hdπ hk₁ hk₂ hinj_icc) := by
  rfl

@[simp, grind =] theorem oneSubVFIEStripCLEOfIcc_apply {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0)
    (u : StripHCSpace d) :
    oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj_icc u =
      u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u := by
  simp [oneSubVFIEStripCLEOfIcc_def]

@[simp, grind =] theorem oneSubVFIEStripCLEOfIcc_toContinuousLinearMap {a b d : ℝ} (hab : a < b)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0) :
    (oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj_icc :
        StripHCSpace d →L[ℂ] StripHCSpace d) =
      ContinuousLinearMap.id ℂ (StripHCSpace d) -
        (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) := by
  simp [oneSubVFIEStripCLEOfIcc_def]

/-- Unique solvability in `StripHCSpace d`: for every `g : StripHCSpace d`, the second-kind
Volterra–Fredholm equation `u - volterraStripCLM u - fredholmStripCLM u = g` has a unique solution
`u : StripHCSpace d`. -/
theorem existsUnique_vfie_stripHCSpace {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj : ∀ u : StripHCSpace d,
      u - (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) u = 0 → u = 0)
    (g : StripHCSpace d) :
    ∃! u : StripHCSpace d,
      u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u = g := by
  have _ : CompleteSpace (StripHCSpace d) := completeSpace_stripHCSpace d
  simpa only [add_apply, sub_sub] using
    ContinuousLinearMap.existsUnique_sub_eq_of_isCompactOperator_injective
      (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂)
      (isCompactOperator_volterraStripCLM_add_fredholmStripCLM hab hd0 hdπ hk₁ hk₂) hinj g

/-- Unique solvability in `StripHCSpace d` from real-interval kernel triviality. -/
theorem existsUnique_vfie_stripHCSpace_of_icc {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0)
    (g : StripHCSpace d) :
    ∃! u : StripHCSpace d,
      u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u = g :=
  existsUnique_vfie_stripHCSpace hab hd0 hdπ hk₁ hk₂
    (trivial_kernel_stripHCSpace_of_icc hab hd0 hdπ hk₁ hk₂ hinj_icc) g

/-- Restricting any `StripHCSpace d` solution of `u - volterraStripCLM u - fredholmStripCLM u = g`
to `[a, b]` yields the unique `C(Set.Icc a b, ℂ)` solution
`(oneSubVFIECLE ...).symm (restrictDEIccCLM hab hd0.le g)`. -/
theorem restrictDEIccCLM_eq_unique_vfie_icc {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0)
    {g u : StripHCSpace d}
    (hu : u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u = g) :
    IsVFIESolutionIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
        (restrictDEKernel a b d hab hd0.le k₂)
        (hk₁.continuousOn_restrictDEKernel hab hd0.le)
        (hk₂.continuousOn_restrictDEKernel hab hd0.le)
        (restrictDEIccCLM hab hd0.le g) (restrictDEIccCLM hab hd0.le u) ∧
      restrictDEIccCLM hab hd0.le u =
        (oneSubVFIECLE hab.le (hk₁.continuousOn_restrictDEKernel hab hd0.le)
          (hk₂.continuousOn_restrictDEKernel hab hd0.le) hinj_icc).symm
          (restrictDEIccCLM hab hd0.le g) := by
  have hsol : IsVFIESolutionIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
      (restrictDEKernel a b d hab hd0.le k₂)
      (hk₁.continuousOn_restrictDEKernel hab hd0.le)
      (hk₂.continuousOn_restrictDEKernel hab hd0.le)
      (restrictDEIccCLM hab hd0.le g) (restrictDEIccCLM hab hd0.le u) := by
    rw [isVFIESolutionIcc_def]
    have h := congr_arg (restrictDEIccCLM hab hd0.le) hu
    simpa [map_sub, restrictDEIccCLM_volterraStripCLM, restrictDEIccCLM_fredholmStripCLM] using h
  refine ⟨hsol, ?_⟩
  rw [oneSubVFIECLE_def, ← ContinuousLinearMap.sub_eq_iff_eq_oneSubCLEOfCompactInjective_symm]
  exact isVFIESolutionIcc_iff.mp hsol

@[simp, grind =] theorem restrictDEIccCLM_oneSubVFIEStripCLEOfIcc_symm {a b d : ℝ} (hab : a < b)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0)
    (g : StripHCSpace d) :
    restrictDEIccCLM hab hd0.le ((oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj_icc).symm g) =
      (oneSubVFIECLE hab.le (hk₁.continuousOn_restrictDEKernel hab hd0.le)
        (hk₂.continuousOn_restrictDEKernel hab hd0.le) hinj_icc).symm
        (restrictDEIccCLM hab hd0.le g) := by
  refine (restrictDEIccCLM_eq_unique_vfie_icc hab hd0 hdπ hk₁ hk₂ hinj_icc ?_).2
  have h := (oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj_icc).apply_symm_apply g
  rwa [oneSubVFIEStripCLEOfIcc_apply] at h

/-! ### 3. Endpoint-Hölder Regularity in `M_α(ψ^DE(D_d))` (Theorem 6.4 on `StripHCSpace d`) -/

private lemma deTransform_sub_left_ge_half {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) (hre : 0 ≤ ζ.re) :
    (b - a) / 2 ≤ ‖Sinc.deTransform a b ζ - a‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have him : |ζ.im| ≤ d := Quadrature.mem_closedStrip_iff.mp hζ
  have hcos_y : 0 ≤ Real.cos ζ.im := (hcos_d.trans_le (by
    rw [← Real.cos_abs ζ.im]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, him.trans (hdπ.le.trans (by linarith [Real.pi_pos]))⟩
      ⟨hd0.le, hdπ.le.trans (by linarith [Real.pi_pos])⟩ him)).le
  set η : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ
  have hη_ne : Complex.cosh η ≠ 0 := Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ hζ
  have hid : Sinc.deTransform a b ζ - a = (((b - a) / 2 : ℝ) : ℂ) * (1 + Complex.tanh η) := by
    dsimp [η]; rw [Sinc.deTransform_def]; push_cast; ring
  have hone : 1 + Complex.tanh η = Complex.exp η / Complex.cosh η := by
    rw [Complex.tanh_eq_sinh_div_cosh, one_add_div hη_ne, Complex.cosh_add_sinh]
  have hre_sinh : (Complex.sinh ζ).re = Real.sinh ζ.re * Real.cos ζ.im := by
    rw [Complex.sinh, div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re,
      Complex.exp_re, Complex.exp_re, Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.sinh_eq]
    ring
  have hη_nn : 0 ≤ η.re := by
    dsimp [η]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_sinh]
    exact mul_nonneg (by positivity) (mul_nonneg (Real.sinh_nonneg_iff.mpr hre) hcos_y)
  have hc : ‖Complex.cosh η‖ ≤ Real.exp η.re := by
    rw [Complex.cosh, norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg zero_le_two]
    have h1 : ‖Complex.exp η‖ = Real.exp η.re := Complex.norm_exp η
    have h2 : ‖Complex.exp (-η)‖ ≤ Real.exp η.re := by
      rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (by linarith)
    linarith [norm_add_le (Complex.exp η) (Complex.exp (-η))]
  rw [hid, hone, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp]
  exact (le_mul_of_one_le_right (by positivity)
    ((one_le_div (norm_pos_iff.mpr hη_ne)).mpr hc))

private lemma right_sub_deTransform_ge_half {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) (hre : ζ.re ≤ 0) :
    (b - a) / 2 ≤ ‖(b : ℂ) - Sinc.deTransform a b ζ‖ := by
  have hneg : -ζ ∈ Quadrature.closedStrip d := by
    simpa [Quadrature.mem_closedStrip_iff] using Quadrature.mem_closedStrip_iff.mp hζ
  have hsymm : (b : ℂ) - Sinc.deTransform a b ζ = Sinc.deTransform a b (-ζ) - a := by
    rw [Sinc.deTransform_def, Sinc.deTransform_def, Complex.sinh_neg, mul_neg, Complex.tanh_neg]
    push_cast; ring
  rw [hsymm]
  exact deTransform_sub_left_ge_half hab hd0 hdπ hneg (by simpa using neg_nonneg.mpr hre)

private lemma memDEMAlpha_add {a b α d : ℝ} {u v : StripHCSpace d}
    (hu : u.MemDEMAlpha a b α) (hv : v.MemDEMAlpha a b α) : (u + v).MemDEMAlpha a b α := by
  rw [StripHCSpace.memDEMAlpha_iff_isMemDEMAlpha] at hu hv ⊢
  exact hu.add hv

private lemma memDEMAlpha_volterraStripCLM {a b α d : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ : StripClosure d → StripClosure d → ℂ} (hk₁ : IsUniformDEKernelHC d k₁)
    (hk₁_α : IsUniformLeftDEMAlpha a b α d k₁) (u : StripHCSpace d) :
    (volterraStripCLM hab hd0 hdπ hk₁ u).MemDEMAlpha a b α := by
  obtain ⟨K, hK0, hK⟩ := hk₁.exists_norm_le hd0
  obtain ⟨C₁, hC₁0, hC₁⟩ := hk₁_α.exists_nonneg_closedStrip_bound hα0.le hd0 hdπ
  obtain ⟨C_ep, hCep, hep⟩ := exists_stripVolterraIntegral_endpoint_bound hd0 hdπ
  obtain ⟨C_v, hCv, hnorm_v⟩ := exists_norm_stripVolterraIntegral_le hd0 hdπ
  obtain ⟨C_d, hCd, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  let D : ℝ := max (C_d * (b - a)) 1
  have hD : 0 < D := by positivity
  have hrpow : ∀ r : ℝ, 0 ≤ r → r ≤ D → r ≤ D ^ (1 - α) * r ^ α := fun r hr0 hrD ↦ by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · rw [Real.zero_rpow hα0.ne', mul_zero]
    · have h1 : r ^ (1 - α) ≤ D ^ (1 - α) := Real.rpow_le_rpow hr0 hrD (sub_nonneg.mpr hα1)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr0 α)
      rwa [← Real.rpow_add hrpos, sub_add_cancel, Real.rpow_one] at h2
  set V : StripHCSpace d := volterraStripCLM hab hd0 hdπ hk₁ u
  let δ₀ : ℝ := (b - a) / 2
  have hδ₀ : 0 < δ₀ := half_pos hba
  have hδ₀_rpow : 0 < δ₀ ^ α := Real.rpow_pos_of_pos hδ₀ α
  let Ca : ℝ := C_ep * K * ‖u‖ * D ^ (1 - α) + 2 * ‖V‖ / δ₀ ^ α
  let Cb : ℝ := C_v * (b - a) * (C₁ * ‖u‖) + C_ep * K * ‖u‖ * D ^ (1 - α) + 2 * ‖V‖ / δ₀ ^ α
  rw [StripHCSpace.memDEMAlpha_iff]
  refine ⟨max Ca Cb, fun ζ hζ ↦ ?_⟩
  have hζc := Quadrature.openStrip_subset_closedStrip d hζ
  obtain ⟨hde_L, hde_R, _⟩ := hdec hab hζc
  let G_ζ : StripClosure d → ℂ := fun q ↦ k₁ (.pt ⟨ζ, hζc⟩) q * (u : StripClosure d →ᵇ ℂ) q
  have hG_ζ : IsMemStripHC d G_ζ := (hk₁.isMemStripHC_right _).mul (isMemStripHC_coe u)
  have hbd_ζ : ∀ q, ‖G_ζ q‖ ≤ K * ‖u‖ := fun q ↦ by
    dsimp [G_ζ]; rw [norm_mul]
    exact mul_le_mul (hK _ q) ((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm q) (norm_nonneg _) hK0
  refine ⟨?_, ?_⟩
  · have hle_Ca : ‖stripEval (⇑(V : StripClosure d →ᵇ ℂ)) ζ - (V : StripClosure d →ᵇ ℂ) .left‖ ≤
        Ca * ‖Sinc.deTransform a b ζ - a‖ ^ α := by
      rcases le_total ζ.re 0 with hre | hre
      · rw [stripEval_of_mem _ hζc, volterraStripCLM_apply, volterraStripCLM_apply,
          stripVolterraIntegral_left, ← stripVolterraIntegral_left a b d G_ζ]
        have h1 := (hep hab hG_ζ hbd_ζ ⟨ζ, hζc⟩).1 hre
        have hrp := hrpow _ (norm_nonneg _) (hde_L.trans (le_max_left _ _))
        calc ‖stripVolterraIntegral a b d G_ζ (.pt ⟨ζ, hζc⟩) -
              stripVolterraIntegral a b d G_ζ .left‖
            ≤ C_ep * (K * ‖u‖) * ‖Sinc.deTransform a b ζ - a‖ := h1
          _ ≤ C_ep * (K * ‖u‖) * (D ^ (1 - α) * ‖Sinc.deTransform a b ζ - a‖ ^ α) :=
              mul_le_mul_of_nonneg_left hrp (by positivity)
          _ = (C_ep * K * ‖u‖ * D ^ (1 - α)) * ‖Sinc.deTransform a b ζ - a‖ ^ α := by ring
          _ ≤ Ca * ‖Sinc.deTransform a b ζ - a‖ ^ α := mul_le_mul_of_nonneg_right
              (by dsimp [Ca]; exact le_add_of_nonneg_right (by positivity))
              (Real.rpow_nonneg (norm_nonneg _) α)
      · have hge := Real.rpow_le_rpow hδ₀.le (deTransform_sub_left_ge_half hab hd0 hdπ hζc hre)
          hα0.le
        have h2V : ‖stripEval (⇑(V : StripClosure d →ᵇ ℂ)) ζ -
            (V : StripClosure d →ᵇ ℂ) .left‖ ≤ 2 * ‖V‖ := by
          have hL : ‖(V : StripClosure d →ᵇ ℂ) .left‖ ≤ ‖V‖ :=
            (V : StripClosure d →ᵇ ℂ).norm_coe_le_norm .left
          linarith [norm_sub_le (stripEval (⇑(V : StripClosure d →ᵇ ℂ)) ζ)
            ((V : StripClosure d →ᵇ ℂ) .left), norm_stripEval_le V ζ, hL]
        calc ‖stripEval (⇑(V : StripClosure d →ᵇ ℂ)) ζ - (V : StripClosure d →ᵇ ℂ) .left‖
            ≤ (2 * ‖V‖ / δ₀ ^ α) * δ₀ ^ α := by
              have hne : δ₀ ^ α ≠ 0 := hδ₀_rpow.ne'
              exact h2V.trans_eq (by field_simp [hne])
          _ ≤ (2 * ‖V‖ / δ₀ ^ α) * ‖Sinc.deTransform a b ζ - a‖ ^ α :=
              mul_le_mul_of_nonneg_left hge (by positivity)
          _ ≤ Ca * ‖Sinc.deTransform a b ζ - a‖ ^ α := mul_le_mul_of_nonneg_right
              (by dsimp [Ca]; exact le_add_of_nonneg_left (by positivity))
              (Real.rpow_nonneg (norm_nonneg _) α)
    exact hle_Ca.trans (mul_le_mul_of_nonneg_right (le_max_left Ca Cb)
      (Real.rpow_nonneg (norm_nonneg _) α))
  · have hle_Cb : ‖(V : StripClosure d →ᵇ ℂ) .right - stripEval (⇑(V : StripClosure d →ᵇ ℂ)) ζ‖ ≤
        Cb * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by
      rcases le_total 0 ζ.re with hre | hre
      · let G_R : StripClosure d → ℂ := fun q ↦ k₁ .right q * (u : StripClosure d →ᵇ ℂ) q
        have hG_R : IsMemStripHC d G_R := (hk₁.isMemStripHC_right .right).mul (isMemStripHC_coe u)
        have hsplit : (V : StripClosure d →ᵇ ℂ) .right -
              stripEval (⇑(V : StripClosure d →ᵇ ℂ)) ζ =
            stripVolterraIntegral a b d (fun q ↦ (k₁ .right q - k₁ (.pt ⟨ζ, hζc⟩) q) *
              (u : StripClosure d →ᵇ ℂ) q) .right +
              (stripVolterraIntegral a b d G_ζ .right -
                stripVolterraIntegral a b d G_ζ (.pt ⟨ζ, hζc⟩)) := by
          rw [stripEval_of_mem _ hζc, volterraStripCLM_apply, volterraStripCLM_apply,
            ← show G_R - G_ζ = fun q ↦ (k₁ .right q - k₁ (.pt ⟨ζ, hζc⟩) q) *
              (u : StripClosure d →ᵇ ℂ) q from funext fun _ ↦ by dsimp [G_R, G_ζ]; ring,
            stripVolterraIntegral_sub hab hd0 hdπ hG_R hG_ζ .right]
          dsimp [G_R, G_ζ]; ring
        have h1 : ‖stripVolterraIntegral a b d (fun q ↦ (k₁ .right q - k₁ (.pt ⟨ζ, hζc⟩) q) *
            (u : StripClosure d →ᵇ ℂ) q) .right‖ ≤
            (C_v * (b - a) * (C₁ * ‖u‖)) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by
          have hbd_diff : ∀ q, ‖(k₁ .right q - k₁ (.pt ⟨ζ, hζc⟩) q) *
              (u : StripClosure d →ᵇ ℂ) q‖ ≤
              C₁ * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α * ‖u‖ := fun q ↦ by
            rw [norm_mul]
            have hq := (hC₁ q ζ hζc).2
            rw [stripEval_of_mem _ hζc] at hq
            exact mul_le_mul hq ((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm q) (norm_nonneg _)
              (mul_nonneg hC₁0 (Real.rpow_nonneg (norm_nonneg _) α))
          exact (hnorm_v hab (((hk₁.isMemStripHC_right .right).sub
            (hk₁.isMemStripHC_right _)).mul (isMemStripHC_coe u)) (by positivity) hbd_diff
            .right).trans_eq (by ring)
        have h2 : ‖stripVolterraIntegral a b d G_ζ .right -
            stripVolterraIntegral a b d G_ζ (.pt ⟨ζ, hζc⟩)‖ ≤
            (C_ep * K * ‖u‖ * D ^ (1 - α)) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by
          have hrp := hrpow _ (norm_nonneg _) (hde_R.trans (le_max_left _ _))
          calc ‖stripVolterraIntegral a b d G_ζ .right -
                stripVolterraIntegral a b d G_ζ (.pt ⟨ζ, hζc⟩)‖
              ≤ C_ep * (K * ‖u‖) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ :=
                  (hep hab hG_ζ hbd_ζ ⟨ζ, hζc⟩).2 hre
            _ ≤ C_ep * (K * ‖u‖) * (D ^ (1 - α) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) :=
                  mul_le_mul_of_nonneg_left hrp (by positivity)
            _ = (C_ep * K * ‖u‖ * D ^ (1 - α)) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by ring
        rw [hsplit]
        calc ‖_ + _‖ ≤ (C_v * (b - a) * (C₁ * ‖u‖) + C_ep * K * ‖u‖ * D ^ (1 - α)) *
              ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by
                linarith [norm_add_le
                  (stripVolterraIntegral a b d (fun q ↦ (k₁ .right q - k₁ (.pt ⟨ζ, hζc⟩) q) *
                    (u : StripClosure d →ᵇ ℂ) q) .right)
                  (stripVolterraIntegral a b d G_ζ .right -
                    stripVolterraIntegral a b d G_ζ (.pt ⟨ζ, hζc⟩))]
          _ ≤ Cb * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := mul_le_mul_of_nonneg_right
              (by dsimp [Cb]; exact le_add_of_nonneg_right (by positivity))
              (Real.rpow_nonneg (norm_nonneg _) α)
      · have hge := Real.rpow_le_rpow hδ₀.le (right_sub_deTransform_ge_half hab hd0 hdπ hζc hre)
          hα0.le
        have h2V : ‖(V : StripClosure d →ᵇ ℂ) .right -
            stripEval (⇑(V : StripClosure d →ᵇ ℂ)) ζ‖ ≤ 2 * ‖V‖ := by
          have hR : ‖(V : StripClosure d →ᵇ ℂ) .right‖ ≤ ‖V‖ :=
            (V : StripClosure d →ᵇ ℂ).norm_coe_le_norm .right
          linarith [norm_sub_le ((V : StripClosure d →ᵇ ℂ) .right)
            (stripEval (⇑(V : StripClosure d →ᵇ ℂ)) ζ), hR, norm_stripEval_le V ζ]
        calc ‖(V : StripClosure d →ᵇ ℂ) .right - stripEval (⇑(V : StripClosure d →ᵇ ℂ)) ζ‖
            ≤ (2 * ‖V‖ / δ₀ ^ α) * δ₀ ^ α := by
              have hne : δ₀ ^ α ≠ 0 := hδ₀_rpow.ne'
              exact h2V.trans_eq (by field_simp [hne])
          _ ≤ (2 * ‖V‖ / δ₀ ^ α) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α :=
              mul_le_mul_of_nonneg_left hge (by positivity)
          _ ≤ Cb * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := mul_le_mul_of_nonneg_right
              (by dsimp [Cb]; exact le_add_of_nonneg_left (by positivity))
              (Real.rpow_nonneg (norm_nonneg _) α)
    exact hle_Cb.trans (mul_le_mul_of_nonneg_right (le_max_right Ca Cb)
      (Real.rpow_nonneg (norm_nonneg _) α))

private lemma memDEMAlpha_fredholmStripCLM {a b α d : ℝ} (hα0 : 0 < α) (hab : a < b)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₂ : IsUniformDEKernelHC d k₂) (hk₂_α : IsUniformLeftDEMAlpha a b α d k₂)
    (u : StripHCSpace d) :
    (fredholmStripCLM hab hd0 hdπ hk₂ u).MemDEMAlpha a b α := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := hk₂_α.exists_nonneg_closedStrip_bound hα0.le hd0 hdπ
  obtain ⟨C_v, hCv, hnorm_v⟩ := exists_norm_stripVolterraIntegral_le hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [StripHCSpace.memDEMAlpha_iff]
  refine ⟨C_v * (b - a) * C₂ * ‖u‖, fun ζ hζ ↦ ?_⟩
  have hζc := Quadrature.openStrip_subset_closedStrip d hζ
  rw [stripEval_of_mem _ hζc,
    fredholmStripCLM_apply_eq_stripVolterraRight hab hd0 hdπ hk₂ u (.pt ⟨ζ, hζc⟩),
    fredholmStripCLM_apply_eq_stripVolterraRight hab hd0 hdπ hk₂ u .left,
    fredholmStripCLM_apply_eq_stripVolterraRight hab hd0 hdπ hk₂ u .right]
  refine ⟨?_, ?_⟩
  · rw [← stripVolterraIntegral_sub hab hd0 hdπ
        ((hk₂.isMemStripHC_right _).mul (isMemStripHC_coe u))
        ((hk₂.isMemStripHC_right .left).mul (isMemStripHC_coe u)) .right,
      ← show (fun q ↦ (k₂ (.pt ⟨ζ, hζc⟩) q - k₂ .left q) * (u : StripClosure d →ᵇ ℂ) q) =
        (fun q ↦ k₂ (.pt ⟨ζ, hζc⟩) q * (u : StripClosure d →ᵇ ℂ) q) -
          (fun q ↦ k₂ .left q * (u : StripClosure d →ᵇ ℂ) q) from funext fun _ ↦ sub_mul _ _ _]
    have hbd_q : ∀ q, ‖(k₂ (.pt ⟨ζ, hζc⟩) q - k₂ .left q) * (u : StripClosure d →ᵇ ℂ) q‖ ≤
        C₂ * ‖Sinc.deTransform a b ζ - a‖ ^ α * ‖u‖ := fun q ↦ by
      rw [norm_mul]
      have hq := (hC₂ q ζ hζc).1; rw [stripEval_of_mem _ hζc] at hq
      exact mul_le_mul hq ((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm q) (norm_nonneg _)
        (mul_nonneg hC₂0 (Real.rpow_nonneg (norm_nonneg _) α))
    exact (hnorm_v hab (((hk₂.isMemStripHC_right _).sub
      (hk₂.isMemStripHC_right .left)).mul (isMemStripHC_coe u)) (by positivity) hbd_q
      .right).trans_eq (by ring)
  · rw [← stripVolterraIntegral_sub hab hd0 hdπ
        ((hk₂.isMemStripHC_right .right).mul (isMemStripHC_coe u))
        ((hk₂.isMemStripHC_right _).mul (isMemStripHC_coe u)) .right,
      ← show (fun q ↦ (k₂ .right q - k₂ (.pt ⟨ζ, hζc⟩) q) * (u : StripClosure d →ᵇ ℂ) q) =
        (fun q ↦ k₂ .right q * (u : StripClosure d →ᵇ ℂ) q) -
          (fun q ↦ k₂ (.pt ⟨ζ,
            hζc⟩) q * (u : StripClosure d →ᵇ ℂ) q) from funext fun _ ↦ sub_mul _ _ _]
    have hbd_q : ∀ q, ‖(k₂ .right q - k₂ (.pt ⟨ζ, hζc⟩) q) * (u : StripClosure d →ᵇ ℂ) q‖ ≤
        C₂ * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α * ‖u‖ := fun q ↦ by
      rw [norm_mul]
      have hq := (hC₂ q ζ hζc).2; rw [stripEval_of_mem _ hζc] at hq
      exact mul_le_mul hq ((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm q) (norm_nonneg _)
        (mul_nonneg hC₂0 (Real.rpow_nonneg (norm_nonneg _) α))
    exact (hnorm_v hab (((hk₂.isMemStripHC_right .right).sub
      (hk₂.isMemStripHC_right _)).mul (isMemStripHC_coe u)) (by positivity) hbd_q
      .right).trans_eq (by ring)

/-- Endpoint-Hölder bootstrap (`M_α(ψ^DE(D_d))` regularity): for `0 < α ≤ 1`, if
`g.MemDEMAlpha a b α`, `IsUniformLeftDEMAlpha a b α d k₁`, `IsUniformLeftDEMAlpha a b α d k₂`,
and `u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u = g`, then
`u.MemDEMAlpha a b α`. -/
theorem memDEMAlpha_of_vfie_strip_eq {a b α d : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ k₂ : StripClosure d → StripClosure d → ℂ} (hk₁ : IsUniformDEKernelHC d k₁)
    (hk₂ : IsUniformDEKernelHC d k₂) (hk₁_α : IsUniformLeftDEMAlpha a b α d k₁)
    (hk₂_α : IsUniformLeftDEMAlpha a b α d k₂) {g u : StripHCSpace d}
    (hg : g.MemDEMAlpha a b α)
    (hu : u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u = g) :
    u.MemDEMAlpha a b α := by
  have hu_eq : u = (g + volterraStripCLM hab hd0 hdπ hk₁ u) +
      fredholmStripCLM hab hd0 hdπ hk₂ u := by
    calc u = (u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u) +
          volterraStripCLM hab hd0 hdπ hk₁ u + fredholmStripCLM hab hd0 hdπ hk₂ u := by abel
      _ = (g + volterraStripCLM hab hd0 hdπ hk₁ u) +
          fredholmStripCLM hab hd0 hdπ hk₂ u := by rw [hu]
  rw [hu_eq]
  exact memDEMAlpha_add
    (memDEMAlpha_add hg (memDEMAlpha_volterraStripCLM hα0 hα1 hab hd0 hdπ hk₁ hk₁_α u))
    (memDEMAlpha_fredholmStripCLM hα0 hab hd0 hdπ hk₂ hk₂_α u)

/-- Unique solvability in `M_α(ψ^DE(D_d))`: under triviality of the homogeneous Volterra–Fredholm
kernel on `StripHCSpace d` and uniform `M_α(ψ^DE(D_d))` regularity of `g`, `k₁(·, q)`, and
`k₂(·, q)` (`0 < α ≤ 1`), the Volterra–Fredholm equation has a unique solution
`u ∈ M_α(ψ^DE(D_d))`. -/
theorem existsUnique_vfie_stripDEMAlpha {a b α d : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ k₂ : StripClosure d → StripClosure d → ℂ} (hk₁ : IsUniformDEKernelHC d k₁)
    (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj : ∀ u : StripHCSpace d,
      u - (volterraStripCLM hab hd0 hdπ hk₁ + fredholmStripCLM hab hd0 hdπ hk₂) u = 0 → u = 0)
    (hk₁_α : IsUniformLeftDEMAlpha a b α d k₁) (hk₂_α : IsUniformLeftDEMAlpha a b α d k₂)
    {g : StripHCSpace d} (hg : g.MemDEMAlpha a b α) :
    ∃! u : StripHCSpace d, u.MemDEMAlpha a b α ∧
      u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u = g := by
  obtain ⟨u, hu_sol, hu_uniq⟩ := existsUnique_vfie_stripHCSpace hab hd0 hdπ hk₁ hk₂ hinj g
  exact ⟨u, ⟨memDEMAlpha_of_vfie_strip_eq hα0 hα1 hab hd0 hdπ hk₁ hk₂ hk₁_α hk₂_α hg hu_sol,
    hu_sol⟩, fun v hv ↦ hu_uniq v hv.2⟩

/-- Unique solvability in `M_α(ψ^DE(D_d))` from real-interval kernel triviality. -/
theorem existsUnique_vfie_stripDEMAlpha_of_icc {a b α d : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ k₂ : StripClosure d → StripClosure d → ℂ} (hk₁ : IsUniformDEKernelHC d k₁)
    (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0)
    (hk₁_α : IsUniformLeftDEMAlpha a b α d k₁) (hk₂_α : IsUniformLeftDEMAlpha a b α d k₂)
    {g : StripHCSpace d} (hg : g.MemDEMAlpha a b α) :
    ∃! u : StripHCSpace d, u.MemDEMAlpha a b α ∧
      u - volterraStripCLM hab hd0 hdπ hk₁ u - fredholmStripCLM hab hd0 hdπ hk₂ u = g :=
  existsUnique_vfie_stripDEMAlpha hα0 hα1 hab hd0 hdπ hk₁ hk₂
    (trivial_kernel_stripHCSpace_of_icc hab hd0 hdπ hk₁ hk₂ hinj_icc) hk₁_α hk₂_α hg

end Papers.arxiv_2503_11569
