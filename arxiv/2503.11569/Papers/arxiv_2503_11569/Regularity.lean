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
public import Papers.arxiv_2503_11569.ComplexVolterra

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Regularity and Fredholm Solvability of Second-Kind Volterra–Fredholm Equations

This module formalizes Section 6.2 (`\label{sec:regularity}`, lines 1257–1350) of Okayama
(`arXiv:2503.11569v3`), establishing compactness, Fredholm solvability, and endpoint-Hölder
regularity for the second-kind Volterra–Fredholm integral equation `(I - V - K) u = g` on both the
holomorphic Banach space $\mathbf{HC}(\mathscr{D})$ and the real-interval space
$C([a, b], \mathbb{C})$:

1. **Compactness on $\mathbf{HC}(\mathscr{D})$ (`\label{lem:compact}`, Lemma 6.2)**:
   `exists_delta_complexVolterraIntegral_sub_lt`, `isCompactOperator_volterraHCCLM`,
   `isCompactOperator_fredholmHCCLM`, and `isCompactOperator_volterraHCCLM_add_fredholmHCCLM`.
2. **Identity-theorem kernel bridge**: injectivity `restrictIccCLM_injective` of restriction from
   $\mathbf{HC}(\mathscr{D})$ to $C([a, b], \mathbb{C})$ and `trivial_kernel_hcSpace_of_icc`.
3. **Solvability on $\mathbf{HC}(\mathscr{D})$ (`\label{thm:u-HC}`, Theorem 6.3)**:
   `oneSubVFIEHCCLE`, `oneSubVFIEHCCLEOfIcc`, `existsUnique_vfie_hcSpace`, and
   `existsUnique_vfie_hcSpace_of_icc`.
4. **Endpoint-Hölder $\mathbf{M}_\alpha(\mathscr{D})$ regularity (Theorem 6.4)**:
   `memMAlpha_of_vfie_eq`, `existsUnique_vfie_memMAlpha`, and `existsUnique_vfie_memMAlpha_of_icc`.
5. **Solvability on $C([a, b], \mathbb{C})$ (`\label{thm:u-C}`, Theorem 6.5) and restriction
   compatibility**: `isCompactOperator_volterraOpIcc`, `isCompactOperator_fredholmOpIcc`,
   `isCompactOperator_volterraOpIcc_add_fredholmOpIcc`, `oneSubVFIECLE`, `existsUnique_vfie_icc`,
   `restrictIccCLM_eq_unique_vfie_icc`, and `restrictIccCLM_oneSubVFIEHCCLEOfIcc_symm`.

## Main declarations

* `Papers.arxiv_2503_11569.exists_delta_complexVolterraIntegral_sub_lt`,
  `Papers.arxiv_2503_11569.isCompactOperator_volterraHCCLM`,
  `Papers.arxiv_2503_11569.isCompactOperator_fredholmHCCLM`,
  `Papers.arxiv_2503_11569.isCompactOperator_volterraHCCLM_add_fredholmHCCLM`.
* `Papers.arxiv_2503_11569.restrictIccCLM_injective`,
  `Papers.arxiv_2503_11569.trivial_kernel_hcSpace_of_icc`.
* `Papers.arxiv_2503_11569.oneSubVFIEHCCLE`,
  `Papers.arxiv_2503_11569.oneSubVFIEHCCLEOfIcc`,
  `Papers.arxiv_2503_11569.existsUnique_vfie_hcSpace`,
  `Papers.arxiv_2503_11569.existsUnique_vfie_hcSpace_of_icc`.
* `Papers.arxiv_2503_11569.memMAlpha_of_vfie_eq`,
  `Papers.arxiv_2503_11569.existsUnique_vfie_memMAlpha`,
  `Papers.arxiv_2503_11569.existsUnique_vfie_memMAlpha_of_icc`.
* `Papers.arxiv_2503_11569.isCompactOperator_volterraOpIcc`,
  `Papers.arxiv_2503_11569.isCompactOperator_fredholmOpIcc`,
  `Papers.arxiv_2503_11569.isCompactOperator_volterraOpIcc_add_fredholmOpIcc`,
  `Papers.arxiv_2503_11569.oneSubVFIECLE`,
  `Papers.arxiv_2503_11569.existsUnique_vfie_icc`,
  `Papers.arxiv_2503_11569.restrictIccCLM_eq_unique_vfie_icc`,
  `Papers.arxiv_2503_11569.restrictIccCLM_oneSubVFIEHCCLEOfIcc_symm`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 6.2
(`\label{sec:regularity}`, lines 1257–1350):
* Lemma 6.2 (`\label{lem:compact}`, lines 1265–1279): `isCompactOperator_volterraHCCLM`,
  `isCompactOperator_fredholmHCCLM`, `isCompactOperator_volterraHCCLM_add_fredholmHCCLM`.
* Identity-theorem kernel transfer between $C([a, b], \mathbb{C})$ and $\mathbf{HC}(\mathscr{D})$:
  `restrictIccCLM_injective`, `trivial_kernel_hcSpace_of_icc`.
* Theorem 6.3 (`\label{thm:u-HC}`, lines 1284–1295): `oneSubVFIEHCCLE`, `oneSubVFIEHCCLEOfIcc`,
  `existsUnique_vfie_hcSpace`, `existsUnique_vfie_hcSpace_of_icc`.
* Endpoint-Hölder regularity theorem in $\mathbf{M}_\alpha(\mathscr{D})$ (lines 1301–1329):
  `memMAlpha_of_vfie_eq`, `existsUnique_vfie_memMAlpha`, `existsUnique_vfie_memMAlpha_of_icc`.
* Theorem 6.5 (`\label{thm:u-C}`, lines 1335–1349): `isCompactOperator_volterraOpIcc`,
  `isCompactOperator_fredholmOpIcc`, `isCompactOperator_volterraOpIcc_add_fredholmOpIcc`,
  `oneSubVFIECLE`, `existsUnique_vfie_icc`, `restrictIccCLM_eq_unique_vfie_icc`,
  `restrictIccCLM_oneSubVFIEHCCLEOfIcc_symm`.

## Formalization notes

In `VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 6.2 (lines 1265–1349), Lemma 6.2,
Theorem 6.3, Theorem 6.4, and Theorem 6.5 are stated under separate univariate slice regularity
($k_i(z, \cdot), k_i(\cdot, w) \in \mathbf{HC}(\mathscr{D})$ or $C([a, b])$) without assuming
joint continuity on $\overline{\mathscr{D}} \times \overline{\mathscr{D}}$ or $[a, b]^2$.
`SeparateContinuityCounterexample.lean` proves via `sepCounterFredK` that separate regularity plus
trivial homogeneous kernel does not suffice for compactness on $\mathbf{HC}$ or solvability on
$\mathbf{HC}$ or $C([a, b])$. This module formalizes the repaired statements under joint continuity
(`IsUniformKernelHC` and `ContinuousOn (Function.uncurry kᵢ)`), matching Theorem 4.1 and
Theorem 4.2; see `Papers/arxiv_2503_11569/README.md`. Also, Theorem 6.4 (lines 1305–1306) is
formalized for general `IsAdmissibleStripImageDomain` $\mathscr{D}$ (rather than only
$\psi^{\mathrm{SE}}(\mathscr{D}_d)$).
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2503_11569

/-! ### 1. Compactness of `volterraHCCLM + fredholmHCCLM` on `HCSpace D` (Lemma 6.2) -/

private lemma equicontinuous_of_uniform_modulus {α : Type*} [PseudoMetricSpace α]
    {ι : Type*} (F : ι → α → ℂ)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ x y : α, dist x y < δ → ∀ i : ι, dist (F i x) (F i y) < ε) :
    Equicontinuous F := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hmod ε hε
  exact ⟨δ, hδ, fun y hy i ↦ by rw [dist_comm]; exact h y x hy i⟩

private lemma isCompactOperator_hcSpace_of_arzela_ascoli {D : Set ℂ} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (T : HCSpace D →L[ℂ] HCSpace D)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ z₁ ∈ closure D, ∀ z₂ ∈ closure D, dist z₁ z₂ < δ →
      ∀ u : HCSpace D, ‖u‖ ≤ 1 → ‖hcEval (T u) z₁ - hcEval (T u) z₂‖ < ε) :
    IsCompactOperator T := by
  let _ : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hD_bdd.isCompact_closure
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
    (zero_lt_one : (0 : ℝ) < 1)).mpr ?_
  let ι : HCSpace D → (closure D →ᵇ ℂ) := Subtype.val
  have hι_closed : IsClosedEmbedding ι :=
    (isClosed_hcSubmodule hD_open).isClosedEmbedding_subtypeVal
  have hK_img : IsCompact (closure (ι '' (⇑T '' Metric.closedBall 0 1))) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : ℂ) ‖T‖) (isCompact_closedBall 0 ‖T‖) _ ?_ ?_
    · rintro _ x ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have h1 : ‖(T u : closure D →ᵇ ℂ) x‖ ≤ ‖T u‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (T u : closure D →ᵇ ℂ) x
      exact h1.trans ((T.le_opNorm u).trans (by nlinarith [norm_nonneg T]))
    · refine equicontinuous_of_uniform_modulus _ fun ε hε ↦ ?_
      obtain ⟨δ, hδ, h⟩ := hmod ε hε
      refine ⟨δ, hδ, fun x y hxy f ↦ ?_⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hfeq⟩ := f.2
      have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      rw [dist_eq_norm, ← hfeq]
      simpa [ι, hcEval_coe_closure] using h x.1 x.2 y.1 y.2 hxy u hu1
  have hsub : ι '' closure (⇑T '' Metric.closedBall 0 1) ⊆
      closure (ι '' (⇑T '' Metric.closedBall 0 1)) :=
    image_closure_subset_closure_image continuous_subtype_val
  have hcl_img : IsClosed (ι '' closure (⇑T '' Metric.closedBall 0 1)) :=
    hι_closed.isClosed_iff_image_isClosed.mp isClosed_closure
  have hpre := hι_closed.isCompact_preimage (hK_img.of_isClosed_subset hcl_img hsub)
  simpa [ι, Set.preimage_image_eq _ Subtype.val_injective] using hpre

private lemma norm_segIntegral_sub_contract_le {z₀ z : ℂ} {r M : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {g : ℂ → ℂ}
    (hg_cont : ContinuousOn (fun s : ℝ ↦ g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z)) (Set.Icc 0 1))
    (hg_bdd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z)‖ ≤ M) :
    ‖segIntegral z₀ z g - segIntegral z₀ (((1 - r : ℝ) : ℂ) * z₀ + (r : ℂ) * z) g‖ ≤
      M * (1 - r) * ‖z - z₀‖ := by
  let φ : ℝ → ℂ := fun s ↦ g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z) * (z - z₀)
  have hφ : ContinuousOn φ (Set.Icc 0 1) := hg_cont.mul continuousOn_const
  have hrad : segIntegral z₀ (((1 - r : ℝ) : ℂ) * z₀ + (r : ℂ) * z) g = ∫ u in (0 : ℝ)..r, φ u := by
    rw [segIntegral_def]
    have hfun : (fun s : ℝ ↦
        g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * (((1 - r : ℝ) : ℂ) * z₀ + (r : ℂ) * z)) *
          ((((1 - r : ℝ) : ℂ) * z₀ + (r : ℂ) * z) - z₀)) =
        fun s : ℝ ↦ (r : ℂ) * φ (r * s + 0) := by
      ext s; dsimp [φ]
      have hp : ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * (((1 - r : ℝ) : ℂ) * z₀ + (r : ℂ) * z) =
          ((1 - (r * s + 0) : ℝ) : ℂ) * z₀ + ((r * s + 0 : ℝ) : ℂ) * z := by push_cast; ring
      rw [hp]; push_cast; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hsmul := intervalIntegral.smul_integral_comp_mul_add φ (a := (0 : ℝ)) (b := 1) r 0
    rw [Complex.real_smul] at hsmul; simpa using hsmul
  have hi1 := (hφ.mono (uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hi2 := (hφ.mono (uIcc_of_le hr.2 ▸ Icc_subset_Icc_left hr.1)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hsub : segIntegral z₀ z g - segIntegral z₀ (((1 - r : ℝ) : ℂ) * z₀ + (r : ℂ) * z) g =
      ∫ u in r..1, φ u := by
    rw [hrad, segIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
  rw [hsub]
  have hb : ‖∫ u in r..1, φ u‖ ≤ (M * ‖z - z₀‖) * |(1 : ℝ) - r| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
      have huIcc := Icc_subset_Icc_left hr.1 ((uIcc_of_le hr.2) ▸ uIoc_subset_uIcc hu)
      dsimp [φ]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hg_bdd u huIcc) (norm_nonneg _)
  exact hb.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]; ring)

private lemma exists_delta_half_complexVolterraIntegral {a b : ℝ} {D S : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) (hS_compact : IsCompact S) (hS_sub : S ⊆ closure D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ closure D)
    (hseg_S : ∀ z ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z ∈ S)
    (hseg_open : ∀ z ∈ S, z ≠ z₀ → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z ∈ D)
    (hval : ∀ g : ℂ → ℂ, IsMemHC D g → ∀ z ∈ S,
      complexVolterraIntegral a b g z = complexVolterraIntegral a b g z₀ + segIntegral z₀ z g)
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ δ > 0, ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist z₁ z₂ < δ →
      ∀ g : ℂ → ℂ, IsMemHC D g → (∀ w ∈ closure D, ‖g w‖ ≤ M) →
        ‖complexVolterraIntegral a b g z₁ - complexVolterraIntegral a b g z₂‖ < η := by
  obtain ⟨L, hL, hdiam⟩ := exists_diam_closure hD.isBounded
  let M' : ℝ := M + 1
  have hM' : 0 < M' := by positivity
  let τ : ℝ := min (1 / 2) (η / (4 * M' * L))
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hτ_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_bd : τ ≤ η / (4 * M' * L) := min_le_right _ _
  let r : ℝ := 1 - τ
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr_Ioo.1.le, hr_Ioo.2.le⟩
  let φ : ℂ → ℂ := fun z ↦ ((1 - r : ℝ) : ℂ) * z₀ + (r : ℂ) * z
  have hφ_cont : Continuous φ := continuous_const.add (continuous_const.mul continuous_id)
  let r₀ : ℝ := η / (4 * M')
  have hr₀ : 0 < r₀ := div_pos hη (by positivity)
  let K_far : Set ℂ := S ∩ {z : ℂ | r₀ / 2 ≤ dist z z₀}
  have hK_far : IsCompact K_far :=
    hS_compact.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hφ_sub : φ '' K_far ⊆ D := by
    rintro _ ⟨z, ⟨hzS, hzdist⟩, rfl⟩
    have hne : z ≠ z₀ := fun h ↦ by subst h; simp at hzdist; linarith
    exact hseg_open z hzS hne r hr_Ioo
  obtain ⟨ρ, hρ, hthick⟩ := (hK_far.image hφ_cont).exists_cthickening_subset_open hD.isOpen hφ_sub
  let δ : ℝ := min (r₀ / 2) (min ρ (η / (4 * M')))
  have hδ : 0 < δ := lt_min (half_pos hr₀) (lt_min hρ (div_pos hη (by positivity)))
  refine ⟨δ, hδ, fun z₁ hz₁ z₂ hz₂ hdist g hg hg_bdd ↦ ?_⟩
  by_cases hnear : dist z₁ z₀ < r₀ ∧ dist z₂ z₀ < r₀
  · have hdiff : complexVolterraIntegral a b g z₁ - complexVolterraIntegral a b g z₂ =
        segIntegral z₀ z₁ g - segIntegral z₀ z₂ g := by
      rw [hval g hg z₁ hz₁, hval g hg z₂ hz₂]; ring
    rw [hdiff]
    have hb1 : ‖segIntegral z₀ z₁ g‖ ≤ M * ‖z₁ - z₀‖ :=
      norm_segIntegral_le fun s hs ↦ hg_bdd _ (hS_sub (hseg_S z₁ hz₁ s hs))
    have hb2 : ‖segIntegral z₀ z₂ g‖ ≤ M * ‖z₂ - z₀‖ :=
      norm_segIntegral_le fun s hs ↦ hg_bdd _ (hS_sub (hseg_S z₂ hz₂ s hs))
    have h1 : M * ‖z₁ - z₀‖ < η / 4 := by
      rw [← dist_eq_norm]
      calc M * dist z₁ z₀ ≤ M' * dist z₁ z₀ :=
            mul_le_mul_of_nonneg_right (by dsimp [M']; linarith) dist_nonneg
        _ < M' * r₀ := mul_lt_mul_of_pos_left hnear.1 hM'
        _ = η / 4 := by dsimp [r₀]; have hne : M' ≠ 0 := hM'.ne'; field_simp [hne]
    have h2 : M * ‖z₂ - z₀‖ < η / 4 := by
      rw [← dist_eq_norm]
      calc M * dist z₂ z₀ ≤ M' * dist z₂ z₀ :=
            mul_le_mul_of_nonneg_right (by dsimp [M']; linarith) dist_nonneg
        _ < M' * r₀ := mul_lt_mul_of_pos_left hnear.2 hM'
        _ = η / 4 := by dsimp [r₀]; have hne : M' ≠ 0 := hM'.ne'; field_simp [hne]
    linarith [norm_sub_le (segIntegral z₀ z₁ g) (segIntegral z₀ z₂ g)]
  · have hfar1 : r₀ / 2 ≤ dist z₁ z₀ := by
      by_contra hlt; push Not at hlt
      have hd12 : dist z₁ z₂ < r₀ / 2 := hdist.trans_le (min_le_left _ _)
      exact hnear ⟨by linarith, by linarith [dist_triangle z₂ z₁ z₀, dist_comm z₁ z₂]⟩
    have hz₁_img : φ z₁ ∈ φ '' K_far := ⟨z₁, ⟨hz₁, hfar1⟩, rfl⟩
    have hball_D : Metric.ball (φ z₁) ρ ⊆ D := fun w hw ↦
      hthick (Metric.closedBall_subset_cthickening hz₁_img ρ (Metric.ball_subset_closedBall hw))
    have hφ_diff : ∀ z ∈ S,
        ‖complexVolterraIntegral a b g z - complexVolterraIntegral a b g (φ z)‖ < η / 4 :=
      fun z hzS ↦ by
        have heq : complexVolterraIntegral a b g z - complexVolterraIntegral a b g (φ z) =
            segIntegral z₀ z g - segIntegral z₀ (φ z) g := by
          rw [hval g hg z hzS, hval g hg (φ z) (hseg_S z hzS r hr_Icc)]; ring
        rw [heq]
        have hcont_seg : ContinuousOn
            (fun s : ℝ ↦ g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z)) (Set.Icc 0 1) :=
          hg.continuousOn.comp
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
              continuous_const).add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            fun s hs ↦ hS_sub (hseg_S z hzS s hs)
        have hrad : ‖segIntegral z₀ z g - segIntegral z₀ (φ z) g‖ ≤ M * τ * ‖z - z₀‖ := by
          have h0 := norm_segIntegral_sub_contract_le hr_Icc hcont_seg
            fun s hs ↦ hg_bdd _ (hS_sub (hseg_S z hzS s hs))
          have h1r : 1 - r = τ := by dsimp [r]; ring
          exact h0.trans_eq (by rw [h1r])
        have hlen : ‖z - z₀‖ ≤ L := hdiam z (hS_sub hzS) z₀ hz₀
        calc ‖segIntegral z₀ z g - segIntegral z₀ (φ z) g‖
            ≤ M * τ * L := hrad.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
          _ ≤ M * (η / (4 * M' * L)) * L :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_bd hM) hL.le
          _ < M' * (η / (4 * M' * L)) * L :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by dsimp [M']; linarith)
                (div_pos hη (by positivity))) hL
          _ = η / 4 := by
              have hneM : M' ≠ 0 := hM'.ne'
              have hneL : L ≠ 0 := hL.ne'
              field_simp [hneM, hneL]
    have hφ12_sub : φ z₁ - φ z₂ = (r : ℂ) * (z₁ - z₂) := by dsimp [φ]; ring
    have hφ12_norm : ‖φ z₁ - φ z₂‖ ≤ ‖z₁ - z₂‖ := by
      rw [hφ12_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_Ioo.1]
      exact (mul_le_mul_of_nonneg_right hr_Ioo.2.le (norm_nonneg _)).trans_eq (one_mul _)
    have hφ2_ball : φ z₂ ∈ Metric.ball (φ z₁) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      exact hφ12_norm.trans_lt ((dist_eq_norm z₁ z₂ ▸ hdist).trans_le
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (s := Metric.ball (φ z₁) ρ) (x := φ z₂) (y := φ z₁)
      (fun w hw ↦ (hasDerivAt_complexVolterraIntegral hD hg (hball_D hw)).differentiableAt)
      (fun w hw ↦ by
        rw [(hasDerivAt_complexVolterraIntegral hD hg (hball_D hw)).deriv]
        exact hg_bdd w (subset_closure (hball_D hw)))
      (convex_ball (φ z₁) ρ) hφ2_ball (Metric.mem_ball_self hρ)
    have hmid : ‖complexVolterraIntegral a b g (φ z₁) -
        complexVolterraIntegral a b g (φ z₂)‖ < η / 4 := by
      calc ‖complexVolterraIntegral a b g (φ z₁) - complexVolterraIntegral a b g (φ z₂)‖
          ≤ M * ‖φ z₁ - φ z₂‖ := hmv
        _ ≤ M * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left hφ12_norm hM
        _ ≤ M' * dist z₁ z₂ := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_right (by dsimp [M']; linarith) (norm_nonneg _)
        _ < M' * (η / (4 * M')) := mul_lt_mul_of_pos_left
            (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hM'
        _ = η / 4 := by have hne : M' ≠ 0 := hM'.ne'; field_simp [hne]
    have hsplit : complexVolterraIntegral a b g z₁ - complexVolterraIntegral a b g z₂ =
        (complexVolterraIntegral a b g z₁ - complexVolterraIntegral a b g (φ z₁)) +
          (complexVolterraIntegral a b g (φ z₁) - complexVolterraIntegral a b g (φ z₂)) -
          (complexVolterraIntegral a b g z₂ - complexVolterraIntegral a b g (φ z₂)) := by ring
    rw [hsplit]
    have htri1 := norm_sub_le
      ((complexVolterraIntegral a b g z₁ - complexVolterraIntegral a b g (φ z₁)) +
        (complexVolterraIntegral a b g (φ z₁) - complexVolterraIntegral a b g (φ z₂)))
      (complexVolterraIntegral a b g z₂ - complexVolterraIntegral a b g (φ z₂))
    have htri2 := norm_add_le
      (complexVolterraIntegral a b g z₁ - complexVolterraIntegral a b g (φ z₁))
      (complexVolterraIntegral a b g (φ z₁) - complexVolterraIntegral a b g (φ z₂))
    linarith [hφ_diff z₁ hz₁, hφ_diff z₂ hz₂]

/-- Uniform modulus of continuity on `closure D` for `complexVolterraIntegral a b g` across all
`g ∈ HC(D)` uniformly bounded by `M ≥ 0`. -/
theorem exists_delta_complexVolterraIntegral_sub_lt {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z₁ ∈ closure D, ∀ z₂ ∈ closure D, dist z₁ z₂ < δ →
      ∀ g : ℂ → ℂ, IsMemHC D g → (∀ w ∈ closure D, ‖g w‖ ≤ M) →
        ‖complexVolterraIntegral a b g z₁ - complexVolterraIntegral a b g z₂‖ < ε := by
  set m : ℝ := (a + b) / 2
  let S₁ : Set ℂ := closure D ∩ {z : ℂ | z.re ≤ m}
  let S₂ : Set ℂ := closure D ∩ {z : ℂ | m ≤ z.re}
  have hS₁ : IsCompact S₁ :=
    hD.isCompact_closure.inter_right (isClosed_le Complex.continuous_re continuous_const)
  have hS₂ : IsCompact S₂ :=
    hD.isCompact_closure.inter_right (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_delta_half_complexVolterraIntegral hD hS₁ inter_subset_left
    hD.left_mem_closure
    (fun z hz s hs ↦ ⟨hD.segment_left_mem_closure hz.1 hz.2 hs, by
      have hzre : z.re ≤ m := hz.2
      have ham : a ≤ m := by dsimp [m]; linarith [hD.lt]
      change (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * z).re ≤ m
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      nlinarith [hs.1, hs.2, hzre, ham]⟩)
    (fun z hz hne s hs ↦ hD.segment_left_closure hz.1 hne hz.2 hs)
    (fun g _ z hz ↦ by rw [complexVolterraIntegral_left hD.le, zero_add]; exact
      complexVolterraIntegral_of_re_le g hz.2)
    hM (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_delta_half_complexVolterraIntegral hD hS₂ inter_subset_left
    hD.right_mem_closure
    (fun z hz s hs ↦ ⟨hD.segment_right_mem_closure hz.1 hz.2 hs, by
      have hzre : m ≤ z.re := hz.2
      have hmb : m ≤ b := by dsimp [m]; linarith [hD.lt]
      change m ≤ (((1 - s : ℝ) : ℂ) * b + (s : ℂ) * z).re
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      nlinarith [hs.1, hs.2, hzre, hmb]⟩)
    (fun z hz hne s hs ↦ hD.segment_right_closure hz.1 hne hz.2 hs)
    (fun g hg z hz ↦ by
      rw [complexVolterraIntegral_right hD.lt]
      exact complexVolterraIntegral_of_re_ge hD hg hz.1 hz.2)
    hM (half_pos hε)
  let δ₀ : ℝ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  let U : Set (ℂ × ℂ) := ⋃ w ∈ S₁ ∩ S₂, Metric.ball w δ₀ ×ˢ Metric.ball w δ₀
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball
  let K_bad : Set (ℂ × ℂ) := (S₁ ×ˢ S₂) \ U
  have hK_bad : IsCompact K_bad := (hS₁.prod hS₂).diff hU_open
  have hsep : ∃ δ₃ > 0, ∀ z₁ ∈ S₁, ∀ z₂ ∈ S₂, dist z₁ z₂ < δ₃ → (z₁, z₂) ∈ U := by
    by_cases hne : K_bad.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ :=
        hK_bad.exists_isMinOn hne (continuous_fst.dist continuous_snd).continuousOn
      have hp₀_pos : 0 < dist p₀.1 p₀.2 := by
        by_contra hle; push Not at hle
        have heq : p₀.1 = p₀.2 := dist_le_zero.mp hle
        have hw : p₀.1 ∈ S₁ ∩ S₂ := ⟨hp₀.1.1, heq ▸ hp₀.1.2⟩
        exact hp₀.2 (Set.mem_biUnion hw ⟨Metric.mem_ball_self hδ₀, by
          rw [← heq]; exact Metric.mem_ball_self hδ₀⟩)
      exact ⟨dist p₀.1 p₀.2, hp₀_pos, fun z₁ hz₁ z₂ hz₂ hlt ↦ by
        by_contra hnot
        exact hlt.not_ge (isMinOn_iff.mp hmin (z₁, z₂) ⟨⟨hz₁, hz₂⟩, hnot⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun z₁ hz₁ z₂ hz₂ _ ↦ by
        by_contra hnot
        have hmem : (z₁, z₂) ∈ K_bad := ⟨⟨hz₁, hz₂⟩, hnot⟩
        rw [hne] at hmem; exact hmem⟩
  obtain ⟨δ₃, hδ₃, hbridge⟩ := hsep
  refine ⟨min δ₀ δ₃, lt_min hδ₀ hδ₃, fun z₁ hz₁ z₂ hz₂ hdist g hg hg_bdd ↦ ?_⟩
  have hcross : ∀ w₁ ∈ S₁, ∀ w₂ ∈ S₂, dist w₁ w₂ < min δ₀ δ₃ →
      ‖complexVolterraIntegral a b g w₁ - complexVolterraIntegral a b g w₂‖ < ε :=
    fun w₁ hw₁ w₂ hw₂ hd ↦ by
      obtain ⟨w, ⟨⟨hwS₁, hwS₂⟩, hbw₁, hbw₂⟩⟩ := Set.mem_iUnion₂.mp
        (hbridge w₁ hw₁ w₂ hw₂ (hd.trans_le (min_le_right _ _)))
      have hd1 : dist w₁ w < δ₁ := hbw₁.trans_le (min_le_left _ _)
      have hd2 : dist w w₂ < δ₂ := by
        rw [dist_comm]; exact hbw₂.trans_le (min_le_right _ _)
      have ht1 := h₁ w₁ hw₁ w hwS₁ hd1 g hg hg_bdd
      have ht2 := h₂ w hwS₂ w₂ hw₂ hd2 g hg hg_bdd
      have hsub : complexVolterraIntegral a b g w₁ - complexVolterraIntegral a b g w₂ =
          (complexVolterraIntegral a b g w₁ - complexVolterraIntegral a b g w) +
            (complexVolterraIntegral a b g w - complexVolterraIntegral a b g w₂) := by ring
      rw [hsub]; linarith [norm_add_le
        (complexVolterraIntegral a b g w₁ - complexVolterraIntegral a b g w)
        (complexVolterraIntegral a b g w - complexVolterraIntegral a b g w₂)]
  rcases le_total z₁.re m with hz₁L | hz₁R <;> rcases le_total z₂.re m with hz₂L | hz₂R
  · exact (h₁ z₁ ⟨hz₁, hz₁L⟩ z₂ ⟨hz₂, hz₂L⟩
      (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))) g hg hg_bdd).trans
      (half_lt_self hε)
  · exact hcross z₁ ⟨hz₁, hz₁L⟩ z₂ ⟨hz₂, hz₂R⟩ hdist
  · rw [norm_sub_rev]
    exact hcross z₂ ⟨hz₂, hz₂L⟩ z₁ ⟨hz₁, hz₁R⟩ (by rwa [dist_comm])
  · exact (h₂ z₁ ⟨hz₁, hz₁R⟩ z₂ ⟨hz₂, hz₂R⟩
      (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))) g hg hg_bdd).trans
      (half_lt_self hε)

/-- Compactness of `volterraHCCLM` on `HCSpace D`. -/
theorem isCompactOperator_volterraHCCLM {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ : ℂ → ℂ → ℂ} (hk₁ : IsUniformKernelHC D k₁) :
    IsCompactOperator (volterraHCCLM hD hk₁) := by
  refine isCompactOperator_hcSpace_of_arzela_ascoli hD.isOpen hD.isBounded _ fun ε hε ↦ ?_
  obtain ⟨K, hK0, hK⟩ := hk₁.exists_norm_le hD.isBounded
  obtain ⟨L, hL, hdiam⟩ := exists_diam_closure hD.isBounded
  have huc := (hD.isCompact_closure.prod hD.isCompact_closure).uniformContinuousOn_of_continuous
    hk₁.continuousOn_uncurry
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (8 * L))
    (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hV_δ⟩ := exists_delta_complexVolterraIntegral_sub_lt hD hK0 (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z₁ hz₁ z₂ hz₂ hdist u hu1 ↦ ?_⟩
  rw [hcEval_volterraHCCLM_of_mem_closure hD hk₁ u hz₁,
    hcEval_volterraHCCLM_of_mem_closure hD hk₁ u hz₂]
  have hf1 : ContinuousOn (fun w ↦ k₁ z₁ w * hcEval u w) (closure D) :=
    (hk₁.isMemHC_right hz₁).continuousOn.mul (continuousOn_hcEval u)
  have hf2 : ContinuousOn (fun w ↦ k₁ z₂ w * hcEval u w) (closure D) :=
    (hk₁.isMemHC_right hz₂).continuousOn.mul (continuousOn_hcEval u)
  have hdecomp : complexVolterraIntegral a b (fun w ↦ k₁ z₁ w * hcEval u w) z₁ -
      complexVolterraIntegral a b (fun w ↦ k₁ z₂ w * hcEval u w) z₂ =
      complexVolterraIntegral a b (fun w ↦ (k₁ z₁ w - k₁ z₂ w) * hcEval u w) z₁ +
        (complexVolterraIntegral a b (fun w ↦ k₁ z₂ w * hcEval u w) z₁ -
          complexVolterraIntegral a b (fun w ↦ k₁ z₂ w * hcEval u w) z₂) := by
    have hsub := complexVolterraIntegral_sub hD hf1 hf2 hz₁
    have hcongr : (fun w ↦ (k₁ z₁ w - k₁ z₂ w) * hcEval u w) =
        fun w ↦ k₁ z₁ w * hcEval u w - k₁ z₂ w * hcEval u w := by ext w; ring
    rw [hcongr, hsub]; ring
  rw [hdecomp]
  have hterm1 : ‖complexVolterraIntegral a b (fun w ↦ (k₁ z₁ w - k₁ z₂ w) * hcEval u w) z₁‖ ≤
      ε / 4 := by
    refine (norm_complexVolterraIntegral_le hD (M := ε / (8 * L)) (by positivity)
      (fun w hw ↦ ?_) hz₁ hdiam).trans_eq (by have hne : L ≠ 0 := hL.ne'; field_simp [hne]; ring)
    have hpair : dist (z₁, w) (z₂, w) < δ₁ := by
      simpa [Prod.dist_eq] using hdist.trans_le (min_le_left _ _)
    have hkd : ‖k₁ z₁ w - k₁ z₂ w‖ ≤ ε / (8 * L) := by
      rw [← dist_eq_norm]
      exact (huc_δ (z₁, w) ⟨hz₁, hw⟩ (z₂, w) ⟨hz₂, hw⟩ hpair).le
    rw [norm_mul]
    exact (mul_le_mul hkd ((norm_hcEval_le u w).trans hu1) (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hterm2 : ‖complexVolterraIntegral a b (fun w ↦ k₁ z₂ w * hcEval u w) z₁ -
      complexVolterraIntegral a b (fun w ↦ k₁ z₂ w * hcEval u w) z₂‖ < ε / 2 :=
    hV_δ z₁ hz₁ z₂ hz₂ (hdist.trans_le (min_le_right _ _)) _
      ((hk₁.isMemHC_right hz₂).mul (isMemHC_hcEval u)) fun w hw ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hK z₂ hz₂ w hw) ((norm_hcEval_le u w).trans hu1) (norm_nonneg _)
          hK0).trans_eq (mul_one _)
  linarith [norm_add_le
    (complexVolterraIntegral a b (fun w ↦ (k₁ z₁ w - k₁ z₂ w) * hcEval u w) z₁)
    (complexVolterraIntegral a b (fun w ↦ k₁ z₂ w * hcEval u w) z₁ -
      complexVolterraIntegral a b (fun w ↦ k₁ z₂ w * hcEval u w) z₂)]

/-- Compactness of `fredholmHCCLM` on `HCSpace D`. -/
theorem isCompactOperator_fredholmHCCLM {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₂ : ℂ → ℂ → ℂ} (hk₂ : IsUniformKernelHC D k₂) :
    IsCompactOperator (fredholmHCCLM hD hk₂) := by
  refine isCompactOperator_hcSpace_of_arzela_ascoli hD.isOpen hD.isBounded _ fun ε hε ↦ ?_
  have huc := (hD.isCompact_closure.prod hD.isCompact_closure).uniformContinuousOn_of_continuous
    hk₂.continuousOn_uncurry
  let R : ℝ := (b - a) + 1
  have hR : 0 < R := by have := hD.le; positivity
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / R) (div_pos hε hR)
  refine ⟨δ, hδ, fun z₁ hz₁ z₂ hz₂ hdist u hu1 ↦ ?_⟩
  rw [hcEval_fredholmHCCLM_of_mem_closure hD hk₂ u hz₁,
    hcEval_fredholmHCCLM_of_mem_closure hD hk₂ u hz₂]
  have hi : ∀ ζ ∈ closure D, IntervalIntegrable (fun s : ℝ ↦ k₂ ζ (s : ℂ) * hcEval u (s : ℂ))
      MeasureTheory.volume a b := fun ζ hζ ↦
    ((((hk₂.isMemHC_right hζ).continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun _ hs ↦ hD.mem_closure_of_mem_Icc hs).mul
      ((continuousOn_hcEval u).comp Complex.continuous_ofReal.continuousOn
        fun _ hs ↦ hD.mem_closure_of_mem_Icc hs)).mono
      (by rw [uIcc_of_le hD.le])).intervalIntegrable
  rw [← intervalIntegral.integral_sub (hi z₁ hz₁) (hi z₂ hz₂)]
  have hb : ‖∫ s in a..b, (k₂ z₁ (s : ℂ) * hcEval u (s : ℂ) -
      k₂ z₂ (s : ℂ) * hcEval u (s : ℂ))‖ ≤ (ε / R) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc a b := by rw [← uIcc_of_le hD.le]; exact uIoc_subset_uIcc hs
      have hpair : dist (z₁, (s : ℂ)) (z₂, (s : ℂ)) < δ := by simpa [Prod.dist_eq] using hdist
      have hkd : ‖k₂ z₁ (s : ℂ) - k₂ z₂ (s : ℂ)‖ ≤ ε / R := by
        rw [← dist_eq_norm]
        exact (huc_δ (z₁, s) ⟨hz₁, hD.mem_closure_of_mem_Icc hsIcc⟩
          (z₂, s) ⟨hz₂, hD.mem_closure_of_mem_Icc hsIcc⟩ hpair).le
      rw [← sub_mul, norm_mul]
      exact (mul_le_mul hkd ((norm_hcEval_le u s).trans hu1) (norm_nonneg _)
        (by positivity)).trans_eq (mul_one _)
  rw [abs_of_nonneg (sub_nonneg.mpr hD.le)] at hb
  calc _ ≤ (ε / R) * (b - a) := hb
    _ = ε * ((b - a) / R) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hR).mpr (by dsimp [R]; linarith)) hε
    _ = ε := mul_one _

/-- On any admissible strip-image domain `D`, the combined operator
`volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂ : HCSpace D →L[ℂ] HCSpace D` is compact. -/
theorem isCompactOperator_volterraHCCLM_add_fredholmHCCLM {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂) :
    IsCompactOperator (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) :=
  (isCompactOperator_volterraHCCLM hD hk₁).add (isCompactOperator_fredholmHCCLM hD hk₂)

/-! ### 2. Identity-Theorem Kernel Bridge and Theorem 6.3 -/

/-- Injectivity of `restrictIccCLM hD : HCSpace D →L[ℂ] C(Set.Icc a b, ℂ)` by the identity theorem
for holomorphic functions on open connected `D`. -/
theorem restrictIccCLM_injective {a b : ℝ} {D : Set ℂ} (hD : IsAdmissibleStripImageDomain a b D) :
    Function.Injective (restrictIccCLM hD) := by
  intro u₁ u₂ huv
  rw [← sub_eq_zero]
  set u : HCSpace D := u₁ - u₂
  have hu : restrictIccCLM hD u = 0 := by rw [map_sub, huv, sub_self]
  set m : ℝ := (a + b) / 2
  have hbm : 0 < b - m := by dsimp [m]; linarith [hD.lt]
  let x : ℕ → ℝ := fun n ↦ m + (b - m) / ((n : ℝ) + 2)
  have hx_mem : ∀ n : ℕ, x n ∈ Set.Icc a b ∧ (x n : ℂ) ≠ (m : ℂ) := fun n ↦ by
    have hpos : 0 < (b - m) / ((n : ℝ) + 2) := by positivity
    have hlt : (b - m) / ((n : ℝ) + 2) < b - m :=
      div_lt_self hbm (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨⟨by dsimp [x, m]; linarith [hD.lt], by dsimp [x]; linarith⟩, ?_⟩
    intro heq
    have hre : x n = m := Complex.ofReal_injective heq
    dsimp [x] at hre; linarith
  have hx_tend : Tendsto (fun n : ℕ ↦ (x n : ℂ)) atTop (𝓝[≠] (m : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hx_mem n).2⟩
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    have hreal : Tendsto x atTop (𝓝 m) := by
      simpa [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
    exact (Complex.continuous_ofReal.tendsto m).comp hreal
  have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ), hcEval u z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨n, hn⟩ := (hx_tend.eventually hV).exists
    refine ⟨(x n : ℂ), hn, ?_⟩
    have happ := congr_fun (congr_arg DFunLike.coe hu) ⟨x n, (hx_mem n).1⟩
    simpa [restrictIccCLM_apply] using happ
  have han : AnalyticOnNhd ℂ (hcEval u) D := (differentiableOn_hcEval u).analyticOnNhd hD.isOpen
  have heq0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hD.isPreconnected
    hD.midpoint_mem hfreq
  exact hcSpace_ext_dom fun z hz ↦ by simpa using heq0 hz

/-- Triviality of the homogeneous Volterra–Fredholm kernel on `C(Set.Icc a b, ℂ)` implies
triviality of the homogeneous Volterra–Fredholm kernel on `HCSpace D`. -/
theorem trivial_kernel_hcSpace_of_icc {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) +
        fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD)) f = 0 → f = 0) :
    ∀ u : HCSpace D, u - (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) u = 0 → u = 0 := by
  intro u hu
  apply restrictIccCLM_injective hD
  rw [map_zero]
  apply hinj_icc
  have h := congr_arg (restrictIccCLM hD) hu
  simpa [map_sub, map_add, restrictIccCLM_volterraHCCLM, restrictIccCLM_fredholmHCCLM] using h

/-- Bounded inverse on `HCSpace D`: under triviality of the homogeneous kernel on `HCSpace D`,
`I - (volterraHCCLM + fredholmHCCLM)` is a continuous `ℂ`-linear equivalence
`HCSpace D ≃L[ℂ] HCSpace D`. -/
noncomputable def oneSubVFIEHCCLE {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj : ∀ u : HCSpace D, u - (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) u = 0 → u = 0) :
    HCSpace D ≃L[ℂ] HCSpace D :=
  have _ : CompleteSpace (HCSpace D) := completeSpace_hcSpace hD.isOpen
  ContinuousLinearMap.oneSubCLEOfCompactInjective (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂)
    (isCompactOperator_volterraHCCLM_add_fredholmHCCLM hD hk₁ hk₂) hinj

/-- Definitional expansion of `oneSubVFIEHCCLE`. -/
theorem oneSubVFIEHCCLE_def {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj : ∀ u : HCSpace D, u - (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) u = 0 → u = 0) :
    oneSubVFIEHCCLE hD hk₁ hk₂ hinj =
      @ContinuousLinearMap.oneSubCLEOfCompactInjective ℂ (HCSpace D) _ _ _
        (completeSpace_hcSpace hD.isOpen) (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂)
        (isCompactOperator_volterraHCCLM_add_fredholmHCCLM hD hk₁ hk₂) hinj := by rfl

@[simp, grind =] theorem oneSubVFIEHCCLE_apply {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj : ∀ u : HCSpace D, u - (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) u = 0 → u = 0)
    (u : HCSpace D) :
    oneSubVFIEHCCLE hD hk₁ hk₂ hinj u = u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u := by
  have _ : CompleteSpace (HCSpace D) := completeSpace_hcSpace hD.isOpen
  rw [oneSubVFIEHCCLE_def, ContinuousLinearMap.oneSubCLEOfCompactInjective_apply,
    add_apply, sub_sub]

@[simp, grind =] theorem oneSubVFIEHCCLE_toContinuousLinearMap {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj : ∀ u : HCSpace D, u - (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) u = 0 → u = 0) :
    (oneSubVFIEHCCLE hD hk₁ hk₂ hinj : HCSpace D →L[ℂ] HCSpace D) =
      ContinuousLinearMap.id ℂ (HCSpace D) - (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) := by
  ext u; simp [sub_sub]

/-- Continuous `ℂ`-linear equivalence `HCSpace D ≃L[ℂ] HCSpace D` induced by triviality of the
homogeneous kernel on `C(Set.Icc a b, ℂ)`. -/
noncomputable def oneSubVFIEHCCLEOfIcc {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) +
        fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD)) f = 0 → f = 0) :
    HCSpace D ≃L[ℂ] HCSpace D :=
  oneSubVFIEHCCLE hD hk₁ hk₂ (trivial_kernel_hcSpace_of_icc hD hk₁ hk₂ hinj_icc)

/-- Definitional expansion of `oneSubVFIEHCCLEOfIcc`. -/
theorem oneSubVFIEHCCLEOfIcc_def {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) +
        fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD)) f = 0 → f = 0) :
    oneSubVFIEHCCLEOfIcc hD hk₁ hk₂ hinj_icc =
      oneSubVFIEHCCLE hD hk₁ hk₂ (trivial_kernel_hcSpace_of_icc hD hk₁ hk₂ hinj_icc) := by rfl

@[simp, grind =] theorem oneSubVFIEHCCLEOfIcc_apply {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) +
        fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD)) f = 0 → f = 0)
    (u : HCSpace D) :
    oneSubVFIEHCCLEOfIcc hD hk₁ hk₂ hinj_icc u =
      u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u := by
  simp [oneSubVFIEHCCLEOfIcc_def]

@[simp, grind =] theorem oneSubVFIEHCCLEOfIcc_toContinuousLinearMap {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) +
        fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD)) f = 0 → f = 0) :
    (oneSubVFIEHCCLEOfIcc hD hk₁ hk₂ hinj_icc : HCSpace D →L[ℂ] HCSpace D) =
      ContinuousLinearMap.id ℂ (HCSpace D) - (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) := by
  simp [oneSubVFIEHCCLEOfIcc_def]

/-- Unique solvability in `HCSpace D`: for every `g : HCSpace D`, the second-kind
Volterra–Fredholm equation `u - volterraHCCLM u - fredholmHCCLM u = g` has a unique solution
`u : HCSpace D`. -/
theorem existsUnique_vfie_hcSpace {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj : ∀ u : HCSpace D, u - (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) u = 0 → u = 0)
    (g : HCSpace D) :
    ∃! u : HCSpace D, u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u = g := by
  have _ : CompleteSpace (HCSpace D) := completeSpace_hcSpace hD.isOpen
  simpa only [add_apply, sub_sub] using
    ContinuousLinearMap.existsUnique_sub_eq_of_isCompactOperator_injective
      (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂)
      (isCompactOperator_volterraHCCLM_add_fredholmHCCLM hD hk₁ hk₂) hinj g

/-- Unique solvability in `HCSpace D` from real-interval kernel triviality. -/
theorem existsUnique_vfie_hcSpace_of_icc {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) +
        fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD)) f = 0 → f = 0)
    (g : HCSpace D) :
    ∃! u : HCSpace D, u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u = g :=
  existsUnique_vfie_hcSpace hD hk₁ hk₂ (trivial_kernel_hcSpace_of_icc hD hk₁ hk₂ hinj_icc) g

/-! ### 3. Endpoint-Hölder Regularity in `M_α(D)` (Theorem 6.4, lines 1301–1329) -/

private lemma norm_le_rpow_of_le_diam {x L α : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) (hL : 0 < L)
    (hα1 : α ≤ 1) : x ≤ L ^ (1 - α) * x ^ α := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · exact mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg le_rfl α)
  · calc x = x ^ ((1 - α) + α) := by rw [sub_add_cancel, Real.rpow_one]
      _ = x ^ (1 - α) * x ^ α := Real.rpow_add hx_pos (1 - α) α
      _ ≤ L ^ (1 - α) * x ^ α := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hx0 hxL (sub_nonneg.mpr hα1)) (Real.rpow_nonneg hx0 α)

private lemma memMAlpha_add {a b α : ℝ} {D : Set ℂ} {u v : HCSpace D}
    (hu : u.MemMAlpha a b α) (hv : v.MemMAlpha a b α) : (u + v).MemMAlpha a b α := by
  rw [HCSpace.memMAlpha_iff] at hu hv ⊢
  obtain ⟨C₁, hC₁⟩ := hu
  obtain ⟨C₂, hC₂⟩ := hv
  refine ⟨max C₁ 0 + max C₂ 0, fun z hz ↦ ?_⟩
  have h1a := (hC₁ z hz).1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
    (Real.rpow_nonneg (norm_nonneg _) α))
  have h2a := (hC₂ z hz).1.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
    (Real.rpow_nonneg (norm_nonneg _) α))
  have h1b := (hC₁ z hz).2.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
    (Real.rpow_nonneg (norm_nonneg _) α))
  have h2b := (hC₂ z hz).2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
    (Real.rpow_nonneg (norm_nonneg _) α))
  refine ⟨?_, ?_⟩
  · have hsub : hcEval (u + v) z - hcEval (u + v) a =
        (hcEval u z - hcEval u a) + (hcEval v z - hcEval v a) := by simp; ring
    rw [hsub, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1a h2a)
  · have hsub : hcEval (u + v) b - hcEval (u + v) z =
        (hcEval u b - hcEval u z) + (hcEval v b - hcEval v z) := by simp; ring
    rw [hsub, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1b h2b)

private lemma memMAlpha_volterraHCCLM {a b α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₁_α : IsUniformLeftMAlpha a b α D k₁) (u : HCSpace D) :
    (volterraHCCLM hD hk₁ u).MemMAlpha a b α := by
  obtain ⟨K, hK0, hK⟩ := hk₁.exists_norm_le hD.isBounded
  obtain ⟨C₁, hC₁0, hC₁⟩ := hk₁_α.exists_nonneg_closure_bound hα0.le
  obtain ⟨L, hL, hdiam⟩ := exists_diam_closure hD.isBounded
  set V : HCSpace D := volterraHCCLM hD hk₁ u
  let δ₀ : ℝ := (b - a) / 2
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith [hD.lt]
  have hδ₀_rpow : 0 < δ₀ ^ α := Real.rpow_pos_of_pos hδ₀ α
  let Ca : ℝ := K * ‖u‖ * L ^ (1 - α) + 2 * ‖V‖ / δ₀ ^ α
  let Cb : ℝ := C₁ * ‖u‖ * (b - a) + K * ‖u‖ * L ^ (1 - α) + 2 * ‖V‖ / δ₀ ^ α
  have hL_rpow : 0 ≤ L ^ (1 - α) := Real.rpow_nonneg hL.le _
  rw [HCSpace.memMAlpha_iff]
  refine ⟨max Ca Cb, fun z hz ↦ ?_⟩
  have hz_cl : z ∈ closure D := subset_closure hz
  refine ⟨?_, ?_⟩
  · have hle_Ca : ‖hcEval V z - hcEval V a‖ ≤ Ca * ‖z - a‖ ^ α := by
      by_cases hre : z.re ≤ (a + b) / 2
      · have hVz : hcEval V z = segIntegral a z (fun w ↦ k₁ z w * hcEval u w) := by
          rw [hcEval_volterraHCCLM_of_mem_closure hD hk₁ u hz_cl,
            complexVolterraIntegral_of_re_le _ hre]
        have hVa : hcEval V a = 0 := by
          rw [hcEval_volterraHCCLM_of_mem_closure hD hk₁ u hD.left_mem_closure,
            complexVolterraIntegral_left hD.le]
        rw [hVz, hVa, sub_zero]
        have hseg := norm_segIntegral_le (z₁ := a) (z₂ := z)
          (g := fun w ↦ k₁ z w * hcEval u w) (M := K * ‖u‖) fun s hs ↦ by
            have hw := hD.segment_left_mem_closure hz_cl hre hs
            rw [norm_mul]
            exact mul_le_mul (hK z hz_cl _ hw) (norm_hcEval_le u _) (norm_nonneg _) hK0
        have hrp := norm_le_rpow_of_le_diam (norm_nonneg (z - a))
          (hdiam z hz_cl a hD.left_mem_closure) hL hα1
        calc ‖segIntegral a z (fun w ↦ k₁ z w * hcEval u w)‖
            ≤ (K * ‖u‖) * (L ^ (1 - α) * ‖z - a‖ ^ α) :=
              hseg.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
          _ = (K * ‖u‖ * L ^ (1 - α)) * ‖z - a‖ ^ α := by ring
          _ ≤ Ca * ‖z - a‖ ^ α := mul_le_mul_of_nonneg_right
              (by dsimp [Ca]; exact le_add_of_nonneg_right (by positivity))
              (Real.rpow_nonneg (norm_nonneg _) α)
      · rw [not_le] at hre
        have hza_ge : δ₀ ≤ ‖z - a‖ := by
          have h1 : δ₀ ≤ (z - a).re := by simp [δ₀]; linarith
          exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (z - a)))
        have hrp_ge : δ₀ ^ α ≤ ‖z - a‖ ^ α := Real.rpow_le_rpow hδ₀.le hza_ge hα0.le
        have h2V : ‖hcEval V z - hcEval V a‖ ≤ 2 * ‖V‖ := by
          linarith [norm_sub_le (hcEval V z) (hcEval V a), norm_hcEval_le V z, norm_hcEval_le V a]
        calc ‖hcEval V z - hcEval V a‖
            ≤ (2 * ‖V‖ / δ₀ ^ α) * δ₀ ^ α := by
              have hne : δ₀ ^ α ≠ 0 := hδ₀_rpow.ne'
              exact h2V.trans_eq (by field_simp [hne])
          _ ≤ (2 * ‖V‖ / δ₀ ^ α) * ‖z - a‖ ^ α :=
              mul_le_mul_of_nonneg_left hrp_ge (by positivity)
          _ ≤ Ca * ‖z - a‖ ^ α := mul_le_mul_of_nonneg_right
              (by dsimp [Ca]; exact le_add_of_nonneg_left (by positivity))
              (Real.rpow_nonneg (norm_nonneg _) α)
    exact hle_Ca.trans (mul_le_mul_of_nonneg_right (le_max_left Ca Cb)
      (Real.rpow_nonneg (norm_nonneg _) α))
  · have hle_Cb : ‖hcEval V b - hcEval V z‖ ≤ Cb * ‖(b : ℂ) - z‖ ^ α := by
      by_cases hre : (a + b) / 2 ≤ z.re
      · have hVz : hcEval V z = segIntegral a b (fun w ↦ k₁ z w * hcEval u w) +
            segIntegral b z (fun w ↦ k₁ z w * hcEval u w) := by
          rw [hcEval_volterraHCCLM_of_mem_closure hD hk₁ u hz_cl]
          exact complexVolterraIntegral_of_re_ge hD
            ((hk₁.isMemHC_right hz_cl).mul (isMemHC_hcEval u)) hz_cl hre
        have hVb : hcEval V b = segIntegral a b (fun w ↦ k₁ b w * hcEval u w) := by
          rw [hcEval_volterraHCCLM_of_mem_closure hD hk₁ u hD.right_mem_closure]
          exact complexVolterraIntegral_right hD.lt _
        have hcont_ab : ∀ ζ ∈ closure D, ContinuousOn (fun s : ℝ ↦
            k₁ ζ (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b) *
              hcEval u (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b)) (Set.Icc 0 1) := fun ζ hζ ↦
          ((hk₁.isMemHC_right hζ).continuousOn.mul (continuousOn_hcEval u)).comp
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
              continuous_const).add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            fun s hs ↦ by
              have harg : ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b =
                  (((1 - s) * a + s * b : ℝ) : ℂ) := by push_cast; ring
              rw [harg]
              exact hD.mem_closure_of_mem_Icc ⟨by nlinarith [hs.1, hs.2, hD.lt],
                by nlinarith [hs.1, hs.2, hD.lt]⟩
        have hsplit : hcEval V b - hcEval V z =
            segIntegral a b (fun w ↦ (k₁ b w - k₁ z w) * hcEval u w) -
              segIntegral b z (fun w ↦ k₁ z w * hcEval u w) := by
          rw [hVb, hVz]
          have hsub := segIntegral_sub (z₁ := a) (z₂ := b)
            (g₁ := fun w ↦ k₁ b w * hcEval u w) (g₂ := fun w ↦ k₁ z w * hcEval u w)
            (hcont_ab b hD.right_mem_closure) (hcont_ab z hz_cl)
          have hcongr : (fun w ↦ (k₁ b w - k₁ z w) * hcEval u w) =
              fun w ↦ k₁ b w * hcEval u w - k₁ z w * hcEval u w := by ext w; ring
          rw [hcongr, hsub]; ring
        rw [hsplit]
        have hb1 : ‖segIntegral a b (fun w ↦ (k₁ b w - k₁ z w) * hcEval u w)‖ ≤
            (C₁ * ‖u‖ * (b - a)) * ‖(b : ℂ) - z‖ ^ α := by
          have hs1 := norm_segIntegral_le (z₁ := a) (z₂ := b)
            (g := fun w ↦ (k₁ b w - k₁ z w) * hcEval u w)
            (M := C₁ * ‖(b : ℂ) - z‖ ^ α * ‖u‖) fun s hs ↦ by
              have harg : ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b =
                  (((1 - s) * a + s * b : ℝ) : ℂ) := by push_cast; ring
              have hw : ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b ∈ closure D := by
                rw [harg]
                exact hD.mem_closure_of_mem_Icc ⟨by nlinarith [hs.1, hs.2, hD.lt],
                  by nlinarith [hs.1, hs.2, hD.lt]⟩
              rw [norm_mul]
              exact mul_le_mul ((hC₁ _ hw z hz_cl).2) (norm_hcEval_le u _) (norm_nonneg _)
                (mul_nonneg hC₁0 (Real.rpow_nonneg (norm_nonneg _) α))
          have hba_norm : ‖(b : ℂ) - a‖ = b - a := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hD.le)]
          rw [hba_norm] at hs1; exact hs1.trans_eq (by ring)
        have hb2 : ‖segIntegral b z (fun w ↦ k₁ z w * hcEval u w)‖ ≤
            (K * ‖u‖ * L ^ (1 - α)) * ‖(b : ℂ) - z‖ ^ α := by
          have hs2 := norm_segIntegral_le (z₁ := b) (z₂ := z)
            (g := fun w ↦ k₁ z w * hcEval u w) (M := K * ‖u‖) fun s hs ↦ by
              have hw := hD.segment_right_mem_closure hz_cl hre hs
              rw [norm_mul]
              exact mul_le_mul (hK z hz_cl _ hw) (norm_hcEval_le u _) (norm_nonneg _) hK0
          rw [norm_sub_rev z b] at hs2
          have hrp := norm_le_rpow_of_le_diam (norm_nonneg ((b : ℂ) - z))
            (hdiam b hD.right_mem_closure z hz_cl) hL hα1
          exact (hs2.trans (mul_le_mul_of_nonneg_left hrp (by positivity))).trans_eq (by ring)
        calc ‖segIntegral a b (fun w ↦ (k₁ b w - k₁ z w) * hcEval u w) -
              segIntegral b z (fun w ↦ k₁ z w * hcEval u w)‖
            ≤ (C₁ * ‖u‖ * (b - a) + K * ‖u‖ * L ^ (1 - α)) * ‖(b : ℂ) - z‖ ^ α := by
              linarith [norm_sub_le (segIntegral a b (fun w ↦ (k₁ b w - k₁ z w) * hcEval u w))
                (segIntegral b z (fun w ↦ k₁ z w * hcEval u w))]
          _ ≤ Cb * ‖(b : ℂ) - z‖ ^ α := mul_le_mul_of_nonneg_right
              (by dsimp [Cb]; exact le_add_of_nonneg_right (by positivity))
              (Real.rpow_nonneg (norm_nonneg _) α)
      · rw [not_le] at hre
        have hbz_ge : δ₀ ≤ ‖(b : ℂ) - z‖ := by
          have h1 : δ₀ ≤ ((b : ℂ) - z).re := by simp [δ₀]; linarith
          exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm ((b : ℂ) - z)))
        have hrp_ge : δ₀ ^ α ≤ ‖(b : ℂ) - z‖ ^ α := Real.rpow_le_rpow hδ₀.le hbz_ge hα0.le
        have h2V : ‖hcEval V b - hcEval V z‖ ≤ 2 * ‖V‖ := by
          linarith [norm_sub_le (hcEval V b) (hcEval V z), norm_hcEval_le V b, norm_hcEval_le V z]
        calc ‖hcEval V b - hcEval V z‖
            ≤ (2 * ‖V‖ / δ₀ ^ α) * δ₀ ^ α := by
              have hne : δ₀ ^ α ≠ 0 := hδ₀_rpow.ne'
              exact h2V.trans_eq (by field_simp [hne])
          _ ≤ (2 * ‖V‖ / δ₀ ^ α) * ‖(b : ℂ) - z‖ ^ α :=
              mul_le_mul_of_nonneg_left hrp_ge (by positivity)
          _ ≤ Cb * ‖(b : ℂ) - z‖ ^ α := mul_le_mul_of_nonneg_right
              (by
                dsimp [Cb]
                have := sub_nonneg.mpr hD.le
                exact le_add_of_nonneg_left (by positivity))
              (Real.rpow_nonneg (norm_nonneg _) α)
    exact hle_Cb.trans (mul_le_mul_of_nonneg_right (le_max_right Ca Cb)
      (Real.rpow_nonneg (norm_nonneg _) α))

private lemma memMAlpha_fredholmHCCLM {a b α : ℝ} (hα0 : 0 < α) {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₂ : ℂ → ℂ → ℂ}
    (hk₂ : IsUniformKernelHC D k₂) (hk₂_α : IsUniformLeftMAlpha a b α D k₂) (u : HCSpace D) :
    (fredholmHCCLM hD hk₂ u).MemMAlpha a b α := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := hk₂_α.exists_nonneg_closure_bound hα0.le
  rw [HCSpace.memMAlpha_iff]
  refine ⟨C₂ * ‖u‖ * (b - a), fun z hz ↦ ?_⟩
  have hz_cl : z ∈ closure D := subset_closure hz
  have hi : ∀ ζ ∈ closure D, IntervalIntegrable (fun s : ℝ ↦ k₂ ζ (s : ℂ) * hcEval u (s : ℂ))
      MeasureTheory.volume a b := fun ζ hζ ↦
    ((((hk₂.isMemHC_right hζ).continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun _ hs ↦ hD.mem_closure_of_mem_Icc hs).mul
      ((continuousOn_hcEval u).comp Complex.continuous_ofReal.continuousOn
        fun _ hs ↦ hD.mem_closure_of_mem_Icc hs)).mono
      (by rw [uIcc_of_le hD.le])).intervalIntegrable
  refine ⟨?_, ?_⟩
  · rw [hcEval_fredholmHCCLM_of_mem_closure hD hk₂ u hz_cl,
      hcEval_fredholmHCCLM_of_mem_closure hD hk₂ u hD.left_mem_closure,
      ← intervalIntegral.integral_sub (hi z hz_cl) (hi a hD.left_mem_closure)]
    have hb : ‖∫ s in a..b, (k₂ z (s : ℂ) * hcEval u (s : ℂ) -
        k₂ a (s : ℂ) * hcEval u (s : ℂ))‖ ≤ (C₂ * ‖z - a‖ ^ α * ‖u‖) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        have hsIcc : s ∈ Set.Icc a b := by rw [← uIcc_of_le hD.le]; exact uIoc_subset_uIcc hs
        rw [← sub_mul, norm_mul]
        exact mul_le_mul ((hC₂ s (hD.mem_closure_of_mem_Icc hsIcc) z hz_cl).1)
          (norm_hcEval_le u s) (norm_nonneg _)
          (mul_nonneg hC₂0 (Real.rpow_nonneg (norm_nonneg _) α))
    rw [abs_of_nonneg (sub_nonneg.mpr hD.le)] at hb
    exact hb.trans_eq (by ring)
  · rw [hcEval_fredholmHCCLM_of_mem_closure hD hk₂ u hD.right_mem_closure,
      hcEval_fredholmHCCLM_of_mem_closure hD hk₂ u hz_cl,
      ← intervalIntegral.integral_sub (hi b hD.right_mem_closure) (hi z hz_cl)]
    have hb : ‖∫ s in a..b, (k₂ b (s : ℂ) * hcEval u (s : ℂ) -
        k₂ z (s : ℂ) * hcEval u (s : ℂ))‖ ≤ (C₂ * ‖(b : ℂ) - z‖ ^ α * ‖u‖) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        have hsIcc : s ∈ Set.Icc a b := by rw [← uIcc_of_le hD.le]; exact uIoc_subset_uIcc hs
        rw [← sub_mul, norm_mul]
        exact mul_le_mul ((hC₂ s (hD.mem_closure_of_mem_Icc hsIcc) z hz_cl).2)
          (norm_hcEval_le u s) (norm_nonneg _)
          (mul_nonneg hC₂0 (Real.rpow_nonneg (norm_nonneg _) α))
    rw [abs_of_nonneg (sub_nonneg.mpr hD.le)] at hb
    exact hb.trans_eq (by ring)

/-- Endpoint-Hölder bootstrap (`M_α(D)` regularity): for `0 < α ≤ 1`, if `g.MemMAlpha a b α`,
`IsUniformLeftMAlpha a b α D k₁`, `IsUniformLeftMAlpha a b α D k₂`, and
`u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u = g`, then `u.MemMAlpha a b α`. -/
theorem memMAlpha_of_vfie_eq {a b α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hk₁_α : IsUniformLeftMAlpha a b α D k₁) (hk₂_α : IsUniformLeftMAlpha a b α D k₂)
    {g u : HCSpace D} (hg : g.MemMAlpha a b α)
    (hu : u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u = g) :
    u.MemMAlpha a b α := by
  have hu_eq : u = (g + volterraHCCLM hD hk₁ u) + fredholmHCCLM hD hk₂ u := by
    calc u = (u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u) +
        volterraHCCLM hD hk₁ u + fredholmHCCLM hD hk₂ u := by abel
      _ = (g + volterraHCCLM hD hk₁ u) + fredholmHCCLM hD hk₂ u := by rw [hu]
  rw [hu_eq]
  exact memMAlpha_add (memMAlpha_add hg (memMAlpha_volterraHCCLM hα0 hα1 hD hk₁ hk₁_α u))
    (memMAlpha_fredholmHCCLM hα0 hD hk₂ hk₂_α u)

/-- Unique solvability in `M_α(D)`: under triviality of the homogeneous Volterra–Fredholm kernel on
`HCSpace D` and uniform `M_α(D)` regularity of `g`, `k₁(·, w)`, and `k₂(·, w)` (`0 < α ≤ 1`),
the Volterra–Fredholm equation has a unique solution `u ∈ M_α(D)`. -/
theorem existsUnique_vfie_memMAlpha {a b α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj : ∀ u : HCSpace D, u - (volterraHCCLM hD hk₁ + fredholmHCCLM hD hk₂) u = 0 → u = 0)
    (hk₁_α : IsUniformLeftMAlpha a b α D k₁) (hk₂_α : IsUniformLeftMAlpha a b α D k₂)
    {g : HCSpace D} (hg : g.MemMAlpha a b α) :
    ∃! u : HCSpace D, u.MemMAlpha a b α ∧
      u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u = g := by
  obtain ⟨u, hu_sol, hu_uniq⟩ := existsUnique_vfie_hcSpace hD hk₁ hk₂ hinj g
  exact ⟨u, ⟨memMAlpha_of_vfie_eq hα0 hα1 hD hk₁ hk₂ hk₁_α hk₂_α hg hu_sol, hu_sol⟩,
    fun v hv ↦ hu_uniq v hv.2⟩

/-- **Unique solvability in `M_α(D)` from real-interval kernel triviality**. -/
theorem existsUnique_vfie_memMAlpha_of_icc {a b α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) +
        fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD)) f = 0 → f = 0)
    (hk₁_α : IsUniformLeftMAlpha a b α D k₁) (hk₂_α : IsUniformLeftMAlpha a b α D k₂)
    {g : HCSpace D} (hg : g.MemMAlpha a b α) :
    ∃! u : HCSpace D, u.MemMAlpha a b α ∧
      u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u = g :=
  existsUnique_vfie_memMAlpha hα0 hα1 hD hk₁ hk₂
    (trivial_kernel_hcSpace_of_icc hD hk₁ hk₂ hinj_icc) hk₁_α hk₂_α hg

/-! ### 4. Compactness and Solvability on `C(Set.Icc a b, ℂ)` (`\label{thm:u-C}`, Theorem 6.5) -/

private lemma isCompactOperator_icc_of_arzela_ascoli {a b : ℝ}
    (T : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ))
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ t₁ t₂ : Set.Icc a b, dist t₁ t₂ < δ →
      ∀ f : C(Set.Icc a b, ℂ), ‖f‖ ≤ 1 → ‖T f t₁ - T f t₂‖ < ε) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
    (zero_lt_one : (0 : ℝ) < 1)).mpr ?_
  let e := (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc a b) ℂ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  refine BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℂ) ‖T‖) (isCompact_closedBall 0 ‖T‖) _ ?_ ?_
  · rintro _ x ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hf1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    change ‖T f x‖ ≤ ‖T‖
    exact (ContinuousMap.norm_coe_le_norm (T f) x).trans
      ((T.le_opNorm f).trans (by nlinarith [norm_nonneg T]))
  · refine equicontinuous_of_uniform_modulus _ fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hmod ε hε
    refine ⟨δ, hδ, fun x y hxy g ↦ ?_⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, hgeq⟩ := g.2
    have hf1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    rw [dist_eq_norm, ← hgeq]
    exact h x y hxy f hf1

private lemma continuous_kernel_icc_prod {a b : ℝ} {k : ℂ → ℂ → ℂ}
    (hk : ContinuousOn (Function.uncurry k)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    Continuous (fun p : Set.Icc a b × Set.Icc a b ↦ k (p.1 : ℝ) (p.2 : ℝ)) :=
  hk.comp_continuous
    ((Complex.continuous_ofReal.comp continuous_subtype_val).prodMap
      (Complex.continuous_ofReal.comp continuous_subtype_val))
    fun p ↦ ⟨⟨p.1, p.1.2, rfl⟩, ⟨p.2, p.2.2, rfl⟩⟩

/-- **Compactness of `volterraOpIcc` on `C(Set.Icc a b, ℂ)`**. -/
theorem isCompactOperator_volterraOpIcc {a b : ℝ} (hab : a ≤ b) {k₁ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    IsCompactOperator (volterraOpIcc a b hab k₁ hk₁) := by
  let _ : Nonempty (Set.Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have hκ := continuous_kernel_icc_prod hk₁
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hκ.continuousOn
  let K : ℝ := max C 0
  have hK0 : 0 ≤ K := le_max_right C 0
  have hK : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ‖k₁ t s‖ ≤ K := fun t ht s hs ↦
    (hC (⟨t, ht⟩, ⟨s, hs⟩) trivial).trans (le_max_left C 0)
  have huc := CompactSpace.uniformContinuous_of_continuous hκ
  refine isCompactOperator_icc_of_arzela_ascoli _ fun ε hε ↦ ?_
  let R : ℝ := (b - a) + 1
  have hR : 0 < R := by positivity
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuous_iff.mp huc (ε / (2 * R))
    (div_pos hε (mul_pos zero_lt_two hR))
  let δ₂ : ℝ := ε / (2 * (K + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (div_pos hε (by positivity)), fun t₁ t₂ hdist f hf1 ↦ ?_⟩
  have hdiff : ∀ s ∈ Set.Icc a b, ‖k₁ (t₁ : ℝ) s - k₁ (t₂ : ℝ) s‖ ≤ ε / (2 * R) := fun s hs ↦ by
    have hd : dist (t₁, (⟨s, hs⟩ : Set.Icc a b)) (t₂, ⟨s, hs⟩) < δ₁ := by
      simpa [Prod.dist_eq] using hdist.trans_le (min_le_left _ _)
    rw [← dist_eq_norm]; exact (huc_δ hd).le
  have hb := norm_volterra_sub_le_Icc hab hk₁ hK (by positivity) f t₁ t₂ hdiff
  rw [max_eq_left hK0] at hb
  have ht_lt : |(t₁ : ℝ) - (t₂ : ℝ)| < δ₂ := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hdist.trans_le (min_le_right _ _)
  have hp1 : ε / (2 * R) * ‖f‖ * (b - a) < ε / 2 := by
    calc ε / (2 * R) * ‖f‖ * (b - a)
        ≤ ε / (2 * R) * 1 * (b - a) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hf1 (by positivity)) (sub_nonneg.mpr hab)
      _ = (ε / 2) * ((b - a) / R) := by have : R ≠ 0 := hR.ne'; field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one hR).mpr (by dsimp [R]; linarith)) (half_pos hε)
      _ = ε / 2 := mul_one _
  have hp2 : K * ‖f‖ * |(t₁ : ℝ) - (t₂ : ℝ)| < ε / 2 := by
    calc K * ‖f‖ * |(t₁ : ℝ) - (t₂ : ℝ)|
        ≤ (K + 1) * |(t₁ : ℝ) - (t₂ : ℝ)| := mul_le_mul_of_nonneg_right
            (by nlinarith [norm_nonneg f]) (abs_nonneg _)
      _ < (K + 1) * δ₂ := mul_lt_mul_of_pos_left ht_lt (by positivity)
      _ = ε / 2 := by dsimp [δ₂]; have : K + 1 ≠ 0 := (by positivity); field_simp
  rw [volterraOpIcc_apply, volterraOpIcc_apply]; linarith

/-- **Compactness of `fredholmOpIcc` on `C(Set.Icc a b, ℂ)`**. -/
theorem isCompactOperator_fredholmOpIcc {a b : ℝ} (hab : a ≤ b) {k₂ : ℂ → ℂ → ℂ}
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    IsCompactOperator (fredholmOpIcc a b hab k₂ hk₂) := by
  have huc := CompactSpace.uniformContinuous_of_continuous (continuous_kernel_icc_prod hk₂)
  refine isCompactOperator_icc_of_arzela_ascoli _ fun ε hε ↦ ?_
  let R : ℝ := (b - a) + 1
  have hR : 0 < R := by positivity
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuous_iff.mp huc (ε / R) (div_pos hε hR)
  refine ⟨δ, hδ, fun t₁ t₂ hdist f hf1 ↦ ?_⟩
  have hdiff : ∀ s ∈ Set.Icc a b, ‖k₂ (t₁ : ℝ) s - k₂ (t₂ : ℝ) s‖ ≤ ε / R := fun s hs ↦ by
    have hd : dist (t₁, (⟨s, hs⟩ : Set.Icc a b)) (t₂, ⟨s, hs⟩) < δ := by
      simpa [Prod.dist_eq] using hdist
    rw [← dist_eq_norm]; exact (huc_δ hd).le
  have hb := norm_fredholm_sub_le_Icc hab hk₂ (by positivity) f t₁ t₂ hdiff
  rw [fredholmOpIcc_apply, fredholmOpIcc_apply]
  calc _ ≤ ε / R * ‖f‖ * (b - a) := hb
    _ ≤ ε / R * 1 * (b - a) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hf1 (by positivity)) (sub_nonneg.mpr hab)
    _ = ε * ((b - a) / R) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hR).mpr (by dsimp [R]; linarith)) hε
    _ = ε := mul_one _

/-- **Compactness of `volterraOpIcc + fredholmOpIcc` on `C(Set.Icc a b, ℂ)`**. -/
theorem isCompactOperator_volterraOpIcc_add_fredholmOpIcc {a b : ℝ} (hab : a ≤ b)
    {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b))) :
    IsCompactOperator (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂) :=
  (isCompactOperator_volterraOpIcc hab hk₁).add (isCompactOperator_fredholmOpIcc hab hk₂)

/-- Bounded inverse on `C(Set.Icc a b, ℂ)`: under triviality of the homogeneous Volterra–Fredholm
kernel on `C(Set.Icc a b, ℂ)`, `I - (volterraOpIcc + fredholmOpIcc)` is a continuous `ℂ`-linear
equivalence `C(Set.Icc a b, ℂ) ≃L[ℂ] C(Set.Icc a b, ℂ)`. -/
noncomputable def oneSubVFIECLE {a b : ℝ} (hab : a ≤ b) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hinj : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂) f = 0 → f = 0) :
    C(Set.Icc a b, ℂ) ≃L[ℂ] C(Set.Icc a b, ℂ) :=
  ContinuousLinearMap.oneSubCLEOfCompactInjective
    (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂)
    (isCompactOperator_volterraOpIcc_add_fredholmOpIcc hab hk₁ hk₂) hinj

/-- Definitional expansion of `oneSubVFIECLE`. -/
theorem oneSubVFIECLE_def {a b : ℝ} (hab : a ≤ b) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hinj : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂) f = 0 → f = 0) :
    oneSubVFIECLE hab hk₁ hk₂ hinj =
      ContinuousLinearMap.oneSubCLEOfCompactInjective
        (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂)
        (isCompactOperator_volterraOpIcc_add_fredholmOpIcc hab hk₁ hk₂) hinj := by rfl

@[simp, grind =] theorem oneSubVFIECLE_apply {a b : ℝ} (hab : a ≤ b) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hinj : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂) f = 0 → f = 0)
    (f : C(Set.Icc a b, ℂ)) :
    oneSubVFIECLE hab hk₁ hk₂ hinj f =
      f - volterraOpIcc a b hab k₁ hk₁ f - fredholmOpIcc a b hab k₂ hk₂ f := by
  rw [oneSubVFIECLE_def, ContinuousLinearMap.oneSubCLEOfCompactInjective_apply,
    add_apply, sub_sub]

@[simp, grind =] theorem oneSubVFIECLE_toContinuousLinearMap {a b : ℝ} (hab : a ≤ b)
    {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hinj : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂) f = 0 → f = 0) :
    (oneSubVFIECLE hab hk₁ hk₂ hinj : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ)) =
      ContinuousLinearMap.id ℂ C(Set.Icc a b, ℂ) -
        (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂) := by
  ext f; simp [sub_sub]

/-- Unique solvability in `C(Set.Icc a b, ℂ)`: for every `g : C(Set.Icc a b, ℂ)`,
`IsVFIESolutionIcc a b hab k₁ k₂ hk₁ hk₂ g u` holds for a unique `u : C(Set.Icc a b, ℂ)`. -/
theorem existsUnique_vfie_icc {a b : ℝ} (hab : a ≤ b) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hinj : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂) f = 0 → f = 0)
    (g : C(Set.Icc a b, ℂ)) :
    ∃! u : C(Set.Icc a b, ℂ), IsVFIESolutionIcc a b hab k₁ k₂ hk₁ hk₂ g u := by
  simpa only [isVFIESolutionIcc_iff] using
    ContinuousLinearMap.existsUnique_sub_eq_of_isCompactOperator_injective
      (volterraOpIcc a b hab k₁ hk₁ + fredholmOpIcc a b hab k₂ hk₂)
      (isCompactOperator_volterraOpIcc_add_fredholmOpIcc hab hk₁ hk₂) hinj g

/-- Restricting any `HCSpace D` solution of `u - volterraHCCLM u - fredholmHCCLM u = g` to `[a, b]`
yields the unique `C(Set.Icc a b, ℂ)` solution `(oneSubVFIECLE ...).symm (restrictIccCLM hD g)`. -/
theorem restrictIccCLM_eq_unique_vfie_icc {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) +
        fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD)) f = 0 → f = 0)
    {g u : HCSpace D} (hu : u - volterraHCCLM hD hk₁ u - fredholmHCCLM hD hk₂ u = g) :
    IsVFIESolutionIcc a b hD.le k₁ k₂ (hk₁.continuousOn_Icc_prod hD)
        (hk₂.continuousOn_Icc_prod hD) (restrictIccCLM hD g) (restrictIccCLM hD u) ∧
      restrictIccCLM hD u =
        (oneSubVFIECLE hD.le (hk₁.continuousOn_Icc_prod hD) (hk₂.continuousOn_Icc_prod hD)
          hinj_icc).symm (restrictIccCLM hD g) := by
  have hsol : IsVFIESolutionIcc a b hD.le k₁ k₂ (hk₁.continuousOn_Icc_prod hD)
      (hk₂.continuousOn_Icc_prod hD) (restrictIccCLM hD g) (restrictIccCLM hD u) := by
    rw [isVFIESolutionIcc_def]
    have h := congr_arg (restrictIccCLM hD) hu
    simpa [map_sub, restrictIccCLM_volterraHCCLM, restrictIccCLM_fredholmHCCLM] using h
  refine ⟨hsol, ?_⟩
  rw [oneSubVFIECLE_def, ← ContinuousLinearMap.sub_eq_iff_eq_oneSubCLEOfCompactInjective_symm]
  exact isVFIESolutionIcc_iff.mp hsol

@[simp, grind =] theorem restrictIccCLM_oneSubVFIEHCCLEOfIcc_symm {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : IsUniformKernelHC D k₁) (hk₂ : IsUniformKernelHC D k₂)
    (hinj_icc : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) +
        fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD)) f = 0 → f = 0)
    (g : HCSpace D) :
    restrictIccCLM hD ((oneSubVFIEHCCLEOfIcc hD hk₁ hk₂ hinj_icc).symm g) =
      (oneSubVFIECLE hD.le (hk₁.continuousOn_Icc_prod hD) (hk₂.continuousOn_Icc_prod hD)
        hinj_icc).symm (restrictIccCLM hD g) := by
  refine (restrictIccCLM_eq_unique_vfie_icc hD hk₁ hk₂ hinj_icc ?_).2
  have h := (oneSubVFIEHCCLEOfIcc hD hk₁ hk₂ hinj_icc).apply_symm_apply g
  rwa [oneSubVFIEHCCLEOfIcc_apply] at h

end Papers.arxiv_2503_11569
