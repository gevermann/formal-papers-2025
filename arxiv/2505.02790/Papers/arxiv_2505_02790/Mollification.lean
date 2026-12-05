module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# `C^{1,1}` Cutoffs and Smooth Bump Mollification

This module provides compactly supported `C^{1,1}` cutoffs and smooth shrinking-bump
mollifications with uniform `C^{1,1}` estimates for `arXiv:2505.02790`:

1. Elementary norm-difference bounds (`norm_smul_sub_smul_le`, `norm_clm_apply_sub_le`,
   `norm_clm_comp_sub_le`, `opNorm_smulRight_le'`).
2. `exists_compactSupport_c11_eqOn_closedBall`: extending any `C^{1,1}` map on `ball 0 R` to a
   compactly supported global `C^{1,1}` map with global Lipschitz constants for `g` and
   `fderiv ℝ g`.
3. Shrinking-bump mollification `mollify μ k g` (`C^∞`, compact support, commuting derivative
   `fderiv_mollify`, uniform norm and Lipschitz preservation, uniform convergence in `C¹`).

## Main declarations

- `Papers.arxiv_2505_02790.exists_compactSupport_c11_eqOn_closedBall`
- `Papers.arxiv_2505_02790.mollify`, `Papers.arxiv_2505_02790.contDiff_mollify`,
  `Papers.arxiv_2505_02790.hasCompactSupport_mollify`,
  `Papers.arxiv_2505_02790.fderiv_mollify`, `Papers.arxiv_2505_02790.norm_mollify_le`,
  `Papers.arxiv_2505_02790.lipschitzWith_mollify`,
  `Papers.arxiv_2505_02790.lipschitzWith_fderiv_mollify`,
  `Papers.arxiv_2505_02790.tendstoUniformly_mollify`,
  `Papers.arxiv_2505_02790.tendstoUniformly_fderiv_mollify`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Convolution NNReal Real Topology

namespace Papers.arxiv_2505_02790

/-! ### 1. Elementary Norm-Difference Helpers -/

section NormHelpers

theorem norm_smul_sub_smul_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (a₁ a₂ : ℝ) (b₁ b₂ : B) :
    ‖a₁ • b₁ - a₂ • b₂‖ ≤ |a₁ - a₂| * ‖b₁‖ + |a₂| * ‖b₁ - b₂‖ := by
  have h : a₁ • b₁ - a₂ • b₂ = (a₁ - a₂) • b₁ + a₂ • (b₁ - b₂) := by module
  rw [h]
  calc ‖(a₁ - a₂) • b₁ + a₂ • (b₁ - b₂)‖
      ≤ ‖(a₁ - a₂) • b₁‖ + ‖a₂ • (b₁ - b₂)‖ := norm_add_le _ _
    _ = |a₁ - a₂| * ‖b₁‖ + |a₂| * ‖b₁ - b₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem norm_clm_apply_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L₁ L₂ : E →L[ℝ] F) (x₁ x₂ : E) :
    ‖L₁ x₁ - L₂ x₂‖ ≤ ‖L₁ - L₂‖ * ‖x₁‖ + ‖L₂‖ * ‖x₁ - x₂‖ := by
  have h : L₁ x₁ - L₂ x₂ = (L₁ - L₂) x₁ + L₂ (x₁ - x₂) := by simp [map_sub]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add ((L₁ - L₂).le_opNorm _) (L₂.le_opNorm _))

theorem norm_clm_comp_sub_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A₁ A₂ : F →L[ℝ] G) (B₁ B₂ : E →L[ℝ] F) :
    ‖A₁.comp B₁ - A₂.comp B₂‖ ≤ ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖ := by
  have h : A₁.comp B₁ - A₂.comp B₂ = (A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂) := by
    apply ContinuousLinearMap.ext; intro v; simp
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))

theorem opNorm_smulRight_le' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] ℝ) (v : F) :
    ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ :=
  opNorm_le_bound _ (by positivity) fun w ↦ by
    rw [smulRight_apply, norm_smul]
    calc ‖L w‖ * ‖v‖ ≤ (‖L‖ * ‖w‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (L.le_opNorm w) (norm_nonneg v)
      _ = ‖L‖ * ‖v‖ * ‖w‖ := by ring

end NormHelpers

/-! ### 2. `C^{1,1}` Cutoff and Smooth Mollification -/

section C11Mollification

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ G] in
private theorem lipschitzWith_of_locallyLipschitzOn_tsupport_subset_ball
    {h : F → G} {R : ℝ} (hsupp : tsupport h ⊆ ball 0 R)
    (hloc : LocallyLipschitzOn Set.univ h) : ∃ L : ℝ≥0, LipschitzWith L h := by
  obtain ⟨L₁, hL₁⟩ := (hloc.mono (subset_univ _)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : F) (R + 1))
  have hcpt : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R) ((subset_tsupport h).trans (hsupp.trans ball_subset_closedBall))
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuous (continuousOn_univ.mp hloc.continuousOn)
  let L : ℝ≥0 := max L₁ ⟨max M 0, le_max_right _ _⟩
  have hzero : ∀ z : F, z ∉ ball (0 : F) R → h z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hsupp hm)
  have hnotB : ∀ z : F, z ∉ closedBall (0 : F) (R + 1) → z ∉ ball (0 : F) R := fun z hz hm ↦
    hz (ball_subset_closedBall (ball_subset_ball (by linarith) hm))
  have hcross : ∀ x y : F, x ∈ closedBall (0 : F) (R + 1) → y ∉ closedBall (0 : F) (R + 1) →
      dist (h x) (h y) ≤ (L : ℝ) * dist x y := fun x y _ hy ↦ by
    rw [hzero y (hnotB y hy), dist_zero_right]
    by_cases hxR : x ∈ ball (0 : F) R
    · have hdist : (1 : ℝ) ≤ dist x y := by
        have hx' : ‖x‖ < R := by simpa [mem_ball_zero_iff] using hxR
        have hy' : R + 1 < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy
        have htri : ‖y‖ - ‖x‖ ≤ dist x y := by
          rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le y x
        linarith
      have hML : M ≤ (L : ℝ) := (le_max_left M 0).trans <| by
        change ((⟨max M 0, le_max_right _ _⟩ : ℝ≥0) : ℝ) ≤ L
        exact_mod_cast le_max_right L₁ ⟨max M 0, le_max_right _ _⟩
      exact (hM x).trans (hML.trans (by nlinarith [L.coe_nonneg]))
    · rw [hzero x hxR, norm_zero]; positivity
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  by_cases hx : x ∈ closedBall (0 : F) (R + 1)
  · by_cases hy : y ∈ closedBall (0 : F) (R + 1)
    · exact (hL₁.dist_le_mul x hx y hy).trans
        (mul_le_mul_of_nonneg_right (mod_cast le_max_left L₁ _) dist_nonneg)
    · exact hcross x y hx hy
  · by_cases hy : y ∈ closedBall (0 : F) (R + 1)
    · rw [dist_comm, dist_comm x y]; exact hcross y x hy hx
    · rw [hzero x (hnotB x hx), hzero y (hnotB y hy), dist_self]; positivity

/-- A `C^{1,1}` map on `ball 0 R` admits a compactly supported global `C^{1,1}` cutoff `g` that
agrees with `f` on `closedBall 0 (R / 2)` and has global Lipschitz constants for `g` and
`fderiv ℝ g`. -/
theorem exists_compactSupport_c11_eqOn_closedBall {f : F → G} {R : ℝ} (hR : 0 < R)
    (hf : IsC11On f (ball 0 R)) :
    ∃ (g : F → G) (L₀ L₁ : ℝ≥0),
      HasCompactSupport g ∧ ContDiff ℝ 1 g ∧ LipschitzWith L₀ g ∧
      LipschitzWith L₁ (fderiv ℝ g) ∧
      (∀ x ∈ closedBall (0 : F) (R / 2), g x = f x) ∧
      tsupport g ⊆ ball (0 : F) R := by
  rw [isC11On_iff] at hf
  obtain ⟨ψ, hψ_smooth, _, hψ_one, hψ_cpt, hψ_supp⟩ :=
    (isCompact_closedBall (0 : F) (R / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hR))
  let g : F → G := fun x ↦ ψ x • f x
  have hg_supp : tsupport g ⊆ ball (0 : F) R := (tsupport_smul_subset_left ψ f).trans hψ_supp
  have hg_cpt : HasCompactSupport g := hψ_cpt.smul_right
  have hψ1 : ContDiff ℝ 1 ψ := hψ_smooth.of_le (by norm_num)
  have hg_c1 : ContDiff ℝ 1 g :=
    hf.1.contDiff_smul_of_tsupport_subset isOpen_ball hψ1.contDiffOn hψ_supp
  have hg_eq : ∀ x ∈ closedBall (0 : F) (R / 2), g x = f x := fun x hx ↦ by
    have h1 : ψ x = 1 := interior_subset (hψ_one hx)
    simp [g, h1]
  have hg_lip : ∃ L₀ : ℝ≥0, LipschitzWith L₀ g := by
    obtain ⟨M, hM⟩ :=
      (hg_cpt.fderiv ℝ).exists_bound_of_continuous (hg_c1.continuous_fderiv one_ne_zero)
    refine ⟨⟨max M 0, le_max_right _ _⟩,
      lipschitzWith_of_nnNorm_fderiv_le hg_c1.differentiable_one fun x ↦ ?_⟩
    exact_mod_cast (hM x).trans (le_max_left M 0)
  have hdg_loc : LocallyLipschitzOn Set.univ (fderiv ℝ g) := by
    intro x _
    by_cases hx : x ∈ tsupport ψ
    · obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp isOpen_ball x (hψ_supp hx)
      have hcb : closedBall x (r / 2) ⊆ ball (0 : F) R :=
        (closedBall_subset_ball (half_lt_self hr)).trans hrB
      have hK : IsCompact (closedBall x (r / 2)) := isCompact_closedBall x (r / 2)
      obtain ⟨Kψ, hKψ⟩ := ((hψ1.contDiffOn.locallyLipschitzOn (convex_ball 0 R)).mono
        hcb).exists_lipschitzOnWith_of_compact hK
      obtain ⟨Kdψ, hKdψ⟩ := ((((hψ_smooth.fderiv_right (m := (1 : ℕ∞ω))
        (by norm_num)).contDiffOn).locallyLipschitzOn (convex_ball 0 R)).mono
        hcb).exists_lipschitzOnWith_of_compact hK
      obtain ⟨Kf, hKf⟩ := ((hf.1.locallyLipschitzOn (convex_ball 0 R)).mono
        hcb).exists_lipschitzOnWith_of_compact hK
      obtain ⟨Kdf, hKdf⟩ := (hf.2.mono hcb).exists_lipschitzOnWith_of_compact hK
      obtain ⟨Mψ, hMψ⟩ := hK.exists_bound_of_continuousOn hKψ.continuousOn
      obtain ⟨Mdψ, hMdψ⟩ := hK.exists_bound_of_continuousOn hKdψ.continuousOn
      obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hKf.continuousOn
      obtain ⟨Mdf, hMdf⟩ := hK.exists_bound_of_continuousOn hKdf.continuousOn
      have hform : ∀ y ∈ closedBall x (r / 2),
          fderiv ℝ g y = ψ y • fderiv ℝ f y + (fderiv ℝ ψ y).smulRight (f y) := fun y hy ↦ by
        have hfy := (hf.1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (hcb hy))
        exact (hψ1.differentiable_one.differentiableAt.hasFDerivAt.smul hfy.hasFDerivAt).fderiv
      let C : ℝ := max Mψ 0 * (Kdf : ℝ) + (Kψ : ℝ) * max Mdf 0 +
        max Mdψ 0 * (Kf : ℝ) + (Kdψ : ℝ) * max Mf 0
      refine ⟨⟨C, by positivity⟩, closedBall x (r / 2),
        nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hr)),
        LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
      rw [hform y hy, hform z hz, dist_eq_norm]
      have h1 : ‖(fderiv ℝ ψ y).smulRight (f y) - (fderiv ℝ ψ z).smulRight (f z)‖ ≤
          (max Mdψ 0 * (Kf : ℝ) + (Kdψ : ℝ) * max Mf 0) * dist y z := by
        have hs : (fderiv ℝ ψ y).smulRight (f y) - (fderiv ℝ ψ z).smulRight (f z) =
            (fderiv ℝ ψ y).smulRight (f y - f z) +
              (fderiv ℝ ψ y - fderiv ℝ ψ z).smulRight (f z) := by
          apply ContinuousLinearMap.ext; intro v; simp [sub_smul, smul_sub]
        rw [hs]
        calc ‖(fderiv ℝ ψ y).smulRight (f y - f z) +
                (fderiv ℝ ψ y - fderiv ℝ ψ z).smulRight (f z)‖
            ≤ ‖fderiv ℝ ψ y‖ * ‖f y - f z‖ + ‖fderiv ℝ ψ y - fderiv ℝ ψ z‖ * ‖f z‖ :=
              (norm_add_le _ _).trans (add_le_add (opNorm_smulRight_le' _ _)
                (opNorm_smulRight_le' _ _))
          _ ≤ max Mdψ 0 * ((Kf : ℝ) * dist y z) + ((Kdψ : ℝ) * dist y z) * max Mf 0 := by
              gcongr
              · exact (hMdψ y hy).trans (le_max_left _ _)
              · simpa only [dist_eq_norm] using hKf.dist_le_mul y hy z hz
              · simpa only [dist_eq_norm] using hKdψ.dist_le_mul y hy z hz
              · exact (hMf z hz).trans (le_max_left _ _)
          _ = (max Mdψ 0 * (Kf : ℝ) + (Kdψ : ℝ) * max Mf 0) * dist y z := by ring
      have h2 : ‖ψ y • fderiv ℝ f y - ψ z • fderiv ℝ f z‖ ≤
          (max Mψ 0 * (Kdf : ℝ) + (Kψ : ℝ) * max Mdf 0) * dist y z := by
        calc ‖ψ y • fderiv ℝ f y - ψ z • fderiv ℝ f z‖
            ≤ |ψ y - ψ z| * ‖fderiv ℝ f y‖ + |ψ z| * ‖fderiv ℝ f y - fderiv ℝ f z‖ :=
              norm_smul_sub_smul_le _ _ _ _
          _ ≤ ((Kψ : ℝ) * dist y z) * max Mdf 0 + max Mψ 0 * ((Kdf : ℝ) * dist y z) := by
              gcongr
              · simpa only [Real.dist_eq] using hKψ.dist_le_mul y hy z hz
              · exact (hMdf y hy).trans (le_max_left _ _)
              · rw [← Real.norm_eq_abs]; exact (hMψ z hz).trans (le_max_left _ _)
              · simpa only [dist_eq_norm] using hKdf.dist_le_mul y hy z hz
          _ = (max Mψ 0 * (Kdf : ℝ) + (Kψ : ℝ) * max Mdf 0) * dist y z := by ring
      have hsplit : ψ y • fderiv ℝ f y + (fderiv ℝ ψ y).smulRight (f y) -
          (ψ z • fderiv ℝ f z + (fderiv ℝ ψ z).smulRight (f z)) =
          (ψ y • fderiv ℝ f y - ψ z • fderiv ℝ f z) +
            ((fderiv ℝ ψ y).smulRight (f y) - (fderiv ℝ ψ z).smulRight (f z)) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (by change _ ≤ C * dist y z; dsimp only [C]; linarith)
    · refine ⟨0, (tsupport ψ)ᶜ, nhdsWithin_le_nhds ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx),
        LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
      have h0 : ∀ w ∈ (tsupport ψ)ᶜ, fderiv ℝ g w = 0 := fun w hw ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hw ((tsupport_fderiv_subset ℝ).trans (tsupport_smul_subset_left ψ f) hm)
      simp [h0 y hy, h0 z hz]
  obtain ⟨L₀, hL₀⟩ := hg_lip
  obtain ⟨L₁, hL₁⟩ := lipschitzWith_of_locallyLipschitzOn_tsupport_subset_ball
    ((tsupport_fderiv_subset ℝ).trans hg_supp) hdg_loc
  exact ⟨g, L₀, L₁, hg_cpt, hg_c1, hL₀, hL₁, hg_eq, hg_supp⟩

variable [MeasurableSpace F]

/-- Standard normalized-bump mollification of `g : F → G` at scale `k : ℕ` using a Haar measure
`μ` on `F`. -/
def mollify (μ : Measure F) (k : ℕ) (g : F → G) : F → G :=
  ((ContDiffBump.shrinking (c := (0 : F)) (one_pos : (0 : ℝ) < 1) k).normed μ)
    ⋆[lsmul ℝ ℝ, μ] g

/-- Definitional formula for `mollify`. -/
theorem mollify_def (μ : Measure F) (k : ℕ) (g : F → G) :
    mollify μ k g =
      ((ContDiffBump.shrinking (c := (0 : F)) (one_pos : (0 : ℝ) < 1) k).normed μ)
        ⋆[lsmul ℝ ℝ, μ] g := by rfl

/-- Evaluation formula for `mollify`. -/
@[simp, grind =]
theorem mollify_apply (μ : Measure F) (k : ℕ) (g : F → G) (x : F) :
    mollify μ k g x =
      (((ContDiffBump.shrinking (c := (0 : F)) (one_pos : (0 : ℝ) < 1) k).normed μ)
        ⋆[lsmul ℝ ℝ, μ] g) x := by rfl

variable [BorelSpace F]

/-- `mollify μ k g` is smooth (`C^∞`) whenever `g` is locally integrable. -/
theorem contDiff_mollify {μ : Measure F} [μ.IsAddHaarMeasure] (k : ℕ) {g : F → G}
    (hg : LocallyIntegrable g μ) : ContDiff ℝ ∞ (mollify μ k g) := by
  let ρ := ContDiffBump.shrinking (c := (0 : F)) (one_pos : (0 : ℝ) < 1) k
  exact ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed hg

/-- `mollify μ k g` has compact support whenever `g` has compact support. -/
theorem hasCompactSupport_mollify {μ : Measure F} [μ.IsAddHaarMeasure] (k : ℕ) {g : F → G}
    (hg : HasCompactSupport g) : HasCompactSupport (mollify μ k g) := by
  let ρ := ContDiffBump.shrinking (c := (0 : F)) (one_pos : (0 : ℝ) < 1) k
  exact ρ.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hg

/-- The Fréchet derivative commutes with `mollify` on compactly supported `C¹` maps. -/
theorem fderiv_mollify {μ : Measure F} [μ.IsAddHaarMeasure] (k : ℕ) {g : F → G}
    (hgc : HasCompactSupport g) (hg1 : ContDiff ℝ 1 g) :
    fderiv ℝ (mollify μ k g) = mollify μ k (fderiv ℝ g) := by
  let ρ := ContDiffBump.shrinking (c := (0 : F)) (one_pos : (0 : ℝ) < 1) k
  have hL : (lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).precompR F =
      (lsmul ℝ ℝ : ℝ →L[ℝ] (F →L[ℝ] G) →L[ℝ] (F →L[ℝ] G)) := by ext a A; simp
  funext x
  have hloc : LocallyIntegrable (ρ.normed μ) μ := (ρ.continuous_normed (μ := μ)).locallyIntegrable
  simpa only [mollify_def, hL] using
    (hgc.hasFDerivAt_convolution_right (L := lsmul ℝ ℝ) (μ := μ) hloc hg1 x).fderiv

/-- `mollify μ k g` preserves uniform norm bounds independently of `k`. -/
theorem norm_mollify_le {μ : Measure F} [μ.IsAddHaarMeasure] (k : ℕ) {g : F → G} {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (x : F) : ‖mollify μ k g x‖ ≤ M :=
  (ContDiffBump.shrinking (c := (0 : F)) (one_pos : (0 : ℝ) < 1) k).norm_normed_convolution_le hM x

/-- `mollify μ k g` preserves the global Lipschitz constant independently of `k`. -/
theorem lipschitzWith_mollify {μ : Measure F} [μ.IsAddHaarMeasure] (k : ℕ) {g : F → G} {L : ℝ≥0}
    (hg : LipschitzWith L g) : LipschitzWith L (mollify μ k g) :=
  hg.normed_convolution (ContDiffBump.shrinking (c := (0 : F)) (one_pos : (0 : ℝ) < 1) k)

/-- `fderiv ℝ (mollify μ k g)` preserves the global Lipschitz constant of `fderiv ℝ g`
independently of `k`. -/
theorem lipschitzWith_fderiv_mollify {μ : Measure F} [μ.IsAddHaarMeasure]
    (k : ℕ) {g : F → G} {L : ℝ≥0} (hgc : HasCompactSupport g) (hg1 : ContDiff ℝ 1 g)
    (hdg : LipschitzWith L (fderiv ℝ g)) : LipschitzWith L (fderiv ℝ (mollify μ k g)) := by
  rw [fderiv_mollify k hgc hg1]; exact lipschitzWith_mollify k hdg

/-- `mollify μ k g` converges uniformly to `g` as `k → ∞` for uniformly continuous `g`. -/
theorem tendstoUniformly_mollify [CompleteSpace G] {μ : Measure F} [μ.IsAddHaarMeasure]
    {g : F → G} (hg : UniformContinuous g) :
    TendstoUniformly (fun k ↦ mollify μ k g) g atTop :=
  ContDiffBump.tendstoUniformly_normed_convolution
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : F)) (one_pos : (0 : ℝ) < 1)) hg

/-- `fderiv ℝ (mollify μ k g)` converges uniformly to `fderiv ℝ g` as `k → ∞` when `g` is compactly
supported `C¹` with uniformly continuous derivative. -/
theorem tendstoUniformly_fderiv_mollify [CompleteSpace G] {μ : Measure F} [μ.IsAddHaarMeasure]
    {g : F → G} (hgc : HasCompactSupport g) (hg1 : ContDiff ℝ 1 g)
    (hdg : UniformContinuous (fderiv ℝ g)) :
    TendstoUniformly (fun k ↦ fderiv ℝ (mollify μ k g)) (fderiv ℝ g) atTop := by
  have h : (fun k ↦ fderiv ℝ (mollify μ k g)) = (fun k ↦ mollify μ k (fderiv ℝ g)) := by
    funext k; exact fderiv_mollify k hgc hg1
  rw [h]; exact tendstoUniformly_mollify hdg

end C11Mollification

end Papers.arxiv_2505_02790
