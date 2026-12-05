module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2507_21227.CharacteristicFubini

/-!
# Tethered Energy Monotonicity, Mixed Partials, and Spatial L^∞ Bounds

Symmetry of mixed partials `∂_λ ∂_τ u = ∂_τ ∂_λ u` for `C^2` functions on `J × [0, 1]`,
tethered energy derivative and monotonicity `H_σ(τ₂) ≤ H_σ(τ₁)` for `IsSolutionIBVP2` when
`K̇ ≥ 0`, and spatial `L^∞([0, 1])` bounds via `‖u'(τ, ·)‖_{L^2}`, formalized from Simão Correia,
José Natário, and Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*,
`arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».mixed_partial_eq`: equality of mixed second partials
  `∂_λ ∂_τ u = ∂_τ ∂_λ u` on `J × [0, 1]` for `C^2` functions.
- `Papers.«arxiv-2507.21227».hasDerivAt_tetheredEnergy_interior`,
  `Papers.«arxiv-2507.21227».tetheredEnergy_sub_tetheredEnergy_eq_on_strip`,
  `Papers.«arxiv-2507.21227».tetheredEnergy_sub_tetheredEnergy_eq`,
  `Papers.«arxiv-2507.21227».hasDerivWithinAt_tetheredEnergy`,
  `Papers.«arxiv-2507.21227».tetheredEnergy_antitone`: tethered energy identity, derivative, and
  monotonicity for `IsSolutionIBVP2`.
- `Papers.«arxiv-2507.21227».abs_le_cosh`,
  `Papers.«arxiv-2507.21227».spatialSupNorm_sq_le_l2_of_bdry_zero`,
  `Papers.«arxiv-2507.21227».spatialSupNorm_le_cosh_add_sqrt_l2`: spatial `L^∞` vs `L^2` bounds.

## Source correspondence

- `Expanding_rod.tex`, Section 3 (`\label{section3}`): `L^∞` bound `\label{Linftybound}`.
- `Expanding_rod.tex`, Section 5 (`\label{section5}`): tethered energy monotonicity and
  `L^∞`–`cosh` estimate.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Mixed Partial Symmetry and Tethered Energy Identity -/

/-- Symmetry of mixed second partial derivatives `∂_λ ∂_τ u = ∂_τ ∂_λ u` for any `C^2`
function on `J ×ˢ rodInterval`, where `J` is convex with nonempty interior. -/
theorem mixed_partial_eq {J : Set ℝ} (hJconv : Convex ℝ J) (hJint : (interior J).Nonempty)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (J ×ˢ rodInterval)) {p : ℝ × ℝ}
    (hp : p ∈ J ×ˢ rodInterval) :
    partialLambda (partialTauOn J u) p = partialTauOn J (partialLambda u) p := by
  let S := J ×ˢ rodInterval
  have hJ := uniqueDiffOn_convex hJconv hJint; have hS := hJ.prod uniqueDiffOn_rodInterval
  have hu1 : ContDiffOn ℝ 1 u S := hu.of_le one_le_two
  have hdf1 : ContDiffOn ℝ 1 (fderivWithin ℝ u S) S := hu.fderivWithin hS (m := 1) (by norm_num)
  have htau_c1 : ContDiffOn ℝ 1 (partialTauOn J u) S :=
    (hdf1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
      fun _ hq ↦ partialTauOn_eq_fderivWithin hJ hu1 hq
  have hlam_c1 : ContDiffOn ℝ 1 (partialLambda u) S :=
    (hdf1.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr
      fun _ hq ↦ partialLambda_eq_fderivWithin hu1 hq
  have hSint : (interior S).Nonempty := by
    rw [interior_prod_eq]
    exact hJint.prod (by
      rw [rodInterval_def, interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
  have hScl : S ⊆ closure (interior S) := by
    rw [(hJconv.prod convex_rodInterval).closure_interior_eq_closure_of_nonempty_interior hSint]
    exact subset_closure
  have hsymm := (hu p hp).isSymmSndFDerivWithinAt (by norm_num) hS (hScl hp) hp
  have happ : ∀ (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ), Set.EqOn g (fun q ↦ fderivWithin ℝ u S q v) S →
      HasFDerivWithinAt g ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderivWithin ℝ (fderivWithin ℝ u S) S p)) S p := fun v g hfeq ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasFDerivWithinAt p
      (hdf1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨S, self_mem_nhdsWithin, hfeq⟩) (hfeq hp)
  have h1 : partialLambda (partialTauOn J u) p =
      fderivWithin ℝ (fderivWithin ℝ u S) S p (0, 1) (1, 0) := by
    rw [partialLambda_eq_fderivWithin htau_c1 hp, (happ (1, 0) _
      fun q hq ↦ partialTauOn_eq_fderivWithin hJ hu1 hq).fderivWithin (hS p hp)]; rfl
  have h2 : partialTauOn J (partialLambda u) p =
      fderivWithin ℝ (fderivWithin ℝ u S) S p (1, 0) (0, 1) := by
    rw [partialTauOn_eq_fderivWithin hJ hlam_c1 hp, (happ (0, 1) _
      fun q hq ↦ partialLambda_eq_fderivWithin hu1 hq).fderivWithin (hS p hp)]; rfl
  rw [h1, h2]; exact hsymm.eq (0, 1) (1, 0)

/-- Interior time derivative of `tetheredEnergy` at any `0 < τ` in `timeInterval T`. -/
theorem hasDerivAt_tetheredEnergy_interior {σ : ℝ} {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP2 σ K T u) (hK : ContDiffOn ℝ 1 K (stripDomain T))
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_mem : τ ∈ timeInterval T) :
    HasDerivAt (tetheredEnergy σ (timeInterval T) K u)
      (-∫ y in (0 : ℝ)..1,
        partialTauOn (timeInterval T) K (τ, y) * Real.exp (-2 * u (τ, y))) τ := by
  let J : Set ℝ := timeInterval T; let S : Set (ℝ × ℝ) := J ×ˢ rodInterval
  have hJ := uniqueDiffOn_timeInterval hu.pos_T; have hS := hJ.prod uniqueDiffOn_rodInterval
  have hu2 : ContDiffOn ℝ 2 u S := by
    change ContDiffOn ℝ 2 u (timeInterval T ×ˢ rodInterval)
    rw [← stripDomain_def T]; exact hu.contDiffOn
  have hu1 : ContDiffOn ℝ 1 u S := hu2.of_le one_le_two
  have hK1 : ContDiffOn ℝ 1 K S := by
    change ContDiffOn ℝ 1 K (timeInterval T ×ˢ rodInterval); rw [← stripDomain_def T]; exact hK
  have hdf1 : ContDiffOn ℝ 1 (fderivWithin ℝ u S) S := hu2.fderivWithin hS (m := 1) (by norm_num)
  have htau_c1 : ContDiffOn ℝ 1 (partialTauOn J u) S :=
    (hdf1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
      fun _ hp ↦ partialTauOn_eq_fderivWithin hJ hu1 hp
  have hlam_c1 : ContDiffOn ℝ 1 (partialLambda u) S :=
    (hdf1.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr
      fun _ hp ↦ partialLambda_eq_fderivWithin hu1 hp
  have hτ_int : τ ∈ interior J := by
    change τ ∈ interior (timeInterval T)
    rcases eq_or_ne T ⊤ with rfl | hne
    · rwa [timeInterval_top, interior_Ici]
    · have hTeq : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hne).symm
      have hmem : τ ∈ Set.Ico 0 T.toReal := by
        have hτ' : τ ∈ timeInterval T := hτ_mem; rwa [hTeq, timeInterval_ofReal] at hτ'
      rw [hTeq, timeInterval_ofReal, interior_Ico]; exact ⟨hτ_pos, hmem.2⟩
  obtain ⟨δ, hδpos, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior τ hτ_int
  let δ' : ℝ := δ / 2; have hδ'pos : 0 < δ' := half_pos hδpos
  have hIcc_J : Set.Icc (τ - δ') (τ + δ') ⊆ J := fun s hs ↦
    (hball_sub.trans interior_subset) (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; dsimp only [δ'] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  have hIoo_mem : Set.Ioo (τ - δ') (τ + δ') ∈ 𝓝 τ := Ioo_mem_nhds (by linarith) (by linarith)
  have hIcc_nhds : Set.Icc (τ - δ') (τ + δ') ∈ 𝓝 τ := Icc_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℝ := fun s y ↦
    partialTauOn J u (s, y) ^ 2 + partialLambda u (s, y) ^ 2 - K (s, y) * Real.exp (-2 * u (s, y))
  let F' : ℝ → ℝ → ℝ := fun s y ↦
    2 * partialTauOn J u (s, y) * partialTauSqOn J u (s, y) +
      2 * partialLambda u (s, y) * partialTauOn J (partialLambda u) (s, y) -
      (partialTauOn J K (s, y) * Real.exp (-2 * u (s, y)) -
        2 * partialTauOn J u (s, y) * (K (s, y) * Real.exp (-2 * u (s, y))))
  have hexp : ContinuousOn (fun p ↦ Real.exp (-2 * u p)) S :=
    Real.continuous_exp.comp_continuousOn (hu1.continuousOn.const_smul (-2 : ℝ))
  have hF_cont : ContinuousOn (Function.uncurry F) S :=
    ((continuousOn_partialTauOn hJ hu1).pow 2 |>.add
      ((continuousOn_partialLambda hJ hu1).pow 2)).sub (hK1.continuousOn.mul hexp)
  have hF'_cont : ContinuousOn (Function.uncurry F') S :=
    (((continuousOn_const.mul (continuousOn_partialTauOn hJ hu1)).mul
      ((continuousOn_partialTauOn hJ htau_c1).congr fun p _ ↦ partialTauSqOn_def J u p)).add
      ((continuousOn_const.mul (continuousOn_partialLambda hJ hu1)).mul
        (continuousOn_partialTauOn hJ hlam_c1))).sub
      (((continuousOn_partialTauOn hJ hK1).mul hexp).sub
        ((continuousOn_const.mul (continuousOn_partialTauOn hJ hu1)).mul
          (hK1.continuousOn.mul hexp)))
  have hB : BddAbove ((fun p ↦ ‖Function.uncurry F' p‖) ''
      (Set.Icc (τ - δ') (τ + δ') ×ˢ rodInterval)) :=
    (isCompact_Icc.prod isCompact_rodInterval).bddAbove_image
      ((hF'_cont.mono (Set.prod_mono hIcc_J Subset.rfl)).norm)
  let B : ℝ := max (sSup ((fun p ↦ ‖Function.uncurry F' p‖) ''
    (Set.Icc (τ - δ') (τ + δ') ×ˢ rodInterval))) 0
  have hleib : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..1, F s y) (∫ y in (0 : ℝ)..1, F' τ y) τ := by
    have hconv_eq : (fun s ↦ ∫ y in (0 : ℝ)..1, F s y) =
        (fun s ↦ ∫ y, F s y ∂(volume.restrict (Set.Ioc 0 1))) := by
      ext s; rw [intervalIntegral.integral_of_le zero_le_one]
    have hderiv_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ ↦ B)
      (s := Set.Ioo (τ - δ') (τ + δ')) (μ := volume.restrict (Set.Ioc 0 1)) hIoo_mem
      (by
        filter_upwards [hIoo_mem] with s hs
        exact ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun y hy ↦ ⟨hIcc_J ⟨hs.1.le, hs.2.le⟩, hy⟩)).mono
          (by rw [rodInterval_def]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_Ioc)
      (by
        rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact ii_slice (φ := Function.uncurry F) hF_cont hτ_mem)
      (((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy ↦ ⟨hτ_mem, hy⟩)).mono
        (by rw [rodInterval_def]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy s hs ↦
        (le_csSup hB ⟨(s, y), ⟨Set.Ioo_subset_Icc_self hs,
          by rw [mem_rodInterval_iff]; exact ⟨hy.1.le, hy.2⟩⟩, rfl⟩).trans (le_max_left _ 0))
      (by simp)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy s hs ↦ by
        have hyrod : y ∈ rodInterval := by rw [mem_rodInterval_iff]; exact ⟨hy.1.le, hy.2⟩
        have hs_nhds : Set.Icc (τ - δ') (τ + δ') ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hd_of : ∀ {φ : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 φ S →
            HasDerivAt (fun r ↦ φ (r, y)) (partialTauOn J φ (s, y)) s := fun hφ ↦
          ((hasDerivWithinAt_partialTauOn hJ hφ (p := (s, y))
            ⟨hIcc_J (Set.Ioo_subset_Icc_self hs), hyrod⟩).mono hIcc_J).hasDerivAt hs_nhds
        convert (((hd_of htau_c1).pow 2).add ((hd_of hlam_c1).pow 2)).sub
          ((hd_of hK1).mul ((hd_of hu1).const_mul (-2 : ℝ)).exp) using 1
        dsimp only [F']; rw [partialTauSqOn_def]; ring)
    rw [intervalIntegral.integral_of_le zero_le_one]; simpa [hconv_eq] using hderiv_res.2
  have hibp :
      ∫ y in (0 : ℝ)..1, (partialLambda (partialTauOn J u) (τ, y) * partialLambda u (τ, y) +
          partialTauOn J u (τ, y) * partialLambdaSq u (τ, y)) =
        partialTauOn J u (τ, 1) * partialLambda u (τ, 1) -
          partialTauOn J u (τ, 0) * partialLambda u (τ, 0) :=
    intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
      (fun y hy ↦ by
        rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hy ⊢
        exact hasDerivWithinAt_partialLambda htau_c1 (p := (τ, y)) ⟨hτ_mem, hy⟩)
      (fun y hy ↦ by
        rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hy ⊢
        simpa [partialLambdaSq_def] using
          hasDerivWithinAt_partialLambda hlam_c1 (p := (τ, y)) ⟨hτ_mem, hy⟩)
      (ii_slice (continuousOn_partialLambda hJ htau_c1) hτ_mem)
      (ii_slice ((continuousOn_partialLambda hJ hlam_c1).congr fun p _ ↦
        partialLambdaSq_def u p) hτ_mem)
  have hF'_rewrite :
      ∫ y in (0 : ℝ)..1, F' τ y =
        2 * (partialTauOn J u (τ, 1) * partialLambda u (τ, 1) -
          partialTauOn J u (τ, 0) * partialLambda u (τ, 0)) -
          ∫ y in (0 : ℝ)..1, partialTauOn J K (τ, y) * Real.exp (-2 * u (τ, y)) := by
    have hcongr : (∫ y in (0 : ℝ)..1, F' τ y) =
        ∫ y in (0 : ℝ)..1,
          (2 * (partialLambda (partialTauOn J u) (τ, y) * partialLambda u (τ, y) +
            partialTauOn J u (τ, y) * partialLambdaSq u (τ, y)) -
            partialTauOn J K (τ, y) * Real.exp (-2 * u (τ, y))) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hy
      have hpde := (satisfiesWavePDEOn_def J K u).mp hu.pde (τ, y) ⟨hτ_mem, hy⟩
      have hmix := mixed_partial_eq (convex_timeInterval T)
        (interior_timeInterval_nonempty hu.pos_T) hu2 (p := (τ, y)) ⟨hτ_mem, hy⟩
      dsimp only [F']; rw [← hmix]
      have hsq : partialTauSqOn J u (τ, y) =
          partialLambdaSq u (τ, y) - K (τ, y) * Real.exp (-2 * u (τ, y)) := by linarith
      rw [hsq]; ring
    have hi1 : IntervalIntegrable (fun y ↦
        2 * (partialLambda (partialTauOn J u) (τ, y) * partialLambda u (τ, y) +
          partialTauOn J u (τ, y) * partialLambdaSq u (τ, y))) volume 0 1 :=
      ii_slice ((((continuousOn_partialLambda hJ htau_c1).mul
        (continuousOn_partialLambda hJ hu1)).add ((continuousOn_partialTauOn hJ hu1).mul
        ((continuousOn_partialLambda hJ hlam_c1).congr fun p _ ↦
          partialLambdaSq_def u p))).const_mul (2 : ℝ)) hτ_mem
    have hi2 : IntervalIntegrable
        (fun y ↦ partialTauOn J K (τ, y) * Real.exp (-2 * u (τ, y))) volume 0 1 :=
      ii_slice ((continuousOn_partialTauOn hJ hK1).mul hexp) hτ_mem
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hibp]
  have hu0_d := ((hasDerivWithinAt_partialTauOn hJ hu1 (p := (τ, 0))
    ⟨hτ_mem, zero_mem_rodInterval⟩).mono hIcc_J).hasDerivAt hIcc_nhds
  have hu1_d := ((hasDerivWithinAt_partialTauOn hJ hu1 (p := (τ, 1))
    ⟨hτ_mem, one_mem_rodInterval⟩).mono hIcc_J).hasDerivAt hIcc_nhds
  have hsum_d := hleib.add (((hu0_d.cosh).add (hu1_d.cosh)).const_mul (2 * σ))
  have hcancel :
      (∫ y in (0 : ℝ)..1, F' τ y) +
          2 * σ * (Real.sinh (u (τ, 0)) * partialTauOn J u (τ, 0) +
            Real.sinh (u (τ, 1)) * partialTauOn J u (τ, 1)) =
        -∫ y in (0 : ℝ)..1, partialTauOn J K (τ, y) * Real.exp (-2 * u (τ, y)) := by
    rw [hF'_rewrite, hu.bdry_left τ hτ_mem, hu.bdry_right τ hτ_mem]; ring
  rw [hcancel] at hsum_d
  exact hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    rw [tetheredEnergy_def, rodEnergy_def]; rfl)

/-- Integral identity for `tetheredEnergy` on `[τ₁, τ₂]` for `IsSolutionIBVP2` with `K ∈ C^1` on
`stripDomain T`. -/
theorem tetheredEnergy_sub_tetheredEnergy_eq_on_strip {σ : ℝ} {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP2 σ K T u) (hK : ContDiffOn ℝ 1 K (stripDomain T))
    {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ∈ timeInterval T) :
    tetheredEnergy σ (timeInterval T) K u τ₂ - tetheredEnergy σ (timeInterval T) K u τ₁ =
      -∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1,
        partialTauOn (timeInterval T) K (s, y) * Real.exp (-2 * u (s, y)) := by
  let J : Set ℝ := timeInterval T
  have hJ := uniqueDiffOn_timeInterval hu.pos_T
  have hu1 : ContDiffOn ℝ 1 u (J ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu.contDiffOn.of_le one_le_two
  have hK1 : ContDiffOn ℝ 1 K (J ×ˢ rodInterval) := by rw [← stripDomain_def]; exact hK
  have hsub : Set.Icc τ₁ τ₂ ⊆ J := fun s hs ↦ Icc_subset_timeInterval hτ₂ ⟨h0.trans hs.1, hs.2⟩
  have hE_cont : ContinuousOn (tetheredEnergy σ J K u) (Set.Icc τ₁ τ₂) := by
    have hrod : ContinuousOn (rodEnergy J K u) J :=
      (cont_rodIntegral (φ := fun p ↦ partialTauOn J u p ^ 2 +
        partialLambda u p ^ 2 - K p * Real.exp (-2 * u p))
        (((continuousOn_partialTauOn hJ hu1).pow 2 |>.add
          ((continuousOn_partialLambda hJ hu1).pow 2)).sub (hK1.continuousOn.mul
          (Real.continuous_exp.comp_continuousOn (hu1.continuousOn.const_smul (-2 : ℝ)))))).congr
        fun τ _ ↦ rodEnergy_def J K u τ
    have hbd : ContinuousOn
        (fun s ↦ 2 * σ * (Real.cosh (u (s, 0)) + Real.cosh (u (s, 1)))) J :=
      continuousOn_const.mul
        ((Real.continuous_cosh.comp_continuousOn (hu1.continuousOn.comp
          (continuousOn_id.prodMk continuousOn_const)
          (fun s hs ↦ ⟨hs, zero_mem_rodInterval⟩))).add
         (Real.continuous_cosh.comp_continuousOn (hu1.continuousOn.comp
          (continuousOn_id.prodMk continuousOn_const)
          (fun s hs ↦ ⟨hs, one_mem_rodInterval⟩))))
    exact ((hrod.add hbd).mono hsub).congr fun s _ ↦ tetheredEnergy_def σ J K u s
  have hD_cont : ContinuousOn (fun s ↦
      -∫ y in (0 : ℝ)..1, partialTauOn J K (s, y) * Real.exp (-2 * u (s, y))) (Set.Icc τ₁ τ₂) :=
    (cont_rodIntegral ((continuousOn_partialTauOn hJ hK1).mul
      (Real.continuous_exp.comp_continuousOn (hu1.continuousOn.const_smul (-2 : ℝ))))).neg.mono
      hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ hE_cont
    (fun s hs ↦ hasDerivAt_tetheredEnergy_interior hu hK (lt_of_le_of_lt h0 hs.1)
      (Icc_subset_timeInterval hτ₂ ⟨h0.trans hs.1.le, hs.2.le⟩))
    (hD_cont.intervalIntegrable_of_Icc hτ)
  rw [← hftc]; simp only [intervalIntegral.integral_neg]

/-- Integral identity for `tetheredEnergy` on `[τ₁, τ₂]` for `IsSolutionIBVP2` with `K ∈ C^1` on
`[0, ∞) × [0, 1]`. -/
theorem tetheredEnergy_sub_tetheredEnergy_eq {σ : ℝ} {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP2 σ K T u) (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip)
    {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ∈ timeInterval T) :
    tetheredEnergy σ (timeInterval T) K u τ₂ - tetheredEnergy σ (timeInterval T) K u τ₁ =
      -∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1,
        partialTauOn (Set.Ici 0) K (s, y) * Real.exp (-2 * u (s, y)) := by
  obtain ⟨hK_strip, heq⟩ := strip_integral_partialTauOn_eq_Ici u hu.pos_T hK h0 hτ hτ₂
  rw [tetheredEnergy_sub_tetheredEnergy_eq_on_strip hu hK_strip h0 hτ hτ₂, heq]

/-- Time derivative of `tetheredEnergy` at every `τ ∈ [0, T)` (including `τ = 0`). -/
theorem hasDerivWithinAt_tetheredEnergy {σ : ℝ} {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP2 σ K T u) (hK : ContDiffOn ℝ 1 K (stripDomain T))
    {τ : ℝ} (hτ : τ ∈ timeInterval T) :
    HasDerivWithinAt (tetheredEnergy σ (timeInterval T) K u)
      (-∫ y in (0 : ℝ)..1,
        partialTauOn (timeInterval T) K (τ, y) * Real.exp (-2 * u (τ, y)))
      (timeInterval T) τ := by
  have hτ_ge : 0 ≤ τ := (mem_timeInterval_iff.mp hτ).1
  rcases eq_or_lt_of_le hτ_ge with rfl | hτ_pos
  · let J : Set ℝ := timeInterval T
    let D : ℝ → ℝ := fun s ↦
      -∫ y in (0 : ℝ)..1, partialTauOn J K (s, y) * Real.exp (-2 * u (s, y))
    obtain ⟨b, hb_int⟩ := interior_timeInterval_nonempty hu.pos_T
    have hb_mem : b ∈ J := interior_subset hb_int
    have hb_pos : 0 < b := by
      rcases eq_or_ne T ⊤ with rfl | hne
      · have h := hb_int; rwa [timeInterval_top, interior_Ici] at h
      · have hTeq : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hne).symm
        have h := hb_int; rw [hTeq, timeInterval_ofReal, interior_Ico] at h; exact h.1
    have hIcc_J : Set.Icc 0 b ⊆ J := Icc_subset_timeInterval hb_mem
    have hD_cont : ContinuousOn D (Set.Icc 0 b) := by
      have hu1 : ContDiffOn ℝ 1 u (J ×ˢ rodInterval) := by
        rw [← stripDomain_def]; exact hu.contDiffOn.of_le one_le_two
      have hK1 : ContDiffOn ℝ 1 K (J ×ˢ rodInterval) := by rw [← stripDomain_def]; exact hK
      exact (cont_rodIntegral ((continuousOn_partialTauOn (uniqueDiffOn_timeInterval hu.pos_T)
        hK1).mul (Real.continuous_exp.comp_continuousOn
          (hu1.continuousOn.const_smul (-2 : ℝ))))).neg.mono hIcc_J
    have hFact : Fact ((0 : ℝ) ∈ Set.Icc 0 b) := ⟨⟨le_rfl, hb_pos.le⟩⟩
    have hnhds_Icc : Set.Icc 0 b ∈ 𝓝[Set.Icc 0 b] 0 := self_mem_nhdsWithin
    have hftc := (intervalIntegral.integral_hasDerivWithinAt_right
      (IntervalIntegrable.refl (a := 0)) (s := Set.Icc 0 b) (t := Set.Icc 0 b)
      ⟨Set.Icc 0 b, hnhds_Icc, hD_cont.aestronglyMeasurable measurableSet_Icc⟩
      (hD_cont 0 ⟨le_rfl, hb_pos.le⟩)).const_add (tetheredEnergy σ J K u 0)
    have hcongr : HasDerivWithinAt (tetheredEnergy σ J K u) (D 0) (Set.Icc 0 b) 0 := by
      refine hftc.congr (fun s hs ↦ ?_) (by simp)
      have hsub := tetheredEnergy_sub_tetheredEnergy_eq_on_strip hu hK le_rfl hs.1 (hIcc_J hs)
      change tetheredEnergy σ J K u s = tetheredEnergy σ J K u 0 + ∫ x in (0 : ℝ)..s, D x
      dsimp only [D] at hsub ⊢; rw [intervalIntegral.integral_neg]; linarith
    exact hcongr.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio b, isOpen_Iio, hb_pos, fun s hs ↦ ⟨(mem_timeInterval_iff.mp hs.2).1, hs.1.le⟩⟩)
  · exact (hasDerivAt_tetheredEnergy_interior hu hK hτ_pos hτ).hasDerivWithinAt

/-- Monotonicity `H_σ(τ₂) ≤ H_σ(τ₁)` for any `C^2` solution of the tethered IBVP (`\label{IBVP2}`)
when `K̇ ≥ 0`. -/
theorem tetheredEnergy_antitone {σ : ℝ} {K u : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    (hu : IsSolutionIBVP2 σ K T u) (hK : IsTimeMonotoneCurvature K)
    {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ∈ timeInterval T) :
    tetheredEnergy σ (timeInterval T) K u τ₂ ≤ tetheredEnergy σ (timeInterval T) K u τ₁ := by
  rw [isTimeMonotoneCurvature_iff] at hK
  have hid := tetheredEnergy_sub_tetheredEnergy_eq hu hK.1 h0 hτ hτ₂
  have hnonneg := timeMonotone_integral_nonneg u hK.2 h0 hτ
  linarith

/-! ### 2. Spatial `L^∞` vs `L^2` Bounds -/

/-- Elementary pointwise bound `|x| ≤ cosh x`. -/
theorem abs_le_cosh (x : ℝ) : |x| ≤ Real.cosh x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ Real.cosh y := fun y hy ↦ by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using Real.add_one_le_exp (1 : ℝ)
    have hexp_y : y ≤ Real.exp (y - 1) := by simpa using Real.add_one_le_exp (y - 1)
    have h2y : 2 * y ≤ Real.exp y := by
      calc 2 * y ≤ Real.exp 1 * Real.exp (y - 1) := mul_le_mul hexp1 hexp_y hy (by positivity)
        _ = Real.exp y := by rw [← Real.exp_add]; ring_nf
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-y)]
  simpa [Real.cosh_abs] using hnonneg |x| (abs_nonneg x)

private theorem sq_intervalIntegral_abs_le {g : ℝ → ℝ} (hg : ContinuousOn g rodInterval) :
    (∫ y in (0 : ℝ)..1, |g y|) ^ 2 ≤ ∫ y in (0 : ℝ)..1, g y ^ 2 := by
  let A : ℝ := ∫ y in (0 : ℝ)..1, |g y|
  have hg_abs_int : IntervalIntegrable (fun y ↦ |g y|) volume 0 1 := ii_rod hg.abs
  have hg_sq_int : IntervalIntegrable (fun y ↦ g y ^ 2) volume 0 1 := ii_rod (hg.pow 2)
  have hnonneg : 0 ≤ ∫ y in (0 : ℝ)..1, (|g y| - A) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hid : ∫ y in (0 : ℝ)..1, (|g y| - A) ^ 2 = (∫ y in (0 : ℝ)..1, g y ^ 2) - A ^ 2 := by
    have hcongr : (∫ y in (0 : ℝ)..1, (|g y| - A) ^ 2) =
        ∫ y in (0 : ℝ)..1, (g y ^ 2 - 2 * A * |g y| + A ^ 2) :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [← sq_abs (g y)]; ring
    rw [hcongr, intervalIntegral.integral_add (hg_sq_int.sub (hg_abs_int.const_mul (2 * A)))
      intervalIntegrable_const, intervalIntegral.integral_sub hg_sq_int
      (hg_abs_int.const_mul (2 * A)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    dsimp only [A]; ring
  linarith

private theorem ftc_rod_abs_le {u : ℝ × ℝ → ℝ} {τ : ℝ}
    (hu : ContDiffOn ℝ 1 (fun y ↦ u (τ, y)) rodInterval) {a b : ℝ}
    (ha : a ∈ rodInterval) (hb : b ∈ rodInterval) (hab : a ≤ b) :
    |u (τ, b) - u (τ, a)| ≤ Real.sqrt (∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2) := by
  rw [mem_rodInterval_iff] at ha hb
  have hcont_d : ContinuousOn (fun y ↦ partialLambda u (τ, y)) rodInterval :=
    (hu.continuousOn_derivWithin uniqueDiffOn_rodInterval le_rfl).congr fun y _ ↦
      partialLambda_def u (τ, y)
  have hd_int := ii_rod hcont_d
  have hftc : u (τ, b) - u (τ, a) = ∫ z in a..b, partialLambda u (τ, z) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hu.continuousOn.mono (by rw [rodInterval_def]; exact Set.Icc_subset_Icc ha.1 hb.2))
      (fun z hz ↦ ?_) (ii_rod_sub hd_int ha.1 hab hb.2)).symm
    have hd := (hu.differentiableOn one_ne_zero z (mem_rodInterval_iff.mpr
      ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩)).hasDerivWithinAt
    rw [← partialLambda_def u (τ, z)] at hd
    exact hd.hasDerivAt (by
      rw [rodInterval_def]; exact Icc_mem_nhds (ha.1.trans_lt hz.1) (hz.2.trans_le hb.2))
  rw [hftc]
  have habs := (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_interval ha.1 hab hb.2
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hd_int.abs)
  exact habs.trans (Real.le_sqrt_of_sq_le (sq_intervalIntegral_abs_le hcont_d))

/-- Spatial `L^∞` vs `L^2` bound `\eqref{Linftybound}` when `u(τ, 0) = 0`. -/
theorem spatialSupNorm_sq_le_l2_of_bdry_zero {u : ℝ × ℝ → ℝ} {τ : ℝ}
    (hu : ContDiffOn ℝ 1 (fun y ↦ u (τ, y)) rodInterval) (h0 : u (τ, 0) = 0) :
    spatialSupNorm u τ ^ 2 ≤ ∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2 := by
  have hsup_le : spatialSupNorm u τ ≤
      Real.sqrt (∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2) := by
    rw [spatialSupNorm_le_iff hu.continuousOn]; intro y hy
    simpa [h0] using ftc_rod_abs_le hu zero_mem_rodInterval hy (mem_rodInterval_iff.mp hy).1
  calc spatialSupNorm u τ ^ 2
      ≤ Real.sqrt (∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (spatialSupNorm_nonneg u τ) hsup_le 2
    _ = ∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2 :=
        Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

/-- General spatial `L^∞` vs `L^2` bound for the tethered galaxy IBVP (`\label{IBVP2}`). -/
theorem spatialSupNorm_le_cosh_add_sqrt_l2 {u : ℝ × ℝ → ℝ} {τ : ℝ}
    (hu : ContDiffOn ℝ 1 (fun y ↦ u (τ, y)) rodInterval) :
    spatialSupNorm u τ ≤
      (Real.cosh (u (τ, 0)) + Real.cosh (u (τ, 1))) / 2 +
        Real.sqrt (∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2) := by
  rw [spatialSupNorm_le_iff hu.continuousOn]; intro y hy
  have hy' := mem_rodInterval_iff.mp hy
  have h0 := ftc_rod_abs_le hu zero_mem_rodInterval hy hy'.1
  have h1 := ftc_rod_abs_le hu hy one_mem_rodInterval hy'.2
  have hb0 : |u (τ, y)| ≤ Real.cosh (u (τ, 0)) +
      Real.sqrt (∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2) := by
    have := abs_add_le (u (τ, 0)) (u (τ, y) - u (τ, 0))
    rw [add_sub_cancel] at this; linarith [abs_le_cosh (u (τ, 0))]
  have hb1 : |u (τ, y)| ≤ Real.cosh (u (τ, 1)) +
      Real.sqrt (∫ y in (0 : ℝ)..1, partialLambda u (τ, y) ^ 2) := by
    have := abs_sub (u (τ, 1)) (u (τ, 1) - u (τ, y))
    rw [sub_sub_cancel] at this; linarith [abs_le_cosh (u (τ, 1))]
  linarith

end Papers.arxiv_2507_21227
