module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Papers.arxiv_2506_02383.PeriodicOrbits

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Linearization, Spectral Perturbations, and Dynamic Isolation of Hyperbolic Singularities

Proves spectral/invertibility openness, conjugacy invariance, radial-shift hyperbolicity in finite
dimensions, coordinate-derivative conjugacy at singularities, and that all-hyperbolic `Sing(X)` on
a compact boundaryless $C^1$ manifold `M` is finite and dynamically isolated.

## Main declarations

- `isOpen_setOf_isSpectrallyHyperbolic_clm`, `isOpen_setOf_isUnit_clm`,
  `exists_ball_unique_zero_linearShift`, `exists_small_shift_isSpectrallyHyperbolic`.
- `isHyperbolicSingularityAt_iff_localCoordVecField`,
  `exists_conj_fderiv_localCoordVecField_at_zero`,
  `finite_singSet_of_forall_isHyperbolicSingularityAt`,
  `isDynamicallyIsolatedSing_of_forall_isHyperbolicSingularityAt`.

## Source correspondence & errata

`Rescaled_topological_entropy_arXiv1.tex` (`arXiv:2506.02383v1`),
Section 1, lines 263–266. Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric NormedSpace Set Topology
open scoped ContDiff ENNReal Manifold NNReal TensorProduct

noncomputable section

section EuclideanHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative zero uniqueness under small radial linear perturbations `V z + δ • (z - z₀)`. -/
lemma exists_ball_unique_zero_linearShift {V : E → E} {z₀ : E} {A : E →L[ℝ] E}
    (hVz₀ : V z₀ = 0) (hF : HasFDerivAt V A z₀) (hA : IsUnit A) :
    ∃ r > 0, ∃ δ₀ > 0, ∀ δ : ℝ, |δ| < δ₀ → ∀ z ∈ Metric.ball z₀ r,
      V z + δ • (z - z₀) = 0 → z = z₀ := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit hA.unit
  have he_apply (w : E) : e w = A w := rfl
  set c : ℝ := 1 / (4 * (‖(e.symm : E →L[ℝ] E)‖ + 1)); have hc_pos : 0 < c := by positivity
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.eventually_nhds_iff.mp (hF.isLittleO.bound hc_pos)
  refine ⟨r, hr_pos, c, hc_pos, fun δ hδ z hz hzero ↦ ?_⟩
  have hrem : ‖V z - A (z - z₀)‖ ≤ c * ‖z - z₀‖ := by
    have hb := hr_bound (mem_ball.mp hz); rwa [hVz₀, sub_zero] at hb
  have hAz : A (z - z₀) = -(V z - A (z - z₀)) - δ • (z - z₀) := by
    rw [eq_neg_of_add_eq_zero_left hzero]; abel
  have hAnorm : ‖A (z - z₀)‖ ≤ 2 * c * ‖z - z₀‖ := by
    rw [hAz]
    calc ‖-(V z - A (z - z₀)) - δ • (z - z₀)‖
        ≤ ‖V z - A (z - z₀)‖ + ‖δ • (z - z₀)‖ := by
          simpa only [norm_neg] using norm_sub_le (-(V z - A (z - z₀))) (δ • (z - z₀))
      _ ≤ c * ‖z - z₀‖ + c * ‖z - z₀‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add hrem (mul_le_mul_of_nonneg_right hδ.le (norm_nonneg _))
      _ = 2 * c * ‖z - z₀‖ := by ring
  have hstep1 : ‖(e.symm : E →L[ℝ] E)‖ * ‖A (z - z₀)‖ ≤
      (‖(e.symm : E →L[ℝ] E)‖ + 1) * (2 * c * ‖z - z₀‖) := by
    have hm1 := mul_le_mul_of_nonneg_left hAnorm (norm_nonneg (e.symm : E →L[ℝ] E))
    linarith [show 0 ≤ 2 * c * ‖z - z₀‖ by positivity]
  have hle_half : ‖z - z₀‖ ≤ (1 / 2 : ℝ) * ‖z - z₀‖ := by
    have hsymm : z - z₀ = e.symm (A (z - z₀)) := by rw [← he_apply, e.symm_apply_apply]
    calc ‖z - z₀‖ = ‖(e.symm : E →L[ℝ] E) (A (z - z₀))‖ := congrArg norm hsymm
      _ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖A (z - z₀)‖ := (e.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ (‖(e.symm : E →L[ℝ] E)‖ + 1) * (2 * c * ‖z - z₀‖) := hstep1
      _ = (1 / 2 : ℝ) * ‖z - z₀‖ := by
          dsimp only [c]; have hden : (‖(e.symm : E →L[ℝ] E)‖ + 1) ≠ 0 := by positivity
          field_simp [hden]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

private lemma hasFDerivAt_clm_apply_of_eq_zero {L : E → E →L[ℝ] E} {g : E → E} {Dg : E →L[ℝ] E}
    {a : E} (hL : ContinuousAt L a) (hga : g a = 0) (hg : HasFDerivAt g Dg a) :
    HasFDerivAt (fun z ↦ L z (g z)) ((L a).comp Dg) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  set M_L : ℝ := ‖L a‖ + 1; have hML_pos : 0 < M_L := by positivity
  set M_D : ℝ := ‖Dg‖ + 1; have hMD_pos : 0 < M_D := by positivity
  set η : ℝ := min 1 (ε / (2 * M_D)); have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hL_close : ∀ᶠ h in 𝓝 (0 : E), ‖L (a + h) - L a‖ ≤ η := by
    have hL' : ContinuousAt L (a + 0) := by simpa only [add_zero] using hL
    have hc : ContinuousAt (fun h : E ↦ L (a + h)) 0 :=
      ContinuousAt.comp (g := L) (f := fun h ↦ a + h) hL'
        (continuous_const.add continuous_id).continuousAt
    exact (Metric.tendsto_nhds.mp hc.tendsto η hη_pos).mono fun h hh ↦ by
      simpa only [dist_eq_norm, add_zero] using hh.le
  have hg_close : ∀ᶠ h in 𝓝 (0 : E), ‖g (a + h) - Dg h‖ ≤ (ε / (2 * M_L)) * ‖h‖ :=
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hg).bound
      (by positivity : 0 < ε / (2 * M_L))).mono fun h hh ↦ by simpa [hga] using hh
  filter_upwards [hL_close, hg_close] with h h1 h2
  have hLa_le : ‖L (a + h)‖ ≤ M_L := by
    have htri : ‖L (a + h)‖ ≤ ‖L a‖ + ‖L (a + h) - L a‖ := by
      simpa only [add_sub_cancel] using norm_add_le (L a) (L (a + h) - L a)
    dsimp only [M_L]; linarith [min_le_left 1 (ε / (2 * M_D))]
  have hsplit : L (a + h) (g (a + h)) - L a (g a) - ((L a).comp Dg) h =
      L (a + h) (g (a + h) - Dg h) + (L (a + h) - L a) (Dg h) := by
    simp only [hga, map_zero, sub_zero, ContinuousLinearMap.comp_apply, map_sub, sub_apply]; abel
  rw [hsplit]
  have hterm1 : ‖L (a + h) (g (a + h) - Dg h)‖ ≤ (ε / 2) * ‖h‖ :=
    calc ‖L (a + h) (g (a + h) - Dg h)‖
        ≤ ‖L (a + h)‖ * ‖g (a + h) - Dg h‖ := (L (a + h)).le_opNorm _
      _ ≤ M_L * ((ε / (2 * M_L)) * ‖h‖) := mul_le_mul hLa_le h2 (norm_nonneg _) hML_pos.le
      _ = (ε / 2) * ‖h‖ := by field_simp [hML_pos.ne']
  have hterm2 : ‖(L (a + h) - L a) (Dg h)‖ ≤ (ε / 2) * ‖h‖ := by
    have hdgh : ‖Dg h‖ ≤ M_D * ‖h‖ := by
      have hop := Dg.le_opNorm h; dsimp only [M_D]; nlinarith [norm_nonneg h]
    calc ‖(L (a + h) - L a) (Dg h)‖
        ≤ ‖L (a + h) - L a‖ * ‖Dg h‖ := (L (a + h) - L a).le_opNorm _
      _ ≤ (ε / (2 * M_D)) * (M_D * ‖h‖) :=
          mul_le_mul (h1.trans (min_le_right _ _)) hdgh (norm_nonneg _) (by positivity)
      _ = (ε / 2) * ‖h‖ := by field_simp [hMD_pos.ne']
  calc ‖L (a + h) (g (a + h) - Dg h) + (L (a + h) - L a) (Dg h)‖
      ≤ ‖L (a + h) (g (a + h) - Dg h)‖ + ‖(L (a + h) - L a) (Dg h)‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add hterm1 hterm2
    _ = ε * ‖h‖ := by ring

variable [FiniteDimensional ℝ E]

/-- `{A : E →L[ℝ] E | A.IsSpectrallyHyperbolic}` is open in finite dimension. -/
lemma isOpen_setOf_isSpectrallyHyperbolic_clm :
    IsOpen {A : E →L[ℝ] E | A.IsSpectrallyHyperbolic} := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · convert isOpen_univ using 1; ext A
    simp only [mem_ofPred_eq, mem_univ, iff_true,
      ContinuousLinearMap.isSpectrallyHyperbolic_iff_forall_rotating_pair_eq_zero]
    exact fun _ v w _ _ ↦ ⟨Subsingleton.elim v 0, Subsingleton.elim w 0⟩
  rw [Metric.isOpen_iff]; intro A hA
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let p₀ : E × E := (‖v₀‖⁻¹ • v₀, 0)
  have hp₀ : p₀ ∈ Metric.sphere (0 : E × E) 1 := by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, norm_smul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀), norm_zero,
      max_eq_left zero_le_one]
  set R : ℝ := ‖A‖ + 1; have hR_pos : 0 ≤ R := by dsimp only [R]; positivity
  set S : Set (ℝ × (E × E)) := Set.Icc (-R) R ×ˢ Metric.sphere (0 : E × E) 1
  have hS_comp : IsCompact S := isCompact_Icc.prod (isCompact_sphere (0 : E × E) 1)
  have hS_ne : S.Nonempty := ⟨(0, p₀), ⟨⟨by linarith, hR_pos⟩, hp₀⟩⟩
  set Φ : ℝ × (E × E) → ℝ := fun q ↦ ‖A q.2.1 + q.1 • q.2.2‖ + ‖A q.2.2 - q.1 • q.2.1‖
  have hΦ_cont : Continuous Φ :=
    ((A.continuous.comp continuous_snd.fst).add (continuous_fst.smul continuous_snd.snd)).norm.add
      ((A.continuous.comp continuous_snd.snd).sub (continuous_fst.smul continuous_snd.fst)).norm
  have hΦ_pos : ∀ q ∈ S, 0 < Φ q := by
    intro ⟨μ, v, w⟩ ⟨_, hvw_sph⟩; by_contra hle; have hle' : Φ (μ, v, w) ≤ 0 := not_lt.mp hle
    have h1 : ‖A v + μ • w‖ = 0 :=
      le_antisymm (by dsimp only [Φ] at hle'; linarith [norm_nonneg (A w - μ • v)]) (norm_nonneg _)
    have h2 : ‖A w - μ • v‖ = 0 :=
      le_antisymm (by dsimp only [Φ] at hle'; linarith [norm_nonneg (A v + μ • w)]) (norm_nonneg _)
    have hAv : A v = -μ • w := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h1)
    obtain ⟨rfl, rfl⟩ :=
      ContinuousLinearMap.isSpectrallyHyperbolic_iff_forall_rotating_pair_eq_zero.mp hA μ v w
        hAv (sub_eq_zero.mp (norm_eq_zero.mp h2))
    have h01 : (0 : ℝ) = 1 := by simpa using mem_sphere_zero_iff_norm.mp hvw_sph
    norm_num at h01
  obtain ⟨q_min, hq_min, hmin⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont.continuousOn
  set c : ℝ := Φ q_min; have hc_pos : 0 < c := hΦ_pos q_min hq_min
  refine ⟨min 1 (c / 3), lt_min zero_lt_one (by positivity), fun B hB ↦ ?_⟩
  have hBA_lt1 : ‖B - A‖ < 1 := (dist_eq_norm B A ▸ mem_ball.mp hB).trans_le (min_le_left _ _)
  have hBA_ltc : ‖B - A‖ < c / 3 := (dist_eq_norm B A ▸ mem_ball.mp hB).trans_le (min_le_right _ _)
  rw [mem_ofPred_eq, ContinuousLinearMap.isSpectrallyHyperbolic_iff_forall_rotating_pair_eq_zero]
  intro μ v w hBv hBw; by_contra hne
  have hs_pos : 0 < ‖(v, w)‖ :=
    norm_pos_iff.mpr fun h ↦ hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  set v' : E := ‖(v, w)‖⁻¹ • v; set w' : E := ‖(v, w)‖⁻¹ • w
  have hsph : (v', w') ∈ Metric.sphere (0 : E × E) 1 := by
    rw [mem_sphere_zero_iff_norm]; change ‖‖(v, w)‖⁻¹ • (v, w)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
  have hmax : max ‖v'‖ ‖w'‖ = 1 := by simpa [Prod.norm_def] using mem_sphere_zero_iff_norm.mp hsph
  have hv'_le : ‖v'‖ ≤ 1 := (le_max_left _ _).trans hmax.le
  have hw'_le : ‖w'‖ ≤ 1 := (le_max_right _ _).trans hmax.le
  have hBv' : B v' = -μ • w' := by dsimp only [v', w']; rw [map_smul, hBv, smul_comm, neg_smul]
  have hBw' : B w' = μ • v' := by dsimp only [v', w']; rw [map_smul, hBw, smul_comm]
  have hμ_le_B : |μ| ≤ ‖B‖ := by
    rcases le_total ‖v'‖ ‖w'‖ with hle | hle
    · have hw1 : ‖w'‖ = 1 := by rwa [max_eq_right hle] at hmax
      calc |μ| = ‖B v'‖ := by rw [hBv', neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, hw1,
              mul_one]
        _ ≤ ‖B‖ := (B.le_opNorm v').trans (mul_le_of_le_one_right (norm_nonneg B) hv'_le)
    · have hv1 : ‖v'‖ = 1 := by rwa [max_eq_left hle] at hmax
      calc |μ| = ‖B w'‖ := by rw [hBw', norm_smul, Real.norm_eq_abs, hv1, mul_one]
        _ ≤ ‖B‖ := (B.le_opNorm w').trans (mul_le_of_le_one_right (norm_nonneg B) hw'_le)
  have hB_le_R : ‖B‖ ≤ R := by
    have htri : ‖B‖ ≤ ‖A‖ + ‖B - A‖ := by simpa only [add_sub_cancel] using norm_add_le A (B - A)
    dsimp only [R]; linarith
  have hc_le : c ≤ Φ (μ, (v', w')) := hmin ⟨abs_le.mp (hμ_le_B.trans hB_le_R), hsph⟩
  have h1 : A v' + μ • w' = (A - B) v' := by rw [sub_apply, hBv', neg_smul]; abel
  have h2 : A w' - μ • v' = (A - B) w' := by rw [sub_apply, hBw']
  have hb1 : ‖(A - B) v'‖ ≤ ‖B - A‖ := norm_sub_rev B A ▸
    ((A - B).le_opNorm v').trans (mul_le_of_le_one_right (norm_nonneg _) hv'_le)
  have hb2 : ‖(A - B) w'‖ ≤ ‖B - A‖ := norm_sub_rev B A ▸
    ((A - B).le_opNorm w').trans (mul_le_of_le_one_right (norm_nonneg _) hw'_le)
  dsimp only [Φ] at hc_le; rw [h1, h2] at hc_le; linarith

/-- `{A : E →L[ℝ] E | IsUnit A}` is open in finite dimension. -/
lemma isOpen_setOf_isUnit_clm : IsOpen {A : E →L[ℝ] E | IsUnit A} := by
  have heq : {A : E →L[ℝ] E | IsUnit A} = (fun A : E →L[ℝ] E ↦ A.det) ⁻¹' {0}ᶜ := by
    ext A; simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun h h0 ↦ (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0)
      (LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp h).1), fun hdet ↦ ?_⟩
    have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp <| by
      by_contra hne; exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [heq]; exact isClosed_singleton.isOpen_compl.preimage ContinuousLinearMap.continuous_det

/-- Conjugacy by a continuous linear equivalence preserves `IsUnit`. -/
lemma isUnit_conj_equiv (e : E ≃L[ℝ] E) (A : E →L[ℝ] E) :
    IsUnit ((e : E →L[ℝ] E).comp (A.comp (e.symm : E →L[ℝ] E))) ↔ IsUnit A := by
  simp only [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨fun h ↦ ?_, fun h ↦ e.bijective.comp (h.comp e.symm.bijective)⟩
  convert e.symm.bijective.comp (h.comp e.bijective) using 1; ext v; simp

/-- Conjugacy by a continuous linear equivalence preserves `IsSpectrallyHyperbolic`. -/
lemma isSpectrallyHyperbolic_conj_equiv (e : E ≃L[ℝ] E) (A : E →L[ℝ] E) :
    ((e : E →L[ℝ] E).comp (A.comp (e.symm : E →L[ℝ] E))).IsSpectrallyHyperbolic ↔
      A.IsSpectrallyHyperbolic := by
  have hlin : (((e : E →L[ℝ] E).comp (A.comp (e.symm : E →L[ℝ] E))) : E →ₗ[ℝ] E) =
      e.toLinearEquiv.conj (A : E →ₗ[ℝ] E) := by ext v; rfl
  simp only [ContinuousLinearMap.isSpectrallyHyperbolic_iff, hlin, LinearEquiv.charpoly_conj]

/-- Simultaneous arbitrarily small scalar shift `A j + δ • id` achieving spectral hyperbolicity. -/
lemma exists_small_shift_isSpectrallyHyperbolic {m : ℕ} (A : Fin m → (E →L[ℝ] E))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, |δ| < δ₀ ∧
      ∀ j : Fin m, (A j + δ • ContinuousLinearMap.id ℝ E).IsSpectrallyHyperbolic := by
  classical
  let bad : Finset ℝ := Finset.univ.biUnion fun j : Fin m ↦
    (((A j : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)).roots.toFinset).image fun z : ℂ ↦ -z.re
  obtain ⟨δ, hδ_ioo, hδ_not_bad⟩ :=
    ((Set.Ioo_infinite (a := -δ₀) (b := δ₀) (by linarith)).sdiff bad.finite_toSet).nonempty
  refine ⟨δ, abs_lt.mpr ⟨hδ_ioo.1, hδ_ioo.2⟩, fun j z hz hre ↦ ?_⟩
  have hz_spec := (Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly
    ((A j + δ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E).toLinearMap) z).mpr hz
  rw [Dynamics.mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz_spec
  have hbase : ((A j + δ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E).toLinearMap).baseChange ℂ =
      (A j : E →ₗ[ℝ] E).baseChange ℂ + algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℝ] E)) (δ : ℂ) := by
    ext v; simp [LinearMap.baseChange_tmul, Module.algebraMap_end_apply, TensorProduct.smul_tmul']
  have hshift : z - (δ : ℂ) ∈ Dynamics.complexifiedSpectrum (A j : E →ₗ[ℝ] E) := by
    rw [Dynamics.mem_complexifiedSpectrum_iff, spectrum.mem_iff]
    intro hu; apply hz_spec; convert hu using 1; rw [hbase, map_sub]; abel
  have haeval := (Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly _ _).mp hshift
  set pC : Polynomial ℂ := (A j : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)
  have hpC_ne := ((LinearMap.charpoly_monic (A j : E →ₗ[ℝ] E)).map (algebraMap ℝ ℂ)).ne_zero
  have hroot : z - (δ : ℂ) ∈ pC.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpC_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def]; exact haeval
  exact hδ_not_bad (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
    Finset.mem_image.mpr ⟨z - (δ : ℂ), hroot, by simp [hre]⟩⟩)

private lemma exists_ball_invariant_eq_of_isHyperbolicSingularity
    {V : E → E} {z₀ : E} {U : Set E} (hU : U ∈ 𝓝 z₀) (hV_cont : ContinuousOn V U)
    (hhyp : Dynamics.IsHyperbolicSingularity V z₀) :
    ∃ r > 0, Metric.ball z₀ r ⊆ U ∧ ∀ u : ℝ → E, (∀ t : ℝ, u t ∈ Metric.ball z₀ r) →
      (∀ t : ℝ, HasDerivAt u (V (u t)) t) → u 0 = z₀ := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hdiff, hVz₀, hspec⟩ := Dynamics.isHyperbolicSingularity_iff.mp hhyp
  set A : E →L[ℝ] E := fderiv ℝ V z₀
  have hA : A.IsSpectrallyHyperbolic := fun μ hμ ↦
    hspec μ ((Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly A.toLinearMap μ).mpr hμ)
  obtain ⟨P, _, hAP, K, α, hK, hα, hs, hu⟩ := hA.exists_dichotomy
  have hK_pos : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  set ε : ℝ := (α : ℝ) / (4 * (K : ℝ)); have hε_pos : 0 < ε := by positivity
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem hU (hdiff.hasFDerivAt.isLittleO.bound hε_pos))
  refine ⟨r, hr_pos, fun z hz ↦ (hr (mem_ball.mp hz)).1, fun u hu_ball hu_deriv ↦ ?_⟩
  let d (t : ℝ) : E := u t - z₀; let g (t : ℝ) : E := V (u t) - A (d t)
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
  have hg_cont : Continuous g :=
    (hV_cont.comp_continuous hu_cont fun t ↦ (hr (mem_ball.mp (hu_ball t))).1).sub
      (A.continuous.comp (hu_cont.sub continuous_const))
  have hd_sol : ODE.IsLinearSol A g d :=
    ODE.isLinearSol_iff.mpr fun t ↦ ((hu_deriv t).sub_const z₀).congr_deriv (by dsimp [g, d]; abel)
  have hd_le_r (t : ℝ) : ‖d t‖ ≤ r := by
    dsimp only [d]; rw [← dist_eq_norm]; exact (mem_ball.mp (hu_ball t)).le
  have hd_bdd : Bornology.IsBounded (range d) :=
    isBounded_iff_forall_norm_le.mpr ⟨r, by rintro _ ⟨t, rfl⟩; exact hd_le_r t⟩
  set S : ℝ := sSup (range fun t : ℝ ↦ ‖d t‖)
  have hS_bdd : BddAbove (range fun t : ℝ ↦ ‖d t‖) := ⟨r, by rintro _ ⟨t, rfl⟩; exact hd_le_r t⟩
  have hd_le_S (t : ℝ) : ‖d t‖ ≤ S := le_csSup hS_bdd ⟨t, rfl⟩
  have hg_le (t : ℝ) : ‖g t‖ ≤ ε * S := by
    have hb : ‖V (u t) - V z₀ - A (u t - z₀)‖ ≤ ε * ‖u t - z₀‖ := (hr (mem_ball.mp (hu_ball t))).2
    rw [hVz₀, sub_zero] at hb; exact hb.trans (mul_le_mul_of_nonneg_left (hd_le_S t) hε_pos.le)
  have hg_bdd : Bornology.IsBounded (range g) :=
    isBounded_iff_forall_norm_le.mpr ⟨ε * S, by rintro _ ⟨t, rfl⟩; exact hg_le t⟩
  have hd_green : d = A.greenIntegral P g :=
    ODE.eq_greenIntegral_of_isLinearSol_of_bdd hs hu hα hAP hg_cont hg_bdd hd_sol hd_bdd
  have hS_half : S ≤ (1 / 2 : ℝ) * S := by
    refine csSup_le ⟨‖d 0‖, 0, rfl⟩ ?_; rintro _ ⟨t, rfl⟩
    have hgt := ODE.norm_greenIntegral_le hs hu hα hg_le t; rw [← hd_green] at hgt
    refine hgt.trans_eq ?_; dsimp only [ε]; field_simp [hK_pos.ne', hα_pos.ne']; ring
  have hS_zero : S = 0 := le_antisymm (by linarith) ((norm_nonneg (d 0)).trans (hd_le_S 0))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hS_zero ▸ hd_le_S 0) (norm_nonneg _)))

end EuclideanHyperbolic

section ManifoldCoords

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private lemma trivializationAt_snd_symm_eq_localCoordVecField (c : M)
    (X : (x : M) → TangentSpace I x) {w : E} (hw : w ∈ (extChartAt I c).target) :
    (trivializationAt E (fun x : M ↦ TangentSpace I x) c
      ⟨(extChartAt I c).symm w, X ((extChartAt I c).symm w)⟩).2 = localCoordVecField c X w := by
  set φ := extChartAt I c; set T := trivializationAt E (fun x : M ↦ TangentSpace I x) c
  have hw_src : φ.symm w ∈ φ.source := φ.map_target hw
  have hw_base : φ.symm w ∈ T.baseSet := by
    change φ.symm w ∈ (chartAt H c).source; rwa [← extChartAt_source (I := I)]
  have htriv : (T ⟨φ.symm w, X (φ.symm w)⟩).2 =
      T.continuousLinearMapAt ℝ (φ.symm w) (X (φ.symm w)) := by
    simp [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hw_base]
  rw [htriv, trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c X hw_src,
    φ.right_inv hw]

private lemma isClosed_singSet_of_continuous {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) : IsClosed (singSet X) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro p hp
  have hp_ne : X p ≠ 0 := by simpa only [mem_compl_iff, mem_singSet_iff] using hp
  set T := trivializationAt E (fun x : M ↦ TangentSpace I x) p
  have hp_base : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hp_src : (⟨p, X p⟩ : TangentBundle I M) ∈ T.source := by
    rw [TangentBundle.trivializationAt_source]; exact mem_chart_source H p
  have htriv_ne : (T ⟨p, X p⟩).2 ≠ 0 := fun h0 ↦ hp_ne <| by
    have h1 := (T.continuousLinearEquivAt ℝ p hp_base).symm_apply_apply (X p)
    have h2 : T.continuousLinearEquivAt ℝ p hp_base (X p) = (T ⟨p, X p⟩).2 := by
      simp [Trivialization.continuousLinearEquivAt_apply]
    rw [h2, h0, map_zero] at h1; exact h1.symm
  have hcont : ContinuousAt (fun y ↦ (T ⟨y, X y⟩).2) p :=
    ContinuousAt.comp (g := Prod.snd) (f := fun w : M ↦ T ⟨w, X w⟩)
      continuous_snd.continuousAt (ContinuousAt.comp (T.continuousAt hp_src) hX.continuousAt)
  filter_upwards [T.open_baseSet.mem_nhds hp_base,
    hcont.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds htriv_ne)] with y hyb hy
  rw [mem_compl_iff, mem_singSet_iff]
  intro hy0; apply hy; change (T ⟨y, X y⟩).2 = 0; rw [hy0]; exact (T.linear ℝ hyb).map_zero

/-- Vanishing of `X` at `x ∈ (extChartAt I c).source` implies vanishing of `localCoordVecField`. -/
lemma localCoordVecField_eq_zero_of_eq_zero {c x : M} {X : (y : M) → TangentSpace I y}
    (hx : x ∈ (extChartAt I c).source) (hx0 : X x = 0) :
    localCoordVecField c X (extChartAt I c x) = 0 := by
  rw [← trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c X hx, hx0, map_zero]

/-- Pointwise evaluation of a finite sum of `C^r` sections. -/
lemma sum_section_apply {ι : Type*} {r : WithTop ℕ∞} (s : Finset ι)
    (f : ι → Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯) (u : M) :
    (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := by
  change ContMDiffSection.coeAddHom I E r (fun x : M ↦ TangentSpace I x) (∑ i ∈ s, f i) u = _
  rw [map_sum, Finset.sum_apply]; rfl

/-- Coordinate representation of `X + Y` on `(extChartAt I c).target`. -/
lemma localCoordVecField_add {r : WithTop ℕ∞} (c : M)
    (X Y : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯) {z : E} (hz : z ∈ (extChartAt I c).target) :
    localCoordVecField c ((X + Y : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯)) z =
      localCoordVecField c X z + localCoordVecField c Y z := by
  have hy := (extChartAt I c).map_target hz
  rw [← (extChartAt I c).right_inv hz,
    ← trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c (X + Y) hy,
    ContMDiffSection.coe_add, Pi.add_apply, map_add,
    trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c X hy,
    trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c Y hy,
    (extChartAt I c).right_inv hz]

/-- Coordinate representation of `a • X` on `(extChartAt I c).target`. -/
lemma localCoordVecField_smul {r : WithTop ℕ∞} (c : M) (a : ℝ)
    (X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯) {z : E} (hz : z ∈ (extChartAt I c).target) :
    localCoordVecField c ((a • X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯)) z =
      a • localCoordVecField c X z := by
  have hy := (extChartAt I c).map_target hz
  rw [← (extChartAt I c).right_inv hz,
    ← trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c (a • X) hy,
    ContMDiffSection.coe_smul, Pi.smul_apply, map_smul,
    trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c X hy,
    (extChartAt I c).right_inv hz]

/-- Coordinate representation of a finite sum of `C^r` sections on `(extChartAt I c).target`. -/
lemma localCoordVecField_sum {ι : Type*} {r : WithTop ℕ∞} (c : M) (s : Finset ι)
    (f : ι → Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯) {z : E} (hz : z ∈ (extChartAt I c).target) :
    localCoordVecField c ((∑ i ∈ s, f i : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯)) z =
      ∑ i ∈ s, localCoordVecField c (f i) z := by
  have hy := (extChartAt I c).map_target hz
  rw [← (extChartAt I c).right_inv hz,
    ← trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c
      ((∑ i ∈ s, f i : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯)) hy,
    sum_section_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c (f i) hy,
    (extChartAt I c).right_inv hz]

/-- Open ball neighborhood around `p` pulled back along `extChartAt I p`. -/
@[expose] def extChartAtOpenBall (I : ModelWithCorners ℝ E H) (p : M) (ρ : ℝ) : Set M :=
  (extChartAt I p).source ∩ extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) ρ

omit [IsManifold I 1 M] in
/-- `extChartAtOpenBall I p ρ` is open in `M`. -/
lemma isOpen_extChartAtOpenBall (I : ModelWithCorners ℝ E H) (p : M) (ρ : ℝ) :
    IsOpen (extChartAtOpenBall I p ρ) :=
  (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball

omit [IsManifold I 1 M] in
/-- The center `p` belongs to `extChartAtOpenBall I p ρ` for `0 < ρ`. -/
lemma self_mem_extChartAtOpenBall (I : ModelWithCorners ℝ E H) (p : M) {ρ : ℝ} (hρ : 0 < ρ) :
    p ∈ extChartAtOpenBall I p ρ :=
  ⟨mem_extChartAt_source p, Metric.mem_ball_self hρ⟩

/-- Tangent-bundle extended chart evaluation on `sectionToContMDiffMap r X u`. -/
lemma extChartAt_tangent_sectionToContMDiffMap {r : WithTop ℕ∞} (y : TangentBundle I M)
    (X : Cₛ^r⟮I; E, fun w : M ↦ TangentSpace I w⟯) (u : M) :
    (sectionToContMDiffMap r X u ∈ (extChartAt I.tangent y).source ↔
      u ∈ (chartAt H y.proj).source) ∧
    (u ∈ (chartAt H y.proj).source → extChartAt I.tangent y (sectionToContMDiffMap r X u) =
      (extChartAt I y.proj u,
        (trivializationAt E (fun w : M ↦ TangentSpace I w) y.proj).continuousLinearMapAt ℝ
          u (X u))) := by
  set y₀ := y.proj; set T := trivializationAt E (fun w : M ↦ TangentSpace I w) y₀
  have hext : extChartAt I.tangent y =
      T.toPartialEquiv ≫ (extChartAt I y₀).prod (PartialEquiv.refl E) := FiberBundle.extChartAt y
  have hcoe : sectionToContMDiffMap r X u = TotalSpace.mk' E u (X u) := rfl
  rw [hcoe]; refine ⟨?_, fun hu ↦ ?_⟩
  · rw [hext, PartialEquiv.trans_source, PartialEquiv.prod_source, extChartAt_source,
      PartialEquiv.refl_source]
    refine ⟨fun ⟨hs, _⟩ ↦ by rwa [TangentBundle.trivializationAt_source] at hs, fun hu ↦ ?_⟩
    have hs : (⟨u, X u⟩ : TangentBundle I M) ∈ T.source := by
      rwa [TangentBundle.trivializationAt_source]
    exact ⟨hs, by change (T ⟨u, X u⟩).1 ∈ (chartAt H y₀).source; rwa [T.coe_fst hs], trivial⟩
  · rw [hext, PartialEquiv.trans_apply]
    have htriv : T ⟨u, X u⟩ = (u, T.continuousLinearMapAt ℝ u (X u)) := Prod.ext rfl
      (by simp [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
        show u ∈ T.baseSet from hu])
    change ((extChartAt I y₀).prod (PartialEquiv.refl E)) (T ⟨u, X u⟩) = _; rw [htriv]; rfl

/-- Centered tangent-bundle extended chart evaluation on `sectionToContMDiffMap r X` along
`(extChartAt I c).symm`. -/
lemma extChartAt_tangent_zero_sectionToContMDiffMap {r : WithTop ℕ∞} (c : M)
    (X : Cₛ^r⟮I; E, fun w : M ↦ TangentSpace I w⟯) {z : E} (hz : z ∈ (extChartAt I c).target) :
    sectionToContMDiffMap r X ((extChartAt I c).symm z) ∈
      (extChartAt I.tangent (⟨c, 0⟩ : TangentBundle I M)).source ∧
    extChartAt I.tangent (⟨c, 0⟩ : TangentBundle I M)
        (sectionToContMDiffMap r X ((extChartAt I c).symm z)) = (z, localCoordVecField c X z) := by
  have h := extChartAt_tangent_sectionToContMDiffMap (r := r) ⟨c, 0⟩ X ((extChartAt I c).symm z)
  have hu_ext : (extChartAt I c).symm z ∈ (extChartAt I c).source := (extChartAt I c).map_target hz
  have hu_src : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    rwa [← extChartAt_source (I := I)]
  refine ⟨h.1.mpr hu_src, (h.2 hu_src).trans ?_⟩
  change (extChartAt I c _, (trivializationAt E (fun w : M ↦ TangentSpace I w) c
    ).continuousLinearMapAt ℝ ((extChartAt I c).symm z) (X ((extChartAt I c).symm z))) = _
  rw [trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c X hu_ext,
    (extChartAt I c).right_inv hz]

variable [BoundarylessManifold I M]

/-- On a boundaryless $C^1$ manifold, every extended chart target `(extChartAt I c).target` is open
in the model vector space `E`. -/
lemma isOpen_extChartAt_target_of_boundaryless (c : M) : IsOpen (extChartAt I c).target := by
  rw [isOpen_iff_mem_nhds]; intro z hz; set y := (extChartAt I c).symm z
  have hy_src : y ∈ (chartAt H c).source := by
    rw [← extChartAt_source (I := I)]; exact (extChartAt I c).map_target hz
  have hint : extChartAt I c y ∈ interior (extChartAt I c).target := by
    simpa only [← extChartAt.eq_1] using
      (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
        (chart_mem_atlas H c) hy_src).mp BoundarylessManifold.isInteriorPoint
  rwa [(extChartAt I c).right_inv hz, mem_interior_iff_mem_nhds] at hint

/-- On `(extChartAt I c).target`, `Dynamics.ClosingLemma.chartVecField (chartAt H c) X` coincides
with `localCoordVecField c X`. -/
lemma chartVecField_eq_localCoordVecField (c : M) (X : (x : M) → TangentSpace I x)
    {z : E} (hz : z ∈ (extChartAt I c).target) :
    Dynamics.ClosingLemma.chartVecField (chartAt H c) X z = localCoordVecField c X z := by
  set φ := extChartAt I c; set y := φ.symm z; have hy_ext : y ∈ φ.source := φ.map_target hz
  have hy_src : y ∈ (chartAt H c).source := by rwa [← extChartAt_source (I := I)]
  have hopen_tgt : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless c
  have hmd1 := (hasMFDerivAt_extChartAt (I := I) hy_src).mdifferentiableAt
  have hmd2 := ((contMDiffOn_extChartAt_symm c z hz).contMDiffAt
    (hopen_tgt.mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hLR : (mfderiv I 𝓘(ℝ, E) φ y).comp (mfderiv 𝓘(ℝ, E) I φ.symm z) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) z) :=
    ((hmd1.hasMFDerivAt.comp z hmd2.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.mem_of_superset (hopen_tgt.mem_nhds hz) fun w hw ↦ (φ.right_inv hw).symm)
        ).mfderiv.symm.trans (mfderiv_id (I := 𝓘(ℝ, E)))
  have hRL : (mfderiv 𝓘(ℝ, E) I φ.symm z).comp (mfderiv I 𝓘(ℝ, E) φ y) =
      ContinuousLinearMap.id ℝ (TangentSpace I y) := by
    have hmd2' : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ y) := by rwa [φ.right_inv hz]
    have hEq := ((hmd2'.hasMFDerivAt.comp y hmd1.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.mem_of_superset ((isOpen_extChartAt_source c).mem_nhds hy_ext) fun w hw ↦
        (φ.left_inv hw).symm)).mfderiv.symm.trans (mfderiv_id (I := I))
    rwa [φ.right_inv hz] at hEq
  let eqv : TangentSpace 𝓘(ℝ, E) z ≃L[ℝ] TangentSpace I y :=
    ContinuousLinearEquiv.equivOfInverse (mfderiv 𝓘(ℝ, E) I φ.symm z) (mfderiv I 𝓘(ℝ, E) φ y)
      (fun v ↦ congrArg (· v) hLR) (fun v ↦ congrArg (· v) hRL)
  have hpull : Dynamics.ClosingLemma.chartVecField (chartAt H c) X z =
      mfderiv I 𝓘(ℝ, E) φ y (X y) := by
    rw [Dynamics.ClosingLemma.chartVecField_def, VectorField.mpullback_apply]
    change (eqv : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace I y).inverse (X y) = _
    rw [ContinuousLinearMap.inverse_equiv]; rfl
  have h1 : mfderiv I 𝓘(ℝ, E) φ y (X y) =
      (trivializationAt E (fun x : M ↦ TangentSpace I x) c).continuousLinearMapAt ℝ y (X y) := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy_src]; rfl
  exact hpull.trans (h1.trans <| by
    rw [trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c X hy_ext,
      φ.right_inv hz])

/-- `IsHyperbolicSingularityAt X x` is equivalent to `Dynamics.IsHyperbolicSingularity` of
`localCoordVecField x X` at `extChartAt I x x`. -/
lemma isHyperbolicSingularityAt_iff_localCoordVecField {X : (x : M) → TangentSpace I x} {x : M} :
    IsHyperbolicSingularityAt X x ↔
      Dynamics.IsHyperbolicSingularity (localCoordVecField x X) (extChartAt I x x) := by
  have hev : Dynamics.ClosingLemma.chartVecField (chartAt H x) X =ᶠ[𝓝 (extChartAt I x x)]
      localCoordVecField x X :=
    Filter.mem_of_superset ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds
      (mem_extChartAt_target x)) fun z hz ↦ chartVecField_eq_localCoordVecField x X hz
  rw [isHyperbolicSingularityAt_iff, Dynamics.isHyperbolicSingularity_iff,
    Dynamics.isHyperbolicSingularity_iff, hev.differentiableAt_iff, hev.eq_of_nhds, hev.fderiv_eq]

/-- At `extChartAt I p p`, `localCoordVecField p X` is $C^1$ for any $C^1$ vector field `X`. -/
lemma contDiffAt_localCoordVecField_self (p : M) {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ContDiffAt ℝ 1 (localCoordVecField p X) (extChartAt I p p) := by
  set φ := extChartAt I p; set T := trivializationAt E (fun x : M ↦ TangentSpace I x) p
  have hnhds : φ.target ∈ 𝓝 (φ p) :=
    (isOpen_extChartAt_target_of_boundaryless p).mem_nhds (mem_extChartAt_target p)
  have hsec_triv : ContMDiffAt I 𝓘(ℝ, E) 1 (fun w ↦ (T ⟨w, X w⟩).2) (φ.symm (φ p)) := by
    have h := (Bundle.contMDiffAt_section_iff p).mp (hv p)
    rwa [φ.left_inv (mem_extChartAt_source p)]
  have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I 1 φ.symm (φ p) :=
    (contMDiffOn_extChartAt_symm (I := I) p (φ p) (mem_extChartAt_target p)).contMDiffAt hnhds
  exact contMDiffAt_iff_contDiffAt.mp ((hsec_triv.comp (φ p) hsymm_at).congr_of_eventuallyEq
    (Filter.mem_of_superset hnhds fun w hw ↦
      (trivializationAt_snd_symm_eq_localCoordVecField p X hw).symm))

/-- On `(extChartAt I c).target`, `localCoordVecField c X` is continuous for continuous `X`. -/
lemma continuousOn_localCoordVecField (c : M) {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ContinuousOn (localCoordVecField c X) (extChartAt I c).target := by
  set φ := extChartAt I c; set T := trivializationAt E (fun x : M ↦ TangentSpace I x) c
  have hopen_tgt : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless c
  intro z hz; set y := φ.symm z
  have hy_base : y ∈ T.baseSet := by
    change y ∈ (chartAt H c).source; rw [← extChartAt_source (I := I)]; exact φ.map_target hz
  have hmem : (⟨y, X y⟩ : TangentBundle I M) ∈ T.source := by
    rw [TangentBundle.trivializationAt_source]; exact hy_base
  have htriv_cont : ContinuousAt (fun w ↦ (T ⟨w, X w⟩).2) (φ.symm z) :=
    ContinuousAt.comp (g := Prod.snd) (f := fun w : M ↦ T ⟨w, X w⟩)
      continuous_snd.continuousAt (ContinuousAt.comp (T.continuousAt hmem) hX.continuousAt)
  exact (ContinuousAt.congr (ContinuousAt.comp htriv_cont
    ((continuousOn_extChartAt_symm c).continuousAt (hopen_tgt.mem_nhds hz)))
    (Filter.mem_of_superset (hopen_tgt.mem_nhds hz) fun w hw ↦
      trivializationAt_snd_symm_eq_localCoordVecField c X hw)).continuousWithinAt

/-- At a singularity `X x = 0` inside `(extChartAt I c).source`, `fderiv ℝ (localCoordVecField c X)`
at `extChartAt I c x` is conjugate to `fderiv ℝ (localCoordVecField x X)` at `extChartAt I x x`. -/
lemma exists_conj_fderiv_localCoordVecField_at_zero {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {c x : M} (hx_src : x ∈ (extChartAt I c).source) (hx0 : X x = 0) :
    ∃ e : E ≃L[ℝ] E,
      fderiv ℝ (localCoordVecField c X) (extChartAt I c x) =
        (e : E →L[ℝ] E).comp
          ((fderiv ℝ (localCoordVecField x X) (extChartAt I x x)).comp (e.symm : E →L[ℝ] E)) := by
  set φ_c := extChartAt I c; set φ_x := extChartAt I x; set z_c := φ_c x; set z_x := φ_x x
  have hz_c : z_c ∈ φ_c.target := φ_c.map_source hx_src
  have hopen_c : IsOpen φ_c.target := isOpen_extChartAt_target_of_boundaryless c
  set L_xc := tangentCoordChange I x c x; set L_cx := tangentCoordChange I c x x
  have hLR (v : E) : L_cx (L_xc v) = v := by
    dsimp only [L_xc, L_cx]
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx_src⟩, mem_extChartAt_source x⟩,
      tangentCoordChange_self (mem_extChartAt_source x)]
  have hRL (v : E) : L_xc (L_cx v) = v := by
    dsimp only [L_xc, L_cx]
    rw [tangentCoordChange_comp ⟨⟨hx_src, mem_extChartAt_source x⟩, hx_src⟩,
      tangentCoordChange_self hx_src]
  refine ⟨ContinuousLinearEquiv.equivOfInverse L_xc L_cx hLR hRL, ?_⟩
  have hτ_deriv : HasFDerivAt (φ_x ∘ φ_c.symm) L_cx z_c :=
    (hasFDerivWithinAt_tangentCoordChange ⟨hx_src, mem_extChartAt_source x⟩).hasFDerivAt
      (Filter.mem_of_superset (hopen_c.mem_nhds hz_c) (extChartAt_target_subset_range c))
  have hτ_zc : (φ_x ∘ φ_c.symm) z_c = z_x := by simp [z_c, z_x, φ_c.left_inv hx_src]
  set W_x := localCoordVecField x X
  have hWx_zero : W_x z_x = 0 := localCoordVecField_eq_zero_of_eq_zero (mem_extChartAt_source x) hx0
  have hWx_deriv : HasFDerivAt W_x (fderiv ℝ W_x z_x) ((φ_x ∘ φ_c.symm) z_c) := by
    rw [hτ_zc]
    exact ((contDiffAt_localCoordVecField_self x hv).differentiableAt one_ne_zero).hasFDerivAt
  have hg_deriv := hWx_deriv.comp z_c hτ_deriv
  have hg_zero : (W_x ∘ (φ_x ∘ φ_c.symm)) z_c = 0 := by rw [Function.comp_apply, hτ_zc, hWx_zero]
  let L (z : E) : E →L[ℝ] E := tangentCoordChange I x c (φ_c.symm z)
  have hL_at : L z_c = L_xc := by dsimp only [L, z_c, L_xc]; rw [φ_c.left_inv hx_src]
  have hsymm_cont := (continuousOn_extChartAt_symm c).continuousAt (hopen_c.mem_nhds hz_c)
  have hL_cont : ContinuousAt L z_c := by
    have hmem_inter : φ_c.symm z_c ∈ φ_x.source ∩ φ_c.source := by
      rw [φ_c.left_inv hx_src]; exact ⟨mem_extChartAt_source x, hx_src⟩
    exact ((continuousOn_tangentCoordChange x c).continuousAt
      (((isOpen_extChartAt_source x).inter (isOpen_extChartAt_source c)).mem_nhds hmem_inter)).comp
      hsymm_cont
  have hprod_deriv := hasFDerivAt_clm_apply_of_eq_zero hL_cont hg_zero hg_deriv
  rw [hL_at] at hprod_deriv
  have hev : localCoordVecField c X =ᶠ[𝓝 z_c] fun z ↦ L z ((W_x ∘ (φ_x ∘ φ_c.symm)) z) := by
    have hpre : φ_c.symm ⁻¹' φ_x.source ∈ 𝓝 z_c := hsymm_cont.preimage_mem_nhds
      ((isOpen_extChartAt_source x).mem_nhds (by
        rw [φ_c.left_inv hx_src]; exact mem_extChartAt_source x))
    filter_upwards [hopen_c.mem_nhds hz_c, hpre] with z hz_t hy_x
    set y := φ_c.symm z; have hy_c : y ∈ φ_c.source := φ_c.map_target hz_t
    have hy_csrc : y ∈ (chartAt H c).source := by rwa [← extChartAt_source (I := I)]
    have hy_xsrc : y ∈ (chartAt H x).source := by rwa [← extChartAt_source (I := I)]
    have h1 : localCoordVecField c X z = tangentCoordChange I y c y (X y) := by
      rw [← φ_c.right_inv hz_t,
        ← trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply c X hy_c,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy_csrc]; rfl
    have h2 : W_x (φ_x y) = tangentCoordChange I y x y (X y) := by
      dsimp only [W_x, φ_x]
      rw [← trivializationAt_continuousLinearMapAt_eq_localCoordVecField_apply x X hy_x,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy_xsrc]; rfl
    dsimp only [L, Function.comp_apply, y]; rw [h1, h2]
    exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy_x⟩, hy_c⟩).symm
  exact (hprod_deriv.congr_of_eventuallyEq hev).fderiv

end ManifoldCoords

section DynamicIsolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] [CompactSpace M]

include I in
/-- Around any point `p : M` of a compact boundaryless $C^1$ manifold, the model vector space `E`
is finite-dimensional. -/
lemma finiteDimensional_model_of_point (p : M) : FiniteDimensional ℝ E := by
  set φ := extChartAt I p
  obtain ⟨r, hr_pos, hr_sub⟩ : ∃ r > 0, Metric.closedBall p r ⊆ φ.source := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (extChartAt_source_mem_nhds (I := I) p)
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  have hK_comp : IsCompact (φ '' Metric.closedBall p r) :=
    isClosed_closedBall.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (I := I) p).mono hr_sub)
  have hopen := isOpen_extChartAt_target_of_boundaryless (I := I) p
  have hpre : φ.target ∩ φ.symm ⁻¹' Metric.ball p r ∈ 𝓝 (φ p) :=
    Filter.inter_mem (hopen.mem_nhds (mem_extChartAt_target (I := I) p))
      (((continuousOn_extChartAt_symm (I := I) p).continuousAt
        (hopen.mem_nhds (mem_extChartAt_target (I := I) p))).preimage_mem_nhds (by
          rw [φ.left_inv (mem_extChartAt_source (I := I) p)]; exact Metric.ball_mem_nhds p hr_pos))
  have hK_nhds : φ '' Metric.closedBall p r ∈ 𝓝 (φ p) := Filter.mem_of_superset hpre
    fun z ⟨hz_t, hz_b⟩ ↦ ⟨φ.symm z, Metric.ball_subset_closedBall hz_b, φ.right_inv hz_t⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hK_nhds
  exact FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hε)
    (hK_comp.of_isClosed_subset isClosed_closedBall
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball))

/-- If at every singularity `x ∈ singSet X` of a $C^1$ vector field `X` on a compact boundaryless
manifold `M`, `fderiv ℝ (localCoordVecField x X) (extChartAt I x x)` is invertible, then
`singSet X` is finite. -/
theorem finite_singSet_of_forall_isUnit_fderiv_localCoordVecField
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hunit : ∀ x ∈ singSet X,
      IsUnit (fderiv ℝ (localCoordVecField x X) (extChartAt I x x))) :
    (singSet X).Finite := by
  have hcomp : IsCompact (singSet X) := (isClosed_singSet_of_continuous hv.continuous).isCompact
  have hopen_each (p : M) : ∃ U : Set M, p ∈ singSet X →
      IsOpen U ∧ p ∈ U ∧ U ∩ singSet X = {p} := by
    by_cases hp : p ∈ singSet X
    · have hVp := localCoordVecField_eq_zero_of_eq_zero (mem_extChartAt_source p)
        (mem_singSet_iff.mp hp)
      obtain ⟨r, hr_pos, δ₀, hδ₀_pos, hr_iso⟩ := exists_ball_unique_zero_linearShift hVp
        ((contDiffAt_localCoordVecField_self p hv).differentiableAt one_ne_zero).hasFDerivAt
        (hunit p hp)
      refine ⟨extChartAtOpenBall I p r, fun _ ↦ ⟨isOpen_extChartAtOpenBall I p r,
        self_mem_extChartAtOpenBall I p hr_pos, ?_⟩⟩
      ext y; simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨⟨hy_src, hy_ball⟩, hy_sing⟩ ↦ ?_,
        by rintro rfl; exact ⟨self_mem_extChartAtOpenBall I y hr_pos, hp⟩⟩
      have hVy := localCoordVecField_eq_zero_of_eq_zero hy_src (mem_singSet_iff.mp hy_sing)
      exact (extChartAt I p).injOn hy_src (mem_extChartAt_source p) (hr_iso 0
        (by simpa using hδ₀_pos) (extChartAt I p y) hy_ball (by rwa [zero_smul, add_zero]))
    · exact ⟨∅, fun h ↦ False.elim (hp h)⟩
  choose U hU_props using hopen_each
  obtain ⟨F, hF_sub, hF_cov⟩ := hcomp.elim_nhds_subcover U
    (fun p hp ↦ (hU_props p hp).1.mem_nhds (hU_props p hp).2.1)
  refine F.finite_toSet.subset fun y hy ↦ ?_
  obtain ⟨p, hpF, hyU⟩ := mem_iUnion₂.mp (hF_cov hy)
  have hyp : y = p := mem_singleton_iff.mp ((hU_props p (hF_sub p hpF)).2.2 ▸ ⟨hyU, hy⟩)
  exact hyp ▸ hpF

/-- If every singularity of a $C^1$ vector field `X` on a compact boundaryless manifold `M` is
hyperbolic, then `singSet X` is finite. -/
theorem finite_singSet_of_forall_isHyperbolicSingularityAt (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hhyp : ∀ x ∈ singSet X, IsHyperbolicSingularityAt X x) : (singSet X).Finite := by
  rcases isEmpty_or_nonempty M with hE | ⟨⟨p₀⟩⟩
  · exact Set.toFinite _
  · have : FiniteDimensional ℝ E := finiteDimensional_model_of_point (I := I) p₀
    refine finite_singSet_of_forall_isUnit_fderiv_localCoordVecField X hv fun x hx ↦ ?_
    obtain ⟨_, _, hspec⟩ := Dynamics.isHyperbolicSingularity_iff.mp
      (isHyperbolicSingularityAt_iff_localCoordVecField.mp (hhyp x hx))
    have hspec' :
        (fderiv ℝ (localCoordVecField x X) (extChartAt I x x)).IsSpectrallyHyperbolic :=
      fun μ hμ ↦ hspec μ ((Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly _ μ).mpr hμ)
    exact hspec'.isUnit

variable [CompleteSpace E]

/-- **Hyperbolicity of all singularities implies dynamic isolation of `Sing(X)`** (Section 1,
lines 265–266). -/
theorem isDynamicallyIsolatedSing_of_forall_isHyperbolicSingularityAt
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hhyp : ∀ x ∈ singSet X, IsHyperbolicSingularityAt X x) :
    IsDynamicallyIsolatedSing X hv := by
  rw [isDynamicallyIsolatedSing_iff]
  rcases isEmpty_or_nonempty M with hE | ⟨⟨p_ne⟩⟩
  · exact ⟨∅, isOpen_empty, fun x _ ↦ hE.elim x, fun x ↦ hE.elim x⟩
  have : FiniteDimensional ℝ E := finiteDimensional_model_of_point (I := I) p_ne
  have hfin : (singSet X).Finite := finite_singSet_of_forall_isHyperbolicSingularityAt X hv hhyp
  set φ_flow := flowOfVecField X hv
  have hloc (p : M) : ∃ B : Set M, p ∈ singSet X →
      IsOpen B ∧ p ∈ B ∧ ∀ x : M, (∀ t : ℝ, φ_flow t x ∈ B) → x = p := by
    by_cases hp : p ∈ singSet X
    · set φ := extChartAt I p
      obtain ⟨r, hr_pos, _, hr_inv⟩ := exists_ball_invariant_eq_of_isHyperbolicSingularity
        ((isOpen_extChartAt_target_of_boundaryless (I := I) p).mem_nhds
          (mem_extChartAt_target (I := I) p))
        (continuousOn_localCoordVecField p hv.continuous)
        (isHyperbolicSingularityAt_iff_localCoordVecField.mp (hhyp p hp))
      refine ⟨extChartAtOpenBall I p r, fun _ ↦ ⟨isOpen_extChartAtOpenBall I p r,
        self_mem_extChartAtOpenBall I p hr_pos, fun x hxB ↦ ?_⟩⟩
      let u (t : ℝ) : E := φ (φ_flow t x)
      have hu_deriv (t : ℝ) : HasDerivAt u (localCoordVecField p X (u t)) t :=
        hasDerivAt_extChartAt_of_isMIntegralCurveAt (isMIntegralCurve_flowOfVecField X hv x t)
          (hxB t).1
      have hu0 : φ x = φ p := by
        simpa only [u, Flow.map_zero_apply] using hr_inv u (fun t ↦ (hxB t).2) hu_deriv
      exact φ.injOn (by simpa only [Flow.map_zero_apply] using (hxB 0).1)
        (mem_extChartAt_source p) hu0
    · exact ⟨∅, fun h ↦ False.elim (hp h)⟩
  choose B hB_props using hloc
  have hdisj_ex : ∃ W : M → Set M, (∀ p ∈ singSet X, IsOpen (W p) ∧ p ∈ W p ∧ W p ⊆ B p) ∧
      (singSet X).PairwiseDisjoint W := by
    classical
    set F : Finset M := hfin.toFinset
    have hsep (p) (_ : p ∈ F) : ∃ ρ > 0, ∀ q ∈ F, q ≠ p → dist p q ≥ 2 * ρ := by
      by_cases hother : (F.erase p).Nonempty
      · obtain ⟨q₀, hq₀, hmin⟩ := (F.erase p).exists_min_image (fun q ↦ dist p q) hother
        exact ⟨dist p q₀ / 2, half_pos (dist_pos.mpr (Finset.mem_erase.mp hq₀).1.symm),
          fun q hq hqp' ↦ by linarith [hmin q (Finset.mem_erase.mpr ⟨hqp', hq⟩)]⟩
      · exact ⟨1, zero_lt_one, fun q hq hqp ↦
          False.elim (hother ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩⟩)⟩
    choose ρ hρ_pos hρ_sep using hsep
    refine ⟨fun p ↦ if hp : p ∈ F then B p ∩ Metric.ball p (ρ p hp) else ∅, fun p hp ↦ ?_,
      fun p hp q hq hpq ↦ ?_⟩
    · have hpF : p ∈ F := hfin.mem_toFinset.mpr hp; simp only [hpF, dite_true]
      exact ⟨(hB_props p hp).1.inter Metric.isOpen_ball,
        ⟨(hB_props p hp).2.1, Metric.mem_ball_self (hρ_pos p hpF)⟩, inter_subset_left⟩
    · have hpF : p ∈ F := hfin.mem_toFinset.mpr hp; have hqF : q ∈ F := hfin.mem_toFinset.mpr hq
      simp only [Function.onFun, hpF, hqF, dite_true]
      refine Set.disjoint_left.mpr fun z hzp hzq ↦ ?_
      have htri : dist p q ≤ dist z p + dist z q := by
        simpa only [dist_comm] using dist_triangle p z q
      linarith [Metric.mem_ball.mp hzp.2, Metric.mem_ball.mp hzq.2,
        hρ_sep p hpF q hqF hpq.symm, hρ_sep q hqF p hpF hpq, dist_comm p q]
  obtain ⟨W, hW_props, hW_disj⟩ := hdisj_ex
  refine ⟨⋃ p ∈ singSet X, W p, isOpen_biUnion fun p hp ↦ (hW_props p hp).1,
    fun p hp ↦ mem_biUnion hp (hW_props p hp).2.1, fun x hxU ↦ ?_⟩
  obtain ⟨p₀, hp₀, hxp₀⟩ := mem_iUnion₂.mp (by simpa only [Flow.map_zero_apply] using hxU 0)
  have hcov : range (fun t : ℝ ↦ φ_flow t x) ⊆ W p₀ ∪ ⋃ p ∈ singSet X \ {p₀}, W p := by
    rintro _ ⟨t, rfl⟩; obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp (hxU t)
    by_cases hpeq : p = p₀
    · exact Or.inl (hpeq ▸ htp)
    · exact Or.inr (mem_biUnion (s := singSet X \ {p₀}) ⟨hp, hpeq⟩ htp)
  have hconn : IsPreconnected (range fun t : ℝ ↦ φ_flow t x) :=
    isPreconnected_range (φ_flow.continuous continuous_id continuous_const)
  have hsub_Wp0 : range (fun t : ℝ ↦ φ_flow t x) ⊆ W p₀ :=
    hconn.subset_left_of_subset_union (hW_props p₀ hp₀).1
      (isOpen_biUnion fun p (hp : p ∈ singSet X \ {p₀}) ↦ (hW_props p hp.1).1)
      (Set.disjoint_iUnion₂_right.mpr fun p (hp : p ∈ singSet X \ {p₀}) ↦
        hW_disj hp₀ hp.1 (Ne.symm hp.2)) hcov ⟨x, ⟨0, Flow.map_zero_apply φ_flow x⟩, hxp₀⟩
  exact ((hB_props p₀ hp₀).2.2 x fun t ↦ (hW_props p₀ hp₀).2.2 (hsub_Wp0 ⟨t, rfl⟩)) ▸ hp₀

end DynamicIsolation

end

end Papers.arxiv_2506_02383
