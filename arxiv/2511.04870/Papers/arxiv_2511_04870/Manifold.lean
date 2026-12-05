/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Betken, Aljosa Marjanovic, Katharina
   Proksch, "Extending Characterizations of Multivariate Laws via Distance Distributions",
   arXiv:2511.04870, https://arxiv.org/abs/2511.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04870.Characterization
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-!
# Characterization of Laws on Compact Riemannian Manifolds

Extension of the Maa--Pearl--Bartoszyński characterization of multivariate probability densities
via interpoint distance distributions to compact boundaryless smooth Riemannian manifolds equipped
with the Riemannian volume measure and geodesic distance (Section 2, Corollary 2,
`\label{cor::manifold}` and `\label{eqn::Phi_bound_corollary}`).

## Main declarations

- `Papers.«arxiv-2511.04870».isAhlforsRegularDist_riemannianVolume`: uniform two-sided polynomial
  geodesic ball volume bounds `c * t ^ k ≤ Φ(x, t) ≤ C * t ^ k` on compact Riemannian manifolds
  (`\label{eqn::Phi_bound_corollary}`).
- `Papers.«arxiv-2511.04870».isVolumeRegular_riemannianVolume`: volume regularity of the geodesic
  distance with unit asymptotic volume ratio on compact Riemannian manifolds.
- `Papers.«arxiv-2511.04870».compact_riemannian_manifold_characterization_of_osc`: characterization
  via Theorem 3 and Lebesgue differentiation on doubling metric spaces when densities have
  uniformly bounded centered oscillations.
- `Papers.«arxiv-2511.04870».compact_riemannian_manifold_characterization`: unconditional
  characterization `f =ᵐ[μ] g ↔ dist(X₁, X₂) ≃ᵈ dist(Y₁, Y₂) ≃ᵈ dist(X₃, Y₃)` for all
  `f, g ∈ L²(μ)` on compact Riemannian manifolds (Corollary 2, `\label{cor::manifold}`).

## Source correspondence

- `main.tex` (`arXiv:2511.04870`):
  - `\label{eqn::Phi_bound_corollary}`: `isAhlforsRegularDist_riemannianVolume`,
    `isVolumeRegular_riemannianVolume`
  - `\label{cor::manifold}`: `compact_riemannian_manifold_characterization_of_osc`,
    `compact_riemannian_manifold_characterization`

## Formalization notes

None.
-/

public section

open Bundle Filter Function InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2511_04870

section RiemannianVolumeRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] in
private lemma hBall_dist_eq (x : M) (t : ℝ) :
    hBall (fun a b : M ↦ dist a b) x t = Metric.ball x t := by
  ext y
  simp [hBall_def, Metric.mem_ball, dist_comm]

omit [CompactSpace M] [Nonempty M] in
private lemma riemannianVolume_ball_local_bounds (p : M) :
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧
      ∀ x ∈ Metric.ball p r, ∀ t : ℝ, 0 < t → t < r →
        c * t ^ Module.finrank ℝ E ≤ (TauCeti.riemannianVolume I M (Metric.ball x t)).toReal ∧
        (TauCeti.riemannianVolume I M (Metric.ball x t)).toReal ≤
          C * t ^ Module.finrank ℝ E := by
  let n := Module.finrank ℝ E
  obtain ⟨r₁, hr₁, hn₁, hdist⟩ :=
    TauCeti.Manifold.exists_isNormalDomain_ball_dist_riemannianExp_bounds
      (I := I) (M := M) p (c := (2 : ℝ≥0)) one_lt_two
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p)))
  let e : F ≃ₗᵢ[ℝ] TangentSpace I p := b.repr.symm
  let e₀ := EuclideanSpace.basisFun (Fin (Module.finrank ℝ (TangentSpace I p))) ℝ
  let f : F → M := TauCeti.Manifold.riemannianExp I M p ∘ e
  let J : F → ℝ := TauCeti.riemannianJacobian (I := I) e₀.toBasis f
  have he_ball : ∀ (u : F) (s : ℝ), e '' Metric.ball u s = Metric.ball (e u) s := by
    intro u s
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [Metric.mem_ball, dist_eq_norm, ← map_sub] using hz
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      simpa [Metric.mem_ball, dist_eq_norm, ← e.norm_map (e.symm w - u), map_sub] using hw
  have hmaps_ball : ∀ {s : ℝ}, MapsTo e (Metric.ball (0 : F) s) (Metric.ball 0 s) := by
    intro s u hu
    simpa [Metric.mem_ball, dist_zero_right] using hu
  have hJ0 : J 0 = 1 := by
    have hcomp := TauCeti.riemannianJacobian_comp_continuousLinearEquiv (I := I)
      e.toContinuousLinearEquiv e₀.toBasis (f := TauCeti.Manifold.riemannianExp I M p) (x := 0)
      (by
        rw [map_zero]
        exact (TauCeti.Manifold.contMDiffAt_riemannianExp (I := I) (M := M)
          (TauCeti.Manifold.zero_mem_expDomain p)).mdifferentiableAt (by simp))
    have hmap : e₀.toBasis.map e.toContinuousLinearEquiv.toLinearEquiv = b.toBasis := by
      ext i
      simp [e, e₀, LinearIsometryEquiv.toContinuousLinearEquiv]
    have hinner : ∀ {q : M} (_ : q = p) (w₁ w₂ : TangentSpace I q) (u₁ u₂ : TangentSpace I p),
        (w₁ : E) = u₁ → (w₂ : E) = u₂ → ⟪w₁, w₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ := by
      rintro _ rfl _ _ _ _ rfl rfl; rfl
    have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I
        (TauCeti.Manifold.riemannianExp I M p) 0 (b.toBasis i)) = 1 := by
      ext i j
      rw [Matrix.gram_apply, Matrix.one_apply]
      have h1 : (mfderiv 𝓘(ℝ, TangentSpace I p) I
          (TauCeti.Manifold.riemannianExp I M p) 0 (b.toBasis i) : E) = (b i : E) := by
        rw [TauCeti.Manifold.mfderiv_riemannianExp_apply_zero, OrthonormalBasis.coe_toBasis]
      have h2 : (mfderiv 𝓘(ℝ, TangentSpace I p) I
          (TauCeti.Manifold.riemannianExp I M p) 0 (b.toBasis j) : E) = (b j : E) := by
        rw [TauCeti.Manifold.mfderiv_riemannianExp_apply_zero, OrthonormalBasis.coe_toBasis]
      rw [hinner (TauCeti.Manifold.riemannianExp_zero (I := I) (M := M) p) _ _ (b i) (b j) h1 h2]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    change TauCeti.riemannianJacobian (I := I) e₀.toBasis
      (TauCeti.Manifold.riemannianExp I M p ∘ e.toContinuousLinearEquiv) 0 = 1
    rw [hcomp, hmap, map_zero, TauCeti.riemannianJacobian_eq_sqrt_det_gram, hgram,
      Matrix.det_one, Real.sqrt_one]
  have hf_smooth : ContMDiffOn 𝓘(ℝ, F) I ∞ f (Metric.ball 0 r₁) :=
    ((TauCeti.Manifold.contMDiffOn_riemannianExp (I := I) (M := M) p).mono
      hn₁.subset_expDomain).comp e.toContinuousLinearMap.contDiff.contMDiff.contMDiffOn hmaps_ball
  have hJ_cont : ContinuousOn J (Metric.ball 0 r₁) :=
    TauCeti.continuousOn_riemannianJacobian (I := I) e₀.toBasis
      (hf_smooth.of_le (by simp)) Metric.isOpen_ball
  have hJ_at0 : ContinuousAt J 0 :=
    hJ_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
  have hJ_ev : ∀ᶠ u in 𝓝 (0 : F), J u ∈ Ioo (1 / 2 : ℝ) 2 :=
    hJ_at0.preimage_mem_nhds (by rw [hJ0]; exact Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨r', hr', hJ_r'⟩ := Metric.eventually_nhds_iff_ball.mp hJ_ev
  let r₂ := min r₁ r'
  have hr₂_pos : 0 < r₂ := lt_min hr₁ hr'
  have hr₂_le₁ : r₂ ≤ r₁ := min_le_left _ _
  have hr₂_le' : r₂ ≤ r' := min_le_right _ _
  have hJ_bounds : ∀ u ∈ Metric.ball (0 : F) r₂, (1 / 2 : ℝ) ≤ J u ∧ J u ≤ 2 := by
    intro u hu
    have hu' := hJ_r' u (Metric.ball_subset_ball hr₂_le' hu)
    exact ⟨hu'.1.le, hu'.2.le⟩
  let vol₁ := (e₀.toBasis.addHaar (Metric.ball (0 : F) 1)).toReal
  have hvol₁_fin : e₀.toBasis.addHaar (Metric.ball (0 : F) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hvol₁_pos : 0 < vol₁ :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos e₀.toBasis.addHaar (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      hvol₁_fin
  have hfinrank : Module.finrank ℝ F = n := by
    dsimp [F, n]
    rw [finrank_euclideanSpace_fin]
    rfl
  have himg_vol : ∀ (u : F) (s : ℝ), 0 < s →
      Metric.ball u s ⊆ Metric.ball 0 r₂ →
      ENNReal.ofReal ((1 / 2 : ℝ) * s ^ n * vol₁) ≤
        TauCeti.riemannianVolume I M (f '' Metric.ball u s) ∧
      TauCeti.riemannianVolume I M (f '' Metric.ball u s) ≤
        ENNReal.ofReal (2 * s ^ n * vol₁) := by
    intro u s hs hsub
    have hsub₁ : Metric.ball u s ⊆ Metric.ball 0 r₁ :=
      hsub.trans (Metric.ball_subset_ball hr₂_le₁)
    have hinj_f : InjOn f (Metric.ball u s) :=
      (hn₁.injOn.comp e.injective.injOn hmaps_ball).mono hsub₁
    have hdiff_f : ∀ z ∈ Metric.ball u s, MDifferentiableAt 𝓘(ℝ, F) I f z := fun z hz ↦
      ((hf_smooth.contMDiffAt
        (Metric.isOpen_ball.mem_nhds (hsub₁ hz))).mdifferentiableAt (by simp))
    have hcov := e₀.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := I) (M := M) hfinrank
      Metric.isOpen_ball.measurableSet hinj_f hdiff_f (fun _ ↦ (1 : ℝ≥0∞))
    simp only [setLIntegral_one, mul_one] at hcov
    have hhaar : e₀.toBasis.addHaar (Metric.ball u s) =
        ENNReal.ofReal (s ^ n) * ENNReal.ofReal vol₁ := by
      rw [Measure.addHaar_ball_of_pos _ u hs, hfinrank, ENNReal.ofReal_toReal hvol₁_fin]
    have hlo : ENNReal.ofReal (1 / 2 : ℝ) * e₀.toBasis.addHaar (Metric.ball u s) ≤
        ∫⁻ z in Metric.ball u s, ENNReal.ofReal (J z) ∂e₀.toBasis.addHaar := by
      calc ENNReal.ofReal (1 / 2 : ℝ) * e₀.toBasis.addHaar (Metric.ball u s)
          = ∫⁻ _ in Metric.ball u s, ENNReal.ofReal (1 / 2 : ℝ) ∂e₀.toBasis.addHaar := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in Metric.ball u s, ENNReal.ofReal (J z) ∂e₀.toBasis.addHaar :=
            lintegral_mono_ae (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet
              fun z hz ↦ ENNReal.ofReal_le_ofReal (hJ_bounds z (hsub hz)).1)
    have hhi : ∫⁻ z in Metric.ball u s, ENNReal.ofReal (J z) ∂e₀.toBasis.addHaar ≤
        ENNReal.ofReal 2 * e₀.toBasis.addHaar (Metric.ball u s) := by
      calc ∫⁻ z in Metric.ball u s, ENNReal.ofReal (J z) ∂e₀.toBasis.addHaar
          ≤ ∫⁻ _ in Metric.ball u s, ENNReal.ofReal 2 ∂e₀.toBasis.addHaar :=
            lintegral_mono_ae (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet
              fun z hz ↦ ENNReal.ofReal_le_ofReal (hJ_bounds z (hsub hz)).2)
        _ = ENNReal.ofReal 2 * e₀.toBasis.addHaar (Metric.ball u s) := by rw [setLIntegral_const]
    rw [hcov]
    rw [hhaar, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at hlo hhi
    exact ⟨by simpa [mul_assoc] using hlo, by simpa [mul_assoc] using hhi⟩
  refine ⟨r₂ / 4, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * vol₁, 2 * 2 ^ n * vol₁, by positivity,
    by positivity, by positivity, fun x hx t ht htr ↦ ?_⟩
  have hx₁ : x ∈ Metric.ball p r₁ :=
    Metric.ball_subset_ball (by linarith : r₂ / 4 ≤ r₁) hx
  have hx_img : x ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r₁ := by
    rwa [hn₁.image_riemannianExp_ball_eq_ball Subset.rfl]
  let v := TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r₁) x
  have hv_mem : v ∈ Metric.ball 0 r₁ := TauCeti.Manifold.riemannianLog_mem hx_img
  have hv_exp : TauCeti.Manifold.riemannianExp I M p v = x :=
    TauCeti.Manifold.riemannianExp_riemannianLog hx_img
  have hv_norm : ‖v‖ < r₂ / 4 := by
    have hdist_eq := hn₁.dist_eq_norm_riemannianLog_of_mem_ball Subset.rfl hx₁
    rw [← hdist_eq]
    simpa [Metric.mem_ball, dist_comm] using hx
  let u : F := e.symm v
  have hu_norm : ‖u‖ < r₂ / 4 := by
    simpa [u] using hv_norm
  have hball_hi_sub : Metric.ball u (2 * t) ⊆ Metric.ball 0 r₂ := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - u‖ + ‖u‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - u) u
    linarith
  have hball_lo_sub : Metric.ball u (t / 2) ⊆ Metric.ball 0 r₂ :=
    (Metric.ball_subset_ball (by linarith)).trans hball_hi_sub
  have hincl_lo : f '' Metric.ball u (t / 2) ⊆ Metric.ball x t := by
    rw [show f '' Metric.ball u (t / 2) =
        TauCeti.Manifold.riemannianExp I M p '' Metric.ball v (t / 2) by
      rw [Set.image_comp, he_ball, e.apply_symm_apply]]
    rintro _ ⟨w, hw, rfl⟩
    have hw₁ : w ∈ Metric.ball 0 r₁ := by
      have hw_e : e.symm w ∈ Metric.ball u (t / 2) := by
        simpa [Metric.mem_ball, dist_eq_norm, u, ← map_sub] using hw
      simpa using hmaps_ball (Metric.ball_subset_ball hr₂_le₁ (hball_lo_sub hw_e))
    have hbound := (hdist w hw₁ v hv_mem).2
    rw [hv_exp] at hbound
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [Metric.mem_ball]
    norm_cast at hbound
    linarith
  have hincl_hi : Metric.ball x t ⊆ f '' Metric.ball u (2 * t) := by
    rw [show f '' Metric.ball u (2 * t) =
        TauCeti.Manifold.riemannianExp I M p '' Metric.ball v (2 * t) by
      rw [Set.image_comp, he_ball, e.apply_symm_apply]]
    intro y hy
    have hy₁ : y ∈ Metric.ball p r₁ := by
      rw [Metric.mem_ball] at hx hy ⊢
      calc dist y p ≤ dist y x + dist x p := dist_triangle y x p
        _ < r₂ / 4 + r₂ / 4 := add_lt_add (lt_trans hy htr) hx
        _ ≤ r₁ := by linarith
    have hy_img : y ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r₁ := by
      rwa [hn₁.image_riemannianExp_ball_eq_ball Subset.rfl]
    let w := TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 r₁) y
    have hw_mem : w ∈ Metric.ball 0 r₁ := TauCeti.Manifold.riemannianLog_mem hy_img
    have hw_exp : TauCeti.Manifold.riemannianExp I M p w = y :=
      TauCeti.Manifold.riemannianExp_riemannianLog hy_img
    have hbound := (hdist w hw_mem v hv_mem).1
    rw [hw_exp, hv_exp] at hbound
    rw [Metric.mem_ball] at hy
    refine ⟨w, ?_, hw_exp⟩
    rw [Metric.mem_ball, dist_eq_norm]
    norm_cast at hbound
    linarith
  obtain ⟨hlo_vol, _⟩ := himg_vol u (t / 2) (half_pos ht) hball_lo_sub
  obtain ⟨_, hhi_vol⟩ := himg_vol u (2 * t) (by positivity) hball_hi_sub
  have hball_fin : TauCeti.riemannianVolume I M (Metric.ball x t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hincl_hi).trans hhi_vol)
  constructor
  · have h1 := hlo_vol.trans (measure_mono hincl_lo)
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hball_fin).mp h1
    have halg : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * vol₁ * t ^ n =
        (1 / 2 : ℝ) * (t / 2) ^ n * vol₁ := by
      rw [div_pow, div_pow, one_pow]; ring
    linarith
  · have h1 := (measure_mono hincl_hi).trans hhi_vol
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have halg : 2 * (2 * t) ^ n * vol₁ = 2 * 2 ^ n * vol₁ * t ^ n := by
      rw [mul_pow]; ring
    linarith

omit [Nonempty M] in
private lemma riemannianVolume_ball_bounds :
    ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧
      (∀ (x : M) (r : ℝ), 0 < r → r < r₀ →
        c * r ^ Module.finrank ℝ E ≤ (TauCeti.riemannianVolume I M (Metric.ball x r)).toReal) ∧
      (∀ (x : M) (r : ℝ), 0 < r →
        (TauCeti.riemannianVolume I M (Metric.ball x r)).toReal ≤
          C * r ^ Module.finrank ℝ E) := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
      fun x ↦ hE.elim x, fun x ↦ hE.elim x⟩
  choose r c C hr hc hC hloc using fun p : M ↦
    riemannianVolume_ball_local_bounds (I := I) (M := M) p
  obtain ⟨s, hcov⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M ↦ Metric.ball p (r p)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩)
  have hs : s.Nonempty := by
    obtain ⟨x₀⟩ := hNE
    have hx₀ := hcov (mem_univ x₀)
    simp only [mem_iUnion, exists_prop] at hx₀
    obtain ⟨p, hp, _⟩ := hx₀
    exact ⟨p, hp⟩
  let r₀ := s.inf' hs r
  let c₀ := s.inf' hs c
  let C₁ := s.sup' hs C
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hs).mpr fun p _ ↦ hr p
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff hs).mpr fun p _ ↦ hc p
  have hC₁ : 0 < C₁ := by
    obtain ⟨p, hp⟩ := hs
    exact lt_of_lt_of_le (hC p) (Finset.le_sup' C hp)
  let n := Module.finrank ℝ E
  let C₀ := max C₁ (((TauCeti.riemannianVolume I M Set.univ).toReal + 1) / r₀ ^ n)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨c₀, C₀, r₀, hc₀, hC₀, hr₀, ?_, ?_⟩
  · intro x t ht htr
    have hx := hcov (mem_univ x)
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    have htrp : t < r p := lt_of_lt_of_le htr (Finset.inf'_le r hp)
    have hcp : c₀ ≤ c p := Finset.inf'_le c hp
    exact (mul_le_mul_of_nonneg_right hcp (pow_nonneg ht.le n)).trans (hloc p x hxp t ht htrp).1
  · intro x t ht
    by_cases htr : t < r₀
    · have hx := hcov (mem_univ x)
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      have htrp : t < r p := lt_of_lt_of_le htr (Finset.inf'_le r hp)
      have hCp : C p ≤ C₀ := (Finset.le_sup' C hp).trans (le_max_left _ _)
      exact (hloc p x hxp t ht htrp).2.trans
        (mul_le_mul_of_nonneg_right hCp (pow_nonneg ht.le n))
    · push Not at htr
      have hmono : (TauCeti.riemannianVolume I M (Metric.ball x t)).toReal ≤
          (TauCeti.riemannianVolume I M Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      have hpow : r₀ ^ n ≤ t ^ n := pow_le_pow_left₀ hr₀.le htr n
      have hC_ge : ((TauCeti.riemannianVolume I M Set.univ).toReal + 1) / r₀ ^ n ≤ C₀ :=
        le_max_right _ _
      calc (TauCeti.riemannianVolume I M (Metric.ball x t)).toReal
          ≤ (TauCeti.riemannianVolume I M Set.univ).toReal + 1 := by linarith
        _ = (((TauCeti.riemannianVolume I M Set.univ).toReal + 1) / r₀ ^ n) * r₀ ^ n := by
            field_simp [(pow_pos hr₀ n).ne']
        _ ≤ C₀ * r₀ ^ n := mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hr₀.le n)
        _ ≤ C₀ * t ^ n := mul_le_mul_of_nonneg_left hpow hC₀.le

omit [Nonempty M] in
/-- Uniform two-sided geodesic ball volume bounds `c * t ^ k ≤ μ(B_t(x)) ≤ C * t ^ k` on a
compact boundaryless smooth Riemannian `k`-manifold (`k = finrank ℝ E ≥ 1`), proving that the
geodesic distance is locally Ahlfors `k`-regular (`\label{eqn::Phi_bound_corollary}`). -/
theorem isAhlforsRegularDist_riemannianVolume (hdim : 1 ≤ Module.finrank ℝ E) :
    IsAhlforsRegularDist (TauCeti.riemannianVolume I M) (fun x y : M ↦ dist x y)
      (Module.finrank ℝ E) := by
  obtain ⟨c, C, r₀, hc, hC, hr₀, hlb, hub⟩ :=
    riemannianVolume_ball_bounds (I := I) (M := M)
  have hdim_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hdim)
  rw [isAhlforsRegularDist_iff]
  refine ⟨⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero⟩, hdim_pos, c, C, r₀, hc, hC, hr₀,
    fun x t _ ↦ ?_⟩
  rw [hBall_dist_eq]
  refine ⟨Metric.isOpen_ball.measurableSet, fun ht ↦ ?_⟩
  have hfin : TauCeti.riemannianVolume I M (Metric.ball x t) ≠ (⊤ : ℝ≥0∞) :=
    measure_ne_top (TauCeti.riemannianVolume I M) (Metric.ball x t)
  rw [Real.rpow_natCast]
  refine ⟨(ENNReal.ofReal_le_iff_le_toReal hfin).mpr (hlb x t ht.1 ht.2), ?_⟩
  exact (ENNReal.le_ofReal_iff_toReal_le hfin (mul_nonneg hC.le (pow_nonneg ht.1.le _))).mpr
    (hub x t ht.1)

omit [Nonempty M] in
/-- Volume regularity of the geodesic distance with unit asymptotic volume ratio `δ(x, x₀) = 1`
on a compact boundaryless smooth Riemannian manifold (`k ≥ 1`). -/
theorem isVolumeRegular_riemannianVolume (hdim : 1 ≤ Module.finrank ℝ E) (x₀ : M) :
    IsVolumeRegular (TauCeti.riemannianVolume I M) (fun x y : M ↦ dist x y) (fun _ _ ↦ 1) x₀ :=
  (isAhlforsRegularDist_riemannianVolume hdim).isVolumeRegular x₀

omit [Nonempty M] in
private lemma isUnifLocDoublingMeasure_riemannianVolume :
    IsUnifLocDoublingMeasure (TauCeti.riemannianVolume I M) := by
  obtain ⟨c, C, r₀, hc, hC, hr₀, hlb, hub⟩ :=
    riemannianVolume_ball_bounds (I := I) (M := M)
  let n := Module.finrank ℝ E
  let K : ℝ≥0 := ⟨C * 3 ^ n / c, by positivity⟩
  refine ⟨K, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
  intro x
  have hε_pos : 0 < ε := hε.1
  have hlo : ENNReal.ofReal (c * ε ^ n) ≤
      TauCeti.riemannianVolume I M (Metric.closedBall x ε) := by
    have h1 := (ENNReal.ofReal_le_iff_le_toReal
      (measure_ne_top (TauCeti.riemannianVolume I M) (Metric.ball x ε))).mpr
      (hlb x ε hε_pos hε.2)
    exact h1.trans (measure_mono Metric.ball_subset_closedBall)
  have hhi : TauCeti.riemannianVolume I M (Metric.closedBall x (2 * ε)) ≤
      ENNReal.ofReal (C * (3 * ε) ^ n) := by
    have h1 : TauCeti.riemannianVolume I M (Metric.ball x (3 * ε)) ≤
        ENNReal.ofReal (C * (3 * ε) ^ n) :=
      (ENNReal.le_ofReal_iff_toReal_le
        (measure_ne_top (TauCeti.riemannianVolume I M) (Metric.ball x (3 * ε)))
        (by positivity)).mpr (hub x (3 * ε) (by linarith))
    exact (measure_mono (Metric.closedBall_subset_ball (by linarith))).trans h1
  have hmul : ENNReal.ofReal (C * (3 * ε) ^ n) =
      (K : ℝ≥0∞) * ENNReal.ofReal (c * ε ^ n) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    congr 1
    change C * (3 * ε) ^ n = (C * 3 ^ n / c) * (c * ε ^ n)
    rw [mul_pow]
    field_simp [hc.ne']
  calc TauCeti.riemannianVolume I M (Metric.closedBall x (2 * ε))
      ≤ ENNReal.ofReal (C * (3 * ε) ^ n) := hhi
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (c * ε ^ n) := hmul
    _ ≤ (K : ℝ≥0∞) * TauCeti.riemannianVolume I M (Metric.closedBall x ε) := by gcongr

omit [Nonempty M] in
private lemma ae_isHLebesgueDiffAt_riemannianVolume
    {f : M → ℝ} (hf : Integrable f (TauCeti.riemannianVolume I M)) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M),
      IsHLebesgueDiffAt (TauCeti.riemannianVolume I M) (fun a b ↦ dist a b) f x := by
  have : IsUnifLocDoublingMeasure (TauCeti.riemannianVolume I M) :=
    isUnifLocDoublingMeasure_riemannianVolume (I := I) (M := M)
  exact lebesgue_diff_of_doubling_metric hf.locallyIntegrable

/-- Characterization of probability densities on a compact Riemannian manifold via interpoint
geodesic distance distributions under the additional hypothesis of uniformly bounded centered
oscillations, deduced directly from `main_characterization` and Lebesgue differentiation on
doubling metric spaces. -/
theorem compact_riemannian_manifold_characterization_of_osc
    (hdim : 1 ≤ Module.finrank ℝ E)
    {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → M} {f g : M → ℝ}
    (hX₁ : HasDensityLaw μP (TauCeti.riemannianVolume I M) X₁ f)
    (hX₂ : HasDensityLaw μP (TauCeti.riemannianVolume I M) X₂ f)
    (hX₃ : HasDensityLaw μP (TauCeti.riemannianVolume I M) X₃ f)
    (hY₁ : HasDensityLaw μP (TauCeti.riemannianVolume I M) Y₁ g)
    (hY₂ : HasDensityLaw μP (TauCeti.riemannianVolume I M) Y₂ g)
    (hY₃ : HasDensityLaw μP (TauCeti.riemannianVolume I M) Y₃ g)
    (hX12 : IndepFun X₁ X₂ μP) (hY12 : IndepFun Y₁ Y₂ μP) (hXY3 : IndepFun X₃ Y₃ μP)
    (hf_osc : HasUnifBoundedCenteredOsc (TauCeti.riemannianVolume I M) (fun x y ↦ dist x y) f)
    (hg_osc : HasUnifBoundedCenteredOsc (TauCeti.riemannianVolume I M) (fun x y ↦ dist x y) g)
    (hf2 : MemLp f 2 (TauCeti.riemannianVolume I M))
    (hg2 : MemLp g 2 (TauCeti.riemannianVolume I M)) :
    f =ᵐ[TauCeti.riemannianVolume I M] g ↔
      (IdentDistrib (fun u ↦ dist (X₁ u) (X₂ u)) (fun u ↦ dist (Y₁ u) (Y₂ u)) μP μP ∧
        IdentDistrib (fun u ↦ dist (Y₁ u) (Y₂ u)) (fun u ↦ dist (X₃ u) (Y₃ u)) μP μP) := by
  let x₀ : M := Classical.arbitrary M
  have hf2_int : Integrable (fun x ↦ f x ^ 2 * 1) (TauCeti.riemannianVolume I M) := by
    have hsq := (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hg2_int : Integrable (fun x ↦ g x ^ 2 * 1) (TauCeti.riemannianVolume I M) := by
    have hsq := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  exact main_characterization continuous_dist.measurable
    (isVolumeRegular_riemannianVolume (I := I) (M := M) hdim x₀)
    hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3
    (ae_isHLebesgueDiffAt_riemannianVolume (I := I) (M := M) hX₁.1.2.2.1)
    (ae_isHLebesgueDiffAt_riemannianVolume (I := I) (M := M) hY₁.1.2.2.1)
    hf_osc hg_osc
    (by simpa using hX₁.1.2.2.1) (by simpa using hY₁.1.2.2.1)
    hf2_int hg2_int

end RiemannianVolumeRegularity

section L2BallAveragingAndCorollary2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private noncomputable def ballAvg (μ : Measure M) (ψ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  (∫ y in Metric.ball x t, ψ y ∂μ) / hBallVolume μ (fun a b ↦ dist a b) x t

omit [CompactSpace M] [Nonempty M] [BorelSpace M] [SecondCountableTopology M] in
private lemma ballAvg_const {μ : Measure M} {x : M} {t : ℝ}
    (hΦ : 0 < hBallVolume μ (fun a b ↦ dist a b) x t) (a : ℝ) :
    ballAvg μ (fun _ ↦ a) t x = a := by
  rw [ballAvg, setIntegral_const, Measure.real, smul_eq_mul, mul_comm, ← hBall_dist_eq,
    ← hBallVolume_def, mul_div_cancel_right₀ a hΦ.ne']

omit [CompactSpace M] [Nonempty M] [BorelSpace M] [SecondCountableTopology M] in
private lemma ballAvg_sub {μ : Measure M} {ψ₁ ψ₂ : M → ℝ}
    (hψ₁ : Integrable ψ₁ μ) (hψ₂ : Integrable ψ₂ μ) (t : ℝ) (x : M) :
    ballAvg μ (fun y ↦ ψ₁ y - ψ₂ y) t x = ballAvg μ ψ₁ t x - ballAvg μ ψ₂ t x := by
  simp only [ballAvg]
  rw [integral_sub hψ₁.integrableOn hψ₂.integrableOn, sub_div]

omit [CompactSpace M] [Nonempty M] in
private lemma aestronglyMeasurable_ballAvg {μ : Measure M} [IsFiniteMeasure μ]
    {ψ : M → ℝ} (hψ : AEStronglyMeasurable ψ μ) (t : ℝ) :
    AEStronglyMeasurable (ballAvg μ ψ t) μ := by
  have hm_num : AEStronglyMeasurable (fun x ↦ ∫ y in Metric.ball x t, ψ y ∂μ) μ := by
    refine (aestronglyMeasurable_mul_ballIntegral (μ := μ) continuous_dist.measurable
      (aestronglyMeasurable_const (b := (1 : ℝ))) hψ t).congr ?_
    filter_upwards with x
    simp [hBall_dist_eq]
  have hm_den :=
    (aestronglyMeasurable_hBallVolume (μ := μ) continuous_dist.measurable t).aemeasurable
  exact (hm_num.aemeasurable.div hm_den).aestronglyMeasurable

omit [MetricSpace M] [CompactSpace M] [Nonempty M] [BorelSpace M]
  [SecondCountableTopology M] in
private lemma sq_setIntegral_le_toReal_mul_setIntegral_sq {μ : Measure M} [IsFiniteMeasure μ]
    {S : Set M} (hS : MeasurableSet S) {ψ : M → ℝ} (hψ : Integrable ψ μ)
    (hψ2 : Integrable (fun y ↦ ψ y ^ 2) μ) :
    (∫ y in S, ψ y ∂μ) ^ 2 ≤ (μ S).toReal * ∫ y in S, ψ y ^ 2 ∂μ := by
  rcases eq_or_ne (μ S) 0 with hS0 | hS_ne
  · simp [Measure.restrict_eq_zero.mpr hS0]
  have hfin : μ S ≠ (⊤ : ℝ≥0∞) := measure_ne_top μ S
  have ha_pos : 0 < (μ S).toReal := ENNReal.toReal_pos hS_ne hfin
  let a : ℝ := (μ S).toReal
  let b : ℝ := ∫ y in S, ψ y ∂μ
  let s : ℝ := b / a
  have hint1 : IntegrableOn (fun y ↦ ψ y ^ 2 - 2 * s * ψ y) S μ :=
    hψ2.integrableOn.sub (hψ.integrableOn.const_mul (2 * s))
  have hint2 : IntegrableOn (fun _ : M ↦ s ^ 2) S μ := integrableOn_const hfin
  have hnonneg : 0 ≤ ∫ y in S, (ψ y - s) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ y in S, (ψ y - s) ^ 2 ∂μ =
      (∫ y in S, ψ y ^ 2 ∂μ) - 2 * s * b + s ^ 2 * a := by
    have hcongr : ∫ y in S, (ψ y - s) ^ 2 ∂μ =
        ∫ y in S, ((ψ y ^ 2 - 2 * s * ψ y) + s ^ 2) ∂μ :=
      setIntegral_congr_fun hS fun y _ ↦ by ring
    rw [hcongr, integral_add hint1 hint2, integral_sub hψ2.integrableOn
      (hψ.integrableOn.const_mul (2 * s)), integral_const_mul, setIntegral_const, Measure.real,
      smul_eq_mul, mul_comm]
    dsimp only [a, b]; ring
  rw [hexpand] at hnonneg
  have hquad : 0 ≤ (∫ y in S, ψ y ^ 2 ∂μ) - b ^ 2 / a := by
    have hsimp : -2 * (b / a) * b + (b / a) ^ 2 * a = -(b ^ 2 / a) := by
      field_simp [ha_pos.ne']; ring
    dsimp only [s] at hnonneg
    linarith
  have hmul : 0 ≤ (μ S).toReal * ((∫ y in S, ψ y ^ 2 ∂μ) - b ^ 2 / a) :=
    mul_nonneg ha_pos.le hquad
  rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', sub_nonneg] at hmul
  exact hmul

omit [Nonempty M] in
private lemma ballAvg_sq_integral_le (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧
      ∀ {ψ : M → ℝ}, MemLp ψ 2 (TauCeti.riemannianVolume I M) →
        ∀ t ∈ Ioo (0 : ℝ) ε,
          MemLp (ballAvg (TauCeti.riemannianVolume I M) ψ t) 2 (TauCeti.riemannianVolume I M) ∧
          ∫ x, (ballAvg (TauCeti.riemannianVolume I M) ψ t x) ^ 2 ∂(TauCeti.riemannianVolume I M) ≤
            (C / c) * ∫ x, ψ x ^ 2 ∂(TauCeti.riemannianVolume I M) := by
  let μ := TauCeti.riemannianVolume I M
  let d : M → M → ℝ := fun a b ↦ dist a b
  let n := Module.finrank ℝ E
  obtain ⟨_, _, c, C, ε, hc, hC, hε, hbounds⟩ :=
    isAhlforsRegularDist_iff.mp (isAhlforsRegularDist_riemannianVolume (I := I) (M := M) hdim)
  refine ⟨c, C, ε, hc, hC, hε, fun {ψ} hψ t ht ↦ ?_⟩
  have hψ_int : Integrable ψ μ := hψ.integrable one_le_two
  have hψ_sq : Integrable (fun y ↦ ψ y ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ
  have hvol_bounds : ∀ x : M,
      c * t ^ n ≤ hBallVolume μ d x t ∧ hBallVolume μ d x t ≤ C * t ^ n := by
    intro x
    obtain ⟨hlo, hhi⟩ := (hbounds x t ⟨ht.1.le, ht.2⟩).2 ht
    have hfin : μ (hBall d x t) ≠ (⊤ : ℝ≥0∞) := measure_ne_top μ (hBall d x t)
    rw [Real.rpow_natCast] at hlo hhi
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal hfin).mp hlo,
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (pow_nonneg ht.1.le n)) hhi⟩
  have hct_pos : 0 < c * t ^ n := mul_pos hc (pow_pos ht.1 n)
  have hpt : ∀ x : M,
      (ballAvg μ ψ t x) ^ 2 ≤ (c * t ^ n)⁻¹ * ∫ y in Metric.ball x t, ψ y ^ 2 ∂μ := by
    intro x
    obtain ⟨hΦ_lo, _⟩ := hvol_bounds x
    have hΦ_pos : 0 < hBallVolume μ d x t := lt_of_lt_of_le hct_pos hΦ_lo
    have hcs := sq_setIntegral_le_toReal_mul_setIntegral_sq
      (S := Metric.ball x t) Metric.isOpen_ball.measurableSet hψ_int hψ_sq
    rw [show (μ (Metric.ball x t)).toReal = hBallVolume μ d x t by
      rw [hBallVolume_def, hBall_dist_eq]] at hcs
    rw [ballAvg, div_pow, div_le_iff₀ (sq_pos_of_pos hΦ_pos)]
    calc (∫ y in Metric.ball x t, ψ y ∂μ) ^ 2
        ≤ hBallVolume μ d x t * ∫ y in Metric.ball x t, ψ y ^ 2 ∂μ := hcs
      _ = (∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) * hBallVolume μ d x t := mul_comm _ _
      _ ≤ ((c * t ^ n)⁻¹ * ∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) *
            hBallVolume μ d x t ^ 2 := by
          have h1 : 1 ≤ (c * t ^ n)⁻¹ * hBallVolume μ d x t := by
            rw [inv_mul_eq_div, one_le_div hct_pos]
            exact hΦ_lo
          have hint_nn : 0 ≤ ∫ y in Metric.ball x t, ψ y ^ 2 ∂μ :=
            integral_nonneg fun _ ↦ sq_nonneg _
          calc (∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) * hBallVolume μ d x t
              = (1 * ∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) * hBallVolume μ d x t := by ring
            _ ≤ ((c * t ^ n)⁻¹ * hBallVolume μ d x t *
                  ∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) * hBallVolume μ d x t :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1 hint_nn) hΦ_pos.le
            _ = ((c * t ^ n)⁻¹ * ∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) *
                  hBallVolume μ d x t ^ 2 := by ring
  let F : M × M → ℝ := {p : M × M | dist p.1 p.2 < t}.indicator (fun p ↦ ψ p.2 ^ 2)
  have hset_meas : MeasurableSet {p : M × M | dist p.1 p.2 < t} :=
    continuous_dist.measurable measurableSet_Iio
  have hprod_sq_int : Integrable (fun p : M × M ↦ ψ p.2 ^ 2) (μ.prod μ) := by
    rw [integrable_prod_iff ((hψ_sq.aestronglyMeasurable.comp_snd (μ := μ)))]
    exact ⟨Filter.Eventually.of_forall fun _ ↦ hψ_sq,
      integrable_const (∫ y, ‖ψ y ^ 2‖ ∂μ)⟩
  have hF_int : Integrable F (μ.prod μ) :=
    hprod_sq_int.indicator hset_meas
  have htonelli :
      ∫ x, (∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) ∂μ =
        ∫ y, ψ y ^ 2 * hBallVolume μ d y t ∂μ := by
    have hleft : ∫ x, (∫ y, F (x, y) ∂μ) ∂μ =
        ∫ x, (∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hind : (fun y ↦ F (x, y)) = (Metric.ball x t).indicator (fun y ↦ ψ y ^ 2) := by
        ext y; by_cases hy : dist x y < t <;> simp [F, Metric.mem_ball, dist_comm, hy]
      dsimp only
      rw [hind, integral_indicator Metric.isOpen_ball.measurableSet]
    have hright : ∫ y, (∫ x, F (x, y) ∂μ) ∂μ =
        ∫ y, ψ y ^ 2 * hBallVolume μ d y t ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hind : (fun x ↦ F (x, y)) = (Metric.ball y t).indicator (fun _ ↦ ψ y ^ 2) := by
        ext x; by_cases hy : dist y x < t <;> simp [F, Metric.mem_ball, dist_comm, hy]
      dsimp only
      rw [hind, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
        Measure.real, smul_eq_mul, mul_comm, ← hBall_dist_eq y t, ← hBallVolume_def]
    rw [← hleft, ← hright, integral_integral_swap (f := fun x y ↦ F (x, y)) hF_int]
  have houter_int : Integrable (fun x ↦ ∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) μ := by
    refine hF_int.integral_prod_left.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hind : (fun y ↦ F (x, y)) = (Metric.ball x t).indicator (fun y ↦ ψ y ^ 2) := by
      ext y; by_cases hy : dist x y < t <;> simp [F, Metric.mem_ball, dist_comm, hy]
    dsimp only
    rw [hind, integral_indicator Metric.isOpen_ball.measurableSet]
  have havg_sq_int : Integrable (fun x ↦ (ballAvg μ ψ t x) ^ 2) μ := by
    refine (houter_int.const_mul (c * t ^ n)⁻¹).mono'
      ((aestronglyMeasurable_ballAvg hψ.aestronglyMeasurable t).pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt x
  have havg_memLp : MemLp (ballAvg μ ψ t) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_ballAvg hψ.aestronglyMeasurable t)]
    simpa [Real.norm_eq_abs, sq_abs] using havg_sq_int
  refine ⟨havg_memLp, ?_⟩
  have hψ_ballVol_int : Integrable (fun y ↦ ψ y ^ 2 * hBallVolume μ d y t) μ := by
    refine (hψ_sq.const_mul (C * t ^ n)).mono'
      (hψ_sq.aestronglyMeasurable.mul
        (aestronglyMeasurable_hBallVolume (μ := μ) continuous_dist.measurable t))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hBallVolume_nonneg _ _ _ _)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hvol_bounds y).2 (sq_nonneg _)
  calc ∫ x, (ballAvg μ ψ t x) ^ 2 ∂μ
      ≤ ∫ x, (c * t ^ n)⁻¹ * ∫ y in Metric.ball x t, ψ y ^ 2 ∂μ ∂μ :=
        integral_mono havg_sq_int (houter_int.const_mul (c * t ^ n)⁻¹) hpt
    _ = (c * t ^ n)⁻¹ * ∫ x, (∫ y in Metric.ball x t, ψ y ^ 2 ∂μ) ∂μ :=
        integral_const_mul _ _
    _ = (c * t ^ n)⁻¹ * ∫ y, ψ y ^ 2 * hBallVolume μ d y t ∂μ := by rw [htonelli]
    _ ≤ (c * t ^ n)⁻¹ * ∫ y, ψ y ^ 2 * (C * t ^ n) ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono hψ_ballVol_int
          (hψ_sq.mul_const (C * t ^ n))
          fun y ↦ mul_le_mul_of_nonneg_left (hvol_bounds y).2 (sq_nonneg _))
          (inv_nonneg.mpr hct_pos.le)
    _ = (C / c) * ∫ y, ψ y ^ 2 ∂μ := by
        rw [integral_mul_const]
        field_simp [hc.ne', (pow_pos ht.1 n).ne']

omit [Nonempty M] in
private lemma tendsto_ballAvg_sub_sq_integral_of_continuous
    (hdim : 1 ≤ Module.finrank ℝ E) {φ : M → ℝ} (hφ_cont : Continuous φ)
    (hφ_mem : MemLp φ 2 (TauCeti.riemannianVolume I M)) :
    Tendsto (fun t ↦ ∫ x, (ballAvg (TauCeti.riemannianVolume I M) φ t x - φ x) ^ 2
      ∂(TauCeti.riemannianVolume I M)) (𝓝[>] 0) (𝓝 0) := by
  let μ := TauCeti.riemannianVolume I M
  let d : M → M → ℝ := fun a b ↦ dist a b
  obtain ⟨c, C, ε, hc, _, hε, havg_bound⟩ := ballAvg_sq_integral_le (I := I) (M := M) hdim
  obtain ⟨_, _, c', _, ε', hc', _, hε', hbounds'⟩ :=
    isAhlforsRegularDist_iff.mp (isAhlforsRegularDist_riemannianVolume (I := I) (M := M) hdim)
  have hφ_int : Integrable φ μ := hφ_mem.integrable one_le_two
  rw [Metric.tendsto_nhds]
  intro η hη
  let Mμ : ℝ := (μ univ).toReal + 1
  have hMμ_pos : 0 < Mμ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let η₀ : ℝ := Real.sqrt (η / (2 * Mμ))
  have hη₀_pos : 0 < η₀ := Real.sqrt_pos.mpr (div_pos hη (by positivity))
  obtain ⟨δ, hδ, hunif⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hφ_cont)
      η₀ hη₀_pos
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hε hε') hδ)] with t ht
  have htε : t ∈ Ioo 0 ε :=
    ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have htε' : t ∈ Ioo 0 ε' :=
    ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have htδ : t < δ := lt_of_lt_of_le ht.2 (min_le_right _ _)
  obtain ⟨havg_mem, _⟩ := havg_bound hφ_mem t htε
  have hdiff_sq_int : Integrable (fun x ↦ (ballAvg μ φ t x - φ x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (havg_mem.sub hφ_mem).aestronglyMeasurable).mp
        (havg_mem.sub hφ_mem)
  have hpt : ∀ x : M, (ballAvg μ φ t x - φ x) ^ 2 ≤ η₀ ^ 2 := by
    intro x
    have hΦ_pos : 0 < hBallVolume μ d x t := by
      obtain ⟨hlo, _⟩ := (hbounds' x t ⟨htε'.1.le, htε'.2⟩).2 htε'
      have hfin_b : μ (hBall d x t) ≠ (⊤ : ℝ≥0∞) := measure_ne_top μ _
      have hpow : 0 < c' * t ^ (Module.finrank ℝ E : ℝ) :=
        mul_pos hc' (Real.rpow_pos_of_pos htε'.1 _)
      exact lt_of_lt_of_le hpow ((ENNReal.ofReal_le_iff_le_toReal hfin_b).mp hlo)
    have hsub_eq : ballAvg μ φ t x - φ x =
        (∫ y in Metric.ball x t, (φ y - φ x) ∂μ) / hBallVolume μ d x t := by
      calc ballAvg μ φ t x - φ x
          = ballAvg μ φ t x - ballAvg μ (fun _ ↦ φ x) t x := by
            rw [ballAvg_const (μ := μ) hΦ_pos (φ x)]
        _ = (∫ y in Metric.ball x t, (φ y - φ x) ∂μ) / hBallVolume μ d x t := by
            rw [← ballAvg_sub hφ_int (integrable_const (φ x)) t x, ballAvg]
    have habs_le : |ballAvg μ φ t x - φ x| ≤ η₀ := by
      rw [hsub_eq, abs_div, abs_of_pos hΦ_pos, div_le_iff₀ hΦ_pos]
      calc |∫ y in Metric.ball x t, (φ y - φ x) ∂μ|
          ≤ ∫ y in Metric.ball x t, |φ y - φ x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Metric.ball x t, η₀ ∂μ := by
            refine setIntegral_mono_on
              ((hφ_int.sub (integrable_const (φ x))).integrableOn.abs)
              (integrableOn_const (measure_ne_top μ _))
              Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
            rw [Metric.mem_ball] at hy
            exact (hunif (lt_trans hy htδ)).le
        _ = η₀ * hBallVolume μ d x t := by
            rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm, ← hBall_dist_eq,
              ← hBallVolume_def]
    calc (ballAvg μ φ t x - φ x) ^ 2 = |ballAvg μ φ t x - φ x| ^ 2 := (sq_abs _).symm
      _ ≤ η₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hint_le : ∫ x, (ballAvg μ φ t x - φ x) ^ 2 ∂μ ≤ η₀ ^ 2 * (μ univ).toReal := by
    calc ∫ x, (ballAvg μ φ t x - φ x) ^ 2 ∂μ
        ≤ ∫ _ : M, η₀ ^ 2 ∂μ := integral_mono hdiff_sq_int (integrable_const _) hpt
      _ = η₀ ^ 2 * (μ univ).toReal := by
          rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hη₀_sq : η₀ ^ 2 = η / (2 * Mμ) := Real.sq_sqrt (div_pos hη (by positivity)).le
  calc ∫ x, (ballAvg μ φ t x - φ x) ^ 2 ∂μ
      ≤ η₀ ^ 2 * (μ univ).toReal := hint_le
    _ < η₀ ^ 2 * Mμ := mul_lt_mul_of_pos_left (lt_add_one _) (by rw [hη₀_sq]; positivity)
    _ = η / 2 := by rw [hη₀_sq]; field_simp [hMμ_pos.ne']
    _ < η := half_lt_self hη

omit [Nonempty M] in
private lemma tendsto_ballAvg_sub_sq_integral (hdim : 1 ≤ Module.finrank ℝ E)
    {g : M → ℝ} (hg : MemLp g 2 (TauCeti.riemannianVolume I M)) :
    Tendsto (fun t ↦ ∫ x, (ballAvg (TauCeti.riemannianVolume I M) g t x - g x) ^ 2
      ∂(TauCeti.riemannianVolume I M)) (𝓝[>] 0) (𝓝 0) := by
  let μ := TauCeti.riemannianVolume I M
  obtain ⟨c, C, ε, hc, hC, hε, havg_bound⟩ := ballAvg_sq_integral_le (I := I) (M := M) hdim
  have hg_int : Integrable g μ := hg.integrable one_le_two
  rw [Metric.tendsto_nhds]
  intro η hη
  let K : ℝ := C / c + 1
  have hK_pos : 0 < K := add_pos (div_pos hC hc) zero_lt_one
  let δ₁ : ℝ := η / (9 * K)
  have hδ₁_pos : 0 < δ₁ := div_pos hη (by positivity)
  have hg_rpow : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  obtain ⟨φ, hφ_approx, hφ_rpow⟩ :=
    hg_rpow.exists_boundedContinuous_integral_rpow_sub_le (p := 2) zero_lt_two hδ₁_pos
  have hφ_mem : MemLp (fun x ↦ φ x) 2 μ := by simpa using hφ_rpow
  have hφ_int : Integrable (fun x ↦ φ x) μ := hφ_mem.integrable one_le_two
  have hφ_sq_le : ∫ x, (g x - φ x) ^ 2 ∂μ ≤ δ₁ := by
    simpa [Real.norm_eq_abs, sq_abs, Real.rpow_two] using hφ_approx
  have hcont_ev : ∀ᶠ t in 𝓝[>] 0,
      ∫ x, (ballAvg μ φ t x - φ x) ^ 2 ∂μ < η / 9 := by
    have hlim := tendsto_ballAvg_sub_sq_integral_of_continuous (I := I) (M := M) hdim
      φ.continuous hφ_mem
    exact (Metric.tendsto_nhds.mp hlim (η / 9) (by positivity)).mono fun t ht ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at ht
      exact ht
  filter_upwards [Ioo_mem_nhdsGT hε, hcont_ev] with t ht ht_cont
  obtain ⟨havg_g_mem, _⟩ := havg_bound hg t ht
  obtain ⟨havg_φ_mem, _⟩ := havg_bound hφ_mem t ht
  obtain ⟨havg_diff_mem, havg_diff_le⟩ := havg_bound (hg.sub hφ_mem) t ht
  have h1_int : Integrable (fun x ↦ (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2) μ := by
    have h1' : Integrable (fun x ↦ (ballAvg μ (g - fun x ↦ φ x) t x) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm havg_diff_mem.aestronglyMeasurable).mp havg_diff_mem
    exact h1'
  have h2_int : Integrable (fun x ↦ (ballAvg μ φ t x - φ x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (havg_φ_mem.sub hφ_mem).aestronglyMeasurable).mp
        (havg_φ_mem.sub hφ_mem)
  have h3_int : Integrable (fun x ↦ (g x - φ x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (hg.sub hφ_mem).aestronglyMeasurable).mp (hg.sub hφ_mem)
  have hg_diff_int : Integrable (fun x ↦ (ballAvg μ g t x - g x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (havg_g_mem.sub hg).aestronglyMeasurable).mp
        (havg_g_mem.sub hg)
  have hpt : ∀ x : M, (ballAvg μ g t x - g x) ^ 2 ≤
      3 * (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2 +
      3 * (ballAvg μ φ t x - φ x) ^ 2 +
      3 * (g x - φ x) ^ 2 := by
    intro x
    have hsplit : ballAvg μ g t x - g x =
        ballAvg μ (fun y ↦ g y - φ y) t x + (ballAvg μ φ t x - φ x) - (g x - φ x) := by
      rw [ballAvg_sub hg_int hφ_int t x]
      ring
    rw [hsplit]
    nlinarith [sq_nonneg (ballAvg μ (fun y ↦ g y - φ y) t x - (ballAvg μ φ t x - φ x)),
      sq_nonneg ((ballAvg μ φ t x - φ x) + (g x - φ x)),
      sq_nonneg (ballAvg μ (fun y ↦ g y - φ y) t x + (g x - φ x))]
  have hint_le : ∫ x, (ballAvg μ g t x - g x) ^ 2 ∂μ ≤
      3 * (∫ x, (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2 ∂μ) +
      3 * (∫ x, (ballAvg μ φ t x - φ x) ^ 2 ∂μ) +
      3 * (∫ x, (g x - φ x) ^ 2 ∂μ) := by
    have h1c : Integrable (fun x ↦ 3 * (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2) μ :=
      h1_int.const_mul 3
    have h2c : Integrable (fun x ↦ 3 * (ballAvg μ φ t x - φ x) ^ 2) μ :=
      h2_int.const_mul 3
    have h3c : Integrable (fun x ↦ 3 * (g x - φ x) ^ 2) μ :=
      h3_int.const_mul 3
    have hrhs_int : Integrable (fun x ↦
        3 * (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2 +
        3 * (ballAvg μ φ t x - φ x) ^ 2 +
        3 * (g x - φ x) ^ 2) μ :=
      (h1c.add h2c).add h3c
    calc ∫ x, (ballAvg μ g t x - g x) ^ 2 ∂μ
        ≤ ∫ x, (3 * (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2 +
            3 * (ballAvg μ φ t x - φ x) ^ 2 +
            3 * (g x - φ x) ^ 2) ∂μ := integral_mono hg_diff_int hrhs_int hpt
      _ = (∫ x, 3 * (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2 ∂μ) +
          (∫ x, 3 * (ballAvg μ φ t x - φ x) ^ 2 ∂μ) +
          (∫ x, 3 * (g x - φ x) ^ 2 ∂μ) := by
          rw [← integral_add (f := fun x ↦ 3 * (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2)
                (g := fun x ↦ 3 * (ballAvg μ φ t x - φ x) ^ 2) h1c h2c,
              ← integral_add
                (f := fun x ↦ 3 * (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2 +
                  3 * (ballAvg μ φ t x - φ x) ^ 2)
                (g := fun x ↦ 3 * (g x - φ x) ^ 2) (h1c.add h2c) h3c]
      _ = 3 * (∫ x, (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2 ∂μ) +
          3 * (∫ x, (ballAvg μ φ t x - φ x) ^ 2 ∂μ) +
          3 * (∫ x, (g x - φ x) ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have h1_bound : ∫ x, (ballAvg μ (fun y ↦ g y - φ y) t x) ^ 2 ∂μ ≤ (C / c) * δ₁ :=
    havg_diff_le.trans (mul_le_mul_of_nonneg_left hφ_sq_le (div_nonneg hC.le hc.le))
  have hsum_eq : 3 * ((C / c) * δ₁) + 3 * (η / 9) + 3 * δ₁ = (2 / 3 : ℝ) * η := by
    have h1 : 3 * ((C / c) * δ₁) + 3 * δ₁ = 3 * K * δ₁ := by dsimp [K]; ring
    have h2 : 3 * K * δ₁ = η / 3 := by dsimp [δ₁]; field_simp [hK_pos.ne']; norm_num
    linarith
  linarith

omit [Nonempty M] in
private lemma tendsto_weighted_centered_ballAvg_zero (hdim : 1 ≤ Module.finrank ℝ E) (ξ : M)
    {f g : M → ℝ} (hf : MemLp f 2 (TauCeti.riemannianVolume I M))
    (hg : MemLp g 2 (TauCeti.riemannianVolume I M)) :
    Tendsto (fun t ↦ ∫ x, f x * volumeRatio (TauCeti.riemannianVolume I M)
        (fun a b ↦ dist a b) x ξ t *
      ((∫ y in hBall (fun a b ↦ dist a b) x t, (g y - g x) ∂(TauCeti.riemannianVolume I M)) /
        hBallVolume (TauCeti.riemannianVolume I M) (fun a b ↦ dist a b) x t)
      ∂(TauCeti.riemannianVolume I M)) (𝓝[>] 0) (𝓝 0) := by
  let μ := TauCeti.riemannianVolume I M
  let d : M → M → ℝ := fun a b ↦ dist a b
  obtain ⟨ε₁, c₁, C₁, hε₁, hc₁, hC₁, _, hξ_meas, hae_reg⟩ :=
    (isVolumeRegular_riemannianVolume (I := I) (M := M) hdim ξ).exists_bounds
  obtain ⟨_, _, ε₂, _, _, hε₂, havg_bound⟩ := ballAvg_sq_integral_le (I := I) (M := M) hdim
  have hg_int : Integrable g μ := hg.integrable one_le_two
  have hf_sq_int : Integrable (fun x ↦ f x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  let Mf : ℝ := C₁ ^ 2 * (∫ x, f x ^ 2 ∂μ) + 1
  have hMf_pos : 0 < Mf :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      zero_lt_one
  rw [Metric.tendsto_nhds]
  intro η hη
  let s : ℝ := η / Mf
  have hs_pos : 0 < s := div_pos hη hMf_pos
  have hlim_g := tendsto_ballAvg_sub_sq_integral (I := I) (M := M) hdim hg
  have hsmall_g : ∀ᶠ t in 𝓝[>] 0,
      ∫ x, (ballAvg μ g t x - g x) ^ 2 ∂μ < s * η := by
    exact (Metric.tendsto_nhds.mp hlim_g (s * η) (mul_pos hs_pos hη)).mono fun t ht ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at ht
      exact ht
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂), hsmall_g] with t ht ht_g
  have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht₂ : t ∈ Ioo 0 ε₂ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  obtain ⟨havg_g_mem, _⟩ := havg_bound hg t ht₂
  have hdiff_sq_int : Integrable (fun x ↦ (ballAvg μ g t x - g x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (havg_g_mem.sub hg).aestronglyMeasurable).mp
        (havg_g_mem.sub hg)
  have hdom_int : Integrable (fun x ↦
      (s / 2) * (C₁ ^ 2 * f x ^ 2) + (1 / (2 * s)) * (ballAvg μ g t x - g x) ^ 2) μ :=
    ((hf_sq_int.const_mul (C₁ ^ 2)).const_mul (s / 2)).add (hdiff_sq_int.const_mul (1 / (2 * s)))
  have hterm_meas : AEStronglyMeasurable (fun x ↦ f x * volumeRatio μ d x ξ t *
      ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t)) μ :=
    (hf.aestronglyMeasurable.mul
      (aestronglyMeasurable_volumeRatio continuous_dist.measurable ξ t)).mul
      ((aestronglyMeasurable_ballAvg hg.aestronglyMeasurable t).sub hg.aestronglyMeasurable |>.congr
        (by
          filter_upwards [hae_reg] with x hx_reg
          obtain ⟨hx_pos, hx_fin, _, _⟩ := hx_reg.2.2 t ht₁
          have hΦ_pos : 0 < hBallVolume μ d x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
          calc (ballAvg μ g t - g) x
              = ballAvg μ g t x - ballAvg μ (fun _ ↦ g x) t x := by
                simp only [Pi.sub_apply]
                rw [ballAvg_const (μ := μ) hΦ_pos (g x)]
            _ = (∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t := by
                rw [← ballAvg_sub hg_int (integrable_const (g x)) t x, ballAvg, hBall_dist_eq]))
  have hae_bound : ∀ᵐ x ∂μ,
      |f x * volumeRatio μ d x ξ t *
        ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t)| ≤
      (s / 2) * (C₁ ^ 2 * f x ^ 2) + (1 / (2 * s)) * (ballAvg μ g t x - g x) ^ 2 := by
    filter_upwards [hae_reg] with x hx_reg
    obtain ⟨hx_pos, hx_fin, _, hrat_hi⟩ := hx_reg.2.2 t ht₁
    have hΦ_pos : 0 < hBallVolume μ d x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
    have hrat_nn : 0 ≤ volumeRatio μ d x ξ t :=
      div_nonneg (hBallVolume_nonneg μ d x t) (hBallVolume_nonneg μ d ξ t)
    have hrat_le : volumeRatio μ d x ξ t ≤ C₁ := by simpa using hrat_hi
    have hdiff_eq :
        (∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t = ballAvg μ g t x - g x := by
      calc (∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t
          = ballAvg μ g t x - ballAvg μ (fun _ ↦ g x) t x := by
            rw [← ballAvg_sub hg_int (integrable_const (g x)) t x, ballAvg, hBall_dist_eq]
        _ = ballAvg μ g t x - g x := by
            rw [ballAvg_const (μ := μ) hΦ_pos (g x)]
    rw [hdiff_eq]
    let u : ℝ := f x * volumeRatio μ d x ξ t
    let v : ℝ := ballAvg μ g t x - g x
    have hamgm : |u * v| ≤ (s / 2) * u ^ 2 + (1 / (2 * s)) * v ^ 2 := by
      rw [abs_mul, ← sq_abs u, ← sq_abs v]
      have hsq : 0 ≤ (s * |u| - |v|) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq (show 0 ≤ 2 * s by positivity)
      have hexp : (s * |u| - |v|) ^ 2 / (2 * s) =
          (s / 2) * |u| ^ 2 + (1 / (2 * s)) * |v| ^ 2 - |u| * |v| := by
        field_simp [hs_pos.ne']; ring
      linarith
    have hu_sq : u ^ 2 ≤ C₁ ^ 2 * f x ^ 2 := by
      have habs_u : |u| ≤ C₁ * |f x| := by
        rw [abs_mul, abs_of_nonneg hrat_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right hrat_le (abs_nonneg _)
      calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        _ ≤ (C₁ * |f x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_u 2
        _ = C₁ ^ 2 * f x ^ 2 := by rw [mul_pow, sq_abs]
    exact hamgm.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hu_sq (by positivity)) _)
  have hint_abs : |∫ x, f x * volumeRatio μ d x ξ t *
      ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t) ∂μ| ≤
      (s / 2) * (C₁ ^ 2 * ∫ x, f x ^ 2 ∂μ) +
        (1 / (2 * s)) * ∫ x, (ballAvg μ g t x - g x) ^ 2 ∂μ := by
    have hterm_int : Integrable (fun x ↦ |f x * volumeRatio μ d x ξ t *
        ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t)|) μ := by
      refine hdom_int.mono' hterm_meas.norm ?_
      filter_upwards [hae_bound] with x hx
      rw [Real.norm_eq_abs, abs_abs]
      exact hx
    calc |∫ x, f x * volumeRatio μ d x ξ t *
            ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t) ∂μ|
        ≤ ∫ x, |f x * volumeRatio μ d x ξ t *
            ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, ((s / 2) * (C₁ ^ 2 * f x ^ 2) +
            (1 / (2 * s)) * (ballAvg μ g t x - g x) ^ 2) ∂μ :=
          integral_mono_ae hterm_int hdom_int hae_bound
      _ = (s / 2) * (C₁ ^ 2 * ∫ x, f x ^ 2 ∂μ) +
            (1 / (2 * s)) * ∫ x, (ballAvg μ g t x - g x) ^ 2 ∂μ := by
          rw [integral_add ((hf_sq_int.const_mul (C₁ ^ 2)).const_mul (s / 2))
            (hdiff_sq_int.const_mul (1 / (2 * s))),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have h1_lt : (s / 2) * (C₁ ^ 2 * ∫ x, f x ^ 2 ∂μ) < η / 2 := by
    have hlt : C₁ ^ 2 * ∫ x, f x ^ 2 ∂μ < Mf := lt_add_one _
    calc (s / 2) * (C₁ ^ 2 * ∫ x, f x ^ 2 ∂μ)
        < (s / 2) * Mf := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = η / 2 := by dsimp [s]; field_simp [hMf_pos.ne']
  have h2_lt : (1 / (2 * s)) * ∫ x, (ballAvg μ g t x - g x) ^ 2 ∂μ < η / 2 := by
    calc (1 / (2 * s)) * ∫ x, (ballAvg μ g t x - g x) ^ 2 ∂μ
        < (1 / (2 * s)) * (s * η) := mul_lt_mul_of_pos_left ht_g (by positivity)
      _ = η / 2 := by field_simp [hs_pos.ne']
  rw [Real.dist_eq, sub_zero]
  linarith

/-- **Corollary 2** (`\label{cor::manifold}`): Let `M` be a smooth, compact, boundaryless
`k`-dimensional Riemannian manifold (`k = finrank ℝ E ≥ 1`) equipped with Riemannian volume
measure `μ = TauCeti.riemannianVolume I M` and geodesic distance `dist`. Let `X₁, X₂, X₃`
(i.i.d. with density `f`) and `Y₁, Y₂, Y₃` (i.i.d. with density `g`) be pairwise independent
random variables on `M` with `f, g ∈ L²(μ)`. Then
`f =ᵐ[μ] g ↔ dist(X₁, X₂) ≃ᵈ dist(Y₁, Y₂) ≃ᵈ dist(X₃, Y₃)`. -/
theorem compact_riemannian_manifold_characterization
    (hdim : 1 ≤ Module.finrank ℝ E)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → M} {f g : M → ℝ}
    (hX₁ : HasDensityLaw P (TauCeti.riemannianVolume I M) X₁ f)
    (hX₂ : HasDensityLaw P (TauCeti.riemannianVolume I M) X₂ f)
    (hX₃ : HasDensityLaw P (TauCeti.riemannianVolume I M) X₃ f)
    (hY₁ : HasDensityLaw P (TauCeti.riemannianVolume I M) Y₁ g)
    (hY₂ : HasDensityLaw P (TauCeti.riemannianVolume I M) Y₂ g)
    (hY₃ : HasDensityLaw P (TauCeti.riemannianVolume I M) Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hf2 : MemLp f 2 (TauCeti.riemannianVolume I M))
    (hg2 : MemLp g 2 (TauCeti.riemannianVolume I M)) :
    f =ᵐ[TauCeti.riemannianVolume I M] g ↔
      (IdentDistrib (fun u ↦ dist (X₁ u) (X₂ u)) (fun u ↦ dist (Y₁ u) (Y₂ u)) P P ∧
        IdentDistrib (fun u ↦ dist (Y₁ u) (Y₂ u)) (fun u ↦ dist (X₃ u) (Y₃ u)) P P) := by
  refine ⟨dist_identDistrib_of_ae_eq continuous_dist.measurable
    hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3, fun hdist ↦ ?_⟩
  let μ := TauCeti.riemannianVolume I M
  let d : M → M → ℝ := fun a b ↦ dist a b
  let ξ : M := Classical.arbitrary M
  have hreg := isVolumeRegular_riemannianVolume (I := I) (M := M) hdim ξ
  obtain ⟨ε₁, c, C₁, hε₁, hc, hC₁, _, hξ_meas, hae_reg⟩ := hreg.exists_bounds
  obtain ⟨_, _, ε₂, _, _, hε₂, havg_bound⟩ := ballAvg_sq_integral_le (I := I) (M := M) hdim
  have hf_sq_int : Integrable (fun x ↦ f x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2
  have hg_sq_int : Integrable (fun x ↦ g x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2
  have hf_mul_int : Integrable (fun x ↦ f x * f x) μ :=
    hf_sq_int.congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hg_mul_int : Integrable (fun x ↦ g x * g x) μ :=
    hg_sq_int.congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hfg_int : Integrable (fun x ↦ f x * g x) μ := by
    refine ((hf_sq_int.add hg_sq_int).const_mul (1 / 2 : ℝ)).mono'
      (hf2.aestronglyMeasurable.mul hg2.aestronglyMeasurable) ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs (f x), ← sq_abs (g x)]
    nlinarith [sq_nonneg (|f x| - |g x|)]
  have hpair_data : ∀ {u v : M → ℝ},
      IsProbDensity μ u → IsProbDensity μ v → MemLp u 2 μ → MemLp v 2 μ →
      Integrable (fun x ↦ u x * v x) μ →
      ∀ t ∈ Ioo (0 : ℝ) (min ε₁ ε₂),
        (∀ᵐ x ∂μ, 0 < μ (hBall d x t) ∧ μ (hBall d x t) < (⊤ : ℝ≥0∞)) ∧
        (∀ᵐ x ∂μ, IntegrableOn v (hBall d x t) μ) ∧
        Integrable (fun x ↦ u x * ∫ y in hBall d x t, v y ∂μ) μ ∧
        Integrable (fun x ↦ u x * volumeRatio μ d x ξ t *
          ((∫ y in hBall d x t, (v y - v x) ∂μ) / hBallVolume μ d x t)) μ ∧
        Integrable (fun x ↦ u x * v x * volumeRatio μ d x ξ t) μ := by
    intro u v hu hv hu2 hv2 huv t ht
    have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have ht₂ : t ∈ Ioo 0 ε₂ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    have hΦx : ∀ᵐ x ∂μ, 0 < μ (hBall d x t) ∧ μ (hBall d x t) < ⊤ := by
      filter_upwards [hae_reg] with x hx
      exact ⟨(hx.2.2 t ht₁).1, (hx.2.2 t ht₁).2.1⟩
    have hv_ball : ∀ᵐ x ∂μ, IntegrableOn v (hBall d x t) μ :=
      Filter.Eventually.of_forall fun _ ↦ hv.2.2.1.integrableOn
    have huv_ball : Integrable (fun x ↦ u x * ∫ y in hBall d x t, v y ∂μ) μ := by
      refine hu.2.2.1.mono' (aestronglyMeasurable_mul_ballIntegral continuous_dist.measurable
        hu.1 hv.1 t) ?_
      filter_upwards with x
      have h0 : 0 ≤ ∫ y in hBall d x t, v y ∂μ := integral_nonneg fun y ↦ hv.2.1 y
      have h1 : ∫ y in hBall d x t, v y ∂μ ≤ 1 :=
        (setIntegral_le_integral hv.2.2.1 (Filter.Eventually.of_forall hv.2.1)).trans_eq hv.2.2.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu.2.1 x), abs_of_nonneg h0]
      exact mul_le_of_le_one_right (hu.2.1 x) h1
    have huv_rat : Integrable (fun x ↦ u x * v x * volumeRatio μ d x ξ t) μ := by
      refine (huv.const_mul C₁).mono'
        ((hu.1.mul hv.1).mul (aestronglyMeasurable_volumeRatio continuous_dist.measurable ξ t)) ?_
      filter_upwards [hae_reg] with x hx
      have hrat_nn : 0 ≤ volumeRatio μ d x ξ t :=
        div_nonneg (hBallVolume_nonneg μ d x t) (hBallVolume_nonneg μ d ξ t)
      have hrat_hi : volumeRatio μ d x ξ t ≤ C₁ := by simpa using (hx.2.2 t ht₁).2.2.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrat_nn, abs_mul,
        abs_of_nonneg (hu.2.1 x), abs_of_nonneg (hv.2.1 x)]
      calc u x * v x * volumeRatio μ d x ξ t ≤ u x * v x * C₁ :=
            mul_le_mul_of_nonneg_left hrat_hi (mul_nonneg (hu.2.1 x) (hv.2.1 x))
        _ = C₁ * (u x * v x) := by ring
    obtain ⟨havg_v_mem, _⟩ := havg_bound hv2 t ht₂
    have hu_sq : Integrable (fun x ↦ u x ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm hu.1).mp hu2
    have hdiff_sq : Integrable (fun x ↦ (ballAvg μ v t x - v x) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm (havg_v_mem.sub hv2).aestronglyMeasurable).mp
          (havg_v_mem.sub hv2)
    have hosc_int : Integrable (fun x ↦ u x * volumeRatio μ d x ξ t *
        ((∫ y in hBall d x t, (v y - v x) ∂μ) / hBallVolume μ d x t)) μ := by
      have hae_eq : (fun x ↦ u x * volumeRatio μ d x ξ t *
          ((∫ y in hBall d x t, (v y - v x) ∂μ) / hBallVolume μ d x t)) =ᵐ[μ]
          (fun x ↦ u x * volumeRatio μ d x ξ t * (ballAvg μ v t x - v x)) := by
        filter_upwards [hae_reg] with x hx
        obtain ⟨hx_pos, hx_fin, _, _⟩ := hx.2.2 t ht₁
        have hΦ_pos : 0 < hBallVolume μ d x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
        have hdiff_eq :
            (∫ y in hBall d x t, (v y - v x) ∂μ) / hBallVolume μ d x t =
              ballAvg μ v t x - v x := by
          calc (∫ y in hBall d x t, (v y - v x) ∂μ) / hBallVolume μ d x t
              = ballAvg μ v t x - ballAvg μ (fun _ ↦ v x) t x := by
                rw [← ballAvg_sub hv.2.2.1 (integrable_const (v x)) t x, ballAvg, hBall_dist_eq]
            _ = ballAvg μ v t x - v x := by rw [ballAvg_const (μ := μ) hΦ_pos (v x)]
        rw [hdiff_eq]
      refine (((hu_sq.add hdiff_sq).const_mul (C₁ / 2)).mono'
        ((hu.1.mul (aestronglyMeasurable_volumeRatio continuous_dist.measurable ξ t)).mul
          ((aestronglyMeasurable_ballAvg hv.1 t).sub hv.1)) ?_).congr hae_eq.symm
      filter_upwards [hae_reg] with x hx
      have hrat_nn : 0 ≤ volumeRatio μ d x ξ t :=
        div_nonneg (hBallVolume_nonneg μ d x t) (hBallVolume_nonneg μ d ξ t)
      have hrat_hi : volumeRatio μ d x ξ t ≤ C₁ := by simpa using (hx.2.2 t ht₁).2.2.2
      dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hu.2.1 x), abs_of_nonneg hrat_nn]
      have habs : |u x * (ballAvg μ v t x - v x)| ≤
          (1 / 2 : ℝ) * (u x ^ 2 + (ballAvg μ v t x - v x) ^ 2) := by
        rw [abs_mul, ← sq_abs (u x), ← sq_abs (ballAvg μ v t x - v x)]
        nlinarith [sq_nonneg (|u x| - |ballAvg μ v t x - v x|)]
      calc u x * volumeRatio μ d x ξ t * |ballAvg μ v t x - v x|
          = |u x * (ballAvg μ v t x - v x)| * volumeRatio μ d x ξ t := by
            rw [abs_mul, abs_of_nonneg (hu.2.1 x)]; ring
        _ ≤ ((1 / 2 : ℝ) * (u x ^ 2 + (ballAvg μ v t x - v x) ^ 2)) * C₁ :=
            mul_le_mul habs hrat_hi hrat_nn (by positivity)
        _ = (C₁ / 2) * (u x ^ 2 + (ballAvg μ v t x - v x) ^ 2) := by ring
    exact ⟨hΦx, hv_ball, huv_ball, hosc_int, huv_rat⟩
  have hcomb : ∀ᶠ t in 𝓝[>] 0,
      ∫ x, (f x - g x) ^ 2 * volumeRatio μ d x ξ t ∂μ =
        -(∫ x, f x * volumeRatio μ d x ξ t *
            ((∫ y in hBall d x t, (f y - f x) ∂μ) / hBallVolume μ d x t) ∂μ) -
        (∫ x, g x * volumeRatio μ d x ξ t *
            ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t) ∂μ) +
        2 * ∫ x, f x * volumeRatio μ d x ξ t *
            ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t) ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with t ht
    have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hΦξ : 0 < hBallVolume μ d ξ t :=
      ENNReal.toReal_pos (hξ_meas t ht₁).1.ne' (hξ_meas t ht₁).2.ne
    obtain ⟨hΦ1, hf1, hff1, hosc1, hprod1⟩ :=
      hpair_data hX₁.1 hX₂.1 hf2 hf2 hf_mul_int t ht
    obtain ⟨hΦ2, hg2', hgg2, hosc2, hprod2⟩ :=
      hpair_data hY₁.1 hY₂.1 hg2 hg2 hg_mul_int t ht
    obtain ⟨hΦ3, hg3, hfg3, hosc3, hprod3⟩ :=
      hpair_data hX₃.1 hY₃.1 hf2 hg2 hfg_int t ht
    have h1 := prob_h_lt_div_phi_eq continuous_dist.measurable
      hX12 hX₁ hX₂ ξ t hΦξ hΦ1 hf1 hff1 hosc1 hprod1
    have h2 := prob_h_lt_div_phi_eq continuous_dist.measurable
      hY12 hY₁ hY₂ ξ t hΦξ hΦ2 hg2' hgg2 hosc2 hprod2
    have h3 := prob_h_lt_div_phi_eq continuous_dist.measurable
      hXY3 hX₃ hY₃ ξ t hΦξ hΦ3 hg3 hfg3 hosc3 hprod3
    have hP12 : P {u | d (X₁ u) (X₂ u) < t} = P {u | d (Y₁ u) (Y₂ u) < t} :=
      hdist.1.measure_mem_eq measurableSet_Iio
    have hP23 : P {u | d (Y₁ u) (Y₂ u) < t} = P {u | d (X₃ u) (Y₃ u) < t} :=
      hdist.2.measure_mem_eq measurableSet_Iio
    have hzero :
        (∫ x, f x * f x * volumeRatio μ d x ξ t ∂μ) +
          (∫ x, g x * g x * volumeRatio μ d x ξ t ∂μ) -
          2 * ∫ x, f x * g x * volumeRatio μ d x ξ t ∂μ =
        -(∫ x, f x * volumeRatio μ d x ξ t *
            ((∫ y in hBall d x t, (f y - f x) ∂μ) / hBallVolume μ d x t) ∂μ) -
        (∫ x, g x * volumeRatio μ d x ξ t *
            ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t) ∂μ) +
        2 * ∫ x, f x * volumeRatio μ d x ξ t *
            ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t) ∂μ := by
      have h1' : (P {u | d (X₁ u) (X₂ u) < t}).toReal / hBallVolume μ d ξ t =
          (P {u | d (Y₁ u) (Y₂ u) < t}).toReal / hBallVolume μ d ξ t := by rw [hP12]
      have h2' : (P {u | d (Y₁ u) (Y₂ u) < t}).toReal / hBallVolume μ d ξ t =
          (P {u | d (X₃ u) (Y₃ u) < t}).toReal / hBallVolume μ d ξ t := by rw [hP23]
      linarith [h1, h2, h3, h1', h2']
    have hsq_eq :
        ∫ x, (f x - g x) ^ 2 * volumeRatio μ d x ξ t ∂μ =
          (∫ x, f x * f x * volumeRatio μ d x ξ t ∂μ) +
            (∫ x, g x * g x * volumeRatio μ d x ξ t ∂μ) -
            2 * ∫ x, f x * g x * volumeRatio μ d x ξ t ∂μ := by
      have h1_congr :
          ∫ x, (f x - g x) ^ 2 * volumeRatio μ d x ξ t ∂μ =
            ∫ x, (f x * f x * volumeRatio μ d x ξ t + g x * g x * volumeRatio μ d x ξ t) -
              (2 * (f x * g x * volumeRatio μ d x ξ t)) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
      exact h1_congr.trans ((integral_sub (μ := μ)
        (f := fun x ↦ f x * f x * volumeRatio μ d x ξ t + g x * g x * volumeRatio μ d x ξ t)
        (g := fun x ↦ 2 * (f x * g x * volumeRatio μ d x ξ t))
        (hprod1.add hprod2) (hprod3.const_mul 2)).trans (by
          rw [integral_add hprod1 hprod2, integral_const_mul]))
    rw [hsq_eq, hzero]
  have hosc_ff := tendsto_weighted_centered_ballAvg_zero (I := I) (M := M) hdim ξ hf2 hf2
  have hosc_gg := tendsto_weighted_centered_ballAvg_zero (I := I) (M := M) hdim ξ hg2 hg2
  have hosc_fg := tendsto_weighted_centered_ballAvg_zero (I := I) (M := M) hdim ξ hf2 hg2
  have hlim_rhs : Tendsto (fun t ↦
      -(∫ x, f x * volumeRatio μ d x ξ t *
          ((∫ y in hBall d x t, (f y - f x) ∂μ) / hBallVolume μ d x t) ∂μ) -
      (∫ x, g x * volumeRatio μ d x ξ t *
          ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t) ∂μ) +
      2 * ∫ x, f x * volumeRatio μ d x ξ t *
          ((∫ y in hBall d x t, (g y - g x) ∂μ) / hBallVolume μ d x t) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hosc_ff.neg.sub hosc_gg).add (hosc_fg.const_mul 2))
  have hlim_sq : Tendsto (fun t ↦ ∫ x, (f x - g x) ^ 2 * volumeRatio μ d x ξ t ∂μ)
      (𝓝[>] 0) (𝓝 0) :=
    hlim_rhs.congr' (hcomb.mono fun _ h ↦ h.symm)
  have hdiff_sq_int : Integrable (fun x ↦ (f x - g x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (hf2.sub hg2).aestronglyMeasurable).mp (hf2.sub hg2)
  have hlower_ev : ∀ᶠ t in 𝓝[>] 0,
      c * ∫ x, (f x - g x) ^ 2 ∂μ ≤ ∫ x, (f x - g x) ^ 2 * volumeRatio μ d x ξ t ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with t ht
    have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    obtain ⟨_, _, _, _, hprod3⟩ := hpair_data hX₃.1 hY₃.1 hf2 hg2 hfg_int t ht
    obtain ⟨_, _, _, _, hprod1⟩ := hpair_data hX₁.1 hX₂.1 hf2 hf2 hf_mul_int t ht
    obtain ⟨_, _, _, _, hprod2⟩ := hpair_data hY₁.1 hY₂.1 hg2 hg2 hg_mul_int t ht
    have hsq_rat_int : Integrable (fun x ↦ (f x - g x) ^ 2 * volumeRatio μ d x ξ t) μ := by
      refine (((hprod1.add hprod2).sub (hprod3.const_mul 2)).congr
        (Filter.Eventually.of_forall fun x ↦ ?_))
      simp only [Pi.sub_apply, Pi.add_apply]; ring
    calc c * ∫ x, (f x - g x) ^ 2 ∂μ
        = ∫ x, c * (f x - g x) ^ 2 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ x, (f x - g x) ^ 2 * volumeRatio μ d x ξ t ∂μ := by
          refine integral_mono_ae (hdiff_sq_int.const_mul c) hsq_rat_int ?_
          filter_upwards [hae_reg] with x hx
          have hrat_lo : c ≤ volumeRatio μ d x ξ t := by simpa using (hx.2.2 t ht₁).2.2.1
          calc c * (f x - g x) ^ 2 = (f x - g x) ^ 2 * c := mul_comm _ _
            _ ≤ (f x - g x) ^ 2 * volumeRatio μ d x ξ t :=
                mul_le_mul_of_nonneg_left hrat_lo (sq_nonneg _)
  have hconst_le : c * ∫ x, (f x - g x) ^ 2 ∂μ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_sq hlower_ev
  have hint_zero : ∫ x, (f x - g x) ^ 2 ∂μ = 0 := by
    have hnonneg : 0 ≤ ∫ x, (f x - g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  have hae_zero : (fun x ↦ (f x - g x) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_sq_int).mp hint_zero
  filter_upwards [hae_zero] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end L2BallAveragingAndCorollary2

end Papers.arxiv_2511_04870
