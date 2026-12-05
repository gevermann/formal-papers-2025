module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis, "Uniqueness for Some Mixed
   Problems of Nonlinear Elastostatics", arXiv:2504.09600, https://arxiv.org/abs/2504.09600.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.Defs

import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
import TauCeti.Topology.Instances.Real.TSupport

/-!
# Polar Gauss--Green Theorem on Euclidean Balls and Open Spherical Shells

Private-support module (not part of the paper public surface) establishing the $N$-dimensional
polar Gauss--Green divergence theorem on open Euclidean balls and open concentric spherical
shells.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### Dimension, Sphere Measure, and Divergence Calculus Helpers -/

theorem nontrivial_euclideanSpace_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, by omega⟩) h
  simp at h1

theorem one_lt_rank_euclideanSpace_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin N)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact Nat.cast_lt.mpr (by omega)

theorem sphere_nonempty_of_one_le {N : ℕ} (hN : 1 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    (sphere x₀ r).Nonempty := by
  refine ⟨x₀ + r • EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
  rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
    PiLp.norm_single, norm_one, mul_one]

theorem isFiniteMeasure_restrict_sphere {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure
      ((μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (sphere x₀ r)) := by
  refine ⟨?_⟩
  have hdim : N - 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1 := by
    rw [finrank_euclideanSpace_fin]
  rw [Measure.restrict_apply_univ, hdim, TauCeti.euclideanHausdorffMeasure_sphere x₀ hr]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

theorem continuous_fderivDivergence {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuousOn_fderivDivergence {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hV : ContDiffOn ℝ 1 V U) :
    ContinuousOn (fderivDivergence V) U := by
  rw [fderivDivergence_def]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact (((pj.contDiff.comp_contDiffOn hV).continuousOn_fderivWithin hU.uniqueDiffOn
    le_rfl).congr fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm).clm_apply continuousOn_const

theorem fderivDivergence_eq_of_eventuallyEq {N : ℕ}
    {F G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (h : F =ᶠ[𝓝 x] G) :
    fderivDivergence F x = fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun y ↦ F y j) =ᶠ[𝓝 x] (fun y ↦ G y j) :=
    h.mono fun y hy ↦ by dsimp only; rw [hy]
  rw [EventuallyEq.fderiv_eq hj]

theorem fderivDivergence_dilate {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (s : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {W : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hW : ContDiffOn ℝ 1 W U) {x : EuclideanSpace ℝ (Fin N)} (hx : x₀ + s • (x - x₀) ∈ U) :
    fderivDivergence (fun y ↦ W (x₀ + s • (y - x₀))) x =
      s * fderivDivergence W (x₀ + s • (x - x₀)) := by
  let φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun y ↦ x₀ + s • (y - x₀)
  have hφ_fd : HasFDerivAt φ (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) x :=
    (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).const_smul s).const_add x₀
  rw [fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hWj : DifferentiableAt ℝ (fun z ↦ W z j) (φ x) :=
    ((pj.contDiff.comp_contDiffOn hW).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun y ↦ W (φ y) j)
      ((fderiv ℝ (fun z ↦ W z j) (φ x)).comp
        (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) x :=
    hWj.hasFDerivAt.comp x hφ_fd
  change fderiv ℝ (fun y ↦ W (φ y) j) x (EuclideanSpace.single j 1) = _
  rw [hcomp.fderiv]
  simp [φ, smul_eq_mul]

theorem fderivDivergence_smul_on_open {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η)
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV : ContDiffOn ℝ 1 V U) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) :
    fderivDivergence (fun y ↦ η y • V y) x = ⟪∇ η x, V x⟫_ℝ + η x * fderivDivergence V x := by
  have hηd : DifferentiableAt ℝ η x := (hη.of_le (by simp)).differentiable one_ne_zero x
  have hVd : DifferentiableAt ℝ V x := (hV.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hterm : ∀ j : Fin N,
      fderiv ℝ (fun y ↦ η y * V y j) x (EuclideanSpace.single j 1) =
        fderiv ℝ η x (EuclideanSpace.single j 1) * V x j +
          η x * fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    let pj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hVj : DifferentiableAt ℝ (fun y ↦ V y j) x := pj.differentiableAt.comp x hVd
    have hmul : HasFDerivAt (fun y ↦ η y * V y j)
        (η x • fderiv ℝ (fun y ↦ V y j) x + V x j • fderiv ℝ η x) x :=
      hηd.hasFDerivAt.fun_mul hVj.hasFDerivAt
    rw [hmul.fderiv]
    simp; ring
  have hgrad_inner : ∑ j : Fin N, fderiv ℝ η x (EuclideanSpace.single j 1) * V x j =
      ⟪∇ η x, V x⟫_ℝ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    conv_rhs => rw [show V x = ∑ j : Fin N, V x j • EuclideanSpace.single j (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, hgrad_inner]

theorem fderivDivergence_add_on_open {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {V₁ V₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV₁ : ContDiffOn ℝ 1 V₁ U) (hV₂ : ContDiffOn ℝ 1 V₂ U)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) :
    fderivDivergence (fun y ↦ V₁ y + V₂ y) x =
      fderivDivergence V₁ x + fderivDivergence V₂ x := by
  have h₁ : DifferentiableAt ℝ V₁ x :=
    (hV₁.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have h₂ : DifferentiableAt ℝ V₂ x :=
    (hV₂.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  simp only [fderivDivergence_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
  have h₁j : DifferentiableAt ℝ (fun y ↦ V₁ y j) x := pj.differentiableAt.comp x h₁
  have h₂j : DifferentiableAt ℝ (fun y ↦ V₂ y j) x := pj.differentiableAt.comp x h₂
  have hsum : HasFDerivAt (fun y ↦ V₁ y j + V₂ y j)
      (fderiv ℝ (fun y ↦ V₁ y j) x + fderiv ℝ (fun y ↦ V₂ y j) x) x :=
    h₁j.hasFDerivAt.add h₂j.hasFDerivAt
  rw [hsum.fderiv, add_apply]

theorem hasGradientAt_ball_rho {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun y ↦ ‖y - x₀‖ ^ 2 - r ^ 2) ((2 : ℝ) • (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (((hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const x₀)).sub_const (r ^ 2)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])

theorem gradient_ball_rho {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∇ (fun y ↦ ‖y - x₀‖ ^ 2 - r ^ 2) x = (2 : ℝ) • (x - x₀) :=
  (hasGradientAt_ball_rho x₀ r x).gradient

theorem hasGradientAt_shell_rho {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun y ↦ (‖y - x₀‖ ^ 2 - r₁ ^ 2) * (‖y - x₀‖ ^ 2 - r₂ ^ 2))
      ((2 * (2 * ‖x - x₀‖ ^ 2 - (r₁ ^ 2 + r₂ ^ 2))) • (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_ball_rho x₀ r₁ x)
  have hd2 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_ball_rho x₀ r₂ x)
  refine (hd1.fun_mul hd2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    smul_eq_mul]
  ring

theorem gradient_shell_rho {N : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin N)) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∇ (fun y ↦ (‖y - x₀‖ ^ 2 - r₁ ^ 2) * (‖y - x₀‖ ^ 2 - r₂ ^ 2)) x =
      (2 * (2 * ‖x - x₀‖ ^ 2 - (r₁ ^ 2 + r₂ ^ 2))) • (x - x₀) :=
  (hasGradientAt_shell_rho x₀ r₁ r₂ x).gradient

/-! ### Polar Gauss--Green Theorem on Balls and Open Shells -/

private lemma integral_fderivDivergence_eq_zero_of_hasCompactSupport {N : ℕ} (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (fderivDivergence F) ∧ ∫ x, fderivDivergence F x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (m + 1)) ℝ
  let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u ↦ e (F (e.symm u))
  have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
  have hfc : HasCompactSupport f := by
    change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
    exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
  obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
  have hdiv_eq : ∀ u : Fin (m + 1) → ℝ,
      (∑ j : Fin (m + 1), fderiv ℝ f u (Pi.single j 1) j) = fderivDivergence F (e.symm u) := by
    intro u; rw [fderivDivergence_apply]
    have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hproj : HasFDerivAt (pj ∘ f) (pj.comp (fderiv ℝ f u)) u :=
      pj.hasFDerivAt.comp u hfd.hasFDerivAt
    let qj : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hF_j : DifferentiableAt ℝ (qj ∘ F) (e.symm u) :=
      (qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)
    have hchain : HasFDerivAt (pj ∘ f)
        ((fderiv ℝ (qj ∘ F) (e.symm u)).comp e.symm.toContinuousLinearMap) u :=
      hF_j.hasFDerivAt.comp u e.symm.hasFDerivAt
    have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
    have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
    simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
  let me : (Fin (m + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
  have hme_eq : ∀ u : Fin (m + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
    exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
  · rw [← hmp.integral_comp me.measurableEmbedding]
    simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

private lemma fderivDivergence_radial_smul {N : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF : ContDiff ℝ 1 F)
    (x : EuclideanSpace ℝ (Fin N)) :
    fderivDivergence (fun y ↦ ρ (‖y‖ ^ 2) • F y) x =
      2 * deriv ρ (‖x‖ ^ 2) * ⟪F x, x⟫_ℝ + ρ (‖x‖ ^ 2) * fderivDivergence F x := by
  have hη : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ρ (‖y‖ ^ 2))
      (deriv ρ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    (hρ.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hterm : ∀ j : Fin N,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ ρ (‖y‖ ^ 2) * F y j) x
          (EuclideanSpace.single j 1) =
        2 * deriv ρ (‖x‖ ^ 2) * (x j * F x j) +
          ρ (‖x‖ ^ 2) * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
    intro j
    let qj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : HasFDerivAt (fun y ↦ F y j) (fderiv ℝ (fun y ↦ F y j) x) x :=
      ((qj.contDiff.comp hF).differentiable one_ne_zero x).hasFDerivAt
    rw [(hη.fun_mul hFj).fderiv]; simp [PiLp.inner_apply, PiLp.single_apply]; ring
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private lemma gaussGreen_ball_zero {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF : ContDiff ℝ 1 F) :
    ∫ x in ball 0 R, fderivDivergence F x =
      ∫ x in sphere 0 R, ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[N - 1] := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  let E := EuclideanSpace ℝ (Fin N)
  let σ := (volume : Measure E).toSphere
  have : IsFiniteMeasure σ :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  let g : E → ℝ := fderivDivergence F
  have hg_cont : Continuous g := continuous_fderivDivergence hF
  let γ₀ : ℝ → ℝ := fun s ↦ s ^ (N - 1) * ∫ θ : sphere (0 : E) 1, g (s • (θ : E)) ∂σ
  let γ : ℝ → ℝ := fun r ↦ γ₀ (max r 0)
  let Ψ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, γ t
  have hΦ_cont_r : ContinuousOn
      (fun r : ℝ ↦ ∫ θ : sphere (0 : E) 1, ⟪F (r • (θ : E)), (θ : E)⟫_ℝ ∂σ) (Icc 0 R) := by
    have hcont : Continuous
        (fun p : ℝ × sphere (0 : E) 1 ↦ ⟪F (p.1 • (p.2 : E)), (p.2 : E)⟫_ℝ) :=
      (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).inner
        (𝕜 := ℝ) (continuous_subtype_val.comp continuous_snd)
    exact continuousOn_of_dominated
      (bound := fun _ ↦ ‖(0 : ℝ)‖ + (sSup ((fun y : E ↦ ‖F y‖) '' closedBall 0 R)))
      (fun r _ ↦ (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun r hr ↦ ae_of_all _ fun θ ↦ by
        have hmem : r • (θ : E) ∈ closedBall (0 : E) R := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
            Real.norm_of_nonneg hr.1]
          exact hr.2
        have hle := le_csSup (isCompact_closedBall (0 : E) R |>.image
          hF.continuous.norm).bddAbove (mem_image_of_mem _ hmem)
        calc ‖⟪F (r • (θ : E)), (θ : E)⟫_ℝ‖
            ≤ ‖F (r • (θ : E))‖ * ‖(θ : E)‖ := norm_inner_le_norm _ _
          _ = ‖F (r • (θ : E))‖ := by rw [norm_eq_of_mem_sphere θ, mul_one]
          _ ≤ _ := by linarith [norm_nonneg (0 : ℝ)])
      (integrable_const _)
      (ae_of_all _ fun θ ↦ (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn)
  let Φ₁ : ℝ → ℝ := fun r ↦
    r ^ (N - 1) * ∫ θ : sphere (0 : E) 1, ⟪F (r • (θ : E)), (θ : E)⟫_ℝ ∂σ
  have hΦ₁_cont : ContinuousOn Φ₁ (Icc 0 R) := (continuousOn_id.pow (N - 1)).mul hΦ_cont_r
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]; intro r
    have hγ₀_B : ContinuousOn γ₀ (Icc 0 (|r| + 1)) :=
      (continuousOn_id.pow (N - 1)).mul (hg_cont.continuousOn.integral_toSphere_smul (μ := volume))
    exact (hγ₀_B.comp (continuous_id.max continuous_const).continuousOn fun s hs ↦
      ⟨le_max_right s 0, max_le hs (by positivity)⟩).continuousAt
        (Iic_mem_nhds (by linarith [le_abs_self r]))
  have hΨ_deriv : ∀ r : ℝ, HasDerivAt Ψ (γ r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hγ_cont.intervalIntegrable _ _)
      (hγ_cont.stronglyMeasurableAtFilter _ _) hγ_cont.continuousAt
  have hΨ_cont : Continuous Ψ := Differentiable.continuous fun r ↦ (hΨ_deriv r).differentiableAt
  have hΦ₁0 : Φ₁ 0 = 0 := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · dsimp only [Φ₁]; simp only [Nat.sub_self, pow_zero, one_mul, zero_smul]
      let negIso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
        LinearIsometryEquiv.neg ℝ
      let g_neg : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
        Subtype.map negIso fun x hx ↦ by simpa [negIso] using hx
      have hg_neg_inv : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, g_neg (g_neg u) = u :=
        fun u ↦ Subtype.ext (neg_neg (u : EuclideanSpace ℝ (Fin 1)))
      have hmap_neg :
          (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.map g_neg =
            (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere := by
        have h1 := negIso.map_toSphere (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        have hvol_neg : (volume : Measure (EuclideanSpace ℝ (Fin 1))).map negIso = volume :=
          Measure.map_neg_eq_self (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        simpa [g_neg, hvol_neg] using h1
      have hemb_neg : MeasurableEmbedding g_neg := by
        refine ⟨fun a b hab ↦ by rw [← hg_neg_inv a, ← hg_neg_inv b, hab],
          negIso.continuous.measurable.subtype_map _, fun s hs ↦ ?_⟩
        have hinv : g_neg '' s = g_neg ⁻¹' s := by
          ext u; simp only [mem_image, mem_preimage]
          exact ⟨by rintro ⟨v, hv, rfl⟩; rwa [hg_neg_inv],
            fun h ↦ ⟨g_neg u, h, hg_neg_inv u⟩⟩
        rw [hinv]; exact (negIso.continuous.measurable.subtype_map _) hs
      have hsum0 : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
            ⟪F 0, (θ : EuclideanSpace ℝ (Fin 1))⟫_ℝ ∂σ) +
          (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
            ⟪F 0, (θ : EuclideanSpace ℝ (Fin 1))⟫_ℝ ∂σ) = 0 := by
        conv_lhs => rhs; dsimp only [σ]; rw [← hmap_neg, hemb_neg.integral_map]
        have hneg_fn : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
              ⟪F 0, (g_neg θ : EuclideanSpace ℝ (Fin 1))⟫_ℝ) =
            fun θ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
              -⟪F 0, (θ : EuclideanSpace ℝ (Fin 1))⟫_ℝ :=
          funext fun θ ↦ by
            change ⟪F 0, -(θ : EuclideanSpace ℝ (Fin 1))⟫_ℝ = _
            rw [inner_neg_right]
        rw [hneg_fn, integral_neg, add_neg_cancel]
      linarith
    · dsimp only [Φ₁]; rw [zero_pow (by omega), zero_mul]
  have hkey : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 R →
      ∫ r, deriv ψ r • (Φ₁ r - Ψ r) = 0 := by
    intro ψ hψ hψs
    obtain ⟨R', _, _, hψs'⟩ := TauCeti.exists_lt_tsupport_subset_Ioo hR hψs
    let ρ : ℝ → ℝ := fun t ↦ ψ (√t) / (√t) ^ 0
    have hρ : ContDiff ℝ ∞ ρ := Real.contDiff_div_sqrt_pow hψ (hψs'.trans Ioo_subset_Ioi_self) 0
    have hρ_eq : ∀ t : ℝ, ρ t = ψ (√t) := fun t ↦ by simp [ρ]
    have hψ_comp : ∀ r : ℝ, 0 < r → ψ r = ρ (r ^ 2) := fun r hr ↦ by
      rw [hρ_eq, Real.sqrt_sq hr.le]
    have hderiv_ψ : ∀ r : ℝ, 0 < r → deriv ψ r = 2 * r * deriv ρ (r ^ 2) := by
      intro r hr
      have hev : ψ =ᶠ[𝓝 r] (ρ ∘ fun s : ℝ ↦ s ^ 2) := eventually_of_mem (Ioi_mem_nhds hr) hψ_comp
      have hd := ((hρ.differentiable (by simp) (r ^ 2)).hasDerivAt).comp r (hasDerivAt_pow 2 r)
      rw [hev.deriv_eq, hd.deriv]; push_cast; ring
    let G : E → E := fun x ↦ ρ (‖x‖ ^ 2) • F x
    have hG : ContDiff ℝ 1 G := ((hρ.comp (contDiff_norm_sq ℝ)).of_le (by simp)).smul hF
    have hGc : HasCompactSupport G := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R') ?_
      intro x hx; rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
      by_contra! hgt
      have hsq : R' ≤ √(‖x‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg x)]; exact hgt.le
      have h0 : ρ (‖x‖ ^ 2) = 0 := (hρ_eq _).trans
        (image_eq_zero_of_notMem_tsupport fun hm ↦ (hψs' hm).2.not_ge hsq)
      exact hx (by simp [G, h0])
    obtain ⟨hGi, hGz⟩ := integral_fderivDivergence_eq_zero_of_hasCompactSupport hN hG hGc
    have hpol := TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) _ hGi
    rw [hGz, finrank_euclideanSpace_fin] at hpol
    have hslice : ∀ r ∈ Ioi (0 : ℝ),
        (r ^ (N - 1) • ∫ θ : sphere (0 : E) 1, fderivDivergence G (r • (θ : E)) ∂σ) =
          deriv ψ r * Φ₁ r + ψ r * γ r := by
      intro r hr; rw [mem_Ioi] at hr
      have hpt : ∀ θ : sphere (0 : E) 1, fderivDivergence G (r • (θ : E)) =
          (2 * deriv ρ (r ^ 2) * r) * ⟪F (r • (θ : E)), (θ : E)⟫_ℝ +
            ρ (r ^ 2) * g (r • (θ : E)) := fun θ ↦ by
        have hn : ‖r • (θ : E)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        rw [fderivDivergence_radial_smul hρ hF, hn, inner_smul_right]; ring
      have hc_smul : Continuous fun θ : sphere (0 : E) 1 ↦ r • (θ : E) :=
        (continuous_const : Continuous fun _ : sphere (0 : E) 1 ↦ r).smul continuous_subtype_val
      have hi1 : Integrable (fun θ : sphere (0 : E) 1 ↦ ⟪F (r • (θ : E)), (θ : E)⟫_ℝ) σ :=
        ((hF.continuous.comp hc_smul).inner (𝕜 := ℝ)
          continuous_subtype_val).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun θ : sphere (0 : E) 1 ↦ g (r • (θ : E))) σ :=
        (hg_cont.comp hc_smul).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hpt]
      rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
        smul_eq_mul, ← hψ_comp r hr, hderiv_ψ r hr]
      simp only [Φ₁, γ, γ₀, max_eq_left hr.le]; ring
    have hpol' : ∫ r in Ioi (0 : ℝ), (deriv ψ r * Φ₁ r + ψ r * γ r) = 0 :=
      (setIntegral_congr_fun measurableSet_Ioi hslice).symm.trans hpol.symm
    have hsupp_ψ : ∀ r, r ∉ Ioo 0 R → ψ r = 0 := fun r hr ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hψs hm)
    have hsupp_dψ : ∀ r, r ∉ Ioo 0 R → deriv ψ r = 0 := fun r hr ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hψs (tsupport_deriv_subset hm))
    have hIoi_eq : ∫ r in Ioi (0 : ℝ), (deriv ψ r * Φ₁ r + ψ r * γ r) =
        ∫ r in (0 : ℝ)..R, (deriv ψ r * Φ₁ r + ψ r * γ r) := by
      rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self]
      intro r ⟨_, hrn⟩; rw [hsupp_ψ r hrn, hsupp_dψ r hrn, zero_mul, zero_mul, add_zero]
    rw [hIoi_eq] at hpol'
    have hiΨ : IntervalIntegrable (fun r ↦ deriv ψ r * Ψ r + ψ r * γ r) volume 0 R :=
      (((hψ.continuous_deriv (by simp)).mul hΨ_cont).add
        (hψ.continuous.mul hγ_cont)).intervalIntegrable 0 R
    have hibp : ∫ r in (0 : ℝ)..R, (deriv ψ r * Ψ r + ψ r * γ r) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (hψ.differentiable (by simp) r).hasDerivAt.mul (hΨ_deriv r)) hiΨ]
      simp only [Pi.mul_apply, hsupp_ψ R (fun h ↦ h.2.ne rfl), hsupp_ψ 0 (fun h ↦ h.1.ne rfl),
        zero_mul, sub_self]
    have hiΦ : IntervalIntegrable (fun r ↦ deriv ψ r * Φ₁ r + ψ r * γ r) volume 0 R :=
      (((hψ.continuous_deriv (by simp)).continuousOn.mul hΦ₁_cont).add
        (hψ.continuous.mul hγ_cont).continuousOn).intervalIntegrable_of_Icc hR.le
    have hdiff0R : ∫ r in (0 : ℝ)..R, deriv ψ r * (Φ₁ r - Ψ r) = 0 := by
      have hsub : (fun r ↦ deriv ψ r * (Φ₁ r - Ψ r)) =
          fun r ↦ (deriv ψ r * Φ₁ r + ψ r * γ r) - (deriv ψ r * Ψ r + ψ r * γ r) := by
        ext r; ring
      rw [hsub, intervalIntegral.integral_sub hiΦ hiΨ, hpol', hibp, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 R) fun r hr ↦ by
      simp [hsupp_dψ r fun hm ↦ hr ⟨hm.1, hm.2.le⟩]]
    simpa [smul_eq_mul, intervalIntegral.integral_of_le hR.le] using hdiff0R
  obtain ⟨c, hc⟩ := (hΦ₁_cont.sub hΨ_cont.continuousOn |>.mono Ioo_subset_Icc_self
    ).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero hkey
  have hcl : EqOn (Φ₁ - Ψ) (fun _ ↦ c) (closure (Ioo 0 R)) :=
    hc.of_subset_closure (by rw [closure_Ioo hR.ne]; exact hΦ₁_cont.sub hΨ_cont.continuousOn)
      continuousOn_const subset_closure subset_rfl
  rw [closure_Ioo hR.ne] at hcl
  have hc0 : c = 0 := by simpa [Ψ, hΦ₁0] using (hcl (left_mem_Icc.mpr hR.le)).symm
  have hR_eq : Φ₁ R = Ψ R := sub_eq_zero.mp ((hcl (right_mem_Icc.mpr hR.le)).trans hc0)
  have hΨR : Ψ R = ∫ x in ball (0 : E) R, g x := by
    have hint_g : IntegrableOn g (ball 0 R) volume :=
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_g, finrank_euclideanSpace_fin]
    simp only [Ψ, γ, γ₀, intervalIntegral.integral_of_le hR.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, smul_eq_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [max_eq_left hr.1.le]
  have hΦR : Φ₁ R = ∫ x in sphere (0 : E) R, ⟪F x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[N - 1] := by
    have hfin : N - 1 = Module.finrank ℝ E - 1 := by rw [finrank_euclideanSpace_fin]
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (N - 1) 0 hR, hfin,
      TauCeti.euclideanHausdorffMeasure_restrict_sphere,
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map, ← hfin,
      smul_eq_mul]
    dsimp only [Φ₁]; congr 1; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    have hn : ‖(0 : E) + R • (θ : E)‖ = R := by
      rw [zero_add, norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    rw [hn, zero_add, inv_smul_smul₀ hR.ne']
  exact hΨR.symm.trans (hR_eq.symm.trans hΦR)

private lemma gaussGreen_ball {N : ℕ} (hN : 1 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF : ContDiff ℝ 1 F) :
    ∫ x in ball x₀ R, fderivDivergence F x =
      ∫ x in sphere x₀ R, ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ ∂μHE[N - 1] := by
  let F₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ F (x₀ + x)
  have hF₀ : ContDiff ℝ 1 F₀ := hF.comp (contDiff_const.add contDiff_id)
  have hdiv_shift : ∀ x : EuclideanSpace ℝ (Fin N),
      fderivDivergence F₀ x = fderivDivergence F (x₀ + x) := fun x ↦ by
    simp only [fderivDivergence_apply, F₀]
    exact Finset.sum_congr rfl fun j _ ↦
      DFunLike.congr_fun
        (fderiv_comp_add_left (f := fun y : EuclideanSpace ℝ (Fin N) ↦ F y j) x₀)
        (EuclideanSpace.single j 1)
  have hvol_eq : ∫ y in ball x₀ R, fderivDivergence F y =
      ∫ x in ball 0 R, fderivDivergence F₀ x := by
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin N))) x₀
    have hpre : (x₀ + ·) ⁻¹' ball x₀ R = ball 0 R := by rw [preimage_add_ball, sub_self]
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x₀), hpre]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ (hdiv_shift x).symm
  have hbd_eq : ∫ y in sphere x₀ R, ⟪F y, ‖y - x₀‖⁻¹ • (y - x₀)⟫_ℝ ∂μHE[N - 1] =
      ∫ x in sphere 0 R, ⟪F₀ x, ‖x‖⁻¹ • x⟫_ℝ ∂μHE[N - 1] := by
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (N - 1) x₀ hR,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (N - 1) 0 hR]
    congr 1; refine setIntegral_congr_fun isClosed_sphere.measurableSet fun u _ ↦ ?_
    simp [F₀, add_sub_cancel_left]
  rw [hvol_eq, hbd_eq]
  exact gaussGreen_ball_zero hN hR hF₀

theorem isGaussGreenBoundaryDomain_ball {N : ℕ} (hN : 1 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    let σ := (μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (sphere x₀ r)
    IsGaussGreenBoundaryDomain (ball x₀ r)
      ⟨ball x₀ r, frontier (ball x₀ r), volume, σ, fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀)⟩ := by
  intro σ
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hfr : frontier (ball x₀ r) = sphere x₀ r := frontier_ball x₀ hr.ne'
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict_sphere x₀ hr
  have hmeas_ν : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖⁻¹ • (x - x₀)) :=
    (measurable_id.sub measurable_const).norm.inv.smul (measurable_id.sub measurable_const)
  have hcompl_σ : σ (frontier (ball x₀ r))ᶜ = 0 := by
    dsimp only [σ]
    rw [hfr, Measure.restrict_apply isClosed_sphere.isOpen_compl.measurableSet, compl_inter_self,
      measure_empty]
  refine isGaussGreenBoundaryDomain_iff.mpr
    ⟨rfl, rfl, rfl, by rw [hfr]; exact inferInstance, hcompl_σ, hmeas_ν, fun x hx ↦ ?_,
      fun F hF ↦ ?_⟩
  · rw [hfr, mem_sphere_iff_norm] at hx
    change ‖‖x - x₀‖⁻¹ • (x - x₀)‖ = 1
    rw [norm_smul, hx, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  · have hdiv_int : IntegrableOn (fderivDivergence F) (ball x₀ r) volume :=
      ((continuous_fderivDivergence hF).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
    have hflux_cont : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ) (sphere x₀ r) := by
      have hnorm_ne : ∀ x ∈ sphere x₀ r, ‖x - x₀‖ ≠ 0 := fun x hx ↦ by
        rw [mem_sphere_iff_norm.mp hx]; exact hr.ne'
      have hν_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖⁻¹ • (x - x₀))
          (sphere x₀ r) :=
        ((continuous_id.sub continuous_const).norm.continuousOn.inv₀ hnorm_ne).smul
          (continuous_id.sub continuous_const).continuousOn
      exact hF.continuous.continuousOn.inner hν_cont
    have hflux_int : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ)
        (frontier (ball x₀ r)) σ := by
      change Integrable _ (σ.restrict (frontier (ball x₀ r)))
      dsimp only [σ]
      rw [hfr, Measure.restrict_restrict isClosed_sphere.measurableSet, inter_self]
      have : IsFiniteMeasureOnCompacts
          ((μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (sphere x₀ r)) :=
        inferInstance
      have hi := hflux_cont.integrableOn_compact (isCompact_sphere x₀ r)
        (μ := (μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (sphere x₀ r))
      rwa [IntegrableOn, Measure.restrict_restrict isClosed_sphere.measurableSet, inter_self] at hi
    refine ⟨hdiv_int, hflux_int, ?_⟩
    dsimp only [σ]
    rw [hfr, Measure.restrict_restrict isClosed_sphere.measurableSet, inter_self]
    exact gaussGreen_ball hN x₀ hr hF

theorem isGaussGreenBoundaryDomain_openShell {N : ℕ} (hN : 1 ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (shellNormalFn : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (h_inner : ∀ x ∈ sphere x₀ r₁, shellNormalFn x = -(‖x - x₀‖⁻¹ • (x - x₀)))
    (h_outer : ∀ x ∈ sphere x₀ r₂, shellNormalFn x = ‖x - x₀‖⁻¹ • (x - x₀))
    (h_meas : Measurable shellNormalFn)
    (h_openShell_fr : frontier {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂} =
      sphere x₀ r₁ ∪ sphere x₀ r₂) :
    let Ω_open := {x : EuclideanSpace ℝ (Fin N) | r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < r₂}
    let σ := (μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (frontier Ω_open)
    IsGaussGreenBoundaryDomain Ω_open ⟨Ω_open, frontier Ω_open, volume, σ, shellNormalFn⟩ := by
  intro Ω_open σ
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hdisj : Disjoint (sphere x₀ r₁) (sphere x₀ r₂) := disjoint_left.mpr fun x h1 h2 ↦ by
    linarith [mem_sphere_iff_norm.mp h1, mem_sphere_iff_norm.mp h2]
  have hfin₁ : IsFiniteMeasure
      ((μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (sphere x₀ r₁)) :=
    isFiniteMeasure_restrict_sphere x₀ hr₁
  have hfin₂ : IsFiniteMeasure
      ((μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (sphere x₀ r₂)) :=
    isFiniteMeasure_restrict_sphere x₀ hr₂
  let μ₁ := (μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (sphere x₀ r₁)
  let μ₂ := (μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (sphere x₀ r₂)
  have hσ_eq : σ = μ₁ + μ₂ := by
    dsimp only [σ, μ₁, μ₂]
    rw [h_openShell_fr, Measure.restrict_union hdisj isClosed_sphere.measurableSet]
  have hfin_σ : IsFiniteMeasure σ := by rw [hσ_eq]; exact inferInstance
  have hcompl_σ : σ (frontier Ω_open)ᶜ = 0 := by
    dsimp only [σ]
    rw [Measure.restrict_apply isClosed_frontier.isOpen_compl.measurableSet, compl_inter_self,
      measure_empty]
  refine isGaussGreenBoundaryDomain_iff.mpr
    ⟨rfl, rfl, rfl, hfin_σ, hcompl_σ, h_meas, fun x hx ↦ ?_, fun F hF ↦ ?_⟩
  · change ‖shellNormalFn x‖ = 1
    rw [h_openShell_fr] at hx
    rcases hx with hx1 | hx2
    · rw [h_inner x hx1, norm_neg, norm_smul, mem_sphere_iff_norm.mp hx1, norm_inv,
        Real.norm_of_nonneg hr₁.le, inv_mul_cancel₀ hr₁.ne']
    · rw [h_outer x hx2, norm_smul, mem_sphere_iff_norm.mp hx2, norm_inv,
        Real.norm_of_nonneg hr₂.le, inv_mul_cancel₀ hr₂.ne']
  · have hΩ_sub : Ω_open ⊆ closedBall x₀ r₂ := fun _ hx ↦ mem_closedBall_iff_norm.mpr hx.2.le
    have hdiv_int : IntegrableOn (fderivDivergence F) Ω_open volume :=
      ((continuous_fderivDivergence hF).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ r₂)).mono_set hΩ_sub
    have hcont_r₁ : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        ⟪F x, -(‖x - x₀‖⁻¹ • (x - x₀))⟫_ℝ) (sphere x₀ r₁) := by
      have hne : ∀ x ∈ sphere x₀ r₁, ‖x - x₀‖ ≠ 0 := fun x hx ↦ by
        rw [mem_sphere_iff_norm.mp hx]; exact hr₁.ne'
      exact hF.continuous.continuousOn.inner
        (((continuous_id.sub continuous_const).norm.continuousOn.inv₀ hne).smul
          (continuous_id.sub continuous_const).continuousOn).neg
    have hcont_r₂ : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ) (sphere x₀ r₂) := by
      have hne : ∀ x ∈ sphere x₀ r₂, ‖x - x₀‖ ≠ 0 := fun x hx ↦ by
        rw [mem_sphere_iff_norm.mp hx]; exact hr₂.ne'
      exact hF.continuous.continuousOn.inner
        (((continuous_id.sub continuous_const).norm.continuousOn.inv₀ hne).smul
          (continuous_id.sub continuous_const).continuousOn)
    let g_flux : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ⟪F x, shellNormalFn x⟫_ℝ
    have hg₁ : Integrable g_flux μ₁ := by
      have hi : Integrable (fun x ↦ ⟪F x, -(‖x - x₀‖⁻¹ • (x - x₀))⟫_ℝ) μ₁ := by
        have h' := hcont_r₁.integrableOn_compact (isCompact_sphere x₀ r₁) (μ := μ₁)
        rwa [IntegrableOn, Measure.restrict_restrict isClosed_sphere.measurableSet, inter_self]
          at h'
      exact hi.congr (ae_restrict_of_forall_mem isClosed_sphere.measurableSet fun x hx ↦ by
        simp only [g_flux, h_inner x hx])
    have hg₂ : Integrable g_flux μ₂ := by
      have hi : Integrable (fun x ↦ ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ) μ₂ := by
        have h' := hcont_r₂.integrableOn_compact (isCompact_sphere x₀ r₂) (μ := μ₂)
        rwa [IntegrableOn, Measure.restrict_restrict isClosed_sphere.measurableSet, inter_self]
          at h'
      exact hi.congr (ae_restrict_of_forall_mem isClosed_sphere.measurableSet fun x hx ↦ by
        simp only [g_flux, h_outer x hx])
    have hflux_int : IntegrableOn g_flux (frontier Ω_open) σ := by
      change Integrable g_flux (σ.restrict (frontier Ω_open))
      dsimp only [σ]
      rw [Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
      change Integrable g_flux σ
      rw [hσ_eq]
      exact hg₁.add_measure hg₂
    have hg_div1 : IntegrableOn (fderivDivergence F) (closedBall x₀ r₁) volume :=
      (continuous_fderivDivergence hF).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ r₁)
    have hsplit : ball x₀ r₂ = Ω_open ∪ closedBall x₀ r₁ := by
      ext x; simp only [mem_ball_iff_norm, mem_union, mem_closedBall_iff_norm, Ω_open,
        mem_ofPred_eq]
      constructor
      · intro hx; rcases le_or_gt ‖x - x₀‖ r₁ with h | h
        · exact Or.inr h
        · exact Or.inl ⟨h, hx⟩
      · rintro (⟨_, h2⟩ | h1)
        · exact h2
        · exact h1.trans_lt hr₁₂
    have hdisj_vol : Disjoint Ω_open (closedBall x₀ r₁) := disjoint_left.mpr fun x h1 h2 ↦ by
      linarith [(mem_ofPred_eq.mp h1).1, mem_closedBall_iff_norm.mp h2]
    have hvol_diff : ∫ x in Ω_open, fderivDivergence F x =
        (∫ x in ball x₀ r₂, fderivDivergence F x) - ∫ x in ball x₀ r₁, fderivDivergence F x := by
      have hcb_eq : ∫ x in closedBall x₀ r₁, fderivDivergence F x =
          ∫ x in ball x₀ r₁, fderivDivergence F x := by
        have hball_sp : ball x₀ r₁ ∪ sphere x₀ r₁ = closedBall x₀ r₁ := ball_union_sphere
        have hdisj_bs : Disjoint (ball x₀ r₁) (sphere x₀ r₁) :=
          disjoint_left.mpr fun x hb hs ↦ by
            linarith [mem_ball_iff_norm.mp hb, mem_sphere_iff_norm.mp hs]
        rw [← hball_sp,
          setIntegral_union hdisj_bs isClosed_sphere.measurableSet
            (hg_div1.mono_set ball_subset_closedBall)
            (hg_div1.mono_set sphere_subset_closedBall),
          setIntegral_measure_zero _ (Measure.addHaar_sphere volume x₀ r₁), add_zero]
      rw [hsplit, setIntegral_union hdisj_vol isClosed_closedBall.measurableSet hdiv_int hg_div1,
        hcb_eq, add_sub_cancel_right]
    have hbd_diff : ∫ x in frontier Ω_open, g_flux x ∂σ =
        (∫ x in sphere x₀ r₂, ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ ∂μHE[N - 1]) -
          ∫ x in sphere x₀ r₁, ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ ∂μHE[N - 1] := by
      have hr₁_eq : ∫ x, g_flux x ∂μ₁ =
          -(∫ x in sphere x₀ r₁, ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ ∂μHE[N - 1]) := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_restrict_of_forall_mem isClosed_sphere.measurableSet
          fun x hx ↦ ?_)
        simp only [g_flux, h_inner x hx, inner_neg_right]
      have hr₂_eq : ∫ x, g_flux x ∂μ₂ =
          ∫ x in sphere x₀ r₂, ⟪F x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ ∂μHE[N - 1] :=
        integral_congr_ae (ae_restrict_of_forall_mem isClosed_sphere.measurableSet fun x hx ↦ by
          simp only [g_flux, h_outer x hx])
      change ∫ x, g_flux x ∂(σ.restrict (frontier Ω_open)) = _
      have hσ_r : σ.restrict (frontier Ω_open) = σ := by
        dsimp only [σ]; rw [Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
      rw [hσ_r, hσ_eq, integral_add_measure hg₁ hg₂, hr₁_eq, hr₂_eq]
      ring
    refine ⟨hdiv_int, hflux_int, ?_⟩
    rw [hvol_diff, hbd_diff, gaussGreen_ball hN x₀ hr₂ hF, gaussGreen_ball hN x₀ hr₁ hF]

end Papers.arxiv_2504_09600
