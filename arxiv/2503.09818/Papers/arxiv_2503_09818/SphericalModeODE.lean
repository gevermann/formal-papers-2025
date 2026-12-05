module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.PolarHarmonicModes

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Backward Polar Mode Projection, $C^2$ Regularity, and Mode ODE

Radial projection `sphericalMode φ Y r = ∫_{S^{N-1}} φ(r θ) Y(θ)` for `C¹` weak solutions of
`L_t^κ φ = 0` on `puncturedDomain N R`, proving `C¹`/`C²` regularity, the homogeneous mode ODE,
weighted `C¹` mode estimates (`k = 0` and `k ≥ 1`), and boundary continuity on `(0, R₀]`.

## Main declarations

- `Papers.arxiv_2503_09818.sphericalMode`, `Papers.arxiv_2503_09818.radialInterval`,
  `Papers.arxiv_2503_09818.hasDerivAt_sphericalMode`,
  `Papers.arxiv_2503_09818.deriv_sphericalMode`,
  `Papers.arxiv_2503_09818.contDiffOn_one_sphericalMode`.
- `Papers.arxiv_2503_09818.contDiffOn_two_sphericalMode_of_solvesLtOn`,
  `Papers.arxiv_2503_09818.sphericalMode_ode_of_solvesLtOn`.
- `Papers.arxiv_2503_09818.weighted_deriv_sphericalMode_le`,
  `Papers.arxiv_2503_09818.exists_weighted_sphericalMode_le_of_isWeightedC1ZeroOn`,
  `Papers.arxiv_2503_09818.continuousOn_sphericalMode_of_isWeightedC1ZeroOn`,
  `Papers.arxiv_2503_09818.exists_weighted_sphericalMode_le_of_weighted_grad_le`.

## Source correspondence

Corresponds to `main.tex`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient MvPolynomial RealInnerProductSpace

namespace Papers.arxiv_2503_09818

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)
private noncomputable abbrev UnitS (N : ℕ) := sphere (0 : Euc N) 1
private noncomputable abbrev sphMeas (N : ℕ) : Measure (UnitS N) :=
  (volume : Measure (Euc N)).toSphere

/-- Radial projection of `φ : ℝ^N → ℝ` onto a spherical harmonic `Y` on `S^{N-1}`:
`sphericalMode φ Y r = ∫ θ, φ (r • θ) * Y θ ∂volume.toSphere`. -/
noncomputable def sphericalMode {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) (r : ℝ) : ℝ :=
  ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
    φ (r • (θ : EuclideanSpace ℝ (Fin N))) * Y θ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere

/-- Definitional expansion of `sphericalMode`. -/
theorem sphericalMode_def {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) (r : ℝ) :
    sphericalMode φ Y r = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      φ (r • (θ : EuclideanSpace ℝ (Fin N))) * Y θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by rfl

/-- Open radial interval `(0, R)` in `ℝ` corresponding to `puncturedDomain N R`. -/
abbrev radialInterval (R : ℝ≥0∞) : Set ℝ := {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R}

/-- `radialInterval R ⊆ (0, ∞)`. -/
theorem radialInterval_subset_Ioi (R : ℝ≥0∞) : radialInterval R ⊆ Ioi 0 := fun _ hr ↦ hr.1

/-- `radialInterval R` is open in `ℝ`. -/
theorem isOpen_radialInterval (R : ℝ≥0∞) : IsOpen (radialInterval R) :=
  (isOpen_Ioi (a := (0 : ℝ))).inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)

@[simp, grind =]
theorem radialInterval_top : radialInterval ⊤ = Ioi 0 := by ext r; simp

/-- `radialInterval R` is convex in `ℝ`. -/
theorem convex_radialInterval (R : ℝ≥0∞) : Convex ℝ (radialInterval R) := by
  have h2 : Convex ℝ {r : ℝ | ENNReal.ofReal r < R} := fun x hx y hy a b ha hb hab ↦ by
    have hle : a * x + b * y ≤ max x y := by
      calc a * x + b * y ≤ a * max x y + b * max x y := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
            (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
        _ = max x y := by rw [← add_mul, hab, one_mul]
    refine (ENNReal.ofReal_le_ofReal hle).trans_lt ?_
    rw [max_def]; split_ifs <;> [exact hy; exact hx]
  exact (convex_Ioi (0 : ℝ)).inter h2

/-- Scaling a unit sphere vector by `r ∈ radialInterval R` lands in `puncturedDomain N R`. -/
theorem smul_sphere_mem_puncturedDomain {N : ℕ} {R : ℝ≥0∞} {r : ℝ}
    (hr : r ∈ radialInterval R) (θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    r • (θ : EuclideanSpace ℝ (Fin N)) ∈ puncturedDomain N R := by
  have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin N))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
  refine mem_puncturedDomain_iff.mpr ⟨?_, norm_ne_zero_iff.mp (by linarith [hr.1])⟩
  rw [← ofReal_norm, hnorm]; exact hr.2

/-- For `0 < R < ∞`, `radialInterval R = Ioo 0 R.toReal`. -/
theorem radialInterval_lt_top {R : ℝ≥0∞} (hR0 : 0 < R) (hRtop : R < ⊤) :
    radialInterval R = Ioo 0 R.toReal := by
  ext r; have hR_pos := ENNReal.toReal_pos hR0.ne' hRtop.ne
  simp only [radialInterval, mem_ofPred_eq, mem_Ioo, and_congr_right_iff]
  intro _; conv_lhs => rw [← ENNReal.ofReal_toReal hRtop.ne]
  exact ENNReal.ofReal_lt_ofReal_iff hR_pos

private lemma exists_Ioo_subset_radialInterval {R : ℝ≥0∞} {r : ℝ} (hr : r ∈ radialInterval R) :
    ∃ a b : ℝ, r ∈ Ioo a b ∧ Icc a b ⊆ radialInterval R := by
  rcases eq_or_lt_of_le (le_top : R ≤ ⊤) with rfl | hRtop
  · exact ⟨r / 2, r + 1, ⟨by linarith [hr.1], by linarith⟩,
      fun s hs ↦ ⟨by linarith [hr.1, hs.1], ENNReal.ofReal_lt_top⟩⟩
  · have hR0 : 0 < R := (ENNReal.ofReal_pos.mpr hr.1).trans hr.2
    have hR_pos := ENNReal.toReal_pos hR0.ne' hRtop.ne
    have hrb : r < R.toReal := by
      rw [← ENNReal.ofReal_toReal hRtop.ne] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hr.2
    refine ⟨r / 2, (r + R.toReal) / 2, ⟨by linarith [hr.1], by linarith⟩, fun s hs ↦ ?_⟩
    rw [radialInterval_lt_top hR0 hRtop]; exact ⟨by linarith [hr.1, hs.1], by linarith [hs.2, hrb]⟩

/-- For `φ` of class `C¹` on `puncturedDomain N R`, `sphericalMode φ Y` is differentiable on
`{r | 0 < r ∧ ENNReal.ofReal r < R}` with derivative
`∫ θ, ⟪θ, ∇ φ (r • θ)⟫_ℝ * Y θ ∂volume.toSphere`. -/
theorem hasDerivAt_sphericalMode {N : ℕ} {R : ℝ≥0∞} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (puncturedDomain N R))
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < R) :
    HasDerivAt (sphericalMode φ Y) (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ⟪(θ : EuclideanSpace ℝ (Fin N)), ∇ φ (r • (θ : EuclideanSpace ℝ (Fin N)))⟫_ℝ * Y θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) r := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  let W := (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.1 • q.2) ⁻¹' (puncturedDomain N R : Set _)
  have hW : IsOpen W := (puncturedDomain N R).isOpen.preimage (continuous_fst.smul continuous_snd)
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ φ (q.1 • q.2)) W :=
    hφ.comp (contDiff_fst.smul contDiff_snd).contDiffOn fun _ h ↦ h
  have hY_int : Integrable (Y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ) μ :=
    Y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μ) (g := (Y : _ → ℝ))
    (ι := Subtype.val) (W := W) (F := fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ φ (q.1 • q.2))
    hY_int continuous_subtype_val hW hF (x₀ := r) fun θ ↦
      smul_sphere_mem_puncturedDomain ⟨hr0, hrR⟩ θ
  refine (hfd.hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp only [sphericalMode, smul_eq_mul]; congr 1; funext θ; ring)).congr_deriv ?_
  have h_int := TauCeti.integrable_smul_of_continuousOn hY_int continuous_subtype_val
    (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF) hW).continuousOn
    fun θ ↦ smul_sphere_mem_puncturedDomain ⟨hr0, hrR⟩ θ
  rw [ContinuousLinearMap.integral_apply h_int]; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have hdφ := (hφ.differentiableOn one_ne_zero).differentiableAt
    ((puncturedDomain N R).isOpen.mem_nhds (smul_sphere_mem_puncturedDomain ⟨hr0, hrR⟩ θ))
  have hchain : HasDerivAt (fun s ↦ φ (s • (θ : EuclideanSpace ℝ (Fin N))))
      ⟪∇ φ (r • (θ : EuclideanSpace ℝ (Fin N))), (θ : EuclideanSpace ℝ (Fin N))⟫_ℝ r := by
    rw [inner_gradient_left]
    exact hdφ.hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id r).smul_const (θ : EuclideanSpace ℝ (Fin N))).congr_deriv (one_smul ℝ _))
  simp only [smul_apply, smul_eq_mul]
  rw [show fderiv ℝ (fun s ↦ φ (s • (θ : EuclideanSpace ℝ (Fin N)))) r 1 =
      deriv (fun s ↦ φ (s • (θ : EuclideanSpace ℝ (Fin N)))) r by rfl,
    hchain.deriv, real_inner_comm, mul_comm]

/-- Derivative formula for `sphericalMode φ Y` on `{r | 0 < r ∧ ENNReal.ofReal r < R}`. -/
theorem deriv_sphericalMode {N : ℕ} {R : ℝ≥0∞} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (puncturedDomain N R))
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < R) :
    deriv (sphericalMode φ Y) r = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ⟪(θ : EuclideanSpace ℝ (Fin N)), ∇ φ (r • (θ : EuclideanSpace ℝ (Fin N)))⟫_ℝ * Y θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
  (hasDerivAt_sphericalMode hφ Y hr0 hrR).deriv

/-- For `φ` of class `C¹` on `puncturedDomain N R`, `sphericalMode φ Y` is `C¹` on
`{r | 0 < r ∧ ENNReal.ofReal r < R}`. -/
theorem contDiffOn_one_sphericalMode {N : ℕ} {R : ℝ≥0∞} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (puncturedDomain N R))
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) :
    ContDiffOn ℝ 1 (sphericalMode φ Y) {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R} := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  let W := (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.1 • q.2) ⁻¹' (puncturedDomain N R : Set _)
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ) (g := (Y : _ → ℝ))
    (ι := Subtype.val) (W := W) (n := 1) (F := fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ φ (q.1 • q.2))
    (Y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) continuous_subtype_val
    ((puncturedDomain N R).isOpen.preimage (continuous_fst.smul continuous_snd))
    (hφ.comp (contDiff_fst.smul contDiff_snd).contDiffOn fun _ h ↦ h) (U := radialInterval R)
    fun r hr θ ↦ smul_sphere_mem_puncturedDomain hr θ
  exact hcd.congr fun r _ ↦ by simp only [sphericalMode, smul_eq_mul]; congr 1; funext θ; ring

private lemma tsupport_deriv_subset (f : ℝ → ℝ) : tsupport (deriv f) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ by
    by_contra hnf; exact hx (by simpa using (notMem_tsupport_iff_eventuallyEq.mp hnf).deriv_eq))
    (isClosed_tsupport f)

private lemma testFunction_of_radial {N k : ℕ} {R : ℝ≥0∞} {a b : ℝ} (ha0 : 0 < a)
    (hab : Icc a b ⊆ radialInterval R) {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo a b) :
    ∃ η : 𝓓(puncturedDomain N R, ℝ), (η : EuclideanSpace ℝ (Fin N) → ℝ) = polarHarmonicFun ψ Y := by
  let K : Set (Euc N) := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : Euc N) b).of_isClosed_subset
    hK_closed fun x hx ↦ by simpa [mem_closedBall_zero_iff] using hx.2
  have hsupp : Function.support (polarHarmonicFun ψ Y) ⊆ K := fun x hx ↦ by
    by_contra hnx; apply hx; by_cases hz : x = 0
    · simp [hz]
    · rw [polarHarmonicFun_of_ne_zero ψ Y hz,
        image_eq_zero_of_notMem_tsupport fun h ↦ hnx ⟨(hψs h).1.le, (hψs h).2.le⟩, zero_mul]
  have hcd_out : ContDiffOn ℝ ∞ (polarHarmonicFun ψ Y) (Metric.ball 0 a) :=
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) _).congr fun x hx ↦ by
      rw [mem_ball_zero_iff] at hx; by_cases hz : x = 0
      · simp [hz]
      · rw [polarHarmonicFun_of_ne_zero ψ Y hz,
          image_eq_zero_of_notMem_tsupport fun h ↦ not_le_of_gt hx (hψs h).1.le, zero_mul]
  have hcd_in := contDiffOn_polarHarmonicFun (isOpen_Ioi : IsOpen (Ioi (a / 2))) hψ.contDiffOn hY
  have hcd : ContDiff ℝ ∞ (polarHarmonicFun ψ Y) := by
    rw [← contDiffOn_univ]; intro x _
    by_cases hx : ‖x‖ < a
    · exact (hcd_out.contDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr hx))).contDiffWithinAt
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [ha0, not_lt.mp hx])
      have hU : IsOpen {y : Euc N | y ≠ 0 ∧ ‖y‖ ∈ Ioi (a / 2)} :=
        isOpen_compl_singleton.inter (isOpen_Ioi.preimage continuous_norm)
      exact (hcd_in.contDiffAt (hU.mem_nhds
        ⟨hx0, mem_Ioi.mpr (by linarith [ha0, not_lt.mp hx])⟩)).contDiffWithinAt
  have hK_sub : K ⊆ (puncturedDomain N R : Set (Euc N)) := fun x hx ↦ by
    refine mem_puncturedDomain_iff.mpr ⟨?_, norm_ne_zero_iff.mp (hab hx).1.ne'⟩
    rw [← ofReal_norm]; exact (hab hx).2
  exact ⟨⟨polarHarmonicFun ψ Y, hcd, HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp,
    (closure_minimal hsupp hK_closed).trans hK_sub⟩, rfl⟩

private noncomputable def driftCoeff (N : ℕ) (p : ℝ) (t : ℝ≥0∞) (κ r : ℝ) : ℝ :=
  if t = ⊤ then 0 else κ / (t.toReal * r ^ (xiParam N p - 1) + betaParam N p)

private lemma continuousOn_driftCoeff {N : ℕ} {p : ℝ} {t : ℝ≥0∞} {κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) :
    ContinuousOn (driftCoeff N p t κ) (Ioi 0) := by
  by_cases ht : t = ⊤
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi 0)).congr
      fun r _ ↦ by simp [driftCoeff, ht]
  · rw [show driftCoeff N p t κ = fun r ↦ κ / (t.toReal * r ^ (xiParam N p - 1) + betaParam N p)
      from funext fun r ↦ by simp [driftCoeff, ht]]
    have hβ := betaParam_pos hN hp_lo
    exact continuousOn_const.div ((continuousOn_const.mul ((continuousOn_id' (Ioi 0)).rpow_const
      fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')).add continuousOn_const) fun r hr ↦ by
      have h1 : 0 ≤ t.toReal * r ^ (xiParam N p - 1) :=
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _)
      linarith

private lemma ltDriftTerm_eq_driftCoeff {N : ℕ} {p : ℝ} {t : ℝ≥0∞} {κ : ℝ}
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ltDriftTerm N p t κ φ x = driftCoeff N p t κ ‖x‖ * (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2) := by
  by_cases ht : t = ⊤ <;> simp [ltDriftTerm_def, driftCoeff, ht]

private lemma sphericalMode_c2_and_ode_on_Ioo {N k : ℕ} {p : ℝ} {R t : ℝ≥0∞} {κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    {φ : Euc N → ℝ} (hsol : solvesLtOn N p R t κ φ 0) {Y : C(UnitS N, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hI : Icc a b ⊆ radialInterval R) :
    ContDiffOn ℝ 2 (sphericalMode φ Y) (Ioo a b) ∧
    ∀ r ∈ Ioo a b, -deriv (deriv (sphericalMode φ Y)) r -
      ((N : ℝ) - 1) * deriv (sphericalMode φ Y) r / r +
      sphereEigenvalue N k * sphericalMode φ Y r / r ^ 2 +
      driftCoeff N p t κ r * deriv (sphericalMode φ Y) r / r = 0 := by
  have hφ := ((solvesNegLaplacianOn_def _ _ _).mp ((solvesLtOn_def _ _ _ _ _ _ _).mp hsol)).1
  have hg_loc := ((solvesNegLaplacianOn_def _ _ _).mp ((solvesLtOn_def _ _ _ _ _ _ _).mp hsol)).2.1
  let u := sphericalMode φ Y
  have hu_cd : ContDiffOn ℝ 1 u (radialInterval R) := contDiffOn_one_sphericalMode hφ Y
  have hu0_I : ContinuousOn u (Icc a b) := hu_cd.continuousOn.mono hI
  have hu1_I : ContinuousOn (deriv u) (Icc a b) :=
    (hu_cd.continuousOn_deriv_of_isOpen (isOpen_radialInterval R) le_rfl).mono hI
  let F : ℝ → ℝ := fun r ↦ -r ^ (N - 1) * (sphereEigenvalue N k * u r / r ^ 2 +
    driftCoeff N p t κ r * deriv u r / r)
  have hF_cont : ContinuousOn F (radialInterval R) := ((continuousOn_id.pow _).neg).mul
    (((continuousOn_const.mul hu_cd.continuousOn).div (continuousOn_id.pow 2)
        fun r hr ↦ pow_ne_zero 2 hr.1.ne').add
      ((((continuousOn_driftCoeff hN hp_lo).mono (radialInterval_subset_Ioi R)).mul
        (hu_cd.continuousOn_deriv_of_isOpen (isOpen_radialInterval R) le_rfl)).div
        continuousOn_id fun r hr ↦ hr.1.ne'))
  let P : ℝ → ℝ := fun r ↦ ∫ s in a..r, F s
  have hP_deriv : ∀ r ∈ Icc a b, HasDerivAt P (F r) r := fun r hr ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hF_cont.mono hI).mono (by
        rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable
      ⟨radialInterval R, (isOpen_radialInterval R).mem_nhds (hI hr),
        hF_cont.aestronglyMeasurable (isOpen_radialInterval R).measurableSet⟩
      (hF_cont.continuousAt ((isOpen_radialInterval R).mem_nhds (hI hr)))
  have hP_cd1 : ContDiffOn ℝ 1 P (Ioo a b) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr ↦ (hP_deriv r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), contDiffOn_zero.mpr ((hF_cont.mono (Ioo_subset_Icc_self.trans
        hI)).congr fun r hr ↦ (hP_deriv r (Ioo_subset_Icc_self hr)).deriv)⟩
  have hdu_ibp : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ r in a..b, deriv ψ r * (r ^ (N - 1) * deriv u r + P r) = 0 := by
    intro ψ hψ hψs
    have hψ1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
    have hψ2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp hψ1).2
    obtain ⟨η, hη_eq⟩ := testFunction_of_radial ha0 hI hY hψ hψs
    have hweak := (solvesNegLaplacianOn_iff_laplacian_test hφ hg_loc).mp
      ((solvesLtOn_def _ _ _ _ _ _ _).mp hsol) η
    simp only [Pi.zero_apply, zero_sub] at hweak
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    have : Nontrivial (Euc N) := inferInstance
    have hL_int : Integrable (fun x ↦ -Δ (η : Euc N → ℝ) x * φ x) volume := by
      have hts : tsupport (fun x ↦ -Δ (η : Euc N → ℝ) x) ⊆ (puncturedDomain N R : Set _) := by
        change tsupport (-Δ (η : Euc N → ℝ)) ⊆ _; rw [tsupport_neg]
        exact (TauCeti.tsupport_laplacian_subset _).trans η.tsupport_subset
      simpa [smul_eq_mul] using TestFunction.integrable_smul (⟨fun x ↦ -Δ (η : _ → ℝ) x,
        (η.contDiff.laplacian (by simp)).neg, η.hasCompactSupport.laplacian.neg, hts⟩ :
          𝓓(puncturedDomain N R, ℝ))
        (hφ.continuousOn.locallyIntegrableOn (puncturedDomain N R).isOpen.measurableSet)
    have hR_int : Integrable (fun x ↦ (η : Euc N → ℝ) x * (-ltDriftTerm N p t κ φ x)) volume := by
      have hg := (toDual ℝ (Euc N)).symm.continuous.comp_continuousOn
        (hφ.continuousOn_fderiv_of_isOpen (puncturedDomain N R).isOpen le_rfl)
      have h1 : ContinuousOn (fun x : Euc N ↦ driftCoeff N p t κ ‖x‖) (puncturedDomain N R) :=
        (continuousOn_driftCoeff hN hp_lo).comp continuous_norm.continuousOn fun x hx ↦
          norm_pos_iff.mpr (mem_puncturedDomain_iff.mp hx).2
      have h2 : ContinuousOn (fun x : Euc N ↦ ⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2) (puncturedDomain N R) :=
        (continuousOn_id.inner hg).div ((continuous_norm.pow 2).continuousOn) fun x hx ↦
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_puncturedDomain_iff.mp hx).2)
      have hcont_drift : ContinuousOn (fun x ↦ -ltDriftTerm N p t κ φ x)
          (puncturedDomain N R : Set _) := (h1.mul h2).neg.congr fun x _ ↦ by
            simp [ltDriftTerm_eq_driftCoeff]
      have hloc : LocallyIntegrableOn (fun x ↦ -ltDriftTerm N p t κ φ x)
          (puncturedDomain N R) volume :=
        hcont_drift.locallyIntegrableOn (puncturedDomain N R).isOpen.measurableSet
      simpa [smul_eq_mul] using η.integrable_smul hloc
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hL_int,
      TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hR_int] at hweak
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hweak
    let eig : ℝ → ℝ := fun r ↦ sphereEigenvalue N k * r ^ (N - 1) * u r / r ^ 2
    let dr : ℝ → ℝ := fun r ↦ -r ^ (N - 1) * (driftCoeff N p t κ r * deriv u r / r)
    have hL_rad (r : ℝ) (hr0 : 0 < r) : r ^ (N - 1) * ∫ θ : UnitS N,
          -Δ (η : Euc N → ℝ) (r • (θ : Euc N)) * φ (r • (θ : Euc N)) ∂sphMeas N =
        (-r ^ (N - 1) * deriv (deriv ψ) r - ((N : ℝ) - 1) * r ^ (N - 2) * deriv ψ r) * u r +
          ψ r * eig r := by
      have hθ (θ : UnitS N) : -Δ (η : Euc N → ℝ) (r • (θ : Euc N)) * φ (r • (θ : Euc N)) =
          (-deriv (deriv ψ) r - ((N : ℝ) - 1) * deriv ψ r / r +
            sphereEigenvalue N k * ψ r / r ^ 2) * (φ (r • (θ : Euc N)) * Y θ) := by
        have hnorm : ‖r • (θ : Euc N)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
        have hne : r • (θ : Euc N) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hunit : (⟨‖r • (θ : Euc N)‖⁻¹ • (r • (θ : Euc N)),
            mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hne)⟩ : UnitS N) = θ := by
          ext; simp [hnorm, inv_smul_smul₀ hr0.ne']
        rw [hη_eq, neg_laplacian_polarHarmonicFun_of_ne isOpen_Ioi
          ((hψ.of_le (by simp) : ContDiff ℝ 2 ψ).contDiffOn) hY hne (by rw [hnorm]; exact hr0),
          hunit, hnorm]; ring
      simp_rw [hθ, integral_const_mul, ← sphericalMode_def]
      have hpow : r ^ (N - 1) = r * r ^ (N - 2) := by
        rw [show N - 1 = (N - 2) + 1 by omega, pow_succ', mul_comm]
      have h1 : r ^ (N - 1) * (((N : ℝ) - 1) * deriv ψ r / r) =
          ((N : ℝ) - 1) * r ^ (N - 2) * deriv ψ r := by rw [hpow]; field_simp [hr0.ne']
      dsimp [eig]; rw [← h1]; ring
    have hR_rad (r : ℝ) (hr0 : 0 < r) : r ^ (N - 1) * ∫ θ : UnitS N,
          (η : Euc N → ℝ) (r • (θ : Euc N)) * (-ltDriftTerm N p t κ φ (r • (θ : Euc N)))
            ∂sphMeas N = ψ r * dr r := by
      by_cases hr_mem : r ∈ Ioo a b
      · have hθ (θ : UnitS N) : (η : Euc N → ℝ) (r • (θ : Euc N)) *
            (-ltDriftTerm N p t κ φ (r • (θ : Euc N))) = (-ψ r * driftCoeff N p t κ r / r) *
            (⟪(θ : Euc N), ∇ φ (r • (θ : Euc N))⟫_ℝ * Y θ) := by
          have hnorm : ‖r • (θ : Euc N)‖ = r := by
            rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
          rw [hη_eq, polarHarmonicFun_smul_sphere ψ Y hr0 θ, ltDriftTerm_eq_driftCoeff, hnorm,
            show ⟪r • (θ : Euc N), ∇ φ (r • (θ : Euc N))⟫_ℝ =
                r * ⟪(θ : Euc N), ∇ φ (r • (θ : Euc N))⟫_ℝ by
              rw [inner_smul_left, RCLike.conj_to_real]]; field_simp [hr0.ne']
        simp_rw [hθ, integral_const_mul,
          ← deriv_sphericalMode hφ Y hr0 (hI ⟨hr_mem.1.le, hr_mem.2.le⟩).2]
        dsimp [dr]; ring
      · simp [hη_eq, polarHarmonicFun_smul_sphere ψ Y hr0,
          image_eq_zero_of_notMem_tsupport fun h ↦ hr_mem (hψs h)]
    have hIoi_Iab (G : ℝ → ℝ) (hG : ∀ r ∈ Ioi (0 : ℝ), r ∉ Ioo a b → G r = 0) :
        ∫ r in Ioi (0 : ℝ), G r = ∫ r in a..b, G r := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioi]; congr 1; ext r
      by_cases hr0 : 0 < r
      · by_cases hmem : r ∈ Ioo a b
        · simp [indicator_of_mem, hr0, hmem.1, hmem.2.le]
        · have hG0 := hG r hr0 hmem; simp [indicator, hG0]
      · simp [indicator_of_notMem, hr0, show r ∉ Ioc a b from fun h ↦ hr0 (ha0.trans h.1)]
    have hψ0 {r} (hr : r ∉ Ioo a b) : ψ r = 0 ∧ deriv ψ r = 0 ∧ deriv (deriv ψ) r = 0 :=
      ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hr (hψs h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hr (hψs (tsupport_deriv_subset ψ h)),
        image_eq_zero_of_notMem_tsupport fun h ↦
          hr (hψs (tsupport_deriv_subset ψ (tsupport_deriv_subset (deriv ψ) h)))⟩
    rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ hL_rad r hr),
      setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ hR_rad r hr),
      hIoi_Iab _ (fun r _ hr ↦ by simp [(hψ0 hr).1, (hψ0 hr).2.1, (hψ0 hr).2.2]),
      hIoi_Iab _ (fun r _ hr ↦ by simp [(hψ0 hr).1])] at hweak
    have hIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
    let v : ℝ → ℝ := fun r ↦ r ^ (N - 1) * deriv ψ r
    let v' : ℝ → ℝ := fun r ↦
      ((N : ℝ) - 1) * r ^ (N - 2) * deriv ψ r + r ^ (N - 1) * deriv (deriv ψ) r
    have hv_der : ∀ r ∈ uIcc a b, HasDerivAt v (v' r) r := fun r _ ↦ by
      have hp := hasDerivAt_pow (N - 1) r
      rw [show (N - 1 : ℕ) - 1 = N - 2 by omega, Nat.cast_sub (by omega), Nat.cast_one] at hp
      exact (hp.mul ((hψ1.differentiable (by simp) r).hasDerivAt)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hibp_v := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun r hr ↦
        ((hu_cd.contDiffAt ((isOpen_radialInterval R).mem_nhds (hI (hIcc ▸ hr)))).differentiableAt
          one_ne_zero).hasDerivAt) hv_der (hu1_I.mono hIcc.subset).intervalIntegrable
      (((continuousOn_const.mul (continuousOn_id.pow _)).mul hψ1.continuous.continuousOn).add
        ((continuousOn_id.pow _).mul hψ2.continuous.continuousOn)).intervalIntegrable
    rw [show v a = 0 from by simp [v, (hψ0 left_notMem_Ioo).2.1], show v b = 0 from by
        simp [v, (hψ0 right_notMem_Ioo).2.1], mul_zero, mul_zero, sub_self, zero_sub] at hibp_v
    have hi_eig : IntervalIntegrable (fun r ↦ ψ r * eig r) volume a b :=
      (hψ.continuous.continuousOn.mul ((((continuousOn_const.mul (continuousOn_id.pow _)).mul
        hu0_I).div (continuousOn_id.pow 2) fun r hr ↦ pow_ne_zero 2
          (ha0.trans_le hr.1).ne').mono hIcc.subset)).intervalIntegrable
    have hi_v : IntervalIntegrable (fun r ↦ (-r ^ (N - 1) * deriv (deriv ψ) r -
        ((N : ℝ) - 1) * r ^ (N - 2) * deriv ψ r) * u r) volume a b :=
      (((((continuousOn_id.pow _).neg).mul hψ2.continuous.continuousOn).sub
        ((continuousOn_const.mul (continuousOn_id.pow _)).mul hψ1.continuous.continuousOn)).mul
        (hu0_I.mono hIcc.subset)).intervalIntegrable
    have hL_eq : ∫ r in a..b, (-r ^ (N - 1) * deriv (deriv ψ) r -
          ((N : ℝ) - 1) * r ^ (N - 2) * deriv ψ r) * u r + ψ r * eig r =
        (∫ r in a..b, deriv ψ r * (r ^ (N - 1) * deriv u r)) + ∫ r in a..b, ψ r * eig r := by
      rw [intervalIntegral.integral_add hi_v hi_eig]; congr 1
      calc ∫ r in a..b, (-r ^ (N - 1) * deriv (deriv ψ) r -
              ((N : ℝ) - 1) * r ^ (N - 2) * deriv ψ r) * u r
          = -∫ r in a..b, u r * v' r := by
            rw [← intervalIntegral.integral_neg]
            exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [v']; ring
        _ = ∫ r in a..b, deriv u r * (r ^ (N - 1) * deriv ψ r) := by rw [hibp_v, neg_neg]
        _ = ∫ r in a..b, deriv ψ r * (r ^ (N - 1) * deriv u r) :=
            intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hL_eq] at hweak
    have hi_drift : IntervalIntegrable (fun r ↦ ψ r * dr r) volume a b :=
      (hψ.continuous.continuousOn.mul ((((continuousOn_id.pow _).neg).mul
        ((((continuousOn_driftCoeff hN hp_lo).mono fun r hr ↦ (hI hr).1).mul hu1_I).div
          continuousOn_id fun r hr ↦ (ha0.trans_le hr.1).ne')).mono hIcc.subset)).intervalIntegrable
    have hmode : ∫ r in a..b, deriv ψ r * (r ^ (N - 1) * deriv u r) = ∫ r in a..b, ψ r * F r := by
      rw [eq_sub_of_add_eq hweak, ← intervalIntegral.integral_sub hi_drift hi_eig]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [F, eig, dr]; ring
    have hibp_P := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun r _ ↦ (hψ.differentiable (by simp) r).hasDerivAt) (fun r hr ↦ hP_deriv r (hIcc ▸ hr))
      (hψ1.continuous.intervalIntegrable a b)
      ((hF_cont.mono hI).mono hIcc.subset).intervalIntegrable
    rw [(hψ0 left_notMem_Ioo).1, (hψ0 right_notMem_Ioo).1,
      zero_mul, zero_mul, sub_self, zero_sub] at hibp_P
    have hint1 : IntervalIntegrable (fun r ↦ deriv ψ r * (r ^ (N - 1) * deriv u r)) volume a b :=
      (hψ1.continuous.continuousOn.mul
        (((continuousOn_id.pow _).mul hu1_I).mono hIcc.subset)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun r ↦ deriv ψ r * P r) volume a b :=
      (hψ1.continuous.continuousOn.mul ((continuousOn_iff_continuous_domRestrict.mpr
        (continuous_iff_continuousAt.mpr fun r ↦ (hP_deriv r r.2).continuousAt.comp
          continuous_subtype_val.continuousAt)).mono hIcc.subset)).intervalIntegrable
    simp_rw [mul_add]; rw [intervalIntegral.integral_add hint1 hint2, hmode, hibp_P]; ring
  have hf_cont : ContinuousOn (fun r ↦ r ^ (N - 1) * deriv u r + P r) (Ioo a b) :=
    ((continuousOn_id.pow _).mul (hu1_I.mono Ioo_subset_Icc_self)).add hP_cd1.continuousOn
  obtain ⟨c, hc⟩ := hf_cont.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero fun ψ hψ hψs ↦ by
    have h := hdu_ibp ψ hψ hψs; rw [intervalIntegral.integral_of_le hab.le] at h
    have hext : ∫ r, deriv ψ r * (r ^ (N - 1) * deriv u r + P r) =
        ∫ r in Ioc a b, deriv ψ r * (r ^ (N - 1) * deriv u r + P r) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_).symm
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦
        hr ⟨(hψs (tsupport_deriv_subset ψ hm)).1, (hψs (tsupport_deriv_subset ψ hm)).2.le⟩]
    rw [← hext] at h; simpa [smul_eq_mul] using h
  have hdu_cd1 : ContDiffOn ℝ 1 (deriv u) (Ioo a b) := by
    have hpow_inv : ContDiffOn ℝ 1 (fun r : ℝ ↦ (r ^ (N - 1))⁻¹) (Ioo a b) :=
      (contDiffOn_id.pow (N - 1)).inv fun r hr ↦ pow_ne_zero _ (ha0.trans hr.1).ne'
    refine (hpow_inv.mul ((contDiffOn_const (c := c)).sub hP_cd1)).congr fun r hr ↦ ?_
    have hrn : r ^ (N - 1) ≠ 0 := pow_ne_zero _ (ha0.trans hr.1).ne'
    field_simp [hrn]; linarith [show r ^ (N - 1) * deriv u r + P r = c from hc hr]
  refine ⟨by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞ω) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨(hu_cd.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hI),
      fun h ↦ False.elim (by cases h), hdu_cd1⟩, fun r hr ↦ ?_⟩
  have hr0 := ha0.trans hr.1; have hrn : r ^ (N - 1) ≠ 0 := pow_ne_zero _ hr0.ne'
  have h1 := (hasDerivAt_const r c).congr_of_eventuallyEq
    ((hc.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr)).trans (Eventually.of_forall fun _ ↦ rfl))
  have h2 : HasDerivAt (fun s ↦ s ^ (N - 1) * deriv u s + P s)
      (((N : ℝ) - 1) * r ^ (N - 2) * deriv u r + r ^ (N - 1) * deriv (deriv u) r + F r) r := by
    have hp := hasDerivAt_pow (N - 1) r
    rw [show (N - 1 : ℕ) - 1 = N - 2 by omega, Nat.cast_sub (by omega), Nat.cast_one] at hp
    exact (hp.mul ((hdu_cd1.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
      one_ne_zero).hasDerivAt).add (hP_deriv r (Ioo_subset_Icc_self hr))
  have hpow : r ^ (N - 1) = r * r ^ (N - 2) := by
    rw [show N - 1 = (N - 2) + 1 by omega, pow_succ', mul_comm]
  have hzero := h1.unique h2; have hr' := hr0.ne'
  have hmul : -r ^ (N - 1) * (-deriv (deriv u) r - ((N : ℝ) - 1) * deriv u r / r +
      sphereEigenvalue N k * u r / r ^ 2 + driftCoeff N p t κ r * deriv u r / r) = 0 := by
    have hcalc : -r ^ (N - 1) * (-deriv (deriv u) r - ((N : ℝ) - 1) * deriv u r / r +
          sphereEigenvalue N k * u r / r ^ 2 + driftCoeff N p t κ r * deriv u r / r) =
        ((N : ℝ) - 1) * r ^ (N - 2) * deriv u r + r ^ (N - 1) * deriv (deriv u) r + F r := by
      dsimp [F]; rw [hpow]; field_simp [hr']; ring
    rw [hcalc, ← hzero]
  exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hrn)

/-- Every `C¹` weak solution of `L_t^κ φ = 0` on `puncturedDomain N R` has `C²` spherical mode
`sphericalMode φ Y` on `{r | 0 < r ∧ ENNReal.ofReal r < R}`. -/
theorem contDiffOn_two_sphericalMode_of_solvesLtOn {N k : ℕ} {p : ℝ} {R t : ℝ≥0∞} {κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hsol : solvesLtOn N p R t κ φ 0)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k) :
    ContDiffOn ℝ 2 (sphericalMode φ Y) {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R} := by
  intro r₀ hr₀
  obtain ⟨a, b, hr₀I, hI⟩ := exists_Ioo_subset_radialInterval hr₀
  exact ((sphericalMode_c2_and_ode_on_Ioo hN hp_lo hsol hY
    (hI ⟨le_rfl, (hr₀I.1.trans hr₀I.2).le⟩).1 (hr₀I.1.trans hr₀I.2) hI).1.contDiffAt
    (isOpen_Ioo.mem_nhds hr₀I)).contDiffWithinAt

/-- Homogeneous radial mode ODE satisfied by `a = sphericalMode φ Y` on
`{r | 0 < r ∧ ENNReal.ofReal r < R}` when `solvesLtOn N p R t κ φ 0`. -/
theorem sphericalMode_ode_of_solvesLtOn {N k : ℕ} {p : ℝ} {R t : ℝ≥0∞} {κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hsol : solvesLtOn N p R t κ φ 0)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < R) :
    -deriv (deriv (sphericalMode φ Y)) r - ((N : ℝ) - 1) * deriv (sphericalMode φ Y) r / r +
      sphereEigenvalue N k * sphericalMode φ Y r / r ^ 2 +
      (if t = ⊤ then 0 else κ * deriv (sphericalMode φ Y) r /
        (betaParam N p * r + t.toReal * r ^ xiParam N p)) = 0 := by
  obtain ⟨a, b, hrI, hI⟩ := exists_Ioo_subset_radialInterval (R := R) ⟨hr0, hrR⟩
  have hode := (sphericalMode_c2_and_ode_on_Ioo hN hp_lo hsol hY
    (hI ⟨le_rfl, (hrI.1.trans hrI.2).le⟩).1 (hrI.1.trans hrI.2) hI).2 r hrI
  by_cases ht : t = ⊤
  · simpa [ht, driftCoeff] using hode
  · simp only [ht, ↓reduceIte, driftCoeff] at hode ⊢
    have hr_xi : r ^ xiParam N p = r * r ^ (xiParam N p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hr0.ne', sub_add_cancel]
    have hden1 : t.toReal * r ^ (xiParam N p - 1) + betaParam N p ≠ 0 := by
      have h1 : 0 ≤ t.toReal * r ^ (xiParam N p - 1) :=
        mul_nonneg (ENNReal.toReal_nonneg (a := t)) (Real.rpow_nonneg hr0.le _)
      linarith [betaParam_pos hN hp_lo]
    have hden2 : betaParam N p + t.toReal * r ^ (xiParam N p - 1) ≠ 0 := by
      rw [add_comm]; exact hden1
    have h1 : κ / (t.toReal * r ^ (xiParam N p - 1) + betaParam N p) *
        deriv (sphericalMode φ Y) r / r =
        κ * deriv (sphericalMode φ Y) r / (betaParam N p * r + t.toReal * r ^ xiParam N p) := by
      rw [hr_xi]; field_simp [hr0.ne', hden1, hden2]; ring
    rwa [h1] at hode

private lemma abs_integral_mul_sphere_le {N : ℕ} {f : UnitS N → ℝ} (Y : C(UnitS N, ℝ)) {B : ℝ}
    (hf : ∀ θ, |f θ| ≤ B) :
    |∫ θ : UnitS N, f θ * Y θ ∂sphMeas N| ≤ (sphMeas N).real univ * (‖Y‖ * B) := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ θ, f θ * Y θ ∂sphMeas N‖ ≤ ∫ _θ, (‖Y‖ * B) ∂sphMeas N :=
        norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun θ ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul (ContinuousMap.norm_coe_le_norm Y θ) (hf θ)
            (abs_nonneg _) (norm_nonneg Y))
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- Weighted derivative bound for `sphericalMode φ Y` from a weighted gradient bound on `φ`. -/
theorem weighted_deriv_sphericalMode_le {N : ℕ} {p M : ℝ} {R : ℝ≥0∞}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 1 φ (puncturedDomain N R))
    (hgrad : ∀ x ∈ puncturedDomain N R, ‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ M)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < R) :
    r ^ (sigmaParam p + 1) * |deriv (sphericalMode φ Y) r| ≤
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real univ * ‖Y‖ * M := by
  have h2 := abs_integral_mul_sphere_le
    (f := fun θ : UnitS N ↦ ⟪(θ : Euc N), ∇ φ (r • (θ : Euc N))⟫_ℝ) Y
    (B := M / r ^ (sigmaParam p + 1)) fun θ ↦ by
      have hnorm : ‖r • (θ : Euc N)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
      have hbd := hgrad _ (smul_sphere_mem_puncturedDomain ⟨hr0, hrR⟩ θ); rw [hnorm] at hbd
      have hcs : |⟪(θ : Euc N), ∇ φ (r • (θ : Euc N))⟫_ℝ| ≤ ‖∇ φ (r • (θ : Euc N))‖ := by
        simpa [norm_eq_of_mem_sphere θ] using
          abs_real_inner_le_norm (θ : Euc N) (∇ φ (r • (θ : Euc N)))
      exact hcs.trans ((le_div_iff₀' (Real.rpow_pos_of_pos hr0 (sigmaParam p + 1))).mpr hbd)
  rw [← deriv_sphericalMode hφ Y hr0 hrR] at h2
  have hpos := (Real.rpow_pos_of_pos hr0 (sigmaParam p + 1)).ne'
  exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr0.le _)).trans_eq (by field_simp [hpos])

/-- Weighted bound for `sphericalMode φ Y` and its derivative from `isWeightedC1ZeroOn`. -/
theorem exists_weighted_sphericalMode_le_of_isWeightedC1ZeroOn {N : ℕ} {p : ℝ} {R : ℝ≥0∞}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : isWeightedC1ZeroOn N p R φ)
    (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) :
    ∃ C ≥ 0, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R →
      r ^ sigmaParam p * |sphericalMode φ Y r| +
        r ^ (sigmaParam p + 1) * |deriv (sphericalMode φ Y) r| ≤ C := by
  obtain ⟨hφ_cd, _, Cφ, hCφ0, hCφ⟩ := (isWeightedC1ZeroOn_def N p R φ).mp hφ
  refine ⟨2 * ((sphMeas N).real univ * ‖Y‖ * Cφ),
    mul_nonneg two_pos.le (mul_nonneg (mul_nonneg measureReal_nonneg (norm_nonneg Y)) hCφ0),
    fun r hr0 hrR ↦ ?_⟩
  have h1 := abs_integral_mul_sphere_le (f := fun θ : UnitS N ↦ φ (r • (θ : Euc N))) Y
    (B := Cφ / r ^ sigmaParam p) fun θ ↦ by
      have hnorm : ‖r • (θ : Euc N)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
      have hbd := hCφ _ (smul_sphere_mem_puncturedDomain ⟨hr0, hrR⟩ θ); rw [hnorm] at hbd
      have h0 : 0 ≤ r ^ (sigmaParam p + 1) * ‖∇ φ (r • (θ : Euc N))‖ :=
        mul_nonneg (Real.rpow_nonneg hr0.le _) (norm_nonneg _)
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hr0 (sigmaParam p))).mpr (by linarith)
  rw [← sphericalMode_def] at h1; have hpos := (Real.rpow_pos_of_pos hr0 (sigmaParam p)).ne'
  have hw1 : r ^ sigmaParam p * |sphericalMode φ Y r| ≤ (sphMeas N).real univ * ‖Y‖ * Cφ :=
    (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)).trans_eq (by field_simp [hpos])
  have hw2 := weighted_deriv_sphericalMode_le (M := Cφ) hφ_cd (fun x hx ↦ by
    have h0 : 0 ≤ ‖x‖ ^ sigmaParam p * |φ x| :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (abs_nonneg _)
    linarith [h0, hCφ x hx]) Y hr0 hrR
  exact (add_le_add hw1 hw2).trans_eq (by ring)

/-- Continuity and boundary vanishing of `sphericalMode φ Y` on `(0, R₀]` when
`R = ENNReal.ofReal R₀` (`0 < R₀`) and `isWeightedC1ZeroOn N p R φ`. -/
theorem continuousOn_sphericalMode_of_isWeightedC1ZeroOn {N : ℕ} {p R₀ : ℝ} {R : ℝ≥0∞}
    (hR₀ : 0 < R₀) (hR : R = ENNReal.ofReal R₀) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : isWeightedC1ZeroOn N p R φ) (Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)) :
    ContinuousOn (sphericalMode φ Y) (Ioc 0 R₀) ∧ sphericalMode φ Y R₀ = 0 := by
  obtain ⟨_, hbdry, _⟩ := (isWeightedC1ZeroOn_def N p R φ).mp hφ
  obtain ⟨hφ_cont, hφ_zero⟩ := hbdry R₀ hR₀ hR
  refine ⟨fun r₀ hr₀ ↦ ?_, ?_⟩
  · let K : Set (ℝ × UnitS N) := Icc (r₀ / 2) R₀ ×ˢ univ
    have hcont_prod : ContinuousOn (fun q : ℝ × UnitS N ↦ φ (q.1 • (q.2 : Euc N)) * Y q.2) K := by
      refine (hφ_cont.comp (continuous_fst.smul
        (continuous_subtype_val.comp continuous_snd)).continuousOn fun q hq ↦ ?_).mul
        (Y.continuous.comp continuous_snd).continuousOn
      have hq1 : 0 < q.1 := by linarith [hr₀.1, hq.1.1]
      have hnorm : ‖q.1 • (q.2 : Euc N)‖ = q.1 := by
        rw [norm_smul, norm_eq_of_mem_sphere q.2, mul_one, Real.norm_of_nonneg hq1.le]
      refine mem_puncturedClosedBall_iff.mpr ⟨hnorm.trans_le hq.1.2, fun h0 ↦ ?_⟩
      have hnz : ‖q.1 • (q.2 : Euc N)‖ = 0 := by simpa using congrArg norm h0
      rw [hnorm] at hnz; exact hq1.ne' hnz
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont_prod
    have hcont_Icc : ContinuousOn (sphericalMode φ Y) (Icc (r₀ / 2) R₀) :=
      continuousOn_of_dominated (bound := fun _ ↦ B)
        (fun r hr ↦ (hcont_prod.comp_continuous (continuous_const.prodMk continuous_id)
          fun θ ↦ ⟨hr, mem_univ θ⟩).aestronglyMeasurable)
        (fun r hr ↦ ae_of_all _ fun θ ↦ hB (r, θ) ⟨hr, mem_univ θ⟩) (integrable_const B)
        (ae_of_all _ fun θ ↦ hcont_prod.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr ↦ ⟨hr, mem_univ θ⟩)
    have hmem : Icc (r₀ / 2) R₀ ∈ 𝓝[Ioc 0 R₀] r₀ := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioo (r₀ / 2) (R₀ + 1), isOpen_Ioo.mem_nhds ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩,
        fun r hr ↦ ⟨hr.1.1.le, hr.2.2⟩⟩
    exact (hcont_Icc r₀ ⟨by linarith [hr₀.1], hr₀.2⟩).mono_left (nhdsWithin_le_iff.mpr hmem)
  · have h0 : ∀ θ : UnitS N, φ (R₀ • (θ : Euc N)) * Y θ = 0 := fun θ ↦ by
      rw [hφ_zero _ (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_of_nonneg hR₀.le]), zero_mul]
    simp [sphericalMode_def, h0]

private lemma abs_sub_le_of_ortho_unit {N : ℕ} {p M : ℝ} {R : ℝ≥0∞} (hp1 : 1 < p)
    {φ : Euc N → ℝ} (hφ : ContDiffOn ℝ 1 φ (puncturedDomain N R))
    (hgrad : ∀ x ∈ puncturedDomain N R, ‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ M)
    {u w : Euc N} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < R) :
    |φ (r • w) - φ (r • u)| ≤ M * Real.sqrt 2 ^ (sigmaParam p + 2) * r ^ (-sigmaParam p) := by
  let γ : ℝ → Euc N := fun s ↦ (1 - s) • u + s • w
  have hwu' : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm, huw]
  have hγ_bounds : ∀ s ∈ Icc (0 : ℝ) 1, 1 / Real.sqrt 2 ≤ ‖γ s‖ ∧ ‖γ s‖ ≤ 1 := fun s hs ↦ by
    have hid : ⟪γ s, γ s⟫_ℝ = (1 - s) ^ 2 + s ^ 2 := by
      dsimp [γ]; simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, hw, huw, hwu']; ring
    rw [real_inner_self_eq_norm_sq] at hid; refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg (γ s)), one_div, ← Real.sqrt_inv (2 : ℝ)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s - 1 / 2), hid])
    · rw [← Real.sqrt_sq (norm_nonneg (γ s)), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2, hid])
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, r • γ s ∈ puncturedDomain N R := fun s hs ↦ by
    have hnorm_pos : 0 < ‖r • γ s‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      exact mul_pos hr0 (lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr two_pos))
        (hγ_bounds s hs).1)
    have hnorm_le : ‖r • γ s‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right hr0.le (hγ_bounds s hs).2
    refine mem_puncturedDomain_iff.mpr ⟨?_, norm_ne_zero_iff.mp hnorm_pos.ne'⟩
    rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal hnorm_le).trans_lt hrR
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ φ (r • γ t))
      ⟪∇ φ (r • γ s), r • (w - u)⟫_ℝ (Icc 0 1) s ∧
      ‖⟪∇ φ (r • γ s), r • (w - u)⟫_ℝ‖ ≤
        M * Real.sqrt 2 ^ (sigmaParam p + 2) * r ^ (-sigmaParam p) :=
    fun s hs ↦ by
      have hdφ := (hφ.differentiableOn one_ne_zero).differentiableAt
        ((puncturedDomain N R).isOpen.mem_nhds (hmem s hs))
      have hgd : HasDerivAt (fun t ↦ φ (r • γ t)) ⟪∇ φ (r • γ s), r • (w - u)⟫_ℝ s := by
        rw [inner_gradient_left]
        exact hdφ.hasFDerivAt.comp_hasDerivAt s ((((hasDerivAt_const s (1 : ℝ)).sub
          (hasDerivAt_id s)).smul_const u |>.add ((hasDerivAt_id s).smul_const w)).congr_deriv
          (by simp; module) |>.const_smul r)
      have hwu : ‖w - u‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg (w - u)), ← real_inner_self_eq_norm_sq, inner_sub_left,
          inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hu, hw, huw, hwu']; norm_num
      have hσ1 : 0 < sigmaParam p + 1 := by
        rw [sigmaParam_add_one_eq hp1.ne']; exact one_div_pos.mpr (sub_pos.mpr hp1)
      have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hnorm_lo : r / Real.sqrt 2 ≤ ‖r • γ s‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hγ_bounds s hs).1 hr0.le
      have hgrad_le : ‖∇ φ (r • γ s)‖ ≤ M / (r / Real.sqrt 2) ^ (sigmaParam p + 1) :=
        (le_div_iff₀' (Real.rpow_pos_of_pos (div_pos hr0 hsqrt2) _)).mpr
          ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_pos hr0 hsqrt2).le hnorm_lo hσ1.le)
            (norm_nonneg _)).trans (hgrad _ (hmem s hs)))
      have hcs : ‖⟪∇ φ (r • γ s), r • (w - u)⟫_ℝ‖ ≤
          M / (r / Real.sqrt 2) ^ (sigmaParam p + 1) * (r * Real.sqrt 2) := by
        rw [Real.norm_eq_abs]
        calc |⟪∇ φ (r • γ s), r • (w - u)⟫_ℝ|
            ≤ ‖∇ φ (r • γ s)‖ * (r * Real.sqrt 2) := (abs_real_inner_le_norm _ _).trans_eq
                (by rw [norm_smul, Real.norm_of_nonneg hr0.le, hwu])
          _ ≤ _ := mul_le_mul_of_nonneg_right hgrad_le (mul_nonneg hr0.le hsqrt2.le)
      have hrpow_id : M / (r / Real.sqrt 2) ^ (sigmaParam p + 1) * (r * Real.sqrt 2) =
          M * Real.sqrt 2 ^ (sigmaParam p + 2) * r ^ (-sigmaParam p) := by
        have hrp := (Real.rpow_pos_of_pos hr0 (sigmaParam p)).ne'
        have hsqp := (Real.rpow_pos_of_pos hsqrt2 (sigmaParam p + 1)).ne'
        have h2 : Real.sqrt 2 ^ (sigmaParam p + 2) =
            Real.sqrt 2 ^ (sigmaParam p + 1) * Real.sqrt 2 := by
          rw [show (sigmaParam p + 2 : ℝ) = (sigmaParam p + 1) + 1 by ring, Real.rpow_add hsqrt2,
            Real.rpow_one]
        have hr1 : r ^ (sigmaParam p + 1) = r ^ sigmaParam p * r := by
          rw [Real.rpow_add hr0, Real.rpow_one]
        rw [Real.div_rpow hr0.le hsqrt2.le, Real.rpow_neg hr0.le, hr1, h2]
        field_simp [hr0.ne', hsqrt2.ne', hrp, hsqp]
      exact ⟨hgd.hasDerivWithinAt, hcs.trans_eq hrpow_id⟩
  simpa [γ, Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hderiv s hs).1) (fun s hs ↦ (hderiv s hs).2)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- For `1 ≤ k` and `3 ≤ N`, a weighted gradient bound alone controls `sphericalMode φ Y` and
its derivative on `{r | 0 < r ∧ ENNReal.ofReal r < R}`. -/
theorem exists_weighted_sphericalMode_le_of_weighted_grad_le {N k : ℕ} {p M : ℝ} {R : ℝ≥0∞}
    (hN : 3 ≤ N) (hp1 : 1 < p) (hk : 1 ≤ k) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (puncturedDomain N R)) (hM : 0 ≤ M)
    (hgrad : ∀ x ∈ puncturedDomain N R, ‖x‖ ^ (sigmaParam p + 1) * ‖∇ φ x‖ ≤ M)
    {Y : C(sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin N) k) :
    ∃ C ≥ 0, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R →
      r ^ sigmaParam p * |sphericalMode φ Y r| +
        r ^ (sigmaParam p + 1) * |deriv (sphericalMode φ Y) r| ≤ C := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (Euc N) := inferInstance
  let C₁ := 2 * M * Real.sqrt 2 ^ (sigmaParam p + 2)
  have hC₁ : 0 ≤ C₁ :=
    mul_nonneg (mul_nonneg two_pos.le hM) (Real.rpow_nonneg (Real.sqrt_nonneg 2) _)
  refine ⟨(sphMeas N).real univ * ‖Y‖ * (C₁ + M),
    mul_nonneg (mul_nonneg measureReal_nonneg (norm_nonneg Y)) (add_nonneg hC₁ hM),
    fun r hr0 hrR ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq (E := Euc N) (by norm_num : (0 : ℝ) ≤ 1)
  have hmode_diff : sphericalMode φ Y r =
      ∫ θ : UnitS N, (φ (r • (θ : Euc N)) - φ (r • u₀)) * Y θ ∂sphMeas N := by
    have hzero : ∫ θ : UnitS N, φ (r • u₀) * Y θ ∂sphMeas N = 0 := by
      rw [integral_const_mul, integral_sphericalHarmonic_eq_zero_of_one_le hk hY, mul_zero]
    have hI1 : Integrable (fun θ : UnitS N ↦ φ (r • (θ : Euc N)) * Y θ) (sphMeas N) :=
      ((hφ.continuousOn.comp_continuous (continuous_subtype_val.const_smul r)
        (smul_sphere_mem_puncturedDomain ⟨hr0, hrR⟩)).mul
        Y.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hI2 : Integrable (fun θ : UnitS N ↦ φ (r • u₀) * Y θ) (sphMeas N) :=
      (Y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
    have hsub := integral_sub hI1 hI2
    rw [← sub_zero (sphericalMode φ Y r), ← hzero, sphericalMode_def, ← hsub]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_); ring
  have hdiff_bound (θ : UnitS N) :
      |φ (r • (θ : Euc N)) - φ (r • u₀)| ≤ C₁ * r ^ (-sigmaParam p) := by
    let S : Submodule ℝ (Euc N) := Submodule.span ℝ ({u₀, (θ : Euc N)} : Set _)
    have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
      classical
      have hfin : Module.finrank ℝ S ≤ ({u₀, (θ : Euc N)} : Finset _).card := by
        simpa using finrank_span_le_card ({u₀, (θ : Euc N)} : Set _)
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin
      exact absurd (hfin.trans Finset.card_le_two) (by omega)
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot ↦ hS_ne_top ((Submodule.orthogonal_eq_bot_iff).mp hbot))
    let θ₁ : Euc N := ‖v‖⁻¹ • v; have hθ₁_norm : ‖θ₁‖ = 1 := norm_smul_inv_norm hv0
    have hθ₁_u₀ : ⟪u₀, θ₁⟫_ℝ = 0 := by
      have h1 : ⟪u₀, v⟫_ℝ = 0 := hvS u₀ (Submodule.subset_span (by simp))
      simp [θ₁, inner_smul_right, h1]
    have hθ₁_θ : ⟪(θ : Euc N), θ₁⟫_ℝ = 0 := by
      have h1 : ⟪(θ : Euc N), v⟫_ℝ = 0 := hvS _ (Submodule.subset_span (by simp))
      simp [θ₁, inner_smul_right, h1]
    calc |φ (r • (θ : Euc N)) - φ (r • u₀)|
        ≤ |φ (r • (θ : Euc N)) - φ (r • θ₁)| + |φ (r • θ₁) - φ (r • u₀)| := abs_sub_le _ _ _
      _ ≤ M * Real.sqrt 2 ^ (sigmaParam p + 2) * r ^ (-sigmaParam p) +
          M * Real.sqrt 2 ^ (sigmaParam p + 2) * r ^ (-sigmaParam p) :=
          add_le_add (abs_sub_le_of_ortho_unit hp1 hφ hgrad hθ₁_norm (norm_eq_of_mem_sphere θ)
              (by rw [real_inner_comm]; exact hθ₁_θ) hr0 hrR)
            (abs_sub_le_of_ortho_unit hp1 hφ hgrad hu₀ hθ₁_norm hθ₁_u₀ hr0 hrR)
      _ = C₁ * r ^ (-sigmaParam p) := by dsimp [C₁]; ring
  have h1 := abs_integral_mul_sphere_le
    (f := fun θ : UnitS N ↦ φ (r • (θ : Euc N)) - φ (r • u₀)) Y
    (B := C₁ * r ^ (-sigmaParam p)) hdiff_bound
  rw [← hmode_diff] at h1
  have hw1 : r ^ sigmaParam p * |sphericalMode φ Y r| ≤ (sphMeas N).real univ * ‖Y‖ * C₁ :=
    (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)).trans_eq (by
      calc r ^ sigmaParam p * ((sphMeas N).real univ * (‖Y‖ * (C₁ * r ^ (-sigmaParam p))))
          = (sphMeas N).real univ * ‖Y‖ * C₁ * (r ^ sigmaParam p * r ^ (-sigmaParam p)) := by ring
        _ = (sphMeas N).real univ * ‖Y‖ * C₁ := by
            rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, mul_one])
  have hw2 := weighted_deriv_sphericalMode_le hφ hgrad Y hr0 hrR
  exact (add_le_add hw1 hw2).trans_eq (by ring)


end Papers.arxiv_2503_09818
