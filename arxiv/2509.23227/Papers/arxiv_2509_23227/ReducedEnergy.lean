module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23227.AppendixAB
public import Papers.arxiv_2509_23227.AppendixC
public import Papers.arxiv_2509_23227.AppendixD
public import Papers.arxiv_2509_23227.CanonicalProfiles
public import Papers.arxiv_2509_23227.CriticalPoints
public import Papers.arxiv_2509_23227.SphereZonal
public import Papers.arxiv_2509_23227.SuperquadraticAnalysis
public import Papers.arxiv_2509_23227.UniformStability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# One-Dimensional Reduced Energy Functional on $[0, 1)$

This module defines the pole-independent reduced energy $s \mapsto E[\rho_*(\cdot; s, x_0)]$ on
$[0, 1)$, proves its continuity on $[0, 1)$, blowup to $+\infty$ as $s \to 1^-$, exact derivative
$\frac{\mathrm{d}}{\mathrm{d}s} E_{\mathrm{red}}(s) = s(\kappa_{\mathrm{eff}}(s) - \kappa)$ on
$(0, 1)$ via the Bregman convexity inequality, and the resulting existence and characterization of
global energy minimizers of the diffusion-aggregation free energy on
$\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_23227.defaultPole`: canonical north pole $e_0 \in \mathbb{S}^d$.
* `Papers.arxiv_2509_23227.reducedEnergy`: reduced energy
  $E_{\mathrm{red}}(s) = E[\rho_*(\cdot; s, e_0)]$.
* `Papers.arxiv_2509_23227.freeEnergy_canonicalProfile_eq_reducedEnergy`: rotational
  pole-independence of `freeEnergy` on `canonicalProfile`.
* `Papers.arxiv_2509_23227.continuousOn_reducedEnergy`: continuity of `reducedEnergy` on $[0, 1)$.
* `Papers.arxiv_2509_23227.tendsto_reducedEnergy_nhdsLT_one`: coercivity
  $\lim_{s \to 1^-} E_{\mathrm{red}}(s) = +\infty$.
* `Papers.arxiv_2509_23227.hasDerivAt_reducedEnergy`: envelope derivative
  $E_{\mathrm{red}}'(s) = s(\kappa_{\mathrm{eff}}(s) - \kappa)$ on $(0, 1)$.
* `Papers.arxiv_2509_23227.exists_reducedEnergy_globalMin`,
  `Papers.arxiv_2509_23227.isGlobalMinimizer_iff_reducedEnergy_min`,
  `Papers.arxiv_2509_23227.exists_isGlobalMinimizer`,
  `Papers.arxiv_2509_23227.isGlobalMinimizer_iff_min_among_equilibria`,
  `Papers.arxiv_2509_23227.isMeasureGlobalMinimizer_iff_exists_density`.

## Source correspondence

* `arXiv:2509.23227`, `main.tex`:
  - Provides the rigorous existence and reduction of global energy minimizers on
    $\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$ to equilibrium energy comparison used across
    Theorems `\ref{thm:gminimizers}`, `\ref{thm:gminimizers-m2}`, and `\ref{thm:gminimizers-mg2}`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_23227

/-! ### Canonical pole and reduced energy definition -/

/-- Canonical reference pole $e_0 = (1, 0, \dots, 0) \in \mathbb{S}^d$. -/
noncomputable def defaultPole (d : ℕ) : UnitSphere d :=
  ⟨EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

/-- Definitional unfolding of `defaultPole`. -/
theorem defaultPole_def (d : ℕ) :
    (defaultPole d : AmbientSpace d) = EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ (1 : ℝ) := by
  rfl

/-- One-dimensional reduced energy $E_{\mathrm{red}}(d, m, \kappa, s) = E[\rho_*(\cdot; s, e_0)]$.
-/
noncomputable def reducedEnergy (d : ℕ) (m κ s : ℝ) : ℝ :=
  freeEnergy d m κ (canonicalProfile d m s (defaultPole d))

/-- Definitional unfolding of `reducedEnergy`. -/
theorem reducedEnergy_def (d : ℕ) (m κ s : ℝ) :
    reducedEnergy d m κ s = freeEnergy d m κ (canonicalProfile d m s (defaultPole d)) := by
  rfl

private lemma isFiniteMeasure_sphereMeasure (d : ℕ) : IsFiniteMeasure (sphereMeasure d) :=
  ⟨by rw [sphereMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Rotational invariance of `freeEnergy` under orthogonal transformations of $\mathbb{S}^d$. -/
theorem freeEnergy_comp_unitSphereEquiv {d : ℕ} (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d)
    (m κ : ℝ) (ρ : UnitSphere d → ℝ) :
    freeEnergy d m κ (fun x ↦ ρ (R.unitSphereEquiv x)) = freeEnergy d m κ ρ := by
  have : IsFiniteMeasure (sphereMeasure d) := isFiniteMeasure_sphereMeasure d
  rw [freeEnergy_def, freeEnergy_def]
  have h1 : (∫ x, (ρ (R.unitSphereEquiv x)) ^ m ∂sphereMeasure d) =
      ∫ x, ρ x ^ m ∂sphereMeasure d :=
    integral_comp_unitSphereEquiv R (fun x ↦ ρ x ^ m)
  have hme : MeasurableEmbedding R.unitSphereEquiv := by
    have hfun : (R.unitSphereEquiv : UnitSphere d → UnitSphere d) =
        R.unitSphereIsometryEquiv.toHomeomorph := by ext1 x; apply Subtype.ext; simp
    rw [hfun]; exact R.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
  have hmp : MeasurePreserving R.unitSphereEquiv (sphereMeasure d) (sphereMeasure d) :=
    ⟨hme.measurable, map_unitSphereEquiv_sphereMeasure R⟩
  have h2 : (∫ p : UnitSphere d × UnitSphere d,
        ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 *
          ρ (R.unitSphereEquiv p.1) * ρ (R.unitSphereEquiv p.2)
        ∂(sphereMeasure d).prod (sphereMeasure d)) =
      ∫ p : UnitSphere d × UnitSphere d,
        ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 * ρ p.1 * ρ p.2
        ∂(sphereMeasure d).prod (sphereMeasure d) := by
    have hcongr : (fun p : UnitSphere d × UnitSphere d ↦
          ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ ^ 2 *
            ρ (R.unitSphereEquiv p.1) * ρ (R.unitSphereEquiv p.2)) =
        fun p ↦ (fun q : UnitSphere d × UnitSphere d ↦
          ‖(q.1 : AmbientSpace d) - (q.2 : AmbientSpace d)‖ ^ 2 * ρ q.1 * ρ q.2)
          (Prod.map R.unitSphereEquiv R.unitSphereEquiv p) := by
      ext p
      dsimp only [Prod.map]
      have hsub : ‖(p.1 : AmbientSpace d) - (p.2 : AmbientSpace d)‖ =
          ‖(R.unitSphereEquiv p.1 : AmbientSpace d) - (R.unitSphereEquiv p.2 : AmbientSpace d)‖ :=
        by
        rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
          LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← map_sub, R.norm_map]
      rw [hsub]
    rw [hcongr]
    exact (hmp.prod hmp).integral_comp (hme.prodMap hme)
      (fun q : UnitSphere d × UnitSphere d ↦
        ‖(q.1 : AmbientSpace d) - (q.2 : AmbientSpace d)‖ ^ 2 * ρ q.1 * ρ q.2)
  rw [h1, h2]

/-- Pole independence of `freeEnergy` on `canonicalProfile d m s x₀`. -/
theorem freeEnergy_canonicalProfile_eq_reducedEnergy {d : ℕ} (m κ s : ℝ) (x₀ : UnitSphere d) :
    freeEnergy d m κ (canonicalProfile d m s x₀) = reducedEnergy d m κ s := by
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_apply_eq x₀ (defaultPole d)
  have hcomp : canonicalProfile d m s x₀ =
      fun x ↦ canonicalProfile d m s (defaultPole d) (R.unitSphereEquiv x) := by
    ext x
    simp only [canonicalProfile_apply, kktProfile_apply, real_inner_smul_left]
    have hinner : ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ =
        ⟪(defaultPole d : AmbientSpace d), (R.unitSphereEquiv x : AmbientSpace d)⟫ := by
      rw [← hR, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometryEquiv.coe_unitSphereEquiv_apply, R.inner_map_map]
    rw [hinner]
  rw [hcomp, freeEnergy_comp_unitSphereEquiv, reducedEnergy_def]

/-- Value of `reducedEnergy` at $s = 0$: it equals $E[\rho_{\mathrm{uni}}]$. -/
@[simp]
theorem reducedEnergy_zero {d : ℕ} {m κ : ℝ} (hm : 1 < m) :
    reducedEnergy d m κ 0 = freeEnergy d m κ (uniformDensity d) := by
  rw [reducedEnergy_def, canonicalProfile_zero hm]

/-- Dependence of `reducedEnergy` on the interaction parameter $\kappa$. -/
theorem reducedEnergy_eq_add_sub {d : ℕ} (hd : 1 ≤ d) {m κ₁ κ₂ s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    reducedEnergy d m κ₂ s = reducedEnergy d m κ₁ s + ((κ₂ - κ₁) / 2) * (1 - s ^ 2) := by
  have hprob := isProbDensity_canonicalProfile hd hm hs (defaultPole d)
  have hcm := centerOfMass_canonicalProfile hd hm hs (defaultPole d)
  have hnorm : ‖centerOfMass d (canonicalProfile d m s (defaultPole d))‖ = s := by
    rw [hcm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
      norm_eq_of_mem_sphere (defaultPole d), mul_one]
  rw [reducedEnergy_def, reducedEnergy_def, freeEnergy_eq_entropy_sub_centerOfMass_sq hprob,
    freeEnergy_eq_entropy_sub_centerOfMass_sq hprob, hnorm]
  ring

/-- Explicit formula for `reducedEnergy` on the full-support regime $s \in (0, s_*]$. -/
theorem reducedEnergy_of_mem_Ioc {d : ℕ} (hd : 1 ≤ d) {m κ s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ioc (0 : ℝ) (criticalS d m)) :
    reducedEnergy d m κ s =
      (κ / 2) * (1 - s ^ 2) + (effectiveKappa d m s / 2) * s ^ 2 -
        fsG1 d m (fsEtaOfS d m s) * fsG2 d m (fsEtaOfS d m s) := by
  have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans_lt (criticalS_mem_Ioo hm).2⟩
  have hκe : 0 < effectiveKappa d m s := effectiveKappa_pos hd hm hs_Ico.2
  have hη : fsEtaOfS d m s ≤ -1 := fsEtaOfS_le_neg_one hm hs
  have hH : transitionH d m (fsEtaOfS d m s) = (effectiveKappa d m s)⁻¹ := by
    rw [effectiveKappa_of_mem_Ioc hs, inv_inv]
  have hE : reducedEnergy d m (effectiveKappa d m s) s =
      effectiveKappa d m s / 2 - fsG1 d m (fsEtaOfS d m s) * fsG2 d m (fsEtaOfS d m s) := by
    rw [reducedEnergy_def, canonicalProfile_eq_fsProfile hd hm hs (defaultPole d),
      canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs.1),
      ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
    have hfe := freeEnergy_fsProfile_eq hd hm hκe hη hH (defaultPole d)
    rwa [fsCenterRatio_fsEtaOfS hm hs] at hfe
  rw [reducedEnergy_eq_add_sub hd hm hs_Ico (κ₁ := effectiveKappa d m s) (κ₂ := κ), hE]
  ring

/-- Explicit formula for `reducedEnergy` on the cap-supported regime $s \in [s_*, 1)$. -/
theorem reducedEnergy_of_mem_Ico {d : ℕ} (hd : 1 ≤ d) {m κ s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico (criticalS d m) 1) :
    reducedEnergy d m κ s =
      (κ / 2) * (1 - s ^ 2) + (effectiveKappa d m s / 2) * s ^ 2 -
        csG1 d m (csPhiOfS d m s) * csG2 d m (csPhiOfS d m s) := by
  have hsc := criticalS_mem_Ioo (d := d) hm
  have hs0 : 0 < s := hsc.1.trans_le hs.1
  have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs0.le, hs.2⟩
  have hκe : 0 < effectiveKappa d m s := effectiveKappa_pos hd hm hs.2
  have hφ : csPhiOfS d m s ∈ Ioc 0 Real.pi := csPhiOfS_mem_Ioc hd hm hs
  have hF : transitionF d m (csPhiOfS d m s) = (effectiveKappa d m s)⁻¹ := by
    rw [effectiveKappa_of_mem_Ico hd hm hs, inv_inv]
  have hE : reducedEnergy d m (effectiveKappa d m s) s =
      effectiveKappa d m s / 2 - csG1 d m (csPhiOfS d m s) * csG2 d m (csPhiOfS d m s) := by
    rw [reducedEnergy_def, canonicalProfile_eq_csProfile hd hm hs (defaultPole d)]
    have hlam : canonicalLambda d m s =
        -effectiveKappa d m s * s * Real.cos (csPhiOfS d m s) := by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hsc.1),
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, fsEtaOfS_criticalS hm,
          csPhiOfS_criticalS hd hm, Real.cos_pi]
      · rw [canonicalLambda_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs0),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)]
    rw [hlam]
    have hfe := freeEnergy_csProfile_eq hd hm hκe hφ hF (defaultPole d)
    rwa [csCenterRatio_csPhiOfS hd hm hs] at hfe
  rw [reducedEnergy_eq_add_sub hd hm hs_Ico (κ₁ := effectiveKappa d m s) (κ₂ := κ), hE]
  ring

/-! ### Continuity and coercivity of the reduced energy -/

/-- Continuity of `reducedEnergy d m κ` on $[0, 1)$ for $d \ge 1$ and $m > 1$. -/
theorem continuousOn_reducedEnergy {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m) :
    ContinuousOn (reducedEnergy d m κ) (Ico 0 1) := by
  have hsc := criticalS_mem_Ioo (d := d) hm
  have hc_eff := continuousOn_effectiveKappa hd hm
  have hc_fs : ContinuousOn (reducedEnergy d m κ) (Ioc 0 (criticalS d m)) := by
    refine ContinuousOn.congr ?_ (fun s hs ↦ reducedEnergy_of_mem_Ioc hd hm hs)
    have hsub : Ioc (0 : ℝ) (criticalS d m) ⊆ Ico 0 1 :=
      fun _ hx ↦ ⟨hx.1.le, hx.2.trans_lt hsc.2⟩
    refine (((continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2))).add
      (((hc_eff.mono hsub).div_const 2).mul (continuousOn_pow 2))).sub ?_)
    exact (continuousOn_fsG1_mul_fsG2 hm).comp (continuousOn_fsEtaOfS hm)
      fun _ hs ↦ fsEtaOfS_le_neg_one hm hs
  have hc_cs : ContinuousOn (reducedEnergy d m κ) (Ico (criticalS d m) 1) := by
    refine ContinuousOn.congr ?_ (fun s hs ↦ reducedEnergy_of_mem_Ico hd hm hs)
    have hsub : Ico (criticalS d m) 1 ⊆ Ico 0 1 :=
      fun _ hx ↦ ⟨hsc.1.le.trans hx.1, hx.2⟩
    refine (((continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2))).add
      (((hc_eff.mono hsub).div_const 2).mul (continuousOn_pow 2))).sub ?_)
    exact (continuousOn_csG1_mul_csG2 hd hm).comp (continuousOn_csPhiOfS hd hm)
      fun _ hs ↦ csPhiOfS_mem_Ioc hd hm hs
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hright : Tendsto (reducedEnergy d m κ) (𝓝[>] 0) (𝓝 (reducedEnergy d m κ 0)) := by
      rw [reducedEnergy_zero hm, freeEnergy_uniformDensity]
      have h1 : Tendsto (fun x : ℝ ↦ (κ / 2) * (1 - x ^ 2)) (𝓝[>] 0) (𝓝 (κ / 2)) := by
        have hc : Continuous (fun x : ℝ ↦ (κ / 2) * (1 - x ^ 2)) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun x : ℝ ↦ (effectiveKappa d m x / 2) * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have heff0 : Tendsto (effectiveKappa d m) (𝓝[>] 0) (𝓝 (kappa1 d m)) := by
          have h := (hc_eff 0 ⟨le_rfl, zero_lt_one⟩).mono Ioo_subset_Ico_self
          rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT zero_lt_one, effectiveKappa_zero] at h
        have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using (heff0.div_const 2).mul hsq
      have h3 : Tendsto (fun x : ℝ ↦ fsG1 d m (fsEtaOfS d m x) * fsG2 d m (fsEtaOfS d m x))
          (𝓝[>] 0) (𝓝 (-1 / ((m - 1) * TauCeti.roundSphereVolume d ^ (m - 1)))) :=
        (tendsto_fsG1_mul_fsG2_atBot hd hm).comp (tendsto_fsEtaOfS_nhdsGT_zero (d := d) hm)
      have hsum := (h1.add h2).sub h3
      rw [show κ / 2 + 0 - -1 / ((m - 1) * TauCeti.roundSphereVolume d ^ (m - 1)) =
        (1 / (m - 1)) * (1 / TauCeti.roundSphereVolume d ^ (m - 1)) + κ / 2 by
        rw [add_zero, neg_div, sub_neg_eq_add, one_div_mul_one_div, add_comm]] at hsum
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hsc.1] with x hx
      exact (reducedEnergy_of_mem_Ioc hd hm ⟨hx.1, hx.2.le⟩).symm
    have hci : ContinuousWithinAt (reducedEnergy d m κ) (Ici 0) 0 :=
      continuousWithinAt_Ioi_iff_Ici.mp hright
    exact hci.mono Ico_subset_Ici_self
  · rcases lt_trichotomy s (criticalS d m) with hlt | rfl | hgt
    · exact ((hc_fs.mono Ioo_subset_Ioc_self).continuousAt
        (Ioo_mem_nhds hs0 hlt)).continuousWithinAt
    · have hcont_at : ContinuousAt (reducedEnergy d m κ) (criticalS d m) := by
        rw [continuousAt_iff_continuous_left'_right']
        refine ⟨?_, ?_⟩
        · have h := (hc_fs (criticalS d m) ⟨hsc.1, le_rfl⟩).mono Ioo_subset_Ioc_self
          rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hsc.1] at h
        · have h := (hc_cs (criticalS d m) ⟨le_rfl, hsc.2⟩).mono Ioo_subset_Ico_self
          rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hsc.2] at h
      exact hcont_at.continuousWithinAt
    · exact ((hc_cs.mono Ioo_subset_Ico_self).continuousAt
        (Ioo_mem_nhds hgt hs.2)).continuousWithinAt

private lemma reducedEnergy_ge_cap_rpow {d : ℕ} (hd : 1 ≤ d) {m κ s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ioo (criticalS d m) 1) :
    (1 / (m - 1)) * ((d : ℝ) * Metric.unitBallVolume d * csPhiOfS d m s) ^ (-(m - 1)) - |κ| / 2 ≤
      reducedEnergy d m κ s := by
  have : IsFiniteMeasure (sphereMeasure d) := isFiniteMeasure_sphereMeasure d
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hsc := criticalS_mem_Ioo (d := d) hm
  have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨(hsc.1.trans hs.1).le, hs.2⟩
  set x₀ := defaultPole d
  set ρ := canonicalProfile d m s x₀
  set φ := csPhiOfS d m s
  have hφ : φ ∈ Ioo 0 Real.pi := csPhiOfS_mem_Ioo hd hm hs
  have hφ_Icc : φ ∈ Icc 0 Real.pi := ⟨hφ.1.le, hφ.2.le⟩
  set C : Set (UnitSphere d) := Metric.closedSphericalCap (x₀ : AmbientSpace d) (Real.cos φ)
  have hC_meas : MeasurableSet C := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hprob := isProbDensity_canonicalProfile hd hm hs_Ico x₀
  have hρm := integrable_rpow_canonicalProfile hm s x₀
  have hcm := centerOfMass_canonicalProfile hd hm hs_Ico x₀
  rcases isProbDensity_iff.mp hprob with ⟨hρ_int, hρ_nn, hρ_mass⟩
  have hzero_out : ∀ x ∉ C, ρ x = 0 := by
    intro x hx
    have hgt : φ < colatitude x₀ x :=
      lt_of_not_ge fun hle ↦ hx ((colatitude_le_iff_mem_closedSphericalCap x₀ x hφ_Icc).mp hle)
    have hks : 0 < effectiveKappa d m s * s :=
      mul_pos (effectiveKappa_pos hd hm hs.2) (hsc.1.trans hs.1)
    have hcs := canonicalProfile_eq_csProfile hd hm ⟨hs.1.le, hs.2⟩ x₀
    have hlam : canonicalLambda d m s = -effectiveKappa d m s * s * Real.cos φ := by
      rw [canonicalLambda_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (hsc.1.trans hs.1)),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs.1)]
    have hdiv : -canonicalLambda d m s / (effectiveKappa d m s * s) = Real.cos φ := by
      rw [hlam, show -(-effectiveKappa d m s * s * Real.cos φ) =
        (effectiveKappa d m s * s) * Real.cos φ by ring, mul_div_cancel_left₀ _ hks.ne']
    have harc : Real.arccos (-canonicalLambda d m s / (effectiveKappa d m s * s)) = φ := by
      rw [hdiv, Real.arccos_cos hφ.1.le hφ.2.le]
    change canonicalProfile d m s x₀ x = 0
    rw [hcs, csProfile_apply, harc, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_le_of_gt hgt))]
  have hint_C : ∫ x in C, ρ x ∂sphereMeasure d = 1 := by
    calc ∫ x in C, ρ x ∂sphereMeasure d
        = ∫ x, C.indicator ρ x ∂sphereMeasure d := (integral_indicator hC_meas).symm
      _ = ∫ x, ρ x ∂sphereMeasure d := integral_congr_ae (ae_of_all _ fun x ↦ by
            by_cases hx : x ∈ C
            · exact indicator_of_mem hx ρ
            · rw [indicator_of_notMem hx, hzero_out x hx])
      _ = 1 := hρ_mass
  have hint_Cm : ∫ x in C, ρ x ^ m ∂sphereMeasure d = ∫ x, ρ x ^ m ∂sphereMeasure d := by
    rw [← integral_indicator hC_meas]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ C
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]; dsimp only; rw [hzero_out x hx, Real.zero_rpow (by linarith)]
  set V : ℝ := (sphereMeasure d).real C
  have hV_eq : V = (d : ℝ) * Metric.unitBallVolume d * ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ (d - 1) :=
    sphereMeasure_real_closedSphericalCap hd x₀ hφ_Icc
  have hW_pos : 0 < (d : ℝ) * Metric.unitBallVolume d :=
    mul_pos (Nat.cast_pos.mpr hd) (Metric.unitBallVolume_pos d)
  have hsin_pos : 0 < ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ (d - 1) := by
    refine intervalIntegral.integral_pos hφ.1 (Continuous.continuousOn (by fun_prop))
      (fun θ hθ ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.trans hφ.2.le)) _)
      ⟨φ / 2, ⟨by linarith [hφ.1], by linarith [hφ.1]⟩,
        pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.1, hφ.2])) _⟩
  have hsin_le : (∫ θ in (0 : ℝ)..φ, Real.sin θ ^ (d - 1)) ≤ φ := by
    calc ∫ θ in (0 : ℝ)..φ, Real.sin θ ^ (d - 1)
        ≤ ∫ _ in (0 : ℝ)..φ, (1 : ℝ) := intervalIntegral.integral_mono_on hφ.1.le
          (Continuous.intervalIntegrable (by fun_prop) 0 φ) intervalIntegrable_const
          (fun θ hθ ↦ pow_le_one₀
            (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hφ.2.le)) (Real.sin_le_one θ))
      _ = φ := by simp
  have hV_pos : 0 < V := by rw [hV_eq]; exact mul_pos hW_pos hsin_pos
  have hV_le : V ≤ (d : ℝ) * Metric.unitBallVolume d * φ := by
    rw [hV_eq]; exact mul_le_mul_of_nonneg_left hsin_le hW_pos.le
  set b : ℝ := V⁻¹
  have hb_pos : 0 < b := inv_pos.mpr hV_pos
  have hconv_int : b ^ m * V + m * b ^ (m - 1) * (1 - b * V) ≤
      ∫ x in C, ρ x ^ m ∂sphereMeasure d := by
    have hpt : ∀ᵐ x ∂((sphereMeasure d).restrict C),
        b ^ m + m * b ^ (m - 1) * (ρ x - b) ≤ ρ x ^ m := by
      filter_upwards [ae_restrict_of_ae hρ_nn] with x hx
      linarith [rpow_sub_ge_mul_sub hm hx hb_pos.le]
    have hconst_bm : IntegrableOn (fun _ : UnitSphere d ↦ b ^ m) C (sphereMeasure d) :=
      integrableOn_const (hs := (measure_lt_top _ _).ne)
    have hconst_b : IntegrableOn (fun _ : UnitSphere d ↦ b) C (sphereMeasure d) :=
      integrableOn_const (hs := (measure_lt_top _ _).ne)
    have hlin_int : IntegrableOn (fun x : UnitSphere d ↦ m * b ^ (m - 1) * (ρ x - b)) C
        (sphereMeasure d) := (hρ_int.integrableOn.sub hconst_b).const_mul (m * b ^ (m - 1))
    have hmono := integral_mono_ae (hconst_bm.add hlin_int) hρm.integrableOn hpt
    have heval : ∫ x in C, (b ^ m + m * b ^ (m - 1) * (ρ x - b)) ∂sphereMeasure d =
        b ^ m * V + m * b ^ (m - 1) * (1 - b * V) := by
      rw [integral_add hconst_bm hlin_int, setIntegral_const, smul_eq_mul, mul_comm V (b ^ m),
        integral_const_mul, integral_sub hρ_int.integrableOn hconst_b, hint_C, setIntegral_const,
        smul_eq_mul, mul_comm V b]
    exact heval.symm.le.trans (by simpa only [Pi.add_apply] using hmono)
  have hent_ge : V ^ (-(m - 1)) ≤ ∫ x, ρ x ^ m ∂sphereMeasure d := by
    rw [← hint_Cm]
    have hbV : b * V = 1 := inv_mul_cancel₀ hV_pos.ne'
    have hbmV : b ^ m * V = V ^ (-(m - 1)) := by
      rw [show b = V⁻¹ from rfl, Real.inv_rpow hV_pos.le, ← Real.rpow_neg hV_pos.le]
      conv_rhs => rw [show -(m - 1) = -m + 1 by ring]
      rw [Real.rpow_add hV_pos, Real.rpow_one]
    rw [hbV, sub_self, mul_zero, add_zero, hbmV] at hconv_int
    exact hconv_int
  have hrpow_le : ((d : ℝ) * Metric.unitBallVolume d * φ) ^ (-(m - 1)) ≤ V ^ (-(m - 1)) := by
    rw [Real.rpow_neg (mul_pos hW_pos hφ.1).le, Real.rpow_neg hV_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hV_pos _)
      (Real.rpow_le_rpow hV_pos.le hV_le hm1.le)
  have hnorm : ‖centerOfMass d ρ‖ = s := by
    rw [hcm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_Ico.1,
      norm_eq_of_mem_sphere x₀, mul_one]
  have hint_bd : -( |κ| / 2 ) ≤ -(κ / 2) * s ^ 2 + κ / 2 := by
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs_Ico.1, hs_Ico.2]
    have h1s_le : 1 - s ^ 2 ≤ 1 := by nlinarith [hs_Ico.1]
    have habs : -|κ| ≤ κ := neg_abs_le κ
    nlinarith [abs_nonneg κ]
  rw [reducedEnergy_def, freeEnergy_eq_entropy_sub_centerOfMass_sq hprob, hnorm]
  have hent_scaled := mul_le_mul_of_nonneg_left (hrpow_le.trans hent_ge) (one_div_nonneg.mpr hm1.le)
  linarith

/-- Coercivity of `reducedEnergy`: $\lim_{s \to 1^-} E_{\mathrm{red}}(d, m, \kappa, s) = +\infty$
for all $d \ge 1$, $m > 1$, and $\kappa \in \mathbb{R}$. -/
theorem tendsto_reducedEnergy_nhdsLT_one {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m) :
    Tendsto (reducedEnergy d m κ) (𝓝[<] 1) atTop := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hW_pos : 0 < (d : ℝ) * Metric.unitBallVolume d :=
    mul_pos (Nat.cast_pos.mpr hd) (Metric.unitBallVolume_pos d)
  have hφ0 : Tendsto (fun s ↦ (d : ℝ) * Metric.unitBallVolume d * csPhiOfS d m s)
      (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_csPhiOfS_nhdsLT_one hd hm).const_mul _) <| by
        filter_upwards [Ioo_mem_nhdsLT (criticalS_mem_Ioo hm).2] with s hs
        exact mul_pos hW_pos (csPhiOfS_mem_Ioo hd hm hs).1
  have hrpow_top : Tendsto
      (fun s ↦ ((d : ℝ) * Metric.unitBallVolume d * csPhiOfS d m s) ^ (-(m - 1)))
      (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun u : ℝ ↦ u ^ (m - 1)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [Real.zero_rpow hm1.ne'] using
          ((Real.continuous_rpow_const hm1.le).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦
          Real.rpow_pos_of_pos hu _)
    have h2 := (tendsto_inv_nhdsGT_zero.comp h1).comp hφ0
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (criticalS_mem_Ioo hm).2] with s hs
    exact (Real.rpow_neg (mul_pos hW_pos (csPhiOfS_mem_Ioo hd hm hs).1).le (m - 1)).symm
  have hlow : Tendsto (fun s ↦
      (1 / (m - 1)) * ((d : ℝ) * Metric.unitBallVolume d * csPhiOfS d m s) ^ (-(m - 1)) -
        |κ| / 2) (𝓝[<] 1) atTop :=
    (hrpow_top.const_mul_atTop (one_div_pos.mpr hm1)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsLT (criticalS_mem_Ioo hm).2] with s hs
  exact reducedEnergy_ge_cap_rpow hd hm hs

/-! ### Bregman subgradient and envelope derivative of `reducedEnergy` -/

private lemma entropy_sub_ge_effectiveKappa_mul {d : ℕ} (hd : 1 ≤ d) {m s t : ℝ} (hm : 1 < m)
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    effectiveKappa d m s * s * (t - s) ≤
      reducedEnergy d m 0 t - reducedEnergy d m 0 s := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm_pos : 0 < 1 / (m - 1) := one_div_pos.mpr hm1
  set x₀ := defaultPole d
  set ρs := canonicalProfile d m s x₀
  set ρt := canonicalProfile d m t x₀
  set lam := canonicalLambda d m s
  set v : AmbientSpace d := (effectiveKappa d m s * s) • (x₀ : AmbientSpace d)
  have hρs_prob := isProbDensity_canonicalProfile hd hm hs x₀
  have hρt_prob := isProbDensity_canonicalProfile hd hm ht x₀
  have hρs_m := integrable_rpow_canonicalProfile hm s x₀
  have hρt_m := integrable_rpow_canonicalProfile hm t x₀
  have hρs_cm := centerOfMass_canonicalProfile hd hm hs x₀
  have hρt_cm := centerOfMass_canonicalProfile hd hm ht x₀
  rcases isProbDensity_iff.mp hρs_prob with ⟨hρs_int, hρs_nn, hρs_mass⟩
  rcases isProbDensity_iff.mp hρt_prob with ⟨hρt_int, hρt_nn, hρt_mass⟩
  let breg : UnitSphere d → ℝ := fun x ↦
    (1 / (m - 1)) * (ρt x ^ m - ρs x ^ m) - (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρt x - ρs x)
  have hbreg_nn : ∀ᵐ x ∂sphereMeasure d, 0 ≤ breg x := by
    filter_upwards [hρt_nn, hρs_nn] with x hxt hxs
    dsimp only [breg]
    have hconv := rpow_sub_ge_mul_sub hm hxt hxs
    have hkkt_ge : lam + ⟪v, (x : AmbientSpace d)⟫ ≤ (m / (m - 1)) * ρs x ^ (m - 1) := by
      change lam + ⟪v, (x : AmbientSpace d)⟫ ≤
        (m / (m - 1)) * canonicalProfile d m s x₀ x ^ (m - 1)
      rw [canonicalProfile_apply]
      exact kktProfile_rpow_ge hm lam v x
    have hslack :
        ρs x * ((m / (m - 1)) * ρs x ^ (m - 1) - (lam + ⟪v, (x : AmbientSpace d)⟫)) = 0 := by
      change canonicalProfile d m s x₀ x * ((m / (m - 1)) * canonicalProfile d m s x₀ x ^ (m - 1) -
        (lam + ⟪v, (x : AmbientSpace d)⟫)) = 0
      rw [canonicalProfile_apply]
      exact mul_kktProfile_rpow_sub_eq_zero hm lam v x
    have hscaled : (m / (m - 1)) * ρs x ^ (m - 1) * (ρt x - ρs x) ≤
        (1 / (m - 1)) * (ρt x ^ m - ρs x ^ m) := by
      have hm_mul := mul_le_mul_of_nonneg_left hconv hm_pos.le
      calc (m / (m - 1)) * ρs x ^ (m - 1) * (ρt x - ρs x)
          = (1 / (m - 1)) * (m * ρs x ^ (m - 1) * (ρt x - ρs x)) := by ring
        _ ≤ (1 / (m - 1)) * (ρt x ^ m - ρs x ^ m) := hm_mul
    have hdiff : 0 ≤ ((m / (m - 1)) * ρs x ^ (m - 1) - (lam + ⟪v, (x : AmbientSpace d)⟫)) *
        ρt x := mul_nonneg (sub_nonneg.mpr hkkt_ge) hxt
    linarith
  have h1 : Integrable (fun x ↦ (1 / (m - 1)) * (ρt x ^ m - ρs x ^ m)) (sphereMeasure d) :=
    (hρt_m.sub hρs_m).const_mul _
  have hlam_int : Integrable (fun x : UnitSphere d ↦ lam * (ρt x - ρs x)) (sphereMeasure d) :=
    (hρt_int.sub hρs_int).const_mul lam
  have hinner_int : Integrable (fun x : UnitSphere d ↦ ⟪v, (x : AmbientSpace d)⟫ * (ρt x - ρs x))
      (sphereMeasure d) :=
    ((hρt_int.sub hρs_int).norm.const_mul ‖v‖).mono'
      ((continuous_const.inner continuous_subtype_val).aestronglyMeasurable.mul
        (hρt_int.sub hρs_int).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        dsimp only [Pi.mul_apply, Pi.sub_apply]
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hbd := abs_real_inner_le_norm v (x : AmbientSpace d)
        rw [norm_eq_of_mem_sphere x, mul_one] at hbd
        exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _))
  have hlin_int : Integrable
      (fun x : UnitSphere d ↦ (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρt x - ρs x))
      (sphereMeasure d) :=
    (hlam_int.add hinner_int).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have hinner_val : ∫ x, ⟪v, (x : AmbientSpace d)⟫ * (ρt x - ρs x) ∂sphereMeasure d =
      effectiveKappa d m s * s * (t - s) := by
    have h_sub : Integrable (fun x : UnitSphere d ↦ (ρt x - ρs x) • (x : AmbientSpace d))
        (sphereMeasure d) :=
      (hρt_int.sub hρs_int).norm.mono'
        ((hρt_int.sub hρs_int).aestronglyMeasurable.smul
          continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Pi.sub_apply])
    have hclm := (innerSL ℝ v).integral_comp_comm h_sub
    have ht_smul : Integrable (fun x : UnitSphere d ↦ ρt x • (x : AmbientSpace d))
        (sphereMeasure d) :=
      hρt_int.norm.mono'
        (hρt_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    have hs_smul : Integrable (fun x : UnitSphere d ↦ ρs x • (x : AmbientSpace d))
        (sphereMeasure d) :=
      hρs_int.norm.mono'
        (hρs_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by rw [norm_smul, norm_eq_of_mem_sphere x, mul_one])
    have hcm_diff : ∫ x, (ρt x - ρs x) • (x : AmbientSpace d) ∂sphereMeasure d =
        (t - s) • (x₀ : AmbientSpace d) := by
      rw [show (fun x : UnitSphere d ↦ (ρt x - ρs x) • (x : AmbientSpace d)) =
          fun x ↦ ρt x • (x : AmbientSpace d) - ρs x • (x : AmbientSpace d) by
          ext1 x; rw [sub_smul],
        integral_sub ht_smul hs_smul, ← centerOfMass_def, ← centerOfMass_def,
        hρt_cm, hρs_cm, ← sub_smul]
    rw [hcm_diff, innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x₀, one_pow, mul_one] at hclm
    calc ∫ x, ⟪v, (x : AmbientSpace d)⟫ * (ρt x - ρs x) ∂sphereMeasure d
        = ∫ x, (innerSL ℝ v) ((ρt x - ρs x) • (x : AmbientSpace d)) ∂sphereMeasure d :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only; rw [innerSL_apply_apply, real_inner_smul_right, mul_comm])
      _ = effectiveKappa d m s * s * (t - s) := by rw [hclm]
  have hlin_val : ∫ x, (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρt x - ρs x) ∂sphereMeasure d =
      effectiveKappa d m s * s * (t - s) := by
    rw [show (fun x : UnitSphere d ↦ (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρt x - ρs x)) =
        fun x ↦ lam * (ρt x - ρs x) + ⟪v, (x : AmbientSpace d)⟫ * (ρt x - ρs x) by
        ext x; ring,
      integral_add hlam_int hinner_int, integral_const_mul, integral_sub hρt_int hρs_int,
      hρt_mass, hρs_mass, sub_self, mul_zero, zero_add, hinner_val]
  have hnn : 0 ≤ ∫ x, breg x ∂sphereMeasure d := integral_nonneg_of_ae hbreg_nn
  have heq : ∫ x, breg x ∂sphereMeasure d =
      reducedEnergy d m 0 t - reducedEnergy d m 0 s - effectiveKappa d m s * s * (t - s) := by
    rw [show breg = fun x ↦ (1 / (m - 1)) * (ρt x ^ m - ρs x ^ m) -
        (lam + ⟪v, (x : AmbientSpace d)⟫) * (ρt x - ρs x) from rfl,
      integral_sub h1 hlin_int, hlin_val, integral_const_mul, integral_sub hρt_m hρs_m,
      reducedEnergy_def, reducedEnergy_def, freeEnergy_eq_entropy_sub_centerOfMass_sq hρt_prob,
      freeEnergy_eq_entropy_sub_centerOfMass_sq hρs_prob]
    ring
  linarith

/-- Envelope derivative of the reduced energy on $(0, 1)$:
$\frac{\mathrm{d}}{\mathrm{d}s} E_{\mathrm{red}}(d, m, \kappa, s)
= s\bigl(\kappa_{\mathrm{eff}}(d, m, s) - \kappa\bigr)$. -/
theorem hasDerivAt_reducedEnergy {d : ℕ} (hd : 1 ≤ d) {m κ s : ℝ} (hm : 1 < m)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (reducedEnergy d m κ) (s * (effectiveKappa d m s - κ)) s := by
  have he0 : HasDerivAt (reducedEnergy d m 0) (effectiveKappa d m s * s) s := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hcont : ContinuousAt (fun t ↦ effectiveKappa d m t * t) s :=
      (((continuousOn_effectiveKappa hd hm).mono Ioo_subset_Ico_self).continuousAt
        (Ioo_mem_nhds hs.1 hs.2)).mul continuous_id.continuousAt
    have hlow : Tendsto (fun t ↦ min (effectiveKappa d m s * s) (effectiveKappa d m t * t))
        (𝓝[≠] s) (𝓝 (effectiveKappa d m s * s)) := by
      simpa [min_self] using
        ((tendsto_const_nhds (x := effectiveKappa d m s * s)).min
          (hcont.tendsto.mono_left nhdsWithin_le_nhds))
    have hhigh : Tendsto (fun t ↦ max (effectiveKappa d m s * s) (effectiveKappa d m t * t))
        (𝓝[≠] s) (𝓝 (effectiveKappa d m s * s)) := by
      simpa [max_self] using
        ((tendsto_const_nhds (x := effectiveKappa d m s * s)).max
          (hcont.tendsto.mono_left nhdsWithin_le_nhds))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2), self_mem_nhdsWithin]
        with t ht hne
      rw [slope_def_field]
      have hts := entropy_sub_ge_effectiveKappa_mul hd hm ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩
      have hst := entropy_sub_ge_effectiveKappa_mul hd hm ⟨ht.1.le, ht.2⟩ ⟨hs.1.le, hs.2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hneg : t - s < 0 := sub_neg.mpr hlt
        have hle : effectiveKappa d m t * t ≤ (reducedEnergy d m 0 t - reducedEnergy d m 0 s) /
            (t - s) := (le_div_iff_of_neg hneg).mpr (by linarith)
        exact (min_le_right _ _).trans hle
      · have hpos : 0 < t - s := sub_pos.mpr hgt
        have hle : effectiveKappa d m s * s ≤ (reducedEnergy d m 0 t - reducedEnergy d m 0 s) /
            (t - s) := (le_div_iff₀ hpos).mpr hts
        exact (min_le_left _ _).trans hle
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2), self_mem_nhdsWithin]
        with t ht hne
      rw [slope_def_field]
      have hts := entropy_sub_ge_effectiveKappa_mul hd hm ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩
      have hst := entropy_sub_ge_effectiveKappa_mul hd hm ⟨ht.1.le, ht.2⟩ ⟨hs.1.le, hs.2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hneg : t - s < 0 := sub_neg.mpr hlt
        have hle : (reducedEnergy d m 0 t - reducedEnergy d m 0 s) / (t - s) ≤
            effectiveKappa d m s * s := (div_le_iff_of_neg hneg).mpr hts
        exact hle.trans (le_max_left _ _)
      · have hpos : 0 < t - s := sub_pos.mpr hgt
        have hle : (reducedEnergy d m 0 t - reducedEnergy d m 0 s) / (t - s) ≤
            effectiveKappa d m t * t := (div_le_iff₀ hpos).mpr (by linarith)
        exact hle.trans (le_max_right _ _)
  have hquad : HasDerivAt (fun t : ℝ ↦ (κ / 2) * (1 - t ^ 2)) (-(κ * s)) s := by
    have h := ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).const_mul (κ / 2)
    convert h using 1; ring
  have hsum := he0.add hquad
  have hcongr : reducedEnergy d m κ =ᶠ[𝓝 s]
      fun t ↦ reducedEnergy d m 0 t + (κ / 2) * (1 - t ^ 2) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    simpa only [sub_zero] using
      reducedEnergy_eq_add_sub hd hm ⟨ht.1.le, ht.2⟩ (κ₁ := 0) (κ₂ := κ)
  convert hsum.congr_of_eventuallyEq hcongr using 1
  ring

/-! ### Existence and characterization of global energy minimizers -/

/-- Existence of a global minimizer $s_0 \in [0, 1)$ of `reducedEnergy d m κ` for all $d \ge 1$,
$m > 1$, and $\kappa \in \mathbb{R}$. -/
theorem exists_reducedEnergy_globalMin {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m) :
    ∃ s₀ ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, reducedEnergy d m κ s₀ ≤ reducedEnergy d m κ s := by
  have hev := (tendsto_reducedEnergy_nhdsLT_one (κ := κ) hd hm).eventually
    (eventually_ge_atTop (reducedEnergy d m κ 0 + 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  set r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  have hcomp : IsCompact (Icc (0 : ℝ) r) := isCompact_Icc
  have hne : (Icc (0 : ℝ) r).Nonempty := ⟨0, le_rfl, hr_pos.le⟩
  have hcont : ContinuousOn (reducedEnergy d m κ) (Icc 0 r) :=
    (continuousOn_reducedEnergy hd hm).mono (fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hr_lt⟩)
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨s₀, ⟨hs₀_mem.1, hs₀_mem.2.trans_lt hr_lt⟩, fun s hs ↦ ?_⟩
  rcases le_or_gt s r with hle | hgt
  · exact hs₀_min ⟨hs.1, hle⟩
  · have hdist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
      have : 1 - δ / 2 ≤ r := le_max_right _ _
      linarith
    have hge : reducedEnergy d m κ 0 + 1 ≤ reducedEnergy d m κ s := hδ_prop hdist hs.2
    have hs₀_le0 : reducedEnergy d m κ s₀ ≤ reducedEnergy d m κ 0 :=
      hs₀_min ⟨le_rfl, hr_pos.le⟩
    linarith

/-- A canonical profile $\rho_*(\cdot; s_0, x_0)$ is a global energy minimizer if and only if
$s_0$ minimizes `reducedEnergy d m κ` on $[0, 1)$. -/
theorem isGlobalMinimizer_canonicalProfile_iff {d : ℕ} (hd : 1 ≤ d) {m κ s₀ : ℝ} (hm : 1 < m)
    (hκ0 : 0 ≤ κ) (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) (x₀ : UnitSphere d) :
    IsGlobalMinimizer d m κ (canonicalProfile d m s₀ x₀) ↔
      ∀ s ∈ Ico (0 : ℝ) 1, reducedEnergy d m κ s₀ ≤ reducedEnergy d m κ s := by
  rw [isGlobalMinimizer_iff_freeEnergy hm hκ0]
  refine ⟨fun ⟨_, _, hmin⟩ s hs ↦ ?_, fun hmin ↦
    ⟨isProbDensity_canonicalProfile hd hm hs₀ x₀, integrable_rpow_canonicalProfile hm s₀ x₀,
      fun ν hν hνm ↦ ?_⟩⟩
  · have h := hmin (canonicalProfile d m s (defaultPole d))
      (isProbDensity_canonicalProfile hd hm hs (defaultPole d))
      (integrable_rpow_canonicalProfile hm s (defaultPole d))
    rwa [freeEnergy_canonicalProfile_eq_reducedEnergy, reducedEnergy_def] at h
  · set s : ℝ := ‖centerOfMass d ν‖
    have hs_lt : s < 1 := norm_centerOfMass_lt_one hd hν
    have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg _, hs_lt⟩
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : UnitSphere d, centerOfMass d ν = s • (y₀ : AmbientSpace d) := by
      rcases eq_or_ne (centerOfMass d ν) 0 with hc0 | hcne
      · exact ⟨defaultPole d, by simp [s, hc0]⟩
      · have hs_pos : 0 < s := norm_pos_iff.mpr hcne
        refine ⟨⟨s⁻¹ • centerOfMass d ν, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
            inv_mul_cancel₀ hs_pos.ne'])⟩, ?_⟩
        change centerOfMass d ν = s • (s⁻¹ • centerOfMass d ν)
        rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    calc freeEnergy d m κ (canonicalProfile d m s₀ x₀)
        = reducedEnergy d m κ s₀ := freeEnergy_canonicalProfile_eq_reducedEnergy m κ s₀ x₀
      _ ≤ reducedEnergy d m κ s := hmin s hs_Ico
      _ = freeEnergy d m κ (canonicalProfile d m s y₀) :=
          (freeEnergy_canonicalProfile_eq_reducedEnergy m κ s y₀).symm
      _ ≤ freeEnergy d m κ ν := (freeEnergy_ge_canonicalProfile hd hm hs_Ico y₀ hν hνm hy₀).1

/-- Complete characterization of global energy minimizers via `reducedEnergy` on $[0, 1)$. -/
theorem isGlobalMinimizer_iff_reducedEnergy_min {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m)
    (hκ0 : 0 ≤ κ) {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d m κ ρ ↔
      ∃ s₀ ∈ Ico (0 : ℝ) 1,
        (∀ s ∈ Ico (0 : ℝ) 1, reducedEnergy d m κ s₀ ≤ reducedEnergy d m κ s) ∧
        ∃ x₀ : UnitSphere d, ρ =ᵐ[sphereMeasure d] canonicalProfile d m s₀ x₀ := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · obtain ⟨hρ, hρm, hle⟩ := (isGlobalMinimizer_iff_freeEnergy hm hκ0).mp hmin
    set s₀ : ℝ := ‖centerOfMass d ρ‖
    have hs₀_Ico : s₀ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg _, norm_centerOfMass_lt_one hd hρ⟩
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : UnitSphere d, centerOfMass d ρ = s₀ • (x₀ : AmbientSpace d) := by
      rcases eq_or_ne (centerOfMass d ρ) 0 with hc0 | hcne
      · exact ⟨defaultPole d, by simp [s₀, hc0]⟩
      · have hs_pos : 0 < s₀ := norm_pos_iff.mpr hcne
        refine ⟨⟨s₀⁻¹ • centerOfMass d ρ, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
            inv_mul_cancel₀ hs_pos.ne'])⟩, ?_⟩
        change centerOfMass d ρ = s₀ • (s₀⁻¹ • centerOfMass d ρ)
        rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    have hge := freeEnergy_ge_canonicalProfile (κ := κ) hd hm hs₀_Ico x₀ hρ hρm hx₀
    have hle_prof := hle (canonicalProfile d m s₀ x₀)
      (isProbDensity_canonicalProfile hd hm hs₀_Ico x₀)
      (integrable_rpow_canonicalProfile hm s₀ x₀)
    have heq : freeEnergy d m κ (canonicalProfile d m s₀ x₀) = freeEnergy d m κ ρ :=
      le_antisymm hge.1 hle_prof
    have hae : ρ =ᵐ[sphereMeasure d] canonicalProfile d m s₀ x₀ := hge.2.mp heq
    have hprof_min : IsGlobalMinimizer d m κ (canonicalProfile d m s₀ x₀) :=
      (isGlobalMinimizer_congr_ae hae).mp hmin
    exact ⟨s₀, hs₀_Ico,
      (isGlobalMinimizer_canonicalProfile_iff hd hm hκ0 hs₀_Ico x₀).mp hprof_min, x₀, hae⟩
  · rintro ⟨s₀, hs₀, hmin, x₀, hae⟩
    exact (isGlobalMinimizer_congr_ae hae).mpr
      ((isGlobalMinimizer_canonicalProfile_iff hd hm hκ0 hs₀ x₀).mpr hmin)

/-- Existence of a global energy minimizer on $\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$ for all
$d \ge 1$, $m > 1$, and $\kappa \ge 0$. -/
theorem exists_isGlobalMinimizer {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m) (hκ0 : 0 ≤ κ) :
    ∃ ρ : UnitSphere d → ℝ, IsGlobalMinimizer d m κ ρ := by
  obtain ⟨s₀, hs₀, hmin⟩ := exists_reducedEnergy_globalMin (κ := κ) hd hm
  exact ⟨canonicalProfile d m s₀ (defaultPole d),
    (isGlobalMinimizer_canonicalProfile_iff hd hm hκ0 hs₀ (defaultPole d)).mpr hmin⟩

/-- Reduction of global minimization to energy comparison among variational equilibria: for all
$d \ge 1$, $m > 1$, and $\kappa \ge 0$, $\rho$ is a global energy minimizer if and only if $\rho$
is an equilibrium whose free energy is minimal among all equilibria. -/
theorem isGlobalMinimizer_iff_min_among_equilibria {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm : 1 < m)
    (hκ0 : 0 ≤ κ) {ρ : UnitSphere d → ℝ} :
    IsGlobalMinimizer d m κ ρ ↔
      IsEquilibrium d m κ ρ ∧
        ∀ ν : UnitSphere d → ℝ, IsEquilibrium d m κ ν →
          freeEnergy d m κ ρ ≤ freeEnergy d m κ ν := by
  refine ⟨fun hmin ↦ ⟨isGlobalMinimizer_implies_isEquilibrium hm hκ0 hmin, fun ν hν ↦ ?_⟩,
    fun ⟨hρ_eq, hmin_eq⟩ ↦ ?_⟩
  · obtain ⟨hν_prob, hν_m, -⟩ := (isEquilibrium_iff_exists_kkt hm).mp hν
    exact ((isGlobalMinimizer_iff_freeEnergy hm hκ0).mp hmin).2.2 ν hν_prob hν_m
  · obtain ⟨ρ₀, hρ₀_min⟩ := exists_isGlobalMinimizer hd hm hκ0
    have hρ₀_eq := isGlobalMinimizer_implies_isEquilibrium hm hκ0 hρ₀_min
    have hρ_le_ρ₀ := hmin_eq ρ₀ hρ₀_eq
    obtain ⟨hρ_prob, hρ_m, -⟩ := (isEquilibrium_iff_exists_kkt hm).mp hρ_eq
    rw [isGlobalMinimizer_iff_freeEnergy hm hκ0]
    refine ⟨hρ_prob, hρ_m, fun ν hν hνm ↦ hρ_le_ρ₀.trans ?_⟩
    exact ((isGlobalMinimizer_iff_freeEnergy hm hκ0).mp hρ₀_min).2.2 ν hν hνm

/-- Equivalence between measure-level global minimizers on $\mathcal{P}_{\mathrm{ac}}(\mathbb{S}^d)$
and density-level global minimizers. -/
theorem isMeasureGlobalMinimizer_iff_exists_density {d : ℕ} {m κ : ℝ}
    {μ : Measure (UnitSphere d)} :
    IsMeasureGlobalMinimizer d m κ μ ↔
      ∃ ρ : UnitSphere d → ℝ, IsGlobalMinimizer d m κ ρ ∧ μ = densityMeasure d ρ := by
  refine ⟨fun hmin ↦ ?_, fun ⟨ρ, hρ, hμ⟩ ↦ ?_⟩
  · have hmin' := isMeasureGlobalMinimizer_iff.mp hmin
    have hprob_μ : IsProbabilityMeasure μ := hmin'.1
    have hac : μ ≪ sphereMeasure d := hmin'.2.1
    refine ⟨fun x ↦ (μ.rnDeriv (sphereMeasure d) x).toReal, ?_,
      (densityMeasure_rnDeriv_of_absolutelyContinuous hac).symm⟩
    have hρ := isProbDensity_rnDeriv_of_absolutelyContinuous hac
    rw [← isMeasureGlobalMinimizer_densityMeasure_iff hρ,
      densityMeasure_rnDeriv_of_absolutelyContinuous hac]
    exact hmin
  · rw [hμ]
    exact (isMeasureGlobalMinimizer_densityMeasure_iff (isGlobalMinimizer_iff.mp hρ).1).mpr hρ

end Papers.arxiv_2509_23227
