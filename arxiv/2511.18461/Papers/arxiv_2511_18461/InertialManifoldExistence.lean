module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_18461.C1InertialManifold
public import Papers.arxiv_2511_18461.ConjugatedManifold
public import Papers.arxiv_2511_18461.SolutionConvergence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Existence and $C^1$-Smoothness of Random Inertial Manifolds (Lemmas 4.1–4.2, Theorems 4.1–4.2)

Assembles the deterministic Lyapunov–Perron theory (`LyapunovPerron`, `LyapunovPerronForward`,
`LyapunovPerronTracking`, `ConjugatedManifold`, `C1InertialManifold`) with the coupled
Ornstein–Uhlenbeck drivers and mild/SDE flows (`SolutionConvergence`) to establish Lemmas 4.1–4.2
and Theorems 4.1–4.2 of Wu and Shu (`arXiv:2511.18461v1`).

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - `\label{lem:3-4.1}` (lines 466–498): `mem_manifoldLevy_iff`,
    `isBackVariationOfConstants_iff_lpEquation_levy`.
  - `\label{th:3-4.1}` (lines 500–785): `psiLevy`, `manifoldLevy`, `conjPsiLevy`,
    `conjManifoldLevy`, `norm_psiLevy_sub_le`, `measurable_psiLevy`,
    `isInvariantRandomSet_manifoldLevy`, `hasAsymptoticCompleteness_manifoldLevy`,
    `isLipschitzInertialManifold_manifoldLevy`, `isLipschitzInertialManifold_conjManifoldLevy`,
    `contDiff_psiLevy`, `contDiff_conjPsiLevy`, `isC1InertialManifold_manifoldLevy`,
    `isC1InertialManifold_conjManifoldLevy`.
  - `\label{lem:3-4.2}` (lines 800–811): `mem_manifoldBrownian_iff`,
    `isBackVariationOfConstants_iff_lpEquation_brownian`.
  - `\label{th:3-4.2}` (lines 813–830): `psiBrownian`, `manifoldBrownian`, `conjPsiBrownian`,
    `conjManifoldBrownian`, `norm_psiBrownian_sub_le`, `measurable_psiBrownian`,
    `isInvariantRandomSet_manifoldBrownian`, `hasAsymptoticCompleteness_manifoldBrownian`,
    `isLipschitzInertialManifold_manifoldBrownian`,
    `isLipschitzInertialManifold_conjManifoldBrownian`, `contDiff_psiBrownian`,
    `contDiff_conjPsiBrownian`, `isC1InertialManifold_manifoldBrownian`,
    `isC1InertialManifold_conjManifoldBrownian`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Private Helpers for Mild-Solution Volterra Integrability and Graph Characterization -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma intervalIntegrable_volterra_pathMildSol {A : DiscretePositiveOperator H}
    {σ L : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H} (hN : 1 ≤ N)
    (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ} (hz : IsLocallyBoundedMeasurable z)
    (hz_loc : LocallyIntegrable z volume) {β : ℝ} (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (x : FractionalPowerSpace A σ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ Real.exp (∫ r in s..t, z r) •
      expNegAFromH A σ (t - s) (conjDrift z F s (pathMildSol A σ F z x (Real.toNNReal s))))
      volume 0 t := by
  have hu_cont : ContinuousOn (fun s : ℝ ↦ pathMildSol A σ F z x s) (Set.Icc 0 t) :=
    ((isGlobalPathMildSol_def _ _ _ _ _ _).mp (isGlobalPathMildSol_pathMildSol hF hz x)).1.mono
      (fun _ hs ↦ hs.1)
  obtain ⟨Mu, hMu⟩ := (isCompact_Icc.image_of_continuousOn hu_cont.norm).bddAbove
  have hcont_w : Continuous (fun s : ℝ ↦ Real.exp ((∫ r in s..t, z r) - β * (t - s))) := by
    have h1 : Continuous (fun s : ℝ ↦ ∫ r in s..t, z r) :=
      (intervalIntegral.continuous_primitive
        (fun a b ↦ intervalIntegrable_of_locallyIntegrable hz_loc a b) t).neg.congr
        fun s ↦ by simp [intervalIntegral.integral_symm t s]
    exact (h1.sub (continuous_const.mul (continuous_const.sub continuous_id))).rexp
  obtain ⟨Mw, hMw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).image_of_continuousOn
    hcont_w.continuousOn |>.bddAbove
  let g : ℝ → H := Set.indicator (Set.Icc 0 t) fun s ↦
    Real.exp ((∫ r in s..t, z r) - β * (t - s)) • conjDrift z F s (pathMildSol A σ F z x s)
  have hg_m : AEStronglyMeasurable g volume := by
    have hz_m := hz_loc.aestronglyMeasurable
    have hu_m : AEStronglyMeasurable (fun s ↦ pathMildSol A σ F z x s)
        (volume.restrict (Set.Icc 0 t)) := hu_cont.aestronglyMeasurable measurableSet_Icc
    have hc_m : AEStronglyMeasurable (fun s ↦ conjDrift z F s (pathMildSol A σ F z x s))
        (volume.restrict (Set.Icc 0 t)) := by
      have hrew : (fun s ↦ conjDrift z F s (pathMildSol A σ F z x s)) =
          fun s ↦ Real.exp (-z s) • F (Real.exp (z s) • pathMildSol A σ F z x s) := by
        ext s; simp [conjDrift_def]
      rw [hrew]
      have hz_r : AEStronglyMeasurable z (volume.restrict (Set.Icc 0 t)) :=
        hz_m.mono_measure Measure.restrict_le_self
      exact (Real.continuous_exp.comp_aestronglyMeasurable hz_r.neg).smul
        (hF.continuous.comp_aestronglyMeasurable
          ((Real.continuous_exp.comp_aestronglyMeasurable hz_r).smul hu_m))
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      ((hcont_w.aestronglyMeasurable.mono_measure Measure.restrict_le_self).smul hc_m)
  have hg_b : ∀ s, ‖g s‖ ≤ max Mw 0 * (L * max Mu 0) := fun s ↦ by
    dsimp only [g]
    by_cases hs : s ∈ Set.Icc 0 t
    · rw [Set.indicator_of_mem hs, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hc : ‖conjDrift z F s (pathMildSol A σ F z x s)‖ ≤ L * ‖pathMildSol A σ F z x s‖ := by
        rw [← conjDriftVal_eq_conjDrift]; exact norm_conjDriftVal_le hF (z s) _
      exact mul_le_mul ((hMw ⟨s, hs, rfl⟩).trans (le_max_left _ _))
        (hc.trans (mul_le_mul_of_nonneg_left ((hMu ⟨s, hs, rfl⟩).trans (le_max_left _ _))
          hF.L_pos.le))
        (norm_nonneg _) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg hF.L_pos.le (le_max_right _ _))
  have hlow := intervalIntegrable_lowIntegrand A hN hF.σ_nonneg β t hg_m hg_b 0 t
  have hhigh : IntervalIntegrable (fun s ↦ Real.exp (β * (t - s)) •
      expNegAHighFromH A σ N (t - s) (g s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hg_m hg_b).mono_set
      (fun _ hs ↦ hs.2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  refine ((hlow.add hhigh).1.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun s hs ↦ ?_)
    measurableSet_Ioo
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hs_cc : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2.le⟩
  dsimp only [Pi.add_apply, g]
  rw [← smul_add, ← expNegAFromH_eq_low_add_high A σ N hts, Set.indicator_of_mem hs_cc, map_smul,
    smul_smul, ← Real.exp_add, show β * (t - s) + ((∫ r in s..t, z r) - β * (t - s)) =
      ∫ r in s..t, z r by ring, Real.coe_toNNReal s hs.1.le]

private lemma mem_randomGraphSet_lpGraphMap_iff {A : DiscretePositiveOperator H}
    {σ L : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H} (hN : 1 ≤ N)
    (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
    {β : ℝ} (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hcontr : lpContractionConst A σ L N β < 1) {x : FractionalPowerSpace A σ} :
    (∃ ξ : lowModeSubspace A σ N, x = (ξ : FractionalPowerSpace A σ) +
      (lpGraphMap A hN hF hz hβ hcontr ξ : FractionalPowerSpace A σ)) ↔
    ∃ u : ℝ → FractionalPowerSpace A σ, ContinuousOn u (Set.Iic 0) ∧
      BddAbove ((fun t ↦ lpWeight β z t * ‖u t‖) '' Set.Iic (0 : ℝ)) ∧
      u 0 = x ∧
      ∀ t ≤ 0, u t =
        Real.exp (∫ r in (0 : ℝ)..t, z r) • expNegALow A σ N t (projP A σ N x) +
        (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z r) •
          expNegALowFromH A σ N (t - s) (conjDrift z F s (u s))) +
        (∫ s in Set.Iic t, Real.exp (∫ r in s..t, z r) •
          expNegAHighFromH A σ N (t - s) (conjDrift z F s (u s))) := by
  constructor
  · rintro ⟨ξ, rfl⟩
    refine ⟨lpFixedPoint A hN hF hz hβ hcontr ξ.1, ?_, ?_, ?_, ?_⟩
    · exact (continuousOn_fromWeightedBack β hz
        (lpFixedPointWeighted A hN hF hz hβ hcontr ξ.1)).congr fun t _ ↦
        lpFixedPoint_def A hN hF hz hβ hcontr ξ.1 t
    · refine ⟨‖lpFixedPointWeighted A hN hF hz hβ hcontr ξ.1‖, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [lpFixedPoint_def]
      exact (mul_le_mul_of_nonneg_left (norm_fromWeightedBack_le β z _ ht)
        (lpWeight_nonneg β z t)).trans_eq (by
          rw [← mul_assoc, mul_inv_cancel₀ (lpWeight_ne_zero β z t), one_mul])
    · exact lpFixedPoint_zero_eq A hN hF hz hβ hcontr ξ
    · intro t ht
      have hP : projP A σ N ((ξ : FractionalPowerSpace A σ) +
          (lpGraphMap A hN hF hz hβ hcontr ξ : FractionalPowerSpace A σ)) = ξ.1 := by
        rw [map_add, mem_lowModeSubspace_iff.mp ξ.2,
          ← mem_highModeSubspace_iff.mp (lpGraphMap A hN hF hz hβ hcontr ξ).2,
          projP_projQ, add_zero]
      rw [hP]
      exact lpFixedPoint_eq A hN hF hz hβ hcontr ξ.1 ht
  · rintro ⟨u, hu_cont, hu_bdd, hu0, hu_eq⟩
    set ψ := toWeightedBack β hz u hu_cont hu_bdd
    have hu_from : ∀ {r : ℝ} (hr : r ≤ 0), u r = (lpWeight β z r)⁻¹ • ψ ⟨r, hr⟩ := fun {r} hr ↦
      (fromWeightedBack_toWeightedBack β hz u hu_cont hu_bdd hr).symm.trans
        (fromWeightedBack_of_nonpos β z ψ hr)
    have hfp : lpOperator A hN hF hz hβ (projPSub A σ N x).1 ψ = ψ := by
      ext ⟨t, ht⟩ : 1; have ht0 : t ≤ 0 := ht
      have hmul : ψ ⟨t, ht⟩ = lpWeight β z t • u t := by
        rw [hu_from ht0, smul_smul, mul_inv_cancel₀ (lpWeight_ne_zero β z t), one_smul]
      rw [hmul, hu_eq t ht0, smul_add, smul_add, lpOperator_apply, coe_projPSub]; dsimp only
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · rw [smul_smul, lpWeight_def, ← Real.exp_add]; congr 2; ring
      · rw [lowModeBackIntegral_def, ← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs0 : s ≤ 0 := by rcases Set.mem_uIcc.mp hs with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        rw [backWeightedDrift_of_nonpos β z F ψ hs0, weightedDrift_def, ← hu_from hs0, map_smul,
          smul_smul, smul_smul, lpWeight_mul_exp β hz s t]
      · rw [highModeIntegral_def, ← integral_smul]
        refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
        have hs0 : s ≤ 0 := le_trans hs ht0
        rw [backWeightedDrift_of_nonpos β z F ψ hs0, weightedDrift_def, ← hu_from hs0, map_smul,
          smul_smul, smul_smul, lpWeight_mul_exp β hz s t]
    have huniq := lpFixedPointWeighted_unique A hN hF hz hβ hcontr (projPSub A σ N x).1 hfp
    refine ⟨projPSub A σ N x, ?_⟩
    have h0 := lpFixedPoint_zero_eq A hN hF hz hβ hcontr (projPSub A σ N x)
    rw [lpFixedPoint_def, fromWeightedBack_zero, ← huniq] at h0
    have hx_eq : x = ψ ⟨0, le_rfl⟩ := by
      rw [← hu0, hu_from le_rfl, lpWeight_zero, inv_one, one_smul]
    rwa [← hx_eq] at h0

end Helpers

/-! ### 2. Coupled Inertial Manifold Definitions and Lemmas 4.1–4.2 -/

section CoupledManifolds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : DiscretePositiveOperator H) {σ L μ : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
  (hgap : HasSpectralGap A σ L μ N)

lemma spectralBeta_mem (A : DiscretePositiveOperator H) {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (hgap : HasSpectralGap A σ L μ N) :
    spectralBeta A σ L μ N ∈ Set.Ioo (A.eig (N - 1)) (A.eig N) :=
  spectralBeta_mem_Ioo hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap

lemma spectralBeta_contr (A : DiscretePositiveOperator H) {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (hgap : HasSpectralGap A σ L μ N) :
    lpContractionConst A σ L N (spectralBeta A σ L μ N) < 1 :=
  lt_of_le_of_lt (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) hgap.μ_mem.2

/-- Weighted backward Lyapunov–Perron fixed point for the $\alpha$-stable Lévy driver
(`1 < α < 2`) at canonical exponent `spectralBeta A σ L μ N`. -/
noncomputable def lpFixedPointWeightedLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) (ξ : FractionalPowerSpace A σ) : BackCurveSpace A σ :=
  lpFixedPointWeighted A hgap.N_pos hF (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ

/-- Unweighted backward Lyapunov–Perron fixed point
$\bar{u}^\alpha(\cdot, \omega_{\ell^\alpha}, \xi)$ solving `(3-4.1)` for `1 < α < 2`. -/
noncomputable def lpFixedPointLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) (ξ : FractionalPowerSpace A σ) (t : ℝ) : FractionalPowerSpace A σ :=
  lpFixedPoint A hgap.N_pos hF (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ t

/-- Inertial manifold graph map $\psi^\alpha(\omega_{\ell^\alpha}, \xi)$ of Eq. `(3-2.4)`
(Theorem 4.1, `\label{th:3-4.1}`). -/
noncomputable def psiLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) (ξ : lowModeSubspace A σ N) : highModeSubspace A σ N :=
  lpGraphMap A hgap.N_pos hF (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ

/-- Random inertial manifold $\mathscr{M}^\alpha(\omega_{\ell^\alpha})$ of the transformed
$\alpha$-stable equation `(3-2.4)` (Theorem 4.1). -/
noncomputable def manifoldLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) : Set (FractionalPowerSpace A σ) :=
  randomGraphSet (psiLevy A hF hgap hα1 hα2) ωπ

/-- Conjugated graph map
$\tilde{\psi}^\alpha(\omega_{\ell^\alpha}, \xi) = e^{z(\omega_{\ell^\alpha})}
\psi^\alpha(\omega_{\ell^\alpha}, e^{-z(\omega_{\ell^\alpha})} \xi)$ for Eq. `(3-1.2)`. -/
noncomputable def conjPsiLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) (ξ : lowModeSubspace A σ N) : highModeSubspace A σ N :=
  conjGraphMap (ouLevyPath α ωπ 0) (psiLevy A hF hgap hα1 hα2 ωπ) ξ

/-- Conjugated random inertial manifold
$\widetilde{\mathscr{M}}^\alpha(\omega_{\ell^\alpha}) = T^{-1}(\omega_{\ell^\alpha},
\mathscr{M}^\alpha(\omega_{\ell^\alpha}))$ of Eq. `(3-1.2)` (Theorem 4.1). -/
noncomputable def conjManifoldLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) : Set (FractionalPowerSpace A σ) :=
  randomGraphSet (conjPsiLevy A hF hgap hα1 hα2) ωπ

/-- Weighted backward Lyapunov–Perron fixed point for the Brownian driver at `spectralBeta`. -/
noncomputable def lpFixedPointWeightedBrownian (ωπ : LevySampleSpace)
    (ξ : FractionalPowerSpace A σ) : BackCurveSpace A σ :=
  lpFixedPointWeighted A hgap.N_pos hF (locallyIntegrable_ouBrownianPath ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ

/-- Unweighted backward Lyapunov–Perron fixed point $\bar{u}(\cdot, \omega, \xi)$ solving
`(3-4.15)`. -/
noncomputable def lpFixedPointBrownian (ωπ : LevySampleSpace) (ξ : FractionalPowerSpace A σ)
    (t : ℝ) : FractionalPowerSpace A σ :=
  lpFixedPoint A hgap.N_pos hF (locallyIntegrable_ouBrownianPath ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ t

/-- Inertial manifold graph map $\psi(\omega, \xi)$ of Eq. `(3-2.5)` (Theorem 4.2,
`\label{th:3-4.2}`). -/
noncomputable def psiBrownian (ωπ : LevySampleSpace) (ξ : lowModeSubspace A σ N) :
    highModeSubspace A σ N :=
  lpGraphMap A hgap.N_pos hF (locallyIntegrable_ouBrownianPath ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ

/-- Random inertial manifold $\mathscr{M}(\omega)$ of the transformed Brownian equation `(3-2.5)`
(Theorem 4.2). -/
noncomputable def manifoldBrownian (ωπ : LevySampleSpace) : Set (FractionalPowerSpace A σ) :=
  randomGraphSet (psiBrownian A hF hgap) ωπ

/-- Conjugated Brownian graph map
$\tilde{\psi}(\omega, \xi) = e^{z(\omega)} \psi(\omega, e^{-z(\omega)} \xi)$ for Eq. `(3-1.3)`. -/
noncomputable def conjPsiBrownian (ωπ : LevySampleSpace) (ξ : lowModeSubspace A σ N) :
    highModeSubspace A σ N :=
  conjGraphMap (ouBrownianPath ωπ 0) (psiBrownian A hF hgap ωπ) ξ

/-- Conjugated random inertial manifold
$\widetilde{\mathscr{M}}(\omega) = T^{-1}(\omega, \mathscr{M}(\omega))$ of Eq. `(3-1.3)`
(Theorem 4.2). -/
noncomputable def conjManifoldBrownian (ωπ : LevySampleSpace) : Set (FractionalPowerSpace A σ) :=
  randomGraphSet (conjPsiBrownian A hF hgap) ωπ

lemma lpFixedPointWeightedLevy_def {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (ξ : FractionalPowerSpace A σ) :
    lpFixedPointWeightedLevy A hF hgap hα1 hα2 ωπ ξ =
      lpFixedPointWeighted A hgap.N_pos hF (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
        (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ := by rfl

lemma lpFixedPointLevy_def {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (ξ : FractionalPowerSpace A σ) (t : ℝ) :
    lpFixedPointLevy A hF hgap hα1 hα2 ωπ ξ t =
      lpFixedPoint A hgap.N_pos hF (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
        (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ t := by rfl

lemma psiLevy_def {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (ξ : lowModeSubspace A σ N) :
    psiLevy A hF hgap hα1 hα2 ωπ ξ =
      lpGraphMap A hgap.N_pos hF (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
        (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ := by rfl

lemma manifoldLevy_def {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) :
    manifoldLevy A hF hgap hα1 hα2 ωπ = randomGraphSet (psiLevy A hF hgap hα1 hα2) ωπ := by rfl

lemma conjPsiLevy_def {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (ξ : lowModeSubspace A σ N) :
    conjPsiLevy A hF hgap hα1 hα2 ωπ ξ =
      Real.exp (ouLevyPath α ωπ 0) •
        psiLevy A hF hgap hα1 hα2 ωπ (Real.exp (-ouLevyPath α ωπ 0) • ξ) :=
  conjGraphMap_def _ _ _

lemma conjManifoldLevy_def {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) :
    conjManifoldLevy A hF hgap hα1 hα2 ωπ =
      randomGraphSet (conjPsiLevy A hF hgap hα1 hα2) ωπ := by rfl

lemma lpFixedPointWeightedBrownian_def (ωπ : LevySampleSpace) (ξ : FractionalPowerSpace A σ) :
    lpFixedPointWeightedBrownian A hF hgap ωπ ξ =
      lpFixedPointWeighted A hgap.N_pos hF (locallyIntegrable_ouBrownianPath ωπ)
        (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ := by rfl

lemma lpFixedPointBrownian_def (ωπ : LevySampleSpace) (ξ : FractionalPowerSpace A σ) (t : ℝ) :
    lpFixedPointBrownian A hF hgap ωπ ξ t =
      lpFixedPoint A hgap.N_pos hF (locallyIntegrable_ouBrownianPath ωπ)
        (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ t := by rfl

lemma psiBrownian_def (ωπ : LevySampleSpace) (ξ : lowModeSubspace A σ N) :
    psiBrownian A hF hgap ωπ ξ =
      lpGraphMap A hgap.N_pos hF (locallyIntegrable_ouBrownianPath ωπ)
        (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ := by rfl

lemma manifoldBrownian_def (ωπ : LevySampleSpace) :
    manifoldBrownian A hF hgap ωπ = randomGraphSet (psiBrownian A hF hgap) ωπ := by rfl

lemma conjPsiBrownian_def (ωπ : LevySampleSpace) (ξ : lowModeSubspace A σ N) :
    conjPsiBrownian A hF hgap ωπ ξ =
      Real.exp (ouBrownianPath ωπ 0) •
        psiBrownian A hF hgap ωπ (Real.exp (-ouBrownianPath ωπ 0) • ξ) :=
  conjGraphMap_def _ _ _

lemma conjManifoldBrownian_def (ωπ : LevySampleSpace) :
    conjManifoldBrownian A hF hgap ωπ =
      randomGraphSet (conjPsiBrownian A hF hgap) ωπ := by rfl

/-- Integral representation of $\psi^\alpha(\omega_{\ell^\alpha}, \xi)$ (Theorem 4.1 Step 2). -/
theorem psiLevy_eq_integral {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (ξ : lowModeSubspace A σ N) :
    (psiLevy A hF hgap hα1 hα2 ωπ ξ : FractionalPowerSpace A σ) =
      ∫ s in Set.Iic (0 : ℝ), Real.exp (∫ r in s..(0 : ℝ), ouLevyPath α ωπ r) •
        expNegAHighFromH A σ N (-s)
          (conjDrift (ouLevyPath α ωπ) F s (lpFixedPointLevy A hF hgap hα1 hα2 ωπ ξ.1 s)) :=
  lpGraphMap_eq_integral A hgap.N_pos hF (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ

/-- Integral representation of $\psi(\omega, \xi)$ (Theorem 4.2, line 822). -/
theorem psiBrownian_eq_integral (ωπ : LevySampleSpace) (ξ : lowModeSubspace A σ N) :
    (psiBrownian A hF hgap ωπ ξ : FractionalPowerSpace A σ) =
      ∫ s in Set.Iic (0 : ℝ), Real.exp (∫ r in s..(0 : ℝ), ouBrownianPath ωπ r) •
        expNegAHighFromH A σ N (-s)
          (conjDrift (ouBrownianPath ωπ) F s (lpFixedPointBrownian A hF hgap ωπ ξ.1 s)) :=
  lpGraphMap_eq_integral A hgap.N_pos hF (locallyIntegrable_ouBrownianPath ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ

/-- Conjugacy identity $\widetilde{\mathscr{M}}^\alpha(\omega_{\ell^\alpha}) =
T^{-1}(\omega_{\ell^\alpha}, \mathscr{M}^\alpha(\omega_{\ell^\alpha}))$ (Theorem 4.1). -/
theorem conjManifoldLevy_eq_image {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) :
    conjManifoldLevy A hF hgap hα1 hα2 ωπ =
      (fun x : FractionalPowerSpace A σ ↦ Real.exp (ouLevyPath α ωπ 0) • x) ''
        manifoldLevy A hF hgap hα1 hα2 ωπ :=
  randomGraphSet_conjGraphMap (fun ω ↦ ouLevyPath α ω 0) (psiLevy A hF hgap hα1 hα2) ωπ

/-- Conjugacy identity $\widetilde{\mathscr{M}}(\omega) = T^{-1}(\omega, \mathscr{M}(\omega))$
(Theorem 4.2). -/
theorem conjManifoldBrownian_eq_image (ωπ : LevySampleSpace) :
    conjManifoldBrownian A hF hgap ωπ =
      (fun x : FractionalPowerSpace A σ ↦ Real.exp (ouBrownianPath ωπ 0) • x) ''
        manifoldBrownian A hF hgap ωπ :=
  randomGraphSet_conjGraphMap (fun ω ↦ ouBrownianPath ω 0) (psiBrownian A hF hgap) ωπ

/-- Lemma 4.1 (`\label{lem:3-4.1}`): $x \in \mathscr{M}^\alpha(\omega_{\ell^\alpha})$ if and only
if there exists $u^\alpha \in \mathcal{C}_\beta^{\alpha,-}$ with $u^\alpha(0) = x$ solving the
backward Lyapunov–Perron integral equation `(3-4.1)` with $\xi = P x$. -/
theorem mem_manifoldLevy_iff {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    {x : FractionalPowerSpace A σ} :
    x ∈ manifoldLevy A hF hgap hα1 hα2 ωπ ↔
      ∃ u : ℝ → FractionalPowerSpace A σ, ContinuousOn u (Set.Iic 0) ∧
        BddAbove ((fun t ↦ lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t * ‖u t‖) ''
          Set.Iic (0 : ℝ)) ∧
        u 0 = x ∧
        ∀ t ≤ 0, u t =
          Real.exp (∫ r in (0 : ℝ)..t, ouLevyPath α ωπ r) • expNegALow A σ N t (projP A σ N x) +
          (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouLevyPath α ωπ r) •
            expNegALowFromH A σ N (t - s) (conjDrift (ouLevyPath α ωπ) F s (u s))) +
          (∫ s in Set.Iic t, Real.exp (∫ r in s..t, ouLevyPath α ωπ r) •
            expNegAHighFromH A σ N (t - s) (conjDrift (ouLevyPath α ωπ) F s (u s))) := by
  rw [manifoldLevy_def, mem_randomGraphSet_iff]
  exact mem_randomGraphSet_lpGraphMap_iff hgap.N_pos hF (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap)

include hF hgap in
/-- Lemma 4.1 (`\label{lem:3-4.1}`): equivalence between backward projected variation of constants
and the Lyapunov–Perron equation `(3-4.1)` in $\mathcal{C}_\beta^{\alpha,-}$. -/
theorem isBackVariationOfConstants_iff_lpEquation_levy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) {u : ℝ → FractionalPowerSpace A σ} (hu_cont : ContinuousOn u (Set.Iic 0))
    (hu_bdd : BddAbove ((fun t ↦
      lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t * ‖u t‖) '' Set.Iic (0 : ℝ))) :
    ((∀ t ≤ 0, projP A σ N (u t) =
        Real.exp (∫ r in (0 : ℝ)..t, ouLevyPath α ωπ r) • expNegALow A σ N t (u 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouLevyPath α ωπ r) •
          expNegALowFromH A σ N (t - s) (conjDrift (ouLevyPath α ωπ) F s (u s))) ∧
      (∀ τ t, τ ≤ t → t ≤ 0 → projQ A σ N (u t) =
        Real.exp (∫ r in τ..t, ouLevyPath α ωπ r) • expNegAHigh A σ N (t - τ) (u τ) +
        ∫ s in τ..t, Real.exp (∫ r in s..t, ouLevyPath α ωπ r) •
          expNegAHighFromH A σ N (t - s) (conjDrift (ouLevyPath α ωπ) F s (u s)))) ↔
    (∀ t ≤ 0, u t =
      Real.exp (∫ r in (0 : ℝ)..t, ouLevyPath α ωπ r) • expNegALow A σ N t (projP A σ N (u 0)) +
      (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouLevyPath α ωπ r) •
        expNegALowFromH A σ N (t - s) (conjDrift (ouLevyPath α ωπ) F s (u s))) +
      (∫ s in Set.Iic t, Real.exp (∫ r in s..t, ouLevyPath α ωπ r) •
        expNegAHighFromH A σ N (t - s) (conjDrift (ouLevyPath α ωπ) F s (u s)))) :=
  isBackVariationOfConstants_iff_lpEquation A hgap.N_pos hF
    (locallyIntegrable_ouLevyPath hα1 hα2 ωπ) (spectralBeta_mem A hF hgap) hu_cont hu_bdd

/-- Lemma 4.2 (`\label{lem:3-4.2}`): $x \in \mathscr{M}(\omega)$ if and only if there exists
$u \in \mathcal{C}_\beta^-$ with $u(0) = x$ solving `(3-4.15)` with $\xi = P x$. -/
theorem mem_manifoldBrownian_iff (ωπ : LevySampleSpace) {x : FractionalPowerSpace A σ} :
    x ∈ manifoldBrownian A hF hgap ωπ ↔
      ∃ u : ℝ → FractionalPowerSpace A σ, ContinuousOn u (Set.Iic 0) ∧
        BddAbove ((fun t ↦ lpWeight (spectralBeta A σ L μ N) (ouBrownianPath ωπ) t * ‖u t‖) ''
          Set.Iic (0 : ℝ)) ∧
        u 0 = x ∧
        ∀ t ≤ 0, u t =
          Real.exp (∫ r in (0 : ℝ)..t, ouBrownianPath ωπ r) • expNegALow A σ N t (projP A σ N x) +
          (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouBrownianPath ωπ r) •
            expNegALowFromH A σ N (t - s) (conjDrift (ouBrownianPath ωπ) F s (u s))) +
          (∫ s in Set.Iic t, Real.exp (∫ r in s..t, ouBrownianPath ωπ r) •
            expNegAHighFromH A σ N (t - s) (conjDrift (ouBrownianPath ωπ) F s (u s))) := by
  rw [manifoldBrownian_def, mem_randomGraphSet_iff]
  exact mem_randomGraphSet_lpGraphMap_iff hgap.N_pos hF (locallyIntegrable_ouBrownianPath ωπ)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap)

include hF hgap in
/-- Lemma 4.2 (`\label{lem:3-4.2}`): equivalence between backward projected variation of constants
and the Brownian Lyapunov–Perron equation `(3-4.15)` in $\mathcal{C}_\beta^-$. -/
theorem isBackVariationOfConstants_iff_lpEquation_brownian (ωπ : LevySampleSpace)
    {u : ℝ → FractionalPowerSpace A σ} (hu_cont : ContinuousOn u (Set.Iic 0))
    (hu_bdd : BddAbove ((fun t ↦
      lpWeight (spectralBeta A σ L μ N) (ouBrownianPath ωπ) t * ‖u t‖) '' Set.Iic (0 : ℝ))) :
    ((∀ t ≤ 0, projP A σ N (u t) =
        Real.exp (∫ r in (0 : ℝ)..t, ouBrownianPath ωπ r) • expNegALow A σ N t (u 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouBrownianPath ωπ r) •
          expNegALowFromH A σ N (t - s) (conjDrift (ouBrownianPath ωπ) F s (u s))) ∧
      (∀ τ t, τ ≤ t → t ≤ 0 → projQ A σ N (u t) =
        Real.exp (∫ r in τ..t, ouBrownianPath ωπ r) • expNegAHigh A σ N (t - τ) (u τ) +
        ∫ s in τ..t, Real.exp (∫ r in s..t, ouBrownianPath ωπ r) •
          expNegAHighFromH A σ N (t - s) (conjDrift (ouBrownianPath ωπ) F s (u s)))) ↔
    (∀ t ≤ 0, u t =
      Real.exp (∫ r in (0 : ℝ)..t, ouBrownianPath ωπ r) • expNegALow A σ N t (projP A σ N (u 0)) +
      (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, ouBrownianPath ωπ r) •
        expNegALowFromH A σ N (t - s) (conjDrift (ouBrownianPath ωπ) F s (u s))) +
      (∫ s in Set.Iic t, Real.exp (∫ r in s..t, ouBrownianPath ωπ r) •
        expNegAHighFromH A σ N (t - s) (conjDrift (ouBrownianPath ωπ) F s (u s)))) :=
  isBackVariationOfConstants_iff_lpEquation A hgap.N_pos hF
    (locallyIntegrable_ouBrownianPath ωπ) (spectralBeta_mem A hF hgap) hu_cont hu_bdd

/-! ### 3. Theorem 4.1 (`\label{th:3-4.1}`): $\alpha$-Stable Lévy Inertial Manifolds -/

/-- Quantitative Lipschitz estimate `(3-4.4)` for $\psi^\alpha(\omega_{\ell^\alpha}, \cdot)$. -/
theorem norm_psiLevy_sub_le {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (ξ₁ ξ₂ : lowModeSubspace A σ N) :
    ‖psiLevy A hF hgap hα1 hα2 ωπ ξ₁ - psiLevy A hF hgap hα1 hα2 ωπ ξ₂‖ ≤
      (μ / (2 * (1 - μ))) * ‖ξ₁ - ξ₂‖ :=
  norm_lpGraphMap_sub_le_spectralBeta A hF (locallyIntegrable_ouLevyPath hα1 hα2 ωπ) hgap ξ₁ ξ₂

theorem lipschitzWith_psiLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) :
    LipschitzWith
      ⟨μ / (2 * (1 - μ)), div_nonneg hgap.μ_mem.1.le (by linarith [hgap.μ_mem.2])⟩
      (psiLevy A hF hgap hα1 hα2 ωπ) :=
  LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_psiLevy_sub_le A hF hgap hα1 hα2 ωπ ξ₁ ξ₂

theorem lipschitzWith_conjPsiLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace) :
    LipschitzWith
      ⟨μ / (2 * (1 - μ)), div_nonneg hgap.μ_mem.1.le (by linarith [hgap.μ_mem.2])⟩
      (conjPsiLevy A hF hgap hα1 hα2 ωπ) :=
  lipschitzWith_conjGraphMap (ouLevyPath α ωπ 0) (lipschitzWith_psiLevy A hF hgap hα1 hα2 ωπ)

theorem measurable_psiLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Measurable (Function.uncurry (psiLevy A hF hgap hα1 hα2)) :=
  measurable_lpGraphMap A hgap.N_pos hF (measurable_uncurry_ouLevyPath α)
    (locallyIntegrable_ouLevyPath hα1 hα2) (spectralBeta_mem A hF hgap)
    (spectralBeta_contr A hF hgap)

theorem measurable_conjPsiLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Measurable (Function.uncurry (conjPsiLevy A hF hgap hα1 hα2)) := by
  have hz0 := measurable_ouLevyPath_zero α
  have hrew : Function.uncurry (conjPsiLevy A hF hgap hα1 hα2) =
      fun p : LevySampleSpace × lowModeSubspace A σ N ↦
        Real.exp (ouLevyPath α p.1 0) •
          psiLevy A hF hgap hα1 hα2 p.1 (Real.exp (-ouLevyPath α p.1 0) • p.2) := by
    funext ⟨ωπ, ξ⟩; exact conjPsiLevy_def A hF hgap hα1 hα2 ωπ ξ
  rw [hrew]
  exact (Real.continuous_exp.measurable.comp (hz0.comp measurable_fst)).smul
    ((measurable_psiLevy A hF hgap hα1 hα2).comp (measurable_fst.prodMk
      ((Real.continuous_exp.measurable.comp (hz0.comp measurable_fst).neg).smul measurable_snd)))

theorem isInvariantRandomSet_manifoldLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    IsInvariantRandomSet (levyShift α) (mildSolLevy A σ F α)
      (manifoldLevy A hF hgap hα1 hα2) where
  toIsRandomSet := isRandomSet_lpGraph A hgap.N_pos hF (measurable_uncurry_ouLevyPath α)
    (locallyIntegrable_ouLevyPath hα1 hα2) (spectralBeta_mem A hF hgap)
    (spectralBeta_contr A hF hgap)
  forward_invariant s ωπ x hx := by
    rw [manifoldLevy_def, mem_randomGraphSet_iff] at hx
    rcases hx with ⟨ξ, rfl⟩
    have hloc := locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ
    have hz_loc := locallyIntegrable_ouLevyPath hα1 hα2 ωπ
    let v : ℝ → FractionalPowerSpace A σ := fun t ↦ pathMildSol A σ F (ouLevyPath α ωπ)
      ((ξ : FractionalPowerSpace A σ) +
        (psiLevy A hF hgap hα1 hα2 ωπ ξ : FractionalPowerSpace A σ)) t
    have hv_cont : ContinuousOn v (Set.Icc 0 (s : ℝ)) :=
      ((isGlobalPathMildSol_def _ _ _ _ _ _).mp
        (isGlobalPathMildSol_pathMildSol hF hloc _)).1.mono fun _ ht ↦ ht.1
    have hv0 : v 0 = (ξ : FractionalPowerSpace A σ) +
        (lpGraphMap A hgap.N_pos hF hz_loc (spectralBeta_mem A hF hgap)
          (spectralBeta_contr A hF hgap) ξ : FractionalPowerSpace A σ) :=
      pathMildSol_zero hF hloc _
    have hinv := lpGraphMap_forward_invariant A hgap.N_pos hF hz_loc
      (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) s.2 hv_cont hv0
      (fun t ht ↦ by
        simpa [v, sub_zero, conjDriftVal_eq_conjDrift] using
          projP_pathMildSol_eq hF hloc N _ le_rfl ht.1)
      (fun τ t hτ hτt _ ↦ by
        simpa [v, conjDriftVal_eq_conjDrift] using projQ_pathMildSol_eq hF hloc N _ hτ hτt)
    rw [manifoldLevy_def, mem_randomGraphSet_iff]
    refine ⟨projPSub A σ N (v (s : ℝ)), ?_⟩
    have hsh : (fun r ↦ ouLevyPath α ωπ (r + (s : ℝ))) = ouLevyPath α (levyShift α (s : ℝ) ωπ) :=
      funext fun r ↦ (ouLevyPath_shift hα1 hα2 (s : ℝ) r ωπ).symm
    rw [mildSolLevy_def]
    refine hinv.trans (congrArg _ (congrArg Subtype.val ?_))
    simp only [psiLevy_def]
    congr! 1

theorem isInvariantRandomSet_conjManifoldLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    IsInvariantRandomSet (levyShift α) (sdeSolLevy A σ F α)
      (conjManifoldLevy A hF hgap hα1 hα2) := by
  rw [sdeSolLevy_def]
  exact isInvariantRandomSet_conjGraph (measurable_ouLevyPath_zero α)
    (fun ωπ ↦ (lipschitzWith_psiLevy A hF hgap hα1 hα2 ωπ).continuous)
    (measurable_psiLevy A hF hgap hα1 hα2)
    (isInvariantRandomSet_manifoldLevy A hF hgap hα1 hα2)

theorem hasAsymptoticCompleteness_manifoldLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasAsymptoticCompleteness (mildSolLevy A σ F α) (manifoldLevy A hF hgap hα1 hα2) :=
  hasAsymptoticCompleteness_lpGraph A hgap.N_pos hF (measurable_uncurry_ouLevyPath α)
    (locallyIntegrable_ouLevyPath hα1 hα2) (ouLevyPath_tendsto_integral_div_atTop hα1 hα2)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap)
    (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) hgap.μ_mem.2
    (fun x ↦ (isRandomDynamicalSystem_mildSolLevy hF hα1 hα2).measurable_uncurry.comp
      (((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst).prodMk
        measurable_const))
    (continuousOn_mildSolLevy hF hα1 hα2)
    (fun ωπ x t ht ↦ mildSolLevy_eq hF hα1 hα2 ωπ x ht)
    (fun ωπ x t ht ↦ by
      simpa only [mildSolLevy_def] using intervalIntegrable_volterra_pathMildSol hgap.N_pos hF
        (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ)
        (locallyIntegrable_ouLevyPath hα1 hα2 ωπ) (spectralBeta_mem A hF hgap) x ht)
    (fun ωπ _ hv_c hv_m ↦ eq_mildSolLevy_of_isMild hF hα1 hα2 ωπ hv_c hv_m)

theorem hasAsymptoticCompleteness_conjManifoldLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasAsymptoticCompleteness (sdeSolLevy A σ F α) (conjManifoldLevy A hF hgap hα1 hα2) := by
  rw [sdeSolLevy_def]
  exact hasAsymptoticCompleteness_conjGraph A hgap.N_pos hF (measurable_uncurry_ouLevyPath α)
    (locallyIntegrable_ouLevyPath hα1 hα2)
    (fun t ωπ ↦ by rw [ouLevyPath_shift hα1 hα2 (t : ℝ) 0 ωπ, zero_add])
    (fun ωπ t _ ↦ continuousWithinAt_Ioi_iff_Ici.mp
      ((isCadlag_ouLevyPath hα1 hα2 ωπ).isRightContinuous t))
    (fun ωπ T _ ↦ bddAbove_ouLevyPath_Icc hα1 hα2 ωπ T)
    (ouLevyPath_tendsto_div_atTop hα1 hα2)
    (ouLevyPath_tendsto_integral_div_atTop hα1 hα2)
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap)
    (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) hgap.μ_mem.2
    (isRandomDynamicalSystem_mildSolLevy hF hα1 hα2).measurable_uncurry
    (continuousOn_mildSolLevy hF hα1 hα2)
    (fun ωπ x t ht ↦ mildSolLevy_eq hF hα1 hα2 ωπ x ht)
    (fun ωπ x t ht ↦ by
      simpa only [mildSolLevy_def] using intervalIntegrable_volterra_pathMildSol hgap.N_pos hF
        (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ)
        (locallyIntegrable_ouLevyPath hα1 hα2 ωπ) (spectralBeta_mem A hF hgap) x ht)
    (fun ωπ _ hv_c hv_m ↦ eq_mildSolLevy_of_isMild hF hα1 hα2 ωπ hv_c hv_m)

/-- Theorem 4.1 (`\label{th:3-4.1}`), Part 1: $\mathscr{M}^\alpha(\omega_{\ell^\alpha})$ is a
Lipschitz inertial manifold for the transformed $\alpha$-stable equation `(3-2.4)`. -/
theorem isLipschitzInertialManifold_manifoldLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    IsLipschitzInertialManifold (levyShift α) (mildSolLevy A σ F α)
      (manifoldLevy A hF hgap hα1 hα2) where
  toIsInvariantRandomSet := isInvariantRandomSet_manifoldLevy A hF hgap hα1 hα2
  isLipschitzGraph := ⟨lowModeSubspace A σ N, highModeSubspace A σ N, inferInstance,
    isCompl_low_high A σ N, psiLevy A hF hgap hα1 hα2, fun _ ↦ rfl,
    fun ωπ ↦ ⟨_, lipschitzWith_psiLevy A hF hgap hα1 hα2 ωπ⟩⟩
  exp_attracting :=
    (hasAsymptoticCompleteness_manifoldLevy A hF hgap hα1 hα2).isExponentiallyAttracting
      (isInvariantRandomSet_manifoldLevy A hF hgap hα1 hα2)

/-- Theorem 4.1 (`\label{th:3-4.1}`), Part 2: $\widetilde{\mathscr{M}}^\alpha(\omega_{\ell^\alpha})$
is a Lipschitz inertial manifold for the $\alpha$-stable SDE `(3-1.2)`. -/
theorem isLipschitzInertialManifold_conjManifoldLevy {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    IsLipschitzInertialManifold (levyShift α) (sdeSolLevy A σ F α)
      (conjManifoldLevy A hF hgap hα1 hα2) where
  toIsInvariantRandomSet := isInvariantRandomSet_conjManifoldLevy A hF hgap hα1 hα2
  isLipschitzGraph := ⟨lowModeSubspace A σ N, highModeSubspace A σ N, inferInstance,
    isCompl_low_high A σ N, conjPsiLevy A hF hgap hα1 hα2, fun _ ↦ rfl,
    fun ωπ ↦ ⟨_, lipschitzWith_conjPsiLevy A hF hgap hα1 hα2 ωπ⟩⟩
  exp_attracting :=
    (hasAsymptoticCompleteness_conjManifoldLevy A hF hgap hα1 hα2).isExponentiallyAttracting
      (isInvariantRandomSet_conjManifoldLevy A hF hgap hα1 hα2)

/-- Theorem 4.1 (`\label{th:3-4.1}`), Step 5: $C^1$ smoothness of
$\psi^\alpha(\omega_{\ell^\alpha}, \cdot)$ when $F \in C^1$. -/
theorem contDiff_psiLevy (hFC1 : ContDiff ℝ 1 F) {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) : ContDiff ℝ 1 (psiLevy A hF hgap hα1 hα2 ωπ) :=
  contDiff_lpGraphMap_spectralBeta A hF hFC1 hgap (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
    (fun T _ ↦ (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ).bddAbove_abs_Icc (-T) 0)

/-- Theorem 4.1 (`\label{th:3-4.1}`), Step 5: $C^1$ smoothness of
$\tilde{\psi}^\alpha(\omega_{\ell^\alpha}, \cdot)$ when $F \in C^1$. -/
theorem contDiff_conjPsiLevy (hFC1 : ContDiff ℝ 1 F) {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ωπ : LevySampleSpace) : ContDiff ℝ 1 (conjPsiLevy A hF hgap hα1 hα2 ωπ) :=
  contDiff_conjGraphMap_spectralBeta A hF hFC1 hgap (locallyIntegrable_ouLevyPath hα1 hα2 ωπ)
    (fun T _ ↦ (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ).bddAbove_abs_Icc (-T) 0)
    (ouLevyPath α ωπ 0)

/-- Theorem 4.1 (`\label{th:3-4.1}`), Part 3: when $F \in C^1$,
$\mathscr{M}^\alpha(\omega_{\ell^\alpha})$ is a $C^1$ inertial manifold for `(3-2.4)`. -/
theorem isC1InertialManifold_manifoldLevy (hFC1 : ContDiff ℝ 1 F) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) :
    IsC1InertialManifold (levyShift α) (mildSolLevy A σ F α)
      (manifoldLevy A hF hgap hα1 hα2) where
  toIsInvariantRandomSet := isInvariantRandomSet_manifoldLevy A hF hgap hα1 hα2
  isC1Graph := ⟨lowModeSubspace A σ N, highModeSubspace A σ N, inferInstance,
    isCompl_low_high A σ N, psiLevy A hF hgap hα1 hα2, fun _ ↦ rfl,
    contDiff_psiLevy A hF hgap hFC1 hα1 hα2⟩
  exp_attracting :=
    (isLipschitzInertialManifold_manifoldLevy A hF hgap hα1 hα2).exp_attracting

/-- Theorem 4.1 (`\label{th:3-4.1}`), Part 4: when $F \in C^1$,
$\widetilde{\mathscr{M}}^\alpha(\omega_{\ell^\alpha})$ is a $C^1$ inertial manifold for
`(3-1.2)`. -/
theorem isC1InertialManifold_conjManifoldLevy (hFC1 : ContDiff ℝ 1 F) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) :
    IsC1InertialManifold (levyShift α) (sdeSolLevy A σ F α)
      (conjManifoldLevy A hF hgap hα1 hα2) where
  toIsInvariantRandomSet := isInvariantRandomSet_conjManifoldLevy A hF hgap hα1 hα2
  isC1Graph := ⟨lowModeSubspace A σ N, highModeSubspace A σ N, inferInstance,
    isCompl_low_high A σ N, conjPsiLevy A hF hgap hα1 hα2, fun _ ↦ rfl,
    contDiff_conjPsiLevy A hF hgap hFC1 hα1 hα2⟩
  exp_attracting :=
    (isLipschitzInertialManifold_conjManifoldLevy A hF hgap hα1 hα2).exp_attracting

/-! ### 4. Theorem 4.2 (`\label{th:3-4.2}`): Brownian Inertial Manifolds -/

/-- Quantitative Lipschitz estimate for $\psi(\omega, \cdot)$ (Theorem 4.2). -/
theorem norm_psiBrownian_sub_le (ωπ : LevySampleSpace) (ξ₁ ξ₂ : lowModeSubspace A σ N) :
    ‖psiBrownian A hF hgap ωπ ξ₁ - psiBrownian A hF hgap ωπ ξ₂‖ ≤
      (μ / (2 * (1 - μ))) * ‖ξ₁ - ξ₂‖ :=
  norm_lpGraphMap_sub_le_spectralBeta A hF (locallyIntegrable_ouBrownianPath ωπ) hgap ξ₁ ξ₂

theorem lipschitzWith_psiBrownian (ωπ : LevySampleSpace) :
    LipschitzWith
      ⟨μ / (2 * (1 - μ)), div_nonneg hgap.μ_mem.1.le (by linarith [hgap.μ_mem.2])⟩
      (psiBrownian A hF hgap ωπ) :=
  LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_psiBrownian_sub_le A hF hgap ωπ ξ₁ ξ₂

theorem lipschitzWith_conjPsiBrownian (ωπ : LevySampleSpace) :
    LipschitzWith
      ⟨μ / (2 * (1 - μ)), div_nonneg hgap.μ_mem.1.le (by linarith [hgap.μ_mem.2])⟩
      (conjPsiBrownian A hF hgap ωπ) :=
  lipschitzWith_conjGraphMap (ouBrownianPath ωπ 0) (lipschitzWith_psiBrownian A hF hgap ωπ)

theorem measurable_psiBrownian : Measurable (Function.uncurry (psiBrownian A hF hgap)) :=
  measurable_lpGraphMap A hgap.N_pos hF measurable_uncurry_ouBrownianPath
    locallyIntegrable_ouBrownianPath (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap)

theorem measurable_conjPsiBrownian : Measurable (Function.uncurry (conjPsiBrownian A hF hgap)) := by
  have hz0 := measurable_ouBrownianPath_zero
  have hrew : Function.uncurry (conjPsiBrownian A hF hgap) =
      fun p : LevySampleSpace × lowModeSubspace A σ N ↦
        Real.exp (ouBrownianPath p.1 0) •
          psiBrownian A hF hgap p.1 (Real.exp (-ouBrownianPath p.1 0) • p.2) := by
    funext ⟨ωπ, ξ⟩; exact conjPsiBrownian_def A hF hgap ωπ ξ
  rw [hrew]
  exact (Real.continuous_exp.measurable.comp (hz0.comp measurable_fst)).smul
    ((measurable_psiBrownian A hF hgap).comp (measurable_fst.prodMk
      ((Real.continuous_exp.measurable.comp (hz0.comp measurable_fst).neg).smul measurable_snd)))

theorem isInvariantRandomSet_manifoldBrownian :
    IsInvariantRandomSet brownianShift (mildSolBrownian A σ F)
      (manifoldBrownian A hF hgap) where
  toIsRandomSet := isRandomSet_lpGraph A hgap.N_pos hF measurable_uncurry_ouBrownianPath
    locallyIntegrable_ouBrownianPath (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap)
  forward_invariant s ωπ x hx := by
    rw [manifoldBrownian_def, mem_randomGraphSet_iff] at hx
    rcases hx with ⟨ξ, rfl⟩
    have hloc := locallyBoundedMeasurable_ouBrownianPath ωπ
    have hz_loc := locallyIntegrable_ouBrownianPath ωπ
    let v : ℝ → FractionalPowerSpace A σ := fun t ↦ pathMildSol A σ F (ouBrownianPath ωπ)
      ((ξ : FractionalPowerSpace A σ) +
        (psiBrownian A hF hgap ωπ ξ : FractionalPowerSpace A σ)) t
    have hv_cont : ContinuousOn v (Set.Icc 0 (s : ℝ)) :=
      ((isGlobalPathMildSol_def _ _ _ _ _ _).mp
        (isGlobalPathMildSol_pathMildSol hF hloc _)).1.mono fun _ ht ↦ ht.1
    have hv0 : v 0 = (ξ : FractionalPowerSpace A σ) +
        (lpGraphMap A hgap.N_pos hF hz_loc (spectralBeta_mem A hF hgap)
          (spectralBeta_contr A hF hgap) ξ : FractionalPowerSpace A σ) :=
      pathMildSol_zero hF hloc _
    have hinv := lpGraphMap_forward_invariant A hgap.N_pos hF hz_loc
      (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) s.2 hv_cont hv0
      (fun t ht ↦ by
        simpa [v, sub_zero, conjDriftVal_eq_conjDrift] using
          projP_pathMildSol_eq hF hloc N _ le_rfl ht.1)
      (fun τ t hτ hτt _ ↦ by
        simpa [v, conjDriftVal_eq_conjDrift] using projQ_pathMildSol_eq hF hloc N _ hτ hτt)
    rw [manifoldBrownian_def, mem_randomGraphSet_iff]
    refine ⟨projPSub A σ N (v (s : ℝ)), ?_⟩
    have hsh : (fun r ↦ ouBrownianPath ωπ (r + (s : ℝ))) =
        ouBrownianPath (brownianShift (s : ℝ) ωπ) :=
      funext fun r ↦ (ouBrownianPath_shift (s : ℝ) r ωπ).symm
    rw [mildSolBrownian_def]
    refine hinv.trans (congrArg _ (congrArg Subtype.val ?_))
    simp only [psiBrownian_def]
    congr! 1

theorem isInvariantRandomSet_conjManifoldBrownian :
    IsInvariantRandomSet brownianShift (sdeSolBrownian A σ F)
      (conjManifoldBrownian A hF hgap) := by
  rw [sdeSolBrownian_def]
  exact isInvariantRandomSet_conjGraph measurable_ouBrownianPath_zero
    (fun ωπ ↦ (lipschitzWith_psiBrownian A hF hgap ωπ).continuous)
    (measurable_psiBrownian A hF hgap)
    (isInvariantRandomSet_manifoldBrownian A hF hgap)

theorem hasAsymptoticCompleteness_manifoldBrownian :
    HasAsymptoticCompleteness (mildSolBrownian A σ F) (manifoldBrownian A hF hgap) :=
  hasAsymptoticCompleteness_lpGraph A hgap.N_pos hF measurable_uncurry_ouBrownianPath
    locallyIntegrable_ouBrownianPath ouBrownianPath_tendsto_integral_div_atTop
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap)
    (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) hgap.μ_mem.2
    (fun x ↦ (isRandomDynamicalSystem_mildSolBrownian hF).measurable_uncurry.comp
      (((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst).prodMk
        measurable_const))
    (continuousOn_mildSolBrownian hF)
    (fun ωπ x t ht ↦ mildSolBrownian_eq hF ωπ x ht)
    (fun ωπ x t ht ↦ by
      simpa only [mildSolBrownian_def] using intervalIntegrable_volterra_pathMildSol hgap.N_pos hF
        (locallyBoundedMeasurable_ouBrownianPath ωπ)
        (locallyIntegrable_ouBrownianPath ωπ) (spectralBeta_mem A hF hgap) x ht)
    (fun ωπ _ hv_c hv_m ↦ eq_mildSolBrownian_of_isMild hF ωπ hv_c hv_m)

theorem hasAsymptoticCompleteness_conjManifoldBrownian :
    HasAsymptoticCompleteness (sdeSolBrownian A σ F) (conjManifoldBrownian A hF hgap) := by
  rw [sdeSolBrownian_def]
  exact hasAsymptoticCompleteness_conjGraph A hgap.N_pos hF measurable_uncurry_ouBrownianPath
    locallyIntegrable_ouBrownianPath
    (fun t ωπ ↦ by rw [ouBrownianPath_shift (t : ℝ) 0 ωπ, zero_add])
    (fun ωπ t _ ↦ (continuous_ouBrownianPath ωπ).continuousWithinAt)
    (fun ωπ T _ ↦ bddAbove_ouBrownianPath_Icc ωπ T)
    ouBrownianPath_tendsto_div_atTop
    ouBrownianPath_tendsto_integral_div_atTop
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap)
    (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap) hgap.μ_mem.2
    (isRandomDynamicalSystem_mildSolBrownian hF).measurable_uncurry
    (continuousOn_mildSolBrownian hF)
    (fun ωπ x t ht ↦ mildSolBrownian_eq hF ωπ x ht)
    (fun ωπ x t ht ↦ by
      simpa only [mildSolBrownian_def] using intervalIntegrable_volterra_pathMildSol hgap.N_pos hF
        (locallyBoundedMeasurable_ouBrownianPath ωπ)
        (locallyIntegrable_ouBrownianPath ωπ) (spectralBeta_mem A hF hgap) x ht)
    (fun ωπ _ hv_c hv_m ↦ eq_mildSolBrownian_of_isMild hF ωπ hv_c hv_m)

/-- Theorem 4.2 (`\label{th:3-4.2}`), Part 1: $\mathscr{M}(\omega)$ is a Lipschitz inertial
manifold for the transformed Brownian equation `(3-2.5)`. -/
theorem isLipschitzInertialManifold_manifoldBrownian :
    IsLipschitzInertialManifold brownianShift (mildSolBrownian A σ F)
      (manifoldBrownian A hF hgap) where
  toIsInvariantRandomSet := isInvariantRandomSet_manifoldBrownian A hF hgap
  isLipschitzGraph := ⟨lowModeSubspace A σ N, highModeSubspace A σ N, inferInstance,
    isCompl_low_high A σ N, psiBrownian A hF hgap, fun _ ↦ rfl,
    fun ωπ ↦ ⟨_, lipschitzWith_psiBrownian A hF hgap ωπ⟩⟩
  exp_attracting := (hasAsymptoticCompleteness_manifoldBrownian A hF hgap).isExponentiallyAttracting
    (isInvariantRandomSet_manifoldBrownian A hF hgap)

/-- Theorem 4.2 (`\label{th:3-4.2}`), Part 2: $\widetilde{\mathscr{M}}(\omega)$ is a Lipschitz
inertial manifold for the Brownian SDE `(3-1.3)`. -/
theorem isLipschitzInertialManifold_conjManifoldBrownian :
    IsLipschitzInertialManifold brownianShift (sdeSolBrownian A σ F)
      (conjManifoldBrownian A hF hgap) where
  toIsInvariantRandomSet := isInvariantRandomSet_conjManifoldBrownian A hF hgap
  isLipschitzGraph := ⟨lowModeSubspace A σ N, highModeSubspace A σ N, inferInstance,
    isCompl_low_high A σ N, conjPsiBrownian A hF hgap, fun _ ↦ rfl,
    fun ωπ ↦ ⟨_, lipschitzWith_conjPsiBrownian A hF hgap ωπ⟩⟩
  exp_attracting :=
    (hasAsymptoticCompleteness_conjManifoldBrownian A hF hgap).isExponentiallyAttracting
      (isInvariantRandomSet_conjManifoldBrownian A hF hgap)

/-- Theorem 4.2 (`\label{th:3-4.2}`), $C^1$ smoothness of $\psi(\omega, \cdot)$ when $F \in C^1$. -/
theorem contDiff_psiBrownian (hFC1 : ContDiff ℝ 1 F) (ωπ : LevySampleSpace) :
    ContDiff ℝ 1 (psiBrownian A hF hgap ωπ) :=
  contDiff_lpGraphMap_spectralBeta A hF hFC1 hgap (locallyIntegrable_ouBrownianPath ωπ)
    (fun T _ ↦ (locallyBoundedMeasurable_ouBrownianPath ωπ).bddAbove_abs_Icc (-T) 0)

/-- Theorem 4.2 (`\label{th:3-4.2}`), $C^1$ smoothness of $\tilde{\psi}(\omega, \cdot)$ when
$F \in C^1$. -/
theorem contDiff_conjPsiBrownian (hFC1 : ContDiff ℝ 1 F) (ωπ : LevySampleSpace) :
    ContDiff ℝ 1 (conjPsiBrownian A hF hgap ωπ) :=
  contDiff_conjGraphMap_spectralBeta A hF hFC1 hgap (locallyIntegrable_ouBrownianPath ωπ)
    (fun T _ ↦ (locallyBoundedMeasurable_ouBrownianPath ωπ).bddAbove_abs_Icc (-T) 0)
    (ouBrownianPath ωπ 0)

/-- Theorem 4.2 (`\label{th:3-4.2}`), Part 3: when $F \in C^1$, $\mathscr{M}(\omega)$ is a $C^1$
inertial manifold for `(3-2.5)`. -/
theorem isC1InertialManifold_manifoldBrownian (hFC1 : ContDiff ℝ 1 F) :
    IsC1InertialManifold brownianShift (mildSolBrownian A σ F)
      (manifoldBrownian A hF hgap) where
  toIsInvariantRandomSet := isInvariantRandomSet_manifoldBrownian A hF hgap
  isC1Graph := ⟨lowModeSubspace A σ N, highModeSubspace A σ N, inferInstance,
    isCompl_low_high A σ N, psiBrownian A hF hgap, fun _ ↦ rfl,
    contDiff_psiBrownian A hF hgap hFC1⟩
  exp_attracting := (isLipschitzInertialManifold_manifoldBrownian A hF hgap).exp_attracting

/-- Theorem 4.2 (`\label{th:3-4.2}`), Part 4: when $F \in C^1$, $\widetilde{\mathscr{M}}(\omega)$
is a $C^1$ inertial manifold for `(3-1.3)`. -/
theorem isC1InertialManifold_conjManifoldBrownian (hFC1 : ContDiff ℝ 1 F) :
    IsC1InertialManifold brownianShift (sdeSolBrownian A σ F)
      (conjManifoldBrownian A hF hgap) where
  toIsInvariantRandomSet := isInvariantRandomSet_conjManifoldBrownian A hF hgap
  isC1Graph := ⟨lowModeSubspace A σ N, highModeSubspace A σ N, inferInstance,
    isCompl_low_high A σ N, conjPsiBrownian A hF hgap, fun _ ↦ rfl,
    contDiff_conjPsiBrownian A hF hgap hFC1⟩
  exp_attracting := (isLipschitzInertialManifold_conjManifoldBrownian A hF hgap).exp_attracting

end CoupledManifolds

end Papers.arxiv_2511_18461
