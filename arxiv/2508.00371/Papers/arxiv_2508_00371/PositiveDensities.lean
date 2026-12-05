module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2508_00371.AlphaConnections

import Mathlib.Analysis.Calculus.MeanValue

/-!
# The $\alpha$-Fisher–Rao Metric and Flatness on $\mathrm{Dens}_+(M)$ (`arXiv:2508.00371`)

Section 3.1 of Bauer, Le Brigant, and Maor (`arXiv:2508.00371v1`), formalized under standard Lean
axioms:

1. **Riemannian metric and invariance**: `isDensRiemannianMetric_alphaFisherRaoMetric`,
   $\mathrm{Diff}_\lambda(M)$-invariance
   (`alphaFisherRaoMetric_mpushforward_of_isVolumePreserving`), and full
   $\mathrm{Diff}_+(M)$-invariance iff $\alpha = 0$ (`alphaFisherRaoMetric_mpushforward_iff`).
2. **Levi-Civita connection and uniqueness**: `isDensLeviCivita_alphaFisherRao_densAlphaConn`,
   Koszul uniqueness `IsDensLeviCivita.unique`, and `eq_densAlphaConn_of_isDensLeviCivita`.
3. **Conservation of $G^\alpha$-energy along geodesics**: pointwise constancy of the energy
   integrand, `alphaFisherRaoMetric_energy_const_of_isDensAlphaGeodesic`,
   `hasDerivWithinAt_alphaFisherRaoMetric_energy_of_isDensAlphaGeodesic`, and
   `hasDerivAt_alphaFisherRaoMetric_energy_of_mem_interior`.
4. **Flat $L^2(\lambda)$ pullback map $\Phi_\alpha$**: `densPhiAlpha`, `densPhiAlphaDeriv`,
   `hasDerivAt_densPhiAlpha_densRay`, `l2Metric_densPhiAlphaDeriv_eq_alphaFisherRaoMetric`,
   explicit inverses, exact ranges (`Set.univ` for $\alpha = 1$, positive smooth functions for
   $\alpha \ne 1$), equivalences `densPhiAlphaEquiv_one`, `densPhiAlphaEquiv_ne_one`,
   `densPhiAlphaDerivLinearEquiv`, and flatness `densCurvature_alphaFisherRao_eq_zero`.

## Source correspondence

- `arXiv:2508.00371v1` (`alpha_v2.tex`, Section 3.1, lines 373–520):
  - Remark 3.2 (lines 385–394): `isDensRiemannianMetric_alphaFisherRaoMetric`,
    `alphaFisherRaoMetric_mpushforward_of_isVolumePreserving`,
    `alphaFisherRaoMetric_mpushforward_iff`.
  - Theorem 3.3 (`\label{thm:alphaFR_connection_dens}`, lines 398–405):
    `isDensLeviCivita_alphaFisherRao_densAlphaConn`, `IsDensLeviCivita.unique`.
  - Corollary 3.4 (lines 482–490): `alphaFisherRaoMetric_energy_const_of_isDensAlphaGeodesic`,
    `hasDerivWithinAt_alphaFisherRaoMetric_energy_of_isDensAlphaGeodesic`,
    `hasDerivAt_alphaFisherRaoMetric_energy_of_mem_interior`.
  - Theorem 3.5 (`\label{thm:explicit_dens}`, lines 494–520): `densPhiAlpha`, `densPhiAlphaDeriv`,
    `hasDerivAt_densPhiAlpha_densRay`, `l2Metric_densPhiAlphaDeriv_eq_alphaFisherRaoMetric`,
    `range_densPhiAlpha_one`, `range_densPhiAlpha_ne_one`, `densPhiAlphaEquiv_one`,
    `densPhiAlphaEquiv_ne_one`, `densPhiAlphaDerivLinearEquiv`,
    `densCurvature_alphaFisherRao_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section PositiveDensitiesSec

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

private lemma one_sub_ne_zero {α : ℝ} (hα : α ≠ 1) : 1 - α ≠ 0 :=
  sub_ne_zero.mpr hα.symm

private lemma sign_one_sub_sq {α : ℝ} (hα : α ≠ 1) :
    Real.sign (1 - α) * Real.sign (1 - α) = 1 := by
  rcases lt_or_gt_of_ne (one_sub_ne_zero hα) with hlt | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · rw [Real.sign_of_pos hgt]; norm_num

private lemma two_div_abs_mul_half {α : ℝ} (hα : α ≠ 1) :
    (2 / |1 - α|) * ((1 - α) / 2) = Real.sign (1 - α) := by
  rcases lt_or_gt_of_ne (one_sub_ne_zero hα) with hlt | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; field_simp [hlt.ne]
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; field_simp [hgt.ne']

private lemma isConst_of_hasDerivAt_zero_convex' {f : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hd : ∀ t ∈ S, HasDerivAt f 0 t) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ S) (ht₁ : t₁ ∈ S) : f t₁ = f t₀ := by
  rcases eq_or_ne t₁ t₀ with rfl | hne
  · rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Icc t₁ t₀ ⊆ S := hS.ordConnected.out ht₁ ht₀
      have hcont : ContinuousOn f (Icc t₁ t₀) :=
        fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont
        fun t ht ↦ hd t (hsub (Ioo_subset_Icc_self ht))
      have h0 : (f t₀ - f t₁) / (t₀ - t₁) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      exact (sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr hlt.ne'))).symm
    · have hsub : Icc t₀ t₁ ⊆ S := hS.ordConnected.out ht₀ ht₁
      have hcont : ContinuousOn f (Icc t₀ t₁) :=
        fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hgt hcont
        fun t ht ↦ hd t (hsub (Ioo_subset_Icc_self ht))
      have h0 : (f t₁ - f t₀) / (t₁ - t₀) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr hgt.ne'))

/-! ### Riemannian metric and invariance properties of $G^\alpha$ -/

/-- The $\alpha$-Fisher–Rao metric is a smooth Riemannian metric on $\mathrm{Dens}_+(M)$. -/
theorem isDensRiemannianMetric_alphaFisherRaoMetric [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o) :
    IsDensRiemannianMetric o (alphaFisherRaoMetric o α lam) where
  symm := alphaFisherRaoMetric_symm o α lam
  add_left := alphaFisherRaoMetric_add_left o α lam
  smul_left := alphaFisherRaoMetric_smul_left o α lam
  pos_def μ _ ha := alphaFisherRaoMetric_self_pos o α lam μ ha
  contDiffAt_plane μ a b u v hu hv := by
    let P : ℝ × ℝ → PositiveDensity o := fun p ↦ densPlane o μ a b p.1 p.2
    have hP : IsSmoothDensFamilyAt o P (0, 0) :=
      (isSmoothDensFamilyAt_def o P (0, 0)).mpr (isSmoothFormFamilyAt_densPlane o μ a b)
    exact hP.contDiffAt_alphaFisherRaoMetric α lam
      (hu.smooth_comp P (0, 0) hP) (hv.smooth_comp P (0, 0) hP)

/-- Invariance of the $\alpha$-Fisher–Rao metric under $\lambda$-preserving orientation-preserving
diffeomorphisms $\varphi \in \mathrm{Diff}_\lambda(M)$. -/
theorem alphaFisherRaoMetric_mpushforward_of_isVolumePreserving [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
    (hvol : IsVolumePreserving o φ lam)
    (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    alphaFisherRaoMetric o α lam (μ.mpushforward φ hφ)
      (Manifold.mpushforward φ a) (Manifold.mpushforward φ b) =
      alphaFisherRaoMetric o α lam μ a b := by
  have hlam : lam.mpushforward φ hφ = lam :=
    PositiveDensity.ext (by
      rw [PositiveDensity.toSmoothForm_mpushforward, (isVolumePreserving_iff o φ lam).mp hvol])
  rw [alphaFisherRaoMetric_def, alphaFisherRaoMetric_def]
  have hform : integralTopForm o (SmoothForm.funSMulₗ
      (smoothRpow (smoothTopFormRatio o (μ.mpushforward φ hφ).toSmoothForm lam)
        (smoothTopFormRatio_pos o (μ.mpushforward φ hφ) lam) (-α - 1) *
        smoothTopFormRatio o (Manifold.mpushforward φ a) lam *
        smoothTopFormRatio o (Manifold.mpushforward φ b) lam) lam.toSmoothForm).1 =
      integralTopForm o (SmoothForm.funSMulₗ
        (smoothRpow (smoothTopFormRatio o (μ.mpushforward φ hφ).toSmoothForm lam)
          (smoothTopFormRatio_pos o (μ.mpushforward φ hφ) lam) (-α - 1) *
          smoothTopFormRatio o (Manifold.mpushforward φ a) lam *
          smoothTopFormRatio o (Manifold.mpushforward φ b) lam)
        (Manifold.mpushforward φ lam.toSmoothForm)).1 := by
    rw [(isVolumePreserving_iff o φ lam).mp hvol]
  rw [hform, integralTopForm_funSMulₗ_mpushforward o φ hφ]
  refine integralTopForm_funSMulₗ_congr o lam.toSmoothForm fun x ↦ ?_
  have hratio (η : SmoothForm I M ℝ k) :
      smoothTopFormRatio o (Manifold.mpushforward φ η) lam (φ.toContMDiffMap x) =
        smoothTopFormRatio o η lam x := by
    nth_rw 1 [← hlam]
    change smoothTopFormRatio o (Manifold.mpushforward φ η) (lam.mpushforward φ hφ) (φ x) = _
    rw [smoothTopFormRatio_mpushforward o φ hφ η lam (φ x), φ.symm_apply_apply]
  simp only [ContMDiffMap.comp_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply,
    PositiveDensity.toSmoothForm_mpushforward, hratio]

/-- The $\alpha$-Fisher–Rao metric is invariant under all orientation-preserving diffeomorphisms
$\mathrm{Diff}_+(M)$ if and only if $\alpha = 0$. -/
theorem alphaFisherRaoMetric_mpushforward_iff [NeZero k] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [Nonempty M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o) :
    (∀ (φ : Diff I M ∞) (hφ : Diffeomorph.IsOrientationPreserving o o φ)
      (μ : PositiveDensity o) (a b : SmoothForm I M ℝ k),
      alphaFisherRaoMetric o α lam (μ.mpushforward φ hφ)
        (Manifold.mpushforward φ a) (Manifold.mpushforward φ b) =
        alphaFisherRaoMetric o α lam μ a b) ↔ α = 0 := by
  refine ⟨fun hinv ↦ by_contra fun hα ↦ ?_, fun hα φ hφ μ a b ↦ ?_⟩
  · obtain ⟨φ, hφ, hnotvol⟩ := exists_not_isVolumePreserving o lam
    let lam' : PositiveDensity o := lam.mpushforward φ hφ
    let J : C^∞⟮I, M; ℝ⟯ := smoothTopFormRatio o lam'.toSmoothForm lam
    have hJ_pos : ∀ y, 0 < J y := smoothTopFormRatio_pos o lam' lam
    obtain ⟨y₀, hy₀⟩ : ∃ y, J y ≠ 1 := by
      by_contra hall
      push Not at hall
      have hJ1 : J = 1 := ContMDiffMap.ext hall
      apply hnotvol
      rw [isVolumePreserving_iff, ← PositiveDensity.toSmoothForm_mpushforward (hφ := hφ)]
      have hfun := funSMulₗ_smoothTopFormRatio o lam'.toSmoothForm lam
      change SmoothForm.funSMulₗ J lam.toSmoothForm = lam'.toSmoothForm at hfun
      rw [hJ1] at hfun
      rw [← hfun]
      ext x v
      rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply]
      simp
    let w : C^∞⟮I, M; ℝ⟯ := (smoothRpow J hJ_pos (-α)).comp φ.toContMDiffMap - 1
    let x₀ : M := φ.symm y₀
    have hw_ne : w x₀ ≠ 0 := by
      intro hw0
      have hpow : J y₀ ^ (-α) = 1 := by
        have h1 : J (φ x₀) ^ (-α) - 1 = 0 := by
          simpa [w, ContMDiffMap.comp_apply, smoothRpow_apply] using hw0
        rw [φ.apply_symm_apply] at h1
        linarith
      rw [Real.rpow_def_of_pos (hJ_pos y₀), Real.exp_eq_one_iff, mul_eq_zero] at hpow
      rcases hpow with hlog | hneg
      · exact hy₀ ((Real.log_eq_zero.mp hlog).resolve_left (hJ_pos y₀).ne'
          |>.resolve_right (by linarith [hJ_pos y₀]))
      · exact hα (neg_eq_zero.mp hneg)
    have hdiff_zero (η : C^∞⟮I, M; ℝ⟯) :
        integralTopForm o (SmoothForm.funSMulₗ (w * (η * η)) lam.toSmoothForm).1 = 0 := by
      let a : SmoothForm I M ℝ k := SmoothForm.funSMulₗ η lam.toSmoothForm
      have heq := hinv φ hφ lam a a
      have hrhs : alphaFisherRaoMetric o α lam lam a a =
          integralTopForm o (SmoothForm.funSMulₗ (η * η) lam.toSmoothForm).1 := by
        rw [alphaFisherRaoMetric_eq_integral_mu]
        refine integralTopForm_funSMulₗ_congr o lam.toSmoothForm fun x ↦ ?_
        simp [a, smoothTopFormRatio_self, smoothTopFormRatio_funSMulₗ, smoothRpow_apply]
      have hlhs : alphaFisherRaoMetric o α lam lam' (Manifold.mpushforward φ a)
          (Manifold.mpushforward φ a) =
          integralTopForm o (SmoothForm.funSMulₗ
            ((smoothRpow J hJ_pos (-α)).comp φ.toContMDiffMap * (η * η))
            lam.toSmoothForm).1 := by
        rw [alphaFisherRaoMetric_eq_integral_mu]
        have hstep : SmoothForm.funSMulₗ
            (smoothRpow (smoothTopFormRatio o lam'.toSmoothForm lam)
              (smoothTopFormRatio_pos o lam' lam) (-α) *
              smoothTopFormRatio o (Manifold.mpushforward φ a) lam' *
              smoothTopFormRatio o (Manifold.mpushforward φ a) lam') lam'.toSmoothForm =
            SmoothForm.funSMulₗ
              (smoothRpow (smoothTopFormRatio o lam'.toSmoothForm lam)
                (smoothTopFormRatio_pos o lam' lam) (-α) *
                smoothTopFormRatio o (Manifold.mpushforward φ a) lam' *
                smoothTopFormRatio o (Manifold.mpushforward φ a) lam')
              (Manifold.mpushforward φ lam.toSmoothForm) :=
          congrArg _ (PositiveDensity.toSmoothForm_mpushforward lam φ hφ)
        rw [hstep, integralTopForm_funSMulₗ_mpushforward o φ hφ]
        refine integralTopForm_funSMulₗ_congr o lam.toSmoothForm fun x ↦ ?_
        have har : smoothTopFormRatio o (Manifold.mpushforward φ a) lam'
            (φ.toContMDiffMap x) = η x := by
          change smoothTopFormRatio o (Manifold.mpushforward φ a) lam' (φ x) = η x
          rw [smoothTopFormRatio_mpushforward o φ hφ a lam (φ x), φ.symm_apply_apply]
          simp [a, smoothTopFormRatio_funSMulₗ]
        simp only [ContMDiffMap.comp_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply,
          J]
        rw [har]; ring
      have hsub : integralTopForm o (SmoothForm.funSMulₗ
          ((smoothRpow J hJ_pos (-α)).comp φ.toContMDiffMap * (η * η) - η * η)
          lam.toSmoothForm).1 = 0 := by
        rw [integralTopForm_funSMulₗ_sub, ← hlhs, ← hrhs, heq, sub_self]
      rw [← hsub]
      refine integralTopForm_funSMulₗ_congr o lam.toSmoothForm fun x ↦ ?_
      simp only [w, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_one,
        Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
      ring
    rcases lt_or_gt_of_ne hw_ne with hneg | hpos
    · have hU : IsOpen {x : M | w x < 0} := isOpen_lt (map_continuous w) continuous_const
      obtain ⟨η, hη_nn, hη_pos, hη_supp⟩ := exists_pos_smoothBump_tsupport_subset (I := I) hU hneg
      have hpos_int : 0 < integralTopForm o
          (SmoothForm.funSMulₗ ((-w) * (η * η)) lam.toSmoothForm).1 := by
        refine integralTopForm_funSMulₗ_pos lam.isPositive (fun x ↦ ?_) (x₀ := x₀) ?_
        · by_cases hx : x ∈ _root_.tsupport (η : M → ℝ)
          · have hwx : w x < 0 := hη_supp hx
            change 0 ≤ (-w x) * (η x * η x)
            exact mul_nonneg (by linarith) (mul_nonneg (hη_nn x) (hη_nn x))
          · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
            change 0 ≤ (-w x) * (η x * η x)
            simp [hη0]
        · change 0 < (-w x₀) * (η x₀ * η x₀)
          exact mul_pos (by linarith) (mul_pos hη_pos hη_pos)
      have hneg_eq : (-w) * (η * η) = (-1 : ℝ) • (w * (η * η)) := by
        ext x; simp
      rw [hneg_eq, integralTopForm_funSMulₗ_smul, hdiff_zero η, mul_zero] at hpos_int
      exact lt_irrefl 0 hpos_int
    · have hU : IsOpen {x : M | 0 < w x} := isOpen_lt continuous_const (map_continuous w)
      obtain ⟨η, hη_nn, hη_pos, hη_supp⟩ := exists_pos_smoothBump_tsupport_subset (I := I) hU hpos
      have hpos_int : 0 < integralTopForm o
          (SmoothForm.funSMulₗ (w * (η * η)) lam.toSmoothForm).1 := by
        refine integralTopForm_funSMulₗ_pos lam.isPositive (fun x ↦ ?_) (x₀ := x₀) ?_
        · by_cases hx : x ∈ _root_.tsupport (η : M → ℝ)
          · have hwx : 0 < w x := hη_supp hx
            change 0 ≤ w x * (η x * η x)
            exact mul_nonneg hwx.le (mul_nonneg (hη_nn x) (hη_nn x))
          · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
            change 0 ≤ w x * (η x * η x)
            simp [hη0]
        · change 0 < w x₀ * (η x₀ * η x₀)
          exact mul_pos hpos (mul_pos hη_pos hη_pos)
      rw [hdiff_zero η] at hpos_int
      exact lt_irrefl 0 hpos_int
  · subst hα
    rw [alphaFisherRaoMetric_zero, alphaFisherRaoMetric_zero]
    exact fisherRaoMetric_mpushforward o φ hφ μ a b

/-! ### Theorem 3.3: Levi-Civita connection of $G^\alpha$ and Koszul uniqueness -/

/-- The Amari–Čencov $\alpha$-connection `densAlphaConn o α` is a Levi-Civita connection for
`alphaFisherRaoMetric o α lam` on $\mathrm{Dens}_+(M)$. -/
theorem isDensLeviCivita_alphaFisherRao_densAlphaConn [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o) :
    IsDensLeviCivita o (alphaFisherRaoMetric o α lam) (densAlphaConn o α) :=
  (isDensLeviCivita_def o _ _).mpr
    ⟨isDensTorsionFree_densAlphaConn o α, isDensMetricCompatible_densAlphaConn o α lam⟩

/-- Koszul uniqueness of the Levi-Civita connection for any Riemannian metric on
$\mathrm{Dens}_+(M)$. -/
theorem IsDensLeviCivita.unique [NeZero k] [CompactSpace M]
    {o : Manifold.Orientation I M (Fin k)}
    {G : PositiveDensity o → SmoothForm I M ℝ k → SmoothForm I M ℝ k → ℝ}
    (hG : IsDensRiemannianMetric o G)
    {nabla₁ nabla₂ : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k}
    (h₁ : IsDensLeviCivita o G nabla₁) (h₂ : IsDensLeviCivita o G nabla₂)
    {a b : PositiveDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothDensVecField o a) (hb : IsSmoothDensVecField o b)
    (μ : PositiveDensity o) :
    nabla₁ a b μ = nabla₂ a b μ := by
  rw [isDensLeviCivita_def, isDensTorsionFree_def, isDensMetricCompatible_def] at h₁ h₂
  let D (x y : PositiveDensity o → SmoothForm I M ℝ k) : SmoothForm I M ℝ k :=
    nabla₁ x y μ - nabla₂ x y μ
  have hD_symm (x y : PositiveDensity o → SmoothForm I M ℝ k)
      (hx : IsSmoothDensVecField o x) (hy : IsSmoothDensVecField o y) : D x y = D y x := by
    have hdiff : nabla₁ x y μ - nabla₁ y x μ = nabla₂ x y μ - nabla₂ y x μ :=
      (h₁.1 x y hx hy μ).trans (h₂.1 x y hx hy μ).symm
    change nabla₁ x y μ - nabla₂ x y μ = nabla₁ y x μ - nabla₂ y x μ
    rw [sub_eq_iff_eq_add] at hdiff ⊢
    rw [hdiff]
    abel
  have G_sub_left (μ₀ : PositiveDensity o) (u v w : SmoothForm I M ℝ k) :
      G μ₀ (u - v) w = G μ₀ u w - G μ₀ v w := by
    have hneg : G μ₀ (-v) w = -G μ₀ v w := by simpa using hG.smul_left μ₀ (-1) v w
    rw [sub_eq_add_neg, hG.add_left, hneg, sub_eq_add_neg]
  have G_sub_right (μ₀ : PositiveDensity o) (u v w : SmoothForm I M ℝ k) :
      G μ₀ u (v - w) = G μ₀ u v - G μ₀ u w := by
    rw [hG.symm, G_sub_left, hG.symm μ₀ u v, hG.symm μ₀ u w]
  have hcompat_eq (x y z : PositiveDensity o → SmoothForm I M ℝ k)
      (hx : IsSmoothDensVecField o x) (hy : IsSmoothDensVecField o y)
      (hz : IsSmoothDensVecField o z) :
      G μ (D x y) (z μ) + G μ (y μ) (D x z) = 0 := by
    have hd := (h₁.2 x y z hx hy hz μ).unique (h₂.2 x y z hx hy hz μ)
    dsimp only [D]
    rw [G_sub_left, G_sub_right]
    linarith
  let c₀ : SmoothForm I M ℝ k := D a b
  let c : PositiveDensity o → SmoothForm I M ℝ k := fun _ ↦ c₀
  have hc : IsSmoothDensVecField o c := isSmoothDensVecField_const o c₀
  have he1 := hcompat_eq a b c ha hb hc
  have he2 := hcompat_eq b c a hb hc ha
  have he3 := hcompat_eq c a b hc ha hb
  rw [hD_symm a c ha hc, hG.symm μ (b μ) (D c a)] at he1
  rw [hD_symm b a hb ha, hG.symm μ (c μ) (D a b)] at he2
  rw [hD_symm c b hc hb, hG.symm μ (a μ) (D b c)] at he3
  have hcc : G μ c₀ c₀ = 0 := by
    change G μ (D a b) (c μ) = 0
    linarith
  have hc0 : c₀ = 0 := by_contra fun hne ↦ (hG.pos_def μ c₀ hne).ne' hcc
  exact sub_eq_zero.mp hc0

/-- Every Levi-Civita connection of `alphaFisherRaoMetric o α lam` agrees with
`densAlphaConn o α` on smooth vector fields. -/
theorem eq_densAlphaConn_of_isDensLeviCivita [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k}
    (hLC : IsDensLeviCivita o (alphaFisherRaoMetric o α lam) nabla)
    {a b : PositiveDensity o → SmoothForm I M ℝ k}
    (ha : IsSmoothDensVecField o a) (hb : IsSmoothDensVecField o b)
    (μ : PositiveDensity o) :
    nabla a b μ = densAlphaConn o α a b μ :=
  hLC.unique (isDensRiemannianMetric_alphaFisherRaoMetric o α lam)
    (isDensLeviCivita_alphaFisherRao_densAlphaConn o α lam) ha hb μ

/-! ### Corollary 3.4: Conservation of $G^\alpha$-energy along $\nabla^{(\alpha)}$-geodesics -/

/-- Pointwise time derivative of the $G^\alpha$-energy integrand vanishes along any
$\nabla^{(\alpha)}$-geodesic on $\mathrm{Dens}_+(M)$. -/
theorem hasDerivAt_alphaFisherRaoMetric_integrand_of_isDensAlphaGeodesic [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {μ : ℝ → PositiveDensity o} {μ' μ'' : ℝ → SmoothForm I M ℝ k} {S : Set ℝ}
    (hgeo : IsDensAlphaGeodesicWith o α μ μ' μ'' S) {t : ℝ} (ht : t ∈ S) (x : M) :
    HasDerivAt (fun s ↦ (smoothTopFormRatio o (μ s).toSmoothForm lam x) ^ (-α - 1) *
        (smoothTopFormRatio o (μ' s) lam x) ^ 2) 0 t := by
  rw [isDensAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hgeo
  have h1 : HasDerivAt (fun s ↦ smoothTopFormRatio o (μ s).toSmoothForm lam x)
      (smoothTopFormRatio o (μ' t) lam x) t :=
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ _ _).mp (hgeo.1.1 t ht) x
  have h2 : HasDerivAt (fun s ↦ smoothTopFormRatio o (μ' s) lam x)
      (smoothTopFormRatio o (μ'' t) lam x) t :=
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ _ _).mp (hgeo.1.2.1 t ht) x
  have hu : 0 < smoothTopFormRatio o (μ t).toSmoothForm lam x :=
    smoothTopFormRatio_pos o (μ t) lam x
  have hacc : smoothTopFormRatio o (μ'' t) lam x =
      ((1 + α) / 2) * (smoothTopFormRatio o (μ' t) lam x /
        smoothTopFormRatio o (μ t).toSmoothForm lam x) *
        smoothTopFormRatio o (μ' t) lam x := by
    rw [hgeo.2 t ht, smoothTopFormRatio_smul, smoothTopFormRatio_funSMulₗ_left]
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, smoothTopFormRatio_eq_div o (μ' t) (μ t) lam x]
    ring
  have hd := (h1.rpow_const (p := -α - 1) (Or.inl hu.ne')).mul (h2.pow 2)
  refine hd.congr_deriv ?_
  rw [hacc, Real.rpow_sub_one hu.ne']
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hu.ne']
  ring

/-- Along any $\nabla^{(\alpha)}$-geodesic on a convex time domain `S`, the instantaneous
$G^\alpha$-energy $G^\alpha_{\mu(t)}(\dot\mu(t), \dot\mu(t))$ is constant in time. -/
theorem alphaFisherRaoMetric_energy_const_of_isDensAlphaGeodesic [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {μ : ℝ → PositiveDensity o} {μ' μ'' : ℝ → SmoothForm I M ℝ k} {S : Set ℝ}
    (hS : Convex ℝ S) (hgeo : IsDensAlphaGeodesicWith o α μ μ' μ'' S)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    alphaFisherRaoMetric o α lam (μ t₁) (μ' t₁) (μ' t₁) =
      alphaFisherRaoMetric o α lam (μ t₂) (μ' t₂) (μ' t₂) := by
  rw [alphaFisherRaoMetric_def, alphaFisherRaoMetric_def]
  refine integralTopForm_funSMulₗ_congr o lam.toSmoothForm fun x ↦ ?_
  have hc := isConst_of_hasDerivAt_zero_convex' hS
    (fun t ht ↦ hasDerivAt_alphaFisherRaoMetric_integrand_of_isDensAlphaGeodesic
      o α lam hgeo ht x) ht₂ ht₁
  simpa only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply, sq, mul_assoc] using hc

/-- The $G^\alpha$-energy has zero within-derivative on a convex domain `S` along any
$\nabla^{(\alpha)}$-geodesic. -/
theorem hasDerivWithinAt_alphaFisherRaoMetric_energy_of_isDensAlphaGeodesic [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {μ : ℝ → PositiveDensity o} {μ' μ'' : ℝ → SmoothForm I M ℝ k} {S : Set ℝ}
    (hS : Convex ℝ S) (hgeo : IsDensAlphaGeodesicWith o α μ μ' μ'' S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ S) :
    HasDerivWithinAt (fun t ↦ alphaFisherRaoMetric o α lam (μ t) (μ' t) (μ' t)) 0 S t₀ :=
  (hasDerivWithinAt_const t₀ S _).congr
    (fun _ ht ↦ alphaFisherRaoMetric_energy_const_of_isDensAlphaGeodesic o α lam hS hgeo ht ht₀)
    rfl

/-- At interior points of a convex domain `S`, the $G^\alpha$-energy along a
$\nabla^{(\alpha)}$-geodesic has derivative `0`. -/
theorem hasDerivAt_alphaFisherRaoMetric_energy_of_mem_interior [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {μ : ℝ → PositiveDensity o} {μ' μ'' : ℝ → SmoothForm I M ℝ k} {S : Set ℝ}
    (hS : Convex ℝ S) (hgeo : IsDensAlphaGeodesicWith o α μ μ' μ'' S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ interior S) :
    HasDerivAt (fun t ↦ alphaFisherRaoMetric o α lam (μ t) (μ' t) (μ' t)) 0 t₀ :=
  (hasDerivWithinAt_alphaFisherRaoMetric_energy_of_isDensAlphaGeodesic o α lam hS hgeo
    (interior_subset ht₀)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht₀)

/-! ### Theorem 3.5: The flat $L^2(\lambda)$ pullback map $\Phi_\alpha$ on $\mathrm{Dens}_+(M)$ -/

/-- The flat $L^2(\lambda)$ isometry $\Phi_\alpha : \mathrm{Dens}_+(M) \to C^\infty(M)$:
$\Phi_1(\mu) = \log(\mu/\lambda)$ and
$\Phi_\alpha(\mu) = \frac{2}{|1-\alpha|}(\mu/\lambda)^{(1-\alpha)/2}$ for $\alpha \ne 1$. -/
def densPhiAlpha [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) : C^∞⟮I, M; ℝ⟯ :=
  if α = 1 then
    smoothLog (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam)
  else
    (2 / |1 - α|) •
      smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2)

theorem densPhiAlpha_def [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) :
    densPhiAlpha o α lam μ =
      if α = 1 then
        smoothLog (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam)
      else
        (2 / |1 - α|) •
          smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
            (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2) := (rfl)

@[simp, grind =] theorem densPhiAlpha_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (lam μ : PositiveDensity o) :
    densPhiAlpha o 1 lam μ =
      smoothLog (smoothTopFormRatio o μ.toSmoothForm lam) (smoothTopFormRatio_pos o μ lam) := by
  rw [densPhiAlpha_def]; simp

theorem densPhiAlpha_ne_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ : PositiveDensity o) :
    densPhiAlpha o α lam μ =
      (2 / |1 - α|) •
        smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) ((1 - α) / 2) := by
  rw [densPhiAlpha_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hα

@[grind =] theorem densPhiAlpha_apply_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (lam μ : PositiveDensity o) (x : M) :
    densPhiAlpha o 1 lam μ x = Real.log (smoothTopFormRatio o μ.toSmoothForm lam x) := by
  rw [densPhiAlpha_one, smoothLog_apply]

theorem densPhiAlpha_apply_ne_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ : PositiveDensity o) (x : M) :
    densPhiAlpha o α lam μ x =
      (2 / |1 - α|) * (smoothTopFormRatio o μ.toSmoothForm lam x) ^ ((1 - α) / 2) := by
  rw [densPhiAlpha_ne_one o hα lam μ]; simp [smoothRpow_apply]

/-- For $\alpha \ne 1$, $\Phi_\alpha(\mu)$ is strictly positive everywhere on $M$. -/
theorem densPhiAlpha_pos_of_ne_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ : PositiveDensity o) (x : M) :
    0 < densPhiAlpha o α lam μ x := by
  rw [densPhiAlpha_apply_ne_one o hα lam μ x]
  exact mul_pos (div_pos two_pos (abs_pos.mpr (one_sub_ne_zero hα)))
    (Real.rpow_pos_of_pos (smoothTopFormRatio_pos o μ lam x) _)

/-- Tangent map $T_\mu \Phi_\alpha(a)$ of `densPhiAlpha` at $\mu$ in direction $a$. -/
def densPhiAlphaDeriv [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) : C^∞⟮I, M; ℝ⟯ :=
  if α = 1 then
    smoothTopFormRatio o a μ
  else
    Real.sign (1 - α) •
      (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
        (smoothTopFormRatio_pos o μ lam) (-(1 + α) / 2) *
        smoothTopFormRatio o a lam)

theorem densPhiAlphaDeriv_def [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    densPhiAlphaDeriv o α lam μ a =
      if α = 1 then
        smoothTopFormRatio o a μ
      else
        Real.sign (1 - α) •
          (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
            (smoothTopFormRatio_pos o μ lam) (-(1 + α) / 2) *
            smoothTopFormRatio o a lam) := (rfl)

@[simp, grind =] theorem densPhiAlphaDeriv_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    densPhiAlphaDeriv o 1 lam μ a = smoothTopFormRatio o a μ := by
  rw [densPhiAlphaDeriv_def]; simp

theorem densPhiAlphaDeriv_ne_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    densPhiAlphaDeriv o α lam μ a =
      Real.sign (1 - α) •
        (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
          (smoothTopFormRatio_pos o μ lam) (-(1 + α) / 2) *
          smoothTopFormRatio o a lam) := by
  rw [densPhiAlphaDeriv_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hα

@[simp, grind =] theorem densPhiAlphaDeriv_apply [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) (x : M) :
    densPhiAlphaDeriv o α lam μ a x =
      if α = 1 then
        smoothTopFormRatio o a μ x
      else
        Real.sign (1 - α) *
          ((smoothTopFormRatio o μ.toSmoothForm lam x) ^ (-(1 + α) / 2) *
            smoothTopFormRatio o a lam x) := by
  rw [densPhiAlphaDeriv_def]
  split_ifs with hα
  · rfl
  · simp [smoothRpow_apply]

/-- Directional derivative of `densPhiAlpha` along a linear ray `densRay o μ a` for all
$\alpha \in \mathbb{R}$. -/
theorem hasDerivAt_densPhiAlpha_densRay [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) (x : M) :
    HasDerivAt (fun t ↦ densPhiAlpha o α lam (densRay o μ a t) x)
      (densPhiAlphaDeriv o α lam μ a x) 0 := by
  by_cases hα : α = 1
  · subst hα
    simp_rw [densPhiAlpha_apply_one, densPhiAlphaDeriv_one]
    have hpos : 0 < smoothTopFormRatio o (densRay o μ a 0).toSmoothForm lam x := by
      rw [densRay_zero]; exact smoothTopFormRatio_pos o μ lam x
    refine ((hasDerivAt_smoothTopFormRatio_densRay o lam μ a x).log hpos.ne').congr_deriv ?_
    rw [densRay_zero, smoothTopFormRatio_eq_div o a μ lam x]
  · simp_rw [densPhiAlpha_apply_ne_one o hα, densPhiAlphaDeriv_ne_one o hα]
    have hd := (hasDerivAt_smoothRpow_densRay o lam μ a ((1 - α) / 2) x).const_mul (2 / |1 - α|)
    simp only [smoothRpow_apply] at hd
    refine hd.congr_deriv ?_
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, smoothRpow_apply]
    rw [show (1 - α) / 2 - 1 = -(1 + α) / 2 by ring, ← mul_assoc, ← mul_assoc,
      two_div_abs_mul_half hα, mul_assoc]

/-- Pullback of the flat $L^2(\lambda)$ metric on $C^\infty(M)$ along $\Phi_\alpha$ equals
$G^\alpha$ for every $\alpha \in \mathbb{R}$. -/
theorem l2Metric_densPhiAlphaDeriv_eq_alphaFisherRaoMetric [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a b : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ
      (densPhiAlphaDeriv o α lam μ a * densPhiAlphaDeriv o α lam μ b)
      lam.toSmoothForm).1 = alphaFisherRaoMetric o α lam μ a b := by
  rw [alphaFisherRaoMetric_def]
  refine integralTopForm_funSMulₗ_congr o lam.toSmoothForm fun x ↦ ?_
  have hu := smoothTopFormRatio_pos o μ lam x
  by_cases hα : α = 1
  · subst hα
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, densPhiAlphaDeriv_one, smoothRpow_apply,
      smoothTopFormRatio_eq_div o a μ lam x, smoothTopFormRatio_eq_div o b μ lam x]
    have hpow : smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 : ℝ) - 1) =
        (smoothTopFormRatio o μ.toSmoothForm lam x ^ 2)⁻¹ := by
      rw [show -(1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast]
    rw [hpow]
    field_simp [hu.ne']
  · simp only [ContMDiffMap.coe_mul, Pi.mul_apply, densPhiAlphaDeriv_apply, hα, ↓reduceIte,
      smoothRpow_apply]
    have hpow : smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) *
        smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) =
        smoothTopFormRatio o μ.toSmoothForm lam x ^ (-α - 1) := by
      rw [← Real.rpow_add hu, show -(1 + α) / 2 + -(1 + α) / 2 = -α - 1 by ring]
    calc Real.sign (1 - α) * (smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) *
            smoothTopFormRatio o a lam x) *
          (Real.sign (1 - α) * (smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) *
            smoothTopFormRatio o b lam x))
      _ = (Real.sign (1 - α) * Real.sign (1 - α)) *
          ((smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) *
            smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2)) *
            smoothTopFormRatio o a lam x * smoothTopFormRatio o b lam x) := by ring
      _ = smoothTopFormRatio o μ.toSmoothForm lam x ^ (-α - 1) *
            smoothTopFormRatio o a lam x * smoothTopFormRatio o b lam x := by
          rw [sign_one_sub_sq hα, one_mul, hpow]

/-- Inverse of `densPhiAlpha o 1 lam`: sends $f \in C^\infty(M)$ to $e^f \lambda$. -/
def densPhiAlphaInv_one (o : Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯) : PositiveDensity o :=
  ⟨SmoothForm.funSMulₗ (smoothExp f) lam.toSmoothForm,
    lam.isPositive.funSMulₗ (smoothExp_pos f)⟩

theorem densPhiAlphaInv_one_def (o : Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯) :
    densPhiAlphaInv_one o lam f =
      ⟨SmoothForm.funSMulₗ (smoothExp f) lam.toSmoothForm,
        lam.isPositive.funSMulₗ (smoothExp_pos f)⟩ := (rfl)

@[simp, grind =] theorem toSmoothForm_densPhiAlphaInv_one (o : Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯) :
    (densPhiAlphaInv_one o lam f).toSmoothForm =
      SmoothForm.funSMulₗ (smoothExp f) lam.toSmoothForm := (rfl)

/-- Inverse of `densPhiAlpha o α lam` for $\alpha \ne 1$: sends strictly positive
$f \in C^\infty(M)$ to $\left(\frac{|1-\alpha|}{2} f\right)^{2/(1-\alpha)} \lambda$. -/
def densPhiAlphaInv_ne_one (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) : PositiveDensity o :=
  ⟨SmoothForm.funSMulₗ
      (smoothRpow ((|1 - α| / 2) • f)
        (fun x ↦ mul_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hα.symm)) two_pos) (hf x))
        (2 / (1 - α)))
      lam.toSmoothForm,
    lam.isPositive.funSMulₗ (smoothRpow_pos _ _ _)⟩

theorem densPhiAlphaInv_ne_one_def (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) :
    densPhiAlphaInv_ne_one o hα lam f hf =
      ⟨SmoothForm.funSMulₗ
          (smoothRpow ((|1 - α| / 2) • f)
            (fun x ↦ mul_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hα.symm)) two_pos) (hf x))
            (2 / (1 - α)))
          lam.toSmoothForm,
        lam.isPositive.funSMulₗ (smoothRpow_pos _ _ _)⟩ := (rfl)

@[simp, grind =] theorem toSmoothForm_densPhiAlphaInv_ne_one
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) :
    (densPhiAlphaInv_ne_one o hα lam f hf).toSmoothForm =
      SmoothForm.funSMulₗ
        (smoothRpow ((|1 - α| / 2) • f)
          (fun x ↦ mul_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hα.symm)) two_pos) (hf x))
          (2 / (1 - α)))
        lam.toSmoothForm := (rfl)

@[grind =] theorem densPhiAlpha_densPhiAlphaInv_one [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯) :
    densPhiAlpha o 1 lam (densPhiAlphaInv_one o lam f) = f := by
  ext x
  rw [densPhiAlpha_apply_one, toSmoothForm_densPhiAlphaInv_one, smoothTopFormRatio_funSMulₗ,
    smoothExp_apply, Real.log_exp]

@[grind =] theorem densPhiAlphaInv_one_densPhiAlpha [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam μ : PositiveDensity o) :
    densPhiAlphaInv_one o lam (densPhiAlpha o 1 lam μ) = μ := by
  apply PositiveDensity.ext
  rw [toSmoothForm_densPhiAlphaInv_one, densPhiAlpha_one, smoothExp_smoothLog,
    funSMulₗ_smoothTopFormRatio]

@[simp, grind =] theorem densPhiAlpha_densPhiAlphaInv_ne_one [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, 0 < f x) :
    densPhiAlpha o α lam (densPhiAlphaInv_ne_one o hα lam f hf) = f := by
  have h1 : 1 - α ≠ 0 := one_sub_ne_zero hα
  have habs : |1 - α| ≠ 0 := abs_ne_zero.mpr h1
  ext x
  rw [densPhiAlpha_apply_ne_one o hα, toSmoothForm_densPhiAlphaInv_ne_one,
    smoothTopFormRatio_funSMulₗ, smoothRpow_apply]
  have hpos : 0 < ((|1 - α| / 2) • f) x :=
    mul_pos (div_pos (abs_pos.mpr h1) two_pos) (hf x)
  rw [← Real.rpow_mul hpos.le, show (2 / (1 - α)) * ((1 - α) / 2) = 1 by field_simp [h1],
    Real.rpow_one]
  change (2 / |1 - α|) * ((|1 - α| / 2) * f x) = f x
  field_simp [habs]

@[simp, grind =] theorem densPhiAlphaInv_ne_one_densPhiAlpha [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ : PositiveDensity o) :
    densPhiAlphaInv_ne_one o hα lam (densPhiAlpha o α lam μ)
      (densPhiAlpha_pos_of_ne_one o hα lam μ) = μ := by
  have h1 : 1 - α ≠ 0 := one_sub_ne_zero hα
  have habs : |1 - α| ≠ 0 := abs_ne_zero.mpr h1
  apply PositiveDensity.ext
  rw [toSmoothForm_densPhiAlphaInv_ne_one, ← funSMulₗ_smoothTopFormRatio o μ.toSmoothForm lam]
  refine congrArg (fun f ↦ SmoothForm.funSMulₗ f lam.toSmoothForm) ?_
  ext x
  rw [smoothRpow_apply]
  change ((|1 - α| / 2) * densPhiAlpha o α lam μ x) ^ (2 / (1 - α)) =
    smoothTopFormRatio o μ.toSmoothForm lam x
  rw [densPhiAlpha_apply_ne_one o hα, ← mul_assoc,
    show (|1 - α| / 2) * (2 / |1 - α|) = 1 by field_simp [habs], one_mul,
    ← Real.rpow_mul (smoothTopFormRatio_pos o μ lam x).le,
    show ((1 - α) / 2) * (2 / (1 - α)) = 1 by field_simp [h1], Real.rpow_one]

/-- For $\alpha = 1$, the image of $\Phi_1 : \mathrm{Dens}_+(M) \to C^\infty(M)$ is all of
$C^\infty(M)$. -/
theorem range_densPhiAlpha_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) : Set.range (densPhiAlpha o 1 lam) = Set.univ := by
  ext f
  simp only [mem_range, mem_univ, iff_true]
  exact ⟨densPhiAlphaInv_one o lam f, densPhiAlpha_densPhiAlphaInv_one o lam f⟩

/-- For $\alpha \ne 1$, the image of $\Phi_\alpha : \mathrm{Dens}_+(M) \to C^\infty(M)$ is the
open cone of strictly positive smooth functions on $M$. -/
theorem range_densPhiAlpha_ne_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam : PositiveDensity o) :
    Set.range (densPhiAlpha o α lam) = {f : C^∞⟮I, M; ℝ⟯ | ∀ x, 0 < f x} := by
  ext f
  simp only [mem_range, mem_ofPred_eq]
  refine ⟨?_, fun hf ↦ ⟨densPhiAlphaInv_ne_one o hα lam f hf,
    densPhiAlpha_densPhiAlphaInv_ne_one o hα lam f hf⟩⟩
  rintro ⟨μ, rfl⟩
  exact densPhiAlpha_pos_of_ne_one o hα lam μ

/-- Bijection $\Phi_1 : \mathrm{Dens}_+(M) \simeq C^\infty(M)$. -/
def densPhiAlphaEquiv_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) : PositiveDensity o ≃ C^∞⟮I, M; ℝ⟯ where
  toFun := densPhiAlpha o 1 lam
  invFun := densPhiAlphaInv_one o lam
  left_inv := densPhiAlphaInv_one_densPhiAlpha o lam
  right_inv := densPhiAlpha_densPhiAlphaInv_one o lam

@[simp, grind =] theorem densPhiAlphaEquiv_one_apply [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam μ : PositiveDensity o) :
    densPhiAlphaEquiv_one o lam μ = densPhiAlpha o 1 lam μ := (rfl)

@[simp, grind =] theorem densPhiAlphaEquiv_one_symm_apply [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o) (f : C^∞⟮I, M; ℝ⟯) :
    (densPhiAlphaEquiv_one o lam).symm f = densPhiAlphaInv_one o lam f := (rfl)

/-- Bijection $\Phi_\alpha : \mathrm{Dens}_+(M) \simeq \{f \in C^\infty(M) \mid f > 0\}$ for
$\alpha \ne 1$. -/
def densPhiAlphaEquiv_ne_one [NeZero k] (o : Manifold.Orientation I M (Fin k))
    {α : ℝ} (hα : α ≠ 1) (lam : PositiveDensity o) :
    PositiveDensity o ≃ {f : C^∞⟮I, M; ℝ⟯ // ∀ x, 0 < f x} where
  toFun μ := ⟨densPhiAlpha o α lam μ, densPhiAlpha_pos_of_ne_one o hα lam μ⟩
  invFun f := densPhiAlphaInv_ne_one o hα lam f.1 f.2
  left_inv := densPhiAlphaInv_ne_one_densPhiAlpha o hα lam
  right_inv f := Subtype.ext (densPhiAlpha_densPhiAlphaInv_ne_one o hα lam f.1 f.2)

@[simp, grind =] theorem densPhiAlphaEquiv_ne_one_apply [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam μ : PositiveDensity o) :
    (densPhiAlphaEquiv_ne_one o hα lam μ).1 = densPhiAlpha o α lam μ := (rfl)

@[simp, grind =] theorem densPhiAlphaEquiv_ne_one_symm_apply [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : {f : C^∞⟮I, M; ℝ⟯ // ∀ x, 0 < f x}) :
    (densPhiAlphaEquiv_ne_one o hα lam).symm f = densPhiAlphaInv_ne_one o hα lam f.1 f.2 := (rfl)

/-- Linear isomorphism $T_\mu \Phi_\alpha : \Omega^k(M) \simeq_{\mathbb{R}} C^\infty(M)$ for all
$\alpha \in \mathbb{R}$. -/
def densPhiAlphaDerivLinearEquiv [NeZero k] (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) : SmoothForm I M ℝ k ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun := densPhiAlphaDeriv o α lam μ
  map_add' a b := by
    ext x
    simp only [densPhiAlphaDeriv_apply, ContMDiffMap.coe_add, Pi.add_apply,
      smoothTopFormRatio_add]
    split_ifs <;> ring
  map_smul' c a := by
    ext x
    simp only [densPhiAlphaDeriv_apply, RingHom.id_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, smoothTopFormRatio_smul]
    split_ifs <;> ring
  invFun g :=
    if α = 1 then
      SmoothForm.funSMulₗ g μ.toSmoothForm
    else
      SmoothForm.funSMulₗ
        (Real.sign (1 - α) •
          (smoothRpow (smoothTopFormRatio o μ.toSmoothForm lam)
            (smoothTopFormRatio_pos o μ lam) ((1 + α) / 2) * g))
        lam.toSmoothForm
  left_inv a := by
    by_cases hα : α = 1
    · subst hα
      simp only [↓reduceIte, densPhiAlphaDeriv_one, funSMulₗ_smoothTopFormRatio]
    · simp only [hα, ↓reduceIte]
      nth_rw 2 [← funSMulₗ_smoothTopFormRatio o a lam]
      refine congrArg (fun f ↦ SmoothForm.funSMulₗ f lam.toSmoothForm) ?_
      ext x
      have hu := smoothTopFormRatio_pos o μ lam x
      simp only [densPhiAlphaDeriv_apply, hα, ↓reduceIte, ContMDiffMap.coe_smul,
        ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, smoothRpow_apply]
      calc Real.sign (1 - α) * (smoothTopFormRatio o μ.toSmoothForm lam x ^ ((1 + α) / 2) *
              (Real.sign (1 - α) * (smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) *
                smoothTopFormRatio o a lam x)))
        _ = (Real.sign (1 - α) * Real.sign (1 - α)) *
            ((smoothTopFormRatio o μ.toSmoothForm lam x ^ ((1 + α) / 2) *
              smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2)) *
              smoothTopFormRatio o a lam x) := by ring
        _ = smoothTopFormRatio o a lam x := by
            rw [sign_one_sub_sq hα, one_mul, ← Real.rpow_add hu,
              show (1 + α) / 2 + -(1 + α) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  right_inv g := by
    by_cases hα : α = 1
    · subst hα
      simp only [↓reduceIte, densPhiAlphaDeriv_one, smoothTopFormRatio_funSMulₗ]
    · simp only [hα, ↓reduceIte]
      ext x
      have hu := smoothTopFormRatio_pos o μ lam x
      simp only [densPhiAlphaDeriv_apply, hα, ↓reduceIte, smoothTopFormRatio_funSMulₗ,
        ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
        smoothRpow_apply]
      calc Real.sign (1 - α) * (smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) *
              (Real.sign (1 - α) * (smoothTopFormRatio o μ.toSmoothForm lam x ^ ((1 + α) / 2) *
                g x)))
        _ = (Real.sign (1 - α) * Real.sign (1 - α)) *
            ((smoothTopFormRatio o μ.toSmoothForm lam x ^ (-(1 + α) / 2) *
              smoothTopFormRatio o μ.toSmoothForm lam x ^ ((1 + α) / 2)) * g x) := by ring
        _ = g x := by
            rw [sign_one_sub_sq hα, one_mul, ← Real.rpow_add hu,
              show -(1 + α) / 2 + (1 + α) / 2 = 0 by ring, Real.rpow_zero, one_mul]

@[simp, grind =] theorem densPhiAlphaDerivLinearEquiv_apply [NeZero k]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (a : SmoothForm I M ℝ k) :
    densPhiAlphaDerivLinearEquiv o α lam μ a = densPhiAlphaDeriv o α lam μ a := (rfl)

/-- Flatness of the $\alpha$-Fisher–Rao metric $G^\alpha$ for all $\alpha \in \mathbb{R}$: the
Riemann curvature tensor of any Levi-Civita connection of $G^\alpha$ vanishes identically. -/
theorem densCurvature_alphaFisherRao_eq_zero [NeZero k] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin k)) (α : ℝ) (lam : PositiveDensity o)
    {nabla : (PositiveDensity o → SmoothForm I M ℝ k) →
      (PositiveDensity o → SmoothForm I M ℝ k) → PositiveDensity o → SmoothForm I M ℝ k}
    (hLC : IsDensLeviCivita o (alphaFisherRaoMetric o α lam) nabla)
    {A B C : PositiveDensity o → SmoothForm I M ℝ k}
    (hA : IsSmoothDensVecField o A) (hB : IsSmoothDensVecField o B)
    (hC : IsSmoothDensVecField o C) (μ : PositiveDensity o) :
    densCurvature o nabla A B C μ = 0 := by
  have hBC : (fun ν ↦ nabla B C ν) = densAlphaConn o α B C := funext fun ν ↦
    eq_densAlphaConn_of_isDensLeviCivita o α lam hLC hB hC ν
  have hAC : (fun ν ↦ nabla A C ν) = densAlphaConn o α A C := funext fun ν ↦
    eq_densAlphaConn_of_isDensLeviCivita o α lam hLC hA hC ν
  rw [densCurvature_def, hBC, hAC,
    eq_densAlphaConn_of_isDensLeviCivita o α lam hLC hA
      (isSmoothDensVecField_densAlphaConn α hB hC) μ,
    eq_densAlphaConn_of_isDensLeviCivita o α lam hLC hB
      (isSmoothDensVecField_densAlphaConn α hA hC) μ,
    eq_densAlphaConn_of_isDensLeviCivita o α lam hLC
      (isSmoothDensVecField_densLieBracket hA hB) hC μ,
    ← densCurvature_def]
  exact densCurvature_densAlphaConn o α hA hB hC μ

end PositiveDensitiesSec

end Papers.arxiv_2508_00371

end
