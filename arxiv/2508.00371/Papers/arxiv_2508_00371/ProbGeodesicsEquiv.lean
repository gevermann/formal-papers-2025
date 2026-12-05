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

public import Papers.arxiv_2508_00371.ProbGeodesics

import Papers.arxiv_2508_00371.ProbCurvatureBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proposition 4.8 Counterexample and Geodesic Equivalence (`arXiv:2508.00371`)

Continuation of Section 4.2 (`\label{sec:geometry_alpha}`, lines 898–920, 944) of Bauer,
Le Brigant, and Maor (`arXiv:2508.00371v1`), proved under standard Lean axioms (see
`Papers.arxiv_2508_00371.ProbGeodesicsComplete` for Theorem 4.9, Corollary 4.10 for all
$\alpha \in \mathbb{R}$, and Remark 4.11):

1. **Proposition 4.8 counterexample (`probPullbackSphereConn_ne_prefactor_addCircle`)**:
   Explicit counterexample on `AddCircle (1 : ℝ)` at $\alpha = 0$ with non-constant probability
   density $\mu = (1 + \frac{1}{2}\cos(2\pi t))\,dt$ showing that multiplying
   $\overline{\nabla}^{(\alpha)}_a b|_\mu$ by
   $\mathrm{sgn}(1-\alpha)(\mu/\lambda)^{-(1+\alpha)/2}$ differs from the pullback connection
   $(\Phi_\alpha^*\tilde{\nabla}^\alpha)_a b|_\mu$.
2. **Sphere geodesic predicates and equivalence**:
   `HasProbSphereCurveJetsOn`, `IsProbSphereGeodesicWith`,
   `isProbSphereGeodesicWith_iff_parallel`, `IsProbSphereGeodesic`, and
   `isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex`.

## Main declarations

- `Papers.arxiv_2508_00371.probPullbackSphereConn_ne_prefactor_addCircle`
- `Papers.arxiv_2508_00371.HasProbSphereCurveJetsOn`,
  `Papers.arxiv_2508_00371.IsProbSphereGeodesicWith`,
  `Papers.arxiv_2508_00371.isProbSphereGeodesicWith_iff_parallel`,
  `Papers.arxiv_2508_00371.IsProbSphereGeodesic`,
  `Papers.arxiv_2508_00371.isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex`

## Source correspondence

- `arXiv:2508.00371v1` (`alpha_v2.tex`, lines 898–920, 944):
  - Proposition 4.8 (lines 898–908): `probPullbackSphereConn_ne_prefactor_addCircle`,
    `isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex`.
  - Geodesic equations (lines 912–919): `IsProbSphereGeodesicWith`,
    `isProbSphereGeodesicWith_iff_parallel`, `IsProbSphereGeodesic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section Helpers

private lemma one_sub_ne {α : ℝ} (hα : α ≠ 1) : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm

private lemma abs_one_sub_pos' {α : ℝ} (hα : α ≠ 1) : 0 < |1 - α| :=
  abs_pos.mpr (one_sub_ne hα)

private lemma two_div_abs_pos' {α : ℝ} (hα : α ≠ 1) : 0 < 2 / |1 - α| :=
  div_pos two_pos (abs_one_sub_pos' hα)

private lemma abs_div_two_pos' {α : ℝ} (hα : α ≠ 1) : 0 < |1 - α| / 2 :=
  div_pos (abs_one_sub_pos' hα) two_pos

private lemma sign_one_sub_sq' {α : ℝ} (hα : α ≠ 1) :
    Real.sign (1 - α) * Real.sign (1 - α) = 1 := by
  rcases lt_or_gt_of_ne (one_sub_ne hα) with hlt | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · rw [Real.sign_of_pos hgt]; norm_num

private lemma two_div_abs_mul_half' {α : ℝ} (hα : α ≠ 1) :
    (2 / |1 - α|) * ((1 - α) / 2) = Real.sign (1 - α) := by
  rcases lt_or_gt_of_ne (one_sub_ne hα) with hlt | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; have hne := hlt.ne; field_simp
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; have hne := hgt.ne'; field_simp

theorem integralTopForm_pos_of_positiveDensity {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ} [NeZero k]
    [CompactSpace M] [Nonempty M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) :
    0 < integralTopForm o lam.toSmoothForm.1 := by
  have h1 : SmoothForm.funSMulₗ (1 : C^∞⟮I, M; ℝ⟯) lam.toSmoothForm = lam.toSmoothForm := by
    ext x v
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply]
    simp
  rw [← h1]
  exact integralTopForm_funSMulₗ_pos lam.isPositive (fun _ ↦ zero_le_one)
    (x₀ := Classical.arbitrary M) zero_lt_one

theorem isConst_of_hasDerivAt_zero_convex {f : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hd : ∀ t ∈ S, HasDerivAt f 0 t) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ S) (ht₁ : t₁ ∈ S) : f t₁ = f t₀ := by
  rcases eq_or_ne t₁ t₀ with rfl | hne
  · rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Set.Icc t₁ t₀ ⊆ S := hS.ordConnected.out ht₁ ht₀
      have hcont : ContinuousOn f (Set.Icc t₁ t₀) :=
        fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont
        fun t ht ↦ hd t (hsub (Ioo_subset_Icc_self ht))
      have h0 : (f t₀ - f t₁) / (t₀ - t₁) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr hlt.ne')) |>.symm
    · have hsub : Set.Icc t₀ t₁ ⊆ S := hS.ordConnected.out ht₀ ht₁
      have hcont : ContinuousOn f (Set.Icc t₀ t₁) :=
        fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hgt hcont
        fun t ht ↦ hd t (hsub (Ioo_subset_Icc_self ht))
      have h0 : (f t₁ - f t₀) / (t₁ - t₀) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr hgt.ne'))

theorem integralTopForm_deriv_eq_zero_of_const_convex {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ} [NeZero k]
    [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : PositiveDensity o) {F F' : ℝ → C^∞⟮I, M; ℝ⟯} {S : Set ℝ}
    (hS : Convex ℝ S) (hSn : S.Nontrivial)
    (hderiv : ∀ t ∈ S, ∀ x : M, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (hcont : ContinuousOn (fun p : ℝ × M ↦ F' p.1 p.2) (S ×ˢ Set.univ))
    {c₀ : ℝ}
    (hconst : ∀ t ∈ S, integralTopForm o (SmoothForm.funSMulₗ (F t) lam.toSmoothForm).1 = c₀) :
    ∀ t ∈ S, integralTopForm o (SmoothForm.funSMulₗ (F' t) lam.toSmoothForm).1 = 0 := by
  intro t₀ ht₀
  by_cases hemp : Nonempty M
  · have : Nonempty M := hemp
    obtain ⟨t₁, ht₁, hne⟩ := hSn.exists_ne t₀
    let a := min t₀ t₁
    let b := max t₀ t₁
    have hab : a < b := min_lt_max.mpr hne.symm
    have ha_mem : a ∈ S := by rcases le_total t₀ t₁ with h | h <;> simp [a, h, ht₀, ht₁]
    have hb_mem : b ∈ S := by rcases le_total t₀ t₁ with h | h <;> simp [b, h, ht₀, ht₁]
    have hIcc : Set.Icc a b ⊆ S := hS.ordConnected.out ha_mem hb_mem
    have ht₀_Icc : t₀ ∈ Set.Icc a b := ⟨min_le_left t₀ t₁, le_max_left t₀ t₁⟩
    have hlam_pos : 0 < integralTopForm o lam.toSmoothForm.1 :=
      integralTopForm_pos_of_positiveDensity o lam
    by_contra hne0
    set J := integralTopForm o (SmoothForm.funSMulₗ (F' t₀) lam.toSmoothForm).1
    have hJ_pos : 0 < |J| := abs_pos.mpr hne0
    set ε := |J| / (2 * integralTopForm o lam.toSmoothForm.1)
    have hε : 0 < ε := div_pos hJ_pos (mul_pos two_pos hlam_pos)
    let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b :=
      fun t ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    have hclamp_eq : ∀ t ∈ Set.Icc a b, clamp t = t := by
      intro t ht
      dsimp only [clamp]
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hG_cont : Continuous (fun p : ℝ × M ↦ |F' (clamp p.1) p.2 - F' t₀ p.2|) := by
      have h1 : Continuous (fun p : ℝ × M ↦ F' (clamp p.1) p.2) :=
        (hcont.mono (Set.prod_mono hIcc Subset.rfl)).comp_continuous
          ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
          fun p ↦ ⟨hclamp_mem p.1, Set.mem_univ _⟩
      have h2 : Continuous (fun p : ℝ × M ↦ F' t₀ p.2) :=
        hcont.comp_continuous (continuous_const.prodMk continuous_snd)
          fun p ↦ ⟨ht₀, Set.mem_univ _⟩
      exact (h1.sub h2).abs
    let Ω : Set (ℝ × M) := {p | |F' (clamp p.1) p.2 - F' t₀ p.2| < ε}
    have hΩ_open : IsOpen Ω := isOpen_lt hG_cont continuous_const
    have hΩ_sub : ({t₀} : Set ℝ) ×ˢ Set.univ ⊆ Ω := by
      intro p hp
      have hp1 : p.1 = t₀ := Set.mem_singleton_iff.mp hp.1
      change |F' (clamp p.1) p.2 - F' t₀ p.2| < ε
      rw [hp1, hclamp_eq t₀ ht₀_Icc, sub_self, abs_zero]
      exact hε
    obtain ⟨U₁, V₁, hU₁_open, _, ht₀_U₁, hV₁_univ, hUV_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hΩ_open hΩ_sub
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hU₁_open.mem_nhds (ht₀_U₁ rfl))
    let step := min (δ / 2) ((b - a) / 2)
    have hstep_pos : 0 < step := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hab))
    have hstep_lt_δ : step < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hstep_le_half : step ≤ (b - a) / 2 := min_le_right _ _
    let s := if t₀ ≤ (a + b) / 2 then t₀ + step else t₀ - step
    have hs_Icc : s ∈ Set.Icc a b := by
      dsimp only [s]
      split_ifs with hle
      · refine ⟨le_trans ht₀_Icc.1 (le_add_of_nonneg_right hstep_pos.le), ?_⟩
        linarith [ht₀_Icc.1, hstep_le_half]
      · push Not at hle
        refine ⟨?_, le_trans (sub_le_self t₀ hstep_pos.le) ht₀_Icc.2⟩
        linarith [ht₀_Icc.2, hstep_le_half]
    have hs_ne : s ≠ t₀ := by
      dsimp only [s]
      split_ifs <;> linarith
    have hs_dist : |s - t₀| < δ := by
      dsimp only [s]
      split_ifs
      · simpa [abs_of_pos hstep_pos] using hstep_lt_δ
      · have h1 : t₀ - step - t₀ = -step := by ring
        rw [h1, abs_neg, abs_of_pos hstep_pos]
        exact hstep_lt_δ
    let D : C^∞⟮I, M; ℝ⟯ := (s - t₀)⁻¹ • (F s - F t₀) - F' t₀
    have hD_bound : ∀ x : M, |D x| ≤ ε := by
      intro x
      rcases lt_or_gt_of_ne hs_ne with hslt | hsgt
      · have hsub' : Set.Icc s t₀ ⊆ S :=
          fun u hu ↦ hIcc ⟨le_trans hs_Icc.1 hu.1, le_trans hu.2 ht₀_Icc.2⟩
        have hcont_x : ContinuousOn (fun u ↦ F u x) (Set.Icc s t₀) :=
          fun u hu ↦ (hderiv u (hsub' hu) x).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ F u x) (fun u ↦ F' u x)
          hslt hcont_x fun u hu ↦ hderiv u (hsub' (Ioo_subset_Icc_self hu)) x
        have hc_Icc : c ∈ Set.Icc a b := ⟨le_trans hs_Icc.1 hc.1.le, le_trans hc.2.le ht₀_Icc.2⟩
        have hc_ball : c ∈ Metric.ball t₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
          rw [abs_of_neg (sub_neg.mpr hslt)] at hs_dist
          linarith [hc.1]
        have hclose : |F' c x - F' t₀ x| < ε := by
          have hmem := hUV_sub (Set.mk_mem_prod (hδ_ball hc_ball) (hV₁_univ (Set.mem_univ x)))
          change |F' (clamp c) x - F' t₀ x| < ε at hmem
          rwa [hclamp_eq c hc_Icc] at hmem
        have hDx : D x = F' c x - F' t₀ x := by
          simp only [D, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [hslope]
          have hne' : s - t₀ ≠ 0 := sub_ne_zero.mpr hs_ne
          have hne'' : t₀ - s ≠ 0 := sub_ne_zero.mpr hs_ne.symm
          field_simp
          ring
        rw [hDx]
        exact hclose.le
      · have hsub' : Set.Icc t₀ s ⊆ S :=
          fun u hu ↦ hIcc ⟨le_trans ht₀_Icc.1 hu.1, le_trans hu.2 hs_Icc.2⟩
        have hcont_x : ContinuousOn (fun u ↦ F u x) (Set.Icc t₀ s) :=
          fun u hu ↦ (hderiv u (hsub' hu) x).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ F u x) (fun u ↦ F' u x)
          hsgt hcont_x fun u hu ↦ hderiv u (hsub' (Ioo_subset_Icc_self hu)) x
        have hc_Icc : c ∈ Set.Icc a b := ⟨le_trans ht₀_Icc.1 hc.1.le, le_trans hc.2.le hs_Icc.2⟩
        have hc_ball : c ∈ Metric.ball t₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
          rw [abs_of_pos (sub_pos.mpr hsgt)] at hs_dist
          linarith [hc.2]
        have hclose : |F' c x - F' t₀ x| < ε := by
          have hmem := hUV_sub (Set.mk_mem_prod (hδ_ball hc_ball) (hV₁_univ (Set.mem_univ x)))
          change |F' (clamp c) x - F' t₀ x| < ε at hmem
          rwa [hclamp_eq c hc_Icc] at hmem
        have hDx : D x = F' c x - F' t₀ x := by
          simp only [D, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [hslope]
          have hne' : s - t₀ ≠ 0 := sub_ne_zero.mpr hs_ne
          field_simp
        rw [hDx]
        exact hclose.le
    have hint_le := abs_integralTopForm_funSMulₗ_le o lam D hD_bound
    have hint_D : integralTopForm o (SmoothForm.funSMulₗ D lam.toSmoothForm).1 = -J := by
      dsimp only [D]
      rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul,
        integralTopForm_funSMulₗ_sub, hconst s (hIcc hs_Icc), hconst t₀ ht₀]
      simp [J]
    rw [hint_D, abs_neg] at hint_le
    have hmul : ε * integralTopForm o lam.toSmoothForm.1 = |J| / 2 := by
      dsimp only [ε]
      have hne' : integralTopForm o lam.toSmoothForm.1 ≠ 0 := hlam_pos.ne'
      field_simp
    linarith
  · rw [not_nonempty_iff] at hemp
    have hzero : (SmoothForm.funSMulₗ (F' t₀) lam.toSmoothForm).1 = 0 := by
      ext x; exact hemp.elim x
    rw [hzero, integralTopForm_zero]

end Helpers

section CounterexampleAddCircle

private lemma periodic_cos_two_pi :
    Function.Periodic (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 1 := by
  intro t
  dsimp only
  have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

private lemma periodic_sin_two_pi :
    Function.Periodic (fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) 1 := by
  intro t
  dsimp only
  have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi]

private noncomputable def smoothFunOfPeriodicOne (g : ℝ → ℝ) (hg_cd : ContDiff ℝ ∞ g)
    (hg_per : Function.Periodic g 1) : C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯ :=
  ⟨hg_per.lift, by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    exact ((AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl).mp hg_cd.contMDiff⟩

private lemma smoothFunOfPeriodicOne_coe (g : ℝ → ℝ) (hg_cd : ContDiff ℝ ∞ g)
    (hg_per : Function.Periodic g 1) (t : ℝ) :
    smoothFunOfPeriodicOne g hg_cd hg_per (t : AddCircle (1 : ℝ)) = g t := rfl

private lemma integralTopForm_addCircle_eq_interval (f : C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯) :
    integralTopForm (AddCircle.orientation (1 : ℝ))
      (SmoothForm.funSMulₗ f Manifold.addCircleProbDensity.toPositiveDensity.toSmoothForm).1 =
    ∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let η := SmoothForm.funSMulₗ f Manifold.addCircleProbDensity.toPositiveDensity.toSmoothForm
  have hint : IntegrableTopForm η.1 :=
    (η.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact)
      (Module.Basis.singleton (Fin 1) ℝ)
  rw [AddCircle.integralTopForm_eq_setIntegral (1 : ℝ) hint 0, zero_add,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let v : Fin 1 → TangentSpace (modelWithCornersSelf ℝ ℝ) (t : AddCircle (1 : ℝ)) :=
    fun _ ↦ (1 : ℝ)
  change (SmoothForm.funSMulₗ f Manifold.addCircleProbDensity.toSmoothForm).1
    (t : AddCircle (1 : ℝ)) v = _
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    Manifold.toSmoothForm_addCircleProbDensity, AddCircle.timeForm_apply, smul_eq_mul]
  change f (t : AddCircle (1 : ℝ)) * 1 = f (t : AddCircle (1 : ℝ))
  exact mul_one _

/-- **Proposition 4.8 counterexample on `AddCircle (1 : ℝ)`.** For $\alpha = 0$ and the
non-constant probability density $\mu = (1 + \frac{1}{2}\cos(2\pi t))\,dt$ on
$S^1 = \mathbb{R}/\mathbb{Z}$ with constant tangent vector field
$a(\nu) = b(\nu) = \sin(2\pi t)\,dt$, the pullback connection
$(\Phi_0^*\tilde{\nabla}^0)_a b|_\mu = \overline{\nabla}^{(0)}_a b|_\mu$ does **not** equal
$\mathrm{sgn}(1 - 0)(\mu/\lambda)^{-(1+0)/2} \overline{\nabla}^{(0)}_a b|_\mu$. -/
theorem probPullbackSphereConn_ne_prefactor_addCircle :
    ∃ (μ : ProbabilityDensity (AddCircle.orientation (1 : ℝ)))
      (a : ProbabilityDensity (AddCircle.orientation (1 : ℝ)) →
        SmoothForm (modelWithCornersSelf ℝ ℝ) (AddCircle (1 : ℝ)) ℝ 1)
      (ha : ∀ ν, IsProbTangent (AddCircle.orientation (1 : ℝ)) (a ν)),
      IsSmoothProbVecField (AddCircle.orientation (1 : ℝ)) a ∧
      probPullbackSphereConn (AddCircle.orientation (1 : ℝ)) (0 : ℝ) zero_ne_one
        Manifold.addCircleProbDensity.toPositiveDensity a a ha μ ≠
      SmoothForm.funSMulₗ
        (Real.sign (1 - (0 : ℝ)) •
          smoothRpow
            (smoothTopFormRatio (AddCircle.orientation (1 : ℝ)) μ.toSmoothForm
              Manifold.addCircleProbDensity.toPositiveDensity)
            (smoothTopFormRatio_pos (AddCircle.orientation (1 : ℝ)) μ.toPositiveDensity
              Manifold.addCircleProbDensity.toPositiveDensity)
            (-(1 + (0 : ℝ)) / 2))
        (probAlphaConn (AddCircle.orientation (1 : ℝ)) (0 : ℝ) a a ha μ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let o := AddCircle.orientation (1 : ℝ)
  let lam := Manifold.addCircleProbDensity.toPositiveDensity
  have hcos_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t)) :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hcos_per :
      Function.Periodic (fun t : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t)) 1 := by
    intro t
    exact congrArg (fun r ↦ 1 + (1 / 2 : ℝ) * r) (periodic_cos_two_pi t)
  let f_dens : C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯ :=
    smoothFunOfPeriodicOne _ hcos_cd hcos_per
  have hf_pos : ∀ x : AddCircle (1 : ℝ), 0 < f_dens x := by
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [smoothFunOfPeriodicOne_coe]
    have hge : -1 ≤ Real.cos (2 * Real.pi * t) := Real.neg_one_le_cos _
    linarith
  have hf_int : integralTopForm o (SmoothForm.funSMulₗ f_dens lam.toSmoothForm).1 = 1 := by
    rw [integralTopForm_addCircle_eq_interval]
    let F : ℝ → ℝ := fun t ↦ t + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * t)
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (f_dens (t : AddCircle (1 : ℝ))) t := by
      intro t _
      rw [smoothFunOfPeriodicOne_coe]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
        (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hd1
      have hd3 := (hasDerivAt_id t).add (hd2.const_mul (1 / (4 * Real.pi)))
      refine hd3.congr_deriv ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    have hint_F : IntervalIntegrable (fun t : ℝ ↦ f_dens (t : AddCircle (1 : ℝ))) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact f_dens.contMDiff.continuous.comp continuous_quotient_mk'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_F]
    simp [F, Real.sin_two_pi]
  let μ : ProbabilityDensity o :=
    { toSmoothForm := SmoothForm.funSMulₗ f_dens lam.toSmoothForm
      isPositive := lam.isPositive.funSMulₗ hf_pos
      integral_eq_one := hf_int }
  have hsin_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  let g_vec : C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); ℝ⟯ :=
    smoothFunOfPeriodicOne _ hsin_cd periodic_sin_two_pi
  let ω_vec : SmoothForm (modelWithCornersSelf ℝ ℝ) (AddCircle (1 : ℝ)) ℝ 1 :=
    SmoothForm.funSMulₗ g_vec lam.toSmoothForm
  have hω_tan : IsProbTangent o ω_vec := by
    rw [isProbTangent_iff]
    dsimp only [ω_vec]
    rw [integralTopForm_addCircle_eq_interval]
    let G : ℝ → ℝ := fun t ↦ -(1 / (2 * Real.pi)) * Real.cos (2 * Real.pi * t)
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (g_vec (t : AddCircle (1 : ℝ))) t := by
      intro t _
      rw [smoothFunOfPeriodicOne_coe]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hd2 := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hd1
      have hd3 := hd2.const_mul (-(1 / (2 * Real.pi)))
      refine hd3.congr_deriv ?_
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    have hint_G : IntervalIntegrable (fun t : ℝ ↦ g_vec (t : AddCircle (1 : ℝ))) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact g_vec.contMDiff.continuous.comp continuous_quotient_mk'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint_G]
    simp [G, Real.cos_two_pi]
  let a : ProbabilityDensity o → SmoothForm (modelWithCornersSelf ℝ ℝ) (AddCircle (1 : ℝ)) ℝ 1 :=
    fun _ ↦ ω_vec
  have ha : ∀ ν, IsProbTangent o (a ν) := fun _ ↦ hω_tan
  have hsa : IsSmoothProbVecField o a := isSmoothProbVecField_const o ω_vec hω_tan
  refine ⟨μ, a, ha, hsa, ?_⟩
  rw [probPullbackSphereConn_eq_probAlphaConn o zero_ne_one lam a a ha hsa μ]
  intro heq
  let x₀ : AddCircle (1 : ℝ) := ((0 : ℝ) : AddCircle (1 : ℝ))
  let v₀ : Fin 1 → TangentSpace (modelWithCornersSelf ℝ ℝ) x₀ := fun _ ↦ (1 : ℝ)
  have hval := DFunLike.congr_fun (congrArg (fun η ↦ η.1 x₀) heq) v₀
  have hfr_pos : 0 < fisherRaoMetric o μ.toPositiveDensity (a μ) (a μ) := by
    rw [fisherRaoMetric_def]
    let sqRatio := smoothTopFormRatio o (a μ) μ.toPositiveDensity *
      smoothTopFormRatio o (a μ) μ.toPositiveDensity
    refine integralTopForm_funSMulₗ_pos μ.isPositive (f := sqRatio) (fun x ↦ ?_)
      (x₀ := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) ?_
    · exact mul_self_nonneg _
    · have hr_eq : smoothTopFormRatio o (a μ) μ.toPositiveDensity
          ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) =
          g_vec ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) / f_dens ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
        let xq : AddCircle (1 : ℝ) := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
        let vq : Fin 1 → TangentSpace (modelWithCornersSelf ℝ ℝ) xq := fun _ ↦ (1 : ℝ)
        have h1 := DFunLike.congr_fun
          (smoothTopFormRatio_smul_apply o (a μ) μ.toPositiveDensity xq) vq
        change smoothTopFormRatio o (a μ) μ.toPositiveDensity xq *
            (SmoothForm.funSMulₗ f_dens lam.toSmoothForm).1 xq vq =
          (SmoothForm.funSMulₗ g_vec lam.toSmoothForm).1 xq vq at h1
        rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ,
          ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
          Manifold.toSmoothForm_addCircleProbDensity, AddCircle.timeForm_apply,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
        have hfpos := hf_pos xq
        exact (eq_div_iff hfpos.ne').mpr h1
      have hg_quarter : g_vec ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
        rw [smoothFunOfPeriodicOne_coe]
        have hpi : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
        rw [hpi, Real.sin_pi_div_two]
      have hf_quarter : 0 < f_dens ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := hf_pos _
      simp only [sqRatio, ContMDiffMap.coe_mul, Pi.mul_apply]
      rw [hr_eq, hg_quarter]
      positivity
  have hax₀ : (a μ).1 x₀ v₀ = 0 := by
    change (SmoothForm.funSMulₗ g_vec lam.toSmoothForm).1 x₀ v₀ = 0
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      Manifold.toSmoothForm_addCircleProbDensity, AddCircle.timeForm_apply]
    change g_vec ((0 : ℝ) : AddCircle (1 : ℝ)) * (1 : ℝ) = 0
    rw [smoothFunOfPeriodicOne_coe]
    simp
  have hμx₀ : μ.toSmoothForm.1 x₀ v₀ = 3 / 2 := by
    change (SmoothForm.funSMulₗ f_dens lam.toSmoothForm).1 x₀ v₀ = 3 / 2
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      Manifold.toSmoothForm_addCircleProbDensity, AddCircle.timeForm_apply]
    change f_dens ((0 : ℝ) : AddCircle (1 : ℝ)) * (1 : ℝ) = 3 / 2
    rw [smoothFunOfPeriodicOne_coe]
    norm_num
  have hconn_x₀ : (probAlphaConn o (0 : ℝ) a a ha μ).1 x₀ v₀ =
      (3 / 4 : ℝ) * fisherRaoMetric o μ.toPositiveDensity (a μ) (a μ) := by
    rw [probAlphaConn_def, probDirDeriv_const]
    change (0 : ℝ) - ((1 + 0) / 2) *
      ((SmoothForm.funSMulₗ (smoothTopFormRatio o (a μ) μ.toPositiveDensity) (a μ)).1 x₀ v₀ -
        fisherRaoMetric o μ.toPositiveDensity (a μ) (a μ) * μ.toSmoothForm.1 x₀ v₀) = _
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, hax₀, hμx₀]
    ring
  have hratio_x₀ : smoothTopFormRatio o μ.toSmoothForm lam x₀ = 3 / 2 := by
    change smoothTopFormRatio o (SmoothForm.funSMulₗ f_dens lam.toSmoothForm) lam x₀ = 3 / 2
    rw [smoothTopFormRatio_funSMulₗ]
    change f_dens ((0 : ℝ) : AddCircle (1 : ℝ)) = 3 / 2
    rw [smoothFunOfPeriodicOne_coe]
    norm_num
  have hval' : (probAlphaConn o (0 : ℝ) a a ha μ).1 x₀ v₀ =
      (Real.sign (1 - (0 : ℝ)) *
        (smoothTopFormRatio o μ.toSmoothForm lam x₀) ^ (-(1 + (0 : ℝ)) / 2)) *
        (probAlphaConn o (0 : ℝ) a a ha μ).1 x₀ v₀ := by
    simpa only [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, smoothRpow_apply, smul_eq_mul] using hval
  rw [hconn_x₀, hratio_x₀, sub_zero, Real.sign_one, one_mul] at hval'
  have hc_ne : ((3 / 4 : ℝ) * fisherRaoMetric o μ.toPositiveDensity (a μ) (a μ)) ≠ 0 :=
    mul_ne_zero (by norm_num) hfr_pos.ne'
  have hrpow_eq : (1 : ℝ) = (3 / 2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hmul : (1 : ℝ) * ((3 / 4 : ℝ) * fisherRaoMetric o μ.toPositiveDensity (a μ) (a μ)) =
        (3 / 2 : ℝ) ^ (-(1 : ℝ) / 2) *
          ((3 / 4 : ℝ) * fisherRaoMetric o μ.toPositiveDensity (a μ) (a μ)) := by
      simpa [one_mul] using hval'
    exact mul_right_cancel₀ hc_ne hmul
  have hsq : (1 : ℝ) ^ (2 : ℝ) = ((3 / 2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (2 : ℝ) :=
    congrArg (fun r : ℝ ↦ r ^ (2 : ℝ)) hrpow_eq
  rw [Real.one_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hsq
  have hexp : -(1 : ℝ) / 2 * 2 = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one] at hsq
  norm_num at hsq

end CounterexampleAddCircle

section SphereGeodesicsAndEquiv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply' (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

private lemma probPhiAlphaDeriv_smul [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (c : ℝ) (a : SmoothForm I M ℝ k) :
    probPhiAlphaDeriv o α lam μ (c • a) = c • probPhiAlphaDeriv o α lam μ a := by
  ext x
  simp only [probPhiAlphaDeriv_apply, smoothTopFormRatio_smul, ContMDiffMap.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma probPhiAlphaDerivInv_smul [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam μ : PositiveDensity o) (c : ℝ) (ξ : C^∞⟮I, M; ℝ⟯) :
    probPhiAlphaDerivInv o α lam μ (c • ξ) = c • probPhiAlphaDerivInv o α lam μ ξ := by
  rw [probPhiAlphaDerivInv_def, probPhiAlphaDerivInv_def]
  ext x v
  rw [funSMulₗ_apply']
  change _ = c * (SmoothForm.funSMulₗ _ lam.toSmoothForm).1 x v
  rw [funSMulₗ_apply']
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul]
  ring

/-- $C^2$ jet regularity of a curve $\gamma : \mathbb{R} \to S_\alpha$ on $S \subseteq \mathbb{R}$
with first and second time derivatives $\gamma', \gamma'' : \mathbb{R} \to C^\infty(M, \mathbb{R})$.
-/
def HasProbSphereCurveJetsOn [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ}
    {lam : PositiveDensity o} (γ : ℝ → ProbSphereAlpha o α lam)
    (γ' γ'' : ℝ → C^∞⟮I, M; ℝ⟯) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, HasProbSphereCurveDerivAt (fun s ↦ (γ s).toSmoothFun) (γ' t) t) ∧
  (∀ t ∈ S, HasProbSphereCurveDerivAt γ' (γ'' t) t) ∧
  ContinuousOn (fun p : ℝ × M ↦ (γ p.1).toSmoothFun p.2) (S ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × M ↦ γ' p.1 p.2) (S ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × M ↦ γ'' p.1 p.2) (S ×ˢ Set.univ)

theorem hasProbSphereCurveJetsOn_def [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ}
    {lam : PositiveDensity o} (γ : ℝ → ProbSphereAlpha o α lam)
    (γ' γ'' : ℝ → C^∞⟮I, M; ℝ⟯) (S : Set ℝ) :
    HasProbSphereCurveJetsOn γ γ' γ'' S ↔
      (∀ t ∈ S, HasProbSphereCurveDerivAt (fun s ↦ (γ s).toSmoothFun) (γ' t) t) ∧
      (∀ t ∈ S, HasProbSphereCurveDerivAt γ' (γ'' t) t) ∧
      ContinuousOn (fun p : ℝ × M ↦ (γ p.1).toSmoothFun p.2) (S ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × M ↦ γ' p.1 p.2) (S ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × M ↦ γ'' p.1 p.2) (S ×ˢ Set.univ) := Iff.rfl

/-- Geodesic predicate for $\tilde{\nabla}^\alpha$ on $S_\alpha$ with explicit velocity and
acceleration curves $(\gamma', \gamma'')$: $\pi^\alpha_{\gamma(t)}(\ddot{\gamma}(t)) = 0$ for
all $t \in S$. -/
def IsProbSphereGeodesicWith [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam : PositiveDensity o) (γ : ℝ → ProbSphereAlpha o α lam)
    (γ' γ'' : ℝ → C^∞⟮I, M; ℝ⟯) (S : Set ℝ) : Prop :=
  HasProbSphereCurveJetsOn γ γ' γ'' S ∧
    (∀ t ∈ S, IsProbSphereTangent o α lam (γ t) (γ' t)) ∧
    (∀ t ∈ S, probRadialProj o α lam (γ t) (γ'' t) = 0)

theorem isProbSphereGeodesicWith_def [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam : PositiveDensity o) (γ : ℝ → ProbSphereAlpha o α lam)
    (γ' γ'' : ℝ → C^∞⟮I, M; ℝ⟯) (S : Set ℝ) :
    IsProbSphereGeodesicWith o α lam γ γ' γ'' S ↔
      HasProbSphereCurveJetsOn γ γ' γ'' S ∧
        (∀ t ∈ S, IsProbSphereTangent o α lam (γ t) (γ' t)) ∧
        (∀ t ∈ S, probRadialProj o α lam (γ t) (γ'' t) = 0) := Iff.rfl

/-- Equivalence between $\pi^\alpha_{\gamma(t)}(\ddot{\gamma}(t)) = 0$ and the radial parallelism
equation $\ddot{\gamma}(t) \in \mathbb{R} \cdot \gamma(t)$ (eqs. (915)–(918)). -/
theorem isProbSphereGeodesicWith_iff_parallel [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (γ : ℝ → ProbSphereAlpha o α lam)
    (γ' γ'' : ℝ → C^∞⟮I, M; ℝ⟯) (S : Set ℝ) :
    IsProbSphereGeodesicWith o α lam γ γ' γ'' S ↔
      HasProbSphereCurveJetsOn γ γ' γ'' S ∧
        (∀ t ∈ S, IsProbSphereTangent o α lam (γ t) (γ' t)) ∧
        (∀ t ∈ S, ∃ c : ℝ, γ'' t = c • (γ t).toSmoothFun) := by
  simp only [isProbSphereGeodesicWith_def, probRadialProj_eq_zero_iff_mem_span o hα lam]

/-- Existential $\tilde{\nabla}^\alpha$-geodesic predicate on $S_\alpha$. -/
def IsProbSphereGeodesic [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam : PositiveDensity o) (γ : ℝ → ProbSphereAlpha o α lam) (S : Set ℝ) : Prop :=
  ∃ γ' γ'', IsProbSphereGeodesicWith o α lam γ γ' γ'' S

theorem isProbSphereGeodesic_def [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ)
    (lam : PositiveDensity o) (γ : ℝ → ProbSphereAlpha o α lam) (S : Set ℝ) :
    IsProbSphereGeodesic o α lam γ S ↔
      ∃ γ' γ'', IsProbSphereGeodesicWith o α lam γ γ' γ'' S := Iff.rfl

theorem HasProbSphereCurveJetsOn.isProbSphereTangent_of_convex [NeZero k] [CompactSpace M]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ} (hα : α ≠ 1)
    {lam : PositiveDensity o} {γ : ℝ → ProbSphereAlpha o α lam}
    {γ' γ'' : ℝ → C^∞⟮I, M; ℝ⟯} {S : Set ℝ}
    (hjets : HasProbSphereCurveJetsOn γ γ' γ'' S) (hS : Convex ℝ S) (hSn : S.Nontrivial) :
    ∀ t ∈ S, IsProbSphereTangent o α lam (γ t) (γ' t) := by
  let F : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦ smoothRpow (γ t).toSmoothFun (γ t).pos (2 / (1 - α))
  let F' : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦
    (2 / (1 - α)) • (smoothRpow (γ t).toSmoothFun (γ t).pos ((1 + α) / (1 - α)) * γ' t)
  have hF_deriv : ∀ t ∈ S, ∀ x : M, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    intro t ht x
    simp_rw [F, smoothRpow_apply]
    have hpos : 0 < (γ t).toSmoothFun x := (γ t).pos x
    have hd := HasDerivAt.rpow_const (p := 2 / (1 - α))
      ((hasProbSphereCurveDerivAt_def _ _ _).mp (hjets.1 t ht) x) (Or.inl hpos.ne')
    refine hd.congr_deriv ?_
    have hexp : 2 / (1 - α) - 1 = (1 + α) / (1 - α) := by
      have hne := one_sub_ne hα; field_simp; ring
    simp only [F', hexp, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply,
      Pi.mul_apply, smoothRpow_apply, smul_eq_mul]
    ring
  have hF'_cont : ContinuousOn (fun p : ℝ × M ↦ F' p.1 p.2) (S ×ˢ Set.univ) := by
    have hrpow : ContinuousOn
        (fun p : ℝ × M ↦ ((γ p.1).toSmoothFun p.2) ^ ((1 + α) / (1 - α))) (S ×ˢ Set.univ) :=
      hjets.2.2.1.rpow_const fun p _ ↦ Or.inl ((γ p.1).pos p.2).ne'
    exact (continuousOn_const (c := 2 / (1 - α)).mul (hrpow.mul hjets.2.2.2.1)).congr fun p _ ↦ by
      simp [F', smoothRpow_apply, smul_eq_mul]
  have hconst : ∀ t ∈ S, integralTopForm o (SmoothForm.funSMulₗ (F t) lam.toSmoothForm).1 =
      (2 / |1 - α|) ^ (2 / (1 - α)) := fun t _ ↦ (γ t).integral_rpow
  have hzero := integralTopForm_deriv_eq_zero_of_const_convex o lam hS hSn hF_deriv hF'_cont hconst
  intro t ht
  have ht0 := hzero t ht
  rw [integralTopForm_funSMulₗ_smul] at ht0
  have h2ne : (2 : ℝ) / (1 - α) ≠ 0 := div_ne_zero two_ne_zero (one_sub_ne hα)
  exact (isProbSphereTangent_iff o α lam (γ t) (γ' t)).mpr ((mul_eq_zero.mp ht0).resolve_left h2ne)

/-- **Geodesic equivalence (Proposition 4.8 & Corollary 4.10).** For $\alpha \neq 1$ and any
non-trivial convex set $S \subseteq \mathbb{R}$, a curve $\mu : \mathbb{R} \to \mathrm{Prob}(M)$ is
a $\overline{\nabla}^{(\alpha)}$-geodesic on $S$ if and only if $\Phi_\alpha \circ \mu$ is a
$\tilde{\nabla}^\alpha$-geodesic on $S$. -/
theorem isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) {μ : ℝ → ProbabilityDensity o} {S : Set ℝ}
    (hS : Convex ℝ S) (hSn : S.Nontrivial) :
    IsProbAlphaGeodesic o α μ S ↔
      IsProbSphereGeodesic o α lam (fun t ↦ probPhiAlphaEquiv o α hα lam (μ t)) S := by
  let γ : ℝ → ProbSphereAlpha o α lam := fun t ↦ probPhiAlphaEquiv o α hα lam (μ t)
  rw [isProbAlphaGeodesic_def, isProbSphereGeodesic_def]
  constructor
  · rintro ⟨μ', μ'', hgeod⟩
    obtain ⟨hjets, htan, heq⟩ := (isProbAlphaGeodesicWith_def o α μ μ' μ'' S).mp hgeod
    obtain ⟨hd1, hd2, hcont_lam⟩ := (hasDensCurveJetsOn_def o _ μ' μ'' S).mp hjets
    obtain ⟨hc₀, hc₁, hc₂⟩ := hcont_lam lam
    let corr : ℝ → SmoothForm I M ℝ k := fun t ↦
      SmoothForm.funSMulₗ (smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity) (μ' t)
    let γ' : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦
      probPhiAlphaDeriv o α lam (μ t).toPositiveDensity (μ' t)
    let γ'' : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦
      probPhiAlphaDeriv o α lam (μ t).toPositiveDensity (μ'' t - ((1 + α) / 2) • corr t)
    refine ⟨γ', γ'', (isProbSphereGeodesicWith_def _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · refine (hasProbSphereCurveJetsOn_def _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rw [hasProbSphereCurveDerivAt_def]
        intro x
        change HasDerivAt (fun t ↦ (probPhiAlphaEquiv o α hα lam (μ t)).toSmoothFun x)
          (probPhiAlphaDeriv o α lam (μ t).toPositiveDensity (μ' t) x) t
        simp_rw [probPhiAlphaEquiv_toSmoothFun]
        exact hasDerivAt_probPhiAlpha_comp o hα lam (hd1 t ht) x
      · intro t ht
        rw [hasProbSphereCurveDerivAt_def]
        intro x
        have hr : HasDerivAt (fun s ↦ smoothTopFormRatio o (μ s).toSmoothForm lam x)
            (smoothTopFormRatio o (μ' t) lam x) t :=
          (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ (μ' t) t).mp (hd1 t ht) x
        have hu : HasDerivAt (fun s ↦ smoothTopFormRatio o (μ' s) lam x)
            (smoothTopFormRatio o (μ'' t) lam x) t :=
          (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ (μ'' t) t).mp (hd2 t ht) x
        have hpos : 0 < smoothTopFormRatio o (μ t).toSmoothForm lam x :=
          smoothTopFormRatio_pos o (μ t).toPositiveDensity lam x
        have hrpow := HasDerivAt.rpow_const (p := -(1 + α) / 2) hr (Or.inl hpos.ne')
        have hmul := (hrpow.mul hu).const_mul (Real.sign (1 - α))
        have hcurve : (fun s ↦ γ' s x) = fun s ↦ Real.sign (1 - α) *
            ((smoothTopFormRatio o (μ s).toSmoothForm lam x) ^ (-(1 + α) / 2) *
              smoothTopFormRatio o (μ' s) lam x) := by
          funext s; exact probPhiAlphaDeriv_apply o α lam (μ s).toPositiveDensity (μ' s) x
        rw [hcurve]
        refine hmul.congr_deriv ?_
        simp only [γ'', probPhiAlphaDeriv_apply, smoothTopFormRatio_sub, smoothTopFormRatio_smul,
          corr, smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
          ContMDiffMap.coe_mul, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        set r0 := smoothTopFormRatio o (μ t).toSmoothForm lam x
        have hr0 : 0 < r0 := smoothTopFormRatio_pos o (μ t).toPositiveDensity lam x
        have hratio : smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity x =
            smoothTopFormRatio o (μ' t) lam x / r0 :=
          smoothTopFormRatio_eq_div o (μ' t) (μ t).toPositiveDensity lam x
        have hexp : r0 ^ (-(1 + α) / 2 - 1) = r0 ^ (-(1 + α) / 2) * r0⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_neg_one]
        rw [hratio, hexp]
        ring
      · have hrpow := hc₀.rpow_const (p := (1 - α) / 2) fun p _ ↦
          Or.inl (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity lam p.2).ne'
        refine (continuousOn_const (c := 2 / |1 - α|).mul hrpow).congr fun p _ ↦ ?_
        rw [probPhiAlphaEquiv_toSmoothFun, probPhiAlpha_apply]
        rfl
      · have hrpow := hc₀.rpow_const (p := -(1 + α) / 2) fun p _ ↦
          Or.inl (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity lam p.2).ne'
        refine (continuousOn_const (c := Real.sign (1 - α)).mul (hrpow.mul hc₁)).congr
          fun p _ ↦ ?_
        change probPhiAlphaDeriv o α lam (μ p.1).toPositiveDensity (μ' p.1) p.2 = _
        rw [probPhiAlphaDeriv_apply]
        rfl
      · have hrpow1 := hc₀.rpow_const (p := -(1 + α) / 2) fun p _ ↦
          Or.inl (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity lam p.2).ne'
        have hrpow2 := hc₀.rpow_const (p := -(3 + α) / 2) fun p _ ↦
          Or.inl (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity lam p.2).ne'
        have hcont_inner : ContinuousOn (fun p : ℝ × M ↦
            Real.sign (1 - α) *
              (smoothTopFormRatio o (μ p.1).toSmoothForm lam p.2 ^ (-(1 + α) / 2) *
                smoothTopFormRatio o (μ'' p.1) lam p.2 -
                ((1 + α) / 2) *
                  (smoothTopFormRatio o (μ p.1).toSmoothForm lam p.2 ^ (-(3 + α) / 2) *
                    (smoothTopFormRatio o (μ' p.1) lam p.2 *
                      smoothTopFormRatio o (μ' p.1) lam p.2)))) (S ×ˢ Set.univ) :=
          continuousOn_const.mul
            ((hrpow1.mul hc₂).sub (continuousOn_const.mul (hrpow2.mul (hc₁.mul hc₁))))
        refine hcont_inner.congr fun p _ ↦ ?_
        simp only [γ'', probPhiAlphaDeriv_apply, smoothTopFormRatio_sub, smoothTopFormRatio_smul,
          corr, smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul,
          ContMDiffMap.coe_mul, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        set r0 := smoothTopFormRatio o (μ p.1).toSmoothForm lam p.2
        have hr0 : 0 < r0 := smoothTopFormRatio_pos o (μ p.1).toPositiveDensity lam p.2
        have hratio : smoothTopFormRatio o (μ' p.1) (μ p.1).toPositiveDensity p.2 =
            smoothTopFormRatio o (μ' p.1) lam p.2 / r0 :=
          smoothTopFormRatio_eq_div o (μ' p.1) (μ p.1).toPositiveDensity lam p.2
        have hexp : r0 ^ (-(3 + α) / 2) = r0 ^ (-(1 + α) / 2) * r0⁻¹ := by
          have h1 : -(3 + α) / 2 = -(1 + α) / 2 + -1 := by ring
          rw [h1, Real.rpow_add hr0, Real.rpow_neg_one]
        rw [hratio, hexp]
        ring
    · intro t ht
      exact (isProbSphereTangent_probPhiAlphaDeriv_iff o hα lam (μ t) (μ' t)).mpr (htan t ht)
    · intro t ht
      rw [probRadialProj_eq_zero_iff_mem_span o hα lam]
      have hsub_eq : μ'' t - ((1 + α) / 2) • corr t =
          (-(((1 + α) / 2) * fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t))) •
            (μ t).toSmoothForm := by
        rw [heq t ht]
        dsimp only [corr]
        module
      have hself : probPhiAlphaDeriv o α lam (μ t).toPositiveDensity (μ t).toSmoothForm =
          ((1 - α) / 2) • (γ t).toSmoothFun := by
        ext x
        change probPhiAlphaDeriv o α lam (μ t).toPositiveDensity (μ t).toSmoothForm x =
          (((1 - α) / 2) • (probPhiAlphaEquiv o α hα lam (μ t)).toSmoothFun) x
        rw [probPhiAlphaEquiv_toSmoothFun]
        simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [probPhiAlphaDeriv_apply, probPhiAlpha_apply]
        set r0 := smoothTopFormRatio o (μ t).toSmoothForm lam x
        have hr0 : 0 < r0 := smoothTopFormRatio_pos o (μ t).toPositiveDensity lam x
        have hexp : r0 ^ ((1 - α) / 2) = r0 ^ (-(1 + α) / 2) * r0 := by
          have h1 : (1 - α) / 2 = -(1 + α) / 2 + 1 := by ring
          rw [h1, Real.rpow_add hr0, Real.rpow_one]
        have hsign : Real.sign (1 - α) = ((1 - α) / 2) * (2 / |1 - α|) := by
          rw [mul_comm, two_div_abs_mul_half' hα]
        rw [hexp, hsign]
        ring
      have hγ''_eq : γ'' t =
          ((-(((1 + α) / 2) * fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t))) *
            ((1 - α) / 2)) • (γ t).toSmoothFun := by
        dsimp only [γ'']
        rw [hsub_eq, probPhiAlphaDeriv_smul, hself, smul_smul]
      exact ⟨_, hγ''_eq⟩
  · rintro ⟨γ', γ'', hgeod⟩
    obtain ⟨hjets, htan, hproj⟩ := (isProbSphereGeodesicWith_def o α lam γ γ' γ'' S).mp hgeod
    obtain ⟨hd1, hd2, hc₀, hc₁, hc₂⟩ := (hasProbSphereCurveJetsOn_def γ γ' γ'' S).mp hjets
    let μ' : ℝ → SmoothForm I M ℝ k := fun t ↦
      probPhiAlphaDerivInv o α lam (μ t).toPositiveDensity (γ' t)
    let corr : ℝ → SmoothForm I M ℝ k := fun t ↦
      SmoothForm.funSMulₗ (smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity) (μ' t)
    let μ'' : ℝ → SmoothForm I M ℝ k := fun t ↦
      probPhiAlphaDerivInv o α lam (μ t).toPositiveDensity (γ'' t) + ((1 + α) / 2) • corr t
    have hμ_inv : ∀ t : ℝ, μ t = probPhiAlphaInv o α hα lam (γ t) := by
      intro t
      dsimp only [γ]
      rw [← probPhiAlphaEquiv_symm_apply]
      exact ((probPhiAlphaEquiv o α hα lam).left_inv (μ t)).symm
    have hμ'_tan : ∀ t ∈ S, IsProbTangent o (μ' t) := by
      intro t ht
      have h1 := (isProbTangent_probPhiAlphaDerivInv_iff o hα lam (γ t) (γ' t)).mpr (htan t ht)
      have hinv : probPhiAlphaInv o α hα lam (γ t) = μ t := (hμ_inv t).symm
      simpa only [μ', hinv] using h1
    have hhd1 : ∀ t ∈ S, HasSmoothFormDerivAt (fun s ↦ (μ s).toSmoothForm) (μ' t) t := by
      intro t ht
      rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ (μ' t) t]
      intro x
      have hcurve : (fun s ↦ smoothTopFormRatio o (μ s).toSmoothForm lam x) =
          fun s ↦ ((|1 - α| / 2) * (γ s).toSmoothFun x) ^ (2 / (1 - α)) := by
        funext s
        rw [hμ_inv s, smoothTopFormRatio_probPhiAlphaInv_apply]
      rw [hcurve]
      have hinner : HasDerivAt (fun s ↦ (|1 - α| / 2) * (γ s).toSmoothFun x)
          ((|1 - α| / 2) * γ' t x) t :=
        ((hasProbSphereCurveDerivAt_def _ _ _).mp (hd1 t ht) x).const_mul (|1 - α| / 2)
      have hpos : 0 < (|1 - α| / 2) * (γ t).toSmoothFun x :=
        mul_pos (abs_div_two_pos' hα) ((γ t).pos x)
      have hrpow := HasDerivAt.rpow_const (p := 2 / (1 - α)) hinner (Or.inl hpos.ne')
      refine hrpow.congr_deriv ?_
      rw [smoothTopFormRatio_probPhiAlphaDerivInv, hμ_inv t,
        smoothTopFormRatio_probPhiAlphaInv_apply]
      set u := (|1 - α| / 2) * (γ t).toSmoothFun x
      have hu : 0 < u := hpos
      have hexp1 : 2 / (1 - α) - 1 = (1 + α) / (1 - α) := by
        have hne := one_sub_ne hα; field_simp; ring
      have hexp2 : (2 / (1 - α)) * ((1 + α) / 2) = (1 + α) / (1 - α) := by
        have hne := one_sub_ne hα; field_simp
      have hsign : (2 / (1 - α)) * (|1 - α| / 2) = Real.sign (1 - α) := by
        rcases lt_or_gt_of_ne (one_sub_ne hα) with hlt | hgt
        · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; have hne := hlt.ne; field_simp
        · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; have hne := hgt.ne'; field_simp
      rw [hexp1, ← Real.rpow_mul hu.le, hexp2]
      calc |1 - α| / 2 * γ' t x * (2 / (1 - α)) * u ^ ((1 + α) / (1 - α))
        _ = ((2 / (1 - α)) * (|1 - α| / 2)) * (u ^ ((1 + α) / (1 - α)) * γ' t x) := by ring
        _ = _ := by rw [hsign]
    have hhd2 : ∀ t ∈ S, HasSmoothFormDerivAt μ' (μ'' t) t := by
      intro t ht
      rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ (μ'' t) t]
      intro x
      have hcurve : (fun s ↦ smoothTopFormRatio o (μ' s) lam x) =
          fun s ↦ Real.sign (1 - α) *
            ((smoothTopFormRatio o (μ s).toSmoothForm lam x) ^ ((1 + α) / 2) * γ' s x) := by
        funext s
        exact smoothTopFormRatio_probPhiAlphaDerivInv o α lam (μ s).toPositiveDensity (γ' s) x
      rw [hcurve]
      have hr : HasDerivAt (fun s ↦ smoothTopFormRatio o (μ s).toSmoothForm lam x)
          (smoothTopFormRatio o (μ' t) lam x) t :=
        (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ (μ' t) t).mp (hhd1 t ht) x
      have hpos : 0 < smoothTopFormRatio o (μ t).toSmoothForm lam x :=
        smoothTopFormRatio_pos o (μ t).toPositiveDensity lam x
      have hrpow := HasDerivAt.rpow_const (p := (1 + α) / 2) hr (Or.inl hpos.ne')
      have hmul := (hrpow.mul ((hasProbSphereCurveDerivAt_def _ _ _).mp (hd2 t ht) x)).const_mul
        (Real.sign (1 - α))
      refine hmul.congr_deriv ?_
      simp only [μ'', smoothTopFormRatio_add, smoothTopFormRatio_smul,
        smoothTopFormRatio_probPhiAlphaDerivInv, corr, smoothTopFormRatio_funSMulₗ_left,
        ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.add_apply,
        Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      set r0 := smoothTopFormRatio o (μ t).toSmoothForm lam x
      have hr0 : 0 < r0 := hpos
      have hratio : smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity x =
          smoothTopFormRatio o (μ' t) lam x / r0 :=
        smoothTopFormRatio_eq_div o (μ' t) (μ t).toPositiveDensity lam x
      have hμ't : smoothTopFormRatio o (μ' t) lam x =
          Real.sign (1 - α) * (r0 ^ ((1 + α) / 2) * γ' t x) :=
        smoothTopFormRatio_probPhiAlphaDerivInv o α lam (μ t).toPositiveDensity (γ' t) x
      have hexp : r0 ^ ((1 + α) / 2 - 1) = r0 ^ ((1 + α) / 2) * r0⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_neg_one]
      have hlin : ((1 + α) / 2) * (r0 ^ ((1 + α) / 2) * r0 ^ ((1 + α) / 2) * r0⁻¹) *
            (γ' t x * γ' t x) =
          (Real.sign (1 - α) * Real.sign (1 - α)) *
            (((1 + α) / 2) * (r0 ^ ((1 + α) / 2) * r0 ^ ((1 + α) / 2) * r0⁻¹) *
              (γ' t x * γ' t x)) := by
        rw [sign_one_sub_sq' hα, one_mul]
      rw [hratio, hμ't, hexp]
      calc Real.sign (1 - α) *
            ((Real.sign (1 - α) * (r0 ^ ((1 + α) / 2) * γ' t x)) *
              ((1 + α) / 2) * (r0 ^ ((1 + α) / 2) * r0⁻¹) * γ' t x +
              r0 ^ ((1 + α) / 2) * γ'' t x)
        _ = (Real.sign (1 - α) * Real.sign (1 - α)) *
              (((1 + α) / 2) * (r0 ^ ((1 + α) / 2) * r0 ^ ((1 + α) / 2) * r0⁻¹) *
                (γ' t x * γ' t x)) +
              Real.sign (1 - α) * (r0 ^ ((1 + α) / 2) * γ'' t x) := by ring
        _ = Real.sign (1 - α) * (r0 ^ ((1 + α) / 2) * γ'' t x) +
              ((1 + α) / 2) *
                ((Real.sign (1 - α) * (r0 ^ ((1 + α) / 2) * γ' t x)) * r0⁻¹ *
                  (Real.sign (1 - α) * (r0 ^ ((1 + α) / 2) * γ' t x))) := by
            rw [sign_one_sub_sq' hα, one_mul, hlin]
            ring
    have hcont_base :
        ContinuousOn (fun p : ℝ × M ↦ smoothTopFormRatio o (μ p.1).toSmoothForm lam p.2)
          (S ×ˢ Set.univ) := by
      have hmul := (continuousOn_const (c := |1 - α| / 2).mul hc₀).rpow_const (p := 2 / (1 - α))
        fun p _ ↦ Or.inl (mul_pos (abs_div_two_pos' hα) ((γ p.1).pos p.2)).ne'
      refine hmul.congr fun p _ ↦ ?_
      simp only [Pi.mul_apply]
      rw [hμ_inv p.1, smoothTopFormRatio_probPhiAlphaInv_apply]
    have hcont_μ' : ContinuousOn (fun p : ℝ × M ↦ smoothTopFormRatio o (μ' p.1) lam p.2)
        (S ×ˢ Set.univ) := by
      have hrpow := hcont_base.rpow_const (p := (1 + α) / 2) fun p _ ↦
        Or.inl (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity lam p.2).ne'
      refine (continuousOn_const (c := Real.sign (1 - α)).mul (hrpow.mul hc₁)).congr
        fun p _ ↦ ?_
      exact smoothTopFormRatio_probPhiAlphaDerivInv o α lam
        (μ p.1).toPositiveDensity (γ' p.1) p.2
    have hcont_μ'' : ContinuousOn (fun p : ℝ × M ↦ smoothTopFormRatio o (μ'' p.1) lam p.2)
        (S ×ˢ Set.univ) := by
      have hrpow1 := hcont_base.rpow_const (p := (1 + α) / 2) fun p _ ↦
        Or.inl (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity lam p.2).ne'
      have hrpow2 := hcont_base.rpow_const (p := -1) fun p _ ↦
        Or.inl (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity lam p.2).ne'
      have h1 := continuousOn_const (c := Real.sign (1 - α)).mul (hrpow1.mul hc₂)
      have h2 := continuousOn_const (c := (1 + α) / 2).mul ((hcont_μ'.mul hrpow2).mul hcont_μ')
      refine (h1.add h2).congr fun p _ ↦ ?_
      simp only [μ'', smoothTopFormRatio_add, smoothTopFormRatio_smul,
        smoothTopFormRatio_probPhiAlphaDerivInv, corr, smoothTopFormRatio_funSMulₗ_left,
        ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.add_apply,
        Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      rw [smoothTopFormRatio_eq_div o (μ' p.1) (μ p.1).toPositiveDensity lam p.2,
        Real.rpow_neg_one, div_eq_mul_inv]
      ring
    have hμ''_int : ∀ t ∈ S, integralTopForm o (μ'' t).1 = 0 := by
      have hF_deriv : ∀ t ∈ S, ∀ x : M,
          HasDerivAt (fun s ↦ smoothTopFormRatio o (μ' s) lam x)
            (smoothTopFormRatio o (μ'' t) lam x) t := fun t ht x ↦
        (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ (μ'' t) t).mp (hhd2 t ht) x
      have hconst0 : ∀ t ∈ S,
          integralTopForm o
            (SmoothForm.funSMulₗ (smoothTopFormRatio o (μ' t) lam) lam.toSmoothForm).1 = 0 := by
        intro t ht
        rw [funSMulₗ_smoothTopFormRatio]
        exact (isProbTangent_iff o (μ' t)).mp (hμ'_tan t ht)
      have hz :=
        integralTopForm_deriv_eq_zero_of_const_convex o lam hS hSn hF_deriv hcont_μ'' hconst0
      intro t ht
      have h1 := hz t ht
      rwa [funSMulₗ_smoothTopFormRatio] at h1
    refine ⟨μ', μ'', (isProbAlphaGeodesicWith_def _ _ _ _ _ _).mpr
      ⟨(hasDensCurveJetsOn_def _ _ _ _ _).mpr ⟨hhd1, hhd2, fun lam₀ ↦ ⟨?_, ?_, ?_⟩⟩, hμ'_tan, ?_⟩⟩
    · have hratio_cont : Continuous (fun x : M ↦ smoothTopFormRatio o lam.toSmoothForm lam₀ x) :=
        (smoothTopFormRatio o lam.toSmoothForm lam₀).contMDiff.continuous
      refine (hcont_base.mul (hratio_cont.comp continuous_snd).continuousOn).congr fun p _ ↦ ?_
      exact congrArg (fun g ↦ g p.2)
        (smoothTopFormRatio_mul_ratio o (μ p.1).toSmoothForm lam lam₀).symm
    · have hratio_cont : Continuous (fun x : M ↦ smoothTopFormRatio o lam.toSmoothForm lam₀ x) :=
        (smoothTopFormRatio o lam.toSmoothForm lam₀).contMDiff.continuous
      refine (hcont_μ'.mul (hratio_cont.comp continuous_snd).continuousOn).congr fun p _ ↦ ?_
      exact congrArg (fun g ↦ g p.2) (smoothTopFormRatio_mul_ratio o (μ' p.1) lam lam₀).symm
    · have hratio_cont : Continuous (fun x : M ↦ smoothTopFormRatio o lam.toSmoothForm lam₀ x) :=
        (smoothTopFormRatio o lam.toSmoothForm lam₀).contMDiff.continuous
      refine (hcont_μ''.mul (hratio_cont.comp continuous_snd).continuousOn).congr fun p _ ↦ ?_
      exact congrArg (fun g ↦ g p.2) (smoothTopFormRatio_mul_ratio o (μ'' p.1) lam lam₀).symm
    · intro t ht
      obtain ⟨c, hc⟩ := (probRadialProj_eq_zero_iff_mem_span o hα lam (γ t) (γ'' t)).mp (hproj t ht)
      have hself : probPhiAlphaDerivInv o α lam (μ t).toPositiveDensity (γ t).toSmoothFun =
          (2 / (1 - α)) • (μ t).toSmoothForm := by
        have h1 : probPhiAlphaDeriv o α lam (μ t).toPositiveDensity (μ t).toSmoothForm =
            ((1 - α) / 2) • (γ t).toSmoothFun := by
          ext x
          change probPhiAlphaDeriv o α lam (μ t).toPositiveDensity (μ t).toSmoothForm x =
            (((1 - α) / 2) • (probPhiAlphaEquiv o α hα lam (μ t)).toSmoothFun) x
          rw [probPhiAlphaEquiv_toSmoothFun]
          simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [probPhiAlphaDeriv_apply, probPhiAlpha_apply]
          set r0 := smoothTopFormRatio o (μ t).toSmoothForm lam x
          have hr0 : 0 < r0 := smoothTopFormRatio_pos o (μ t).toPositiveDensity lam x
          have hexp : r0 ^ ((1 - α) / 2) = r0 ^ (-(1 + α) / 2) * r0 := by
            have h2 : (1 - α) / 2 = -(1 + α) / 2 + 1 := by ring
            rw [h2, Real.rpow_add hr0, Real.rpow_one]
          have hsign : Real.sign (1 - α) = ((1 - α) / 2) * (2 / |1 - α|) := by
            rw [mul_comm, two_div_abs_mul_half' hα]
          rw [hexp, hsign]
          ring
        have h2 := congrArg (probPhiAlphaDerivInv o α lam (μ t).toPositiveDensity) h1
        rw [probPhiAlphaDerivInv_probPhiAlphaDeriv o hα, probPhiAlphaDerivInv_smul] at h2
        have h3 := congrArg (fun η ↦ (2 / (1 - α)) • η) h2
        rw [smul_smul] at h3
        have hne := one_sub_ne hα
        have h4 : (2 / (1 - α)) * ((1 - α) / 2) = 1 := by field_simp
        rw [h4, one_smul] at h3
        exact h3.symm
      have hμ''_span :
          μ'' t = (c * (2 / (1 - α))) • (μ t).toSmoothForm + ((1 + α) / 2) • corr t := by
        dsimp only [μ'']
        rw [hc, probPhiAlphaDerivInv_smul, hself, smul_smul]
      have hint_corr : integralTopForm o (corr t).1 =
          fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) := by
        rw [fisherRaoMetric_def]
        congr 2
        ext x v
        simp only [corr, funSMulₗ_apply', ContMDiffMap.coe_mul, Pi.mul_apply]
        have hratio := smoothTopFormRatio_smul_apply o (μ' t) (μ t).toPositiveDensity x
        have hval := DFunLike.congr_fun hratio v
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hval ⊢
        rw [← hval]
        ring
      have hint_eq : integralTopForm o (μ'' t).1 =
          (c * (2 / (1 - α))) * integralTopForm o (μ t).toSmoothForm.1 +
            ((1 + α) / 2) * integralTopForm o (corr t).1 := by
        have hrew : μ'' t = SmoothForm.funSMulₗ
            ((c * (2 / (1 - α))) • smoothTopFormRatio o (μ t).toSmoothForm lam +
              ((1 + α) / 2) • smoothTopFormRatio o (corr t) lam) lam.toSmoothForm := by
          ext x v
          rw [hμ''_span, funSMulₗ_apply']
          change (c * (2 / (1 - α))) * (μ t).toSmoothForm.1 x v + ((1 + α) / 2) * (corr t).1 x v =
            _ * lam.toSmoothForm.1 x v
          simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          have h1 := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (μ t).toSmoothForm lam x) v
          have h2 := DFunLike.congr_fun (smoothTopFormRatio_smul_apply o (corr t) lam x) v
          simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 h2
          rw [← h1, ← h2]
          ring
        rw [hrew, integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_smul,
          integralTopForm_funSMulₗ_smul, funSMulₗ_smoothTopFormRatio, funSMulₗ_smoothTopFormRatio]
      rw [hμ''_int t ht, (μ t).integral_eq_one, mul_one, hint_corr] at hint_eq
      have hc_val : c * (2 / (1 - α)) =
          -((1 + α) / 2) * fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) := by
        linarith
      rw [hμ''_span, hc_val]
      dsimp only [corr]
      module

end SphereGeodesicsAndEquiv

end Papers.arxiv_2508_00371
