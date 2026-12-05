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

public import Papers.arxiv_2508_00371.ProbMetricity

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Flat $L^2(\lambda)$ Pullback Chart and Geodesic Completeness for $\alpha = 1$

Adapted logarithmic chart $\tilde{\Phi}_1 : \mathrm{Prob}(M) \to C^\infty_0(M, \lambda)$,
isometry with the flat $L^2(\lambda)$ metric $\tilde{G}^1$, and global geodesic completeness
(IVP and BVP) for $\overline{\nabla}^{(1)}$ on $\mathrm{Prob}(M)$, formalized under standard Lean
axioms for `arXiv:2508.00371v1` (`alpha_v2.tex`, Remark 4.3).

Main declarations:
- `probTildePhi1`, `integralTopForm_probTildePhi1`, `probTildePhi1Inv`, `probTildePhi1Equiv`,
  `range_probTildePhi1_eq`: isometric bijection between $\mathrm{Prob}(M)$ and zero-average smooth
  functions with respect to $\lambda$.
- `probTildePhi1Deriv`, `hasDerivAt_probTildePhi1_probRay`,
  `l2Metric_probTildePhi1Deriv_eq_probTildeG1Metric`: differential of $\tilde{\Phi}_1$ and
  pullback of the flat $L^2(\lambda)$ metric to $\tilde{G}^1$.
- `probExpGeodesicOne`, `isProbAlphaGeodesic_probExpGeodesicOne`,
  `existsUnique_probAlphaGeodesic_one_ivp`, `existsUnique_probAlphaGeodesic_one_bvp`: closed-form
  geodesics for $\overline{\nabla}^{(1)}$ and global IVP/BVP uniqueness.

Source correspondence (`arXiv:2508.00371v1`, `alpha_v2.tex`):
- `\label{rem:alpha1}` -> `probTildePhi1`, `probTildePhi1Equiv`, `probTildePhi1Deriv`,
  `l2Metric_probTildePhi1Deriv_eq_probTildeG1Metric`, `probExpGeodesicOne`,
  `isProbAlphaGeodesic_probExpGeodesicOne`, `existsUnique_probAlphaGeodesic_one_ivp`,
  `existsUnique_probAlphaGeodesic_one_bvp`.

Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_apply (f : C^∞⟮I, M; ℝ⟯) (μ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (SmoothForm.funSMulₗ f μ).1 x v = f x * μ.1 x v := by
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma funSMulₗ_one (μ : SmoothForm I M ℝ k) :
    SmoothForm.funSMulₗ (1 : C^∞⟮I, M; ℝ⟯) μ = μ := by
  ext x v
  rw [funSMulₗ_apply, ContMDiffMap.coe_one, Pi.one_apply, one_mul]

private lemma normalize_smul_positiveDensity [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (ν : PositiveDensity o) {c : ℝ}
    (hc : 0 < c) :
    PositiveDensity.normalize ⟨c • ν.toSmoothForm, ν.isPositive.smul hc⟩ = ν.normalize := by
  apply ProbabilityDensity.ext
  rw [PositiveDensity.toSmoothForm_normalize, PositiveDensity.toSmoothForm_normalize]
  change (integralTopForm o (c • ν.toSmoothForm).1)⁻¹ • (c • ν.toSmoothForm) = _
  rw [SmoothForm.smul_toRoughForm, integralTopForm_smul, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

private lemma isConst_of_hasDerivWithinAt_zero_convex {f : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (hd : ∀ t ∈ S, HasDerivWithinAt f 0 S t) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ S) (ht₁ : t₁ ∈ S) : f t₁ = f t₀ := by
  rcases eq_or_ne t₁ t₀ with rfl | hne
  · rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Icc t₁ t₀ ⊆ S := hS.ordConnected.out ht₁ ht₀
      have hcont : ContinuousOn f (Icc t₁ t₀) :=
        fun t ht ↦ ((hd t (hsub ht)).continuousWithinAt).mono hsub
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont fun t ht ↦
        (hd t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (mem_of_superset (isOpen_Ioo.mem_nhds ht) (Ioo_subset_Icc_self.trans hsub))
      have h0 : (f t₀ - f t₁) / (t₀ - t₁) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      exact (sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr hlt.ne'))).symm
    · have hsub : Icc t₀ t₁ ⊆ S := hS.ordConnected.out ht₀ ht₁
      have hcont : ContinuousOn f (Icc t₀ t₁) :=
        fun t ht ↦ ((hd t (hsub ht)).continuousWithinAt).mono hsub
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hgt hcont fun t ht ↦
        (hd t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (mem_of_superset (isOpen_Ioo.mem_nhds ht) (Ioo_subset_Icc_self.trans hsub))
      have h0 : (f t₁ - f t₀) / (t₁ - t₀) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr hgt.ne'))

private lemma hasDerivWithinAt_integralTopForm_funSMulₗ_of_convex [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ : PositiveDensity o)
    {F F' : ℝ → C^∞⟮I, M; ℝ⟯} {S : Set ℝ} {t₀ : ℝ} (hS : Convex ℝ S) (ht₀ : t₀ ∈ S)
    (hderiv : ∀ t ∈ S, ∀ x, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (hcont : ContinuousOn (fun p : ℝ × M ↦ F' p.1 p.2) (S ×ˢ univ)) :
    HasDerivWithinAt (fun t ↦ integralTopForm o (SmoothForm.funSMulₗ (F t) μ.toSmoothForm).1)
      (integralTopForm o (SmoothForm.funSMulₗ (F' t₀) μ.toSmoothForm).1) S t₀ := by
  set V := integralTopForm o μ.toSmoothForm.1
  have hV : 0 ≤ V := integralTopForm_nonneg o fun x c hc ↦
    ((isPositiveTopForm_iff o _).mp μ.isPositive x c hc).le
  refine HasDerivWithinAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  set η : ℝ := c / (V + 1)
  have hη : 0 < η := div_pos hc (by linarith)
  have hcont_sub : Continuous (fun p : S × M ↦ |F' p.1.1 p.2 - F' t₀ p.2|) := by
    have h1 : Continuous (fun p : S × M ↦ F' p.1.1 p.2) :=
      hcont.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
        fun p ↦ ⟨p.1.2, mem_univ _⟩
    have h2 : Continuous (fun p : S × M ↦ F' t₀ p.2) :=
      (map_continuous (F' t₀)).comp continuous_snd
    exact (h1.sub h2).abs
  let W : Set (S × M) := {p | |F' p.1.1 p.2 - F' t₀ p.2| < η}
  have hW_open : IsOpen W := isOpen_lt hcont_sub continuous_const
  have hW_sub : ({⟨t₀, ht₀⟩} : Set S) ×ˢ (univ : Set M) ⊆ W := by
    intro p hp
    have hp1 : p.1 = ⟨t₀, ht₀⟩ := mem_singleton_iff.mp hp.1
    change |F' p.1.1 p.2 - F' t₀ p.2| < η
    rw [hp1, sub_self, abs_zero]
    exact hη
  obtain ⟨U₁, V₁, hU₁_open, _, ht₀_U₁, hV₁_univ, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hW_sub
  have hU₁_nhds : U₁ ∈ 𝓝 (⟨t₀, ht₀⟩ : S) := hU₁_open.mem_nhds (ht₀_U₁ rfl)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hU₁_nhds
  filter_upwards [inter_mem_nhdsWithin S (ball_mem_nhds t₀ hδ)] with t ht
  have hrem_le (x : M) : |F t x - F t₀ x - (t - t₀) * F' t₀ x| ≤ η * ‖t - t₀‖ := by
    have hd (s : ℝ) (hs : s ∈ ball t₀ δ ∩ S) :
        HasDerivWithinAt (fun u ↦ F u x - u * F' t₀ x) (F' s x - F' t₀ x)
          (ball t₀ δ ∩ S) s := by
      have h1 := (hderiv s hs.2 x).fun_sub ((hasDerivAt_id s).mul_const (F' t₀ x))
      simpa only [id_eq, one_mul] using h1.hasDerivWithinAt
    have hbound (s : ℝ) (hs : s ∈ ball t₀ δ ∩ S) : ‖F' s x - F' t₀ x‖ ≤ η := by
      have hsU : (⟨s, hs.2⟩ : S) ∈ U₁ := hδ_ball hs.1
      have hmem := hUV_sub (mk_mem_prod hsU (hV₁_univ (mem_univ x)))
      exact (le_of_lt (by simpa [W] using hmem))
    have hmvt := ((convex_ball t₀ δ).inter hS).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hbound ⟨mem_ball_self hδ, ht₀⟩ ⟨ht.2, ht.1⟩
    have halg : (F t x - t * F' t₀ x) - (F t₀ x - t₀ * F' t₀ x) =
        F t x - F t₀ x - (t - t₀) * F' t₀ x := by ring
    rwa [halg, Real.norm_eq_abs] at hmvt
  let Δ : C^∞⟮I, M; ℝ⟯ := F t - F t₀ - (t - t₀) • F' t₀
  have hlin : integralTopForm o (SmoothForm.funSMulₗ (F t) μ.toSmoothForm).1 -
      integralTopForm o (SmoothForm.funSMulₗ (F t₀) μ.toSmoothForm).1 -
      (t - t₀) • integralTopForm o (SmoothForm.funSMulₗ (F' t₀) μ.toSmoothForm).1 =
      integralTopForm o (SmoothForm.funSMulₗ Δ μ.toSmoothForm).1 := by
    rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_sub,
      integralTopForm_funSMulₗ_smul, smul_eq_mul]
  rw [hlin, Real.norm_eq_abs]
  calc |integralTopForm o (SmoothForm.funSMulₗ Δ μ.toSmoothForm).1|
    _ ≤ (η * ‖t - t₀‖) * V := abs_integralTopForm_funSMulₗ_le o μ Δ hrem_le
    _ = (c * (V / (V + 1))) * ‖t - t₀‖ := by dsimp only [η]; ring
    _ ≤ (c * 1) * ‖t - t₀‖ := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
    _ = c * ‖t - t₀‖ := by ring

end Helpers

section TildePhi1AndEquiv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- Adapted logarithmic chart $\tilde{\Phi}_1 : \mathrm{Prob}(M) \to C^\infty(M, \mathbb{R})$
for $\alpha = 1$:
$\tilde{\Phi}_1(\mu) = \log(\mu / \lambda) - \left(\int_M \log(\mu / \lambda)\,\lambda\right)
\cdot 1$. -/
def probTildePhi1 [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : ProbabilityDensity o) : C^∞⟮I, M; ℝ⟯ :=
  let logRatio := smoothLog (smoothTopFormRatio o μ.toSmoothForm lam.toPositiveDensity)
    (smoothTopFormRatio_pos o μ.toPositiveDensity lam.toPositiveDensity)
  logRatio -
    (integralTopForm o (SmoothForm.funSMulₗ logRatio lam.toSmoothForm).1) •
      (1 : C^∞⟮I, M; ℝ⟯)

theorem probTildePhi1_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : ProbabilityDensity o) :
    probTildePhi1 o lam μ =
      let logRatio := smoothLog (smoothTopFormRatio o μ.toSmoothForm lam.toPositiveDensity)
        (smoothTopFormRatio_pos o μ.toPositiveDensity lam.toPositiveDensity)
      logRatio -
        (integralTopForm o (SmoothForm.funSMulₗ logRatio lam.toSmoothForm).1) •
          (1 : C^∞⟮I, M; ℝ⟯) := (rfl)

@[simp, grind =]
theorem probTildePhi1_apply [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : ProbabilityDensity o) (x : M) :
    probTildePhi1 o lam μ x =
      Real.log (smoothTopFormRatio o μ.toSmoothForm lam.toPositiveDensity x) -
        integralTopForm o (SmoothForm.funSMulₗ
          (smoothLog (smoothTopFormRatio o μ.toSmoothForm lam.toPositiveDensity)
            (smoothTopFormRatio_pos o μ.toPositiveDensity lam.toPositiveDensity))
          lam.toSmoothForm).1 := by
  rw [probTildePhi1_def]
  simp [smoothLog_apply]

@[simp, grind =]
theorem probTildePhi1_self [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o) :
    probTildePhi1 o lam lam = 0 := by
  rw [probTildePhi1_def]
  have hlog : smoothLog (smoothTopFormRatio o lam.toSmoothForm lam.toPositiveDensity)
      (smoothTopFormRatio_pos o lam.toPositiveDensity lam.toPositiveDensity) = 0 := by
    ext x
    rw [smoothLog_apply, smoothTopFormRatio_self]
    simp
  dsimp only
  rw [hlog]
  have hz : SmoothForm.funSMulₗ (0 : C^∞⟮I, M; ℝ⟯) lam.toSmoothForm = 0 := by
    ext x v; rw [funSMulₗ_apply]; simp
  have hint0 : integralTopForm o (SmoothForm.funSMulₗ (0 : C^∞⟮I, M; ℝ⟯) lam.toSmoothForm).1 =
      0 := by
    rw [hz]
    change integralTopForm o (0 : RoughForm I M ℝ k) = 0
    exact integralTopForm_zero o
  rw [hint0, zero_smul, sub_zero]

/-- Every image $\tilde{\Phi}_1(\mu)$ has zero average with respect to $\lambda$. -/
theorem integralTopForm_probTildePhi1 [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o) :
    integralTopForm o (SmoothForm.funSMulₗ (probTildePhi1 o lam μ) lam.toSmoothForm).1 = 0 := by
  rw [probTildePhi1_def]
  dsimp only
  rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul, funSMulₗ_one,
    lam.integral_eq_one, mul_one, sub_self]

/-- Inverse map $\tilde{\Phi}_1^{-1} : C^\infty(M, \mathbb{R}) \to \mathrm{Prob}(M)$ sending $g$
to the normalized exponential density $e^g \lambda / \int_M e^g \lambda$. -/
def probTildePhi1Inv [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    (g : C^∞⟮I, M; ℝ⟯) : ProbabilityDensity o :=
  PositiveDensity.normalize
    ⟨SmoothForm.funSMulₗ (smoothExp g) lam.toSmoothForm,
      lam.isPositive.funSMulₗ (smoothExp_pos g)⟩

theorem probTildePhi1Inv_def [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    (g : C^∞⟮I, M; ℝ⟯) :
    probTildePhi1Inv o lam g =
      PositiveDensity.normalize
        ⟨SmoothForm.funSMulₗ (smoothExp g) lam.toSmoothForm,
          lam.isPositive.funSMulₗ (smoothExp_pos g)⟩ := (rfl)

theorem toSmoothForm_probTildePhi1Inv [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    (g : C^∞⟮I, M; ℝ⟯) :
    (probTildePhi1Inv o lam g).toSmoothForm =
      (integralTopForm o (SmoothForm.funSMulₗ (smoothExp g) lam.toSmoothForm).1)⁻¹ •
        SmoothForm.funSMulₗ (smoothExp g) lam.toSmoothForm :=
  PositiveDensity.toSmoothForm_normalize _

theorem probTildePhi1_probTildePhi1Inv [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    (g : C^∞⟮I, M; ℝ⟯) :
    probTildePhi1 o lam (probTildePhi1Inv o lam g) =
      g - (integralTopForm o (SmoothForm.funSMulₗ g lam.toSmoothForm).1) • (1 : C^∞⟮I, M; ℝ⟯) := by
  let Z := integralTopForm o (SmoothForm.funSMulₗ (smoothExp g) lam.toSmoothForm).1
  have hZ : 0 < Z :=
    integralTopForm_funSMulₗ_pos lam.isPositive (fun x ↦ (smoothExp_pos g x).le)
      (x₀ := Classical.arbitrary M) (smoothExp_pos g _)
  have hratio : smoothTopFormRatio o (probTildePhi1Inv o lam g).toSmoothForm lam.toPositiveDensity =
      Z⁻¹ • smoothExp g := by
    rw [toSmoothForm_probTildePhi1Inv, smoothTopFormRatio_smul, smoothTopFormRatio_funSMulₗ]
  have hlog : smoothLog
      (smoothTopFormRatio o (probTildePhi1Inv o lam g).toSmoothForm lam.toPositiveDensity)
      (smoothTopFormRatio_pos o (probTildePhi1Inv o lam g).toPositiveDensity
        lam.toPositiveDensity) =
      g - (Real.log Z) • (1 : C^∞⟮I, M; ℝ⟯) := by
    ext x
    rw [smoothLog_apply, hratio, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      smoothExp_apply, Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    simp [sub_eq_add_neg, add_comm]
  rw [probTildePhi1_def]
  dsimp only
  rw [hlog, integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul, funSMulₗ_one,
    lam.integral_eq_one, mul_one]
  ext x
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.sub_apply,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  ring

theorem probTildePhi1_probTildePhi1Inv_of_integral_eq_zero [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    (g : C^∞⟮I, M; ℝ⟯) (hg : integralTopForm o (SmoothForm.funSMulₗ g lam.toSmoothForm).1 = 0) :
    probTildePhi1 o lam (probTildePhi1Inv o lam g) = g := by
  rw [probTildePhi1_probTildePhi1Inv, hg, zero_smul, sub_zero]

@[simp, grind =]
theorem probTildePhi1Inv_probTildePhi1 [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o) :
    probTildePhi1Inv o lam (probTildePhi1 o lam μ) = μ := by
  set c := integralTopForm o (SmoothForm.funSMulₗ
    (smoothLog (smoothTopFormRatio o μ.toSmoothForm lam.toPositiveDensity)
      (smoothTopFormRatio_pos o μ.toPositiveDensity lam.toPositiveDensity))
    lam.toSmoothForm).1
  have hexp : smoothExp (probTildePhi1 o lam μ) =
      Real.exp (-c) • smoothTopFormRatio o μ.toSmoothForm lam.toPositiveDensity := by
    ext x
    rw [probTildePhi1_def]
    dsimp only
    rw [smoothExp_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one,
      Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, smoothLog_apply,
      sub_eq_add_neg, Real.exp_add, Real.exp_log (smoothTopFormRatio_pos o _ _ x)]
    ring
  have hform : SmoothForm.funSMulₗ (smoothExp (probTildePhi1 o lam μ)) lam.toSmoothForm =
      Real.exp (-c) • μ.toSmoothForm := by
    rw [hexp]
    ext x v
    rw [funSMulₗ_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc]
    have h1 := DFunLike.congr_fun
      (smoothTopFormRatio_smul_apply o μ.toSmoothForm lam.toPositiveDensity x) v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1
    rw [h1]
  rw [probTildePhi1Inv_def]
  have heq : (⟨SmoothForm.funSMulₗ (smoothExp (probTildePhi1 o lam μ)) lam.toSmoothForm,
      lam.isPositive.funSMulₗ (smoothExp_pos _)⟩ : PositiveDensity o) =
      ⟨Real.exp (-c) • μ.toSmoothForm, μ.isPositive.smul (Real.exp_pos _)⟩ :=
    PositiveDensity.ext hform
  rw [heq, normalize_smul_positiveDensity o μ.toPositiveDensity (Real.exp_pos _),
    ProbabilityDensity.normalize_toPositiveDensity]

/-- Exact range of $\tilde{\Phi}_1 : \mathrm{Prob}(M) \to C^\infty(M, \mathbb{R})$: all
$\lambda$-zero-average smooth functions. -/
theorem range_probTildePhi1_eq [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o) :
    Set.range (probTildePhi1 o lam) =
      {g : C^∞⟮I, M; ℝ⟯ |
        integralTopForm o (SmoothForm.funSMulₗ g lam.toSmoothForm).1 = 0} := by
  ext g
  constructor
  · rintro ⟨μ, rfl⟩
    exact integralTopForm_probTildePhi1 o lam μ
  · intro hg
    exact ⟨probTildePhi1Inv o lam g,
      probTildePhi1_probTildePhi1Inv_of_integral_eq_zero o lam g hg⟩

/-- Bijection $\tilde{\Phi}_1 : \mathrm{Prob}(M) \simeq \{g \in C^\infty(M) \mid \int_M g\lambda =
0\}$. -/
def probTildePhi1Equiv [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o) :
    ProbabilityDensity o ≃
      {g : C^∞⟮I, M; ℝ⟯ //
        integralTopForm o (SmoothForm.funSMulₗ g lam.toSmoothForm).1 = 0} where
  toFun μ := ⟨probTildePhi1 o lam μ, integralTopForm_probTildePhi1 o lam μ⟩
  invFun g := probTildePhi1Inv o lam g.1
  left_inv := probTildePhi1Inv_probTildePhi1 o lam
  right_inv g := Subtype.ext (probTildePhi1_probTildePhi1Inv_of_integral_eq_zero o lam g.1 g.2)

@[simp, grind =]
theorem probTildePhi1Equiv_apply [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o) :
    (probTildePhi1Equiv o lam μ).1 = probTildePhi1 o lam μ := (rfl)

@[simp, grind =]
theorem probTildePhi1Equiv_symm_apply [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    (g : {g : C^∞⟮I, M; ℝ⟯ //
      integralTopForm o (SmoothForm.funSMulₗ g lam.toSmoothForm).1 = 0}) :
    (probTildePhi1Equiv o lam).symm g = probTildePhi1Inv o lam g.1 := (rfl)

end TildePhi1AndEquiv

section DifferentialAndIsometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- Differential $T_\mu \tilde{\Phi}_1(a) = \frac{a}{\mu} - \left(\int_M \frac{a}{\mu}\,\lambda
\right) \cdot 1$ of `probTildePhi1` at $\mu$ in direction $a$. -/
def probTildePhi1Deriv [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) : C^∞⟮I, M; ℝ⟯ :=
  let r := smoothTopFormRatio o a μ.toPositiveDensity
  r - (integralTopForm o (SmoothForm.funSMulₗ r lam.toSmoothForm).1) • (1 : C^∞⟮I, M; ℝ⟯)

theorem probTildePhi1Deriv_def [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) :
    probTildePhi1Deriv o lam μ a =
      let r := smoothTopFormRatio o a μ.toPositiveDensity
      r - (integralTopForm o (SmoothForm.funSMulₗ r lam.toSmoothForm).1) •
        (1 : C^∞⟮I, M; ℝ⟯) := (rfl)

@[simp, grind =]
theorem probTildePhi1Deriv_apply [NeZero k] (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam μ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) (x : M) :
    probTildePhi1Deriv o lam μ a x =
      smoothTopFormRatio o a μ.toPositiveDensity x -
        integralTopForm o (SmoothForm.funSMulₗ
          (smoothTopFormRatio o a μ.toPositiveDensity) lam.toSmoothForm).1 := by
  rw [probTildePhi1Deriv_def]
  simp

theorem integralTopForm_probTildePhi1Deriv [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ (probTildePhi1Deriv o lam μ a) lam.toSmoothForm).1 =
      0 := by
  rw [probTildePhi1Deriv_def]
  dsimp only
  rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul, funSMulₗ_one,
    lam.integral_eq_one, mul_one, sub_self]

/-- Chain rule for $\tilde{\Phi}_1$ along any smooth curve in $\mathrm{Prob}(M)$. -/
theorem hasDerivAt_probTildePhi1_comp [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o)
    {μ : ℝ → ProbabilityDensity o} {μ' : SmoothForm I M ℝ k} {t₀ : ℝ}
    (hμ_fam : IsSmoothDensFamilyAt o (fun t ↦ (μ t).toPositiveDensity) t₀)
    (hμ : HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) μ' t₀) (x : M) :
    HasDerivAt (fun t ↦ probTildePhi1 o lam (μ t) x)
      (probTildePhi1Deriv o lam (μ t₀) μ' x) t₀ := by
  let L : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦
    smoothLog (smoothTopFormRatio o (μ t).toSmoothForm lam.toPositiveDensity)
      (smoothTopFormRatio_pos o (μ t).toPositiveDensity lam.toPositiveDensity)
  have hL_deriv (y : M) :
      HasDerivAt (fun t ↦ L t y)
        (smoothTopFormRatio o μ' (μ t₀).toPositiveDensity y) t₀ := by
    have hr := (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam.toPositiveDensity _ μ' t₀).mp
      hμ y
    have hpos := smoothTopFormRatio_pos o (μ t₀).toPositiveDensity lam.toPositiveDensity y
    have hL_eq : (fun t ↦ L t y) =
        fun t ↦ Real.log (smoothTopFormRatio o (μ t).toSmoothForm lam.toPositiveDensity y) :=
      funext fun t ↦ smoothLog_apply _ _ y
    rw [hL_eq]
    refine (hr.log hpos.ne').congr_deriv ?_
    exact (smoothTopFormRatio_eq_div o μ' (μ t₀).toPositiveDensity lam.toPositiveDensity y).symm
  have hF_fam : IsSmoothFormFamilyAt o
      (fun t ↦ SmoothForm.funSMulₗ (L t) lam.toSmoothForm) t₀ :=
    hμ_fam.funSMulₗ_log_ratio
      (isSmoothFormFamilyAt_const o lam.toPositiveDensity lam.toSmoothForm t₀)
      lam.toPositiveDensity
  have hF_deriv : HasSmoothFormDerivAt
      (fun t ↦ SmoothForm.funSMulₗ (L t) lam.toSmoothForm)
      (SmoothForm.funSMulₗ (smoothTopFormRatio o μ' (μ t₀).toPositiveDensity) lam.toSmoothForm)
      t₀ := by
    rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam.toPositiveDensity]
    intro y
    simp only [smoothTopFormRatio_funSMulₗ]
    exact hL_deriv y
  have hint := hasDerivAt_integralTopForm_of_hasSmoothFormDerivAt
    hF_fam hF_deriv
  have heq : (fun t ↦ probTildePhi1 o lam (μ t) x) =
      fun t ↦ L t x - integralTopForm o (SmoothForm.funSMulₗ (L t) lam.toSmoothForm).1 := by
    funext t
    rw [probTildePhi1_def]
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.sub_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, L]
  rw [heq, probTildePhi1Deriv_apply]
  exact (hL_deriv x).sub hint

/-- Directional derivative of $\tilde{\Phi}_1$ along `probRay`. -/
theorem hasDerivAt_probTildePhi1_probRay [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) (x : M) :
    HasDerivAt (fun t ↦ probTildePhi1 o lam (probRay o μ a ha t) x)
      (probTildePhi1Deriv o lam μ a x) 0 := by
  have hμd : HasSmoothFormDerivAt (fun t ↦ (probRay o μ a ha t).toSmoothForm) a 0 :=
    (hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ.toPositiveDensity _ a 0).mpr
      ((hasProbDirDerivAt_iff_smoothTopFormRatio o μ.toPositiveDensity _ μ a ha a).mp
        (hasProbDirDerivAt_toSmoothForm o μ a ha))
  have hd := hasDerivAt_probTildePhi1_comp o lam (isSmoothDensFamilyAt_probRay o μ a ha) hμd x
  simpa only [probRay_zero] using hd

/-- Pullback of the flat $L^2(\lambda)$ metric along $\tilde{\Phi}_1$ equals $\tilde{G}^1$. -/
theorem l2Metric_probTildePhi1Deriv_eq_probTildeG1Metric [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ : ProbabilityDensity o)
    (a b : SmoothForm I M ℝ k) :
    integralTopForm o (SmoothForm.funSMulₗ
      (probTildePhi1Deriv o lam μ a * probTildePhi1Deriv o lam μ b)
      lam.toSmoothForm).1 = probTildeG1Metric o lam μ a b := by
  set ra := smoothTopFormRatio o a μ.toPositiveDensity
  set rb := smoothTopFormRatio o b μ.toPositiveDensity
  set ca := integralTopForm o (SmoothForm.funSMulₗ ra lam.toSmoothForm).1
  set cb := integralTopForm o (SmoothForm.funSMulₗ rb lam.toSmoothForm).1
  have hmul : probTildePhi1Deriv o lam μ a * probTildePhi1Deriv o lam μ b =
      ra * rb - ca • rb - cb • ra + (ca * cb) • (1 : C^∞⟮I, M; ℝ⟯) := by
    ext x
    rw [probTildePhi1Deriv_def, probTildePhi1Deriv_def]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    change (ra x - ca) * (rb x - cb) = _
    ring
  rw [hmul, integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_sub,
    integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul, integralTopForm_funSMulₗ_smul,
    integralTopForm_funSMulₗ_smul, funSMulₗ_one, lam.integral_eq_one, probTildeG1Metric_def]
  change integralTopForm o (SmoothForm.funSMulₗ (ra * rb) lam.toSmoothForm).1 -
    ca * cb - cb * ca + (ca * cb) * 1 = _
  ring

end DifferentialAndIsometry

section GeodesicsAtOne

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- Explicit exponential geodesic starting at $\mu_0$ with initial velocity $a$ for
$\overline{\nabla}^{(1)}$:
$\gamma(t) = \mathrm{normalize}(\exp(t \, a / \mu_0)\,\mu_0)$. -/
def probExpGeodesicOne [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ₀ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (t : ℝ) : ProbabilityDensity o :=
  PositiveDensity.normalize
    ⟨SmoothForm.funSMulₗ (smoothExp (t • smoothTopFormRatio o a μ₀.toPositiveDensity))
        μ₀.toSmoothForm,
      μ₀.isPositive.funSMulₗ (smoothExp_pos _)⟩

theorem probExpGeodesicOne_def [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ₀ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (t : ℝ) :
    probExpGeodesicOne o μ₀ a t =
      PositiveDensity.normalize
        ⟨SmoothForm.funSMulₗ (smoothExp (t • smoothTopFormRatio o a μ₀.toPositiveDensity))
            μ₀.toSmoothForm,
          μ₀.isPositive.funSMulₗ (smoothExp_pos _)⟩ := (rfl)

@[simp, grind =]
theorem probExpGeodesicOne_zero [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ₀ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) :
    probExpGeodesicOne o μ₀ a 0 = μ₀ := by
  rw [probExpGeodesicOne_def]
  have heq : (⟨SmoothForm.funSMulₗ (smoothExp ((0 : ℝ) •
        smoothTopFormRatio o a μ₀.toPositiveDensity)) μ₀.toSmoothForm,
      μ₀.isPositive.funSMulₗ (smoothExp_pos _)⟩ : PositiveDensity o) = μ₀.toPositiveDensity :=
    PositiveDensity.ext (by dsimp only; rw [zero_smul, smoothExp_zero, funSMulₗ_one])
  rw [heq, ProbabilityDensity.normalize_toPositiveDensity]

/-- Representation of `probExpGeodesicOne` as the $\tilde{\Phi}_1^{-1}$ pullback of a straight
line in $C^\infty_0(M, \lambda)$. -/
theorem probExpGeodesicOne_eq_probTildePhi1Inv [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ₀ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (t : ℝ) :
    probExpGeodesicOne o μ₀ a t =
      probTildePhi1Inv o lam (probTildePhi1 o lam μ₀ + t • probTildePhi1Deriv o lam μ₀ a) := by
  set c₀ := integralTopForm o (SmoothForm.funSMulₗ
    (smoothLog (smoothTopFormRatio o μ₀.toSmoothForm lam.toPositiveDensity)
      (smoothTopFormRatio_pos o μ₀.toPositiveDensity lam.toPositiveDensity))
    lam.toSmoothForm).1
  set c₁ := integralTopForm o (SmoothForm.funSMulₗ
    (smoothTopFormRatio o a μ₀.toPositiveDensity) lam.toSmoothForm).1
  have hfun : SmoothForm.funSMulₗ
      (smoothExp (probTildePhi1 o lam μ₀ + t • probTildePhi1Deriv o lam μ₀ a))
      lam.toSmoothForm =
      Real.exp (-(c₀ + t * c₁)) • SmoothForm.funSMulₗ
        (smoothExp (t • smoothTopFormRatio o a μ₀.toPositiveDensity)) μ₀.toSmoothForm := by
    ext x v
    rw [funSMulₗ_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, funSMulₗ_apply, smul_eq_mul]
    simp only [probTildePhi1_def, probTildePhi1Deriv_def, smoothExp_apply,
      ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      smoothLog_apply]
    have hsum : (Real.log (smoothTopFormRatio o μ₀.toSmoothForm lam.toPositiveDensity x) - c₀) +
        t * (smoothTopFormRatio o a μ₀.toPositiveDensity x - c₁) =
        (-(c₀ + t * c₁)) +
          (Real.log (smoothTopFormRatio o μ₀.toSmoothForm lam.toPositiveDensity x) +
            t * smoothTopFormRatio o a μ₀.toPositiveDensity x) := by ring
    have hpos := smoothTopFormRatio_pos o μ₀.toPositiveDensity lam.toPositiveDensity x
    have h1 := DFunLike.congr_fun
      (smoothTopFormRatio_smul_apply o μ₀.toSmoothForm lam.toPositiveDensity x) v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1
    rw [hsum, Real.exp_add, Real.exp_add, Real.exp_log hpos]
    calc Real.exp (-(c₀ + t * c₁)) *
          (smoothTopFormRatio o μ₀.toSmoothForm lam.toPositiveDensity x *
            Real.exp (t * smoothTopFormRatio o a μ₀.toPositiveDensity x)) * lam.toSmoothForm.1 x v
      _ = Real.exp (-(c₀ + t * c₁)) *
            (Real.exp (t * smoothTopFormRatio o a μ₀.toPositiveDensity x) *
              (smoothTopFormRatio o μ₀.toSmoothForm lam.toPositiveDensity x *
                lam.toSmoothForm.1 x v)) := by ring
      _ = _ := by rw [h1]
  rw [probTildePhi1Inv_def]
  let ν₁ : PositiveDensity o :=
    ⟨SmoothForm.funSMulₗ (smoothExp (t • smoothTopFormRatio o a μ₀.toPositiveDensity))
      μ₀.toSmoothForm, μ₀.isPositive.funSMulₗ (smoothExp_pos _)⟩
  have heq : (⟨SmoothForm.funSMulₗ
      (smoothExp (probTildePhi1 o lam μ₀ + t • probTildePhi1Deriv o lam μ₀ a))
      lam.toSmoothForm, lam.isPositive.funSMulₗ (smoothExp_pos _)⟩ : PositiveDensity o) =
      ⟨Real.exp (-(c₀ + t * c₁)) • ν₁.toSmoothForm, ν₁.isPositive.smul (Real.exp_pos _)⟩ :=
    PositiveDensity.ext hfun
  rw [heq, normalize_smul_positiveDensity o ν₁ (Real.exp_pos _), probExpGeodesicOne_def]

@[simp, grind =]
theorem probTildePhi1_probExpGeodesicOne [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam μ₀ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) (t : ℝ) :
    probTildePhi1 o lam (probExpGeodesicOne o μ₀ a t) =
      probTildePhi1 o lam μ₀ + t • probTildePhi1Deriv o lam μ₀ a := by
  rw [probExpGeodesicOne_eq_probTildePhi1Inv o lam μ₀ a t]
  refine probTildePhi1_probTildePhi1Inv_of_integral_eq_zero o lam _ ?_
  rw [integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_smul,
    integralTopForm_probTildePhi1, integralTopForm_probTildePhi1Deriv, mul_zero, add_zero]

private theorem isProbAlphaGeodesicWith_probExpGeodesicOne [NeZero k] [CompactSpace M]
    [Nonempty M] (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ₀ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) :
    let γ := probExpGeodesicOne o μ₀ a
    let r₀ := smoothTopFormRatio o a μ₀.toPositiveDensity
    let c : ℝ → ℝ := fun t ↦ integralTopForm o (SmoothForm.funSMulₗ r₀ (γ t).toSmoothForm).1
    let γ' : ℝ → SmoothForm I M ℝ k :=
      fun t ↦ SmoothForm.funSMulₗ (r₀ - c t • (1 : C^∞⟮I, M; ℝ⟯)) (γ t).toSmoothForm
    let γ'' : ℝ → SmoothForm I M ℝ k := fun t ↦
      SmoothForm.funSMulₗ (smoothTopFormRatio o (γ' t) (γ t).toPositiveDensity) (γ' t) -
        fisherRaoMetric o (γ t).toPositiveDensity (γ' t) (γ' t) • (γ t).toSmoothForm
    IsProbAlphaGeodesicWith o 1 γ γ' γ'' univ ∧
      (IsProbTangent o a → γ' 0 = a) := by
  intro γ r₀ c γ' γ''
  let ν : ℝ → PositiveDensity o := fun t ↦
    ⟨SmoothForm.funSMulₗ (smoothExp (t • r₀)) μ₀.toSmoothForm,
      μ₀.isPositive.funSMulₗ (smoothExp_pos _)⟩
  let Z : ℝ → ℝ := fun t ↦ integralTopForm o (ν t).toSmoothForm.1
  have hZ_pos (t : ℝ) : 0 < Z t := integralTopForm_positiveDensity_pos o (ν t)
  have hγ_eq (t : ℝ) : (γ t).toSmoothForm = (Z t)⁻¹ • (ν t).toSmoothForm :=
    PositiveDensity.toSmoothForm_normalize (ν t)
  have hγ_ratio (t : ℝ) (x : M) :
      smoothTopFormRatio o (γ t).toSmoothForm μ₀.toPositiveDensity x =
        (Z t)⁻¹ * Real.exp (t * r₀ x) := by
    rw [hγ_eq t, smoothTopFormRatio_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    change (Z t)⁻¹ * smoothTopFormRatio o
      (SmoothForm.funSMulₗ (smoothExp (t • r₀)) μ₀.toSmoothForm) μ₀.toPositiveDensity x = _
    rw [smoothTopFormRatio_funSMulₗ, smoothExp_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  have hexp_deriv (t : ℝ) (x : M) :
      HasDerivAt (fun s : ℝ ↦ (smoothExp (s • r₀)) x) (r₀ x * Real.exp (t * r₀ x)) t := by
    have heq_f : (fun s : ℝ ↦ (smoothExp (s • r₀)) x) = fun s ↦ Real.exp (s * r₀ x) := by
      funext s; rw [smoothExp_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [heq_f]
    refine ((Real.hasDerivAt_exp (t * r₀ x)).comp t
      ((hasDerivAt_id t).mul_const (r₀ x))).congr_deriv ?_
    ring
  have hexp_cont : Continuous (fun p : ℝ × M ↦ r₀ p.2 * Real.exp (p.1 * r₀ p.2)) :=
    ((map_continuous r₀).comp continuous_snd).mul
      (Real.continuous_exp.comp (continuous_fst.mul ((map_continuous r₀).comp continuous_snd)))
  have hZ_deriv (t : ℝ) : HasDerivAt Z (Z t * c t) t := by
    have hd := hasDerivAt_integralTopForm_funSMulₗ o μ₀.toPositiveDensity
      (F := fun s ↦ smoothExp (s • r₀)) (F' := fun s ↦ r₀ * smoothExp (s • r₀))
      (U := univ) (t₀ := t) univ_mem
      (fun s _ x ↦ (hexp_deriv s x).congr_deriv (by
        simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply, ContMDiffMap.coe_smul,
          Pi.smul_apply, smul_eq_mul]))
      (hexp_cont.continuousOn.congr fun p _ ↦ by
        simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply, ContMDiffMap.coe_smul,
          Pi.smul_apply, smul_eq_mul])
    refine hd.congr_deriv ?_
    have heq : SmoothForm.funSMulₗ (r₀ * smoothExp (t • r₀)) μ₀.toSmoothForm =
        Z t • SmoothForm.funSMulₗ r₀ (γ t).toSmoothForm := by
      ext x v
      rw [funSMulₗ_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, funSMulₗ_apply, hγ_eq t, SmoothForm.smul_toRoughForm,
        Pi.smul_apply, ContinuousAlternatingMap.smul_apply]
      simp only [ν, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply,
        ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hne := (hZ_pos t).ne'
      field_simp
    rw [heq, SmoothForm.smul_toRoughForm, integralTopForm_smul]
  have hZ_cont : Continuous Z := continuous_iff_continuousAt.mpr fun t ↦ (hZ_deriv t).continuousAt
  have hγ_cont : ContinuousOn (fun p : ℝ × M ↦
      smoothTopFormRatio o (γ p.1).toSmoothForm μ₀.toPositiveDensity p.2) (univ ×ˢ univ) := by
    have hc : Continuous (fun p : ℝ × M ↦ (Z p.1)⁻¹ * Real.exp (p.1 * r₀ p.2)) :=
      (hZ_cont.comp continuous_fst).inv₀ (fun p ↦ (hZ_pos p.1).ne') |>.mul
        (Real.continuous_exp.comp (continuous_fst.mul ((map_continuous r₀).comp continuous_snd)))
    exact hc.continuousOn.congr fun p _ ↦ hγ_ratio p.1 p.2
  have hγ_deriv (t : ℝ) : HasSmoothFormDerivAt (fun s ↦ (γ s).toSmoothForm) (γ' t) t := by
    rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀.toPositiveDensity]
    intro x
    simp_rw [hγ_ratio]
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (s * r₀ x))
        (r₀ x * Real.exp (t * r₀ x)) t :=
      ((hasDerivAt_id t).mul_const (r₀ x)).exp.congr_deriv (by simp [mul_comm])
    have hd := ((hZ_deriv t).inv (hZ_pos t).ne').mul hexp_d
    refine hd.congr_deriv ?_
    rw [smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.sub_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hγ_ratio t x]
    have hne := (hZ_pos t).ne'
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hγ'_ratio (t : ℝ) (x : M) :
      smoothTopFormRatio o (γ' t) μ₀.toPositiveDensity x =
        (r₀ x - c t) * ((Z t)⁻¹ * Real.exp (t * r₀ x)) := by
    rw [smoothTopFormRatio_funSMulₗ_left, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.sub_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hγ_ratio t x]
  have hγ'_ratio_γ (t : ℝ) :
      smoothTopFormRatio o (γ' t) (γ t).toPositiveDensity =
        r₀ - c t • (1 : C^∞⟮I, M; ℝ⟯) :=
    smoothTopFormRatio_funSMulₗ o _ (γ t).toPositiveDensity
  have hc_eq (t : ℝ) :
      c t = (Z t)⁻¹ * integralTopForm o (SmoothForm.funSMulₗ (r₀ * smoothExp (t • r₀))
        μ₀.toSmoothForm).1 := by
    dsimp only [c]
    rw [hγ_eq t]
    have h1 : SmoothForm.funSMulₗ r₀ ((Z t)⁻¹ • (ν t).toSmoothForm) =
        (Z t)⁻¹ • SmoothForm.funSMulₗ (r₀ * smoothExp (t • r₀)) μ₀.toSmoothForm := by
      ext x v
      rw [funSMulₗ_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, funSMulₗ_apply]
      simp only [funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply,
        ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, SmoothForm.smul_toRoughForm, integralTopForm_smul]
  have hc_deriv (t : ℝ) :
      HasDerivAt c (fisherRaoMetric o (γ t).toPositiveDensity (γ' t) (γ' t)) t := by
    let g₁ : ℝ → C^∞⟮I, M; ℝ⟯ := fun s ↦ r₀ * smoothExp (s • r₀)
    let g₁' : ℝ → C^∞⟮I, M; ℝ⟯ := fun s ↦ (r₀ * r₀) * smoothExp (s • r₀)
    have hg₁_deriv (s : ℝ) (_ : s ∈ univ) (x : M) :
        HasDerivAt (fun u ↦ g₁ u x) (g₁' s x) s := by
      have hd := (hexp_deriv s x).const_mul (r₀ x)
      have heq_f : (fun u ↦ g₁ u x) = fun u ↦ r₀ x * (smoothExp (u • r₀)) x := rfl
      rw [heq_f]
      refine hd.congr_deriv ?_
      simp only [g₁', ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply,
        ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hg₁_cont : ContinuousOn (fun p : ℝ × M ↦ g₁' p.1 p.2) (univ ×ˢ univ) := by
      have hc : Continuous (fun p : ℝ × M ↦ (r₀ p.2 * r₀ p.2) * Real.exp (p.1 * r₀ p.2)) :=
        (((map_continuous r₀).comp continuous_snd).mul
          ((map_continuous r₀).comp continuous_snd)).mul
          (Real.continuous_exp.comp (continuous_fst.mul ((map_continuous r₀).comp continuous_snd)))
      exact hc.continuousOn.congr fun p _ ↦ by
        simp only [g₁', ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply,
          ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hd_num := hasDerivAt_integralTopForm_funSMulₗ o μ₀.toPositiveDensity
      (U := univ) (t₀ := t) univ_mem hg₁_deriv hg₁_cont
    have hd_c := ((hZ_deriv t).inv (hZ_pos t).ne').fun_mul hd_num
    have heq_c : (fun s ↦ Z⁻¹ s * integralTopForm o
        (SmoothForm.funSMulₗ (g₁ s) μ₀.toSmoothForm).1) = c :=
      funext fun s ↦ (hc_eq s).symm
    rw [heq_c] at hd_c
    refine hd_c.congr_deriv ?_
    have hint_num : integralTopForm o (SmoothForm.funSMulₗ (g₁ t) μ₀.toSmoothForm).1 =
        Z t * c t := by
      rw [hc_eq t]
      have hne := (hZ_pos t).ne'
      dsimp only [g₁]
      field_simp
    have hint_r2 : (Z t)⁻¹ * integralTopForm o (SmoothForm.funSMulₗ (g₁' t) μ₀.toSmoothForm).1 =
        integralTopForm o (SmoothForm.funSMulₗ (r₀ * r₀) (γ t).toSmoothForm).1 := by
      have heq_f : SmoothForm.funSMulₗ (r₀ * r₀) (γ t).toSmoothForm =
          (Z t)⁻¹ • SmoothForm.funSMulₗ (g₁' t) μ₀.toSmoothForm := by
        ext x v
        rw [funSMulₗ_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
          ContinuousAlternatingMap.smul_apply, hγ_eq t, SmoothForm.smul_toRoughForm, Pi.smul_apply,
          ContinuousAlternatingMap.smul_apply, funSMulₗ_apply]
        simp only [g₁', funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply,
          ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq_f, SmoothForm.smul_toRoughForm, integralTopForm_smul]
    have hfr : fisherRaoMetric o (γ t).toPositiveDensity (γ' t) (γ' t) =
        integralTopForm o (SmoothForm.funSMulₗ (r₀ * r₀) (γ t).toSmoothForm).1 - c t * c t := by
      rw [fisherRaoMetric_def, hγ'_ratio_γ t]
      have hsq : (r₀ - c t • (1 : C^∞⟮I, M; ℝ⟯)) * (r₀ - c t • (1 : C^∞⟮I, M; ℝ⟯)) =
          r₀ * r₀ - (2 * c t) • r₀ + (c t * c t) • (1 : C^∞⟮I, M; ℝ⟯) := by
        ext x
        simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
          ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
          Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        ring
      rw [hsq, integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_sub,
        integralTopForm_funSMulₗ_smul, integralTopForm_funSMulₗ_smul, funSMulₗ_one,
        (γ t).integral_eq_one]
      change integralTopForm o (SmoothForm.funSMulₗ (r₀ * r₀) (γ t).toSmoothForm).1 -
        2 * c t * c t + c t * c t * 1 = _
      ring
    rw [hint_num, hfr, ← hint_r2]
    have hne := (hZ_pos t).ne'
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hc_cont : Continuous c := continuous_iff_continuousAt.mpr fun t ↦ (hc_deriv t).continuousAt
  have hfr_cont : Continuous
      (fun t ↦ fisherRaoMetric o (γ t).toPositiveDensity (γ' t) (γ' t)) := by
    let h₂ : ℝ → C^∞⟮I, M; ℝ⟯ := fun s ↦ (r₀ * r₀) * smoothExp (s • r₀)
    let h₂' : ℝ → C^∞⟮I, M; ℝ⟯ := fun s ↦ (r₀ * r₀ * r₀) * smoothExp (s • r₀)
    have hh₂_deriv (s : ℝ) (_ : s ∈ univ) (x : M) :
        HasDerivAt (fun u ↦ h₂ u x) (h₂' s x) s := by
      have hd := (hexp_deriv s x).const_mul (r₀ x * r₀ x)
      have heq_f : (fun u ↦ h₂ u x) = fun u ↦ (r₀ x * r₀ x) * (smoothExp (u • r₀)) x := rfl
      rw [heq_f]
      refine hd.congr_deriv ?_
      simp only [h₂', ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply,
        ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hh₂_cont : ContinuousOn (fun p : ℝ × M ↦ h₂' p.1 p.2) (univ ×ˢ univ) := by
      have hc : Continuous
          (fun p : ℝ × M ↦ (r₀ p.2 * r₀ p.2 * r₀ p.2) * Real.exp (p.1 * r₀ p.2)) :=
        ((((map_continuous r₀).comp continuous_snd).mul
          ((map_continuous r₀).comp continuous_snd)).mul
          ((map_continuous r₀).comp continuous_snd)).mul
          (Real.continuous_exp.comp (continuous_fst.mul ((map_continuous r₀).comp continuous_snd)))
      exact hc.continuousOn.congr fun p _ ↦ by
        simp only [h₂', ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply,
          ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hI2_deriv (t : ℝ) : HasDerivAt
        (fun s ↦ integralTopForm o (SmoothForm.funSMulₗ (h₂ s) μ₀.toSmoothForm).1)
        (integralTopForm o (SmoothForm.funSMulₗ (h₂' t) μ₀.toSmoothForm).1) t :=
      hasDerivAt_integralTopForm_funSMulₗ o μ₀.toPositiveDensity (U := univ) univ_mem
        hh₂_deriv hh₂_cont
    have hI2_cont : Continuous
        (fun s ↦ integralTopForm o (SmoothForm.funSMulₗ (h₂ s) μ₀.toSmoothForm).1) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hI2_deriv t).continuousAt
    have heq_fr : (fun t ↦ fisherRaoMetric o (γ t).toPositiveDensity (γ' t) (γ' t)) =
        fun t ↦ (Z t)⁻¹ * integralTopForm o (SmoothForm.funSMulₗ (h₂ t) μ₀.toSmoothForm).1 -
          c t * c t := by
      ext t
      rw [fisherRaoMetric_def, hγ'_ratio_γ t]
      have hsq : (r₀ - c t • (1 : C^∞⟮I, M; ℝ⟯)) * (r₀ - c t • (1 : C^∞⟮I, M; ℝ⟯)) =
          r₀ * r₀ - (2 * c t) • r₀ + (c t * c t) • (1 : C^∞⟮I, M; ℝ⟯) := by
        ext x
        simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
          ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
          Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        ring
      have hr2 : SmoothForm.funSMulₗ (r₀ * r₀) (γ t).toSmoothForm =
          (Z t)⁻¹ • SmoothForm.funSMulₗ (h₂ t) μ₀.toSmoothForm := by
        ext x v
        rw [funSMulₗ_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
          ContinuousAlternatingMap.smul_apply, hγ_eq t, SmoothForm.smul_toRoughForm, Pi.smul_apply,
          ContinuousAlternatingMap.smul_apply, funSMulₗ_apply]
        simp only [h₂, funSMulₗ_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smoothExp_apply,
          ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsq, integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_sub,
        integralTopForm_funSMulₗ_smul, integralTopForm_funSMulₗ_smul, funSMulₗ_one,
        (γ t).integral_eq_one, hr2, SmoothForm.smul_toRoughForm, integralTopForm_smul]
      change (Z t)⁻¹ * integralTopForm o (SmoothForm.funSMulₗ (h₂ t) μ₀.toSmoothForm).1 -
        2 * c t * c t + c t * c t * 1 = _
      ring
    rw [heq_fr]
    exact ((hZ_cont.inv₀ (fun t ↦ (hZ_pos t).ne')).mul hI2_cont).sub (hc_cont.mul hc_cont)
  have hγ''_ratio (t : ℝ) (x : M) :
      smoothTopFormRatio o (γ'' t) μ₀.toPositiveDensity x =
        ((r₀ x - c t) * (r₀ x - c t) -
          fisherRaoMetric o (γ t).toPositiveDensity (γ' t) (γ' t)) *
          ((Z t)⁻¹ * Real.exp (t * r₀ x)) := by
    rw [smoothTopFormRatio_sub, smoothTopFormRatio_smul, smoothTopFormRatio_funSMulₗ_left,
      hγ'_ratio_γ t]
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [hγ'_ratio t x, hγ_ratio t x]
    ring
  have hγ''_deriv (t : ℝ) : HasSmoothFormDerivAt γ' (γ'' t) t := by
    rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀.toPositiveDensity]
    intro x
    simp_rw [hγ'_ratio]
    have hd_sub := (hasDerivAt_const t (r₀ x)).fun_sub (hc_deriv t)
    have hd_γ := ((hasSmoothFormDerivAt_iff_smoothTopFormRatio o μ₀.toPositiveDensity _ _ _).mp
      (hγ_deriv t) x)
    simp_rw [hγ_ratio] at hd_γ
    have hd := hd_sub.fun_mul hd_γ
    refine hd.congr_deriv ?_
    rw [hγ''_ratio t x, hγ'_ratio t x]
    ring
  have hγ'_cont : ContinuousOn
      (fun p : ℝ × M ↦ smoothTopFormRatio o (γ' p.1) μ₀.toPositiveDensity p.2) (univ ×ˢ univ) := by
    have hc : Continuous (fun p : ℝ × M ↦ (r₀ p.2 - c p.1) *
        smoothTopFormRatio o (γ p.1).toSmoothForm μ₀.toPositiveDensity p.2) :=
      (((map_continuous r₀).comp continuous_snd).sub (hc_cont.comp continuous_fst)).mul
        (continuousOn_univ.mp (by simpa only [univ_prod_univ] using hγ_cont))
    exact hc.continuousOn.congr fun p _ ↦ by
      dsimp only
      rw [hγ'_ratio p.1 p.2, hγ_ratio p.1 p.2]
  have hγ''_cont : ContinuousOn
      (fun p : ℝ × M ↦ smoothTopFormRatio o (γ'' p.1) μ₀.toPositiveDensity p.2) (univ ×ˢ univ) := by
    have hc : Continuous (fun p : ℝ × M ↦
        ((r₀ p.2 - c p.1) * (r₀ p.2 - c p.1) -
          fisherRaoMetric o (γ p.1).toPositiveDensity (γ' p.1) (γ' p.1)) *
          smoothTopFormRatio o (γ p.1).toSmoothForm μ₀.toPositiveDensity p.2) :=
      (((((map_continuous r₀).comp continuous_snd).sub (hc_cont.comp continuous_fst)).mul
          (((map_continuous r₀).comp continuous_snd).sub (hc_cont.comp continuous_fst))).sub
        (hfr_cont.comp continuous_fst)).mul
        (continuousOn_univ.mp (by simpa only [univ_prod_univ] using hγ_cont))
    exact hc.continuousOn.congr fun p _ ↦ by
      dsimp only
      rw [hγ''_ratio p.1 p.2, hγ_ratio p.1 p.2]
  have htan (t : ℝ) : IsProbTangent o (γ' t) := by
    rw [isProbTangent_iff]
    dsimp only [γ']
    rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul, funSMulₗ_one,
      (γ t).integral_eq_one, mul_one]
    exact sub_self _
  rw [isProbAlphaGeodesicWith_def, hasDensCurveJetsOn_def]
  refine ⟨⟨⟨fun t _ ↦ hγ_deriv t, fun t _ ↦ hγ''_deriv t, fun lam₀ ↦ ?_⟩,
      fun t _ ↦ htan t, fun t _ ↦ ?_⟩, fun ha ↦ ?_⟩
  · have hmul_cont : Continuous (fun x : M ↦ smoothTopFormRatio o μ₀.toSmoothForm lam₀ x) :=
      (smoothTopFormRatio o μ₀.toSmoothForm lam₀).contMDiff.continuous
    refine ⟨(hγ_cont.mul (hmul_cont.comp continuous_snd).continuousOn).congr fun p _ ↦ ?_,
      (hγ'_cont.mul (hmul_cont.comp continuous_snd).continuousOn).congr fun p _ ↦ ?_,
      (hγ''_cont.mul (hmul_cont.comp continuous_snd).continuousOn).congr fun p _ ↦ ?_⟩
    · exact congrArg (fun g ↦ g p.2)
        (smoothTopFormRatio_mul_ratio o (γ p.1).toSmoothForm μ₀.toPositiveDensity lam₀).symm
    · exact congrArg (fun g ↦ g p.2)
        (smoothTopFormRatio_mul_ratio o (γ' p.1) μ₀.toPositiveDensity lam₀).symm
    · exact congrArg (fun g ↦ g p.2)
        (smoothTopFormRatio_mul_ratio o (γ'' p.1) μ₀.toPositiveDensity lam₀).symm
  · have h1 : (1 + (1 : ℝ)) / 2 = 1 := by ring
    rw [h1, one_smul]
  · have hc0 : c 0 = 0 := by
      dsimp only [c, γ]
      rw [probExpGeodesicOne_zero, funSMulₗ_smoothTopFormRatio]
      exact (isProbTangent_iff o a).mp ha
    dsimp only [γ', γ]
    rw [hc0, zero_smul, sub_zero, probExpGeodesicOne_zero, funSMulₗ_smoothTopFormRatio]

/-- Initial-velocity derivative of `probExpGeodesicOne o μ₀ a` at `t = 0`. -/
theorem hasSmoothFormDerivAt_probExpGeodesicOne_zero [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ₀ : ProbabilityDensity o)
    {a : SmoothForm I M ℝ k} (ha : IsProbTangent o a) :
    HasSmoothFormDerivAt (fun t ↦ (probExpGeodesicOne o μ₀ a t).toSmoothForm) a 0 := by
  have h := isProbAlphaGeodesicWith_probExpGeodesicOne o μ₀ a
  dsimp only at h
  have h0 := ((hasDensCurveJetsOn_def _ _ _ _ _).mp
    ((isProbAlphaGeodesicWith_def _ _ _ _ _ _).mp h.1).1).1 0 (mem_univ 0)
  rwa [h.2 ha] at h0

/-- For every $\mu_0 \in \mathrm{Prob}(M)$ and $a \in T_{\mu_0}\mathrm{Prob}(M)$,
`probExpGeodesicOne o μ₀ a` is a $\overline{\nabla}^{(1)}$-geodesic on all of $\mathbb{R}$. -/
theorem isProbAlphaGeodesic_probExpGeodesicOne [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ₀ : ProbabilityDensity o)
    (a : SmoothForm I M ℝ k) :
    IsProbAlphaGeodesic o 1 (probExpGeodesicOne o μ₀ a) Set.univ :=
  (isProbAlphaGeodesic_def _ _ _ _).mpr
    ⟨_, _, (isProbAlphaGeodesicWith_probExpGeodesicOne o μ₀ a).1⟩

private theorem probTildePhi1_eq_line_of_isProbAlphaGeodesicWith [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (lam : ProbabilityDensity o) {μ : ℝ → ProbabilityDensity o}
    {μ' μ'' : ℝ → SmoothForm I M ℝ k} {S : Set ℝ}
    (hS : Convex ℝ S) (ht₀ : (0 : ℝ) ∈ S)
    (hgeo : IsProbAlphaGeodesicWith o 1 μ μ' μ'' S) :
    ∀ t ∈ S, probTildePhi1 o lam (μ t) =
      probTildePhi1 o lam (μ 0) + t • probTildePhi1Deriv o lam (μ 0) (μ' 0) := by
  rw [isProbAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at hgeo
  obtain ⟨⟨hd1, hd2, hcont⟩, _, heq⟩ := hgeo
  obtain ⟨hc₀, hc₁, hc₂⟩ := hcont lam.toPositiveDensity
  let F_log : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦
    smoothLog (smoothTopFormRatio o (μ t).toSmoothForm lam.toPositiveDensity)
      (smoothTopFormRatio_pos o (μ t).toPositiveDensity lam.toPositiveDensity)
  let F_ratio : ℝ → C^∞⟮I, M; ℝ⟯ :=
    fun t ↦ smoothTopFormRatio o (μ' t) (μ t).toPositiveDensity
  have hF_log_deriv (t : ℝ) (ht : t ∈ S) (x : M) :
      HasDerivAt (fun s ↦ F_log s x) (F_ratio t x) t := by
    have hr := (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam.toPositiveDensity _ _ t).mp
      (hd1 t ht) x
    have hpos := smoothTopFormRatio_pos o (μ t).toPositiveDensity lam.toPositiveDensity x
    have hF_eq : (fun s ↦ F_log s x) =
        fun s ↦ Real.log (smoothTopFormRatio o (μ s).toSmoothForm lam.toPositiveDensity x) :=
      funext fun s ↦ smoothLog_apply _ _ x
    rw [hF_eq]
    refine (hr.log hpos.ne').congr_deriv ?_
    exact (smoothTopFormRatio_eq_div o (μ' t) (μ t).toPositiveDensity
      lam.toPositiveDensity x).symm
  have hF_ratio_cont : ContinuousOn (fun p : ℝ × M ↦ F_ratio p.1 p.2) (S ×ˢ univ) := by
    have hne : ∀ p ∈ (S ×ˢ (univ : Set M)),
        smoothTopFormRatio o (μ p.1).toSmoothForm lam.toPositiveDensity p.2 ≠ 0 :=
      fun p _ ↦ (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity
        lam.toPositiveDensity p.2).ne'
    exact (hc₁.div hc₀ hne).congr fun p _ ↦
      smoothTopFormRatio_eq_div o (μ' p.1) (μ p.1).toPositiveDensity lam.toPositiveDensity p.2
  have hPhi_deriv (t : ℝ) (ht : t ∈ S) (x : M) :
      HasDerivWithinAt (fun s ↦ probTildePhi1 o lam (μ s) x)
        (probTildePhi1Deriv o lam (μ t) (μ' t) x) S t := by
    have hint := hasDerivWithinAt_integralTopForm_funSMulₗ_of_convex o lam.toPositiveDensity
      hS ht hF_log_deriv hF_ratio_cont
    have heq_fn : (fun s ↦ probTildePhi1 o lam (μ s) x) =
        fun s ↦ F_log s x - integralTopForm o (SmoothForm.funSMulₗ (F_log s) lam.toSmoothForm).1 :=
      funext fun s ↦ by
        rw [probTildePhi1_def]
        simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.sub_apply,
          Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, F_log]
    rw [heq_fn, probTildePhi1Deriv_apply]
    exact (hF_log_deriv t ht x).hasDerivWithinAt.sub hint
  let F_acc : ℝ → C^∞⟮I, M; ℝ⟯ := fun t ↦
    smoothTopFormRatio o (μ'' t) (μ t).toPositiveDensity - F_ratio t * F_ratio t
  have hF_acc_val (t : ℝ) (ht : t ∈ S) (y : M) :
      F_acc t y = -fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) := by
    have heq_t := heq t ht
    have h1 : (1 + (1 : ℝ)) / 2 = 1 := by ring
    rw [h1, one_smul] at heq_t
    simp only [F_acc, F_ratio, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply,
      Pi.mul_apply]
    rw [heq_t, smoothTopFormRatio_sub, smoothTopFormRatio_smul, smoothTopFormRatio_funSMulₗ_left,
      smoothTopFormRatio_self]
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_one,
      ContMDiffMap.coe_mul, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Pi.mul_apply, smul_eq_mul,
      mul_one]
    ring
  have hF_ratio_deriv (t : ℝ) (ht : t ∈ S) (y : M) :
      HasDerivAt (fun s ↦ F_ratio s y) (F_acc t y) t := by
    have heq_div : (fun s ↦ F_ratio s y) = fun s ↦
        smoothTopFormRatio o (μ' s) lam.toPositiveDensity y /
          smoothTopFormRatio o (μ s).toSmoothForm lam.toPositiveDensity y :=
      funext fun s ↦ smoothTopFormRatio_eq_div o (μ' s) (μ s).toPositiveDensity
        lam.toPositiveDensity y
    rw [heq_div]
    have hnum := (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam.toPositiveDensity _ _ t).mp
      (hd2 t ht) y
    have hden := (hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam.toPositiveDensity _ _ t).mp
      (hd1 t ht) y
    have hpos := smoothTopFormRatio_pos o (μ t).toPositiveDensity lam.toPositiveDensity y
    refine (hnum.div hden hpos.ne').congr_deriv ?_
    simp only [F_acc, F_ratio, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply,
      Pi.mul_apply]
    rw [smoothTopFormRatio_eq_div o (μ'' t) (μ t).toPositiveDensity lam.toPositiveDensity y,
      smoothTopFormRatio_eq_div o (μ' t) (μ t).toPositiveDensity lam.toPositiveDensity y]
    have hne := hpos.ne'
    field_simp
  have hF_acc_cont : ContinuousOn (fun p : ℝ × M ↦ F_acc p.1 p.2) (S ×ˢ univ) := by
    have hne : ∀ p ∈ (S ×ˢ (univ : Set M)),
        smoothTopFormRatio o (μ p.1).toSmoothForm lam.toPositiveDensity p.2 ≠ 0 :=
      fun p _ ↦ (smoothTopFormRatio_pos o (μ p.1).toPositiveDensity
        lam.toPositiveDensity p.2).ne'
    have hc_acc : ContinuousOn
        (fun p : ℝ × M ↦ smoothTopFormRatio o (μ'' p.1) (μ p.1).toPositiveDensity p.2)
        (S ×ˢ univ) :=
      (hc₂.div hc₀ hne).congr fun p _ ↦
        smoothTopFormRatio_eq_div o (μ'' p.1) (μ p.1).toPositiveDensity
          lam.toPositiveDensity p.2
    exact (hc_acc.sub (hF_ratio_cont.mul hF_ratio_cont)).congr fun _ _ ↦ rfl
  have hPhi'_deriv (t : ℝ) (ht : t ∈ S) (x : M) :
      HasDerivWithinAt (fun s ↦ probTildePhi1Deriv o lam (μ s) (μ' s) x) 0 S t := by
    have hint := hasDerivWithinAt_integralTopForm_funSMulₗ_of_convex o lam.toPositiveDensity
      hS ht hF_ratio_deriv hF_acc_cont
    have hint_val : integralTopForm o (SmoothForm.funSMulₗ (F_acc t) lam.toSmoothForm).1 =
        -fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t) := by
      have heq_f : F_acc t = (-fisherRaoMetric o (μ t).toPositiveDensity (μ' t) (μ' t)) •
          (1 : C^∞⟮I, M; ℝ⟯) := by
        ext y
        simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one]
        exact hF_acc_val t ht y
      rw [heq_f, integralTopForm_funSMulₗ_smul, funSMulₗ_one, lam.integral_eq_one, mul_one]
    rw [hint_val] at hint
    have heq_fn : (fun s ↦ probTildePhi1Deriv o lam (μ s) (μ' s) x) =
        fun s ↦ F_ratio s x -
          integralTopForm o (SmoothForm.funSMulₗ (F_ratio s) lam.toSmoothForm).1 :=
      funext fun s ↦ probTildePhi1Deriv_apply o lam (μ s) (μ' s) x
    rw [heq_fn]
    have hd := (hF_ratio_deriv t ht x).hasDerivWithinAt.sub hint
    rwa [hF_acc_val t ht x, sub_self] at hd
  have hPhi'_const (t : ℝ) (ht : t ∈ S) (x : M) :
      probTildePhi1Deriv o lam (μ t) (μ' t) x = probTildePhi1Deriv o lam (μ 0) (μ' 0) x :=
    isConst_of_hasDerivWithinAt_zero_convex hS (fun s hs ↦ hPhi'_deriv s hs x) ht₀ ht
  intro t ht
  ext x
  have hdiff_deriv (s : ℝ) (hs : s ∈ S) :
      HasDerivWithinAt
        (fun u ↦ probTildePhi1 o lam (μ u) x -
          (probTildePhi1 o lam (μ 0) x + u * probTildePhi1Deriv o lam (μ 0) (μ' 0) x))
        0 S s := by
    have hd1 := hPhi_deriv s hs x
    have hd2 := ((hasDerivAt_const s (probTildePhi1 o lam (μ 0) x)).fun_add
      ((hasDerivAt_id s).mul_const
        (probTildePhi1Deriv o lam (μ 0) (μ' 0) x))).hasDerivWithinAt (s := S)
    have hd := hd1.fun_sub hd2
    refine hd.congr_deriv ?_
    rw [hPhi'_const s hs x]
    ring
  have hconst := isConst_of_hasDerivWithinAt_zero_convex hS hdiff_deriv ht₀ ht
  have h0_val : probTildePhi1 o lam (μ 0) x -
      (probTildePhi1 o lam (μ 0) x + 0 * probTildePhi1Deriv o lam (μ 0) (μ' 0) x) = 0 := by
    ring
  rw [h0_val] at hconst
  rw [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Global IVP existence and uniqueness for $\overline{\nabla}^{(1)}$-geodesics on any convex
time domain `S` containing `0`. -/
theorem existsUnique_probAlphaGeodesic_one_ivp [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ₀ : ProbabilityDensity o)
    {a : SmoothForm I M ℝ k} (ha : IsProbTangent o a)
    {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) :
    IsProbAlphaGeodesic o 1 (probExpGeodesicOne o μ₀ a) S ∧
      probExpGeodesicOne o μ₀ a 0 = μ₀ ∧
      HasSmoothFormDerivAt (fun t ↦ (probExpGeodesicOne o μ₀ a t).toSmoothForm) a 0 ∧
      ∀ (μ : ℝ → ProbabilityDensity o),
        IsProbAlphaGeodesic o 1 μ S → μ 0 = μ₀ →
        HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0 →
        ∀ t ∈ S, μ t = probExpGeodesicOne o μ₀ a t := by
  refine ⟨?_, probExpGeodesicOne_zero o μ₀ a,
    hasSmoothFormDerivAt_probExpGeodesicOne_zero o μ₀ ha, ?_⟩
  · have h := (isProbAlphaGeodesicWith_probExpGeodesicOne o μ₀ a).1
    rw [isProbAlphaGeodesicWith_def, hasDensCurveJetsOn_def] at h
    exact (isProbAlphaGeodesic_def _ _ _ _).mpr ⟨_, _,
      (isProbAlphaGeodesicWith_def _ _ _ _ _ _).mpr
        ⟨(hasDensCurveJetsOn_def _ _ _ _ _).mpr
          ⟨fun t _ ↦ h.1.1 t (mem_univ t), fun t _ ↦ h.1.2.1 t (mem_univ t), fun lam ↦
            ⟨(h.1.2.2 lam).1.mono (prod_mono_left (subset_univ S)),
             (h.1.2.2 lam).2.1.mono (prod_mono_left (subset_univ S)),
             (h.1.2.2 lam).2.2.mono (prod_mono_left (subset_univ S))⟩⟩,
          fun t _ ↦ h.2.1 t (mem_univ t), fun t _ ↦ h.2.2 t (mem_univ t)⟩⟩
  · rintro μ hμ_geo hμ0 hμ'0 t ht
    obtain ⟨μ', μ'', hgeo⟩ := (isProbAlphaGeodesic_def _ _ _ _).mp hμ_geo
    have hline := probTildePhi1_eq_line_of_isProbAlphaGeodesicWith o μ₀ hS h0 hgeo t ht
    have hjet := ((isProbAlphaGeodesicWith_def _ _ _ _ _ _).mp hgeo).1
    have hμ'0_eq : μ' 0 = a :=
      (((hasDensCurveJetsOn_def _ _ _ _ _).mp hjet).1 0 h0).unique hμ'0
    rw [hμ0, hμ'0_eq] at hline
    have hinv := congrArg (probTildePhi1Inv o μ₀) hline
    rw [probTildePhi1Inv_probTildePhi1, ← probExpGeodesicOne_eq_probTildePhi1Inv] at hinv
    exact hinv

/-- Unique global $\overline{\nabla}^{(1)}$-geodesic on $\mathbb{R}$ for any initial
$(\mu_0, a) \in T\mathrm{Prob}(M)$. -/
theorem existsUnique_probAlphaGeodesic_one_ivp_univ [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ₀ : ProbabilityDensity o)
    {a : SmoothForm I M ℝ k} (ha : IsProbTangent o a) :
    ∃! μ : ℝ → ProbabilityDensity o,
      IsProbAlphaGeodesic o 1 μ Set.univ ∧ μ 0 = μ₀ ∧
        HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0 := by
  have hivp := existsUnique_probAlphaGeodesic_one_ivp o μ₀ ha convex_univ (mem_univ 0)
  refine ⟨probExpGeodesicOne o μ₀ a, ⟨hivp.1, hivp.2.1, hivp.2.2.1⟩, ?_⟩
  rintro μ ⟨hgeo, hμ0, hμ'0⟩
  ext1 t
  exact hivp.2.2.2 μ hgeo hμ0 hμ'0 t (mem_univ t)

/-- Global BVP existence and uniqueness for $\overline{\nabla}^{(1)}$-geodesics between any two
probability densities $\mu_0, \mu_1 \in \mathrm{Prob}(M)$ on $[0, 1]$:
$\gamma(t) = \mathrm{normalize}\bigl(\exp(t \log(\mu_1/\mu_0))\,\mu_0\bigr)$. -/
theorem existsUnique_probAlphaGeodesic_one_bvp [NeZero k] [CompactSpace M] [Nonempty M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (μ₀ μ₁ : ProbabilityDensity o) :
    let f := smoothLog (smoothTopFormRatio o μ₁.toSmoothForm μ₀.toPositiveDensity)
      (smoothTopFormRatio_pos o μ₁.toPositiveDensity μ₀.toPositiveDensity)
    let γ : ℝ → ProbabilityDensity o := fun t ↦ PositiveDensity.normalize
      ⟨SmoothForm.funSMulₗ (smoothExp (t • f)) μ₀.toSmoothForm,
        μ₀.isPositive.funSMulₗ (smoothExp_pos (t • f))⟩
    IsProbAlphaGeodesic o 1 γ (Icc (0 : ℝ) 1) ∧ γ 0 = μ₀ ∧ γ 1 = μ₁ ∧
      ∀ μ : ℝ → ProbabilityDensity o,
        IsProbAlphaGeodesic o 1 μ (Icc (0 : ℝ) 1) → μ 0 = μ₀ → μ 1 = μ₁ →
        ∀ t ∈ Icc (0 : ℝ) 1, μ t = γ t := by
  intro f γ
  let c := integralTopForm o (SmoothForm.funSMulₗ f μ₀.toSmoothForm).1
  let a : SmoothForm I M ℝ k :=
    SmoothForm.funSMulₗ (f - c • (1 : C^∞⟮I, M; ℝ⟯)) μ₀.toSmoothForm
  have ha : IsProbTangent o a := by
    rw [isProbTangent_iff]
    dsimp only [a]
    rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul, funSMulₗ_one,
      μ₀.integral_eq_one, mul_one, sub_self]
  have hγ_eq (t : ℝ) : γ t = probExpGeodesicOne o μ₀ a t := by
    have hfun : SmoothForm.funSMulₗ (smoothExp (t • smoothTopFormRatio o a μ₀.toPositiveDensity))
        μ₀.toSmoothForm =
        Real.exp (-t * c) • SmoothForm.funSMulₗ (smoothExp (t • f)) μ₀.toSmoothForm := by
      ext x v
      rw [funSMulₗ_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, funSMulₗ_apply, smul_eq_mul]
      simp only [a, smoothTopFormRatio_funSMulₗ, smoothExp_apply, ContMDiffMap.coe_smul,
        ContMDiffMap.coe_sub, ContMDiffMap.coe_one, Pi.smul_apply, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul, mul_one]
      have hexp : t * (f x - c) = (-t * c) + t * f x := by ring
      rw [hexp, Real.exp_add, mul_assoc]
    rw [probExpGeodesicOne_def]
    let νt : PositiveDensity o :=
      ⟨SmoothForm.funSMulₗ (smoothExp (t • f)) μ₀.toSmoothForm,
        μ₀.isPositive.funSMulₗ (smoothExp_pos (t • f))⟩
    have heq : (⟨SmoothForm.funSMulₗ
        (smoothExp (t • smoothTopFormRatio o a μ₀.toPositiveDensity)) μ₀.toSmoothForm,
        μ₀.isPositive.funSMulₗ (smoothExp_pos _)⟩ : PositiveDensity o) =
        ⟨Real.exp (-t * c) • νt.toSmoothForm, νt.isPositive.smul (Real.exp_pos _)⟩ :=
      PositiveDensity.ext hfun
    rw [heq, normalize_smul_positiveDensity o νt (Real.exp_pos _)]
  have hivp := existsUnique_probAlphaGeodesic_one_ivp o μ₀ ha (convex_Icc (0 : ℝ) 1)
    ⟨le_rfl, zero_le_one⟩
  have hγ_geod : IsProbAlphaGeodesic o 1 γ (Icc (0 : ℝ) 1) := by
    have heq_fn : γ = probExpGeodesicOne o μ₀ a := funext hγ_eq
    rw [heq_fn]
    exact hivp.1
  have hγ_0 : γ 0 = μ₀ := by
    rw [hγ_eq 0, probExpGeodesicOne_zero]
  have hγ_1 : γ 1 = μ₁ := by
    dsimp only [γ]
    have hfun :
        SmoothForm.funSMulₗ (smoothExp ((1 : ℝ) • f)) μ₀.toSmoothForm = μ₁.toSmoothForm := by
      rw [one_smul]
      dsimp only [f]
      rw [smoothExp_smoothLog, funSMulₗ_smoothTopFormRatio]
    have heq : (⟨SmoothForm.funSMulₗ (smoothExp ((1 : ℝ) • f)) μ₀.toSmoothForm,
        μ₀.isPositive.funSMulₗ (smoothExp_pos _)⟩ : PositiveDensity o) = μ₁.toPositiveDensity :=
      PositiveDensity.ext hfun
    rw [heq, ProbabilityDensity.normalize_toPositiveDensity]
  refine ⟨hγ_geod, hγ_0, hγ_1, ?_⟩
  rintro μ hμ_geo hμ0 hμ1 t ht
  obtain ⟨μ', μ'', hgeo⟩ := (isProbAlphaGeodesic_def _ _ _ _).mp hμ_geo
  have hline := probTildePhi1_eq_line_of_isProbAlphaGeodesicWith o μ₀ (convex_Icc (0 : ℝ) 1)
    ⟨le_rfl, zero_le_one⟩ hgeo
  have h1 : probTildePhi1 o μ₀ μ₁ = probTildePhi1Deriv o μ₀ μ₀ (μ' 0) := by
    have h := hline 1 ⟨zero_le_one, le_rfl⟩
    rw [hμ0, hμ1, probTildePhi1_self, zero_add, one_smul] at h
    exact h
  have hμt := hline t ht
  rw [hμ0, probTildePhi1_self, zero_add, ← h1] at hμt
  have hphi_a : probTildePhi1 o μ₀ μ₁ = probTildePhi1Deriv o μ₀ μ₀ a := by
    rw [probTildePhi1_def, probTildePhi1Deriv_def]
    dsimp only [a, f, c]
    rw [smoothTopFormRatio_funSMulₗ, integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_smul,
      funSMulₗ_one, μ₀.integral_eq_one, mul_one, sub_self, zero_smul, sub_zero]
  rw [hphi_a, ← zero_add (t • probTildePhi1Deriv o μ₀ μ₀ a),
    ← probTildePhi1_self o μ₀] at hμt
  have hinv := congrArg (probTildePhi1Inv o μ₀) hμt
  rw [probTildePhi1Inv_probTildePhi1, ← probExpGeodesicOne_eq_probTildePhi1Inv, ← hγ_eq t] at hinv
  exact hinv

end GeodesicsAtOne

end Papers.arxiv_2508_00371

end
