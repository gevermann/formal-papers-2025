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

public import Papers.arxiv_2508_00371.ProbGeodesicsComplete

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geodesic Uniqueness, Convexity, and Finite-Time Blowup (`arXiv:2508.00371`)

Continuation of Section 4.2 (`\label{sec:geometry_alpha}`, lines 923–1028) of Bauer, Le Brigant,
and Maor (`arXiv:2508.00371v1`), formalized under standard Lean axioms:

1. **Theorem 4.9 (`\label{thm:sulotion_prob}`, IVP uniqueness, BVP existence & uniqueness)**:
   `eq_of_isProbSphereGeodesic_ivp`, `existsUnique_probSphereGeodesic_ivp`,
   `probSphereBVPGeodesic`, `isProbSphereGeodesic_probSphereBVPGeodesic`, and
   `existsUnique_probSphereGeodesic_bvp`.
2. **Corollary 4.10 (Unique geodesic convexity of $(\mathrm{Prob}(M), \overline{\nabla}^{(\alpha)})$
   for $\alpha \neq 1$)**:
   `probAlphaProjGeodesic`, `isProbAlphaGeodesic_probAlphaProjGeodesic`,
   `existsUnique_probAlphaGeodesic_ne_one_ivp`, and `existsUnique_probAlphaGeodesic_ne_one_bvp`.
3. **Remark 4.11 (Alternative $\tau$-ODE, Hölder bound, and finite-time blowup)**:
   `tauODE_alt`, `tauODE_holder_lower_bound`, `deriv_probSphereLineTau_ge_one`,
   `probSphereLineTau_ge_id`, `not_exists_isProbAlphaGeodesic_Ici_of_mem_Ico`, and
   `tau_gt_id_and_finite_time_blowup_prob`.

## Main declarations

- `Papers.arxiv_2508_00371.eq_of_isProbSphereGeodesic_ivp`,
  `Papers.arxiv_2508_00371.existsUnique_probSphereGeodesic_ivp`,
  `Papers.arxiv_2508_00371.probSphereBVPGeodesic`,
  `Papers.arxiv_2508_00371.isProbSphereGeodesic_probSphereBVPGeodesic`,
  `Papers.arxiv_2508_00371.existsUnique_probSphereGeodesic_bvp`.
- `Papers.arxiv_2508_00371.probAlphaProjGeodesic`,
  `Papers.arxiv_2508_00371.isProbAlphaGeodesic_probAlphaProjGeodesic`,
  `Papers.arxiv_2508_00371.existsUnique_probAlphaGeodesic_ne_one_ivp`,
  `Papers.arxiv_2508_00371.existsUnique_probAlphaGeodesic_ne_one_bvp`.
- `Papers.arxiv_2508_00371.tauODE_alt`,
  `Papers.arxiv_2508_00371.tauODE_holder_lower_bound`,
  `Papers.arxiv_2508_00371.deriv_probSphereLineTau_ge_one`,
  `Papers.arxiv_2508_00371.probSphereLineTau_ge_id`,
  `Papers.arxiv_2508_00371.not_exists_isProbAlphaGeodesic_Ici_of_mem_Ico`,
  `Papers.arxiv_2508_00371.tau_gt_id_and_finite_time_blowup_prob`.

## Source correspondence

- `arXiv:2508.00371v1` (`alpha_v2.tex`, lines 923–1028):
  - Theorem 4.9 (`\label{thm:sulotion_prob}`, lines 923–941): `eq_of_isProbSphereGeodesic_ivp`,
    `existsUnique_probSphereGeodesic_ivp`, `probSphereBVPGeodesic`,
    `existsUnique_probSphereGeodesic_bvp`.
  - Corollary 4.10 (lines 943–975): `probAlphaProjGeodesic`,
    `isProbAlphaGeodesic_probAlphaProjGeodesic`, `existsUnique_probAlphaGeodesic_ne_one_ivp`,
    `existsUnique_probAlphaGeodesic_ne_one_bvp`.
  - Remark 4.11 (lines 982–1007): `tauODE_alt`, `tauODE_holder_lower_bound`,
    `deriv_probSphereLineTau_ge_one`, `probSphereLineTau_ge_id`,
    `not_exists_isProbAlphaGeodesic_Ici_of_mem_Ico`, `tau_gt_id_and_finite_time_blowup_prob`.

## Formalization Notes

None (Remark 4.11 implements the paper's corrected Hölder lower bound from footnote 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold NNReal Topology

section WronskianHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private lemma one_sub_ne'' {α : ℝ} (hα : α ≠ 1) : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm

private lemma abs_one_sub_pos''' {α : ℝ} (hα : α ≠ 1) : 0 < |1 - α| := abs_pos.mpr (one_sub_ne'' hα)

private lemma two_div_abs_pos''' {α : ℝ} (hα : α ≠ 1) : 0 < 2 / |1 - α| :=
  div_pos two_pos (abs_one_sub_pos''' hα)

private lemma abs_div_two_pos''' {α : ℝ} (hα : α ≠ 1) : 0 < |1 - α| / 2 :=
  div_pos (abs_one_sub_pos''' hα) two_pos

private lemma nonempty_of_probSphereAlpha'' [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ} (hα : α ≠ 1)
    {lam : PositiveDensity o} (f : ProbSphereAlpha o α lam) : Nonempty M := by
  by_contra h; rw [not_nonempty_iff] at h
  have h0 : (SmoothForm.funSMulₗ (smoothRpow f.toSmoothFun f.pos (2 / (1 - α)))
      lam.toSmoothForm).1 = 0 := by ext x; exact h.elim x
  have hint := f.integral_rpow; rw [h0, integralTopForm_zero] at hint
  exact (Real.rpow_pos_of_pos (two_div_abs_pos''' hα) (2 / (1 - α))).ne hint

private lemma nonempty_of_probabilityDensity'
    {o : TauCeti.Manifold.Orientation I M (Fin k)} (μ : ProbabilityDensity o) : Nonempty M := by
  by_contra h; rw [not_nonempty_iff] at h
  have h0 : μ.toSmoothForm.1 = 0 := by ext x; exact h.elim x
  have hint := μ.integral_eq_one; rw [h0, integralTopForm_zero] at hint; exact zero_ne_one hint

private lemma isConst_of_hasDerivWithinAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) : f t₁ = f t₀ := by
  have aux : ∀ u v, u ∈ Icc a b → v ∈ Icc a b → u < v → f v = f u := fun u v hu hv huv ↦ by
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hcont : ContinuousOn f (Icc u v) :=
      fun t ht ↦ (hd t (hsub ht)).continuousWithinAt.mono hsub
    have hder : ∀ t ∈ Ioo u v, HasDerivAt f 0 t := fun t ht ↦
      (hd t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hsub))
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) huv hcont hder
    have h0 : (f v - f u) / (v - u) = 0 := hslope.symm
    rw [div_eq_zero_iff] at h0
    exact sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr huv.ne'))
  rcases lt_trichotomy t₁ t₀ with hlt | rfl | hgt
  · exact (aux t₁ t₀ ht₁ ht₀ hlt).symm
  · rfl
  · exact aux t₀ t₁ ht₀ ht₁ hgt

private lemma wronskian_expansion_Icc [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) {γ : ℝ → ProbSphereAlpha o α lam}
    {γ' γ'' : ℝ → C^∞⟮I, M; ℝ⟯} {S : Set ℝ} {a₀ b₀ : ℝ}
    (hgeod : IsProbSphereGeodesicWith o α lam γ γ' γ'' S)
    (ha₀ : a₀ ≤ 0) (hb₀ : 0 ≤ b₀) (hsub : Icc a₀ b₀ ⊆ S) :
    ∃ (A B A' B' : ℝ → ℝ),
      A 0 = 1 ∧ B 0 = 0 ∧
      (∀ t ∈ Icc a₀ b₀, 0 < A t) ∧
      (∀ t ∈ Icc a₀ b₀, HasDerivWithinAt A (A' t) (Icc a₀ b₀) t) ∧
      (∀ t ∈ Icc a₀ b₀, HasDerivWithinAt B (B' t) (Icc a₀ b₀) t) ∧
      (∀ t ∈ Icc a₀ b₀, A t * B' t - A' t * B t = 1) ∧
      ∀ t ∈ Icc a₀ b₀, (γ t).toSmoothFun = A t • (γ 0).toSmoothFun + B t • γ' 0 := by
  have : Nonempty M := nonempty_of_probSphereAlpha'' hα (γ 0)
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨hjets, htan, hproj⟩ :=
    (isProbSphereGeodesicWith_iff_parallel o hα lam γ γ' γ'' S).mp hgeod
  obtain ⟨hd1, hd2, _, _, _⟩ := (hasProbSphereCurveJetsOn_def γ γ' γ'' S).mp hjets
  have h0S : (0 : ℝ) ∈ S := hsub ⟨ha₀, hb₀⟩
  have h0K : (0 : ℝ) ∈ Icc a₀ b₀ := ⟨ha₀, hb₀⟩
  let p : ℝ → ℝ := fun t ↦ (γ t).toSmoothFun x₀
  let p' : ℝ → ℝ := fun t ↦ γ' t x₀
  let p'' : ℝ → ℝ := fun t ↦ γ'' t x₀
  have hp_pos : ∀ t : ℝ, 0 < p t := fun t ↦ (γ t).pos x₀
  have hp_deriv : ∀ t ∈ S, HasDerivAt p (p' t) t :=
    fun t ht ↦ (hasProbSphereCurveDerivAt_def _ _ _).mp (hd1 t ht) x₀
  have hp'_deriv : ∀ t ∈ S, HasDerivAt p' (p'' t) t :=
    fun t ht ↦ (hasProbSphereCurveDerivAt_def _ _ _).mp (hd2 t ht) x₀
  let clamp : ℝ → ℝ := fun t ↦ max a₀ (min b₀ t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc a₀ b₀ :=
    fun t ↦ ⟨le_max_left _ _, max_le (ha₀.trans hb₀) (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Icc a₀ b₀, clamp t = t := fun t ht ↦ by
    dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hp_on : ContinuousOn p (Icc a₀ b₀) :=
    fun t ht ↦ (hp_deriv t (hsub ht)).continuousAt.continuousWithinAt
  have hp_cont : Continuous (fun t ↦ p (clamp t)) :=
    hp_on.comp_continuous hclamp_cont hclamp_mem
  let g : ℝ → ℝ := fun t ↦ (p (clamp t) ^ 2)⁻¹
  have hg_cont : Continuous g :=
    (hp_cont.pow 2).inv₀ fun t ↦ (sq_pos_of_pos (hp_pos _)).ne'
  let Ip : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hIp_deriv : ∀ t : ℝ, HasDerivAt Ip (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hIp0 : Ip 0 = 0 := intervalIntegral.integral_same
  let A : ℝ → ℝ := fun t ↦ p t * ((p 0)⁻¹ - p' 0 * Ip t)
  let B : ℝ → ℝ := fun t ↦ p t * (p 0 * Ip t)
  let A' : ℝ → ℝ := fun t ↦ p' t * ((p 0)⁻¹ - p' 0 * Ip t) - p' 0 / p t
  let B' : ℝ → ℝ := fun t ↦ p' t * (p 0 * Ip t) + p 0 / p t
  have hA0 : A 0 = 1 := by simp only [A, hIp0, mul_zero, sub_zero, mul_inv_cancel₀ (hp_pos 0).ne']
  have hB0 : B 0 = 0 := by simp only [B, hIp0, mul_zero]
  have hA_deriv : ∀ t ∈ Icc a₀ b₀, HasDerivWithinAt A (A' t) (Icc a₀ b₀) t := by
    intro t ht
    have h1 := (hp_deriv t (hsub ht)).mul
      ((hasDerivAt_const t (p 0)⁻¹).sub ((hIp_deriv t).const_mul (p' 0)))
    refine h1.hasDerivWithinAt.congr_deriv ?_
    simp only [A', g, Pi.sub_apply]
    rw [hclamp_eq t ht]
    field_simp [(hp_pos t).ne']
    ring
  have hB_deriv : ∀ t ∈ Icc a₀ b₀, HasDerivWithinAt B (B' t) (Icc a₀ b₀) t := by
    intro t ht
    have h1 := (hp_deriv t (hsub ht)).mul ((hIp_deriv t).const_mul (p 0))
    refine h1.hasDerivWithinAt.congr_deriv ?_
    dsimp only [B', g]
    rw [hclamp_eq t ht]
    field_simp [(hp_pos t).ne']
  have hwr : ∀ t ∈ Icc a₀ b₀, A t * B' t - A' t * B t = 1 := by
    intro t _
    dsimp only [A, B, A', B']
    field_simp [(hp_pos t).ne', (hp_pos 0).ne']
    ring
  have hexp : ∀ t ∈ Icc a₀ b₀, (γ t).toSmoothFun = A t • (γ 0).toSmoothFun + B t • γ' 0 := by
    intro t ht
    ext x
    let W : ℝ → ℝ := fun s ↦ γ' s x * p s - (γ s).toSmoothFun x * p' s
    have hW_deriv : ∀ s ∈ Icc a₀ b₀, HasDerivWithinAt W 0 (Icc a₀ b₀) s := by
      intro s hs
      have hd_γ := (hasProbSphereCurveDerivAt_def _ _ _).mp (hd1 s (hsub hs)) x
      have hd_γ' := (hasProbSphereCurveDerivAt_def _ _ _).mp (hd2 s (hsub hs)) x
      have h1 := (hd_γ'.mul (hp_deriv s (hsub hs))).sub (hd_γ.mul (hp'_deriv s (hsub hs)))
      obtain ⟨κ, hκ⟩ := hproj s (hsub hs)
      have hκx : γ'' s x = κ * (γ s).toSmoothFun x := by
        simpa [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul] using
          congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) hκ
      have hκ0 : p'' s = κ * p s := by
        simpa [p'', p, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul] using
          congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x₀) hκ
      refine h1.hasDerivWithinAt.congr_deriv ?_
      rw [hκx, hκ0]; ring
    have hW_const : ∀ s ∈ Icc a₀ b₀, W s = W 0 :=
      fun s hs ↦ isConst_of_hasDerivWithinAt_zero_Icc hW_deriv h0K hs
    let Q : ℝ → ℝ := fun s ↦ (γ s).toSmoothFun x / p s - W 0 * Ip s
    have hQ_deriv : ∀ s ∈ Icc a₀ b₀, HasDerivWithinAt Q 0 (Icc a₀ b₀) s := by
      intro s hs
      have hd_γ := (hasProbSphereCurveDerivAt_def _ _ _).mp (hd1 s (hsub hs)) x
      have h1 := (hd_γ.div (hp_deriv s (hsub hs)) (hp_pos s).ne').sub
        ((hIp_deriv s).const_mul (W 0))
      refine h1.hasDerivWithinAt.congr_deriv ?_
      dsimp only [g]
      rw [hclamp_eq s hs, ← hW_const s hs]
      dsimp only [W]
      field_simp [(hp_pos s).ne']
      ring
    have hQ_eq := isConst_of_hasDerivWithinAt_zero_Icc hQ_deriv h0K ht
    dsimp only [Q] at hQ_eq
    rw [hIp0, mul_zero, sub_zero] at hQ_eq
    have hmul := congrArg (· * p t) hQ_eq
    rw [sub_mul, div_mul_cancel₀ _ (hp_pos t).ne'] at hmul
    have h_sol : (γ t).toSmoothFun x = ((γ 0).toSmoothFun x / p 0 + W 0 * Ip t) * p t := by
      linarith
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, A, B]
    rw [h_sol]
    dsimp only [W, p, p']
    field_simp [(hp_pos 0).ne']
    ring
  have hA_pos : ∀ t ∈ Icc a₀ b₀, 0 < A t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hA_cont : ContinuousOn A (Icc a₀ b₀) := fun s hs ↦ (hA_deriv s hs).continuousWithinAt
    have hroot : ∃ t₀ ∈ Icc a₀ b₀, A t₀ = 0 := by
      rcases le_total t 0 with ht0 | ht0
      · have hsub' : Icc t 0 ⊆ Icc a₀ b₀ := Icc_subset_Icc ht.1 hb₀
        obtain ⟨t₀, ht₀_mem, hAt₀⟩ :=
          intermediate_value_Icc ht0 (hA_cont.mono hsub') ⟨hle, by linarith [hA0]⟩
        exact ⟨t₀, hsub' ht₀_mem, hAt₀⟩
      · have hsub' : Icc 0 t ⊆ Icc a₀ b₀ := Icc_subset_Icc ha₀ ht.2
        obtain ⟨t₀, ht₀_mem, hAt₀⟩ :=
          intermediate_value_Icc' ht0 (hA_cont.mono hsub') ⟨hle, by linarith [hA0]⟩
        exact ⟨t₀, hsub' ht₀_mem, hAt₀⟩
    obtain ⟨t₀, ht₀, hAt₀⟩ := hroot
    have hγt₀ : (γ t₀).toSmoothFun = B t₀ • γ' 0 := by
      rw [hexp t₀ ht₀, hAt₀, zero_smul, zero_add]
    have hpos_int : 0 < integralTopForm o
        (SmoothForm.funSMulₗ
          (smoothRpow (γ 0).toSmoothFun (γ 0).pos ((1 + α) / (1 - α)) * (γ t₀).toSmoothFun)
          lam.toSmoothForm).1 :=
      integralTopForm_funSMulₗ_pos lam.isPositive
        (fun x ↦ mul_nonneg (smoothRpow_pos _ _ _ x).le ((γ t₀).pos x).le)
        (x₀ := x₀) (mul_pos (smoothRpow_pos _ _ _ x₀) ((γ t₀).pos x₀))
    have hzero_int : integralTopForm o
        (SmoothForm.funSMulₗ
          (smoothRpow (γ 0).toSmoothFun (γ 0).pos ((1 + α) / (1 - α)) * (γ t₀).toSmoothFun)
          lam.toSmoothForm).1 = 0 := by
      rw [hγt₀, mul_smul_comm, integralTopForm_funSMulₗ_smul,
        (isProbSphereTangent_iff o α lam (γ 0) (γ' 0)).mp (htan 0 h0S), mul_zero]
    linarith
  exact ⟨A, B, A', B', hA0, hB0, hA_pos, hA_deriv, hB_deriv, hwr, hexp⟩

private lemma eq_probSphereProj_of_affine_wronskian [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {γ : ℝ → ProbSphereAlpha o α lam} {a b a' b' : ℝ → ℝ} {a₀ b₀ C₀ : ℝ}
    (ha₀ : a₀ ≤ 0) (hb₀ : 0 ≤ b₀) (ha0 : a 0 = 1) (hb0 : b 0 = 0)
    (ha_pos : ∀ t ∈ Icc a₀ b₀, 0 < a t)
    (ha_deriv : ∀ t ∈ Icc a₀ b₀, HasDerivWithinAt a (a' t) (Icc a₀ b₀) t)
    (hb_deriv : ∀ t ∈ Icc a₀ b₀, HasDerivWithinAt b (b' t) (Icc a₀ b₀) t)
    (hwr : ∀ t ∈ Icc a₀ b₀, a t * b' t - a' t * b t = C₀)
    (hγ_eq : ∀ t ∈ Icc a₀ b₀, (γ t).toSmoothFun = a t • f.toSmoothFun + b t • ξ) :
    ∀ t ∈ Icc a₀ b₀,
      b t / a t ∈ probSphereLineDomain f ξ ∧
      probSphereLineTime o α lam f ξ (b t / a t) = C₀ * t ∧
      C₀ * t ∈ probSphereLineImage o α lam f ξ ∧
      γ t = probSphereProjCurve o α hα lam f ξ (probSphereLineTau o α lam f ξ) (C₀ * t) := by
  let τ : ℝ → ℝ := fun t ↦ b t / a t
  have hτ_dom : ∀ t ∈ Icc a₀ b₀, τ t ∈ probSphereLineDomain f ξ := by
    intro t ht
    rw [mem_probSphereLineDomain]
    intro x
    have hat := ha_pos t ht
    have hγx := congrArg (fun g : C^∞⟮I, M; ℝ⟯ ↦ g x) (hγ_eq t ht)
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hγx
    have hlin : f.toSmoothFun x + τ t * ξ x = (γ t).toSmoothFun x / a t := by
      dsimp only [τ]; rw [hγx]; field_simp [hat.ne']
    rw [hlin]
    exact div_pos ((γ t).pos x) hat
  have ha_eq_c : ∀ t ∈ Icc a₀ b₀, a t = probSphereProjFactor o α lam f ξ (τ t) := by
    intro t ht
    have hat := ha_pos t ht
    have ht_dom := hτ_dom t ht
    have hg_pos : ∀ x, 0 < (f.toSmoothFun + τ t • ξ) x :=
      fun x ↦ by simpa using (mem_probSphereLineDomain f ξ (τ t)).mp ht_dom x
    have hfun : (γ t).toSmoothFun = a t • (f.toSmoothFun + τ t • ξ) := by
      rw [hγ_eq t ht]; ext x
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, τ]
      field_simp [hat.ne']
    have hrpow : smoothRpow (γ t).toSmoothFun (γ t).pos (2 / (1 - α)) =
        (a t) ^ (2 / (1 - α)) • smoothRpow (f.toSmoothFun + τ t • ξ) hg_pos (2 / (1 - α)) := by
      ext x
      simp only [smoothRpow_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, hfun]
      exact Real.mul_rpow hat.le (hg_pos x).le
    have hint := (γ t).integral_rpow
    rw [hrpow, integralTopForm_funSMulₗ_smul,
      ← probSphereLineNormPow_of_mem o α lam f ξ ht_dom] at hint
    have hN_pos := probSphereLineNormPow_pos o hα lam f ξ (τ t)
    have hpow := congrArg (fun r : ℝ ↦ r ^ (-(1 - α) / 2)) hint
    have hexp : 2 / (1 - α) * (-(1 - α) / 2) = -1 := by have hne := one_sub_ne'' hα; field_simp
    have hmul : (a t ^ (2 / (1 - α)) * probSphereLineNormPow o α lam f ξ (τ t)) ^
        (-(1 - α) / 2) =
        (a t)⁻¹ * (probSphereLineNormPow o α lam f ξ (τ t)) ^ (-(1 - α) / 2) := by
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hat _).le hN_pos.le, ← Real.rpow_mul hat.le,
        hexp, Real.rpow_neg_one]
    have hrhs : ((2 / |1 - α|) ^ (2 / (1 - α))) ^ (-(1 - α) / 2) = (2 / |1 - α|)⁻¹ := by
      rw [← Real.rpow_mul (two_div_abs_pos''' hα).le, hexp, Real.rpow_neg_one]
    rw [hmul, hrhs] at hpow
    rw [probSphereProjFactor_of_mem o α lam f ξ ht_dom]
    calc a t
      _ = a t * (2 / |1 - α| * (2 / |1 - α|)⁻¹) := by
          rw [mul_inv_cancel₀ (two_div_abs_pos''' hα).ne', mul_one]
      _ = a t * (2 / |1 - α| * ((a t)⁻¹ * probSphereLineNormPow o α lam f ξ (τ t) ^
            (-(1 - α) / 2))) := by rw [← hpow]
      _ = 2 / |1 - α| * probSphereLineNormPow o α lam f ξ (τ t) ^ (-(1 - α) / 2) := by
          rw [mul_left_comm, mul_inv_cancel_left₀ hat.ne']
  have hT_eq : ∀ t ∈ Icc a₀ b₀, probSphereLineTime o α lam f ξ (τ t) = C₀ * t := by
    let H : ℝ → ℝ := fun t ↦ probSphereLineTime o α lam f ξ (τ t) - C₀ * t
    have hH_deriv : ∀ t ∈ Icc a₀ b₀, HasDerivWithinAt H 0 (Icc a₀ b₀) t := by
      intro t ht
      have hat := ha_pos t ht
      have hτ_deriv : HasDerivWithinAt τ ((b' t * a t - b t * a' t) / (a t) ^ 2) (Icc a₀ b₀) t :=
        (hb_deriv t ht).div (ha_deriv t ht) hat.ne'
      have hcomp := (hasDerivAt_probSphereLineTime o hα lam f ξ
        (hτ_dom t ht)).comp_hasDerivWithinAt t hτ_deriv
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ C₀ * s) C₀ (Icc a₀ b₀) t := by
        simpa using ((hasDerivAt_id t).const_mul C₀).hasDerivWithinAt
      refine (hcomp.sub hlin).congr_deriv ?_
      rw [← ha_eq_c t ht, show b' t * a t - b t * a' t = a t * b' t - a' t * b t by ring, hwr t ht]
      field_simp [hat.ne']; ring
    intro t ht
    have hconst := isConst_of_hasDerivWithinAt_zero_Icc hH_deriv ⟨ha₀, hb₀⟩ ht
    have hH0 : H 0 = 0 := by
      simp only [H, τ, hb0, ha0, zero_div, probSphereLineTime_zero, mul_zero, sub_zero]
    rw [hH0] at hconst
    exact sub_eq_zero.mp hconst
  intro t ht
  have hdom := hτ_dom t ht
  have htime := hT_eq t ht
  have himg : C₀ * t ∈ probSphereLineImage o α lam f ξ :=
    (mem_probSphereLineImage o α lam f ξ (C₀ * t)).mpr ⟨τ t, hdom, htime⟩
  refine ⟨hdom, htime, himg, ?_⟩
  apply ProbSphereAlpha.ext
  rw [probSphereProjCurve_def, ← htime, probSphereLineTau_time o hα lam f ξ hdom,
    probSphereProj_toSmoothFun_of_mem o hα lam f ξ hdom, ← ha_eq_c t ht, hγ_eq t ht]
  ext x
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, τ]
  field_simp [(ha_pos t ht).ne']

end WronskianHelpers

section Theorem49UniquenessAndBVP

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- **Theorem 4.9 (IVP uniqueness on $S_\alpha$).** Any $\tilde{\nabla}^\alpha$-geodesic
$\gamma$ on a convex set $S$ with $0 \in S$, $\gamma(0) = f$, and $\dot{\gamma}(0) = \xi_0$ has
domain $S \subseteq I$ and equals the projected-line geodesic on $S$. -/
theorem eq_of_isProbSphereGeodesic_ivp [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ₀ : C^∞⟮I, M; ℝ⟯)
    {γ : ℝ → ProbSphereAlpha o α lam} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hgeo : IsProbSphereGeodesic o α lam γ S)
    (hγ0 : γ 0 = f)
    (hγ'0 : HasProbSphereCurveDerivAt (fun t ↦ (γ t).toSmoothFun) ξ₀ 0) :
    S ⊆ probSphereLineImage o α lam f ξ₀ ∧
      ∀ t ∈ S, γ t = probSphereProjCurve o α hα lam f ξ₀ (probSphereLineTau o α lam f ξ₀) t := by
  obtain ⟨γ', γ'', hw⟩ := (isProbSphereGeodesic_def o α lam γ S).mp hgeo
  have hw' := (isProbSphereGeodesicWith_def o α lam γ γ' γ'' S).mp hw
  have hjets := (hasProbSphereCurveJetsOn_def γ γ' γ'' S).mp hw'.1
  have hinit : γ' 0 = ξ₀ := (hjets.1 0 h0).unique hγ'0
  have hmain : ∀ t ∈ S, t ∈ probSphereLineImage o α lam f ξ₀ ∧
      γ t = probSphereProjCurve o α hα lam f ξ₀ (probSphereLineTau o α lam f ξ₀) t := by
    intro t ht
    let a₀ : ℝ := min 0 t
    let b₀ : ℝ := max 0 t
    have ha₀ : a₀ ≤ 0 := min_le_left _ _
    have hb₀ : 0 ≤ b₀ := le_max_left _ _
    have hsub : Icc a₀ b₀ ⊆ S := by
      rcases le_total t 0 with ht0 | ht0
      · simpa [a₀, b₀, min_eq_right ht0, max_eq_left ht0] using hS.ordConnected.out ht h0
      · simpa [a₀, b₀, min_eq_left ht0, max_eq_right ht0] using hS.ordConnected.out h0 ht
    obtain ⟨A, B, A', B', hA0, hB0, hA_pos, hA_deriv, hB_deriv, hwr, hexp⟩ :=
      wronskian_expansion_Icc o hα lam hw ha₀ hb₀ hsub
    have hγ_eq : ∀ s ∈ Icc a₀ b₀, (γ s).toSmoothFun = A s • f.toSmoothFun + B s • ξ₀ := by
      intro s hs; rw [hexp s hs, hγ0, hinit]
    have hres := eq_probSphereProj_of_affine_wronskian o hα lam f ξ₀ ha₀ hb₀ hA0 hB0
      hA_pos hA_deriv hB_deriv hwr hγ_eq t ⟨min_le_right _ _, le_max_right _ _⟩
    have h1 := hres.2.2.1; have h2 := hres.2.2.2
    rw [one_mul] at h1 h2
    exact ⟨h1, h2⟩
  exact ⟨fun t ht ↦ (hmain t ht).1, fun t ht ↦ (hmain t ht).2⟩

/-- **Theorem 4.9 (IVP existence and uniqueness on $S_\alpha$).** -/
theorem existsUnique_probSphereGeodesic_ivp [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ₀ : C^∞⟮I, M; ℝ⟯)
    (hξ₀ : IsProbSphereTangent o α lam f ξ₀) :
    ∃ (J : Set ℝ) (γ : ℝ → ProbSphereAlpha o α lam),
      IsOpen J ∧ Convex ℝ J ∧ (0 : ℝ) ∈ J ∧
      IsProbSphereGeodesic o α lam γ J ∧
      γ 0 = f ∧
      HasProbSphereCurveDerivAt (fun t ↦ (γ t).toSmoothFun) ξ₀ 0 ∧
      ∀ (S : Set ℝ) (γ₁ : ℝ → ProbSphereAlpha o α lam),
        Convex ℝ S → (0 : ℝ) ∈ S → IsProbSphereGeodesic o α lam γ₁ S → γ₁ 0 = f →
        HasProbSphereCurveDerivAt (fun t ↦ (γ₁ t).toSmoothFun) ξ₀ 0 →
        S ⊆ J ∧ ∀ t ∈ S, γ₁ t = γ t := by
  obtain ⟨hode, _⟩ := isTauODE_probSphereLineTau o hα lam f ξ₀
  obtain ⟨hgeo, hγ0, hγ'0⟩ := isProbSphereGeodesic_of_isTauODE o hα lam f ξ₀ hode
  rw [(probRadialProj_eq_self_iff o hα lam f ξ₀).mpr hξ₀] at hγ'0
  refine ⟨probSphereLineImage o α lam f ξ₀,
    probSphereProjCurve o α hα lam f ξ₀ (probSphereLineTau o α lam f ξ₀),
    isOpen_probSphereLineImage o hα lam f ξ₀, convex_probSphereLineImage o hα lam f ξ₀,
    zero_mem_probSphereLineImage o α lam f ξ₀, hgeo, hγ0, hγ'0, fun S γ₁ hS h0 h1 h2 h3 ↦ ?_⟩
  exact eq_of_isProbSphereGeodesic_ivp o hα lam f ξ₀ hS h0 h1 h2 h3

/-- Explicit projected-line boundary-value geodesic on $[0, 1]$ from $f$ to $\bar{f}$ in
$S_\alpha$, obtained by time-rescaling `probSphereLineTau` by $T(1)$. -/
def probSphereBVPGeodesic [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f fbar : ProbSphereAlpha o α lam) (t : ℝ) :
    ProbSphereAlpha o α lam :=
  let ξ := fbar.toSmoothFun - f.toSmoothFun
  let T₁ := probSphereLineTime o α lam f ξ 1
  probSphereProjCurve o α hα lam f ξ (fun s ↦ probSphereLineTau o α lam f ξ (T₁ * s)) t

theorem probSphereBVPGeodesic_def [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f fbar : ProbSphereAlpha o α lam) (t : ℝ) :
    probSphereBVPGeodesic o α hα lam f fbar t =
      probSphereProjCurve o α hα lam f (fbar.toSmoothFun - f.toSmoothFun)
        (fun s ↦ probSphereLineTau o α lam f (fbar.toSmoothFun - f.toSmoothFun)
          (probSphereLineTime o α lam f (fbar.toSmoothFun - f.toSmoothFun) 1 * s)) t := (rfl)

private lemma probSphereProjFactor_eq_one_of_integral [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯) {s : ℝ}
    (hs : s ∈ probSphereLineDomain f ξ)
    (hN : probSphereLineNormPow o α lam f ξ s = (2 / |1 - α|) ^ (2 / (1 - α))) :
    probSphereProjFactor o α lam f ξ s = 1 := by
  rw [probSphereProjFactor_of_mem o α lam f ξ hs, hN,
    ← Real.rpow_mul (two_div_abs_pos''' hα).le]
  have hexp : 2 / (1 - α) * (-(1 - α) / 2) = -1 := by have hne := one_sub_ne'' hα; field_simp
  rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ (two_div_abs_pos''' hα).ne']

@[simp, grind =]
theorem probSphereBVPGeodesic_zero [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f fbar : ProbSphereAlpha o α lam) :
    probSphereBVPGeodesic o α hα lam f fbar 0 = f := by
  rw [probSphereBVPGeodesic_def, probSphereProjCurve_def, mul_zero,
    probSphereLineTau_zero o hα, probSphereProj_zero o hα]

@[simp, grind =]
theorem probSphereBVPGeodesic_one [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (f fbar : ProbSphereAlpha o α lam) :
    probSphereBVPGeodesic o α hα lam f fbar 1 = fbar := by
  let ξ := fbar.toSmoothFun - f.toSmoothFun
  have h1_dom : (1 : ℝ) ∈ probSphereLineDomain f ξ :=
    Icc_zero_one_subset_probSphereLineDomain f fbar ⟨zero_le_one, le_rfl⟩
  rw [probSphereBVPGeodesic_def, probSphereProjCurve_def, mul_one,
    probSphereLineTau_time o hα lam f ξ h1_dom]
  apply ProbSphereAlpha.ext
  rw [probSphereProj_toSmoothFun_of_mem o hα lam f ξ h1_dom]
  have hsum : f.toSmoothFun + (1 : ℝ) • ξ = fbar.toSmoothFun := by ext x; simp [ξ]
  have hN1 : probSphereLineNormPow o α lam f ξ 1 = (2 / |1 - α|) ^ (2 / (1 - α)) := by
    rw [probSphereLineNormPow_of_mem o α lam f ξ h1_dom]
    have hrpow : smoothRpow (f.toSmoothFun + (1 : ℝ) • ξ)
        (fun x ↦ by simpa using (mem_probSphereLineDomain f ξ 1).mp h1_dom x) (2 / (1 - α)) =
        smoothRpow fbar.toSmoothFun fbar.pos (2 / (1 - α)) := by
      ext x; simp [smoothRpow_apply, ξ]
    rw [hrpow, fbar.integral_rpow]
  rw [probSphereProjFactor_eq_one_of_integral o hα lam f ξ h1_dom hN1, one_smul, hsum]

private lemma isProbSphereGeodesic_comp_const_mul [NeZero k]
    {o : TauCeti.Manifold.Orientation I M (Fin k)} {α : ℝ} {lam : PositiveDensity o}
    {γ : ℝ → ProbSphereAlpha o α lam} {J S : Set ℝ}
    (hgeo : IsProbSphereGeodesic o α lam γ J) (c : ℝ) (hmap : ∀ t ∈ S, c * t ∈ J) :
    IsProbSphereGeodesic o α lam (fun t ↦ γ (c * t)) S := by
  obtain ⟨γ', γ'', hw⟩ := (isProbSphereGeodesic_def o α lam γ J).mp hgeo
  obtain ⟨hjets, htan, hproj⟩ := (isProbSphereGeodesicWith_def o α lam γ γ' γ'' J).mp hw
  obtain ⟨hd1, hd2, hc0, hc1, hc2⟩ := (hasProbSphereCurveJetsOn_def γ γ' γ'' J).mp hjets
  let φ : ℝ × M → ℝ × M := fun p ↦ (c * p.1, p.2)
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hφ_map : Set.MapsTo φ (S ×ˢ Set.univ) (J ×ˢ Set.univ) :=
    fun p hp ↦ ⟨hmap p.1 hp.1, trivial⟩
  refine (isProbSphereGeodesic_def o α lam _ S).mpr
    ⟨fun t ↦ c • γ' (c * t), fun t ↦ c ^ 2 • γ'' (c * t),
      (isProbSphereGeodesicWith_def o α lam _ _ _ S).mpr
        ⟨(hasProbSphereCurveJetsOn_def _ _ _ S).mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro t ht; rw [hasProbSphereCurveDerivAt_def]; intro x
    refine (((hasProbSphereCurveDerivAt_def _ _ _).mp (hd1 (c * t) (hmap t ht)) x).comp t
      ((hasDerivAt_id t).const_mul c)).congr_deriv (by simp [mul_comm])
  · intro t ht; rw [hasProbSphereCurveDerivAt_def]; intro x
    refine ((((hasProbSphereCurveDerivAt_def _ _ _).mp (hd2 (c * t) (hmap t ht)) x).comp t
      ((hasDerivAt_id t).const_mul c)).const_mul c).congr_deriv (by simp [sq]; ring)
  · exact hc0.comp hφ_cont.continuousOn hφ_map
  · exact ((continuousOn_const (c := c)).mul (hc1.comp hφ_cont.continuousOn hφ_map)).congr
      fun p _ ↦ by simp [φ, smul_eq_mul]
  · exact ((continuousOn_const (c := c ^ 2)).mul (hc2.comp hφ_cont.continuousOn hφ_map)).congr
      fun p _ ↦ by simp [φ, smul_eq_mul]
  · intro t ht
    rw [isProbSphereTangent_iff, mul_smul_comm, integralTopForm_funSMulₗ_smul,
      (isProbSphereTangent_iff o α lam _ _).mp (htan (c * t) (hmap t ht)), mul_zero]
  · intro t ht; rw [probRadialProj_smul, hproj (c * t) (hmap t ht), smul_zero]

theorem isProbSphereGeodesic_probSphereBVPGeodesic [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f fbar : ProbSphereAlpha o α lam) :
    IsProbSphereGeodesic o α lam (probSphereBVPGeodesic o α hα lam f fbar) (Icc 0 1) := by
  let ξ := fbar.toSmoothFun - f.toSmoothFun
  let T₁ := probSphereLineTime o α lam f ξ 1
  obtain ⟨hode, _⟩ := isTauODE_probSphereLineTau o hα lam f ξ
  obtain ⟨hgeo, _, _⟩ := isProbSphereGeodesic_of_isTauODE o hα lam f ξ hode
  have h1_dom : (1 : ℝ) ∈ probSphereLineDomain f ξ :=
    Icc_zero_one_subset_probSphereLineDomain f fbar ⟨zero_le_one, le_rfl⟩
  have hT₁_img : T₁ ∈ probSphereLineImage o α lam f ξ :=
    (mem_probSphereLineImage o α lam f ξ T₁).mpr ⟨1, h1_dom, rfl⟩
  have hmap : ∀ t ∈ Icc (0 : ℝ) 1, T₁ * t ∈ probSphereLineImage o α lam f ξ := fun t ht ↦ by
    have hconv := (convex_probSphereLineImage o hα lam f ξ)
      (zero_mem_probSphereLineImage o α lam f ξ) hT₁_img (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa [smul_eq_mul, mul_comm] using hconv
  have hfun : probSphereBVPGeodesic o α hα lam f fbar =
      fun t ↦ probSphereProjCurve o α hα lam f ξ (probSphereLineTau o α lam f ξ) (T₁ * t) :=
    funext fun t ↦ by
      rw [probSphereBVPGeodesic_def, probSphereProjCurve_def, probSphereProjCurve_def]
  rw [hfun]
  exact isProbSphereGeodesic_comp_const_mul hgeo T₁ hmap

private lemma integralTopForm_rpow_ne_of_forall_lt [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : PositiveDensity o) [Nonempty M]
    {g₁ g₂ : C^∞⟮I, M; ℝ⟯} (hg₁ : ∀ x, 0 < g₁ x) (hg₂ : ∀ x, 0 < g₂ x)
    (hlt : ∀ x, g₁ x < g₂ x) {r : ℝ} (hr : r ≠ 0) :
    integralTopForm o (SmoothForm.funSMulₗ (smoothRpow g₁ hg₁ r) lam.toSmoothForm).1 ≠
      integralTopForm o (SmoothForm.funSMulₗ (smoothRpow g₂ hg₂ r) lam.toSmoothForm).1 := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have aux : ∀ {u v : C^∞⟮I, M; ℝ⟯} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x),
      (∀ x, u x ^ r < v x ^ r) →
      integralTopForm o (SmoothForm.funSMulₗ (smoothRpow u hu r) lam.toSmoothForm).1 <
        integralTopForm o (SmoothForm.funSMulₗ (smoothRpow v hv r) lam.toSmoothForm).1 := by
    intro u v hu hv hlt_p
    have hpos := integralTopForm_funSMulₗ_pos lam.isPositive
      (f := smoothRpow v hv r - smoothRpow u hu r)
      (fun x ↦ sub_nonneg.mpr (by simpa only [smoothRpow_apply] using (hlt_p x).le))
      (x₀ := x₀) (sub_pos.mpr (by simpa only [smoothRpow_apply] using hlt_p x₀))
    rw [integralTopForm_funSMulₗ_sub] at hpos; linarith
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · exact (aux hg₂ hg₁ fun x ↦ Real.rpow_lt_rpow_of_neg (hg₁ x) (hlt x) hr_neg).ne'
  · exact (aux hg₁ hg₂ fun x ↦ Real.rpow_lt_rpow (hg₁ x).le (hlt x) hr_pos).ne

/-- **Theorem 4.9 (BVP existence and uniqueness on $S_\alpha$).** -/
theorem existsUnique_probSphereGeodesic_bvp [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f fbar : ProbSphereAlpha o α lam) :
    ∃ γ : ℝ → ProbSphereAlpha o α lam,
      IsProbSphereGeodesic o α lam γ (Icc 0 1) ∧ γ 0 = f ∧ γ 1 = fbar ∧
      ∀ γ₁ : ℝ → ProbSphereAlpha o α lam,
        IsProbSphereGeodesic o α lam γ₁ (Icc 0 1) → γ₁ 0 = f → γ₁ 1 = fbar →
        ∀ t ∈ Icc 0 1, γ₁ t = γ t := by
  refine ⟨probSphereBVPGeodesic o α hα lam f fbar,
    isProbSphereGeodesic_probSphereBVPGeodesic o hα lam f fbar,
    probSphereBVPGeodesic_zero o α hα lam f fbar,
    probSphereBVPGeodesic_one o α hα lam f fbar, fun γ₁ hgeo h0 h1 ↦ ?_⟩
  obtain ⟨γ', γ'', hw⟩ := (isProbSphereGeodesic_def o α lam γ₁ (Icc 0 1)).mp hgeo
  have hw' := (isProbSphereGeodesicWith_def o α lam γ₁ γ' γ'' (Icc 0 1)).mp hw
  have hjets := (hasProbSphereCurveJetsOn_def γ₁ γ' γ'' (Icc 0 1)).mp hw'.1
  obtain ⟨A, B, A', B', hA0, hB0, hA_pos, hA_deriv, hB_deriv, hwr, hexp⟩ :=
    wronskian_expansion_Icc o hα lam hw le_rfl zero_le_one Subset.rfl
  have hB1_pos : 0 < B 1 := by
    have hτ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ B s / A s) ((A t ^ 2)⁻¹) (Icc 0 1) t := fun t ht ↦ by
      refine ((hB_deriv t ht).div (hA_deriv t ht) (hA_pos t ht).ne').congr_deriv ?_
      rw [show B' t * A t - B t * A' t = A t * B' t - A' t * B t by ring, hwr t ht]; ring
    have hmono : StrictMonoOn (fun s ↦ B s / A s) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun t ht ↦ (hτ_deriv t ht).continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd := (hτ_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
      rw [hd.deriv]
      exact inv_pos.mpr (sq_pos_of_pos (hA_pos t (Ioo_subset_Icc_self ht)))
    have hlt := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    dsimp only at hlt
    rw [hB0, hA0, zero_div] at hlt
    exact (div_pos_iff_of_pos_right (hA_pos 1 ⟨zero_le_one, le_rfl⟩)).mp hlt
  by_cases hff : f = fbar
  · subst hff
    have h1eq : f.toSmoothFun = A 1 • f.toSmoothFun + B 1 • γ' 0 := by
      simpa [h0, h1] using hexp 1 ⟨zero_le_one, le_rfl⟩
    have hA1 : A 1 = 1 := by
      have hint := congrArg (fun g : C^∞⟮I, M; ℝ⟯ ↦
        integralTopForm o (SmoothForm.funSMulₗ
          (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * g) lam.toSmoothForm).1) h1eq
      have hself : smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * f.toSmoothFun =
          smoothRpow f.toSmoothFun f.pos (2 / (1 - α)) := by
        ext x
        simp only [ContMDiffMap.coe_mul, Pi.mul_apply, smoothRpow_apply]
        nth_rw 2 [← Real.rpow_one (f.toSmoothFun x)]
        rw [← Real.rpow_add (f.pos x)]
        congr 1; have hne := one_sub_ne'' hα; field_simp; ring
      have htan0 : integralTopForm o (SmoothForm.funSMulₗ
          (smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * γ' 0) lam.toSmoothForm).1 = 0 := by
        simpa [h0] using (isProbSphereTangent_iff o α lam (γ₁ 0) (γ' 0)).mp
          (hw'.2.1 0 ⟨le_rfl, zero_le_one⟩)
      rw [mul_add, integralTopForm_funSMulₗ_add, mul_smul_comm, mul_smul_comm,
        integralTopForm_funSMulₗ_smul, integralTopForm_funSMulₗ_smul, hself, f.integral_rpow,
        htan0, mul_zero, add_zero, mul_comm] at hint
      have hne := (Real.rpow_pos_of_pos (two_div_abs_pos''' hα) (2 / (1 - α))).ne'
      exact (mul_eq_left₀ hne).mp hint.symm
    have hγ'0_zero : γ' 0 = 0 := by
      rw [hA1, one_smul] at h1eq
      have hsmul : B 1 • γ' 0 = 0 := by simpa using (congrArg (· - f.toSmoothFun) h1eq).symm
      exact (smul_eq_zero.mp hsmul).resolve_left hB1_pos.ne'
    have hivp := eq_of_isProbSphereGeodesic_ivp o hα lam f 0 (convex_Icc 0 1)
      ⟨le_rfl, zero_le_one⟩ hgeo h0 (hγ'0_zero ▸ hjets.1 0 ⟨le_rfl, zero_le_one⟩)
    intro t ht
    rw [hivp.2 t ht, probSphereBVPGeodesic_def, sub_self]
    apply ProbSphereAlpha.ext
    rw [probSphereProjCurve_def, probSphereProjCurve_def]
    have hmem1 := (probSphereLineTau_mem o α lam f 0 (hivp.1 ht)).1
    have h1_dom : (1 : ℝ) ∈ probSphereLineDomain f 0 :=
      (mem_probSphereLineDomain f 0 1).mpr fun x ↦ by simpa using f.pos x
    have hT₁_img : probSphereLineTime o α lam f 0 1 * t ∈ probSphereLineImage o α lam f 0 := by
      have hconv := (convex_probSphereLineImage o hα lam f 0)
        (zero_mem_probSphereLineImage o α lam f 0)
        ((mem_probSphereLineImage o α lam f 0 _).mpr ⟨1, h1_dom, rfl⟩)
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
      simpa [smul_eq_mul, mul_comm] using hconv
    have hmem2 := (probSphereLineTau_mem o α lam f 0 hT₁_img).1
    have hcf : ∀ s ∈ probSphereLineDomain f 0, probSphereProjFactor o α lam f 0 s = 1 := by
      intro s hs
      refine probSphereProjFactor_eq_one_of_integral o hα lam f 0 hs ?_
      rw [probSphereLineNormPow_of_mem o α lam f 0 hs]
      convert f.integral_rpow using 3
      ext x; simp [smoothRpow_apply]
    rw [probSphereProj_toSmoothFun_of_mem o hα lam f 0 hmem1,
      probSphereProj_toSmoothFun_of_mem o hα lam f 0 hmem2, hcf _ hmem1, hcf _ hmem2]
    simp
  · let ξ := fbar.toSmoothFun - f.toSmoothFun
    let a : ℝ → ℝ := fun t ↦ A t + (B t / B 1) * (1 - A 1)
    let b : ℝ → ℝ := fun t ↦ B t / B 1
    let a' : ℝ → ℝ := fun t ↦ A' t + (B' t / B 1) * (1 - A 1)
    let b' : ℝ → ℝ := fun t ↦ B' t / B 1
    have h1eq : fbar.toSmoothFun = A 1 • f.toSmoothFun + B 1 • γ' 0 := by
      simpa [h0, h1] using hexp 1 ⟨zero_le_one, le_rfl⟩
    have hγ'0_eq : γ' 0 = (B 1)⁻¹ • (ξ + (1 - A 1) • f.toSmoothFun) := by
      ext x
      have hx := congrArg (fun g : C^∞⟮I, M; ℝ⟯ ↦ g x) h1eq
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_sub,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ξ] at hx ⊢
      field_simp [hB1_pos.ne']; linarith
    have hγ_eq : ∀ t ∈ Icc (0 : ℝ) 1, (γ₁ t).toSmoothFun = a t • f.toSmoothFun + b t • ξ := by
      intro t ht
      rw [hexp t ht, h0, hγ'0_eq]; ext x
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, a, b]
      field_simp [hB1_pos.ne']; ring
    have ha0 : a 0 = 1 := by simp [a, hA0, hB0]
    have hb0 : b 0 = 0 := by simp [b, hB0]
    have ha1 : a 1 = 1 := by simp [a, div_self hB1_pos.ne']
    have hb1 : b 1 = 1 := by simp [b, div_self hB1_pos.ne']
    have ha_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (a' t) (Icc 0 1) t := fun t ht ↦
      (hA_deriv t ht).add (((hB_deriv t ht).div_const (B 1)).mul_const (1 - A 1))
    have hb_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt b (b' t) (Icc 0 1) t := fun t ht ↦
      (hB_deriv t ht).div_const (B 1)
    have hwr_ab : ∀ t ∈ Icc (0 : ℝ) 1, a t * b' t - a' t * b t = (B 1)⁻¹ := fun t ht ↦ by
      dsimp only [a, b, a', b']
      rw [show (A t + B t / B 1 * (1 - A 1)) * (B' t / B 1) -
          (A' t + B' t / B 1 * (1 - A 1)) * (B t / B 1) =
          (A t * B' t - A' t * B t) / B 1 by ring, hwr t ht, one_div]
    have ha_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < a t := by
      intro t ht; by_contra hle; push Not at hle
      have ha_cont : ContinuousOn a (Icc 0 1) := fun s hs ↦ (ha_deriv s hs).continuousWithinAt
      obtain ⟨t₀, ht₀, hat₀⟩ := intermediate_value_Icc' ht.1
        (ha_cont.mono (Icc_subset_Icc le_rfl ht.2)) ⟨hle, by linarith [ha0]⟩
      have hγt₀ : (γ₁ t₀).toSmoothFun = b t₀ • ξ := by
        rw [hγ_eq t₀ (Icc_subset_Icc le_rfl ht.2 ht₀), hat₀, zero_smul, zero_add]
      have : Nonempty M := nonempty_of_probSphereAlpha'' hα f
      obtain ⟨x₀⟩ := ‹Nonempty M›
      have hsign_fun : ∀ x : M, 0 < b t₀ * (fbar.toSmoothFun x - f.toSmoothFun x) := fun x ↦ by
        have h := (γ₁ t₀).pos x; rw [hγt₀] at h; simpa [ξ] using h
      have hint_eq := f.integral_rpow.trans fbar.integral_rpow.symm
      have hrne : (2 : ℝ) / (1 - α) ≠ 0 := div_ne_zero two_ne_zero (one_sub_ne'' hα)
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul (hsign_fun x₀).ne') with hb_neg | hb_pos
      · exact (integralTopForm_rpow_ne_of_forall_lt o lam fbar.pos f.pos
          (fun x ↦ sub_neg.mp (neg_of_mul_pos_right (hsign_fun x) hb_neg.le)) hrne) hint_eq.symm
      · exact (integralTopForm_rpow_ne_of_forall_lt o lam f.pos fbar.pos
          (fun x ↦ sub_pos.mp (pos_of_mul_pos_right (hsign_fun x) hb_pos.le)) hrne) hint_eq
    have hres := eq_probSphereProj_of_affine_wronskian o hα lam f ξ le_rfl zero_le_one ha0 hb0
      ha_pos ha_deriv hb_deriv hwr_ab hγ_eq
    have hT1 : (B 1)⁻¹ = probSphereLineTime o α lam f ξ 1 := by
      have h1_res := (hres 1 ⟨zero_le_one, le_rfl⟩).2.1
      rw [hb1, ha1, div_one, mul_one] at h1_res; exact h1_res.symm
    intro t ht
    have ht_res := (hres t ht).2.2.2
    rw [hT1] at ht_res
    rw [probSphereBVPGeodesic_def, probSphereProjCurve_def]
    rwa [probSphereProjCurve_def] at ht_res

end Theorem49UniquenessAndBVP

section Corollary410

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

private lemma hasSmoothFormDerivAt_of_probPhiAlphaInv_curve [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (μ₀ : ProbabilityDensity o) (a : SmoothForm I M ℝ k)
    {γ : ℝ → ProbSphereAlpha o α lam}
    (hγ0 : γ 0 = probPhiAlphaEquiv o α hα lam μ₀)
    (hγ'0 : HasProbSphereCurveDerivAt (fun t ↦ (γ t).toSmoothFun)
      (probPhiAlphaDeriv o α lam μ₀.toPositiveDensity a) 0) :
    HasSmoothFormDerivAt
      (fun t ↦ ((probPhiAlphaEquiv o α hα lam).symm (γ t)).toSmoothForm) a 0 := by
  rw [hasSmoothFormDerivAt_iff_smoothTopFormRatio o lam _ a 0]
  intro x
  have hcurve : (fun t ↦
      smoothTopFormRatio o ((probPhiAlphaEquiv o α hα lam).symm (γ t)).toSmoothForm lam x) =
      fun t ↦ ((|1 - α| / 2) * (γ t).toSmoothFun x) ^ (2 / (1 - α)) := by
    funext t
    rw [probPhiAlphaEquiv_symm_apply, smoothTopFormRatio_probPhiAlphaInv_apply]
  rw [hcurve]
  have hpos : 0 < (|1 - α| / 2) * (γ 0).toSmoothFun x :=
    mul_pos (abs_div_two_pos''' hα) ((γ 0).pos x)
  have hinner : HasDerivAt (fun t ↦ (|1 - α| / 2) * (γ t).toSmoothFun x)
      ((|1 - α| / 2) * probPhiAlphaDeriv o α lam μ₀.toPositiveDensity a x) 0 :=
    ((hasProbSphereCurveDerivAt_def _ _ _).mp hγ'0 x).const_mul (|1 - α| / 2)
  refine (HasDerivAt.rpow_const (p := 2 / (1 - α)) hinner (Or.inl hpos.ne')).congr_deriv ?_
  have h0eq : (|1 - α| / 2) * (γ 0).toSmoothFun x =
      (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ ((1 - α) / 2) := by
    rw [hγ0, probPhiAlphaEquiv_toSmoothFun, probPhiAlpha_apply]
    have hne := (abs_one_sub_pos''' hα).ne'; field_simp
  have hr₀ := smoothTopFormRatio_pos o μ₀.toPositiveDensity lam x
  have hsign_prod : (2 / (1 - α)) * (|1 - α| / 2) * Real.sign (1 - α) = 1 := by
    rcases lt_or_gt_of_ne (one_sub_ne'' hα) with hlt | hgt
    · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; field_simp [hlt.ne]
    · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; field_simp [hgt.ne']
  have hrpow_id : (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ ((1 + α) / 2) *
      (smoothTopFormRatio o μ₀.toSmoothForm lam x) ^ (-(1 + α) / 2) = 1 := by
    rw [← Real.rpow_add hr₀, show (1 + α) / 2 + -(1 + α) / 2 = 0 by ring, Real.rpow_zero]
  rw [h0eq, show 2 / (1 - α) - 1 = (1 + α) / (1 - α) by have := one_sub_ne'' hα; field_simp; ring,
    ← Real.rpow_mul hr₀.le,
    show (1 - α) / 2 * ((1 + α) / (1 - α)) = (1 + α) / 2 by have := one_sub_ne'' hα; field_simp,
    probPhiAlphaDeriv_apply]
  calc |1 - α| / 2 * (Real.sign (1 - α) *
          (smoothTopFormRatio o μ₀.toSmoothForm lam x ^ (-(1 + α) / 2) *
            smoothTopFormRatio o a lam x)) *
        (2 / (1 - α)) * smoothTopFormRatio o μ₀.toSmoothForm lam x ^ ((1 + α) / 2)
    _ = ((2 / (1 - α)) * (|1 - α| / 2) * Real.sign (1 - α)) *
          (smoothTopFormRatio o μ₀.toSmoothForm lam x ^ ((1 + α) / 2) *
            smoothTopFormRatio o μ₀.toSmoothForm lam x ^ (-(1 + α) / 2)) *
          smoothTopFormRatio o a lam x := by ring
    _ = smoothTopFormRatio o a lam x := by rw [hsign_prod, hrpow_id, one_mul, one_mul]

/-- Explicit projected-line $\overline{\nabla}^{(\alpha)}$-geodesic on $\mathrm{Prob}(M)$ for
$\alpha \neq 1$, obtained by pulling back `probSphereProjCurve` via $\Phi_\alpha^{-1}$. -/
def probAlphaProjGeodesic [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (μ₀ : ProbabilityDensity o) (a : SmoothForm I M ℝ k)
    (t : ℝ) : ProbabilityDensity o :=
  (probPhiAlphaEquiv o α hα lam).symm
    (probSphereProjCurve o α hα lam (probPhiAlphaEquiv o α hα lam μ₀)
      (probPhiAlphaDeriv o α lam μ₀.toPositiveDensity a)
      (probSphereLineTau o α lam (probPhiAlphaEquiv o α hα lam μ₀)
        (probPhiAlphaDeriv o α lam μ₀.toPositiveDensity a))
      t)

theorem probAlphaProjGeodesic_def [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (μ₀ : ProbabilityDensity o) (a : SmoothForm I M ℝ k)
    (t : ℝ) :
    probAlphaProjGeodesic o α hα lam μ₀ a t =
      (probPhiAlphaEquiv o α hα lam).symm
        (probSphereProjCurve o α hα lam (probPhiAlphaEquiv o α hα lam μ₀)
          (probPhiAlphaDeriv o α lam μ₀.toPositiveDensity a)
          (probSphereLineTau o α lam (probPhiAlphaEquiv o α hα lam μ₀)
            (probPhiAlphaDeriv o α lam μ₀.toPositiveDensity a))
          t) := (rfl)

@[simp, grind =]
theorem probAlphaProjGeodesic_zero [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (α : ℝ) (hα : α ≠ 1)
    (lam : PositiveDensity o) (μ₀ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) :
    probAlphaProjGeodesic o α hα lam μ₀ a 0 = μ₀ := by
  rw [probAlphaProjGeodesic_def, probSphereProjCurve_def, probSphereLineTau_zero o hα,
    probSphereProj_zero o hα]
  exact (probPhiAlphaEquiv o α hα lam).left_inv μ₀

/-- **Corollary 4.10 (Geodesic existence on $\mathrm{Prob}(M)$ for $\alpha \neq 1$).** -/
theorem isProbAlphaGeodesic_probAlphaProjGeodesic [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (μ₀ : ProbabilityDensity o) (a : SmoothForm I M ℝ k)
    (ha : IsProbTangent o a) :
    let f := probPhiAlphaEquiv o α hα lam μ₀
    let ξ₀ := probPhiAlphaDeriv o α lam μ₀.toPositiveDensity a
    let J := probSphereLineImage o α lam f ξ₀
    IsProbAlphaGeodesic o α (probAlphaProjGeodesic o α hα lam μ₀ a) J ∧
      probAlphaProjGeodesic o α hα lam μ₀ a 0 = μ₀ ∧
      HasSmoothFormDerivAt
        (fun t ↦ (probAlphaProjGeodesic o α hα lam μ₀ a t).toSmoothForm) a 0 := by
  intro f ξ₀ J
  obtain ⟨hode, _⟩ := isTauODE_probSphereLineTau o hα lam f ξ₀
  obtain ⟨hgeo, hγ0, hγ'0⟩ := isProbSphereGeodesic_of_isTauODE o hα lam f ξ₀ hode
  have hξ₀ : IsProbSphereTangent o α lam f ξ₀ :=
    (isProbSphereTangent_probPhiAlphaDeriv_iff o hα lam μ₀ a).mpr ha
  rw [(probRadialProj_eq_self_iff o hα lam f ξ₀).mpr hξ₀] at hγ'0
  have hJ_open : IsOpen J := isOpen_probSphereLineImage o hα lam f ξ₀
  have h0J : (0 : ℝ) ∈ J := zero_mem_probSphereLineImage o α lam f ξ₀
  have hJ_nontriv : J.Nontrivial := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    refine ⟨0, h0J, δ / 2, hball (Metric.mem_ball.mpr ?_), (half_pos hδ).ne⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hcomp : (fun t ↦ probPhiAlphaEquiv o α hα lam (probAlphaProjGeodesic o α hα lam μ₀ a t)) =
      probSphereProjCurve o α hα lam f ξ₀ (probSphereLineTau o α lam f ξ₀) := by
    funext t
    rw [probAlphaProjGeodesic_def]
    exact (probPhiAlphaEquiv o α hα lam).apply_symm_apply _
  refine ⟨?_, probAlphaProjGeodesic_zero o α hα lam μ₀ a, ?_⟩
  · rw [isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex o hα lam
      (convex_probSphereLineImage o hα lam f ξ₀) hJ_nontriv, hcomp]
    exact hgeo
  · exact hasSmoothFormDerivAt_of_probPhiAlphaInv_curve o hα lam μ₀ a hγ0 hγ'0

/-- **Corollary 4.10 (IVP existence and uniqueness on $\mathrm{Prob}(M)$ for $\alpha \neq 1$).** -/
theorem existsUnique_probAlphaGeodesic_ne_one_ivp [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (μ₀ : ProbabilityDensity o) (a : SmoothForm I M ℝ k) (ha : IsProbTangent o a) :
    ∃ (J : Set ℝ) (μ : ℝ → ProbabilityDensity o),
      IsOpen J ∧ Convex ℝ J ∧ (0 : ℝ) ∈ J ∧
      IsProbAlphaGeodesic o α μ J ∧ μ 0 = μ₀ ∧
      HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0 ∧
      ∀ (S : Set ℝ) (μ₁ : ℝ → ProbabilityDensity o),
        Convex ℝ S → (0 : ℝ) ∈ S → IsProbAlphaGeodesic o α μ₁ S → μ₁ 0 = μ₀ →
        HasSmoothFormDerivAt (fun t ↦ (μ₁ t).toSmoothForm) a 0 →
        S ⊆ J ∧ ∀ t ∈ S, μ₁ t = μ t := by
  let lam := μ₀.toPositiveDensity
  let f := probPhiAlphaEquiv o α hα lam μ₀
  let ξ₀ := probPhiAlphaDeriv o α lam lam a
  let J := probSphereLineImage o α lam f ξ₀
  obtain ⟨hgeo, hμ0, hμ'0⟩ := isProbAlphaGeodesic_probAlphaProjGeodesic o hα lam μ₀ a ha
  refine ⟨J, probAlphaProjGeodesic o α hα lam μ₀ a,
    isOpen_probSphereLineImage o hα lam f ξ₀, convex_probSphereLineImage o hα lam f ξ₀,
    zero_mem_probSphereLineImage o α lam f ξ₀, hgeo, hμ0, hμ'0, ?_⟩
  intro S μ₁ hS h0S hgeo₁ h10 h1'0
  rcases S.subsingleton_or_nontrivial with hsub | hSn
  · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hsub ht h0S]; exact zero_mem_probSphereLineImage o α lam f ξ₀
    · rw [hsub ht h0S, h10, hμ0]
  · have hgeo_sph := (isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex o hα lam hS hSn).mp
      hgeo₁
    have hderiv_sph : HasProbSphereCurveDerivAt
        (fun t ↦ (probPhiAlphaEquiv o α hα lam (μ₁ t)).toSmoothFun) ξ₀ 0 := by
      rw [hasProbSphereCurveDerivAt_def]
      intro x
      simp_rw [probPhiAlphaEquiv_toSmoothFun]
      have hd := hasDerivAt_probPhiAlpha_comp o hα lam h1'0 x
      simpa [h10, ξ₀, lam] using hd
    obtain ⟨hSJ, heq_sph⟩ := eq_of_isProbSphereGeodesic_ivp o hα lam f ξ₀ hS h0S hgeo_sph
      (by simp [h10, f]) hderiv_sph
    refine ⟨hSJ, fun t ht ↦ ?_⟩
    have heq := congrArg (probPhiAlphaEquiv o α hα lam).symm (heq_sph t ht)
    simpa [probAlphaProjGeodesic_def, f, ξ₀, lam] using heq

/-- **Corollary 4.10 (Unique geodesic convexity of
$(\mathrm{Prob}(M), \overline{\nabla}^{(\alpha)})$ for $\alpha \neq 1$).** -/
theorem existsUnique_probAlphaGeodesic_ne_one_bvp [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (μ₀ μ₁ : ProbabilityDensity o) :
    ∃ μ : ℝ → ProbabilityDensity o,
      IsProbAlphaGeodesic o α μ (Icc 0 1) ∧ μ 0 = μ₀ ∧ μ 1 = μ₁ ∧
      ∀ ν : ℝ → ProbabilityDensity o,
        IsProbAlphaGeodesic o α ν (Icc 0 1) → ν 0 = μ₀ → ν 1 = μ₁ →
        ∀ t ∈ Icc 0 1, ν t = μ t := by
  let lam := μ₀.toPositiveDensity
  let f := probPhiAlphaEquiv o α hα lam μ₀
  let fbar := probPhiAlphaEquiv o α hα lam μ₁
  obtain ⟨γ, hγ_geo, hγ0, hγ1, hγ_uniq⟩ := existsUnique_probSphereGeodesic_bvp o hα lam f fbar
  have hIcc_nt : (Icc (0 : ℝ) 1).Nontrivial :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩
  let μ : ℝ → ProbabilityDensity o := fun t ↦ (probPhiAlphaEquiv o α hα lam).symm (γ t)
  have hcomp : (fun t ↦ probPhiAlphaEquiv o α hα lam (μ t)) = γ :=
    funext fun t ↦ (probPhiAlphaEquiv o α hα lam).apply_symm_apply (γ t)
  refine ⟨μ, ?_, ?_, ?_, fun ν hν_geo hν0 hν1 t ht ↦ ?_⟩
  · rw [isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex o hα lam (convex_Icc 0 1) hIcc_nt,
      hcomp]
    exact hγ_geo
  · dsimp only [μ]; rw [hγ0]; exact (probPhiAlphaEquiv o α hα lam).left_inv μ₀
  · dsimp only [μ]; rw [hγ1]; exact (probPhiAlphaEquiv o α hα lam).left_inv μ₁
  · have hν_sph := (isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex o hα lam
      (convex_Icc 0 1) hIcc_nt).mp hν_geo
    have heq := hγ_uniq (fun s ↦ probPhiAlphaEquiv o α hα lam (ν s)) hν_sph
      (by simp [hν0, f]) (by simp [hν1, fbar]) t ht
    have heq' := congrArg (probPhiAlphaEquiv o α hα lam).symm heq
    simpa [μ] using heq'

end Corollary410

section Remark411

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma coe_const' (c : ℝ) (x : M) : (ContMDiffMap.const (I := I) c : C^∞⟮I, M; ℝ⟯) x = c :=
  rfl

private lemma funSMulₗ_const_integral
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (lam : ProbabilityDensity o) (c : ℝ) :
    integralTopForm o
      (SmoothForm.funSMulₗ (ContMDiffMap.const (I := I) c : C^∞⟮I, M; ℝ⟯)
        lam.toSmoothForm).1 = c := by
  have h1 : SmoothForm.funSMulₗ (ContMDiffMap.const (I := I) c : C^∞⟮I, M; ℝ⟯)
      lam.toSmoothForm = c • lam.toSmoothForm := by
    ext x v; rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply]; rfl
  rw [h1, SmoothForm.smul_toRoughForm, integralTopForm_smul, lam.integral_eq_one, mul_one]

/-- **Remark 4.11 (Alternative $\tau$-ODE).** Away from $t$ with $\tau(t) = 0$,
$$\ddot{\tau}(t) = 2\left(1 -
\frac{\int_M (f + \tau(t)\xi)^{\frac{1+\alpha}{1-\alpha}} f\,\lambda}
{\int_M (f + \tau(t)\xi)^{\frac{2}{1-\alpha}}\,\lambda}\right)
\frac{\dot{\tau}(t)^2}{\tau(t)}.$$ -/
theorem tauODE_alt [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : PositiveDensity o) (f : ProbSphereAlpha o α lam) (ξ : C^∞⟮I, M; ℝ⟯)
    {τ : ℝ → ℝ} {J : Set ℝ} (hτ : IsTauODE o α lam f ξ τ J)
    {t : ℝ} (ht : t ∈ J) (hτt : τ t ≠ 0)
    (hpos : ∀ x, 0 < (f.toSmoothFun + τ t • ξ) x) :
    deriv (deriv τ) t =
      2 * (1 -
        integralTopForm o (SmoothForm.funSMulₗ
          (smoothRpow (f.toSmoothFun + τ t • ξ) hpos ((1 + α) / (1 - α)) * f.toSmoothFun)
          lam.toSmoothForm).1 /
        integralTopForm o (SmoothForm.funSMulₗ
          (smoothRpow (f.toSmoothFun + τ t • ξ) hpos (2 / (1 - α)))
          lam.toSmoothForm).1) *
        ((deriv τ t) ^ 2 / τ t) := by
  obtain ⟨_, _, _, _, hdom, hode⟩ := (isTauODE_iff_probSphereLine o α lam f ξ τ J).mp hτ
  have hode_t := hode t ht
  rw [probSphereLineCross_of_mem o α lam f ξ (hdom t ht),
    probSphereLineNormPow_of_mem o α lam f ξ (hdom t ht)] at hode_t
  let g := f.toSmoothFun + τ t • ξ
  let gp := smoothRpow g hpos ((1 + α) / (1 - α))
  have hsplit : smoothRpow g hpos (2 / (1 - α)) = gp * f.toSmoothFun + τ t • (gp * ξ) := by
    ext x
    have hxg : 0 < g x := hpos x
    simp only [smoothRpow_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_smul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gp]
    rw [show 2 / (1 - α) = (1 + α) / (1 - α) + 1 by have hne := one_sub_ne'' hα; field_simp; ring,
      Real.rpow_add hxg, Real.rpow_one]
    simp only [g, ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hint_congr1 :
      integralTopForm o (SmoothForm.funSMulₗ (smoothRpow g
        (fun x ↦ by simpa [g] using (mem_probSphereLineDomain f ξ (τ t)).mp (hdom t ht) x)
        (2 / (1 - α))) lam.toSmoothForm).1 =
      integralTopForm o (SmoothForm.funSMulₗ (smoothRpow g hpos (2 / (1 - α)))
        lam.toSmoothForm).1 :=
    integralTopForm_funSMulₗ_congr o _ fun x ↦ by simp [smoothRpow_apply]
  have hint_congr2 :
      integralTopForm o (SmoothForm.funSMulₗ (smoothRpow g
        (fun x ↦ by simpa [g] using (mem_probSphereLineDomain f ξ (τ t)).mp (hdom t ht) x)
        ((1 + α) / (1 - α)) * ξ) lam.toSmoothForm).1 =
      integralTopForm o (SmoothForm.funSMulₗ (gp * ξ) lam.toSmoothForm).1 :=
    integralTopForm_funSMulₗ_congr o _ fun x ↦ by simp [gp, smoothRpow_apply]
  have hint_split :
      integralTopForm o (SmoothForm.funSMulₗ (smoothRpow g hpos (2 / (1 - α)))
        lam.toSmoothForm).1 =
      integralTopForm o (SmoothForm.funSMulₗ (gp * f.toSmoothFun) lam.toSmoothForm).1 +
        τ t * integralTopForm o (SmoothForm.funSMulₗ (gp * ξ) lam.toSmoothForm).1 := by
    rw [hsplit, integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_smul]
  have hN_pos : 0 < integralTopForm o
      (SmoothForm.funSMulₗ (smoothRpow g hpos (2 / (1 - α))) lam.toSmoothForm).1 := by
    have : Nonempty M := nonempty_of_probSphereAlpha'' hα f
    obtain ⟨x₀⟩ := ‹Nonempty M›
    exact integralTopForm_funSMulₗ_pos lam.isPositive
      (fun x ↦ (smoothRpow_pos g hpos (2 / (1 - α)) x).le)
      (x₀ := x₀) (smoothRpow_pos g hpos (2 / (1 - α)) x₀)
  rw [hint_congr1, hint_congr2, hint_split] at hode_t
  rw [hode_t, hint_split]
  set I₁ := integralTopForm o (SmoothForm.funSMulₗ (gp * f.toSmoothFun) lam.toSmoothForm).1
  set I₂ := integralTopForm o (SmoothForm.funSMulₗ (gp * ξ) lam.toSmoothForm).1
  have hN_ne : I₁ + τ t * I₂ ≠ 0 := by rw [← hint_split]; exact hN_pos.ne'
  have hsub : 1 - I₁ / (I₁ + τ t * I₂) = τ t * I₂ / (I₁ + τ t * I₂) := by
    field_simp [hN_ne]; ring
  change 2 * (I₂ / (I₁ + τ t * I₂)) * deriv τ t ^ 2 =
    2 * (1 - I₁ / (I₁ + τ t * I₂)) * (deriv τ t ^ 2 / τ t)
  rw [hsub]; field_simp [hτt]

/-- **Remark 4.11 (Corrected Hölder lower bound on $\ddot{\tau}$, eq. (991)).** -/
theorem tauODE_holder_lower_bound [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam : ProbabilityDensity o) (f : ProbSphereAlpha o α lam.toPositiveDensity)
    (hf : f.toSmoothFun = ContMDiffMap.const (2 / |1 - α|))
    (ξ : C^∞⟮I, M; ℝ⟯) {τ : ℝ → ℝ} {J : Set ℝ}
    (hτ : IsTauODE o α lam.toPositiveDensity f ξ τ J)
    {t : ℝ} (ht : t ∈ J) (hτt : 0 < τ t)
    (hpos : ∀ x, 0 < (f.toSmoothFun + τ t • ξ) x) :
    2 * (1 - (2 / |1 - α|) /
        (integralTopForm o (SmoothForm.funSMulₗ
          (smoothRpow (f.toSmoothFun + τ t • ξ) hpos (2 / (1 - α)))
          lam.toSmoothForm).1) ^ ((1 - α) / 2)) *
        ((deriv τ t) ^ 2 / τ t) ≤
      deriv (deriv τ) t := by
  have hα_ne : α ≠ 1 := hα.2.ne
  rw [tauODE_alt o hα_ne lam.toPositiveDensity f ξ hτ ht hτt.ne' hpos]
  let g := f.toSmoothFun + τ t • ξ
  let N := integralTopForm o
    (SmoothForm.funSMulₗ (smoothRpow g hpos (2 / (1 - α))) lam.toSmoothForm).1
  let A := integralTopForm o
    (SmoothForm.funSMulₗ (smoothRpow g hpos ((1 + α) / (1 - α))) lam.toSmoothForm).1
  have : Nonempty M := nonempty_of_probabilityDensity' lam
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hN_pos : 0 < N := integralTopForm_funSMulₗ_pos lam.isPositive
    (fun x ↦ (smoothRpow_pos g hpos (2 / (1 - α)) x).le)
    (x₀ := x₀) (smoothRpow_pos g hpos (2 / (1 - α)) x₀)
  have hw1 : 0 < (1 + α) / 2 := div_pos (by linarith [hα.1]) two_pos
  have hw2 : 0 < (1 - α) / 2 := div_pos (by linarith [hα.2]) two_pos
  let H : C^∞⟮I, M; ℝ⟯ :=
    (((1 + α) / 2) * N⁻¹) • smoothRpow g hpos (2 / (1 - α)) +
      ContMDiffMap.const ((1 - α) / 2) -
      (N ^ (-((1 + α) / 2))) • smoothRpow g hpos ((1 + α) / (1 - α))
  have hH_nn : ∀ x : M, 0 ≤ H x := fun x ↦ by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
      (div_nonneg (smoothRpow_pos g hpos (2 / (1 - α)) x).le hN_pos.le) zero_le_one (by ring)
    have hgx := hpos x
    have hlhs : ((smoothRpow g hpos (2 / (1 - α)) x) / N) ^ ((1 + α) / 2) *
        (1 : ℝ) ^ ((1 - α) / 2) =
        N ^ (-((1 + α) / 2)) * smoothRpow g hpos ((1 + α) / (1 - α)) x := by
      rw [Real.one_rpow, mul_one, smoothRpow_apply, smoothRpow_apply,
        Real.div_rpow (Real.rpow_pos_of_pos hgx _).le hN_pos.le,
        ← Real.rpow_mul hgx.le, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, mul_comm]
      congr 2; have hne := one_sub_ne'' hα_ne; field_simp
    have hdiv : smoothRpow g hpos (2 / (1 - α)) x / N =
        N⁻¹ * smoothRpow g hpos (2 / (1 - α)) x := by rw [div_eq_mul_inv, mul_comm]
    rw [hlhs, hdiv, ← mul_assoc, mul_one] at hgm
    simp only [H, ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coe_const']
    linarith [hgm]
  have hint_H := integralTopForm_funSMulₗ_nonneg lam.isPositive hH_nn
  rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_smul,
    integralTopForm_funSMulₗ_smul, funSMulₗ_const_integral] at hint_H
  change 0 ≤ ((1 + α) / 2 * N⁻¹) * N + (1 - α) / 2 - N ^ (-((1 + α) / 2)) * A at hint_H
  rw [mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one,
    show (1 + α) / 2 + (1 - α) / 2 = (1 : ℝ) by ring] at hint_H
  have hA_le : A ≤ N ^ ((1 + α) / 2) := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith : N ^ (-((1 + α) / 2)) * A ≤ 1)
      (Real.rpow_pos_of_pos hN_pos ((1 + α) / 2)).le
    rwa [← mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, one_mul, mul_one]
      at h2
  have hA_div_le : A / N ≤ (N ^ ((1 - α) / 2))⁻¹ := by
    refine (div_le_div_of_nonneg_right hA_le hN_pos.le).trans_eq ?_
    rw [← Real.rpow_neg hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]
    congr 1; ring
  have hf_int : integralTopForm o (SmoothForm.funSMulₗ
      (smoothRpow g hpos ((1 + α) / (1 - α)) * f.toSmoothFun) lam.toSmoothForm).1 =
      (2 / |1 - α|) * A := by
    have hfun : smoothRpow g hpos ((1 + α) / (1 - α)) * f.toSmoothFun =
        (2 / |1 - α|) • smoothRpow g hpos ((1 + α) / (1 - α)) := by
      ext x; simp [hf, coe_const', mul_comm]
    rw [hfun, integralTopForm_funSMulₗ_smul]
  rw [hf_int]
  have hsub_le : 1 - (2 / |1 - α|) / N ^ ((1 - α) / 2) ≤ 1 - ((2 / |1 - α|) * A) / N := by
    rw [div_eq_mul_inv (2 / |1 - α|), mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hA_div_le (two_div_abs_pos''' hα_ne).le]
  calc 2 * (1 - (2 / |1 - α|) / N ^ ((1 - α) / 2)) * (deriv τ t ^ 2 / τ t)
    _ = (1 - (2 / |1 - α|) / N ^ ((1 - α) / 2)) * (2 * (deriv τ t ^ 2 / τ t)) := by ring
    _ ≤ (1 - ((2 / |1 - α|) * A) / N) * (2 * (deriv τ t ^ 2 / τ t)) :=
        mul_le_mul_of_nonneg_right hsub_le (mul_nonneg two_pos.le (div_nonneg (sq_nonneg _) hτt.le))
    _ = 2 * (1 - (2 / |1 - α|) * A / N) * (deriv τ t ^ 2 / τ t) := by ring

private lemma rpow_strict_young {u w : ℝ} (hu : 0 < u) (hne : u ≠ 1) (hw0 : 0 < w) (hw1 : w < 1) :
    u ^ w < w * u + (1 - w) := by
  let φ : ℝ → ℝ := fun x ↦ w * x + (1 - w) - x ^ w
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ (w - w * x ^ (w - 1)) x := fun x hx ↦ by
    refine (((hasDerivAt_id x).const_mul w).add (hasDerivAt_const x (1 - w))).sub
      (HasDerivAt.rpow_const (hasDerivAt_id x) (Or.inl hx.ne')) |>.congr_deriv ?_
    simp [mul_one]
  have hcont : ContinuousOn φ (Ioi 0) := fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt
  have hφ1 : φ 1 = 0 := by simp [φ]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ w - w * x ^ (w - 1)) hlt
      (hcont.mono fun x hx ↦ lt_of_lt_of_le hu hx.1)
      fun x hx ↦ hder x (lt_of_lt_of_le hu hx.1.le)
    have hc1 : 1 < c ^ (w - 1) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg
      (lt_of_lt_of_le hu hc.1.le) hc.2 (sub_neg.mpr hw1)
    have hneg : (φ 1 - φ u) / (1 - u) < 0 := by rw [← hslope]; nlinarith
    rw [hφ1, zero_sub, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hneg
    linarith [show φ u = w * u + (1 - w) - u ^ w from rfl]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ w - w * x ^ (w - 1)) hgt
      (hcont.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1)
      fun x hx ↦ hder x (lt_of_lt_of_le zero_lt_one hx.1.le)
    have hc1 : c ^ (w - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hc.1 (sub_neg.mpr hw1)
    have hpos : 0 < (φ u - φ 1) / (u - 1) := by rw [← hslope]; nlinarith
    rw [hφ1, sub_zero, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hpos
    linarith [show φ u = w * u + (1 - w) - u ^ w from rfl]

private lemma integralTopForm_funSMulₗ_eq_zero_of_const [NeZero k]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ≠ 1)
    (lam : ProbabilityDensity o) (f : ProbSphereAlpha o α lam.toPositiveDensity)
    (hf : f.toSmoothFun = ContMDiffMap.const (2 / |1 - α|)) {ξ : C^∞⟮I, M; ℝ⟯}
    (hξ : IsProbSphereTangent o α lam.toPositiveDensity f ξ) :
    integralTopForm o (SmoothForm.funSMulₗ ξ lam.toSmoothForm).1 = 0 := by
  have hc₀_pos : 0 < 2 / |1 - α| := two_div_abs_pos''' hα
  have ht := (isProbSphereTangent_iff o α lam.toPositiveDensity f ξ).mp hξ
  have hfun : smoothRpow f.toSmoothFun f.pos ((1 + α) / (1 - α)) * ξ =
      ((2 / |1 - α|) ^ ((1 + α) / (1 - α))) • ξ := by
    ext x
    simp [hf, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul, smoothRpow_apply, coe_const']
  rw [hfun, integralTopForm_funSMulₗ_smul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Real.rpow_pos_of_pos hc₀_pos _).ne'

private lemma line_young_slack [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1)
    (lam : ProbabilityDensity o) (f : ProbSphereAlpha o α lam.toPositiveDensity)
    (hf : f.toSmoothFun = ContMDiffMap.const (2 / |1 - α|))
    (ξ : C^∞⟮I, M; ℝ⟯) (hξ : integralTopForm o (SmoothForm.funSMulₗ ξ lam.toSmoothForm).1 = 0)
    {s : ℝ} (hs : s ∈ probSphereLineDomain f ξ) :
    let c₀ := 2 / |1 - α|
    let hg : ∀ x, 0 < (f.toSmoothFun + s • ξ) x := fun x ↦
      by simpa using (mem_probSphereLineDomain f ξ s).mp hs x
    let H : C^∞⟮I, M; ℝ⟯ :=
      (((1 - α) / 2) * (c₀ ^ (2 / (1 - α)))⁻¹) • smoothRpow (f.toSmoothFun + s • ξ) hg
        (2 / (1 - α)) + ContMDiffMap.const ((1 + α) / 2) - c₀⁻¹ • (f.toSmoothFun + s • ξ)
    (∀ x, 0 ≤ H x) ∧
      integralTopForm o (SmoothForm.funSMulₗ H lam.toSmoothForm).1 =
        ((1 - α) / 2) * (c₀ ^ (2 / (1 - α)))⁻¹ *
          probSphereLineNormPow o α lam.toPositiveDensity f ξ s + (1 + α) / 2 - 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hc₀_pos : 0 < 2 / |1 - α| := two_div_abs_pos''' hα.2.ne
  have hw1 : 0 < (1 - α) / 2 := div_pos h1α two_pos
  have hw2 : 0 < (1 + α) / 2 := div_pos (by linarith [hα.1]) two_pos
  intro c₀ hg H
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
      (div_nonneg (smoothRpow_pos _ hg (2 / (1 - α)) x).le
        (Real.rpow_pos_of_pos hc₀_pos (2 / (1 - α))).le)
      zero_le_one (by ring)
    have hlhs : ((f.toSmoothFun + s • ξ) x ^ (2 / (1 - α)) / (2 / |1 - α|) ^ (2 / (1 - α))) ^
        ((1 - α) / 2) = (2 / |1 - α|)⁻¹ * (f.toSmoothFun + s • ξ) x := by
      rw [Real.div_rpow (Real.rpow_pos_of_pos (hg x) _).le
        (Real.rpow_pos_of_pos hc₀_pos (2 / (1 - α))).le, ← Real.rpow_mul (hg x).le,
        ← Real.rpow_mul hc₀_pos.le,
        show 2 / (1 - α) * ((1 - α) / 2) = 1 by field_simp [h1α.ne'],
        Real.rpow_one, Real.rpow_one, div_eq_mul_inv, mul_comm]
    have hdiv : (f.toSmoothFun + s • ξ) x ^ (2 / (1 - α)) / (2 / |1 - α|) ^ (2 / (1 - α)) =
        ((2 / |1 - α|) ^ (2 / (1 - α)))⁻¹ * (f.toSmoothFun + s • ξ) x ^ (2 / (1 - α)) := by
      rw [div_eq_mul_inv, mul_comm]
    rw [Real.one_rpow, mul_one, smoothRpow_apply, hlhs, hdiv, ← mul_assoc, mul_one] at hgm
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hgm
    simp only [H, c₀, ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smoothRpow_apply, coe_const']
    linarith [hgm]
  · have hf_int :
        integralTopForm o (SmoothForm.funSMulₗ f.toSmoothFun lam.toSmoothForm).1 = c₀ := by
      rw [hf, funSMulₗ_const_integral]
    have hint_g : integralTopForm o
        (SmoothForm.funSMulₗ (f.toSmoothFun + s • ξ) lam.toSmoothForm).1 = c₀ := by
      rw [integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_smul, hf_int, hξ, mul_zero,
        add_zero]
    rw [integralTopForm_funSMulₗ_sub, integralTopForm_funSMulₗ_add,
      integralTopForm_funSMulₗ_smul, integralTopForm_funSMulₗ_smul, funSMulₗ_const_integral,
      hint_g, ← probSphereLineNormPow_of_mem o α lam.toPositiveDensity f ξ hs,
      inv_mul_cancel₀ hc₀_pos.ne']

private lemma c₀_rpow_cancel {α : ℝ} (hα : α ≠ 1) :
    (2 / |1 - α|) * ((2 / |1 - α|) ^ (2 / (1 - α))) ^ (-(1 - α) / 2) = 1 := by
  have hc := two_div_abs_pos''' hα
  rw [← Real.rpow_mul hc.le,
    show 2 / (1 - α) * (-(1 - α) / 2) = -1 by have := one_sub_ne'' hα; field_simp,
    Real.rpow_neg_one, mul_inv_cancel₀ hc.ne']

/-- **Remark 4.11 (Monotonicity lower bound $\dot{\tau}(t) \ge 1$ for $\alpha \in [-1, 1)$).** -/
theorem deriv_probSphereLineTau_ge_one [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ico (-1 : ℝ) 1)
    (lam : ProbabilityDensity o) (f : ProbSphereAlpha o α lam.toPositiveDensity)
    (hf : f.toSmoothFun = ContMDiffMap.const (2 / |1 - α|))
    {ξ : C^∞⟮I, M; ℝ⟯} (hξ : IsProbSphereTangent o α lam.toPositiveDensity f ξ) :
    (∀ t ∈ probSphereLineImage o α lam.toPositiveDensity f ξ,
      1 ≤ deriv (probSphereLineTau o α lam.toPositiveDensity f ξ) t) ∧
    (α ∈ Ioo (-1 : ℝ) 1 → ξ ≠ 0 →
      ∀ t ∈ probSphereLineImage o α lam.toPositiveDensity f ξ, t ≠ 0 →
        1 < deriv (probSphereLineTau o α lam.toPositiveDensity f ξ) t) := by
  have hα_ne : α ≠ 1 := hα.2.ne
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hc₀_pos : 0 < 2 / |1 - α| := two_div_abs_pos''' hα_ne
  set c₀ : ℝ := 2 / |1 - α|
  have hξ_int := integralTopForm_funSMulₗ_eq_zero_of_const o hα_ne lam f hf hξ
  have hc_le : ∀ s ∈ probSphereLineDomain f ξ,
      probSphereProjFactor o α lam.toPositiveDensity f ξ s ≤ 1 := by
    intro s hs
    have hN_ge : c₀ ^ (2 / (1 - α)) ≤ probSphereLineNormPow o α lam.toPositiveDensity f ξ s := by
      rcases eq_or_lt_of_le hα.1 with rfl | hα_gt
      · have hexp : (2 : ℝ) / (1 - (-1 : ℝ)) = 1 := by norm_num
        rw [probSphereLineNormPow_of_mem o (-1) lam.toPositiveDensity f ξ hs, hexp, Real.rpow_one]
        have hcongr : integralTopForm o (SmoothForm.funSMulₗ
            (smoothRpow (f.toSmoothFun + s • ξ)
              (fun x ↦ by simpa using (mem_probSphereLineDomain f ξ s).mp hs x) 1)
            lam.toSmoothForm).1 =
            integralTopForm o (SmoothForm.funSMulₗ (f.toSmoothFun + s • ξ) lam.toSmoothForm).1 :=
          integralTopForm_funSMulₗ_congr o _ fun x ↦ by simp
        rw [hcongr, integralTopForm_funSMulₗ_add, integralTopForm_funSMulₗ_smul, hf,
          funSMulₗ_const_integral, hξ_int, mul_zero, add_zero]
      · obtain ⟨hH_nn, hint_eq⟩ := line_young_slack o ⟨hα_gt, hα.2⟩ lam f hf ξ hξ_int hs
        have hint_H := integralTopForm_funSMulₗ_nonneg lam.isPositive hH_nn
        rw [hint_eq] at hint_H
        set N := probSphereLineNormPow o α lam.toPositiveDensity f ξ s
        have h2 : (1 - α) / 2 * 1 ≤ ((1 - α) / 2) * ((c₀ ^ (2 / (1 - α)))⁻¹ * N) := by linarith
        have h3 := le_of_mul_le_mul_left h2 (div_pos h1α two_pos)
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hc₀_pos (2 / (1 - α))).le
        rwa [mul_one, ← mul_assoc,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hc₀_pos (2 / (1 - α))).ne', one_mul] at h4
    rw [probSphereProjFactor_of_mem o α lam.toPositiveDensity f ξ hs]
    have hrpow_le : (probSphereLineNormPow o α lam.toPositiveDensity f ξ s) ^ (-(1 - α) / 2) ≤
        (c₀ ^ (2 / (1 - α))) ^ (-(1 - α) / 2) := by
      rw [show -(1 - α) / 2 = -((1 - α) / 2) by ring,
        Real.rpow_neg (probSphereLineNormPow_pos o hα_ne _ f ξ s).le,
        Real.rpow_neg (Real.rpow_pos_of_pos hc₀_pos _).le, inv_le_inv₀
          (Real.rpow_pos_of_pos (probSphereLineNormPow_pos o hα_ne _ f ξ s) _)
          (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hc₀_pos _) _)]
      exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hc₀_pos _).le hN_ge (div_pos h1α two_pos).le
    exact (mul_le_mul_of_nonneg_left hrpow_le hc₀_pos.le).trans_eq (c₀_rpow_cancel hα_ne)
  have hge1 : ∀ t ∈ probSphereLineImage o α lam.toPositiveDensity f ξ,
      1 ≤ deriv (probSphereLineTau o α lam.toPositiveDensity f ξ) t := fun t ht ↦ by
    rw [deriv_probSphereLineTau_of_mem o hα_ne lam.toPositiveDensity f ξ ht,
      probSphereLineQuadFactor_def]
    have hc_pos := probSphereProjFactor_pos o hα_ne lam.toPositiveDensity f ξ
      (probSphereLineTau o α lam.toPositiveDensity f ξ t)
    exact (one_le_inv₀ (sq_pos_of_pos hc_pos)).mpr
      ((sq_le_one_iff₀ hc_pos.le).mpr
        (hc_le _ (probSphereLineTau_mem o α lam.toPositiveDensity f ξ ht).1))
  refine ⟨hge1, fun hIoo hξne t ht ht0 ↦ ?_⟩
  have hτ_ne : probSphereLineTau o α lam.toPositiveDensity f ξ t ≠ 0 := by
    intro htz
    have ht_eq := (probSphereLineTau_mem o α lam.toPositiveDensity f ξ ht).2
    rw [htz, probSphereLineTime_zero] at ht_eq
    exact ht0 ht_eq.symm
  obtain ⟨hs, _⟩ := probSphereLineTau_mem o α lam.toPositiveDensity f ξ ht
  set s := probSphereLineTau o α lam.toPositiveDensity f ξ t
  have hx₀ : ∃ x₀ : M, ξ x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hξne (by ext x; exact hall x)
  obtain ⟨x₀, hx₀⟩ := hx₀
  obtain ⟨hH_nn, hint_eq⟩ := line_young_slack o hIoo lam f hf ξ hξ_int hs
  have hg_pos : ∀ x, 0 < (f.toSmoothFun + s • ξ) x :=
    fun x ↦ by simpa using (mem_probSphereLineDomain f ξ s).mp hs x
  have hHx₀ : 0 < ((((1 - α) / 2 * (c₀ ^ (2 / (1 - α)))⁻¹) •
      smoothRpow (f.toSmoothFun + s • ξ) hg_pos (2 / (1 - α)) +
      ContMDiffMap.const ((1 + α) / 2) - c₀⁻¹ • (f.toSmoothFun + s • ξ) :
      C^∞⟮I, M; ℝ⟯)) x₀ := by
    let u := ((f.toSmoothFun + s • ξ) x₀) ^ (2 / (1 - α)) / c₀ ^ (2 / (1 - α))
    have hu_pos : 0 < u := div_pos (Real.rpow_pos_of_pos (hg_pos x₀) _)
      (Real.rpow_pos_of_pos hc₀_pos _)
    have hu_ne : u ≠ 1 := by
      intro hu1
      have hpow1 : ((f.toSmoothFun + s • ξ) x₀) ^ (2 / (1 - α)) = c₀ ^ (2 / (1 - α)) :=
        (div_eq_one_iff_eq (Real.rpow_pos_of_pos hc₀_pos _).ne').mp hu1
      have hbase : (f.toSmoothFun + s • ξ) x₀ = c₀ :=
        (Real.rpow_left_inj (hg_pos x₀).le hc₀_pos.le
          (div_ne_zero two_ne_zero h1α.ne')).mp hpow1
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hf, coe_const'] at hbase
      exact mul_ne_zero hτ_ne hx₀ (by linarith)
    have hlt := rpow_strict_young hu_pos hu_ne (div_pos h1α two_pos) (by linarith [hIoo.1])
    have hlhs : u ^ ((1 - α) / 2) = c₀⁻¹ * (f.toSmoothFun + s • ξ) x₀ := by
      dsimp only [u]
      rw [Real.div_rpow (Real.rpow_pos_of_pos (hg_pos x₀) _).le
        (Real.rpow_pos_of_pos hc₀_pos (2 / (1 - α))).le, ← Real.rpow_mul (hg_pos x₀).le,
        ← Real.rpow_mul hc₀_pos.le, show 2 / (1 - α) * ((1 - α) / 2) = 1 by field_simp [h1α.ne'],
        Real.rpow_one, Real.rpow_one, div_eq_mul_inv, mul_comm]
    rw [hlhs, show (1 - (1 - α) / 2) = (1 + α) / 2 by ring] at hlt
    have hu_eq : (1 - α) / 2 * u = (1 - α) / 2 * (c₀ ^ (2 / (1 - α)))⁻¹ *
        (f.toSmoothFun x₀ + s * ξ x₀) ^ (2 / (1 - α)) := by
      dsimp only [u]
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, div_eq_mul_inv]
      ring
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hlt
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smoothRpow_apply, coe_const']
    linarith [hlt, hu_eq]
  have hint_H := integralTopForm_funSMulₗ_pos lam.isPositive hH_nn (x₀ := x₀) hHx₀
  rw [hint_eq] at hint_H
  set N := probSphereLineNormPow o α lam.toPositiveDensity f ξ s
  have h2 : (1 - α) / 2 * 1 < ((1 - α) / 2) * ((c₀ ^ (2 / (1 - α)))⁻¹ * N) := by linarith
  have h3 := lt_of_mul_lt_mul_left h2 (div_pos h1α two_pos).le
  have hN_gt : c₀ ^ (2 / (1 - α)) < N := by
    have h4 := mul_lt_mul_of_pos_left h3 (Real.rpow_pos_of_pos hc₀_pos (2 / (1 - α)))
    rwa [mul_one, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hc₀_pos (2 / (1 - α))).ne', one_mul] at h4
  have hc_lt1 : probSphereProjFactor o α lam.toPositiveDensity f ξ s < 1 := by
    rw [probSphereProjFactor_of_mem o α lam.toPositiveDensity f ξ hs]
    have hrpow_lt : N ^ (-(1 - α) / 2) < (c₀ ^ (2 / (1 - α))) ^ (-(1 - α) / 2) := by
      rw [show -(1 - α) / 2 = -((1 - α) / 2) by ring,
        Real.rpow_neg (probSphereLineNormPow_pos o hα_ne _ f ξ s).le,
        Real.rpow_neg (Real.rpow_pos_of_pos hc₀_pos _).le, inv_lt_inv₀
          (Real.rpow_pos_of_pos (probSphereLineNormPow_pos o hα_ne _ f ξ s) _)
          (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hc₀_pos _) _)]
      exact Real.rpow_lt_rpow (Real.rpow_pos_of_pos hc₀_pos _).le hN_gt (div_pos h1α two_pos)
    exact (mul_lt_mul_of_pos_left hrpow_lt hc₀_pos).trans_eq (c₀_rpow_cancel hα_ne)
  rw [deriv_probSphereLineTau_of_mem o hα_ne lam.toPositiveDensity f ξ ht,
    probSphereLineQuadFactor_def]
  have hc_pos := probSphereProjFactor_pos o hα_ne lam.toPositiveDensity f ξ s
  exact (one_lt_inv₀ (sq_pos_of_pos hc_pos)).mpr ((sq_lt_one_iff₀ hc_pos.le).mpr hc_lt1)

/-- **Remark 4.11 ($\tau(t) \ge t$ and $\tau(t) > t$ for $t > 0$).** -/
theorem probSphereLineTau_ge_id [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ico (-1 : ℝ) 1)
    (lam : ProbabilityDensity o) (f : ProbSphereAlpha o α lam.toPositiveDensity)
    (hf : f.toSmoothFun = ContMDiffMap.const (2 / |1 - α|))
    {ξ : C^∞⟮I, M; ℝ⟯} (hξ : IsProbSphereTangent o α lam.toPositiveDensity f ξ) :
    (∀ t ∈ probSphereLineImage o α lam.toPositiveDensity f ξ, 0 ≤ t →
      t ≤ probSphereLineTau o α lam.toPositiveDensity f ξ t) ∧
    (α ∈ Ioo (-1 : ℝ) 1 → ξ ≠ 0 →
      ∀ t ∈ probSphereLineImage o α lam.toPositiveDensity f ξ, 0 < t →
        t < probSphereLineTau o α lam.toPositiveDensity f ξ t) := by
  have hα_ne : α ≠ 1 := hα.2.ne
  obtain ⟨hge1, hgt1⟩ := deriv_probSphereLineTau_ge_one o hα lam f hf hξ
  let I := probSphereLineImage o α lam.toPositiveDensity f ξ
  let τ := probSphereLineTau o α lam.toPositiveDensity f ξ
  have hconv := convex_probSphereLineImage o hα_ne lam.toPositiveDensity f ξ
  have h0I : (0 : ℝ) ∈ I := zero_mem_probSphereLineImage o α lam.toPositiveDensity f ξ
  have hmvt : ∀ {t : ℝ}, t ∈ I → 0 < t →
      ∃ c ∈ Ioo 0 t, deriv τ c = τ t / t := fun {t} ht ht_pos ↦ by
    have hsub : Icc 0 t ⊆ I := hconv.ordConnected.out h0I ht
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope τ (deriv τ) ht_pos
      (fun s hs ↦ (continuousAt_probSphereLineTau o hα_ne lam.toPositiveDensity f ξ
        (hsub hs)).continuousWithinAt)
      (fun s hs ↦ (hasDerivAt_probSphereLineTau o hα_ne lam.toPositiveDensity f ξ
        (hsub (Ioo_subset_Icc_self hs))).differentiableAt.hasDerivAt)
    rw [show τ 0 = 0 from probSphereLineTau_zero o hα_ne lam.toPositiveDensity f ξ,
      sub_zero, sub_zero] at hslope
    exact ⟨c, hc, hslope⟩
  refine ⟨fun t ht ht0 ↦ ?_, fun hIoo hξne t ht ht_pos ↦ ?_⟩
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [probSphereLineTau_zero o hα_ne]
    · obtain ⟨c, hc, hslope⟩ := hmvt ht ht_pos
      have hge := hge1 c (hconv.ordConnected.out h0I ht (Ioo_subset_Icc_self hc))
      change 1 ≤ deriv τ c at hge
      rw [hslope, le_div_iff₀ ht_pos, one_mul] at hge
      exact hge
  · obtain ⟨c, hc, hslope⟩ := hmvt ht ht_pos
    have hgt := hgt1 hIoo hξne c (hconv.ordConnected.out h0I ht (Ioo_subset_Icc_self hc)) hc.1.ne'
    change 1 < deriv τ c at hgt
    rw [hslope, lt_div_iff₀ ht_pos, one_mul] at hgt
    exact hgt

/-- **Remark 4.11 (Finite-time blowup on $\mathrm{Prob}(M)$ for $\alpha \in [-1, 1)$).** -/
theorem not_exists_isProbAlphaGeodesic_Ici_of_mem_Ico [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ico (-1 : ℝ) 1)
    (μ₀ : ProbabilityDensity o) {a : SmoothForm I M ℝ k}
    (ha : IsProbTangent o a) (ha0 : a ≠ 0) :
    ¬ ∃ μ : ℝ → ProbabilityDensity o,
      IsProbAlphaGeodesic o α μ (Ici 0) ∧ μ 0 = μ₀ ∧
        HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0 := by
  rintro ⟨μ, hgeo, hμ0, hμ'0⟩
  have hα_ne : α ≠ 1 := hα.2.ne
  let lam := μ₀
  let f := probPhiAlphaEquiv o α hα_ne lam.toPositiveDensity μ₀
  let ξ := probPhiAlphaDeriv o α lam.toPositiveDensity lam.toPositiveDensity a
  have hf_const : f.toSmoothFun = ContMDiffMap.const (2 / |1 - α|) := by
    ext x
    rw [probPhiAlphaEquiv_toSmoothFun, probPhiAlpha_apply, smoothTopFormRatio_self]
    simp [Real.one_rpow, coe_const']
  have hξ_tan : IsProbSphereTangent o α lam.toPositiveDensity f ξ :=
    (isProbSphereTangent_probPhiAlphaDeriv_iff o hα_ne lam.toPositiveDensity μ₀ a).mpr ha
  have hξ_ne : ξ ≠ 0 := by
    intro h0; apply ha0
    have h1 := congrArg (probPhiAlphaDerivInv o α lam.toPositiveDensity lam.toPositiveDensity) h0
    rw [probPhiAlphaDerivInv_probPhiAlphaDeriv o hα_ne] at h1
    have hzero : probPhiAlphaDerivInv o α lam.toPositiveDensity lam.toPositiveDensity 0 = 0 := by
      rw [probPhiAlphaDerivInv_def, mul_zero, smul_zero]
      ext x v; rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply]; simp
    exact h1.trans hzero
  have hIci_nt : (Ici (0 : ℝ)).Nontrivial := ⟨0, self_mem_Ici, 1, zero_le_one, zero_ne_one⟩
  have hgeo_sph := (isProbAlphaGeodesic_iff_isProbSphereGeodesic_of_convex o hα_ne
    lam.toPositiveDensity (convex_Ici 0) hIci_nt).mp hgeo
  have hderiv_sph : HasProbSphereCurveDerivAt
      (fun t ↦ (probPhiAlphaEquiv o α hα_ne lam.toPositiveDensity (μ t)).toSmoothFun) ξ 0 := by
    rw [hasProbSphereCurveDerivAt_def]; intro x
    simp_rw [probPhiAlphaEquiv_toSmoothFun]
    have hd := hasDerivAt_probPhiAlpha_comp o hα_ne lam.toPositiveDensity hμ'0 x
    simpa [hμ0, ξ, lam] using hd
  obtain ⟨hsub, _⟩ := eq_of_isProbSphereGeodesic_ivp o hα_ne lam.toPositiveDensity f ξ
    (convex_Ici 0) self_mem_Ici hgeo_sph (by simp [hμ0, f]) hderiv_sph
  have hξ_int := integralTopForm_funSMulₗ_eq_zero_of_const o hα_ne lam f hf_const hξ_tan
  have hneg : ∃ x₀ : M, ξ x₀ < 0 := by
    by_contra hall; push Not at hall
    have hx₁ : ∃ x₁ : M, 0 < ξ x₁ := by
      by_contra h0; push Not at h0
      exact hξ_ne (by ext x; exact le_antisymm (h0 x) (hall x))
    obtain ⟨x₁, hx₁⟩ := hx₁
    have hpos := integralTopForm_funSMulₗ_pos lam.isPositive hall (x₀ := x₁) hx₁
    linarith
  obtain ⟨x₀, hx₀⟩ := hneg
  have hneg_pos : 0 < -ξ x₀ := neg_pos.mpr hx₀
  let T₀ : ℝ := (2 / |1 - α|) / (-ξ x₀) + 1
  have hT₀_pos : 0 < T₀ := by positivity
  have hT₀_img : T₀ ∈ probSphereLineImage o α lam.toPositiveDensity f ξ := hsub hT₀_pos.le
  have hτ_ge := (probSphereLineTau_ge_id o hα lam f hf_const hξ_tan).1 T₀ hT₀_img hT₀_pos.le
  have hτ_dom := (mem_probSphereLineDomain f ξ _).mp
    (probSphereLineTau_mem o α lam.toPositiveDensity f ξ hT₀_img).1 x₀
  have hf_x₀ : f.toSmoothFun x₀ = 2 / |1 - α| := by rw [hf_const, coe_const']
  rw [hf_x₀] at hτ_dom
  have hprod : probSphereLineTau o α lam.toPositiveDensity f ξ T₀ * ξ x₀ ≤ T₀ * ξ x₀ :=
    mul_le_mul_of_nonpos_right hτ_ge hx₀.le
  have hval : 2 / |1 - α| + T₀ * ξ x₀ = ξ x₀ := by
    dsimp only [T₀]; field_simp [hx₀.ne]; ring
  linarith

/-- **Remark 4.11 (Combined $\tau$-growth and finite-time blowup).** -/
theorem tau_gt_id_and_finite_time_blowup_prob [NeZero k] [CompactSpace M]
    (o : TauCeti.Manifold.Orientation I M (Fin k)) {α : ℝ} (hα : α ∈ Ico (-1 : ℝ) 1) :
    (∀ (lam : ProbabilityDensity o) (f : ProbSphereAlpha o α lam.toPositiveDensity),
      f.toSmoothFun = ContMDiffMap.const (2 / |1 - α|) →
      ∀ {ξ : C^∞⟮I, M; ℝ⟯}, IsProbSphereTangent o α lam.toPositiveDensity f ξ →
      (∀ t ∈ probSphereLineImage o α lam.toPositiveDensity f ξ, 0 ≤ t →
        t ≤ probSphereLineTau o α lam.toPositiveDensity f ξ t) ∧
      (α ∈ Ioo (-1 : ℝ) 1 → ξ ≠ 0 →
        ∀ t ∈ probSphereLineImage o α lam.toPositiveDensity f ξ, 0 < t →
          t < probSphereLineTau o α lam.toPositiveDensity f ξ t)) ∧
    (∀ (μ₀ : ProbabilityDensity o) {a : SmoothForm I M ℝ k},
      IsProbTangent o a → a ≠ 0 →
      ¬ ∃ μ : ℝ → ProbabilityDensity o,
        IsProbAlphaGeodesic o α μ (Ici 0) ∧ μ 0 = μ₀ ∧
          HasSmoothFormDerivAt (fun t ↦ (μ t).toSmoothForm) a 0) :=
  ⟨fun lam f hf _ hξ ↦ probSphereLineTau_ge_id o hα lam f hf hξ,
   fun μ₀ _ ha ha0 ↦ not_exists_isProbAlphaGeodesic_Ici_of_mem_Ico o hα μ₀ ha ha0⟩

end Remark411

end Papers.arxiv_2508_00371
