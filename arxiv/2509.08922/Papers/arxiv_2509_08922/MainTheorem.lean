module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nikitin, "On planar harmonic functions
   with identical Jacobians", arXiv:2509.08922, https://arxiv.org/abs/2509.08922. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08922.Defs
public import Papers.arxiv_2509_08922.WirtingerLaplacian
public import Papers.arxiv_2509_08922.SchwarzianUniqueness
public import Papers.arxiv_2509_08922.BackgroundTheorems

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 2: Special Case and Main Theorem

This module formalizes Section 2 (*Основной результат*, `Nikitin.tex:80-169`) of Ivan Nikitin,
*On planar harmonic functions with identical Jacobians* (`arXiv:2509.08922`), completely under
standard Lean axioms:

* `Papers.arxiv_2509_08922.mem_jacobianFamily_of_decomp_iff`: independence of the family
  $\mathcal{J}$ from the choice of canonical decomposition $f = h + \bar g$ on $\mathbb{D}$.
* `Papers.arxiv_2509_08922.norm_sq_holomorphic_deriv_eq` and
  `Papers.arxiv_2509_08922.norm_antiholomorphic_deriv_eq`: the algebraic identities (4) and (5)
  of `Nikitin.tex`.
* `Papers.arxiv_2509_08922.mainTheorem_part1`,
  `Papers.arxiv_2509_08922.mainTheorem_part2`,
  `Papers.arxiv_2509_08922.mainTheorem_part3`, and
  `Papers.arxiv_2509_08922.mainTheorem`: the Main Theorem (`Теорема`, `Nikitin.tex:129-169`).
* `Papers.arxiv_2509_08922.specialCase_auxHarmonicR_harmonic`,
  `Papers.arxiv_2509_08922.specialCase_auxSchwarzianQ_eq`, and
  `Papers.arxiv_2509_08922.specialCase_family_iff`: the special case $J = 1 - |v|^2$
  (`Nikitin.tex:82-101`).
* `Papers.arxiv_2509_08922.mainTheorem_nonvacuity`: non-vacuity witness for the standing
  hypotheses of the Main Theorem.
* `Papers.arxiv_2509_08922.mainTheorem_firstType`: verification that the same four-parameter
  family $\mathcal{J}$ also characterizes identical first-type Jacobians.
-/

public section

namespace Papers.arxiv_2509_08922

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Auxiliary lemmas -/

private lemma harmonicAt_congr_main {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℂ → F} {z : ℂ} (hf : HarmonicAt f z) (hfg : f =ᶠ[𝓝 z] g) :
    HarmonicAt g z := by
  refine ⟨hf.1.congr_of_eventuallyEq hfg.symm, ?_⟩
  have hlap : Laplacian.laplacian g =ᶠ[𝓝 z] Laplacian.laplacian f := by
    filter_upwards [hfg.symm.eventuallyEq_nhds] with w hw
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    dsimp only
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (show g =ᶠ[𝓝 w] f from hw) 2).eq_of_nhds]
  exact hlap.trans hf.2

private lemma eq_add_const_of_deriv_eqOn_ball_main {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hderiv : EqOn (deriv f) (deriv g) (ball (0 : ℂ) 1)) :
    ∃ C : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = g z + C := by
  have hconv : Convex ℝ (ball (0 : ℂ) 1) := convex_ball 0 1
  have h0 : ∀ z ∈ ball (0 : ℂ) 1, (f - g) z = (f - g) 0 := by
    intro z hz
    exact hconv.is_const_of_fderivWithin_eq_zero (hf.sub hg).differentiableOn
      (fun w hw ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        apply ContinuousLinearMap.ext
        intro v
        have hhas := ((hf.sub hg) w hw).differentiableAt.hasDerivAt
        have hd0 : deriv (f - g) w = 0 := by
          change deriv (fun y ↦ f y - g y) w = 0
          rw [deriv_fun_sub (hf w hw).differentiableAt (hg w hw).differentiableAt, hderiv hw,
            sub_self]
        rw [hd0] at hhas
        simpa using congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L v) hhas.hasFDerivAt.fderiv)
      hz (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1)
  refine ⟨f 0 - g 0, fun z hz ↦ ?_⟩
  have hfz : f z - g z = f 0 - g 0 := h0 z hz
  linear_combination hfz

/-! ### Independence of $\mathcal{J}$ from the choice of canonical decomposition -/

/-- Any two canonical decompositions `h₁ + conj g₁ = h₂ + conj g₂` on `ball (0 : ℂ) 1` differ by
conjugate additive constants `h₂ = h₁ + c`, `g₂ = g₁ - conj c`. -/
lemma decomp_eq_add_const_of_eqOn_ball {h₁ g₁ h₂ g₂ : ℂ → ℂ}
    (hh₁ : AnalyticOnNhd ℂ h₁ (ball (0 : ℂ) 1)) (hg₁ : AnalyticOnNhd ℂ g₁ (ball (0 : ℂ) 1))
    (hh₂ : AnalyticOnNhd ℂ h₂ (ball (0 : ℂ) 1)) (hg₂ : AnalyticOnNhd ℂ g₂ (ball (0 : ℂ) 1))
    (heq : EqOn (fun z ↦ h₁ z + conj (g₁ z)) (fun z ↦ h₂ z + conj (g₂ z)) (ball (0 : ℂ) 1)) :
    ∃ c : ℂ, (∀ z ∈ ball (0 : ℂ) 1, h₂ z = h₁ z + c) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g₂ z = g₁ z - conj c) := by
  let h₁' : ℂ → ℂ := fun z ↦ h₁ z + conj (g₁ 0)
  let g₁' : ℂ → ℂ := fun z ↦ g₁ z - g₁ 0
  let h₂' : ℂ → ℂ := fun z ↦ h₂ z + conj (g₂ 0)
  let g₂' : ℂ → ℂ := fun z ↦ g₂ z - g₂ 0
  have hh₁' : AnalyticOnNhd ℂ h₁' (ball (0 : ℂ) 1) := hh₁.add analyticOnNhd_const
  have hg₁' : AnalyticOnNhd ℂ g₁' (ball (0 : ℂ) 1) := hg₁.sub analyticOnNhd_const
  have hh₂' : AnalyticOnNhd ℂ h₂' (ball (0 : ℂ) 1) := hh₂.add analyticOnNhd_const
  have hg₂' : AnalyticOnNhd ℂ g₂' (ball (0 : ℂ) 1) := hg₂.sub analyticOnNhd_const
  have heq' : ∀ z ∈ ball (0 : ℂ) 1, h₁' z + conj (g₁' z) = h₂' z + conj (g₂' z) := by
    intro z hz
    have h := heq hz
    simp only [h₁', g₁', h₂', g₂', map_sub]
    linear_combination h
  have huniq := Complex.eqOn_of_add_conj_eqOn_ball (by norm_num : (0 : ℝ) < 1)
    hh₁' hg₁' hh₂' hg₂' (by simp [g₁', g₂']) heq'
  refine ⟨conj (g₁ 0 - g₂ 0), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hh := huniq.1 hz
    simp only [h₁', h₂'] at hh
    rw [map_sub]
    linear_combination -hh
  · have hg := huniq.2 hz
    simp only [g₁', g₂'] at hg
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination -hg

/-- The family `jacobianFamily f` is independent of the choice of canonical decomposition
`f = h + conj g` on `ball (0 : ℂ) 1`. -/
theorem mem_jacobianFamily_of_decomp_iff {f h g F : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hfg : EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    F ∈ jacobianFamily f ↔
      ∃ (α β : ℝ) (z₀ C : ℂ), z₀ ∈ ball (0 : ℂ) 1 ∧
        EqOn F (jacobianFamilyMember h g α β z₀ C) (ball (0 : ℂ) 1) := by
  rw [mem_jacobianFamily_iff]
  constructor
  · rintro ⟨h₁, g₁, hh₁, hg₁, hfg₁, α, β, z₀, C, hz₀, hFeq⟩
    have heq : EqOn (fun z ↦ h z + conj (g z)) (fun z ↦ h₁ z + conj (g₁ z)) (ball (0 : ℂ) 1) :=
      fun z hz ↦ (hfg hz).symm.trans (hfg₁ hz)
    obtain ⟨c, hc_h, hc_g⟩ := decomp_eq_add_const_of_eqOn_ball hh hg hh₁ hg₁ heq
    let C' : ℂ :=
      (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (c - conj z₀ * conj c) +
      (Complex.exp (I * (β : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (conj z₀ * conj c - c) + C
    refine ⟨α, β, z₀, C', hz₀, fun z hz ↦ ?_⟩
    rw [hFeq hz, jacobianFamilyMember_apply, jacobianFamilyMember_apply, hc_h z hz, hc_g z hz]
    simp only [C', map_add, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  · rintro ⟨α, β, z₀, C, hz₀, hFeq⟩
    exact ⟨h, g, hh, hg, hfg, α, β, z₀, C, hz₀, hFeq⟩

/-! ### Equations (4) and (5) from the proof of the Main Theorem -/

/-- **Equation (4) (`Nikitin.tex:159-161`)**:
Solving the system $|H'|^2 - |G'|^2 = |h'|^2 - |g'|^2$,
$|G'|/|H'| = |(\omega + z_0)/(1 + \overline{z_0}\omega)|$ (with $\omega = g'/h'$, $|z_0| < 1$,
$|\omega| < 1$) yields $|H'|^2 = |h' + \overline{z_0} g'|^2 / (1 - |z_0|^2)$. -/
theorem norm_sq_holomorphic_deriv_eq {H' G' h' g' z₀ : ℂ}
    (hh' : h' ≠ 0) (hz₀ : ‖z₀‖ < 1) (hω_lt : ‖g' / h'‖ < 1)
    (hJ : ‖H'‖ ^ 2 - ‖G'‖ ^ 2 = ‖h'‖ ^ 2 - ‖g'‖ ^ 2)
    (hdil : ‖G'‖ / ‖H'‖ = ‖(g' / h' + z₀) / (1 + conj z₀ * (g' / h'))‖) :
    ‖H'‖ ^ 2 = ‖h' + conj z₀ * g'‖ ^ 2 / (1 - ‖z₀‖ ^ 2) := by
  set ω : ℂ := g' / h'
  have hden_ne : 1 + conj z₀ * ω ≠ 0 := one_add_conj_mul_ne_zero hz₀ hω_lt
  have hden_pos : 0 < ‖1 + conj z₀ * ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  have hz₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have hω_pos : 0 < 1 - ‖ω‖ ^ 2 := by nlinarith [norm_nonneg ω]
  have hh'_pos : 0 < ‖h'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh')
  have hJ_pos : 0 < ‖h'‖ ^ 2 - ‖g'‖ ^ 2 := by
    have hgn : ‖g'‖ = ‖ω‖ * ‖h'‖ := by
      simp only [ω, norm_div]
      exact (div_mul_cancel₀ ‖g'‖ (norm_ne_zero_iff.mpr hh')).symm
    rw [hgn, mul_pow]
    nlinarith
  have hH'_ne : ‖H'‖ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_sub] at hJ
    nlinarith [sq_nonneg ‖G'‖]
  have hG'_eq : ‖G'‖ = ‖(ω + z₀) / (1 + conj z₀ * ω)‖ * ‖H'‖ :=
    (div_eq_iff hH'_ne).mp hdil
  have hdiff : ‖1 + conj z₀ * ω‖ ^ 2 - ‖ω + z₀‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖ω‖ ^ 2) :=
    norm_sq_one_add_conj_mul_sub_norm_sq_add z₀ ω
  have hfactor : 1 - ‖(ω + z₀) / (1 + conj z₀ * ω)‖ ^ 2 =
      (1 - ‖z₀‖ ^ 2) * (1 - ‖ω‖ ^ 2) / ‖1 + conj z₀ * ω‖ ^ 2 := by
    rw [norm_div, div_pow, ← hdiff, sub_div, div_self hden_pos.ne']
  have hH'_step : ‖H'‖ ^ 2 * (1 - ‖(ω + z₀) / (1 + conj z₀ * ω)‖ ^ 2) =
      ‖h'‖ ^ 2 * (1 - ‖ω‖ ^ 2) := by
    have hgn : ‖g'‖ = ‖ω‖ * ‖h'‖ := by
      simp only [ω, norm_div]
      exact (div_mul_cancel₀ ‖g'‖ (norm_ne_zero_iff.mpr hh')).symm
    calc ‖H'‖ ^ 2 * (1 - ‖(ω + z₀) / (1 + conj z₀ * ω)‖ ^ 2)
        = ‖H'‖ ^ 2 - (‖(ω + z₀) / (1 + conj z₀ * ω)‖ * ‖H'‖) ^ 2 := by ring
      _ = ‖H'‖ ^ 2 - ‖G'‖ ^ 2 := by rw [← hG'_eq]
      _ = ‖h'‖ ^ 2 - ‖g'‖ ^ 2 := hJ
      _ = ‖h'‖ ^ 2 - (‖ω‖ * ‖h'‖) ^ 2 := by rw [hgn]
      _ = ‖h'‖ ^ 2 * (1 - ‖ω‖ ^ 2) := by ring
  have hprod : h' * (1 + conj z₀ * ω) = h' + conj z₀ * g' := by
    simp only [ω]
    field_simp [hh']
  have hnorm_prod : ‖h'‖ ^ 2 * ‖1 + conj z₀ * ω‖ ^ 2 = ‖h' + conj z₀ * g'‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, hprod]
  rw [hfactor] at hH'_step
  have hclear : ‖H'‖ ^ 2 * (1 - ‖z₀‖ ^ 2) * (1 - ‖ω‖ ^ 2) =
      ‖h' + conj z₀ * g'‖ ^ 2 * (1 - ‖ω‖ ^ 2) := by
    have hmul := congrArg (· * ‖1 + conj z₀ * ω‖ ^ 2) hH'_step
    have hlhs : ‖H'‖ ^ 2 * ((1 - ‖z₀‖ ^ 2) * (1 - ‖ω‖ ^ 2) / ‖1 + conj z₀ * ω‖ ^ 2) *
          ‖1 + conj z₀ * ω‖ ^ 2 =
        ‖H'‖ ^ 2 * (1 - ‖z₀‖ ^ 2) * (1 - ‖ω‖ ^ 2) := by
      rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
      ring
    rw [hlhs] at hmul
    rw [hmul, ← hnorm_prod]
    ring
  have hcancel : ‖H'‖ ^ 2 * (1 - ‖z₀‖ ^ 2) = ‖h' + conj z₀ * g'‖ ^ 2 :=
    mul_right_cancel₀ hω_pos.ne' hclear
  exact (eq_div_iff hz₀_pos.ne').mpr hcancel

/-- **Equation (5) (`Nikitin.tex:165-167`)**:
Under the same hypotheses, $|G'| = |g' + z_0 h'| / \sqrt{1 - |z_0|^2}$. -/
theorem norm_antiholomorphic_deriv_eq {H' G' h' g' z₀ : ℂ}
    (hh' : h' ≠ 0) (hz₀ : ‖z₀‖ < 1) (hω_lt : ‖g' / h'‖ < 1)
    (hJ : ‖H'‖ ^ 2 - ‖G'‖ ^ 2 = ‖h'‖ ^ 2 - ‖g'‖ ^ 2)
    (hdil : ‖G'‖ / ‖H'‖ = ‖(g' / h' + z₀) / (1 + conj z₀ * (g' / h'))‖) :
    ‖G'‖ = ‖g' + z₀ * h'‖ / Real.sqrt (1 - ‖z₀‖ ^ 2) := by
  set ω : ℂ := g' / h'
  have hz₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have hs_pos : 0 < Real.sqrt (1 - ‖z₀‖ ^ 2) := Real.sqrt_pos.mpr hz₀_pos
  have hH'_sq := norm_sq_holomorphic_deriv_eq hh' hz₀ hω_lt hJ hdil
  have hH'_eq : ‖H'‖ = ‖h' + conj z₀ * g'‖ / Real.sqrt (1 - ‖z₀‖ ^ 2) := by
    have hsq : ‖H'‖ ^ 2 = (‖h' + conj z₀ * g'‖ / Real.sqrt (1 - ‖z₀‖ ^ 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hz₀_pos.le]
      exact hH'_sq
    have hrhs_nn : 0 ≤ ‖h' + conj z₀ * g'‖ / Real.sqrt (1 - ‖z₀‖ ^ 2) :=
      div_nonneg (norm_nonneg _) hs_pos.le
    nlinarith [norm_nonneg H']
  have hden_ne : 1 + conj z₀ * ω ≠ 0 := one_add_conj_mul_ne_zero hz₀ hω_lt
  have hH'_ne : ‖H'‖ ≠ 0 := by
    have hprod : h' * (1 + conj z₀ * ω) = h' + conj z₀ * g' := by
      simp only [ω]; field_simp [hh']
    rw [hH'_eq]
    refine div_ne_zero (norm_ne_zero_iff.mpr ?_) hs_pos.ne'
    rw [← hprod]
    exact mul_ne_zero hh' hden_ne
  have hG'_eq : ‖G'‖ = ‖(ω + z₀) / (1 + conj z₀ * ω)‖ * ‖H'‖ :=
    (div_eq_iff hH'_ne).mp hdil
  rw [hG'_eq, hH'_eq, norm_div]
  have hprod1 : h' * (1 + conj z₀ * ω) = h' + conj z₀ * g' := by
    simp only [ω]; field_simp [hh']
  have hprod2 : (ω + z₀) * h' = g' + z₀ * h' := by
    simp only [ω]; field_simp [hh']
  rw [← hprod1, norm_mul, ← hprod2, norm_mul]
  have hdn_ne : ‖1 + conj z₀ * ω‖ ≠ 0 := norm_ne_zero_iff.mpr hden_ne
  calc ‖ω + z₀‖ / ‖1 + conj z₀ * ω‖ * (‖h'‖ * ‖1 + conj z₀ * ω‖ / Real.sqrt (1 - ‖z₀‖ ^ 2))
      = (‖ω + z₀‖ * ‖h'‖ / Real.sqrt (1 - ‖z₀‖ ^ 2)) *
          (‖1 + conj z₀ * ω‖ / ‖1 + conj z₀ * ω‖) := by ring
    _ = ‖ω + z₀‖ * ‖h'‖ / Real.sqrt (1 - ‖z₀‖ ^ 2) := by rw [div_self hdn_ne, mul_one]

/-! ### Main Theorem (`Теорема`, `Nikitin.tex:129-169`) -/

/-- **Main Theorem, part 1 (`Nikitin.tex:131, 139`)**:
Every harmonic function `f` on $\mathbb{D}$ belongs to its own generated family $\mathcal{J}$
(obtained by setting $\alpha = \beta = 0$, $z_0 = 0$, $C = 0$ in equation (3)). -/
theorem mainTheorem_part1 {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    f ∈ jacobianFamily f := by
  obtain ⟨h, g, hh, hg, _, hdecomp⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  rw [mem_jacobianFamily_of_decomp_iff hh hg hdecomp]
  refine ⟨0, 0, 0, 0, by simp, fun z hz ↦ ?_⟩
  rw [jacobianFamilyMember_zero, hdecomp z hz]

/-- **Main Theorem, part 2 (`Nikitin.tex:133, 141`)**:
Every function $F \in \mathcal{J}$ generated by a sense-preserving harmonic function $f$ on
$\mathbb{D}$ is sense-preserving harmonic on $\mathbb{D}$ and has the same Jacobian $J$ as $f$
(proved via $F = A_{\alpha,\beta,z_0} \circ R_{\alpha,\beta}[f]$ with $J(R_{\alpha,\beta}[f]) = J$
and $J(A_{\alpha,\beta,z_0}) \equiv 1$). -/
theorem mainTheorem_part2 {f F : ℂ → ℂ}
    (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1))
    (hF : F ∈ jacobianFamily f) :
    HarmonicOnNhd F (ball (0 : ℂ) 1) ∧
      IsSensePreservingOn F (ball (0 : ℂ) 1) ∧
      EqOn (complexJacobian F) (complexJacobian f) (ball (0 : ℂ) 1) := by
  obtain ⟨h, g, hh, hg, hfg, α, β, z₀, C, hz₀, hFeq⟩ := (mem_jacobianFamily_iff).mp hF
  have hmem_comp : jacobianFamilyMember h g α β z₀ C =
      fun w ↦ affineShear α β z₀ C (phaseRotate α β h g w) := by
    ext w
    exact jacobianFamilyMember_eq_affineShear_comp_phaseRotate h g α β z₀ C w
  have hmem_harm : HarmonicOnNhd (jacobianFamilyMember h g α β z₀ C) (ball (0 : ℂ) 1) := by
    rw [hmem_comp]
    exact harmonicOnNhd_affineShear_comp α β z₀ C (harmonicOnNhd_phaseRotate hh hg α β)
  have hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1) := by
    intro z hz
    have hev : jacobianFamilyMember h g α β z₀ C =ᶠ[𝓝 z] F :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (fun w hw ↦ (hFeq hw).symm)
    exact harmonicAt_congr_main (hmem_harm z hz) hev
  have hF_jac : EqOn (complexJacobian F) (complexJacobian f) (ball (0 : ℂ) 1) := by
    intro z hz
    have hevF : F =ᶠ[𝓝 z] jacobianFamilyMember h g α β z₀ C :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hFeq
    have hevf : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hfg
    rw [complexJacobian_apply, hevF.planarWirtingerDeriv, hevF.planarWirtingerDerivBar,
      ← complexJacobian_apply, hmem_comp,
      complexJacobian_affineShear_comp α β hz₀ C,
      complexJacobian_phaseRotate (hh z hz).differentiableAt (hg z hz).differentiableAt,
      complexJacobian_apply, ← hevf.planarWirtingerDeriv, ← hevf.planarWirtingerDerivBar,
      ← complexJacobian_apply]
  have hF_sp : IsSensePreservingOn F (ball (0 : ℂ) 1) := by
    rw [isSensePreservingOn_iff_complexJacobian_pos]
    intro z hz
    rw [hF_jac hz]
    exact (isSensePreservingOn_iff_complexJacobian_pos.mp hsp) z hz
  exact ⟨hF_harm, hF_sp, hF_jac⟩

/-- **Main Theorem, part 3 (`Nikitin.tex:135, 145-169`)**:
If `f` is sense-preserving harmonic on $\mathbb{D}$ with Jacobian $J$ of the second type, then
every sense-preserving harmonic function $F$ on $\mathbb{D}$ with Jacobian $J$ belongs to the
family $\mathcal{J}$ generated by `f`. -/
theorem mainTheorem_part3 {f F : ℂ → ℂ}
    (hf : HasSecondTypeJacobian f)
    (hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1))
    (hF_sp : IsSensePreservingOn F (ball (0 : ℂ) 1))
    (hJ : EqOn (complexJacobian F) (complexJacobian f) (ball (0 : ℂ) 1)) :
    F ∈ jacobianFamily f := by
  obtain ⟨hf_harm, hf_sp, _⟩ := hasSecondTypeJacobian_iff.mp hf
  obtain ⟨h, g, hh, hg, _, hfg⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf_harm
  obtain ⟨H, G, hH, hG, _, hFG⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hF_harm
  obtain ⟨_, γ, z₀, hz₀_ball, hωF_eq⟩ := theoremB_forward hf hF_harm hJ
  have hz₀ : ‖z₀‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz₀_ball
  have hz₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have hs_pos : 0 < Real.sqrt (1 - ‖z₀‖ ^ 2) := Real.sqrt_pos.mpr hz₀_pos
  have hs_ne : (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hdh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0 := by
    intro z hz
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hfg
    rw [← planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      ← hev.planarWirtingerDeriv]
    exact hf_sp.planarWirtingerDeriv_ne_zero hz
  have hω_eq : ∀ z ∈ ball (0 : ℂ) 1, harmonicDilatation f z = deriv g z / deriv h z :=
    fun z hz ↦ harmonicDilatation_eq_div_of_eqOn_add_conj isOpen_ball hh hg hfg hz
  have hωF_div : ∀ z ∈ ball (0 : ℂ) 1, harmonicDilatation F z = deriv G z / deriv H z :=
    fun z hz ↦ harmonicDilatation_eq_div_of_eqOn_add_conj isOpen_ball hH hG hFG hz
  have hψ_ne : ∀ z ∈ ball (0 : ℂ) 1,
      (deriv h z + conj z₀ * deriv g z) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ) ≠ 0 := by
    intro z hz
    refine div_ne_zero ?_ hs_ne
    have hω_lt : ‖deriv g z / deriv h z‖ < 1 := by
      rw [← hω_eq z hz]
      exact hf_sp.norm_harmonicDilatation_lt_one hz
    have hprod : deriv h z * (1 + conj z₀ * (deriv g z / deriv h z)) =
        deriv h z + conj z₀ * deriv g z := by
      field_simp [hdh_ne z hz]
    rw [← hprod]
    exact mul_ne_zero (hdh_ne z hz) (one_add_conj_mul_ne_zero hz₀ hω_lt)
  have hH'_norm : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv H z‖ = ‖(deriv h z + conj z₀ * deriv g z) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)‖ := by
    intro z hz
    have hevF : F =ᶠ[𝓝 z] fun w ↦ H w + conj (G w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hFG
    have hevf : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hfg
    have hJz : ‖deriv H z‖ ^ 2 - ‖deriv G z‖ ^ 2 = ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2 := by
      have h1 := hJ hz
      rw [complexJacobian_apply, hevF.planarWirtingerDeriv, hevF.planarWirtingerDerivBar,
        ← complexJacobian_apply,
        complexJacobian_add_conj (hH z hz).differentiableAt (hG z hz).differentiableAt,
        complexJacobian_apply, hevf.planarWirtingerDeriv, hevf.planarWirtingerDerivBar,
        ← complexJacobian_apply,
        complexJacobian_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt] at h1
      exact h1
    have hdilz : ‖deriv G z‖ / ‖deriv H z‖ =
        ‖(deriv g z / deriv h z + z₀) / (1 + conj z₀ * (deriv g z / deriv h z))‖ := by
      have h1 := congrArg norm (hωF_eq hz)
      dsimp only at h1
      rw [hωF_div z hz, norm_div, discMobiusAut_apply, hω_eq z hz, norm_mul] at h1
      have hne : ‖Complex.exp (I * (γ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I γ
      simpa [hne] using h1
    have hω_lt : ‖deriv g z / deriv h z‖ < 1 := by
      rw [← hω_eq z hz]
      exact hf_sp.norm_harmonicDilatation_lt_one hz
    have hsq := norm_sq_holomorphic_deriv_eq (hdh_ne z hz) hz₀ hω_lt hJz hdilz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hsq' : ‖deriv H z‖ ^ 2 =
        (‖deriv h z + conj z₀ * deriv g z‖ / Real.sqrt (1 - ‖z₀‖ ^ 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hz₀_pos.le]
      exact hsq
    have hrhs_nn : 0 ≤ ‖deriv h z + conj z₀ * deriv g z‖ / Real.sqrt (1 - ‖z₀‖ ^ 2) :=
      div_nonneg (norm_nonneg _) hs_pos.le
    nlinarith [norm_nonneg (deriv H z)]
  have hconn : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, by simp⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  have hψ_an : AnalyticOnNhd ℂ
      (fun z ↦ (deriv h z + conj z₀ * deriv g z) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ))
      (ball (0 : ℂ) 1) :=
    fun z hz ↦ ((hh z hz).deriv.add (analyticAt_const.mul (hg z hz).deriv)).div
      analyticAt_const hs_ne
  obtain ⟨α, hα⟩ := exists_exp_mul_of_norm_eq_of_analyticOnNhd isOpen_ball hconn
    (fun z hz ↦ (hH z hz).deriv) hψ_an hψ_ne hH'_norm
  let H₀ : ℂ → ℂ := fun z ↦
    (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (h z + conj z₀ * g z)
  let β : ℝ := -(α + γ)
  let G₀ : ℂ → ℂ := fun z ↦
    (Complex.exp (-(I * (β : ℂ))) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (g z + z₀ * h z)
  have hH₀_an : AnalyticOnNhd ℂ H₀ (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (hh.add (analyticOnNhd_const.mul hg))
  have hG₀_an : AnalyticOnNhd ℂ G₀ (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (hg.add (analyticOnNhd_const.mul hh))
  have hdH_eq : EqOn (deriv H) (deriv H₀) (ball (0 : ℂ) 1) := by
    intro z hz
    have hdH₀ : deriv H₀ z =
        (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
          (deriv h z + conj z₀ * deriv g z) := by
      have h1 : HasDerivAt (fun w ↦ h w + conj z₀ * g w) (deriv h z + conj z₀ * deriv g z) z :=
        (hh z hz).differentiableAt.hasDerivAt.add
          ((hg z hz).differentiableAt.hasDerivAt.const_mul (conj z₀))
      exact (h1.const_mul _).deriv
    rw [hα z hz, hdH₀]
    ring
  have hdG_eq : EqOn (deriv G) (deriv G₀) (ball (0 : ℂ) 1) := by
    intro z hz
    have hdG₀ : deriv G₀ z =
        (Complex.exp (-(I * (β : ℂ))) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
          (deriv g z + z₀ * deriv h z) := by
      have h1 : HasDerivAt (fun w ↦ g w + z₀ * h w) (deriv g z + z₀ * deriv h z) z :=
        (hg z hz).differentiableAt.hasDerivAt.add
          ((hh z hz).differentiableAt.hasDerivAt.const_mul z₀)
      exact (h1.const_mul _).deriv
    have hH'_ne : deriv H z ≠ 0 := by
      have hevF : F =ᶠ[𝓝 z] fun w ↦ H w + conj (G w) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hFG
      rw [← planarWirtingerDeriv_add_conj (hH z hz).differentiableAt (hG z hz).differentiableAt,
        ← hevF.planarWirtingerDeriv]
      exact hF_sp.planarWirtingerDeriv_ne_zero hz
    have hωF_z := hωF_eq hz
    dsimp only at hωF_z
    rw [hωF_div z hz, discMobiusAut_apply, hω_eq z hz] at hωF_z
    have hdG_val : deriv G z =
        Complex.exp (I * (γ : ℂ)) *
          ((deriv g z / deriv h z + z₀) / (1 + conj z₀ * (deriv g z / deriv h z))) *
          deriv H z :=
      (div_eq_iff hH'_ne).mp hωF_z
    have hω_lt : ‖deriv g z / deriv h z‖ < 1 := by
      rw [← hω_eq z hz]
      exact hf_sp.norm_harmonicDilatation_lt_one hz
    have hden_ne : 1 + conj z₀ * (deriv g z / deriv h z) ≠ 0 :=
      one_add_conj_mul_ne_zero hz₀ hω_lt
    have hexp_eq : Complex.exp (I * (γ : ℂ)) * Complex.exp (I * (α : ℂ)) =
        Complex.exp (-(I * (β : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [β]
      push_cast
      ring
    rw [hdG_val, hα z hz, hdG₀]
    have hprod1 : deriv h z * (1 + conj z₀ * (deriv g z / deriv h z)) =
        deriv h z + conj z₀ * deriv g z := by
      field_simp [hdh_ne z hz]
    have hprod2 : (deriv g z / deriv h z + z₀) * deriv h z = deriv g z + z₀ * deriv h z := by
      field_simp [hdh_ne z hz]
    have hnum_eq :
        ((deriv g z / deriv h z + z₀) / (1 + conj z₀ * (deriv g z / deriv h z))) *
          (deriv h z + conj z₀ * deriv g z) = deriv g z + z₀ * deriv h z := by
      rw [← hprod1]
      calc ((deriv g z / deriv h z + z₀) / (1 + conj z₀ * (deriv g z / deriv h z))) *
              (deriv h z * (1 + conj z₀ * (deriv g z / deriv h z)))
          = ((deriv g z / deriv h z + z₀) * deriv h z) *
              ((1 + conj z₀ * (deriv g z / deriv h z)) /
                (1 + conj z₀ * (deriv g z / deriv h z))) := by ring
        _ = deriv g z + z₀ * deriv h z := by rw [div_self hden_ne, mul_one, hprod2]
    calc Complex.exp (I * (γ : ℂ)) *
          ((deriv g z / deriv h z + z₀) / (1 + conj z₀ * (deriv g z / deriv h z))) *
          (Complex.exp (I * (α : ℂ)) *
            ((deriv h z + conj z₀ * deriv g z) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)))
        = (Complex.exp (I * (γ : ℂ)) * Complex.exp (I * (α : ℂ))) /
            (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ) *
            (((deriv g z / deriv h z + z₀) / (1 + conj z₀ * (deriv g z / deriv h z))) *
              (deriv h z + conj z₀ * deriv g z)) := by ring
      _ = (Complex.exp (-(I * (β : ℂ))) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
            (deriv g z + z₀ * deriv h z) := by rw [hexp_eq, hnum_eq]
  obtain ⟨C₁, hC₁⟩ := eq_add_const_of_deriv_eqOn_ball_main hH hH₀_an hdH_eq
  obtain ⟨C₂, hC₂⟩ := eq_add_const_of_deriv_eqOn_ball_main hG hG₀_an hdG_eq
  rw [mem_jacobianFamily_of_decomp_iff hh hg hfg]
  refine ⟨α, β, z₀, C₁ + conj C₂, hz₀_ball, fun z hz ↦ ?_⟩
  rw [hFG z hz, hC₁ z hz, hC₂ z hz, jacobianFamilyMember_apply]
  have hconj_exp : conj (Complex.exp (-(I * (β : ℂ)))) = Complex.exp (I * (β : ℂ)) := by
    rw [← Complex.exp_conj]
    simp [Complex.conj_I]
  simp only [H₀, G₀, map_add, map_mul, map_div₀, Complex.conj_ofReal, hconj_exp]
  ring

/-- **Main Theorem (`Теорема`, `Nikitin.tex:129-135`)**:
Let $f$ be a sense-preserving harmonic function on $\mathbb{D}$ with Jacobian $J$ of the second
type, and let $\mathcal{J}$ be the four-parameter family generated by $f$ via equations (2)–(3).
Then:
1. $f \in \mathcal{J}$;
2. every function $F \in \mathcal{J}$ is sense-preserving harmonic on $\mathbb{D}$ with
   Jacobian $J$;
3. $\mathcal{J}$ contains every sense-preserving harmonic function on $\mathbb{D}$ with
   Jacobian $J$. -/
theorem mainTheorem {f : ℂ → ℂ} (hf : HasSecondTypeJacobian f) :
    f ∈ jacobianFamily f ∧
    (∀ F ∈ jacobianFamily f,
      HarmonicOnNhd F (ball (0 : ℂ) 1) ∧
      IsSensePreservingOn F (ball (0 : ℂ) 1) ∧
      EqOn (complexJacobian F) (complexJacobian f) (ball (0 : ℂ) 1)) ∧
    (∀ F : ℂ → ℂ, HarmonicOnNhd F (ball (0 : ℂ) 1) →
      IsSensePreservingOn F (ball (0 : ℂ) 1) →
      EqOn (complexJacobian F) (complexJacobian f) (ball (0 : ℂ) 1) →
      F ∈ jacobianFamily f) := by
  obtain ⟨hf_harm, hf_sp, _⟩ := hasSecondTypeJacobian_iff.mp hf
  exact ⟨mainTheorem_part1 hf_harm,
    fun F hF ↦ mainTheorem_part2 hf_sp hF,
    fun F hF_harm hF_sp hJ ↦ mainTheorem_part3 hf hF_harm hF_sp hJ⟩

/-- Non-vacuity witness for `mainTheorem`: the function $f(z) = z + \frac{1}{2}\overline{z^2}$
is sense-preserving harmonic on $\mathbb{D}$ with second-type Jacobian $J(z) = 1 - |z|^2$. -/
theorem mainTheorem_nonvacuity :
    ∃ f : ℂ → ℂ, HasSecondTypeJacobian f := by
  obtain ⟨f₀, _, hf₀, _⟩ := theoremB_literal_converse_counterexample
  exact ⟨f₀, hf₀⟩

/-! ### Section 2 Special Case: $J = 1 - |v|^2$ (`Nikitin.tex:82-101`) -/

/-- For a holomorphic map $v : \mathbb{D} \to \mathbb{D}$ with $|v| < 1$, the canonical
harmonic mapping $f_v(z) = z + \overline{\int_0^z v(\zeta)\,d\zeta}$ is sense-preserving
harmonic on $\mathbb{D}$ with Jacobian $1 - |v|^2$ and analytic dilatation $v$. -/
theorem specialCase_canonical_witness {v : ℂ → ℂ}
    (hv : AnalyticOnNhd ℂ v (ball (0 : ℂ) 1))
    (hv_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖v z‖ < 1) :
    let V : ℂ → ℂ := fun z ↦ Complex.wedgeIntegral 0 z v
    let f₀ : ℂ → ℂ := fun z ↦ z + conj (V z)
    AnalyticOnNhd ℂ V (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, deriv V z = v z) ∧
    HarmonicOnNhd f₀ (ball (0 : ℂ) 1) ∧
    IsSensePreservingOn f₀ (ball (0 : ℂ) 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, complexJacobian f₀ z = 1 - ‖v z‖ ^ 2) ∧
    (∀ z ∈ ball (0 : ℂ) 1, harmonicDilatation f₀ z = v z) := by
  intro V f₀
  have hcons : IsConservativeOn v (ball (0 : ℂ) 1) := hv.differentiableOn.isConservativeOn
  have hV_hasDeriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt V (v z) z :=
    fun z hz ↦ hcons.hasDerivAt_wedgeIntegral hv.continuousOn hz
  have hV_diff : DifferentiableOn ℂ V (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hV_hasDeriv z hz).differentiableAt.differentiableWithinAt
  have hV_an : AnalyticOnNhd ℂ V (ball (0 : ℂ) 1) := hV_diff.analyticOnNhd isOpen_ball
  have hV_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv V z = v z := fun z hz ↦ (hV_hasDeriv z hz).deriv
  have hf₀_harm : HarmonicOnNhd f₀ (ball (0 : ℂ) 1) :=
    harmonicOnNhd_add_conj_of_analyticOnNhd analyticOnNhd_id hV_an
  have hf₀_jac : ∀ z ∈ ball (0 : ℂ) 1, complexJacobian f₀ z = 1 - ‖v z‖ ^ 2 := by
    intro z hz
    change complexJacobian (fun w ↦ id w + conj (V w)) z = 1 - ‖v z‖ ^ 2
    rw [complexJacobian_add_conj differentiableAt_id (hV_an z hz).differentiableAt,
      deriv_id', norm_one, one_pow, hV_deriv z hz]
  have hf₀_sp : IsSensePreservingOn f₀ (ball (0 : ℂ) 1) := by
    rw [isSensePreservingOn_iff_complexJacobian_pos]
    intro z hz
    rw [hf₀_jac z hz]
    have := hv_lt z hz
    nlinarith [norm_nonneg (v z)]
  have hf₀_dil : ∀ z ∈ ball (0 : ℂ) 1, harmonicDilatation f₀ z = v z := by
    intro z hz
    change harmonicDilatation (fun w ↦ id w + conj (V w)) z = v z
    rw [harmonicDilatation_add_conj differentiableAt_id (hV_an z hz).differentiableAt,
      deriv_id', div_one, hV_deriv z hz]
  exact ⟨hV_an, hV_deriv, hf₀_harm, hf₀_sp, hf₀_jac, hf₀_dil⟩

/-- **Section 2 special case, $R$ harmonic (`Nikitin.tex:84`)**:
For a holomorphic map $v : \mathbb{D} \to \mathbb{D}$, the function $R$ associated with
$J = 1 - |v|^2$ is harmonic on $\mathbb{D} \setminus \{z : v'(z) = 0\}$. -/
theorem specialCase_auxHarmonicR_harmonic {v : ℂ → ℂ}
    (hv : AnalyticOnNhd ℂ v (ball (0 : ℂ) 1))
    (hv_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖v z‖ < 1) :
    HarmonicOnNhd (auxHarmonicR (fun w ↦ 1 - ‖v w‖ ^ 2))
      {z ∈ ball (0 : ℂ) 1 | deriv v z ≠ 0} := by
  have hw := specialCase_canonical_witness hv hv_lt
  obtain ⟨_, _, hf₀_harm, hf₀_sp, hf₀_jac, hf₀_dil⟩ := hw
  let f₀ : ℂ → ℂ := fun z ↦ z + conj (Complex.wedgeIntegral 0 z v)
  have hR_f₀ := harmonicOnNhd_auxHarmonicR_of_complexJacobian hf₀_harm hf₀_sp
  intro z hz
  have hdv_eq : deriv (harmonicDilatation f₀) z = deriv v z := by
    have hev : harmonicDilatation f₀ =ᶠ[𝓝 z] v :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz.1) hf₀_dil
    exact hev.deriv_eq
  have hz' : z ∈ {w ∈ ball (0 : ℂ) 1 | deriv (harmonicDilatation f₀) w ≠ 0} :=
    ⟨hz.1, by rw [hdv_eq]; exact hz.2⟩
  have hevR : auxHarmonicR (complexJacobian f₀) =ᶠ[𝓝 z]
      auxHarmonicR (fun w ↦ 1 - ‖v w‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hz.1] with w hw
    simp only [auxHarmonicR_apply, negLogMixedReal_apply]
    have hdz : planarWirtingerDeriv (fun y ↦ ((-Real.log (complexJacobian f₀ y) : ℝ) : ℂ)) =ᶠ[𝓝 w]
        planarWirtingerDeriv (fun y ↦ ((-Real.log (1 - ‖v y‖ ^ 2) : ℝ) : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      have hevy : (fun u ↦ ((-Real.log (complexJacobian f₀ u) : ℝ) : ℂ)) =ᶠ[𝓝 y]
          (fun u ↦ ((-Real.log (1 - ‖v u‖ ^ 2) : ℝ) : ℂ)) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with u hu
        rw [hf₀_jac u hu]
      exact hevy.planarWirtingerDeriv
    rw [hf₀_jac w hw, negLogDerivZZBar_apply, negLogDerivZZBar_apply,
      wirtingerMixedDeriv_apply, wirtingerMixedDeriv_apply, hdz.planarWirtingerDerivBar]
  exact harmonicAt_congr_main (hR_f₀ z hz') hevR

/-- **Section 2 special case, $Q = 2 S[v, z]$ (`Nikitin.tex:86`)**:
For a holomorphic map $v : \mathbb{D} \to \mathbb{D}$ and $J = 1 - |v|^2$, the auxiliary
function $Q$ equals $2 S[v, z]$ at every point $z \in \mathbb{D}$ with $v'(z) \neq 0$. -/
theorem specialCase_auxSchwarzianQ_eq {v : ℂ → ℂ}
    (hv : AnalyticOnNhd ℂ v (ball (0 : ℂ) 1))
    (hv_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖v z‖ < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hdv : deriv v z ≠ 0) :
    auxSchwarzianQ (fun w ↦ 1 - ‖v w‖ ^ 2) z = 2 * TauCeti.schwarzian v z :=
  auxSchwarzianQ_eq_two_mul_schwarzian isOpen_ball hv hv_lt
    (fun w hw ↦ negLogDerivZZBar_one_sub_norm_sq (hv w hw) (hv_lt w hw)) hz hdv

/-- **Section 2 special case, full family description (`Nikitin.tex:91-101`)**:
Let $v$ be a non-constant holomorphic function on $\mathbb{D}$ with $|v| < 1$. Then a function
$F : \mathbb{C} \to \mathbb{C}$ is sense-preserving harmonic on $\mathbb{D}$ with Jacobian
$J(z) = 1 - |v(z)|^2$ if and only if there exist $\alpha, \beta \in \mathbb{R}$,
$z_0 \in \mathbb{D}$, and $C \in \mathbb{C}$ such that $F = f_{\alpha,\beta,z_0,C}$
(`specialFamilyMember v α β z₀ C`) on $\mathbb{D}$. -/
theorem specialCase_family_iff {v : ℂ → ℂ}
    (hv : AnalyticOnNhd ℂ v (ball (0 : ℂ) 1))
    (hv_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖v z‖ < 1)
    (hv_nc : ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, v z = c)
    {F : ℂ → ℂ} :
    (HarmonicOnNhd F (ball (0 : ℂ) 1) ∧ IsSensePreservingOn F (ball (0 : ℂ) 1) ∧
      EqOn (complexJacobian F) (fun z ↦ 1 - ‖v z‖ ^ 2) (ball (0 : ℂ) 1)) ↔
      ∃ (α β : ℝ) (z₀ C : ℂ), z₀ ∈ ball (0 : ℂ) 1 ∧
        EqOn F (specialFamilyMember v α β z₀ C) (ball (0 : ℂ) 1) := by
  obtain ⟨hV_an, _, hf₀_harm, hf₀_sp, hf₀_jac, hf₀_dil⟩ :=
    specialCase_canonical_witness hv hv_lt
  let V : ℂ → ℂ := fun z ↦ Complex.wedgeIntegral 0 z v
  let f₀ : ℂ → ℂ := fun z ↦ z + conj (V z)
  have hf₀_st : HasSecondTypeJacobian f₀ := by
    rw [hasSecondTypeJacobian_iff]
    refine ⟨hf₀_harm, hf₀_sp, ?_⟩
    rw [harmonicOnNhd_log_complexJacobian_iff_const_dilatation hf₀_harm hf₀_sp]
    rintro ⟨c, hc⟩
    exact hv_nc ⟨c, fun z hz ↦ by rw [← hf₀_dil z hz]; exact hc z hz⟩
  have hmain := mainTheorem hf₀_st
  have hfam_iff : F ∈ jacobianFamily f₀ ↔
      ∃ (α β : ℝ) (z₀ C : ℂ), z₀ ∈ ball (0 : ℂ) 1 ∧
        EqOn F (specialFamilyMember v α β z₀ C) (ball (0 : ℂ) 1) := by
    rw [mem_jacobianFamily_of_decomp_iff analyticOnNhd_id hV_an (fun _ _ ↦ rfl)]
    constructor
    · rintro ⟨α, β, z₀, C, hz₀, hEq⟩
      exact ⟨α, β, z₀, C, hz₀, fun z hz ↦ by rw [specialFamilyMember_def]; exact hEq hz⟩
    · rintro ⟨α, β, z₀, C, hz₀, hEq⟩
      refine ⟨α, β, z₀, C, hz₀, fun z hz ↦ ?_⟩
      have h := hEq hz
      rw [specialFamilyMember_def] at h
      exact h
  constructor
  · rintro ⟨hF_harm, hF_sp, hF_jac⟩
    have hJ : EqOn (complexJacobian F) (complexJacobian f₀) (ball (0 : ℂ) 1) :=
      fun z hz ↦ (hF_jac hz).trans (hf₀_jac z hz).symm
    exact hfam_iff.mp (hmain.2.2 F hF_harm hF_sp hJ)
  · intro hmem
    obtain ⟨hF_harm, hF_sp, hF_jac⟩ := hmain.2.1 F (hfam_iff.mpr hmem)
    exact ⟨hF_harm, hF_sp, fun z hz ↦ (hF_jac hz).trans (hf₀_jac z hz)⟩

/-! ### First-type compatibility of the family $\mathcal{J}$ -/

/-- The four-parameter family $\mathcal{J}$ of equations (2)–(3) in `Nikitin.tex` actually
characterizes all sense-preserving harmonic functions with identical Jacobian in the *first-type*
case as well. -/
theorem mainTheorem_firstType {f : ℂ → ℂ} (hf : HasFirstTypeJacobian f) :
    f ∈ jacobianFamily f ∧
    (∀ F ∈ jacobianFamily f,
      HarmonicOnNhd F (ball (0 : ℂ) 1) ∧
      IsSensePreservingOn F (ball (0 : ℂ) 1) ∧
      EqOn (complexJacobian F) (complexJacobian f) (ball (0 : ℂ) 1)) ∧
    (∀ F : ℂ → ℂ, HarmonicOnNhd F (ball (0 : ℂ) 1) →
      IsSensePreservingOn F (ball (0 : ℂ) 1) →
      EqOn (complexJacobian F) (complexJacobian f) (ball (0 : ℂ) 1) →
      F ∈ jacobianFamily f) := by
  obtain ⟨hf_harm, hf_sp, _⟩ := hasFirstTypeJacobian_iff.mp hf
  refine ⟨mainTheorem_part1 hf_harm,
    fun F hF ↦ mainTheorem_part2 hf_sp hF,
    fun F hF_harm hF_sp hJ ↦ ?_⟩
  obtain ⟨h, a, b, hh, hh_lu, ha_lt, hfeq⟩ := theoremC_part1.mp hf
  obtain ⟨α₁, c, b', hc_lt, hFeq⟩ :=
    (theoremC_part2_sharp hh hh_lu ha_lt hfeq).mp ⟨hF_harm, hF_sp, hJ⟩
  let u : ℂ := conj c * Complex.exp (I * (α₁ : ℂ))
  have hne1 : ‖Complex.exp (I * (α₁ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α₁
  have hu_norm : ‖u‖ = ‖c‖ := by simp [u, hne1]
  have hu_lt : ‖u‖ < 1 := by rwa [hu_norm]
  let z₀ : ℂ := (u - conj a) / (1 - a * u)
  have hden_au : 1 - a * u ≠ 0 := by
    have h1 : 1 + conj (-conj a) * u ≠ 0 :=
      one_add_conj_mul_ne_zero (by simpa using ha_lt) hu_lt
    simpa [sub_eq_add_neg] using h1
  have hz₀_lt : ‖z₀‖ < 1 := by
    have hmem := discMobiusAut_mem_ball (γ := 0) (z₀ := -conj a) (w := u)
      (by rw [Metric.mem_ball, dist_zero_right]; simpa using ha_lt)
      (by rw [Metric.mem_ball, dist_zero_right]; exact hu_lt)
    rw [Metric.mem_ball, dist_zero_right, discMobiusAut_apply] at hmem
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, map_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply] at hmem
    have : (u + -conj a) / (1 + -a * u) = z₀ := by
      simp only [z₀]; ring
    rwa [this] at hmem
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; exact hz₀_lt
  have h1z₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1c_pos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have h_num_eq : conj a + z₀ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - a * u) * u := by
    have haa : a * conj a = (‖a‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hmul : (conj a + z₀) * (1 - a * u) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * u := by
      simp only [z₀]
      rw [add_mul, div_mul_cancel₀ _ hden_au]
      push_cast
      rw [← haa]
      ring
    rw [div_mul_eq_mul_div, eq_div_iff hden_au]
    exact hmul
  have h_den_eq : 1 + conj z₀ * conj a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - conj a * conj u) := by
    have hconj_den : conj (1 - a * u) = 1 - conj a * conj u := by simp
    have hconj_den_ne : 1 - conj a * conj u ≠ 0 := by
      rw [← hconj_den]; exact (map_ne_zero _).mpr hden_au
    have haa : conj a * a = (‖a‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [eq_div_iff hconj_den_ne]
    simp only [z₀, map_div₀, map_sub, map_one, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hconj_den_ne]
    push_cast
    rw [← haa]
    ring
  have h_sqrt_eq :
      ‖1 + conj z₀ * conj a‖ / Real.sqrt (1 - ‖z₀‖ ^ 2) =
        Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) := by
    have hnorm_id := norm_sq_one_add_conj_mul_sub_norm_sq_add (-conj a) u
    have h1 : ‖1 + conj (-conj a) * u‖ = ‖1 - a * u‖ := by
      congr 1; simp [sub_eq_add_neg]
    have h2 : ‖u + -conj a‖ = ‖u - conj a‖ := by
      rw [sub_eq_add_neg]
    rw [h1, h2, norm_neg, RCLike.norm_conj, hu_norm] at hnorm_id
    have h1z₀_eq : 1 - ‖z₀‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖c‖ ^ 2) / ‖1 - a * u‖ ^ 2 := by
      have hne : ‖1 - a * u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_au)
      simp only [z₀, norm_div, div_pow]
      rw [← hnorm_id, sub_div, div_self hne]
    have hnorm_den : ‖1 + conj z₀ * conj a‖ = (1 - ‖a‖ ^ 2) / ‖1 - a * u‖ := by
      rw [h_den_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg h1a_pos.le]
      have hconj_n : ‖1 - conj a * conj u‖ = ‖1 - a * u‖ := by
        have : 1 - conj a * conj u = conj (1 - a * u) := by simp
        rw [this, RCLike.norm_conj]
      rw [hconj_n]
    have hsq : (‖1 + conj z₀ * conj a‖ / Real.sqrt (1 - ‖z₀‖ ^ 2)) ^ 2 =
        (Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h1z₀_pos.le, Real.sq_sqrt (div_nonneg h1a_pos.le h1c_pos.le),
        hnorm_den, div_pow, h1z₀_eq]
      have hne : ‖1 - a * u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_au)
      field_simp [hne, h1a_pos.ne', h1c_pos.ne']
    have hL_nn : 0 ≤ ‖1 + conj z₀ * conj a‖ / Real.sqrt (1 - ‖z₀‖ ^ 2) :=
      div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [Real.sqrt_nonneg ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2))]
  let θ : ℝ := Complex.arg (1 + conj z₀ * conj a)
  let α : ℝ := α₁ - θ
  have hpolar : Complex.exp (I * (θ : ℂ)) * (‖1 + conj z₀ * conj a‖ : ℂ) =
      1 + conj z₀ * conj a := by
    have h := Complex.norm_mul_exp_arg_mul_I (1 + conj z₀ * conj a)
    rw [mul_comm, mul_comm (θ : ℂ)] at h
    exact h
  have hscale_c : ((‖1 + conj z₀ * conj a‖ : ℂ) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) =
      ((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, h_sqrt_eq]
  have hexp_a : Complex.exp (I * (α : ℂ)) * Complex.exp (I * (θ : ℂ)) =
      Complex.exp (I * (α₁ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp only [α]; push_cast; ring
  have h1_coeff :
      (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (1 + conj z₀ * conj a) =
        ((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) * Complex.exp (I * (α₁ : ℂ)) := by
    rw [← hpolar]
    calc (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
            (Complex.exp (I * (θ : ℂ)) * (‖1 + conj z₀ * conj a‖ : ℂ))
        = ((‖1 + conj z₀ * conj a‖ : ℂ) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
            (Complex.exp (I * (α : ℂ)) * Complex.exp (I * (θ : ℂ))) := by ring
      _ = ((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) *
            Complex.exp (I * (α₁ : ℂ)) := by rw [hscale_c, hexp_a]
  have h2_coeff :
      (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * conj (conj a + z₀) =
        ((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) * c := by
    have hconj_num : conj (conj a + z₀) = (1 + conj z₀ * conj a) * conj u := by
      rw [h_num_eq, h_den_eq, map_mul, map_div₀, Complex.conj_ofReal, map_sub, map_one, map_mul]
    have hconj_u : conj u = c * Complex.exp (-(I * (α₁ : ℂ))) := by
      simp only [u, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
      congr 1; simp [mul_comm, Complex.conj_I]
    have hcancel : Complex.exp (I * (α₁ : ℂ)) * Complex.exp (-(I * (α₁ : ℂ))) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hconj_num, hconj_u]
    calc (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
            ((1 + conj z₀ * conj a) * (c * Complex.exp (-(I * (α₁ : ℂ)))))
        = ((Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
            (1 + conj z₀ * conj a)) * (c * Complex.exp (-(I * (α₁ : ℂ)))) := by ring
      _ = (((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) *
            Complex.exp (I * (α₁ : ℂ))) * (c * Complex.exp (-(I * (α₁ : ℂ)))) := by rw [h1_coeff]
      _ = ((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) * c *
            (Complex.exp (I * (α₁ : ℂ)) * Complex.exp (-(I * (α₁ : ℂ)))) := by ring
      _ = ((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) * c := by rw [hcancel, mul_one]
  let h₁ : ℂ → ℂ := fun z ↦ h z + b
  let g₁ : ℂ → ℂ := fun z ↦ conj a * h z
  have hh₁_an : AnalyticOnNhd ℂ h₁ (ball (0 : ℂ) 1) := hh.add analyticOnNhd_const
  have hg₁_an : AnalyticOnNhd ℂ g₁ (ball (0 : ℂ) 1) := analyticOnNhd_const.mul hh
  have hdecomp : EqOn f (fun z ↦ h₁ z + conj (g₁ z)) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [hfeq hz]
    simp only [h₁, g₁, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [mem_jacobianFamily_of_decomp_iff hh₁_an hg₁_an hdecomp]
  let C : ℂ := b' - (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * b -
    (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * conj (z₀ * b)
  refine ⟨α, α, z₀, C, hz₀_ball, fun z hz ↦ ?_⟩
  rw [hFeq hz, jacobianFamilyMember_apply]
  dsimp only
  have hterm1 :
      (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (h₁ z + conj z₀ * g₁ z) =
        ((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) *
          (Complex.exp (I * (α₁ : ℂ)) * h z) +
        (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * b := by
    have hfac : h₁ z + conj z₀ * g₁ z = (1 + conj z₀ * conj a) * h z + b := by
      simp only [h₁, g₁]; ring
    rw [hfac, mul_add, ← mul_assoc, h1_coeff]
    ring
  have hterm2 :
      (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * conj (g₁ z + z₀ * h₁ z) =
        ((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) * (c * conj (h z)) +
        (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * conj (z₀ * b) := by
    have hfac : g₁ z + z₀ * h₁ z = (conj a + z₀) * h z + z₀ * b := by
      simp only [h₁, g₁]; ring
    rw [hfac, map_add, map_mul, mul_add, ← mul_assoc, h2_coeff]
    ring
  rw [hterm1, hterm2]
  simp only [C]
  ring

end Papers.arxiv_2509_08922
