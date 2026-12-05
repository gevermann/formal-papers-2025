module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin R. Putland, "The cycloid as
   brachistochrone: A one-page proof, from first principles, without calculus", arXiv:2507.22548
   (v1), https://arxiv.org/abs/2507.22548v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22548.BrachistochroneDescent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Uniqueness and Existence of the Least-Time Brachistochrone Path

Formalizes strict optimality, trajectory uniqueness among least-time gravitational paths, and the
combined existence, uniqueness, and least-time theorem across the entire inverted cycloid arch
$\theta_Z \in (0, 2\pi]$ ($x_Z > 0, y_Z \le 0$) for Putland (`arXiv:2507.22548v1`).

## Main declarations

- `Papers.arxiv_2507_22548.brachistochrone_eq_cycloid_of_least_time`: Any admissible gravitational
  path achieving $T = \theta_Z \sqrt{a / g}$ for $\theta_Z \in (0, 2\pi]$ coincides identically
  with `cycloidTrajectory a g` on $[0, T]$.
- `Papers.arxiv_2507_22548.brachistochrone_strict_least_time`: Any admissible gravitational
  path departing from `cycloidTrajectory a g` takes strictly greater time $T > T_{\mathrm{cyc}}$.
- `Papers.arxiv_2507_22548.brachistochrone_least_time`: Combined existence, uniqueness, and
  unconditional weak and strict least-time optimality of the inverted cycloid arch from
  $O = (0, 0)$ to any destination $Z = (x_Z, y_Z)$ with $x_Z > 0$ and $y_Z \le 0$.

## Source correspondence

- `brach2.tex` lines 81–84 and 126–154 (Path of least time).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22548

private lemma ascending_ode_eq_cycloid {a g θZ T t₂ : ℝ} {γ : ℝ → Plane}
    (ha : 0 < a) (hg : 0 < g) (hθpi : Real.pi < θZ) (hθ2pi : θZ ≤ 2 * Real.pi)
    (heq_time : T = θZ * Real.sqrt (a / g))
    (ht₂_nonneg : 0 ≤ t₂) (ht₂_lt : t₂ < T)
    (hcont : ContinuousOn γ (Set.Icc 0 T))
    (ht₂_bot : γ t₂ 1 = -2 * a)
    (hγT : γ T = invertedCycloid a θZ)
    (hstrip : ∀ t ∈ Set.Icc t₂ T, -2 * a ≤ γ t 1)
    (hnonpos : ∀ t ∈ Set.Icc t₂ T, γ t 1 ≤ 0)
    (hstrict_low : ∀ t ∈ Set.Ioo t₂ T, -2 * a < γ t 1)
    (hneg : ∀ t ∈ Set.Ioo t₂ T, γ t 1 < 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1))
    (hwf_end : wavefrontTimeLeft a g (γ T) - wavefrontTimeLeft a g (γ t₂) = T - t₂) :
    t₂ = Real.pi * Real.sqrt (a / g) ∧
    ∀ t ∈ Set.Icc t₂ T, γ t = cycloidTrajectory a g t := by
  have hu_pos : 0 < matchingHorizontalSpeed g a := matchingHorizontalSpeed_pos hg ha
  have hu_eq : matchingHorizontalSpeed g a = 2 * Real.sqrt g * Real.sqrt a := by
    rw [matchingHorizontalSpeed_eq]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (le_of_lt hg)]
    ring
  have hinv_sqrt : Real.sqrt (a / g) * Real.sqrt (g / a) = 1 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos ha hg)),
      div_mul_div_cancel₀ (ne_of_gt hg), div_self (ne_of_gt ha), Real.sqrt_one]
  have hwf_all : ∀ t ∈ Set.Icc t₂ T,
      wavefrontTimeLeft a g (γ t) - wavefrontTimeLeft a g (γ t₂) = t - t₂ := by
    intro t ht
    have hb1 : wavefrontTimeLeft a g (γ t) - wavefrontTimeLeft a g (γ t₂) ≤ t - t₂ := by
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · simp
      · exact wavefrontTimeLeft_interval_bound ha hg ht₂_nonneg (le_of_lt hpos) ht.2 hcont
          (fun s hs ↦ hstrip s ⟨hs.1, le_trans hs.2 ht.2⟩)
          (fun s hs ↦ hneg s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) hderiv
    have hb2 : wavefrontTimeLeft a g (γ T) - wavefrontTimeLeft a g (γ t) ≤ T - t := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp
      · exact wavefrontTimeLeft_interval_bound ha hg (le_trans ht₂_nonneg ht.1)
          (le_of_lt hlt) le_rfl hcont (fun s hs ↦ hstrip s ⟨le_trans ht.1 hs.1, hs.2⟩)
          (fun s hs ↦ hneg s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩) hderiv
    linarith
  let ψ : ℝ → ℝ := fun t ↦
    (2 * Real.pi - Real.arccos (1 + γ t 1 / a)) * Real.sqrt (a / g) - (t - t₂)
  have hψ_cont : ContinuousOn ψ (Set.Icc t₂ T) := by
    have h1 : ContinuousOn (fun t ↦ γ t 1) (Set.Icc t₂ T) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
        hcont).mono (Set.Icc_subset_Icc_left ht₂_nonneg)
    have h2 : ContinuousOn (fun t ↦ 1 + γ t 1 / a) (Set.Icc t₂ T) :=
      continuousOn_const.add (h1.div_const a)
    exact (((continuousOn_const.sub (Real.continuous_arccos.comp_continuousOn h2)).mul_const
      _).sub (continuousOn_id.sub continuousOn_const))
  have hψ_deriv : ∀ t ∈ Set.Ioo t₂ T, HasDerivAt ψ 0 t := by
    intro t ht
    have ht_in : t ∈ Set.Ioo 0 T := ⟨lt_of_le_of_lt ht₂_nonneg ht.1, ht.2⟩
    have hy_low := hstrict_low t ht
    have hy_neg := hneg t ht
    have hwf_d := hasDerivAt_wavefrontTimeLeft_le_one ha hg (le_of_lt hy_low) hy_neg
      (hderiv t ht_in).1 (hderiv t ht_in).2
    have hwf_zero : HasDerivAt
        (fun s ↦ wavefrontTimeLeft a g (γ s) - wavefrontTimeLeft a g (γ t₂) - (s - t₂))
        ((deriv γ t 0 + wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) /
          matchingHorizontalSpeed g a - 1) t :=
      (hwf_d.1.sub_const _).sub ((hasDerivAt_id t).sub_const t₂)
    have hnhds : (fun s ↦ wavefrontTimeLeft a g (γ s) - wavefrontTimeLeft a g (γ t₂) - (s - t₂))
        =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      linarith [hwf_all s ⟨le_of_lt hs.1, le_of_lt hs.2⟩]
    have hd0_val : (deriv γ t 0 + wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) /
        matchingHorizontalSpeed g a - 1 = 0 :=
      (hwf_zero.congr_of_eventuallyEq hnhds.symm).unique (hasDerivAt_const t (0 : ℝ))
    have hdx_eq : deriv γ t 0 =
        matchingHorizontalSpeed g a - wavefrontProfileDeriv a (γ t 1) * deriv γ t 1 := by
      rw [sub_eq_zero, div_eq_one_iff_eq (ne_of_gt hu_pos)] at hd0_val
      linarith
    have hnorm_sq : deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 = -2 * g * γ t 1 := by
      have hn := (hderiv t ht_in).2
      have hsq : ‖deriv γ t‖ ^ 2 = deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [← hsq, hn, gravitationalSpeed_eq, Real.sq_sqrt (by nlinarith)]
    have heik := wavefrontProfileDeriv_eikonal_eq ha hg (le_of_lt hy_low) hy_neg
    have hneg_2gy_ne : -2 * g * γ t 1 ≠ 0 := by nlinarith
    have hprod_eik : (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * (-2 * g * γ t 1) =
        matchingHorizontalSpeed g a ^ 2 := by
      have hu2_ne : matchingHorizontalSpeed g a ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hu_pos)
      rw [div_eq_div_iff hu2_ne hneg_2gy_ne, one_mul] at heik
      exact heik
    have hsq_lin : (matchingHorizontalSpeed g a * deriv γ t 1 -
        wavefrontProfileDeriv a (γ t 1) * (-2 * g * γ t 1)) ^ 2 = 0 := by
      have h1 : (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) *
          (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) =
          matchingHorizontalSpeed g a ^ 2 := by
        rw [hnorm_sq, hprod_eik]
      rw [hdx_eq] at h1
      have hpos_den : (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) ≠ 0 := by positivity
      have hsub1 : ((1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * deriv γ t 1 -
            wavefrontProfileDeriv a (γ t 1) * matchingHorizontalSpeed g a) ^ 2 =
          (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) *
            ((matchingHorizontalSpeed g a -
              wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) ^ 2 + deriv γ t 1 ^ 2) -
            matchingHorizontalSpeed g a ^ 2 := by ring
      have hzero_sq : ((1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * deriv γ t 1 -
            wavefrontProfileDeriv a (γ t 1) * matchingHorizontalSpeed g a) ^ 2 = 0 := by
        rw [hsub1, h1, sub_self]
      have hlin1 : (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * deriv γ t 1 -
          wavefrontProfileDeriv a (γ t 1) * matchingHorizontalSpeed g a = 0 :=
        sq_eq_zero_iff.mp hzero_sq
      have hmul_u : matchingHorizontalSpeed g a *
          ((1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * deriv γ t 1 -
            wavefrontProfileDeriv a (γ t 1) * matchingHorizontalSpeed g a) =
          (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) *
            (matchingHorizontalSpeed g a * deriv γ t 1 -
              wavefrontProfileDeriv a (γ t 1) * (-2 * g * γ t 1)) := by
        linear_combination -(wavefrontProfileDeriv a (γ t 1)) * hprod_eik.symm
      rw [hlin1, mul_zero] at hmul_u
      rcases mul_eq_zero.mp hmul_u.symm with hden0 | hlin0
      · exact absurd hden0 hpos_den
      · rw [hlin0, sq_eq_zero_iff]
    have hlin_zero : matchingHorizontalSpeed g a * deriv γ t 1 -
        wavefrontProfileDeriv a (γ t 1) * (-2 * g * γ t 1) = 0 :=
      sq_eq_zero_iff.mp hsq_lin
    have hy_deriv : HasDerivAt (fun s ↦ γ s 1) (deriv γ t 1) t :=
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        t (hderiv t ht_in).1
    have harc_deriv :=
      (hasDerivAt_arccos_one_add_div (g := g) ha hy_low hy_neg).comp t hy_deriv
    have hψ_eq_fn : ψ = fun s ↦
        2 * Real.pi * Real.sqrt (a / g) -
          Real.arccos (1 + γ s 1 / a) * Real.sqrt (a / g) - (s - t₂) := by
      ext s; dsimp only [ψ]; ring
    rw [hψ_eq_fn]
    have hψ_d : HasDerivAt
        (fun s ↦ 2 * Real.pi * Real.sqrt (a / g) -
          Real.arccos (1 + γ s 1 / a) * Real.sqrt (a / g) - (s - t₂))
        (0 - (-(1 / Real.sqrt (-γ t 1 * (2 * a + γ t 1))) * Real.sqrt (a / g)) *
          deriv γ t 1 - 1) t :=
      ((hasDerivAt_const t (2 * Real.pi * Real.sqrt (a / g))).sub harc_deriv).sub
        ((hasDerivAt_id t).sub_const t₂)
    refine hψ_d.congr_deriv ?_
    rw [zero_sub, sub_eq_zero]
    rw [wavefrontProfileDeriv_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hy_low h)] at hlin_zero
    have hneg_y : 0 < -γ t 1 := by linarith
    have h2ay : 0 < 2 * a + γ t 1 := by linarith
    have hdiv_sqrt : Real.sqrt ((2 * a + γ t 1) / -γ t 1) =
        Real.sqrt (2 * a + γ t 1) / Real.sqrt (-γ t 1) :=
      Real.sqrt_div (le_of_lt h2ay) (-γ t 1)
    have hmul_sqrt : Real.sqrt (-γ t 1 * (2 * a + γ t 1)) =
        Real.sqrt (-γ t 1) * Real.sqrt (2 * a + γ t 1) :=
      Real.sqrt_mul (le_of_lt hneg_y) (2 * a + γ t 1)
    rw [hdiv_sqrt, hu_eq] at hlin_zero
    rw [hmul_sqrt, Real.sqrt_div (le_of_lt ha)]
    have hs_g : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
    have hs_a : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    have hs_ny : Real.sqrt (-γ t 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hneg_y)
    have hs_2ay : Real.sqrt (2 * a + γ t 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2ay)
    have hsq_ny : Real.sqrt (-γ t 1) ^ 2 = -γ t 1 := Real.sq_sqrt (le_of_lt hneg_y)
    have hvy_eq : deriv γ t 1 =
        Real.sqrt (2 * a + γ t 1) * Real.sqrt (-γ t 1) * Real.sqrt g / Real.sqrt a := by
      have h1 : (2 * Real.sqrt g * Real.sqrt a) * deriv γ t 1 =
          Real.sqrt (2 * a + γ t 1) / Real.sqrt (-γ t 1) * (-2 * g * γ t 1) := by linarith
      have h2 : -2 * g * γ t 1 = 2 * (Real.sqrt g ^ 2) * (Real.sqrt (-γ t 1) ^ 2) := by
        rw [Real.sq_sqrt (le_of_lt hg), hsq_ny]; ring
      rw [h2] at h1
      field_simp at h1 ⊢
      linarith
    rw [hvy_eq]
    field_simp
  have hψ_mono : MonotoneOn ψ (Set.Icc t₂ T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₂ T) hψ_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hψ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hψ_deriv t ht).deriv])
  have hψ_anti : AntitoneOn ψ (Set.Icc t₂ T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₂ T) hψ_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hψ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hψ_deriv t ht).deriv])
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hψ_t₂ : ψ t₂ = Real.pi * Real.sqrt (a / g) := by
    dsimp only [ψ]
    rw [ht₂_bot]
    have harg : 1 + -2 * a / a = -1 := by field_simp; ring
    rw [harg, Real.arccos_neg_one, sub_self, sub_zero]
    ring
  have hψ_all : ∀ t ∈ Set.Icc t₂ T, ψ t = Real.pi * Real.sqrt (a / g) := by
    intro t ht
    have hle1 := hψ_mono ⟨le_rfl, le_of_lt ht₂_lt⟩ ht ht.1
    have hle2 := hψ_anti ⟨le_rfl, le_of_lt ht₂_lt⟩ ht ht.1
    linarith
  have ht₂_eq : t₂ = Real.pi * Real.sqrt (a / g) := by
    have hT_val := hψ_all T ⟨le_of_lt ht₂_lt, le_rfl⟩
    dsimp only [ψ] at hT_val
    rw [hγT, invertedCycloid_one_coord] at hT_val
    have harg : 1 + -a * (1 - Real.cos θZ) / a = Real.cos (2 * Real.pi - θZ) := by
      rw [Real.cos_two_pi_sub]; field_simp; ring
    rw [harg, Real.arccos_cos (by linarith) (by linarith), heq_time] at hT_val
    have h1 : (2 * Real.pi - (2 * Real.pi - θZ)) * Real.sqrt (a / g) -
        (θZ * Real.sqrt (a / g) - t₂) = t₂ := by ring
    linarith
  refine ⟨ht₂_eq, fun t ht ↦ ?_⟩
  have hψ_t := hψ_all t ht
  dsimp only [ψ] at hψ_t
  rw [ht₂_eq] at hψ_t
  have harc_eq : Real.arccos (1 + γ t 1 / a) = 2 * Real.pi - t * Real.sqrt (g / a) := by
    have hsub : (2 * Real.pi - Real.arccos (1 + γ t 1 / a)) * Real.sqrt (a / g) = t := by linarith
    have hmul : 2 * Real.pi - Real.arccos (1 + γ t 1 / a) = t * Real.sqrt (g / a) := by
      calc 2 * Real.pi - Real.arccos (1 + γ t 1 / a)
          = (2 * Real.pi - Real.arccos (1 + γ t 1 / a)) * Real.sqrt (a / g) *
              Real.sqrt (g / a) := by rw [mul_assoc, hinv_sqrt, mul_one]
        _ = t * Real.sqrt (g / a) := by rw [hsub]
    linarith
  have hy_eq : γ t 1 = cycloidTrajectory a g t 1 := by
    have hcos := congrArg Real.cos harc_eq
    have hb1 := hstrip t ht
    have hb2 := hnonpos t ht
    have hdom1 : -1 ≤ 1 + γ t 1 / a := by
      have h1 : (-2 * a) / a ≤ γ t 1 / a := div_le_div_of_nonneg_right hb1 (le_of_lt ha)
      have h2 : (-2 * a) / a = -2 := by field_simp
      linarith
    have hdom2 : 1 + γ t 1 / a ≤ 1 := by
      have h1 : γ t 1 / a ≤ 0 / a := div_le_div_of_nonneg_right hb2 (le_of_lt ha)
      rw [zero_div] at h1
      linarith
    rw [Real.cos_arccos hdom1 hdom2, Real.cos_two_pi_sub] at hcos
    rw [cycloidTrajectory_eq, invertedCycloid_one_coord]
    have hmul := congrArg (fun x ↦ a * x) hcos
    dsimp only at hmul
    have hsimp : a * (1 + γ t 1 / a) = a + γ t 1 := by field_simp
    linarith
  have hx_eq : γ t 0 = cycloidTrajectory a g t 0 := by
    have hθ_ge_pi : Real.pi ≤ t * Real.sqrt (g / a) := by
      calc Real.pi = Real.pi * Real.sqrt (a / g) * Real.sqrt (g / a) := by
            rw [mul_assoc, hinv_sqrt, mul_one]
        _ = t₂ * Real.sqrt (g / a) := by rw [ht₂_eq]
        _ ≤ t * Real.sqrt (g / a) := mul_le_mul_of_nonneg_right ht.1 (Real.sqrt_nonneg _)
    have hθ_le_2pi : t * Real.sqrt (g / a) ≤ 2 * Real.pi := by
      calc t * Real.sqrt (g / a) ≤ T * Real.sqrt (g / a) :=
            mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)
        _ = θZ * Real.sqrt (a / g) * Real.sqrt (g / a) := by rw [heq_time]
        _ = θZ := by rw [mul_assoc, hinv_sqrt, mul_one]
        _ ≤ 2 * Real.pi := hθ2pi
    have hwf_c := wavefrontTimeLeft_invertedCycloid ha hg hθ_ge_pi hθ_le_2pi
    rw [mul_assoc, mul_comm (Real.sqrt (g / a)) _, hinv_sqrt, mul_one,
      ← cycloidTrajectory_eq] at hwf_c
    have hwf_c_t₂ : wavefrontTimeLeft a g (cycloidTrajectory a g t₂) +
        a * Real.pi / matchingHorizontalSpeed g a = t₂ := by
      rw [ht₂_eq, cycloidTrajectory_eq, mul_assoc, hinv_sqrt, mul_one]
      exact wavefrontTimeLeft_invertedCycloid ha hg le_rfl (by linarith [Real.pi_pos])
    have hpt_bot : γ t₂ = vec2 (γ t₂ 0) (-2 * a) := plane_ext rfl ht₂_bot
    have hwf_bot_eq : wavefrontTimeLeft a g (γ t₂) =
        wavefrontTimeLeft a g (cycloidTrajectory a g t₂) := by
      have h1 : wavefrontTimeRight a g (γ t₂) = wavefrontTimeLeft a g (γ t₂) := by
        rw [hpt_bot, wavefrontTimeRight_at_bottom ha, wavefrontTimeLeft_at_bottom ha]
      have h2 := wavefrontTimeLeft_invertedCycloid ha hg (le_of_lt hθpi) hθ2pi
      rw [← heq_time, ← hγT] at h2
      linarith
    have hwf_eq : wavefrontTimeLeft a g (γ t) =
        wavefrontTimeLeft a g (cycloidTrajectory a g t) := by
      linarith [hwf_all t ht]
    rw [wavefrontTimeLeft_eq, wavefrontTimeLeft_eq, hy_eq,
      div_eq_div_iff (ne_of_gt hu_pos) (ne_of_gt hu_pos)] at hwf_eq
    have hsub_eq := mul_right_cancel₀ (ne_of_gt hu_pos) hwf_eq
    linarith
  exact plane_ext hx_eq hy_eq

/-- **Trajectory uniqueness across the full cycloid arch $\theta_Z \in (0, 2\pi]$**:
any admissible frictionless gravitational path $\gamma : [0, T] \to \mathbb{R}^2$ from $O = (0, 0)$
to $Z = P_a(\theta_Z)$ achieving the minimum time $T = \theta_Z \sqrt{a / g}$ coincides
identically with $\gamma_{\mathrm{cyc}}(t) = P_a(t\sqrt{g/a})$ on $[0, T]$. -/
theorem brachistochrone_eq_cycloid_of_least_time {g a θZ T : ℝ} {γ : ℝ → Plane}
    (hg : 0 < g) (ha : 0 < a) (hθ0 : 0 < θZ) (hθ2pi : θZ ≤ 2 * Real.pi)
    (hpath : IsGravitationalPath g T (invertedCycloid a θZ) γ)
    (heq_time : T = θZ * Real.sqrt (a / g)) :
    ∀ t ∈ Set.Icc 0 T, γ t = cycloidTrajectory a g t := by
  obtain ⟨hstrip, hneg_ioo⟩ :=
    interior_height_neg_of_least_time hg ha hθ0 hθ2pi hpath heq_time
  have ⟨_, hbot_imp⟩ := strip_and_bottom_of_least_time hg ha hθ0 hθ2pi hpath heq_time
  have hpath' := hpath
  rw [isGravitationalPath_iff] at hpath'
  obtain ⟨hT_pos, hcont, hγ0, hγT, hnonpos, hderiv⟩ := hpath'
  rcases le_total θZ Real.pi with hθpi | hθpi
  · refine descending_eq_cycloid ha hg hT_pos
      (by rw [heq_time]; exact mul_le_mul_of_nonneg_right hθpi (Real.sqrt_nonneg _))
      le_rfl hcont hγ0 hstrip hnonpos hneg_ioo hderiv ?_
    rw [hγT, wavefrontTimeRight_invertedCycloid ha hg (le_of_lt hθ0) hθpi, heq_time]
  · obtain ⟨tB, htB_mem, htB_eq⟩ := hbot_imp hθpi
    have htB_pos : 0 < tB := by
      rcases eq_or_lt_of_le htB_mem.1 with heq | hpos
      · exfalso; rw [← heq, hγ0, origin2_one] at htB_eq; linarith
      · exact hpos
    have hseg1 : wavefrontTimeRight a g (γ tB) - wavefrontTimeRight a g (γ 0) ≤ tB := by
      simpa using wavefrontTimeRight_interval_bound ha hg le_rfl (le_of_lt htB_pos) htB_mem.2
        hcont (fun t ht ↦ hstrip t ⟨ht.1, le_trans ht.2 htB_mem.2⟩)
        (fun t ht ↦ hneg_ioo t ⟨ht.1, lt_of_lt_of_le ht.2 htB_mem.2⟩) hderiv
    have hseg2 : wavefrontTimeLeft a g (γ T) - wavefrontTimeLeft a g (γ tB) ≤ T - tB := by
      rcases eq_or_lt_of_le htB_mem.2 with heq | hlt
      · simp [heq]
      · exact wavefrontTimeLeft_interval_bound ha hg htB_mem.1 (le_of_lt hlt) le_rfl
          hcont (fun t ht ↦ hstrip t ⟨le_trans htB_mem.1 ht.1, ht.2⟩)
          (fun t ht ↦ hneg_ioo t ⟨lt_of_le_of_lt htB_mem.1 ht.1, ht.2⟩) hderiv
    have hbot_wf : wavefrontTimeRight a g (γ tB) = wavefrontTimeLeft a g (γ tB) := by
      have hpt : γ tB = vec2 (γ tB 0) (-2 * a) := plane_ext rfl htB_eq
      rw [hpt, wavefrontTimeRight_at_bottom ha, wavefrontTimeLeft_at_bottom ha]
    have hsum_wf : wavefrontTimeLeft a g (γ T) - wavefrontTimeRight a g (γ 0) = T := by
      rw [hγ0, hγT, wavefrontTimeRight_origin ha, heq_time]
      have h := wavefrontTimeLeft_invertedCycloid ha hg hθpi hθ2pi
      have hneg_div : -(a * Real.pi) / matchingHorizontalSpeed g a =
          -(a * Real.pi / matchingHorizontalSpeed g a) := neg_div _ _
      rw [hneg_div]
      linarith
    have hseg1_eq : wavefrontTimeRight a g (γ tB) - wavefrontTimeRight a g origin2 = tB := by
      rw [hγ0] at hseg1 hsum_wf
      linarith
    have hseg2_eq : wavefrontTimeLeft a g (γ T) - wavefrontTimeLeft a g (γ tB) = T - tB := by
      rw [hγ0] at hseg1 hsum_wf
      linarith
    rcases eq_or_lt_of_le hθpi with rfl | hθ_gt_pi
    · have htB_eq_T : tB = T := by
        have h_on_tB := descending_eq_cycloid ha hg htB_pos
          (by rw [← heq_time]; exact htB_mem.2) htB_mem.2 hcont hγ0
          (fun s hs ↦ hstrip s ⟨hs.1, le_trans hs.2 htB_mem.2⟩)
          (fun s hs ↦ hnonpos s ⟨hs.1, le_trans hs.2 htB_mem.2⟩)
          (fun s hs ↦ hneg_ioo s ⟨hs.1, lt_of_lt_of_le hs.2 htB_mem.2⟩) hderiv hseg1_eq
        have hbot_tB := congrArg (fun p : Plane ↦ p 1) (h_on_tB tB ⟨le_of_lt htB_pos, le_rfl⟩)
        rw [htB_eq, cycloidTrajectory_eq, invertedCycloid_one_coord] at hbot_tB
        have hcos_neg1 : Real.cos (tB * Real.sqrt (g / a)) = -1 := by nlinarith
        have hinv_sqrt : Real.sqrt (a / g) * Real.sqrt (g / a) = 1 := by
          rw [← Real.sqrt_mul (le_of_lt (div_pos ha hg)),
            div_mul_div_cancel₀ (ne_of_gt hg), div_self (ne_of_gt ha), Real.sqrt_one]
        have hθ_le_pi : tB * Real.sqrt (g / a) ≤ Real.pi := by
          calc tB * Real.sqrt (g / a) ≤ T * Real.sqrt (g / a) :=
                mul_le_mul_of_nonneg_right htB_mem.2 (Real.sqrt_nonneg _)
            _ = Real.pi * Real.sqrt (a / g) * Real.sqrt (g / a) := by rw [heq_time]
            _ = Real.pi := by rw [mul_assoc, hinv_sqrt, mul_one]
        have harc := congrArg Real.arccos hcos_neg1
        rw [Real.arccos_cos (mul_nonneg (le_of_lt htB_pos) (Real.sqrt_nonneg _)) hθ_le_pi,
          Real.arccos_neg_one] at harc
        calc tB = tB * (Real.sqrt (a / g) * Real.sqrt (g / a)) := by rw [hinv_sqrt, mul_one]
          _ = (tB * Real.sqrt (g / a)) * Real.sqrt (a / g) := by ring
          _ = Real.pi * Real.sqrt (a / g) := by rw [harc]
          _ = T := heq_time.symm
      rw [htB_eq_T] at hseg1_eq
      exact descending_eq_cycloid ha hg hT_pos (by rw [heq_time]) le_rfl hcont hγ0 hstrip
        hnonpos hneg_ioo hderiv hseg1_eq
    · have htB_lt_T : tB < T := by
        rcases eq_or_lt_of_le htB_mem.2 with heq | hlt
        · exfalso
          rw [heq, hγT, invertedCycloid_one_coord] at htB_eq
          have hcos : Real.cos (2 * Real.pi - θZ) = -1 := by
            rw [Real.cos_two_pi_sub]; nlinarith
          have harc := congrArg Real.arccos hcos
          rw [Real.arccos_cos (by linarith) (by linarith), Real.arccos_neg_one] at harc
          linarith
        · exact hlt
      let B_up : Set ℝ := {s ∈ Set.Icc tB T | γ s 1 = -2 * a}
      have hB_up_ne : B_up.Nonempty := ⟨tB, ⟨le_rfl, le_of_lt htB_lt_T⟩, htB_eq⟩
      have hB_up_bdd : BddAbove B_up := ⟨T, fun s hs ↦ hs.1.2⟩
      have hB_up_closed : IsClosed B_up := by
        have h1 : ContinuousOn (fun s ↦ γ s 1) (Set.Icc tB T) :=
          ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
            hcont).mono (Set.Icc_subset_Icc_left htB_mem.1)
        exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      let t_up : ℝ := sSup B_up
      have ht_up_mem : t_up ∈ B_up := hB_up_closed.csSup_mem hB_up_ne hB_up_bdd
      have ht_up_lt_T : t_up < T := by
        rcases eq_or_lt_of_le ht_up_mem.1.2 with heq | hlt
        · exfalso
          have h1 := ht_up_mem.2
          rw [heq, hγT, invertedCycloid_one_coord] at h1
          have hcos : Real.cos (2 * Real.pi - θZ) = -1 := by
            rw [Real.cos_two_pi_sub]; nlinarith
          have harc := congrArg Real.arccos hcos
          rw [Real.arccos_cos (by linarith) (by linarith), Real.arccos_neg_one] at harc
          linarith
        · exact hlt
      have hstrict_up : ∀ s ∈ Set.Ioo t_up T, -2 * a < γ s 1 := by
        intro s hs
        have hle := hstrip s ⟨le_trans htB_mem.1 (le_trans ht_up_mem.1.1 (le_of_lt hs.1)),
          le_of_lt hs.2⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hmem : s ∈ B_up :=
            ⟨⟨le_trans ht_up_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩, heq.symm⟩
          have hle_sup := le_csSup hB_up_bdd hmem
          linarith [hs.1]
      have hwf_up : wavefrontTimeLeft a g (γ T) - wavefrontTimeLeft a g (γ t_up) = T - t_up := by
        have hb1 : wavefrontTimeLeft a g (γ t_up) - wavefrontTimeLeft a g (γ tB) ≤ t_up - tB := by
          rcases eq_or_lt_of_le ht_up_mem.1.1 with heq | hlt
          · simp [heq]
          · exact wavefrontTimeLeft_interval_bound ha hg htB_mem.1 (le_of_lt hlt)
              (le_of_lt ht_up_lt_T) hcont
              (fun s hs ↦ hstrip s ⟨le_trans htB_mem.1 hs.1, le_trans hs.2 (le_of_lt ht_up_lt_T)⟩)
              (fun s hs ↦ hneg_ioo s ⟨lt_of_le_of_lt htB_mem.1 hs.1,
                lt_of_lt_of_le hs.2 (le_of_lt ht_up_lt_T)⟩) hderiv
        have hb2 : wavefrontTimeLeft a g (γ T) - wavefrontTimeLeft a g (γ t_up) ≤ T - t_up :=
          wavefrontTimeLeft_interval_bound ha hg (le_trans htB_mem.1 ht_up_mem.1.1)
            (le_of_lt ht_up_lt_T) le_rfl hcont
            (fun s hs ↦ hstrip s ⟨le_trans (le_trans htB_mem.1 ht_up_mem.1.1) hs.1, hs.2⟩)
            (fun s hs ↦ hneg_ioo s ⟨lt_of_le_of_lt (le_trans htB_mem.1 ht_up_mem.1.1) hs.1, hs.2⟩)
            hderiv
        linarith
      obtain ⟨ht_up_eq, h_on_up⟩ := ascending_ode_eq_cycloid ha hg hθ_gt_pi hθ2pi heq_time
        (le_trans htB_mem.1 ht_up_mem.1.1) ht_up_lt_T hcont ht_up_mem.2 hγT
        (fun s hs ↦ hstrip s ⟨le_trans (le_trans htB_mem.1 ht_up_mem.1.1) hs.1, hs.2⟩)
        (fun s hs ↦ hnonpos s ⟨le_trans (le_trans htB_mem.1 ht_up_mem.1.1) hs.1, hs.2⟩)
        hstrict_up
        (fun s hs ↦ hneg_ioo s ⟨lt_of_le_of_lt (le_trans htB_mem.1 ht_up_mem.1.1) hs.1, hs.2⟩)
        hderiv hwf_up
      have hwf_down_up :
          wavefrontTimeRight a g (γ t_up) - wavefrontTimeRight a g origin2 = t_up := by
        have hpt_up : γ t_up = vec2 (γ t_up 0) (-2 * a) := plane_ext rfl ht_up_mem.2
        have hbot_up : wavefrontTimeRight a g (γ t_up) = wavefrontTimeLeft a g (γ t_up) := by
          rw [hpt_up, wavefrontTimeRight_at_bottom ha, wavefrontTimeLeft_at_bottom ha]
        rw [hγ0] at hsum_wf
        linarith
      have h_on_down := descending_eq_cycloid ha hg
        (by rw [ht_up_eq]; exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (div_pos ha hg)))
        (by rw [ht_up_eq]) (le_of_lt ht_up_lt_T) hcont hγ0
        (fun s hs ↦ hstrip s ⟨hs.1, le_trans hs.2 (le_of_lt ht_up_lt_T)⟩)
        (fun s hs ↦ hnonpos s ⟨hs.1, le_trans hs.2 (le_of_lt ht_up_lt_T)⟩)
        (fun s hs ↦ hneg_ioo s ⟨hs.1, lt_of_lt_of_le hs.2 (le_of_lt ht_up_lt_T)⟩)
        hderiv hwf_down_up
      intro t ht
      rcases le_total t t_up with hle | hge
      · exact h_on_down t ⟨ht.1, hle⟩
      · exact h_on_up t ⟨hge, ht.2⟩

/-- **Strict brachistochrone inequality across the full cycloid arch $\theta_Z \in (0, 2\pi]$**:
any admissible gravitational path $\gamma : [0, T] \to \mathbb{R}^2$ from $O = (0, 0)$ to
$Z = P_a(\theta_Z)$ that departs from the inverted cycloid trajectory at any instant takes
strictly greater time $T > T_{\mathrm{cyc}} = \theta_Z \sqrt{a / g}$. -/
theorem brachistochrone_strict_least_time {g a θZ T : ℝ} {γ : ℝ → Plane}
    (hg : 0 < g) (ha : 0 < a) (hθ0 : 0 < θZ) (hθ2pi : θZ ≤ 2 * Real.pi)
    (hpath : IsGravitationalPath g T (invertedCycloid a θZ) γ)
    (hne : ∃ t ∈ Set.Icc 0 (min T (θZ * Real.sqrt (a / g))),
      γ t ≠ cycloidTrajectory a g t) :
    θZ * Real.sqrt (a / g) < T := by
  have hle := brachistochrone_least_time_of_cycloid hg ha hθ0 hθ2pi hpath
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨t, ht, hneq⟩ := hne
    rw [← heq, min_self, heq] at ht
    exact hneq (brachistochrone_eq_cycloid_of_least_time hg ha hθ0 hθ2pi hpath heq.symm t ht)

/-- **Combined brachistochrone existence, uniqueness, and unconditional least-time theorem**:
for any gravitational acceleration $g > 0$ and any destination $Z = (x_Z, y_Z) \neq O$ with
$x_Z > 0$ and $y_Z \le 0$, there exists a unique generating radius $a > 0$ and rolling angle
$\theta_Z \in (0, 2\pi]$ such that the inverted cycloid arch $P_a(\theta)$ connects $O = (0, 0)$ to
$Z$, its gravitational motion $\gamma_{\mathrm{cyc}}(t) = P_a(t\sqrt{g/a})$ realizes the transit
time $T_{\mathrm{cyc}} = \theta_Z \sqrt{a / g}$, every admissible gravitational path $\gamma$
from $O$ to $Z$ takes time $T \ge T_{\mathrm{cyc}}$, equality $T = T_{\mathrm{cyc}}$ holds if and
only if $\gamma$ coincides identically with $\gamma_{\mathrm{cyc}}$ on $[0, T]$, and any path
departing from $\gamma_{\mathrm{cyc}}$ takes strictly greater time $T > T_{\mathrm{cyc}}$. -/
theorem brachistochrone_least_time {g xZ yZ : ℝ}
    (hg : 0 < g) (hxZ : 0 < xZ) (hyZ : yZ ≤ 0) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ 2 * Real.pi ∧
      invertedCycloid p.1 p.2 = vec2 xZ yZ ∧
      let T_cyc := p.2 * Real.sqrt (p.1 / g)
      IsGravitationalPath g T_cyc (vec2 xZ yZ) (cycloidTrajectory p.1 g) ∧
      (∀ T : ℝ, ∀ γ : ℝ → Plane, IsGravitationalPath g T (vec2 xZ yZ) γ →
        T_cyc ≤ T ∧
        (T = T_cyc ↔ ∀ t ∈ Set.Icc 0 T, γ t = cycloidTrajectory p.1 g t) ∧
        ((∃ t ∈ Set.Icc 0 (min T T_cyc), γ t ≠ cycloidTrajectory p.1 g t) →
          T_cyc < T)) := by
  obtain ⟨⟨a, θZ⟩, ⟨ha, hθ0, hθ2pi, hZ⟩, huniq⟩ :=
    existsUnique_invertedCycloid_through hxZ hyZ
  refine ⟨(a, θZ), ⟨ha, hθ0, hθ2pi, hZ, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [← hZ]
    exact cycloidTrajectory_isGravitationalPath ha hg hθ0
  · intro T γ hpath
    dsimp only
    rw [← hZ] at hpath
    have hweak := brachistochrone_least_time_of_cycloid hg ha hθ0 hθ2pi hpath
    refine ⟨hweak, ⟨fun heq ↦ brachistochrone_eq_cycloid_of_least_time hg ha hθ0 hθ2pi
      hpath heq, fun hall ↦ ?_⟩, fun hne ↦ brachistochrone_strict_least_time hg ha hθ0
      hθ2pi hpath hne⟩
    have hpath' := hpath
    rw [isGravitationalPath_iff] at hpath'
    obtain ⟨hT_pos, _, _, hγT, _, _⟩ := hpath'
    have hcycT := hall T ⟨le_of_lt hT_pos, le_rfl⟩
    rw [hγT, cycloidTrajectory_eq] at hcycT
    have hpt_eq : invertedCycloid a (T * Real.sqrt (g / a)) = invertedCycloid a θZ :=
      hcycT.symm
    have hinv : Real.sqrt (a / g) * Real.sqrt (g / a) = 1 := by
      rw [← Real.sqrt_mul (le_of_lt (div_pos ha hg)),
        div_mul_div_cancel₀ (ne_of_gt hg), div_self (ne_of_gt ha), Real.sqrt_one]
    have hθ_pos_T : 0 < T * Real.sqrt (g / a) :=
      mul_pos hT_pos (Real.sqrt_pos.mpr (div_pos hg ha))
    have hθ_le_T : T * Real.sqrt (g / a) ≤ 2 * Real.pi := by
      by_contra hgt
      push Not at hgt
      have hx_eq_T := congrArg (fun p : Plane ↦ p 0) hcycT
      rw [invertedCycloid_zero_coord, invertedCycloid_zero_coord] at hx_eq_T
      have hk : ∀ u v : ℝ, u ≤ v → u - Real.sin u ≤ v - Real.sin v := by
        intro u v huv
        have hmono : Monotone (fun r : ℝ ↦ r - Real.sin r) := by
          refine monotone_of_deriv_nonneg (by fun_prop) (fun r ↦ ?_)
          have hd : HasDerivAt (fun r : ℝ ↦ r - Real.sin r) (1 - Real.cos r) r :=
            (hasDerivAt_id r).sub (Real.hasDerivAt_sin r)
          rw [hd.deriv]
          linarith [Real.cos_le_one r]
        exact hmono huv
      have hk_2pi : ∀ u : ℝ, 2 * Real.pi < u → 2 * Real.pi < u - Real.sin u := by
        intro u hu
        have hu_mid : 2 * Real.pi < min u (2 * Real.pi + Real.pi) :=
          lt_min hu (by linarith [Real.pi_pos])
        let m := min u (2 * Real.pi + Real.pi)
        have hm1 : 2 * Real.pi - Real.sin (2 * Real.pi) < m - Real.sin m := by
          have hstrict : StrictMonoOn (fun r : ℝ ↦ r - Real.sin r) (Set.Icc (2 * Real.pi) m) := by
            refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) (fun r hr ↦ ?_)
            rw [interior_Icc] at hr
            have hd : HasDerivAt (fun r : ℝ ↦ r - Real.sin r) (1 - Real.cos r) r :=
              (hasDerivAt_id r).sub (Real.hasDerivAt_sin r)
            rw [hd.deriv]
            have hcos_lt : Real.cos r < 1 := by
              rw [← Real.cos_sub_two_pi r]
              have hlt1 : Real.cos (r - 2 * Real.pi) < Real.cos 0 :=
                Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
                  ⟨by linarith [hr.1],
                    by have := min_le_right u (2 * Real.pi + Real.pi); linarith [hr.2]⟩
                  (by linarith [hr.1])
              rwa [Real.cos_zero] at hlt1
            linarith
          exact hstrict ⟨le_rfl, le_of_lt hu_mid⟩ ⟨le_of_lt hu_mid, le_rfl⟩ hu_mid
        have hm2 : m - Real.sin m ≤ u - Real.sin u := hk m u (min_le_left _ _)
        rw [Real.sin_two_pi, sub_zero] at hm1
        linarith
      have hsub_gt := hk_2pi (T * Real.sqrt (g / a)) hgt
      have hsub_le_2pi : θZ - Real.sin θZ ≤ 2 * Real.pi := by
        have h1 := hk θZ (2 * Real.pi) hθ2pi
        rwa [Real.sin_two_pi, sub_zero] at h1
      nlinarith
    have huniq_param := huniq (a, T * Real.sqrt (g / a))
      ⟨ha, hθ_pos_T, hθ_le_T, hpt_eq.trans hZ⟩
    have hθ_eq := congrArg Prod.snd huniq_param
    dsimp only at hθ_eq
    calc T = T * (Real.sqrt (a / g) * Real.sqrt (g / a)) := by rw [hinv, mul_one]
      _ = (T * Real.sqrt (g / a)) * Real.sqrt (a / g) := by ring
      _ = θZ * Real.sqrt (a / g) := by rw [hθ_eq]
  · intro ⟨a', θ'⟩ ⟨ha', hθ'0, hθ'2pi, hZ', _⟩
    exact huniq (a', θ') ⟨ha', hθ'0, hθ'2pi, hZ'⟩

end Papers.arxiv_2507_22548
