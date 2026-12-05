module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duttatreya, Ipsika Mohanty, Sanjib Dey,
   "Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment",
   arXiv:2511.09990 (v1), https://arxiv.org/abs/2511.09990v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170298. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09990.ContinuumDecoherence

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Section 5: General-Angle Inferiority and Positive-Temperature Large-Time Asymptotics

Formalizes the remaining asymptotic results of Section 5 of Duttatreya, Mohanty, and Dey
(`arXiv:2511.09990v1`, `NH_open.tex`, lines 239 and 259, and Figs. 1c and 5), under standard Lean
axioms:

* **Arbitrary non-orthogonal angle inferiority (`Fig. 5`, `NH_open.tex:239, 259`)**: for every
  interaction angle $\theta$ with $\cos\theta \ne 0$ (including $\theta = \pi/3, 2\pi/3, 3\pi/4$),
  $\Lambda(t)$ admits a positive lower bound as $\zeta \to \infty$, $e^{-\Lambda(t)}$ does not
  converge to $1$, and $\theta = \pi/2$ strictly outperforms $\theta$ for all sufficiently large
  $\zeta$.
* **Positive-temperature large-$t$ linear thermal rate (`NH_open.tex:239`, `Fig. 1c`)**: at
  $\theta = 0, \pi$ and $\delta = 1$ ($\zeta > 0$) with $K, T > 0$,
  $\Lambda(t) / t \to 4 K T E_1^2 \mathcal{A} (\sqrt{\zeta} + \zeta^{-1/2})
  \int_0^\infty \frac{\sin^2 u}{u^2}\,du$ as $t \to \infty$, implying that for $\zeta > 1$ the
  both-non-Hermitian configuration eventually has strictly larger $\Lambda(t)$ (and smaller
  $e^{-\Lambda(t)}$) than the system-only non-Hermitian configuration ($\zeta = 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09990

open MeasureTheory Filter Set Real
open scoped Topology

/-! ### 1. Private Helpers from Continuum Bracket and Sine-Fourth Bounds -/

private theorem decoherenceBracket_lower_sq (ω Γ ζ δ θ t : ℝ) :
    (2 * ω * (ζ * Real.cos θ ^ 2 + δ * Real.sin θ ^ 2) * Real.sin (Γ * t / 2) ^ 2) ^ 2 ≤
      (ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
          (4 * ω ^ 2 * Real.sin (Γ * t / 2) ^ 4) +
        Γ ^ 2 * Real.sin (Γ * t) ^ 2 +
        4 * Γ * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
          Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t) := by
  rw [decoherenceBracket_eq_sq_add_sq]
  set a : ℝ :=
    2 * ω * ζ * Real.cos θ * Real.sin (Γ * t / 2) ^ 2 - Γ * Real.sin θ * Real.sin (Γ * t)
  set b : ℝ :=
    2 * ω * δ * Real.sin θ * Real.sin (Γ * t / 2) ^ 2 + Γ * Real.cos θ * Real.sin (Γ * t)
  have hproj : a * Real.cos θ + b * Real.sin θ =
      2 * ω * (ζ * Real.cos θ ^ 2 + δ * Real.sin θ ^ 2) * Real.sin (Γ * t / 2) ^ 2 := by
    dsimp [a, b]; ring
  rw [← hproj]
  have hid : (a * Real.cos θ + b * Real.sin θ) ^ 2 + (a * Real.sin θ - b * Real.cos θ) ^ 2 =
      a ^ 2 + b ^ 2 := by
    calc (a * Real.cos θ + b * Real.sin θ) ^ 2 + (a * Real.sin θ - b * Real.cos θ) ^ 2
        = (a ^ 2 + b ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  linarith [sq_nonneg (a * Real.sin θ - b * Real.cos θ)]

private theorem sin_abs_mul_sq {c t ω : ℝ} :
    Real.sin (c * |t| * ω / 2) ^ 2 = Real.sin (c * ω * t / 2) ^ 2 := by
  rcases abs_choice t with h | h
  · rw [h, mul_right_comm c t ω]
  · rw [h, show c * -t * ω / 2 = -(c * ω * t / 2) by ring, Real.sin_neg, neg_sq]

private theorem three_fourths_le_integral_four_sin_pow_four {L : ℝ} (hL : 3 ≤ L) :
    (3 / 4 : ℝ) ≤ ∫ ω in (1 : ℝ)..2, 4 * Real.sin (L * ω) ^ 4 := by
  have hL_pos : 0 < L := by linarith
  have hint_cos (k : ℝ) (hk : 0 < k) : |∫ ω in (1 : ℝ)..2, Real.cos (k * ω)| ≤ 2 / k := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos hk.ne', integral_cos, smul_eq_mul,
      abs_mul, abs_inv, abs_of_pos hk, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (by linarith [Real.abs_sin_le_one (k * 2), Real.abs_sin_le_one (k * 1)])) hk.le
  have hcongr : ∀ ω ∈ Set.uIcc (1 : ℝ) 2, 4 * Real.sin (L * ω) ^ 4 =
      3 / 2 - 2 * Real.cos (2 * L * ω) + 1 / 2 * Real.cos (4 * L * ω) := fun ω _ ↦ by
    have h1 := Real.sin_sq_eq_half_sub (L * ω)
    have h2 : Real.cos (2 * (2 * L * ω)) = 2 * Real.cos (2 * L * ω) ^ 2 - 1 := Real.cos_two_mul _
    rw [show 2 * (L * ω) = 2 * L * ω by ring] at h1
    rw [show 4 * L * ω = 2 * (2 * L * ω) by ring, h2,
      show 4 * Real.sin (L * ω) ^ 4 = 4 * (Real.sin (L * ω) ^ 2) ^ 2 by ring, h1]
    ring
  have hci (a k : ℝ) : IntervalIntegrable (fun ω ↦ a * Real.cos (k * ω)) volume 1 2 :=
    (by fun_prop : Continuous fun ω ↦ a * Real.cos (k * ω)).intervalIntegrable 1 2
  have hval : ∫ ω in (1 : ℝ)..2, 4 * Real.sin (L * ω) ^ 4 =
      3 / 2 - 2 * (∫ ω in (1 : ℝ)..2, Real.cos (2 * L * ω)) +
        1 / 2 * (∫ ω in (1 : ℝ)..2, Real.cos (4 * L * ω)) := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add
        ((continuous_const.intervalIntegrable 1 2).sub (hci 2 (2 * L))) (hci (1 / 2) (4 * L)),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 1 2) (hci 2 (2 * L)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]; norm_num
  have h9 : 2 * (2 / (2 * L)) + 1 / 2 * (2 / (4 * L)) ≤ 3 / 4 := by
    rw [show 2 * (2 / (2 * L)) + 1 / 2 * (2 / (4 * L)) = 9 / (4 * L) by field_simp; ring,
      div_le_iff₀ (by positivity)]; linarith
  linarith [(abs_le.mp (hint_cos (2 * L) (by positivity))).2,
    (abs_le.mp (hint_cos (4 * L) (by positivity))).1]

/-! ### 2. Part A: Arbitrary `Real.cos θ ≠ 0` Asymptotic Inferiority (`Fig. 5`) -/

/-- Uniform positive lower bound on `decoherenceFactor` as `ζ → ∞` for any `θ` with `cos θ ≠ 0`. -/
theorem exists_lower_bound_decoherenceFactor_of_cos_ne_zero {E1 δ θ A Ω K T t : ℝ}
    (hcos : Real.cos θ ≠ 0) (ht : t ≠ 0) (hE1 : E1 ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (hδ : 0 < δ) :
    ∃ c > 0, ∀ᶠ ζ in Filter.atTop, c ≤ decoherenceFactor E1 ζ δ θ A Ω K T t := by
  set m₀ := E1 ^ 2 * Real.cos θ ^ 4 * A * Real.exp (-2 / Ω) / δ ^ 2
  have hm₀ : 0 < m₀ := by positivity
  refine ⟨(3 / 4 : ℝ) * m₀, by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨max 1 (36 / (δ * t ^ 2)), fun ζ hζ0 ↦ ?_⟩
  have hζ : 0 < ζ := zero_lt_one.trans_le ((le_max_left _ _).trans hζ0)
  set L := Real.sqrt (ζ * δ) * |t| / 2
  have hL3 : 3 ≤ L := by
    have h36 := (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hζ0)
    nlinarith [show 0 ≤ L by positivity, show 9 ≤ L ^ 2 by
      dsimp [L]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]; linarith]
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ h ↦ zero_lt_one.trans h.1
  have hint := decoherenceIntegrand_integrableOn (E1 := E1) (θ := θ) (A := A) (t := t)
    hζ hδ hΩ hK hT
  have hci : Continuous fun ω : ℝ ↦ m₀ * (4 * Real.sin (L * ω) ^ 4) := by fun_prop
  have hIoc : (3 / 4 : ℝ) * m₀ ≤ ∫ ω in Set.Ioc 1 2, m₀ * (4 * Real.sin (L * ω) ^ 4) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_const_mul, mul_comm (3 / 4 : ℝ) m₀]
    exact mul_le_mul_of_nonneg_left (three_fourths_le_integral_four_sin_pow_four hL3) hm₀.le
  rw [decoherenceFactor_apply]
  refine (hIoc.trans (setIntegral_mono_on (hci.intervalIntegrable 1 2).1 (hint.mono_set hsub)
    measurableSet_Ioc fun ω ⟨hω1, hω2⟩ ↦ ?_)).trans (setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ω (hω : 0 < ω) ↦
        decoherenceIntegrand_nonneg hA.le hK.le hT.le hω.le) hsub.eventuallySubset)
  have hω : 0 < ω := zero_lt_one.trans hω1
  set Γ := Real.sqrt (ζ * δ) * ω
  have hsin_eq : Real.sin (L * ω) ^ 4 = Real.sin (Γ * t / 2) ^ 4 := by
    rw [show L * ω = Real.sqrt (ζ * δ) * |t| * ω / 2 by dsimp [L]; ring,
      show Γ * t / 2 = Real.sqrt (ζ * δ) * ω * t / 2 from rfl,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sin_abs_mul_sq]
  have hbr : 4 * ω ^ 2 * ζ ^ 2 * Real.cos θ ^ 4 * Real.sin (Γ * t / 2) ^ 4 ≤
      (ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) *
          (4 * ω ^ 2 * Real.sin (Γ * t / 2) ^ 4) +
        Γ ^ 2 * Real.sin (Γ * t) ^ 2 +
        4 * Γ * ω * (δ - ζ) * Real.cos θ * Real.sin θ *
          Real.sin (Γ * t / 2) ^ 2 * Real.sin (Γ * t) := by
    have h1 : 2 * ω * (ζ * Real.cos θ ^ 2) * Real.sin (Γ * t / 2) ^ 2 ≤
        2 * ω * (ζ * Real.cos θ ^ 2 + δ * Real.sin θ ^ 2) * Real.sin (Γ * t / 2) ^ 2 := by
      gcongr; exact le_add_of_nonneg_right (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    have heq : (2 * ω * (ζ * Real.cos θ ^ 2) * Real.sin (Γ * t / 2) ^ 2) ^ 2 =
        4 * ω ^ 2 * ζ ^ 2 * Real.cos θ ^ 4 * Real.sin (Γ * t / 2) ^ 4 := by ring
    rw [heq] at hsq
    exact hsq.trans (decoherenceBracket_lower_sq ω Γ ζ δ θ t)
  have hΓ4 : Γ ^ 4 = ζ ^ 2 * δ ^ 2 * ω ^ 4 := by
    dsimp [Γ]
    rw [mul_pow, show Real.sqrt (ζ * δ) ^ 4 = (Real.sqrt (ζ * δ) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (mul_pos hζ hδ).le]
    ring
  have hpre : m₀ * (4 * Real.sin (L * ω) ^ 4) ≤
      (2 * E1 ^ 2 / Γ ^ 4) * ohmicSpectralDensity A Ω ω *
        (4 * ω ^ 2 * ζ ^ 2 * Real.cos θ ^ 4 * Real.sin (Γ * t / 2) ^ 4) := by
    rw [ohmicSpectralDensity_apply, hΓ4, hsin_eq]
    have hle : m₀ ≤ 2 * E1 ^ 2 * Real.cos θ ^ 4 * A * Real.exp (-ω / Ω) / (δ ^ 2 * ω) := by
      calc m₀ = 2 * E1 ^ 2 * Real.cos θ ^ 4 * A * Real.exp (-2 / Ω) / (δ ^ 2 * 2) := by
            dsimp [m₀]; ring
        _ ≤ 2 * E1 ^ 2 * Real.cos θ ^ 4 * A * Real.exp (-ω / Ω) / (δ ^ 2 * ω) := by gcongr
    have heq : (2 * E1 ^ 2 / (ζ ^ 2 * δ ^ 2 * ω ^ 4)) * (A * ω * Real.exp (-ω / Ω)) *
          (4 * ω ^ 2 * ζ ^ 2 * Real.cos θ ^ 4 * Real.sin (Γ * t / 2) ^ 4) =
        (2 * E1 ^ 2 * Real.cos θ ^ 4 * A * Real.exp (-ω / Ω) / (δ ^ 2 * ω)) *
          (4 * Real.sin (Γ * t / 2) ^ 4) := by
      field_simp [hζ.ne', hδ.ne', hω.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hcoth : 1 ≤ Real.coth (ω / (2 * K * T)) :=
    (Real.one_lt_coth_of_pos (div_pos hω (mul_pos (mul_pos two_pos hK) hT))).le
  have hohmic_nn : 0 ≤ ohmicSpectralDensity A Ω ω := ohmicSpectralDensity_nonneg hA.le hω.le
  have hpre_nn : 0 ≤ (2 * E1 ^ 2 / Γ ^ 4) * ohmicSpectralDensity A Ω ω :=
    mul_nonneg (by positivity) hohmic_nn
  rw [decoherenceIntegrand_apply]
  change _ ≤ (2 * E1 ^ 2 / Γ ^ 4) * ohmicSpectralDensity A Ω ω * _ * Real.coth (ω / (2 * K * T))
  refine (hpre.trans_eq (mul_one _).symm).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hbr hpre_nn) hcoth zero_le_one
    (mul_nonneg hpre_nn ((by positivity :
      0 ≤ 4 * ω ^ 2 * ζ ^ 2 * Real.cos θ ^ 4 * Real.sin (Γ * t / 2) ^ 4).trans hbr))

/-- For any `θ` with `cos θ ≠ 0`, `coherenceDecay` does NOT tend to `1` as `ζ → ∞` (`Fig. 5`). -/
theorem not_tendsto_coherenceDecay_atTop_one_of_cos_ne_zero {E1 δ θ A Ω K T t : ℝ}
    (hcos : Real.cos θ ≠ 0) (ht : t ≠ 0) (hE1 : E1 ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (hδ : 0 < δ) :
    ¬ Filter.Tendsto (fun ζ ↦ coherenceDecay E1 ζ δ θ A Ω K T t) Filter.atTop (𝓝 1) := by
  intro hlim
  obtain ⟨c, hc, hlb⟩ :=
    exists_lower_bound_decoherenceFactor_of_cos_ne_zero hcos ht hE1 hA hΩ hK hT hδ
  have h1 : 1 ≤ Real.exp (-c) := le_of_tendsto hlim (hlb.mono fun ζ hζ ↦ by
    rw [coherenceDecay_apply, Real.exp_le_exp, neg_le_neg_iff]; exact hζ)
  rw [← Real.exp_zero, Real.exp_le_exp] at h1
  linarith

/-- For any `θ` with `cos θ ≠ 0`, `decoherenceFactor` at `θ = π / 2` eventually strictly beats
that at `θ` as `ζ → ∞` (`Fig. 5`). -/
theorem eventually_decoherenceFactor_pi_div_two_lt_of_cos_ne_zero {E1 δ θ A Ω K T t : ℝ}
    (hcos : Real.cos θ ≠ 0) (ht : t ≠ 0) (hE1 : E1 ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (hδ : 0 < δ) :
    ∀ᶠ ζ in Filter.atTop,
      decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t <
        decoherenceFactor E1 ζ δ θ A Ω K T t := by
  obtain ⟨c, hc, hlb⟩ :=
    exists_lower_bound_decoherenceFactor_of_cos_ne_zero hcos ht hE1 hA hΩ hK hT hδ
  have hlim : Filter.Tendsto (fun ζ ↦ decoherenceFactor E1 ζ δ (Real.pi / 2) A Ω K T t)
      Filter.atTop (𝓝 0) :=
    tendsto_decoherenceFactor_pi_div_two_atTop hδ hA.le hΩ hK hT
  filter_upwards [hlim.eventually (gt_mem_nhds hc), hlb] with ζ hlt hge
  exact hlt.trans_le hge

/-- For any `θ` with `cos θ ≠ 0`, `coherenceDecay` at `θ` is eventually strictly smaller than at
`θ = π / 2` as `ζ → ∞` (`Fig. 5`). -/
theorem eventually_coherenceDecay_lt_pi_div_two_of_cos_ne_zero {E1 δ θ A Ω K T t : ℝ}
    (hcos : Real.cos θ ≠ 0) (ht : t ≠ 0) (hE1 : E1 ≠ 0)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) (hδ : 0 < δ) :
    ∀ᶠ ζ in Filter.atTop,
      coherenceDecay E1 ζ δ θ A Ω K T t <
        coherenceDecay E1 ζ δ (Real.pi / 2) A Ω K T t := by
  filter_upwards [eventually_decoherenceFactor_pi_div_two_lt_of_cos_ne_zero
    hcos ht hE1 hA hΩ hK hT hδ] with ζ hlt
  rw [coherenceDecay_apply, coherenceDecay_apply, Real.exp_lt_exp, neg_lt_neg_iff]
  exact hlt

/-- Asymptotic inferiority of the non-orthogonal angles `θ ∈ {π / 3, 2 * π / 3, 3 * π / 4}`
plotted in `Fig. 5` (`Fig2b.png`, `NH_open.tex:239, 259`) relative to `θ = π / 2`. -/
theorem eventually_coherenceDecay_lt_pi_div_two_fig5_angles {E1 δ A Ω K T t : ℝ}
    (ht : t ≠ 0) (hE1 : E1 ≠ 0) (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (hδ : 0 < δ) :
    ∀ θ ∈ ({Real.pi / 3, 2 * Real.pi / 3, 3 * Real.pi / 4} : Set ℝ),
      (∀ᶠ ζ in Filter.atTop,
        coherenceDecay E1 ζ δ θ A Ω K T t <
          coherenceDecay E1 ζ δ (Real.pi / 2) A Ω K T t) ∧
      ¬ Filter.Tendsto (fun ζ ↦ coherenceDecay E1 ζ δ θ A Ω K T t) Filter.atTop (𝓝 1) := by
  intro θ hθ
  have hcos : Real.cos θ ≠ 0 := by
    rcases hθ with rfl | rfl | rfl
    · rw [Real.cos_pi_div_three]; norm_num
    · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    · rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
      exact neg_ne_zero.mpr (by positivity)
  exact ⟨eventually_coherenceDecay_lt_pi_div_two_of_cos_ne_zero hcos ht hE1 hA hΩ hK hT hδ,
    not_tendsto_coherenceDecay_atTop_one_of_cos_ne_zero hcos ht hE1 hA hΩ hK hT hδ⟩

/-- Concrete non-vacuous witness at `Fig. 5`'s parameter values (`E1 = 1, t = 10, δ = 1, A = 1,
Ω = 1/10, K = 1, T = 300`, `NH_open.tex:235, 241`) for `θ ∈ {π / 3, 2 * π / 3, 3 * π / 4}`. -/
theorem fig5_angles_asymptotic_inferiority_witness :
    ∀ θ ∈ ({Real.pi / 3, 2 * Real.pi / 3, 3 * Real.pi / 4} : Set ℝ),
      (∀ᶠ ζ in Filter.atTop,
        coherenceDecay 1 ζ 1 θ 1 (1 / 10) 1 300 10 <
          coherenceDecay 1 ζ 1 (Real.pi / 2) 1 (1 / 10) 1 300 10) ∧
      ¬ Filter.Tendsto (fun ζ ↦ coherenceDecay 1 ζ 1 θ 1 (1 / 10) 1 300 10)
        Filter.atTop (𝓝 1) :=
  eventually_coherenceDecay_lt_pi_div_two_fig5_angles
    (by norm_num) one_ne_zero one_pos (by norm_num) one_pos (by norm_num) one_pos

/-! ### 3. Part B: Positive-Temperature Large-`t` Linear Thermal Rate at $\theta = 0, \pi$ -/

/-- The improper Dirichlet-squared integral $\int_0^\infty \frac{\sin^2 u}{u^2}\,du$. -/
def sincSqIntegral : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.sin u ^ 2 / u ^ 2

/-- Unapplied definitional equality for `sincSqIntegral`. -/
theorem sincSqIntegral_def :
    sincSqIntegral = ∫ u in Set.Ioi (0 : ℝ), Real.sin u ^ 2 / u ^ 2 := by rfl

private theorem integrableOn_sin_mul_sq_div_sq (a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.sin (a * u) ^ 2 / u ^ 2) (Set.Ioi 0) := by
  have hmeas : Measurable (fun u : ℝ ↦ Real.sin (a * u) ^ 2 / u ^ 2) := by fun_prop
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.sin (a * u) ^ 2 / u ^ 2) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := a ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨hu0, _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq : Real.sin (a * u) ^ 2 ≤ a ^ 2 * u ^ 2 := by
      simpa [mul_pow] using Real.sin_sq_le_sq (x := a * u)
    exact (div_le_iff₀ (sq_pos_of_pos hu0)).mpr hsq
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.sin (a * u) ^ 2 / u ^ 2) (Set.Ioi 1) := by
    have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hrpow.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu1 : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show u ^ (-2 : ℝ) = 1 / u ^ 2 by rw [Real.rpow_neg hu0.le, ← one_div]; norm_num]
    exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg u)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

private theorem integrableOn_sin_sq_div_sq :
    IntegrableOn (fun u : ℝ ↦ Real.sin u ^ 2 / u ^ 2) (Set.Ioi 0) := by
  simpa using integrableOn_sin_mul_sq_div_sq 1

private theorem integrableOn_sin_fourth_half_div_sq :
    IntegrableOn (fun u : ℝ ↦ Real.sin (u / 2) ^ 4 / u ^ 2) (Set.Ioi 0) := by
  have hmeas : Measurable (fun u : ℝ ↦ Real.sin (u / 2) ^ 4 / u ^ 2) := by fun_prop
  refine (integrableOn_sin_mul_sq_div_sq (1 / 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), show (1 / 2 : ℝ) * u = u / 2 by ring]
  have h4 : Real.sin (u / 2) ^ 4 ≤ Real.sin (u / 2) ^ 2 := by
    calc Real.sin (u / 2) ^ 4 = Real.sin (u / 2) ^ 2 * Real.sin (u / 2) ^ 2 := by ring
      _ ≤ Real.sin (u / 2) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (sq_nonneg _)
      _ = Real.sin (u / 2) ^ 2 := mul_one _
  exact div_le_div_of_nonneg_right h4 (sq_nonneg u)

/-- Strict positivity $0 < \int_0^\infty \frac{\sin^2 u}{u^2}\,du$. -/
theorem sincSqIntegral_pos : 0 < sincSqIntegral := by
  set a : ℝ := Real.pi / 2
  have ha : 0 < a := Real.pi_div_two_pos
  have hsub : Set.Ioo (0 : ℝ) a ⊆ Set.Ioi 0 := fun _ h ↦ h.1
  set c : ℝ := (2 / Real.pi) ^ 2
  have hc : 0 < c := by positivity
  have hconst : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo 0 a) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hle : ∀ u ∈ Set.Ioo (0 : ℝ) a, c ≤ Real.sin u ^ 2 / u ^ 2 := by
    intro u ⟨hu0, hua⟩
    have hjor : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu0.le hua.le
    have hsq : c * u ^ 2 ≤ Real.sin u ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hjor 2
      dsimp [c]; linarith
    exact (le_div_iff₀ (sq_pos_of_pos hu0)).mpr hsq
  have hIoo : a * c ≤ ∫ u in Set.Ioo 0 a, Real.sin u ^ 2 / u ^ 2 := by
    have hmono := setIntegral_mono_on hconst (integrableOn_sin_sq_div_sq.mono_set hsub)
      measurableSet_Ioo hle
    have hval : ∫ _ in Set.Ioo (0 : ℝ) a, c = a * c := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ha.le, sub_zero]
    rwa [hval] at hmono
  have hmono_set : ∫ u in Set.Ioo 0 a, Real.sin u ^ 2 / u ^ 2 ≤
      ∫ u in Set.Ioi 0, Real.sin u ^ 2 / u ^ 2 := by
    refine setIntegral_mono_set integrableOn_sin_sq_div_sq ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    positivity
  rw [sincSqIntegral_def]
  exact (mul_pos ha hc).trans_le (hIoo.trans hmono_set)

/-- Exact identity $\int_0^\infty \frac{\sin^4(u/2)}{u^2}\,du = \frac{1}{4}\int_0^\infty
\frac{\sin^2 u}{u^2}\,du$. -/
theorem integral_sin_fourth_half_div_sq :
    (∫ u in Set.Ioi (0 : ℝ), Real.sin (u / 2) ^ 4 / u ^ 2) = sincSqIntegral / 4 := by
  have hf1 : IntegrableOn (fun u : ℝ ↦ Real.sin u ^ 2 / u ^ 2) (Set.Ioi 0) :=
    integrableOn_sin_sq_div_sq
  have hf2 : IntegrableOn (fun u : ℝ ↦ Real.sin (u / 2) ^ 2 / u ^ 2) (Set.Ioi 0) := by
    simpa [one_div, div_eq_inv_mul] using integrableOn_sin_mul_sq_div_sq (1 / 2)
  have hhalf : (∫ u in Set.Ioi (0 : ℝ), Real.sin (u / 2) ^ 2 / u ^ 2) = sincSqIntegral / 2 := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun v : ℝ ↦ Real.sin v ^ 2 / v ^ 2) 0 (by norm_num : (0 : ℝ) < 1 / 2)
    have heq : (fun u : ℝ ↦ Real.sin (u / 2) ^ 2 / u ^ 2) =
        fun u : ℝ ↦ (1 / 4 : ℝ) * (Real.sin ((1 / 2 : ℝ) * u) ^ 2 / ((1 / 2 : ℝ) * u) ^ 2) := by
      ext u; field_simp; ring
    rw [heq, integral_const_mul, hcomp, mul_zero, smul_eq_mul, ← sincSqIntegral_def]
    ring
  have hsub : (fun u : ℝ ↦ Real.sin (u / 2) ^ 4 / u ^ 2) =
      fun u : ℝ ↦ Real.sin (u / 2) ^ 2 / u ^ 2 - (1 / 4 : ℝ) * (Real.sin u ^ 2 / u ^ 2) := by
    ext u
    have hsin : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      simpa [two_mul, add_div] using Real.sin_two_mul (u / 2)
    have hcs : Real.cos (u / 2) ^ 2 = 1 - Real.sin (u / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    rw [hsin]
    calc Real.sin (u / 2) ^ 4 / u ^ 2
        = (Real.sin (u / 2) ^ 2 * (1 - (1 - Real.sin (u / 2) ^ 2))) / u ^ 2 := by ring
      _ = (Real.sin (u / 2) ^ 2 * (1 - Real.cos (u / 2) ^ 2)) / u ^ 2 := by rw [hcs]
      _ = Real.sin (u / 2) ^ 2 / u ^ 2 -
            (1 / 4 : ℝ) * ((2 * Real.sin (u / 2) * Real.cos (u / 2)) ^ 2 / u ^ 2) := by ring
  rw [hsub, integral_sub hf2 (hf1.const_mul (1 / 4)), integral_const_mul, hhalf,
    ← sincSqIntegral_def]
  ring

private theorem exp_neg_div_mul_mulCoth_le {y Ω K T : ℝ}
    (hy : 0 ≤ y) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Real.exp (-y / Ω) * Real.mulCoth (y / (2 * K * T)) ≤ 1 + Ω / (2 * K * T) := by
  have hcoth : Real.mulCoth (y / (2 * K * T)) ≤ y / (2 * K * T) + 1 :=
    mulCoth_le_add_one (by positivity)
  have hexp1 : Real.exp (-y / Ω) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
  have hy_exp : y * Real.exp (-y / Ω) ≤ Ω := by
    have h1 : y / Ω ≤ Real.exp (y / Ω) := by linarith [Real.add_one_le_exp (y / Ω)]
    calc y * Real.exp (-y / Ω)
        = Ω * ((y / Ω) * Real.exp (-y / Ω)) := by field_simp [hΩ.ne']
      _ ≤ Ω * (Real.exp (y / Ω) * Real.exp (-y / Ω)) := by gcongr
      _ = Ω := by rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
  calc Real.exp (-y / Ω) * Real.mulCoth (y / (2 * K * T))
      ≤ Real.exp (-y / Ω) * (y / (2 * K * T) + 1) := by gcongr
    _ = Real.exp (-y / Ω) + (y * Real.exp (-y / Ω)) / (2 * K * T) := by ring
    _ ≤ 1 + Ω / (2 * K * T) := by gcongr

/-- Positive-temperature (`0 < K, 0 < T`) large-time linear asymptotic rate of `decoherenceFactor`
at `θ = 0, δ = 1, 0 < ζ` (`NH_open.tex:239`, `Fig. 1c`). -/
theorem tendsto_decoherenceFactor_zero_div_time_atTop {E1 ζ A Ω K T : ℝ}
    (hζ : 0 < ζ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Filter.Tendsto (fun t ↦ decoherenceFactor E1 ζ 1 0 A Ω K T t / t)
      Filter.atTop
      (𝓝 (4 * K * T * E1 ^ 2 * A * (Real.sqrt ζ + (Real.sqrt ζ)⁻¹) * sincSqIntegral)) := by
  let F : ℝ → ℝ → ℝ := fun t u ↦
    4 * K * T * E1 ^ 2 * A * Real.exp (-u / (Real.sqrt ζ * t * Ω)) *
      Real.mulCoth (u / (2 * K * T * Real.sqrt ζ * t)) *
      (4 * Real.sqrt ζ * (Real.sin (u / 2) ^ 4 / u ^ 2) +
        (Real.sqrt ζ)⁻¹ * (Real.sin u ^ 2 / u ^ 2))
  let F_lim : ℝ → ℝ := fun u ↦
    4 * K * T * E1 ^ 2 * A *
      (4 * Real.sqrt ζ * (Real.sin (u / 2) ^ 4 / u ^ 2) +
        (Real.sqrt ζ)⁻¹ * (Real.sin u ^ 2 / u ^ 2))
  let bound : ℝ → ℝ := fun u ↦
    4 * K * T * E1 ^ 2 * A * (1 + Ω / (2 * K * T)) *
      (4 * Real.sqrt ζ * (Real.sin (u / 2) ^ 4 / u ^ 2) +
        (Real.sqrt ζ)⁻¹ * (Real.sin u ^ 2 / u ^ 2))
  have hF_meas : ∀ᶠ t in Filter.atTop,
      AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi 0)) := by
    refine Eventually.of_forall fun t ↦ ?_
    have hm1 : Measurable fun u : ℝ ↦
        4 * K * T * E1 ^ 2 * A * Real.exp (-u / (Real.sqrt ζ * t * Ω)) := by fun_prop
    have hm2 : Measurable fun u : ℝ ↦ Real.mulCoth (u / (2 * K * T * Real.sqrt ζ * t)) :=
      Real.continuous_mulCoth.measurable.comp (measurable_id.div_const _)
    have hm3 : Measurable fun u : ℝ ↦
        4 * Real.sqrt ζ * (Real.sin (u / 2) ^ 4 / u ^ 2) +
          (Real.sqrt ζ)⁻¹ * (Real.sin u ^ 2 / u ^ 2) := by fun_prop
    exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
  have h_bound_int : IntegrableOn bound (Set.Ioi 0) :=
    ((integrableOn_sin_fourth_half_div_sq.const_mul _).add
      (integrableOn_sin_sq_div_sq.const_mul _)).const_mul _
  have h_bound : ∀ᶠ t in Filter.atTop,
      ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)), ‖F t u‖ ≤ bound u := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun t (ht : 0 < t) ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hmulCoth_pos : 0 < Real.mulCoth (u / (2 * K * T * Real.sqrt ζ * t)) :=
      Real.mulCoth_pos _
    have hbracket_nn : 0 ≤ 4 * Real.sqrt ζ * (Real.sin (u / 2) ^ 4 / u ^ 2) +
        (Real.sqrt ζ)⁻¹ * (Real.sin u ^ 2 / u ^ 2) := by positivity
    have hF_nn : 0 ≤ F t u := by
      dsimp [F]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        hmulCoth_pos.le) hbracket_nn
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    set y : ℝ := u / (Real.sqrt ζ * t)
    have hy : 0 ≤ y := by positivity
    have hexp_coth := exp_neg_div_mul_mulCoth_le hy hΩ hK hT
    have hy1 : -y / Ω = -u / (Real.sqrt ζ * t * Ω) := by dsimp [y]; ring
    have hy2 : y / (2 * K * T) = u / (2 * K * T * Real.sqrt ζ * t) := by dsimp [y]; ring
    rw [hy1, hy2] at hexp_coth
    dsimp [F, bound]
    calc 4 * K * T * E1 ^ 2 * A * Real.exp (-u / (Real.sqrt ζ * t * Ω)) *
          Real.mulCoth (u / (2 * K * T * Real.sqrt ζ * t)) *
          (4 * Real.sqrt ζ * (Real.sin (u / 2) ^ 4 / u ^ 2) +
            (Real.sqrt ζ)⁻¹ * (Real.sin u ^ 2 / u ^ 2))
        = (4 * K * T * E1 ^ 2 * A) *
            (Real.exp (-u / (Real.sqrt ζ * t * Ω)) *
              Real.mulCoth (u / (2 * K * T * Real.sqrt ζ * t))) *
            (4 * Real.sqrt ζ * (Real.sin (u / 2) ^ 4 / u ^ 2) +
              (Real.sqrt ζ)⁻¹ * (Real.sin u ^ 2 / u ^ 2)) := by ring
      _ ≤ (4 * K * T * E1 ^ 2 * A) * (1 + Ω / (2 * K * T)) *
            (4 * Real.sqrt ζ * (Real.sin (u / 2) ^ 4 / u ^ 2) +
              (Real.sqrt ζ)⁻¹ * (Real.sin u ^ 2 / u ^ 2)) := by gcongr
  have h_lim : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      Filter.Tendsto (fun t ↦ F t u) Filter.atTop (𝓝 (F_lim u)) := by
    refine Eventually.of_forall fun u ↦ ?_
    have harg1 : Filter.Tendsto (fun t : ℝ ↦ -u / (Real.sqrt ζ * t * Ω)) Filter.atTop (𝓝 0) := by
      have h : (fun t : ℝ ↦ -u / (Real.sqrt ζ * t * Ω)) =
          fun t : ℝ ↦ (-u / (Real.sqrt ζ * Ω)) * t⁻¹ := by ext t; ring
      rw [h]
      simpa using tendsto_inv_atTop_zero.const_mul (-u / (Real.sqrt ζ * Ω))
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-u / (Real.sqrt ζ * t * Ω)))
        Filter.atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp harg1
    have harg2 : Filter.Tendsto (fun t : ℝ ↦ u / (2 * K * T * Real.sqrt ζ * t))
        Filter.atTop (𝓝 0) := by
      have h : (fun t : ℝ ↦ u / (2 * K * T * Real.sqrt ζ * t)) =
          fun t : ℝ ↦ (u / (2 * K * T * Real.sqrt ζ)) * t⁻¹ := by ext t; ring
      rw [h]
      simpa using tendsto_inv_atTop_zero.const_mul (u / (2 * K * T * Real.sqrt ζ))
    have hcoth : Filter.Tendsto
        (fun t : ℝ ↦ Real.mulCoth (u / (2 * K * T * Real.sqrt ζ * t)))
        Filter.atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.mulCoth_zero] using
        Real.continuous_mulCoth.continuousAt.tendsto.comp harg2
    have hprod := (tendsto_const_nhds (x := 4 * K * T * E1 ^ 2 * A).mul hexp).mul hcoth
    simpa [F, F_lim] using hprod.mul tendsto_const_nhds
  have hdom : Filter.Tendsto (fun t ↦ ∫ u in Set.Ioi (0 : ℝ), F t u)
      Filter.atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), F_lim u)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hF_meas h_bound h_bound_int h_lim
  have hlim_val : (∫ u in Set.Ioi (0 : ℝ), F_lim u) =
      4 * K * T * E1 ^ 2 * A * (Real.sqrt ζ + (Real.sqrt ζ)⁻¹) * sincSqIntegral := by
    dsimp [F_lim]
    rw [integral_const_mul, integral_add
      (integrableOn_sin_fourth_half_div_sq.const_mul _)
      (integrableOn_sin_sq_div_sq.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_sin_fourth_half_div_sq, ← sincSqIntegral_def]
    ring
  rw [hlim_val] at hdom
  refine hdom.congr' ?_
  refine (eventually_gt_atTop (0 : ℝ)).mono fun t (ht : 0 < t) ↦ ?_
  dsimp only
  set s : ℝ := Real.sqrt ζ * t
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hζ) ht
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (F t) 0 hs
  rw [mul_zero, smul_eq_mul] at hcomp
  have hF_eq : (∫ u in Set.Ioi (0 : ℝ), F t u) =
      ∫ ω in Set.Ioi (0 : ℝ), s * F t (s * ω) := by
    rw [integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [hF_eq, decoherenceFactor_apply, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
  have hsqrt_ne : Real.sqrt ζ ≠ 0 := (Real.sqrt_pos.mpr hζ).ne'
  have hsqrt_sq : Real.sqrt ζ ^ 2 = ζ := Real.sq_sqrt hζ.le
  have harg_exp : -(s * ω) / (Real.sqrt ζ * t * Ω) = -ω / Ω := by
    dsimp [s]; field_simp [hsqrt_ne, ht.ne']
  have harg_coth : (s * ω) / (2 * K * T * Real.sqrt ζ * t) = ω / (2 * K * T) := by
    dsimp [s]; field_simp [hsqrt_ne, ht.ne']
  have hcoth_eq : Real.mulCoth (ω / (2 * K * T)) =
      (ω / (2 * K * T)) * Real.coth (ω / (2 * K * T)) :=
    Real.mulCoth_of_ne_zero (div_pos hω (mul_pos (mul_pos two_pos hK) hT)).ne'
  rw [decoherenceIntegrand_zero_angle hζ one_pos hω, ohmicSpectralDensity_apply]
  dsimp [F]
  rw [harg_exp, harg_coth, hcoth_eq]
  have hs_sq : (s * ω) ^ 2 = ζ * t ^ 2 * ω ^ 2 := by
    dsimp [s]; rw [mul_pow, mul_pow, hsqrt_sq]
  have hsin_half : s * ω / 2 = Real.sqrt (ζ * 1) * ω * t / 2 := by
    dsimp [s]; rw [mul_one]; ring
  have hsin_full : s * ω = Real.sqrt (ζ * 1) * ω * t := by
    dsimp [s]; rw [mul_one]; ring
  rw [hs_sq, hsin_half, hsin_full]
  dsimp [s]
  field_simp [hsqrt_ne, hζ.ne', ht.ne', hω.ne', hK.ne', hT.ne']
  rw [hsqrt_sq]
  ring

/-- Positive-temperature (`0 < K, 0 < T`) large-time linear asymptotic rate of `decoherenceFactor`
at `θ = π, δ = 1, 0 < ζ` (`NH_open.tex:239`, `Fig. 1c`). -/
theorem tendsto_decoherenceFactor_pi_div_time_atTop {E1 ζ A Ω K T : ℝ}
    (hζ : 0 < ζ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Filter.Tendsto (fun t ↦ decoherenceFactor E1 ζ 1 Real.pi A Ω K T t / t)
      Filter.atTop
      (𝓝 (4 * K * T * E1 ^ 2 * A * (Real.sqrt ζ + (Real.sqrt ζ)⁻¹) * sincSqIntegral)) := by
  simpa only [decoherenceFactor_pi_eq_zero] using
    tendsto_decoherenceFactor_zero_div_time_atTop (E1 := E1) hζ hA hΩ hK hT

/-- For `1 < ζ` (`0 < K, 0 < T, 0 < A, 0 < Ω, E1 ≠ 0`), at `θ = 0` the both-non-Hermitian
`decoherenceFactor` (`ζ > 1, δ = 1`) eventually exceeds the system-only non-Hermitian
`decoherenceFactor` (`ζ = 1, δ = 1`) as `t → ∞` (`NH_open.tex:239`, `Fig. 1c`). -/
theorem eventually_decoherenceFactor_systemNH_lt_bothNH_zero_atTop_time
    {E1 ζ A Ω K T : ℝ} (hE1 : E1 ≠ 0) (hζ : 1 < ζ)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    ∀ᶠ t in Filter.atTop,
      decoherenceFactor E1 1 1 0 A Ω K T t < decoherenceFactor E1 ζ 1 0 A Ω K T t := by
  have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
  have h1 := tendsto_decoherenceFactor_zero_div_time_atTop (E1 := E1) one_pos hA.le hΩ hK hT
  have hζ_lim := tendsto_decoherenceFactor_zero_div_time_atTop (E1 := E1) hζ_pos hA.le hΩ hK hT
  set r₁ := 4 * K * T * E1 ^ 2 * A * (Real.sqrt 1 + (Real.sqrt 1)⁻¹) * sincSqIntegral
  set r₂ := 4 * K * T * E1 ^ 2 * A * (Real.sqrt ζ + (Real.sqrt ζ)⁻¹) * sincSqIntegral
  have hr_lt : r₁ < r₂ := by
    have hs1 : 1 < Real.sqrt ζ := Real.lt_sqrt_of_sq_lt (by linarith)
    have hs_pos : 0 < Real.sqrt ζ := zero_lt_one.trans hs1
    have hsum : Real.sqrt 1 + (Real.sqrt 1)⁻¹ < Real.sqrt ζ + (Real.sqrt ζ)⁻¹ := by
      have hsq : 0 < (Real.sqrt ζ - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs1)
      have h2 : 2 < Real.sqrt ζ + (Real.sqrt ζ)⁻¹ := by
        rw [← sub_pos]
        calc Real.sqrt ζ + (Real.sqrt ζ)⁻¹ - 2
            = (Real.sqrt ζ - 1) ^ 2 / Real.sqrt ζ := by field_simp [hs_pos.ne']; ring
          _ > 0 := div_pos hsq hs_pos
      simpa [one_add_one_eq_two] using h2
    have hpref : 0 < 4 * K * T * E1 ^ 2 * A := by positivity
    have hsinc := sincSqIntegral_pos
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsum hpref) hsinc
  set m := (r₁ + r₂) / 2
  have hm1 : r₁ < m := by dsimp [m]; linarith
  have hm2 : m < r₂ := by dsimp [m]; linarith
  filter_upwards [h1.eventually (gt_mem_nhds hm1), hζ_lim.eventually (lt_mem_nhds hm2),
    eventually_gt_atTop (0 : ℝ)] with t ht1 ht2 ht0
  have hlt_div : decoherenceFactor E1 1 1 0 A Ω K T t / t <
      decoherenceFactor E1 ζ 1 0 A Ω K T t / t := ht1.trans ht2
  exact (div_lt_div_iff_of_pos_right ht0).mp hlt_div

/-- For `1 < ζ` (`0 < K, 0 < T, 0 < A, 0 < Ω, E1 ≠ 0`), at `θ = π` the both-non-Hermitian
`coherenceDecay` (`ζ > 1, δ = 1`) eventually decays strictly below the system-only non-Hermitian
`coherenceDecay` (`ζ = 1, δ = 1`) as `t → ∞` (`NH_open.tex:239`, `Fig. 1c`). -/
theorem eventually_coherenceDecay_bothNH_lt_systemNH_pi_atTop_time
    {E1 ζ A Ω K T : ℝ} (hE1 : E1 ≠ 0) (hζ : 1 < ζ)
    (hA : 0 < A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    ∀ᶠ t in Filter.atTop,
      coherenceDecay E1 ζ 1 Real.pi A Ω K T t < coherenceDecay E1 1 1 Real.pi A Ω K T t := by
  filter_upwards [eventually_decoherenceFactor_systemNH_lt_bothNH_zero_atTop_time
    hE1 hζ hA hΩ hK hT] with t ht
  rw [coherenceDecay_pi_eq_zero, coherenceDecay_pi_eq_zero,
    coherenceDecay_apply, coherenceDecay_apply, Real.exp_lt_exp, neg_lt_neg_iff]
  exact ht

/-- Concrete non-vacuous witness at `Fig. 1c`'s parameter values (`E1 = 1/2, τ = 2,
ζ = 1 + 4τ^2 = 17, δ = 1, θ = π, A = 1, Ω = 1/10, K = 1, T = 300`, `NH_open.tex:214, 241, 249`),
showing both the asymptotic crossover and an explicit large-`t` witness. -/
theorem fig1c_large_time_coherenceDecay_crossing :
    (∀ᶠ t in Filter.atTop,
      coherenceDecay (1 / 2) 17 1 Real.pi 1 (1 / 10) 1 300 t <
        coherenceDecay (1 / 2) 1 1 Real.pi 1 (1 / 10) 1 300 t) ∧
    ∃ t > (0 : ℝ),
      coherenceDecay (1 / 2) 17 1 Real.pi 1 (1 / 10) 1 300 t <
        coherenceDecay (1 / 2) 1 1 Real.pi 1 (1 / 10) 1 300 t := by
  have hev : ∀ᶠ t in Filter.atTop,
      coherenceDecay (1 / 2) 17 1 Real.pi 1 (1 / 10) 1 300 t <
        coherenceDecay (1 / 2) 1 1 Real.pi 1 (1 / 10) 1 300 t :=
    eventually_coherenceDecay_bothNH_lt_systemNH_pi_atTop_time
      (by norm_num) (by norm_num) one_pos (by norm_num) one_pos (by norm_num)
  refine ⟨hev, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hev
  refine ⟨max t₀ 1, by positivity, ht₀ (max t₀ 1) (le_max_left _ _)⟩

end Papers.arxiv_2511_09990

end
