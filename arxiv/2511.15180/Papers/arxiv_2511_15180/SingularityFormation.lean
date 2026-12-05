module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geng Chen, Faris A. El-Katri, Yanbo Hu, and
   Yannan Shen, "Singularity formation for the supersonic inward wave of compressible Euler
   equations with radial symmetry", arXiv:2511.15180 (2025; staged TeX gamma3_Nov12.tex),
   https://arxiv.org/abs/2511.15180. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15180.InvariantDomain

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Time Singularity Formation for Supersonic Inward Radial Euler Waves

This module formalizes the Riemann-gradient characterizations (`\eqref{2.5}`), the Riccati ODE
blowup comparison (`\eqref{3.26}`–`\eqref{3.28}`), and the main finite-time singularity formation
theorem (Theorem 3.1) from Sections 2–3 of `arXiv:2511.15180` (`gamma3_Nov12.tex`),
together with a concrete 3D spherically symmetric ($m = 2$, $\gamma = 3$) non-vacuity witness:

1. **Riemann-gradient characterizations (`\eqref{2.5}`)**:
   - $\alpha = \partial_r w + \frac{m h u}{r c_2}$ (`gradAlpha_eq_riemannW_r`),
   - $\beta = \partial_r z - \frac{m h u}{r c_1}$ (`gradBeta_eq_riemannZ_r`).
2. **Blowup threshold $N(T, r_*)$ and interior `1`-characteristic confinement (`\eqref{3.26}`)**:
   - $N(T, r_*) = \max\bigl\{\overline{\beta}\cdot\overline{h}^{-\frac{\gamma-3}{2(\gamma-1)}},\
     \frac{1}{T},\ \frac{\underline{u} + 2\overline{h}}{r_* - r_1}\bigr\}$ (`blowupConstantN`),
   - Confinement $(r_*(t), t) \in \Omega_T$ for $0 \le t \le \min\{\tau, 1/N(T, r_*)\}$
     (`char1_interior_mem_charLensOmega`).
3. **Riccati blowup comparison (`\eqref{3.27}`–`\eqref{3.28}`)**:
   - `riccati_blowup_lower_bound`: if $y > 0$ on $[0, \tau]$ satisfies $y' > c y^2$ on
     $(0, \tau)$ with $c > 0$, then $1 - c y_0 t > 0$ and $y(t) > \frac{y_0}{1 - c y_0 t}$ for
     $t \in (0, \tau]$.
4. **Main theorem (Theorem 3.1)**:
   - `riccati_blowup_along_char1` and `finite_time_singularity_supersonic_inward_wave` (plus
     `finite_time_singularity_gamma_three` for $\gamma = 3$): whenever
     $\tilde{\beta}_0(r_*) \le -N(T, r_*)\,\overline{h}^{\frac{\gamma-3}{2(\gamma-1)}}$ at some
     $r_* \in (r_1, r_2)$, $-\tilde{\beta}(r_*(t), t)$ satisfies `\eqref{3.28}` and no `C²`
     smooth radial compressible Euler solution can exist up to time $1/N(T, r_*) \le T$.
5. **Intended-domain non-vacuity (`exists_nonvacuous_supersonic_inward_regime`)**:
   - Explicit spherically symmetric ($m = 2$, $\gamma = 3$) supersonic inward initial data
     satisfying every hypothesis of Lemma 3.1 and Theorem 3.1 simultaneously.

## Main declarations

- `Papers.arxiv_2511_15180.gradAlpha_eq_riemannW_r`,
  `Papers.arxiv_2511_15180.gradBeta_eq_riemannZ_r`
- `Papers.arxiv_2511_15180.blowupConstantN`,
  `Papers.arxiv_2511_15180.blowupConstantN_pos`,
  `Papers.arxiv_2511_15180.inv_blowupConstantN_le_T`
- `Papers.arxiv_2511_15180.char1_interior_mem_charLensOmega`,
  `Papers.arxiv_2511_15180.riccati_blowup_lower_bound`
- `Papers.arxiv_2511_15180.riccati_blowup_along_char1`,
  `Papers.arxiv_2511_15180.finite_time_singularity_supersonic_inward_wave`,
  `Papers.arxiv_2511_15180.finite_time_singularity_gamma_three`
- `Papers.arxiv_2511_15180.exists_nonvacuous_supersonic_inward_regime`

## Source correspondence

- `arXiv:2511.15180` (`gamma3_Nov12.tex`):
  - `\eqref{2.5}`: `gradAlpha_eq_riemannW_r`, `gradBeta_eq_riemannZ_r`.
  - `\eqref{3.26}`: `blowupConstantN`, `blowupConstantN_pos`, `inv_blowupConstantN_le_T`,
    `char1_interior_mem_charLensOmega`.
  - `\eqref{3.27}`–`\eqref{3.28}`: `riccati_blowup_lower_bound`, `riccati_blowup_along_char1`.
  - Theorem 3.1: `finite_time_singularity_supersonic_inward_wave`,
    `finite_time_singularity_gamma_three`.

## Formalization Notes

- In `arXiv:2511.15180` (`gamma3_Nov12.tex`), `\eqref{3.26}` writes
  $\tilde{\beta}_0(r_*) \le -N(T, r_*)$ without the factor
  $\overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}}$ required for $\gamma > 3$ so that
  $1 + \tilde{\beta}_0(r_*)\overline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}} t$ vanishes at or
  before $t = 1 / N(T, r_*)$ (and `\eqref{3.28}` writes $\beta_0(r_*)$ for $\tilde{\beta}_0(r_*)$);
  for $\gamma = 3$ the two thresholds coincide (`finite_time_singularity_gamma_three`). See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2511_15180

@[expose] public section

noncomputable section

open Filter Metric Set Topology

/-! ### 1. Riemann-Gradient Characterizations (`\eqref{2.5}`) -/

/-- Characterization of $\alpha$ in terms of the spatial derivative of the forward Riemann
variable $w = u + \frac{2}{\gamma - 1} h$:
$\alpha = (u_r + \frac{2}{\gamma - 1} h_r) + \frac{m h u}{r c_2}$. -/
theorem gradAlpha_eq_riemannW_r (m : ℕ) (γ r h u hr ur : ℝ) :
    gradAlpha m γ r h u hr ur =
      (ur + (2 / (γ - 1)) * hr) + (m : ℝ) * h * u / (r * charSpeed2 u h) := by
  rw [gradAlpha_def]

/-- Characterization of $\beta$ in terms of the spatial derivative of the backward Riemann
variable $z = u - \frac{2}{\gamma - 1} h$:
$\beta = (u_r - \frac{2}{\gamma - 1} h_r) - \frac{m h u}{r c_1}$. -/
theorem gradBeta_eq_riemannZ_r (m : ℕ) (γ r h u hr ur : ℝ) :
    gradBeta m γ r h u hr ur =
      (ur - (2 / (γ - 1)) * hr) - (m : ℝ) * h * u / (r * charSpeed1 u h) := by
  rw [gradBeta_def]

/-! ### 2. Blowup Constant $N(T, r_*)$ and Interior `1`-Characteristic Confinement -/

/-- Blowup rate constant $N(T, r_*) = \max\bigl\{\overline{\beta}\cdot
\overline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}},\ \frac{1}{T},\
\frac{\underline{u} + 2\overline{h}}{r_* - r_1}\bigr\}$ from `\eqref{3.26}`. -/
def blowupConstantN (γ r₁ hBarHi uBarLo βBarHi T rStar : ℝ) : ℝ :=
  max (βBarHi * hBarHi ^ (-weightExponent γ))
    (max (1 / T) ((uBarLo + 2 * hBarHi) / (rStar - r₁)))

/-- Unfolding lemma for `blowupConstantN`. -/
theorem blowupConstantN_def (γ r₁ hBarHi uBarLo βBarHi T rStar : ℝ) :
    blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar =
      max (βBarHi * hBarHi ^ (-weightExponent γ))
        (max (1 / T) ((uBarLo + 2 * hBarHi) / (rStar - r₁))) := rfl

@[simp, grind =]
theorem blowupConstantN_three (r₁ hBarHi uBarLo βBarHi T rStar : ℝ) :
    blowupConstantN 3 r₁ hBarHi uBarLo βBarHi T rStar =
      max βBarHi (max (1 / T) ((uBarLo + 2 * hBarHi) / (rStar - r₁))) := by
  simp [blowupConstantN_def]

/-- For $T > 0$, the blowup constant $N(T, r_*)$ is strictly positive. -/
theorem blowupConstantN_pos {γ r₁ hBarHi uBarLo βBarHi T rStar : ℝ} (hT : 0 < T) :
    0 < blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar := by
  rw [blowupConstantN_def]
  have h1 : 0 < 1 / T := one_div_pos.2 hT
  exact lt_of_lt_of_le h1 ((le_max_left _ _).trans (le_max_right _ _))

/-- For $T > 0$, $1 / N(T, r_*) \le T$. -/
theorem inv_blowupConstantN_le_T {γ r₁ hBarHi uBarLo βBarHi T rStar : ℝ} (hT : 0 < T) :
    1 / blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar ≤ T := by
  rw [blowupConstantN_def]
  have h1 : 1 / T ≤ max (βBarHi * hBarHi ^ (-weightExponent γ))
      (max (1 / T) ((uBarLo + 2 * hBarHi) / (rStar - r₁))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2 := one_div_le_one_div_of_le (one_div_pos.2 hT) h1
  rwa [one_div_one_div] at h2

/-- Radial separation bound: for $r_1 < r_*$, $0 < T$, and $0 \le t \le 1 / N(T, r_*)$, one has
$r_1 \le r_* - (\underline{u} + 2\overline{h}) t$. -/
theorem r1_le_rStar_sub_of_le_inv_blowupConstantN
    {γ r₁ hBarHi uBarLo βBarHi T rStar t : ℝ}
    (hr₁ : r₁ < rStar) (hT : 0 < T)
    (ht0 : 0 ≤ t) (htN : t ≤ 1 / blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar) :
    r₁ ≤ rStar - (uBarLo + 2 * hBarHi) * t := by
  have hN_pos : 0 < blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar :=
    blowupConstantN_pos hT
  have hN_ge : (uBarLo + 2 * hBarHi) / (rStar - r₁) ≤
      blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar := by
    rw [blowupConstantN_def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have h1 : (uBarLo + 2 * hBarHi) / (rStar - r₁) * t ≤
      blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar *
        (1 / blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar) :=
    mul_le_mul hN_ge htN ht0 hN_pos.le
  rw [mul_one_div_cancel hN_pos.ne'] at h1
  have hr_pos : 0 < rStar - r₁ := sub_pos.2 hr₁
  have h2 : (uBarLo + 2 * hBarHi) * t ≤ rStar - r₁ := by
    have hmul := mul_le_mul_of_nonneg_right h1 hr_pos.le
    rw [one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hr_pos.ne'] at hmul
    exact hmul
  linarith

/-- Confinement of a continuous interior `1`-characteristic $r_*(t)$ starting at
$r_*(0) = r_* \in (r_1, r_2)$ inside $\Omega_\tau$ for $0 \le \tau \le \min\{T, 1 / N(T, r_*)\}$.
-/
theorem char1_interior_mem_charLensOmega
    {γ r₁ r₂ hBarHi uBarLo uBarHi βBarHi T τ rStar : ℝ}
    {U : Set (ℝ × ℝ)} {rBar₁ rBar₂ rCurve : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U)
    (hhC1 : ContDiffOn ℝ 1 (Function.uncurry h) U)
    (huC1 : ContDiffOn ℝ 1 (Function.uncurry u) U)
    (hr₁ : r₁ < rStar) (hr₂ : rStar < r₂)
    (hhHi : 0 < hBarHi)
    (hh_u : hBarHi < (1 / 2) * uBarHi)
    (hT : 0 < T) (hτ0 : 0 ≤ τ)
    (hτN : τ ≤ 1 / blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar)
    (hrBar₁_curve : IsCharCurve2On h u rBar₁ (Set.Icc 0 τ))
    (hrBar₂_curve : IsCharCurve1On h u rBar₂ (Set.Icc 0 τ))
    (hrBar₁₀ : rBar₁ 0 = r₁) (hrBar₂₀ : rBar₂ 0 = r₂)
    (hord : ∀ t ∈ Set.Icc 0 τ, rBar₁ t ≤ rBar₂ t)
    (hOmegaU : charLensOmega rBar₁ rBar₂ τ ⊆ U)
    (hbounds : ∀ p ∈ charLensOmega rBar₁ rBar₂ τ,
      -(uBarLo + hBarHi) ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ -uBarHi ∧
      0 ≤ h p.1 p.2 ∧ h p.1 p.2 ≤ hBarHi)
    (hrCurve_cont_all : Continuous rCurve)
    (hrCurve_zero : rCurve 0 = rStar)
    (hrCurve_ode : ∀ s ∈ Set.Ioo 0 τ,
      (rCurve s, s) ∈ charLensOmega rBar₁ rBar₂ τ →
      HasDerivAt rCurve (u (rCurve s) s - h (rCurve s) s) s) :
    ∀ s ∈ Set.Icc 0 τ, (rCurve s, s) ∈ charLensOmega rBar₁ rBar₂ τ := by
  have hrBar₁_cont : ContinuousOn rBar₁ (Set.Icc 0 τ) :=
    fun t ht ↦ (hrBar₁_curve t ht).continuousAt.continuousWithinAt
  have hrBar₂_cont : ContinuousOn rBar₂ (Set.Icc 0 τ) :=
    fun t ht ↦ (hrBar₂_curve t ht).continuousAt.continuousWithinAt
  have hrCurve_cont : ContinuousOn rCurve (Set.Icc 0 τ) := hrCurve_cont_all.continuousOn
  have hOmega_comp : IsCompact (charLensOmega rBar₁ rBar₂ τ) :=
    isCompact_charLensOmega hrBar₁_cont hrBar₂_cont
  obtain ⟨L, hL⟩ := exists_lipschitzOn_char1_of_contDiffOn hU hOmega_comp hOmegaU hhC1 huC1
  have hrBar₁_anti : AntitoneOn rBar₁ (Set.Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) hrBar₁_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hrBar₁_curve s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hsIcc := Set.Ioo_subset_Icc_self hs
        rw [(hrBar₁_curve s hsIcc).deriv]
        have hb := hbounds (rBar₁ s, s) ⟨hsIcc.1, hsIcc.2, le_rfl, hord s hsIcc⟩
        dsimp only at hb
        linarith [hb.2.1, hb.2.2.2, hh_u, hhHi])
  have hrBar₁_le_r1 : ∀ s ∈ Set.Icc 0 τ, rBar₁ s ≤ r₁ := by
    intro s hs
    have hle := hrBar₁_anti ⟨le_rfl, hτ0⟩ hs hs.1
    rwa [hrBar₁₀] at hle
  let S : Set ℝ := {s ∈ Set.Icc 0 τ | rCurve s < rBar₁ s ∨ rBar₂ s < rCurve s}
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀_mem, hs₀_out⟩ := hnot
  have hs₀_S : s₀ ∈ S := by
    refine ⟨hs₀_mem, ?_⟩
    by_contra hno
    push Not at hno
    exact hs₀_out ⟨hs₀_mem.1, hs₀_mem.2, hno.1, hno.2⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let s₁ : ℝ := sInf S
  have hs₁_ge0 : 0 ≤ s₁ := le_csInf ⟨s₀, hs₀_S⟩ fun _ hs ↦ hs.1.1
  have hs₁_leτ : s₁ ≤ τ := (csInf_le hS_bdd hs₀_S).trans hs₀_S.1.2
  have hs₁_Icc : s₁ ∈ Set.Icc 0 τ := ⟨hs₁_ge0, hs₁_leτ⟩
  have hmem_up_to_s₁ : ∀ s ∈ Set.Icc 0 s₁, (rCurve s, s) ∈ charLensOmega rBar₁ rBar₂ τ := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · have hs_notS : s ∉ S := fun hsS ↦ not_lt_of_ge (csInf_le hS_bdd hsS) hlt
      have hsIcc : s ∈ Set.Icc 0 τ := ⟨hs.1, hlt.le.trans hs₁_leτ⟩
      refine ⟨hsIcc.1, hsIcc.2, ?_, ?_⟩
      · by_contra hlt1
        exact hs_notS ⟨hsIcc, Or.inl (not_le.1 hlt1)⟩
      · by_contra hlt2
        exact hs_notS ⟨hsIcc, Or.inr (not_le.1 hlt2)⟩
    · rcases eq_or_lt_of_le hs₁_ge0 with h0 | hs₁_pos
      · rw [← h0]
        exact ⟨le_rfl, hτ0, by rw [hrBar₁₀, hrCurve_zero]; exact hr₁.le,
          by rw [hrBar₂₀, hrCurve_zero]; exact hr₂.le⟩
      · have hnhds_eq : 𝓝[Set.Iio s₁ ∩ Set.Ioi 0] s₁ = 𝓝[<] s₁ := by
          rw [Set.inter_comm]
          exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hs₁_pos))
        have hsub : Set.Iio s₁ ∩ Set.Ioi 0 ⊆ Set.Icc 0 τ :=
          fun t ht ↦ ⟨ht.2.le, ht.1.le.trans hs₁_leτ⟩
        have hleft_tend : Tendsto (fun t ↦ rCurve t - rBar₁ t) (𝓝[<] s₁)
            (𝓝 (rCurve s₁ - rBar₁ s₁)) :=
          hnhds_eq ▸ ((hrCurve_cont s₁ hs₁_Icc).sub (hrBar₁_cont s₁ hs₁_Icc)).tendsto.mono_left
            (nhdsWithin_mono s₁ hsub)
        have hright_tend : Tendsto (fun t ↦ rBar₂ t - rCurve t) (𝓝[<] s₁)
            (𝓝 (rBar₂ s₁ - rCurve s₁)) :=
          hnhds_eq ▸ ((hrBar₂_cont s₁ hs₁_Icc).sub (hrCurve_cont s₁ hs₁_Icc)).tendsto.mono_left
            (nhdsWithin_mono s₁ hsub)
        have h1_ge : 0 ≤ rCurve s₁ - rBar₁ s₁ := ge_of_tendsto hleft_tend
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hs₁_pos) fun t ht ↦ by
            have ht_notS : t ∉ S := fun htS ↦ not_lt_of_ge (csInf_le hS_bdd htS) ht.2
            have htIcc : t ∈ Set.Icc 0 τ := ⟨ht.1.le, ht.2.le.trans hs₁_leτ⟩
            by_contra hneg
            exact ht_notS ⟨htIcc, Or.inl (by linarith)⟩)
        have h2_ge : 0 ≤ rBar₂ s₁ - rCurve s₁ := ge_of_tendsto hright_tend
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hs₁_pos) fun t ht ↦ by
            have ht_notS : t ∉ S := fun htS ↦ not_lt_of_ge (csInf_le hS_bdd htS) ht.2
            have htIcc : t ∈ Set.Icc 0 τ := ⟨ht.1.le, ht.2.le.trans hs₁_leτ⟩
            by_contra hneg
            exact ht_notS ⟨htIcc, Or.inr (by linarith)⟩)
        exact ⟨hs₁_ge0, hs₁_leτ, by linarith, by linarith⟩
  have hrCurve_s₁_ge : rStar - (uBarLo + 2 * hBarHi) * s₁ ≤ rCurve s₁ := by
    have hderiv_s₁ : ∀ s ∈ Set.Ioo 0 s₁,
        HasDerivAt (fun t ↦ rCurve t + (uBarLo + 2 * hBarHi) * t)
          (u (rCurve s) s - h (rCurve s) s + (uBarLo + 2 * hBarHi)) s := fun s hs ↦
      (hrCurve_ode s ⟨hs.1, hs.2.trans_le hs₁_leτ⟩
        (hmem_up_to_s₁ s (Set.Ioo_subset_Icc_self hs))).add
        (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul (uBarLo + 2 * hBarHi))
    have hmono_s₁ : MonotoneOn (fun t ↦ rCurve t + (uBarLo + 2 * hBarHi) * t) (Set.Icc 0 s₁) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 s₁)
        (hrCurve_cont_all.continuousOn.add (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hderiv_s₁ s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hderiv_s₁ s hs).deriv]
          have hb := hbounds _ (hmem_up_to_s₁ s (Set.Ioo_subset_Icc_self hs))
          linarith [hb.1, hb.2.2.2])
    have hle := hmono_s₁ ⟨le_rfl, hs₁_ge0⟩ ⟨hs₁_ge0, le_rfl⟩ hs₁_ge0
    simp only [mul_zero, add_zero, hrCurve_zero] at hle
    linarith
  have hrCurve_lt_rBar₂ : rCurve s₁ < rBar₂ s₁ := by
    let d : ℝ → ℝ := fun s ↦ rCurve s - rBar₂ s
    let d' : ℝ → ℝ := fun s ↦
      (u (rCurve s) s - h (rCurve s) s) - (u (rBar₂ s) s - h (rBar₂ s) s)
    have hsub_Icc : Set.Icc 0 s₁ ⊆ Set.Icc 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans hs₁_leτ⟩
    have hd_cont : ContinuousOn d (Set.Icc 0 s₁) :=
      (hrCurve_cont.sub hrBar₂_cont).mono hsub_Icc
    have hd_deriv : ∀ s ∈ Set.Ioo 0 s₁, HasDerivAt d (d' s) s := fun s hs ↦
      (hrCurve_ode s ⟨hs.1, hs.2.trans_le hs₁_leτ⟩
        (hmem_up_to_s₁ s (Set.Ioo_subset_Icc_self hs))).sub
        (hrBar₂_curve s (hsub_Icc (Set.Ioo_subset_Icc_self hs)))
    have hineq : ∀ s ∈ Set.Ioo 0 s₁, d' s ≤ -(L : ℝ) * d s := by
      intro s hs
      have hsIcc := Set.Ioo_subset_Icc_self hs
      have hp1 : (rCurve s, s) ∈ charLensOmega rBar₁ rBar₂ τ := hmem_up_to_s₁ s hsIcc
      have hp2 : (rBar₂ s, s) ∈ charLensOmega rBar₁ rBar₂ τ :=
        ⟨(hsub_Icc hsIcc).1, (hsub_Icc hsIcc).2, hord s (hsub_Icc hsIcc), le_rfl⟩
      have hdist := hL.dist_le_mul (rCurve s, s) hp1 (rBar₂ s, s) hp2
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_left (abs_nonneg _)] at hdist
      have hd_nonpos : d s ≤ 0 := sub_nonpos.2 hp1.2.2.2
      have habs_eq : |d s| = -d s := abs_of_nonpos hd_nonpos
      have hle1 : d' s ≤ (L : ℝ) * |d s| := (le_abs_self _).trans hdist
      rw [habs_eq] at hle1
      linarith [show (L : ℝ) * (-d s) = -(L : ℝ) * d s by ring]
    have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul
      (q := fun _ ↦ -(L : ℝ)) hs₁_ge0 hd_cont continuousOn_const intervalIntegrable_const
      hd_deriv hineq
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcmp
    have hd0 : d 0 < 0 := by
      dsimp only [d]
      rw [hrCurve_zero, hrBar₂₀]
      linarith
    have hds₁_neg : d s₁ < 0 :=
      lt_of_le_of_lt hcmp (mul_neg_of_neg_of_pos hd0 (Real.exp_pos _))
    exact sub_neg.1 hds₁_neg
  rcases eq_or_lt_of_le hs₁_leτ with hs₁_eq | hs₁_ltτ
  · have hτ_notS : τ ∉ S := by
      rintro ⟨_, hlt1 | hlt2⟩
      · exact not_lt_of_ge (hmem_up_to_s₁ τ ⟨hs₁_eq ▸ hs₁_ge0, hs₁_eq.ge⟩).2.2.1 hlt1
      · have hlt2' : rBar₂ s₁ < rCurve s₁ := hs₁_eq ▸ hlt2
        exact not_lt_of_ge hrCurve_lt_rBar₂.le hlt2'
    have hs₁_le_s₀ : s₁ ≤ s₀ := csInf_le hS_bdd hs₀_S
    have hs₀_eq_τ : s₀ = τ := le_antisymm hs₀_S.1.2 (hs₁_eq ▸ hs₁_le_s₀)
    exact hτ_notS (hs₀_eq_τ ▸ hs₀_S)
  · have hb0 := hbounds (rCurve 0, 0) (hmem_up_to_s₁ 0 ⟨le_rfl, hs₁_ge0⟩)
    have hsum_pos : 0 < uBarLo + 2 * hBarHi := by linarith [hhHi, hh_u, hb0.1, hb0.2.1]
    have hr₁_le : r₁ ≤ rStar - (uBarLo + 2 * hBarHi) * τ :=
      r1_le_rStar_sub_of_le_inv_blowupConstantN hr₁ hT hτ0 hτN
    have hrBar₁_lt_rCurve : rBar₁ s₁ < rCurve s₁ := by
      have hst : (uBarLo + 2 * hBarHi) * s₁ < (uBarLo + 2 * hBarHi) * τ :=
        mul_lt_mul_of_pos_left hs₁_ltτ hsum_pos
      have h1 : rBar₁ s₁ ≤ r₁ := hrBar₁_le_r1 s₁ hs₁_Icc
      linarith
    have hopen_nhds : ∀ᶠ s in 𝓝[Set.Icc 0 τ] s₁,
        rBar₁ s < rCurve s ∧ rCurve s < rBar₂ s := by
      have h1 : ∀ᶠ s in 𝓝[Set.Icc 0 τ] s₁, 0 < rCurve s - rBar₁ s :=
        ((hrCurve_cont s₁ hs₁_Icc).sub (hrBar₁_cont s₁ hs₁_Icc)).tendsto.eventually
          (Ioi_mem_nhds (sub_pos.2 hrBar₁_lt_rCurve))
      have h2 : ∀ᶠ s in 𝓝[Set.Icc 0 τ] s₁, 0 < rBar₂ s - rCurve s :=
        ((hrBar₂_cont s₁ hs₁_Icc).sub (hrCurve_cont s₁ hs₁_Icc)).tendsto.eventually
          (Ioi_mem_nhds (sub_pos.2 hrCurve_lt_rBar₂))
      filter_upwards [h1, h2] with s hs1 hs2
      exact ⟨sub_pos.1 hs1, sub_pos.1 hs2⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen_nhds
    obtain ⟨δ, hδ_pos, hball⟩ := hopen_nhds
    let b : ℝ := min (s₁ + δ / 2) τ
    have hb_gt : s₁ < b := lt_min (by linarith) hs₁_ltτ
    have hb_le : b ≤ s₁ := by
      refine le_csInf ⟨s₀, hs₀_S⟩ fun s hsS ↦ ?_
      by_contra hlt_b
      push Not at hlt_b
      have hdist : dist s s₁ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (csInf_le hS_bdd hsS))]
        have : b ≤ s₁ + δ / 2 := min_le_left _ _
        linarith
      have hgood := hball hdist hsS.1
      rcases hsS.2 with hbad1 | hbad2
      · linarith [hgood.1]
      · linarith [hgood.2]
    linarith

/-! ### 3. Riccati ODE Blowup Comparison (`\eqref{3.27}`–`\eqref{3.28}`) -/

/-- Riccati ODE blowup lower bound (`\eqref{3.27}`–`\eqref{3.28}`):
if $y : [0, \tau] \to \mathbb{R}$ is continuous and strictly positive on $[0, \tau]$,
differentiable on $(0, \tau)$, and satisfies $c y(s)^2 < y'(s)$ on $(0, \tau)$, then
$1 - c y(0) t > 0$ for all $t \in [0, \tau]$ and $y(t) > \frac{y(0)}{1 - c y(0) t}$
for all $t \in (0, \tau]$. -/
theorem riccati_blowup_lower_bound {y y' : ℝ → ℝ} {τ c : ℝ}
    (hτ : 0 ≤ τ)
    (hy_cont : ContinuousOn y (Set.Icc 0 τ))
    (hy_pos : ∀ s ∈ Set.Icc 0 τ, 0 < y s)
    (hy_deriv : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt y (y' s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 τ, c * y s ^ 2 < y' s) :
    (∀ t ∈ Set.Icc 0 τ, 0 < 1 - c * y 0 * t) ∧
      (∀ t ∈ Set.Ioc 0 τ, y 0 / (1 - c * y 0 * t) < y t) := by
  let g : ℝ → ℝ := fun s ↦ (y s)⁻¹ + c * s
  have hg_cont : ContinuousOn g (Set.Icc 0 τ) :=
    (hy_cont.inv₀ fun s hs ↦ (hy_pos s hs).ne').add (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt g (-y' s / y s ^ 2 + c) s := by
    intro s hs
    have hsIcc := Set.Ioo_subset_Icc_self hs
    have h1 := HasDerivAt.inv (hy_deriv s hs) (hy_pos s hsIcc).ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ c * x) c s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul c
    exact h1.add h2
  have hg_anti : StrictAntiOn g (Set.Icc 0 τ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 τ) hg_cont ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hg_deriv s hs).deriv]
    have hsIcc := Set.Ioo_subset_Icc_self hs
    have hy_sq : 0 < y s ^ 2 := sq_pos_of_ne_zero (hy_pos s hsIcc).ne'
    have h1 : -y' s / y s ^ 2 < -c := by
      rw [div_lt_iff₀ hy_sq]
      linarith [hineq s hs]
    linarith
  have hy0_pos : 0 < y 0 := hy_pos 0 ⟨le_rfl, hτ⟩
  have hden_pos : ∀ t ∈ Set.Icc 0 τ, 0 < 1 - c * y 0 * t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · norm_num
    · have hlt := hg_anti ⟨le_rfl, hτ⟩ ht ht_pos
      dsimp only [g] at hlt
      simp only [mul_zero, add_zero] at hlt
      have hinv_pos : 0 < (y t)⁻¹ := inv_pos.2 (hy_pos t ht)
      have hct_lt : c * t < (y 0)⁻¹ := by linarith
      have hmul : c * t * y 0 < (y 0)⁻¹ * y 0 := mul_lt_mul_of_pos_right hct_lt hy0_pos
      rw [inv_mul_cancel₀ hy0_pos.ne'] at hmul
      linarith [show c * t * y 0 = c * y 0 * t by ring]
  refine ⟨hden_pos, fun t ht ↦ ?_⟩
  have htIcc : t ∈ Set.Icc 0 τ := Set.Ioc_subset_Icc_self ht
  have hlt := hg_anti ⟨le_rfl, hτ⟩ htIcc ht.1
  dsimp only [g] at hlt
  simp only [mul_zero, add_zero] at hlt
  have hd_pos : 0 < 1 - c * y 0 * t := hden_pos t htIcc
  have hyt_pos : 0 < y t := hy_pos t htIcc
  have hmul : ((y t)⁻¹ + c * t) * (y t * y 0) < (y 0)⁻¹ * (y t * y 0) :=
    mul_lt_mul_of_pos_right hlt (mul_pos hyt_pos hy0_pos)
  have h1 : ((y t)⁻¹ + c * t) * (y t * y 0) = y 0 + c * y 0 * t * y t := by
    calc
      ((y t)⁻¹ + c * t) * (y t * y 0) = ((y t)⁻¹ * y t) * y 0 + c * y 0 * t * y t := by ring
      _ = y 0 + c * y 0 * t * y t := by rw [inv_mul_cancel₀ hyt_pos.ne', one_mul]
  have h2 : (y 0)⁻¹ * (y t * y 0) = y t := by
    calc
      (y 0)⁻¹ * (y t * y 0) = ((y 0)⁻¹ * y 0) * y t := by ring
      _ = y t := by rw [inv_mul_cancel₀ hy0_pos.ne', one_mul]
  rw [h1, h2] at hmul
  rw [div_lt_iff₀' hd_pos]
  linarith

/-! ### 4. Main Singularity Formation Theorem (Theorem 3.1) -/

/-- Riccati blowup inequality (`\eqref{3.27}`–`\eqref{3.28}`) along an interior `1`-characteristic
$r_*(t)$ starting at $(r_*, 0)$ with $r_* \in (r_1, r_2)$: for any existence horizon
$0 < \tau \le \min\{T, 1 / N(T, r_*)\}$,
$1 + \tilde{\beta}(r_*, 0)\,\overline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}} t > 0$ on $[0, \tau]$
and
$-\tilde{\beta}(r_*(t), t) > \frac{-\tilde{\beta}(r_*, 0)}
{1 + \tilde{\beta}(r_*, 0)\,\overline{h}^{-\frac{\gamma - 3}{2(\gamma - 1)}} t}$
for all $t \in (0, \tau]$. -/
theorem riccati_blowup_along_char1
    {m : ℕ} {γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi T τ rStar : ℝ}
    {U : Set (ℝ × ℝ)} {rBar₁ rBar₂ rCurve : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hinit : IsSupersonicInwardInitialData
      m γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi h u)
    (hγ_sup : γ = 3 ∨ hBarHi ≤ (1 / (3 * (γ - 1))) * uBarHi)
    (hT_pos : 0 < T)
    (hT : T ≤ maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi)
    (hrBar₁_curve : IsCharCurve2On h u rBar₁ (Set.Icc 0 T))
    (hrBar₂_curve : IsCharCurve1On h u rBar₂ (Set.Icc 0 T))
    (hrBar₁₀ : rBar₁ 0 = r₁) (hrBar₂₀ : rBar₂ 0 = r₂)
    (hord : ∀ t ∈ Set.Icc 0 T, rBar₁ t ≤ rBar₂ t)
    (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U)
    (hrStar : rStar ∈ Set.Ioo r₁ r₂)
    (hτ_pos : 0 < τ) (hτT : τ ≤ T)
    (hτN : τ ≤ 1 / blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar)
    (hrCurve_zero : rCurve 0 = rStar)
    (hrCurve_ode : IsCharCurve1On h u rCurve (Set.Icc 0 τ)) :
    (∀ t ∈ Set.Icc 0 τ,
      0 < 1 + weightedBetaAt m γ h u rStar 0 * hBarHi ^ (-weightExponent γ) * t) ∧
    (∀ t ∈ Set.Ioc 0 τ,
      -weightedBetaAt m γ h u rStar 0 /
        (1 + weightedBetaAt m γ h u rStar 0 * hBarHi ^ (-weightExponent γ) * t) <
      -weightedBetaAt m γ h u (rCurve t) t) := by
  have ⟨hm, hγ, hr₀, _, _, hhLo, hh, hh_u, hu, hαLo_pos, hα, hβ_pos, _, _, _, _⟩ := hinit
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hhHi_pos : 0 < hBarHi := hhLo.trans hh
  have huHi_pos : 0 < uBarHi := by linarith
  have hinvT : ∀ p ∈ charLensOmega rBar₁ rBar₂ T,
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p :=
    invariantRegion_on_charLensOmega hU hsol hinit hγ_sup hT_pos.le hT
      hrBar₁_curve hrBar₂_curve hrBar₁₀ hrBar₂₀ hord hOmegaU
  have hSub_τ : Set.Icc 0 τ ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans hτT⟩
  have hOmega_sub : charLensOmega rBar₁ rBar₂ τ ⊆ charLensOmega rBar₁ rBar₂ T :=
    fun p hp ↦ ⟨hp.1, hp.2.1.trans hτT, hp.2.2.1, hp.2.2.2⟩
  let rExt : ℝ → ℝ := fun s ↦ rCurve (min (max s 0) τ)
  have hmap : ∀ s : ℝ, min (max s 0) τ ∈ Set.Icc 0 τ :=
    fun s ↦ ⟨le_min (le_max_right s 0) hτ_pos.le, min_le_right _ _⟩
  have hrCurve_cont : ContinuousOn rCurve (Set.Icc 0 τ) :=
    fun s hs ↦ (hrCurve_ode s hs).continuousAt.continuousWithinAt
  have hrExt_cont : Continuous rExt :=
    continuous_iff_continuousAt.2 fun s ↦
      (hrCurve_cont _ (hmap s)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.max continuous_const).min continuous_const).continuousAt
          (Filter.Eventually.of_forall hmap))
  have hrExt_eq : ∀ s ∈ Set.Icc 0 τ, rExt s = rCurve s :=
    fun s hs ↦ by simp [rExt, max_eq_left hs.1, min_eq_left hs.2]
  have hrExt_mem : ∀ s ∈ Set.Icc 0 τ, (rExt s, s) ∈ charLensOmega rBar₁ rBar₂ τ :=
    char1_interior_mem_charLensOmega hU
      (hsol.1.of_le one_le_two) (hsol.2.1.of_le one_le_two)
      hrStar.1 hrStar.2 hhHi_pos hh_u
      hT_pos hτ_pos.le hτN
      (fun t ht ↦ hrBar₁_curve t (hSub_τ ht))
      (fun t ht ↦ hrBar₂_curve t (hSub_τ ht))
      hrBar₁₀ hrBar₂₀ (fun t ht ↦ hord t (hSub_τ ht))
      (hOmega_sub.trans hOmegaU)
      (fun p hp ↦ by
        have hi := hinvT p (hOmega_sub hp)
        exact ⟨hi.1.le, hi.2.1.le, (mul_pos (Real.exp_pos _) hhLo).le.trans hi.2.2.1.le,
          hi.2.2.2.1.le⟩)
      hrExt_cont
      (by rw [hrExt_eq 0 ⟨le_rfl, hτ_pos.le⟩, hrCurve_zero])
      (fun s hs _ ↦ by
        have hsIcc := Set.Ioo_subset_Icc_self hs
        have hev : rExt =ᶠ[𝓝 s] rCurve :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
            fun t ht ↦ hrExt_eq t (Set.Ioo_subset_Icc_self ht)
        have hd := (hrCurve_ode s hsIcc).congr_of_eventuallyEq hev
        rwa [← hrExt_eq s hsIcc] at hd)
  have hrCurve_mem : ∀ s ∈ Set.Icc 0 τ, (rCurve s, s) ∈ charLensOmega rBar₁ rBar₂ T :=
    fun s hs ↦ by
      have hm := hOmega_sub (hrExt_mem s hs)
      rwa [hrExt_eq s hs] at hm
  have hsum_nonneg : 0 ≤ uBarLo + 2 * hBarHi := by linarith [hhHi_pos, huHi_pos, hu]
  have hrCurve_r : ∀ s ∈ Set.Icc 0 τ, r₀ ≤ rCurve s :=
    char1_radial_lower_bound hrCurve_ode (hrCurve_zero ▸ hrStar.1.le) hτ_pos.le
      ((le_maxExistenceTimeBounds hγ hhLo hhHi_pos (huHi_pos.trans hu)
        (hαLo_pos.trans hα) hT).1.trans
          (sub_le_sub_left (mul_le_mul_of_nonneg_left hτT hsum_nonneg) r₁))
      (fun s hs ↦ (hinvT _ (hrCurve_mem s hs)).1.le)
      (fun s hs ↦ (hinvT _ (hrCurve_mem s hs)).2.1.le.trans (by linarith))
      (fun s hs ↦ (mul_pos (Real.exp_pos _) hhLo).le.trans (hinvT _ (hrCurve_mem s hs)).2.2.1.le)
      (fun s hs ↦ (hinvT _ (hrCurve_mem s hs)).2.2.2.1.le)
  obtain ⟨hU₀_open, _, hβt_c1, _⟩ := nondegLocus_properties (m := m) (γ := γ) hU hsol
  have hrCurve_U₀ : ∀ s ∈ Set.Icc 0 τ, (rCurve s, s) ∈ NondegLocus U h u := fun s hs ↦ by
    have hi := hinvT _ (hrCurve_mem s hs)
    exact mem_nondegLocus_of_bounds (hOmegaU (hrCurve_mem s hs)) hhLo huHi_pos
      hi.2.1.le hi.2.2.1.le hi.2.2.2.2.1.le
  let y : ℝ → ℝ := fun s ↦ -weightedBetaAt m γ h u (rCurve s) s
  let y' : ℝ → ℝ := fun s ↦
    -charDeriv1 (u (rCurve s) s) (h (rCurve s) s)
      (partialT (weightedBetaAt m γ h u) (rCurve s) s)
      (partialR (weightedBetaAt m γ h u) (rCurve s) s)
  let c : ℝ := hBarHi ^ (-weightExponent γ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hhHi_pos _
  have hy_cont : ContinuousOn y (Set.Icc 0 τ) :=
    (continuousOn_comp_curve hβt_c1.continuousOn
      (fun s hs ↦ (hrCurve_ode s hs).differentiableAt) hrCurve_U₀).neg
  have hy_pos : ∀ s ∈ Set.Icc 0 τ, 0 < y s := fun s hs ↦ by
    have hi := hinvT _ (hrCurve_mem s hs)
    dsimp only [y]
    linarith [hi.2.2.2.2.2.2.2]
  have hy_deriv : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt y (y' s) s := fun s hs ↦
    (hasDerivAt_c1_comp_char1 hU₀_open hβt_c1 (hrCurve_U₀ s (Set.Ioo_subset_Icc_self hs))
      (hrCurve_ode s (Set.Ioo_subset_Icc_self hs))).neg
  have hineq : ∀ s ∈ Set.Ioo 0 τ, c * y s ^ 2 < y' s := by
    intro s hs
    have hsIcc := Set.Ioo_subset_Icc_self hs
    have hi := hinvT _ (hrCurve_mem s hsIcc)
    have hpt := hrCurve_U₀ s hsIcc
    have hβ_eq := charDeriv1_weightedBeta_eq hU hsol (by linarith) hpt.1 hpt.2.2.1 hpt.2.2.2
    dsimp only [y, y', c]
    change _ < -charDeriv1 (u (rCurve s) s) (h (rCurve s) s)
      (partialT (fun x t ↦ weightedBeta γ (h x t)
        (gradBeta m γ x (h x t) (u x t) (partialR h x t) (partialR u x t))) (rCurve s) s)
      (partialR (fun x t ↦ weightedBeta γ (h x t)
        (gradBeta m γ x (h x t) (u x t) (partialR h x t) (partialR u x t))) (rCurve s) s)
    rw [hβ_eq]
    have hh_pos : 0 < h (rCurve s) s := hpt.2.1
    have hc2_neg : charSpeed2 (u (rCurve s) s) (h (rCurve s) s) < 0 :=
      hi.2.2.2.2.1.trans (by linarith)
    have hc1_neg : charSpeed1 (u (rCurve s) s) (h (rCurve s) s) < 0 := by
      rw [charSpeed1_def]
      linarith [hi.2.1, hh_pos]
    have hr_pos : 0 < rCurve s := hr₀.trans_le (hrCurve_r s hsIcc)
    have hα_pos : 0 < weightedAlpha γ (h (rCurve s) s)
        (gradAlpha m γ (rCurve s) (h (rCurve s) s) (u (rCurve s) s)
          (partialR h (rCurve s) s) (partialR u (rCurve s) s)) :=
      (alphaLowerStar_pos hm hr₀ hhHi_pos (huHi_pos.trans hu)).trans hi.2.2.2.2.2.1
    have hβ_neg : weightedBeta γ (h (rCurve s) s)
        (gradBeta m γ (rCurve s) (h (rCurve s) s) (u (rCurve s) s)
          (partialR h (rCurve s) s) (partialR u (rCurve s) s)) < 0 :=
      hi.2.2.2.2.2.2.2.trans (by linarith)
    have hysq_eq : (-weightedBetaAt m γ h u (rCurve s) s) ^ 2 =
        (weightedBeta γ (h (rCurve s) s)
          (gradBeta m γ (rCurve s) (h (rCurve s) s) (u (rCurve s) s)
            (partialR h (rCurve s) s) (partialR u (rCurve s) s))) ^ 2 := by
      rw [weightedBetaAt_def]
      ring
    have ht1 : hBarHi ^ (-weightExponent γ) * (-weightedBetaAt m γ h u (rCurve s) s) ^ 2 ≤
        ((γ + 1) / 4) * h (rCurve s) s ^ (-weightExponent γ) *
          (weightedBeta γ (h (rCurve s) s)
            (gradBeta m γ (rCurve s) (h (rCurve s) s) (u (rCurve s) s)
              (partialR h (rCurve s) s) (partialR u (rCurve s) s))) ^ 2 := by
      rw [hysq_eq]
      have hpow_le : hBarHi ^ (-weightExponent γ) ≤ h (rCurve s) s ^ (-weightExponent γ) :=
        Real.rpow_le_rpow_of_nonpos hh_pos hi.2.2.2.1.le
          (neg_nonpos.2 (weightExponent_nonneg (by linarith)))
      have hpow1 : hBarHi ^ (-weightExponent γ) ≤
          ((γ + 1) / 4) * h (rCurve s) s ^ (-weightExponent γ) :=
        calc
          hBarHi ^ (-weightExponent γ) = 1 * hBarHi ^ (-weightExponent γ) := (one_mul _).symm
          _ ≤ ((γ + 1) / 4) * h (rCurve s) s ^ (-weightExponent γ) :=
            mul_le_mul (by linarith) hpow_le
              (Real.rpow_pos_of_pos hhHi_pos _).le (by linarith)
      exact mul_le_mul_of_nonneg_right hpow1 (sq_nonneg _)
    have ht2 :
        (m : ℝ) * charSpeed2 (u (rCurve s) s) (h (rCurve s) s) /
            (2 * rCurve s * charSpeed1 (u (rCurve s) s) (h (rCurve s) s) ^ 2) *
          ((γ - 1) / 2 * u (rCurve s) s ^ 2 - h (rCurve s) s ^ 2) *
          weightedAlpha γ (h (rCurve s) s)
            (gradAlpha m γ (rCurve s) (h (rCurve s) s) (u (rCurve s) s)
              (partialR h (rCurve s) s) (partialR u (rCurve s) s)) ≤ 0 := by
      have hfrac : (m : ℝ) * charSpeed2 (u (rCurve s) s) (h (rCurve s) s) /
          (2 * rCurve s * charSpeed1 (u (rCurve s) s) (h (rCurve s) s) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm_pos.le hc2_neg.le)
          (by positivity)
      have hquad : 0 ≤ (γ - 1) / 2 * u (rCurve s) s ^ 2 - h (rCurve s) s ^ 2 := by
        have hu_gt_h : h (rCurve s) s < -u (rCurve s) s := by linarith [hi.2.1, hi.2.2.2.1]
        have hsq_ge : h (rCurve s) s ^ 2 ≤ u (rCurve s) s ^ 2 := by nlinarith
        have hγ_ge1 : 1 ≤ (γ - 1) / 2 := by linarith
        nlinarith [sq_nonneg (u (rCurve s) s)]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hfrac hquad)
        hα_pos.le
    have ht3 :
        0 < (m : ℝ) * ((γ - 3) * u (rCurve s) s ^ 2 + (u (rCurve s) s + h (rCurve s) s) ^ 2) /
            (2 * rCurve s * charSpeed1 (u (rCurve s) s) (h (rCurve s) s)) *
          weightedBeta γ (h (rCurve s) s)
            (gradBeta m γ (rCurve s) (h (rCurve s) s) (u (rCurve s) s)
              (partialR h (rCurve s) s) (partialR u (rCurve s) s)) := by
      have hc2_sq : 0 < (u (rCurve s) s + h (rCurve s) s) ^ 2 := by
        have hc2' : u (rCurve s) s + h (rCurve s) s ≠ 0 := by
          simpa only [charSpeed2_def] using hc2_neg.ne
        exact sq_pos_of_ne_zero hc2'
      have hnum : 0 < (m : ℝ) * ((γ - 3) * u (rCurve s) s ^ 2 +
          (u (rCurve s) s + h (rCurve s) s) ^ 2) := by
        have h1 : 0 ≤ (γ - 3) * u (rCurve s) s ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        positivity
      have hden : 2 * rCurve s * charSpeed1 (u (rCurve s) s) (h (rCurve s) s) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hc1_neg
      have hdiv : (m : ℝ) * ((γ - 3) * u (rCurve s) s ^ 2 +
          (u (rCurve s) s + h (rCurve s) s) ^ 2) /
          (2 * rCurve s * charSpeed1 (u (rCurve s) s) (h (rCurve s) s)) < 0 :=
        div_neg_of_pos_of_neg hnum hden
      exact mul_pos_of_neg_of_neg hdiv hβ_neg
    linarith
  obtain ⟨hden_pos, hblow⟩ :=
    riccati_blowup_lower_bound hτ_pos.le hy_cont hy_pos hy_deriv hineq
  have hy0_eq : y 0 = -weightedBetaAt m γ h u rStar 0 := by
    dsimp only [y]
    rw [hrCurve_zero]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := hden_pos t ht
    rw [hy0_eq] at h1
    dsimp only [c] at h1
    linarith [show 1 - hBarHi ^ (-weightExponent γ) * -weightedBetaAt m γ h u rStar 0 * t =
      1 + weightedBetaAt m γ h u rStar 0 * hBarHi ^ (-weightExponent γ) * t by ring]
  · have h2 := hblow t ht
    rw [hy0_eq] at h2
    dsimp only [y, c] at h2
    convert h2 using 2
    ring

/-- **Finite-time singularity formation for supersonic inward radial Euler waves (Theorem 3.1)**:
For $\gamma \ge 3$ and $m \ge 1$, suppose the initial data on $[r_1, r_2]$ satisfy the supersonic
inward regime (`IsSupersonicInwardInitialData`, together with `hγ_sup`, which holds automatically
when $\gamma = 3$ and gives $\overline{h} \le \frac{1}{3(\gamma - 1)}\overline{u}$ when
$\gamma > 3$), and at some interior point $r_* \in (r_1, r_2)$ the initial weighted negative
gradient satisfies
$\tilde{\beta}(r_*, 0) \le -N(T, r_*)\,\overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}}$.
Then no `C²` smooth radial compressible Euler solution can exist on a neighborhood of the
characteristic lens $\Omega_T$ up to time $T \le \widetilde{T}$ (since $-\tilde{\beta}(r_*(t), t)$
must blow up along the `1`-characteristic through $(r_*, 0)$ at or before
$t = 1 / N(T, r_*) \le T$). -/
theorem finite_time_singularity_supersonic_inward_wave
    {m : ℕ} {γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi T rStar : ℝ}
    {U : Set (ℝ × ℝ)} {rBar₁ rBar₂ : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hinit : IsSupersonicInwardInitialData
      m γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi h u)
    (hγ_sup : γ = 3 ∨ hBarHi ≤ (1 / (3 * (γ - 1))) * uBarHi)
    (hT_pos : 0 < T)
    (hT : T ≤ maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi)
    (hrBar₁_curve : IsCharCurve2On h u rBar₁ (Set.Icc 0 T))
    (hrBar₂_curve : IsCharCurve1On h u rBar₂ (Set.Icc 0 T))
    (hrBar₁₀ : rBar₁ 0 = r₁) (hrBar₂₀ : rBar₂ 0 = r₂)
    (hord : ∀ t ∈ Set.Icc 0 T, rBar₁ t ≤ rBar₂ t)
    (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U)
    (hrStar : rStar ∈ Set.Ioo r₁ r₂)
    (hβStar : weightedBetaAt m γ h u rStar 0 ≤
      -blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar * hBarHi ^ weightExponent γ) :
    False := by
  have ⟨_, _, _, _, _, hhLo, hh, hh_u, hu, _, _, _, _, _, _, _⟩ := hinit
  have hhHi_pos : 0 < hBarHi := hhLo.trans hh
  have huHi_pos : 0 < uBarHi := by linarith
  let N : ℝ := blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar
  let τ : ℝ := 1 / N
  have hN_pos : 0 < N := blowupConstantN_pos hT_pos
  have hτ_pos : 0 < τ := one_div_pos.2 hN_pos
  have hτT : τ ≤ T := inv_blowupConstantN_le_T hT_pos
  have hSub_τ : Set.Icc 0 τ ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans hτT⟩
  have hOmega_sub : charLensOmega rBar₁ rBar₂ τ ⊆ charLensOmega rBar₁ rBar₂ T :=
    fun p hp ↦ ⟨hp.1, hp.2.1.trans hτT, hp.2.2.1, hp.2.2.2⟩
  have hOmega_comp : IsCompact (charLensOmega rBar₁ rBar₂ τ) :=
    isCompact_charLensOmega
      (fun t ht ↦ (hrBar₁_curve t (hSub_τ ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hrBar₂_curve t (hSub_τ ht)).continuousAt.continuousWithinAt)
  have hp0 : (rStar, 0) ∈ charLensOmega rBar₁ rBar₂ τ :=
    ⟨le_rfl, hτ_pos.le, by rw [hrBar₁₀]; exact hrStar.1.le, by rw [hrBar₂₀]; exact hrStar.2.le⟩
  obtain ⟨rCurve, hrCurve_cont, hrCurve_zero, hrCurve_ode_K⟩ :=
    exists_char1_through hU hOmega_comp (hOmega_sub.trans hOmegaU)
      (hsol.1.of_le one_le_two) (hsol.2.1.of_le one_le_two) hp0
  have hinvT := invariantRegion_on_charLensOmega hU hsol hinit hγ_sup hT_pos.le hT
    hrBar₁_curve hrBar₂_curve hrBar₁₀ hrBar₂₀ hord hOmegaU
  have hrCurve_mem := char1_interior_mem_charLensOmega hU
    (hsol.1.of_le one_le_two) (hsol.2.1.of_le one_le_two)
    hrStar.1 hrStar.2 hhHi_pos hh_u
    hT_pos hτ_pos.le le_rfl
    (fun t ht ↦ hrBar₁_curve t (hSub_τ ht))
    (fun t ht ↦ hrBar₂_curve t (hSub_τ ht))
    hrBar₁₀ hrBar₂₀ (fun t ht ↦ hord t (hSub_τ ht))
    (hOmega_sub.trans hOmegaU)
    (fun p hp ↦ by
      have hi := hinvT p (hOmega_sub hp)
      exact ⟨hi.1.le, hi.2.1.le, (mul_pos (Real.exp_pos _) hhLo).le.trans hi.2.2.1.le,
        hi.2.2.2.1.le⟩)
    hrCurve_cont hrCurve_zero
    (fun s hs hmem ↦ hrCurve_ode_K s hmem)
  have hrCurve_ode : IsCharCurve1On h u rCurve (Set.Icc 0 τ) :=
    fun s hs ↦ hrCurve_ode_K s (hrCurve_mem s hs)
  have hden := (riccati_blowup_along_char1 (T := T) hU hsol hinit hγ_sup hT_pos hT
    hrBar₁_curve hrBar₂_curve hrBar₁₀ hrBar₂₀ hord hOmegaU
    hrStar hτ_pos hτT le_rfl hrCurve_zero hrCurve_ode).1 τ ⟨hτ_pos.le, le_rfl⟩
  have hfac_pos : 0 < hBarHi ^ (-weightExponent γ) * τ :=
    mul_pos (Real.rpow_pos_of_pos hhHi_pos _) hτ_pos
  have hmul := mul_le_mul_of_nonneg_right hβStar hfac_pos.le
  have hrhs_eq :
      (-N * hBarHi ^ weightExponent γ) * (hBarHi ^ (-weightExponent γ) * τ) = -1 := by
    have hpow : hBarHi ^ weightExponent γ * hBarHi ^ (-weightExponent γ) = 1 := by
      rw [← Real.rpow_add hhHi_pos, add_neg_cancel, Real.rpow_zero]
    calc
      (-N * hBarHi ^ weightExponent γ) * (hBarHi ^ (-weightExponent γ) * τ)
          = -(N * τ) * (hBarHi ^ weightExponent γ * hBarHi ^ (-weightExponent γ)) := by ring
      _ = -(N * (1 / N)) * 1 := by rw [hpow]
      _ = -1 := by rw [mul_one_div_cancel hN_pos.ne', mul_one]
  dsimp only [N, τ] at hmul hrhs_eq
  linarith

/-- Exact $\gamma = 3$ specialization of Theorem 3.1: when $\gamma = 3$, the weight
exponent $\frac{\gamma - 3}{2(\gamma - 1)}$ vanishes, so the blowup condition is literally
$\tilde{\beta}(r_*, 0) \le -N(T, r_*)$ with
$N(T, r_*) = \max\bigl\{\overline{\beta},\ \frac{1}{T},\
\frac{\underline{u} + 2\overline{h}}{r_* - r_1}\bigr\}$. -/
theorem finite_time_singularity_gamma_three
    {m : ℕ} {r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi T rStar : ℝ}
    {U : Set (ℝ × ℝ)} {rBar₁ rBar₂ : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m 3 U h u)
    (hinit : IsSupersonicInwardInitialData
      m 3 r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi h u)
    (hT_pos : 0 < T)
    (hT : T ≤ maxExistenceTimeTilde m 3 r₀ r₁ hBarLo hBarHi uBarLo αBarHi)
    (hrBar₁_curve : IsCharCurve2On h u rBar₁ (Set.Icc 0 T))
    (hrBar₂_curve : IsCharCurve1On h u rBar₂ (Set.Icc 0 T))
    (hrBar₁₀ : rBar₁ 0 = r₁) (hrBar₂₀ : rBar₂ 0 = r₂)
    (hord : ∀ t ∈ Set.Icc 0 T, rBar₁ t ≤ rBar₂ t)
    (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U)
    (hrStar : rStar ∈ Set.Ioo r₁ r₂)
    (hβStar : weightedBetaAt m 3 h u rStar 0 ≤
      -max βBarHi (max (1 / T) ((uBarLo + 2 * hBarHi) / (rStar - r₁)))) :
    False := by
  refine finite_time_singularity_supersonic_inward_wave hU hsol hinit (Or.inl rfl)
    hT_pos hT hrBar₁_curve hrBar₂_curve hrBar₁₀ hrBar₂₀ hord hOmegaU hrStar ?_
  simpa only [weightExponent_three, Real.rpow_zero, mul_one, blowupConstantN_three] using hβStar

/-! ### 5. Intended-Domain Non-Vacuity Witness ($m = 2$, $\gamma = 3$) -/

/-- Non-vacuity witness for the supersonic inward wave regime (`IsSupersonicInwardInitialData`
together with the blowup threshold $\tilde{\beta}(r_*, 0) \le -N(T, r_*)$): in 3D spherical
symmetry ($m = 2$, $\gamma = 3$), explicit smooth supersonic inward initial data on
$[2, 2 + 10^{-4}]$ with a localized $\arctan$ compression layer at $r_* = 2 + \frac{1}{2} \cdot
10^{-4}$ satisfy all initial-data inequalities, $0 < T \le \widetilde{T}$, and the blowup
threshold simultaneously. -/
theorem exists_nonvacuous_supersonic_inward_regime :
    ∃ (m : ℕ) (γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi T rStar : ℝ)
      (h u : ℝ → ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry h) ∧
      ContDiff ℝ 2 (Function.uncurry u) ∧
      IsSupersonicInwardInitialData
        m γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi h u ∧
      (γ = 3 ∨ hBarHi ≤ (1 / (3 * (γ - 1))) * uBarHi) ∧
      0 < T ∧
      T ≤ maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi ∧
      rStar ∈ Set.Ioo r₁ r₂ ∧
      weightedBetaAt m γ h u rStar 0 ≤
        -blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar * hBarHi ^ weightExponent γ := by
  let m : ℕ := 2
  let γ : ℝ := 3
  let r₀ : ℝ := 1
  let r₁ : ℝ := 2
  let r₂ : ℝ := 2 + 1 / 10000
  let rStar : ℝ := 2 + 1 / 20000
  let hBarLo : ℝ := 1 / 2
  let hBarHi : ℝ := 1
  let uBarHi : ℝ := 4
  let uBarLo : ℝ := 6
  let αBarLo : ℝ := 29
  let αBarHi : ℝ := 45
  let βBarHi : ℝ := 600
  let T : ℝ := 1 / 100
  let h : ℝ → ℝ → ℝ := fun r _ ↦
    3 / 4 + (1 / 100) * Real.arctan (100000000 * (r - rStar)) + 500 * (r - rStar)
  let u : ℝ → ℝ → ℝ := fun r _ ↦
    -5 - (1 / 100) * Real.arctan (100000000 * (r - rStar)) - 464 * (r - rStar)
  have hhr_eq : ∀ r : ℝ, partialR h r 0 =
      1000000 / (1 + (100000000 * (r - rStar)) ^ 2) + 500 := by
    intro r
    rw [partialR_def]
    dsimp only [h]
    have hd1 : HasDerivAt (fun x : ℝ ↦ (100000000 : ℝ) * (x - rStar)) 100000000 r := by
      simpa only [sub_zero, mul_one] using ((hasDerivAt_id' r).sub_const rStar).const_mul 100000000
    have hd2 := (Real.hasDerivAt_arctan (100000000 * (r - rStar))).comp r hd1
    have hd3 : HasDerivAt (fun x : ℝ ↦ (500 : ℝ) * (x - rStar)) 500 r := by
      simpa only [sub_zero, mul_one] using ((hasDerivAt_id' r).sub_const rStar).const_mul 500
    have hd_tot : HasDerivAt
        (fun x : ℝ ↦ 3 / 4 + (1 / 100) * Real.arctan (100000000 * (x - rStar)) + 500 * (x - rStar))
        ((1 / 100 : ℝ) * (1 / (1 + (100000000 * (r - rStar)) ^ 2) * 100000000) + 500) r :=
      ((hd2.const_mul (1 / 100 : ℝ)).const_add (3 / 4 : ℝ)).add hd3
    rw [hd_tot.deriv]
    ring
  have hur_eq : ∀ r : ℝ, partialR u r 0 =
      -1000000 / (1 + (100000000 * (r - rStar)) ^ 2) - 464 := by
    intro r
    rw [partialR_def]
    dsimp only [u]
    have hd1 : HasDerivAt (fun x : ℝ ↦ (100000000 : ℝ) * (x - rStar)) 100000000 r := by
      simpa only [sub_zero, mul_one] using ((hasDerivAt_id' r).sub_const rStar).const_mul 100000000
    have hd2 := (Real.hasDerivAt_arctan (100000000 * (r - rStar))).comp r hd1
    have hd3 : HasDerivAt (fun x : ℝ ↦ (464 : ℝ) * (x - rStar)) 464 r := by
      simpa only [sub_zero, mul_one] using ((hasDerivAt_id' r).sub_const rStar).const_mul 464
    have hd_tot : HasDerivAt
        (fun x : ℝ ↦ -5 - (1 / 100) * Real.arctan (100000000 * (x - rStar)) - 464 * (x - rStar))
        (-((1 / 100 : ℝ) * (1 / (1 + (100000000 * (r - rStar)) ^ 2) * 100000000)) - 464) r :=
      ((hd2.const_mul (1 / 100 : ℝ)).const_sub (-5 : ℝ)).sub hd3
    rw [hd_tot.deriv]
    ring
  refine ⟨m, γ, r₀, r₁, r₂, hBarLo, hBarHi, uBarLo, uBarHi, αBarLo, αBarHi, βBarHi, T, rStar,
    h, u, ?_, ?_, ?_, Or.inl rfl, by norm_num [T], ?_, ?_, ?_⟩
  · have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (100000000 : ℝ) * (p.1 - rStar)) :=
      contDiff_const.mul (contDiff_fst.sub contDiff_const)
    have harctan : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.arctan (100000000 * (p.1 - rStar))) :=
      Real.contDiff_arctan.comp hlin
    exact (contDiff_const.add (contDiff_const.mul harctan)).add
      (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  · have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (100000000 : ℝ) * (p.1 - rStar)) :=
      contDiff_const.mul (contDiff_fst.sub contDiff_const)
    have harctan : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.arctan (100000000 * (p.1 - rStar))) :=
      Real.contDiff_arctan.comp hlin
    exact (contDiff_const.sub (contDiff_const.mul harctan)).sub
      (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  · have harctan_abs : ∀ y : ℝ, -2 ≤ Real.arctan y ∧ Real.arctan y ≤ 2 := fun y ↦ by
      have h1 : Real.arctan y < Real.pi / 2 := Real.arctan_lt_pi_div_two y
      have h2 : -(Real.pi / 2) < Real.arctan y := Real.neg_pi_div_two_lt_arctan y
      have hpi : Real.pi < 4 := Real.pi_lt_four
      exact ⟨by linarith, by linarith⟩
    refine ⟨by norm_num [m], by norm_num [γ], by norm_num [r₀], by norm_num [r₀, r₁],
      by norm_num [r₁, r₂], by norm_num [hBarLo], by norm_num [hBarLo, hBarHi],
      by norm_num [hBarHi, uBarHi], by norm_num [uBarHi, uBarLo], by norm_num [αBarLo],
      by norm_num [αBarLo, αBarHi], by norm_num [βBarHi], ?_, ?_, ?_, ?_⟩
    · dsimp only [m, γ, r₀, hBarHi, uBarLo, αBarLo]
      rw [alphaLowerStar_three]
      norm_num
    · dsimp only [m, γ, r₂, hBarLo, uBarHi, αBarLo, βBarHi]
      rw [betaThresholdLower_three]
      norm_num
    · intro r hr
      have hr1 : 2 ≤ r := hr.1
      have hr2 : r ≤ 2 + 1 / 10000 := hr.2
      obtain ⟨ha_lo, ha_hi⟩ := harctan_abs (100000000 * (r - rStar))
      dsimp only [rStar] at ha_lo ha_hi
      dsimp only [h, u, hBarLo, hBarHi, uBarLo, uBarHi, rStar] at hr1 hr2 ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro r hr
      have hr1 : 2 ≤ r := hr.1
      have hr2 : r ≤ 2 + 1 / 10000 := hr.2
      obtain ⟨ha_lo, ha_hi⟩ := harctan_abs (100000000 * (r - rStar))
      dsimp only [rStar] at ha_lo ha_hi
      have hh_bds : 7 / 10 ≤ h r 0 ∧ h r 0 ≤ 4 / 5 := by
        dsimp only [h, rStar] at hr1 hr2 ⊢
        exact ⟨by linarith, by linarith⟩
      have hu_bds : -51 / 10 ≤ u r 0 ∧ u r 0 ≤ -49 / 10 := by
        dsimp only [u, rStar] at hr1 hr2 ⊢
        exact ⟨by linarith, by linarith⟩
      have hsum_deriv : partialR u r 0 + (2 / (γ - 1)) * partialR h r 0 = 36 := by
        rw [hhr_eq r, hur_eq r]
        dsimp only [γ]
        ring
      have hdiff_deriv : partialR u r 0 - (2 / (γ - 1)) * partialR h r 0 ≤ -964 := by
        rw [hhr_eq r, hur_eq r]
        dsimp only [γ, rStar]
        norm_num
        rw [neg_div]
        have hterm_pos : 0 < 1000000 / (1 + (100000000 * (r - 40001 / 20000)) ^ 2) := by positivity
        linarith
      have hα_geom_pos : 0 < (m : ℝ) * h r 0 * u r 0 / (r * charSpeed2 (u r 0) (h r 0)) := by
        rw [charSpeed2_def]
        have hnum : (m : ℝ) * h r 0 * u r 0 < 0 := by
          dsimp only [m]
          norm_num
          nlinarith [hh_bds.1, hu_bds.2]
        have hden : r * (u r 0 + h r 0) < 0 := by
          nlinarith [hr1, hu_bds.2, hh_bds.2]
        exact div_pos_of_neg_of_neg hnum hden
      have hα_geom_lt : (m : ℝ) * h r 0 * u r 0 / (r * charSpeed2 (u r 0) (h r 0)) < 5 := by
        rw [charSpeed2_def]
        have hden : r * (u r 0 + h r 0) < -8 := by
          nlinarith [hr1, hr2, hu_bds.1, hu_bds.2, hh_bds.1, hh_bds.2]
        rw [div_lt_iff_of_neg (by linarith)]
        dsimp only [m]
        norm_num
        nlinarith [hh_bds.1, hh_bds.2, hu_bds.1, hu_bds.2]
      have hβ_geom_pos : 0 < (m : ℝ) * h r 0 * u r 0 / (r * charSpeed1 (u r 0) (h r 0)) := by
        rw [charSpeed1_def]
        have hnum : (m : ℝ) * h r 0 * u r 0 < 0 := by
          dsimp only [m]
          norm_num
          nlinarith [hh_bds.1, hu_bds.2]
        have hden : r * (u r 0 - h r 0) < 0 := by
          nlinarith [hr1, hu_bds.2, hh_bds.1]
        exact div_pos_of_neg_of_neg hnum hden
      refine ⟨?_, ?_, ?_⟩
      · rw [weightedAlphaAt_def]
        dsimp only [γ, αBarLo]
        rw [weightedAlpha_three, gradAlpha_def, hsum_deriv]
        linarith
      · rw [weightedAlphaAt_def]
        dsimp only [γ, αBarHi]
        rw [weightedAlpha_three, gradAlpha_def, hsum_deriv]
        linarith
      · rw [weightedBetaAt_def]
        dsimp only [γ, βBarHi]
        rw [weightedBeta_three, gradBeta_def]
        linarith
  · dsimp only [m, γ, r₀, r₁, hBarLo, hBarHi, uBarLo, αBarHi, T]
    rw [maxExistenceTimeTilde_def, alphaUpperStar_three]
    norm_num
  · dsimp only [r₁, r₂, rStar]
    exact ⟨by norm_num, by norm_num⟩
  · have hN_val : blowupConstantN γ r₁ hBarHi uBarLo βBarHi T rStar = 160000 := by
      dsimp only [γ, r₁, hBarHi, uBarLo, βBarHi, T, rStar]
      rw [blowupConstantN_three]
      norm_num
    have hβ_at_star : weightedBetaAt m γ h u rStar 0 ≤ -2000964 := by
      have hh_star : h rStar 0 = 3 / 4 := by
        dsimp only [h]
        simp
      have hu_star : u rStar 0 = -5 := by
        dsimp only [u]
        simp
      have hhr_star : partialR h rStar 0 = 1000500 := by
        rw [hhr_eq rStar]
        simp
        norm_num
      have hur_star : partialR u rStar 0 = -1000464 := by
        rw [hur_eq rStar]
        simp
        norm_num
      rw [weightedBetaAt_def]
      dsimp only [m, γ]
      rw [weightedBeta_three, gradBeta_def, charSpeed1_def, hh_star, hu_star, hhr_star, hur_star]
      dsimp only [rStar]
      norm_num
    rw [hN_val]
    dsimp only [γ, hBarHi]
    rw [weightExponent_three, Real.rpow_zero]
    linarith

end

end

end Papers.arxiv_2511_15180
