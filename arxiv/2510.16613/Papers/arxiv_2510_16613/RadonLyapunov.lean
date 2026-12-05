module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.RadonPrufer

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Glued-Ellipse Lyapunov Estimates and QII/QIV Time Delay (`arXiv:2510.16613`)

Formalization of the glued-ellipse Lyapunov derivatives, quadrant amplitude bounds, half-turn
grid estimates, QII/QIV logarithmic time-delay lower bound, and QIII crossing reduction from
Section 3 of Rozanova & Chizhonkov (`arXiv:2510.16613v1`).
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology intervalIntegral

/-! ### Glued-Ellipse Lyapunov Derivatives and Quadrant Bounds -/

/-- Along `u' = K v`, `v' = -u`, the Euclidean squared radius `u² + v²` satisfies
`(u² + v²)' = 2 (K - 1) u v`. -/
theorem hasDerivWithinAt_u_sq_add_v_sq {K u v : ℝ → ℝ} {S : Set ℝ} {θ : ℝ}
    (hu : HasDerivWithinAt u (K θ * v θ) S θ) (hv : HasDerivWithinAt v (-u θ) S θ) :
    HasDerivWithinAt (fun s ↦ u s ^ 2 + v s ^ 2) (2 * (K θ - 1) * u θ * v θ) S θ := by
  refine ((hu.pow 2).add (hv.pow 2)).congr_deriv ?_
  ring

/-- Along `u' = K v`, `v' = -u`, the inner ellipse energy `u² + K_- v²` satisfies
`(u² + K_- v²)' = 2 (K - K_-) u v`. -/
theorem hasDerivWithinAt_u_sq_add_KMin_mul_v_sq {K u v : ℝ → ℝ} {KMin : ℝ} {S : Set ℝ} {θ : ℝ}
    (hu : HasDerivWithinAt u (K θ * v θ) S θ) (hv : HasDerivWithinAt v (-u θ) S θ) :
    HasDerivWithinAt (fun s ↦ u s ^ 2 + KMin * v s ^ 2)
      (2 * (K θ - KMin) * u θ * v θ) S θ := by
  refine ((hu.pow 2).add ((hv.pow 2).const_mul KMin)).congr_deriv ?_
  ring

/-- In QI and QIII (`u v ≥ 0`), when `K ≤ 1`, `u² + v²` is antitone on `[a, b]`. -/
theorem u_sq_add_v_sq_antitoneOn_of_mul_nonneg {K u v : ℝ → ℝ} {a b : ℝ}
    (hK : ∀ θ ∈ Icc a b, K θ ≤ 1)
    (hu : ∀ θ ∈ Icc a b, HasDerivWithinAt u (K θ * v θ) (Icc a b) θ)
    (hv : ∀ θ ∈ Icc a b, HasDerivWithinAt v (-u θ) (Icc a b) θ)
    (huv : ∀ θ ∈ Icc a b, 0 ≤ u θ * v θ) :
    AntitoneOn (fun s ↦ u s ^ 2 + v s ^ 2) (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun θ hθ ↦ (hasDerivWithinAt_u_sq_add_v_sq (hu θ hθ) (hv θ hθ)).continuousWithinAt)
    (fun θ hθ ↦ (hasDerivWithinAt_u_sq_add_v_sq (hu θ (interior_subset hθ))
      (hv θ (interior_subset hθ))).mono interior_subset)
    (fun θ hθ ↦ ?_)
  have hθ' : θ ∈ Icc a b := interior_subset hθ
  have hK1 : K θ - 1 ≤ 0 := sub_nonpos.2 (hK θ hθ')
  have hid : 2 * (K θ - 1) * u θ * v θ = 2 * (K θ - 1) * (u θ * v θ) := by ring
  rw [hid]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hK1) (huv θ hθ')

/-- In QII and QIV (`u v ≤ 0`), when `K_- ≤ K`, `u² + K_- v²` is antitone on `[a, b]`. -/
theorem u_sq_add_KMin_mul_v_sq_antitoneOn_of_mul_nonpos {K u v : ℝ → ℝ} {KMin a b : ℝ}
    (hK : ∀ θ ∈ Icc a b, KMin ≤ K θ)
    (hu : ∀ θ ∈ Icc a b, HasDerivWithinAt u (K θ * v θ) (Icc a b) θ)
    (hv : ∀ θ ∈ Icc a b, HasDerivWithinAt v (-u θ) (Icc a b) θ)
    (huv : ∀ θ ∈ Icc a b, u θ * v θ ≤ 0) :
    AntitoneOn (fun s ↦ u s ^ 2 + KMin * v s ^ 2) (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun θ hθ ↦
      (hasDerivWithinAt_u_sq_add_KMin_mul_v_sq (hu θ hθ) (hv θ hθ)).continuousWithinAt)
    (fun θ hθ ↦ (hasDerivWithinAt_u_sq_add_KMin_mul_v_sq (hu θ (interior_subset hθ))
      (hv θ (interior_subset hθ))).mono interior_subset)
    (fun θ hθ ↦ ?_)
  have hθ' : θ ∈ Icc a b := interior_subset hθ
  have hK0 : 0 ≤ K θ - KMin := sub_nonneg.2 (hK θ hθ')
  have hid : 2 * (K θ - KMin) * u θ * v θ = 2 * (K θ - KMin) * (u θ * v θ) := by ring
  rw [hid]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hK0) (huv θ hθ')

/-- Across any QII/QIV interval `[a, b]` (`u v ≤ 0`) with `0 < K_- ≤ min(K, 1)`,
`r(b)² ≤ K_-⁻¹ (u(a)² + K_- v(a)²)` and `r(b)² ≤ K_-⁻¹ r(a)²`. -/
theorem radius_sq_le_inv_KMin_mul_of_mul_nonpos {K u v : ℝ → ℝ} {KMin a b : ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1) (hab : a ≤ b)
    (hK : ∀ θ ∈ Icc a b, KMin ≤ K θ)
    (hu : ∀ θ ∈ Icc a b, HasDerivWithinAt u (K θ * v θ) (Icc a b) θ)
    (hv : ∀ θ ∈ Icc a b, HasDerivWithinAt v (-u θ) (Icc a b) θ)
    (huv : ∀ θ ∈ Icc a b, u θ * v θ ≤ 0) :
    u b ^ 2 + v b ^ 2 ≤ KMin⁻¹ * (u a ^ 2 + KMin * v a ^ 2) ∧
      u b ^ 2 + v b ^ 2 ≤ KMin⁻¹ * (u a ^ 2 + v a ^ 2) := by
  have hanti := u_sq_add_KMin_mul_v_sq_antitoneOn_of_mul_nonpos hK hu hv huv
  have hle : u b ^ 2 + KMin * v b ^ 2 ≤ u a ^ 2 + KMin * v a ^ 2 :=
    hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hlo : KMin * (u b ^ 2 + v b ^ 2) ≤ u b ^ 2 + KMin * v b ^ 2 := by
    nlinarith [sq_nonneg (u b)]
  have h1 : u b ^ 2 + v b ^ 2 ≤ KMin⁻¹ * (u a ^ 2 + KMin * v a ^ 2) := by
    calc u b ^ 2 + v b ^ 2 = KMin⁻¹ * (KMin * (u b ^ 2 + v b ^ 2)) := by
          field_simp [hKMin_pos.ne']
      _ ≤ KMin⁻¹ * (u a ^ 2 + KMin * v a ^ 2) :=
          mul_le_mul_of_nonneg_left (hlo.trans hle) (inv_nonneg.2 hKMin_pos.le)
  have hhi : u a ^ 2 + KMin * v a ^ 2 ≤ u a ^ 2 + v a ^ 2 := by
    nlinarith [sq_nonneg (v a)]
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hhi (inv_nonneg.2 hKMin_pos.le))⟩

/-! ### Phase Geometry, Half-Turn Bounds, and QII/QIV Time Delay -/

private lemma sin_mul_cos_nonneg_of_mem_Icc {ψ : ℝ} {m : ℕ}
    (hψ : ψ ∈ Icc (m * Real.pi) (m * Real.pi + Real.pi / 2)) :
    0 ≤ Real.sin ψ * Real.cos ψ := by
  set α := ψ - m * Real.pi
  have hα0 : 0 ≤ α := sub_nonneg.2 hψ.1
  have hα1 : α ≤ Real.pi / 2 := by linarith [hψ.2]
  have hψ_eq : ψ = α + (m : ℤ) * Real.pi := by dsimp only [α]; push_cast; ring
  have hsq : ((-1 : ℝ) ^ (m : ℤ)) ^ 2 = 1 := by
    rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hid : Real.sin ψ * Real.cos ψ = Real.sin α * Real.cos α := by
    rw [hψ_eq, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
    calc ((-1 : ℝ) ^ (m : ℤ) * Real.sin α) * ((-1 : ℝ) ^ (m : ℤ) * Real.cos α)
        = ((-1 : ℝ) ^ (m : ℤ)) ^ 2 * (Real.sin α * Real.cos α) := by ring
      _ = Real.sin α * Real.cos α := by rw [hsq, one_mul]
  rw [hid]
  have hsin : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (hα1.trans (by linarith [Real.pi_pos]))
  have hcos : 0 ≤ Real.cos α := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  exact mul_nonneg hsin hcos

private lemma sin_mul_cos_nonpos_of_mem_Icc {ψ : ℝ} {m : ℕ}
    (hψ : ψ ∈ Icc (m * Real.pi + Real.pi / 2) ((m + 1) * Real.pi)) :
    Real.sin ψ * Real.cos ψ ≤ 0 := by
  set α := ψ - m * Real.pi
  have hα0 : Real.pi / 2 ≤ α := by linarith [hψ.1]
  have hα1 : α ≤ Real.pi := by linarith [hψ.2]
  have hψ_eq : ψ = α + (m : ℤ) * Real.pi := by dsimp only [α]; push_cast; ring
  have hsq : ((-1 : ℝ) ^ (m : ℤ)) ^ 2 = 1 := by
    rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hid : Real.sin ψ * Real.cos ψ = Real.sin α * Real.cos α := by
    rw [hψ_eq, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
    calc ((-1 : ℝ) ^ (m : ℤ) * Real.sin α) * ((-1 : ℝ) ^ (m : ℤ) * Real.cos α)
        = ((-1 : ℝ) ^ (m : ℤ)) ^ 2 * (Real.sin α * Real.cos α) := by ring
      _ = Real.sin α * Real.cos α := by rw [hsq, one_mul]
  rw [hid]
  have hsin : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_trans (by positivity) hα0) hα1
  have hcos : Real.cos α ≤ 0 := by
    rw [← Real.sin_pi_div_two_sub, ← neg_nonneg, ← Real.sin_neg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  exact mul_nonpos_of_nonneg_of_nonpos hsin hcos

/-- Strict monotonicity of the Prüfer angle `φ` and monotonicity of `θ ↦ θ - φ θ` on `Ici 0`. -/
theorem prufer_phase_strictMono_and_theta_sub_phase_mono {P φ : ℝ → ℝ} {KMin : ℝ}
    (hKMin_pos : 0 < KMin)
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (hφ_deriv : ∀ θ ≥ 0,
      HasDerivAt φ (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) θ) :
    StrictMonoOn φ (Ici 0) ∧ MonotoneOn (fun θ ↦ θ - φ θ) (Ici 0) := by
  have hcont : ContinuousOn φ (Ici 0) :=
    fun θ hθ ↦ (hφ_deriv θ hθ).continuousAt.continuousWithinAt
  have hKMin_le : KMin ≤ 1 := (hK 0 le_rfl).1.trans (hK 0 le_rfl).2
  have hmono : StrictMonoOn φ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont (fun θ hθ ↦ ?_)
    have hθ0 : 0 ≤ θ := (interior_subset hθ : θ ∈ Ici 0)
    rw [(hφ_deriv θ hθ0).deriv]
    have h1 := mul_le_mul_of_nonneg_right (hK θ hθ0).1 (sq_nonneg (Real.cos (φ θ)))
    have h2 := mul_le_mul_of_nonneg_right hKMin_le (sq_nonneg (Real.sin (φ θ)))
    have hid : KMin * (Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) ≤
        plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2 := by linarith
    rw [Real.cos_sq_add_sin_sq, mul_one] at hid
    exact hKMin_pos.trans_le hid
  have hsub : MonotoneOn (fun θ ↦ θ - φ θ) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuousOn_id.sub hcont)
      (fun θ hθ ↦ ((hasDerivAt_id θ).sub (hφ_deriv θ (interior_subset hθ))).hasDerivWithinAt.mono
        interior_subset)
      (fun θ hθ ↦ ?_)
    have hθ0 : 0 ≤ θ := (interior_subset hθ : θ ∈ Ici 0)
    have hid : 1 - (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) =
        (1 - plasmaK (P θ)) * Real.cos (φ θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (φ θ)]
    rw [hid]
    exact mul_nonneg (sub_nonneg.2 (hK θ hθ0).2) (sq_nonneg _)
  exact ⟨hmono, hsub⟩

/-- Pythagorean amplitude identity `u θ ^ 2 + v θ ^ 2 = r θ ^ 2` from polar reconstruction. -/
theorem prufer_radius_sq_eq_u_sq_add_v_sq {u v r φ : ℝ → ℝ} {θ : ℝ}
    (hrec : u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ)) :
    u θ ^ 2 + v θ ^ 2 = r θ ^ 2 := by
  rw [hrec.1, hrec.2]
  calc (r θ * Real.sin (φ θ)) ^ 2 + (r θ * Real.cos (φ θ)) ^ 2
      = r θ ^ 2 * (Real.sin (φ θ) ^ 2 + Real.cos (φ θ) ^ 2) := by ring
    _ = r θ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- In QI and QIII (`φ ∈ [m π, m π + π / 2]`), the Prüfer amplitude `r` is nonincreasing. -/
theorem radius_antitone_even_quarter {P u v r φ : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hK : ∀ θ ≥ 0, plasmaK (P θ) ≤ 1)
    (hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ)
    (hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ)
    (hrecon : ∀ θ ≥ 0, 0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ))
    (hφ_mono : StrictMonoOn φ (Ici 0))
    (hφa : m * Real.pi ≤ φ a) (hφb : φ b ≤ m * Real.pi + Real.pi / 2) :
    r b ^ 2 ≤ r a ^ 2 ∧ r b ≤ r a := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ hτ ↦ ha0.trans hτ.1
  have hanti := u_sq_add_v_sq_antitoneOn_of_mul_nonneg
    (fun θ hθ ↦ hK θ (hsub hθ))
    (fun θ hθ ↦ (hu θ (hsub hθ)).mono hsub)
    (fun θ hθ ↦ (hv θ (hsub hθ)).mono hsub)
    (fun θ hθ ↦ by
      have ⟨_, huθ, hvθ⟩ := hrecon θ (hsub hθ)
      have hφθ : φ θ ∈ Icc (m * Real.pi) (m * Real.pi + Real.pi / 2) :=
        ⟨hφa.trans (hφ_mono.monotoneOn ha0 (hsub hθ) hθ.1),
         (hφ_mono.monotoneOn (hsub hθ) (ha0.trans hab) hθ.2).trans hφb⟩
      rw [huθ, hvθ]
      calc (r θ * Real.sin (φ θ)) * (r θ * Real.cos (φ θ))
          = r θ ^ 2 * (Real.sin (φ θ) * Real.cos (φ θ)) := by ring
        _ ≥ 0 := mul_nonneg (sq_nonneg _) (sin_mul_cos_nonneg_of_mem_Icc hφθ))
  have hle := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  dsimp only at hle
  rw [prufer_radius_sq_eq_u_sq_add_v_sq (hrecon b (ha0.trans hab)).2,
      prufer_radius_sq_eq_u_sq_add_v_sq (hrecon a ha0).2] at hle
  refine ⟨hle, ?_⟩
  nlinarith [(hrecon b (ha0.trans hab)).1, (hrecon a ha0).1]

/-- In QII and QIV (`φ ∈ [m π + π / 2, (m + 1) π]`), `r(b)² ≤ K_-⁻¹ (u(a)² + K_- v(a)²)` and
`r(b)² ≤ K_-⁻¹ r(a)²`. -/
theorem radius_bound_odd_quarter {P u v r φ : ℝ → ℝ} {KMin a b : ℝ} {m : ℕ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ))
    (hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ)
    (hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ)
    (hrecon : ∀ θ ≥ 0, 0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ))
    (hφ_mono : StrictMonoOn φ (Ici 0))
    (hφa : m * Real.pi + Real.pi / 2 ≤ φ a) (hφb : φ b ≤ (m + 1) * Real.pi) :
    r b ^ 2 ≤ KMin⁻¹ * (u a ^ 2 + KMin * v a ^ 2) ∧ r b ^ 2 ≤ KMin⁻¹ * r a ^ 2 := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ hτ ↦ ha0.trans hτ.1
  have hres := radius_sq_le_inv_KMin_mul_of_mul_nonpos hKMin_pos hKMin_le hab
    (fun θ hθ ↦ hK θ (hsub hθ))
    (fun θ hθ ↦ (hu θ (hsub hθ)).mono hsub)
    (fun θ hθ ↦ (hv θ (hsub hθ)).mono hsub)
    (fun θ hθ ↦ by
      have ⟨_, huθ, hvθ⟩ := hrecon θ (hsub hθ)
      have hφθ : φ θ ∈ Icc (m * Real.pi + Real.pi / 2) ((m + 1) * Real.pi) :=
        ⟨hφa.trans (hφ_mono.monotoneOn ha0 (hsub hθ) hθ.1),
         (hφ_mono.monotoneOn (hsub hθ) (ha0.trans hab) hθ.2).trans hφb⟩
      rw [huθ, hvθ]
      calc (r θ * Real.sin (φ θ)) * (r θ * Real.cos (φ θ))
          = r θ ^ 2 * (Real.sin (φ θ) * Real.cos (φ θ)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
            (sin_mul_cos_nonpos_of_mem_Icc hφθ))
  rw [prufer_radius_sq_eq_u_sq_add_v_sq (hrecon b (ha0.trans hab)).2,
      prufer_radius_sq_eq_u_sq_add_v_sq (hrecon a ha0).2] at hres
  exact hres

/-- Half-turn amplitude growth bound across `d` consecutive `π`-intervals starting from
`φ t₀ = k₀ π`. -/
theorem half_turn_grid_bound {P u v r φ : ℝ → ℝ} {KMin t₀ tEnd : ℝ} {k₀ : ℕ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1)
    (ht₀0 : 0 ≤ t₀) (ht₀_end : t₀ ≤ tEnd)
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ)
    (hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ)
    (hrecon : ∀ θ ≥ 0, 0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ))
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_mono : StrictMonoOn φ (Ici 0))
    (hφt₀ : φ t₀ = k₀ * Real.pi) :
    ∀ d : ℕ, (k₀ + d : ℕ) * Real.pi ≤ φ tEnd →
      ∃ td ∈ Icc t₀ tEnd, φ td = (k₀ + d : ℕ) * Real.pi ∧
        r td ^ 2 ≤ KMin⁻¹ ^ d * r t₀ ^ 2 ∧
        ((∀ (m : ℕ) (a b : ℝ), a ∈ Icc t₀ tEnd → b ∈ Icc t₀ tEnd → a ≤ b →
            φ a ∈ Ico (m * Real.pi + Real.pi / 2) ((m + 1) * Real.pi) →
            φ b = (m + 1) * Real.pi → r b < 4 * r a) →
          r td ≤ 4 ^ d * r t₀) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨t₀, left_mem_Icc.2 ht₀_end, by simpa using hφt₀, by simp, fun _ ↦ by simp⟩
  | succ d ih =>
    intro hle_end
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hd_end : ((k₀ + d : ℕ) : ℝ) * Real.pi ≤ φ tEnd := by
      have : ((k₀ + d : ℕ) : ℝ) * Real.pi ≤ ((k₀ + (d + 1) : ℕ) : ℝ) * Real.pi := by
        push_cast; nlinarith
      exact this.trans hle_end
    obtain ⟨td, htd_mem, hφtd, hK_td, h4_td⟩ := ih hd_end
    have hsub_td : Icc td tEnd ⊆ Ici 0 := fun _ hτ ↦ (ht₀0.trans htd_mem.1).trans hτ.1
    have hsucc_mem : ((k₀ + d + 1 : ℕ) : ℝ) * Real.pi ∈ Icc (φ td) (φ tEnd) := by
      rw [hφtd]
      refine ⟨?_, by simpa only [Nat.add_assoc] using hle_end⟩
      push_cast; linarith
    obtain ⟨tNext, htNext_mem, hφtNext⟩ := intermediate_value_Icc htd_mem.2
      (hφ_cont.mono hsub_td) hsucc_mem
    have hmid_mem_val : ((k₀ + d : ℕ) : ℝ) * Real.pi + Real.pi / 2 ∈ Icc (φ td) (φ tNext) := by
      rw [hφtd, hφtNext]; push_cast; constructor <;> linarith
    obtain ⟨tMid, htMid_mem, hφtMid⟩ := intermediate_value_Icc htNext_mem.1
      (hφ_cont.mono (fun _ hτ ↦ (ht₀0.trans (htd_mem.1.trans hτ.1)))) hmid_mem_val
    have htd0 : 0 ≤ td := ht₀0.trans htd_mem.1
    have htMid0 : 0 ≤ tMid := htd0.trans htMid_mem.1
    have hr_q1 := radius_antitone_even_quarter htd0 htMid_mem.1
      (fun θ hθ ↦ (hK θ hθ).2) hu hv hrecon hφ_mono (le_of_eq hφtd.symm) (le_of_eq hφtMid)
    have hr_q2 := radius_bound_odd_quarter hKMin_pos hKMin_le htMid0 htMid_mem.2
      (fun θ hθ ↦ (hK θ hθ).1) hu hv hrecon hφ_mono (le_of_eq hφtMid.symm)
      (by rw [hφtNext]; push_cast; linarith)
    have htNext_in : tNext ∈ Icc t₀ tEnd := ⟨htd_mem.1.trans htNext_mem.1, htNext_mem.2⟩
    have htMid_in : tMid ∈ Icc t₀ tEnd :=
      ⟨htd_mem.1.trans htMid_mem.1, htMid_mem.2.trans htNext_mem.2⟩
    refine ⟨tNext, htNext_in, by simpa only [Nat.add_assoc] using hφtNext, ?_, ?_⟩
    · calc r tNext ^ 2 ≤ KMin⁻¹ * r tMid ^ 2 := hr_q2.2
        _ ≤ KMin⁻¹ * r td ^ 2 := mul_le_mul_of_nonneg_left hr_q1.1 (inv_nonneg.2 hKMin_pos.le)
        _ ≤ KMin⁻¹ * (KMin⁻¹ ^ d * r t₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hK_td (inv_nonneg.2 hKMin_pos.le)
        _ = KMin⁻¹ ^ (d + 1) * r t₀ ^ 2 := by rw [pow_succ']; ring
    · intro hno4
      have h4_step := hno4 (k₀ + d) tMid tNext htMid_in htNext_in htMid_mem.2
        ⟨by rw [hφtMid], by rw [hφtMid]; push_cast; linarith⟩
        (by rw [hφtNext]; push_cast; ring)
      calc r tNext ≤ 4 * r tMid := h4_step.le
        _ ≤ 4 * r td := by linarith [hr_q1.2]
        _ ≤ 4 * (4 ^ d * r t₀) := by linarith [h4_td hno4]
        _ = 4 ^ (d + 1) * r t₀ := by rw [pow_succ']; ring

private lemma sqrt_three_bound_aux :
    (1 : ℝ) / 2 < (1 / Real.sqrt 3) * Real.log (2 * Real.sqrt 3) := by
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsub_pos : 0 < 1 - Real.sqrt 3 / 4 := by
    have : Real.sqrt 3 < 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hexp1 : 1 - Real.sqrt 3 / 4 ≤ Real.exp (-(Real.sqrt 3 / 4)) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(Real.sqrt 3 / 4))
  have hexp2 : (1 - Real.sqrt 3 / 4) ^ 2 ≤ Real.exp (-(Real.sqrt 3 / 2)) := by
    have hsq := pow_le_pow_left₀ hsub_pos.le hexp1 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * -(Real.sqrt 3 / 4) = -(Real.sqrt 3 / 2) by
      push_cast; ring] at hsq
  have hnum_lt : 1 / (2 * Real.sqrt 3) < (1 - Real.sqrt 3 / 4) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h19 : (32 : ℝ) < 19 * Real.sqrt 3 := by
      have hsq : (32 : ℝ) ^ 2 < (19 * Real.sqrt 3) ^ 2 := by nlinarith [hsq3]
      nlinarith [h3_pos]
    nlinarith [hsq3]
  have hinv_exp : 1 / (2 * Real.sqrt 3) < (Real.exp (Real.sqrt 3 / 2))⁻¹ := by
    rw [← Real.exp_neg]; exact hnum_lt.trans_le hexp2
  have hexp_lt : Real.exp (Real.sqrt 3 / 2) < 2 * Real.sqrt 3 := by
    rw [one_div] at hinv_exp
    exact (inv_lt_inv₀ (by positivity) (Real.exp_pos _)).1 hinv_exp
  have hlog : Real.sqrt 3 / 2 < Real.log (2 * Real.sqrt 3) := by
    rw [← Real.log_exp (Real.sqrt 3 / 2)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  rw [show (1 : ℝ) / Real.sqrt 3 * Real.log (2 * Real.sqrt 3) =
    Real.log (2 * Real.sqrt 3) / Real.sqrt 3 by ring, lt_div_iff₀ h3_pos]
  linarith

/-- **QII/QIV logarithmic time-delay bound**: whenever `4 * r a ≤ r b` on a QII/QIV arc ending
at `(m + 1) π`, the lag `(b - φ b) - (a - φ a)` exceeds `1 / 2`. -/
theorem qii_qiv_time_delay {P u v r φ : ℝ → ℝ} {KMin a b : ℝ} {m : ℕ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hK : ∀ θ ≥ 0, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ)
    (hv : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt v (-u θ) (Ici 0) θ)
    (hrecon : ∀ θ ≥ 0, 0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ))
    (hprufer : ODE.IsPruferSolOn (fun θ ↦ (plasmaK (P θ))⁻¹) (fun _ ↦ 1) r φ (Ici 0))
    (hφ_deriv : ∀ θ ≥ 0,
      HasDerivAt φ (plasmaK (P θ) * Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2) θ)
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_mono : StrictMonoOn φ (Ici 0))
    (hφa : φ a ∈ Ico (m * Real.pi + Real.pi / 2) ((m + 1) * Real.pi))
    (hφb : φ b = (m + 1) * Real.pi)
    (h4 : 4 * r a ≤ r b) :
    (1 : ℝ) / 2 < (b - φ b) - (a - φ a) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set ψc : ℝ := max (φ a) (m * Real.pi + 2 * Real.pi / 3)
  have hψc_mem : ψc ∈ Icc (φ a) (φ b) := by
    refine ⟨le_max_left _ _, max_le (hφa.2.le.trans hφb.ge) ?_⟩
    rw [hφb]; linarith
  have hsub_ab : Icc a b ⊆ Ici 0 := fun _ hτ ↦ ha0.trans hτ.1
  obtain ⟨c, hc_mem, hφc⟩ := intermediate_value_Icc hab (hφ_cont.mono hsub_ab) hψc_mem
  have hc0 : 0 ≤ c := ha0.trans hc_mem.1
  have hb0 : 0 ≤ b := ha0.trans hab
  have hrc_pos : 0 < r c := (hrecon c hc0).1
  have hrb_pos : 0 < r b := (hrecon b hb0).1
  have hra_pos : 0 < r a := (hrecon a ha0).1
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrc_le : r c ≤ (2 / Real.sqrt 3) * r a := by
    rcases le_or_gt (m * Real.pi + 2 * Real.pi / 3) (φ a) with hge | hlt
    · have hψc_eq : ψc = φ a := max_eq_left hge
      have hca : c = a := hφ_mono.injOn hc0 ha0 (hφc.trans hψc_eq)
      rw [hca]
      have h1_le : 1 ≤ 2 / Real.sqrt 3 := by
        rw [le_div_iff₀ h3_pos, one_mul]
        exact ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
      nlinarith
    · have hψc_eq : ψc = m * Real.pi + 2 * Real.pi / 3 := max_eq_right hlt.le
      have hφc_eq : φ c = m * Real.pi + 2 * Real.pi / 3 := hφc.trans hψc_eq
      have hanti := u_sq_add_KMin_mul_v_sq_antitoneOn_of_mul_nonpos
        (fun θ hθ ↦ (hK θ (ha0.trans hθ.1)).1)
        (fun θ hθ ↦ (hu θ (ha0.trans hθ.1)).mono (fun (_ : ℝ) (hx : _ ∈ Icc a c) ↦ ha0.trans hx.1))
        (fun θ hθ ↦ (hv θ (ha0.trans hθ.1)).mono (fun (_ : ℝ) (hx : _ ∈ Icc a c) ↦ ha0.trans hx.1))
        (fun θ hθ ↦ by
          have ⟨_, huθ, hvθ⟩ := hrecon θ (ha0.trans hθ.1)
          have hφθ : φ θ ∈ Icc (m * Real.pi + Real.pi / 2) ((m + 1) * Real.pi) :=
            ⟨hφa.1.trans (hφ_mono.monotoneOn ha0 (ha0.trans hθ.1) hθ.1),
             (hφ_mono.monotoneOn (ha0.trans hθ.1) hc0 hθ.2).trans (by rw [hφc_eq]; linarith)⟩
          rw [huθ, hvθ]
          calc (r θ * Real.sin (φ θ)) * (r θ * Real.cos (φ θ))
              = r θ ^ 2 * (Real.sin (φ θ) * Real.cos (φ θ)) := by ring
            _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
                (sin_mul_cos_nonpos_of_mem_Icc hφθ))
      have hle_e := hanti (left_mem_Icc.2 hc_mem.1) (right_mem_Icc.2 hc_mem.1) hc_mem.1
      have hsin_sq : Real.sin (φ c) ^ 2 = 3 / 4 := by
        have hsin_eq : Real.sin (φ c) = (-1 : ℝ) ^ (m : ℤ) * Real.sin (2 * Real.pi / 3) := by
          rw [hφc_eq, show (m : ℝ) * Real.pi + 2 * Real.pi / 3 =
            2 * Real.pi / 3 + (m : ℤ) * Real.pi by push_cast; ring, Real.sin_add_int_mul_pi]
        have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
            Real.sin_pi_div_three]
        have hsq1 : ((-1 : ℝ) ^ (m : ℤ)) ^ 2 = 1 := by
          rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hsin_eq, mul_pow, hsq1, one_mul, hsin23, div_pow, hsq3]; norm_num
      have huc_eq : u c ^ 2 = 3 / 4 * r c ^ 2 := by
        rw [(hrecon c hc0).2.1, mul_pow, hsin_sq]; ring
      have hra_sq : u a ^ 2 + KMin * v a ^ 2 ≤ r a ^ 2 := by
        have hra2 := prufer_radius_sq_eq_u_sq_add_v_sq (hrecon a ha0).2
        nlinarith [sq_nonneg (v a)]
      have hrc_sq : r c ^ 2 ≤ ((2 / Real.sqrt 3) * r a) ^ 2 := by
        have hkv : 0 ≤ KMin * v c ^ 2 := mul_nonneg hKMin_pos.le (sq_nonneg _)
        have h1 : 3 / 4 * r c ^ 2 ≤ r a ^ 2 := by linarith
        rw [mul_pow, div_pow, hsq3]
        nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hrc_sq
  have hratio : 2 * Real.sqrt 3 ≤ r b / r c := by
    rw [le_div_iff₀ hrc_pos]
    calc 2 * Real.sqrt 3 * r c ≤ 2 * Real.sqrt 3 * ((2 / Real.sqrt 3) * r a) :=
          mul_le_mul_of_nonneg_left hrc_le (by positivity)
      _ = 4 * r a := by field_simp [h3_pos.ne']; ring
      _ ≤ r b := h4
  set H : ℝ → ℝ := fun τ ↦ (τ - φ τ) - (1 / Real.sqrt 3) * Real.log (r τ)
  have hH_mono : MonotoneOn H (Icc c b) := by
    have hlog_deriv : ∀ τ ∈ Icc c b,
        HasDerivWithinAt (fun s ↦ Real.log (r s))
          ((plasmaK (P τ) - 1) * Real.sin (φ τ) * Real.cos (φ τ)) (Icc c b) τ := by
      intro τ hτ
      have hτ0 : 0 ≤ τ := hc0.trans hτ.1
      have hrτ_d := (hprufer.hasDerivWithinAt_radius hτ0).mono
        (show Icc c b ⊆ Ici 0 from fun _ hx ↦ hc0.trans hx.1)
      have hlog := (Real.hasDerivAt_log (hrecon τ hτ0).1.ne').comp_hasDerivWithinAt τ hrτ_d
      refine hlog.congr_deriv ?_
      have hrτ_ne : r τ ≠ 0 := (hrecon τ hτ0).1.ne'
      simp only [inv_inv]
      field_simp [hrτ_ne]
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c b)
      (f' := fun τ ↦ (1 - (plasmaK (P τ) * Real.cos (φ τ) ^ 2 + Real.sin (φ τ) ^ 2)) -
        1 / Real.sqrt 3 * ((plasmaK (P τ) - 1) * Real.sin (φ τ) * Real.cos (φ τ))) ?_ ?_ ?_
    · intro τ hτ
      have hτ0 : 0 ≤ τ := hc0.trans hτ.1
      exact (((hasDerivAt_id τ).sub (hφ_deriv τ hτ0)).hasDerivWithinAt.sub
        ((hlog_deriv τ hτ).const_mul (1 / Real.sqrt 3))).continuousWithinAt
    · intro τ hτ
      have hτ' : τ ∈ Icc c b := interior_subset hτ
      have hτ0 : 0 ≤ τ := hc0.trans hτ'.1
      exact ((((hasDerivAt_id τ).sub (hφ_deriv τ hτ0)).hasDerivWithinAt.sub
        ((hlog_deriv τ hτ').const_mul (1 / Real.sqrt 3)))).mono interior_subset
    · intro τ hτ
      have hτ' : τ ∈ Icc c b := interior_subset hτ
      have hτ0 : 0 ≤ τ := hc0.trans hτ'.1
      have hφτ_lo : m * Real.pi + 2 * Real.pi / 3 ≤ φ τ := by
        have := hφ_mono.monotoneOn hc0 hτ0 hτ'.1
        rw [hφc] at this
        exact (le_max_right _ _).trans this
      have hφτ_hi : φ τ ≤ (m + 1) * Real.pi := by
        have := hφ_mono.monotoneOn hτ0 hb0 hτ'.2
        rwa [hφb] at this
      set α := φ τ - m * Real.pi
      have hα_lo : 2 * Real.pi / 3 ≤ α := by dsimp only [α]; linarith
      have hα_hi : α ≤ Real.pi := by dsimp only [α]; linarith
      have hcos_le : Real.cos α ≤ -1 / 2 := by
        have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
            Real.cos_pi_div_three]; ring
        rw [← hcos23]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
          ⟨by linarith, hα_hi⟩ hα_lo
      have hsin_nn : 0 ≤ Real.sin α :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hα_hi
      have hsq_sin_cos : Real.sin α ^ 2 ≤ 3 * Real.cos α ^ 2 := by
        have h1 : 1 / 4 ≤ Real.cos α ^ 2 := by nlinarith
        nlinarith [Real.sin_sq_add_cos_sq α]
      have hsin_le_cos : Real.sin α ≤ Real.sqrt 3 * (-Real.cos α) := by
        have hsq : Real.sin α ^ 2 ≤ (Real.sqrt 3 * (-Real.cos α)) ^ 2 := by
          rw [mul_pow, hsq3, neg_sq]; exact hsq_sin_cos
        exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg h3_pos.le (by linarith)) hsq
      have hφτ_eq : φ τ = α + (m : ℤ) * Real.pi := by dsimp only [α]; push_cast; ring
      have hsq1 : ((-1 : ℝ) ^ (m : ℤ)) ^ 2 = 1 := by
        rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hcos_sq : Real.cos (φ τ) ^ 2 = Real.cos α ^ 2 := by
        rw [hφτ_eq, Real.cos_add_int_mul_pi, mul_pow, hsq1, one_mul]
      have hsc_eq : Real.sin (φ τ) * Real.cos (φ τ) = Real.sin α * Real.cos α := by
        rw [hφτ_eq, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
        calc ((-1 : ℝ) ^ (m : ℤ) * Real.sin α) * ((-1 : ℝ) ^ (m : ℤ) * Real.cos α)
            = ((-1 : ℝ) ^ (m : ℤ)) ^ 2 * (Real.sin α * Real.cos α) := by ring
          _ = Real.sin α * Real.cos α := by rw [hsq1, one_mul]
      have htrig_ineq : -(Real.sin α * Real.cos α) / Real.sqrt 3 ≤ Real.cos α ^ 2 := by
        rw [div_le_iff₀ h3_pos]
        nlinarith [mul_le_mul_of_nonneg_right hsin_le_cos (show 0 ≤ -Real.cos α by linarith),
          hsq3]
      have hK_nn : 0 ≤ 1 - plasmaK (P τ) := sub_nonneg.2 (hK τ hτ0).2
      have hderiv_eq : (1 - (plasmaK (P τ) * Real.cos (φ τ) ^ 2 + Real.sin (φ τ) ^ 2)) -
          1 / Real.sqrt 3 * ((plasmaK (P τ) - 1) * Real.sin (φ τ) * Real.cos (φ τ)) =
          (1 - plasmaK (P τ)) *
            (Real.cos α ^ 2 - -(Real.sin α * Real.cos α) / Real.sqrt 3) := by
        rw [← hcos_sq, ← hsc_eq]
        have hc2 := Real.sin_sq_add_cos_sq (φ τ)
        calc (1 - (plasmaK (P τ) * Real.cos (φ τ) ^ 2 + Real.sin (φ τ) ^ 2)) -
              1 / Real.sqrt 3 * ((plasmaK (P τ) - 1) * Real.sin (φ τ) * Real.cos (φ τ))
            = (1 - plasmaK (P τ)) * Real.cos (φ τ) ^ 2 +
                (1 - plasmaK (P τ)) * (Real.sin (φ τ) * Real.cos (φ τ)) / Real.sqrt 3 := by
              linear_combination -hc2
          _ = (1 - plasmaK (P τ)) * (Real.cos (φ τ) ^ 2 -
                -(Real.sin (φ τ) * Real.cos (φ τ)) / Real.sqrt 3) := by ring
      rw [hderiv_eq]
      exact mul_nonneg hK_nn (sub_nonneg.2 htrig_ineq)
  have hH_le := hH_mono (left_mem_Icc.2 hc_mem.2) (right_mem_Icc.2 hc_mem.2) hc_mem.2
  have hlog_bd : (1 : ℝ) / 2 < (1 / Real.sqrt 3) * (Real.log (r b) - Real.log (r c)) := by
    rw [← Real.log_div hrb_pos.ne' hrc_pos.ne']
    exact sqrt_three_bound_aux.trans_le
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hratio) (by positivity))
  have hdistrib : (1 / Real.sqrt 3) * (Real.log (r b) - Real.log (r c)) =
      (1 / Real.sqrt 3) * Real.log (r b) - (1 / Real.sqrt 3) * Real.log (r c) := by ring
  have hmono_sub := (prufer_phase_strictMono_and_theta_sub_phase_mono hKMin_pos hK hφ_deriv).2
  have hac : a - φ a ≤ c - φ c := hmono_sub ha0 hc0 hc_mem.1
  dsimp only [H] at hH_le
  linarith

/-- Any crossing `u θStar ≤ -(1 - e₀)` reduces to a QIII crossing `φ θ' = (2 j + 1) π + γ`
with `γ ∈ (0, π / 2]` and `1 - e₀ ≤ r θ' * sin γ`. -/
theorem qiii_crossing_reduction {P u v r φ : ℝ → ℝ} {e₀ θStar : ℝ}
    (he₀_abs : |e₀| < 1 - e₀) (hθStar : 0 ≤ θStar)
    (hu : ∀ θ ∈ Ici (0 : ℝ), HasDerivWithinAt u (plasmaK (P θ) * v θ) (Ici 0) θ)
    (hrecon : ∀ θ ≥ 0, 0 < r θ ∧ u θ = r θ * Real.sin (φ θ) ∧ v θ = r θ * Real.cos (φ θ))
    (hφ₀_mem : φ 0 ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_mono : StrictMonoOn φ (Ici 0))
    (hu0 : u 0 = e₀) (hu_cross : u θStar ≤ -(1 - e₀)) :
    ∃ θ' ∈ Icc (0 : ℝ) θStar, ∃ (j : ℕ) (γ : ℝ),
      γ ∈ Ioc (0 : ℝ) (Real.pi / 2) ∧
      φ θ' = (2 * j + 1 : ℕ) * Real.pi + γ ∧
      1 - e₀ ≤ r θ' * Real.sin γ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have he1_pos : 0 < 1 - e₀ := (abs_nonneg e₀).trans_lt he₀_abs
  have hφ_nn : 0 ≤ φ θStar := hφ₀_mem.1.trans (hφ_mono.monotoneOn le_rfl hθStar hθStar)
  have hu_eq := (hrecon θStar hθStar).2.1
  have hr_pos := (hrecon θStar hθStar).1
  have hsin_neg : Real.sin (φ θStar) < 0 := by nlinarith
  set k := ⌊φ θStar / Real.pi⌋₊
  have hk_lo : (k : ℝ) * Real.pi ≤ φ θStar := by
    have := Nat.floor_le (div_nonneg hφ_nn hpi_pos.le)
    rwa [le_div_iff₀ hpi_pos] at this
  have hk_hi : φ θStar < (k + 1 : ℕ) * Real.pi := by
    have := Nat.lt_floor_add_one (φ θStar / Real.pi)
    rw [div_lt_iff₀ hpi_pos] at this
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | hk_odd
    · exfalso
      have hj_eq : (k : ℝ) = (2 * j : ℤ) := by rw [hj]; push_cast; ring
      have hα_nn : 0 ≤ φ θStar - (k : ℝ) * Real.pi := sub_nonneg.2 hk_lo
      have hα_le : φ θStar - (k : ℝ) * Real.pi ≤ Real.pi := by
        push_cast at hk_hi; linarith
      have hsin_eq : Real.sin (φ θStar) = Real.sin (φ θStar - (k : ℝ) * Real.pi) := by
        conv_lhs =>
          rw [show φ θStar = (φ θStar - (k : ℝ) * Real.pi) + (2 * (j : ℤ) : ℤ) * Real.pi by
            rw [← hj_eq]; ring, Real.sin_add_int_mul_pi]
        simp [zpow_mul]
      have hsin_nn : 0 ≤ Real.sin (φ θStar) := by
        rw [hsin_eq]; exact Real.sin_nonneg_of_nonneg_of_le_pi hα_nn hα_le
      linarith
    · exact hk_odd
  obtain ⟨j, hk_eq⟩ := hk_odd
  set γ₀ := φ θStar - (2 * j + 1 : ℕ) * Real.pi
  have hγ₀_nn : 0 ≤ γ₀ := by dsimp only [γ₀]; rw [← hk_eq]; exact sub_nonneg.2 hk_lo
  have hγ₀_lt : γ₀ < Real.pi := by
    dsimp only [γ₀]
    rw [hk_eq] at hk_hi
    push_cast at hk_hi ⊢; linarith
  have hsin_odd : ∀ x : ℝ, Real.sin ((2 * j + 1 : ℕ) * Real.pi + x) = -Real.sin x := by
    intro x
    rw [show (2 * j + 1 : ℕ) * Real.pi + x = x + ((2 * j + 1 : ℕ) : ℤ) * Real.pi by
      push_cast; ring, Real.sin_add_int_mul_pi, zpow_natCast]
    have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow]; ring
  have hγ₀_pos : 0 < γ₀ := by
    rcases hγ₀_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hφ_eq : φ θStar = (2 * j + 1 : ℕ) * Real.pi := by linarith
      rw [← add_zero ((2 * j + 1 : ℕ) * Real.pi)] at hφ_eq
      rw [hφ_eq, hsin_odd 0, Real.sin_zero, neg_zero] at hsin_neg
      exact lt_irrefl 0 hsin_neg
    · exact hpos
  rcases le_or_gt γ₀ (Real.pi / 2) with hle_half | hgt_half
  · refine ⟨θStar, right_mem_Icc.2 hθStar, j, γ₀, ⟨hγ₀_pos, hle_half⟩, by dsimp [γ₀]; ring, ?_⟩
    rw [show u θStar = r θStar * Real.sin ((2 * j + 1 : ℕ) * Real.pi + γ₀) by
      rw [hu_eq]; congr 2; dsimp [γ₀]; ring, hsin_odd] at hu_cross
    linarith
  · have hφ₀_le : φ 0 ≤ (2 * j + 1 : ℕ) * Real.pi + Real.pi / 2 := by
      by_contra hnot; push Not at hnot
      have hj0 : j = 0 := by
        by_contra hj_ne
        have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj_ne
        have hge : 2 * Real.pi ≤ (2 * j + 1 : ℕ) * Real.pi + Real.pi / 2 := by
          have : (3 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * j + 1)
          nlinarith
        linarith [hφ₀_mem.2]
      subst hj0
      have hu_mono : MonotoneOn u (Icc 0 θStar) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 θStar)
          (fun τ hτ ↦ ((hu τ hτ.1).mono Icc_subset_Ici_self).continuousWithinAt)
          (fun τ hτ ↦ ((hu τ (interior_subset hτ).1).mono
            (interior_subset.trans Icc_subset_Ici_self)))
          (fun τ hτ ↦ ?_)
        have hτ' : τ ∈ Icc 0 θStar := interior_subset hτ
        have hφτ_lo : 3 * Real.pi / 2 ≤ φ τ := by
          have := hφ_mono.monotoneOn le_rfl hτ'.1 hτ'.1
          have h1 : (2 * 0 + 1 : ℕ) * Real.pi + Real.pi / 2 = 3 * Real.pi / 2 := by
            push_cast; ring
          linarith
        have hφτ_hi : φ τ ≤ 2 * Real.pi := by
          have := hφ_mono.monotoneOn hτ'.1 hθStar hτ'.2
          have h1 : φ θStar ≤ 2 * Real.pi := by
            have : φ θStar = Real.pi + γ₀ := by dsimp [γ₀]; push_cast; ring
            linarith
          linarith
        have hv_nn : 0 ≤ v τ := by
          rw [(hrecon τ hτ'.1).2.2]
          refine mul_nonneg (hrecon τ hτ'.1).1.le ?_
          rw [show φ τ = (φ τ - 2 * Real.pi) + (1 : ℤ) * (2 * Real.pi) by ring,
            Real.cos_add_int_mul_two_pi, ← Real.sin_pi_div_two_sub]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        exact mul_nonneg (plasmaK_pos (P τ)).le hv_nn
      have hle := hu_mono (left_mem_Icc.2 hθStar) (right_mem_Icc.2 hθStar) hθStar
      rw [hu0] at hle
      have : -(1 - e₀) < e₀ := (abs_lt.1 he₀_abs).1
      linarith
    have hmem_mid : (2 * j + 1 : ℕ) * Real.pi + Real.pi / 2 ∈ Icc (φ 0) (φ θStar) :=
      ⟨hφ₀_le, by dsimp [γ₀] at hgt_half; linarith⟩
    obtain ⟨θ', hθ'_mem, hφθ'⟩ := intermediate_value_Icc hθStar
      (hφ_cont.mono Icc_subset_Ici_self) hmem_mid
    have hu_mono : MonotoneOn u (Icc θ' θStar) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc θ' θStar)
        (fun τ hτ ↦ ((hu τ (hθ'_mem.1.trans hτ.1)).mono
          (show Icc θ' θStar ⊆ Ici 0 from fun _ hx ↦ hθ'_mem.1.trans hx.1)).continuousWithinAt)
        (fun τ hτ ↦ ((hu τ (hθ'_mem.1.trans (interior_subset hτ).1)).mono
          (interior_subset.trans
            (show Icc θ' θStar ⊆ Ici 0 from fun _ hx ↦ hθ'_mem.1.trans hx.1))))
        (fun τ hτ ↦ ?_)
      have hτ' : τ ∈ Icc θ' θStar := interior_subset hτ
      have hτ0 : 0 ≤ τ := hθ'_mem.1.trans hτ'.1
      have hφτ_lo : (2 * j + 1 : ℕ) * Real.pi + Real.pi / 2 ≤ φ τ := by
        rw [← hφθ']; exact hφ_mono.monotoneOn hθ'_mem.1 hτ0 hτ'.1
      have hφτ_hi : φ τ ≤ (2 * j + 2 : ℕ) * Real.pi := by
        have := hφ_mono.monotoneOn hτ0 hθStar hτ'.2
        have h1 : φ θStar ≤ (2 * j + 2 : ℕ) * Real.pi := by
          dsimp [γ₀] at hγ₀_lt
          have hcast : ((2 * j + 2 : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [hcast]; linarith
        exact this.trans h1
      have hv_nn : 0 ≤ v τ := by
        rw [(hrecon τ hτ0).2.2]
        refine mul_nonneg (hrecon τ hτ0).1.le ?_
        set α := φ τ - (2 * j + 1 : ℕ) * Real.pi
        have hα_lo : Real.pi / 2 ≤ α := by dsimp [α]; linarith
        have hα_hi : α ≤ Real.pi := by
          dsimp [α]
          have hcast : ((2 * j + 2 : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [hcast] at hφτ_hi; linarith
        have hcos_eq : Real.cos (φ τ) = -Real.cos α := by
          rw [show φ τ = α + ((2 * j + 1 : ℕ) : ℤ) * Real.pi by dsimp [α]; push_cast; ring,
            Real.cos_add_int_mul_pi, zpow_natCast]
          have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
          rw [hpow]; ring
        rw [hcos_eq, ← Real.sin_pi_div_two_sub, ← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      exact mul_nonneg (plasmaK_pos (P τ)).le hv_nn
    have hle := hu_mono (left_mem_Icc.2 hθ'_mem.2) (right_mem_Icc.2 hθ'_mem.2) hθ'_mem.2
    have huθ'_cross : u θ' ≤ -(1 - e₀) := hle.trans hu_cross
    refine ⟨θ', hθ'_mem, j, Real.pi / 2, ⟨by positivity, le_rfl⟩, hφθ', ?_⟩
    rw [(hrecon θ' hθ'_mem.1).2.1, hφθ', hsin_odd, Real.sin_pi_div_two] at huθ'_cross
    rw [Real.sin_pi_div_two]; linarith

/-- Elementary algebraic consequences of the sufficient smoothness condition `\eqref{condn}`. -/
theorem initial_cond_bounds {n : ℕ} {KMin m p₀ e₀ : ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1) (hm : 0 < m)
    (hcond : m ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2) :
    e₀ < 1 / 2 ∧ e₀ < 1 ∧ 0 < 1 - e₀ ∧ |e₀| < 1 - e₀ ∧
      m ≤ (1 - e₀) ^ 2 ∧ e₀ ^ 2 + p₀ ^ 2 < (1 - e₀) ^ 2 ∧
      e₀ ^ 2 / KMin + p₀ ^ 2 ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - m := by
  have hK_pow_le : KMin ^ (n - 1) ≤ 1 := pow_le_one₀ hKMin_pos.le hKMin_le
  have h1 : e₀ ^ 2 / KMin + p₀ ^ 2 ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - m := by linarith
  have h2 : e₀ ^ 2 ≤ e₀ ^ 2 / KMin := by
    rw [le_div_iff₀ hKMin_pos]; nlinarith [sq_nonneg e₀]
  have h3 : KMin ^ (n - 1) * (1 - e₀) ^ 2 ≤ (1 - e₀) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hK_pow_le
  have hsq_lt : e₀ ^ 2 < (1 - e₀) ^ 2 := by nlinarith [sq_nonneg p₀]
  have he_half : e₀ < 1 / 2 := by nlinarith
  have he1 : e₀ < 1 := by linarith
  have h1e_pos : 0 < 1 - e₀ := sub_pos.2 he1
  have habs : |e₀| < 1 - e₀ := abs_lt.2 ⟨by linarith, by linarith⟩
  have hm_le : m ≤ (1 - e₀) ^ 2 := by
    have : 0 ≤ e₀ ^ 2 / KMin + p₀ ^ 2 :=
      add_nonneg (div_nonneg (sq_nonneg _) hKMin_pos.le) (sq_nonneg _)
    linarith
  have hr0_lt : e₀ ^ 2 + p₀ ^ 2 < (1 - e₀) ^ 2 := by nlinarith
  exact ⟨he_half, he1, h1e_pos, habs, hm_le, hr0_lt, h1⟩

/-- Margin bound for the `K_- ≥ 1 / 25` branch of the uniform time bonus. -/
theorem surplus_KMin_bound {n : ℕ} (hn : 1 ≤ n) {KMin m e₀ δ r₀ : ℝ}
    (hKMin_pos : 0 < KMin) (hKMin_le : KMin ≤ 1) (hKMin_25 : 1 / 25 ≤ KMin)
    (h1e_pos : 0 < 1 - e₀) (hr0_le : r₀ ≤ 1 - e₀) (hr0_nn : 0 ≤ r₀)
    (he_sq : e₀ ^ 2 / KMin ≤ KMin ^ (n - 1) * (1 - e₀) ^ 2 - m)
    (hδ_nn : 0 ≤ δ) (hδ_5n : 5 ^ n * (1 - e₀) ^ 2 * δ < m / 2) :
    Real.sqrt (KMin⁻¹ ^ n) * |e₀| + Real.sqrt (KMin⁻¹ ^ n) * r₀ * δ < 1 - e₀ := by
  have hinv_ge : 1 ≤ KMin⁻¹ := (one_le_inv₀ hKMin_pos).2 hKMin_le
  have hinv_pow_ge : 1 ≤ KMin⁻¹ ^ (n - 1) := one_le_pow₀ hinv_ge
  have hm_pos : 0 < m := by
    have : 0 ≤ 5 ^ n * (1 - e₀) ^ 2 * δ := by positivity
    linarith
  have ha_sq : (Real.sqrt (KMin⁻¹ ^ n) * |e₀|) ^ 2 ≤ (1 - e₀) ^ 2 - m := by
    rw [mul_pow, Real.sq_sqrt (pow_nonneg (inv_nonneg.2 hKMin_pos.le) _), sq_abs]
    have hpow_split : KMin⁻¹ ^ n = KMin⁻¹ ^ (n - 1) * KMin⁻¹ := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hmul := mul_le_mul_of_nonneg_left he_sq (pow_nonneg (inv_nonneg.2 hKMin_pos.le) (n - 1))
    have hcancel : KMin⁻¹ ^ (n - 1) * KMin ^ (n - 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hKMin_pos.ne', one_pow]
    calc KMin⁻¹ ^ n * e₀ ^ 2 = KMin⁻¹ ^ (n - 1) * (e₀ ^ 2 / KMin) := by
          rw [hpow_split]; ring
      _ ≤ KMin⁻¹ ^ (n - 1) * (KMin ^ (n - 1) * (1 - e₀) ^ 2 - m) := hmul
      _ = (1 - e₀) ^ 2 - KMin⁻¹ ^ (n - 1) * m := by
          rw [mul_sub, ← mul_assoc, hcancel, one_mul]
      _ ≤ (1 - e₀) ^ 2 - m := by nlinarith
  set a := Real.sqrt (KMin⁻¹ ^ n) * |e₀|
  set b := 1 - e₀
  have ha_nn : 0 ≤ a := by positivity
  have hab_lt : a < b := by nlinarith
  have hgap : m / (2 * b) < b - a := by
    rw [div_lt_iff₀ (by positivity)]
    have : (b - a) * (2 * b) > (b - a) * (b + a) := by nlinarith [sub_pos.2 hab_lt]
    linarith
  have hinv_le25 : KMin⁻¹ ≤ 25 := by
    rw [inv_le_comm₀ hKMin_pos (by norm_num)]; rw [one_div] at hKMin_25; exact hKMin_25
  have hsqrt_le : Real.sqrt (KMin⁻¹ ^ n) ≤ 5 ^ n := by
    have hle : KMin⁻¹ ^ n ≤ (5 ^ n) ^ 2 := by
      calc KMin⁻¹ ^ n ≤ (25 : ℝ) ^ n := pow_le_pow_left₀ (inv_nonneg.2 hKMin_pos.le) hinv_le25 n
        _ = ((5 : ℝ) ^ 2) ^ n := by norm_num
        _ = (5 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    exact Real.sqrt_le_iff.2 ⟨by positivity, hle⟩
  have hδ_term : Real.sqrt (KMin⁻¹ ^ n) * r₀ * δ ≤ m / (2 * b) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.sqrt (KMin⁻¹ ^ n) * r₀ * δ * (2 * b)
        ≤ 5 ^ n * b * δ * (2 * b) := by gcongr
      _ = 2 * (5 ^ n * b ^ 2 * δ) := by ring
      _ ≤ 2 * (m / 2) := by linarith
      _ = m := by ring
  linarith

end

end

end Papers.arxiv_2510_16613
