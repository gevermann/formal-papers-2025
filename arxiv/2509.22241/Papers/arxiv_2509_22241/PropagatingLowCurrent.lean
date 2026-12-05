module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Antiferromagnetic domain walls under spin-orbit torque", arXiv:2509.22241 (v2),
   https://arxiv.org/abs/2509.22241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2509_22241.SphericalAndHyperbolic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Propagating Domain Walls at Low Currents

Formalization of Section 3, Section 3.1, and Appendix A (`O(1)`,
`O(β)`) of G. Theodorou and S. Komineas, *Antiferromagnetic domain walls under spin-orbit torque*
(`arXiv:2509.22241v2`, `DWcurrent.tex`, lines 227–387, 741–785): tilted states (`(10)`), damped
forced pendulum (`(11)`), DM invariance (`isContinuumSigmaModelSOT_dm_traveling_e2_phi_zero_iff`),
static pure-Bloch note (`isContinuumSigmaModelSOT_static_bloch_iff`), Fig. 2 antipodal symmetries
(`antipodal_sub_pi_traveling_e2_phi_zero`, `antipodal_add_pi_traveling_e2_phi_zero`),
magnetization, virial identity (`(12)`), velocity (`(14)`), and `O(β)` variation-of-constants
theory (`σ = -1` matches `Θ₀' = -sech ξ`).
-/

public section

namespace Papers.arxiv_2509_22241

open Filter MeasureTheory Topology

/-! ### Polarized tilted states, traveling-wave ODE, and antipodal symmetries (Section 3) -/

/-- Tilted north-pole polar angle `Θ_P = (1/2) arcsin(2β)`. -/
noncomputable def tiltedPolarAngle (β : ℝ) : ℝ := (1 / 2) * Real.arcsin (2 * β)
lemma tiltedPolarAngle_apply (β : ℝ) : tiltedPolarAngle β = (1 / 2) * Real.arcsin (2 * β) := by
  rw [tiltedPolarAngle]
lemma tiltedPolarAngle_def : tiltedPolarAngle = fun β : ℝ ↦ (1 / 2) * Real.arcsin (2 * β) :=
  funext tiltedPolarAngle_apply
@[simp] lemma tiltedPolarAngle_zero : tiltedPolarAngle 0 = 0 := by simp [tiltedPolarAngle_apply]
@[simp] lemma tiltedPolarAngle_neg (β : ℝ) : tiltedPolarAngle (-β) = -tiltedPolarAngle β := by
  rw [tiltedPolarAngle_apply, tiltedPolarAngle_apply, mul_neg, Real.arcsin_neg]; ring
lemma tiltedPolarAngle_mem_Ioo {β : ℝ} (hlo : -(1 / 2 : ℝ) < β) (hhi : β < 1 / 2) :
    tiltedPolarAngle β ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
  have h1 := Real.neg_pi_div_two_lt_arcsin.mpr (by linarith : (-1 : ℝ) < 2 * β)
  have h2 := Real.arcsin_lt_pi_div_two.mpr (by linarith : 2 * β < 1)
  rw [tiltedPolarAngle_apply]; exact ⟨by linarith, by linarith⟩
lemma tiltedPolarAngle_mem_Icc (β : ℝ) :
    tiltedPolarAngle β ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) := by
  rw [tiltedPolarAngle_apply]; exact ⟨by linarith [Real.neg_pi_div_two_le_arcsin (2 * β)],
    by linarith [Real.arcsin_le_pi_div_two (2 * β)]⟩
theorem hasDerivAt_tiltedPolarAngle_zero : HasDerivAt tiltedPolarAngle 1 0 := by
  rw [tiltedPolarAngle_def]
  convert ((Real.hasDerivAt_arcsin (x := 2 * (0 : ℝ)) (by norm_num) (by norm_num)).comp 0
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2) |>.const_mul (1 / 2 : ℝ))
    using 1 <;> [rfl; norm_num [Real.sqrt_one]]
/-- Steady-state reduction of the traveling-wave equations when all derivatives vanish. -/
theorem isContinuumSigmaModelSOT_traveling_steady_iff (α β v Θ Φ : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e2 (neelSpherical Θ Φ) 0 0 0 0 ↔
      β * Real.cos Φ = Real.sin Θ * Real.cos Θ ∧ β * Real.cos Θ * Real.sin Φ = 0 := by
  have h := isContinuumSigmaModelSOT_spherical_traveling_e2_iff α β v Θ Φ 0 0 0 0
  simp only [mul_zero] at h
  rw [show nDotSpherical Θ Φ 0 0 = 0 by simp [nDotSpherical_def],
    show nDDotSpherical Θ Φ 0 0 0 0 = 0 by simp [nDDotSpherical_def]] at h
  rw [h]; constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
/-- Case split of steady states: polarized, equatorial, or zero-current polar. -/
theorem isContinuumSigmaModelSOT_traveling_steady_cases (α β v Θ Φ : ℝ)
    (h : IsContinuumSigmaModelSOT 0 α β e2 (neelSpherical Θ Φ) 0 0 0 0) :
    (Real.sin Φ = 0 ∧ Real.sin (2 * Θ) = 2 * β * Real.cos Φ) ∨
      (Real.cos Θ = 0 ∧ β * Real.cos Φ = 0) ∨ (Real.sin Θ = 0 ∧ β = 0) := by
  obtain ⟨ha, hb⟩ := (isContinuumSigmaModelSOT_traveling_steady_iff α β v Θ Φ).mp h
  rcases mul_eq_zero.mp hb with hbc | hsinΦ
  · rcases mul_eq_zero.mp hbc with hβ | hcosΘ
    · rw [hβ, zero_mul] at ha
      exact (mul_eq_zero.mp (by linarith : Real.sin Θ * Real.cos Θ = 0)).elim
        (fun hs ↦ Or.inr (Or.inr ⟨hs, hβ⟩)) fun hc ↦ Or.inr (Or.inl ⟨hc, by simp [hβ]⟩)
    · exact Or.inr (Or.inl ⟨hcosΘ, by simp only [hcosΘ, mul_zero] at ha; exact ha⟩)
  · exact Or.inl ⟨hsinΦ, by rw [Real.sin_two_mul]; linarith⟩
theorem sin_two_mul_tiltedPolarAngle {β : ℝ} (hlo : -(1 / 2 : ℝ) ≤ β) (hhi : β ≤ 1 / 2) :
    Real.sin (2 * tiltedPolarAngle β) = 2 * β := by
  rw [tiltedPolarAngle_apply, show 2 * ((1 / 2 : ℝ) * Real.arcsin (2 * β)) = Real.arcsin (2 * β)
    by ring, Real.sin_arcsin (by linarith) (by linarith)]
theorem sin_two_mul_pi_add_tiltedPolarAngle {β : ℝ} (hlo : -(1 / 2 : ℝ) ≤ β) (hhi : β ≤ 1 / 2) :
    Real.sin (2 * (Real.pi + tiltedPolarAngle β)) = 2 * β := by
  rw [show 2 * (Real.pi + tiltedPolarAngle β) = 2 * tiltedPolarAngle β + 2 * Real.pi by ring,
    Real.sin_add_two_pi, sin_two_mul_tiltedPolarAngle hlo hhi]
theorem sin_two_mul_pi_div_two_sub_tiltedPolarAngle {β : ℝ} (hlo : -(1 / 2 : ℝ) ≤ β)
    (hhi : β ≤ 1 / 2) : Real.sin (2 * (Real.pi / 2 - tiltedPolarAngle β)) = 2 * β := by
  rw [show 2 * (Real.pi / 2 - tiltedPolarAngle β) = Real.pi - 2 * tiltedPolarAngle β by ring,
    Real.sin_pi_sub, sin_two_mul_tiltedPolarAngle hlo hhi]
theorem sin_two_mul_three_pi_div_two_sub_tiltedPolarAngle {β : ℝ} (hlo : -(1 / 2 : ℝ) ≤ β)
    (hhi : β ≤ 1 / 2) : Real.sin (2 * (3 * Real.pi / 2 - tiltedPolarAngle β)) = 2 * β := by
  rw [show 2 * (3 * Real.pi / 2 - tiltedPolarAngle β) = (Real.pi - 2 * tiltedPolarAngle β) +
    2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi_sub, sin_two_mul_tiltedPolarAngle hlo hhi]
/-- Complete classification of `sin(2Θ) = 2β` for `|β| ≤ 1/2`. -/
theorem sin_two_mul_eq_two_mul_iff {β Θ : ℝ} (hlo : -(1 / 2 : ℝ) ≤ β) (hhi : β ≤ 1 / 2) :
    Real.sin (2 * Θ) = 2 * β ↔ (∃ k : ℤ, Θ = tiltedPolarAngle β + k * Real.pi) ∨
      (∃ k : ℤ, Θ = Real.pi / 2 - tiltedPolarAngle β + k * Real.pi) := by
  rw [← sin_two_mul_tiltedPolarAngle hlo hhi, eq_comm, Real.sin_eq_sin_iff]; constructor
  · rintro ⟨k, hk | hk⟩ <;> [exact Or.inl ⟨k, by linarith⟩; exact Or.inr ⟨k, by linarith⟩]
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩) <;> [exact ⟨k, Or.inl (by linarith)⟩; exact ⟨k,
    Or.inr (by linarith)⟩]
/-- Strict ordering of `(Θ_P, π/2 - Θ_P, π + Θ_P, 3π/2 - Θ_P)` for `-1/2 < β < 1/2`. -/
theorem tiltedPolarAngle_four_roots_ordered {β : ℝ} (hlo : -(1 / 2 : ℝ) < β) (hhi : β < 1 / 2) :
    let Θ_P := tiltedPolarAngle β; -(Real.pi / 4) < Θ_P ∧ Θ_P < Real.pi / 4 ∧
      Real.pi / 4 < Real.pi / 2 - Θ_P ∧ Real.pi / 2 - Θ_P < 3 * Real.pi / 4 ∧
      3 * Real.pi / 4 < Real.pi + Θ_P ∧ Real.pi + Θ_P < 5 * Real.pi / 4 ∧
      5 * Real.pi / 4 < 3 * Real.pi / 2 - Θ_P ∧ 3 * Real.pi / 2 - Θ_P < 7 * Real.pi / 4 := by
  obtain ⟨h1, h2⟩ := tiltedPolarAngle_mem_Ioo hlo hhi
  exact ⟨h1, h2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
theorem tiltedPolarAngle_pairs_at_zero :
    tiltedPolarAngle 0 = 0 ∧ Real.pi + tiltedPolarAngle 0 = Real.pi ∧
      Real.pi / 2 - tiltedPolarAngle 0 = Real.pi / 2 ∧
      3 * Real.pi / 2 - tiltedPolarAngle 0 = 3 * Real.pi / 2 := by
  simp only [tiltedPolarAngle_zero, add_zero, sub_zero, and_self]
/-- Opposite curvature signs of polar vs. equatorial tilted root pairs for `-1/2 < β < 1/2`. -/
theorem cos_two_tiltedPolarAngle_pos_and_equatorial_neg {β : ℝ} (hlo : -(1 / 2 : ℝ) < β)
    (hhi : β < 1 / 2) :
    Real.cos (2 * tiltedPolarAngle β) = Real.sqrt (1 - 4 * β ^ 2) ∧
      0 < Real.cos (2 * tiltedPolarAngle β) ∧
      Real.cos (2 * (Real.pi / 2 - tiltedPolarAngle β)) = -Real.sqrt (1 - 4 * β ^ 2) ∧
      Real.cos (2 * (Real.pi / 2 - tiltedPolarAngle β)) < 0 := by
  have hcos : Real.cos (2 * tiltedPolarAngle β) = Real.sqrt (1 - 4 * β ^ 2) := by
    rw [tiltedPolarAngle_apply, show 2 * ((1 / 2 : ℝ) * Real.arcsin (2 * β)) = Real.arcsin (2 * β)
      by ring, Real.cos_arcsin]; congr 1; ring
  have heq : Real.cos (2 * (Real.pi / 2 - tiltedPolarAngle β)) = -Real.sqrt (1 - 4 * β ^ 2) := by
    rw [show 2 * (Real.pi / 2 - tiltedPolarAngle β) = Real.pi - 2 * tiltedPolarAngle β by ring,
      Real.cos_pi_sub, hcos]
  have hpos : 0 < Real.sqrt (1 - 4 * β ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  exact ⟨hcos, hcos.symm ▸ hpos, heq, by linarith⟩
theorem isContinuumSigmaModelSOT_polarized_phi_zero_iff (α β Θ : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e2 (neelSpherical Θ 0) 0 0 0 0 ↔ Real.sin (2 * Θ) = 2 * β := by
  rw [isContinuumSigmaModelSOT_traveling_steady_iff α β 0 Θ 0]
  simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, and_true, Real.sin_two_mul]
  constructor <;> intro h <;> linarith
/-- Reduction at `Φ = 0` to `(1 - v²) Θ'' + α v Θ' = sin Θ cos Θ - β`. -/
theorem isContinuumSigmaModelSOT_traveling_e2_phi_zero_iff (α β v Θ Θ' Θ'' : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e2 (neelSpherical Θ 0) (nDotSpherical Θ 0 (-v * Θ') 0)
      (nDDotSpherical Θ 0 (-v * Θ') (v ^ 2 * Θ'') 0 0)
      (nDotSpherical Θ 0 Θ' 0) (nDDotSpherical Θ 0 Θ' Θ'' 0 0) ↔
      (1 - v ^ 2) * Θ'' + α * v * Θ' = Real.sin Θ * Real.cos Θ - β := by
  have h := isContinuumSigmaModelSOT_spherical_traveling_e2_iff α β v Θ 0 Θ' Θ'' 0 0
  simp only [mul_zero, zero_pow two_ne_zero, add_zero, Real.cos_zero, mul_one, Real.sin_zero] at h
  rw [h]; constructor <;> [rintro ⟨he, _⟩; intro he] <;> [linarith; exact ⟨by linarith, by ring⟩]
/-- DM-invariant reduction at `Φ = 0` to `(1 - v²) Θ'' + α v Θ' = sin Θ cos Θ - β`
(`DWcurrent.tex:236, 503`). -/
theorem isContinuumSigmaModelSOT_dm_traveling_e2_phi_zero_iff (lam α β v Θ Θ' Θ'' : ℝ) :
    IsContinuumSigmaModelSOT lam α β e2 (neelSpherical Θ 0)
      (nDotSpherical Θ 0 (-v * Θ') 0)
      (nDDotSpherical Θ 0 (-v * Θ') (v ^ 2 * Θ'') 0 0)
      (nDotSpherical Θ 0 Θ' 0) (nDDotSpherical Θ 0 Θ' Θ'' 0 0) ↔
      (1 - v ^ 2) * Θ'' + α * v * Θ' = Real.sin Θ * Real.cos Θ - β := by
  rw [isContinuumSigmaModelSOT_dm_e2_phi_zero_iff,
    isContinuumSigmaModelSOT_traveling_e2_phi_zero_iff]
/-- Pure Bloch orientation `Φ = π / 2` with `v = 0` (`n_t = 0, n_tt = 0`): the static Bloch
equation reduces to `Θ'' = sin Θ cos Θ` together with `β cos Θ = 0` (`DWcurrent.tex:235`). -/
theorem isContinuumSigmaModelSOT_static_bloch_iff (α β Θ Θ' Θ'' : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e2 (neelSpherical Θ (Real.pi / 2)) 0 0
      (nDotSpherical Θ (Real.pi / 2) Θ' 0) (nDDotSpherical Θ (Real.pi / 2) Θ' Θ'' 0 0) ↔
      Θ'' = Real.sin Θ * Real.cos Θ ∧ β * Real.cos Θ = 0 := by
  have h := isContinuumSigmaModelSOT_spherical_iff_of_eq α β β 0 e2 (by simp)
    Θ (Real.pi / 2) 0 0 0 0 Θ' Θ'' 0 0
  rw [show nDotSpherical Θ (Real.pi / 2) 0 0 = 0 by simp [nDotSpherical_def],
    show nDDotSpherical Θ (Real.pi / 2) 0 0 0 0 = 0 by simp [nDDotSpherical_def],
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  rw [h]; constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
/-- Antipodal shift `Θ ↦ Θ - π` at `Φ = 0` negates `n` and preserves Eq. `(11)`. -/
theorem antipodal_sub_pi_traveling_e2_phi_zero (α β v Θ Θ' Θ'' : ℝ) :
    neelSpherical (Θ - Real.pi) 0 = -neelSpherical Θ 0 ∧
      (((1 - v ^ 2) * Θ'' + α * v * Θ' = Real.sin (Θ - Real.pi) * Real.cos (Θ - Real.pi) - β) ↔
        ((1 - v ^ 2) * Θ'' + α * v * Θ' = Real.sin Θ * Real.cos Θ - β)) := by
  refine ⟨neelSpherical_sub_pi Θ 0, ?_⟩; rw [Real.sin_sub_pi, Real.cos_sub_pi, neg_mul_neg]
/-- Antipodal shift `Θ ↦ Θ + π` at `Φ = 0` negates `n` and preserves Eq. `(11)`
(red circle in Fig. 2, `DWcurrent.tex:319-321`). -/
theorem antipodal_add_pi_traveling_e2_phi_zero (α β v Θ Θ' Θ'' : ℝ) :
    neelSpherical (Θ + Real.pi) 0 = -neelSpherical Θ 0 ∧
      (((1 - v ^ 2) * Θ'' + α * v * Θ' = Real.sin (Θ + Real.pi) * Real.cos (Θ + Real.pi) - β) ↔
        ((1 - v ^ 2) * Θ'' + α * v * Θ' = Real.sin Θ * Real.cos Θ - β)) := by
  refine ⟨neelSpherical_add_pi Θ 0, ?_⟩; rw [Real.sin_add_pi, Real.cos_add_pi, neg_mul_neg]
/-- Antipodal reflection `(Θ, Φ) ↦ (π - Θ, Φ + π)` negates `n` and preserves `(9a)`–`(9b)`. -/
theorem antipodal_pi_sub_add_pi_traveling_e2 (α β v Θ Φ Θ' Θ'' Φ' Φ'' : ℝ) :
    neelSpherical (Real.pi - Θ) (Φ + Real.pi) = -neelSpherical Θ Φ ∧
      (IsContinuumSigmaModelSOT 0 α β e2 (neelSpherical (Real.pi - Θ) (Φ + Real.pi))
          (nDotSpherical (Real.pi - Θ) (Φ + Real.pi) (-v * (-Θ')) (-v * Φ'))
          (nDDotSpherical (Real.pi - Θ) (Φ + Real.pi) (-v * (-Θ')) (v ^ 2 * (-Θ''))
            (-v * Φ') (v ^ 2 * Φ''))
          (nDotSpherical (Real.pi - Θ) (Φ + Real.pi) (-Θ') Φ')
          (nDDotSpherical (Real.pi - Θ) (Φ + Real.pi) (-Θ') (-Θ'') Φ' Φ'') ↔
        IsContinuumSigmaModelSOT 0 α β e2 (neelSpherical Θ Φ)
          (nDotSpherical Θ Φ (-v * Θ') (-v * Φ'))
          (nDDotSpherical Θ Φ (-v * Θ') (v ^ 2 * Θ'') (-v * Φ') (v ^ 2 * Φ''))
          (nDotSpherical Θ Φ Θ' Φ') (nDDotSpherical Θ Φ Θ' Θ'' Φ' Φ'')) := by
  refine ⟨neelSpherical_pi_sub_add_pi Θ Φ, ?_⟩
  rw [isContinuumSigmaModelSOT_spherical_traveling_e2_iff,
    isContinuumSigmaModelSOT_spherical_traveling_e2_iff,
    Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add_pi, Real.cos_add_pi]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
theorem hasDerivAt_neelSpherical_traveling_x {Θ Θ' : ℝ → ℝ} {v x τ : ℝ}
    (hΘ : HasDerivAt Θ (Θ' (x - v * τ)) (x - v * τ)) :
    HasDerivAt (fun x' ↦ neelSpherical (Θ (x' - v * τ)) 0)
      (nDotSpherical (Θ (x - v * τ)) 0 (Θ' (x - v * τ)) 0) x := by
  simpa using hasDerivAt_neelSpherical (by convert hΘ.comp x ((hasDerivAt_id x).sub_const (v * τ))
    using 1 <;> [rfl; ring]) (hasDerivAt_const x (0 : ℝ))
theorem hasDerivAt_neelSpherical_traveling_t {Θ Θ' : ℝ → ℝ} {v x τ : ℝ}
    (hΘ : HasDerivAt Θ (Θ' (x - v * τ)) (x - v * τ)) :
    HasDerivAt (fun τ' ↦ neelSpherical (Θ (x - v * τ')) 0)
      (nDotSpherical (Θ (x - v * τ)) 0 (-v * Θ' (x - v * τ)) 0) τ := by
  have hlin : HasDerivAt (fun τ' ↦ x - v * τ') (-v) τ := by
    simpa using ((hasDerivAt_id τ).const_mul v).const_sub x
  simpa using hasDerivAt_neelSpherical
    (by convert hΘ.comp τ hlin using 1 <;> [rfl; ring]) (hasDerivAt_const τ (0 : ℝ))

/-! ### Traveling-wave magnetization (Section 3) -/

/-- Traveling-wave tetramer magnetization density `(0, -(ε v / (2√2)) Θ', 0)` at `Φ = 0`. -/
theorem tetramerMagnetization_traveling_phi_zero (ε v Θ Θ' : ℝ) :
    tetramerMagnetization ε (neelSpherical Θ 0) (nDotSpherical Θ 0 (-v * Θ') 0) =
      (-(ε * v / (2 * Real.sqrt 2)) * Θ') • e2 := by
  rw [tetramerMagnetization_def, nDotSpherical_def]
  apply vec3_ext <;> simp [Real.cos_zero, Real.sin_zero]
  linear_combination -(ε / (2 * Real.sqrt 2)) * (v * Θ') * Real.cos_sq_add_sin_sq Θ
@[simp] theorem tetramerMagnetization_traveling_phi_zero_zero (ε v Θ Θ' : ℝ) :
    tetramerMagnetization ε (neelSpherical Θ 0) (nDotSpherical Θ 0 (-(v * Θ')) 0) 0 = 0 := by
  rw [← neg_mul, tetramerMagnetization_traveling_phi_zero]; simp
@[simp] theorem tetramerMagnetization_traveling_phi_zero_one (ε v Θ Θ' : ℝ) :
    tetramerMagnetization ε (neelSpherical Θ 0) (nDotSpherical Θ 0 (-(v * Θ')) 0) 1 =
      -(ε * v / (2 * Real.sqrt 2)) * Θ' := by
  rw [← neg_mul, tetramerMagnetization_traveling_phi_zero]; simp
@[simp] theorem tetramerMagnetization_traveling_phi_zero_two (ε v Θ Θ' : ℝ) :
    tetramerMagnetization ε (neelSpherical Θ 0) (nDotSpherical Θ 0 (-(v * Θ')) 0) 2 = 0 := by
  rw [← neg_mul, tetramerMagnetization_traveling_phi_zero]; simp
theorem totalMagnetization_traveling_phi_zero_zero (s v : ℝ) (Θ Θ' : ℝ → ℝ) :
    totalMagnetization s (fun ξ ↦ neelSpherical (Θ ξ) 0)
      (fun ξ ↦ nDotSpherical (Θ ξ) 0 (-v * Θ' ξ) 0) 0 = 0 := by
  simp [totalMagnetization_apply, cross3_zero_apply]
theorem totalMagnetization_traveling_phi_zero_two (s v : ℝ) (Θ Θ' : ℝ → ℝ) :
    totalMagnetization s (fun ξ ↦ neelSpherical (Θ ξ) 0)
      (fun ξ ↦ nDotSpherical (Θ ξ) 0 (-v * Θ' ξ) 0) 2 = 0 := by
  simp [totalMagnetization_apply, cross3_two_apply]
/-- Exact second component `ℳ₂ = -(s v / √2) (Θ₊ - Θ₋)` at `Φ = 0`. -/
theorem totalMagnetization_traveling_phi_zero_one {s v Θ_minus Θ_plus : ℝ} {Θ Θ' : ℝ → ℝ}
    (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hint : Integrable Θ') (hbot : Tendsto Θ atBot (𝓝 Θ_minus))
    (htop : Tendsto Θ atTop (𝓝 Θ_plus)) :
    totalMagnetization s (fun ξ ↦ neelSpherical (Θ ξ) 0)
      (fun ξ ↦ nDotSpherical (Θ ξ) 0 (-v * Θ' ξ) 0) 1 =
        -(s * v / Real.sqrt 2) * (Θ_plus - Θ_minus) := by
  rw [totalMagnetization_apply, show (fun ξ : ℝ ↦ cross3 (neelSpherical (Θ ξ) 0)
      (nDotSpherical (Θ ξ) 0 (-v * Θ' ξ) 0) 1) = fun ξ ↦ (-v) * Θ' ξ from funext fun ξ ↦ by
      simp only [cross3_one_apply, neelSpherical_zero, neelSpherical_two, nDotSpherical_zero,
        nDotSpherical_two, Real.cos_zero, Real.sin_zero]
      linear_combination (-v * Θ' ξ) * Real.sin_sq_add_cos_sq (Θ ξ),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_of_hasDerivAt_of_tendsto hΘ hint hbot htop]; ring
theorem totalMagnetization_traveling_phi_zero_one_of_sub_eq {s v σ Θ_minus Θ_plus : ℝ}
    {Θ Θ' : ℝ → ℝ} (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hint : Integrable Θ')
    (hbot : Tendsto Θ atBot (𝓝 Θ_minus)) (htop : Tendsto Θ atTop (𝓝 Θ_plus))
    (hdiff : Θ_plus - Θ_minus = σ * Real.pi) :
    totalMagnetization s (fun ξ ↦ neelSpherical (Θ ξ) 0)
      (fun ξ ↦ nDotSpherical (Θ ξ) 0 (-v * Θ' ξ) 0) 1 = -σ * (s * Real.pi / Real.sqrt 2) * v := by
  rw [totalMagnetization_traveling_phi_zero_one hΘ hint hbot htop, hdiff]; ring
/-- Total magnetization `ℳ₂ = (s π / √2) v` for the `σ = -1` wall (`Θ₋ - Θ₊ = π`). -/
theorem totalMagnetization_traveling_phi_zero_one_neg_one {s v Θ_minus Θ_plus : ℝ} {Θ Θ' : ℝ → ℝ}
    (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hint : Integrable Θ') (hbot : Tendsto Θ atBot (𝓝 Θ_minus))
    (htop : Tendsto Θ atTop (𝓝 Θ_plus)) (hdiff : Θ_minus - Θ_plus = Real.pi) :
    totalMagnetization s (fun ξ ↦ neelSpherical (Θ ξ) 0)
      (fun ξ ↦ nDotSpherical (Θ ξ) 0 (-v * Θ' ξ) 0) 1 = (s * Real.pi / Real.sqrt 2) * v := by
  linarith [totalMagnetization_traveling_phi_zero_one_of_sub_eq (s := s) (v := v) (σ := -1)
    hΘ hint hbot htop (by linarith)]
theorem abs_totalMagnetization_traveling_phi_zero_one_lt {s v σ Θ_minus Θ_plus : ℝ} (hs : 0 < s)
    (hv : |v| < 1) (hσ : σ ^ 2 = 1) {Θ Θ' : ℝ → ℝ} (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ)
    (hint : Integrable Θ') (hbot : Tendsto Θ atBot (𝓝 Θ_minus)) (htop : Tendsto Θ atTop (𝓝 Θ_plus))
    (hdiff : Θ_plus - Θ_minus = σ * Real.pi) :
    |totalMagnetization s (fun ξ ↦ neelSpherical (Θ ξ) 0)
        (fun ξ ↦ nDotSpherical (Θ ξ) 0 (-v * Θ' ξ) 0) 1| < s * Real.pi / Real.sqrt 2 := by
  have hpos : 0 < s * Real.pi / Real.sqrt 2 := by positivity
  rw [totalMagnetization_traveling_phi_zero_one_of_sub_eq hΘ hint hbot htop hdiff, abs_mul, abs_mul,
    abs_neg, show |σ| = 1 by rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp, one_mul,
    abs_of_pos hpos]; exact (mul_lt_mul_of_pos_left hv hpos).trans_eq (mul_one _)

/-! ### Virial identity and leading-order velocity (Section 3 & Section 3.1) -/

/-- Exact virial identity `α v ∫ Θ'² dξ = -β (σ π)`. -/
theorem virial_identity_traveling_wall {α β v σ Θ_minus Θ_plus : ℝ} {Θ Θ' Θ'' : ℝ → ℝ}
    (hσ : σ ^ 2 = 1) (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ' (Θ'' ξ) ξ)
    (hode : ∀ ξ, (1 - v ^ 2) * Θ'' ξ + α * v * Θ' ξ = Real.sin (Θ ξ) * Real.cos (Θ ξ) - β)
    (hint : Integrable (fun ξ ↦ Θ' ξ ^ 2)) (hbot_d : Tendsto Θ' atBot (𝓝 0))
    (htop_d : Tendsto Θ' atTop (𝓝 0)) (hbot : Tendsto Θ atBot (𝓝 Θ_minus))
    (htop : Tendsto Θ atTop (𝓝 Θ_plus)) (hdiff : Θ_plus - Θ_minus = σ * Real.pi) :
    α * v * ∫ ξ : ℝ, Θ' ξ ^ 2 = -β * (σ * Real.pi) := by
  let G : ℝ → ℝ := fun ξ ↦ (1 / 2) * (1 - v ^ 2) * Θ' ξ ^ 2 - (1 / 2) * Real.sin (Θ ξ) ^ 2 + β * Θ ξ
  have hG : ∀ ξ, HasDerivAt G (-(α * v) * Θ' ξ ^ 2) ξ := fun ξ ↦ by
    have h2 : HasDerivAt (fun x ↦ (1 / 2) * Real.sin (Θ x) ^ 2)
        (Real.sin (Θ ξ) * Real.cos (Θ ξ) * Θ' ξ) ξ := by
      convert (((hΘ ξ).sin).fun_pow 2).const_mul (1 / 2 : ℝ) using 1; ring
    convert ((((hΘ' ξ).fun_pow 2).const_mul ((1 / 2) * (1 - v ^ 2))).fun_sub h2).fun_add
      ((hΘ ξ).const_mul β) using 1; linear_combination -Θ' ξ * hode ξ
  have hlim (L : ℝ) (f : Filter ℝ) (hd : Tendsto Θ' f (𝓝 0)) (hL : Tendsto Θ f (𝓝 L)) :
      Tendsto G f (𝓝 (-(1 / 2) * Real.sin L ^ 2 + β * L)) := by
    simpa [G] using (((hd.pow 2).const_mul ((1 / 2) * (1 - v ^ 2))).sub
      (((Real.continuous_sin.continuousAt.tendsto.comp hL).pow 2).const_mul (1 / 2 : ℝ))).add
      (hL.const_mul β)
  have hsin : Real.sin Θ_plus ^ 2 = Real.sin Θ_minus ^ 2 := by
    rw [show Θ_plus = Θ_minus + σ * Real.pi by linarith]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp [Real.sin_add]
  have hftc := integral_of_hasDerivAt_of_tendsto hG (hint.const_mul (-(α * v)))
    (hlim Θ_minus atBot hbot_d hbot) (hlim Θ_plus atTop htop_d htop)
  rw [integral_const_mul, hsin] at hftc; linear_combination -hftc - β * hdiff
/-- Virial identity `v ∫ Θ'² dξ = β π / α` for `σ = -1`. -/
theorem virial_identity_traveling_wall_neg_one {α β v Θ_minus Θ_plus : ℝ} {Θ Θ' Θ'' : ℝ → ℝ}
    (hα : α ≠ 0) (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ' (Θ'' ξ) ξ)
    (hode : ∀ ξ, (1 - v ^ 2) * Θ'' ξ + α * v * Θ' ξ = Real.sin (Θ ξ) * Real.cos (Θ ξ) - β)
    (hint : Integrable (fun ξ ↦ Θ' ξ ^ 2)) (hbot_d : Tendsto Θ' atBot (𝓝 0))
    (htop_d : Tendsto Θ' atTop (𝓝 0)) (hbot : Tendsto Θ atBot (𝓝 Θ_minus))
    (htop : Tendsto Θ atTop (𝓝 Θ_plus)) (hdiff : Θ_minus - Θ_plus = Real.pi) :
    v * ∫ ξ : ℝ, Θ' ξ ^ 2 = β * Real.pi / α := by
  rw [eq_div_iff hα]; linarith [virial_identity_traveling_wall (α := α) (β := β) (v := v)
    (σ := -1) (by norm_num) hΘ hΘ' hode hint hbot_d htop_d hbot htop (by linarith)]
/-- Opposite-velocity virial identity `v ∫ Θ'² dξ = -(β π / α)` for `σ = 1`. -/
theorem virial_identity_traveling_wall_pos_one {α β v Θ_minus Θ_plus : ℝ} {Θ Θ' Θ'' : ℝ → ℝ}
    (hα : α ≠ 0) (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ' (Θ'' ξ) ξ)
    (hode : ∀ ξ, (1 - v ^ 2) * Θ'' ξ + α * v * Θ' ξ = Real.sin (Θ ξ) * Real.cos (Θ ξ) - β)
    (hint : Integrable (fun ξ ↦ Θ' ξ ^ 2)) (hbot_d : Tendsto Θ' atBot (𝓝 0))
    (htop_d : Tendsto Θ' atTop (𝓝 0)) (hbot : Tendsto Θ atBot (𝓝 Θ_minus))
    (htop : Tendsto Θ atTop (𝓝 Θ_plus)) (hdiff : Θ_plus - Θ_minus = Real.pi) :
    v * ∫ ξ : ℝ, Θ' ξ ^ 2 = -(β * Real.pi / α) := by
  rw [← neg_div, eq_div_iff hα]; linarith [virial_identity_traveling_wall (α := α) (β := β)
    (v := v) (σ := 1) (one_pow 2) hΘ hΘ' hode hint hbot_d htop_d hbot htop (by linarith)]
theorem deriv_dwTheta_unit {σ : ℝ} (hσ : σ ^ 2 = 1) (ξ : ℝ) :
    deriv (dwTheta σ 0 1) ξ = σ * (Real.cosh ξ)⁻¹ := by
  rw [deriv_dwTheta one_ne_zero]; rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp
theorem deriv_dwTheta_neg_one_eq_neg_sin (ξ : ℝ) :
    deriv (dwTheta (-1) 0 1) ξ = -Real.sin (dwTheta (-1) 0 1 ξ) := by
  rw [deriv_dwTheta_unit (by norm_num), sin_dwTheta_of_sq_eq_one (by norm_num)]; simp
theorem deriv_dwTheta_unit_sq {σ : ℝ} (hσ : σ ^ 2 = 1) (ξ : ℝ) :
    deriv (dwTheta σ 0 1) ξ ^ 2 = (Real.cosh ξ)⁻¹ ^ 2 := by
  rw [deriv_dwTheta_unit hσ, mul_pow, hσ, one_mul]
theorem integral_deriv_dwTheta_sq {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∫ ξ : ℝ, deriv (dwTheta σ 0 1) ξ ^ 2 = 2 := by
  simp_rw [deriv_dwTheta_unit_sq hσ]; exact integral_inv_cosh_sq
theorem integral_sin_dwTheta_mul_deriv :
    ∫ ξ : ℝ, Real.sin (dwTheta 1 0 1 ξ) * deriv (dwTheta 1 0 1) ξ = 2 := by
  simp_rw [sin_dwTheta_of_sq_eq_one (one_pow 2), deriv_dwTheta_unit (one_pow 2), sub_zero, div_one,
    one_mul, ← sq]; exact integral_inv_cosh_sq
/-- Leading-order velocity `v = -σ (π/2) (β/α)` from the virial identity. -/
theorem velocity_smallcurrent_virial {α β v σ : ℝ} (hσ : σ ^ 2 = 1) (hα : α ≠ 0)
    (hvir : α * v * ∫ ξ : ℝ, deriv (dwTheta σ 0 1) ξ ^ 2 = -β * (σ * Real.pi)) :
    v = -σ * (Real.pi / 2) * (β / α) := by
  rw [integral_deriv_dwTheta_sq hσ] at hvir; field_simp [hα]; linarith
/-- Leading-order velocity `v = (π/2) (β/α)` for `σ = -1`. -/
theorem velocity_smallcurrent_virial_neg_one {α β v : ℝ} (hα : α ≠ 0)
    (hvir : α * v * ∫ ξ : ℝ, deriv (dwTheta (-1) 0 1) ξ ^ 2 = β * Real.pi) :
    v = (Real.pi / 2) * (β / α) := by
  linarith [velocity_smallcurrent_virial (α := α) (β := β) (v := v) (σ := -1) (by norm_num) hα
    (by linarith)]
/-- Physical low-current velocity `v_ph = (π/2) (β̃/α̃) a √(J/K)` in discrete spin-chain units. -/
theorem physicalVelocity_smallcurrent {a s J K αt βt : ℝ} (hs : s ≠ 0) (hJ : 0 < J) (hK : 0 < K)
    (hαt : αt ≠ 0) : physicalVelocity a s J ((Real.pi / 2) * (scaledBeta (epsilonParam K J) J βt /
      scaledAlpha (epsilonParam K J) s αt)) =
        (Real.pi / 2) * (βt / αt) * a * Real.sqrt (J / K) := by
  rw [physicalVelocity_def, scaledBeta_def, scaledAlpha_def, epsilonParam_def,
    show Real.sqrt (J / K) = (Real.sqrt (K / J))⁻¹ by rw [← Real.sqrt_inv, inv_div]]
  have hsq : Real.sqrt (K / J) ^ 2 = K / J := Real.sq_sqrt (div_pos hK hJ).le
  have hKJ : Real.sqrt (K / J) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hK hJ)).ne'
  rw [hsq]; field_simp [(Real.sqrt_pos.mpr two_pos).ne', hs, hJ.ne', hK.ne', hαt, hKJ]
  rw [hsq]; field_simp [hJ.ne']

/-! ### Second-order linear ODEs, `O(β)` perturbation, and basis solutions (Appendix A) -/

/-- Global `C²` solution predicate for `y''(ξ) + f₀(ξ) y(ξ) = f(ξ)` on `ℝ`. -/
def IsSecondOrderLinearSol (f₀ f y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ ξ : ℝ, iteratedDeriv 2 y ξ + f₀ ξ * y ξ = f ξ
lemma isSecondOrderLinearSol_iff (f₀ f y : ℝ → ℝ) : IsSecondOrderLinearSol f₀ f y ↔
    ContDiff ℝ 2 y ∧ ∀ ξ : ℝ, iteratedDeriv 2 y ξ + f₀ ξ * y ξ = f ξ := Iff.rfl
/-- Variation of parameters for `y'' + f₀ y = f` on `ℝ`. -/
theorem secondOrder_variationOfParameters {f₀ f H₁ H₂ c₁ c₂ c₁' c₂' : ℝ → ℝ}
    (hf₀ : Continuous f₀) (hf : Continuous f) (hH₁ : ∀ ξ, HasDerivAt H₁ (deriv H₁ ξ) ξ)
    (hH₁' : ∀ ξ, HasDerivAt (deriv H₁) (-f₀ ξ * H₁ ξ) ξ) (hH₂ : ∀ ξ, HasDerivAt H₂ (deriv H₂ ξ) ξ)
    (hH₂' : ∀ ξ, HasDerivAt (deriv H₂) (-f₀ ξ * H₂ ξ) ξ) (hc₁ : ∀ ξ, HasDerivAt c₁ (c₁' ξ) ξ)
    (hc₂ : ∀ ξ, HasDerivAt c₂ (c₂' ξ) ξ) (h0 : ∀ ξ, c₁' ξ * H₁ ξ + c₂' ξ * H₂ ξ = 0)
    (h1 : ∀ ξ, c₁' ξ * deriv H₁ ξ + c₂' ξ * deriv H₂ ξ = f ξ) :
    let y : ℝ → ℝ := fun ξ ↦ c₁ ξ * H₁ ξ + c₂ ξ * H₂ ξ
    (∀ ξ, HasDerivAt y (c₁ ξ * deriv H₁ ξ + c₂ ξ * deriv H₂ ξ) ξ) ∧
      (∀ ξ, HasDerivAt (deriv y) (f ξ - f₀ ξ * y ξ) ξ) ∧ IsSecondOrderLinearSol f₀ f y := by
  intro y
  have hy : ∀ ξ, HasDerivAt y (c₁ ξ * deriv H₁ ξ + c₂ ξ * deriv H₂ ξ) ξ := fun ξ ↦
    (((hc₁ ξ).mul (hH₁ ξ)).add ((hc₂ ξ).mul (hH₂ ξ))).congr_deriv (by linear_combination h0 ξ)
  have hy' : ∀ ξ, HasDerivAt (deriv y) (f ξ - f₀ ξ * y ξ) ξ := fun ξ ↦ by
    rw [show deriv y =
      fun t ↦ c₁ t * deriv H₁ t + c₂ t * deriv H₂ t from funext fun t ↦ (hy t).deriv]
    exact (((hc₁ ξ).mul (hH₁' ξ)).add ((hc₂ ξ).mul (hH₂' ξ))).congr_deriv
      (by dsimp only [y]; linear_combination h1 ξ)
  have hc1 : ContDiff ℝ 1 (deriv y) := contDiff_one_iff_deriv.mpr ⟨fun ξ ↦ (hy' ξ).differentiableAt,
    by rw [show deriv (deriv y) = fun ξ ↦ f ξ - f₀ ξ * y ξ from funext fun ξ ↦ (hy' ξ).deriv]
       exact hf.sub (hf₀.mul (continuous_iff_continuousAt.mpr fun ξ ↦ (hy ξ).continuousAt))⟩
  have hc2 : ContDiff ℝ 2 y := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun ξ ↦ (hy ξ).differentiableAt, fun h ↦ absurd h (by decide), by simpa using hc1⟩
  exact ⟨hy, hy', hc2, fun ξ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, (hy' ξ).deriv]; ring⟩
/-- Order `O(β)` perturbation derivative of the traveling-wave ODE. -/
theorem hasDerivAt_perturbative_traveling_ode_zero (α v₁ Θ₀ Θ₀' Θ₀'' Θ₁ Θ₁' Θ₁'' : ℝ) :
    HasDerivAt (fun β : ℝ ↦ (1 - (β * v₁) ^ 2) * (Θ₀'' + β * Θ₁'') +
        α * (β * v₁) * (Θ₀' + β * Θ₁') - Real.sin (Θ₀ + β * Θ₁) * Real.cos (Θ₀ + β * Θ₁) + β)
      (Θ₁'' + α * v₁ * Θ₀' - Real.cos (2 * Θ₀) * Θ₁ + 1) 0 := by
  have hbv : HasDerivAt (fun β : ℝ ↦ β * v₁) v₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const v₁
  have aff (a b : ℝ) : HasDerivAt (fun β : ℝ ↦ a + β * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  convert ((((hbv.fun_pow 2).const_sub (1 : ℝ)).fun_mul (aff Θ₀'' Θ₁'')).fun_add
    ((hbv.const_mul α).fun_mul (aff Θ₀' Θ₁'))).fun_sub
    ((aff Θ₀ Θ₁).sin.fun_mul (aff Θ₀ Θ₁).cos) |>.fun_add (hasDerivAt_id (0 : ℝ)) using 1 <;>
    [rfl; (simp only [zero_mul, zero_pow two_ne_zero, sub_zero, one_mul, add_zero, mul_zero,
      Real.cos_two_mul']; ring)]
theorem deriv_perturbative_traveling_ode_zero_eq_zero_iff (α v₁ Θ₀ Θ₀' Θ₀'' Θ₁ Θ₁' Θ₁'' : ℝ) :
    deriv (fun β : ℝ ↦ (1 - (β * v₁) ^ 2) * (Θ₀'' + β * Θ₁'') + α * (β * v₁) * (Θ₀' + β * Θ₁') -
        Real.sin (Θ₀ + β * Θ₁) * Real.cos (Θ₀ + β * Θ₁) + β) 0 = 0 ↔
      Θ₁'' - Real.cos (2 * Θ₀) * Θ₁ = -1 - α * v₁ * Θ₀' := by
  rw [(hasDerivAt_perturbative_traveling_ode_zero α v₁ Θ₀ Θ₀' Θ₀'' Θ₁ Θ₁' Θ₁'').deriv]
  constructor <;> intro h <;> linarith
/-- First homogeneous basis solution `H₁(ξ) = sech(ξ)`. -/
noncomputable def homSol1 (ξ : ℝ) : ℝ := (Real.cosh ξ)⁻¹
/-- Second homogeneous basis solution `H₂(ξ) = sinh(ξ) + ξ sech(ξ)`. -/
noncomputable def homSol2 (ξ : ℝ) : ℝ := Real.sinh ξ + ξ * (Real.cosh ξ)⁻¹
lemma homSol1_apply (ξ : ℝ) : homSol1 ξ = (Real.cosh ξ)⁻¹ := by rw [homSol1]
lemma homSol2_apply (ξ : ℝ) : homSol2 ξ = Real.sinh ξ + ξ * (Real.cosh ξ)⁻¹ := by rw [homSol2]
lemma homSol1_def : homSol1 = fun ξ : ℝ ↦ (Real.cosh ξ)⁻¹ := funext homSol1_apply
lemma homSol2_def : homSol2 = fun ξ : ℝ ↦ Real.sinh ξ + ξ * (Real.cosh ξ)⁻¹ := funext homSol2_apply
@[simp] lemma homSol1_zero : homSol1 0 = 1 := by rw [homSol1_apply]; simp
@[simp] lemma homSol2_zero : homSol2 0 = 0 := by rw [homSol2_apply]; simp
lemma homSol1_neg (ξ : ℝ) : homSol1 (-ξ) = homSol1 ξ := by simp [homSol1_apply]
lemma homSol2_neg (ξ : ℝ) : homSol2 (-ξ) = -homSol2 ξ := by simp [homSol2_apply]; ring
theorem contDiff_homSol1 {n : WithTop ℕ∞} : ContDiff ℝ n homSol1 := by
  rw [homSol1_def]; exact Real.contDiff_cosh.inv fun ξ ↦ (Real.cosh_pos ξ).ne'
theorem contDiff_homSol2 {n : WithTop ℕ∞} : ContDiff ℝ n homSol2 := by
  rw [homSol2_def]; exact Real.contDiff_sinh.add
    (contDiff_id.mul (by simpa only [homSol1_def] using contDiff_homSol1))
theorem hasDerivAt_homSol1 (ξ : ℝ) : HasDerivAt homSol1 (-Real.tanh ξ * (Real.cosh ξ)⁻¹) ξ := by
  rw [homSol1_def]; exact Real.hasDerivAt_inv_cosh ξ
theorem deriv_homSol1 (ξ : ℝ) : deriv homSol1 ξ = -Real.tanh ξ * (Real.cosh ξ)⁻¹ :=
  (hasDerivAt_homSol1 ξ).deriv
theorem hasDerivAt_deriv_homSol1 (ξ : ℝ) :
    HasDerivAt (deriv homSol1) ((1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * homSol1 ξ) ξ := by
  rw [show deriv homSol1 = fun t ↦ -Real.tanh t * (Real.cosh t)⁻¹ from funext deriv_homSol1]
  convert (Real.hasDerivAt_tanh ξ).neg.fun_mul (Real.hasDerivAt_inv_cosh ξ) using 1
  rw [homSol1_apply, Pi.neg_apply]; linear_combination (Real.cosh ξ)⁻¹ * Real.one_sub_tanh_sq ξ
theorem hasDerivAt_homSol2 (ξ : ℝ) :
    HasDerivAt homSol2
      (Real.cosh ξ + (Real.cosh ξ)⁻¹ - ξ * Real.tanh ξ * (Real.cosh ξ)⁻¹) ξ := by
  rw [homSol2_def]; convert (Real.hasDerivAt_sinh ξ).fun_add ((hasDerivAt_id ξ).fun_mul
    (Real.hasDerivAt_inv_cosh ξ)) using 1 <;> [rfl; (dsimp; ring)]
theorem deriv_homSol2 (ξ : ℝ) :
    deriv homSol2 ξ = Real.cosh ξ + (Real.cosh ξ)⁻¹ - ξ * Real.tanh ξ * (Real.cosh ξ)⁻¹ :=
  (hasDerivAt_homSol2 ξ).deriv
theorem hasDerivAt_deriv_homSol2 (ξ : ℝ) :
    HasDerivAt (deriv homSol2) ((1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * homSol2 ξ) ξ := by
  rw [show deriv homSol2 = fun t ↦ Real.cosh t + (Real.cosh t)⁻¹ + t * deriv homSol1 t from
    funext fun t ↦ by rw [deriv_homSol2, deriv_homSol1]; ring]
  convert ((Real.hasDerivAt_cosh ξ).fun_add (Real.hasDerivAt_inv_cosh ξ)).fun_add
    ((hasDerivAt_id ξ).fun_mul (hasDerivAt_deriv_homSol1 ξ)) using 1; · rfl
  rw [homSol1_apply, homSol2_apply, deriv_homSol1, Real.tanh_eq_sinh_div_cosh]
  dsimp; field_simp [(Real.cosh_pos ξ).ne']; ring
private lemma isSecondOrderLinearSol_hom_of {σ : ℝ} (hσ : σ ^ 2 = 1) {H : ℝ → ℝ}
    (hc : ContDiff ℝ 2 H)
    (hd : ∀ ξ, HasDerivAt (deriv H) ((1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * H ξ) ξ) :
    IsSecondOrderLinearSol (fun ξ ↦ -Real.cos (2 * dwTheta σ 0 1 ξ)) 0 H := by
  refine ⟨hc, fun ξ ↦ ?_⟩; dsimp only; rw [iteratedDeriv_succ, iteratedDeriv_one, (hd ξ).deriv,
    cos_two_mul_dwTheta_of_sq_eq_one hσ 0 1 ξ]; simp only [Pi.zero_apply, sub_zero, div_one]; ring
theorem isSecondOrderLinearSol_homSol1 {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsSecondOrderLinearSol (fun ξ ↦ -Real.cos (2 * dwTheta σ 0 1 ξ)) 0 homSol1 :=
  isSecondOrderLinearSol_hom_of hσ contDiff_homSol1 hasDerivAt_deriv_homSol1
theorem isSecondOrderLinearSol_homSol2 {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsSecondOrderLinearSol (fun ξ ↦ -Real.cos (2 * dwTheta σ 0 1 ξ)) 0 homSol2 :=
  isSecondOrderLinearSol_hom_of hσ contDiff_homSol2 hasDerivAt_deriv_homSol2
/-- Constant Wronskian `W(H₁, H₂)(ξ) = 2` via `TauCeti.scalarWronskian`. -/
theorem wronskian_homSol1_homSol2 (ξ : ℝ) :
    TauCeti.scalarWronskian homSol1 (deriv homSol1) homSol2 (deriv homSol2) ξ = 2 := by
  rw [TauCeti.scalarWronskian_apply, homSol1_apply, homSol2_apply, deriv_homSol1, deriv_homSol2,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos ξ).ne']; linear_combination -Real.cosh ξ * Real.cosh_sq_sub_sinh_sq ξ
private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ))
    (Real.tendsto_exp_atTop.atTop_div_const two_pos))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  rw [Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]
theorem tendsto_homSol2_atTop : Tendsto homSol2 atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_sinh_atTop
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [homSol2_apply]; linarith [mul_nonneg hx (inv_pos.mpr (Real.cosh_pos x)).le]

/-! ### Variation-of-constants solution, solvability, asymptotics, and parity -/

/-- Variation-of-constants correction `Θ₁(ξ)`. -/
noncomputable def theta1 (α v₁ σ ξ : ℝ) : ℝ :=
  (-(1 / 2) * homSol1 ξ * ∫ t in (0 : ℝ)..ξ, (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol2 t) +
    (1 / 2) * homSol2 ξ * ∫ t in Set.Iic ξ, (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol1 t
lemma theta1_apply (α v₁ σ ξ : ℝ) : theta1 α v₁ σ ξ =
    (-(1 / 2) * homSol1 ξ * ∫ t in (0 : ℝ)..ξ, (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol2 t) +
      (1 / 2) * homSol2 ξ * ∫ t in Set.Iic ξ,
        (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol1 t := by rw [theta1]
lemma theta1_def (α v₁ σ : ℝ) : theta1 α v₁ σ = fun ξ : ℝ ↦
    (-(1 / 2) * homSol1 ξ * ∫ t in (0 : ℝ)..ξ, (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol2 t) +
      (1 / 2) * homSol2 ξ * ∫ t in Set.Iic ξ, (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol1 t :=
  funext (theta1_apply α v₁ σ)
@[simp] lemma theta1_zero (α v₁ σ : ℝ) : theta1 α v₁ σ 0 = 0 := by rw [theta1_apply]; simp
private lemma forcing_mul_homSol1_eq (c t : ℝ) :
    (-1 - c * (Real.cosh t)⁻¹) * homSol1 t = -(Real.cosh t)⁻¹ - c * (Real.cosh t)⁻¹ ^ 2 := by
  rw [homSol1_apply]; ring
theorem integrable_forcing_mul_homSol1 (α v₁ σ : ℝ) :
    Integrable (fun t : ℝ ↦ (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol1 t) := by
  simp_rw [← mul_assoc, forcing_mul_homSol1_eq]
  exact integrable_inv_cosh.neg.sub (integrable_inv_cosh_sq.const_mul (α * v₁ * σ))
private lemma hasDerivAt_integral_Iic_of_integrable {g : ℝ → ℝ} (hg_int : Integrable g)
    (hg_cont : Continuous g) (ξ : ℝ) : HasDerivAt (fun x : ℝ ↦ ∫ t in Set.Iic x, g t) (g ξ) ξ := by
  have hsub {a b : ℝ} (hab : a ≤ b) :
      ∫ t in Set.Iic b, g t = (∫ t in Set.Iic a, g t) + ∫ t in a..b, g t := by
    rw [← Set.Iic_union_Ioc_eq_Iic hab, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
      ← intervalIntegral.integral_of_le hab]
  rw [show (fun x : ℝ ↦ ∫ t in Set.Iic x, g t) = fun x ↦ (∫ t in Set.Iic (0 : ℝ), g t) +
      ∫ t in (0 : ℝ)..x, g t from funext fun x ↦ (le_total 0 x).elim hsub fun hx ↦ by
        have h0 := hsub hx; rw [intervalIntegral.integral_symm x 0]; linarith]
  exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 ξ)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hg_cont.continuousAt).const_add _
private lemma theta1_vop (α v₁ σ : ℝ) :
    let f : ℝ → ℝ := fun t ↦ -1 - α * v₁ * (σ * (Real.cosh t)⁻¹)
    (∀ ξ, HasDerivAt (theta1 α v₁ σ) ((-(1 / 2) * deriv homSol1 ξ * ∫ t in (0 : ℝ)..ξ,
        f t * homSol2 t) + (1 / 2) * deriv homSol2 ξ * ∫ t in Set.Iic ξ, f t * homSol1 t) ξ) ∧
    (∀ ξ, HasDerivAt (deriv (theta1 α v₁ σ))
      ((1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * theta1 α v₁ σ ξ + f ξ) ξ) ∧
    IsSecondOrderLinearSol (fun ξ ↦ -(1 - 2 * (Real.cosh ξ)⁻¹ ^ 2)) f (theta1 α v₁ σ) := by
  intro f
  have hfc : Continuous f := continuous_const.sub (continuous_const.mul (continuous_const.mul
    (Real.continuous_cosh.inv₀ fun t ↦ (Real.cosh_pos t).ne')))
  have hf2 : Continuous (fun t ↦ f t * homSol2 t) := hfc.mul (contDiff_homSol2 (n := 0)).continuous
  have hf1 : Continuous (fun t ↦ f t * homSol1 t) := hfc.mul (contDiff_homSol1 (n := 0)).continuous
  have hvp := secondOrder_variationOfParameters (f₀ := fun ξ ↦ -(1 - 2 * (Real.cosh ξ)⁻¹ ^ 2))
    (continuous_const.sub (continuous_const.mul
      ((Real.continuous_cosh.inv₀ fun ξ ↦ (Real.cosh_pos ξ).ne').pow 2))).neg hfc
    (fun ξ ↦ by rw [deriv_homSol1]; exact hasDerivAt_homSol1 ξ)
    (fun ξ ↦ by simpa only [neg_neg] using hasDerivAt_deriv_homSol1 ξ)
    (fun ξ ↦ by rw [deriv_homSol2]; exact hasDerivAt_homSol2 ξ)
    (fun ξ ↦ by simpa only [neg_neg] using hasDerivAt_deriv_homSol2 ξ)
    (fun ξ ↦ (intervalIntegral.integral_hasDerivAt_right (hf2.intervalIntegrable 0 ξ)
      (hf2.stronglyMeasurableAtFilter volume (𝓝 ξ)) hf2.continuousAt).const_mul (-(1 / 2 : ℝ)))
    (fun ξ ↦ (hasDerivAt_integral_Iic_of_integrable (integrable_forcing_mul_homSol1 α v₁ σ)
      hf1 ξ).const_mul (1 / 2 : ℝ)) (fun ξ ↦ by ring) (fun ξ ↦ by
        have hW := wronskian_homSol1_homSol2 ξ
        rw [TauCeti.scalarWronskian_apply] at hW; linear_combination (1 / 2) * f ξ * hW)
  rw [show (fun ξ ↦ (-(1 / 2) * ∫ t in (0 : ℝ)..ξ, f t * homSol2 t) * homSol1 ξ +
      ((1 / 2) * ∫ t in Set.Iic ξ, f t * homSol1 t) * homSol2 ξ) = theta1 α v₁ σ from
      funext fun ξ ↦ by rw [theta1_apply]; dsimp only [f]; ring] at hvp
  exact ⟨fun ξ ↦ (hvp.1 ξ).congr_deriv (by ring),
    fun ξ ↦ (hvp.2.1 ξ).congr_deriv (by ring), hvp.2.2⟩
theorem hasDerivAt_theta1 (α v₁ σ ξ : ℝ) :
    HasDerivAt (theta1 α v₁ σ) ((-(1 / 2) * deriv homSol1 ξ * ∫ t in (0 : ℝ)..ξ,
        (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol2 t) +
      (1 / 2) * deriv homSol2 ξ * ∫ t in Set.Iic ξ,
        (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol1 t) ξ := (theta1_vop α v₁ σ).1 ξ
theorem hasDerivAt_deriv_theta1 (α v₁ σ ξ : ℝ) :
    HasDerivAt (deriv (theta1 α v₁ σ)) ((1 - 2 * (Real.cosh ξ)⁻¹ ^ 2) * theta1 α v₁ σ ξ +
      (-1 - α * v₁ * (σ * (Real.cosh ξ)⁻¹))) ξ := (theta1_vop α v₁ σ).2.1 ξ
theorem contDiff_theta1 (α v₁ σ : ℝ) : ContDiff ℝ 2 (theta1 α v₁ σ) := (theta1_vop α v₁ σ).2.2.1
/-- `theta1` is a global `C²` solution on `ℝ` of the `O(β)` perturbation ODE. -/
theorem isSecondOrderLinearSol_theta1 {α v₁ σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsSecondOrderLinearSol (fun ξ ↦ -Real.cos (2 * dwTheta σ 0 1 ξ))
      (fun ξ ↦ -1 - α * v₁ * deriv (dwTheta σ 0 1) ξ) (theta1 α v₁ σ) := ⟨contDiff_theta1 α v₁ σ,
  fun ξ ↦ by have h := (theta1_vop α v₁ σ).2.2.2 ξ; dsimp only at h ⊢
             rw [cos_two_mul_dwTheta_of_sq_eq_one hσ 0 1 ξ, deriv_dwTheta_unit hσ]
             simp only [sub_zero, div_one]; linarith⟩
theorem theta1_solves_ode {α v₁ σ : ℝ} (hσ : σ ^ 2 = 1) (ξ : ℝ) :
    iteratedDeriv 2 (theta1 α v₁ σ) ξ - Real.cos (2 * dwTheta σ 0 1 ξ) * theta1 α v₁ σ ξ =
      -1 - α * v₁ * deriv (dwTheta σ 0 1) ξ := by
  linarith [(isSecondOrderLinearSol_theta1 (α := α) (v₁ := v₁) hσ).2 ξ]
/-- Solvability integral `∫_{-∞}^∞ (-1 - α v₁ (σ sech t)) sech t dt = -π - 2 σ α v₁`. -/
theorem integral_forcing_mul_homSol1 (α v₁ σ : ℝ) :
    ∫ t : ℝ, (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol1 t = -Real.pi - 2 * σ * α * v₁ := by
  simp_rw [← mul_assoc, forcing_mul_homSol1_eq]
  rw [integral_sub (f := fun t ↦ -(Real.cosh t)⁻¹) integrable_inv_cosh.neg
      (integrable_inv_cosh_sq.const_mul _), integral_neg, integral_const_mul,
    integral_inv_cosh, integral_inv_cosh_sq]; ring
/-- Solvability condition: orthogonality holds iff `α v₁ = -σ (π / 2)`. -/
theorem integral_forcing_mul_homSol1_eq_zero_iff {α v₁ σ : ℝ} (hσ : σ ^ 2 = 1) :
    (∫ t : ℝ, (-1 - α * v₁ * (σ * (Real.cosh t)⁻¹)) * homSol1 t = 0) ↔
      α * v₁ = -σ * (Real.pi / 2) := by
  rw [integral_forcing_mul_homSol1]; constructor <;> intro h
  · linear_combination -σ * h / 2 - α * v₁ * hσ
  · rw [show 2 * σ * α * v₁ = 2 * σ * (α * v₁) by ring, h]; linear_combination Real.pi * hσ
/-- Leading-order velocity `v₁ = (π / 2) / α` for `σ = -1`. -/
theorem velocity_smallcurrent_neg_one {α v₁ : ℝ} (hα : α ≠ 0)
    (hsolv : ∫ t : ℝ, (-1 - α * v₁ * ((-1 : ℝ) * (Real.cosh t)⁻¹)) * homSol1 t = 0) :
    v₁ = (Real.pi / 2) / α := by
  have h := (integral_forcing_mul_homSol1_eq_zero_iff (σ := -1) (by norm_num)).mp hsolv
  rw [eq_div_iff hα]; linarith
theorem velocity_smallcurrent_one {α v₁ : ℝ} (hα : α ≠ 0)
    (hsolv : ∫ t : ℝ, (-1 - α * v₁ * ((1 : ℝ) * (Real.cosh t)⁻¹)) * homSol1 t = 0) :
    v₁ = -(Real.pi / 2) / α := by
  have h := (integral_forcing_mul_homSol1_eq_zero_iff (σ := 1) (one_pow 2)).mp hsolv
  rw [eq_div_iff hα]; linarith
private lemma integral_forcing_mul_homSol2_neg (c ξ : ℝ) :
    ∫ t in (0 : ℝ)..(-ξ), (-1 - c * (Real.cosh t)⁻¹) * homSol2 t =
      ∫ t in (0 : ℝ)..ξ, (-1 - c * (Real.cosh t)⁻¹) * homSol2 t := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ξ)
    (fun t ↦ (-1 - c * (Real.cosh t)⁻¹) * homSol2 t)
  simp_rw [neg_zero, show ∀ t : ℝ, (-1 - c * (Real.cosh (-t))⁻¹) * homSol2 (-t) =
      -((-1 - c * (Real.cosh t)⁻¹) * homSol2 t) from fun t ↦ by
        rw [Real.cosh_neg, homSol2_neg]; ring, intervalIntegral.integral_neg] at hcomp
  rw [intervalIntegral.integral_symm 0 (-ξ)] at hcomp; linarith
/-- Reflection identity `Θ₁(ξ) - Θ₁(-ξ) = (1/2) (-π - 2 σ α v₁) H₂(ξ)`. -/
theorem theta1_sub_theta1_neg (α v₁ σ ξ : ℝ) :
    theta1 α v₁ σ ξ - theta1 α v₁ σ (-ξ) = (1 / 2) * (-Real.pi - 2 * σ * α * v₁) * homSol2 ξ := by
  let c : ℝ := α * v₁ * σ
  have hg₁ : Integrable (fun t : ℝ ↦ (-1 - c * (Real.cosh t)⁻¹) * homSol1 t) := by
    simpa [c, mul_assoc] using integrable_forcing_mul_homSol1 α v₁ σ
  have hcomp := integral_comp_neg_Iic (-ξ) (fun t ↦ (-1 - c * (Real.cosh t)⁻¹) * homSol1 t)
  simp_rw [neg_neg, show ∀ t : ℝ, (-1 - c * (Real.cosh (-t))⁻¹) * homSol1 (-t) =
    (-1 - c * (Real.cosh t)⁻¹) * homSol1 t from fun t ↦ by rw [Real.cosh_neg, homSol1_neg]] at hcomp
  have hint2 : (∫ t in Set.Iic ξ, (-1 - c * (Real.cosh t)⁻¹) * homSol1 t) +
      ∫ t in Set.Iic (-ξ), (-1 - c * (Real.cosh t)⁻¹) * homSol1 t = -Real.pi - 2 * σ * α * v₁ := by
    rw [hcomp, intervalIntegral.integral_Iic_add_Ioi hg₁.integrableOn hg₁.integrableOn]
    simpa [c, mul_assoc] using integral_forcing_mul_homSol1 α v₁ σ
  rw [theta1_apply, theta1_apply, homSol1_neg, homSol2_neg]; simp_rw [← mul_assoc]
  rw [integral_forcing_mul_homSol2_neg _ ξ]; linear_combination (1 / 2) * homSol2 ξ * hint2
/-- Evenness of `Θ₁` under the solvability condition `α v₁ = -σ (π / 2)`. -/
theorem theta1_neg_of_solvability {α v₁ σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsolv : α * v₁ = -σ * (Real.pi / 2)) (ξ : ℝ) : theta1 α v₁ σ (-ξ) = theta1 α v₁ σ ξ := by
  have hz : -Real.pi - 2 * σ * α * v₁ = 0 := by
    rw [show 2 * σ * α * v₁ = 2 * σ * (α * v₁) by ring, hsolv]; linear_combination Real.pi * hσ
  have hsub := theta1_sub_theta1_neg α v₁ σ ξ; rw [hz, mul_zero, zero_mul] at hsub; linarith
private lemma integral_Ici_inv_cosh (u : ℝ) :
    ∫ t in Set.Ici u, (Real.cosh t)⁻¹ = Real.pi / 2 - Real.gudermannian u := by
  rw [integral_Ici_eq_integral_Ioi]; exact integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ ↦ Real.hasDerivAt_gudermannian x) (fun x _ ↦ (inv_pos.mpr (Real.cosh_pos x)).le)
    (Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds)
private lemma integral_Ici_inv_cosh_sq (u : ℝ) :
    ∫ t in Set.Ici u, (Real.cosh t)⁻¹ ^ 2 = 1 - Real.tanh u := by
  rw [integral_Ici_eq_integral_Ioi]; exact integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ ↦ by simpa [one_div, inv_pow] using Real.hasDerivAt_tanh x)
    (fun x _ ↦ sq_nonneg _) Real.tendsto_tanh_atTop
private lemma tendsto_pow_mul_inv_cosh_atTop (k : ℕ) :
    Tendsto (fun u : ℝ ↦ u ^ k * (Real.cosh u)⁻¹) atTop (𝓝 0) := by
  refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; positivity)
    ?_ (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (2 : ℝ))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have hmul : 1 ≤ (2 * Real.exp (-u)) * Real.cosh u := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp [(Real.exp_pos u).ne']; nlinarith [Real.exp_pos u]
  exact (mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (Real.cosh_pos u)).mpr hmul)
    (pow_nonneg hu k)).trans_eq (by ring)
private lemma tendsto_theta1_term1_atTop (c : ℝ) :
    Tendsto (fun u : ℝ ↦ -(1 / 2) * homSol1 u *
      ∫ t in (0 : ℝ)..u, (-1 - c * (Real.cosh t)⁻¹) * homSol2 t) atTop (𝓝 (1 / 2)) := by
  let R : ℝ → ℝ := fun t ↦ -t * (Real.cosh t)⁻¹ - c * Real.tanh t - c * t * (Real.cosh t)⁻¹ ^ 2
  have hRcont : Continuous R :=
    ((continuous_id.neg.mul (contDiff_homSol1 (n := 0)).continuous).sub
      (continuous_const.mul Real.continuous_tanh)).sub
      ((continuous_const.mul continuous_id).mul ((contDiff_homSol1 (n := 0)).continuous.pow 2))
  have hsplit : (fun u : ℝ ↦ -(1 / 2) * homSol1 u * ∫ t in (0 : ℝ)..u,
      (-1 - c * (Real.cosh t)⁻¹) * homSol2 t) = fun u ↦ (1 / 2 - (1 / 2) * (Real.cosh u)⁻¹) +
        (-(1 / 2) * (Real.cosh u)⁻¹ * ∫ t in (0 : ℝ)..u, R t) := funext fun u ↦ by
    have hsinh : ∫ t in (0 : ℝ)..u, (-Real.sinh t) = -(Real.cosh u - 1) := by
      rw [intervalIntegral.integral_neg]; simpa using congrArg Neg.neg
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_cosh t)
          (Real.continuous_sinh.intervalIntegrable 0 u))
    have hns : Continuous (fun t : ℝ ↦ -Real.sinh t) := continuous_neg.comp Real.continuous_sinh
    rw [show (fun t : ℝ ↦ (-1 - c * (Real.cosh t)⁻¹) * homSol2 t) = fun t ↦ (-Real.sinh t) + R t
        from funext fun t ↦ by dsimp only [R]; rw [homSol2_apply, Real.tanh_eq_sinh_div_cosh]
                               field_simp [(Real.cosh_pos t).ne']; ring,
      intervalIntegral.integral_add (hns.intervalIntegrable 0 u) (hRcont.intervalIntegrable 0 u),
      hsinh, homSol1_apply]
    field_simp [(Real.cosh_pos u).ne']; ring
  have hrem : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * (Real.cosh u)⁻¹ * ∫ t in (0 : ℝ)..u, R t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (((tendsto_pow_mul_inv_cosh_atTop 2).const_mul
      ((1 + |c|) / 2)).add ((tendsto_pow_mul_inv_cosh_atTop 1).const_mul (|c| / 2))).congr fun u ↦
        show _ = (1 / 2) * (Real.cosh u)⁻¹ * ((1 + |c|) * u ^ 2 + |c| * u) by ring)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hintR := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u) (f := R)
      (C := (1 + |c|) * u + |c|) fun t ht ↦ by
        rw [Set.uIoc_of_le hu] at ht
        have hc1 : |(Real.cosh t)⁻¹| ≤ 1 := by
          rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
          exact inv_le_one_of_one_le₀ (Real.one_le_cosh t)
        have h1 : |-t * (Real.cosh t)⁻¹| ≤ u := by
          rw [abs_mul, abs_neg, abs_of_nonneg ht.1.le]
          exact (mul_le_of_le_one_right ht.1.le hc1).trans ht.2
        have h2 : |c * Real.tanh t| ≤ |c| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_tanh_lt_one t).le
        have h3 : |c * t * (Real.cosh t)⁻¹ ^ 2| ≤ |c| * u := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg ht.1.le]
          exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg c) ht.1.le)
            (pow_le_one₀ (abs_nonneg _) hc1)).trans (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c))
        have htri : |R t| ≤ |-t * (Real.cosh t)⁻¹| + |c * Real.tanh t| +
            |c * t * (Real.cosh t)⁻¹ ^ 2| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        rw [Real.norm_eq_abs]; linarith
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu] at hintR
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos u))]
    exact (mul_le_mul_of_nonneg_left hintR (by positivity)).trans_eq (by ring)
  rw [hsplit]; simpa using (tendsto_const_nhds.sub
    ((tendsto_pow_mul_inv_cosh_atTop 0).const_mul (1 / 2 : ℝ))).add hrem
private lemma tendsto_theta1_term2_neg_atTop (c : ℝ) :
    Tendsto (fun u : ℝ ↦ -(1 / 2) * homSol2 u *
      ∫ t in Set.Ici u, (-1 - c * (Real.cosh t)⁻¹) * homSol1 t) atTop (𝓝 (1 / 2)) := by
  simp_rw [show ∀ u : ℝ, ∫ t in Set.Ici u, (-1 - c * (Real.cosh t)⁻¹) * homSol1 t =
      -(Real.pi / 2 - Real.gudermannian u) - c * (1 - Real.tanh u) from fun u ↦ by
    simp_rw [forcing_mul_homSol1_eq]
    rw [integral_sub (f := fun t ↦ -(Real.cosh t)⁻¹) integrable_inv_cosh.neg.integrableOn
        (integrable_inv_cosh_sq.const_mul c).integrableOn, integral_neg, integral_const_mul,
      integral_Ici_inv_cosh, integral_Ici_inv_cosh_sq]]
  have harc : Tendsto (fun y : ℝ ↦ Real.arctan y / y) (𝓝[>] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_arctan 0).tendsto_slope_zero
    simp only [Real.arctan_zero, sub_zero, zero_pow two_ne_zero, add_zero, div_one,
      smul_eq_mul] at hd
    exact (hd.mono_left (nhdsWithin_mono 0 fun _ hy ↦ ne_of_gt hy)).congr'
      (Eventually.of_forall fun y ↦ by simp [zero_add, div_eq_inv_mul])
  have hgd_lim : Tendsto (fun u : ℝ ↦ Real.sinh u * (Real.pi / 2 - Real.gudermannian u)) atTop
      (𝓝 1) := (harc.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        tendsto_sinh_atTop, by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
                               exact inv_pos.mpr (Real.sinh_pos_iff.mpr hu)⟩)).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp only [Function.comp_apply]
    rw [Real.gudermannian_def, Real.arctan_inv_of_pos (Real.sinh_pos_iff.mpr hu),
      div_inv_eq_mul, mul_comm])
  have hta : Tendsto (fun u : ℝ ↦ homSol2 u * (Real.pi / 2 - Real.gudermannian u)) atTop (𝓝 1) := by
    simpa using (hgd_lim.add ((tendsto_pow_mul_inv_cosh_atTop 1).mul (by
      simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub
        (Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds)))).congr fun u ↦ by
      rw [homSol2_apply]; ring
  have htb : Tendsto (fun u : ℝ ↦ homSol2 u * (1 - Real.tanh u)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.tanh u * Real.exp (-u) +
        u * (Real.cosh u)⁻¹ * (1 - Real.tanh u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_tanh_atTop.mul Real.tendsto_exp_neg_atTop_nhds_zero).add
        ((tendsto_pow_mul_inv_cosh_atTop 1).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_tanh_atTop))
    exact h0.congr fun u ↦ by
      rw [homSol2_apply, Real.one_sub_tanh, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos u).ne']
  have hcomb := (hta.add (htb.const_mul c)).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (1 + c * 0) = 1 / 2 by ring] at hcomb; exact hcomb.congr fun u ↦ by ring
/-- Backward limit `Θ₁(ξ) → 1` as `ξ → -∞`, holding unconditionally for all `(α, v₁, σ)`. -/
theorem tendsto_theta1_atBot (α v₁ σ : ℝ) : Tendsto (theta1 α v₁ σ) atBot (𝓝 1) := by
  let c : ℝ := α * v₁ * σ
  have hsum := (tendsto_theta1_term1_atTop c).add (tendsto_theta1_term2_neg_atTop c)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hsum
  refine (hsum.comp tendsto_neg_atBot_atTop).congr fun ξ ↦ ?_
  have hcomp := integral_comp_neg_Iic ξ (fun t ↦ (-1 - c * (Real.cosh t)⁻¹) * homSol1 t)
  simp_rw [show ∀ t : ℝ, (-1 - c * (Real.cosh (-t))⁻¹) * homSol1 (-t) =
      (-1 - c * (Real.cosh t)⁻¹) * homSol1 t from fun t ↦ by rw [Real.cosh_neg, homSol1_neg],
    ← integral_Ici_eq_integral_Ioi] at hcomp
  dsimp [Function.comp_apply, c] at *; rw [theta1_apply, homSol1_neg, homSol2_neg]
  simp_rw [← mul_assoc]; rw [integral_forcing_mul_homSol2_neg _ ξ, ← hcomp]; ring
theorem tendsto_theta1_atTop_of_solvability {α v₁ σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsolv : α * v₁ = -σ * (Real.pi / 2)) : Tendsto (theta1 α v₁ σ) atTop (𝓝 1) := by
  rw [← funext (theta1_neg_of_solvability hσ hsolv)]
  exact (tendsto_theta1_atBot α v₁ σ).comp tendsto_neg_atTop_atBot
/-- Asymptotic limits of `Θ₀ + β Θ₁` (`σ = -1`): `π + β` at `-∞`, `β` at `+∞`. -/
theorem tendsto_perturbative_wall_atBot_and_atTop {α v₁ β : ℝ} (hsolv : α * v₁ = Real.pi / 2) :
    Tendsto (fun ξ : ℝ ↦ dwTheta (-1) 0 1 ξ + β * theta1 α v₁ (-1) ξ) atBot (𝓝 (Real.pi + β)) ∧
      Tendsto (fun ξ : ℝ ↦ dwTheta (-1) 0 1 ξ + β * theta1 α v₁ (-1) ξ) atTop (𝓝 β) := by
  have hflip : dwTheta (-1) 0 1 = fun ξ : ℝ ↦ dwTheta 1 0 1 (-ξ) :=
    funext fun ξ ↦ by simp [dwTheta_def]
  have hbot : Tendsto (dwTheta (-1) 0 1) atBot (𝓝 Real.pi) := by
    rw [hflip]; exact (tendsto_dwTheta_atTop (by norm_num) 0).comp tendsto_neg_atBot_atTop
  have htop : Tendsto (dwTheta (-1) 0 1) atTop (𝓝 0) := by
    rw [hflip]; exact (tendsto_dwTheta_atBot (by norm_num) 0).comp tendsto_neg_atTop_atBot
  exact ⟨by simpa using hbot.add ((tendsto_theta1_atBot α v₁ (-1)).const_mul β),
    by simpa using htop.add ((tendsto_theta1_atTop_of_solvability (σ := -1) (by norm_num)
      (by linarith)).const_mul β)⟩
private lemma abs_le_two_of_dist_one {x : ℝ} (hx : dist x 1 < 1) : |x| ≤ 2 := by
  rw [Real.dist_eq] at hx; linarith [abs_sub_abs_le_abs_sub x 1, show |(1 : ℝ)| = 1 by norm_num]
/-- Failure of the solvability condition causes `|Θ₁(ξ)| → +∞` as `ξ → +∞`. -/
theorem tendsto_abs_theta1_atTop_of_ne {α v₁ σ : ℝ} (hσ : σ ^ 2 = 1)
    (hne : α * v₁ ≠ -σ * (Real.pi / 2)) : Tendsto (fun ξ : ℝ ↦ |theta1 α v₁ σ ξ|) atTop atTop := by
  have hΔ : (1 / 2 : ℝ) * (-Real.pi - 2 * σ * α * v₁) ≠ 0 := fun h0 ↦ hne (by
    linear_combination -σ * (by linarith : -Real.pi - 2 * σ * α * v₁ = 0) / 2 - α * v₁ * hσ)
  have hblow : Tendsto (fun ξ : ℝ ↦ |(1 / 2) * (-Real.pi - 2 * σ * α * v₁) * homSol2 ξ|) atTop
      atTop := by simp_rw [abs_mul ((1 / 2) * (-Real.pi - 2 * σ * α * v₁))]; exact
    (tendsto_abs_atTop_atTop.comp tendsto_homSol2_atTop).const_mul_atTop (abs_pos.mpr hΔ)
  rw [show (fun ξ : ℝ ↦ |theta1 α v₁ σ ξ|) = fun ξ ↦ |theta1 α v₁ σ (-ξ) +
      (1 / 2) * (-Real.pi - 2 * σ * α * v₁) * homSol2 ξ| from funext fun ξ ↦ by
        have h := theta1_sub_theta1_neg α v₁ σ ξ; congr 1; linarith]
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-2) hblow)
  filter_upwards [((tendsto_theta1_atBot α v₁ σ).comp tendsto_neg_atTop_atBot).eventually
    (Metric.ball_mem_nhds (1 : ℝ) one_pos)] with ξ hξ
  have htri := abs_sub_abs_le_abs_sub
    ((1 / 2) * (-Real.pi - 2 * σ * α * v₁) * homSol2 ξ) (-theta1 α v₁ σ (-ξ))
  have hbd : |theta1 α v₁ σ (-ξ)| ≤ 2 := abs_le_two_of_dist_one hξ
  rw [sub_neg_eq_add, abs_neg, add_comm] at htri; linarith
/-- `Θ₁(ξ) → 1` as `ξ → +∞` iff `α v₁ = -σ (π / 2)`. -/
theorem tendsto_theta1_atTop_iff {α v₁ σ : ℝ} (hσ : σ ^ 2 = 1) :
    Tendsto (theta1 α v₁ σ) atTop (𝓝 1) ↔ α * v₁ = -σ * (Real.pi / 2) := by
  refine ⟨fun h ↦ ?_, tendsto_theta1_atTop_of_solvability hσ⟩; by_contra hne
  rcases (((tendsto_abs_theta1_atTop_of_ne hσ hne).eventually (eventually_gt_atTop (2 : ℝ)))
    |>.and ((by simpa using h.abs : Tendsto (fun ξ : ℝ ↦ |theta1 α v₁ σ ξ|) atTop (𝓝 1)).eventually
      (Metric.ball_mem_nhds (1 : ℝ) one_pos))).exists with ⟨ξ, hgt, hball⟩
  rw [Real.dist_eq] at hball; linarith [(abs_lt.mp hball).2]
/-- `Θ₁` is globally bounded on `ℝ` iff `α v₁ = -σ (π / 2)`. -/
theorem bddRange_theta1_iff {α v₁ σ : ℝ} (hσ : σ ^ 2 = 1) :
    (∃ C : ℝ, ∀ ξ : ℝ, |theta1 α v₁ σ ξ| ≤ C) ↔ α * v₁ = -σ * (Real.pi / 2) := by
  refine ⟨fun ⟨C, hC⟩ ↦ by_contra fun hne ↦ ?_, fun hsolv ↦ ?_⟩
  · rcases ((tendsto_abs_theta1_atTop_of_ne hσ hne).eventually (eventually_gt_atTop C)).exists
      with ⟨ξ, hξ⟩; linarith [hC ξ]
  · rcases eventually_atTop.mp ((tendsto_theta1_atTop_of_solvability hσ hsolv).eventually
      (Metric.ball_mem_nhds (1 : ℝ) one_pos)) with ⟨R₁, hR₁⟩
    rcases eventually_atBot.mp ((tendsto_theta1_atBot α v₁ σ).eventually
      (Metric.ball_mem_nhds (1 : ℝ) one_pos)) with ⟨R₂, hR₂⟩
    have hab : min R₂ (-|R₁| - 1) ≤ max R₁ (|R₂| + 1) := (min_le_right _ _).trans
      ((by linarith [abs_nonneg R₁, abs_nonneg R₂] : -|R₁| - 1 ≤ |R₂| + 1).trans (le_max_right _ _))
    obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
      (contDiff_theta1 α v₁ σ).continuous.abs.continuousOn
    refine ⟨max 2 |theta1 α v₁ σ ξ₀|, fun ξ ↦ (le_or_gt R₁ ξ).elim
      (fun h1 ↦ (abs_le_two_of_dist_one (hR₁ ξ h1)).trans (le_max_left _ _)) fun h1 ↦
      (le_or_gt ξ R₂).elim (fun h2 ↦ (abs_le_two_of_dist_one (hR₂ ξ h2)).trans (le_max_left _ _))
        fun h2 ↦ (hmax ⟨(min_le_left _ _).trans h2.le, h1.le.trans (le_max_left _ _)⟩).trans
          (le_max_right _ _)⟩
theorem theta1_ne_zero (α v₁ σ : ℝ) : ∃ ξ : ℝ, theta1 α v₁ σ ξ ≠ 0 := by
  rcases ((tendsto_theta1_atBot α v₁ σ).eventually
    (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).exists with ⟨ξ, hξ⟩
  rw [Real.dist_eq] at hξ; exact ⟨ξ, fun h0 ↦ by rw [h0] at hξ; norm_num at hξ⟩
/-- Parity breakdown: `Θ₀ + β Θ₁ - π/2` lacks definite parity for `β ≠ 0`. -/
theorem perturbative_wall_lacks_definite_parity {α v₁ σ β : ℝ} (hσ : σ ^ 2 = 1)
    (hsolv : α * v₁ = -σ * (Real.pi / 2)) (hβ : β ≠ 0) :
    let Φ_shift : ℝ → ℝ := fun ξ ↦ dwTheta σ 0 1 ξ + β * theta1 α v₁ σ ξ - Real.pi / 2;
    (¬ ∀ ξ : ℝ, Φ_shift (-ξ) = Φ_shift ξ) ∧ (¬ ∀ ξ : ℝ, Φ_shift (-ξ) = -Φ_shift ξ) := by
  intro Φ_shift; have heven := theta1_neg_of_solvability hσ hsolv
  have hodd := dwTheta_neg_sub_pi_div_two σ 1
  have hdw_ne : dwTheta σ 0 1 1 - Real.pi / 2 ≠ 0 := fun h0 ↦ by
    rw [dwTheta_eq_gudermannian_add_pi_div_two] at h0
    have htan := congrArg Real.tan (by linarith : Real.gudermannian (σ * (1 - 0) / 1) = 0)
    rw [Real.tan_gudermannian, Real.tan_zero, Real.sinh_eq_zero] at htan
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> norm_num at htan
  refine ⟨fun h ↦ hdw_ne ?_, fun h ↦ ?_⟩
  · have h1 := h 1; dsimp [Φ_shift] at h1; rw [heven 1] at h1; linarith [hodd 1]
  · rcases theta1_ne_zero α v₁ σ with ⟨ξ, hξ⟩
    have h1 := h ξ; dsimp [Φ_shift] at h1; rw [heven ξ] at h1
    exact (mul_eq_zero.mp (by linarith [hodd ξ] : 2 * β * theta1 α v₁ σ ξ = 0)).elim
      (fun h2 ↦ hβ (by linarith)) hξ

end Papers.arxiv_2509_22241
