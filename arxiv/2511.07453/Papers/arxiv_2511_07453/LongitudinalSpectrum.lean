module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2511_07453.Eigenmodes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2511_07453.LongitudinalAsymptotics

/-!
# Infinite Positive Longitudinal Spectrum

Proves existence of infinitely many positive temporal eigenvalues `λ > 0` satisfying `ω₁ > 0`,
`ω₂ > 0`, and `longitudinalEigenEq = 0` (`\eqref{Tang}`) for general interfacial resistance
(`μ̄ = 0` and `μ̄ ≠ 0`) whenever `φ̄ ϕ̄ - η̄ μ̄ > 0`.

## Main declarations

* `Papers.arxiv_2511_07453.exists_infinite_pos_longitudinalEigenvalues`: infinite positive
  longitudinal eigenvalue spectrum (`\eqref{Tang}`).

## Source correspondence

- `Paper_GUDRDT_5NOV2025.tex`, Section 3 (`\label{Omegas}`–`\label{Tang}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter Set TopologicalSpace

/-! ### 1. Local Trigonometric & Root-Finding Helpers -/

private theorem exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} {a b s : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (ha : s * f a < 0) (hb : 0 < s * f b) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have hs : s ≠ 0 := fun h ↦ by simp [h] at ha
  have hfa : f a ≠ 0 := fun h ↦ by simp [h] at ha
  have hfb : f b ≠ 0 := fun h ↦ by simp [h] at hb
  obtain ⟨x, hx, hfx⟩ : ∃ x ∈ Set.Icc a b, f x = 0 := by
    rcases lt_or_gt_of_ne hs with h | h
    · exact intermediate_value_Icc' hab.le hf ⟨by nlinarith, by nlinarith⟩
    · exact intermediate_value_Icc hab.le hf ⟨by nlinarith, by nlinarith⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ hfa (h ▸ hfx),
    lt_of_le_of_ne hx.2 fun h ↦ hfb (h.symm ▸ hfx)⟩, hfx⟩

private theorem abs_mul_le_mul {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a * b| ≤ c * d :=
  (abs_mul a b).symm ▸ mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)

private theorem abs_mul_cs_le {a c x : ℝ} (ha : |a| ≤ c) : |a * Real.cos x| ≤ c :=
  (abs_mul_le_mul ha (Real.abs_cos_le_one x)).trans_eq (mul_one _)

private theorem abs_mul_sn_le {a c x : ℝ} (ha : |a| ≤ c) : |a * Real.sin x| ≤ c :=
  (abs_mul_le_mul ha (Real.abs_sin_le_one x)).trans_eq (mul_one _)

private theorem abs_trig_sub_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h1 : ∀ z, |deriv f z| ≤ 1)
    (x y : ℝ) : |f x - f y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := 1)
    (fun z _ ↦ hf z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using h1 z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h; exact h

private theorem abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| :=
  abs_trig_sub_le (fun _ ↦ Real.differentiableAt_cos)
    (fun z ↦ by simpa [Real.deriv_cos] using Real.abs_sin_le_one z) x y

private theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| :=
  abs_trig_sub_le (fun _ ↦ Real.differentiableAt_sin)
    (fun z ↦ by simpa [Real.deriv_sin] using Real.abs_cos_le_one z) x y

private theorem sin_ge_of_mem_Icc {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2)
    (ht1 : δ ≤ t) (ht2 : t ≤ Real.pi - δ) : Real.sin δ ≤ Real.sin t := by
  rcases le_total t (Real.pi / 2) with ht | ht
  · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hδpi⟩ ⟨by linarith, ht⟩ ht1
  · rw [← Real.sin_pi_sub t]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hδpi⟩ ⟨by linarith, by linarith⟩
      (by linarith)

private theorem neg_one_pow_sq (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← mul_pow]; norm_num

private theorem abs_neg_one_pow_mul (m : ℕ) (x : ℝ) : |(-1 : ℝ) ^ m * x| = |x| := by
  simp [abs_mul]

private theorem abs_trig_lin_le (a b θ : ℝ) : |a * Real.cos θ + b * Real.sin θ| ≤ |a| + |b| :=
  (abs_add_le _ _).trans (add_le_add (abs_mul_cs_le le_rfl) (abs_mul_sn_le le_rfl))

private theorem cos_gt_half_of_sin_lt {θ : ℝ} (hs : |Real.sin θ| < 1 / 4) :
    1 / 2 < |Real.cos θ| := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 : Real.sin θ ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin θ)]
  have h3 : (1 / 2 : ℝ) ^ 2 < |Real.cos θ| ^ 2 := by rw [sq_abs]; linarith only [h1, h2]
  nlinarith only [h3, abs_nonneg (Real.cos θ)]

private theorem sq_div_ge_of_r {U C α : ℝ} (hα : 0 < α)
    (hU : 2 * (|C| + 1) / (1 / Real.sqrt α) ≤ U) : |C| + 1 ≤ U ^ 2 / α := by
  have hr : 0 < 1 / Real.sqrt α := by positivity
  have hru : 2 * (|C| + 1) ≤ (1 / Real.sqrt α) * U := by linarith only [(div_le_iff₀ hr).mp hU]
  have hsq : U ^ 2 / α = ((1 / Real.sqrt α) * U) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hα.le]; ring
  rw [hsq]; nlinarith only [hru, abs_nonneg C]

/-! ### 2. Window Analysis for Nonzero Contact Resistance (`μ̄ ≠ 0`) -/

private structure LonCtx where
  si : ScaledInterface
  (biABar biBBar x1 α C1 C2 : ℝ)
  (hx1 : 0 < x1) (hx2 : 0 < 1 - x1) (hα : 0 < α)
  hmu : si.muBar ≠ 0
  hdet : 0 < si.phiBar * si.varphiBar - si.etaBar * si.muBar

private abbrev LonCtx.x2' (c : LonCtx) : ℝ := 1 - c.x1
private abbrev LonCtx.r (c : LonCtx) : ℝ := 1 / Real.sqrt c.α
private abbrev LonCtx.q0 (c : LonCtx) : ℝ := c.si.varphiBar / c.si.muBar - c.biBBar
private abbrev LonCtx.δlo (c : LonCtx) : ℝ := (c.q0 - 1) / c.x2'
private abbrev LonCtx.δhi (c : LonCtx) : ℝ := (c.q0 + 1) / c.x2'
private abbrev LonCtx.D (c : LonCtx) : ℝ := (|c.q0| + 1) / c.x2'
private abbrev LonCtx.EA (c : LonCtx) : ℝ := (c.D * c.x2') ^ 2 + c.D + |c.biBBar| * (c.D * c.x2')
private abbrev LonCtx.EB (c : LonCtx) : ℝ := c.D * c.x2' + 2 * |c.biBBar|
private abbrev LonCtx.McF (c : LonCtx) : ℝ :=
  (c.D * c.x2' + |c.biBBar| + 1) * |c.si.phiBar| + 2 * |c.si.etaBar|
private abbrev LonCtx.csep (c : LonCtx) : ℝ := 1 / (4 * c.r * c.x1)
private abbrev LonCtx.δ0 (c : LonCtx) : ℝ := min (c.csep * c.x2') (Real.pi / 2)
private abbrev LonCtx.Mv (c : LonCtx) : ℝ :=
  |c.si.muBar| * |c.biABar| *
    ((2 / c.r + |c.biBBar|) * |c.si.phiBar| + (1 + |c.biBBar|) * |c.si.etaBar|)
private def LonCtx.U0 (c : LonCtx) : ℝ :=
  max 1 (max (|c.C2| + 1) (max (2 * (|c.C1| + 1) / c.r) ((128 * |c.biABar| + 2) / c.r)))
private def LonCtx.U1 (c : LonCtx) : ℝ :=
  max (2 * c.U0) (max (2 * c.D) (max c.EA (max (2 * c.EB)
    (max (2 * (|c.si.muBar| * c.EA + |c.si.varphiBar| * c.EB) / |c.si.muBar|)
      (max (32 * c.r * c.D * c.x1) (max (2 * c.D / c.csep) (max (5 * c.D * c.x2' / Real.pi)
        (max (512 * c.McF / (|c.si.muBar| * c.r) + 1)
          (2 * (c.si.muBar ^ 2 * |c.biBBar| + |c.si.muBar * c.si.varphiBar| * (1 + |c.biBBar|) +
            c.Mv + 1) / (c.si.muBar ^ 2 * Real.sin c.δ0))))))))))
private abbrev LonCtx.uOf (c : LonCtx) (m : ℕ) : ℝ := (m : ℝ) * Real.pi / c.x2'

private theorem LonCtx.uOf_succ (c : LonCtx) (k : ℕ) :
    c.uOf (k + 1) = c.uOf k + Real.pi / c.x2' := by dsimp only [uOf]; push_cast; ring
private theorem LonCtx.hr (c : LonCtx) : 0 < c.r := one_div_pos.mpr (Real.sqrt_pos.mpr c.hα)
private theorem LonCtx.hD (c : LonCtx) : 0 < c.D := by have := c.hx2; positivity
private theorem LonCtx.hmu_pos (c : LonCtx) : 0 < |c.si.muBar| := abs_pos.mpr c.hmu
private theorem LonCtx.hcsep (c : LonCtx) : 0 < c.csep := by
  have := c.hr; have := c.hx1; positivity
private theorem LonCtx.hδ0 (c : LonCtx) : 0 < c.δ0 := by
  have := c.hcsep; have := c.hx2; positivity
private theorem LonCtx.hsinδ0 (c : LonCtx) : 0 < Real.sin c.δ0 :=
  Real.sin_pos_of_pos_of_lt_pi c.hδ0 ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
private theorem LonCtx.hδlo (c : LonCtx) : |c.δlo| ≤ c.D := by
  rw [LonCtx.δlo, LonCtx.D, abs_div, abs_of_pos c.hx2]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by simp)) c.hx2.le
private theorem LonCtx.hδhi (c : LonCtx) : |c.δhi| ≤ c.D := by
  rw [LonCtx.δhi, LonCtx.D, abs_div, abs_of_pos c.hx2]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by simp)) c.hx2.le
private theorem LonCtx.hδlo_lt_hi (c : LonCtx) : c.δlo < c.δhi := by
  dsimp only [δlo, δhi]; have := c.hx2; gcongr; linarith
private theorem LonCtx.U0_bounds (c : LonCtx) :
    1 ≤ c.U0 ∧ |c.C2| + 1 ≤ c.U0 ∧ 2 * (|c.C1| + 1) / c.r ≤ c.U0 ∧
      (128 * |c.biABar| + 2) / c.r ≤ c.U0 := by
  rw [LonCtx.U0]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [le_max_iff, le_rfl, or_true, true_or]
private theorem LonCtx.U1_bounds (c : LonCtx) :
    2 * c.U0 ≤ c.U1 ∧ 2 * c.D ≤ c.U1 ∧ c.EA ≤ c.U1 ∧ 2 * c.EB ≤ c.U1 ∧
      2 * (|c.si.muBar| * c.EA + |c.si.varphiBar| * c.EB) / |c.si.muBar| ≤ c.U1 ∧
      32 * c.r * c.D * c.x1 ≤ c.U1 ∧ 2 * c.D / c.csep ≤ c.U1 ∧ 5 * c.D * c.x2' / Real.pi ≤ c.U1 ∧
      512 * c.McF / (|c.si.muBar| * c.r) + 1 ≤ c.U1 ∧
      2 * (c.si.muBar ^ 2 * |c.biBBar| + |c.si.muBar * c.si.varphiBar| * (1 + |c.biBBar|) +
        c.Mv + 1) / (c.si.muBar ^ 2 * Real.sin c.δ0) ≤ c.U1 := by
  rw [LonCtx.U1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [le_max_iff, le_rfl, or_true, true_or]

private theorem lonCDF1_window (c : LonCtx) {m : ℕ} {u0 : ℝ} (hu0_eq : u0 = c.uOf m)
    (hu0 : c.U1 ≤ u0) :
    (∀ δ, |δ| ≤ c.D → let u := u0 + δ / u0
      u0 / 2 ≤ u ∧ u ≤ 3 / 2 * u0 ∧
        |(-1 : ℝ) ^ m * lonA c.biBBar c.x2' u - (δ * c.x2' + c.biBBar)| ≤ 1 ∧
        |(-1 : ℝ) ^ m * lonB c.biBBar c.x2' u - 1| ≤ 1 / 2) ∧
    (c.si.muBar ^ 2 / 2 ≤
      (-1 : ℝ) ^ m * c.si.muBar * lonCDF1 c.si c.biBBar c.x2' (u0 + c.δlo / u0)) ∧
    ((-1 : ℝ) ^ m * c.si.muBar * lonCDF1 c.si c.biBBar c.x2' (u0 + c.δhi / u0) ≤
      -(c.si.muBar ^ 2 / 2)) ∧
    (∃ p ∈ Set.Ioo (u0 + c.δlo / u0) (u0 + c.δhi / u0),
      lonCDF1 c.si c.biBBar c.x2' p = 0 ∧ 1 / 2 ≤ (-1 : ℝ) ^ m * lonB c.biBBar c.x2' p) := by
  have hb := c.U1_bounds; have hU0 := c.U0_bounds.1; have hmu := c.hmu_pos
  have hu0_pos : 0 < u0 := by linarith only [hU0, hb.1, hu0]
  have hpt : ∀ δ, |δ| ≤ c.D → let u := u0 + δ / u0
      u0 / 2 ≤ u ∧ u ≤ 3 / 2 * u0 ∧
        |(-1 : ℝ) ^ m * lonA c.biBBar c.x2' u - (δ * c.x2' + c.biBBar)| ≤ 1 ∧
        |(-1 : ℝ) ^ m * lonB c.biBBar c.x2' u - 1| ≤ 1 / 2 ∧
        |(-1 : ℝ) ^ m * lonCDF1 c.si c.biBBar c.x2' u -
          (-(δ * c.x2' + c.biBBar) * c.si.muBar + c.si.varphiBar)| ≤ |c.si.muBar| / 2 :=
    fun δ hδ ↦ by
    have ha := lon_window_approx c.biBBar c.x2' c.D c.hx2 hu0_eq
      (by linarith only [hU0, hb.1, hu0]) (hb.2.1.trans hu0) hδ
    set u := u0 + δ / u0
    have hA1 : |(-1 : ℝ) ^ m * lonA c.biBBar c.x2' u - (δ * c.x2' + c.biBBar)| ≤ 1 :=
      ha.2.2.1.trans ((div_le_one hu0_pos).mpr (hb.2.2.1.trans hu0))
    have hB1 : |(-1 : ℝ) ^ m * lonB c.biBBar c.x2' u - 1| ≤ 1 / 2 := by
      refine ha.2.2.2.trans ?_; rw [div_le_div_iff₀ hu0_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hb.2.2.2.1, hu0]
    have hCDF : |(-1 : ℝ) ^ m * lonCDF1 c.si c.biBBar c.x2' u -
        (-(δ * c.x2' + c.biBBar) * c.si.muBar + c.si.varphiBar)| ≤ |c.si.muBar| / 2 := by
      rw [lonCDF1_apply,
        show (-1 : ℝ) ^ m * (-lonA c.biBBar c.x2' u * c.si.muBar +
          lonB c.biBBar c.x2' u * c.si.varphiBar) -
          (-(δ * c.x2' + c.biBBar) * c.si.muBar + c.si.varphiBar) =
          -c.si.muBar * ((-1 : ℝ) ^ m * lonA c.biBBar c.x2' u - (δ * c.x2' + c.biBBar)) +
            c.si.varphiBar * ((-1 : ℝ) ^ m * lonB c.biBBar c.x2' u - 1) by ring]
      have h1 := mul_le_mul_of_nonneg_left ha.2.2.1 hmu.le
      have h2 := mul_le_mul_of_nonneg_left ha.2.2.2 (abs_nonneg c.si.varphiBar)
      have h3 : (|c.si.muBar| * c.EA + |c.si.varphiBar| * c.EB) / u0 ≤ |c.si.muBar| / 2 := by
        rw [div_le_div_iff₀ hu0_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [(div_le_iff₀ hmu).mp (hb.2.2.2.2.1.trans hu0)]
      have h4 : |c.si.muBar| * (c.EA / u0) + |c.si.varphiBar| * (c.EB / u0) =
          (|c.si.muBar| * c.EA + |c.si.varphiBar| * c.EB) / u0 := by ring
      exact (abs_add_le _ _).trans
        (by rw [abs_mul, abs_neg, abs_mul]; linarith only [h1, h2, h3, h4])
    exact ⟨ha.1, ha.2.1, hA1, hB1, hCDF⟩
  have hlo_err := (hpt c.δlo c.hδlo).2.2.2.2; have hhi_err := (hpt c.δhi c.hδhi).2.2.2.2
  rw [show -(c.δlo * c.x2' + c.biBBar) * c.si.muBar + c.si.varphiBar = c.si.muBar by
    field_simp [c.hx2.ne', c.hmu]; ring] at hlo_err
  rw [show -(c.δhi * c.x2' + c.biBBar) * c.si.muBar + c.si.varphiBar = -c.si.muBar by
    field_simp [c.hx2.ne', c.hmu]; ring] at hhi_err
  have hhalf : |c.si.muBar| * (|c.si.muBar| / 2) = c.si.muBar ^ 2 / 2 := by
    rw [← mul_div_assoc, ← abs_mul, abs_mul_self, sq]
  have hlo_pos : c.si.muBar ^ 2 / 2 ≤ (-1 : ℝ) ^ m * c.si.muBar *
      lonCDF1 c.si c.biBBar c.x2' (u0 + c.δlo / u0) := by
    have hd : |c.si.muBar * ((-1 : ℝ) ^ m * lonCDF1 c.si c.biBBar c.x2' (u0 + c.δlo / u0) -
        c.si.muBar)| ≤ c.si.muBar ^ 2 / 2 := by
      rw [abs_mul, ← hhalf]; exact mul_le_mul_of_nonneg_left hlo_err (abs_nonneg _)
    linarith only [neg_abs_le (c.si.muBar * ((-1 : ℝ) ^ m *
      lonCDF1 c.si c.biBBar c.x2' (u0 + c.δlo / u0) - c.si.muBar)), hd]
  have hhi_neg : (-1 : ℝ) ^ m * c.si.muBar * lonCDF1 c.si c.biBBar c.x2' (u0 + c.δhi / u0) ≤
      -(c.si.muBar ^ 2 / 2) := by
    have hd : |c.si.muBar * ((-1 : ℝ) ^ m * lonCDF1 c.si c.biBBar c.x2' (u0 + c.δhi / u0) -
        -c.si.muBar)| ≤ c.si.muBar ^ 2 / 2 := by
      rw [abs_mul, ← hhalf]; exact mul_le_mul_of_nonneg_left hhi_err (abs_nonneg _)
    linarith only [le_abs_self (c.si.muBar * ((-1 : ℝ) ^ m *
      lonCDF1 c.si c.biBBar c.x2' (u0 + c.δhi / u0) - -c.si.muBar)), hd]
  have h_lt : u0 + c.δlo / u0 < u0 + c.δhi / u0 := by have := c.hδlo_lt_hi; gcongr
  have hcont := continuousOn_lonCDF1 c.si c.biBBar c.x2' (a := u0 + c.δlo / u0)
    (b := u0 + c.δhi / u0) (by linarith [(hpt c.δlo c.hδlo).1])
  have hsq : 0 < c.si.muBar ^ 2 := sq_pos_of_ne_zero c.hmu
  obtain ⟨p, hp_Ioo, hp_zero⟩ := exists_root_Ioo_of_mul_neg h_lt hcont
    (s := -((-1 : ℝ) ^ m * c.si.muBar)) (by nlinarith only [hlo_pos, hsq])
    (by nlinarith only [hhi_neg, hsq])
  have hp_B : 1 / 2 ≤ (-1 : ℝ) ^ m * lonB c.biBBar c.x2' p := by
    let δ_p := (p - u0) * u0
    have ha1 := (div_lt_iff₀ hu0_pos).mp (by linarith [hp_Ioo.1] : c.δlo / u0 < p - u0)
    have ha2 := (lt_div_iff₀ hu0_pos).mp (by linarith [hp_Ioo.2] : p - u0 < c.δhi / u0)
    have hδp : |δ_p| ≤ c.D := abs_le.mpr ⟨by linarith [(abs_le.mp c.hδlo).1],
      by linarith [(abs_le.mp c.hδhi).2]⟩
    have hp_eq : u0 + δ_p / u0 = p := by dsimp only [δ_p]; field_simp [hu0_pos.ne']; ring
    have hB1 := (hpt δ_p hδp).2.2.2.1; rw [hp_eq] at hB1; linarith [(abs_le.mp hB1).1]
  exact ⟨fun δ hδ ↦ let h := hpt δ hδ; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    hlo_pos, hhi_neg, ⟨p, hp_Ioo, hp_zero, hp_B⟩⟩

private theorem lon_window_bounds (c : LonCtx) {m : ℕ} {u0 : ℝ} (hu0_eq : u0 = c.uOf m)
    (hu0 : c.U1 ≤ u0) {δ : ℝ} (hδ : |δ| ≤ c.D) :
    let u := u0 + δ / u0
    c.U0 ≤ u ∧ u0 / 2 ≤ u ∧ c.r / 2 * u ≤ lonW1 c.α c.C1 u ∧
      64 * |c.biABar| + 1 ≤ lonW1 c.α c.C1 u ∧
      |lonCF1 c.si c.biBBar c.x2' u * f1Mode c.biABar (lonW1 c.α c.C1 u) c.x1| ≤ 2 * c.McF ∧
      |lonW1 c.α c.C1 u * c.x1 - lonW1 c.α c.C1 u0 * c.x1| ≤ 1 / 16 ∧
      |f1Mode c.biABar (lonW1 c.α c.C1 u) c.x1 - Real.cos (lonW1 c.α c.C1 u0 * c.x1)| ≤
        5 / 64 := by
  intro u
  have hU0 := c.U0_bounds; have hU1 := c.U1_bounds; have hr := c.hr; have hD := c.hD
  have hpt := (lonCDF1_window c hu0_eq hu0).1 δ hδ
  have hu_U0 : c.U0 ≤ u := by linarith only [hpt.1, hU1.1.trans hu0]
  have hu0_pos : 0 < u0 := by linarith only [hU0.1, hU1.1.trans hu0]
  have hw1_b := lonW1_bounds c.hα (hU0.1.trans hu_U0) (hU0.2.2.1.trans hu_U0)
  have hw1_u : 64 * |c.biABar| + 1 ≤ lonW1 c.α c.C1 u :=
    by linarith only [hw1_b.2.1, (div_le_iff₀ hr).mp (hU0.2.2.2.trans hu_U0)]
  have hw1_pos : 0 < lonW1 c.α c.C1 u := by linarith [abs_nonneg c.biABar]
  have hA_bnd : |lonA c.biBBar c.x2' u| ≤ c.D * c.x2' + |c.biBBar| + 1 := by
    have h1 := abs_add_le ((-1 : ℝ) ^ m * lonA c.biBBar c.x2' u - (δ * c.x2' + c.biBBar))
      (δ * c.x2' + c.biBBar)
    rw [sub_add_cancel, abs_neg_one_pow_mul] at h1
    have h2 : |δ * c.x2' + c.biBBar| ≤ c.D * c.x2' + |c.biBBar| :=
      (abs_add_le _ _).trans (add_le_add (by
        rw [abs_mul, abs_of_pos c.hx2]; exact mul_le_mul_of_nonneg_right hδ c.hx2.le) le_rfl)
    linarith only [h1, h2, hpt.2.2.1]
  have hB_bnd : |lonB c.biBBar c.x2' u| ≤ 2 := by
    have h1 := abs_add_le ((-1 : ℝ) ^ m * lonB c.biBBar c.x2' u - 1) 1
    rw [sub_add_cancel, abs_neg_one_pow_mul, abs_one] at h1; linarith only [h1, hpt.2.2.2]
  have hCF1 : |lonCF1 c.si c.biBBar c.x2' u| ≤ c.McF := by
    rw [lonCF1_apply]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_neg, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hA_bnd (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hB_bnd (abs_nonneg _)))
  have hbw : |c.biABar| / lonW1 c.α c.C1 u ≤ 1 / 64 := by rw [div_le_iff₀ hw1_pos]; linarith
  have hf1 : |f1Mode c.biABar (lonW1 c.α c.C1 u) c.x1| ≤ 2 := by
    rw [f1Mode_apply]
    have ht := abs_trig_lin_le 1 (c.biABar / lonW1 c.α c.C1 u) (lonW1 c.α c.C1 u * c.x1)
    rw [one_mul, abs_one, abs_div, abs_of_pos hw1_pos] at ht; linarith
  have hlip : |lonW1 c.α c.C1 u * c.x1 - lonW1 c.α c.C1 u0 * c.x1| ≤ 1 / 16 := by
    rw [← sub_mul, abs_mul, abs_of_pos c.hx1]
    have hu0_U0 : c.U0 ≤ u0 := by linarith only [hU0.1, hU1.1, hu0]
    have hdu : |u - u0| ≤ c.D / u0 := by
      rw [show u - u0 = δ / u0 by ring, abs_div, abs_of_pos hu0_pos]
      exact div_le_div_of_nonneg_right hδ hu0_pos.le
    have hlw := (lonW1_lip c.hα (le_min (hU0.1.trans hu_U0) (hU0.1.trans hu0_U0))
      (le_min (hU0.2.2.1.trans hu_U0) (hU0.2.2.1.trans hu0_U0))).trans
      (mul_le_mul_of_nonneg_left hdu (by positivity))
    have h1 : |lonW1 c.α c.C1 u - lonW1 c.α c.C1 u0| * c.x1 ≤ 2 * c.r * c.D * c.x1 / u0 :=
      (mul_le_mul_of_nonneg_right hlw c.hx1.le).trans_eq (by ring)
    have h2 : 2 * c.r * c.D * c.x1 ≤ u0 / 16 := by linarith only [hU1.2.2.2.2.2.1.trans hu0]
    exact h1.trans ((div_le_iff₀ hu0_pos).mpr (by linarith only [h2]))
  have hf1_cos : |f1Mode c.biABar (lonW1 c.α c.C1 u) c.x1 -
      Real.cos (lonW1 c.α c.C1 u0 * c.x1)| ≤ 5 / 64 := by
    rw [f1Mode_apply, show Real.cos (lonW1 c.α c.C1 u * c.x1) +
        c.biABar / lonW1 c.α c.C1 u * Real.sin (lonW1 c.α c.C1 u * c.x1) -
        Real.cos (lonW1 c.α c.C1 u0 * c.x1) =
      (Real.cos (lonW1 c.α c.C1 u * c.x1) - Real.cos (lonW1 c.α c.C1 u0 * c.x1)) +
        c.biABar / lonW1 c.α c.C1 u * Real.sin (lonW1 c.α c.C1 u * c.x1) by ring]
    have hsin : |c.biABar / lonW1 c.α c.C1 u * Real.sin (lonW1 c.α c.C1 u * c.x1)| ≤ 1 / 64 :=
      abs_mul_sn_le (by rw [abs_div, abs_of_pos hw1_pos]; exact hbw)
    exact (abs_add_le _ _).trans (by linarith only [(abs_cos_sub_cos_le _ _).trans hlip, hsin])
  exact ⟨hu_U0, hpt.1, hw1_b.2.1, hw1_u, (abs_mul_le_mul hCF1 hf1).trans (by linarith),
    hlip, hf1_cos⟩

private theorem lon_sin_branch (c : LonCtx) {m : ℕ} {u0 : ℝ} (hu0_eq : u0 = c.uOf m)
    (hu0 : c.U1 ≤ u0) (hsin_big : 1 / 4 ≤ |Real.sin (lonW1 c.α c.C1 u0 * c.x1)|) :
    ∃ u ∈ Set.Ioo (u0 + c.δlo / u0) (u0 + c.δhi / u0),
      lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 u = 0 := by
  have hU0 := c.U0_bounds; have hU1 := c.U1_bounds; have hr := c.hr
  have hw := lonCDF1_window c hu0_eq hu0
  have hex_lo := lon_window_bounds c hu0_eq hu0 c.hδlo
  have hex_hi := lon_window_bounds c hu0_eq hu0 c.hδhi
  let θ0 := lonW1 c.α c.C1 u0 * c.x1; let s := (-1 : ℝ) ^ m * c.si.muBar * Real.sin θ0
  have hdf_bnd : ∀ {u}, u0 / 2 ≤ u → c.r / 2 * u ≤ lonW1 c.α c.C1 u →
      64 * |c.biABar| + 1 ≤ lonW1 c.α c.C1 u → |lonW1 c.α c.C1 u * c.x1 - θ0| ≤ 1 / 16 →
      1 / 32 * (c.r / 4 * u0) ≤ -(Real.sin θ0 * (c.biABar * Real.cos (lonW1 c.α c.C1 u * c.x1) -
        lonW1 c.α c.C1 u * Real.sin (lonW1 c.α c.C1 u * c.x1))) :=
    fun {u} hu_half hw_lo hw1_u hlip ↦ by
    have h1 : |Real.sin θ0 * (Real.sin (lonW1 c.α c.C1 u * c.x1) - Real.sin θ0)| ≤
        |Real.sin θ0| * (1 / 16) :=
      (abs_mul (Real.sin θ0) _).symm ▸ mul_le_mul_of_nonneg_left
        ((abs_sin_sub_sin_le _ _).trans hlip) (abs_nonneg (Real.sin θ0))
    have hprod : 3 / 64 ≤ Real.sin θ0 * Real.sin (lonW1 c.α c.C1 u * c.x1) := by
      nlinarith only [hsin_big, h1, sq_abs (Real.sin θ0),
        neg_abs_le (Real.sin θ0 * (Real.sin (lonW1 c.α c.C1 u * c.x1) - Real.sin θ0))]
    have hbi : Real.sin θ0 * c.biABar * Real.cos (lonW1 c.α c.C1 u * c.x1) ≤
        lonW1 c.α c.C1 u / 64 := by
      have h1' := abs_mul_cs_le (x := lonW1 c.α c.C1 u * c.x1)
        (abs_mul_le_mul (Real.abs_sin_le_one θ0) (le_refl |c.biABar|))
      rw [one_mul] at h1'
      linarith only [h1', hw1_u,
        le_abs_self (Real.sin θ0 * c.biABar * Real.cos (lonW1 c.α c.C1 u * c.x1))]
    have hw_u0 : c.r / 4 * u0 ≤ lonW1 c.α c.C1 u := by nlinarith only [hw_lo, hu_half, hr]
    nlinarith only [hprod, hbi, hw_u0, hw1_u, abs_nonneg c.biABar]
  have hu0_pos : 0 < u0 := by linarith only [hU0.1, hU1.1.trans hu0]
  have hbig : |c.si.muBar| * (2 * c.McF) <
      (c.si.muBar ^ 2 / 2) * ((1 / 32) * (c.r / 4 * u0)) := by
    have h1 := (div_lt_iff₀ (mul_pos c.hmu_pos hr)).mp
      (by linarith only [hU1.2.2.2.2.2.2.2.2.1.trans hu0] :
        512 * c.McF / (|c.si.muBar| * c.r) < u0)
    have h2 : |c.si.muBar| * (512 * c.McF) < |c.si.muBar| ^ 2 * c.r * u0 :=
      by nlinarith only [c.hmu_pos, h1]
    rw [sq_abs] at h2; linarith only [h2]
  have hrem_bnd : ∀ {δ}, |lonCF1 c.si c.biBBar c.x2' (u0 + δ / u0) *
      f1Mode c.biABar (lonW1 c.α c.C1 (u0 + δ / u0)) c.x1| ≤ 2 * c.McF →
      |s * (lonCF1 c.si c.biBBar c.x2' (u0 + δ / u0) *
        f1Mode c.biABar (lonW1 c.α c.C1 (u0 + δ / u0)) c.x1)| ≤ |c.si.muBar| * (2 * c.McF) :=
    fun {δ} hCF ↦ by
    rw [show s * (lonCF1 c.si c.biBBar c.x2' (u0 + δ / u0) *
        f1Mode c.biABar (lonW1 c.α c.C1 (u0 + δ / u0)) c.x1) =
      (-1 : ℝ) ^ m * (Real.sin θ0 * (c.si.muBar * (lonCF1 c.si c.biBBar c.x2' (u0 + δ / u0) *
        f1Mode c.biABar (lonW1 c.α c.C1 (u0 + δ / u0)) c.x1))) by dsimp only [s]; ring,
      abs_neg_one_pow_mul]
    exact (abs_mul_le_mul (Real.abs_sin_le_one _)
      (abs_mul_le_mul (le_refl |c.si.muBar|) hCF)).trans_eq (one_mul _)
  have hG_split : ∀ {u}, 0 < u → s * lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 u =
      s * (lonCF1 c.si c.biBBar c.x2' u * f1Mode c.biABar (lonW1 c.α c.C1 u) c.x1) +
      ((-1 : ℝ) ^ m * c.si.muBar * lonCDF1 c.si c.biBBar c.x2' u) *
        (Real.sin θ0 * (c.biABar * Real.cos (lonW1 c.α c.C1 u * c.x1) -
          lonW1 c.α c.C1 u * Real.sin (lonW1 c.α c.C1 u * c.x1))) := fun hu_pos ↦ by
    rw [lonG_eq_lon c.si c.biABar c.biBBar c.x1 c.α c.C1 hu_pos.ne']; dsimp only [s]; ring
  have hlo_lt : u0 + c.δlo / u0 < u0 + c.δhi / u0 := by have := c.hδlo_lt_hi; gcongr
  have hru0 : 0 ≤ (1 / 32 : ℝ) * (c.r / 4 * u0) := by positivity
  have h_mul_lo : s * lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 (u0 + c.δlo / u0) < 0 := by
    rw [hG_split (by linarith only [hU0.1, hex_lo.1])]
    have h1 := (abs_le.mp (hrem_bnd hex_lo.2.2.2.2.1)).2
    have h2 := hdf_bnd hex_lo.2.1 hex_lo.2.2.1 hex_lo.2.2.2.1 hex_lo.2.2.2.2.2.1
    have hprod := mul_le_mul hw.2.1 h2 hru0 (by linarith only [hw.2.1, sq_nonneg c.si.muBar])
    linarith only [hbig, h1, hprod]
  have h_mul_hi : 0 < s * lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 (u0 + c.δhi / u0) := by
    rw [hG_split (by linarith only [hU0.1, hex_hi.1])]
    have h1 := (abs_le.mp (hrem_bnd hex_hi.2.2.2.2.1)).1
    have h2 := hdf_bnd hex_hi.2.1 hex_hi.2.2.1 hex_hi.2.2.2.1 hex_hi.2.2.2.2.2.1
    have hw' : c.si.muBar ^ 2 / 2 ≤ -((-1 : ℝ) ^ m * c.si.muBar *
        lonCDF1 c.si c.biBBar c.x2' (u0 + c.δhi / u0)) := by linarith only [hw.2.2.1]
    have hprod := mul_le_mul hw' h2 hru0 (by linarith only [hw', sq_nonneg c.si.muBar])
    linarith only [hbig, h1, hprod]
  exact exists_root_Ioo_of_mul_neg hlo_lt (continuousOn_lonG_Icc c.si c.biABar c.biBBar c.x1 c.α
    c.C1 c.hα hU0.1 hU0.2.2.1 hex_lo.1) h_mul_lo h_mul_hi

private theorem cos_neg_has_half_pi {θa θb : ℝ} (hab : θa < θb) (ha : 0 < θa)
    (hcc : Real.cos θa * Real.cos θb < 0) :
    ∃ k : ℕ, θa < ((k : ℝ) + 1 / 2) * Real.pi ∧ ((k : ℝ) + 1 / 2) * Real.pi < θb ∧
      0 < (-1 : ℝ) ^ k * Real.cos θa := by
  let k := Nat.floor (θa / Real.pi + 1 / 2); let θs := ((k : ℝ) + 1 / 2) * Real.pi
  have hk_le : (k : ℝ) ≤ θa / Real.pi + 1 / 2 := Nat.floor_le (by positivity)
  have hk_lt : θa / Real.pi + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hθa_lt : θa < θs := by
    have := mul_lt_mul_of_pos_right hk_lt Real.pi_pos; dsimp only [θs]
    linarith [div_mul_cancel₀ θa Real.pi_pos.ne']
  have hθa_ge : ((k : ℝ) - 1 / 2) * Real.pi ≤ θa := by
    have := mul_le_mul_of_nonneg_right hk_le Real.pi_pos.le
    linarith [div_mul_cancel₀ θa Real.pi_pos.ne']
  have hm2 := neg_one_pow_sq k
  have hcos_k : ∀ θ, θa ≤ θ → θ ≤ θs → 0 ≤ (-1 : ℝ) ^ k * Real.cos θ := fun θ h1 h2 ↦ by
    have hcos_eq : Real.cos θ = (-1 : ℝ) ^ k * Real.cos (θ - (k : ℝ) * Real.pi) := by
      rw [← Real.cos_add_nat_mul_pi (θ - (k : ℝ) * Real.pi) k]; ring_nf
    have hnn : 0 ≤ Real.cos (θ - (k : ℝ) * Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by dsimp only [θs] at h2; linarith⟩
    rw [hcos_eq, ← mul_assoc, hm2, one_mul]; exact hnn
  have hca_ne : Real.cos θa ≠ 0 := left_ne_zero_of_mul hcc.ne
  have hcos_a : 0 < (-1 : ℝ) ^ k * Real.cos θa := lt_of_le_of_ne (hcos_k θa le_rfl hθa_lt.le)
    fun h ↦ hca_ne ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero k (by norm_num)))
  have hθs_lt : θs < θb := by
    by_contra hle
    have hprod := mul_nonneg hcos_a.le (hcos_k θb hab.le (not_lt.mp hle))
    rw [show ((-1 : ℝ) ^ k * Real.cos θa) * ((-1 : ℝ) ^ k * Real.cos θb) =
      ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Real.cos θa * Real.cos θb) by ring, hm2, one_mul] at hprod
    linarith
  exact ⟨k, hθa_lt, hθs_lt, hcos_a⟩

private theorem lon_cos_sep {α C1 x1 u v : ℝ} (hα : 0 < α) (hx1 : 0 < x1)
    (hu1 : 1 ≤ min u v) (hur : 2 * (|C1| + 1) / (1 / Real.sqrt α) ≤ min u v)
    (hcos_u : 1 / 2 < |Real.cos (lonW1 α C1 u * x1)|)
    (hcos_v : Real.cos (lonW1 α C1 v * x1) = 0) :
    1 / (4 * (1 / Real.sqrt α) * x1) < |u - v| := by
  let r := 1 / Real.sqrt α; have hr : 0 < r := by positivity
  have hlip := lonW1_lip (C1 := C1) hα hu1 hur
  have h1 : 1 / 2 < 2 * r * x1 * |u - v| :=
    calc 1 / 2 < |Real.cos (lonW1 α C1 u * x1) - Real.cos (lonW1 α C1 v * x1)| :=
          by rw [hcos_v, sub_zero]; exact hcos_u
      _ ≤ |lonW1 α C1 u * x1 - lonW1 α C1 v * x1| := abs_cos_sub_cos_le _ _
      _ = |lonW1 α C1 u - lonW1 α C1 v| * x1 := by rw [← sub_mul, abs_mul, abs_of_pos hx1]
      _ ≤ 2 * r * x1 * |u - v| := by linarith only [mul_le_mul_of_nonneg_right hlip hx1.le]
  rw [div_lt_iff₀' (by positivity : 0 < 4 * r * x1)]; linarith only [h1]

private theorem lon_cos_opp_branch (c : LonCtx) {ma : ℕ} {ua ub pa : ℝ}
    (hua_eq : ua = c.uOf ma) (hma_pow : (-1 : ℝ) ^ ma = 1) (hub_eq : ub = ua + Real.pi / c.x2')
    (hua_U1 : c.U1 ≤ ua) (hpa_U0 : c.U0 ≤ pa) (hpa_lt : pa < ua + c.D / ua)
    (hpa_zero : lonCDF1 c.si c.biBBar c.x2' pa = 0) (hpa_B : 1 / 2 ≤ lonB c.biBBar c.x2' pa)
    (hf1_cos :
      |f1Mode c.biABar (lonW1 c.α c.C1 pa) c.x1 - Real.cos (lonW1 c.α c.C1 ua * c.x1)| ≤ 5 / 64)
    (hca_big : 1 / 2 < |Real.cos (lonW1 c.α c.C1 ua * c.x1)|)
    (hcb_big : 1 / 2 < |Real.cos (lonW1 c.α c.C1 ub * c.x1)|)
    (hcc_neg :
      Real.cos (lonW1 c.α c.C1 ua * c.x1) * Real.cos (lonW1 c.α c.C1 ub * c.x1) < 0) :
    ∃ u ∈ Set.Ioo pa ub, lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 u = 0 := by
  have hU0 := c.U0_bounds; have hU1 := c.U1_bounds; have hr := c.hr
  have hua_U0 : c.U0 ≤ ua := by linarith only [hU0.1, hU1.1, hua_U1]
  have huab : ua < ub := by rw [hub_eq]; linarith [div_pos Real.pi_pos c.hx2]
  have hwab : lonW1 c.α c.C1 ua < lonW1 c.α c.C1 ub := by
    rw [lonW1_apply, lonW1_apply]
    refine Real.sqrt_lt_sqrt
      (lonW1_bounds c.hα (hU0.1.trans hua_U0) (hU0.2.2.1.trans hua_U0)).1.le
      (?_)
    have hsq : ua ^ 2 < ub ^ 2 := by nlinarith only [hU0.1, hua_U0, huab]
    linarith only [div_lt_div_of_pos_right hsq c.hα]
  have hθa_pos : 0 < lonW1 c.α c.C1 ua * c.x1 := by
    rw [lonW1_apply]
    exact mul_pos (Real.sqrt_pos.mpr
      (lonW1_bounds c.hα (hU0.1.trans hua_U0) (hU0.2.2.1.trans hua_U0)).1) c.hx1
  obtain ⟨k, hθa_lt, hθs_lt, hcos_a_k⟩ :=
    cos_neg_has_half_pi (mul_lt_mul_of_pos_right hwab c.hx1) hθa_pos hcc_neg
  let θs := ((k : ℝ) + 1 / 2) * Real.pi
  have hcont_w : ContinuousOn (fun u ↦ lonW1 c.α c.C1 u * c.x1) (Set.Icc ua ub) := by
    simp only [lonW1_def]
    exact ((Continuous.sqrt (((continuous_pow 2).div_const c.α).add continuous_const)).mul
      continuous_const).continuousOn
  obtain ⟨v, hv_Icc, hv_eq⟩ := intermediate_value_Icc huab.le hcont_w ⟨hθa_lt.le, hθs_lt.le⟩
  dsimp only at hv_eq; have hv_U0 : c.U0 ≤ v := hua_U0.trans hv_Icc.1
  have hva_lt : ua < v :=
    lt_of_le_of_ne hv_Icc.1 fun h ↦ by subst h; linarith only [hθa_lt, hv_eq]
  have hvb_lt : v < ub :=
    lt_of_le_of_ne hv_Icc.2 fun h ↦ by subst h; linarith only [hθs_lt, hv_eq]
  have hcos_s : Real.cos θs = 0 := by
    rw [show θs = Real.pi / 2 + (k : ℝ) * Real.pi by dsimp only [θs]; ring,
      Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  have hsin_s : Real.sin θs = (-1 : ℝ) ^ k := by
    rw [show θs = Real.pi / 2 + (k : ℝ) * Real.pi by dsimp only [θs]; ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  have hva_sep : ua + c.csep < v := by
    have hsep := lon_cos_sep c.hα c.hx1 (le_min (hU0.1.trans hua_U0) (hU0.1.trans hv_U0))
      (le_min (hU0.2.2.1.trans hua_U0) (hU0.2.2.1.trans hv_U0)) hca_big
      (by rw [hv_eq]; exact hcos_s)
    rw [abs_of_neg (sub_neg.mpr hva_lt)] at hsep; linarith only [hsep]
  have hvb_sep : v < ub - c.csep := by
    have hsep := lon_cos_sep c.hα c.hx1 (le_min (hU0.1.trans (hua_U0.trans huab.le))
      (hU0.1.trans hv_U0)) (le_min (hU0.2.2.1.trans (hua_U0.trans huab.le))
      (hU0.2.2.1.trans hv_U0)) hcb_big (by rw [hv_eq]; exact hcos_s)
    rw [abs_of_pos (sub_pos.mpr hvb_lt)] at hsep; linarith only [hsep]
  have hpa_lt_v : pa < v := by
    have hD_ua : c.D / ua ≤ c.csep / 2 := by
      rw [div_le_iff₀ (by linarith only [hU0.1, hua_U0])]
      linarith only [(div_le_iff₀ c.hcsep).mp (hU1.2.2.2.2.2.2.1.trans hua_U1)]
    linarith only [hpa_lt, hva_sep, hD_ua, c.hcsep]
  have hsin_v : Real.sin c.δ0 ≤ Real.sin (v * c.x2') := by
    let tv := v * c.x2' - (ma : ℝ) * Real.pi
    have hma_pi : ua * c.x2' = (ma : ℝ) * Real.pi := by rw [hua_eq, div_mul_cancel₀ _ c.hx2.ne']
    have hmb_pi : ub * c.x2' = (ma : ℝ) * Real.pi + Real.pi := by
      rw [hub_eq, add_mul, hma_pi, div_mul_cancel₀ _ c.hx2.ne']
    rw [show v * c.x2' = tv + (ma : ℝ) * Real.pi by dsimp only [tv]; ring,
      Real.sin_add_nat_mul_pi, hma_pow, one_mul]
    exact sin_ge_of_mem_Icc c.hδ0.le (min_le_right _ _)
      ((min_le_left _ _).trans (by
        dsimp only [tv]; linarith only [mul_lt_mul_of_pos_right hva_sep c.hx2, hma_pi]))
      ((by dsimp only [tv]; linarith only [mul_lt_mul_of_pos_right hvb_sep c.hx2, hmb_pi] :
        tv ≤ Real.pi - c.csep * c.x2').trans (sub_le_sub_left (min_le_left _ _) _))
  have hGa_neg :
      ((-1 : ℝ) ^ k * c.si.muBar) * lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 pa < 0 := by
    have hk_ca : 1 / 2 < (-1 : ℝ) ^ k * Real.cos (lonW1 c.α c.C1 ua * c.x1) := by
      rwa [← abs_of_pos hcos_a_k, abs_neg_one_pow_mul]
    have h1 : |(-1 : ℝ) ^ k * (f1Mode c.biABar (lonW1 c.α c.C1 pa) c.x1 -
        Real.cos (lonW1 c.α c.C1 ua * c.x1))| ≤ 5 / 64 := by rwa [abs_neg_one_pow_mul]
    have hk_fa : 1 / 4 < (-1 : ℝ) ^ k * f1Mode c.biABar (lonW1 c.α c.C1 pa) c.x1 := by
      linarith only [hk_ca, h1, neg_abs_le ((-1 : ℝ) ^ k *
        (f1Mode c.biABar (lonW1 c.α c.C1 pa) c.x1 - Real.cos (lonW1 c.α c.C1 ua * c.x1)))]
    rw [mul_assoc, lonG_at_lonCDF1_zero c.si c.biABar c.biBBar c.x1 c.α c.C1
      (by linarith only [hU0.1, hpa_U0]) hpa_zero]
    have hmul := mul_pos (mul_pos (by linarith only [hpa_B] : 0 < lonB c.biBBar c.x2' pa)
      c.hdet) (by linarith only [hk_fa] :
        0 < (-1 : ℝ) ^ k * f1Mode c.biABar (lonW1 c.α c.C1 pa) c.x1)
    rw [show (-1 : ℝ) ^ k * (-lonB c.biBBar (1 - c.x1) pa *
        (c.si.phiBar * c.si.varphiBar - c.si.etaBar * c.si.muBar) *
        f1Mode c.biABar (lonW1 c.α c.C1 pa) c.x1) =
      -(lonB c.biBBar (1 - c.x1) pa * (c.si.phiBar * c.si.varphiBar - c.si.etaBar * c.si.muBar) *
        ((-1 : ℝ) ^ k * f1Mode c.biABar (lonW1 c.α c.C1 pa) c.x1)) by ring]
    exact neg_neg_of_pos hmul
  have hGv_pos :
      0 < ((-1 : ℝ) ^ k * c.si.muBar) * lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 v := by
    have hv_pos : 0 < v := by linarith only [hU0.1, hv_U0]
    have hwv := lonW1_bounds c.hα (hU0.1.trans hv_U0) (hU0.2.2.1.trans hv_U0)
    have hwv_1 : 1 ≤ lonW1 c.α c.C1 v :=
      by linarith only [hwv.2.1, (div_le_iff₀ hr).mp (hU0.2.2.2.trans hv_U0), abs_nonneg c.biABar]
    have hlonB_v : |lonB c.biBBar c.x2' v| ≤ 1 + |c.biBBar| := by
      have ht := abs_trig_lin_le 1 (-(c.biBBar / v)) (v * c.x2')
      have hbv := div_le_self (abs_nonneg c.biBBar) (hU0.1.trans hv_U0)
      rw [one_mul, abs_one, abs_neg, abs_div, abs_of_pos hv_pos,
        show Real.cos (v * c.x2') + -(c.biBBar / v) * Real.sin (v * c.x2') =
          lonB c.biBBar c.x2' v by rw [lonB_apply]; ring] at ht
      exact ht.trans (add_le_add le_rfl hbv)
    have hlonA_v : v * Real.sin c.δ0 - |c.biBBar| ≤ lonA c.biBBar c.x2' v := by
      have h2 := abs_mul_cs_le (le_refl |c.biBBar|) (x := v * c.x2')
      rw [lonA_apply]
      linarith only [mul_le_mul_of_nonneg_left hsin_v hv_pos.le, h2,
        neg_abs_le (c.biBBar * Real.cos (v * c.x2'))]
    have hU1v := (div_le_iff₀ (mul_pos (sq_pos_of_ne_zero c.hmu) c.hsinδ0)).mp
      (hU1.2.2.2.2.2.2.2.2.2.trans (hua_U1.trans hva_lt.le))
    have hcdf_v : c.si.muBar * lonCDF1 c.si c.biBBar c.x2' v ≤
        -(1 / 2 * c.si.muBar ^ 2 * Real.sin c.δ0 * v) := by
      have h1 : -c.si.muBar ^ 2 * lonA c.biBBar c.x2' v ≤
          -(c.si.muBar ^ 2 * Real.sin c.δ0 * v) + c.si.muBar ^ 2 * |c.biBBar| :=
        (mul_le_mul_of_nonpos_left hlonA_v (neg_nonpos.mpr (sq_nonneg c.si.muBar))).trans_eq
          (by ring)
      have h2 : c.si.muBar * c.si.varphiBar * lonB c.biBBar c.x2' v ≤
          |c.si.muBar * c.si.varphiBar| * (1 + |c.biBBar|) :=
        (le_abs_self _).trans ((abs_mul (c.si.muBar * c.si.varphiBar)
          (lonB c.biBBar c.x2' v)).symm ▸ mul_le_mul_of_nonneg_left hlonB_v (abs_nonneg _))
      have hmv : 0 ≤ c.Mv := by positivity
      have hU1v' : 2 * (c.si.muBar ^ 2 * |c.biBBar| +
          |c.si.muBar * c.si.varphiBar| * (1 + |c.biBBar|) + c.Mv + 1) ≤
          c.si.muBar ^ 2 * Real.sin c.δ0 * v := hU1v.trans_eq (by ring)
      have h3 : 2 * c.si.muBar ^ 2 * |c.biBBar| +
          2 * (|c.si.muBar * c.si.varphiBar| * (1 + |c.biBBar|)) ≤
          c.si.muBar ^ 2 * Real.sin c.δ0 * v := by nlinarith only [hU1v', hmv]
      have h4a : 2 * (c.si.muBar * lonCDF1 c.si c.biBBar c.x2' v) ≤
          -2 * (c.si.muBar ^ 2 * Real.sin c.δ0 * v) +
            (2 * c.si.muBar ^ 2 * |c.biBBar| +
              2 * (|c.si.muBar * c.si.varphiBar| * (1 + |c.biBBar|))) :=
        (mul_le_mul_of_nonneg_left ((show c.si.muBar * lonCDF1 c.si c.biBBar c.x2' v =
          -c.si.muBar ^ 2 * lonA c.biBBar c.x2' v +
            c.si.muBar * c.si.varphiBar * lonB c.biBBar c.x2' v by
              rw [lonCDF1_apply]; ring) ▸ add_le_add h1 h2)
          zero_le_two).trans_eq (by ring)
      calc c.si.muBar * lonCDF1 c.si c.biBBar c.x2' v
          = (2 * (c.si.muBar * lonCDF1 c.si c.biBBar c.x2' v)) / 2 := by ring
        _ ≤ (-(c.si.muBar ^ 2 * Real.sin c.δ0 * v)) / 2 :=
            div_le_div_of_nonneg_right (by linarith only [h4a, h3]) zero_le_two
        _ = -(1 / 2 * c.si.muBar ^ 2 * Real.sin c.δ0 * v) := by ring
    have hrem_v : |(-1 : ℝ) ^ k * c.si.muBar * (lonCF1 c.si c.biBBar c.x2' v *
        f1Mode c.biABar (lonW1 c.α c.C1 v) c.x1)| ≤ c.Mv := by
      have hlonA_hi : |lonA c.biBBar c.x2' v| ≤ v + |c.biBBar| := by
        have ht := abs_trig_lin_le c.biBBar v (v * c.x2')
        rw [abs_of_pos hv_pos] at ht
        rw [lonA_apply]; simpa [add_comm] using ht
      have hcf1 : |lonCF1 c.si c.biBBar c.x2' v| ≤
          (v + |c.biBBar|) * |c.si.phiBar| + (1 + |c.biBBar|) * |c.si.etaBar| := by
        rw [lonCF1_apply]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_neg, abs_mul]; gcongr)
      have hw_pos : 0 < lonW1 c.α c.C1 v := by linarith only [hwv_1]
      have hf1_v : |f1Mode c.biABar (lonW1 c.α c.C1 v) c.x1| =
          |c.biABar| / lonW1 c.α c.C1 v := by
        rw [f1Mode_apply, hv_eq, hcos_s, hsin_s, zero_add, abs_mul, abs_div, abs_of_pos hw_pos]
        simp
      have hvw : v / lonW1 c.α c.C1 v ≤ 2 / c.r := by
        rw [div_le_div_iff₀ hw_pos hr]; linarith only [hwv.2.1]
      have hb_le := div_le_self (abs_nonneg c.biBBar) hwv_1
      have h1b_le := div_le_self (by positivity : 0 ≤ 1 + |c.biBBar|) hwv_1
      have hdiv : |lonCF1 c.si c.biBBar c.x2' v| / lonW1 c.α c.C1 v ≤
          (2 / c.r + |c.biBBar|) * |c.si.phiBar| + (1 + |c.biBBar|) * |c.si.etaBar| :=
        calc |lonCF1 c.si c.biBBar c.x2' v| / lonW1 c.α c.C1 v
            ≤ ((v + |c.biBBar|) * |c.si.phiBar| +
                (1 + |c.biBBar|) * |c.si.etaBar|) / lonW1 c.α c.C1 v :=
              div_le_div_of_nonneg_right hcf1 hw_pos.le
          _ = (v / lonW1 c.α c.C1 v + |c.biBBar| / lonW1 c.α c.C1 v) * |c.si.phiBar| +
                ((1 + |c.biBBar|) / lonW1 c.α c.C1 v) * |c.si.etaBar| := by ring
          _ ≤ (2 / c.r + |c.biBBar|) * |c.si.phiBar| + (1 + |c.biBBar|) * |c.si.etaBar| := by
              gcongr
      rw [mul_assoc, abs_neg_one_pow_mul, abs_mul, abs_mul, hf1_v,
        show |c.si.muBar| * (|lonCF1 c.si c.biBBar c.x2' v| * (|c.biABar| / lonW1 c.α c.C1 v)) =
          |c.si.muBar| * |c.biABar| * (|lonCF1 c.si c.biBBar c.x2' v| / lonW1 c.α c.C1 v) by ring]
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hmain_v : 1 / 2 * c.si.muBar ^ 2 * Real.sin c.δ0 * v ≤
        ((-1 : ℝ) ^ k * c.si.muBar) * (lonCDF1 c.si c.biBBar c.x2' v *
          (c.biABar * Real.cos (lonW1 c.α c.C1 v * c.x1) -
            lonW1 c.α c.C1 v * Real.sin (lonW1 c.α c.C1 v * c.x1))) := by
      have hsin_nn : 0 ≤ 1 / 2 * c.si.muBar ^ 2 * Real.sin c.δ0 * v :=
        mul_nonneg (by have := c.hsinδ0; positivity) hv_pos.le
      rw [hv_eq, hcos_s, hsin_s, mul_zero, zero_sub,
        show ((-1 : ℝ) ^ k * c.si.muBar) * (lonCDF1 c.si c.biBBar c.x2' v *
            -(lonW1 c.α c.C1 v * (-1 : ℝ) ^ k)) =
          (-(c.si.muBar * lonCDF1 c.si c.biBBar c.x2' v)) * lonW1 c.α c.C1 v *
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) by ring, neg_one_pow_sq, mul_one]
      exact (mul_one _).symm.trans_le (mul_le_mul (by linarith only [hcdf_v]) hwv_1 zero_le_one
        (by linarith only [hcdf_v, hsin_nn]))
    have heq : ((-1 : ℝ) ^ k * c.si.muBar) * lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 v =
        (-1 : ℝ) ^ k * c.si.muBar * (lonCF1 c.si c.biBBar c.x2' v *
          f1Mode c.biABar (lonW1 c.α c.C1 v) c.x1) +
        ((-1 : ℝ) ^ k * c.si.muBar) * (lonCDF1 c.si c.biBBar c.x2' v *
          (c.biABar * Real.cos (lonW1 c.α c.C1 v * c.x1) -
            lonW1 c.α c.C1 v * Real.sin (lonW1 c.α c.C1 v * c.x1))) := by
      rw [lonG_eq_lon c.si c.biABar c.biBBar c.x1 c.α c.C1 hv_pos.ne']; ring
    linarith only [heq, hmain_v, hrem_v, hU1v, show 0 ≤ c.si.muBar ^ 2 * |c.biBBar| by positivity,
      show 0 ≤ |c.si.muBar * c.si.varphiBar| * (1 + |c.biBBar|) by positivity,
      neg_abs_le ((-1 : ℝ) ^ k * c.si.muBar *
        (lonCF1 c.si c.biBBar c.x2' v * f1Mode c.biABar (lonW1 c.α c.C1 v) c.x1))]
  obtain ⟨u, hu_Ioo, hu_G⟩ := exists_root_Ioo_of_mul_neg hpa_lt_v (continuousOn_lonG_Icc c.si
    c.biABar c.biBBar c.x1 c.α c.C1 c.hα hU0.1 hU0.2.2.1 hpa_U0) hGa_neg hGv_pos
  exact ⟨u, ⟨hu_Ioo.1, hu_Ioo.2.trans hvb_lt⟩, hu_G⟩

private theorem lon_cos_same_branch (c : LonCtx) {ua ub pa pb : ℝ}
    (hpa_U0 : c.U0 ≤ pa) (hpb_U0 : c.U0 ≤ pb) (hpab : pa < pb)
    (hpa_zero : lonCDF1 c.si c.biBBar c.x2' pa = 0)
    (hpb_zero : lonCDF1 c.si c.biBBar c.x2' pb = 0)
    (hpa_B : 1 / 2 ≤ lonB c.biBBar c.x2' pa) (hpb_B : lonB c.biBBar c.x2' pb ≤ -(1 / 2))
    (hfa :
      |f1Mode c.biABar (lonW1 c.α c.C1 pa) c.x1 - Real.cos (lonW1 c.α c.C1 ua * c.x1)| ≤ 5 / 64)
    (hfb :
      |f1Mode c.biABar (lonW1 c.α c.C1 pb) c.x1 - Real.cos (lonW1 c.α c.C1 ub * c.x1)| ≤ 5 / 64)
    (hca_big : 1 / 2 < |Real.cos (lonW1 c.α c.C1 ua * c.x1)|)
    (hcb_big : 1 / 2 < |Real.cos (lonW1 c.α c.C1 ub * c.x1)|)
    (hcc_pos :
      0 < Real.cos (lonW1 c.α c.C1 ua * c.x1) * Real.cos (lonW1 c.α c.C1 ub * c.x1)) :
    ∃ u ∈ Set.Ioo pa pb, lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 u = 0 := by
  have hU0 := c.U0_bounds
  have hpa_pos : 0 < pa := by linarith only [hU0.1, hpa_U0]
  have hpb_pos : 0 < pb := by linarith only [hU0.1, hpb_U0]
  have hcb_ne : Real.cos (lonW1 c.α c.C1 ub * c.x1) ≠ 0 := abs_pos.mp (by linarith only [hcb_big])
  have hfa_pos := f1Mode_mul_trig_pos hca_big hfa; have hfb_pos := f1Mode_mul_trig_pos hcb_big hfb
  have hfa_pb :
      0 < Real.cos (lonW1 c.α c.C1 ua * c.x1) * f1Mode c.biABar (lonW1 c.α c.C1 pb) c.x1 :=
    (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hcb_ne)).mp (by
      rw [show Real.cos (lonW1 c.α c.C1 ub * c.x1) ^ 2 *
          (Real.cos (lonW1 c.α c.C1 ua * c.x1) * f1Mode c.biABar (lonW1 c.α c.C1 pb) c.x1) =
        (Real.cos (lonW1 c.α c.C1 ua * c.x1) * Real.cos (lonW1 c.α c.C1 ub * c.x1)) *
          (Real.cos (lonW1 c.α c.C1 ub * c.x1) *
            f1Mode c.biABar (lonW1 c.α c.C1 pb) c.x1) by ring]
      exact mul_pos hcc_pos hfb_pos)
  have hGa_neg : (Real.cos (lonW1 c.α c.C1 ua * c.x1) * c.si.muBar) *
      lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 pa < 0 := by
    rw [mul_assoc, lonG_at_lonCDF1_zero c.si c.biABar c.biBBar c.x1 c.α c.C1 hpa_pos hpa_zero]
    nlinarith only [mul_pos (by linarith only [hpa_B] : 0 < lonB c.biBBar c.x2' pa) c.hdet,
      hfa_pos]
  have hGb_pos : 0 < (Real.cos (lonW1 c.α c.C1 ua * c.x1) * c.si.muBar) *
      lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 pb := by
    rw [mul_assoc, lonG_at_lonCDF1_zero c.si c.biABar c.biBBar c.x1 c.α c.C1 hpb_pos hpb_zero]
    nlinarith only [mul_neg_of_neg_of_pos (by linarith only [hpb_B] :
      lonB c.biBBar c.x2' pb < 0) c.hdet, hfa_pb]
  exact exists_root_Ioo_of_mul_neg hpab (continuousOn_lonG_Icc c.si c.biABar c.biBBar c.x1 c.α
    c.C1 c.hα hU0.1 hU0.2.2.1 hpa_U0) hGa_neg hGb_pos

private theorem exists_infinite_pos_longitudinalEigenvalues_mu_ne_zero
    (d : DimlessCoefficients) (sp : ShiftedCoefficients) (si : ScaledInterface)
    (eps1 eps2 : ℝ) (hmu : si.muBar ≠ 0)
    (hdet : 0 < si.phiBar * si.varphiBar - si.etaBar * si.muBar) :
    Set.Infinite {lam : ℝ | 0 < lam ∧ 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2 ∧
      0 < lam ^ 2 + sp.psi2 - eps2 ^ 2 ∧
      let w1 := omega1 d sp lam eps1; let w2 := omega2 sp lam eps2
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0} := by
  let c : LonCtx := ⟨si, sp.biABar, sp.biBBar, d.x1Bar, d.alphaBar,
    (eps2 ^ 2 - sp.psi2 + sp.psi1) / d.alphaBar - eps1 ^ 2, eps2 ^ 2 - sp.psi2,
    d.x1Bar_pos, sub_pos.mpr d.x1Bar_lt_one, d.alphaBar_pos, hmu, hdet⟩
  have hU0 := c.U0_bounds; have hU1 := c.U1_bounds
  have hU0_c2 : |c.C2| + 1 ≤ c.U0 ^ 2 := by nlinarith only [hU0.1, hU0.2.1, abs_nonneg c.C2]
  have hU0_c1 : |c.C1| + 1 ≤ c.U0 ^ 2 / c.α := sq_div_ge_of_r c.hα hU0.2.2.1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (c.U1 * c.x2' / (2 * Real.pi))
  have hN0_U1 : c.U1 < 2 * (N0 : ℝ) * Real.pi / c.x2' := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hN0
    rw [lt_div_iff₀ c.hx2]; linarith only [h1]
  have hk_U1 : ∀ k : ℕ, 2 * N0 ≤ k → c.U1 ≤ c.uOf k := fun k hk ↦ by
    have : (2 * N0 : ℝ) ≤ k := by exact_mod_cast hk
    have := c.hx2.le; exact hN0_U1.le.trans (by dsimp only [LonCtx.uOf]; gcongr)
  have hD_pi : ∀ u0 : ℝ, c.U1 ≤ u0 → c.D / u0 < Real.pi / (4 * c.x2') := fun u0 hu0 ↦ by
    have h1 : c.D / u0 ≤ Real.pi / (5 * c.x2') := by
      rw [div_le_iff₀ (by linarith only [hU0.1, hU1.1, hu0])]
      have h2 := (div_le_iff₀ Real.pi_pos).mp (hU1.2.2.2.2.2.2.2.1.trans hu0)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by have := c.hx2; positivity : (0 : ℝ) < 5 * c.x2')]
      linarith only [h2]
    exact h1.trans_lt (by have := c.hx2; gcongr; norm_num)
  have hwin_sub : ∀ {u0 δ : ℝ}, c.U1 ≤ u0 → |δ| ≤ c.D →
      u0 - c.D / u0 ≤ u0 + δ / u0 ∧ u0 + δ / u0 ≤ u0 + c.D / u0 := fun {u0 δ} hu0 hδ ↦ by
    have : 0 < u0 := by linarith only [hU0.1, hU1.1, hu0]
    rw [sub_eq_add_neg, ← neg_div]
    exact ⟨by gcongr; exact (abs_le.mp hδ).1, by gcongr; exact (abs_le.mp hδ).2⟩
  have hpi4 : Real.pi / (4 * c.x2') = (Real.pi / c.x2') / 4 := by field_simp [c.hx2.ne']
  have hpi_x2 : 0 < Real.pi / c.x2' := div_pos Real.pi_pos c.hx2
  have hex : ∀ n : ℕ, ∃ u ∈ Set.Ioo (c.uOf (2 * (n + N0)) - c.D / c.uOf (2 * (n + N0)))
      (c.uOf (2 * (n + N0) + 1) + c.D / c.uOf (2 * (n + N0) + 1)),
      lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 u = 0 := fun n ↦ by
    let ma := 2 * (n + N0); let mb := 2 * (n + N0) + 1
    let ua := c.uOf ma; let ub := c.uOf mb
    have hua_U1 := hk_U1 ma (by omega); have hub_U1 := hk_U1 mb (by omega)
    have hua_pos : 0 < ua := by linarith only [hU0.1, hU1.1, hua_U1]
    have hub_pos : 0 < ub := by linarith only [hU0.1, hU1.1, hub_U1]
    have hub_ua : ub = ua + Real.pi / c.x2' := c.uOf_succ ma
    have hDua := hD_pi ua hua_U1; have hDub := hD_pi ub hub_U1
    have hsin_step : ∀ {m : ℕ} (hm : c.U1 ≤ c.uOf m),
        1 / 4 ≤ |Real.sin (lonW1 c.α c.C1 (c.uOf m) * c.x1)| →
        ∃ u ∈ Set.Ioo (c.uOf m - c.D / c.uOf m) (c.uOf m + c.D / c.uOf m),
          lonG c.si c.biABar c.biBBar c.x1 c.α c.C1 u = 0 := fun hm hsa ↦ by
      obtain ⟨u, hu_Ioo, hu_G⟩ := lon_sin_branch c rfl hm hsa
      exact ⟨u, ⟨lt_of_le_of_lt (hwin_sub hm c.hδlo).1 hu_Ioo.1,
        lt_of_lt_of_le hu_Ioo.2 (hwin_sub hm c.hδhi).2⟩, hu_G⟩
    by_cases hsa : 1 / 4 ≤ |Real.sin (lonW1 c.α c.C1 ua * c.x1)|
    · obtain ⟨u, hu_Ioo, hu_G⟩ := hsin_step hua_U1 hsa
      change u ∈ Set.Ioo (ua - c.D / ua) (ua + c.D / ua) at hu_Ioo
      refine ⟨u, ⟨hu_Ioo.1, ?_⟩, hu_G⟩; change u < ub + c.D / ub
      linarith only [hu_Ioo.2, hub_ua, hDua, div_nonneg c.hD.le hub_pos.le, hpi4, hpi_x2]
    · by_cases hsb : 1 / 4 ≤ |Real.sin (lonW1 c.α c.C1 ub * c.x1)|
      · obtain ⟨u, hu_Ioo, hu_G⟩ := hsin_step hub_U1 hsb
        change u ∈ Set.Ioo (ub - c.D / ub) (ub + c.D / ub) at hu_Ioo
        refine ⟨u, ⟨?_, hu_Ioo.2⟩, hu_G⟩; change ua - c.D / ua < u
        linarith only [hu_Ioo.1, hub_ua, hDub, div_nonneg c.hD.le hua_pos.le, hpi4, hpi_x2]
      · push Not at hsa hsb
        obtain ⟨pa, hpa_Ioo, hpa_zero, hpa_B⟩ := (lonCDF1_window c rfl hua_U1).2.2.2
        obtain ⟨pb, hpb_Ioo, hpb_zero, hpb_B⟩ := (lonCDF1_window c rfl hub_U1).2.2.2
        have hma_pow : (-1 : ℝ) ^ ma = 1 := by simp [ma, pow_mul]
        have hmb_pow : (-1 : ℝ) ^ mb = -1 := by simp [mb, pow_add, pow_mul]
        have hpa_B' : 1 / 2 ≤ lonB c.biBBar c.x2' pa := by rwa [hma_pow, one_mul] at hpa_B
        have hpb_B' : lonB c.biBBar c.x2' pb ≤ -(1 / 2) := by
          rw [hmb_pow] at hpb_B; linarith only [hpb_B]
        have hδp : ∀ {u0 p : ℝ}, c.U1 ≤ u0 → u0 + c.δlo / u0 < p → p < u0 + c.δhi / u0 →
            |(p - u0) * u0| ≤ c.D := fun {u0 p} hu0 h1 h2 ↦ by
          have hu0_pos : 0 < u0 := by linarith only [hU0.1, hU1.1, hu0]
          have ha1 := (div_lt_iff₀ hu0_pos).mp (by linarith only [h1] : c.δlo / u0 < p - u0)
          have ha2 := (lt_div_iff₀ hu0_pos).mp (by linarith only [h2] : p - u0 < c.δhi / u0)
          exact abs_le.mpr ⟨by linarith only [ha1, (abs_le.mp c.hδlo).1],
            by linarith only [ha2, (abs_le.mp c.hδhi).2]⟩
        have hpa_ex := lon_window_bounds c rfl hua_U1 (hδp hua_U1 hpa_Ioo.1 hpa_Ioo.2)
        rw [show ua + (pa - ua) * ua / ua = pa by field_simp [hua_pos.ne']; ring] at hpa_ex
        have hpb_ex := lon_window_bounds c rfl hub_U1 (hδp hub_U1 hpb_Ioo.1 hpb_Ioo.2)
        rw [show ub + (pb - ub) * ub / ub = pb by field_simp [hub_pos.ne']; ring] at hpb_ex
        have hca_big := cos_gt_half_of_sin_lt hsa; have hcb_big := cos_gt_half_of_sin_lt hsb
        have hpa_lt_uaD : pa < ua + c.D / ua :=
          lt_of_lt_of_le hpa_Ioo.2 (hwin_sub hua_U1 c.hδhi).2
        have huaD_lt_pa : ua - c.D / ua < pa :=
          lt_of_le_of_lt (hwin_sub hua_U1 c.hδlo).1 hpa_Ioo.1
        have hpb_lt_ubD : pb < ub + c.D / ub :=
          lt_of_lt_of_le hpb_Ioo.2 (hwin_sub hub_U1 c.hδhi).2
        have hubD_lt_pb : ub - c.D / ub < pb :=
          lt_of_le_of_lt (hwin_sub hub_U1 c.hδlo).1 hpb_Ioo.1
        have hca_ne : Real.cos (lonW1 c.α c.C1 ua * c.x1) ≠ 0 :=
          abs_pos.mp (by linarith only [hca_big])
        have hcb_ne : Real.cos (lonW1 c.α c.C1 ub * c.x1) ≠ 0 :=
          abs_pos.mp (by linarith only [hcb_big])
        rcases lt_or_gt_of_ne (mul_ne_zero hca_ne hcb_ne) with hcc_neg | hcc_pos
        · obtain ⟨u, hu_Ioo, hu_G⟩ := lon_cos_opp_branch c rfl hma_pow hub_ua hua_U1
            hpa_ex.1 hpa_lt_uaD hpa_zero hpa_B' hpa_ex.2.2.2.2.2.2 hca_big hcb_big hcc_neg
          refine ⟨u, ⟨huaD_lt_pa.trans hu_Ioo.1, ?_⟩, hu_G⟩
          change u < ub + c.D / ub; linarith only [hu_Ioo.2, div_nonneg c.hD.le hub_pos.le]
        · have hpab : pa < pb := by
            linarith only [hpa_lt_uaD, hubD_lt_pb, hub_ua, hDua, hDub, hpi4, hpi_x2]
          obtain ⟨u, hu_Ioo, hu_G⟩ := lon_cos_same_branch c hpa_ex.1 hpb_ex.1 hpab hpa_zero
            hpb_zero hpa_B' hpb_B' hpa_ex.2.2.2.2.2.2 hpb_ex.2.2.2.2.2.2 hca_big hcb_big hcc_pos
          exact ⟨u, ⟨huaD_lt_pa.trans hu_Ioo.1, hu_Ioo.2.trans hpb_lt_ubD⟩, hu_G⟩
  choose u hu_Ioo hu_G using hex
  refine infinite_of_lon_roots d sp si eps1 eps2 c.U0 hU0.1 hU0_c2 hU0_c1 u (fun n ↦ ?_)
    (fun n ↦ ?_) hu_G
  · have hua_U1 := hk_U1 (2 * (n + N0)) (by omega)
    have hua_pos : 0 < c.uOf (2 * (n + N0)) := by linarith only [hU0.1, hU1.1, hua_U1]
    have hD_ua : c.D / c.uOf (2 * (n + N0)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hua_pos]; linarith only [hU1.2.1.trans hua_U1]
    linarith only [hU0.1, hU1.1, hua_U1, hD_ua, (hu_Ioo n).1]
  · have hD_ub := hD_pi (c.uOf (2 * (n + N0) + 1)) (hk_U1 _ (by omega))
    have hD_ua1 := hD_pi (c.uOf (2 * (n + 1 + N0))) (hk_U1 _ (by omega))
    have hgap : c.uOf (2 * (n + 1 + N0)) - c.uOf (2 * (n + N0) + 1) = Real.pi / c.x2' := by
      rw [show 2 * (n + 1 + N0) = (2 * (n + N0) + 1) + 1 by omega, c.uOf_succ]; ring
    linarith only [hD_ub, hD_ua1, (hu_Ioo n).2, (hu_Ioo (n + 1)).1, hgap, hpi4, hpi_x2]

/-- Existence of infinitely many positive temporal eigenvalues `λ > 0` satisfying `ω₁ > 0`,
`ω₂ > 0`, and `longitudinalEigenEq = 0` (`\eqref{Tang}`) whenever `φ̄ ϕ̄ - η̄ μ̄ > 0`. -/
theorem exists_infinite_pos_longitudinalEigenvalues
    (d : DimlessCoefficients) (sp : ShiftedCoefficients) (si : ScaledInterface)
    (eps1 eps2 : ℝ) (hdet : 0 < si.phiBar * si.varphiBar - si.etaBar * si.muBar) :
    Set.Infinite {lam : ℝ | 0 < lam ∧ 0 < (lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2 ∧
      0 < lam ^ 2 + sp.psi2 - eps2 ^ 2 ∧
      let w1 := omega1 d sp lam eps1; let w2 := omega2 sp lam eps2
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0} := by
  by_cases hmu : si.muBar = 0
  · exact exists_infinite_pos_longitudinalEigenvalues_mu_zero d sp si eps1 eps2 hmu hdet
  · exact exists_infinite_pos_longitudinalEigenvalues_mu_ne_zero d sp si eps1 eps2 hmu hdet

end Papers.arxiv_2511_07453
