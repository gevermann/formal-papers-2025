module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_23343.BaseWeight
public import Papers.arxiv_2511_23343.LocalLemma
public import Papers.arxiv_2511_23343.Parameters

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.EquivFin
import Papers.arxiv_2511_23343.BaseCollar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Base Step Weight & Local Map (`arXiv:2511.23343v1`, Section 4.2)

Constructs the repaired subharmonic base weight `u₁_base` (`exists_repaired_base_weight`) and
local Section 3 approximation map `g₁` (`exists_base_local_map`) used by `BaseStep.lean` in the
Section 4.2 base step (`k = 1`) of Adi Glücksam and Leticia Pardo-Simón, *"Simply Connected
Wandering Domains of Small Order Entire Functions"* (`arXiv:2511.23343v1`), under standard Lean
axioms.

## Main declarations

* `exists_repaired_base_weight`: constructs the repaired global `EReal`-valued plurisubharmonic
  base weight `u₁_base` from `baseSmoothWeight α z - baseSmoothWeight α A_U` glued to
  `-3 * τ₁ ^ (α / 2)` inside `V₁` and punctured at `±τ₁`, overcoming the `L921` growth erratum.
* `exists_base_local_map`: applies `exists_local_lemma_map` at `k = 1` to produce the entire
  local model map `g₁` with `1 / (4 * τ₂²)` accuracy, `Real.log (τ₁)² / (8 * τ₁)` derivative
  closeness, and `exp (log (τ₂)^7) / r₁` growth.
-/

public section

namespace Papers.arxiv_2511_23343

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian Real
/-! ### 1. Repaired Subharmonic Base Weight (`exists_repaired_base_weight`) -/

/-- Repaired base subharmonic weight (`arXiv:2511.23343v1`, Section 4.2, `L921` erratum):
gluing `baseSmoothWeight α z - baseSmoothWeight α (domainOuterRadius U τ : ℂ)` with the harmonic
inner profile `C₁ * log (‖φ_U⁻¹(z)‖ / r̃)` (`C₁` scaled by `τ₁ ^ (α / 2)`) and puncturing at
`±τ₁` produces a globally plurisubharmonic `u₁_base : ℂ → EReal` satisfying `(0 : EReal) < u₁_base`
on `closure U₀ \ V₁`, `≤ -(3 / 4) * τ₁ ^ (α / 2)` on a neighborhood of `closure U₁`, and
`≤ -3 * τ₁ ^ α` on `ball (±τ₁) 4`. -/
theorem exists_repaired_base_weight {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      collarRadius τ 0 < riemannExtRadius U / 2 →
      ∃ u₁_base : ℂ → EReal,
        Complex.IsPlurisubharmonicOn u₁_base Set.univ ∧ u₁_base 0 = ⊥ ∧
        (∀ z : ℂ, z ∉ ({(0 : ℂ), -(τ 1 : ℂ), (τ 1 : ℂ)} : Set ℂ) →
          u₁_base z ≠ ⊥ ∧ u₁_base z ≠ ⊤) ∧
        (∀ z : ℂ, τ 1 / 2 ≤ ‖z‖ →
          z ∉ Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪ Metric.ball (τ 1 : ℂ) (τ 1 / 4) →
          u₁_base z = ((baseSmoothWeight α z -
            baseSmoothWeight α (domainOuterRadius U τ : ℂ) : ℝ) : EReal)) ∧
        (∀ z ∈ closure (collarDomain U τ 0) \ midCollarDomain U τ 0,
          (0 : EReal) < u₁_base z ∧ u₁_base z < ⊤) ∧
        (∀ z ∈ riemannMapExt U ''
            Metric.closedBall (0 : ℂ) ((1 + collarRadius τ 1 + gluedRTilde τ) / 2),
          u₁_base z ≤ ((-(3 / 4 : ℝ) * τ 1 ^ (α / 2) : ℝ) : EReal)) ∧
        (∀ z ∈ Metric.ball (-(τ 1 : ℂ)) 4 ∪ Metric.ball (τ 1 : ℂ) 4,
          u₁_base z ≤ ((-3 * τ 1 ^ α : ℝ) : EReal)) := by
  have hα_pos : 0 < α := hα.1
  obtain ⟨r_in, R_out, c₀, A_max, hr_in_pos, hR_gt1, hc₀_pos, hA_max_ge1, h_bnd⟩ :=
    exterior_log_norm_collar_bounds hU
  let r_glue := max (A_max + 1) (2 * R_out)
  let B_gl := 2 * (1 + r_glue ^ 2) ^ (α / 2) / Real.log 2
  let K_c := (72 / c₀) * (64 / α ^ 2) + B_gl * (8 / α) +
    ((72 / c₀) * (8 / α) + B_gl) * |Real.log (2 * r_in)| + 1
  let c_p := 3 * α ^ 2 / 2048
  let T := max (max (max 17 (2 * r_in)) (4 * r_glue))
    (max (max ((4 * (1 + A_max ^ 2) ^ (α / 2) + 1) ^ (1 / α)) ((4 * K_c + 1) ^ (4 / α)))
      (16 * Real.exp (5 / c_p)))
  refine ⟨T, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 17) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))), fun τ hτ hT hρ₀ ↦ ?_⟩
  simp only [T, max_lt_iff] at hT
  rcases hT with ⟨⟨⟨hτ1_gt17, hτ1_in_lt⟩, hτ1_gt_4rg⟩, ⟨⟨hτ1_gt_A, hτ1_gt_Kc⟩, hτ1_gt_punc⟩⟩
  have hτ1_pos : 0 < τ 1 := by linarith only [hτ1_gt17]
  have hτ1_ge1 : 1 ≤ τ 1 := by linarith only [hτ1_gt17]
  have h_ext := h_bnd α τ hτ hρ₀; let A_U := domainOuterRadius U τ
  have hA_max_le : A_U ≤ A_max := h_ext.2.2.1
  have hA_pos : 0 < A_U := by linarith [domainOuterRadius_apply U τ, Metric.diam_nonneg (s :=
    collarDomain U τ 0)]
  have h2R_le_rg : 2 * R_out ≤ r_glue := le_max_right _ _
  have hrg_gt_A : A_U < r_glue :=
    (by linarith only [hA_max_le] : A_U < A_max + 1).trans_le (le_max_left _ _)
  have hrg_pos : 0 < r_glue := hA_pos.trans hrg_gt_A
  let r_tilde := gluedRTilde τ
  have hr_tilde_lo : 1 + collarRadius τ 1 < r_tilde := by
    dsimp [r_tilde]; rw [gluedRTilde_apply]
    linarith only [collarRadius_succ_le_half hτ 0, collarRadius_pos hτ 0]
  have hr_tilde_lt2 : r_tilde < 2 := by
    dsimp [r_tilde]; rw [gluedRTilde_apply]
    linarith only [collarRadius_lt_one hτ 0, collarRadius_lt_one hτ 1]
  let C₁ := 3 * τ 1 ^ (α / 2) / Real.log (r_tilde / (1 + collarRadius τ 1))
  let C₂ := max ((3 / (2 * c₀)) * C₁) B_gl
  obtain ⟨hlog_den_pos, _, hC₂_log⟩ := glued_C₁_C₂_bounds hα hτ hr_in_pos hc₀_pos
    (by positivity : 0 ≤ B_gl) (Real.rpow_nonneg hτ1_pos.le (α / 2)) hτ1_in_lt.le rfl
  rw [← gluedRTilde_apply τ] at hlog_den_pos hC₂_log
  have hC₁_pos : 0 < C₁ :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hτ1_pos _)) hlog_den_pos
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let w_out : ℂ → ℝ := fun z ↦ baseSmoothWeight α z - baseSmoothWeight α (A_U : ℂ)
  obtain ⟨hw_c2, hw_psh, hw_lap_eq⟩ := baseSmoothWeight_psh_and_laplacian hα
    (baseSmoothWeight α (A_U : ℂ))
  let m_punc := (α ^ 2 / 4) * τ 1 ^ (α - 2)
  have hw_glue_in : ∀ ζ ∈ Metric.sphere (0 : ℂ) r_glue,
      w_out ζ < C₂ * Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖ := by
    intro ζ hζ; have hζ_norm : ‖ζ‖ = r_glue := mem_sphere_zero_iff_norm.mp hζ
    have hφ2 := (h_ext.2.2.2.2.1 ζ (by linarith only [hζ_norm, h2R_le_rg, hR_gt1])).2
    have h2_le : (2 : ℝ) ≤ ‖ζ‖ / R_out :=
      (le_div_iff₀ (by linarith only [hR_gt1])).mpr (by linarith only [hζ_norm, h2R_le_rg])
    have hlog2 := Real.log_le_log zero_lt_two (h2_le.trans hφ2)
    have hw_ub : w_out ζ < (1 + r_glue ^ 2) ^ (α / 2) := by
      dsimp [w_out]; rw [baseSmoothWeight_apply, baseSmoothWeight_apply, hζ_norm]
      have : 0 < (1 + ‖(A_U : ℂ)‖ ^ 2) ^ (α / 2) := by positivity
      linarith
    calc w_out ζ < 2 * (1 + r_glue ^ 2) ^ (α / 2) := by
          linarith only [hw_ub, show 0 < (1 + r_glue ^ 2) ^ (α / 2) by positivity]
      _ = B_gl * Real.log 2 := by dsimp [B_gl]; field_simp [(Real.log_pos one_lt_two).ne']
      _ ≤ C₂ * Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖ :=
          mul_le_mul (le_max_right _ _) hlog2 (Real.log_pos one_lt_two).le hC₂_pos.le
  have hw_glue_out : ∀ ζ ∈ Metric.sphere (0 : ℂ) (τ 1 / 2),
      C₂ * Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖ < w_out ζ := by
    intro ζ hζ; have hζ_norm : ‖ζ‖ = τ 1 / 2 := mem_sphere_zero_iff_norm.mp hζ
    have hζ_compl := (h_ext.2.2.2.2.1 ζ
      (by linarith only [hζ_norm, hτ1_gt_4rg, h2R_le_rg, hR_gt1])).1
    have hlog_ub : Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖ ≤
        Real.log (τ 1 / (2 * r_in)) := by
      refine Real.log_le_log ?_ ((h_ext.2.2.2.1 ζ hζ_compl).trans_eq (by rw [hζ_norm]; ring))
      have h := (Complex.exteriorConformalMap_bijOn_compl_closure (isJordanDomain_midCollarDomain
        hU hτ (hρ₀.trans (half_lt_self (riemannExtRadius_pos hU))))).mapsTo hζ_compl
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at h; linarith only [h]
    obtain ⟨hlog_pow, hlog_sq⟩ := log_bound_of_rpow hτ1_ge1 (show 0 < α / 4 by positivity)
    rw [show α / 4 / 2 = α / 8 by ring, show (2 : ℝ) / (α / 4) = 8 / α by ring] at hlog_pow
    rw [show (4 : ℝ) / (α / 4) ^ 2 = 64 / α ^ 2 by ring] at hlog_sq
    have hlog_le : Real.log (τ 1) ≤ (8 / α) * τ 1 ^ (α / 4) := hlog_pow.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hτ1_ge1
        (by linarith only [hα_pos])) (by positivity))
    have hsplit : τ 1 ^ (α / 4) * τ 1 ^ (α / 2) = τ 1 ^ (3 * α / 4) := by
      rw [← Real.rpow_add hτ1_pos]; congr 1; ring
    have hpow_le : τ 1 ^ (α / 4) ≤ τ 1 ^ (3 * α / 4) :=
      Real.rpow_le_rpow_of_exponent_le hτ1_ge1 (by linarith only [hα_pos])
    have h1_le : 1 ≤ τ 1 ^ (3 * α / 4) := Real.one_le_rpow hτ1_ge1 (by positivity)
    have h1 : Real.log (τ 1) ^ 2 * τ 1 ^ (α / 2) ≤ (64 / α ^ 2) * τ 1 ^ (3 * α / 4) :=
      (mul_le_mul_of_nonneg_right hlog_sq (by positivity)).trans_eq (by rw [mul_assoc, hsplit])
    have h2 : Real.log (τ 1) * τ 1 ^ (α / 2) ≤ (8 / α) * τ 1 ^ (3 * α / 4) :=
      (mul_le_mul_of_nonneg_right hlog_le (by positivity)).trans_eq (by rw [mul_assoc, hsplit])
    have h3 : Real.log (τ 1) ≤ (8 / α) * τ 1 ^ (3 * α / 4) := hlog_le.trans
      (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have hC2_ub : C₂ * Real.log (τ 1 / (2 * r_in)) ≤ K_c * τ 1 ^ (3 * α / 4) := by
      have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 72 / c₀ by positivity)
      have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (72 / c₀) * |Real.log (2 * r_in)| by
        positivity)
      have hB1 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ B_gl)
      have hB2 := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ B_gl * |Real.log (2 * r_in)|)
      have hsum := add_le_add (add_le_add h1' h2') (add_le_add hB1 hB2)
      refine hC₂_log.trans (le_trans ?_ (hsum.trans ?_))
      · exact le_of_eq (by ring)
      · have hp : 0 ≤ τ 1 ^ (3 * α / 4) := by positivity
        dsimp [K_c]; nlinarith only [hp]
    have hKc_lt : K_c * τ 1 ^ (3 * α / 4) < (1 / 4 : ℝ) * τ 1 ^ α := by
      have hpow := Real.rpow_lt_rpow (by positivity) hτ1_gt_Kc (show 0 < α / 4 by positivity)
      rw [← Real.rpow_mul (by positivity), show (4 / α) * (α / 4) = 1 by field_simp [hα_pos.ne'],
        Real.rpow_one] at hpow
      have hmul := mul_lt_mul_of_pos_right (show K_c < (1 / 4 : ℝ) * τ 1 ^ (α / 4) by linarith)
        (Real.rpow_pos_of_pos hτ1_pos (3 * α / 4))
      have hadd : τ 1 ^ (α / 4) * τ 1 ^ (3 * α / 4) = τ 1 ^ α := by
        rw [← Real.rpow_add hτ1_pos]; congr 1; ring
      linarith only [hmul, hadd, show (1 / 4 : ℝ) * τ 1 ^ (α / 4) * τ 1 ^ (3 * α / 4) =
        (1 / 4 : ℝ) * (τ 1 ^ (α / 4) * τ 1 ^ (3 * α / 4)) by ring]
    have hw_lb : (1 / 4 : ℝ) * τ 1 ^ α < w_out ζ := by
      have h12 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          hα.2.le
      have hmain : (1 / 2 : ℝ) * τ 1 ^ α ≤ baseSmoothWeight α ζ := by
        rw [baseSmoothWeight_apply]
        have hsq : (τ 1 / 2) ^ α ≤ (1 + ‖ζ‖ ^ 2) ^ (α / 2) := by
          rw [show (τ 1 / 2) ^ α = ((τ 1 / 2) ^ 2) ^ (α / 2) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring]
          exact Real.rpow_le_rpow (sq_nonneg _) (by rw [hζ_norm]; linarith) (by positivity)
        have hmul : (1 / 2 : ℝ) * τ 1 ^ α ≤ (τ 1 / 2) ^ α :=
          (mul_le_mul_of_nonneg_right h12 (by positivity)).trans_eq
            (by rw [show τ 1 / 2 = (1 / 2 : ℝ) * τ 1 by ring, Real.mul_rpow (by norm_num)
              hτ1_pos.le])
        exact hmul.trans hsq
      have hAU_le : baseSmoothWeight α (A_U : ℂ) < (1 / 4 : ℝ) * τ 1 ^ α := by
        have hpow := Real.rpow_lt_rpow (by positivity) hτ1_gt_A hα_pos
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hpow
        have hle : baseSmoothWeight α (A_U : ℂ) ≤ (1 + A_max ^ 2) ^ (α / 2) := by
          rw [baseSmoothWeight_apply, Complex.norm_real, Real.norm_of_nonneg hA_pos.le]
          exact Real.rpow_le_rpow (by positivity)
            (by nlinarith only [hA_pos, hA_max_le]) (by positivity)
        linarith only [hle, hpow]
      dsimp [w_out]; linarith only [hmain, hAU_le]
    exact ((mul_le_mul_of_nonneg_left hlog_ub hC₂_pos.le).trans hC2_ub).trans_lt
      (hKc_lt.trans hw_lb)
  have hcb_sq : ∀ a ∈ ({(-(τ 1 : ℂ)), (τ 1 : ℂ)} : Set ℂ),
      ∀ w ∈ Metric.closedBall a (τ 1 / 4), 1 + ‖w‖ ^ 2 ≤ 4 * τ 1 ^ 2 := fun a ha w hw ↦ by
    have hna : ‖a‖ = τ 1 := by rcases ha with rfl | rfl <;>
      simp [Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le]
    have hwn : ‖w‖ ≤ 5 * τ 1 / 4 :=
      (norm_le_norm_add_norm_sub' w a).trans (by linarith [hna, mem_closedBall_iff_norm.mp hw])
    nlinarith only [pow_le_pow_left₀ (norm_nonneg w) hwn 2, hτ1_gt17]
  have hw_lap : ∀ a ∈ ({(-(τ 1 : ℂ)), (τ 1 : ℂ)} : Set ℂ), ∀ z ∈ Metric.ball a (τ 1 / 4),
      m_punc ≤ Δ w_out z := fun a ha z hz ↦ by
    have hna : ‖a‖ = τ 1 := by rcases ha with rfl | rfl <;>
      simp [Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le]
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by
      have h := norm_sub_norm_le a z; rw [norm_sub_rev, hna] at h
      have hpos : 0 < ‖z‖ := by linarith [h, mem_ball_iff_norm.mp hz, hτ1_gt17]
      exact hpos.ne')
    rw [hw_lap_eq z hz_ne]; have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have h4 : (1 / 4 : ℝ) * τ 1 ^ (α - 2) ≤ (1 + ‖z‖ ^ 2) ^ (α / 2 - 1) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hpos (hcb_sq a ha z (ball_subset_closedBall hz))
        (by linarith [hα.2] : α / 2 - 1 ≤ 0)
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (τ 1) 2,
        ← Real.rpow_mul hτ1_pos.le, show ((2 : ℕ) : ℝ) * (α / 2 - 1) = α - 2 by
          push_cast; ring] at h1
      have h41 : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (α / 2 - 1) := by
        simpa [show (4 : ℝ) ^ (-1 : ℝ) = 1 / 4 by norm_num] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 4) (by linarith [hα.1] : (-1 : ℝ) ≤ α / 2 - 1)
      exact (mul_le_mul_of_nonneg_right h41 (Real.rpow_nonneg hτ1_pos.le _)).trans h1
    have hpow_sp : (1 + ‖z‖ ^ 2) ^ (α / 2 - 2) * (1 + ‖z‖ ^ 2) = (1 + ‖z‖ ^ 2) ^ (α / 2 - 1) := by
      rw [show α / 2 - 1 = (α / 2 - 2) + 1 by ring, Real.rpow_add_one hpos.ne']
    have hlin : m_punc ≤ α ^ 2 * (1 + ‖z‖ ^ 2) ^ (α / 2 - 1) := by dsimp [m_punc]; nlinarith [h4]
    calc m_punc ≤ α ^ 2 * ((1 + ‖z‖ ^ 2) ^ (α / 2 - 2) * (1 + ‖z‖ ^ 2)) := by rwa [hpow_sp]
      _ = α * (1 + ‖z‖ ^ 2) ^ (α / 2 - 2) * (α * (1 + ‖z‖ ^ 2)) := by ring
      _ ≤ α * (1 + ‖z‖ ^ 2) ^ (α / 2 - 2) * (α * ‖z‖ ^ 2 + 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hα.2]) (by positivity)
  obtain ⟨u, hu_psh, hu_bot, hu_fin, hu_out, hu_pos, hu_U1, hu_punc, hu_sub⟩ :=
    exists_glued_outer_weight hU hτ hc₀_pos hρ₀ h_ext hrg_gt_A.le
      (by linarith only [hτ1_gt_4rg, hrg_pos]) (by linarith only [hτ1_gt17]) hC₁_pos hC₂_pos
      (by positivity) (le_max_left _ _) (fun z _ ↦ hw_c2.continuous.continuousAt)
      (hw_psh.mono (subset_univ _)) hw_glue_in hw_glue_out (fun _ _ ↦ hw_c2.contDiffOn) hw_lap
  refine ⟨u, hu_psh, hu_bot, hu_fin, hu_out, hu_pos, ?_, ?_⟩
  · intro z hz
    let r_mid := (1 + collarRadius τ 1 + r_tilde) / 2
    have hr_mid_mem : r_mid ∈ Set.Ioo (0 : ℝ) r_tilde :=
      ⟨by dsimp [r_mid]; linarith [collarRadius_pos hτ 1, hr_tilde_lo],
       by dsimp [r_mid]; linarith⟩
    have h1r_pos : 0 < 1 + collarRadius τ 1 := by linarith [collarRadius_pos hτ 1]
    have hrt_pos : 0 < r_tilde := h1r_pos.trans hr_tilde_lo
    let d := r_tilde - (1 + collarRadius τ 1)
    have hd_pos : 0 < d := sub_pos.mpr hr_tilde_lo
    have hlog_mid : Real.log (r_mid / r_tilde) ≤ -(d / (2 * r_tilde)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hr_mid_mem.1 hrt_pos)
      have heq : r_mid / r_tilde - 1 = -(d / (2 * r_tilde)) := by
        dsimp [r_mid, d]; field_simp [hrt_pos.ne']; ring
      linarith
    have hlog_den : Real.log (r_tilde / (1 + collarRadius τ 1)) ≤ d / (1 + collarRadius τ 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hrt_pos h1r_pos)
      have heq : r_tilde / (1 + collarRadius τ 1) - 1 = d / (1 + collarRadius τ 1) := by
        dsimp [d]; field_simp [h1r_pos.ne']
      linarith
    have h4ratio : Real.log (r_tilde / (1 + collarRadius τ 1)) ≤
        4 * (-Real.log (r_mid / r_tilde)) := by
      have h1 : d / (1 + collarRadius τ 1) ≤ 4 * (d / (2 * r_tilde)) := by
        rw [show 4 * (d / (2 * r_tilde)) = d / (r_tilde / 2) by ring]
        exact div_le_div_of_nonneg_left hd_pos.le (by positivity)
          (by linarith only [hr_tilde_lt2, collarRadius_pos hτ 1])
      linarith only [hlog_den, h1, hlog_mid]
    have hC1_le : C₁ * Real.log (r_mid / r_tilde) ≤ -(3 / 4 : ℝ) * τ 1 ^ (α / 2) := by
      have hmul := mul_le_mul_of_nonneg_left h4ratio (show 0 ≤ C₁ by positivity)
      have heq : C₁ * Real.log (r_tilde / (1 + collarRadius τ 1)) = 3 * τ 1 ^ (α / 2) := by
        dsimp [C₁]; exact div_mul_cancel₀ _ hlog_den_pos.ne'
      linarith only [hmul, heq]
    exact (hu_sub r_mid hr_mid_mem z hz).trans (EReal.coe_le_coe_iff.mpr hC1_le)
  · intro z hz
    have hball_le : ∀ a ∈ ({(-(τ 1 : ℂ)), (τ 1 : ℂ)} : Set ℂ),
        ∀ w ∈ Metric.ball a 4, u w ≤ ((-3 * τ 1 ^ α : ℝ) : EReal) := by
      intro a ha
      have h4s : (4 : ℝ) ^ (α / 2) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [hα.2] : α / 2 ≤ 1 / 2)).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; norm_num)
      have hsSup : sSup (w_out '' Metric.closedBall a (τ 1 / 4)) ≤ 2 * τ 1 ^ α := by
        refine csSup_le ⟨w_out a, mem_image_of_mem w_out
          (mem_closedBall_self (div_nonneg hτ1_pos.le zero_le_four))⟩ ?_
        rintro _ ⟨w, hw, rfl⟩; dsimp [w_out]; rw [baseSmoothWeight_apply, baseSmoothWeight_apply]
        have hsub : 0 ≤ (1 + ‖(A_U : ℂ)‖ ^ 2) ^ (α / 2) := by positivity
        calc (1 + ‖w‖ ^ 2) ^ (α / 2) - (1 + ‖(A_U : ℂ)‖ ^ 2) ^ (α / 2)
            ≤ (1 + ‖w‖ ^ 2) ^ (α / 2) := sub_le_self _ hsub
          _ ≤ (4 * τ 1 ^ 2) ^ (α / 2) :=
              Real.rpow_le_rpow (by positivity) (hcb_sq a ha w hw) (by positivity)
          _ = (4 : ℝ) ^ (α / 2) * τ 1 ^ α := by
              rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (τ 1) 2,
                ← Real.rpow_mul hτ1_pos.le]; congr 2; push_cast; ring
          _ ≤ 2 * τ 1 ^ α := mul_le_mul_of_nonneg_right h4s (by positivity)
      have hcoeff : (3 / 16 : ℝ) * (τ 1 / 4) ^ 2 * m_punc = c_p * (2 * τ 1 ^ α) := by
        dsimp [m_punc, c_p]; rw [div_pow, ← Real.rpow_natCast (τ 1) 2]
        have hpow : (τ 1 : ℝ) ^ ((2 : ℕ) : ℝ) * (τ 1 : ℝ) ^ (α - 2) = τ 1 ^ α := by
          rw [← Real.rpow_add hτ1_pos]; congr 1; push_cast; ring
        calc 3 / 16 * ((τ 1 : ℝ) ^ ((2 : ℕ) : ℝ) / 4 ^ 2) * (α ^ 2 / 4 * (τ 1 : ℝ) ^ (α - 2))
            = (3 * α ^ 2 / 2048) * (2 * ((τ 1 : ℝ) ^ ((2 : ℕ) : ℝ) * (τ 1 : ℝ) ^ (α - 2))) := by
              ring
          _ = 3 * α ^ 2 / 2048 * (2 * τ 1 ^ α) := by rw [hpow]
      have htarg : 3 * τ 1 ^ α ≤ 4 * (2 * τ 1 ^ α) := by linarith [Real.rpow_pos_of_pos hτ1_pos α]
      simpa [neg_mul] using puncture_ball_four_le (by positivity) (by positivity) hτ1_gt17
        hτ1_gt_punc htarg (hu_punc a ha) hsSup hcoeff
    rcases hz with hz | hz
    · exact hball_le (-(τ 1 : ℂ)) (Or.inl rfl) z hz
    · exact hball_le (τ 1 : ℂ) (Or.inr rfl) z hz

/-! ### 2. Base Local Map (`exists_base_local_map`) -/

private lemma base_gk_err_bound {γ r τ₂ : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hr_gt1 : 1 < r) (hτ2_gt1 : 1 < τ₂)
    (hγ_log : 2 * Real.log (Real.log τ₂) ≤ 1 / γ)
    (hγ_up : 1 / γ ≤ 5 * Real.log (Real.log τ₂))
    (hL_ge : 4800 + 960 * Real.log (324000 * localConstD + 1) ≤ Real.log τ₂) :
    36 * localErrE1 (1 / 6) γ (τ₂ / r) / γ *
      (localErrE2 (1 / 6) γ) ^ ((1 : ℝ) / 40) ≤ 1 / (4 * τ₂ ^ 2) := by
  set L : ℝ := Real.log τ₂; have hD_pos := lt_trans zero_lt_one one_lt_localConstD
  have hL_pos := Real.log_pos hτ2_gt1; have hτ2_pos : 0 < τ₂ := by linarith
  have hL_ge4800 : 4800 ≤ L := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 324000 * localConstD + 1)]
  have hγ_pow : (1 / γ) ^ ((5 : ℝ) / 2) ≤ 125 * L ^ 3 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le ((one_le_div hγ_pos).mpr (by linarith : γ ≤ 1))
      (by norm_num : (5 : ℝ) / 2 ≤ (3 : ℕ)); rw [Real.rpow_natCast] at h1
    have hlogL := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith : L - 1 ≤ L)
    exact h1.trans ((pow_le_pow_left₀ (by positivity)
      (hγ_up.trans (by linarith only [hlogL] : 5 * Real.log L ≤ 5 * L)) 3).trans_eq (by ring))
  have hL3_le : L ^ 3 ≤ 6 * τ₂ := by
    have hsum := (Finset.single_le_sum (f := fun i : ℕ ↦ L ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (show 3 < 4 by decide))).trans
      (Real.sum_le_exp_of_nonneg hL_pos.le 4)
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial], Real.exp_log hτ2_pos] at hsum
    linarith
  have hE1_le : 36 * localErrE1 (1 / 6) γ (τ₂ / r) / γ ≤ 81000 * localConstD * τ₂ ^ 2 := by
    rw [localErrE1_apply]
    have hden : γ ^ ((3 : ℝ) / 2) * γ = γ ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hγ_pos.ne']; norm_num
    have hsqrt6 : (1 / 3 : ℝ) ≤ Real.sqrt (1 / 6) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hfrac : 36 * localConstD * τ₂ / (r * Real.sqrt (1 / 6)) ≤ 108 * localConstD * τ₂ :=
      (div_le_iff₀ (by positivity)).mpr (by
        have hr_s : (1 / 3 : ℝ) ≤ r * Real.sqrt (1 / 6) := by nlinarith only [hr_gt1, hsqrt6]
        nlinarith only [hr_s, show 0 ≤ localConstD * τ₂ by positivity])
    have hrew : 36 * (localConstD * (τ₂ / r) / (γ ^ ((3 : ℝ) / 2) * Real.sqrt (1 / 6))) / γ =
        36 * localConstD * τ₂ / (r * Real.sqrt (1 / 6)) * (1 / γ) ^ ((5 : ℝ) / 2) := by
      rw [one_div γ, Real.inv_rpow hγ_pos.le, ← hden]
      have hs : Real.sqrt (1 / 6) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hγ_pos.ne', hr_gt1.ne', (Real.rpow_pos_of_pos hγ_pos _).ne', hs]
    rw [hrew]; exact (mul_le_mul hfrac hγ_pow (by positivity) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL3_le (by positivity))
        (by positivity)).trans_eq (by ring))
  have hE2_le : (localErrE2 (1 / 6) γ) ^ ((1 : ℝ) / 40) ≤ Real.exp (-(L ^ 2 / 960)) := by
    rw [localErrE2_apply, ← Real.exp_mul]; apply Real.exp_le_exp.mpr
    have h1 : Real.exp (2 * Real.log L) = L ^ 2 := by
      rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num, Real.exp_nat_mul,
        Real.exp_log hL_pos]
    have hexp_inv : L ^ 2 / 2 ≤ Real.exp (1 / γ - 1 / 12) := by
      rw [show (1 / γ - 1 / 12 : ℝ) = -(1 / 12 : ℝ) + 1 / γ by ring, Real.exp_add, ← h1,
        div_eq_mul_inv, mul_comm (Real.exp (2 * Real.log L)) _]
      exact mul_le_mul (by linarith only [Real.add_one_le_exp (-(1 / 12 : ℝ))])
        (Real.exp_le_exp.mpr hγ_log) (Real.exp_pos _).le (Real.exp_pos _).le
    nlinarith only [hexp_inv]
  have hprod : 324000 * localConstD * τ₂ ^ 4 ≤ Real.exp (L ^ 2 / 960) := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith :
      5 + Real.log (324000 * localConstD + 1) ≤ L / 960) hL_pos.le
    have h3 := le_mul_of_one_le_left
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 324000 * localConstD + 1)) (by linarith : 1 ≤ L)
    have h4 : (324000 * localConstD + 1) * τ₂ ^ 4 =
        Real.exp (Real.log (324000 * localConstD + 1) + 4 * L) := by
      rw [Real.exp_add, Real.exp_log (by linarith), show (4 : ℝ) * L = ((4 : ℕ) : ℝ) * L by
        norm_num, Real.exp_nat_mul, Real.exp_log hτ2_pos]
    exact (by gcongr; linarith : 324000 * localConstD * τ₂ ^ 4 ≤
      (324000 * localConstD + 1) * τ₂ ^ 4).trans (h4 ▸ Real.exp_le_exp.mpr (by
        linarith [h2, h3, show L * (L / 960) = L ^ 2 / 960 by ring]))
  have hmain : 81000 * localConstD * τ₂ ^ 2 * Real.exp (-(L ^ 2 / 960)) ≤ 1 / (4 * τ₂ ^ 2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith [show 81000 * localConstD * τ₂ ^ 2 * (4 * τ₂ ^ 2) = 324000 * localConstD * τ₂ ^ 4
      by ring]
  exact (mul_le_mul hE1_le hE2_le (by rw [localErrE2_apply]; positivity)
    (by positivity)).trans hmain

private lemma base_gk_growth_bound {r τ₁ τ₂ γ : ℝ}
    (hr_gt1 : 1 < r) (hr_lt2 : r < 2) (hτ1_gt1 : 1 < τ₁) (hτ1_le : τ₁ ≤ τ₂)
    (hγ_up : 1 / γ ≤ 5 * Real.log (Real.log τ₂))
    (hL_ge : max 10 ((40 * localConstD) ^ 2) ≤ Real.log τ₂) :
    r * (τ₂ / r + τ₁ ^ (localConstD / γ * Real.exp (1 / γ))) < Real.exp (Real.log τ₂ ^ 7) := by
  set L : ℝ := Real.log τ₂; have hD_pos := lt_trans zero_lt_one one_lt_localConstD
  have hL10 := le_trans (le_max_left 10 _) hL_ge; have hL_pos : 0 < L := by linarith
  have hexp_le : Real.exp (1 / γ) ≤ L ^ 5 := by
    have h1 := Real.exp_le_exp.mpr hγ_up
    rwa [show (5 : ℝ) * Real.log L = ((5 : ℕ) : ℝ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hL_pos] at h1
  have hlogL_sqrt : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)).trans
      (by linarith : Real.sqrt L - 1 ≤ Real.sqrt L)
    have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      (conv_lhs => rw [← Real.sq_sqrt hL_pos.le]); rw [Real.log_pow]; push_cast; ring
    linarith
  have h40D := (Real.le_sqrt (by positivity) hL_pos.le).mpr (le_trans (le_max_right _ _) hL_ge)
  have hD_div : localConstD / γ ≤ L / 4 := by
    have h2 : 10 * localConstD * Real.sqrt L ≤ (Real.sqrt L / 4) * Real.sqrt L := by
      gcongr; linarith
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt hL_pos.le] at h2
    have h5D := (by nlinarith only [hD_pos, hlogL_sqrt] : 5 * localConstD * Real.log L ≤
      10 * localConstD * Real.sqrt L).trans h2
    nlinarith only [hD_pos, hγ_up, h5D, show localConstD / γ = localConstD * (1 / γ) by ring]
  have hpow_rpow :
      τ₁ ^ (localConstD / γ * Real.exp (1 / γ)) ≤ Real.exp ((1 / 4 : ℝ) * L ^ 7) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log τ₁) _]
    exact Real.exp_le_exp.mpr <| (mul_le_mul (mul_le_mul hD_div hexp_le (Real.exp_pos _).le
      (by positivity)) (Real.log_le_log (by linarith) hτ1_le) (Real.log_pos hτ1_gt1).le
      (by positivity)).trans_eq (by ring : (L / 4 * L ^ 5) * L = (1 / 4 : ℝ) * L ^ 7)
  have hterm1 : τ₂ < (1 / 2 : ℝ) * Real.exp (L ^ 7) := by
    have hp : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 2 ≤ 7)
    have hsq : L + 1 < L ^ 2 := by nlinarith only [hL10]
    have h1 : 2 * τ₂ < Real.exp (L + 1) := by
      rw [Real.exp_add, show τ₂ = Real.exp L from (Real.exp_log (by linarith)).symm]
      exact (mul_lt_mul_of_pos_left (by linarith [Real.exp_one_gt_d9])
        (Real.exp_pos L)).trans_eq' (mul_comm _ _)
    linarith [Real.exp_lt_exp.mpr (by linarith : L + 1 < L ^ 7)]
  have hterm2 :
      r * τ₁ ^ (localConstD / γ * Real.exp (1 / γ)) < (1 / 2 : ℝ) * Real.exp (L ^ 7) := by
    have hL7 : (1 / 4 : ℝ) * L ^ 7 + 2 < L ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hL10 7; linarith
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9; rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have h1 := mul_le_mul hr_lt2.le hpow_rpow (by positivity) (by positivity)
    have h2 := mul_lt_mul_of_pos_right hexp2 (Real.exp_pos ((1 / 4 : ℝ) * L ^ 7))
    rw [← Real.exp_add, add_comm 2 _] at h2; linarith [Real.exp_lt_exp.mpr hL7]
  rw [show r * (τ₂ / r + τ₁ ^ (localConstD / γ * Real.exp (1 / γ))) =
    τ₂ + r * τ₁ ^ (localConstD / γ * Real.exp (1 / γ)) by field_simp [hr_gt1.ne']]; linarith

/-- Local approximation map `g₁` (`arXiv:2511.23343v1`, Section 4.2) obtained by applying
`exists_local_lemma_map` at `k = 1` on `boundaryNet U τ 1` with `δ`-weighted target radii. -/
theorem exists_base_local_map {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) (α : ℝ) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      let r₁ := midRadius τ 1; let γ₁ := scaleGap τ 1
      ∃ g₁ : ℂ → ℂ, Differentiable ℂ g₁ ∧
        (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ boundaryNet U τ 1,
          Set.MapsTo (fun w ↦ (r₁ : ℂ) * g₁ w)
            (Metric.ball (riemannMapInv U a / (r₁ : ℂ))
              ((1 / 10 : ℝ) * δ * localConstS * γ₁))
            (Metric.ball (-(τ 1 : ℂ)) (δ ^ 2 / (4 * τ 2 ^ 2)))) ∧
        (∀ w : ℂ, ‖w‖ ≤ 1 - (1 / 6 : ℝ) * γ₁ →
          ‖(r₁ : ℂ) * g₁ w - ((r₁ : ℂ) * w + (τ 2 : ℂ))‖ ≤ 1 / (4 * τ 2 ^ 2)) ∧
        (∀ w : ℂ, ‖w‖ ≤ 1 - (1 / 6 : ℝ) * γ₁ →
          ‖deriv g₁ w - 1‖ < Real.log (τ 1) ^ 2 / (8 * τ 1)) ∧
        Complex.maxModulus g₁ (τ 1 / 3) < Real.exp (Real.log (τ 2) ^ 7) / r₁ := by
  classical
  obtain ⟨T0, hT0, hρ0⟩ := collarRadius_zero_lt_riemannExtRadius hU α
  obtain ⟨Tg, _, hgap⟩ := scaleGap_bounds α
  obtain ⟨Tnet, _, hnet⟩ := exists_threshold_boundaryNet hU α
  let L₀ : ℝ := max (max 20 (2 * Real.log (3 * localConstD + 1)))
    (max (4800 + 960 * Real.log (324000 * localConstD + 1)) ((40 * localConstD) ^ 2))
  let T : ℝ := max (max T0 (max Tg Tnet)) (max 9 (Real.exp (Real.exp L₀)))
  refine ⟨T, lt_of_lt_of_le hT0 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun τ hτ hT ↦ ?_⟩
  simp only [T, max_lt_iff] at hT
  rcases hT with ⟨⟨hT0', ⟨hTg', hTnet'⟩⟩, ⟨h9', hB'⟩⟩
  have hτ1_pos := lt_trans zero_lt_one (one_lt_tau hτ le_rfl)
  have hτ2_gt1 := one_lt_tau hτ (by omega : 1 ≤ 2); have hτ2_pos : 0 < τ 2 := by linarith
  have hτ1_le2 : τ 1 ≤ τ 2 := tau_mono hτ le_rfl (by omega)
  have hρ_lt := hρ0 τ hτ hT0'; have hρ1_pos := collarRadius_pos hτ 1
  let r₁ := midRadius τ 1; let γ₁ := scaleGap τ 1
  have hr1_gt1 : 1 < r₁ := by
    dsimp [r₁]; linarith [(midRadius_bounds hτ 1).1, collarRadius_pos hτ 2]
  have hr1_lt2 : r₁ < 2 := by
    dsimp [r₁]; linarith [(midRadius_bounds hτ 1).2, collarRadius_lt_one hτ 1]
  have hr1_pos : 0 < r₁ := by linarith
  have hr1C : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1_pos.ne'
  have hgap1 := hgap τ hτ hTg' 1; have hγ_pos : 0 < γ₁ := by linarith [hgap1.1]
  have hll1_gt : L₀ < Real.log (Real.log (τ 1)) := by
    have h1 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hB')).mpr hB'
    exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).mpr h1
  have hlogτ2_ll : L₀ < Real.log (Real.log (τ 2)) := hll1_gt.trans_le
    (Real.log_le_log (Real.log_pos (one_lt_tau hτ le_rfl))
      (Real.log_le_log hτ1_pos hτ1_le2))
  have hL_ge : L₀ < Real.log (τ 2) := by
    have h4 := Real.exp_lt_exp.mpr hlogτ2_ll; rw [Real.exp_log (Real.log_pos hτ2_gt1)] at h4
    exact lt_of_le_of_lt (by linarith only [Real.add_one_le_exp L₀]) h4
  have hlogτ1_gt20 : 20 < Real.log (τ 1) := by
    have h3 : 20 < Real.log (Real.log (τ 1)) := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt
      hll1_gt
    have h4 := Real.exp_lt_exp.mpr h3; rw [Real.exp_log (Real.log_pos (one_lt_tau hτ le_rfl))] at h4
    linarith only [Real.add_one_le_exp (20 : ℝ), h4]
  have hinv_ρ : 1 / collarRadius τ 1 = Real.log (Real.log (τ 2)) := by
    rw [collarRadius_apply, one_div_one_div]
  have hγ_le : γ₁ ≤ 1 / 4 := by
    have h20 : (20 : ℝ) ≤ 1 / collarRadius τ 1 := by
      rw [hinv_ρ]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans hlogτ2_ll.le
    rw [← one_div_one_div (collarRadius τ 1)] at h20
    linarith only [hgap1.2, (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20) h20).trans_eq'
      (one_div_one_div _)]
  let ε : ℝ := min (Real.exp (-3)) ((γ₁ / (1000 * τ 1 ^ 2)) ^ 2)
  have hε_pos : 0 < ε := lt_min (Real.exp_pos _) (sq_pos_of_pos (by positivity))
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)) :=
    ⟨hε_pos, (min_le_left _ _).trans_lt (Real.exp_lt_exp.mpr (by norm_num))⟩
  have hsqrt_le : Real.sqrt ε ≤ γ₁ / (1000 * τ 1 ^ 2) :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hlog_ε : Real.log (1 / ε) ≤ 2 / Real.sqrt ε := by
    rw [show 1 / ε = (1 / Real.sqrt ε) ^ 2 by rw [div_pow, one_pow, Real.sq_sqrt hε_pos.le],
      Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / Real.sqrt ε by positivity)
    have h2 : ((2 : ℕ) : ℝ) * Real.log (1 / Real.sqrt ε) ≤ 2 * (1 / Real.sqrt ε - 1) := by
      push_cast; linarith
    exact h2.trans (by rw [show 2 * (1 / Real.sqrt ε - 1) = 2 / Real.sqrt ε - 2 by ring]; linarith)
  have hε_mul_log : ε * Real.log (1 / ε) ≤ 2 * Real.sqrt ε := by
    have hmul : ε * (2 / Real.sqrt ε) = 2 * Real.sqrt ε := by
      rw [show ε * (2 / Real.sqrt ε) = 2 * (ε / Real.sqrt ε) by ring,
        show ε / Real.sqrt ε = Real.sqrt ε by
          rw [div_eq_iff (Real.sqrt_pos.mpr hε_pos).ne', Real.mul_self_sqrt hε_pos.le]]
    exact (mul_le_mul_of_nonneg_left hlog_ε hε_pos.le).trans_eq hmul
  have hε_small : 3 * ε * Real.log (1 / ε) < (1 / 6 : ℝ) * γ₁ := by
    calc 3 * ε * Real.log (1 / ε) = 3 * (ε * Real.log (1 / ε)) := by ring
      _ ≤ 3 * (2 * Real.sqrt ε) := mul_le_mul_of_nonneg_left hε_mul_log (by norm_num)
      _ ≤ 6 * (γ₁ / (1000 * τ 1 ^ 2)) := by linarith [hsqrt_le]
      _ < (1 / 6 : ℝ) * γ₁ := by
          have h1 : 6 / (1000 * τ 1 ^ 2) < 1 / 6 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h9']
          have h6γ : 6 * (γ₁ / (1000 * τ 1 ^ 2)) = 6 / (1000 * τ 1 ^ 2) * γ₁ := by ring
          rw [h6γ]; exact mul_lt_mul_of_pos_right h1 hγ_pos
  let e := (boundaryNet U τ 1).equivFin
  let a : Fin (boundaryNet U τ 1).card → ℂ := fun n ↦ riemannMapInv U (e.symm n).1 / (r₁ : ℂ)
  have hnet1 := (hnet τ hτ hTnet').2 1 le_rfl
  have ha_mem : ∀ n, a n ∈ Complex.openAnnulusAt 0 (1 + γ₁ - ε) (1 + γ₁ + ε) := fun n ↦ by
    obtain ⟨ζ, hζ_sph, hζ_eq⟩ := frontier_collarDomain hU hτ hρ_lt 1 ▸ hnet1.2.1 (e.symm n).2
    have hζ_norm : ‖ζ‖ = 1 + collarRadius τ 1 := mem_sphere_zero_iff_norm.mp hζ_sph
    have hinv_eq : riemannMapInv U (e.symm n).1 = ζ := by
      rw [← hζ_eq, riemannMapInv_leftInv hU (mem_ball_zero_iff.mpr (by
        rw [hζ_norm]; linarith [collarRadius_anti hτ (Nat.zero_le 1), riemannExtRadius_pos hU]))]
    have han : ‖a n‖ = 1 + γ₁ := by
      dsimp [a]; rw [hinv_eq, norm_div, hζ_norm, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le]
      dsimp [γ₁, r₁]; rw [scaleGap_apply]; ring
    rw [Complex.mem_openAnnulusAt, sub_zero, han]; exact ⟨by linarith, by linarith⟩
  have ha_disj : Pairwise fun m n ↦
      Disjoint (Metric.ball (a m) (γ₁ / 5)) (Metric.ball (a n) (γ₁ / 5)) := fun m n hmn ↦ by
    apply Metric.ball_disjoint_ball; let a₁ := (e.symm m).1; let a₂ := (e.symm n).1
    have hne : a₁ ≠ a₂ := fun heq ↦ hmn (e.symm.injective (Subtype.ext heq))
    have hC2 : (4 : ℝ) ≤ (domainLipConst U) ^ 2 := by nlinarith only [two_le_domainLipConst hU]
    have h4ρ := (by nlinarith only [mul_pos hr1_pos hρ1_pos, hC2] : 4 * r₁ * collarRadius τ 1 ≤
      (domainLipConst U) ^ 2 * r₁ * collarRadius τ 1).trans
      (hnet1.2.2.1 a₁ (e.symm m).2 a₂ (e.symm n).2 hne)
    have hγ_r1 : (γ₁ / 5 + γ₁ / 5) * r₁ ≤ 4 * r₁ * collarRadius τ 1 := by
      dsimp [γ₁]; nlinarith only [hgap1.2, hr1_pos, hρ1_pos]
    rw [dist_eq_norm, show a m - a n = (riemannMapInv U a₁ - riemannMapInv U a₂) / (r₁ : ℂ) by
      dsimp [a, a₁, a₂]; ring, norm_div, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le,
      le_div_iff₀ hr1_pos]
    exact hγ_r1.trans h4ρ
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have hcs : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact @SimplyConnectedSpace.ofContractible _ _ hcs
  have hfr_ball : frontier (Metric.ball (0 : ℂ) 1) ⊆
      Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) := fun z hz ↦ by
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
    rw [Complex.mem_openAnnulusAt, sub_zero, hz]
    exact ⟨(div_lt_one (by linarith)).mpr (by linarith), by linarith⟩
  obtain ⟨g₁, hg₁_diff, hL1, hL2a, hL2b, hL3⟩ := exists_entire_local_construction
    (κ := (1 / 6 : ℝ)) (η := γ₁) (A := τ 1 / r₁) (τ := τ 2 / r₁)
    ⟨by norm_num, by norm_num⟩ ⟨hγ_pos.le, hγ_le⟩
    ((lt_div_iff₀ hr1_pos).mpr (by linarith))
    (div_le_div_of_nonneg_right hτ1_le2 hr1_pos.le)
    isOpen_ball hsc differentiableOn_id (Set.bijOn_id _) rfl hε_mem hfr_ball hε_small
    ha_mem ha_disj
  have hγ_log : 2 * Real.log (Real.log (τ 2)) ≤ 1 / γ₁ := by
    rw [← hinv_ρ, mul_one_div, div_le_div_iff₀ hρ1_pos hγ_pos]; linarith only [hgap1.2]
  have hγ_up : 1 / γ₁ ≤ 5 * Real.log (Real.log (τ 2)) := by
    rw [← hinv_ρ, mul_one_div, div_le_div_iff₀ hγ_pos hρ1_pos]; linarith only [hgap1.1]
  have herr_bd := base_gk_err_bound hγ_pos hγ_le hr1_gt1 hτ2_gt1 hγ_log hγ_up
    (((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge.le)
  have hD_pos := lt_trans zero_lt_one one_lt_localConstD
  have hE1_nn : 0 ≤ localErrE1 (1 / 6) γ₁ (τ 2 / r₁) := by rw [localErrE1_apply]; positivity
  have hE2_pos : 0 < localErrE2 (1 / 6) γ₁ := by rw [localErrE2_apply]; positivity
  have hE2_le_pow : localErrE2 (1 / 6) γ₁ ≤ (localErrE2 (1 / 6) γ₁) ^ ((1 : ℝ) / 40) := by
    conv_lhs => rw [← Real.rpow_one (localErrE2 (1 / 6) γ₁)]
    exact Real.rpow_le_rpow_of_exponent_ge hE2_pos (by
      rw [localErrE2_apply]; exact Real.exp_le_one_iff.mpr
        (by nlinarith only [Real.exp_pos (1 / γ₁ - 1 / 12)])) (by norm_num)
  have h6r_bd : r₁ * (localErrE1 (1 / 6) γ₁ (τ 2 / r₁) / (1 / 6 : ℝ) *
      (localErrE2 (1 / 6) γ₁) ^ ((1 : ℝ) / 40)) ≤ 1 / (4 * τ 2 ^ 2) := by
    have h6r : 6 * r₁ ≤ 36 / γ₁ :=
      (le_div_iff₀ hγ_pos).mpr (by nlinarith only [hr1_lt2, hγ_le, hγ_pos, hr1_pos])
    have h1 := mul_le_mul_of_nonneg_right h6r
      (mul_nonneg hE1_nn (Real.rpow_nonneg hE2_pos.le ((1 : ℝ) / 40)))
    linarith only [herr_bd, h1, show r₁ * (localErrE1 (1 / 6) γ₁ (τ 2 / r₁) /
        (1 / 6 : ℝ) * (localErrE2 (1 / 6) γ₁) ^ ((1 : ℝ) / 40)) = 6 * r₁ * (localErrE1 (1 / 6)
        γ₁ (τ 2 / r₁) * (localErrE2 (1 / 6) γ₁) ^ ((1 : ℝ) / 40)) by ring,
      show 36 / γ₁ * (localErrE1 (1 / 6) γ₁ (τ 2 / r₁) * (localErrE2 (1 / 6) γ₁) ^
        ((1 : ℝ) / 40)) = 36 * localErrE1 (1 / 6) γ₁ (τ 2 / r₁) / γ₁ *
        (localErrE2 (1 / 6) γ₁) ^ ((1 : ℝ) / 40) by ring]
  have hr1_E_le : r₁ * (localErrE1 (1 / 6) γ₁ (τ 2 / r₁) * localErrE2 (1 / 6) γ₁) ≤
      1 / (4 * τ 2 ^ 2) := (mul_le_mul_of_nonneg_left (mul_le_mul ((le_div_iff₀
    (by norm_num)).mpr (by linarith only [hE1_nn])) hE2_le_pow hE2_pos.le (by positivity))
    hr1_pos.le).trans h6r_bd
  refine ⟨g₁, hg₁_diff, ?_, ?_, ?_, ?_⟩
  · intro δ hδ x hx w hw; let n := e ⟨x, hx⟩
    have hl1 := mem_ball_iff_norm.mp (hL1 δ hδ n (by
      simpa only [a, n, Equiv.symm_apply_apply] using hw))
    have h2D : 2 * Real.log (3 * localConstD + 1) < 1 / γ₁ := (((le_max_right _ _).trans
      (le_max_left _ _)).trans_lt hlogτ2_ll).trans_le
      ((by linarith only [Real.log_pos hτ2_gt1, one_lt_log_log_tau hτ (by omega : 1 ≤ 2)] :
        Real.log (Real.log (τ 2)) ≤ 2 * Real.log (Real.log (τ 2))).trans hγ_log)
    have hexp_ge3 : 3 ≤ 1 / localConstD * Real.exp (1 / γ₁) := by
      have hexp := Real.exp_lt_exp.mpr h2D
      rw [show 2 * Real.log (3 * localConstD + 1) = ((2 : ℕ) : ℝ) * Real.log (3 * localConstD + 1)
          by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith only [hD_pos])] at hexp
      rw [one_div_mul_eq_div, le_div_iff₀ hD_pos]; nlinarith only [hD_pos, hexp]
    have hδ_pow : δ ^ (1 / localConstD * Real.exp (1 / γ₁) - 1) ≤ δ ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2.le (by linarith only [hexp_ge3])
    rw [mem_ball_iff_norm, show (r₁ : ℂ) * g₁ w - (-(τ 1 : ℂ)) = (r₁ : ℂ) *
        (g₁ w - -((τ 1 / r₁ : ℝ) : ℂ)) by rw [Complex.ofReal_div, mul_sub, mul_neg,
        mul_div_cancel₀ _ hr1C], norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le]
    calc r₁ * ‖g₁ w - -((τ 1 / r₁ : ℝ) : ℂ)‖
        < r₁ * (localErrE1 (1 / 6) γ₁ (τ 2 / r₁) * localErrE2 (1 / 6) γ₁ *
            δ ^ (1 / localConstD * Real.exp (1 / γ₁) - 1)) := mul_lt_mul_of_pos_left hl1 hr1_pos
      _ = (r₁ * (localErrE1 (1 / 6) γ₁ (τ 2 / r₁) * localErrE2 (1 / 6) γ₁)) *
            δ ^ (1 / localConstD * Real.exp (1 / γ₁) - 1) := by ring
      _ ≤ (r₁ * (localErrE1 (1 / 6) γ₁ (τ 2 / r₁) * localErrE2 (1 / 6) γ₁)) * δ ^ 2 :=
            mul_le_mul_of_nonneg_left hδ_pow
              (mul_nonneg hr1_pos.le (mul_nonneg hE1_nn hE2_pos.le))
      _ ≤ (1 / (4 * τ 2 ^ 2)) * δ ^ 2 := mul_le_mul_of_nonneg_right hr1_E_le (sq_nonneg δ)
      _ = δ ^ 2 / (4 * τ 2 ^ 2) := by ring
  · intro w hw
    have hw_b : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have hinv : Function.invFunOn id (Metric.ball (0 : ℂ) 1) w = w :=
      (Set.bijOn_id _).injOn.leftInvOn_invFunOn hw_b
    have hl2a := hL2a w hw; rw [hinv] at hl2a
    rw [show (r₁ : ℂ) * g₁ w - ((r₁ : ℂ) * w + (τ 2 : ℂ)) =
        (r₁ : ℂ) * (g₁ w - (w + ((τ 2 / r₁ : ℝ) : ℂ))) by
        rw [Complex.ofReal_div, mul_sub, mul_add, mul_div_cancel₀ _ hr1C],
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le]
    exact (mul_le_mul_of_nonneg_left hl2a hr1_pos.le).trans h6r_bd
  · intro w hw
    have hl2b := hL2b w hw
    rw [show (deriv (id : ℂ → ℂ) 0)⁻¹ * (‖deriv (id : ℂ → ℂ) 0‖ : ℂ) = 1 by simp] at hl2b
    have hterm1 : localErrE1 (1 / 6) γ₁ (τ 2 / r₁) / ((1 / 6 : ℝ) ^ 2 * γ₁) *
        (localErrE2 (1 / 6) γ₁) ^ ((1 : ℝ) / 40) < Real.log (τ 1) ^ 2 / (16 * τ 1) := by
      have h1 : 1 / (4 * τ 2 ^ 2) < Real.log (τ 1) ^ 2 / (16 * τ 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hsq : 400 ≤ Real.log (τ 1) ^ 2 := by nlinarith only [hlogτ1_gt20]
        nlinarith only [show τ 1 < τ 2 ^ 2 by nlinarith only [hτ1_le2, hτ2_gt1, hτ1_pos],
          hsq, hτ1_pos]
      linarith only [herr_bd, h1, show localErrE1 (1 / 6) γ₁ (τ 2 / r₁) / ((1 / 6 : ℝ) ^ 2 * γ₁) *
        (localErrE2 (1 / 6) γ₁) ^ ((1 : ℝ) / 40) = 36 * localErrE1 (1 / 6) γ₁ (τ 2 / r₁) / γ₁ *
        (localErrE2 (1 / 6) γ₁) ^ ((1 : ℝ) / 40) by ring]
    have hterm2 :
        12 / ((1 / 6 : ℝ) * γ₁) * ε * Real.log (1 / ε) < Real.log (τ 1) ^ 2 / (16 * τ 1) := by
      have hle1 : 12 / ((1 / 6 : ℝ) * γ₁) * ε * Real.log (1 / ε) ≤ 144 / (1000 * τ 1 ^ 2) := by
        calc 12 / ((1 / 6 : ℝ) * γ₁) * ε * Real.log (1 / ε)
            = (72 / γ₁) * (ε * Real.log (1 / ε)) := by ring
          _ ≤ (72 / γ₁) * (2 * Real.sqrt ε) := mul_le_mul_of_nonneg_left hε_mul_log (by positivity)
          _ ≤ (72 / γ₁) * (2 * (γ₁ / (1000 * τ 1 ^ 2))) :=
              mul_le_mul_of_nonneg_left (by linarith [hsqrt_le]) (by positivity)
          _ = 144 / (1000 * τ 1 ^ 2) := by field_simp [hγ_pos.ne']; ring
      have h2 : 144 / (1000 * τ 1 ^ 2) < Real.log (τ 1) ^ 2 / (16 * τ 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hsq : 400 ≤ Real.log (τ 1) ^ 2 := by nlinarith only [hlogτ1_gt20]
        nlinarith only [hsq, h9', hτ1_pos]
      exact hle1.trans_lt h2
    have hsum : Real.log (τ 1) ^ 2 / (16 * τ 1) + Real.log (τ 1) ^ 2 / (16 * τ 1) =
        Real.log (τ 1) ^ 2 / (8 * τ 1) := by ring
    linarith only [hl2b, hterm1, hterm2, hsum]
  · have hE12_le1 : localErrE1 (1 / 6) γ₁ (τ 2 / r₁) * localErrE2 (1 / 6) γ₁ ≤ 1 := by
      have h1 : 1 / (4 * τ 2 ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith only [hτ2_gt1]) (by positivity)
      nlinarith only [hr1_E_le, h1, hr1_gt1, hE1_nn, hE2_pos]
    have h1 := (mul_le_of_le_one_left (by positivity : 0 ≤ (τ 1 / 3) ^ (localConstD / γ₁ *
      Real.exp (1 / γ₁))) hE12_le1).trans (Real.rpow_le_rpow (by positivity)
      (by linarith only [h9'] : τ 1 / 3 ≤ τ 1) (by positivity))
    have hL_bd2 : max 10 ((40 * localConstD) ^ 2) ≤ Real.log (τ 2) :=
      (max_le (le_trans (by norm_num) ((le_max_left _ _).trans (le_max_left _ _)))
        ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge.le
    have hmax_le : Complex.maxModulus g₁ (τ 1 / 3) ≤
        τ 2 / r₁ + τ 1 ^ (localConstD / γ₁ * Real.exp (1 / γ₁)) :=
      (hL3 (τ 1 / 3) (by linarith only [h9'])).trans (add_le_add le_rfl h1)
    exact (lt_div_iff₀' hr1_pos).mpr ((mul_le_mul_of_nonneg_left hmax_le hr1_pos.le).trans_lt
      (base_gk_growth_bound hr1_gt1 hr1_lt2 (one_lt_tau hτ le_rfl) hτ1_le2 hγ_up hL_bd2))


end Papers.arxiv_2511_23343
