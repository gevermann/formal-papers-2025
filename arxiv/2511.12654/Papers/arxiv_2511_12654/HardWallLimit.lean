module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.HardWallEdgeAsymp

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hard-Wall Edge Scaling Limit Theorem

This module completes Step B ($E_3$ tail estimate) and proves the main hard-wall edge scaling
limit theorem (`hard_wall_limit_core` and `hard_wall_limit_distribution`, corresponding to
Theorem `hard wall limit distribution` in Offer Kopelevitch, *The Ginibre Ensemble Conditioned on
an Overcrowding Event*, `arXiv:2511.12654`, Section 4, `GinibreOvercrowdingRMTA2.tex`, lines
740–901).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology Interval

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Change of Variables and Step B Completion ($E_3$) -/

private lemma detSumExpectation_outer_eq_scaledEdge {N k : ℕ} (hN : 0 < N) {R c : ℝ}
    (hR : 0 < R) (hc : 1 - R ^ 2 < c) (J : Finset (Fin N)) {f : (Fin k → ℂ) → ℂ} :
    detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R J)
        (fun lam ↦ f (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ)))) =
      detSumExpectation MeasureTheory.volume (scaledEdgeKernel N R c J) f := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < R ^ 2 - 1 + c := by linarith
  let α : ℝ := edgeRescale N R c
  have hα_pos : 0 < α := by dsimp [α]; rw [edgeRescale_def]; positivity
  have hs_pos : 0 < edgeSlope R c := edgeSlope_pos hR hc
  have hα_mul_s : α * edgeSlope R c = (N : ℝ) := by
    dsimp [α]; rw [edgeRescale_def, edgeSlope_def]; field_simp [hR.ne', hden_pos.ne']
  let T₁ : ℂ ≃ᵃⁱ[ℝ] ℂ := AffineIsometryEquiv.vaddConst ℝ (R : ℂ)
  let T₁_pi : (Fin k → ℂ) ≃ᵐ (Fin k → ℂ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ T₁.toHomeomorph.toMeasurableEquiv
  have hmp_shift : MeasurePreserving T₁_pi volume volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ T₁.measurePreserving
  let φ : (Fin k → ℂ) ≃ᵐ (Fin k → ℂ) :=
    (Homeomorph.smulOfNeZero α⁻¹ (inv_ne_zero hα_pos.ne')).toMeasurableEquiv
  have hfinrank : Module.finrank ℝ (Fin k → ℂ) = 2 * k := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Complex.finrank_real_complex, smul_eq_mul, mul_comm]
  have hmp_scale : MeasurePreserving φ volume ((ENNReal.ofReal ((α ^ 2) ^ k)) • volume) := by
    refine ⟨φ.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply φ.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : φ ⁻¹' s = α • s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hα_pos.ne',
        φ, Homeomorph.toMeasurableEquiv_coe, Homeomorph.smulOfNeZero_apply]
    rw [hpre, MeasureTheory.Measure.addHaar_smul volume α s, hfinrank,
      abs_of_pos (pow_pos hα_pos _), pow_mul]
  let G : (Fin k → ℂ) → ℂ := fun lam ↦
    f (fun a ↦ (α : ℂ) * (lam a - (R : ℂ))) *
      detCorrelation (ginibreOuterSubsetKernel N R J) lam
  have hstep1 : (∫ lam : Fin k → ℂ, G lam) = ∫ y : Fin k → ℂ, G (fun a ↦ y a + (R : ℂ)) :=
    (hmp_shift.integral_comp' G).symm
  have hstep2_sm :
      ((α ^ 2) ^ k : ℝ) • (∫ y : Fin k → ℂ, G (fun a ↦ y a + (R : ℂ))) =
        ∫ x : Fin k → ℂ, G (fun a ↦ φ x a + (R : ℂ)) := by
    have h1 : ((α ^ 2) ^ k : ℝ) • (∫ y : Fin k → ℂ, G (fun a ↦ y a + (R : ℂ))) =
        ∫ y : Fin k → ℂ, G (fun a ↦ y a + (R : ℂ)) ∂
          ((ENNReal.ofReal ((α ^ 2) ^ k)) • volume) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    rw [h1, hmp_scale.integral_comp' (fun y : Fin k → ℂ ↦ G (fun a ↦ y a + (R : ℂ)))]
  have hzoom : ∀ z : ℂ, (α⁻¹ : ℂ) * z + (R : ℂ) = yZoom N R ((edgeSlope R c : ℂ) * z) := by
    intro z
    have h1 : α⁻¹ = edgeSlope R c / (N : ℝ) := by rw [← hα_mul_s]; field_simp [hα_pos.ne']
    rw [yZoom_def, ← Complex.ofReal_inv, h1, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have hdet_eq : ∀ x : Fin k → ℂ,
      ((α ^ 2 : ℝ)⁻¹ ^ k : ℂ) *
        detCorrelation (ginibreOuterSubsetKernel N R J) (fun a ↦ φ x a + (R : ℂ)) =
        detCorrelation (scaledEdgeKernel N R c J) x := by
    intro x
    have hφ_eq : ∀ a : Fin k, φ x a + (R : ℂ) = yZoom N R ((edgeSlope R c : ℂ) * x a) := fun a ↦ by
      change α⁻¹ • x a + (R : ℂ) = _
      rw [Complex.real_smul, Complex.ofReal_inv, hzoom]
    have hα_s_inv : (α ^ 2 : ℝ)⁻¹ = edgeSlope R c ^ 2 * ((N : ℝ) ^ 2)⁻¹ := by
      have h1 : α⁻¹ = edgeSlope R c / (N : ℝ) := by rw [← hα_mul_s]; field_simp [hα_pos.ne']
      rw [← inv_pow, h1]; ring
    let M_res := detKernelMatrix (rescaledYKernel N R J) (fun a ↦ (edgeSlope R c : ℂ) * x a)
    have hmat :
        detKernelMatrix (ginibreOuterSubsetKernel N R J) (fun a ↦ φ x a + (R : ℂ)) =
        ((N : ℂ) ^ 2) • M_res := by
      ext a b
      simp only [detKernelMatrix_apply, Matrix.smul_apply, smul_eq_mul, M_res,
        rescaledYKernel_def, hφ_eq]
      rw [mul_inv_cancel_left₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne'))]
    have hgauged :
        detCorrelation (gaugedYKernel N R J) (fun a ↦ (edgeSlope R c : ℂ) * x a) =
        detCorrelation (rescaledYKernel N R J) (fun a ↦ (edgeSlope R c : ℂ) * x a) := by
      have hker_eq : gaugedYKernel N R J = fun z w ↦
          hardWallGaugeFactor R z * rescaledYKernel N R J z w * (hardWallGaugeFactor R w)⁻¹ := by
        ext z w; exact gaugedYKernel_def N R J z w
      rw [hker_eq]
      exact detCorrelation_conj_gauge (hardWallGaugeFactor R) (rescaledYKernel N R J)
        (fun a ↦ (edgeSlope R c : ℂ) * x a) fun a ↦ hardWallGaugeFactor_ne_zero R _
    have hmat_scaled : detKernelMatrix (scaledEdgeKernel N R c J) x =
        ((edgeSlope R c ^ 2 : ℝ) : ℂ) •
          detKernelMatrix (gaugedYKernel N R J) (fun a ↦ (edgeSlope R c : ℂ) * x a) := by
      ext a b; simp [detKernelMatrix_apply, scaledEdgeKernel_def]
    rw [detCorrelation_def (scaledEdgeKernel N R c J) x, hmat_scaled, Matrix.det_smul,
      Fintype.card_fin, ← detCorrelation_def (gaugedYKernel N R J), hgauged,
      detCorrelation_def (rescaledYKernel N R J),
      detCorrelation_def (ginibreOuterSubsetKernel N R J), hmat, Matrix.det_smul,
      Fintype.card_fin]
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [hα_s_inv, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, ← mul_assoc, ← mul_pow, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hN_ne), mul_one]
  have hcongr_rhs :
      (((α ^ 2) ^ k : ℝ)⁻¹ : ℂ) * (∫ x : Fin k → ℂ, G (fun a ↦ φ x a + (R : ℂ))) =
        ∫ x : Fin k → ℂ, f x * detCorrelation (scaledEdgeKernel N R c J) x := by
    rw [← integral_const_mul]
    congr 1; ext x
    have hfx : f (fun a ↦ (α : ℂ) * (φ x a + (R : ℂ) - (R : ℂ))) = f x := by
      congr 1; ext a
      change (α : ℂ) * (α⁻¹ • x a + (R : ℂ) - (R : ℂ)) = x a
      rw [add_sub_cancel_right, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hα_pos.ne', Complex.ofReal_one, one_mul]
    dsimp [G]
    rw [hfx, ← mul_assoc, mul_comm ((((α ^ 2) ^ k : ℝ)⁻¹ : ℂ)) (f x), mul_assoc,
      show (((α ^ 2) ^ k : ℝ)⁻¹ : ℂ) = ((α ^ 2 : ℝ)⁻¹ ^ k : ℂ) by push_cast; rw [inv_pow],
      hdet_eq x]
  rw [detSumExpectation_def, detSumExpectation_def, ← MeasureTheory.volume_pi]
  change (∫ lam : Fin k → ℂ, G lam) = _
  rw [hstep1, ← hcongr_rhs, ← hstep2_sm, Complex.real_smul, Complex.ofReal_pow,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα_pos.ne'))), one_mul]

private lemma edge_E3_bound {R B : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (_hB : 0 ≤ B) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ {z w : ℂ},
      0 < z.re → 0 < w.re → ‖z‖ ≤ B → ‖w‖ ≤ B →
      let n_hi := Nat.floor ((N : ℝ) * R ^ 2 + Real.sqrt (N : ℝ) * Real.log (N : ℝ))
      n_hi + 1 ≤ N ∧
      ‖∑ n ∈ Finset.Ico (n_hi + 1) N, edgeSummand N n R z w‖ ≤
        C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  obtain ⟨C_lo, hC_lo, A_lo, hA_lo, hlo⟩ :=
    incomplete_gamma_lower_asymp (by positivity : (0 : ℝ) < R ^ 2 / 2)
      (by nlinarith : R ^ 2 / 2 < 1)
  let C : ℝ := 2 * Real.exp (2 * B / R) / Real.pi
  refine ⟨C, by positivity, ?_⟩
  let η : ℝ := (1 - R ^ 2) / 4
  have hη : 0 < η := by
    have : 0 < 1 - R ^ 2 := by nlinarith
    positivity
  filter_upwards [eventually_ge_atTop 16,
    eventually_ge_atTop (Nat.ceil ((A_lo + 4 * C_lo) / R ^ 2) + 1),
    eventually_ge_atTop (Nat.ceil (4 / η) + 1),
    eventually_le_log (4 * C_lo + 4), eventually_log_div_sqrt_le hη] with
      N hN16 hNA hNη hlog hratio
  intro z w hz hw hzB hwB n_hi
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_ge4 : 4 ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hN16)
  have hlog_ge4 : 4 ≤ Real.log (N : ℝ) := by linarith
  have h1_le_sq : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog_ge4]
  let δ : ℝ := Real.sqrt (N : ℝ) * Real.log (N : ℝ)
  have hδ_ge16 : 16 ≤ δ := by dsimp [δ]; nlinarith only [hsqrtN_ge4, hlog_ge4]
  have hδ_eq : δ = (N : ℝ) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
    rw [eq_comm, mul_div_assoc', div_eq_iff hsqrtN_pos.ne']
    dsimp [δ]; rw [mul_right_comm, Real.mul_self_sqrt hN_pos.le]
  have hδ_le_ηN : δ ≤ η * (N : ℝ) := by
    rw [hδ_eq, mul_comm η (N : ℝ)]; exact mul_le_mul_of_nonneg_left hratio hN_pos.le
  have h4_le_ηN : 4 ≤ η * (N : ℝ) := by
    have h1 : 4 / η ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / η) ≤ N))
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at h2
  let x : ℝ := (N : ℝ) * R ^ 2
  have hx_ge : A_lo + 4 * C_lo ≤ x := by
    have h1 : (A_lo + 4 * C_lo) / R ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil ((A_lo + 4 * C_lo) / R ^ 2) ≤ N))
    exact (div_le_iff₀ (sq_pos_of_pos hR0)).mp h1
  let n_plus : ℕ := n_hi + 1
  have hn_hi_le : (n_hi : ℝ) ≤ x + δ := by dsimp [n_hi, x]; exact Nat.floor_le (by positivity)
  have hn_plus_gt : x + δ < (n_plus : ℝ) := by
    dsimp [n_plus, n_hi, x]; push_cast; exact Nat.lt_floor_add_one _
  have hn_plus1_le_N : n_plus + 1 ≤ N := by
    exact_mod_cast (by dsimp [n_plus, x, η] at hn_hi_le hδ_le_ηN h4_le_ηN ⊢; push_cast; linarith :
      ((n_plus + 1 : ℕ) : ℝ) ≤ (N : ℝ))
  refine ⟨by dsimp [n_plus] at hn_plus1_le_N; omega, ?_⟩
  let a : ℝ := (n_plus : ℝ) + 1
  let lam : ℝ := x / a
  have ha_ge : A_lo ≤ a := by dsimp [a]; linarith
  have ha_4C : 4 * C_lo ≤ a := by dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith [hA_lo.trans ha_ge]
  have hx_pos : 0 < x := by positivity
  have hlam_gt0 : 0 < lam := by positivity
  have hlam_lt1 : lam < 1 := (div_lt_one ha_pos).mpr (by dsimp [a]; linarith)
  have ha_le_N : a ≤ (N : ℝ) := by dsimp [a]; exact_mod_cast hn_plus1_le_N
  have hlam_ge : R ^ 2 / 2 ≤ lam := by
    calc R ^ 2 / 2 ≤ R ^ 2 := by linarith [sq_pos_of_pos hR0]
      _ = x / (N : ℝ) := by dsimp [x]; field_simp [hN_pos.ne']
      _ ≤ x / a := div_le_div_of_nonneg_left hx_pos.le ha_pos ha_le_N
  have hsqrt_a_le : Real.sqrt a ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt ha_le_N
  have hax : δ ≤ a - x := by dsimp [a]; linarith
  have hlam_sub : 1 - lam = (a - x) / a := by dsimp [lam]; field_simp [ha_pos.ne']
  have hprod : 1 ≤ (1 - lam) * Real.sqrt a := by
    rw [hlam_sub, div_mul_eq_mul_div, one_le_div ha_pos]
    calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha_pos.le).symm
      _ ≤ Real.sqrt a * Real.sqrt (N : ℝ) := by gcongr
      _ ≤ Real.sqrt a * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 4)) := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ Real.sqrt a * (a - x) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg a)
          calc Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 4) = δ / 4 := by dsimp [δ]; ring
            _ ≤ δ := by linarith [hδ_ge16]
            _ ≤ a - x := hax
      _ = (a - x) * Real.sqrt a := mul_comm _ _
  have hQ_lo := hlo ha_ge ⟨hlam_gt0, hlam_lt1⟩ hlam_ge hprod
  rw [show lam * a = x from div_mul_cancel₀ x ha_pos.ne'] at hQ_lo
  have hsub_log : (Real.log (N : ℝ)) ^ 2 / 2 ≤ a * (lam - 1 - Real.log lam) := by
    have h1 := sub_one_sub_log_ge_half_sq hlam_gt0 hlam_lt1.le
    have h2 : a * ((1 - lam) ^ 2 / 2) = (a - x) ^ 2 / (2 * a) := by
      rw [hlam_sub, div_pow]; field_simp [ha_pos.ne']
    have hδ_sq : δ ^ 2 ≤ (a - x) ^ 2 := by gcongr
    calc (Real.log (N : ℝ)) ^ 2 / 2
        = δ ^ 2 / (2 * (N : ℝ)) := by
          dsimp [δ]; rw [mul_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
      _ ≤ (a - x) ^ 2 / (2 * a) := div_le_div₀ (by positivity) hδ_sq (by positivity) (by linarith)
      _ = a * ((1 - lam) ^ 2 / 2) := h2.symm
      _ ≤ a * (lam - 1 - Real.log lam) := mul_le_mul_of_nonneg_left h1 ha_pos.le
  have hQ_nplus_ge : 1 / 2 ≤ Real.regularizedUpperGamma ((n_plus + 1 : ℕ) : ℝ) x := by
    let M_lo : ℝ := Real.exp (-a * (lam - 1 - Real.log lam)) /
      (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)
    have hM_le : M_lo ≤ 1 / 4 := by
      have hsqrt_2pi : 2 ≤ Real.sqrt (2 * Real.pi) :=
        Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
      have hexp_le : Real.exp (-a * (lam - 1 - Real.log lam)) ≤ 1 / 2 := by
        have h3 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) zero_lt_two]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        exact (Real.exp_le_exp.mpr (by nlinarith only [hsub_log, hlog_ge4])).trans h3
      calc M_lo = Real.exp (-a * (lam - 1 - Real.log lam)) /
            (Real.sqrt (2 * Real.pi) * ((1 - lam) * Real.sqrt a)) := by dsimp [M_lo]; ring
        _ ≤ (1 / 2) / (2 * 1) := by gcongr
        _ = 1 / 4 := by norm_num
    have hη_lo : C_lo * (1 / a + 1 / (a * (1 - lam) ^ 2)) ≤ 1 / 2 := by
      have h1 : 1 / a ≤ 1 / (4 * C_lo) := one_div_le_one_div_of_le (by positivity) ha_4C
      have h2 : 1 / (a * (1 - lam) ^ 2) ≤ 1 / (4 * C_lo) := by
        have hsqrt_a_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
        have h1' : (1 - lam) * Real.sqrt a = (a - x) / Real.sqrt a := by
          rw [hlam_sub, div_mul_eq_mul_div, div_eq_div_iff ha_pos.ne' hsqrt_a_pos.ne']
          calc (a - x) * Real.sqrt a * Real.sqrt a
              = (a - x) * (Real.sqrt a * Real.sqrt a) := mul_assoc _ _ _
            _ = (a - x) * a := by rw [Real.mul_self_sqrt ha_pos.le]
        have hax_log : Real.log (N : ℝ) ≤ (1 - lam) * Real.sqrt a := by
          rw [h1', le_div_iff₀ hsqrt_a_pos]
          calc Real.log (N : ℝ) * Real.sqrt a ≤ Real.log (N : ℝ) * Real.sqrt (N : ℝ) := by gcongr
            _ = δ := by dsimp [δ]; ring
            _ ≤ a - x := hax
        have hsq1 : (Real.log (N : ℝ)) ^ 2 ≤ ((1 - lam) * Real.sqrt a) ^ 2 := by gcongr
        rw [mul_pow, Real.sq_sqrt ha_pos.le] at hsq1
        have h4C_log : 4 * C_lo ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog, hlog_ge4]
        exact one_div_le_one_div_of_le (by positivity)
          (h4C_log.trans (hsq1.trans_eq (mul_comm _ _)))
      calc C_lo * (1 / a + 1 / (a * (1 - lam) ^ 2))
          ≤ C_lo * (1 / (4 * C_lo) + 1 / (4 * C_lo)) := by gcongr
        _ = 1 / 2 := by field_simp [hC_lo.ne']; ring
    have habs := (abs_le.mp hQ_lo).2
    have h1Q : 1 - Real.regularizedUpperGamma a x ≤ 1 / 2 := by
      calc 1 - Real.regularizedUpperGamma a x
          ≤ M_lo * (1 + C_lo * (1 / a + 1 / (a * (1 - lam) ^ 2))) := by
            dsimp [M_lo] at *; linarith
        _ ≤ (1 / 4) * (1 + 1 / 2) := by gcongr
        _ ≤ 1 / 2 := by norm_num
    rw [show ((n_plus + 1 : ℕ) : ℝ) = a by dsimp [a]; push_cast; ring]
    linarith
  have hn_plus_pos : 0 < n_plus := by exact_mod_cast (by linarith : (0 : ℝ) < (n_plus : ℝ))
  have hterm_nplus : x ^ n_plus * Real.exp (-x) / (n_plus.factorial : ℝ) ≤
      (N : ℝ) ^ (-2 : ℤ) := by
    have hn_r : (0 : ℝ) < (n_plus : ℝ) := Nat.cast_pos.mpr hn_plus_pos
    have hS := Real.sqrt_two_pi_mul_rpow_lt_Gamma hn_r
    have hfac_eq : (n_plus.factorial : ℝ) = (n_plus : ℝ) * Real.Gamma (n_plus : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn_r.ne']
    have hrpow : (n_plus : ℝ) * (n_plus : ℝ) ^ ((n_plus : ℝ) - 1 / 2) =
        Real.sqrt (n_plus : ℝ) * (n_plus : ℝ) ^ n_plus := by
      conv_lhs => lhs; rw [← Real.rpow_one (n_plus : ℝ)]
      rw [← Real.rpow_add hn_r,
        show (1 : ℝ) + ((n_plus : ℝ) - 1 / 2) = 1 / 2 + (n_plus : ℝ) by ring,
        Real.rpow_add hn_r, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    let S : ℝ := Real.sqrt (2 * Real.pi) * Real.sqrt (n_plus : ℝ) *
      (n_plus : ℝ) ^ n_plus * Real.exp (-(n_plus : ℝ))
    have hS_lt_fac : S < (n_plus.factorial : ℝ) := by
      have hS_eq' : S = (n_plus : ℝ) * (Real.sqrt (2 * Real.pi) *
          (n_plus : ℝ) ^ ((n_plus : ℝ) - 1 / 2) * Real.exp (-(n_plus : ℝ))) := by
        dsimp [S]; rw [mul_assoc (Real.sqrt (2 * Real.pi)), ← hrpow]; ring
      rw [hfac_eq, hS_eq']; exact mul_lt_mul_of_pos_left hS hn_r
    let u : ℝ := x / (n_plus : ℝ)
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 := (div_le_one hn_r).mpr (by linarith)
    have hS_eq : x ^ n_plus * Real.exp (-x) / S =
        (Real.sqrt (2 * Real.pi) * Real.sqrt (n_plus : ℝ))⁻¹ *
          Real.exp (-(n_plus : ℝ) * (u - 1 - Real.log u)) := by
      have hexp : Real.exp (-(n_plus : ℝ) * (u - 1 - Real.log u)) =
          u ^ n_plus * Real.exp (n_plus - x) := by
        rw [show -(n_plus : ℝ) * (u - 1 - Real.log u) =
            (n_plus : ℝ) - x + Real.log u * (n_plus : ℝ) by
            dsimp [u]; field_simp [hn_r.ne']; ring,
          Real.exp_add, Real.exp_mul, Real.exp_log hu0, Real.rpow_natCast]
        ring
      have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hnp_ne : Real.sqrt (n_plus : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_r).ne'
      have hu_pow : u ^ n_plus = x ^ n_plus / (n_plus : ℝ) ^ n_plus := by
        dsimp [u]; rw [div_pow]
      rw [hexp, hu_pow]
      dsimp [S]
      rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
      field_simp [h2pi_ne, hnp_ne, hn_r.ne', (Real.exp_pos (n_plus : ℝ)).ne',
        (Real.exp_pos x).ne']
    have hsub_u : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (n_plus : ℝ) * (u - 1 - Real.log u) := by
      have h1 := sub_one_sub_log_ge_half_sq hu0 hu1
      have h2 : (n_plus : ℝ) * ((1 - u) ^ 2 / 2) =
          ((n_plus : ℝ) - x) ^ 2 / (2 * (n_plus : ℝ)) := by
        dsimp [u]; field_simp [hn_r.ne']
      have hδ_sq : δ ^ 2 ≤ ((n_plus : ℝ) - x) ^ 2 := by
        have : δ ≤ (n_plus : ℝ) - x := by linarith
        gcongr
      have hn_le_N : (n_plus : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n_plus ≤ N)
      calc (Real.log (N : ℝ)) ^ 2 / 2
          = δ ^ 2 / (2 * (N : ℝ)) := by
            dsimp [δ]; rw [mul_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
        _ ≤ ((n_plus : ℝ) - x) ^ 2 / (2 * (n_plus : ℝ)) :=
            div_le_div₀ (by positivity) hδ_sq (by positivity) (by linarith)
        _ = (n_plus : ℝ) * ((1 - u) ^ 2 / 2) := h2.symm
        _ ≤ (n_plus : ℝ) * (u - 1 - Real.log u) := mul_le_mul_of_nonneg_left h1 hn_r.le
    have hexp_u : Real.exp (-(n_plus : ℝ) * (u - 1 - Real.log u)) ≤ (N : ℝ) ^ (-2 : ℤ) := by
      calc Real.exp (-(n_plus : ℝ) * (u - 1 - Real.log u))
          ≤ Real.exp (-(2 : ℝ) * Real.log (N : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hsub_u, hlog_ge4])
        _ = (N : ℝ) ^ (-2 : ℤ) := by
          rw [show -(2 : ℝ) * Real.log (N : ℝ) = Real.log (N : ℝ) * ((-2 : ℤ) : ℝ) by ring,
            Real.exp_mul, Real.exp_log hN_pos, Real.rpow_intCast]
    have hden_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (n_plus : ℝ) := by
      have h1 : 1 ≤ Real.sqrt (2 * Real.pi) :=
        Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
      have h2 : 1 ≤ Real.sqrt (n_plus : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn_plus_pos)
      nlinarith only [h1, h2]
    calc x ^ n_plus * Real.exp (-x) / (n_plus.factorial : ℝ)
        ≤ x ^ n_plus * Real.exp (-x) / S := by gcongr
      _ = (Real.sqrt (2 * Real.pi) * Real.sqrt (n_plus : ℝ))⁻¹ *
            Real.exp (-(n_plus : ℝ) * (u - 1 - Real.log u)) := hS_eq
      _ ≤ 1 * (N : ℝ) ^ (-2 : ℤ) := by gcongr; exact inv_le_one_of_one_le₀ hden_ge1
      _ = (N : ℝ) ^ (-2 : ℤ) := one_mul _
  have hterm_mono : ∀ n : ℕ, n_plus ≤ n →
      x ^ n / (n.factorial : ℝ) ≤ x ^ n_plus / (n_plus.factorial : ℝ) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hstep : x / ((n_plus + d + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (n_plus : ℝ) ≤ ((n_plus + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega :
          n_plus ≤ n_plus + d + 1)
        linarith
      calc x ^ (n_plus + d) * x /
            (((n_plus + d + 1 : ℕ) : ℝ) * ((n_plus + d).factorial : ℝ))
          = (x / ((n_plus + d + 1 : ℕ) : ℝ)) *
              (x ^ (n_plus + d) / ((n_plus + d).factorial : ℝ)) := by ring
        _ ≤ 1 * (x ^ (n_plus + d) / ((n_plus + d).factorial : ℝ)) := by gcongr
        _ ≤ x ^ n_plus / (n_plus.factorial : ℝ) := by rw [one_mul]; exact ih (by omega)
  have hpre_le : ∀ n ∈ Finset.Ico n_plus N,
      edgePrefactor N n R ≤ (2 / Real.pi) / (N : ℝ) ^ 3 := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hQ_ge : 1 / 2 ≤ Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) x :=
      hQ_nplus_ge.trans (regularizedUpperGamma_mono_nat (by omega) (by omega) hx_pos)
    have hU_eq : Real.upperIncompleteGamma ((n : ℝ) + 1) x =
        (n.factorial : ℝ) * Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) x := by
      have hGamma : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial n
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        Real.regularizedUpperGamma_of_pos_left (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        hGamma, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    rw [edgePrefactor_def]
    change x ^ n * Real.exp (-x) /
        ((N : ℝ) * Real.pi * Real.upperIncompleteGamma ((n : ℝ) + 1) x) ≤ _
    rw [hU_eq]
    calc x ^ n * Real.exp (-x) /
          ((N : ℝ) * Real.pi *
            ((n.factorial : ℝ) * Real.regularizedUpperGamma ((n + 1 : ℕ) : ℝ) x))
        ≤ x ^ n * Real.exp (-x) / ((N : ℝ) * Real.pi * ((n.factorial : ℝ) * (1 / 2))) := by
          gcongr
      _ = (2 / (Real.pi * (N : ℝ))) * ((x ^ n / (n.factorial : ℝ)) * Real.exp (-x)) := by ring
      _ ≤ (2 / (Real.pi * (N : ℝ))) * ((x ^ n_plus / (n_plus.factorial : ℝ)) * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hterm_mono n hn.1) (Real.exp_pos _).le) (by positivity)
      _ = (2 / (Real.pi * (N : ℝ))) * (x ^ n_plus * Real.exp (-x) / (n_plus.factorial : ℝ)) := by
          ring
      _ ≤ (2 / (Real.pi * (N : ℝ))) * (N : ℝ) ^ (-2 : ℤ) := by gcongr
      _ = (2 / Real.pi) / (N : ℝ) ^ 3 := by
          rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
          field_simp [Real.pi_ne_zero, hN_pos.ne']
  calc ‖∑ n ∈ Finset.Ico n_plus N, edgeSummand N n R z w‖
      ≤ ∑ n ∈ Finset.Ico n_plus N, ‖edgeSummand N n R z w‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico n_plus N, (((2 / Real.pi) / (N : ℝ) ^ 3) * Real.exp (2 * B / R)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        exact (norm_edgeSummand_le_prefactor hN_pos_nat (Finset.mem_Ico.mp hn).2.le
          hR0 hz hw hzB hwB).trans
          (mul_le_mul_of_nonneg_right (hpre_le n hn) (Real.exp_pos _).le)
    _ = (Finset.Ico n_plus N).card * (((2 / Real.pi) / (N : ℝ) ^ 3) * Real.exp (2 * B / R)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (((2 / Real.pi) / (N : ℝ) ^ 3) * Real.exp (2 * B / R)) := by
        have hcard : ((Finset.Ico n_plus N).card : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico n_plus N).card ≤ N)
        gcongr
    _ = C / (N : ℝ) ^ 2 := by dsimp [C]; field_simp [Real.pi_ne_zero, hN_pos.ne']
    _ ≤ C / (N : ℝ) := by
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN_ge1]
        gcongr
    _ ≤ C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
        rw [div_eq_mul_inv C, ← one_div]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1_le_sq hN_pos.le)
          (by positivity)

/-! ### 2. Main Hard-Wall Edge Scaling Limit (`hard wall limit distribution`) -/

private lemma gaugedYKernel_ground_sub_integral_le {R c B : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ (hm : overcrowdingCount c N ≤ N), ∀ {z w : ℂ},
      0 < z.re → 0 < w.re → ‖z‖ ≤ B → ‖w‖ ≤ B →
      ‖gaugedYKernel N R (groundSubset hm).1 z w -
        ∫ t in (1 - c)..(R ^ 2), edgeIdealPhi R (z + starRingEnd ℂ w) t‖ ≤
        C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  obtain ⟨C₁, hC₁, hE1⟩ := edge_E1_bound hR0 hR1 hc0 hc1 hB
  obtain ⟨C₂, hC₂, hE2⟩ := edge_E2_bound hR0 hR1 hB
  obtain ⟨C₃, hC₃, hE3⟩ := edge_E3_bound hR0 hR1 hB
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hE1, hE2, hE3] with N hN h1 h2 h3
  intro hm z w hz hw hzB hwB
  let m : ℕ := overcrowdingCount c N
  let n_mid : ℕ := Nat.floor ((N : ℝ) * R ^ 2 - Real.sqrt (N : ℝ) * Real.log (N : ℝ))
  let n_hi : ℕ := Nat.floor ((N : ℝ) * R ^ 2 + Real.sqrt (N : ℝ) * Real.log (N : ℝ))
  obtain ⟨h1a, _h1b, hE1_bd⟩ := h1 hm hz hw hzB hwB
  obtain ⟨h2a, _h2b, hE2_bd⟩ := h2 hz hw hzB hwB
  obtain ⟨h3a, hE3_bd⟩ := h3 hz hw hzB hwB
  rw [gaugedYKernel_eq_sum_edgeSummand hN hR0 (groundSubset hm).1 hz hw]
  have hsum_Ico :
      (∑ k ∈ (groundSubset hm).1, edgeSummand N k.1 R z w) =
        ∑ n ∈ Finset.Ico (N - m) N, edgeSummand N n R z w := by
    rw [groundSubset_val_eq_filter hm]
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsp1 := Finset.sum_Ico_consecutive (fun n ↦ edgeSummand N n R z w) h1a h2a
  have hsp2 := Finset.sum_Ico_consecutive (fun n ↦ edgeSummand N n R z w) (le_trans h1a h2a) h3a
  have hsplit :
      (∑ n ∈ Finset.Ico (N - m) N, edgeSummand N n R z w) =
        (∑ n ∈ Finset.Ico (N - m) (n_mid + 1), edgeSummand N n R z w) +
          (∑ n ∈ Finset.Ico (n_mid + 1) (n_hi + 1), edgeSummand N n R z w) +
          ∑ n ∈ Finset.Ico (n_hi + 1) N, edgeSummand N n R z w := by
    rw [← hsp2, ← hsp1]
  rw [hsum_Ico, hsplit]
  let S₁ := ∑ n ∈ Finset.Ico (N - m) (n_mid + 1), edgeSummand N n R z w
  let S₂ := ∑ n ∈ Finset.Ico (n_mid + 1) (n_hi + 1), edgeSummand N n R z w
  let S₃ := ∑ n ∈ Finset.Ico (n_hi + 1) N, edgeSummand N n R z w
  let I₀ := ∫ t in (1 - c)..(R ^ 2), edgeIdealPhi R (z + starRingEnd ℂ w) t
  have hrew : S₁ + S₂ + S₃ - I₀ = (S₁ - I₀) + S₂ + S₃ := by ring
  rw [hrew]
  calc ‖(S₁ - I₀) + S₂ + S₃‖
      ≤ ‖(S₁ - I₀) + S₂‖ + ‖S₃‖ := norm_add_le _ _
    _ ≤ (‖S₁ - I₀‖ + ‖S₂‖) + ‖S₃‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (C₁ * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
          C₂ * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) +
          C₃ * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
        gcongr
    _ = (C₁ + C₂ + C₃) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by ring

/-- Step B combined estimate for the fully scaled ground-subset kernel:
uniform $O((\log^2 N) / N)$ convergence of `scaledEdgeKernel N R c (groundSubset hm).1` to
`hardWallKernel` on bounded subsets of $\mathbb{C}_+ \times \mathbb{C}_+$. -/
theorem scaledEdgeKernel_ground_asymp {R c B : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ (hm : overcrowdingCount c N ≤ N), ∀ {z w : ℂ},
      0 < z.re → 0 < w.re → ‖z‖ ≤ B → ‖w‖ ≤ B →
      ‖scaledEdgeKernel N R c (groundSubset hm).1 z w - hardWallKernel z w‖ ≤
        C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  let s₀ : ℝ := edgeSlope R c
  have hs₀ : 0 < s₀ := edgeSlope_pos hR0 hc0
  obtain ⟨C_g, hCg, h_ev⟩ :=
    gaugedYKernel_ground_sub_integral_le hR0 hR1 hc0 hc1 (mul_nonneg hs₀.le hB)
  refine ⟨s₀ ^ 2 * C_g, by positivity, ?_⟩
  filter_upwards [h_ev] with N hN hm z w hz hw hzB hwB
  have hsz : 0 < ((s₀ : ℂ) * z).re := by simpa [Complex.mul_re] using mul_pos hs₀ hz
  have hsw : 0 < ((s₀ : ℂ) * w).re := by simpa [Complex.mul_re] using mul_pos hs₀ hw
  have hszB : ‖(s₀ : ℂ) * z‖ ≤ s₀ * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
    exact mul_le_mul_of_nonneg_left hzB hs₀.le
  have hswB : ‖(s₀ : ℂ) * w‖ ≤ s₀ * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
    exact mul_le_mul_of_nonneg_left hwB hs₀.le
  have hsum_eq :
      (s₀ : ℂ) * z + starRingEnd ℂ ((s₀ : ℂ) * w) = (s₀ : ℂ) * (z + starRingEnd ℂ w) := by
    rw [map_mul, Complex.conj_ofReal, mul_add]
  have hbd := hN hm hsz hsw hszB hswB
  rw [hsum_eq] at hbd
  rw [scaledEdgeKernel_def, ← edgeIdeal_integral_eq_hardWall hR0 hc0 hz hw]
  change ‖((s₀ ^ 2 : ℝ) : ℂ) * gaugedYKernel N R (groundSubset hm).1 ((s₀ : ℂ) * z)
      ((s₀ : ℂ) * w) - ((s₀ ^ 2 : ℝ) : ℂ) * ∫ t in (1 - c)..(R ^ 2),
      edgeIdealPhi R ((s₀ : ℂ) * (z + starRingEnd ℂ w)) t‖ ≤ _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s₀)]
  calc s₀ ^ 2 * ‖gaugedYKernel N R (groundSubset hm).1 ((s₀ : ℂ) * z) ((s₀ : ℂ) * w) -
          ∫ t in (1 - c)..(R ^ 2), edgeIdealPhi R ((s₀ : ℂ) * (z + starRingEnd ℂ w)) t‖
      ≤ s₀ ^ 2 * (C_g * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hbd (sq_nonneg s₀)
    _ = (s₀ ^ 2 * C_g) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by ring

private lemma norm_detSumExpectation_le {k : ℕ} (hk : 0 < k) {S : Set ℂ} (hS : MeasurableSet S)
    (hS_fin : MeasureTheory.volume S < ⊤) {K : ℂ → ℂ → ℂ}
    (hK_meas : Measurable (Function.uncurry K)) {f : (Fin k → ℂ) → ℂ}
    (hf_meas : Measurable f) (hf_supp : ∀ x, (∃ i, x i ∉ S) → f x = 0)
    {M_f A : ℝ} (hMf : 0 ≤ M_f) (hf_bound : ∀ x, ‖f x‖ ≤ M_f) (hA : 0 ≤ A)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K x y‖ ≤ A) :
    ‖detSumExpectation MeasureTheory.volume K f‖ ≤
      (k.factorial : ℝ) * (k : ℝ) * A ^ (k - 1) * A *
        (MeasureTheory.volume.real S) ^ k * M_f := by
  have h0 : detSumExpectation MeasureTheory.volume (fun _ _ : ℂ ↦ (0 : ℂ)) f = 0 := by
    rw [detSumExpectation_def]
    have hz : ∀ x : Fin k → ℂ, f x * detCorrelation (fun _ _ : ℂ ↦ (0 : ℂ)) x = 0 := fun x ↦ by
      rw [detCorrelation_def, detKernelMatrix_def,
        Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk⟩ fun _ ↦ rfl, mul_zero]
    simp_rw [hz, integral_zero]
  have hbd := determinantal_sum_expectation_bound hS hS_fin hK_meas
    (K₂ := fun _ _ : ℂ ↦ (0 : ℂ)) measurable_const hf_meas hf_supp hMf hf_bound hA hA
    (fun z hz w hw ↦ ⟨hK z hz w hw, by simpa using hA, by simpa using hK z hz w hw⟩)
  rwa [h0, sub_zero] at hbd

/-- Core hard-wall edge scaling limit (Theorem `hard wall limit distribution` for general
measurable, bounded, compactly supported test functions vanishing outside $\mathbb{C}_+^k$). -/
theorem hard_wall_limit_core {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (k : ℕ) (f : (Fin k → ℂ) → ℂ)
    (hf_meas : Measurable f) (hf_bound : ∃ M_f, ∀ x, ‖f x‖ ≤ M_f)
    (hf_cs : HasCompactSupport f)
    (hf_rhp : ∀ x : Fin k → ℂ, (∃ a : Fin k, (x a).re ≤ 0) → f x = 0) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ‖condGinibreSumExp N (overcrowdingCount c N) k R
          (fun lam ↦ f (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ)))) -
        detSumExpectation MeasureTheory.volume hardWallKernel f‖ ≤
        C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  have hc_pos : 0 < c := by nlinarith
  let g_N : ℕ → (Fin k → ℂ) → ℂ := fun N lam ↦
    f (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ)))
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨1, zero_lt_one, 2, fun N hN2 ↦ ?_⟩
    have hN : 0 < N := by omega
    have hm : overcrowdingCount c N ≤ N := overcrowdingCount_le_of_le_one hc1 N
    have hprob := ginibreProbOuterCount_pos hN hm hR0
    have : IsProbabilityMeasure (ginibreMeasure N) := isProbabilityMeasure_ginibreMeasure hN
    have hsum : ∀ lam : Fin N → ℂ, (∑ ι : Fin 0 ↪ Fin N, g_N N (lam ∘ ι)) = f ![] := fun lam ↦ by
      have hterm : ∀ ι : Fin 0 ↪ Fin N, g_N N (lam ∘ ι) = f ![] := fun ι ↦ by
        dsimp [g_N]; exact congrArg f (Subsingleton.elim _ _)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
        Fintype.card_fin, Nat.descFactorial_zero, one_nsmul]
    have h_lhs : condGinibreSumExp N (overcrowdingCount c N) 0 R (g_N N) = f ![] := by
      rw [condGinibreSumExp_def]
      simp_rw [hsum]
      rw [setIntegral_const, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        ← ginibreProbOuterCount_def, inv_mul_cancel₀ hprob.ne', Complex.ofReal_one, one_mul]
    have h_rhs : detSumExpectation MeasureTheory.volume hardWallKernel f = f ![] := by
      rw [detSumExpectation_def,
        MeasureTheory.Measure.pi_of_empty (fun _ : Fin 0 ↦ (MeasureTheory.volume : Measure ℂ)),
        MeasureTheory.integral_dirac, detCorrelation_def, Matrix.det_isEmpty, mul_one]
      exact congrArg f (Subsingleton.elim _ _)
    rw [h_lhs, h_rhs, sub_self, norm_zero, one_mul]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg N)
  obtain ⟨M_f, hf_bd⟩ := hf_bound
  have hMf_nn : 0 ≤ M_f := (norm_nonneg (f 0)).trans (hf_bd 0)
  obtain ⟨B, hB_pos, hB_sub⟩ := hf_cs.isBounded.subset_closedBall_lt 0 (0 : Fin k → ℂ)
  let S_set : Set ℂ := {z : ℂ | 0 < z.re ∧ ‖z‖ ≤ B}
  have hS_meas : MeasurableSet S_set :=
    (measurableSet_lt measurable_const Complex.continuous_re.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hS_fin : MeasureTheory.volume S_set < ⊤ :=
    (measure_mono fun z hz ↦ Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact hz.2)).trans_lt measure_closedBall_lt_top
  have hf_supp_S : ∀ x : Fin k → ℂ, (∃ a : Fin k, x a ∉ S_set) → f x = 0 := by
    rintro x ⟨a, ha⟩
    by_cases hre : 0 < (x a).re
    · have hnorm : B < ‖x a‖ := lt_of_not_ge fun hle ↦ ha ⟨hre, hle⟩
      by_contra hfx
      have hx_mem : x ∈ Metric.closedBall (0 : Fin k → ℂ) B :=
        hB_sub (subset_tsupport f (Function.mem_support.mpr hfx))
      rw [Metric.mem_closedBall, dist_zero_right] at hx_mem
      linarith [norm_le_pi_norm x a]
    · exact hf_rhp x ⟨a, not_lt.mp hre⟩
  have hg_van : ∀ N : ℕ, 0 < N → ∀ lam : Fin k → ℂ, (∃ a : Fin k, ‖lam a‖ ≤ R) →
      g_N N lam = 0 := by
    rintro N hN lam ⟨a, ha⟩
    have hα_pos : 0 < edgeRescale N R c := by
      rw [edgeRescale_def]
      have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hden : 0 < R ^ 2 - 1 + c := by linarith
      positivity
    refine hf_rhp _ ⟨a, ?_⟩
    have hre : ((edgeRescale N R c : ℂ) * (lam a - (R : ℂ))).re =
        edgeRescale N R c * ((lam a).re - R) := by
      rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    rw [hre]
    exact mul_nonpos_of_nonneg_of_nonpos hα_pos.le
      (sub_nonpos.mpr ((Complex.re_le_norm (lam a)).trans ha))
  have hg_meas : ∀ N : ℕ, Measurable (g_N N) := fun N ↦
    hf_meas.comp (measurable_pi_iff.mpr fun a ↦
      measurable_const.mul ((measurable_pi_apply a).sub measurable_const))
  obtain ⟨C_ker, hC_ker, h_ker_ev⟩ :=
    scaledEdgeKernel_ground_asymp hR0 hR1 hc0 hc1 hB_pos.le
  rw [eventually_atTop] at h_ker_ev
  obtain ⟨N_ker, h_ker⟩ := h_ker_ev
  let s₀ : ℝ := edgeSlope R c
  let A_bnd : ℝ := max (2 * Real.pi)⁻¹ (s₀ ^ 2 * Real.exp (2 * (s₀ * B) / R) / Real.pi)
  have hA_nn : 0 ≤ A_bnd := le_max_of_le_left (by positivity)
  have hK_hw_bd : ∀ z ∈ S_set, ∀ w ∈ S_set, ‖hardWallKernel z w‖ ≤ A_bnd := fun z _ w _ ↦
    (norm_hardWallKernel_le z w).trans (le_max_left _ _)
  have hK_sc_bd : ∀ N : ℕ, 0 < N → ∀ J : Finset (Fin N), ∀ z ∈ S_set, ∀ w ∈ S_set,
      ‖scaledEdgeKernel N R c J z w‖ ≤ A_bnd := fun N hN J z hz w hw ↦
    (norm_scaledEdgeKernel_le hN hR0 hc0 B J hz.1 hw.1 hz.2 hw.2).trans (le_max_right _ _)
  let C_det : ℝ := (k.factorial : ℝ) * (k : ℝ) * A_bnd ^ (k - 1) *
    (MeasureTheory.volume.real S_set) ^ k * M_f
  let M_tail : ℝ := 2 * ((k.factorial : ℝ) * (k : ℝ) * A_bnd ^ (k - 1) * A_bnd *
    (MeasureTheory.volume.real S_set) ^ k * M_f)
  have hCdet_nn : 0 ≤ C_det := by positivity
  have hMtail_nn : 0 ≤ M_tail := by positivity
  have hRef_norm : ‖detSumExpectation MeasureTheory.volume hardWallKernel f‖ ≤
      M_tail / 2 :=
    (norm_detSumExpectation_le hk_pos hS_meas hS_fin measurable_hardWallKernel hf_meas hf_supp_S
      hMf_nn hf_bd hA_nn hK_hw_bd).trans_eq (by dsimp [M_tail]; ring)
  have hS_norm : ∀ {N : ℕ}, 0 < N → ∀ J : Finset (Fin N),
      ‖detSumExpectation MeasureTheory.volume (scaledEdgeKernel N R c J) f‖ ≤ M_tail / 2 :=
    fun {N} hN J ↦ (norm_detSumExpectation_le hk_pos hS_meas hS_fin
      (measurable_scaledEdgeKernel N R c J) hf_meas hf_supp_S hMf_nn hf_bd hA_nn
      (hK_sc_bd N hN J)).trans_eq (by dsimp [M_tail]; ring)
  have hGround_diff : ∀ {N : ℕ}, max N_ker 3 ≤ N →
      ∀ (hm : overcrowdingCount c N ≤ N),
      ‖detSumExpectation MeasureTheory.volume (scaledEdgeKernel N R c (groundSubset hm).1) f -
        detSumExpectation MeasureTheory.volume hardWallKernel f‖ ≤
        (C_det * C_ker) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
    intro N hN hm
    have hN_pos : 0 < N := by omega
    have hlog_sq_nn : 0 ≤ C_ker * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by positivity
    have hbd := determinantal_sum_expectation_bound hS_meas hS_fin
      (measurable_scaledEdgeKernel N R c (groundSubset hm).1) measurable_hardWallKernel
      hf_meas hf_supp_S hMf_nn hf_bd hA_nn hlog_sq_nn
      (fun z hz w hw ↦ ⟨hK_sc_bd N hN_pos _ z hz w hw, hK_hw_bd z hz w hw,
        h_ker N (le_trans (le_max_left _ _) hN) hm hz.1 hw.1 hz.2 hw.2⟩)
    exact hbd.trans_eq (by dsimp [C_det]; ring)
  rcases hc1.eq_or_lt with rfl | hc_lt
  · refine ⟨C_det * C_ker + 1, by positivity, max N_ker (k + 3), fun N hN ↦ ?_⟩
    have hN_pos : 0 < N := by have := le_trans (le_max_right _ _) hN; omega
    have hN_ker3 : max N_ker 3 ≤ N := max_le (le_trans (le_max_left _ _) hN)
      (by have := le_trans (le_max_right _ _) hN; omega)
    have hm_eq : overcrowdingCount 1 N = N := by
      rw [overcrowdingCount_def, one_mul, Nat.floor_natCast]
    have hm : overcrowdingCount 1 N ≤ N := hm_eq.le
    have hk_m : k ≤ overcrowdingCount 1 N := by
      have := le_trans (le_max_right _ _) hN; omega
    rw [condGinibreSumExp_eq_outer R (hg_van N hN_pos),
      ginibre_outer_conditioned_mixture hN_pos hm hk_m hR0 (hg_meas N) ⟨M_f, fun _ ↦ hf_bd _⟩]
    have hsing : ∀ S : SubsetOfCard N (overcrowdingCount 1 N), S = groundSubset hm := fun S ↦ by
      apply Subtype.ext
      rw [Finset.eq_univ_of_card S.1 (by rw [S.2, hm_eq, Fintype.card_fin]),
        Finset.eq_univ_of_card (groundSubset hm).1
          (by rw [(groundSubset hm).2, hm_eq, Fintype.card_fin])]
    have hcongr :
        (∑ S : SubsetOfCard N (overcrowdingCount 1 N),
          Complex.ofReal (condSubsetWeight N (overcrowdingCount 1 N) R S) *
            detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) (g_N N)) =
          detSumExpectation MeasureTheory.volume
            (ginibreOuterSubsetKernel N R (groundSubset hm).1) (g_N N) := by
      have h1 : ∀ S : SubsetOfCard N (overcrowdingCount 1 N),
          Complex.ofReal (condSubsetWeight N (overcrowdingCount 1 N) R S) *
            detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) (g_N N) =
          Complex.ofReal (condSubsetWeight N (overcrowdingCount 1 N) R S) *
            detSumExpectation MeasureTheory.volume
              (ginibreOuterSubsetKernel N R (groundSubset hm).1) (g_N N) :=
        fun S ↦ by rw [hsing S]
      rw [Finset.sum_congr rfl fun S _ ↦ h1 S, ← Finset.sum_mul, ← Complex.ofReal_sum,
        sum_condSubsetWeight_eq_one hm hN_pos hR0, Complex.ofReal_one, one_mul]
    rw [hcongr, detSumExpectation_outer_eq_scaledEdge hN_pos hR0 hc0 (groundSubset hm).1]
    have hbd := hGround_diff hN_ker3 hm
    have hlog_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by positivity
    linarith
  · obtain ⟨M₀, hM₀, hsd_all⟩ := set_distribution hR0 hR1 hc0 hc_lt
    let M : ℝ := M₀ + 1
    have hM : M₀ < M := by dsimp [M]; linarith
    obtain ⟨K, hK, _, _, N_sd, hsd⟩ := hsd_all hM
    let C_typ_ker : ℝ :=
      s₀ ^ 2 * (2 * (M + 1) * Real.exp (2 * (s₀ * B) / R) / Real.pi)
    let N_k : ℕ := Nat.ceil (((k : ℝ) + 1) / c) + 3
    refine ⟨C_det * C_typ_ker + C_det * C_ker + M_tail * K + 1, by positivity,
      max N_sd (max N_ker N_k), fun N hN ↦ ?_⟩
    have hN_sd : N_sd ≤ N := le_trans (le_max_left _ _) hN
    have hN_ker : N_ker ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    have hN_k : N_k ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    have hN3 : 3 ≤ N := by dsimp [N_k] at hN_k; omega
    have hN_pos : 0 < N := by omega
    have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have hexp1 : Real.exp 1 ≤ (N : ℝ) := by
        have h1 := Real.exp_one_lt_d9; have h2 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        linarith
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp1
    have hlog_le_sq : Real.log (N : ℝ) / (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith only [hlog_ge1]) hN_r.le
    have hN10_le : (N : ℝ) ^ (-10 : ℤ) ≤ (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
      have hpow : (N : ℝ) ^ (-10 : ℤ) ≤ (N : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ hN_ge1 (by norm_num)
      rw [zpow_neg_one] at hpow
      have h1_sq : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog_ge1]
      exact hpow.trans ((div_le_div_of_nonneg_right h1_sq hN_r.le).trans_eq' (one_div _))
    let m : ℕ := overcrowdingCount c N
    have hm : m ≤ N := overcrowdingCount_le_of_le_one hc_lt.le N
    have hk_m : k ≤ m := by
      have hceil : ((k : ℝ) + 1) / c ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [N_k] at hN_k; omega :
          Nat.ceil (((k : ℝ) + 1) / c) ≤ N))
      have h1 : (k : ℝ) + 1 ≤ c * (N : ℝ) := ((div_le_iff₀ hc_pos).mp hceil).trans_eq (mul_comm _ _)
      have h2 : c * (N : ℝ) - 1 < (m : ℝ) := by
        dsimp [m]; rw [overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
      exact (Nat.cast_lt.mp (by linarith : (k : ℝ) < (m : ℝ))).le
    rw [condGinibreSumExp_eq_outer R (hg_van N hN_pos),
      ginibre_outer_conditioned_mixture hN_pos hm hk_m hR0 (hg_meas N) ⟨M_f, fun _ ↦ hf_bd _⟩]
    let w : SubsetOfCard N m → ℝ := condSubsetWeight N m R
    let A : SubsetOfCard N m → ℂ := fun S ↦
      detSumExpectation MeasureTheory.volume (scaledEdgeKernel N R c S.1) f
    let Ref : ℂ := detSumExpectation MeasureTheory.volume hardWallKernel f
    have hw_nn : ∀ S : SubsetOfCard N m, 0 ≤ w S := fun S ↦ by
      dsimp [w]; rw [condSubsetWeight_def]
      exact div_nonneg (subsetWeight_pos hN_pos hR0 S.1).le
        (sum_subsetWeight_card_pos hm hN_pos hR0).le
    have hw_sum : ∑ S : SubsetOfCard N m, w S = 1 := sum_condSubsetWeight_eq_one hm hN_pos hR0
    have hrew_mix :
        (∑ S : SubsetOfCard N m,
          Complex.ofReal (w S) *
            detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) (g_N N)) -
          Ref =
        ∑ S : SubsetOfCard N m, Complex.ofReal (w S) * (A S - Ref) := by
      have h1 :
          (∑ S : SubsetOfCard N m,
            Complex.ofReal (w S) *
              detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) (g_N N)) =
            ∑ S : SubsetOfCard N m, Complex.ofReal (w S) * A S :=
        Finset.sum_congr rfl fun S _ ↦ by
          dsimp [A]; rw [detSumExpectation_outer_eq_scaledEdge hN_pos hR0 hc0 S.1]
      have h2 : Ref = ∑ S : SubsetOfCard N m, Complex.ofReal (w S) * Ref := by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one, one_mul]
      conv_lhs => rw [h1, h2]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ by ring
    let e := subsetToPartitionVec hm
    have he_split :
        (∑ S : SubsetOfCard N m, Complex.ofReal (w S) * (A S - Ref)) =
          (∑ v ∈ typicalPartitionSet N m M, Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)) +
          ∑ v ∈ Finset.univ \ typicalPartitionSet N m M,
            Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref) := by
      calc (∑ S : SubsetOfCard N m, Complex.ofReal (w S) * (A S - Ref))
          = ∑ v : PartitionVec N m, Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref) :=
            (Equiv.sum_comp e.symm _).symm
        _ = _ := by
          rw [← Finset.sum_sdiff (Finset.subset_univ (typicalPartitionSet N m M)), add_comm]
    have htyp_bd : ∀ v ∈ typicalPartitionSet N m M,
        ‖A (e.symm v) - A (groundSubset hm)‖ ≤
          (C_det * C_typ_ker) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
      intro v hv
      let S := e.symm v
      have hker_typ : ∀ z ∈ S_set, ∀ w ∈ S_set,
          ‖scaledEdgeKernel N R c S.1 z w -
            scaledEdgeKernel N R c (groundSubset hm).1 z w‖ ≤
            C_typ_ker * (Real.log (N : ℝ) / (N : ℝ)) := fun z hz w hw ↦
        scaledEdgeKernel_sub_ground_le hR0 hc0 hc_lt.le (by linarith) B hN3 hm S.1 S.2
          (fun _ ↦ by
            change subsetToPartitionVec hm (e.symm v) ∈ typicalPartitionSet N m M
            dsimp [e]; rwa [Equiv.apply_symm_apply]) hz.1 hw.1 hz.2 hw.2
      have hbd := determinantal_sum_expectation_bound hS_meas hS_fin
        (measurable_scaledEdgeKernel N R c S.1)
        (measurable_scaledEdgeKernel N R c (groundSubset hm).1)
        hf_meas hf_supp_S hMf_nn hf_bd hA_nn (by positivity)
        (fun z hz w hw ↦ ⟨hK_sc_bd N hN_pos S.1 z hz w hw,
          hK_sc_bd N hN_pos (groundSubset hm).1 z hz w hw, hker_typ z hz w hw⟩)
      calc ‖A S - A (groundSubset hm)‖
          ≤ C_det * (C_typ_ker * (Real.log (N : ℝ) / (N : ℝ))) :=
            hbd.trans_eq (by dsimp [C_det]; ring)
        _ ≤ C_det * (C_typ_ker * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) := by gcongr
        _ = (C_det * C_typ_ker) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by ring
    have hw_typ_sum : ∑ v ∈ typicalPartitionSet N m M, w (e.symm v) ≤ 1 := by
      calc ∑ v ∈ typicalPartitionSet N m M, w (e.symm v)
          ≤ ∑ v : PartitionVec N m, w (e.symm v) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hw_nn _
        _ = ∑ S : SubsetOfCard N m, w S := Equiv.sum_comp e.symm w
        _ = 1 := hw_sum
    have htyp_sum :
        ‖∑ v ∈ typicalPartitionSet N m M,
          Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)‖ ≤
          (C_det * C_typ_ker + C_det * C_ker) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
      have hgr := hGround_diff (max_le hN_ker hN3) hm
      calc ‖∑ v ∈ typicalPartitionSet N m M,
            Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)‖
          ≤ ∑ v ∈ typicalPartitionSet N m M,
              ‖Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ typicalPartitionSet N m M,
              w (e.symm v) * ((C_det * C_typ_ker + C_det * C_ker) *
                ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn _)]
            refine mul_le_mul_of_nonneg_left ?_ (hw_nn _)
            calc ‖A (e.symm v) - Ref‖
                ≤ ‖A (e.symm v) - A (groundSubset hm)‖ + ‖A (groundSubset hm) - Ref‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ (C_det * C_typ_ker) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
                    (C_det * C_ker) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) :=
                  add_le_add (htyp_bd v hv) hgr
              _ = _ := by ring
        _ = (∑ v ∈ typicalPartitionSet N m M, w (e.symm v)) *
              ((C_det * C_typ_ker + C_det * C_ker) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ((C_det * C_typ_ker + C_det * C_ker) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) := by
            gcongr
        _ = _ := one_mul _
    have htail_bd : ∀ S : SubsetOfCard N m, ‖A S - Ref‖ ≤ M_tail := fun S ↦ by
      calc ‖A S - Ref‖ ≤ ‖A S‖ + ‖Ref‖ := norm_sub_le _ _
        _ ≤ M_tail / 2 + M_tail / 2 := add_le_add (hS_norm hN_pos S.1) hRef_norm
        _ = M_tail := by ring
    have hwJ₀_le : w (groundSubset hm) ≤ 1 :=
      (Finset.single_le_sum (fun S _ ↦ hw_nn S) (Finset.mem_univ (groundSubset hm))).trans_eq hw_sum
    have htail_sum :
        ‖∑ v ∈ Finset.univ \ typicalPartitionSet N m M,
          Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)‖ ≤
          (M_tail * K) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
      have hsd_tail := (hsd N hN_sd hm).1
      calc ‖∑ v ∈ Finset.univ \ typicalPartitionSet N m M,
            Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)‖
          ≤ ∑ v ∈ Finset.univ \ typicalPartitionSet N m M,
              ‖Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ Finset.univ \ typicalPartitionSet N m M, w (e.symm v) * M_tail := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn _)]
            exact mul_le_mul_of_nonneg_left (htail_bd (e.symm v)) (hw_nn _)
        _ = (∑ v ∈ Finset.univ \ typicalPartitionSet N m M, w (e.symm v)) * M_tail :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (K * w (groundSubset hm) * (N : ℝ) ^ (-10 : ℤ)) * M_tail :=
            mul_le_mul_of_nonneg_right hsd_tail hMtail_nn
        _ ≤ (K * 1 * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) * M_tail := by gcongr
        _ = (M_tail * K) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by ring
    rw [hrew_mix, he_split]
    calc ‖(∑ v ∈ typicalPartitionSet N m M, Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)) +
          ∑ v ∈ Finset.univ \ typicalPartitionSet N m M,
            Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)‖
        ≤ ‖∑ v ∈ typicalPartitionSet N m M,
            Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)‖ +
          ‖∑ v ∈ Finset.univ \ typicalPartitionSet N m M,
            Complex.ofReal (w (e.symm v)) * (A (e.symm v) - Ref)‖ := norm_add_le _ _
      _ ≤ (C_det * C_typ_ker + C_det * C_ker) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
            (M_tail * K) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) :=
          add_le_add htyp_sum htail_sum
      _ ≤ (C_det * C_typ_ker + C_det * C_ker + M_tail * K + 1) *
            ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
          have hlog_sq_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by positivity
          linarith

/-- Theorem `hard wall limit distribution` (Section 4 of `arXiv:2511.12654`):
for $0 < R < 1$, $c \in (1 - R^2, 1]$, any $k \in \mathbb{N}$, and any bounded Lipschitz function
$f : (\mathrm{Fin}\,k \to \mathbb{C}) \to \mathbb{C}$ with compact support in $\mathbb{C}_+^k$,
zooming around $R$ by $\alpha_N = N(R^2 - 1 + c)/R$ converges at rate $O((\log^2 N) / N)$ to the
hard-wall determinantal process with kernel $K_{\mathcal{X}}$. -/
theorem hard_wall_limit_distribution {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (k : ℕ) (f : (Fin k → ℂ) → ℂ)
    (hf_bound : ∃ M_f, ∀ x, ‖f x‖ ≤ M_f) (hf_lip : ∃ L : NNReal, LipschitzWith L f)
    (hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ {x : Fin k → ℂ | ∀ a : Fin k, 0 < (x a).re}) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ‖condGinibreSumExp N (overcrowdingCount c N) k R
          (fun lam ↦ f (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ)))) -
        detSumExpectation MeasureTheory.volume hardWallKernel f‖ ≤
        C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  obtain ⟨_, hL⟩ := hf_lip
  refine hard_wall_limit_core hR0 hR1 hc0 hc1 k f hL.continuous.measurable hf_bound hf_cs ?_
  rintro x ⟨a, ha⟩
  by_contra hfx
  have hmem := hf_supp (subset_tsupport f (Function.mem_support.mpr hfx)) a
  linarith

end

end Papers.arxiv_2511_12654
