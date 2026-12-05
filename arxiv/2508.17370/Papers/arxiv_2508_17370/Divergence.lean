/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florian Kogelbauer and Ilya Karlin, "A Note on Non-Hydrodynamic Solutions of Kinetic Systems",
arXiv:2508.17370 (staged 2025-10-21), https://arxiv.org/abs/2508.17370. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2508_17370.FourierPDE
public import Papers.arxiv_2508_17370.Manifolds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Fast-Manifold Divergence of Decay Rates and Viscosity-Capillarity Balance

Formalizes the main fast-manifold divergence result and Remark 3 of Kogelbauer--Karlin
(`arXiv:2508.17370`, staged 2025-10-21; `main.tex`):

1. **Rewriting impossibility (`\eqref{fastexpand}`, lines 304--313)**: `fast_expand_identity`,
   `fast_rewriting_lower_bound`, `fast_rewriting_dichotomy`, `fast_rewriting_not_both_bounded`,
   `fast_closure_matrix_entries_unbounded`, `fast_closure_matrix_unbounded`.
2. **Frequency-space divergence (`\eqref{fasthydro1}`--`\eqref{fasthydro2}`, lines 279--302)**:
   `tendsto_lambdaDiff_atBot`, `fastFreqTrajectory`, `fastLift_fastFreqTrajectory_sol`,
   `tendsto_fastFreqTrajectory_zero_of_pos`, `tendsto_norm_fastFreqTrajectory_atTop_of_neg`,
   `tendsto_norm_deriv_fastFreqTrajectory_zero_atTop`, `fastFreqTrajectory_not_tendsto_euler`,
   `fastFreqTrajectory_not_tendsto_navierStokes`.
3. **Physical-space PDE divergence**: `fastInitialSpec`, `fastPDESol`,
   `isGradPDESolution_fastPDESol`, `fastPDESol_velocity_zero_independent`, `fastPDESol_L2_decay`,
   `fastPDESol_pressure_zero_bound`, `tendsto_fastPDESol_energy_zero_of_pos`,
   `fastPDESol_initial_time_deriv_blowup`, `tendsto_fastPDESol_initial_time_deriv_atTop`,
   `fastPDESol_not_tendsto_euler_L2`, `exists_physical_fastPDESol_divergence`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex Matrix
open scoped Filter Topology Asymptotics

namespace Papers.arxiv_2508_17370

/-! ### 1. Algebraic Rewriting Identity and Boundedness Impossibility -/

section RewritingImpossibility

/-- Algebraic rewriting identity `\eqref{fastexpand}` on `fastManifold ε k`: for `0 < ε`, `k ≠ 0`,
`α : ℂ`, and `v ∈ fastManifold ε k`,
`(lambdaDiff ε k : ℂ) * v 1 = (3 * Complex.I / (5 * k)) * α * (lambdaDiff ε k : ℂ) * v 0 +
((lambdaDiff ε k : ℂ) - α) * v 1`. -/
theorem fast_expand_identity {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (α : ℂ)
    {v : Fin 3 → ℂ} (hv : v ∈ fastManifold ε k) :
    (lambdaDiff ε k : ℂ) * v 1 =
      (3 * Complex.I / (5 * (k : ℂ))) * α * (lambdaDiff ε k : ℂ) * v 0 +
        ((lambdaDiff ε k : ℂ) - α) * v 1 := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hid : (3 * Complex.I / (5 * (k : ℂ))) * α * (lambdaDiff ε k : ℂ) * v 0 = α * v 1 := by
    calc (3 * Complex.I / (5 * (k : ℂ))) * α * (lambdaDiff ε k : ℂ) * v 0 = (3 * Complex.I /
        (5 * (k : ℂ))) * α * ((lambdaDiff ε k : ℂ) * v 0) := by ring
      _ = (3 * Complex.I / (5 * (k : ℂ))) * α * (-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * v 1) := by
          rw [fast_manifold_p_u_relation hε hk hv]
      _ = -(Complex.I * Complex.I) * α * v 1 := by field_simp [hkC]
      _ = α * v 1 := by rw [Complex.I_mul_I]; ring
  rw [hid]; ring

private lemma lambdaDiff_eq_rewriting_coeff {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (c₂₁ c₂₂ : ℂ)
    (hc : c₂₁ * eigVec ε k 2 0 + c₂₂ * eigVec ε k 2 1 =
      (lambdaDiff ε k : ℂ) * eigVec ε k 2 1) :
    (lambdaDiff ε k : ℂ) =
      (-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) / (lambdaDiff ε k : ℂ)) * c₂₁ + c₂₂ := by
  have hrel := fast_manifold_p_u_relation hε hk (eigVec_two_mem_fastManifold ε k)
  have hlam : (lambdaDiff ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambdaDiff_ne_zero hε k)
  have hv1 : eigVec ε k 2 1 ≠ 0 := by
    rw [eigVec_one]; exact mul_ne_zero Complex.I_ne_zero (eigCoeffB_two_ne_zero hε hk)
  have hsq : -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * c₂₁ + (lambdaDiff ε k : ℂ) * c₂₂ =
      (lambdaDiff ε k : ℂ) ^ 2 := mul_right_cancel₀ hv1 <| by
    calc (-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * c₂₁ + (lambdaDiff ε k : ℂ) * c₂₂) *
          eigVec ε k 2 1 = c₂₁ * (-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * eigVec ε k 2 1) +
            (lambdaDiff ε k : ℂ) * c₂₂ * eigVec ε k 2 1 := by ring
      _ = (lambdaDiff ε k : ℂ) * (c₂₁ * eigVec ε k 2 0 + c₂₂ * eigVec ε k 2 1) := by
            rw [← hrel]; ring
      _ = (lambdaDiff ε k : ℂ) ^ 2 * eigVec ε k 2 1 := by rw [hc]; ring
  apply mul_left_cancel₀ hlam; calc (lambdaDiff ε k : ℂ) * (lambdaDiff ε k : ℂ)
      = (lambdaDiff ε k : ℂ) ^ 2 := by ring
    _ = -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * c₂₁ + (lambdaDiff ε k : ℂ) * c₂₂ := hsq.symm
    _ = (lambdaDiff ε k : ℂ) * ((-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) / (lambdaDiff ε k : ℂ)) *
          c₂₁ + c₂₂) := by field_simp [hlam]

/-- Quantitative lower bound for any linear combination `c₂₁ v₀ + c₂₂ v₁` reproducing
`λ₃ v₁` on `eigVec ε k 2` when `0 < ε` and `k ≠ 0`. -/
theorem fast_rewriting_lower_bound {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (c₂₁ c₂₂ : ℂ)
    (hc : c₂₁ * eigVec ε k 2 0 + c₂₂ * eigVec ε k 2 1 =
      (lambdaDiff ε k : ℂ) * eigVec ε k 2 1) :
    5 / (9 * ε) ≤ |lambdaDiff ε k| ∧
      |lambdaDiff ε k| ≤ (5 * |k|) / (3 * |lambdaDiff ε k|) * ‖c₂₁‖ + ‖c₂₂‖ := by
  refine ⟨by rw [abs_of_neg (lambdaDiff_neg hε k)]; linarith [lambdaDiff_lt_neg_five_ninths hε k,
    show -(-5 / (9 * ε)) = 5 / (9 * ε) by ring], ?_⟩
  have hid := lambdaDiff_eq_rewriting_coeff hε hk c₂₁ c₂₂ hc
  have hcoeff_norm : ‖-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) / (lambdaDiff ε k : ℂ)‖ =
      (5 * |k|) / (3 * |lambdaDiff ε k|) := by
    rw [norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
      show ‖(5 / 3 : ℂ)‖ = (5 / 3 : ℝ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs]; ring
  calc |lambdaDiff ε k| = ‖(lambdaDiff ε k : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) / (lambdaDiff ε k : ℂ)) * c₂₁ + c₂₂‖ := by
        conv_lhs => rw [hid]
    _ ≤ ‖(-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) / (lambdaDiff ε k : ℂ)) * c₂₁‖ + ‖c₂₂‖ :=
        norm_add_le _ _
    _ = (5 * |k|) / (3 * |lambdaDiff ε k|) * ‖c₂₁‖ + ‖c₂₂‖ := by rw [norm_mul, hcoeff_norm]

private lemma lambdaDiff_add_inv_bound {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    0 ≤ lambdaDiff ε k + ε⁻¹ ∧ lambdaDiff ε k + ε⁻¹ ≤ (108 / 25 : ℝ) * k ^ 2 * ε := by
  by_cases hk : k = 0
  · subst hk; rw [lambdaDiff_zero]; norm_num
  · refine ⟨by linarith [neg_inv_lt_lambdaDiff hε hk], ?_⟩
    have hr := eval_gradCharPoly_lambdaDiff hε k; rw [eval_gradCharPoly] at hr
    set lam := lambdaDiff ε k
    have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_ne_zero (lambdaDiff_neg hε k).ne
    have hmul : lam ^ 2 * (lam + ε⁻¹) = k ^ 2 * -(3 * lam + 5 / 3 * ε⁻¹) := by linear_combination hr
    have hnum_le : -(3 * lam + 5 / 3 * ε⁻¹) ≤ (4 / 3 : ℝ) * ε⁻¹ := by
      linarith [neg_inv_lt_lambdaDiff hε hk]
    have hlam2_lb : 25 / (81 * ε ^ 2) ≤ lam ^ 2 := by
      have h59 : 5 / (9 * ε) ≤ -lam := by linarith [lambdaDiff_lt_neg_five_ninths hε k,
        show -(-5 / (9 * ε)) = 5 / (9 * ε) by ring]
      calc 25 / (81 * ε ^ 2) = (5 / (9 * ε)) ^ 2 := by ring
        _ ≤ (-lam) ^ 2 := pow_le_pow_left₀ (by positivity) h59 2
        _ = lam ^ 2 := by ring
    rw [show lam + ε⁻¹ = k ^ 2 * -(3 * lam + 5 / 3 * ε⁻¹) / lam ^ 2 from by
      rw [eq_div_iff hlam2_pos.ne', mul_comm, hmul]]
    calc k ^ 2 * -(3 * lam + 5 / 3 * ε⁻¹) / lam ^ 2 ≤ k ^ 2 * ((4 / 3 : ℝ) * ε⁻¹) / lam ^ 2 := by
          gcongr
      _ ≤ k ^ 2 * ((4 / 3 : ℝ) * ε⁻¹) / (25 / (81 * ε ^ 2)) := by gcongr
      _ = (108 / 25 : ℝ) * k ^ 2 * ε := by field_simp [hε.ne']; ring

private lemma tendsto_abs_lambdaDiff_atTop (k : ℝ) :
    Filter.Tendsto (fun ε ↦ |lambdaDiff ε k|) (𝓝[>] 0) Filter.atTop := by
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ (Filter.Tendsto.const_mul_atTop (by norm_num)
    tendsto_inv_nhdsGT_zero : Filter.Tendsto (fun ε : ℝ ↦ (5 / 9 : ℝ) * ε⁻¹) (𝓝[>] 0) Filter.atTop)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [abs_of_neg (lambdaDiff_neg hε k)]
  linarith [lambdaDiff_lt_neg_five_ninths hε k, show -(5 / 9 : ℝ) * ε⁻¹ = -5 / (9 * ε) by ring]

private lemma inv_lambdaDiff_lb {ε : ℝ} (hε : 0 < ε) (k : ℝ) : 5 / (9 * ε) ≤ |lambdaDiff ε k| := by
  rw [abs_of_neg (lambdaDiff_neg hε k)]
  linarith [lambdaDiff_lt_neg_five_ninths hε k, show -(-5 / (9 * ε)) = 5 / (9 * ε) by ring]

private lemma isBigO_inv_lambdaDiff (k : ℝ) :
    (fun ε ↦ (lambdaDiff ε k : ℂ)⁻¹) =O[𝓝[>] 0] (id : ℝ → ℝ) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨9 / 5, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hinv : |lambdaDiff ε k|⁻¹ ≤ (9 / 5 : ℝ) * ε :=
    (inv_anti₀ (by positivity) (inv_lambdaDiff_lb hε k)).trans_eq (by field_simp [hε.ne'])
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] using hinv

private lemma tendsto_atTop_sub_tendsto_nhds {f g : ℝ → ℝ} {l : Filter ℝ} {c : ℝ}
    (hf : Filter.Tendsto f l Filter.atTop) (hg : Filter.Tendsto g l (nhds c)) :
    Filter.Tendsto (fun x ↦ f x - g x) l Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro b
  filter_upwards [hf.eventually_ge_atTop (b + c + 1),
    hg.eventually (Iio_mem_nhds (by linarith : c < c + 1))] with x hfx hgx; linarith

/-- Dichotomy for any coefficients `c₂₁(ε), c₂₂(ε)` reproducing `λ₃ v₁` on `fastManifold ε k`
near `ε = 0⁺`: bounding `c₂₁` forces `‖c₂₂‖ → ∞` and `α = O(ε)`, whereas bounding `c₂₂` forces
`‖c₂₁‖ → ∞` and `α + ε⁻¹ = O(1)`. -/
theorem fast_rewriting_dichotomy {k : ℝ} (hk : k ≠ 0) {c₂₁ c₂₂ : ℝ → ℂ}
    (hc : ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ fastManifold ε k,
      c₂₁ ε * v 0 + c₂₂ ε * v 1 = (lambdaDiff ε k : ℂ) * v 1) :
    let alpha : ℝ → ℂ := fun ε ↦ (5 * (k : ℂ) / (3 * Complex.I * (lambdaDiff ε k : ℂ))) * c₂₁ ε
    (c₂₁ =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) →
      Filter.Tendsto (fun ε ↦ ‖c₂₂ ε‖) (𝓝[>] 0) Filter.atTop ∧ alpha =O[𝓝[>] 0] (id : ℝ → ℝ)) ∧
    (c₂₂ =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) → Filter.Tendsto (fun ε ↦ ‖c₂₁ ε‖) (𝓝[>] 0) Filter.atTop ∧
        (fun ε ↦ alpha ε + ((ε⁻¹ : ℝ) : ℂ)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) := by
  intro alpha
  have hcoeff_eq : ∀ᶠ ε in 𝓝[>] 0, c₂₂ ε = (lambdaDiff ε k : ℂ) - alpha ε := by
    filter_upwards [hc, self_mem_nhdsWithin] with ε hε_all (hε : 0 < ε)
    have hid := lambdaDiff_eq_rewriting_coeff hε hk (c₂₁ ε) (c₂₂ ε)
      (hε_all (eigVec ε k 2) (eigVec_two_mem_fastManifold ε k))
    have hI : (1 : ℂ) / Complex.I = -Complex.I := by
      rw [div_eq_iff Complex.I_ne_zero, neg_mul, Complex.I_mul_I, neg_neg]
    have halp : alpha ε = (-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) / (lambdaDiff ε k : ℂ)) *
        c₂₁ ε := by
      calc alpha ε = ((5 / 3 : ℂ) * (k : ℂ) / (lambdaDiff ε k : ℂ)) * ((1 : ℂ) / Complex.I) *
            c₂₁ ε := by dsimp only [alpha]; ring
        _ = (-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) / (lambdaDiff ε k : ℂ)) * c₂₁ ε := by
            rw [hI]; ring
    linear_combination -hid + halp
  constructor
  · intro hc1
    have haO : alpha =O[𝓝[>] 0] (id : ℝ → ℝ) := by
      have hconst : (fun _ : ℝ ↦ 5 * (k : ℂ) / (3 * Complex.I)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
        Asymptotics.isBigO_iff.mpr ⟨‖5 * (k : ℂ) / (3 * Complex.I)‖, .of_forall fun _ ↦ by simp⟩
      have hprod := (hconst.mul (isBigO_inv_lambdaDiff k)).mul hc1
      rw [show (fun ε ↦ (5 * (k : ℂ) / (3 * Complex.I)) * (lambdaDiff ε k : ℂ)⁻¹ * c₂₁ ε) =
        alpha from funext fun ε ↦ by dsimp only [alpha]; ring] at hprod
      simpa only [one_mul, mul_one] using hprod
    refine ⟨Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_atTop_sub_tendsto_nhds
      (tendsto_abs_lambdaDiff_atTop k)
      (by simpa using (haO.trans_tendsto continuous_id.continuousWithinAt).norm)), haO⟩
    filter_upwards [hcoeff_eq] with ε hε_eq; rw [hε_eq]
    have htr := norm_sub_norm_le (lambdaDiff ε k : ℂ) (alpha ε)
    rw [Complex.norm_real, Real.norm_eq_abs] at htr; linarith
  · intro hc2; obtain ⟨C, hC⟩ := hc2.bound
    have hC' : ∀ᶠ ε in 𝓝[>] 0, ‖c₂₂ ε‖ ≤ C := hC.mono fun ε hε ↦ by simpa using hε
    have hc1_atTop : Filter.Tendsto (fun ε ↦ ‖c₂₁ ε‖) (𝓝[>] 0) Filter.atTop := by
      refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ (((tendsto_atTop_sub_tendsto_nhds
        (tendsto_abs_lambdaDiff_atTop k) (tendsto_const_nhds (x := C))).atTop_mul_atTop₀
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
          (tendsto_abs_lambdaDiff_atTop k))).atTop_div_const (by positivity : 0 < 5 * |k|))
      filter_upwards [hc, hC', self_mem_nhdsWithin] with ε hε_all hεC (hε : 0 < ε)
      have hlb := (fast_rewriting_lower_bound hε hk (c₂₁ ε) (c₂₂ ε)
        (hε_all (eigVec ε k 2) (eigVec_two_mem_fastManifold ε k))).2
      have hlam_pos : 0 < |lambdaDiff ε k| := abs_pos.mpr (lambdaDiff_ne_zero hε k)
      have hsub : |lambdaDiff ε k| - C ≤ (5 * |k|) / (3 * |lambdaDiff ε k|) * ‖c₂₁ ε‖ := by linarith
      rw [div_le_iff₀ (by positivity : 0 < 5 * |k|)]
      calc (|lambdaDiff ε k| - C) * (3 * |lambdaDiff ε k|)
          ≤ ((5 * |k|) / (3 * |lambdaDiff ε k|) * ‖c₂₁ ε‖) * (3 * |lambdaDiff ε k|) := by gcongr
        _ = ‖c₂₁ ε‖ * (5 * |k|) := by field_simp [hlam_pos.ne']
    have hlam_inv_bigO : (fun ε ↦ ((lambdaDiff ε k + ε⁻¹ : ℝ) : ℂ)) =O[𝓝[>] 0]
        (fun _ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨(108 / 25 : ℝ) * k ^ 2, ?_⟩
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with
        ε (hε : 0 < ε) hε1
      have hbd := lambdaDiff_add_inv_bound hε k
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbd.1, norm_one, mul_one]
      calc lambdaDiff ε k + ε⁻¹ ≤ (108 / 25 : ℝ) * k ^ 2 * ε := hbd.2
        _ ≤ (108 / 25 : ℝ) * k ^ 2 * 1 := by gcongr; exact hε1.2.le
        _ = (108 / 25 : ℝ) * k ^ 2 := by ring
    refine ⟨hc1_atTop, (hc2.neg_left.add hlam_inv_bigO).congr' ?_ (.of_forall fun _ ↦ rfl)⟩
    filter_upwards [hcoeff_eq] with ε hε_eq; push_cast; linear_combination -hε_eq

/-- Boundedness impossibility (`\eqref{fastexpand}`): no choice of coefficients `c₂₁(ε), c₂₂(ε)`
reproducing `λ₃ v₁` on `fastManifold ε k` near `ε = 0⁺` can keep both `c₂₁` and `c₂₂` bounded. -/
theorem fast_rewriting_not_both_bounded {k : ℝ} (hk : k ≠ 0) {c₂₁ c₂₂ : ℝ → ℂ}
    (hc : ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ fastManifold ε k,
      c₂₁ ε * v 0 + c₂₂ ε * v 1 = (lambdaDiff ε k : ℂ) * v 1) :
    ¬ (c₂₁ =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) ∧ c₂₂ =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) := by
  rintro ⟨hc1, hc2⟩
  have htop := ((fast_rewriting_dichotomy hk hc).1 hc1).1; obtain ⟨C, hC⟩ := hc2.bound
  obtain ⟨ε, hge, hle⟩ := ((htop.eventually_ge_atTop (C + 1)).and
    (hC.mono fun ε hε ↦ by simpa using hε)).exists; linarith

/-- Entrywise unboundedness of any `2 × 2` closure matrix `M(ε)` reproducing
`(gradMatrix ε k *ᵥ v).castSucc` on `fastManifold ε k` near `ε = 0⁺`. -/
theorem fast_closure_matrix_entries_unbounded {k : ℝ} (hk : k ≠ 0)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hM : ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ fastManifold ε k,
      M ε *ᵥ (fun i : Fin 2 ↦ v i.castSucc) = fun i : Fin 2 ↦ (gradMatrix ε k *ᵥ v) i.castSucc) :
    ¬ ((fun ε ↦ M ε 1 0) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) ∧
      (fun ε ↦ M ε 1 1) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) := by
  refine fast_rewriting_not_both_bounded hk ?_
  filter_upwards [hM, self_mem_nhdsWithin] with ε hεM (hε : 0 < ε) v hv
  have hrow := congrFun (hεM v hv) 1; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hrow
  have hv_eig : gradMatrix ε k *ᵥ v = (lambdaDiff ε k : ℂ) • v := by
    obtain ⟨c, rfl⟩ := (mem_fastManifold_iff ε k v).mp hv
    rw [Matrix.mulVec_smul, gradMatrix_mulVec_eigVec hε hk 2, gradMode_two, smul_smul, mul_comm,
      ← smul_smul]
  rw [show (gradMatrix ε k *ᵥ v) (1 : Fin 2).castSucc = (lambdaDiff ε k : ℂ) * v 1 by
    rw [hv_eig, Fin.castSucc_one, Pi.smul_apply, smul_eq_mul]] at hrow
  simpa [Fin.castSucc_zero, Fin.castSucc_one] using hrow

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_entry_le (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hx2 : ‖x‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; fin_cases j <;> simp [x]
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have happly : (A *ᵥ x) i = A i j := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single j]
    · simp [x]
    · intro m hm; simp [x, Pi.single_eq_of_ne hm]
  rw [← happly]
  exact (PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ (Fin 2)) i).trans
    (by simpa [hx] using Matrix.l2_opNorm_mulVec A x)

open scoped Matrix.Norms.L2Operator in
/-- Matrix-norm unboundedness: under `Matrix.Norms.L2Operator`, no `2 × 2` closure matrix `M(ε)`
reproducing `(gradMatrix ε k *ᵥ v).castSucc` on `fastManifold ε k` near `ε = 0⁺` can stay bounded
(`O(1)`) as `ε → 0⁺`. -/
theorem fast_closure_matrix_unbounded {k : ℝ} (hk : k ≠ 0) {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ fastManifold ε k,
      M ε *ᵥ (fun i : Fin 2 ↦ v i.castSucc) = fun i : Fin 2 ↦ (gradMatrix ε k *ᵥ v) i.castSucc) :
    ¬ (M =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) := by
  intro hbd; obtain ⟨C, hC⟩ := hbd.bound
  exact fast_closure_matrix_entries_unbounded hk hM
    ⟨Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun ε hε ↦ (l2_opNorm_entry_le (M ε) 1 0).trans hε⟩,
     Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun ε hε ↦ (l2_opNorm_entry_le (M ε) 1 1).trans hε⟩⟩

end RewritingImpossibility

/-! ### 2. Frequency-Space Divergence of Decay Rates and Fast Trajectories -/

section FrequencyDivergence

/-- Divergence of the fast diffusion eigenvalue to `-∞` as `ε → 0⁺` for every `k : ℝ`. -/
theorem tendsto_lambdaDiff_atBot (k : ℝ) :
    Filter.Tendsto (fun ε ↦ lambdaDiff ε k) (𝓝[>] 0) Filter.atBot := by
  have hinv : Filter.Tendsto (fun ε : ℝ ↦ -(5 / 9 : ℝ) * ε⁻¹) (𝓝[>] 0) Filter.atBot := by
    simpa only [neg_mul] using Filter.tendsto_neg_atBot_iff.mpr
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero)
  refine Filter.tendsto_atBot_mono' (𝓝[>] 0) ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  linarith [lambdaDiff_lt_neg_five_ninths hε k, show -(5 / 9 : ℝ) * ε⁻¹ = -5 / (9 * ε) by ring]

/-- Explicit `2 × 2` fast trajectory `fastFreqTrajectory ε k u₀ t` solving `w' = fastDiagMatrix ε k
*ᵥ w` with initial velocity `u(0) = u₀` and compatible pressure `p(0) = -((5 / 3) i k / λ₃) u₀`. -/
def fastFreqTrajectory (ε k : ℝ) (u₀ : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  NormedSpace.exp (t • fastDiagMatrix ε k) *ᵥ fun i : Fin 2 ↦
    match i with | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * u₀ | 1 => u₀

/-- Definitional formula for `fastFreqTrajectory`. -/
theorem fastFreqTrajectory_def (ε k : ℝ) (u₀ : ℂ) (t : ℝ) : fastFreqTrajectory ε k u₀ t =
    NormedSpace.exp (t • fastDiagMatrix ε k) *ᵥ fun i : Fin 2 ↦ match i with
      | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * u₀ | 1 => u₀ := rfl

@[simp, grind =] theorem fastFreqTrajectory_apply (ε k : ℝ) (u₀ : ℂ) (t : ℝ) (i : Fin 2) :
    fastFreqTrajectory ε k u₀ t i = (NormedSpace.exp (t • fastDiagMatrix ε k) *ᵥ fun j : Fin 2 ↦
      match j with | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * u₀ | 1 => u₀)
      i := rfl

/-- Closed-form exponential-scaling representation of `fastFreqTrajectory`. -/
theorem fastFreqTrajectory_eq_exp_smul (ε k : ℝ) (u₀ : ℂ) (t : ℝ) :
    fastFreqTrajectory ε k u₀ t = Complex.exp ((t : ℂ) * (lambdaDiff ε k : ℂ)) • fun i : Fin 2 ↦
      match i with | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * u₀ | 1 => u₀ := by
  have hdiag : t • fastDiagMatrix ε k =
      Matrix.diagonal (fun _ : Fin 2 ↦ (t : ℂ) * (lambdaDiff ε k : ℂ)) := by
    ext i j; rw [Matrix.smul_apply, fastDiagMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [fastFreqTrajectory_def, hdiag, Matrix.exp_diagonal]; ext i
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- Initial pressure component of `fastFreqTrajectory`. -/
theorem fastFreqTrajectory_zero_zero (ε k : ℝ) (u₀ : ℂ) : fastFreqTrajectory ε k u₀ 0 0 =
    -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * u₀ := by
  rw [fastFreqTrajectory_eq_exp_smul]; simp

/-- Initial velocity component of `fastFreqTrajectory`. -/
theorem fastFreqTrajectory_zero_one (ε k : ℝ) (u₀ : ℂ) :
    fastFreqTrajectory ε k u₀ 0 1 = u₀ := by rw [fastFreqTrajectory_eq_exp_smul]; simp

private lemma ofReal_hasDerivAt_div (t : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 t :=
  Complex.ofRealCLM.hasFDerivAt.hasDerivAt

/-- Time derivative of `fastFreqTrajectory ε k u₀` satisfying `w' = fastDiagMatrix ε k *ᵥ w`. -/
theorem hasDerivAt_fastFreqTrajectory (ε k : ℝ) (u₀ : ℂ) (t : ℝ) :
    HasDerivAt (fastFreqTrajectory ε k u₀)
      (fastDiagMatrix ε k *ᵥ fastFreqTrajectory ε k u₀ t) t := by
  let w₀ : Fin 2 → ℂ := fun i : Fin 2 ↦
    match i with | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * u₀ | 1 => u₀
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (lambdaDiff ε k : ℂ)) (lambdaDiff ε k : ℂ) t := by
    simpa using (ofReal_hasDerivAt_div t).mul_const (lambdaDiff ε k : ℂ)
  refine ((((Complex.hasDerivAt_exp _).comp t hlin).smul_const w₀).congr_of_eventuallyEq
    (.of_forall fun r ↦ fastFreqTrajectory_eq_exp_smul ε k u₀ r)).congr_deriv ?_
  rw [fastDiagMatrix_mulVec, fastFreqTrajectory_eq_exp_smul, smul_smul, mul_comm]

/-- Lifting `fastFreqTrajectory ε k u₀` via `fastLift ε k` yields a genuine
`fastManifold`-valued solution of `IsGradFreqODESolution ε k` with initial velocity `u₀`. -/
theorem fastLift_fastFreqTrajectory_sol {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (u₀ : ℂ) :
    IsGradFreqODESolution ε k (fun t ↦ fastLift ε k (fastFreqTrajectory ε k u₀ t)) ∧
      (∀ t : ℝ, fastLift ε k (fastFreqTrajectory ε k u₀ t) ∈ fastManifold ε k) ∧
      fastLift ε k (fastFreqTrajectory ε k u₀ 0) 1 = u₀ := by
  have hlam : (lambdaDiff ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambdaDiff_ne_zero hε k)
  have hrel : (lambdaDiff ε k : ℂ) * fastFreqTrajectory ε k u₀ 0 0 =
      -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * fastFreqTrajectory ε k u₀ 0 1 := by
    rw [fastFreqTrajectory_zero_zero, fastFreqTrajectory_zero_one]; field_simp [hlam]
  have hsol := isGradFreqODESolution_fastLift_of_fastDiag hε hk
    (hasDerivAt_fastFreqTrajectory ε k u₀) hrel
  exact ⟨hsol.1, hsol.2, by simp [fastLift_apply]⟩

/-- For every `t > 0`, `fastFreqTrajectory ε k u₀ t → 0` exponentially as `ε → 0⁺`. -/
theorem tendsto_fastFreqTrajectory_zero_of_pos {k : ℝ} (hk : k ≠ 0) (u₀ : ℂ) {t : ℝ}
    (ht : 0 < t) : Filter.Tendsto (fun ε ↦ fastFreqTrajectory ε k u₀ t) (𝓝[>] 0) (nhds 0) := by
  have hhk : k ≠ 0 := hk; have hexp : Filter.Tendsto
      (fun ε ↦ Complex.exp ((t : ℂ) * (lambdaDiff ε k : ℂ))) (𝓝[>] 0) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, show (fun ε ↦ ‖Complex.exp ((t : ℂ) *
        (lambdaDiff ε k : ℂ))‖) = fun ε ↦ Real.exp (t * lambdaDiff ε k) from funext fun ε ↦ by
      rw [show (t : ℂ) * (lambdaDiff ε k : ℂ) = ((t * lambdaDiff ε k : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_ofReal]]
    exact Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atBot ht (tendsto_lambdaDiff_atBot k))
  have hinv_lam : Filter.Tendsto (fun ε ↦ (lambdaDiff ε k : ℂ)⁻¹) (𝓝[>] 0) (nhds 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atBot_zero.comp (tendsto_lambdaDiff_atBot k))
  have hw0 : Filter.Tendsto
      (fun ε ↦ -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * u₀) (𝓝[>] 0) (nhds 0) := by
    rw [show (fun ε ↦ -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * u₀) =
        fun ε ↦ -(5 / 3 * Complex.I * (k : ℂ) * u₀) * (lambdaDiff ε k : ℂ)⁻¹ from
      funext fun ε ↦ by ring]
    simpa only [mul_zero] using (tendsto_const_nhds (x := -(5 / 3 * Complex.I * (k : ℂ) * u₀))).mul
      hinv_lam
  rw [show (fun ε ↦ fastFreqTrajectory ε k u₀ t) = fun ε ↦
      Complex.exp ((t : ℂ) * (lambdaDiff ε k : ℂ)) • fun i : Fin 2 ↦
        match i with | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * u₀ | 1 => u₀
    from funext fun ε ↦ fastFreqTrajectory_eq_exp_smul ε k u₀ t, tendsto_pi_nhds]
  intro i; fin_cases i <;> [simpa using hexp.mul hw0; simpa using hexp.mul tendsto_const_nhds]

/-- For every `t < 0`, `k ≠ 0`, and `u₀ ≠ 0`, `‖fastFreqTrajectory ε k u₀ t‖ → +∞` as
`ε → 0⁺`. -/
theorem tendsto_norm_fastFreqTrajectory_atTop_of_neg {k : ℝ} (hk : k ≠ 0) {u₀ : ℂ}
    (hu₀ : u₀ ≠ 0) {t : ℝ} (ht : t < 0) :
    Filter.Tendsto (fun ε ↦ ‖fastFreqTrajectory ε k u₀ t‖) (𝓝[>] 0) Filter.atTop := by
  have hhk : k ≠ 0 := hk; have hexp := (Real.tendsto_exp_atTop.comp
    (Filter.Tendsto.const_mul_atBot_of_neg ht (tendsto_lambdaDiff_atBot k))).atTop_mul_const
    (norm_pos_iff.mpr hu₀)
  refine Filter.tendsto_atTop_mono (fun ε ↦ ?_) hexp
  have hval : ‖fastFreqTrajectory ε k u₀ t 1‖ = Real.exp (t * lambdaDiff ε k) * ‖u₀‖ := by
    rw [fastFreqTrajectory_eq_exp_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      show (t : ℂ) * (lambdaDiff ε k : ℂ) = ((t * lambdaDiff ε k : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  exact hval ▸ norm_le_pi_norm (fastFreqTrajectory ε k u₀ t) 1

/-- For `k ≠ 0` and `u₀ ≠ 0`, the norm of the initial time derivative
`‖deriv (fun t ↦ fastFreqTrajectory ε k u₀ t) 0‖` blows up to `+∞` as `ε → 0⁺`. -/
theorem tendsto_norm_deriv_fastFreqTrajectory_zero_atTop {k : ℝ} (hk : k ≠ 0) {u₀ : ℂ}
    (hu₀ : u₀ ≠ 0) : Filter.Tendsto (fun ε ↦ ‖deriv (fun t ↦ fastFreqTrajectory ε k u₀ t) 0‖)
      (𝓝[>] 0) Filter.atTop := by
  have _ := hk
  refine Filter.tendsto_atTop_mono (fun ε ↦ ?_)
    ((tendsto_abs_lambdaDiff_atTop k).atTop_mul_const (norm_pos_iff.mpr hu₀))
  have hval : ‖(deriv (fun t ↦ fastFreqTrajectory ε k u₀ t) 0) 1‖ = |lambdaDiff ε k| * ‖u₀‖ := by
    rw [(hasDerivAt_fastFreqTrajectory ε k u₀ 0).deriv, fastDiagMatrix_mulVec, Pi.smul_apply,
      smul_eq_mul, fastFreqTrajectory_zero_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hval ▸ norm_le_pi_norm _ 1

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r ↦ ‖f r‖ ^ 2) (2 * ((f s).re * f'.re + (f s).im * f'.im)) s := by
  have hadd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf).mul
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf)).add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf))
  rw [show (fun r ↦ ‖f r‖ ^ 2) = (⇑Complex.reCLM ∘ f) * (⇑Complex.reCLM ∘ f) +
      (⇑Complex.imCLM ∘ f) * (⇑Complex.imCLM ∘ f) from funext fun r ↦ by simp [Function.comp_def,
        Complex.sq_norm, Complex.normSq_apply]]
  refine hadd.congr_deriv ?_; simp; ring

/-- Energy conservation for any frequency-space Euler solution `IsEulerFreqODESolution k wE`:
`(3 / 5) ‖wE t 0‖² + ‖wE t 1‖² = (3 / 5) ‖wE 0 0‖² + ‖wE 0 1‖²`. -/
theorem isEulerFreqODESolution_energy_eq {k : ℝ} {wE : ℝ → Fin 2 → ℂ}
    (hwE : IsEulerFreqODESolution k wE) (t : ℝ) : (3 / 5 : ℝ) * ‖wE t 0‖ ^ 2 + ‖wE t 1‖ ^ 2 =
      (3 / 5 : ℝ) * ‖wE 0 0‖ ^ 2 + ‖wE 0 1‖ ^ 2 := by
  rw [isEulerFreqODESolution_def] at hwE
  let E : ℝ → ℝ := fun s ↦ (3 / 5 : ℝ) * ‖wE s 0‖ ^ 2 + ‖wE s 1‖ ^ 2
  have hderiv : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
    let p₀ : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 0
    let p₁ : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 1
    have h0 : HasDerivAt (fun r ↦ wE r 0) (-((5 / 3 : ℝ) : ℂ) * Complex.I * (k : ℂ) * wE s 1) s :=
      (p₀.hasFDerivAt.comp_hasDerivAt s (hwE s)).congr_deriv <| by
        change (eulerMatrix k *ᵥ wE s) 0 = _
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [eulerMatrix_apply]
    have h1 : HasDerivAt (fun r ↦ wE r 1) (-(Complex.I * (k : ℂ)) * wE s 0) s :=
      (p₁.hasFDerivAt.comp_hasDerivAt s (hwE s)).congr_deriv <| by
        change (eulerMatrix k *ᵥ wE s) 1 = _
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [eulerMatrix_apply]
    convert ((hasDerivAt_norm_sq_complex h0).const_mul (3 / 5 : ℝ)).add
      (hasDerivAt_norm_sq_complex h1) using 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Frequency-space non-convergence to Euler: for `k ≠ 0`, `u₀ ≠ 0`, `t > 0`, and any Euler
frequency trajectory `wE` with initial velocity `wE 0 1 = u₀`, `fastFreqTrajectory ε k u₀ t`
does not converge to `wE t` as `ε → 0⁺`. -/
theorem fastFreqTrajectory_not_tendsto_euler {k : ℝ} (hk : k ≠ 0) {u₀ : ℂ} (hu₀ : u₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) {wE : ℝ → Fin 2 → ℂ} (hwE : IsEulerFreqODESolution k wE)
    (hwE0 : wE 0 1 = u₀) : ¬ Filter.Tendsto (fun ε ↦ fastFreqTrajectory ε k u₀ t) (𝓝[>] 0)
      (nhds (wE t)) := by
  intro htend
  have hw_zero := tendsto_nhds_unique htend (tendsto_fastFreqTrajectory_zero_of_pos hk u₀ ht)
  have he := isEulerFreqODESolution_energy_eq hwE t; rw [hw_zero, Pi.zero_apply, norm_zero, hwE0]
    at he
  have hpos : 0 < (3 / 5 : ℝ) * ‖wE 0 0‖ ^ 2 + ‖u₀‖ ^ 2 := by
    have hu_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀)
    linarith [show 0 ≤ (3 / 5 : ℝ) * ‖wE 0 0‖ ^ 2 by positivity]
  norm_num at he; linarith

section MatrixExpTwo
open scoped Matrix.Norms.L2Operator

private noncomputable def mulVecCLM2 :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  let f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
    { toFun := fun M ↦
        let g : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) :=
          { toFun := fun v ↦ M *ᵥ v, map_add' := Matrix.mulVec_add M
            map_smul' := fun r v ↦ by
              ext i; simp [Matrix.mulVec, dotProduct, Complex.real_smul, mul_left_comm] }
        g.toContinuousLinearMap
      map_add' := fun A B ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun r A ↦ by
        ext v i; simp [Matrix.mulVec, dotProduct, Complex.real_smul, mul_assoc] }
  f.toContinuousLinearMap

private lemma isNavierStokesFreqODESolution_eq_exp_mulVec (ε k : ℝ) {w : ℝ → Fin 2 → ℂ}
    (hw : IsNavierStokesFreqODESolution ε k w) (t : ℝ) :
    w t = NormedSpace.exp (t • navierStokesMatrix ε k) *ᵥ w 0 := by
  rw [isNavierStokesFreqODESolution_def] at hw
  let A := navierStokesMatrix ε k
  let z : ℝ → Fin 2 → ℂ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ w s
  have hderiv : ∀ s : ℝ, HasDerivAt z 0 s := fun s ↦ by
    have hE : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
        (NormedSpace.exp ((-s) • A) * (-A)) s := by
      simpa [Function.comp_def, Complex.coe_smul, smul_neg, neg_smul] using
        (hasDerivAt_exp_smul_const (-A) (s : ℂ)).scomp s (ofReal_hasDerivAt_div s)
    refine ((mulVecCLM2.hasFDerivAt.comp_hasDerivAt s hE).clm_apply (hw s)).congr_deriv ?_
    change (NormedSpace.exp ((-s) • A) * (-A)) *ᵥ w s + NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ w s) = 0
    rw [Matrix.mul_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hz0 : z 0 = w 0 := by
    simp only [z, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  have hexp_inv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc w t = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) *ᵥ w t := by
        rw [hexp_inv, Matrix.one_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ z t := by rw [← Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ w 0 := by rw [hconst, hz0]

/-- Frequency-space non-convergence to Navier--Stokes: for `k ≠ 0`, `u₀ ≠ 0`, `t > 0`, and any
family of Navier--Stokes solutions `wNS ε` with fixed initial data `w₀` satisfying `w₀ 1 = u₀`,
`fastFreqTrajectory ε k u₀ t - wNS ε t` does not converge to `0` as `ε → 0⁺`. -/
theorem fastFreqTrajectory_not_tendsto_navierStokes {k : ℝ} (hk : k ≠ 0) {u₀ : ℂ} (hu₀ : u₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) {w₀ : Fin 2 → ℂ} (hw₀ : w₀ 1 = u₀)
    {wNS : ℝ → ℝ → Fin 2 → ℂ}
    (hwNS : ∀ ε : ℝ, 0 < ε → IsNavierStokesFreqODESolution ε k (wNS ε) ∧ wNS ε 0 = w₀) :
    ¬ Filter.Tendsto (fun ε ↦ fastFreqTrajectory ε k u₀ t - wNS ε t) (𝓝[>] 0) (nhds 0) := by
  intro htend; have hfast0 := tendsto_fastFreqTrajectory_zero_of_pos hk u₀ ht
  have hwNS_lim : Filter.Tendsto (fun ε ↦ wNS ε t) (𝓝[>] 0)
      (nhds (NormedSpace.exp (t • eulerMatrix k) *ᵥ w₀)) := by
    let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℂ _
    have hmat : Continuous (fun ε : ℝ ↦ navierStokesMatrix ε k) := continuous_pi fun i ↦
      continuous_pi fun j ↦ by fin_cases i <;> fin_cases j <;> simp only [navierStokesMatrix_apply,
        Fin.zero_eta, Fin.isValue, Fin.mk_one] <;> fun_prop
    have hcont_mat : Continuous (fun ε : ℝ ↦ t • navierStokesMatrix ε k) :=
      (continuous_const : Continuous fun _ : ℝ ↦ t).smul hmat
    have h0 : navierStokesMatrix 0 k = eulerMatrix k := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [navierStokesMatrix_apply, eulerMatrix_apply]
    have hcont_mulVec : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M *ᵥ w₀) :=
      continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fun_prop
    have hlim := ((hcont_mulVec.comp (NormedSpace.exp_continuous.comp hcont_mat)).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    dsimp only [Function.comp_def] at hlim; rw [h0] at hlim
    refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨hsol, hinit⟩ := hwNS ε hε
    rw [isNavierStokesFreqODESolution_eq_exp_mulVec ε k hsol t, hinit]
  have heq0 := tendsto_nhds_unique (hfast0.sub hwNS_lim) htend
  have heul_zero : eulerFreqFlow (fun _ ↦ w₀) t k = 0 := by
    rw [eulerFreqFlow_def]; simpa [sub_eq_zero] using heq0.symm
  have he := eulerFreqFlow_energy_eq (fun _ ↦ w₀) t k
  rw [heul_zero, Pi.zero_apply, norm_zero, hw₀] at he
  have hpos : 0 < (3 / 5 : ℝ) * ‖w₀ 0‖ ^ 2 + ‖u₀‖ ^ 2 := by
    have hu_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀)
    linarith [show 0 ≤ (3 / 5 : ℝ) * ‖w₀ 0‖ ^ 2 by positivity]
  norm_num at he; linarith

end MatrixExpTwo

end FrequencyDivergence

/-! ### 3. Physical-Space PDE Non-Hydrodynamic Divergence -/

section PhysicalPDEDivergence

/-- Initial frequency-space profile `fastInitialSpec ε uHat₀ k` lifting a velocity spectrum
`uHat₀ : ℝ → ℂ` onto `fastManifold ε k` for every `k ≠ 0` (and `0` at `k = 0`). -/
def fastInitialSpec (ε : ℝ) (uHat₀ : ℝ → ℂ) (k : ℝ) : Fin 3 → ℂ :=
  if k = 0 then 0 else fastLift ε k fun i : Fin 2 ↦ match i with
    | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * uHat₀ k | 1 => uHat₀ k

/-- Definitional formula for `fastInitialSpec`. -/
theorem fastInitialSpec_def (ε : ℝ) (uHat₀ : ℝ → ℂ) (k : ℝ) : fastInitialSpec ε uHat₀ k =
    if k = 0 then 0 else fastLift ε k fun i : Fin 2 ↦ match i with
      | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * uHat₀ k | 1 => uHat₀ k :=
  rfl

@[simp, grind =] theorem fastInitialSpec_apply (ε : ℝ) (uHat₀ : ℝ → ℂ) (k : ℝ) (i : Fin 3) :
    fastInitialSpec ε uHat₀ k i = if k = 0 then (0 : ℂ) else (fastLift ε k fun j : Fin 2 ↦
      match j with
      | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) * uHat₀ k | 1 => uHat₀ k) i :=
  by rw [fastInitialSpec_def]; split_ifs <;> rfl

/-- Physical-space non-hydrodynamic Grad solution synthesized from `fastInitialSpec ε uHat₀`. -/
def fastPDESol (ε : ℝ) (uHat₀ : ℝ → ℂ) (i : Fin 3) (t x : ℝ) : ℝ :=
  gradSynthReal ε (fastInitialSpec ε uHat₀) i t x

/-- Definitional formula for `fastPDESol`. -/
theorem fastPDESol_def (ε : ℝ) (uHat₀ : ℝ → ℂ) (i : Fin 3) (t x : ℝ) : fastPDESol ε uHat₀ i t x =
    gradSynthReal ε (fastInitialSpec ε uHat₀) i t x := rfl

@[simp, grind =] theorem fastPDESol_apply (ε : ℝ) (uHat₀ : ℝ → ℂ) (i : Fin 3) (t x : ℝ) :
    fastPDESol ε uHat₀ i t x = gradSynthReal ε (fastInitialSpec ε uHat₀) i t x := rfl

/-- Continuity of `k ↦ lambdaDiff ε k` on `ℝ` for every `ε : ℝ`. -/
theorem continuous_lambdaDiff (ε : ℝ) : Continuous (lambdaDiff ε) := by
  rw [show lambdaDiff ε = fun k : ℝ ↦ (3 * ε)⁻¹ * (Real.signedCbrt (-1 - 9 * k ^ 2 * ε ^ 2 +
      3 * ε * Real.sqrt (gradDiscPoly ε k)) + Real.signedCbrt (-1 - 9 * k ^ 2 * ε ^ 2 -
      3 * ε * Real.sqrt (gradDiscPoly ε k)) - 1) from funext (lambdaDiff_def ε)]
  have hsqrt : Continuous (fun k : ℝ ↦ Real.sqrt (gradDiscPoly ε k)) :=
    Real.continuous_sqrt.comp (by rw [show gradDiscPoly ε = fun k : ℝ ↦ 5 * k ^ 2 -
      18 * k ^ 4 * ε ^ 2 + 81 * k ^ 6 * ε ^ 4 from funext (gradDiscPoly_def ε)]; fun_prop)
  have hq : Continuous fun k : ℝ ↦ -1 - 9 * k ^ 2 * ε ^ 2 := by fun_prop
  exact continuous_const.mul (((Real.continuous_signedCbrt.comp (hq.add
    (continuous_const.mul hsqrt))).add (Real.continuous_signedCbrt.comp (hq.sub
    (continuous_const.mul hsqrt)))).sub continuous_const)

/-- For `0 < ε` and `k ≠ 0`, `fastInitialSpec ε uHat₀ k` lies in `fastManifold ε k`. -/
theorem fastInitialSpec_mem_fastManifold {ε : ℝ} (hε : 0 < ε) (uHat₀ : ℝ → ℂ) {k : ℝ}
    (hk : k ≠ 0) : fastInitialSpec ε uHat₀ k ∈ fastManifold ε k := by
  rw [fastInitialSpec_def, ite_eq_right hk]; refine fastLift_mem_fastManifold hε hk ?_
  have hlam : (lambdaDiff ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambdaDiff_ne_zero hε k)
  dsimp only; field_simp [hlam]

private lemma fastInitialSpec_eq_zero_of_lt_abs (ε : ℝ) {R : ℝ} {uHat₀ : ℝ → ℂ}
    (hu_supp : ∀ k : ℝ, R < |k| → uHat₀ k = 0) {k : ℝ} (hk : R < |k|) :
    fastInitialSpec ε uHat₀ k = 0 := by
  by_cases hk0 : k = 0
  · rw [fastInitialSpec_def, ite_eq_left hk0]
  · ext i; rw [fastInitialSpec_apply, ite_eq_right hk0, hu_supp k hk]
    fin_cases i <;> simp [fastLift_apply]

/-- Hermitian symmetry `uHat₀(-k) = star (uHat₀ k)` is preserved by `fastInitialSpec`. -/
theorem fastInitialSpec_conj_symm (ε : ℝ) {uHat₀ : ℝ → ℂ}
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k)) (k : ℝ) (i : Fin 3) :
    fastInitialSpec ε uHat₀ (-k) i = star (fastInitialSpec ε uHat₀ k i) := by
  by_cases hk : k = 0
  · subst hk; simp [fastInitialSpec_apply]
  · have hneg : -k ≠ 0 := neg_ne_zero.mpr hk
    have hcoeff1 : star (Complex.I * eigCoeffB ε k 2) = Complex.I * eigCoeffB ε (-k) 2 := by
      simpa only [eigVec_one] using eigVec_two_conj_symm ε k 1
    rw [fastInitialSpec_apply, ite_eq_right hneg, fastInitialSpec_apply, ite_eq_right hk]
    fin_cases i
    · simp only [fastLift_apply, Complex.star_def, map_neg, map_mul, map_div₀, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal, lambdaDiff_neg_k, Complex.ofReal_neg]
      rw [← Complex.star_def, hu_conj k]; ring
    · simpa only [fastLift_apply] using hu_conj k
    · simp only [fastLift_apply, star_mul, star_inv₀, hcoeff1]; rw [hu_conj k]; ring

private lemma fastInitialSpec_eq_coeff_mul (ε : ℝ) (uHat₀ : ℝ → ℂ) (k : ℝ) (i : Fin 3) :
    fastInitialSpec ε uHat₀ k i = (if k = 0 then (0 : ℂ) else match i with
      | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) | 1 => 1
      | 2 => (Complex.I * eigCoeffB ε k 2)⁻¹) * uHat₀ k := by
  by_cases hk : k = 0
  · simp [hk, fastInitialSpec_apply]
  · rw [fastInitialSpec_apply, ite_eq_right hk, ite_eq_right hk]
    fin_cases i <;> simp [fastLift_apply, mul_assoc]

/-- Measurability preservation for `fastInitialSpec`. -/
theorem aestronglyMeasurable_fastInitialSpec (ε : ℝ) {uHat₀ : ℝ → ℂ}
    (hu_meas : AEStronglyMeasurable uHat₀ volume) :
    AEStronglyMeasurable (fastInitialSpec ε uHat₀) volume := by
  rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]; intro i
  have hlam : Measurable (fun k : ℝ ↦ (lambdaDiff ε k : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_lambdaDiff ε).measurable
  have hb : Measurable (fun k : ℝ ↦ eigCoeffB ε k 2) := by
    rw [show (fun k : ℝ ↦ eigCoeffB ε k 2) = fun k : ℝ ↦ (3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) *
        (1 + (ε : ℂ) * (lambdaDiff ε k : ℂ)) from funext fun k ↦ by
      rw [eigCoeffB_apply, gradMode_two]]
    exact (measurable_const.div (measurable_const.mul Complex.continuous_ofReal.measurable)).mul
      (measurable_const.add (measurable_const.mul hlam))
  have hcoeff_meas : Measurable fun k : ℝ ↦ if k = 0 then (0 : ℂ) else match i with
      | 0 => -(5 / 3 * Complex.I * (k : ℂ) / (lambdaDiff ε k : ℂ)) | 1 => 1
      | 2 => (Complex.I * eigCoeffB ε k 2)⁻¹ := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_; fin_cases i
    · exact ((measurable_const.mul Complex.continuous_ofReal.measurable).div hlam).neg
    · exact measurable_const
    · exact (measurable_const.mul hb).inv
  exact ((hcoeff_meas.aestronglyMeasurable.mul hu_meas).congr
    (.of_forall fun k ↦ (fastInitialSpec_eq_coeff_mul ε uHat₀ k i).symm)).aemeasurable

/-- Uniform boundedness of `fastInitialSpec ε uHat₀` when `0 < ε`, `0 < r ≤ R`, and `uHat₀` is
bounded and vanishes outside `{k | r ≤ |k| ∧ |k| ≤ R}`. -/
theorem exists_bound_fastInitialSpec {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0) :
    ∃ M : ℝ, ∀ k : ℝ, ‖fastInitialSpec ε uHat₀ k‖ ≤ M := by
  let S : Set ℝ := Set.Icc (-R) (-r) ∪ Set.Icc r R
  have hS_mem : ∀ k : ℝ, r ≤ |k| ∧ |k| ≤ R → k ∈ S := fun k ⟨hl, hu⟩ ↦ by
    rcases le_or_gt 0 k with hk0 | hk0
    · exact Or.inr ⟨by rwa [abs_of_nonneg hk0] at hl, by rwa [abs_of_nonneg hk0] at hu⟩
    · rw [abs_of_neg hk0] at hl hu; exact Or.inl ⟨by linarith, by linarith⟩
  have hS_ne0 : ∀ k ∈ S, k ≠ 0 := fun k hk h0 ↦ by
    subst h0; rcases hk with ⟨_, hle⟩ | ⟨hle, _⟩ <;> linarith
  have hlam_cont := Complex.continuous_ofReal.comp (continuous_lambdaDiff ε)
  have hb_contOn : ContinuousOn (fun k : ℝ ↦ eigCoeffB ε k 2) S := by
    rw [show (fun k : ℝ ↦ eigCoeffB ε k 2) = fun k : ℝ ↦ (3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) *
        (1 + (ε : ℂ) * (lambdaDiff ε k : ℂ)) from funext fun k ↦ by
      rw [eigCoeffB_apply, gradMode_two]]
    exact (continuousOn_const.div (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
      fun k hk ↦ mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hε.ne'))
        (Complex.ofReal_ne_zero.mpr (hS_ne0 k hk))).mul
      (continuousOn_const.add (continuousOn_const.mul hlam_cont.continuousOn))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.union isCompact_Icc).exists_bound_of_continuousOn
    ((continuous_const.mul Complex.continuous_ofReal).div hlam_cont
      fun k ↦ Complex.ofReal_ne_zero.mpr (lambdaDiff_ne_zero hε k)).neg.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.union isCompact_Icc).exists_bound_of_continuousOn
    ((continuousOn_const.mul hb_contOn).inv₀ fun k hk ↦
      mul_ne_zero Complex.I_ne_zero (eigCoeffB_two_ne_zero hε (hS_ne0 k hk)))
  have hr_mem : r ∈ S := hS_mem r ⟨by rw [abs_of_pos hr], by rw [abs_of_pos hr]; exact hrR⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ r hr_mem)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ r hr_mem)
  have hC_nn : 0 ≤ C := (norm_nonneg (uHat₀ 0)).trans (hu_bdd 0)
  refine ⟨max M₀ (max 1 M₂) * C, fun k ↦ ?_⟩
  by_cases hsupp : r ≤ |k| ∧ |k| ≤ R
  · have hkS := hS_mem k hsupp
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [fastInitialSpec_eq_coeff_mul, ite_eq_right (hS_ne0 k hkS), norm_mul]
    refine mul_le_mul ?_ (hu_bdd k) (norm_nonneg _) (by positivity)
    fin_cases i
    · exact (hM₀ k hkS).trans (le_max_left _ _)
    · simp [(le_max_left (1 : ℝ) M₂).trans (le_max_right M₀ _)]
    · exact (hM₂ k hkS).trans ((le_max_right (1 : ℝ) M₂).trans (le_max_right M₀ _))
  · have hspec0 : fastInitialSpec ε uHat₀ k = 0 := by
      by_cases hk0 : k = 0
      · rw [fastInitialSpec_def, ite_eq_left hk0]
      · ext i; rw [fastInitialSpec_eq_coeff_mul, hu_supp k hsupp, mul_zero, Pi.zero_apply]
    rw [hspec0, norm_zero]; positivity

private lemma fastInitialSpec_supp_R (ε : ℝ) {r R : ℝ} {uHat₀ : ℝ → ℂ}
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0) :
    ∀ k : ℝ, R < |k| → fastInitialSpec ε uHat₀ k = 0 := fun _ hk ↦
  fastInitialSpec_eq_zero_of_lt_abs ε (fun m hm ↦ hu_supp m fun h ↦ not_lt_of_ge h.2 hm) hk

/-- Square-integrability of `fastInitialSpec ε uHat₀` under bounded compact annular support. -/
theorem memLp_two_fastInitialSpec {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume)
    (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0) :
    MemLp (fastInitialSpec ε uHat₀) 2 volume := by
  obtain ⟨M, hM⟩ := exists_bound_fastInitialSpec hε hr hrR hu_bdd hu_supp
  exact memLp_two_of_bdd_of_vanish (aestronglyMeasurable_fastInitialSpec ε hu_meas) hM
    (fastInitialSpec_supp_R ε hu_supp)

/-- Integrability of `fastInitialSpec ε uHat₀` under bounded compact annular support. -/
theorem integrable_fastInitialSpec {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume) (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0) :
    Integrable (fastInitialSpec ε uHat₀) volume := integrable_of_memLp_two_of_vanish
  (memLp_two_fastInitialSpec hε hr hrR hu_meas hu_bdd hu_supp) (fastInitialSpec_supp_R ε hu_supp)

/-- Exact closed form of `gradFreqFlow` on `fastInitialSpec ε uHat₀`. -/
theorem gradFreqFlow_fastInitialSpec {ε : ℝ} (hε : 0 < ε) (uHat₀ : ℝ → ℂ) (t k : ℝ) :
    gradFreqFlow ε (fastInitialSpec ε uHat₀) t k =
      Complex.exp ((t : ℂ) * (lambdaDiff ε k : ℂ)) • fastInitialSpec ε uHat₀ k := by
  by_cases hk : k = 0
  · subst hk; rw [gradFreqFlow_def, fastInitialSpec_def, ite_eq_left rfl, Matrix.mulVec_zero,
      smul_zero]
  · obtain ⟨c, hc⟩ := (mem_fastManifold_iff ε k _).mp (fastInitialSpec_mem_fastManifold hε uHat₀ hk)
    rw [gradFreqFlow_def, hc, Matrix.mulVec_smul, exp_smul_gradMatrix_mulVec_eigVec hε hk t 2,
      gradMode_two, smul_smul, mul_comm c, ← smul_smul]

/-- Every wave-number mode of `gradFreqFlow ε (fastInitialSpec ε uHat₀)` stays in
`fastManifold ε k` for all `t : ℝ`. -/
theorem gradFreqFlow_fastInitialSpec_mem_fastManifold {ε : ℝ} (hε : 0 < ε) (uHat₀ : ℝ → ℂ)
    (t : ℝ) {k : ℝ} (hk : k ≠ 0) :
    gradFreqFlow ε (fastInitialSpec ε uHat₀) t k ∈ fastManifold ε k := by
  rw [gradFreqFlow_fastInitialSpec hε uHat₀ t k]
  exact Submodule.smul_mem _ _ (fastInitialSpec_mem_fastManifold hε uHat₀ hk)

/-- Velocity frequency component of `gradFreqFlow ε (fastInitialSpec ε uHat₀)`. -/
theorem gradFreqFlow_fastInitialSpec_one {ε : ℝ} (hε : 0 < ε) {uHat₀ : ℝ → ℂ} (hu0 : uHat₀ 0 = 0)
    (t k : ℝ) : gradFreqFlow ε (fastInitialSpec ε uHat₀) t k 1 =
      Complex.exp ((t : ℂ) * (lambdaDiff ε k : ℂ)) * uHat₀ k := by
  rw [gradFreqFlow_fastInitialSpec hε uHat₀ t k, Pi.smul_apply, smul_eq_mul]; by_cases hk : k = 0
  · subst hk; simp [fastInitialSpec_apply, hu0]
  · rw [fastInitialSpec_apply, ite_eq_right hk]; simp

/-- For `0 < ε`, `0 < r ≤ R`, and bounded measurable Hermitian-symmetric `uHat₀` supported in
`{k | r ≤ |k| ∧ |k| ≤ R}`, `(fastPDESol ε uHat₀ 0, fastPDESol ε uHat₀ 1, fastPDESol ε uHat₀ 2)`
is a classical physical-space solution of `IsGradPDESolution ε`. -/
theorem isGradPDESolution_fastPDESol {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume) (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0)
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k)) : IsGradPDESolution ε
      (fastPDESol ε uHat₀ 0) (fastPDESol ε uHat₀ 1) (fastPDESol ε uHat₀ 2) :=
  isGradPDESolution_gradSynthReal_of_memLp (memLp_two_fastInitialSpec hε hr hrR hu_meas hu_bdd
    hu_supp) (fastInitialSpec_supp_R ε hu_supp) (fastInitialSpec_conj_symm ε hu_conj)

/-- Every spatial slice of `fastPDESol` is `R`-band-limited. -/
theorem isRealBandLimited_fastPDESol {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume) (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0)
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k)) (i : Fin 3) (t : ℝ) :
    MeasureTheory.IsRealBandLimited R (fastPDESol ε uHat₀ i t) := isRealBandLimited_gradSynthReal
  (hr.le.trans hrR) (memLp_two_fastInitialSpec hε hr hrR hu_meas hu_bdd hu_supp)
  (fastInitialSpec_supp_R ε hu_supp) (fastInitialSpec_conj_symm ε hu_conj) i t

/-- Every spatial slice of `fastPDESol` is smooth (`C^m` for every `m : ℕ`). -/
theorem contDiff_fastPDESol {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume) (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0)
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k)) (i : Fin 3) (t : ℝ) (m : ℕ) :
    ContDiff ℝ m (fastPDESol ε uHat₀ i t) := contDiff_gradSynthReal (hr.le.trans hrR)
  (memLp_two_fastInitialSpec hε hr hrR hu_meas hu_bdd hu_supp) (fastInitialSpec_supp_R ε hu_supp)
  (fastInitialSpec_conj_symm ε hu_conj) i t m

/-- The initial physical velocity `x ↦ fastPDESol ε uHat₀ 1 0 x` is independent of `ε` and
equals `(MeasureTheory.bochnerFourierInv uHat₀ x).re`. -/
theorem fastPDESol_velocity_zero_independent (ε : ℝ) {r R : ℝ} (hr : 0 < r) {uHat₀ : ℝ → ℂ}
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0) (x : ℝ) :
    fastPDESol ε uHat₀ 1 0 x = (MeasureTheory.bochnerFourierInv uHat₀ x).re := by
  have hu0 : uHat₀ 0 = 0 := hu_supp 0 fun h ↦ by simp at h; linarith [h.1]
  have hfun : (fun k : ℝ ↦ gradFreqFlow ε (fastInitialSpec ε uHat₀) 0 k 1) = uHat₀ := by
    ext k; rw [gradFreqFlow_zero]; by_cases hk : k = 0
    · subst hk; simp [fastInitialSpec_apply, hu0]
    · rw [fastInitialSpec_apply, ite_eq_right hk]; simp
  rw [fastPDESol_apply, gradSynthReal_apply, hfun]

section FlowHelpers
open scoped Matrix.Norms.L2Operator

private lemma continuous_gradMatrix_div (ε : ℝ) : Continuous (gradMatrix ε) := continuous_pi fun a ↦
  continuous_pi fun b ↦ by fin_cases a <;> fin_cases b <;> simp only [gradMatrix_apply,
    Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

private lemma continuous_exp_gradMatrix (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ NormedSpace.exp (p.1 • gradMatrix ε p.2)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp
    (continuous_fst.smul ((continuous_gradMatrix_div ε).comp continuous_snd))

private lemma aestronglyMeasurable_gradFreqFlow {ε : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (s : ℝ) (i : Fin 3) :
    AEStronglyMeasurable (fun k : ℝ ↦ gradFreqFlow ε y₀ s k i) volume := by
  have hcont : Continuous (fun k : ℝ ↦ NormedSpace.exp (s • gradMatrix ε k)) :=
    (continuous_exp_gradMatrix ε).comp (continuous_const.prodMk continuous_id)
  rw [show (fun k : ℝ ↦ gradFreqFlow ε y₀ s k i) = fun k : ℝ ↦ ∑ j : Fin 3,
      NormedSpace.exp (s • gradMatrix ε k) i j * y₀ k j from funext fun k ↦ by
        rw [gradFreqFlow_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ((continuous_apply j).comp
    ((continuous_apply i).comp hcont)).aestronglyMeasurable.mul
    ((continuous_apply j).comp_aestronglyMeasurable hy₂.aestronglyMeasurable)

private lemma l2_opNorm_mulVec_pi3 (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) (i : Fin 3) :
    ‖(A *ᵥ v) i‖ ≤ Real.sqrt 3 * ‖A‖ * ‖v‖ := by
  have h3 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))‖ ≤ Real.sqrt 3 * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]
    calc ∑ j : Fin 3, ‖v j‖ ^ 2 ≤ ∑ _j : Fin 3, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
      _ = 3 * ‖v‖ ^ 2 := by simp
  calc ‖(A *ᵥ v) i‖ ≤ ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 3))‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 3)) i
    _ ≤ ‖A‖ * (Real.sqrt 3 * ‖v‖) := (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)).trans
        (mul_le_mul_of_nonneg_left h3 (norm_nonneg A))
    _ = Real.sqrt 3 * ‖A‖ * ‖v‖ := by ring

private lemma integrable_gradSynthReal_sq {ε R : ℝ} (hR : 0 ≤ R) {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i)) (i : Fin 3) (t : ℝ) :
    Integrable (fun x : ℝ ↦ gradSynthReal ε y₀ i t x ^ 2) volume := by
  have hm := (isRealBandLimited_gradSynthReal (ε := ε) hR hy₂ hy_supp hy_conj i t).memLp_two
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm

private lemma integrable_gradFreqFlow_norm_sq {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0) (i : Fin 3) (t : ℝ) :
    Integrable (fun k : ℝ ↦ ‖gradFreqFlow ε y₀ t k i‖ ^ 2) volume := by
  have hmeas := aestronglyMeasurable_gradFreqFlow (ε := ε) hy₂ t i
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -max R 0) (b := max R 0)).exists_bound_of_continuousOn
    ((continuous_exp_gradMatrix ε).comp (continuous_const.prodMk continuous_id :
      Continuous fun k : ℝ ↦ (t, k))).continuousOn
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by linarith [le_max_right R 0],
    le_max_right R 0⟩)
  refine (((memLp_two_iff_integrable_sq_norm hy₂.aestronglyMeasurable).mp hy₂).const_mul
    ((Real.sqrt 3 * C) ^ 2)).mono' (hmeas.norm.pow 2) (.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hk : |k| ≤ max R 0
  · have hpi : ‖gradFreqFlow ε y₀ t k i‖ ≤ Real.sqrt 3 * C * ‖y₀ k‖ := by
      rw [gradFreqFlow_apply]
      exact (l2_opNorm_mulVec_pi3 _ _ i).trans (by gcongr; exact hC k (abs_le.mp hk))
    calc ‖gradFreqFlow ε y₀ t k i‖ ^ 2 ≤ (Real.sqrt 3 * C * ‖y₀ k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hpi 2
      _ = (Real.sqrt 3 * C) ^ 2 * ‖y₀ k‖ ^ 2 := by ring
  · rw [gradFreqFlow_eq_zero_of_lt_abs hy_supp (lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hk)),
      Pi.zero_apply, norm_zero, zero_pow two_ne_zero]; positivity

end FlowHelpers

/-- Exponential `L²` decay of the fast physical-space Grad solution for `t ≥ 0` at rate
`exp (-(10 * t) / (9 * ε))`. -/
theorem fastPDESol_L2_decay {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume) (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0)
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : ℝ, fastPDESol ε uHat₀ 1 t x ^ 2 ≤
      Real.exp (-(10 * t) / (9 * ε)) * ∫ x : ℝ, fastPDESol ε uHat₀ 1 0 x ^ 2) ∧
    (∫ x : ℝ, (3 / 5 : ℝ) * fastPDESol ε uHat₀ 0 t x ^ 2 + fastPDESol ε uHat₀ 1 t x ^ 2 ≤
      Real.exp (-(10 * t) / (9 * ε)) *
        ∫ x : ℝ, (3 / 5 : ℝ) * fastPDESol ε uHat₀ 0 0 x ^ 2 + fastPDESol ε uHat₀ 1 0 x ^ 2) := by
  have hy₂ := memLp_two_fastInitialSpec hε hr hrR hu_meas hu_bdd hu_supp
  have hsupp := fastInitialSpec_supp_R ε hu_supp; have hconj := fastInitialSpec_conj_symm ε hu_conj
  have hR : 0 ≤ R := hr.le.trans hrR
  have hdecay_i : ∀ i : Fin 3, ∫ x : ℝ, fastPDESol ε uHat₀ i t x ^ 2 ≤
      Real.exp (-(10 * t) / (9 * ε)) * ∫ x : ℝ, fastPDESol ε uHat₀ i 0 x ^ 2 := fun i ↦ by
    simp only [fastPDESol_apply]
    rw [integral_gradSynthReal_sq_eq hy₂ hsupp hconj i t, integral_gradSynthReal_sq_eq hy₂ hsupp
      hconj i 0, ← integral_const_mul]
    refine integral_mono (integrable_gradFreqFlow_norm_sq (ε := ε) hy₂ hsupp i t)
      ((integrable_gradFreqFlow_norm_sq (ε := ε) hy₂ hsupp i 0).const_mul _) fun k ↦ ?_
    rw [gradFreqFlow_zero, gradFreqFlow_fastInitialSpec hε uHat₀ t k, Pi.smul_apply, smul_eq_mul,
      norm_mul, mul_pow, show (t : ℂ) * (lambdaDiff ε k : ℂ) = ((t * lambdaDiff ε k : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith [lambdaDiff_lt_neg_five_ninths hε k,
      show (2 : ℝ) * (-5 / (9 * ε)) * t = -(10 * t) / (9 * ε) by ring]
  refine ⟨hdecay_i 1, ?_⟩; simp only [fastPDESol_apply]
  rw [integral_add ((integrable_gradSynthReal_sq (ε := ε) hR hy₂ hsupp hconj 0 t).const_mul _)
      (integrable_gradSynthReal_sq (ε := ε) hR hy₂ hsupp hconj 1 t), integral_const_mul,
    integral_add ((integrable_gradSynthReal_sq (ε := ε) hR hy₂ hsupp hconj 0 0).const_mul _)
      (integrable_gradSynthReal_sq (ε := ε) hR hy₂ hsupp hconj 1 0), integral_const_mul, mul_add]
  have h0d := hdecay_i 0; have h1d := hdecay_i 1; simp only [fastPDESol_apply] at h0d h1d
  linarith [mul_le_mul_of_nonneg_left h0d (by norm_num : (0 : ℝ) ≤ 3 / 5)]

/-- Initial pressure `L²` energy bound `∫ p(0, x)² dx ≤ (3 R ε)² ∫ u(0, x)² dx`. -/
theorem fastPDESol_pressure_zero_bound {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume) (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0)
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k)) : ∫ x : ℝ, fastPDESol ε uHat₀ 0 0 x ^ 2 ≤
      (3 * R * ε) ^ 2 * ∫ x : ℝ, fastPDESol ε uHat₀ 1 0 x ^ 2 := by
  have hy₂ := memLp_two_fastInitialSpec hε hr hrR hu_meas hu_bdd hu_supp; have hR0 : 0 ≤ R :=
    hr.le.trans hrR
  have hsupp := fastInitialSpec_supp_R ε hu_supp; have hconj := fastInitialSpec_conj_symm ε hu_conj
  simp only [fastPDESol_apply]
  rw [integral_gradSynthReal_sq_eq hy₂ hsupp hconj 0 0,
    integral_gradSynthReal_sq_eq hy₂ hsupp hconj 1 0, ← integral_const_mul]
  refine integral_mono (integrable_gradFreqFlow_norm_sq (ε := ε) hy₂ hsupp 0 0)
    ((integrable_gradFreqFlow_norm_sq (ε := ε) hy₂ hsupp 1 0).const_mul _) fun k ↦ ?_
  rw [gradFreqFlow_zero]; by_cases hk : |k| ≤ R
  · by_cases hk0 : k = 0
    · subst hk0; simp [fastInitialSpec_apply]
    · rw [fastInitialSpec_apply, ite_eq_right hk0, fastInitialSpec_apply, ite_eq_right hk0]
      simp only [fastLift_apply, norm_mul, norm_neg, norm_div, Complex.norm_I, mul_one,
        show ‖(5 / 3 : ℂ)‖ = (5 / 3 : ℝ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      have hratio : (5 / 3 : ℝ) * |k| / |lambdaDiff ε k| ≤ 3 * R * ε := by
        calc (5 / 3 : ℝ) * |k| / |lambdaDiff ε k| ≤ (5 / 3 : ℝ) * R / |lambdaDiff ε k| := by gcongr
          _ ≤ (5 / 3 : ℝ) * R / (5 / (9 * ε)) := by gcongr; exact inv_lambdaDiff_lb hε k
          _ = 3 * R * ε := by field_simp [hε.ne']; ring
      conv_lhs => rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio 2) (sq_nonneg _)
  · rw [hsupp k (lt_of_not_ge hk), Pi.zero_apply, norm_zero, zero_pow two_ne_zero]; positivity

/-- For fixed `t > 0`, the weighted `L²` hydrodynamic energy of `fastPDESol` converges to `0`
as `ε → 0⁺`. -/
theorem tendsto_fastPDESol_energy_zero_of_pos {r R C : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume)
    (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0)
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k)) {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto
      (fun ε ↦ ∫ x : ℝ, (3 / 5 : ℝ) * fastPDESol ε uHat₀ 0 t x ^ 2 + fastPDESol ε uHat₀ 1 t x ^ 2)
      (𝓝[>] 0) (nhds 0) := by
  let E₀ : ℝ := ∫ x : ℝ, (MeasureTheory.bochnerFourierInv uHat₀ x).re ^ 2
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp0 : Filter.Tendsto (fun ε : ℝ ↦ Real.exp (-(10 * t) / (9 * ε))) (𝓝[>] 0) (nhds 0) := by
    rw [show (fun ε : ℝ ↦ Real.exp (-(10 * t) / (9 * ε))) =
        fun ε : ℝ ↦ Real.exp (-((10 * t / 9 : ℝ) * ε⁻¹)) from funext fun ε ↦ by congr 1; ring]
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr
      (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 10 * t / 9) tendsto_inv_nhdsGT_zero))
  have hlim := ((hexp0.mul_const ((3 / 5 : ℝ) * (3 * R * 1) ^ 2 + 1)).mul_const E₀)
  rw [zero_mul, zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity) ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with
    ε (hε : 0 < ε) hε1
  have hdec := (fastPDESol_L2_decay hε hr hrR hu_meas hu_bdd hu_supp hu_conj ht.le).2
  have hpres := fastPDESol_pressure_zero_bound hε hr hrR hu_meas hu_bdd hu_supp hu_conj
  have hy₂ := memLp_two_fastInitialSpec hε hr hrR hu_meas hu_bdd hu_supp
  have hu1_eq : ∫ x : ℝ, fastPDESol ε uHat₀ 1 0 x ^ 2 = E₀ := integral_congr_ae (.of_forall fun x ↦
    by dsimp only; rw [fastPDESol_velocity_zero_independent ε hr hu_supp x])
  have hsplit : ∫ x : ℝ, (3 / 5 : ℝ) * fastPDESol ε uHat₀ 0 0 x ^ 2 + fastPDESol ε uHat₀ 1 0 x ^ 2 =
      (3 / 5 : ℝ) * (∫ x : ℝ, fastPDESol ε uHat₀ 0 0 x ^ 2) +
        ∫ x : ℝ, fastPDESol ε uHat₀ 1 0 x ^ 2 := by
    change ∫ x : ℝ, (3 / 5 : ℝ) * gradSynthReal ε (fastInitialSpec ε uHat₀) 0 0 x ^ 2 +
        gradSynthReal ε (fastInitialSpec ε uHat₀) 1 0 x ^ 2 = _
    rw [integral_add ((integrable_gradSynthReal_sq (ε := ε) (hr.le.trans hrR) hy₂
      (fastInitialSpec_supp_R ε hu_supp) (fastInitialSpec_conj_symm ε hu_conj) 0 0).const_mul _)
      (integrable_gradSynthReal_sq (ε := ε) (hr.le.trans hrR) hy₂ (fastInitialSpec_supp_R ε
        hu_supp) (fastInitialSpec_conj_symm ε hu_conj) 1 0), integral_const_mul]; rfl
  rw [hsplit, hu1_eq] at hdec; rw [hu1_eq] at hpres
  have hε_le : (3 * R * ε) ^ 2 ≤ (3 * R * 1) ^ 2 := by
    have hR0 : 0 ≤ R := hr.le.trans hrR; gcongr; exact hε1.2.le
  calc ∫ x : ℝ, (3 / 5 : ℝ) * fastPDESol ε uHat₀ 0 t x ^ 2 + fastPDESol ε uHat₀ 1 t x ^ 2
      ≤ Real.exp (-(10 * t) / (9 * ε)) * ((3 / 5 : ℝ) * (∫ x : ℝ,
          fastPDESol ε uHat₀ 0 0 x ^ 2) + E₀) := hdec
    _ ≤ Real.exp (-(10 * t) / (9 * ε)) * (((3 / 5 : ℝ) * (3 * R * 1) ^ 2 + 1) * E₀) := by
          gcongr; nlinarith [mul_le_mul_of_nonneg_right hε_le hE₀_nn]
    _ = Real.exp (-(10 * t) / (9 * ε)) * ((3 / 5 : ℝ) * (3 * R * 1) ^ 2 + 1) * E₀ := by ring

private lemma abs_lambdaDiff_le_inv {ε : ℝ} (hε : 0 < ε) (k : ℝ) : |lambdaDiff ε k| ≤ ε⁻¹ := by
  by_cases hk : k = 0
  · subst hk; rw [lambdaDiff_zero, abs_neg, abs_of_pos (inv_pos.mpr hε)]
  · rw [abs_of_neg (lambdaDiff_neg hε k)]; linarith [neg_inv_lt_lambdaDiff hε hk]

private lemma sq_sub_le_sub_sq (a b : ℝ) : (1 / 2 : ℝ) * b ^ 2 - a ^ 2 ≤ (a - b) ^ 2 := by
  nlinarith [sq_nonneg (2 * a - b)]

private lemma hasDerivAt_fastPDESol_one_zero {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume)
    (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0) (x : ℝ) :
    deriv (fun s ↦ fastPDESol ε uHat₀ 1 s x) 0 =
      (MeasureTheory.bochnerFourierInv (fun k ↦ (lambdaDiff ε k : ℂ) * uHat₀ k) x).re := by
  have hu0 : uHat₀ 0 = 0 := hu_supp 0 fun h ↦ by simp at h; linarith [h.1]
  have hu_suppR : ∀ k : ℝ, R < |k| → uHat₀ k = 0 := fun k hk ↦ hu_supp k fun h ↦ not_lt_of_ge h.2 hk
  have hu_int := integrable_of_memLp_two_of_vanish (memLp_two_of_bdd_of_vanish hu_meas hu_bdd
    hu_suppR) hu_suppR
  let F : ℝ → ℝ → ℂ := fun s k ↦ Complex.exp ((k * x : ℂ) * Complex.I) *
    (Complex.exp ((s : ℂ) * (lambdaDiff ε k : ℂ)) * uHat₀ k)
  let F' : ℝ → ℝ → ℂ := fun s k ↦ Complex.exp ((k * x : ℂ) * Complex.I) *
    ((lambdaDiff ε k : ℂ) * Complex.exp ((s : ℂ) * (lambdaDiff ε k : ℂ)) * uHat₀ k)
  have hkx : ∀ k : ℝ, ‖Complex.exp ((k * x : ℂ) * Complex.I)‖ = 1 := fun k ↦ by
    rw [show (k * x : ℂ) * Complex.I = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I]
  have hsl : ∀ s k : ℝ, ‖Complex.exp ((s : ℂ) * (lambdaDiff ε k : ℂ))‖ =
      Real.exp (s * lambdaDiff ε k) := fun s k ↦ by
    rw [show (s : ℂ) * (lambdaDiff ε k : ℂ) = ((s * lambdaDiff ε k : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  have hF_int : ∀ s : ℝ, Integrable (F s) volume := fun s ↦ by
    have hcont : Continuous (fun k : ℝ ↦ Complex.exp ((k * x : ℂ) * Complex.I) *
        Complex.exp ((s : ℂ) * (lambdaDiff ε k : ℂ))) := (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_lambdaDiff ε))))
    refine (hu_int.norm.const_mul (Real.exp (|s| * ε⁻¹))).mono' ((hcont.aestronglyMeasurable.mul
      hu_meas).congr (.of_forall fun k ↦ by dsimp [F]; ring)) (.of_forall fun k ↦ ?_)
    dsimp only [F]; rw [norm_mul, norm_mul, hkx, one_mul, hsl]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_lambdaDiff_le_inv hε k) (abs_nonneg s)))
      (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    rw [show F' 0 = fun k : ℝ ↦ Complex.exp ((k * x : ℂ) * Complex.I) *
        ((lambdaDiff ε k : ℂ) * uHat₀ k) from funext fun k ↦ by simp [F']]
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul
      continuous_const)).aestronglyMeasurable.mul ((Complex.continuous_ofReal.comp
        (continuous_lambdaDiff ε)).aestronglyMeasurable.mul hu_meas)
  have hbound : ∀ᵐ k : ℝ ∂volume, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ‖F' s k‖ ≤ (ε⁻¹ * Real.exp ε⁻¹) * ‖uHat₀ k‖ := .of_forall fun k s hs ↦ by
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_mul, hkx, one_mul, Complex.norm_real, Real.norm_eq_abs, hsl]
    have hexp_le : Real.exp (s * lambdaDiff ε k) ≤ Real.exp ε⁻¹ := Real.exp_le_exp.mpr <|
      (le_abs_self _).trans <| by rw [abs_mul]; exact (mul_le_mul (abs_le.mpr hs)
        (abs_lambdaDiff_le_inv hε k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_lambdaDiff_le_inv hε k) hexp_le
      (Real.exp_pos _).le (inv_pos.mpr hε).le) (norm_nonneg _)
  have hdiff : ∀ᵐ k : ℝ ∂volume, ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (F · k) (F' s k) s :=
    .of_forall fun k s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * (lambdaDiff ε k : ℂ)) (lambdaDiff ε k : ℂ) s :=
        by simpa using (ofReal_hasDerivAt_div s).mul_const (lambdaDiff ε k : ℂ)
      exact ((((Complex.hasDerivAt_exp _).comp s hlin).mul_const (uHat₀ k)).const_mul
        (Complex.exp ((k * x : ℂ) * Complex.I))).congr_of_eventuallyEq
        (.of_forall fun r ↦ by dsimp [F]) |>.congr_deriv (by dsimp only [F']; ring)
  have hre_deriv : HasDerivAt (fun s ↦ ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∫ k : ℝ,
      F s k).re) (((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∫ k : ℝ, F' 0 k).re) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Icc_mem_nhds (by norm_num) (by norm_num)) (.of_forall fun s ↦
        (hF_int s).aestronglyMeasurable) (hF_int 0) hF'_meas hbound (hu_int.norm.const_mul _)
      hdiff).2.const_mul (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
  have hre_eq : (fun s ↦ fastPDESol ε uHat₀ 1 s x) = fun s ↦ ((((2 * Real.pi) ^
      (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∫ k : ℝ, F s k).re := by ext s; rw [fastPDESol_apply,
    gradSynthReal_apply, show (fun k : ℝ ↦ gradFreqFlow ε (fastInitialSpec ε uHat₀) s k 1) =
      fun k : ℝ ↦ Complex.exp ((s : ℂ) * (lambdaDiff ε k : ℂ)) * uHat₀ k from
      funext (gradFreqFlow_fastInitialSpec_one hε hu0 s), bochnerFourierInv_eq_integral]
  rw [hre_eq, hre_deriv.deriv, bochnerFourierInv_eq_integral]
  congr 2; exact integral_congr_ae (.of_forall fun k ↦ by simp [F'])

/-- Initial time derivative `L²` blowup lower bound for `fastPDESol`:
`(5 / (9 * ε))² * ∫ u(0, x)² dx ≤ ∫ (∂_t u(0, x))² dx`. -/
theorem fastPDESol_initial_time_deriv_blowup {ε r R C : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume) (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0)
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k)) : (5 / (9 * ε)) ^ 2 * ∫ x : ℝ,
      fastPDESol ε uHat₀ 1 0 x ^ 2 ≤ ∫ x : ℝ, deriv (fun s ↦ fastPDESol ε uHat₀ 1 s x) 0 ^ 2 := by
  have _ := hr.le.trans hrR
  have hu_suppR : ∀ k : ℝ, R < |k| → uHat₀ k = 0 := fun k hk ↦ hu_supp k fun h ↦ not_lt_of_ge h.2 hk
  have hu₂ := memLp_two_of_bdd_of_vanish hu_meas hu_bdd hu_suppR
  have hu_int := integrable_of_memLp_two_of_vanish hu₂ hu_suppR
  let g : ℝ → ℂ := fun k ↦ (lambdaDiff ε k : ℂ) * uHat₀ k
  have hg_meas : AEStronglyMeasurable g volume :=
    (Complex.continuous_ofReal.comp (continuous_lambdaDiff ε)).aestronglyMeasurable.mul hu_meas
  have hg_int : Integrable g volume := (hu_int.norm.const_mul ε⁻¹).mono' hg_meas (.of_forall
    fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_lambdaDiff_le_inv hε k) (norm_nonneg _))
  have hg₂ : MemLp g 2 volume := (hu₂.const_smul ε⁻¹).mono hg_meas (.of_forall fun k ↦ by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_lambdaDiff_le_inv hε k) (norm_nonneg _))
  have hg_conj : ∀ k : ℝ, g (-k) = starRingEnd ℂ (g k) := fun k ↦ by
    dsimp only [g]; rw [lambdaDiff_neg_k, map_mul, Complex.conj_ofReal, ← Complex.star_def,
      hu_conj k]
  rw [show (fun x ↦ deriv (fun s ↦ fastPDESol ε uHat₀ 1 s x) 0 ^ 2) = fun x ↦
      (MeasureTheory.bochnerFourierInv g x).re ^ 2 from funext fun x ↦ by
        rw [hasDerivAt_fastPDESol_one_zero hε hr hu_meas hu_bdd hu_supp x],
    integral_bochnerFourierInv_re_sq_eq hg_int hg₂ hg_conj, show ∫ x : ℝ,
      fastPDESol ε uHat₀ 1 0 x ^ 2 = ∫ k : ℝ, ‖uHat₀ k‖ ^ 2 from by
      rw [show (fun x ↦ fastPDESol ε uHat₀ 1 0 x ^ 2) = fun x ↦
          (MeasureTheory.bochnerFourierInv uHat₀ x).re ^ 2 from funext fun x ↦ by
            rw [fastPDESol_velocity_zero_independent ε hr hu_supp x]]
      exact integral_bochnerFourierInv_re_sq_eq hu_int hu₂ fun k ↦ by
        rw [← Complex.star_def]; exact hu_conj k, ← integral_const_mul]
  refine integral_mono (((memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).mp
    hu₂).const_mul _) ((memLp_two_iff_integrable_sq_norm hg₂.aestronglyMeasurable).mp hg₂)
    fun k ↦ ?_
  dsimp only [g]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (inv_lambdaDiff_lb hε k) 2)
    (sq_nonneg _)

/-- Corollary: when the initial velocity profile is nontrivial (`0 < ∫ u₀²`), the `L²` norm
squared of the initial time derivative `∂_t u(0, ·)` diverges to `+∞` as `ε → 0⁺`. -/
theorem tendsto_fastPDESol_initial_time_deriv_atTop {r R C : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume)
    (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0)
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k))
    (hpos : 0 < ∫ x : ℝ, (MeasureTheory.bochnerFourierInv uHat₀ x).re ^ 2) :
    Filter.Tendsto (fun ε ↦ ∫ x : ℝ, deriv (fun s ↦ fastPDESol ε uHat₀ 1 s x) 0 ^ 2)
      (𝓝[>] 0) Filter.atTop := by
  let E₀ : ℝ := ∫ x : ℝ, (MeasureTheory.bochnerFourierInv uHat₀ x).re ^ 2
  have h59 : Filter.Tendsto (fun ε : ℝ ↦ (5 / (9 * ε)) ^ 2 * E₀) (𝓝[>] 0) Filter.atTop := by
    rw [show (fun ε : ℝ ↦ (5 / (9 * ε)) ^ 2 * E₀) = fun ε : ℝ ↦ ((5 / 9 : ℝ) * ε⁻¹) ^ 2 * E₀
      from funext fun ε ↦ by congr 1; ring]
    exact ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (Filter.Tendsto.const_mul_atTop
      (by norm_num : (0 : ℝ) < 5 / 9) tendsto_inv_nhdsGT_zero)).atTop_mul_const hpos
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ h59
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hbd := fastPDESol_initial_time_deriv_blowup hε hr hrR hu_meas hu_bdd hu_supp hu_conj
  have hu_eq : ∫ x : ℝ, fastPDESol ε uHat₀ 1 0 x ^ 2 = E₀ := integral_congr_ae (.of_forall fun x ↦
    by dsimp only; rw [fastPDESol_velocity_zero_independent ε hr hu_supp x])
  rwa [hu_eq] at hbd

/-- Physical-space `L²(ℝ)` non-convergence of `fastPDESol` to any Euler solution
`eulerSynthReal yE` sharing the nontrivial initial velocity: for `t > 0`, the weighted `L²`
distance between `(fastPDESol ε uHat₀ 0 t, fastPDESol ε uHat₀ 1 t)` and
`(eulerSynthReal yE 0 t, eulerSynthReal yE 1 t)` cannot converge to `0` as `ε → 0⁺`. -/
theorem fastPDESol_not_tendsto_euler_L2 {r R C R_E : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hRE : 0 ≤ R_E) {uHat₀ : ℝ → ℂ} (hu_meas : AEStronglyMeasurable uHat₀ volume)
    (hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ C)
    (hu_supp : ∀ k : ℝ, ¬ (r ≤ |k| ∧ |k| ≤ R) → uHat₀ k = 0)
    (hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k))
    (hpos : 0 < ∫ x : ℝ, (MeasureTheory.bochnerFourierInv uHat₀ x).re ^ 2)
    {yE : ℝ → Fin 2 → ℂ} (hyE₂ : MemLp yE 2 volume)
    (hyE_supp : ∀ k : ℝ, R_E < |k| → yE k = 0)
    (hyE_conj : ∀ k : ℝ, ∀ i : Fin 2, yE (-k) i = starRingEnd ℂ (yE k i))
    (hyE_vel : ∀ x : ℝ, eulerSynthReal yE 1 0 x = (MeasureTheory.bochnerFourierInv uHat₀ x).re)
    {t : ℝ} (ht : 0 < t) :
    ¬ Filter.Tendsto
      (fun ε ↦ ∫ x : ℝ, (3 / 5 : ℝ) * (fastPDESol ε uHat₀ 0 t x - eulerSynthReal yE 0 t x) ^ 2 +
        (fastPDESol ε uHat₀ 1 t x - eulerSynthReal yE 1 t x) ^ 2)
      (𝓝[>] 0) (nhds 0) := by
  intro htend
  let E_euler : ℝ :=
    ∫ x : ℝ, (3 / 5 : ℝ) * eulerSynthReal yE 0 0 x ^ 2 + eulerSynthReal yE 1 0 x ^ 2
  have hpE0_m := (isRealBandLimited_eulerSynthReal hRE hyE₂ hyE_supp hyE_conj 0 0).memLp_two
  have huE0_m := (isRealBandLimited_eulerSynthReal hRE hyE₂ hyE_supp hyE_conj 1 0).memLp_two
  have hE_pos : 0 < E_euler := by
    have hge : ∫ x : ℝ, eulerSynthReal yE 1 0 x ^ 2 ≤ E_euler :=
      integral_mono ((memLp_two_iff_integrable_sq huE0_m.aestronglyMeasurable).mp huE0_m)
        ((((memLp_two_iff_integrable_sq hpE0_m.aestronglyMeasurable).mp hpE0_m).const_mul _).add
          ((memLp_two_iff_integrable_sq huE0_m.aestronglyMeasurable).mp huE0_m)) fun x ↦ by
        linarith [show 0 ≤ (3 / 5 : ℝ) * eulerSynthReal yE 0 0 x ^ 2 by positivity]
    rw [show ∫ x : ℝ, eulerSynthReal yE 1 0 x ^ 2 = ∫ x : ℝ, (MeasureTheory.bochnerFourierInv
      uHat₀ x).re ^ 2 from integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hyE_vel x])]
      at hge; linarith
  have hhalf : Filter.Tendsto (fun ε ↦ (1 / 2 : ℝ) * E_euler -
      ∫ x : ℝ, (3 / 5 : ℝ) * fastPDESol ε uHat₀ 0 t x ^ 2 + fastPDESol ε uHat₀ 1 t x ^ 2)
      (𝓝[>] 0) (nhds ((1 / 2 : ℝ) * E_euler)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_fastPDESol_energy_zero_of_pos hr hrR hu_meas hu_bdd hu_supp hu_conj ht)
  have hev := (hhalf.eventually (Ici_mem_nhds (a := (1 / 4 : ℝ) * E_euler) (by linarith))).and
    (htend.eventually (Iio_mem_nhds (a := (1 / 4 : ℝ) * E_euler) (by linarith)))
  have hle_ev : ∀ᶠ ε in 𝓝[>] 0, (1 / 2 : ℝ) * E_euler -
      ∫ x : ℝ, (3 / 5 : ℝ) * fastPDESol ε uHat₀ 0 t x ^ 2 + fastPDESol ε uHat₀ 1 t x ^ 2 ≤
      ∫ x : ℝ, (3 / 5 : ℝ) * (fastPDESol ε uHat₀ 0 t x - eulerSynthReal yE 0 t x) ^ 2 +
        (fastPDESol ε uHat₀ 1 t x - eulerSynthReal yE 1 t x) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpf_m := (isRealBandLimited_fastPDESol hε hr hrR hu_meas hu_bdd hu_supp hu_conj 0
      t).memLp_two; have huf_m := (isRealBandLimited_fastPDESol hε hr hrR hu_meas hu_bdd hu_supp
      hu_conj 1 t).memLp_two
    have hpE_m := (isRealBandLimited_eulerSynthReal hRE hyE₂ hyE_supp hyE_conj 0 t).memLp_two
    have huE_m := (isRealBandLimited_eulerSynthReal hRE hyE₂ hyE_supp hyE_conj 1 t).memLp_two
    have hE_int : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * ((3 / 5 : ℝ) * eulerSynthReal yE 0 t x ^ 2
        + eulerSynthReal yE 1 t x ^ 2)) volume := ((((memLp_two_iff_integrable_sq
      hpE_m.aestronglyMeasurable).mp hpE_m).const_mul _).add ((memLp_two_iff_integrable_sq
      huE_m.aestronglyMeasurable).mp huE_m)).const_mul _
    have hf_int : Integrable (fun x : ℝ ↦ (3 / 5 : ℝ) * fastPDESol ε uHat₀ 0 t x ^ 2 +
        fastPDESol ε uHat₀ 1 t x ^ 2) volume := (((memLp_two_iff_integrable_sq
      hpf_m.aestronglyMeasurable).mp hpf_m).const_mul _).add ((memLp_two_iff_integrable_sq
      huf_m.aestronglyMeasurable).mp huf_m)
    have hsub_int := integral_sub hE_int hf_int
    rw [integral_const_mul, integral_eulerSynthReal_energy_conserved hRE hyE₂ hyE_supp hyE_conj t]
      at hsub_int
    rw [← hsub_int]; refine integral_mono (hE_int.sub hf_int)
      ((((memLp_two_iff_integrable_sq (hpf_m.sub hpE_m).aestronglyMeasurable).mp
          (hpf_m.sub hpE_m)).const_mul _).add ((memLp_two_iff_integrable_sq
          (huf_m.sub huE_m).aestronglyMeasurable).mp (huf_m.sub huE_m))) fun x ↦ ?_
    linarith [mul_le_mul_of_nonneg_left (sq_sub_le_sub_sq (fastPDESol ε uHat₀ 0 t x)
      (eulerSynthReal yE 0 t x)) (by norm_num : (0 : ℝ) ≤ 3 / 5), sq_sub_le_sub_sq
      (fastPDESol ε uHat₀ 1 t x) (eulerSynthReal yE 1 t x)]
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (hev.and hle_ev).exists; linarith

/-- Explicit non-vacuity physical-space witness demonstrating the main divergence theorem:
there exists a concrete, smooth, band-limited Hermitian spectral profile `uHat₀` (supported on
`1 ≤ |k| ≤ 2`) generating a family of classical `C^∞` `2`-band-limited Grad solutions
`fastPDESol ε uHat₀` with fixed nontrivial initial velocity (`∫ u₀² = 2 > 0`) whose weighted `L²`
energy decays to `0` for every `t > 0`, whose initial time derivative `∂_t u(0, ·)` blows up in
`L²`, and which fails to converge in `L²` to the corresponding Euler solution. -/
theorem exists_physical_fastPDESol_divergence :
    ∃ uHat₀ : ℝ → ℂ, (∀ x : ℝ, ∀ ε : ℝ, 0 < ε → fastPDESol ε uHat₀ 1 0 x =
        (MeasureTheory.bochnerFourierInv uHat₀ x).re) ∧ (0 < ∫ x : ℝ,
        (MeasureTheory.bochnerFourierInv uHat₀ x).re ^ 2) ∧ (∀ ε : ℝ, 0 < ε → IsGradPDESolution ε
        (fastPDESol ε uHat₀ 0) (fastPDESol ε uHat₀ 1) (fastPDESol ε uHat₀ 2)) ∧ (∀ ε : ℝ, 0 < ε →
        ∀ i : Fin 3, ∀ t : ℝ, MeasureTheory.IsRealBandLimited 2 (fastPDESol ε uHat₀ i t)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ i : Fin 3, ∀ t : ℝ, ∀ m : ℕ, ContDiff ℝ m (fastPDESol ε uHat₀ i t)) ∧
      (∀ t : ℝ, 0 < t → Filter.Tendsto (fun ε ↦ ∫ x : ℝ, (3 / 5 : ℝ) *
          fastPDESol ε uHat₀ 0 t x ^ 2 + fastPDESol ε uHat₀ 1 t x ^ 2) (𝓝[>] 0) (nhds 0)) ∧
      Filter.Tendsto (fun ε ↦ ∫ x : ℝ, deriv (fun s ↦ fastPDESol ε uHat₀ 1 s x) 0 ^ 2)
        (𝓝[>] 0) Filter.atTop ∧ (∃ yE : ℝ → Fin 2 → ℂ, MemLp yE 2 volume ∧
        (∀ k : ℝ, 2 < |k| → yE k = 0) ∧ (∀ k : ℝ, ∀ i : Fin 2, yE (-k) i =
          starRingEnd ℂ (yE k i)) ∧ (∀ x : ℝ, eulerSynthReal yE 1 0 x =
          (MeasureTheory.bochnerFourierInv uHat₀ x).re) ∧ (∀ t : ℝ, 0 < t → ¬ Filter.Tendsto
          (fun ε ↦ ∫ x : ℝ, (3 / 5 : ℝ) * (fastPDESol ε uHat₀ 0 t x - eulerSynthReal yE 0 t x) ^ 2 +
            (fastPDESol ε uHat₀ 1 t x - eulerSynthReal yE 1 t x) ^ 2) (𝓝[>] 0) (nhds 0))) := by
  let uHat₀ : ℝ → ℂ := fun k ↦ if 1 ≤ |k| ∧ |k| ≤ 2 then if 0 ≤ k then Complex.I else
    -Complex.I else 0
  have hu_meas : AEStronglyMeasurable uHat₀ volume := (Measurable.ite ((measurableSet_le
    measurable_const continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable
    measurable_const)) (Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const) measurable_const).aestronglyMeasurable
  have hu_bdd : ∀ k : ℝ, ‖uHat₀ k‖ ≤ 1 := fun k ↦ by dsimp only [uHat₀]; split_ifs <;> simp
  have hu_supp : ∀ k : ℝ, ¬ (1 ≤ |k| ∧ |k| ≤ 2) → uHat₀ k = 0 := fun k hk ↦ ite_eq_right hk
  have hu_conj : ∀ k : ℝ, uHat₀ (-k) = star (uHat₀ k) := fun k ↦ by
    dsimp only [uHat₀]; rw [abs_neg]; by_cases hk : 1 ≤ |k| ∧ |k| ≤ 2
    · have hk0 : k ≠ 0 := fun h0 ↦ by subst h0; norm_num at hk
      rw [ite_eq_left hk, ite_eq_left hk]; rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · rw [ite_eq_left (by linarith : 0 ≤ -k), ite_eq_right (not_le_of_gt hneg)]; simp
      · rw [ite_eq_right (by linarith : ¬ 0 ≤ -k), ite_eq_left hpos.le]; simp
    · rw [ite_eq_right hk, ite_eq_right hk, star_zero]
  have hu_supp2 : ∀ k : ℝ, 2 < |k| → uHat₀ k = 0 := fun k hk ↦ hu_supp k fun h ↦ not_lt_of_ge h.2 hk
  have hu₂ := memLp_two_of_bdd_of_vanish hu_meas hu_bdd hu_supp2
  have hu_int := integrable_of_memLp_two_of_vanish hu₂ hu_supp2
  have hE_pos : 0 < ∫ x : ℝ, (MeasureTheory.bochnerFourierInv uHat₀ x).re ^ 2 := by
    rw [integral_bochnerFourierInv_re_sq_eq hu_int hu₂ fun k ↦ by
      rw [← Complex.star_def]; exact hu_conj k]
    have hnorm_eq : (fun k : ℝ ↦ ‖uHat₀ k‖ ^ 2) =
        (Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) := by
      ext k; dsimp only [uHat₀]; by_cases h1 : k ∈ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2
      · rw [Set.indicator_of_mem h1, ite_eq_left]; · split_ifs <;> simp
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
        · rw [abs_of_nonneg (by linarith)]; exact ⟨ha, hb⟩
      · rw [Set.indicator_of_notMem h1, ite_eq_right, norm_zero, zero_pow two_ne_zero]
        exact fun ⟨hl, hu⟩ ↦ h1 <| by
          rcases le_or_gt 0 k with hk0 | hk0
          · rw [abs_of_nonneg hk0] at hl hu; exact Or.inr ⟨hl, hu⟩
          · rw [abs_of_neg hk0] at hl hu; exact Or.inl ⟨by linarith, by linarith⟩
    rw [hnorm_eq, integral_indicator (measurableSet_Icc.union measurableSet_Icc), setIntegral_union
      (Set.disjoint_iff.mpr fun k ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]) measurableSet_Icc
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) (integrableOn_const (hs :=
        isCompact_Icc.measure_lt_top.ne)), setIntegral_const, setIntegral_const, smul_eq_mul,
      smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Icc_of_le
      (by norm_num)]; norm_num
  let yE : ℝ → Fin 2 → ℂ := fun k i ↦ if i = 1 then uHat₀ k else 0
  have hyE_meas : AEStronglyMeasurable yE volume := by
    rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]; intro i; fin_cases i <;>
      [exact aemeasurable_const; exact hu_meas.aemeasurable]
  have hyE₂ : MemLp yE 2 volume := memLp_two_of_bdd_of_vanish (R := 2) hyE_meas (fun k ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp [yE, hu_bdd k])
    (fun k hk ↦ by ext i; fin_cases i <;> simp [yE, hu_supp2 k hk])
  have hyE_supp : ∀ k : ℝ, 2 < |k| → yE k = 0 := fun k hk ↦ by
    ext i; fin_cases i <;> simp [yE, hu_supp2 k hk]
  have hyE_conj : ∀ k : ℝ, ∀ i : Fin 2, yE (-k) i = starRingEnd ℂ (yE k i) := fun k i ↦ by
    fin_cases i <;> [simp [yE]; simpa [yE, Complex.star_def] using hu_conj k]
  refine ⟨uHat₀, fun x ε _ ↦ fastPDESol_velocity_zero_independent ε zero_lt_one hu_supp x, hE_pos,
    fun ε hε ↦ isGradPDESolution_fastPDESol hε zero_lt_one (by norm_num) hu_meas hu_bdd hu_supp
      hu_conj, fun ε hε i t ↦ isRealBandLimited_fastPDESol hε zero_lt_one (by norm_num) hu_meas
      hu_bdd hu_supp hu_conj i t, fun ε hε i t m ↦ contDiff_fastPDESol hε zero_lt_one (by norm_num)
      hu_meas hu_bdd hu_supp hu_conj i t m, fun t ht ↦ tendsto_fastPDESol_energy_zero_of_pos
      zero_lt_one (by norm_num) hu_meas hu_bdd hu_supp hu_conj ht,
    tendsto_fastPDESol_initial_time_deriv_atTop zero_lt_one (by norm_num) hu_meas hu_bdd hu_supp
      hu_conj hE_pos, ⟨yE, hyE₂, hyE_supp, hyE_conj, fun x ↦ by simp [eulerSynthReal_apply, yE],
      fun t ht ↦ fastPDESol_not_tendsto_euler_L2 zero_lt_one (by norm_num) (by norm_num) hu_meas
        hu_bdd hu_supp hu_conj hE_pos hyE₂ hyE_supp hyE_conj (fun x ↦ by simp [eulerSynthReal_apply,
        yE]) ht⟩⟩

end PhysicalPDEDivergence

end Papers.arxiv_2508_17370

end
