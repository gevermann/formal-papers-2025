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

public import Papers.arxiv_2511_12654.HardWallKernel

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scaled Hard-Wall Edge Kernel and $E_1 + E_2$ Asymptotics

This module defines the fully normalized edge slope `edgeSlope` and edge kernel `scaledEdgeKernel`,
establishes the Step A subset-kernel comparison `scaledEdgeKernel_sub_ground_le`, sets up the
Riemann-sum comparison kernel `edgeIdealPhi`, and proves the first two pieces `edge_E1_bound` and
`edge_E2_bound` of Step B in Theorem `hard wall limit distribution` of Offer Kopelevitch, *The
Ginibre Ensemble Conditioned on an Overcrowding Event* (`arXiv:2511.12654`, Section 4,
`GinibreOvercrowdingRMTA2.tex`, lines 790–862).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology Interval

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Fully Rescaled Edge Kernel API -/

/-- Slope ratio $s_0 = \frac{R}{R^2 - 1 + c}$ converting between the $N$-zoom variable $y$ and the
fully normalized edge variable $x = \frac{R^2 - 1 + c}{R} y$. -/
noncomputable def edgeSlope (R c : ℝ) : ℝ :=
  R / (R ^ 2 - 1 + c)

/-- Unfolding lemma for `edgeSlope`. -/
theorem edgeSlope_def (R c : ℝ) :
    edgeSlope R c = R / (R ^ 2 - 1 + c) := by
  dsimp only [edgeSlope]

/-- Positivity of `edgeSlope R c` when `0 < R` and `1 - R^2 < c`. -/
theorem edgeSlope_pos {R c : ℝ} (hR : 0 < R) (hc : 1 - R ^ 2 < c) :
    0 < edgeSlope R c := by
  rw [edgeSlope_def]
  exact div_pos hR (by linarith)

/-- Fully rescaled and phase-gauged edge correlation kernel
$$s_0^2 \tilde{K}_{\mathcal{Y}}^{\mathrm{gauge}, J}(s_0 z, s_0 w), \qquad
s_0 = \frac{R}{R^2 - 1 + c}.$$ -/
noncomputable def scaledEdgeKernel (N : ℕ) (R c : ℝ) (J : Finset (Fin N)) (z w : ℂ) : ℂ :=
  ((edgeSlope R c ^ 2 : ℝ) : ℂ) *
    gaugedYKernel N R J ((edgeSlope R c : ℂ) * z) ((edgeSlope R c : ℂ) * w)

/-- Unfolding lemma for `scaledEdgeKernel`. -/
theorem scaledEdgeKernel_def (N : ℕ) (R c : ℝ) (J : Finset (Fin N)) (z w : ℂ) :
    scaledEdgeKernel N R c J z w =
      ((edgeSlope R c ^ 2 : ℝ) : ℂ) *
        gaugedYKernel N R J ((edgeSlope R c : ℂ) * z) ((edgeSlope R c : ℂ) * w) := by
  dsimp only [scaledEdgeKernel]

/-- Measurability of `Function.uncurry (scaledEdgeKernel N R c J)`. -/
theorem measurable_scaledEdgeKernel (N : ℕ) (R c : ℝ) (J : Finset (Fin N)) :
    Measurable (Function.uncurry (scaledEdgeKernel N R c J)) := by
  have hpair : Measurable (fun p : ℂ × ℂ ↦
      ((edgeSlope R c : ℂ) * p.1, (edgeSlope R c : ℂ) * p.2)) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
  have heq : Function.uncurry (scaledEdgeKernel N R c J) = fun p : ℂ × ℂ ↦
      ((edgeSlope R c ^ 2 : ℝ) : ℂ) *
        Function.uncurry (gaugedYKernel N R J)
          ((edgeSlope R c : ℂ) * p.1, (edgeSlope R c : ℂ) * p.2) := by
    ext p
    exact scaledEdgeKernel_def N R c J p.1 p.2
  rw [heq]
  exact measurable_const.mul ((measurable_gaugedYKernel N R J).comp hpair)

/-- Uniform upper bound on `scaledEdgeKernel N R c J z w` for `z, w ∈ Complex.openRightHalfPlane`
with `‖z‖, ‖w‖ ≤ B`. -/
theorem norm_scaledEdgeKernel_le {N : ℕ} (hN : 0 < N) {R c : ℝ} (hR : 0 < R)
    (hc : 1 - R ^ 2 < c) (B : ℝ) (J : Finset (Fin N)) {z w : ℂ} (hz : 0 < z.re)
    (hw : 0 < w.re) (hzB : ‖z‖ ≤ B) (hwB : ‖w‖ ≤ B) :
    ‖scaledEdgeKernel N R c J z w‖ ≤
      edgeSlope R c ^ 2 * Real.exp (2 * (edgeSlope R c * B) / R) / Real.pi := by
  have hs_pos : 0 < edgeSlope R c := edgeSlope_pos hR hc
  have hsz : 0 < ((edgeSlope R c : ℂ) * z).re := by
    simpa [Complex.mul_re] using mul_pos hs_pos hz
  have hsw : 0 < ((edgeSlope R c : ℂ) * w).re := by
    simpa [Complex.mul_re] using mul_pos hs_pos hw
  have hszB : ‖(edgeSlope R c : ℂ) * z‖ ≤ edgeSlope R c * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact mul_le_mul_of_nonneg_left hzB hs_pos.le
  have hswB : ‖(edgeSlope R c : ℂ) * w‖ ≤ edgeSlope R c * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact mul_le_mul_of_nonneg_left hwB hs_pos.le
  rw [scaledEdgeKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  calc edgeSlope R c ^ 2 *
        ‖gaugedYKernel N R J ((edgeSlope R c : ℂ) * z) ((edgeSlope R c : ℂ) * w)‖
      ≤ edgeSlope R c ^ 2 * (Real.exp (2 * (edgeSlope R c * B) / R) / Real.pi) :=
        mul_le_mul_of_nonneg_left (norm_gaugedYKernel_le hN hR J hsz hsw hszB hswB) (sq_nonneg _)
    _ = edgeSlope R c ^ 2 * Real.exp (2 * (edgeSlope R c * B) / R) / Real.pi := by ring

/-- Step A for `scaledEdgeKernel`: uniform $O((\log N) / N)$ comparison against the ground subset
kernel `scaledEdgeKernel N R c (groundSubset hm).1`. -/
theorem scaledEdgeKernel_sub_ground_le {R c M : ℝ} (hR : 0 < R) (hc0 : 1 - R ^ 2 < c)
    (hc1 : c ≤ 1) (hM : 0 ≤ M) (B : ℝ) {N : ℕ} (hN3 : 3 ≤ N)
    (hm : overcrowdingCount c N ≤ N) (J : Finset (Fin N)) (hJ : J.card = overcrowdingCount c N)
    (htyp : c < 1 →
      subsetToPartitionVec hm ⟨J, hJ⟩ ∈ typicalPartitionSet N (overcrowdingCount c N) M)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (hzB : ‖z‖ ≤ B) (hwB : ‖w‖ ≤ B) :
    ‖scaledEdgeKernel N R c J z w - scaledEdgeKernel N R c (groundSubset hm).1 z w‖ ≤
      (edgeSlope R c ^ 2 * (2 * (M + 1) * Real.exp (2 * (edgeSlope R c * B) / R) / Real.pi)) *
        (Real.log (N : ℝ) / (N : ℝ)) := by
  have hs_pos : 0 < edgeSlope R c := edgeSlope_pos hR hc0
  have hsz : 0 < ((edgeSlope R c : ℂ) * z).re := by
    simpa [Complex.mul_re] using mul_pos hs_pos hz
  have hsw : 0 < ((edgeSlope R c : ℂ) * w).re := by
    simpa [Complex.mul_re] using mul_pos hs_pos hw
  have hszB : ‖(edgeSlope R c : ℂ) * z‖ ≤ edgeSlope R c * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact mul_le_mul_of_nonneg_left hzB hs_pos.le
  have hswB : ‖(edgeSlope R c : ℂ) * w‖ ≤ edgeSlope R c * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact mul_le_mul_of_nonneg_left hwB hs_pos.le
  rw [scaledEdgeKernel_def, scaledEdgeKernel_def, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  have hg := gaugedYKernel_sub_ground_le hR hc1 hM hN3 hm J hJ htyp hsz hsw hszB hswB
  calc edgeSlope R c ^ 2 *
        ‖gaugedYKernel N R J ((edgeSlope R c : ℂ) * z) ((edgeSlope R c : ℂ) * w) -
          gaugedYKernel N R (groundSubset hm).1 ((edgeSlope R c : ℂ) * z)
            ((edgeSlope R c : ℂ) * w)‖
      ≤ edgeSlope R c ^ 2 *
          ((2 * (M + 1) * Real.exp (2 * (edgeSlope R c * B) / R) / Real.pi) *
            (Real.log (N : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = (edgeSlope R c ^ 2 * (2 * (M + 1) * Real.exp (2 * (edgeSlope R c * B) / R) / Real.pi)) *
          (Real.log (N : ℝ) / (N : ℝ)) := by ring

/-! ### 2. Analytic Helper Lemmas for Step B ($E_1 + E_2 + E_3$) -/

private lemma harmonic_sum_le_one_add_log (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1)) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases N with _ | n
    · simp
    · have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hmax1 : max 1 ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast Nat.succ_pos n)
      have hmax2 : max 1 ((n + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ n + 2))
      rw [hmax1] at ih
      rw [hmax2]
      have hstep : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤
          Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
        have hpos_ratio : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
        have hden : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have hsub_one : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) - 1 =
            -(1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
          field_simp [hden]
          ring
        have hlog := Real.log_le_sub_one_of_pos hpos_ratio
        rw [Real.log_div hN_pos.ne' hden, hsub_one] at hlog
        have hcast : (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast] at hlog ⊢
        linarith
      linarith

private lemma one_sub_ge_exp_neg_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1t_pos : 0 < 1 - t := by linarith
  have h12t_pos : 0 < 1 + 2 * t := by linarith
  have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  calc Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    _ ≤ (1 + 2 * t)⁻¹ := inv_anti₀ h12t_pos hexp
    _ ≤ 1 - t := by
        rw [inv_eq_one_div, div_le_iff₀ h12t_pos]
        exact hprod

/-- Quadratic Taylor lower bound `(1 - u)^2 / 2 ≤ u - 1 - log u` for `0 < u ≤ 1`. -/
theorem sub_one_sub_log_ge_half_sq {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (1 - u) ^ 2 / 2 ≤ u - 1 - Real.log u := by
  let f : ℝ → ℝ := fun t ↦ t - 1 - Real.log t - (1 - t) ^ 2 / 2
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f (1 - 1 / t + (1 - t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt Real.log (1 / t) t := by
      simpa using Real.hasDerivAt_log ht.1.ne'
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - t)) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2)
          ((2 : ℕ) * (1 - t) ^ (2 - 1) * (0 - 1) / 2) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).div_const 2
      refine hd.congr_deriv ?_
      ring
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hanti : AntitoneOn f (Ioc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
    · refine ((continuousOn_id.sub continuousOn_const).sub
        (Real.continuousOn_log.mono fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ ht.1.ne')).sub ?_
      exact ((continuousOn_const.sub continuousOn_id).pow 2).div_const 2
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hderiv t ht).deriv,
        show 1 - 1 / t + (1 - t) = -((1 - t) ^ 2 / t) by field_simp [ht.1.ne']; ring]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) ht.1.le)
  have hle := hanti (⟨hu0, hu1⟩ : u ∈ Ioc (0 : ℝ) 1) (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Ioc 0 1)
    hu1
  dsimp [f] at hle
  simp only [sub_self, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at hle
  linarith

private lemma geom_half_sum_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith [show ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ n) by ring]

/-- Riemann-sum integrand $\frac{R^2 - t}{\pi R^2} e^{-\frac{R^2 - t}{R} (z + \bar{w})}$ for
the limiting edge kernel. -/
noncomputable def edgeIdealPhi (R : ℝ) (a_zw : ℂ) (t : ℝ) : ℂ :=
  (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) *
    Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw)

private lemma edgeIdealPhi_hasDerivAt {R : ℝ} (_hR : 0 < R) (a_zw : ℂ) (t : ℝ) :
    HasDerivAt (edgeIdealPhi R a_zw)
      ((-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ) +
        (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) * (a_zw / (R : ℂ))) *
        Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw)) t := by
  have heq_phi : edgeIdealPhi R a_zw = fun s : ℝ ↦
      ((((R ^ 2 : ℝ) : ℂ) - (s : ℂ)) / ((Real.pi * R ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-((((R ^ 2 : ℝ) : ℂ) - (s : ℂ)) / (R : ℂ)) * a_zw) := by
    ext s
    dsimp [edgeIdealPhi]
    push_cast
    rfl
  rw [heq_phi]
  have h_ofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt
      (fun s : ℝ ↦ (((R ^ 2 : ℝ) : ℂ) - (s : ℂ)) / ((Real.pi * R ^ 2 : ℝ) : ℂ))
      (-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ)) t := by
    have hd := ((hasDerivAt_const t ((R ^ 2 : ℝ) : ℂ)).sub h_ofReal).div_const
      ((Real.pi * R ^ 2 : ℝ) : ℂ)
    refine hd.congr_deriv ?_
    push_cast
    ring
  have harg : HasDerivAt
      (fun s : ℝ ↦ -((((R ^ 2 : ℝ) : ℂ) - (s : ℂ)) / (R : ℂ)) * a_zw)
      (a_zw / (R : ℂ)) t := by
    have hd := ((((hasDerivAt_const t ((R ^ 2 : ℝ) : ℂ)).sub h_ofReal).div_const
      (R : ℂ)).neg).mul_const a_zw
    refine hd.congr_deriv ?_
    ring
  have h2 := (Complex.hasDerivAt_exp _).comp t harg
  refine (h1.mul h2).congr_deriv ?_
  dsimp only [Function.comp_apply]
  push_cast
  ring

private lemma edgeIdealPhi_lip {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {a_zw : ℂ}
    (ha_re : 0 < a_zw.re) (ha_norm : ‖a_zw‖ ≤ 2 * B) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) (R ^ 2)) (ht₂ : t₂ ∈ Icc (0 : ℝ) (R ^ 2)) :
    ‖edgeIdealPhi R a_zw t₁ - edgeIdealPhi R a_zw t₂‖ ≤
      (1 / (Real.pi * R ^ 2) + 2 * B / (Real.pi * R)) * |t₁ - t₂| := by
  let L : ℝ := 1 / (Real.pi * R ^ 2) + 2 * B / (Real.pi * R)
  have hderiv_bound : ∀ t ∈ Icc (0 : ℝ) (R ^ 2),
      ‖((-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ) +
        (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) * (a_zw / (R : ℂ))) *
        Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw))‖ ≤ L := by
    intro t ht
    have h_exp : ‖Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw).re =
          -((R ^ 2 - t) / R) * a_zw.re := by
        rw [show -(((R ^ 2 - t) / R : ℝ) : ℂ) = (((-((R ^ 2 - t) / R) : ℝ) : ℂ)) by
          push_cast; rfl, Complex.re_ofReal_mul]
      rw [hre]
      have hnn : 0 ≤ (R ^ 2 - t) / R := div_nonneg (sub_nonneg.mpr ht.2) hR.le
      nlinarith
    have h_lin : ‖-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ) +
        (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) * (a_zw / (R : ℂ))‖ ≤ L := by
      calc ‖-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ) +
            (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) * (a_zw / (R : ℂ))‖
          ≤ ‖-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ)‖ +
              ‖(((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) * (a_zw / (R : ℂ))‖ :=
            norm_add_le _ _
        _ = 1 / (Real.pi * R ^ 2) +
              ((R ^ 2 - t) / (Real.pi * R ^ 2)) * (‖a_zw‖ / R) := by
            rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr ht.2) (by positivity)),
              norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
        _ ≤ 1 / (Real.pi * R ^ 2) + (R ^ 2 / (Real.pi * R ^ 2)) * ((2 * B) / R) := by
            have h1 : R ^ 2 - t ≤ R ^ 2 := sub_le_self _ ht.1
            gcongr
        _ = L := by dsimp [L]; field_simp [Real.pi_ne_zero, hR.ne']
    rw [norm_mul]
    exact (mul_le_mul h_lin h_exp (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hcont : Continuous (fun t : ℝ ↦
      (-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ) +
        (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) * (a_zw / (R : ℂ))) *
        Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw)) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_mul]
    fun_prop
  have hftc : edgeIdealPhi R a_zw t₁ - edgeIdealPhi R a_zw t₂ =
      ∫ t in t₂..t₁,
        (-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ) +
          (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) * (a_zw / (R : ℂ))) *
          Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ edgeIdealPhi_hasDerivAt hR a_zw t) (hcont.intervalIntegrable t₂ t₁)).symm
  rw [hftc]
  rcases le_total t₂ t₁ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    calc ∫ t in t₂..t₁, ‖(-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ) +
          (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) * (a_zw / (R : ℂ))) *
          Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw)‖
        ≤ ∫ _t in t₂..t₁, L :=
          intervalIntegral.integral_mono_on hle (hcont.norm.intervalIntegrable t₂ t₁)
            intervalIntegrable_const fun t ht ↦ hderiv_bound t ⟨ht₂.1.trans ht.1, ht.2.trans ht₁.2⟩
      _ = L * (t₁ - t₂) := by simp [smul_eq_mul, mul_comm]
  · rw [intervalIntegral.integral_symm, norm_neg, abs_of_nonpos (sub_nonpos.mpr hle),
      neg_sub]
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    calc ∫ t in t₁..t₂, ‖(-((1 / (Real.pi * R ^ 2) : ℝ) : ℂ) +
          (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) * (a_zw / (R : ℂ))) *
          Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw)‖
        ≤ ∫ _t in t₁..t₂, L :=
          intervalIntegral.integral_mono_on hle (hcont.norm.intervalIntegrable t₁ t₂)
            intervalIntegrable_const fun t ht ↦ hderiv_bound t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩
      _ = L * (t₂ - t₁) := by simp [smul_eq_mul, mul_comm]

private lemma norm_edgeIdealPhi_le {R : ℝ} (hR : 0 < R) {a_zw : ℂ} (ha_re : 0 < a_zw.re)
    {t : ℝ} (ht : t ≤ R ^ 2) :
    ‖edgeIdealPhi R a_zw t‖ ≤ (R ^ 2 - t) / (Real.pi * R ^ 2) := by
  dsimp [edgeIdealPhi]
  have h1 : 0 ≤ (R ^ 2 - t) / (Real.pi * R ^ 2) :=
    div_nonneg (sub_nonneg.mpr ht) (by positivity)
  have hexp : ‖Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a_zw).re =
        -((R ^ 2 - t) / R) * a_zw.re := by
      rw [show -(((R ^ 2 - t) / R : ℝ) : ℂ) = (((-((R ^ 2 - t) / R) : ℝ) : ℂ)) by
        push_cast; rfl, Complex.re_ofReal_mul]
    rw [hre]
    have hnn : 0 ≤ (R ^ 2 - t) / R := div_nonneg (sub_nonneg.mpr ht) hR.le
    nlinarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
  exact (mul_le_mul_of_nonneg_left hexp h1).trans_eq (mul_one _)

/-- Exact change of variables identifying the $t \in [1 - c, R^2]$ integral of `edgeIdealPhi`
(multiplied by `edgeSlope R c ^ 2`) with `hardWallKernel z w`. -/
theorem edgeIdeal_integral_eq_hardWall {R c : ℝ} (hR : 0 < R) (hc : 1 - R ^ 2 < c)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    ((edgeSlope R c ^ 2 : ℝ) : ℂ) *
        ∫ t in (1 - c)..(R ^ 2),
          edgeIdealPhi R ((edgeSlope R c : ℂ) * (z + starRingEnd ℂ w)) t =
      hardWallKernel z w := by
  let s₀ : ℝ := edgeSlope R c
  have hs₀_pos : 0 < s₀ := edgeSlope_pos hR hc
  let d : ℝ := R ^ 2 - 1 + c
  have hd_pos : 0 < d := by dsimp [d]; linarith
  let g : ℝ → ℂ := fun u ↦
    ((u / (Real.pi * R ^ 2) : ℝ) : ℂ) *
      Complex.exp (-((u / R : ℝ) : ℂ) * ((s₀ : ℂ) * (z + starRingEnd ℂ w)))
  have hrew : (fun t : ℝ ↦ edgeIdealPhi R ((s₀ : ℂ) * (z + starRingEnd ℂ w)) t) =
      fun t : ℝ ↦ g (R ^ 2 - t) := rfl
  rw [hrew, intervalIntegral.integral_comp_sub_left g (R ^ 2), sub_self,
    show R ^ 2 - (1 - c) = d by dsimp [d]; ring]
  have hmul := intervalIntegral.integral_comp_mul_left
    (f := g) (a := (0 : ℝ)) (b := (1 : ℝ)) hd_pos.ne'
  rw [mul_zero, mul_one, Complex.real_smul] at hmul
  have hscale : (∫ u in (0 : ℝ)..d, g u) =
      (d : ℂ) * ∫ τ in (0 : ℝ)..1, g (d * τ) := by
    have h1 := congrArg (fun v : ℂ ↦ (d : ℂ) * v) hmul.symm
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    simpa [← mul_assoc, mul_inv_cancel₀ hd_ne] using h1
  rw [hscale]
  have hcongr : (fun τ : ℝ ↦ ((s₀ ^ 2 : ℝ) : ℂ) * (d : ℂ) * g (d * τ)) =
      fun τ : ℝ ↦ ((Real.pi : ℂ)⁻¹) *
        ((τ : ℂ) * Complex.exp (-(τ : ℂ) * (z + starRingEnd ℂ w))) := by
    ext τ
    dsimp [g]
    have hexp_arg : -(((d * τ / R : ℝ) : ℂ)) * ((s₀ : ℂ) * (z + starRingEnd ℂ w)) =
        -(τ : ℂ) * (z + starRingEnd ℂ w) := by
      have h1 : (d * τ / R) * s₀ = τ := by
        dsimp [s₀]; rw [edgeSlope_def, show R ^ 2 - 1 + c = d by rfl]
        field_simp [hd_pos.ne', hR.ne']
      calc -(((d * τ / R : ℝ) : ℂ)) * ((s₀ : ℂ) * (z + starRingEnd ℂ w))
          = -(((d * τ / R * s₀ : ℝ) : ℂ)) * (z + starRingEnd ℂ w) := by push_cast; ring
        _ = -(τ : ℂ) * (z + starRingEnd ℂ w) := by rw [h1]
    have hcoeff : ((s₀ ^ 2 : ℝ) : ℂ) * (d : ℂ) * ((d * τ / (Real.pi * R ^ 2) : ℝ) : ℂ) =
        ((Real.pi : ℂ)⁻¹) * (τ : ℂ) := by
      have h1 : s₀ ^ 2 * d * (d * τ / (Real.pi * R ^ 2)) = Real.pi⁻¹ * τ := by
        dsimp [s₀]; rw [edgeSlope_def, show R ^ 2 - 1 + c = d by rfl]
        field_simp [hd_pos.ne', hR.ne', Real.pi_ne_zero]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [hexp_arg, ← mul_assoc, hcoeff, mul_assoc]
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  have h1 : (∫ τ in (0 : ℝ)..1, ((s₀ ^ 2 : ℝ) : ℂ) * (d : ℂ) * g (d * τ)) =
      ∫ τ in (0 : ℝ)..1,
        ((Real.pi : ℂ)⁻¹) * ((τ : ℂ) * Complex.exp (-(τ : ℂ) * (z + starRingEnd ℂ w))) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact congrFun hcongr τ
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← hardWallKernel_eq_integral hz hw]

private lemma edgeSummand_sub_ideal_le {N n : ℕ} (hN : 0 < N) (hn : n ≤ N)
    {R B : ℝ} (hnR : (n : ℝ) ≤ (N : ℝ) * R ^ 2) (hR : 0 < R) (hB : 0 ≤ B)
    (hNB : 2 * B / R ≤ (N : ℝ)) {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    (hzB : ‖z‖ ≤ B) (hwB : ‖w‖ ≤ B) :
    ‖edgeSummand N n R z w - ((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R (z + starRingEnd ℂ w)
        ((n : ℝ) / (N : ℝ))‖ ≤
      Real.exp (2 * B / R) *
        |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| +
        (Real.exp (2 * B / R) * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) /
          (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let a : ℂ := z + starRingEnd ℂ w
  have ha_re : 0 < a.re := by simpa [a, Complex.conj_re] using add_pos hz hw
  have ha_norm : ‖a‖ ≤ 2 * B := by
    calc ‖z + starRingEnd ℂ w‖ ≤ ‖z‖ + ‖starRingEnd ℂ w‖ := norm_add_le _ _
      _ = ‖z‖ + ‖w‖ := by rw [Complex.norm_conj]
      _ ≤ B + B := add_le_add hzB hwB
      _ = 2 * B := by ring
  let p₁ : ℝ := edgePrefactor N n R
  let p₂ : ℝ := (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)
  have hn_div_le : (n : ℝ) / (N : ℝ) ≤ R ^ 2 :=
    (div_le_iff₀ hN_pos).mpr (hnR.trans_eq (mul_comm _ _))
  have hp₂_nn : 0 ≤ p₂ := div_nonneg (sub_nonneg.mpr hn_div_le) (by positivity)
  have hp₂_le : |p₂| ≤ (Real.pi * (N : ℝ))⁻¹ := by
    rw [abs_of_nonneg hp₂_nn]
    dsimp [p₂]
    calc (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)
        ≤ R ^ 2 / (Real.pi * (N : ℝ) * R ^ 2) := by
          gcongr; linarith [show 0 ≤ (n : ℝ) / (N : ℝ) by positivity]
      _ = (Real.pi * (N : ℝ))⁻¹ := by field_simp [Real.pi_ne_zero, hN_pos.ne', hR.ne']
  let E₁ : ℂ := Complex.exp (-(R : ℂ) * a -
    ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ)))
  let E₂ : ℂ := Complex.exp (-(R : ℂ) * a)
  let w₁ : ℂ := 1 + a / ((N : ℂ) * R) + z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2)
  let w₂ : ℂ := Complex.exp (a / ((N : ℂ) * R))
  let P₁ : ℂ := w₁ ^ n
  let P₂ : ℂ := w₂ ^ n
  have hE₁_norm : ‖E₁‖ ≤ 1 := by
    dsimp [E₁]
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hdiv : ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ)) =
        (((Complex.normSq z + Complex.normSq w) / (2 * (N : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Complex.sub_re, hdiv, Complex.ofReal_re]
    have hre_a : (-(R : ℂ) * a).re = -R * a.re := by simp [Complex.mul_re]
    rw [hre_a]
    have hns1 : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
    have hns2 : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
    have hdiv_nn : 0 ≤ (Complex.normSq z + Complex.normSq w) / (2 * (N : ℝ)) := by positivity
    linarith [mul_pos hR ha_re]
  have hE₂_norm : ‖E₂‖ ≤ 1 := by
    dsimp [E₂]
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre_a : (-(R : ℂ) * a).re = -R * a.re := by simp [Complex.mul_re]
    rw [hre_a]
    nlinarith
  have hE_diff : ‖E₁ - E₂‖ ≤ B ^ 2 / (N : ℝ) := by
    let ε : ℝ := (Complex.normSq z + Complex.normSq w) / (2 * (N : ℝ))
    have hε_nn : 0 ≤ ε := by
      dsimp [ε]; exact div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        (by positivity)
    have hε_le : ε ≤ B ^ 2 / (N : ℝ) := by
      dsimp [ε]
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      calc (‖z‖ ^ 2 + ‖w‖ ^ 2) / (2 * (N : ℝ))
          ≤ (B ^ 2 + B ^ 2) / (2 * (N : ℝ)) := by gcongr
        _ = B ^ 2 / (N : ℝ) := by ring
    have heq : E₁ - E₂ = E₂ * ((Real.exp (-ε) - 1 : ℝ) : ℂ) := by
      dsimp [E₁, E₂, ε]
      have hsub_arg : -(R : ℂ) * a -
          ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) / (2 * (N : ℂ)) =
          -(R : ℂ) * a + -(((Complex.normSq z + Complex.normSq w) / (2 * (N : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub_arg, Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_one]
      ring
    rw [heq, norm_mul, Complex.norm_real]
    have hexp_abs : |Real.exp (-ε) - 1| ≤ ε := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
      linarith [Real.add_one_le_exp (-ε)]
    calc ‖E₂‖ * |Real.exp (-ε) - 1| ≤ 1 * ε :=
          mul_le_mul hE₂_norm hexp_abs (abs_nonneg _) zero_le_one
      _ = ε := one_mul _
      _ ≤ B ^ 2 / (N : ℝ) := hε_le
  let A_w : ℝ := Real.exp (2 * B / ((N : ℝ) * R))
  have hAw_ge1 : 1 ≤ A_w := Real.one_le_exp (by positivity)
  have hw₁_le : ‖w₁‖ ≤ A_w := by
    have hfact : w₁ = (1 + z / ((N : ℂ) * R)) * (1 + starRingEnd ℂ w / ((N : ℂ) * R)) := by
      dsimp [w₁, a]; field_simp [hN_ne, hR_ne]; ring
    have h1z : ‖1 + z / ((N : ℂ) * R)‖ ≤ Real.exp (B / ((N : ℝ) * R)) := by
      calc ‖1 + z / ((N : ℂ) * R)‖ ≤ ‖(1 : ℂ)‖ + ‖z / ((N : ℂ) * R)‖ := norm_add_le _ _
        _ = 1 + ‖z‖ / ((N : ℝ) * R) := by
            rw [norm_one, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
              Real.norm_of_nonneg hR.le]
        _ ≤ 1 + B / ((N : ℝ) * R) := by gcongr
        _ ≤ Real.exp (B / ((N : ℝ) * R)) := by linarith [Real.add_one_le_exp (B / ((N : ℝ) * R))]
    have h1w : ‖1 + starRingEnd ℂ w / ((N : ℂ) * R)‖ ≤ Real.exp (B / ((N : ℝ) * R)) := by
      calc ‖1 + starRingEnd ℂ w / ((N : ℂ) * R)‖
          ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w / ((N : ℂ) * R)‖ := norm_add_le _ _
        _ = 1 + ‖w‖ / ((N : ℝ) * R) := by
            rw [norm_one, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast,
              Complex.norm_real, Real.norm_of_nonneg hR.le]
        _ ≤ 1 + B / ((N : ℝ) * R) := by gcongr
        _ ≤ Real.exp (B / ((N : ℝ) * R)) := by linarith [Real.add_one_le_exp (B / ((N : ℝ) * R))]
    rw [hfact, norm_mul]
    calc ‖1 + z / ((N : ℂ) * R)‖ * ‖1 + starRingEnd ℂ w / ((N : ℂ) * R)‖
        ≤ Real.exp (B / ((N : ℝ) * R)) * Real.exp (B / ((N : ℝ) * R)) :=
          mul_le_mul h1z h1w (norm_nonneg _) (Real.exp_pos _).le
      _ = A_w := by dsimp [A_w]; rw [← Real.exp_add]; congr 1; ring
  have hw₂_le : ‖w₂‖ ≤ A_w := by
    dsimp [w₂, A_w]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hdiv : a / ((N : ℂ) * R) = a / (((N : ℝ) * R : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right ((Complex.re_le_norm a).trans ha_norm) (by positivity)
  have hw_diff : ‖w₁ - w₂‖ ≤ 5 * B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2) := by
    let u : ℂ := a / ((N : ℂ) * R)
    have hu_norm : ‖u‖ ≤ 2 * B / ((N : ℝ) * R) := by
      dsimp [u]
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact div_le_div_of_nonneg_right ha_norm (by positivity)
    have hu_le1 : ‖u‖ ≤ 1 := by
      calc ‖u‖ ≤ 2 * B / ((N : ℝ) * R) := hu_norm
        _ = (2 * B / R) / (N : ℝ) := by ring
        _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hNB hN_pos.le
        _ = 1 := div_self hN_pos.ne'
    have hexp_b := Complex.exp_bound hu_le1 (n := 2) (by norm_num)
    have hsum2 : ∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℂ) = 1 + u := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    rw [hsum2] at hexp_b
    have hcoef_le : ((2 : ℕ).succ : ℝ) * ((2 : ℕ).factorial * (2 : ℕ) : ℝ)⁻¹ ≤ 1 := by norm_num
    have hw2_err : ‖w₂ - (1 + u)‖ ≤ 4 * B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2) := by
      calc ‖w₂ - (1 + u)‖
          ≤ ‖u‖ ^ 2 * (((2 : ℕ).succ : ℝ) * ((2 : ℕ).factorial * (2 : ℕ) : ℝ)⁻¹) := hexp_b
        _ ≤ ‖u‖ ^ 2 * 1 := by gcongr
        _ = ‖u‖ ^ 2 := mul_one _
        _ ≤ (2 * B / ((N : ℝ) * R)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
        _ = 4 * B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2) := by ring
    have hw1_err : ‖w₁ - (1 + u)‖ ≤ B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2) := by
      have heq : w₁ - (1 + u) = z * starRingEnd ℂ w / ((N : ℂ) ^ 2 * R ^ 2) := by
        dsimp [w₁, u]; ring
      rw [heq, norm_div, norm_mul, Complex.norm_conj, norm_mul, norm_pow, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have hzw : ‖z‖ * ‖w‖ ≤ B ^ 2 := by
        calc ‖z‖ * ‖w‖ ≤ B * B := mul_le_mul hzB hwB (norm_nonneg w) hB
          _ = B ^ 2 := (sq B).symm
      gcongr
    calc ‖w₁ - w₂‖ = ‖(w₁ - (1 + u)) - (w₂ - (1 + u))‖ := by congr 1; ring
      _ ≤ ‖w₁ - (1 + u)‖ + ‖w₂ - (1 + u)‖ := norm_sub_le _ _
      _ ≤ B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2) + 4 * B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2) :=
          add_le_add hw1_err hw2_err
      _ = 5 * B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2) := by ring
  have hAw_pow : ∀ m : ℕ, m ≤ N → A_w ^ m ≤ Real.exp (2 * B / R) := by
    intro m hm
    calc A_w ^ m ≤ A_w ^ N := pow_le_pow_right₀ hAw_ge1 hm
      _ = Real.exp ((N : ℝ) * (2 * B / ((N : ℝ) * R))) := by
          dsimp [A_w]; rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * B / R) := by
          congr 1; field_simp [hN_pos.ne', hR.ne']
  have hP₁_norm : ‖P₁‖ ≤ Real.exp (2 * B / R) := by
    dsimp [P₁]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hw₁_le n).trans (hAw_pow n hn)
  have hP_diff : ‖P₁ - P₂‖ ≤ (5 * B ^ 2 * Real.exp (2 * B / R) / R ^ 2) / (N : ℝ) := by
    have hprod := norm_prod_sub_prod_le (k := n) (u := fun _ ↦ w₁) (v := fun _ ↦ w₂)
      (A := A_w) (B := 5 * B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2)) (zero_le_one.trans hAw_ge1)
      (by positivity) fun _ ↦ ⟨hw₁_le, hw₂_le, hw_diff⟩
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    calc ‖P₁ - P₂‖ ≤ (n : ℝ) * A_w ^ (n - 1) * (5 * B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2)) := hprod
      _ ≤ (N : ℝ) * Real.exp (2 * B / R) * (5 * B ^ 2 / ((N : ℝ) ^ 2 * R ^ 2)) := by
          have hn_real : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
          have hpow1 : A_w ^ (n - 1) ≤ Real.exp (2 * B / R) :=
            hAw_pow (n - 1) (Nat.sub_le_of_le_add (hn.trans (Nat.le_add_right N 1)))
          gcongr
      _ = (5 * B ^ 2 * Real.exp (2 * B / R) / R ^ 2) / (N : ℝ) := by
          field_simp [hN_pos.ne', hR.ne']
  have hsum_eq : edgeSummand N n R z w = (p₁ : ℂ) * E₁ * P₁ := by
    dsimp [p₁, E₁, P₁, w₁, a]
    exact edgeSummand_def N n R z w
  have hideal_eq : ((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a ((n : ℝ) / (N : ℝ)) =
      (p₂ : ℂ) * E₂ * P₂ := by
    dsimp [edgeIdealPhi, p₂, E₂, P₂, w₂]
    have hP₂_exp : Complex.exp (a / ((N : ℂ) * R)) ^ n =
        Complex.exp ((n : ℂ) * (a / ((N : ℂ) * R))) := (Complex.exp_nat_mul _ n).symm
    rw [hP₂_exp, mul_assoc, ← Complex.exp_add, ← mul_assoc]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    congr 1
    · push_cast; field_simp [hN_ne, hR_ne, hpi_ne]
    · congr 1; push_cast; field_simp [hN_ne, hR_ne]; ring
  rw [hsum_eq, hideal_eq]
  have hsplit : (p₁ : ℂ) * E₁ * P₁ - (p₂ : ℂ) * E₂ * P₂ =
      ((p₁ - p₂ : ℝ) : ℂ) * E₁ * P₁ + (p₂ : ℂ) * (E₁ - E₂) * P₁ + (p₂ : ℂ) * E₂ * (P₁ - P₂) := by
    push_cast; ring
  rw [hsplit]
  have h1 : ‖((p₁ - p₂ : ℝ) : ℂ) * E₁ * P₁‖ ≤ |p₁ - p₂| * Real.exp (2 * B / R) := by
    rw [norm_mul, norm_mul, Complex.norm_real]
    calc |p₁ - p₂| * ‖E₁‖ * ‖P₁‖
        ≤ |p₁ - p₂| * 1 * Real.exp (2 * B / R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hE₁_norm (abs_nonneg (p₁ - p₂))) hP₁_norm
            (norm_nonneg _) (mul_nonneg (abs_nonneg (p₁ - p₂)) zero_le_one)
      _ = |p₁ - p₂| * Real.exp (2 * B / R) := by ring
  have h2 : ‖(p₂ : ℂ) * (E₁ - E₂) * P₁‖ ≤
      (Real.exp (2 * B / R) * (B ^ 2 / Real.pi)) / (N : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real]
    calc |p₂| * ‖E₁ - E₂‖ * ‖P₁‖
        ≤ (Real.pi * (N : ℝ))⁻¹ * (B ^ 2 / (N : ℝ)) * Real.exp (2 * B / R) :=
          mul_le_mul (mul_le_mul hp₂_le hE_diff (norm_nonneg _) (by positivity)) hP₁_norm
            (norm_nonneg _) (by positivity)
      _ = (Real.exp (2 * B / R) * (B ^ 2 / Real.pi)) / (N : ℝ) ^ 2 := by
          field_simp [Real.pi_ne_zero, hN_pos.ne']
  have h3 : ‖(p₂ : ℂ) * E₂ * (P₁ - P₂)‖ ≤
      (Real.exp (2 * B / R) * (5 * B ^ 2 / (Real.pi * R ^ 2))) / (N : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real]
    calc |p₂| * ‖E₂‖ * ‖P₁ - P₂‖
        ≤ (Real.pi * (N : ℝ))⁻¹ * 1 *
            ((5 * B ^ 2 * Real.exp (2 * B / R) / R ^ 2) / (N : ℝ)) :=
          mul_le_mul (mul_le_mul hp₂_le hE₂_norm (norm_nonneg _) (by positivity)) hP_diff
            (norm_nonneg _) (by positivity)
      _ = (Real.exp (2 * B / R) * (5 * B ^ 2 / (Real.pi * R ^ 2))) / (N : ℝ) ^ 2 := by
          field_simp [Real.pi_ne_zero, hN_pos.ne', hR.ne']
  calc ‖((p₁ - p₂ : ℝ) : ℂ) * E₁ * P₁ + (p₂ : ℂ) * (E₁ - E₂) * P₁ + (p₂ : ℂ) * E₂ * (P₁ - P₂)‖
      ≤ ‖((p₁ - p₂ : ℝ) : ℂ) * E₁ * P₁ + (p₂ : ℂ) * (E₁ - E₂) * P₁‖ +
          ‖(p₂ : ℂ) * E₂ * (P₁ - P₂)‖ := norm_add_le _ _
    _ ≤ ‖((p₁ - p₂ : ℝ) : ℂ) * E₁ * P₁‖ + ‖(p₂ : ℂ) * (E₁ - E₂) * P₁‖ +
          ‖(p₂ : ℂ) * E₂ * (P₁ - P₂)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ |p₁ - p₂| * Real.exp (2 * B / R) +
          (Real.exp (2 * B / R) * (B ^ 2 / Real.pi)) / (N : ℝ) ^ 2 +
          (Real.exp (2 * B / R) * (5 * B ^ 2 / (Real.pi * R ^ 2))) / (N : ℝ) ^ 2 := by gcongr
    _ = Real.exp (2 * B / R) *
          |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| +
          (Real.exp (2 * B / R) * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) /
            (N : ℝ) ^ 2 := by ring

private lemma log_div_sqrt_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / Real.sqrt x ≤ 4 / x ^ ((1 / 4 : ℝ)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let u : ℝ := x ^ ((1 / 4 : ℝ))
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log x ≤ 4 * u := by
    have h1 := Real.log_le_sub_one_of_pos hu0
    have h2 : Real.log u = (1 / 4 : ℝ) * Real.log x := by dsimp [u]; rw [Real.log_rpow hx0]
    linarith
  have hu2 : u ^ 2 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  calc Real.log x / Real.sqrt x ≤ (4 * u) / u ^ 2 := by
        rw [← hu2]; exact div_le_div_of_nonneg_right hlog (sq_nonneg u)
    _ = 4 / u := by field_simp [hu0.ne']

/-- Eventually $K \le \log N$ as $N \to \infty$. -/
theorem eventually_le_log (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K ≤ Real.log (N : ℝ) := by
  refine eventually_atTop.mpr ⟨Nat.ceil (Real.exp K) + 1, fun N hN ↦ ?_⟩
  have hexp : Real.exp K ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp K) ≤ N))
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos K) hexp

/-- Eventually $\log N / \sqrt{N} \le \varepsilon$ as $N \to \infty$ for any $\varepsilon > 0$. -/
theorem eventually_log_div_sqrt_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / Real.sqrt (N : ℝ) ≤ ε := by
  refine eventually_atTop.mpr ⟨Nat.ceil ((4 / ε) ^ 4) + 1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  have h4 : (4 / ε) ^ 4 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    conv_rhs =>
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hN0.le,
        show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((4 / ε) ^ 4) ≤ N))
  have hpow : 4 / ε ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
  calc Real.log (N : ℝ) / Real.sqrt (N : ℝ)
      ≤ 4 / (N : ℝ) ^ (1 / 4 : ℝ) := log_div_sqrt_le hN1
    _ ≤ 4 / (4 / ε) := by gcongr
    _ = ε := by field_simp [hε.ne']

/-- Monotonicity of `Real.regularizedUpperGamma a z` in integer order `a ≥ 1`. -/
theorem regularizedUpperGamma_mono_nat {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {z : ℝ}
    (hz : 0 < z) :
    Real.regularizedUpperGamma (a : ℝ) z ≤ Real.regularizedUpperGamma (b : ℝ) z := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (incomplete_gamma_monotone (ha.trans hm) hz).le

/-! ### 3. Step B ($E_1$ and $E_2$ Estimates) -/

/-- Step B ($E_1$ estimate, Equation `E1 estimate` in `arXiv:2511.12654`): uniform
$O((\log^2 N)/N)$ convergence of the lower bulk edge sum to the `edgeIdealPhi` integral. -/
theorem edge_E1_bound {R c B : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, overcrowdingCount c N ≤ N → ∀ {z w : ℂ},
      0 < z.re → 0 < w.re → ‖z‖ ≤ B → ‖w‖ ≤ B →
      let n_mid := Nat.floor ((N : ℝ) * R ^ 2 - Real.sqrt (N : ℝ) * Real.log (N : ℝ))
      N - overcrowdingCount c N ≤ n_mid + 1 ∧ n_mid + 1 ≤ N ∧
      ‖(∑ n ∈ Finset.Ico (N - overcrowdingCount c N) (n_mid + 1), edgeSummand N n R z w) -
        ∫ t in (1 - c)..(R ^ 2), edgeIdealPhi R (z + starRingEnd ℂ w) t‖ ≤
        C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, N_mid, hmid⟩ := edgePrefactor_asymp_mid hR0
  have hc_pos : 0 < c := by nlinarith
  have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hgap_c : 0 < R ^ 2 - (1 - c) := by linarith
  have hgap_1 : 0 < 1 - R ^ 2 := by nlinarith
  let E_B : ℝ := Real.exp (2 * B / R)
  let L_phi : ℝ := 1 / (Real.pi * R ^ 2) + 2 * B / (Real.pi * R)
  let C_pre : ℝ := (128 / (Real.pi * R ^ 2) + 2 / Real.pi) + (C₁ + 2 * C₂)
  let C : ℝ := E_B * C_pre + E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi) +
    L_phi + 1 / Real.pi + 4 / (Real.pi * R ^ 2)
  refine ⟨C, by positivity, ?_⟩
  let η : ℝ := min ((R ^ 2 - (1 - c)) / 4) (min (R ^ 2 / 4) ((1 - R ^ 2) / 4))
  have hη : 0 < η := by positivity
  filter_upwards [eventually_ge_atTop N_mid, eventually_ge_atTop 3,
    eventually_ge_atTop (Nat.ceil (2 * B / R) + 1),
    eventually_ge_atTop (Nat.ceil (4 / η) + 1),
    eventually_le_log 4, eventually_log_div_sqrt_le hη] with
      N hN_mid hN3 hNB hNη hlog4 hratio
  intro hm z w hz hw hzB hwB n_mid
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hN_ge_4η : 4 / η ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / η) ≤ N))
  have hNB_le : 2 * B / R ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * B / R) ≤ N))
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hlog_le_sq : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
  have hlog_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by positivity
  let δ : ℝ := Real.sqrt (N : ℝ) * Real.log (N : ℝ)
  have hδ_eq : δ = (N : ℝ) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
    rw [eq_comm, mul_div_assoc', div_eq_iff hsqrtN_pos.ne']
    dsimp [δ]
    rw [mul_right_comm, Real.mul_self_sqrt hN_pos.le]
  have hδ_le_ηN : δ ≤ η * (N : ℝ) := by
    rw [hδ_eq, mul_comm η (N : ℝ)]
    exact mul_le_mul_of_nonneg_left hratio hN_pos.le
  have h4_le_ηN : 4 ≤ η * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hN_ge_4η hη.le
    rw [mul_div_cancel₀ _ hη.ne'] at h1
    exact h1
  have h1_le_sqrtN : 1 ≤ Real.sqrt (N : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hδ_ge4 : 4 ≤ δ := by dsimp [δ]; nlinarith
  have hδ_c : δ ≤ (R ^ 2 - (1 - c)) / 4 * (N : ℝ) :=
    hδ_le_ηN.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le)
  have hδ_R2 : δ ≤ (R ^ 2 / 4) * (N : ℝ) :=
    hδ_le_ηN.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      hN_pos.le)
  have hδ_1R2 : δ ≤ ((1 - R ^ 2) / 4) * (N : ℝ) :=
    hδ_le_ηN.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      hN_pos.le)
  have h4_c : 4 ≤ (R ^ 2 - (1 - c)) / 4 * (N : ℝ) :=
    h4_le_ηN.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le)
  have h4_R2 : 4 ≤ (R ^ 2 / 4) * (N : ℝ) :=
    h4_le_ηN.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      hN_pos.le)
  have h4_1R2 : 4 ≤ ((1 - R ^ 2) / 4) * (N : ℝ) :=
    h4_le_ηN.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      hN_pos.le)
  let m : ℕ := overcrowdingCount c N
  let n_lo : ℕ := Nat.floor ((N : ℝ) * R ^ 2 / 2)
  have hm_lt : c * (N : ℝ) - 1 < (m : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
  have hm_le_real : (m : ℝ) ≤ c * (N : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.floor_le (by positivity)
  have hNm_cast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm
  have hNm_ge_real : (1 - c) * (N : ℝ) ≤ ((N - m : ℕ) : ℝ) := by linarith
  have hNm_lt_real : ((N - m : ℕ) : ℝ) < (1 - c) * (N : ℝ) + 1 := by linarith
  have hn_mid_le : (n_mid : ℝ) ≤ (N : ℝ) * R ^ 2 - δ := by
    dsimp [n_mid]; exact Nat.floor_le (by linarith)
  have hn_mid_gt : (N : ℝ) * R ^ 2 - δ - 1 < (n_mid : ℝ) := by
    dsimp [n_mid]; exact Nat.sub_one_lt_floor _
  have hn_lo_le : (n_lo : ℝ) ≤ (N : ℝ) * R ^ 2 / 2 := by
    dsimp [n_lo]; exact Nat.floor_le (by positivity)
  have hn_lo_gt : (N : ℝ) * R ^ 2 / 2 - 1 < (n_lo : ℝ) := by
    dsimp [n_lo]; exact Nat.sub_one_lt_floor _
  have hNm_le_mid : N - m ≤ n_mid := by
    exact_mod_cast (by linarith : ((N - m : ℕ) : ℝ) < (n_mid : ℝ)).le
  have hn_lo_le_mid : n_lo ≤ n_mid := by
    exact_mod_cast (by linarith : (n_lo : ℝ) < (n_mid : ℝ)).le
  have hn_mid1_le_R2 : ((n_mid + 1 : ℕ) : ℝ) ≤ (N : ℝ) * R ^ 2 := by push_cast; linarith
  have hn_mid1_lt_N : n_mid + 1 < N := by
    exact_mod_cast (by linarith : ((n_mid + 1 : ℕ) : ℝ) < (N : ℝ))
  refine ⟨by omega, hn_mid1_lt_N.le, ?_⟩
  let a : ℂ := z + starRingEnd ℂ w
  have ha_re : 0 < a.re := by simpa [a, Complex.conj_re] using add_pos hz hw
  have ha_norm : ‖a‖ ≤ 2 * B := by
    calc ‖z + starRingEnd ℂ w‖ ≤ ‖z‖ + ‖starRingEnd ℂ w‖ := norm_add_le _ _
      _ = ‖z‖ + ‖w‖ := by rw [Complex.norm_conj]
      _ ≤ B + B := add_le_add hzB hwB
      _ = 2 * B := by ring
  let n_cut : ℕ := max (N - m) (n_lo + 1)
  have hcut_lo : N - m ≤ n_cut := le_max_left _ _
  have hcut_hi : n_cut ≤ n_mid + 1 := max_le (by omega) (by omega)
  have hpre_left : ∑ n ∈ Finset.Ico (N - m) n_cut,
      |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| ≤
      (128 / (Real.pi * R ^ 2) + 2 / Real.pi) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Ico (N - m) n_cut,
        |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| ≤
        (Real.pi * (N : ℝ))⁻¹ * (128 / ((N : ℝ) * R ^ 2) + (1 / 2 : ℝ) ^ n) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rcases lt_or_ge n (n_lo + 1) with hn' | hn'
      · exact edgePrefactor_small_n_bound hN_pos_nat hR0
          ((Nat.cast_le.mpr (by omega : n ≤ n_lo)).trans hn_lo_le)
      · exact absurd hn.2 (not_lt.mpr (max_le hn.1 hn'))
    have hpow2 : ∑ n ∈ Finset.Ico (N - m) n_cut, (1 / 2 : ℝ) ^ n ≤ 2 := by
      have hsub : Finset.Ico (N - m) n_cut ⊆ Finset.range N := by
        intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (geom_half_sum_le_two N)
    calc ∑ n ∈ Finset.Ico (N - m) n_cut,
          |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)|
        ≤ ∑ n ∈ Finset.Ico (N - m) n_cut,
            (Real.pi * (N : ℝ))⁻¹ * (128 / ((N : ℝ) * R ^ 2) + (1 / 2 : ℝ) ^ n) :=
          Finset.sum_le_sum hterm
      _ = (Real.pi * (N : ℝ))⁻¹ *
            ((Finset.Ico (N - m) n_cut).card * (128 / ((N : ℝ) * R ^ 2)) +
              ∑ n ∈ Finset.Ico (N - m) n_cut, (1 / 2 : ℝ) ^ n) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.pi * (N : ℝ))⁻¹ * ((N : ℝ) * (128 / ((N : ℝ) * R ^ 2)) + 2) := by
          have hcard : ((Finset.Ico (N - m) n_cut).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico (N - m) n_cut).card ≤ N)
          gcongr
      _ = (128 / (Real.pi * R ^ 2) + 2 / Real.pi) / (N : ℝ) := by
          field_simp [Real.pi_ne_zero, hN_pos.ne', hR0.ne']
      _ ≤ (128 / (Real.pi * R ^ 2) + 2 / Real.pi) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
          rw [div_eq_mul_inv (128 / (Real.pi * R ^ 2) + 2 / Real.pi), ← one_div]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right h1_le_sq hN_pos.le) (by positivity)
  have hpre_right : ∑ n ∈ Finset.Ico n_cut (n_mid + 1),
      |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| ≤
      (C₁ + 2 * C₂) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Ico n_cut (n_mid + 1),
        |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| ≤
        C₁ / (N : ℝ) ^ 2 + C₂ / ((N : ℝ) * (((n_mid - n : ℕ) : ℝ) + 1)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn_lo_lt : (N : ℝ) * R ^ 2 / 2 < (n : ℝ) := by
        have h1 : n_lo + 1 ≤ n := le_trans (le_max_right _ _) hn.1
        have h2 : ((n_lo + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h1
        push_cast at h2; linarith
      have hn_hi_le : (n : ℝ) ≤ (N : ℝ) * R ^ 2 - δ :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ hn.2)).trans hn_mid_le
      have hmid_n := hmid N hN_mid n hn_lo_lt hn_hi_le
      have hden_ge : ((n_mid - n : ℕ) : ℝ) + 1 ≤ (N : ℝ) * R ^ 2 - (n : ℝ) - 1 := by
        have hle : n ≤ n_mid := Nat.le_of_lt_succ hn.2
        rw [Nat.cast_sub hle]
        linarith
      have hden_pos : 0 < (N : ℝ) * (((n_mid - n : ℕ) : ℝ) + 1) := by positivity
      calc |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)|
          ≤ C₁ / (N : ℝ) ^ 2 + C₂ / ((N : ℝ) * ((N : ℝ) * R ^ 2 - (n : ℝ) - 1)) := hmid_n
        _ ≤ C₁ / (N : ℝ) ^ 2 + C₂ / ((N : ℝ) * (((n_mid - n : ℕ) : ℝ) + 1)) := by gcongr
    have hharm : ∑ n ∈ Finset.Ico n_cut (n_mid + 1), (1 : ℝ) / (((n_mid - n : ℕ) : ℝ) + 1) ≤
        1 + Real.log (N : ℝ) := by
      have hbij : ∑ n ∈ Finset.Ico n_cut (n_mid + 1), (1 : ℝ) / (((n_mid - n : ℕ) : ℝ) + 1) =
          ∑ j ∈ (Finset.Ico n_cut (n_mid + 1)).image (fun n ↦ n_mid - n),
            (1 : ℝ) / ((j : ℝ) + 1) := by
        refine (Finset.sum_image (f := fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1))
          (g := fun n : ℕ ↦ n_mid - n) fun n₁ hn₁ n₂ hn₂ heq ↦ ?_).symm
        rw [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
        dsimp only at heq
        omega
      have hsub : (Finset.Ico n_cut (n_mid + 1)).image (fun n ↦ n_mid - n) ⊆ Finset.range N := by
        intro j hj
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_range]
        omega
      rw [hbij]
      calc ∑ j ∈ (Finset.Ico n_cut (n_mid + 1)).image (fun n ↦ n_mid - n),
            (1 : ℝ) / ((j : ℝ) + 1)
          ≤ ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ 1 + Real.log (max 1 (N : ℝ)) := harmonic_sum_le_one_add_log N
        _ = 1 + Real.log (N : ℝ) := by rw [max_eq_right (by linarith : (1 : ℝ) ≤ (N : ℝ))]
    calc ∑ n ∈ Finset.Ico n_cut (n_mid + 1),
          |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)|
        ≤ ∑ n ∈ Finset.Ico n_cut (n_mid + 1),
            (C₁ / (N : ℝ) ^ 2 + C₂ / ((N : ℝ) * (((n_mid - n : ℕ) : ℝ) + 1))) :=
          Finset.sum_le_sum hterm
      _ = (Finset.Ico n_cut (n_mid + 1)).card * (C₁ / (N : ℝ) ^ 2) +
            (C₂ / (N : ℝ)) * ∑ n ∈ Finset.Ico n_cut (n_mid + 1),
              (1 : ℝ) / (((n_mid - n : ℕ) : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ (N : ℝ) * (C₁ / (N : ℝ) ^ 2) + (C₂ / (N : ℝ)) * (1 + Real.log (N : ℝ)) := by
          have hcard : ((Finset.Ico n_cut (n_mid + 1)).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by rw [Nat.card_Ico]; omega :
              (Finset.Ico n_cut (n_mid + 1)).card ≤ N)
          gcongr
      _ ≤ C₁ * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
            (C₂ / (N : ℝ)) * (2 * (Real.log (N : ℝ)) ^ 2) := by
          have h1 : (N : ℝ) * (C₁ / (N : ℝ) ^ 2) = C₁ / (N : ℝ) := by
            field_simp [hN_pos.ne']
          have h2 : C₁ / (N : ℝ) ≤ C₁ * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
            rw [div_eq_mul_inv C₁, ← one_div]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right h1_le_sq hN_pos.le) hC₁.le
          have h3 : 1 + Real.log (N : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 := by
            linarith only [h1_le_sq, hlog_le_sq]
          rw [h1]
          exact add_le_add h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = (C₁ + 2 * C₂) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by ring
  let q : ℕ → ℝ := fun n ↦ (n : ℝ) / (N : ℝ)
  have hsum_step :
      ‖(∑ n ∈ Finset.Ico (N - m) (n_mid + 1), edgeSummand N n R z w) -
        ∑ n ∈ Finset.Ico (N - m) (n_mid + 1), ((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a (q n)‖ ≤
      (E_B * C_pre + E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) *
        ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit_pre :
        (∑ n ∈ Finset.Ico (N - m) (n_mid + 1),
          |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)|) ≤
        C_pre * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
      rw [← Finset.sum_Ico_consecutive _ hcut_lo hcut_hi]
      linarith [show C_pre * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) =
        (128 / (Real.pi * R ^ 2) + 2 / Real.pi) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
          (C₁ + 2 * C₂) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) by dsimp [C_pre]; ring]
    calc ‖∑ n ∈ Finset.Ico (N - m) (n_mid + 1),
          (edgeSummand N n R z w - ((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a (q n))‖
        ≤ ∑ n ∈ Finset.Ico (N - m) (n_mid + 1),
            ‖edgeSummand N n R z w - ((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a (q n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico (N - m) (n_mid + 1),
            (E_B * |edgePrefactor N n R -
                (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)| +
              (E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) / (N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          have hn_le_N : n ≤ N := by omega
          have hnR : (n : ℝ) ≤ (N : ℝ) * R ^ 2 :=
            (Nat.cast_le.mpr (by omega : n ≤ n_mid + 1)).trans hn_mid1_le_R2
          exact edgeSummand_sub_ideal_le hN_pos_nat hn_le_N hnR hR0 hB hNB_le hz hw hzB hwB
      _ = E_B * (∑ n ∈ Finset.Ico (N - m) (n_mid + 1),
            |edgePrefactor N n R - (R ^ 2 - (n : ℝ) / (N : ℝ)) / (Real.pi * (N : ℝ) * R ^ 2)|) +
            (Finset.Ico (N - m) (n_mid + 1)).card *
              ((E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) / (N : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ E_B * (C_pre * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) +
            (N : ℝ) * ((E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) /
              (N : ℝ) ^ 2) := by
          have hcard : ((Finset.Ico (N - m) (n_mid + 1)).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by rw [Nat.card_Ico]; omega :
              (Finset.Ico (N - m) (n_mid + 1)).card ≤ N)
          gcongr
      _ ≤ (E_B * C_pre + E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) *
            ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
          have h1 : (N : ℝ) * ((E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) /
              (N : ℝ) ^ 2) =
              (E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) / (N : ℝ) := by
            field_simp [hN_pos.ne']
          have h2 : (E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) / (N : ℝ) ≤
              (E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) *
                ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
            rw [div_eq_mul_inv (_ * _), ← one_div]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right h1_le_sq hN_pos.le) (by positivity)
          linarith
  have hcont_phi : Continuous (edgeIdealPhi R a) := by
    have heq : edgeIdealPhi R a = fun t : ℝ ↦
        (((R ^ 2 - t) / (Real.pi * R ^ 2) : ℝ) : ℂ) *
          Complex.exp (-(((R ^ 2 - t) / R : ℝ) : ℂ) * a) := rfl
    rw [heq]; fun_prop
  have hriem :
      ‖(∑ n ∈ Finset.Ico (N - m) (n_mid + 1), ((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a (q n)) -
        ∫ t in q (N - m)..q (n_mid + 1), edgeIdealPhi R a t‖ ≤
      L_phi * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := q) (m := N - m) (n := n_mid + 1) (μ := volume) (by omega)
      (fun k _ ↦ hcont_phi.intervalIntegrable _ _)
    rw [← hadj, ← Finset.sum_sub_distrib]
    have hterm : ∀ n ∈ Finset.Ico (N - m) (n_mid + 1),
        ‖((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a (q n) -
          ∫ t in q n..q (n + 1), edgeIdealPhi R a t‖ ≤ L_phi / (N : ℝ) ^ 2 := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hlen : q (n + 1) - q n = (N : ℝ)⁻¹ := by
        dsimp [q]; push_cast; field_simp [hN_pos.ne']; ring
      have hconst : ((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a (q n) =
          ∫ _t in q n..q (n + 1), edgeIdealPhi R a (q n) := by
        rw [intervalIntegral.integral_const, hlen, Complex.real_smul, Complex.ofReal_inv,
          Complex.ofReal_natCast]
      have hle_q : q n ≤ q (n + 1) := by dsimp [q]; gcongr; exact Nat.le_succ n
      have hqn_Icc : q n ∈ Icc (0 : ℝ) (R ^ 2) := by
        refine ⟨by dsimp [q]; positivity, ?_⟩
        dsimp [q]; rw [div_le_iff₀ hN_pos]
        exact (Nat.cast_le.mpr (by omega : n ≤ n_mid + 1)).trans
          (hn_mid1_le_R2.trans_eq (mul_comm _ _))
      have hqn1_Icc : q (n + 1) ∈ Icc (0 : ℝ) (R ^ 2) := by
        refine ⟨by dsimp [q]; positivity, ?_⟩
        dsimp [q]; rw [div_le_iff₀ hN_pos]
        exact (Nat.cast_le.mpr (by omega : n + 1 ≤ n_mid + 1)).trans
          (hn_mid1_le_R2.trans_eq (mul_comm _ _))
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hcont_phi.intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_integral_norm hle_q).trans ?_
      have hcont_diff : Continuous (fun t : ℝ ↦ ‖edgeIdealPhi R a (q n) - edgeIdealPhi R a t‖) :=
        (continuous_const.sub hcont_phi).norm
      calc ∫ t in q n..q (n + 1), ‖edgeIdealPhi R a (q n) - edgeIdealPhi R a t‖
          ≤ ∫ _t in q n..q (n + 1), L_phi * (N : ℝ)⁻¹ := by
            refine intervalIntegral.integral_mono_on hle_q (hcont_diff.intervalIntegrable _ _)
              intervalIntegrable_const fun t ht ↦ ?_
            have ht_Icc : t ∈ Icc (0 : ℝ) (R ^ 2) :=
              ⟨hqn_Icc.1.trans ht.1, ht.2.trans hqn1_Icc.2⟩
            have hdist : |q n - t| ≤ (N : ℝ)⁻¹ := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
              linarith [ht.2]
            exact (edgeIdealPhi_lip hR0 hB ha_re ha_norm hqn_Icc ht_Icc).trans
              (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = L_phi / (N : ℝ) ^ 2 := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul]; ring
    calc ‖∑ n ∈ Finset.Ico (N - m) (n_mid + 1),
          (((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a (q n) -
            ∫ t in q n..q (n + 1), edgeIdealPhi R a t)‖
        ≤ ∑ n ∈ Finset.Ico (N - m) (n_mid + 1),
            ‖((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a (q n) -
              ∫ t in q n..q (n + 1), edgeIdealPhi R a t‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico (N - m) (n_mid + 1), (L_phi / (N : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (Finset.Ico (N - m) (n_mid + 1)).card * (L_phi / (N : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (L_phi / (N : ℝ) ^ 2) := by
          have hcard : ((Finset.Ico (N - m) (n_mid + 1)).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by rw [Nat.card_Ico]; omega :
              (Finset.Ico (N - m) (n_mid + 1)).card ≤ N)
          gcongr
      _ = L_phi / (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ L_phi * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
          rw [div_eq_mul_inv L_phi, ← one_div]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right h1_le_sq hN_pos.le) (by positivity)
  have h1c_le_q : 1 - c ≤ q (N - m) := by dsimp [q]; rw [le_div_iff₀ hN_pos]; exact hNm_ge_real
  have hq_le_mid : q (N - m) ≤ q (n_mid + 1) := by dsimp [q]; gcongr; omega
  have hmid_le_R2 : q (n_mid + 1) ≤ R ^ 2 := by
    dsimp [q]; rw [div_le_iff₀ hN_pos]; exact hn_mid1_le_R2.trans_eq (mul_comm _ _)
  have hleft_gap :
      ‖∫ t in (1 - c)..q (N - m), edgeIdealPhi R a t‖ ≤
        (1 / Real.pi) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
    have hlen : q (N - m) - (1 - c) ≤ (N : ℝ)⁻¹ := by
      dsimp [q]; rw [sub_le_iff_le_add, div_le_iff₀ hN_pos]
      have h1 : (1 - c + (N : ℝ)⁻¹) * (N : ℝ) = (1 - c) * (N : ℝ) + 1 := by
        field_simp [hN_pos.ne']
      linarith
    refine (intervalIntegral.norm_integral_le_integral_norm h1c_le_q).trans ?_
    calc ∫ t in (1 - c)..q (N - m), ‖edgeIdealPhi R a t‖
        ≤ ∫ _t in (1 - c)..q (N - m), (1 / Real.pi) := by
          refine intervalIntegral.integral_mono_on h1c_le_q
            (hcont_phi.norm.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
          have ht_le : t ≤ R ^ 2 := ht.2.trans (hq_le_mid.trans hmid_le_R2)
          have h0_le : 0 ≤ t := h1c_nn.trans ht.1
          calc ‖edgeIdealPhi R a t‖ ≤ (R ^ 2 - t) / (Real.pi * R ^ 2) :=
                norm_edgeIdealPhi_le hR0 ha_re ht_le
            _ ≤ R ^ 2 / (Real.pi * R ^ 2) := by gcongr; linarith
            _ = 1 / Real.pi := by field_simp [Real.pi_ne_zero, hR0.ne']
      _ = (q (N - m) - (1 - c)) * (1 / Real.pi) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (N : ℝ)⁻¹ * (1 / Real.pi) := by gcongr
      _ ≤ (1 / Real.pi) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
          rw [mul_comm (N : ℝ)⁻¹, ← one_div]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right h1_le_sq hN_pos.le) (by positivity)
  have hright_gap :
      ‖∫ t in q (n_mid + 1)..(R ^ 2), edgeIdealPhi R a t‖ ≤
        (4 / (Real.pi * R ^ 2)) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
    have hwidth : R ^ 2 - q (n_mid + 1) ≤ (δ + 1) / (N : ℝ) := by
      dsimp [q]; push_cast
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]
      have : R ^ 2 * (N : ℝ) = (N : ℝ) * R ^ 2 := mul_comm _ _
      linarith
    have hδ2 : δ + 1 ≤ 2 * δ := by linarith
    have hwidth2 : R ^ 2 - q (n_mid + 1) ≤ (2 * δ) / (N : ℝ) :=
      hwidth.trans (div_le_div_of_nonneg_right hδ2 hN_pos.le)
    refine (intervalIntegral.norm_integral_le_integral_norm hmid_le_R2).trans ?_
    calc ∫ t in q (n_mid + 1)..(R ^ 2), ‖edgeIdealPhi R a t‖
        ≤ ∫ _t in q (n_mid + 1)..(R ^ 2), ((2 * δ / (N : ℝ)) / (Real.pi * R ^ 2)) := by
          refine intervalIntegral.integral_mono_on hmid_le_R2
            (hcont_phi.norm.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
          calc ‖edgeIdealPhi R a t‖ ≤ (R ^ 2 - t) / (Real.pi * R ^ 2) :=
                norm_edgeIdealPhi_le hR0 ha_re ht.2
            _ ≤ (R ^ 2 - q (n_mid + 1)) / (Real.pi * R ^ 2) := by gcongr; exact ht.1
            _ ≤ (2 * δ / (N : ℝ)) / (Real.pi * R ^ 2) := by gcongr
      _ = (R ^ 2 - q (n_mid + 1)) * ((2 * δ / (N : ℝ)) / (Real.pi * R ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (2 * δ / (N : ℝ)) * ((2 * δ / (N : ℝ)) / (Real.pi * R ^ 2)) := by gcongr
      _ = (4 / (Real.pi * R ^ 2)) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
          dsimp [δ]
          rw [show (2 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)) *
              ((2 * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)) / (Real.pi * R ^ 2)) =
              (4 / (Real.pi * R ^ 2)) *
                ((Real.sqrt (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) / (N : ℝ) ^ 2) by ring,
            Real.sq_sqrt hN_pos.le]
          field_simp [Real.pi_ne_zero, hR0.ne', hN_pos.ne']
  have hint_split :
      ∫ t in (1 - c)..(R ^ 2), edgeIdealPhi R a t =
        (∫ t in (1 - c)..q (N - m), edgeIdealPhi R a t) +
        (∫ t in q (N - m)..q (n_mid + 1), edgeIdealPhi R a t) +
        (∫ t in q (n_mid + 1)..(R ^ 2), edgeIdealPhi R a t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_phi.intervalIntegrable (μ := volume) (1 - c) (q (N - m)))
      (hcont_phi.intervalIntegrable (μ := volume) (q (N - m)) (q (n_mid + 1)))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_phi.intervalIntegrable (μ := volume) (1 - c) (q (n_mid + 1)))
      (hcont_phi.intervalIntegrable (μ := volume) (q (n_mid + 1)) (R ^ 2))
    rw [← h1] at h2
    exact h2.symm
  let S_n := ∑ n ∈ Finset.Ico (N - m) (n_mid + 1), edgeSummand N n R z w
  let S_i := ∑ n ∈ Finset.Ico (N - m) (n_mid + 1), ((N : ℝ)⁻¹ : ℂ) * edgeIdealPhi R a (q n)
  let I₁ := ∫ t in (1 - c)..q (N - m), edgeIdealPhi R a t
  let I₂ := ∫ t in q (N - m)..q (n_mid + 1), edgeIdealPhi R a t
  let I₃ := ∫ t in q (n_mid + 1)..(R ^ 2), edgeIdealPhi R a t
  have heq : (∑ n ∈ Finset.Ico (N - overcrowdingCount c N) (n_mid + 1), edgeSummand N n R z w) -
      ∫ t in (1 - c)..(R ^ 2), edgeIdealPhi R (z + starRingEnd ℂ w) t =
      (S_n - S_i) + (S_i - I₂) - I₁ - I₃ := by
    have hsplit_main :
        ∫ t in (1 - c)..(R ^ 2), edgeIdealPhi R (z + starRingEnd ℂ w) t = I₁ + I₂ + I₃ :=
      hint_split
    rw [hsplit_main]
    dsimp only [S_n, S_i, m]
    ring
  rw [heq]
  calc ‖(S_n - S_i) + (S_i - I₂) - I₁ - I₃‖
      ≤ ‖(S_n - S_i) + (S_i - I₂) - I₁‖ + ‖I₃‖ := norm_sub_le _ _
    _ ≤ (‖(S_n - S_i) + (S_i - I₂)‖ + ‖I₁‖) + ‖I₃‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((‖S_n - S_i‖ + ‖S_i - I₂‖) + ‖I₁‖) + ‖I₃‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ ((E_B * C_pre + E_B * (5 * B ^ 2 / (Real.pi * R ^ 2) + B ^ 2 / Real.pi)) *
          ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
          L_phi * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) +
          (1 / Real.pi) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) +
          (4 / (Real.pi * R ^ 2)) * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by gcongr
    _ = C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by dsimp [C]; ring

/-- Step B ($E_2$ estimate, Equation `E2 estimate` in `arXiv:2511.12654`, corrected from
$O((\log N) / N)$ to $O((\log^2 N) / N)$): uniform bound over the transition window
$N R^2 - \sqrt{N} \log N < n \le N R^2 + \sqrt{N} \log N$. -/
theorem edge_E2_bound {R B : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (_hB : 0 ≤ B) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ {z w : ℂ},
      0 < z.re → 0 < w.re → ‖z‖ ≤ B → ‖w‖ ≤ B →
      let n_mid := Nat.floor ((N : ℝ) * R ^ 2 - Real.sqrt (N : ℝ) * Real.log (N : ℝ))
      let n_hi := Nat.floor ((N : ℝ) * R ^ 2 + Real.sqrt (N : ℝ) * Real.log (N : ℝ))
      n_mid + 1 ≤ n_hi + 1 ∧ n_hi + 1 ≤ N ∧
      ‖∑ n ∈ Finset.Ico (n_mid + 1) (n_hi + 1), edgeSummand N n R z w‖ ≤
        C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  let C : ℝ := 24 * Real.exp (2 * B / R + 1) / (Real.pi * R ^ 2)
  refine ⟨C, by positivity, ?_⟩
  let η : ℝ := min (R ^ 2 / 8) ((1 - R ^ 2) / 4)
  have hη : 0 < η := by
    have h1R2 : 0 < 1 - R ^ 2 := by nlinarith
    positivity
  filter_upwards [eventually_ge_atTop 16, eventually_le_log 4,
    eventually_log_div_sqrt_le hη, eventually_ge_atTop (Nat.ceil (4 / η) + 1)] with
      N hN16 hlog4 hratio hNη
  intro z w hz hw hzB hwB n_mid n_hi
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_ge4 : 4 ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hN16)
  have hN_ge_4η : 4 / η ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / η) ≤ N))
  let δ : ℝ := Real.sqrt (N : ℝ) * Real.log (N : ℝ)
  have hδ_eq : δ = (N : ℝ) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
    rw [eq_comm, mul_div_assoc', div_eq_iff hsqrtN_pos.ne']
    dsimp [δ]
    rw [mul_right_comm, Real.mul_self_sqrt hN_pos.le]
  have hδ_le_ηN : δ ≤ η * (N : ℝ) := by
    rw [hδ_eq, mul_comm η (N : ℝ)]
    exact mul_le_mul_of_nonneg_left hratio hN_pos.le
  have h4_le_ηN : 4 ≤ η * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hN_ge_4η hη.le
    rw [mul_div_cancel₀ _ hη.ne'] at h1
    exact h1
  have hδ_R2 : δ ≤ (R ^ 2 / 8) * (N : ℝ) :=
    hδ_le_ηN.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le)
  have hδ_1R2 : δ ≤ ((1 - R ^ 2) / 4) * (N : ℝ) :=
    hδ_le_ηN.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN_pos.le)
  have h4_1R2 : 4 ≤ ((1 - R ^ 2) / 4) * (N : ℝ) :=
    h4_le_ηN.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN_pos.le)
  have hδ_ge16 : 16 ≤ δ := by dsimp [δ]; nlinarith only [hsqrtN_ge4, hlog4]
  let x : ℝ := (N : ℝ) * R ^ 2
  have hx_pos : 0 < x := by positivity
  have hn_mid_le : (n_mid : ℝ) ≤ x - δ := by dsimp [n_mid, x]; exact Nat.floor_le (by linarith)
  have hn_mid_gt : x - δ - 1 < (n_mid : ℝ) := by dsimp [n_mid, x]; exact Nat.sub_one_lt_floor _
  have hn_hi_le : (n_hi : ℝ) ≤ x + δ := by dsimp [n_hi, x]; exact Nat.floor_le (by positivity)
  have hn_hi_gt : x + δ - 1 < (n_hi : ℝ) := by dsimp [n_hi, x]; exact Nat.sub_one_lt_floor _
  have hmid_le_hi : n_mid ≤ n_hi := by
    exact_mod_cast (by linarith : (n_mid : ℝ) ≤ (n_hi : ℝ))
  have hhi1_le_N : n_hi + 1 ≤ N := by
    exact_mod_cast (by push_cast; dsimp [x] at hn_hi_le; linarith :
      ((n_hi + 1 : ℕ) : ℝ) ≤ (N : ℝ))
  refine ⟨Nat.add_le_add_right hmid_le_hi 1, hhi1_le_N, ?_⟩
  let M_real : ℝ := R ^ 2 * Real.sqrt (N : ℝ) / (4 * Real.log (N : ℝ))
  have hM_ge2 : 2 ≤ M_real := by
    have h1 : Real.log (N : ℝ) / Real.sqrt (N : ℝ) ≤ R ^ 2 / 8 :=
      hratio.trans (min_le_left _ _)
    rw [div_le_div_iff₀ hsqrtN_pos (by norm_num)] at h1
    dsimp [M_real]
    rw [le_div_iff₀ (by positivity)]
    linarith
  let M : ℕ := Nat.floor M_real
  have hM_pos : 0 < M := Nat.floor_pos.mpr (by linarith)
  have hM_le_real : (M : ℝ) ≤ M_real := Nat.floor_le (by linarith)
  have hM_ge_half : M_real / 2 ≤ (M : ℝ) := by
    have hgt : M_real - 1 < (M : ℝ) := by dsimp [M]; exact Nat.sub_one_lt_floor _
    linarith
  have hM_le_δ : (M : ℝ) + 1 ≤ δ := by
    have h1 : M_real ≤ Real.sqrt (N : ℝ) / 16 := by
      dsimp [M_real]
      have hRsq : R ^ 2 ≤ 1 := by nlinarith
      calc R ^ 2 * Real.sqrt (N : ℝ) / (4 * Real.log (N : ℝ))
          ≤ 1 * Real.sqrt (N : ℝ) / (4 * 4) := by gcongr
        _ = Real.sqrt (N : ℝ) / 16 := by ring
    have h2 : Real.sqrt (N : ℝ) / 16 + 1 ≤ δ := by dsimp [δ]; nlinarith only [hsqrtN_ge4, hlog4]
    linarith
  have hpre_bound : ∀ n ∈ Finset.Ico (n_mid + 1) (n_hi + 1),
      edgePrefactor N n R ≤
        (8 * Real.exp 1 / (Real.pi * R ^ 2)) *
          (Real.log (N : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ))) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hM_le_n : M ≤ n := by
      have hn_gt : x - δ - 1 < (n : ℝ) := by
        have h1 : (n_mid : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
        linarith
      exact_mod_cast (by linarith : (M : ℝ) ≤ (n : ℝ))
    have hterm_eq : ∀ k ≤ n,
        x ^ (n - k) / ((n - k).factorial : ℝ) =
          (x ^ n / (n.factorial : ℝ)) * ∏ l ∈ Finset.range k, (((n : ℝ) - (l : ℝ)) / x) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, ← ih (Nat.le_of_succ_le hk)]
        have hk1 : n - k = (n - (k + 1)) + 1 := by omega
        have hnk_pos : (0 : ℝ) < ((n - (k + 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : (n : ℝ) - (k : ℝ) = ((n - (k + 1) + 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_sub (by omega : k ≤ n), hk1]
        rw [hk1, pow_succ, Nat.factorial_succ, Nat.cast_mul, hcast]
        have hfac_ne : ((n - (k + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hx_pos.ne', hnk_pos.ne', hfac_ne]
    have hprod_lb : ∀ k ∈ Finset.range M,
        Real.exp (-1) ≤ ∏ l ∈ Finset.range k, (((n : ℝ) - (l : ℝ)) / x) := by
      intro k hk
      have hk_lt : k < M := Finset.mem_range.mp hk
      let t : ℕ → ℝ := fun l ↦ max 0 ((x - ((n : ℝ) - (l : ℝ))) / x)
      have hfac_lb : ∀ l ∈ Finset.range k, Real.exp (-2 * t l) ≤ ((n : ℝ) - (l : ℝ)) / x := by
        intro l hl
        have hl_lt : l < M := (Finset.mem_range.mp hl).trans hk_lt
        have ht0 : 0 ≤ t l := le_max_left _ _
        have ht_le_gap : t l ≤ (2 * δ) / x := by
          refine max_le (by positivity) ?_
          have h1 : ((n_mid + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn.1
          push_cast at h1
          have hl_le_M : (l : ℝ) ≤ (M : ℝ) := by exact_mod_cast hl_lt.le
          have h2 : x - ((n : ℝ) - (l : ℝ)) ≤ 2 * δ := by linarith
          exact div_le_div_of_nonneg_right h2 hx_pos.le
        have ht1 : t l ≤ 1 / 2 := by
          refine ht_le_gap.trans ?_
          rw [div_le_iff₀ hx_pos]
          dsimp [x]; linarith
        have hsub_le : 1 - t l ≤ ((n : ℝ) - (l : ℝ)) / x := by
          rcases le_total ((x - ((n : ℝ) - (l : ℝ))) / x) 0 with hle | hge
          · simp only [t, max_eq_left hle, sub_zero, le_div_iff₀ hx_pos, one_mul]
            rcases div_nonpos_iff.mp hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · linarith [hx_pos]
            · linarith
          · simp only [t, max_eq_right hge]
            rw [show 1 - (x - ((n : ℝ) - (l : ℝ))) / x = ((n : ℝ) - (l : ℝ)) / x by
              field_simp [hx_pos.ne']; ring]
        exact (one_sub_ge_exp_neg_two ht0 ht1).trans hsub_le
      have hsum_t : (∑ l ∈ Finset.range k, (-2 * t l)) ≥ -1 := by
        rw [← Finset.mul_sum]
        have hsum_le : ∑ l ∈ Finset.range k, t l ≤ 1 / 2 := by
          calc ∑ l ∈ Finset.range k, t l
              ≤ ∑ _l ∈ Finset.range k, (2 * δ / x) := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                have hl_lt : l < M := (Finset.mem_range.mp hl).trans hk_lt
                refine max_le (by positivity) ?_
                have h1 : ((n_mid + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn.1
                push_cast at h1
                have hl_le_M : (l : ℝ) ≤ (M : ℝ) := by exact_mod_cast hl_lt.le
                have h2 : x - ((n : ℝ) - (l : ℝ)) ≤ 2 * δ := by linarith
                exact div_le_div_of_nonneg_right h2 hx_pos.le
            _ = (k : ℝ) * (2 * δ / x) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ (M : ℝ) * (2 * δ / x) := by gcongr
            _ ≤ M_real * (2 * δ / x) := by gcongr
            _ = 1 / 2 := by
                dsimp [M_real, δ, x]
                have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrtN_pos.ne'
                have hlog_ne : Real.log (N : ℝ) ≠ 0 := by linarith
                field_simp [hN_pos.ne', hR0.ne', hsqrt_ne, hlog_ne]
                rw [Real.sq_sqrt hN_pos.le]; ring
        linarith
      calc Real.exp (-1) ≤ Real.exp (∑ l ∈ Finset.range k, (-2 * t l)) :=
            Real.exp_le_exp.mpr hsum_t
        _ = ∏ l ∈ Finset.range k, Real.exp (-2 * t l) := Real.exp_sum _ _
        _ ≤ ∏ l ∈ Finset.range k, (((n : ℝ) - (l : ℝ)) / x) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfac_lb
    have hsum_lb : (x ^ n / (n.factorial : ℝ)) * ((M : ℝ) * Real.exp (-1)) ≤
        ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ) := by
      have him_eq : ∑ k ∈ Finset.range M, x ^ (n - k) / ((n - k).factorial : ℝ) =
          ∑ j ∈ (Finset.range M).image (fun k ↦ n - k), x ^ j / (j.factorial : ℝ) := by
        refine (Finset.sum_image (f := fun j : ℕ ↦ x ^ j / (j.factorial : ℝ))
          (g := fun k : ℕ ↦ n - k) fun k₁ hk₁ k₂ hk₂ heq ↦ ?_).symm
        rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
        dsimp only at heq
        omega
      have him_sub : (Finset.range M).image (fun k ↦ n - k) ⊆ Finset.range (n + 1) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_range] at hk ⊢; omega
      calc (x ^ n / (n.factorial : ℝ)) * ((M : ℝ) * Real.exp (-1))
          = ∑ _k ∈ Finset.range M, (x ^ n / (n.factorial : ℝ)) * Real.exp (-1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ Finset.range M,
              (x ^ n / (n.factorial : ℝ)) * ∏ l ∈ Finset.range k, (((n : ℝ) - (l : ℝ)) / x) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (hprod_lb k hk) (by positivity)
        _ = ∑ k ∈ Finset.range M, x ^ (n - k) / ((n - k).factorial : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            exact (hterm_eq k ((Finset.mem_range.mp hk).le.trans hM_le_n)).symm
        _ = ∑ j ∈ (Finset.range M).image (fun k ↦ n - k), x ^ j / (j.factorial : ℝ) := him_eq
        _ ≤ ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg him_sub fun _ _ _ ↦ by positivity
    rw [edgePrefactor_eq_series_ratio hN_pos_nat hR0]
    change (Real.pi * (N : ℝ))⁻¹ * ((x ^ n / (n.factorial : ℝ)) /
        ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ)) ≤ _
    have hden_pos : 0 < (x ^ n / (n.factorial : ℝ)) * ((M : ℝ) * Real.exp (-1)) := by positivity
    calc (Real.pi * (N : ℝ))⁻¹ * ((x ^ n / (n.factorial : ℝ)) /
          ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ))
        ≤ (Real.pi * (N : ℝ))⁻¹ * ((x ^ n / (n.factorial : ℝ)) /
            ((x ^ n / (n.factorial : ℝ)) * ((M : ℝ) * Real.exp (-1)))) := by gcongr
      _ = (Real.pi * (N : ℝ))⁻¹ * (Real.exp 1 / (M : ℝ)) := by
          have hnum_ne : x ^ n / (n.factorial : ℝ) ≠ 0 := by positivity
          rw [Real.exp_neg]
          field_simp [hnum_ne, (Nat.cast_pos.mpr hM_pos).ne']
      _ ≤ (Real.pi * (N : ℝ))⁻¹ * (Real.exp 1 / (M_real / 2)) := by gcongr
      _ = (8 * Real.exp 1 / (Real.pi * R ^ 2)) *
            (Real.log (N : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ))) := by
          dsimp [M_real]
          field_simp [Real.pi_ne_zero, hN_pos.ne', hR0.ne', hsqrtN_pos.ne']
          ring
  have hcard_le : ((Finset.Ico (n_mid + 1) (n_hi + 1)).card : ℝ) ≤
      3 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub (Nat.add_le_add_right hmid_le_hi 1)]
    push_cast
    dsimp [δ] at hn_mid_gt hn_hi_le
    linarith
  calc ‖∑ n ∈ Finset.Ico (n_mid + 1) (n_hi + 1), edgeSummand N n R z w‖
      ≤ ∑ n ∈ Finset.Ico (n_mid + 1) (n_hi + 1), ‖edgeSummand N n R z w‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (n_mid + 1) (n_hi + 1),
          ((8 * Real.exp 1 / (Real.pi * R ^ 2)) *
            (Real.log (N : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ))) * Real.exp (2 * B / R)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_le_N : n ≤ N := by rw [Finset.mem_Ico] at hn; omega
        exact (norm_edgeSummand_le_prefactor hN_pos_nat hn_le_N hR0 hz hw hzB hwB).trans
          (mul_le_mul_of_nonneg_right (hpre_bound n hn) (Real.exp_pos _).le)
    _ = (Finset.Ico (n_mid + 1) (n_hi + 1)).card *
          ((8 * Real.exp 1 / (Real.pi * R ^ 2)) *
            (Real.log (N : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ))) * Real.exp (2 * B / R)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) *
          ((8 * Real.exp 1 / (Real.pi * R ^ 2)) *
            (Real.log (N : ℝ) / ((N : ℝ) * Real.sqrt (N : ℝ))) * Real.exp (2 * B / R)) := by gcongr
    _ = C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
        dsimp [C]
        rw [Real.exp_add]
        field_simp [Real.pi_ne_zero, hR0.ne', hN_pos.ne', hsqrtN_pos.ne']
        ring

end

end Papers.arxiv_2511_12654
