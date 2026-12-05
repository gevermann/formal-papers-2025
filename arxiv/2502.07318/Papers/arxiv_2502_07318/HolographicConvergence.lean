module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Mestre, Adrian Agustin,
   "Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime",
   arXiv:2502.07318 (v1), https://arxiv.org/abs/2502.07318. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2502_07318.ChannelModel
public import Papers.arxiv_2502_07318.EllipsoidGeometry
public import Papers.arxiv_2502_07318.FiniteQuadric
public import Papers.arxiv_2502_07318.HolographicMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.UniformSpace.Compact

/-!
# Convergence from Discrete ULA Moments to the Continuous-Aperture Holographic Regime

This module formalizes the Riemann-sum convergence from the discrete uniform linear array (ULA)
with $2M + 1$ elements and inter-element spacing $\Delta_T(M)$ to the continuous-aperture
holographic regime as $M \to \infty$ with $M \Delta_T(M) \to L \in (0, \infty)$, under standard
Lean axioms.

Using uniform continuity of continuous integrands on compact intervals, midpoint Riemann averages
over $\{-M\Delta_T, \dots, M\Delta_T\}$ converge to the symmetric interval average
$(2L)^{-1} \int_{-L}^{L} f(y)\,\mathrm{d}y$ for any spacing sequence $\Delta_T : \mathbb{N} \to
\mathbb{R}$ satisfying $M \Delta_T(M) \to L > 0$. Combining this with the exact closed-form
integral identities from `HolographicMoments` yields convergence of all array moments
$s_M^{(k)} \to \chi_k$ ($k \in \{2, 3, 4, 6\}$) and $\bar{s}_M^{(k)} \to \bar{\chi}_k$
($k \ge 2$), and consequently convergence of the finite-$M$ quadric drift, curvature matrices,
second-order SNR approximation, ordered eigenvalues, positive definiteness, ellipsoid level
parameter $\mu_M \to \mu$, center, semi-axes $l_M^{(k)} \to l_k$, volume
$\mathcal{V}_M \to \mathcal{V}$, and uniform $\limsup$ cubic remainder bounds.

## Main declarations

* Moment convergence: `tendsto_arraySignedOffsetSum`, `tendsto_arrayInvDistSum_two`,
  `tendsto_arrayInvDistSum_three`, `tendsto_arrayInvDistSum_four`, `tendsto_arrayInvDistSum_six`.
* Quadric and second-order SNR convergence: `tendsto_finiteQuadricDrift2_apply`,
  `tendsto_finiteQuadricDrift2`, `tendsto_finiteQuadricDrift`,
  `tendsto_finiteTransverseCurvature`, `tendsto_finiteQuadricAMatrix_entry`,
  `tendsto_finiteQuadricAMatrix`, `tendsto_finiteQuadricBMatrix_entry`,
  `tendsto_finiteQuadricBMatrix`, `tendsto_finiteQuadricPlaneMatrix_entry`,
  `tendsto_finiteQuadricPlaneMatrix`, `tendsto_finiteQuadricPlaneMatrix_l2OpNorm`,
  `tendsto_finiteQuadricMatrix_entry`, `tendsto_finiteQuadricMatrix`,
  `tendsto_finiteQuadricMatrix_l2OpNorm`, `tendsto_quadricSecondOrderApprox`,
  `tendsto_yzPlane_matchedFilter_snrQuadricMainTerm`.
* Spectral stability, ellipsoid parameters, and volume convergence:
  `tendsto_finiteQuadricPlaneMatrix_maxEigenvalue`,
  `tendsto_finiteQuadricPlaneMatrix_minEigenvalue`,
  `eventually_finiteQuadricPlaneMatrix_posDef`, `eventually_finiteQuadricMatrix_posDef`,
  `tendsto_finiteEllipsoidMu`, `tendsto_finiteEllipsoidSemiAxis`,
  `tendsto_finiteEllipsoidOrderedSemiAxis_max`, `tendsto_finiteEllipsoidOrderedSemiAxis_min`,
  `tendsto_finiteEllipsoidVolume`, `tendsto_finiteEllipsoidCenter`.
* Uniform $\limsup$ third-order remainder bounds: `limsup_abs_le_of_uniform_cubic_bound`,
  `exists_nicePolynomial_limsup_snrTaylorError_bound`,
  `exists_nicePolynomial_yzPlane_limsup_snrTaylorError_bound`.

## Source correspondence

Formalizes Section III of `main.tex` (`arXiv:2502.07318v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07318

open Filter Matrix Topology
open scoped Matrix RealInnerProductSpace

/-! ### Midpoint Riemann-Sum Convergence on Symmetric Intervals -/

private lemma tendsto_spacing_zero {L : ℝ} {Δ_T : ℕ → ℝ}
    (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto Δ_T atTop (nhds 0) := by
  have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod := hinv.mul hΔ
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hM0]

private lemma tendsto_halfSpan {L : ℝ} {Δ_T : ℕ → ℝ}
    (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1 / 2) * Δ_T M) atTop (nhds L) := by
  have h := hΔ.add ((tendsto_spacing_zero hΔ).const_mul (1 / 2 : ℝ))
  simp only [mul_zero, add_zero] at h
  exact h.congr fun M ↦ by ring

private lemma tendsto_intervalIntegral_symm {f : ℝ → ℝ} (hf : Continuous f) (L : ℝ) :
    Tendsto (fun a : ℝ ↦ ∫ y in (-a)..a, f y) (nhds L) (nhds (∫ y in (-L)..L, f y)) := by
  have hcomp : IsCompact (Set.Icc (-(|L| + 1)) (|L| + 1)) := isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  have hB0 : 0 ≤ max B 1 := by positivity
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min 1 (ε / (2 * max B 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun a ha ↦ ?_⟩
  rw [Real.dist_eq] at ha ⊢
  have ha1 : |a - L| < 1 := ha.trans_le (min_le_left _ _)
  have ha2 : |a - L| < ε / (2 * max B 1) := ha.trans_le (min_le_right _ _)
  have hsplit : (∫ y in (-a)..a, f y) - ∫ y in (-L)..L, f y =
      (∫ y in (-a)..(-L), f y) + ∫ y in L..a, f y := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable (-a) (-L)) (hf.intervalIntegrable (-L) L)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable (-a) L) (hf.intervalIntegrable L a)
    linarith
  have hmem_pos : ∀ y ∈ Set.uIoc L a, ‖f y‖ ≤ max B 1 := fun y hy ↦ by
    have hy' : y ∈ Set.uIcc L a := Set.uIoc_subset_uIcc hy
    have hy_abs : |y| ≤ |L| + 1 := by
      rw [Set.mem_uIcc] at hy'
      rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
        exact ⟨by linarith [neg_abs_le L, le_abs_self L, (abs_lt.mp ha1).1, (abs_lt.mp ha1).2],
          by linarith [neg_abs_le L, le_abs_self L, (abs_lt.mp ha1).1, (abs_lt.mp ha1).2]⟩
    exact (hB y (abs_le.mp hy_abs)).trans (le_max_left _ _)
  have hmem_neg : ∀ y ∈ Set.uIoc (-a) (-L), ‖f y‖ ≤ max B 1 := fun y hy ↦ by
    have hy' : y ∈ Set.uIcc (-a) (-L) := Set.uIoc_subset_uIcc hy
    have hy_abs : |y| ≤ |L| + 1 := by
      rw [Set.mem_uIcc] at hy'
      rcases hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
        exact ⟨by linarith [neg_abs_le L, le_abs_self L, (abs_lt.mp ha1).1, (abs_lt.mp ha1).2],
          by linarith [neg_abs_le L, le_abs_self L, (abs_lt.mp ha1).1, (abs_lt.mp ha1).2]⟩
    exact (hB y (abs_le.mp hy_abs)).trans (le_max_left _ _)
  have hb1 : |∫ y in L..a, f y| ≤ max B 1 * |a - L| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hmem_pos
  have hb2 : |∫ y in (-a)..(-L), f y| ≤ max B 1 * |a - L| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hmem_neg
    rw [Real.norm_eq_abs, show -L - -a = a - L by ring] at h; exact h
  rw [hsplit]
  have hlt : 2 * max B 1 * |a - L| < ε := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * max B 1)).mp ha2
    linarith
  linarith [abs_add_le (∫ y in (-a)..(-L), f y) (∫ y in L..a, f y)]

private lemma intervalIntegral_midpoint_sum_eq (f : ℝ → ℝ) (hf : Continuous f) (M : ℕ) (δ : ℝ) :
    let a : ℕ → ℝ := fun k ↦ (((k : ℝ) - (M : ℝ)) - 1 / 2) * δ
    (∫ y in (-(((M : ℝ) + 1 / 2) * δ))..(((M : ℝ) + 1 / 2) * δ), f y) =
      ∑ m : Fin (2 * M + 1), ∫ y in (a m.1)..(a (m.1 + 1)), f y := by
  intro a
  have hsum : ∑ k ∈ Finset.range (2 * M + 1), ∫ y in (a k)..(a (k + 1)), f y =
      ∫ y in (a 0)..(a (2 * M + 1)), f y :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hf.intervalIntegrable _ _
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ y in (a k)..(a (k + 1)), f y) (2 * M + 1)] at hsum
  rw [hsum]
  congr 1
  · dsimp [a]; ring
  · dsimp [a]; push_cast; ring

private lemma tendsto_midpoint_riemann_avg {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ} (hL : 0 < L)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ (1 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ m : Fin (2 * M + 1), f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M))
      atTop (nhds ((2 * L)⁻¹ * ∫ y in (-L)..L, f y)) := by
  set aL : ℕ → ℝ := fun M ↦ ((M : ℝ) + 1 / 2) * Δ_T M
  have haL : Tendsto aL atTop (nhds L) := tendsto_halfSpan hΔ
  have hΔ0 : Tendsto Δ_T atTop (nhds 0) := tendsto_spacing_zero hΔ
  have havg_int : Tendsto (fun M : ℕ ↦ (2 * aL M)⁻¹ * ∫ y in (-aL M)..(aL M), f y)
      atTop (nhds ((2 * L)⁻¹ * ∫ y in (-L)..L, f y)) := by
    have hinv : Tendsto (fun M : ℕ ↦ (2 * aL M)⁻¹) atTop (nhds (2 * L)⁻¹) :=
      (haL.const_mul 2).inv₀ (by positivity)
    exact hinv.mul ((tendsto_intervalIntegral_symm hf L).comp haL)
  suffices hdiff : Tendsto (fun M : ℕ ↦
      ((1 / ((2 * M + 1 : ℕ) : ℝ)) *
          ∑ m : Fin (2 * M + 1), f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M)) -
        (2 * aL M)⁻¹ * ∫ y in (-aL M)..(aL M), f y) atTop (nhds 0) by
    simpa using hdiff.add havg_int
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn f (Set.Icc (-(L + 1)) (L + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
  have hev_aL : ∀ᶠ M : ℕ in atTop, aL M ∈ Set.Ioo 0 (L + 1) :=
    haL.eventually (Ioo_mem_nhds hL (by linarith))
  have hev_Δ : ∀ᶠ M : ℕ in atTop, |Δ_T M| < δ := by
    have := (Metric.tendsto_atTop.mp hΔ0) δ hδ
    exact eventually_atTop.mpr (this.imp fun N hN M hM ↦ by
      simpa [Real.dist_eq] using hN M hM)
  have hev : ∀ᶠ M : ℕ in atTop, aL M ∈ Set.Ioo 0 (L + 1) ∧ |Δ_T M| < δ :=
    hev_aL.and hev_Δ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun M hM ↦ ?_⟩
  obtain ⟨⟨haL_pos, haL_lt⟩, hΔ_lt⟩ := hN M hM
  have hΔ_pos : 0 < Δ_T M := by
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
    exact pos_of_mul_pos_right haL_pos hMpos.le
  have h2aL : 2 * aL M = ((2 * M + 1 : ℕ) : ℝ) * Δ_T M := by
    dsimp [aL]; push_cast; ring
  have h2M1_pos : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
  let pt : ℕ → ℝ := fun k ↦ (((k : ℝ) - (M : ℝ)) - 1 / 2) * Δ_T M
  have hint_sum := intervalIntegral_midpoint_sum_eq f hf M (Δ_T M)
  have hrewrite : ((1 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ m : Fin (2 * M + 1), f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M)) -
      (2 * aL M)⁻¹ * ∫ y in (-aL M)..(aL M), f y =
      (2 * aL M)⁻¹ * ∑ m : Fin (2 * M + 1),
        ∫ y in (pt m.1)..(pt (m.1 + 1)),
          (f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M) - f y) := by
    have hfactor : ∀ m : Fin (2 * M + 1),
        Δ_T M * f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M) -
          ∫ y in (pt m.1)..(pt (m.1 + 1)), f y =
        ∫ y in (pt m.1)..(pt (m.1 + 1)),
          (f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M) - f y) := fun m ↦ by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul]
      have hlen : pt (m.1 + 1) - pt m.1 = Δ_T M := by dsimp [pt]; push_cast; ring
      rw [hlen]
    have hfront : (1 / ((2 * M + 1 : ℕ) : ℝ)) *
          ∑ m : Fin (2 * M + 1), f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M) =
        (2 * aL M)⁻¹ * ∑ m : Fin (2 * M + 1),
          Δ_T M * f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M) := by
      rw [← Finset.mul_sum, h2aL, mul_inv, mul_assoc ((2 * M + 1 : ℕ) : ℝ)⁻¹,
        inv_mul_cancel_left₀ hΔ_pos.ne', one_div]
    rw [hfront, hint_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ hfactor m
  rw [Real.dist_eq, sub_zero, hrewrite, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  have hterm : ∀ m : Fin (2 * M + 1),
      |∫ y in (pt m.1)..(pt (m.1 + 1)),
        (f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M) - f y)| ≤ (ε / 2) * Δ_T M := by
    intro m
    set ym : ℝ := (((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M
    have hpt_le : pt m.1 ≤ pt (m.1 + 1) := by
      have : pt (m.1 + 1) - pt m.1 = Δ_T M := by dsimp [pt]; push_cast; ring
      linarith
    have hym_cast : ym = ((m.1 : ℝ) - (M : ℝ)) * Δ_T M := by dsimp [ym]; push_cast; ring
    have hbound : ∀ y ∈ Set.uIoc (pt m.1) (pt (m.1 + 1)), ‖f ym - f y‖ ≤ ε / 2 := by
      intro y hy
      rw [Set.uIoc_of_le hpt_le] at hy
      have hm_le : (m.1 : ℝ) ≤ 2 * (M : ℝ) := by
        have : m.1 ≤ 2 * M := Nat.lt_succ_iff.mp m.2
        exact_mod_cast this
      have hpt_lo : -(L + 1) ≤ pt m.1 := by
        have h1 : -aL M ≤ pt m.1 := by
          dsimp [aL, pt]
          have : (0 : ℝ) ≤ (m.1 : ℝ) * Δ_T M := by positivity
          linarith
        linarith
      have hpt_hi : pt (m.1 + 1) ≤ L + 1 := by
        have h1 : pt (m.1 + 1) ≤ aL M := by
          dsimp [aL, pt]; push_cast
          have hsub : ((m.1 : ℝ) - 2 * (M : ℝ)) * Δ_T M ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hΔ_pos.le
          linarith
        linarith
      have hym_mem : ym ∈ Set.Icc (-(L + 1)) (L + 1) := by
        constructor
        · have : pt m.1 ≤ ym := by rw [hym_cast]; dsimp [pt]; linarith
          linarith
        · have : ym ≤ pt (m.1 + 1) := by rw [hym_cast]; dsimp [pt]; push_cast; linarith
          linarith
      have hy_mem : y ∈ Set.Icc (-(L + 1)) (L + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hdist : dist ym y < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlo : pt m.1 = ym - (1 / 2) * Δ_T M := by rw [hym_cast]; dsimp [pt]; ring
        have hhi : pt (m.1 + 1) = ym + (1 / 2) * Δ_T M := by
          rw [hym_cast]; dsimp [pt]; push_cast; ring
        have hΔ_lt' : Δ_T M < δ := by rwa [abs_of_pos hΔ_pos] at hΔ_lt
        constructor <;> linarith [hy.1, hy.2]
      have huc_app := hδ_uc ym hym_mem y hy_mem hdist
      rw [Real.dist_eq] at huc_app
      rw [Real.norm_eq_abs]; exact huc_app.le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hint_le
    have hlen : |pt (m.1 + 1) - pt m.1| = Δ_T M := by
      have : pt (m.1 + 1) - pt m.1 = Δ_T M := by dsimp [pt]; push_cast; ring
      rw [this, abs_of_pos hΔ_pos]
    rwa [hlen] at hint_le
  have hsum_le : |∑ m : Fin (2 * M + 1),
      ∫ y in (pt m.1)..(pt (m.1 + 1)),
        (f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M) - f y)| ≤
      ((2 * M + 1 : ℕ) : ℝ) * ((ε / 2) * Δ_T M) := by
    calc _ ≤ ∑ m : Fin (2 * M + 1),
            |∫ y in (pt m.1)..(pt (m.1 + 1)),
              (f ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M) - f y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin (2 * M + 1), (ε / 2) * Δ_T M := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = ((2 * M + 1 : ℕ) : ℝ) * ((ε / 2) * Δ_T M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * aL M))
  have hsimp : (2 * aL M)⁻¹ * (((2 * M + 1 : ℕ) : ℝ) * ((ε / 2) * Δ_T M)) = ε / 2 := by
    rw [h2aL]; field_simp [h2M1_pos.ne', hΔ_pos.ne']
  linarith

/-! ### Convergence of Discrete ULA Moments to Holographic Moments -/

private lemma norm_sub_ulaElementPos_sq_yz {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0)
    (M : ℕ) (Δ_T : ℝ) (m : Fin (2 * M + 1)) :
    ‖r₀ - ulaElementPos M Δ_T m‖ ^ 2 =
      ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T - r₀ 1) ^ 2 + r₀ 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, hr0, sub_zero, ulaElementPos_apply, Fin.reduceEq, ↓reduceIte,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_sub_ulaElementPos_eq_rpow_yz {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0)
    (M : ℕ) (Δ_T : ℝ) (m : Fin (2 * M + 1)) :
    ‖r₀ - ulaElementPos M Δ_T m‖ =
      (((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T - r₀ 1) ^ 2 + r₀ 2 ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← norm_sub_ulaElementPos_sq_yz hr0 M Δ_T m, Real.sqrt_sq (norm_nonneg _)]

private lemma continuous_quadDist_rpow_yz (y₀ z₀ p : ℝ) (hz₀ : z₀ ≠ 0) :
    Continuous (fun y : ℝ ↦ ((y - y₀) ^ 2 + z₀ ^ 2) ^ p) :=
  Continuous.rpow (by fun_prop) continuous_const fun y ↦ Or.inl (by positivity)

/-- Convergence of the signed-offset array moment $\bar{s}_M^{(k)} \to \bar{\chi}_k$ in the
holographic regime ($M \to \infty$, $M \Delta_T(M) \to L > 0$) for $k \ge 2$ on the $yz$-plane
($x_0 = 0$, $z_0 \neq 0$). -/
theorem tendsto_arraySignedOffsetSum {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun M : ℕ ↦ arraySignedOffsetSum M (Δ_T M) r₀ k) atTop
      (nhds (holoSignedOffset L (r₀ 1) (r₀ 2) k)) := by
  let f : ℝ → ℝ := fun y ↦
    (y - r₀ 1) * ((y - r₀ 1) ^ 2 + r₀ 2 ^ 2) ^ (-(((k : ℝ) + 1) / 2))
  have hf : Continuous f :=
    (continuous_id.sub continuous_const).mul
      (continuous_quadDist_rpow_yz (r₀ 1) (r₀ 2) (-(((k : ℝ) + 1) / 2)) hr2)
  rw [holoSignedOffset_eq_integral L (r₀ 1) (r₀ 2) k hL hr2 hk]
  refine (tendsto_midpoint_riemann_avg hf hL hΔ).congr fun M ↦ ?_
  rw [arraySignedOffsetSum_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [f]
  have hy : ulaElementPos M (Δ_T M) m 1 = (((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M := by
    simp [ulaElementPos_apply]
  have hpos : 0 < ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M - r₀ 1) ^ 2 + r₀ 2 ^ 2 := by
    positivity
  rw [hy, norm_sub_ulaElementPos_eq_rpow_yz hr0 M (Δ_T M) m,
    ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) (k + 1), ← Real.rpow_mul hpos.le]
  conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
  congr 2; push_cast; ring

/-- Convergence of the second inverse-distance array moment $s_M^{(2)} \to \chi_2$ in the
holographic regime ($M \to \infty$, $M \Delta_T(M) \to L > 0$) on the $yz$-plane
($x_0 = 0$, $z_0 \neq 0$). -/
theorem tendsto_arrayInvDistSum_two {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ arrayInvDistSum M (Δ_T M) r₀ 2) atTop
      (nhds (holoInvDist2 L (r₀ 1) (r₀ 2))) := by
  let f : ℝ → ℝ := fun y ↦ ((y - r₀ 1) ^ 2 + r₀ 2 ^ 2)⁻¹
  have hf : Continuous f :=
    Continuous.inv₀ (by fun_prop) fun y ↦ (by positivity : 0 < (y - r₀ 1) ^ 2 + r₀ 2 ^ 2).ne'
  rw [holoInvDist2_eq_integral L (r₀ 1) (r₀ 2) hL hr2]
  refine (tendsto_midpoint_riemann_avg hf hL hΔ).congr fun M ↦ ?_
  rw [arrayInvDistSum_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [f]
  rw [one_div, norm_sub_ulaElementPos_sq_yz hr0 M (Δ_T M) m]

/-- Convergence of the third inverse-distance array moment $s_M^{(3)} \to \chi_3$ in the
holographic regime ($M \to \infty$, $M \Delta_T(M) \to L > 0$) on the $yz$-plane
($x_0 = 0$, $z_0 \neq 0$). -/
theorem tendsto_arrayInvDistSum_three {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ arrayInvDistSum M (Δ_T M) r₀ 3) atTop
      (nhds (holoInvDist3 L (r₀ 1) (r₀ 2))) := by
  let f : ℝ → ℝ := fun y ↦ ((y - r₀ 1) ^ 2 + r₀ 2 ^ 2) ^ (-(3 / 2 : ℝ))
  have hf : Continuous f := continuous_quadDist_rpow_yz (r₀ 1) (r₀ 2) (-(3 / 2 : ℝ)) hr2
  rw [holoInvDist3_eq_integral L (r₀ 1) (r₀ 2) hL hr2]
  refine (tendsto_midpoint_riemann_avg hf hL hΔ).congr fun M ↦ ?_
  rw [arrayInvDistSum_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [f]
  have hpos : 0 < ((((m.1 : ℤ) - (M : ℤ) : ℤ) : ℝ) * Δ_T M - r₀ 1) ^ 2 + r₀ 2 ^ 2 := by
    positivity
  rw [norm_sub_ulaElementPos_eq_rpow_yz hr0 M (Δ_T M) m,
    ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 3,
    ← Real.rpow_mul hpos.le, one_div, ← Real.rpow_neg hpos.le]
  norm_num

/-- Convergence of the fourth inverse-distance array moment $s_M^{(4)} \to \chi_4$ in the
holographic regime ($M \to \infty$, $M \Delta_T(M) \to L > 0$) on the $yz$-plane
($x_0 = 0$, $z_0 \neq 0$). -/
theorem tendsto_arrayInvDistSum_four {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ arrayInvDistSum M (Δ_T M) r₀ 4) atTop
      (nhds (holoInvDist4 L (r₀ 1) (r₀ 2))) := by
  let f : ℝ → ℝ := fun y ↦ ((y - r₀ 1) ^ 2 + r₀ 2 ^ 2) ^ (-2 : ℤ)
  have hf : Continuous f :=
    Continuous.zpow₀ (by fun_prop) (-2 : ℤ) fun y ↦
      Or.inl (by positivity : 0 < (y - r₀ 1) ^ 2 + r₀ 2 ^ 2).ne'
  rw [holoInvDist4_eq_integral L (r₀ 1) (r₀ 2) hL hr2]
  refine (tendsto_midpoint_riemann_avg hf hL hΔ).congr fun M ↦ ?_
  rw [arrayInvDistSum_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [f]
  rw [_root_.zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, ← one_div,
    ← norm_sub_ulaElementPos_sq_yz hr0 M (Δ_T M) m, ← pow_mul]

/-- Convergence of the sixth inverse-distance array moment $s_M^{(6)} \to \chi_6$ in the
holographic regime ($M \to \infty$, $M \Delta_T(M) \to L > 0$) on the $yz$-plane
($x_0 = 0$, $z_0 \neq 0$). -/
theorem tendsto_arrayInvDistSum_six {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ arrayInvDistSum M (Δ_T M) r₀ 6) atTop
      (nhds (holoInvDist6 L (r₀ 1) (r₀ 2))) := by
  let f : ℝ → ℝ := fun y ↦ ((y - r₀ 1) ^ 2 + r₀ 2 ^ 2) ^ (-3 : ℤ)
  have hf : Continuous f :=
    Continuous.zpow₀ (by fun_prop) (-3 : ℤ) fun y ↦
      Or.inl (by positivity : 0 < (y - r₀ 1) ^ 2 + r₀ 2 ^ 2).ne'
  rw [holoInvDist6_eq_integral L (r₀ 1) (r₀ 2) hL hr2]
  refine (tendsto_midpoint_riemann_avg hf hL hΔ).congr fun M ↦ ?_
  rw [arrayInvDistSum_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [f]
  rw [_root_.zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, ← one_div,
    ← norm_sub_ulaElementPos_sq_yz hr0 M (Δ_T M) m, ← pow_mul]

/-! ### Uniform Third-Order Remainder Bound in the Holographic Limit -/

/-- Uniform $\limsup$ bound on a sequence of third-order SNR remainders: if
$|\epsilon_M| \le K \|\mathbf{\Delta}_r\|^3$ for all $M$, then
$\limsup_{M \to \infty} |\epsilon_M| \le K \|\mathbf{\Delta}_r\|^3$ in $\overline{\mathbb{R}}$. -/
theorem limsup_abs_le_of_uniform_cubic_bound {ε : ℕ → ℝ} {K : ℝ}
    {Δr : EuclideanSpace ℝ (Fin 3)} (hbound : ∀ M : ℕ, |ε M| ≤ K * ‖Δr‖ ^ 3) :
    Filter.limsup (fun M : ℕ ↦ ((|ε M| : ℝ) : EReal)) Filter.atTop ≤
      ((K * ‖Δr‖ ^ 3 : ℝ) : EReal) :=
  Filter.limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall fun M ↦ EReal.coe_le_coe_iff.mpr (hbound M))

/-! ### Perturbation Limits for Positive-Definite $2 \times 2$ Matrices -/

private lemma tendsto_entry_abs_max {n : Type*} [Fintype n] [Nonempty n]
    {A : ℕ → Matrix n n ℝ} {A₀ : Matrix n n ℝ}
    (h : ∀ i j, Tendsto (fun M ↦ A M i j) atTop (nhds (A₀ i j))) :
    Tendsto (fun M ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun p : n × n ↦ ‖A M p.1 p.2 - A₀ p.1 p.2‖)) atTop (nhds 0) := by
  have hnorm : ∀ p : n × n, Tendsto (fun M ↦ ‖A M p.1 p.2 - A₀ p.1 p.2‖) atTop (nhds 0) :=
    fun p ↦ by simpa using ((h p.1 p.2).sub_const (A₀ p.1 p.2)).norm
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ p : n × n, ∀ᶠ M in atTop, ‖A M p.1 p.2 - A₀ p.1 p.2‖ < ε / 2 :=
    fun p ↦ (hnorm p).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr hev)
  refine ⟨N, fun M hM ↦ ?_⟩
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun p : n × n ↦ ‖A M p.1 p.2 - A₀ p.1 p.2‖) := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun p : n × n ↦ ‖A M p.1 p.2 - A₀ p.1 p.2‖) (Finset.mem_univ (i₀, i₀)))
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun p : n × n ↦ ‖A M p.1 p.2 - A₀ p.1 p.2‖) ≤ ε / 2 :=
    Finset.sup'_le _ _ fun p _ ↦ (hN M hM p).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

private lemma tendsto_minEigenvalue_of_entry {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : ℕ → Matrix n n ℝ} {A₀ : Matrix n n ℝ} (hA : ∀ M, (A M).IsHermitian)
    (hA₀ : A₀.IsHermitian) (h : ∀ i j, Tendsto (fun M ↦ A M i j) atTop (nhds (A₀ i j))) :
    Tendsto (fun M ↦ (hA M).minEigenvalue) atTop (nhds hA₀.minEigenvalue) := by
  have hsup := (tendsto_entry_abs_max h).const_mul (Fintype.card n : ℝ)
  rw [mul_zero] at hsup
  have hdiff : Tendsto (fun M ↦ |(hA M).minEigenvalue - hA₀.minEigenvalue|) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun M ↦ (hA M).abs_minEigenvalue_sub_le_card_mul_sup'_entry hA₀) hsup
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hdiff

private lemma tendsto_maxEigenvalue_of_entry {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : ℕ → Matrix n n ℝ} {A₀ : Matrix n n ℝ} (hA : ∀ M, (A M).IsHermitian)
    (hA₀ : A₀.IsHermitian) (h : ∀ i j, Tendsto (fun M ↦ A M i j) atTop (nhds (A₀ i j))) :
    Tendsto (fun M ↦ (hA M).maxEigenvalue) atTop (nhds hA₀.maxEigenvalue) := by
  have hsup := (tendsto_entry_abs_max h).const_mul (Fintype.card n : ℝ)
  rw [mul_zero] at hsup
  have hdiff : Tendsto (fun M ↦ |(hA M).maxEigenvalue - hA₀.maxEigenvalue|) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun M ↦ (hA M).abs_maxEigenvalue_sub_le_card_mul_sup'_entry hA₀) hsup
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hdiff

private lemma eventually_posDef_fin_two
    {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {A₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ M, (A M).IsHermitian) (hA₀ : A₀.PosDef)
    (h : ∀ i j, Tendsto (fun M ↦ A M i j) atTop (nhds (A₀ i j))) :
    ∀ᶠ M in atTop, (A M).PosDef := by
  have hmin := tendsto_minEigenvalue_of_entry hA hA₀.isHermitian h
  filter_upwards [hmin.eventually (lt_mem_nhds hA₀.minEigenvalue_pos)] with M hM
  exact (hA M).posDef_iff_minEigenvalue_pos.mpr hM

private lemma tendsto_det_fin_two {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {A₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j, Tendsto (fun M ↦ A M i j) atTop (nhds (A₀ i j))) :
    Tendsto (fun M ↦ (A M).det) atTop (nhds A₀.det) := by
  simp only [Matrix.det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

private lemma tendsto_inv_fin_two {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {A₀ : Matrix (Fin 2) (Fin 2) ℝ} (hdet₀ : A₀.det ≠ 0)
    (h : ∀ i j, Tendsto (fun M ↦ A M i j) atTop (nhds (A₀ i j))) (i j : Fin 2) :
    Tendsto (fun M ↦ (A M)⁻¹ i j) atTop (nhds (A₀⁻¹ i j)) := by
  have hdet := tendsto_det_fin_two h
  have hinv_det : Tendsto (fun M ↦ ((A M).det)⁻¹) atTop (nhds (A₀.det)⁻¹) := hdet.inv₀ hdet₀
  simp only [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  fin_cases i <;> fin_cases j
  · simpa using hinv_det.mul (h 1 1)
  · simpa using hinv_det.mul (h 0 1).neg
  · simpa using hinv_det.mul (h 1 0).neg
  · simpa using hinv_det.mul (h 0 0)

private lemma tendsto_inner_fin3 {u v : ℕ → EuclideanSpace ℝ (Fin 3)}
    {u₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ i, Tendsto (fun M ↦ u M i) atTop (nhds (u₀ i)))
    (hv : ∀ i, Tendsto (fun M ↦ v M i) atTop (nhds (v₀ i))) :
    Tendsto (fun M ↦ @inner ℝ _ _ (u M) (v M)) atTop (nhds (@inner ℝ _ _ u₀ v₀)) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  exact (((hv 0).mul (hu 0)).add ((hv 1).mul (hu 1))).add ((hv 2).mul (hu 2))

private lemma tendsto_euclideanSpace_of_apply {d : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i : Fin d, Tendsto (fun M ↦ u M i) atTop (nhds (u₀ i))) :
    Tendsto u atTop (nhds u₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum_fin : ∀ s : Finset (Fin d),
      Tendsto (fun M : ℕ ↦ ∑ i ∈ s, ‖(u M - u₀) i‖ ^ 2) atTop (nhds 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simpa [Finset.sum_insert ha] using (((hu a).sub_const (u₀ a)).norm.pow 2).add ih
  have hsum := hsum_fin Finset.univ
  simpa [EuclideanSpace.norm_eq] using hsum.sqrt

private lemma tendsto_matrix_l2OpNorm_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : ℕ → Matrix n n ℝ} {A₀ : Matrix n n ℝ}
    (h : ∀ i j, Tendsto (fun M ↦ A M i j) atTop (nhds (A₀ i j))) :
    open scoped Matrix.Norms.L2Operator in
    Tendsto (fun M ↦ ‖A M - A₀‖) atTop (nhds 0) := by
  open scoped Matrix.Norms.L2Operator in
  have hsup := (tendsto_entry_abs_max h).const_mul (Fintype.card n : ℝ)
  rw [mul_zero] at hsup
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hsup
  simpa only [Matrix.sub_apply] using Matrix.l2_opNorm_le_card_mul_sup'_entry (A M - A₀)

/-! ### Convergence of Finite-$M$ Quadric Drift, Curvature Matrices, and SNR Expansion -/

/-- Coordinatewise convergence of the finite-$M$ $yz$-plane drift vector
$\mathfrak{m}_M^{(2)} \to \mathfrak{m}_2$ in the holographic regime. -/
theorem tendsto_finiteQuadricDrift2_apply {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) (i : Fin 2) :
    Tendsto (fun M : ℕ ↦ finiteQuadricDrift2 M (Δ_T M) r₀ i) atTop
      (nhds (holoDrift2 L (r₀ 1) (r₀ 2) i)) := by
  have hs2 := tendsto_arrayInvDistSum_two hL hr0 hr2 hΔ
  have hsb3 := tendsto_arraySignedOffsetSum hL hr0 hr2 hΔ (k := 3) (by decide)
  have hs4 := tendsto_arrayInvDistSum_four hL hr0 hr2 hΔ
  have hchi2 : holoInvDist2 L (r₀ 1) (r₀ 2) ≠ 0 := (holoInvDist2_pos L (r₀ 1) (r₀ 2) hL hr2).ne'
  have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> [left; right] <;> rfl
  rcases h01 i with rfl | rfl
  · simp only [finiteQuadricDrift2_apply, holoDrift2_apply, ↓reduceIte]
    exact hsb3.neg.div hs2 hchi2
  · simp only [finiteQuadricDrift2_apply, holoDrift2_apply, Fin.isValue, Fin.one_eq_zero_iff,
      Nat.succ_ne_self, ↓reduceIte]
    exact ((hs4.mul_const (r₀ 2)).div hs2 hchi2).congr fun M ↦ by simp only [Pi.div_apply]; ring

/-- Convergence of the finite-$M$ $yz$-plane drift vector
$\mathfrak{m}_M^{(2)} \to \mathfrak{m}_2$ in `EuclideanSpace ℝ (Fin 2)`. -/
theorem tendsto_finiteQuadricDrift2 {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ finiteQuadricDrift2 M (Δ_T M) r₀) atTop
      (nhds (holoDrift2 L (r₀ 1) (r₀ 2))) :=
  tendsto_euclideanSpace_of_apply (tendsto_finiteQuadricDrift2_apply hL hr0 hr2 hΔ)

/-- Convergence of the 3D finite-$M$ drift vector $\mathfrak{m}_M \to \mathfrak{m}$ in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem tendsto_finiteQuadricDrift {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ finiteQuadricDrift M (Δ_T M) r₀) atTop
      (nhds (holoDrift L (r₀ 1) (r₀ 2))) := by
  refine tendsto_euclideanSpace_of_apply fun i ↦ ?_
  induction i using Fin.cases with
  | zero =>
    simp only [finiteQuadricDrift_apply_zero, holoDrift_apply_zero]
    exact tendsto_const_nhds
  | succ j =>
    simp only [finiteQuadricDrift_apply_succ, holoDrift_apply_succ]
    exact tendsto_finiteQuadricDrift2_apply hL hr0 hr2 hΔ j

/-- Convergence of the finite-$M$ transverse curvature $\gamma_M^{(1)} \to \gamma_1$ in the
holographic regime. -/
theorem tendsto_finiteTransverseCurvature {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ finiteTransverseCurvature M (Δ_T M) r₀) atTop
      (nhds (holoTransverseCurvature L (r₀ 1) (r₀ 2))) := by
  have hs2 := tendsto_arrayInvDistSum_two hL hr0 hr2 hΔ
  have hs4 := tendsto_arrayInvDistSum_four hL hr0 hr2 hΔ
  have hsb3 := tendsto_arraySignedOffsetSum hL hr0 hr2 hΔ (k := 3) (by decide)
  have hchi2 : holoInvDist2 L (r₀ 1) (r₀ 2) ≠ 0 := (holoInvDist2_pos L (r₀ 1) (r₀ 2) hL hr2).ne'
  simp only [finiteTransverseCurvature_def, holoTransverseCurvature_def]
  exact ((((hs2.const_mul 3).mul hs4).sub (hsb3.pow 2)).sub
    ((hs4.pow 2).const_mul (r₀ 2 ^ 2))).div (hs2.pow 2) (pow_ne_zero 2 hchi2)

/-- Entrywise convergence of the wavelength-independent curvature matrix
$\mathcal{A}_M \to \mathcal{A}_{\mathrm{holo}}$. -/
theorem tendsto_finiteQuadricAMatrix_entry {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) (i j : Fin 2) :
    Tendsto (fun M : ℕ ↦ finiteQuadricAMatrix M (Δ_T M) r₀ i j) atTop
      (nhds (holoPlaneAMatrix L (r₀ 1) (r₀ 2) i j)) := by
  have hs2 := tendsto_arrayInvDistSum_two hL hr0 hr2 hΔ
  have hs4 := tendsto_arrayInvDistSum_four hL hr0 hr2 hΔ
  have hs6 := tendsto_arrayInvDistSum_six hL hr0 hr2 hΔ
  have hsb3 := tendsto_arraySignedOffsetSum hL hr0 hr2 hΔ (k := 3) (by decide)
  have hsb5 := tendsto_arraySignedOffsetSum hL hr0 hr2 hΔ (k := 5) (by decide)
  have hchi2_sq : holoInvDist2 L (r₀ 1) (r₀ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (holoInvDist2_pos L (r₀ 1) (r₀ 2) hL hr2).ne'
  have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> [left; right] <;> rfl
  rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl <;>
    simp only [finiteQuadricAMatrix_apply, holoPlaneAMatrix_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.succ_ne_self]
  · have hlim := (((((hs6.const_mul (3 * r₀ 2 ^ 2)).sub (hs4.const_mul 2)).mul hs2).sub
        (hsb3.pow 2)).div (hs2.pow 2) hchi2_sq)
    exact (hlim.congr fun M ↦ by simp only [Pi.div_apply]).mono_right
      (le_of_eq (congrArg nhds (by ring)))
  · have hlim := (((((hs2.mul hsb5).const_mul 3).add (hs4.mul hsb3)).mul_const (r₀ 2)).div
        (hs2.pow 2) hchi2_sq)
    exact (hlim.congr fun M ↦ by simp only [Pi.div_apply]; ring).mono_right
      (le_of_eq (congrArg nhds (by ring)))
  · have hlim := (((((hs2.mul hsb5).const_mul 3).add (hs4.mul hsb3)).mul_const (r₀ 2)).div
        (hs2.pow 2) hchi2_sq)
    exact (hlim.congr fun M ↦ by simp only [Pi.div_apply]; ring).mono_right
      (le_of_eq (congrArg nhds (by ring)))
  · have hlim := (((hs2.mul hs4).sub (((hs4.pow 2).add
        ((hs2.mul hs6).const_mul 3)).const_mul (r₀ 2 ^ 2))).div (hs2.pow 2) hchi2_sq)
    exact (hlim.congr fun M ↦ by simp only [Pi.div_apply]; ring).mono_right
      (le_of_eq (congrArg nhds (by ring)))

/-- Matrix convergence $\mathcal{A}_M \to \mathcal{A}_{\mathrm{holo}}$ in the holographic
regime. -/
theorem tendsto_finiteQuadricAMatrix {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ finiteQuadricAMatrix M (Δ_T M) r₀) atTop
      (nhds (holoPlaneAMatrix L (r₀ 1) (r₀ 2))) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_finiteQuadricAMatrix_entry hL hr0 hr2 hΔ i j

/-- Entrywise convergence of the wavelength-weighted curvature matrix
$\mathcal{B}_M \to \mathcal{B}_{\mathrm{holo}}$. -/
theorem tendsto_finiteQuadricBMatrix_entry {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) (i j : Fin 2) :
    Tendsto (fun M : ℕ ↦ finiteQuadricBMatrix M (Δ_T M) r₀ i j) atTop
      (nhds (holoPlaneBMatrix L (r₀ 1) (r₀ 2) i j)) := by
  have hs2 := tendsto_arrayInvDistSum_two hL hr0 hr2 hΔ
  have hs3 := tendsto_arrayInvDistSum_three hL hr0 hr2 hΔ
  have hs4 := tendsto_arrayInvDistSum_four hL hr0 hr2 hΔ
  have hsb2 := tendsto_arraySignedOffsetSum hL hr0 hr2 hΔ (k := 2) (by decide)
  have hsb3 := tendsto_arraySignedOffsetSum hL hr0 hr2 hΔ (k := 3) (by decide)
  have hchi2_sq : holoInvDist2 L (r₀ 1) (r₀ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (holoInvDist2_pos L (r₀ 1) (r₀ 2) hL hr2).ne'
  have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> [left; right] <;> rfl
  rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl <;>
    simp only [finiteQuadricBMatrix_apply, holoPlaneBMatrix_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.succ_ne_self]
  · exact (((hs2.pow 2).sub ((hs2.const_mul (r₀ 2 ^ 2)).mul hs4)).sub
        (hsb2.pow 2)).div (hs2.pow 2) hchi2_sq
  · have hlim := (((hsb2.mul hs3).sub (hs2.mul hsb3)).mul_const (r₀ 2)).div (hs2.pow 2) hchi2_sq
    exact (hlim.congr fun M ↦ by simp only [Pi.div_apply]; ring).mono_right
      (le_of_eq (congrArg nhds (by ring)))
  · have hlim := (((hsb2.mul hs3).sub (hs2.mul hsb3)).mul_const (r₀ 2)).div (hs2.pow 2) hchi2_sq
    exact (hlim.congr fun M ↦ by simp only [Pi.div_apply]; ring).mono_right
      (le_of_eq (congrArg nhds (by ring)))
  · have hlim := (((hs2.mul hs4).sub (hs3.pow 2)).mul_const (r₀ 2 ^ 2)).div (hs2.pow 2) hchi2_sq
    exact (hlim.congr fun M ↦ by simp only [Pi.div_apply]; ring).mono_right
      (le_of_eq (congrArg nhds (by ring)))

/-- Matrix convergence $\mathcal{B}_M \to \mathcal{B}_{\mathrm{holo}}$ in the holographic
regime. -/
theorem tendsto_finiteQuadricBMatrix {L : ℝ} (hL : 0 < L)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ finiteQuadricBMatrix M (Δ_T M) r₀) atTop
      (nhds (holoPlaneBMatrix L (r₀ 1) (r₀ 2))) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_finiteQuadricBMatrix_entry hL hr0 hr2 hΔ i j

/-- Entrywise convergence of the $2 \times 2$ in-plane curvature matrix
$\mathcal{M}_M^{(2)} \to \mathcal{M}_2$ in the holographic regime. -/
theorem tendsto_finiteQuadricPlaneMatrix_entry {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) (i j : Fin 2) :
    Tendsto (fun M : ℕ ↦ finiteQuadricPlaneMatrix M (Δ_T M) lam r₀ i j) atTop
      (nhds (holoPlaneMatrix L lam (r₀ 1) (r₀ 2) i j)) := by
  simp only [finiteQuadricPlaneMatrix_apply, holoPlaneMatrix_apply]
  exact (tendsto_finiteQuadricAMatrix_entry hL hr0 hr2 hΔ i j).add
    ((tendsto_finiteQuadricBMatrix_entry hL hr0 hr2 hΔ i j).const_mul _)

/-- Matrix convergence $\mathcal{M}_M^{(2)} \to \mathcal{M}_2$ in the holographic regime. -/
theorem tendsto_finiteQuadricPlaneMatrix {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ finiteQuadricPlaneMatrix M (Δ_T M) lam r₀) atTop
      (nhds (holoPlaneMatrix L lam (r₀ 1) (r₀ 2))) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ i j

/-- Euclidean operator-norm convergence $\|\mathcal{M}_M^{(2)} - \mathcal{M}_2\| \to 0$ in the
holographic regime. -/
theorem tendsto_finiteQuadricPlaneMatrix_l2OpNorm {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    open scoped Matrix.Norms.L2Operator in
    Tendsto (fun M : ℕ ↦ ‖finiteQuadricPlaneMatrix M (Δ_T M) lam r₀ -
      holoPlaneMatrix L lam (r₀ 1) (r₀ 2)‖) atTop (nhds 0) :=
  tendsto_matrix_l2OpNorm_zero (tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ)

/-- Entrywise convergence of the $3 \times 3$ block-diagonal quadric matrix
$\mathcal{M}_M \to \mathcal{M}$ in the holographic regime. -/
theorem tendsto_finiteQuadricMatrix_entry {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) (i j : Fin 3) :
    Tendsto (fun M : ℕ ↦ finiteQuadricMatrix M (Δ_T M) lam r₀ i j) atTop
      (nhds (holoQuadricMatrix L lam (r₀ 1) (r₀ 2) i j)) := by
  induction i using Fin.cases <;> induction j using Fin.cases
  · simp only [finiteQuadricMatrix_apply_zero_zero, holoQuadricMatrix_apply_zero_zero]
    exact tendsto_finiteTransverseCurvature hL hr0 hr2 hΔ
  · simp only [finiteQuadricMatrix_apply_zero_succ, holoQuadricMatrix_apply_zero_succ]
    exact tendsto_const_nhds
  · simp only [finiteQuadricMatrix_apply_succ_zero, holoQuadricMatrix_apply_succ_zero]
    exact tendsto_const_nhds
  · simp only [finiteQuadricMatrix_apply_succ_succ, holoQuadricMatrix_apply_succ_succ]
    exact tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ _ _

/-- Matrix convergence $\mathcal{M}_M \to \mathcal{M}$ in the holographic regime. -/
theorem tendsto_finiteQuadricMatrix {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦ finiteQuadricMatrix M (Δ_T M) lam r₀) atTop
      (nhds (holoQuadricMatrix L lam (r₀ 1) (r₀ 2))) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_finiteQuadricMatrix_entry hL lam hr0 hr2 hΔ i j

/-- Euclidean operator-norm convergence $\|\mathcal{M}_M - \mathcal{M}\| \to 0$ in the
holographic regime. -/
theorem tendsto_finiteQuadricMatrix_l2OpNorm {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    open scoped Matrix.Norms.L2Operator in
    Tendsto (fun M : ℕ ↦ ‖finiteQuadricMatrix M (Δ_T M) lam r₀ -
      holoQuadricMatrix L lam (r₀ 1) (r₀ 2)‖) atTop (nhds 0) :=
  tendsto_matrix_l2OpNorm_zero (tendsto_finiteQuadricMatrix_entry hL lam hr0 hr2 hΔ)

/-- Convergence of the second-order normalized SNR quadric approximation
$1 - (2 \mathbf{\Delta}_r^T \mathfrak{m}_M + \mathbf{\Delta}_r^T \mathcal{M}_M
\mathbf{\Delta}_r) \to 1 - (2 \mathbf{\Delta}_r^T \mathfrak{m} + \mathbf{\Delta}_r^T
\mathcal{M} \mathbf{\Delta}_r)$ in the holographic regime. -/
theorem tendsto_quadricSecondOrderApprox {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (Δr : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun M : ℕ ↦ 1 - (2 * inner ℝ Δr (finiteQuadricDrift M (Δ_T M) r₀) +
        inner ℝ Δr ((finiteQuadricMatrix M (Δ_T M) lam r₀).toEuclideanLin Δr))) atTop
      (nhds (1 - (2 * inner ℝ Δr (holoDrift L (r₀ 1) (r₀ 2)) +
        inner ℝ Δr ((holoQuadricMatrix L lam (r₀ 1) (r₀ 2)).toEuclideanLin Δr)))) := by
  have hm_app : ∀ i : Fin 3, Tendsto (fun M ↦ finiteQuadricDrift M (Δ_T M) r₀ i) atTop
      (nhds (holoDrift L (r₀ 1) (r₀ 2) i)) := fun i ↦ by
    induction i using Fin.cases with
    | zero =>
      simp only [finiteQuadricDrift_apply_zero, holoDrift_apply_zero]; exact tendsto_const_nhds
    | succ j =>
      simp only [finiteQuadricDrift_apply_succ, holoDrift_apply_succ]
      exact tendsto_finiteQuadricDrift2_apply hL hr0 hr2 hΔ j
  have hM_app : ∀ i : Fin 3,
      Tendsto (fun M ↦ ((finiteQuadricMatrix M (Δ_T M) lam r₀).toEuclideanLin Δr) i) atTop
        (nhds (((holoQuadricMatrix L lam (r₀ 1) (r₀ 2)).toEuclideanLin Δr) i)) := fun i ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hM := tendsto_finiteQuadricMatrix_entry hL lam hr0 hr2 hΔ
    exact (((hM i 0).mul_const (Δr 0)).add ((hM i 1).mul_const (Δr 1))).add
      ((hM i 2).mul_const (Δr 2))
  have h1 := tendsto_inner_fin3 (u := fun _ ↦ Δr) (u₀ := Δr)
    (fun _ ↦ tendsto_const_nhds) hm_app
  have h2 := tendsto_inner_fin3 (u := fun _ ↦ Δr) (u₀ := Δr)
    (fun _ ↦ tendsto_const_nhds) hM_app
  exact tendsto_const_nhds.sub ((h1.const_mul 2).add h2)

/-- Convergence of the dominant second-order SNR expansion term
$\mathsf{SNR}_M(\mathbf{r}_0) [1 - (2 \mathbf{\Delta}_r^T \mathfrak{m}_M +
\mathbf{\Delta}_r^T \mathcal{M}_M \mathbf{\Delta}_r)]$ under the matched spatial filter on the
$yz$-plane ($x_0 = 0$, $z_0 \neq 0$, $1 \le t_{\mathrm{pol}} \le 3$) in the holographic regime. -/
theorem tendsto_yzPlane_matchedFilter_snrQuadricMainTerm {L : ℝ} (hL : 0 < L)
    {lam : ℝ} (hlam : 0 < lam) (Pbar sigmaSq : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0)
    {tpol : ℕ} (ht1 : 1 ≤ tpol) (ht3 : tpol ≤ 3)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (w : ∀ M : ℕ, EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol))
    (hw : ∀ M : ℕ, w M = (1 / ((Real.sqrt (2 * M + 1) *
        Real.sqrt (‖ξ / lam‖ ^ 2 * arrayInvDistSum M (Δ_T M) r₀ 2) : ℝ) : ℂ)) •
      (polChannel M (Δ_T M) lam ξ tpol r₀)ᴴ.toEuclideanLin
        (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)))
    (r : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun M : ℕ ↦
        receivedSNR M (Δ_T M) lam Pbar sigmaSq ξ tpol (w M) r₀ *
          (1 - (2 * inner ℝ (r - r₀) (finiteQuadricDrift M (Δ_T M) r₀) +
            inner ℝ (r - r₀)
              ((finiteQuadricMatrix M (Δ_T M) lam r₀).toEuclideanLin (r - r₀)))))
      atTop (nhds ((Pbar * (‖ξ / lam‖ ^ 2 * holoInvDist2 L (r₀ 1) (r₀ 2)) / sigmaSq) *
        (1 - (2 * inner ℝ (r - r₀) (holoDrift L (r₀ 1) (r₀ 2)) +
          inner ℝ (r - r₀)
            ((holoQuadricMatrix L lam (r₀ 1) (r₀ 2)).toEuclideanLin (r - r₀)))))) := by
  have hsnr0 : Tendsto (fun M : ℕ ↦
      receivedSNR M (Δ_T M) lam Pbar sigmaSq ξ tpol (w M) r₀) atTop
      (nhds (Pbar * (‖ξ / lam‖ ^ 2 * holoInvDist2 L (r₀ 1) (r₀ 2)) / sigmaSq)) := by
    have hlamMax_pos : ∀ M : ℕ, 0 < ‖ξ / lam‖ ^ 2 * arrayInvDistSum M (Δ_T M) r₀ 2 := fun M ↦
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr
        (div_ne_zero hξ (Complex.ofReal_ne_zero.mpr hlam.ne'))))
        (arrayInvDistSum_pos M (Δ_T M) hr2 2)
    have hsnr0_eq : ∀ M : ℕ, receivedSNR M (Δ_T M) lam Pbar sigmaSq ξ tpol (w M) r₀ =
        Pbar * (‖ξ / lam‖ ^ 2 * arrayInvDistSum M (Δ_T M) r₀ 2) / sigmaSq := fun M ↦
      receivedSNR_at_target M (Δ_T M) lam Pbar sigmaSq _ ξ tpol r₀
        (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) (w M) (by simp [PiLp.norm_single])
        (hlamMax_pos M) (yzPlane_gram_eigvec M (Δ_T M) lam ξ tpol r₀ hr0 hr2 ht1 ht3 hlam).1
        (hw M)
    simp_rw [hsnr0_eq]
    exact ((((tendsto_arrayInvDistSum_two hL hr0 hr2 hΔ).const_mul _).const_mul Pbar).div_const
      sigmaSq)
  exact hsnr0.mul (tendsto_quadricSecondOrderApprox hL lam hr0 hr2 hΔ (r - r₀))

/-! ### Spectral Stability, Ellipsoid Parameters, and Volume Convergence -/

/-- Convergence of the larger in-plane eigenvalue $\gamma_M^{(2)} \to \gamma_2$ of
$\mathcal{M}_M^{(2)}$ in the holographic regime. -/
theorem tendsto_finiteQuadricPlaneMatrix_maxEigenvalue {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦
        (finiteQuadricPlaneMatrix_isHermitian M (Δ_T M) lam r₀).maxEigenvalue) atTop
      (nhds (holoPlaneMatrix_isHermitian L lam (r₀ 1) (r₀ 2)).maxEigenvalue) :=
  tendsto_maxEigenvalue_of_entry (fun M ↦ finiteQuadricPlaneMatrix_isHermitian M (Δ_T M) lam r₀)
    (holoPlaneMatrix_isHermitian L lam (r₀ 1) (r₀ 2))
    (tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ)

/-- Convergence of the smaller in-plane eigenvalue $\gamma_M^{(3)} \to \gamma_3$ of
$\mathcal{M}_M^{(2)}$ in the holographic regime. -/
theorem tendsto_finiteQuadricPlaneMatrix_minEigenvalue {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L)) :
    Tendsto (fun M : ℕ ↦
        (finiteQuadricPlaneMatrix_isHermitian M (Δ_T M) lam r₀).minEigenvalue) atTop
      (nhds (holoPlaneMatrix_isHermitian L lam (r₀ 1) (r₀ 2)).minEigenvalue) :=
  tendsto_minEigenvalue_of_entry (fun M ↦ finiteQuadricPlaneMatrix_isHermitian M (Δ_T M) lam r₀)
    (holoPlaneMatrix_isHermitian L lam (r₀ 1) (r₀ 2))
    (tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ)

/-- Persistence of positive definiteness of $\mathcal{M}_M^{(2)}$ whenever the limiting
holographic plane matrix $\mathcal{M}_2$ is positive definite. -/
theorem eventually_finiteQuadricPlaneMatrix_posDef {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (hM₂ : (holoPlaneMatrix L lam (r₀ 1) (r₀ 2)).PosDef) :
    ∀ᶠ M : ℕ in atTop, (finiteQuadricPlaneMatrix M (Δ_T M) lam r₀).PosDef :=
  eventually_posDef_fin_two (fun M ↦ finiteQuadricPlaneMatrix_isHermitian M (Δ_T M) lam r₀) hM₂
    (tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ)

/-- Persistence of positive definiteness of the full $3 \times 3$ quadric matrix $\mathcal{M}_M$
whenever the limiting holographic plane matrix $\mathcal{M}_2$ is positive definite. -/
theorem eventually_finiteQuadricMatrix_posDef {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (hM₂ : (holoPlaneMatrix L lam (r₀ 1) (r₀ 2)).PosDef) :
    ∀ᶠ M : ℕ in atTop, (finiteQuadricMatrix M (Δ_T M) lam r₀).PosDef := by
  filter_upwards [eventually_finiteQuadricPlaneMatrix_posDef hL lam hr0 hr2 hΔ hM₂] with M hPM
  exact (finiteQuadricMatrix_posDef_iff M (Δ_T M) lam hr0 hr2).mpr hPM

/-- Convergence of the finite-$M$ ellipsoid level parameter $\mu_M \to \mu$ whenever
$\det \mathcal{M}_2 \neq 0$ (in particular whenever $\mathcal{M}_2 \succ 0$). -/
theorem tendsto_finiteEllipsoidMu {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (hdet : (holoPlaneMatrix L lam (r₀ 1) (r₀ 2)).det ≠ 0) (kappa : ℝ) :
    Tendsto (fun M : ℕ ↦ finiteEllipsoidMu M (Δ_T M) lam r₀ kappa) atTop
      (nhds (holoEllipsoidMu L lam (r₀ 1) (r₀ 2) kappa)) := by
  have hm := tendsto_finiteQuadricDrift2_apply hL hr0 hr2 hΔ
  have hMinv := tendsto_inv_fin_two hdet
    (tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ)
  simp only [finiteEllipsoidMu_def, holoEllipsoidMu_def, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two]
  have hquad : Tendsto (fun M : ℕ ↦
      finiteQuadricDrift2 M (Δ_T M) r₀ 0 *
          ((finiteQuadricPlaneMatrix M (Δ_T M) lam r₀)⁻¹ 0 0 * finiteQuadricDrift2 M (Δ_T M) r₀ 0 +
            (finiteQuadricPlaneMatrix M (Δ_T M) lam r₀)⁻¹ 0 1 *
              finiteQuadricDrift2 M (Δ_T M) r₀ 1) +
        finiteQuadricDrift2 M (Δ_T M) r₀ 1 *
          ((finiteQuadricPlaneMatrix M (Δ_T M) lam r₀)⁻¹ 1 0 * finiteQuadricDrift2 M (Δ_T M) r₀ 0 +
            (finiteQuadricPlaneMatrix M (Δ_T M) lam r₀)⁻¹ 1 1 *
              finiteQuadricDrift2 M (Δ_T M) r₀ 1)) atTop
      (nhds (holoDrift2 L (r₀ 1) (r₀ 2) 0 *
          ((holoPlaneMatrix L lam (r₀ 1) (r₀ 2))⁻¹ 0 0 * holoDrift2 L (r₀ 1) (r₀ 2) 0 +
            (holoPlaneMatrix L lam (r₀ 1) (r₀ 2))⁻¹ 0 1 * holoDrift2 L (r₀ 1) (r₀ 2) 1) +
        holoDrift2 L (r₀ 1) (r₀ 2) 1 *
          ((holoPlaneMatrix L lam (r₀ 1) (r₀ 2))⁻¹ 1 0 * holoDrift2 L (r₀ 1) (r₀ 2) 0 +
            (holoPlaneMatrix L lam (r₀ 1) (r₀ 2))⁻¹ 1 1 * holoDrift2 L (r₀ 1) (r₀ 2) 1))) :=
    ((hm 0).mul (((hMinv 0 0).mul (hm 0)).add ((hMinv 0 1).mul (hm 1)))).add
      ((hm 1).mul (((hMinv 1 0).mul (hm 0)).add ((hMinv 1 1).mul (hm 1))))
  exact tendsto_const_nhds.add hquad

/-- Convergence of the finite-$M$ ellipsoid semi-axis lengths $l_M^{(k)} \to l_k$ for all
$k \in \mathrm{Fin}\,3$ when $\mathcal{M}_2 \succ 0$. -/
theorem tendsto_finiteEllipsoidSemiAxis {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (hM₂ : (holoPlaneMatrix L lam (r₀ 1) (r₀ 2)).PosDef) (kappa : ℝ) (k : Fin 3) :
    Tendsto (fun M : ℕ ↦ finiteEllipsoidSemiAxis M (Δ_T M) lam r₀ kappa k) atTop
      (nhds (holoEllipsoidSemiAxis L lam (r₀ 1) (r₀ 2) kappa k)) := by
  have hmu := tendsto_finiteEllipsoidMu hL lam hr0 hr2 hΔ hM₂.det_pos.ne' kappa
  induction k using Fin.cases with
  | zero =>
    simp only [finiteEllipsoidSemiAxis_zero, holoEllipsoidSemiAxis_zero]
    have hγ := tendsto_finiteTransverseCurvature hL hr0 hr2 hΔ
    have hγ_ne : holoTransverseCurvature L (r₀ 1) (r₀ 2) ≠ 0 :=
      (holoTransverseCurvature_pos L (r₀ 1) (r₀ 2) hL hr2).ne'
    exact (hmu.div hγ hγ_ne).sqrt
  | succ j =>
    simp only [finiteEllipsoidSemiAxis_succ, holoEllipsoidSemiAxis_succ]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    have heig_eq : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian),
        hA.eigenvalues j = hA.eigenvalues₀ (e.symm j) := fun _ ↦ rfl
    have hlim_eig : Tendsto (fun M : ℕ ↦
        (finiteQuadricPlaneMatrix_isHermitian M (Δ_T M) lam r₀).eigenvalues j) atTop
        (nhds ((holoPlaneMatrix_isHermitian L lam (r₀ 1) (r₀ 2)).eigenvalues j)) := by
      simp_rw [heig_eq]
      have hidx : e.symm j = ⟨0, Fintype.card_pos⟩ ∨
          e.symm j = ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
        have hlt : (e.symm j).1 < 2 := by simpa [Fintype.card_fin] using (e.symm j).2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
        · left; exact Fin.ext (Nat.lt_one_iff.mp h0)
        · right; exact Fin.ext (by simp [h1])
      rcases hidx with h0 | h1
      · rw [h0]
        simpa only [← Matrix.IsHermitian.maxEigenvalue_def] using
          tendsto_finiteQuadricPlaneMatrix_maxEigenvalue hL lam hr0 hr2 hΔ
      · rw [h1]
        simpa only [← Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last] using
          tendsto_finiteQuadricPlaneMatrix_minEigenvalue hL lam hr0 hr2 hΔ
    exact (hmu.div hlim_eig (hM₂.eigenvalues_pos j).ne').sqrt

/-- Convergence of the ordered intermediate semi-axis
$\sqrt{\mu_M / \lambda_{\max}(\mathcal{M}_M^{(2)})} \to
\sqrt{\mu / \lambda_{\max}(\mathcal{M}_2)}$ when $\mathcal{M}_2 \succ 0$. -/
theorem tendsto_finiteEllipsoidOrderedSemiAxis_max {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (hM₂ : (holoPlaneMatrix L lam (r₀ 1) (r₀ 2)).PosDef) (kappa : ℝ) :
    Tendsto (fun M : ℕ ↦ Real.sqrt (finiteEllipsoidMu M (Δ_T M) lam r₀ kappa /
        (finiteQuadricPlaneMatrix_isHermitian M (Δ_T M) lam r₀).maxEigenvalue)) atTop
      (nhds (Real.sqrt (holoEllipsoidMu L lam (r₀ 1) (r₀ 2) kappa /
        (holoPlaneMatrix_isHermitian L lam (r₀ 1) (r₀ 2)).maxEigenvalue))) := by
  have hmu := tendsto_finiteEllipsoidMu hL lam hr0 hr2 hΔ hM₂.det_pos.ne' kappa
  have hmax := tendsto_finiteQuadricPlaneMatrix_maxEigenvalue hL lam hr0 hr2 hΔ
  have hmax_pos : 0 < (holoPlaneMatrix_isHermitian L lam (r₀ 1) (r₀ 2)).maxEigenvalue :=
    lt_of_lt_of_le hM₂.minEigenvalue_pos hM₂.isHermitian.minEigenvalue_le_maxEigenvalue
  exact (hmu.div hmax hmax_pos.ne').sqrt

/-- Convergence of the ordered largest in-plane semi-axis
$\sqrt{\mu_M / \lambda_{\min}(\mathcal{M}_M^{(2)})} \to
\sqrt{\mu / \lambda_{\min}(\mathcal{M}_2)}$ when $\mathcal{M}_2 \succ 0$. -/
theorem tendsto_finiteEllipsoidOrderedSemiAxis_min {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (hM₂ : (holoPlaneMatrix L lam (r₀ 1) (r₀ 2)).PosDef) (kappa : ℝ) :
    Tendsto (fun M : ℕ ↦ Real.sqrt (finiteEllipsoidMu M (Δ_T M) lam r₀ kappa /
        (finiteQuadricPlaneMatrix_isHermitian M (Δ_T M) lam r₀).minEigenvalue)) atTop
      (nhds (Real.sqrt (holoEllipsoidMu L lam (r₀ 1) (r₀ 2) kappa /
        (holoPlaneMatrix_isHermitian L lam (r₀ 1) (r₀ 2)).minEigenvalue))) := by
  have hmu := tendsto_finiteEllipsoidMu hL lam hr0 hr2 hΔ hM₂.det_pos.ne' kappa
  have hmin := tendsto_finiteQuadricPlaneMatrix_minEigenvalue hL lam hr0 hr2 hΔ
  exact (hmu.div hmin hM₂.minEigenvalue_pos.ne').sqrt

/-- Convergence of the finite-$M$ beamfocusing ellipsoid volume
$\mathcal{V}_M \to \mathcal{V}$ whenever $\det \mathcal{M}_2 \neq 0$ (in particular whenever
$\mathcal{M}_2 \succ 0$). -/
theorem tendsto_finiteEllipsoidVolume {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (hdet : (holoPlaneMatrix L lam (r₀ 1) (r₀ 2)).det ≠ 0) (kappa : ℝ) :
    Tendsto (fun M : ℕ ↦ finiteEllipsoidVolume M (Δ_T M) lam r₀ kappa) atTop
      (nhds (holoEllipsoidVolume L lam (r₀ 1) (r₀ 2) kappa)) := by
  have hmu := tendsto_finiteEllipsoidMu hL lam hr0 hr2 hΔ hdet kappa
  have hγ := tendsto_finiteTransverseCurvature hL hr0 hr2 hΔ
  have hdetM := tendsto_det_fin_two (tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ)
  have hden_ne : holoTransverseCurvature L (r₀ 1) (r₀ 2) *
      (holoPlaneMatrix L lam (r₀ 1) (r₀ 2)).det ≠ 0 :=
    mul_ne_zero (holoTransverseCurvature_pos L (r₀ 1) (r₀ 2) hL hr2).ne' hdet
  simp only [finiteEllipsoidVolume_def, holoEllipsoidVolume_def]
  exact (((hmu.pow 3).div (hγ.mul hdetM) hden_ne).sqrt).const_mul _

/-- Convergence of the finite-$M$ beamfocusing ellipsoid center
$\mathbf{r}_0 - \mathcal{M}_M^{-1} \mathfrak{m}_M \to
[0, y_0, z_0]^T - \mathcal{M}^{-1} \mathfrak{m}$ in `EuclideanSpace ℝ (Fin 3)` whenever
$\det \mathcal{M}_2 \neq 0$. -/
theorem tendsto_finiteEllipsoidCenter {L : ℝ} (hL : 0 < L) (lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0)
    {Δ_T : ℕ → ℝ} (hΔ : Tendsto (fun M : ℕ ↦ (M : ℝ) * Δ_T M) atTop (nhds L))
    (hdet : (holoPlaneMatrix L lam (r₀ 1) (r₀ 2)).det ≠ 0) :
    Tendsto (fun M : ℕ ↦ finiteEllipsoidCenter M (Δ_T M) lam r₀) atTop
      (nhds (holoEllipsoidCenter L lam (r₀ 1) (r₀ 2))) := by
  have hdetM := tendsto_det_fin_two (tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ)
  have hev_det : ∀ᶠ M : ℕ in atTop, (finiteQuadricPlaneMatrix M (Δ_T M) lam r₀).det ≠ 0 :=
    hdetM.eventually (isOpen_ne.mem_nhds hdet)
  have hγ_holo : holoTransverseCurvature L (r₀ 1) (r₀ 2) ≠ 0 :=
    (holoTransverseCurvature_pos L (r₀ 1) (r₀ 2) hL hr2).ne'
  have hm := tendsto_finiteQuadricDrift2_apply hL hr0 hr2 hΔ
  have hMinv := tendsto_inv_fin_two hdet
    (tendsto_finiteQuadricPlaneMatrix_entry hL lam hr0 hr2 hΔ)
  refine tendsto_euclideanSpace_of_apply fun i ↦ ?_
  induction i using Fin.cases with
  | zero =>
    rw [holoEllipsoidCenter_apply_zero L lam (r₀ 1) (r₀ 2) hγ_holo hdet]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_det] with M hMdet
    have hγM : finiteTransverseCurvature M (Δ_T M) r₀ ≠ 0 :=
      (finiteTransverseCurvature_pos M (Δ_T M) hr0 hr2).ne'
    rw [finiteEllipsoidCenter_apply_zero M (Δ_T M) lam r₀ hγM hMdet, hr0]
  | succ j =>
    rw [holoEllipsoidCenter_apply_succ L lam (r₀ 1) (r₀ 2) j hγ_holo hdet]
    have hmul : Tendsto (fun M : ℕ ↦
        ((finiteQuadricPlaneMatrix M (Δ_T M) lam r₀)⁻¹ *ᵥ
          WithLp.ofLp (finiteQuadricDrift2 M (Δ_T M) r₀)) j) atTop
        (nhds (((holoPlaneMatrix L lam (r₀ 1) (r₀ 2))⁻¹ *ᵥ
          WithLp.ofLp (holoDrift2 L (r₀ 1) (r₀ 2))) j)) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((hMinv j 0).mul (hm 0)).add ((hMinv j 1).mul (hm 1))
    have hsub := (tendsto_const_nhds (x := ![r₀ 1, r₀ 2] j)).sub hmul
    refine hsub.congr' ?_
    filter_upwards [hev_det] with M hMdet
    have hγM : finiteTransverseCurvature M (Δ_T M) r₀ ≠ 0 :=
      (finiteTransverseCurvature_pos M (Δ_T M) hr0 hr2).ne'
    rw [finiteEllipsoidCenter_apply_succ M (Δ_T M) lam r₀ j hγM hMdet]
    fin_cases j <;> rfl

/-! ### Uniform $\limsup$ Third-Order Remainder Bounds for `snrTaylorError` -/

/-- Existence of a nice polynomial $\mathrm{Q}$ depending only on $|\xi|, \bar{P}, \sigma^2,
\lambda$ such that $\limsup_{M \to \infty} |\epsilon_M| \le \mathrm{Q}(z_{\min}^{-1})
\|\mathbf{r} - \mathbf{r}_0\|^3$ uniformly across all element-spacing sequences $\Delta_T$,
unit-norm-bounded spatial filters $\mathbf{w}_M$, and half-space points $z_0, z \ge z_{\min}$. -/
theorem exists_nicePolynomial_limsup_snrTaylorError_bound (ξ : ℂ) {lam Pbar sigmaSq : ℝ}
    (hlam : 0 < lam) (hPbar : 0 ≤ Pbar) (hsigma : 0 < sigmaSq) :
    ∃ Q : Polynomial ℝ, IsNicePolynomial Q ∧
      ∀ (Δ_T : ℕ → ℝ) {tpol : ℕ}, tpol ≤ 3 →
      ∀ (w : ∀ M : ℕ, EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)),
        (∀ M : ℕ, ‖w M‖ ≤ 1) →
      ∀ {zMin : ℝ}, 0 < zMin →
      ∀ (r₀ r : EuclideanSpace ℝ (Fin 3)), zMin ≤ r₀ 2 → zMin ≤ r 2 →
        Filter.limsup (fun M : ℕ ↦
            ((|snrTaylorError M (Δ_T M) lam Pbar sigmaSq ξ tpol (w M) r₀ r| : ℝ) : EReal))
          Filter.atTop ≤ ((Q.eval zMin⁻¹ * ‖r - r₀‖ ^ 3 : ℝ) : EReal) := by
  obtain ⟨Q, hQ, hQ_bound⟩ := exists_nicePolynomial_snrTaylorError_bound ξ hlam hPbar hsigma
  exact ⟨Q, hQ, fun Δ_T {tpol} htpol w hw {zMin} hzMin r₀ r hr₀ hr ↦
    limsup_abs_le_of_uniform_cubic_bound
      (fun M ↦ hQ_bound M (Δ_T M) htpol (w M) (hw M) hzMin r₀ r hr₀ hr)⟩

/-- Specialization of the uniform $\limsup$ cubic remainder bound to the matched optimal transmit
spatial filter on the $yz$-plane ($x_0 = 0$, $1 \le t_{\mathrm{pol}} \le 3$, $\xi \neq 0$). -/
theorem exists_nicePolynomial_yzPlane_limsup_snrTaylorError_bound {ξ : ℂ} (hξ : ξ ≠ 0)
    {lam Pbar sigmaSq : ℝ} (hlam : 0 < lam) (hPbar : 0 ≤ Pbar) (hsigma : 0 < sigmaSq) :
    ∃ Q : Polynomial ℝ, IsNicePolynomial Q ∧
      ∀ (Δ_T : ℕ → ℝ) {tpol : ℕ}, 1 ≤ tpol → tpol ≤ 3 →
      ∀ (r₀ r : EuclideanSpace ℝ (Fin 3)), r₀ 0 = 0 →
      ∀ (w : ∀ M : ℕ, EuclideanSpace ℂ (Fin (2 * M + 1) × Fin tpol)),
        (∀ M : ℕ, w M = (1 / ((Real.sqrt (2 * M + 1) *
            Real.sqrt (‖ξ / lam‖ ^ 2 * arrayInvDistSum M (Δ_T M) r₀ 2) : ℝ) : ℂ)) •
          (polChannel M (Δ_T M) lam ξ tpol r₀)ᴴ.toEuclideanLin
            (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) →
      ∀ {zMin : ℝ}, 0 < zMin → zMin ≤ r₀ 2 → zMin ≤ r 2 →
        Filter.limsup (fun M : ℕ ↦
            ((|snrTaylorError M (Δ_T M) lam Pbar sigmaSq ξ tpol (w M) r₀ r| : ℝ) : EReal))
          Filter.atTop ≤ ((Q.eval zMin⁻¹ * ‖r - r₀‖ ^ 3 : ℝ) : EReal) := by
  obtain ⟨Q, hQ, hQ_bound⟩ :=
    exists_nicePolynomial_limsup_snrTaylorError_bound ξ hlam hPbar hsigma
  refine ⟨Q, hQ, fun Δ_T {tpol} ht1 ht3 r₀ r hr0 w hw {zMin} hzMin hr₀ hr ↦ ?_⟩
  have hr2 : r₀ 2 ≠ 0 := (lt_of_lt_of_le hzMin hr₀).ne'
  have hw_norm : ∀ M : ℕ, ‖w M‖ ≤ 1 := fun M ↦ by
    have hlamMax_pos : 0 < ‖ξ / lam‖ ^ 2 * arrayInvDistSum M (Δ_T M) r₀ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr
        (div_ne_zero hξ (Complex.ofReal_ne_zero.mpr hlam.ne'))))
        (arrayInvDistSum_pos M (Δ_T M) hr2 2)
    have h1 := norm_eq_one_of_eigvec M (Δ_T M) lam _ ξ tpol r₀
      (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) (w M) (by simp [PiLp.norm_single]) hlamMax_pos
      (yzPlane_gram_eigvec M (Δ_T M) lam ξ tpol r₀ hr0 hr2 ht1 ht3 hlam).1 (hw M)
    exact h1.le
  exact hQ_bound Δ_T ht3 w hw_norm hzMin r₀ r hr₀ hr

end Papers.arxiv_2502_07318
