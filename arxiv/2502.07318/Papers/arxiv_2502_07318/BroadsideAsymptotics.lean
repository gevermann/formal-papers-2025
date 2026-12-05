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

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2502_07318.ChannelModel
public import Papers.arxiv_2502_07318.BroadsideFeasibility

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Broadside Asymptotic Approximations, Errata Repairs, and Benchmark Witnesses

Formalizes the small- and large-$\varrho$ asymptotic expansions of the dimensionless broadside
beamfocusing threshold $\tau(\varrho)$, the Fraunhofer and near-aperture distance approximations,
compiling counterexamples and repairs for the Section III-A asymptotic errata, and Section IV
benchmark ULA broadside feasibility and infeasibility witnesses from `arXiv:2502.07318v1` under
standard Lean axioms:

* Small-$\varrho$ ($\varrho \to 0^+$, large $D / L$) expansion
  $\tau(\varrho) - \frac{3\sqrt{15}}{2\pi \varrho} \to 0$, divergence $\tau(\varrho) \to +\infty$
  as $\varrho \to 0^+$, Fraunhofer distance $D_{\mathrm{Fraun}} = 8 L^2 / \lambda$, and maximum
  broadside beamfocusing distance $D_{\max} = \frac{2\pi L^2}{3\lambda\sqrt{15}} =
  \frac{\pi}{12\sqrt{15}} D_{\mathrm{Fraun}}$.
* Large-$\varrho$ ($\varrho \to +\infty$, small $D / L$) repaired expansion
  $\tau(\varrho) - \frac{1}{4}\sqrt{\frac{7}{\pi^2 - 8}}
  \left(\varrho + \frac{2(\pi^2 + 20)}{7\pi(\pi^2 - 8)}\right) \to 0$, divergence
  $\tau(\varrho) \to +\infty$ as $\varrho \to +\infty$, and repaired minimum distance
  approximation $D_{\min}$.
* Compiling Section III-A errata counterexamples showing that the prose regime labels in
  Section III-A are transposed and that the printed constant offset
  $\frac{\pi^2 + 20}{14\pi(\pi^2 - 8)}$ leaves a strictly positive asymptotic residual as
  $\varrho \to +\infty$.
* Section IV `benchmarkULA` witnesses ($M = 50$, $\Delta_T = 0.05\,\mathrm{m}$,
  $\lambda = 0.1\,\mathrm{m}$, $L = 2.5\,\mathrm{m} = 25\lambda$, $2L = 50\lambda$) proving
  broadside feasibility at $z_0 = 10\,\mathrm{m}$ and $z_0 = 20\,\mathrm{m}$, broadside
  infeasibility at $z_0 = 45\,\mathrm{m}$, and broadside infeasibility at $z_0 = 20\,\mathrm{m}$
  under half-aperture $2L = 25\lambda$.

## Main declarations

* Small-$\varrho$ asymptotics and Fraunhofer distance:
  `tendsto_broadsideThreshold_sub_small_rho`, `tendsto_broadsideThreshold_small_rho_atTop`,
  `fraunhoferDistance`, `broadsideMaxDistApprox`, `broadsideMaxDistApprox_eq_fraunhofer`,
  `broadsideSmallRhoApprox_eq_iff_maxDist`, `broadsideSmallRhoApprox_lt_iff_lt_maxDist`.
* Large-$\varrho$ asymptotics and minimum distance:
  `tendsto_broadsideThreshold_sub_large_rho`, `tendsto_broadsideThreshold_atTop`,
  `broadsideMinDistApprox`, `broadsideLargeRhoApprox_eq_iff_minDist`,
  `broadsideLargeRhoApprox_lt_iff_minDist_lt`.
* Section III-A errata counterexamples:
  `not_tendsto_broadsideThreshold_paper_swapped_regimes`,
  `tendsto_broadsideThreshold_sub_paper_unrepaired_const`,
  `not_tendsto_broadsideThreshold_sub_paper_unrepaired_const_zero`,
  `tendsto_broadsideThreshold_sub_paper_unrepaired_const_ne_zero`.
* Section IV benchmark witnesses:
  `benchmarkULA_aperture_identities`, `benchmarkULA_broadside_posDef_ten`,
  `benchmarkULA_broadside_posDef_twenty`,
  `not_holoQuadricMatrix_broadside_posDef_half_aperture_twenty`,
  `benchmarkULA_broadside_not_posDef_fortyFive`.

## Source correspondence

* `arXiv:2502.07318v1`, Section III-A (asymptotic expansions of Eq. (23),
  $D_{\max}$, $D_{\mathrm{Fraun}}$, and $D_{\min}$) and Section IV (`benchmarkULA` broadside
  numerical study).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_07318

/-! ### Elementary Filter Convergence Helpers -/

private lemma tendsto_zero_nhdsWithin_Ioi_of_abs_le_mul {f : ℝ → ℝ} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hb : ∀ x, 0 < x → x ≤ δ → |f x| ≤ C * x) :
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min δ (ε / (C + 1)), lt_min hδ (div_pos hε (by linarith)), ?_⟩
  rintro x (hx_pos : 0 < x) hx_dist
  have hx_lt : x < min δ (ε / (C + 1)) := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_dist
  have hx_le : x ≤ δ := (hx_lt.trans_le (min_le_left _ _)).le
  have hx_eps : x < ε / (C + 1) := hx_lt.trans_le (min_le_right _ _)
  rw [Real.dist_eq, sub_zero]
  calc |f x| ≤ C * x := hb x hx_pos hx_le
    _ ≤ (C + 1) * x := by linarith
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hx_eps (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma tendsto_zero_atTop_of_abs_le_div {f : ℝ → ℝ} {C B : ℝ}
    (hB : 0 < B) (hb : ∀ x, B ≤ x → |f x| ≤ C / x) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max B ((C + 1) / ε), fun x hx ↦ ?_⟩
  have hxB : B ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le hB hxB
  have hx_eps : (C + 1) / ε ≤ x := (le_max_right _ _).trans hx
  have hCeps : C + 1 ≤ x * ε := (div_le_iff₀ hε).mp hx_eps
  rw [Real.dist_eq, sub_zero]
  calc |f x| ≤ C / x := hb x hxB
    _ < (C + 1) / x := div_lt_div_of_pos_right (by linarith) hx_pos
    _ ≤ ε := (div_le_iff₀ hx_pos).mpr (by linarith)

private lemma tendsto_atTop_nhdsWithin_Ioi_of_div_le {f : ℝ → ℝ} {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hb : ∀ x, 0 < x → x ≤ δ → c / x ≤ f x) :
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let r : ℝ := min δ (c / M')
  have hr_pos : 0 < r := lt_min hδ (div_pos hc hM'_pos)
  rw [Filter.Eventually, mem_nhdsWithin]
  refine ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, ?_⟩
  rintro x ⟨hx_ball, hx_pos : 0 < x⟩
  have hx_lt : x < r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_ball
    exact hx_ball
  have hx_le : x ≤ δ := (hx_lt.trans_le (min_le_left _ _)).le
  have hx_c : x < c / M' := hx_lt.trans_le (min_le_right _ _)
  have hM'_lt : M' < c / x := (lt_div_iff₀ hx_pos).mpr
    (by rw [mul_comm]; exact (lt_div_iff₀ hM'_pos).mp hx_c)
  exact (le_max_left M 1).trans (hM'_lt.le.trans (hb x hx_pos hx_le))

private lemma tendsto_atTop_of_linear_le {f : ℝ → ℝ} {a b B : ℝ}
    (ha : 0 < a) (hb : ∀ x, B ≤ x → a * x + b ≤ f x) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  refine Filter.eventually_atTop.mpr ⟨max B ((M - b) / a), fun x hx ↦ ?_⟩
  have hxB : B ≤ x := (le_max_left _ _).trans hx
  have hxa : (M - b) / a ≤ x := (le_max_right _ _).trans hx
  have hM : M ≤ a * x + b := by linarith [(div_le_iff₀ ha).mp hxa]
  exact hM.trans (hb x hxB)

/-! ### Small-$\varrho$ ($\varrho \to 0^+$) Quadratic Bounds, Asymptotic, and Fraunhofer Distance -/

private noncomputable def broadsideNum (ϱ : ℝ) : ℝ :=
  7 * (1 + ϱ ^ 2) ^ 2 * broadsidePhi2 ϱ ^ 2 + 3 * (5 + 3 * ϱ ^ 2) * broadsidePhi2 ϱ + 2

private noncomputable def broadsideScaledDen (ϱ : ℝ) : ℝ :=
  4 * (1 + ϱ ^ 2) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2)

private lemma small_rho_poly_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) :
    0 ≤ 120 - 41 * s - 28 * s ^ 2 + 7 * s ^ 3 := by
  have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  linarith

private lemma bernoulli_pow6_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 12) :
    1 - 6 * t ≤ (1 - t) ^ 6 := by
  have hid : (1 - t) ^ 6 - (1 - 6 * t) =
      t ^ 2 * (15 * (1 - t) ^ 2 + t * (10 - 6 * t ^ 2) + t ^ 4) := by ring
  have ht2 : t ^ 2 ≤ 1 / 144 := by nlinarith
  have hfac : 0 ≤ 15 * (1 - t) ^ 2 + t * (10 - 6 * t ^ 2) + t ^ 4 := by
    nlinarith [sq_nonneg (1 - t), sq_nonneg (t ^ 2)]
  linarith [mul_nonneg (sq_nonneg t) hfac]

private lemma small_rho_fac_le (ϱ : ℝ) :
    ϱ ^ 6 * (1 - (15 / 7) * ϱ ^ 2) ≤ ϱ ^ 6 * (1 - 2 * ϱ ^ 2) * (1 - ϱ ^ 2 / 7) := by
  have hid : ϱ ^ 6 * (1 - 2 * ϱ ^ 2) * (1 - ϱ ^ 2 / 7) - ϱ ^ 6 * (1 - (15 / 7) * ϱ ^ 2) =
      (2 / 7) * (ϱ ^ 5) ^ 2 := by ring
  linarith [sq_nonneg (ϱ ^ 5)]

/-- Explicit uniform remainder bound for $\tau(\varrho)^2 - \frac{135}{4\pi^2 \varrho^2}$ on
$(0, 1/2]$: $-8 \le \tau(\varrho)^2 - \frac{135}{4\pi^2 \varrho^2} \le 24$. -/
private lemma broadsideThreshold_sq_sub_small_rho_bounds {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hsmall : ϱ ≤ 1 / 2) :
    -8 ≤ broadsideThreshold ϱ ^ 2 - 135 / (4 * Real.pi ^ 2 * ϱ ^ 2) ∧
      broadsideThreshold ϱ ^ 2 - 135 / (4 * Real.pi ^ 2 * ϱ ^ 2) ≤ 24 := by
  have hφ_pos : 0 < broadsidePhi2 ϱ := broadsidePhi2_pos hϱ
  have hφ_lt1 : broadsidePhi2 ϱ < 1 := broadsidePhi2_lt_one hϱ
  have hφ_lb : 1 - ϱ ^ 2 / 3 ≤ broadsidePhi2 ϱ := (broadsidePhi2_taylor_bounds hϱ).1
  have hD_pos : 0 < broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2 :=
    broadsideDenom_pos hϱ
  have hden_pos : 0 < broadsideScaledDen ϱ := by
    rw [broadsideScaledDen]; exact mul_pos (by positivity) hD_pos
  have hs_le : ϱ ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg ϱ]
  have hnum_lb : 24 ≤ broadsideNum ϱ := by
    have h1 : (1 - ϱ ^ 2 / 3) ^ 2 ≤ broadsidePhi2 ϱ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hφ_lb 2
    have h2 : 7 * (1 + ϱ ^ 2) ^ 2 * (1 - ϱ ^ 2 / 3) ^ 2 +
        3 * (5 + 3 * ϱ ^ 2) * (1 - ϱ ^ 2 / 3) + 2 ≤ broadsideNum ϱ := by
      rw [broadsideNum]
      have ha := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 7 * (1 + ϱ ^ 2) ^ 2)
      have hb := mul_le_mul_of_nonneg_left hφ_lb (by positivity : (0 : ℝ) ≤ 3 * (5 + 3 * ϱ ^ 2))
      linarith
    have hpoly : 7 * (1 + ϱ ^ 2) ^ 2 * (1 - ϱ ^ 2 / 3) ^ 2 +
        3 * (5 + 3 * ϱ ^ 2) * (1 - ϱ ^ 2 / 3) + 2 - 24 =
        (ϱ ^ 2 / 9) * (120 - 41 * ϱ ^ 2 - 28 * (ϱ ^ 2) ^ 2 + 7 * (ϱ ^ 2) ^ 3) := by ring
    have hpos_fac := small_rho_poly_nonneg (sq_nonneg ϱ) hs_le
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ ^ 2 / 9) hpos_fac]
  have hnum_ub : broadsideNum ϱ ≤ 24 + 25 * ϱ ^ 2 := by
    have h1 : broadsidePhi2 ϱ ^ 2 ≤ 1 := by nlinarith
    have h2 : broadsideNum ϱ ≤ 7 * (1 + ϱ ^ 2) ^ 2 * 1 + 3 * (5 + 3 * ϱ ^ 2) * 1 + 2 := by
      rw [broadsideNum]
      have ha := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 7 * (1 + ϱ ^ 2) ^ 2)
      have hb := mul_le_mul_of_nonneg_left hφ_lt1.le (by positivity : (0 : ℝ) ≤ 3 * (5 + 3 * ϱ ^ 2))
      linarith
    nlinarith [sq_nonneg ϱ]
  have hden_eq : broadsideScaledDen ϱ =
      4 * (1 + ϱ ^ 2) ^ 2 / ϱ ^ 2 *
        ((ϱ ^ 2 / (1 + ϱ ^ 2)) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2)) := by
    have h1ϱ : 1 + ϱ ^ 2 ≠ 0 := by positivity
    rw [broadsideScaledDen]; field_simp [hϱ.ne', h1ϱ]
  have hatan_bds := broadsideDenom_arctan_bounds hϱ
  have hu_pos : 0 < Real.arctan ϱ := Real.arctan_pos.mpr hϱ
  have hu_lt : Real.arctan ϱ < ϱ := Real.arctan_lt_self hϱ
  have hu_lb : ϱ * (1 - ϱ ^ 2 / 3) ≤ Real.arctan ϱ := by
    have h := mul_le_mul_of_nonneg_right hφ_lb hϱ.le
    rw [broadsidePhi2_def, div_mul_cancel₀ _ hϱ.ne'] at h
    linarith
  have hden_ub : broadsideScaledDen ϱ ≤ (8 / 45) * ϱ ^ 4 * (1 + (9 / 4) * ϱ ^ 2) := by
    have h1 : (ϱ ^ 2 / (1 + ϱ ^ 2)) *
        (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) ≤ (2 / 45) * ϱ ^ 6 :=
      hatan_bds.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu_lt.le 6)
        (by norm_num))
    have h2 : broadsideScaledDen ϱ ≤ (8 / 45) * (1 + ϱ ^ 2) ^ 2 * ϱ ^ 4 := by
      rw [hden_eq]
      calc 4 * (1 + ϱ ^ 2) ^ 2 / ϱ ^ 2 *
            ((ϱ ^ 2 / (1 + ϱ ^ 2)) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2))
          ≤ 4 * (1 + ϱ ^ 2) ^ 2 / ϱ ^ 2 * ((2 / 45) * ϱ ^ 6) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (8 / 45) * (1 + ϱ ^ 2) ^ 2 * ϱ ^ 4 := by field_simp [hϱ.ne']; ring
    have h3 : (1 + ϱ ^ 2) ^ 2 ≤ 1 + (9 / 4) * ϱ ^ 2 := by nlinarith [sq_nonneg ϱ]
    calc broadsideScaledDen ϱ ≤ (8 / 45) * (1 + ϱ ^ 2) ^ 2 * ϱ ^ 4 := h2
      _ ≤ (8 / 45) * (1 + (9 / 4) * ϱ ^ 2) * ϱ ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
      _ = (8 / 45) * ϱ ^ 4 * (1 + (9 / 4) * ϱ ^ 2) := by ring
  have hden_lb : (8 / 45) * ϱ ^ 4 * (1 - (15 / 7) * ϱ ^ 2) ≤ broadsideScaledDen ϱ := by
    have hbern : 1 - 2 * ϱ ^ 2 ≤ (1 - ϱ ^ 2 / 3) ^ 6 := by
      have hb := bernoulli_pow6_sub (t := ϱ ^ 2 / 3) (by positivity) (by linarith)
      linarith [show 6 * (ϱ ^ 2 / 3) = 2 * ϱ ^ 2 by ring]
    have hu6 : ϱ ^ 6 * (1 - 2 * ϱ ^ 2) ≤ Real.arctan ϱ ^ 6 := by
      have hpow6 : (ϱ * (1 - ϱ ^ 2 / 3)) ^ 6 ≤ Real.arctan ϱ ^ 6 :=
        pow_le_pow_left₀ (mul_nonneg hϱ.le (by linarith)) hu_lb 6
      calc ϱ ^ 6 * (1 - 2 * ϱ ^ 2)
          ≤ ϱ ^ 6 * (1 - ϱ ^ 2 / 3) ^ 6 := mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = (ϱ * (1 - ϱ ^ 2 / 3)) ^ 6 := by ring
        _ ≤ Real.arctan ϱ ^ 6 := hpow6
    have htrig_lb : (2 / 45) * ϱ ^ 6 * (1 - (15 / 7) * ϱ ^ 2) ≤
        (ϱ ^ 2 / (1 + ϱ ^ 2)) * (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) := by
      have hu2_le : Real.arctan ϱ ^ 2 ≤ ϱ ^ 2 := pow_le_pow_left₀ hu_pos.le hu_lt.le 2
      have h1 : (2 / 45) * Real.arctan ϱ ^ 6 * (1 - ϱ ^ 2 / 7) ≤
          (2 / 45) * Real.arctan ϱ ^ 6 - (2 / 315) * Real.arctan ϱ ^ 8 := by
        have hmul := mul_le_mul_of_nonneg_left hu2_le
          (by positivity : (0 : ℝ) ≤ (2 / 315) * Real.arctan ϱ ^ 6)
        linarith [show (2 / 315) * Real.arctan ϱ ^ 6 * Real.arctan ϱ ^ 2 =
          (2 / 315) * Real.arctan ϱ ^ 8 by ring]
      have h2 := small_rho_fac_le ϱ
      have h3 : (2 / 45) * (ϱ ^ 6 * (1 - 2 * ϱ ^ 2)) * (1 - ϱ ^ 2 / 7) ≤
          (2 / 45) * Real.arctan ϱ ^ 6 * (1 - ϱ ^ 2 / 7) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu6 (by norm_num)) (by linarith)
      linarith [hatan_bds.1]
    rw [hden_eq]
    have h1sq : (1 : ℝ) ≤ (1 + ϱ ^ 2) ^ 2 := by nlinarith [sq_nonneg ϱ]
    have hfac_nn : 0 ≤ 1 - (15 / 7) * ϱ ^ 2 := by linarith
    calc (8 / 45) * ϱ ^ 4 * (1 - (15 / 7) * ϱ ^ 2)
        = (4 * 1 / ϱ ^ 2) * ((2 / 45) * ϱ ^ 6 * (1 - (15 / 7) * ϱ ^ 2)) := by
            field_simp [hϱ.ne']; ring
      _ ≤ (4 * (1 + ϱ ^ 2) ^ 2 / ϱ ^ 2) * ((2 / 45) * ϱ ^ 6 * (1 - (15 / 7) * ϱ ^ 2)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
              (by positivity)
      _ ≤ (4 * (1 + ϱ ^ 2) ^ 2 / ϱ ^ 2) *
            ((ϱ ^ 2 / (1 + ϱ ^ 2)) *
              (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2)) :=
            mul_le_mul_of_nonneg_left htrig_lb (by positivity)
  have hpi_gt : (314 / 100 : ℝ) < Real.pi :=
    (show (314 / 100 : ℝ) = 3.14 by norm_num).trans_lt Real.pi_gt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : (985 / 100 : ℝ) < Real.pi ^ 2 := by nlinarith
  have htau2 : broadsideThreshold ϱ ^ 2 =
      (ϱ ^ 2 / (4 * Real.pi ^ 2)) * (broadsideNum ϱ / broadsideScaledDen ϱ) := by
    have hnum_nn : 0 ≤ broadsideNum ϱ := by linarith
    rw [broadsideThreshold_def, mul_pow]
    change (ϱ / (2 * Real.pi)) ^ 2 * Real.sqrt (broadsideNum ϱ / broadsideScaledDen ϱ) ^ 2 = _
    rw [Real.sq_sqrt (div_nonneg hnum_nn hden_pos.le)]; ring
  rw [htau2]
  constructor
  · have hub_pos : 0 < (8 / 45) * ϱ ^ 4 * (1 + (9 / 4) * ϱ ^ 2) := by positivity
    have hq_lb : (135 / ϱ ^ 4) * (1 - (9 / 4) * ϱ ^ 2) ≤
        broadsideNum ϱ / broadsideScaledDen ϱ := by
      have h1 : 24 / ((8 / 45) * ϱ ^ 4 * (1 + (9 / 4) * ϱ ^ 2)) ≤
          broadsideNum ϱ / broadsideScaledDen ϱ :=
        (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ub).trans
          (div_le_div_of_nonneg_right hnum_lb hden_pos.le)
      have h2 : (135 / ϱ ^ 4) * (1 - (9 / 4) * ϱ ^ 2) ≤
          24 / ((8 / 45) * ϱ ^ 4 * (1 + (9 / 4) * ϱ ^ 2)) := by
        rw [le_div_iff₀ hub_pos]
        have hid : (135 / ϱ ^ 4) * (1 - (9 / 4) * ϱ ^ 2) *
            ((8 / 45) * ϱ ^ 4 * (1 + (9 / 4) * ϱ ^ 2)) =
            24 * (1 - (81 / 16) * (ϱ ^ 2) ^ 2) := by field_simp [hϱ.ne']; ring
        rw [hid]; nlinarith [sq_nonneg (ϱ ^ 2)]
      exact h2.trans h1
    have hmul := mul_le_mul_of_nonneg_left hq_lb
      (by positivity : (0 : ℝ) ≤ ϱ ^ 2 / (4 * Real.pi ^ 2))
    have hsimp : (ϱ ^ 2 / (4 * Real.pi ^ 2)) * ((135 / ϱ ^ 4) * (1 - (9 / 4) * ϱ ^ 2)) -
        135 / (4 * Real.pi ^ 2 * ϱ ^ 2) = -(1215 / (16 * Real.pi ^ 2)) := by
      field_simp [hϱ.ne', hpi_pos.ne']; ring
    have hconst : (-8 : ℝ) ≤ -(1215 / (16 * Real.pi ^ 2)) := by
      have hc : (1215 : ℝ) / (16 * Real.pi ^ 2) ≤ 8 := (div_le_iff₀ (by positivity)).mpr
        (by linarith [hpi2])
      exact neg_le_neg hc
    exact hconst.trans (hsimp.symm.le.trans (sub_le_sub_right hmul _))
  · have h15_pos : 13 / 28 ≤ 1 - (15 / 7) * ϱ ^ 2 := by linarith
    have hlb_pos : 0 < (8 / 45) * ϱ ^ 4 * (1 - (15 / 7) * ϱ ^ 2) := by positivity
    have hq_ub : broadsideNum ϱ / broadsideScaledDen ϱ ≤ 135 / ϱ ^ 4 + 930 / ϱ ^ 2 := by
      have h1 : broadsideNum ϱ / broadsideScaledDen ϱ ≤
          (24 + 25 * ϱ ^ 2) / ((8 / 45) * ϱ ^ 4 * (1 - (15 / 7) * ϱ ^ 2)) :=
        (div_le_div_of_nonneg_right hnum_ub hden_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hlb_pos hden_lb)
      have h2 : (24 + 25 * ϱ ^ 2) / ((8 / 45) * ϱ ^ 4 * (1 - (15 / 7) * ϱ ^ 2)) ≤
          135 / ϱ ^ 4 + 930 / ϱ ^ 2 := by
        rw [div_le_iff₀ hlb_pos]
        have hid : (135 / ϱ ^ 4 + 930 / ϱ ^ 2) *
            ((8 / 45) * ϱ ^ 4 * (1 - (15 / 7) * ϱ ^ 2)) - (24 + 25 * ϱ ^ 2) =
            ϱ ^ 2 * (1867 / 21 - (2480 / 7) * ϱ ^ 2) := by field_simp [hϱ.ne']; ring
        have hfac : 0 ≤ 1867 / 21 - (2480 / 7) * ϱ ^ 2 := by linarith [hs_le]
        exact sub_nonneg.mp (hid ▸ mul_nonneg (sq_nonneg ϱ) hfac)
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left hq_ub
      (by positivity : (0 : ℝ) ≤ ϱ ^ 2 / (4 * Real.pi ^ 2))
    have hsimp : (ϱ ^ 2 / (4 * Real.pi ^ 2)) * (135 / ϱ ^ 4 + 930 / ϱ ^ 2) -
        135 / (4 * Real.pi ^ 2 * ϱ ^ 2) = 930 / (4 * Real.pi ^ 2) := by
      field_simp [hϱ.ne', hpi_pos.ne']; ring
    have hconst : (930 : ℝ) / (4 * Real.pi ^ 2) ≤ 24 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [hpi2])
    exact (sub_le_sub_right hmul _).trans (hsimp.le.trans hconst)

/-- Small-$\varrho$ ($\varrho \to 0^+$, large relative distance $D / L \to \infty$) asymptotic
expansion of the broadside threshold:
$\lim_{\varrho \to 0^+} \left(\tau(\varrho) - \frac{3\sqrt{15}}{2\pi \varrho}\right) = 0$. -/
theorem tendsto_broadsideThreshold_sub_small_rho :
    Filter.Tendsto (fun ϱ : ℝ ↦ broadsideThreshold ϱ - 3 * Real.sqrt 15 / (2 * Real.pi * ϱ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hs15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  refine tendsto_zero_nhdsWithin_Ioi_of_abs_le_mul
    (C := 48 * Real.pi / (3 * Real.sqrt 15)) (δ := 1 / 2) (by positivity) (by norm_num) ?_
  intro ϱ hϱ hsmall
  set B : ℝ := 3 * Real.sqrt 15 / (2 * Real.pi * ϱ)
  have hB_pos : 0 < B := by positivity
  have hτ_pos : 0 < broadsideThreshold ϱ := broadsideThreshold_pos hϱ
  have hB_sq : B ^ 2 = 135 / (4 * Real.pi ^ 2 * ϱ ^ 2) := by
    dsimp [B]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hbds := broadsideThreshold_sq_sub_small_rho_bounds hϱ hsmall
  have habs_sq : |broadsideThreshold ϱ ^ 2 - B ^ 2| ≤ 24 := by
    rw [hB_sq, abs_le]; exact ⟨by linarith [hbds.1], hbds.2⟩
  have hrat : broadsideThreshold ϱ - B =
      (broadsideThreshold ϱ ^ 2 - B ^ 2) / (broadsideThreshold ϱ + B) := by
    field_simp [(add_pos hτ_pos hB_pos).ne']; ring
  rw [hrat, abs_div, abs_of_pos (add_pos hτ_pos hB_pos)]
  calc |broadsideThreshold ϱ ^ 2 - B ^ 2| / (broadsideThreshold ϱ + B)
      ≤ 24 / B := (div_le_div_of_nonneg_right habs_sq (add_pos hτ_pos hB_pos).le).trans
          (div_le_div_of_nonneg_left (by norm_num) hB_pos (by linarith))
    _ = (48 * Real.pi / (3 * Real.sqrt 15)) * ϱ := by
          dsimp [B]; field_simp [hpi_pos.ne', hs15_pos.ne', hϱ.ne']; ring

/-- Divergence of the broadside threshold $\tau(\varrho) \to +\infty$ as $\varrho \to 0^+$. -/
theorem tendsto_broadsideThreshold_small_rho_atTop :
    Filter.Tendsto broadsideThreshold (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine tendsto_atTop_nhdsWithin_Ioi_of_div_le (c := 4 / Real.pi) (δ := 1 / 2)
    (by positivity) (by norm_num) ?_
  intro ϱ hϱ hsmall
  have hsq := broadsideThreshold_sq_gt_of_le_half hϱ hsmall
  have h16 : (4 / Real.pi / ϱ) ^ 2 ≤ (378 / 5 : ℝ) / (4 * Real.pi ^ 2 * ϱ ^ 2) := by
    rw [div_pow, div_pow]
    have hid : (4 : ℝ) ^ 2 / Real.pi ^ 2 / ϱ ^ 2 = 64 / (4 * Real.pi ^ 2 * ϱ ^ 2) := by
      field_simp [hpi_pos.ne', hϱ.ne']; ring
    rw [hid]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (sq_le_sq₀ (by positivity) (broadsideThreshold_pos hϱ).le).mp (h16.trans hsq.le)

/-- Array Fraunhofer distance $D_{\mathrm{Fraun}} = 8 L^2 / \lambda$ for an array of half-length
$L$ (total aperture $2L$) and wavelength $\lambda$. -/
noncomputable def fraunhoferDistance (L lam : ℝ) : ℝ := 8 * L ^ 2 / lam

theorem fraunhoferDistance_def (L lam : ℝ) : fraunhoferDistance L lam = 8 * L ^ 2 / lam := rfl

@[simp] theorem fraunhoferDistance_zero_left (lam : ℝ) : fraunhoferDistance 0 lam = 0 := by
  simp [fraunhoferDistance_def]

@[simp] theorem fraunhoferDistance_zero_right (L : ℝ) : fraunhoferDistance L 0 = 0 := by
  simp [fraunhoferDistance_def]

/-- Strict positivity of the Fraunhofer distance for $L > 0$ and $\lambda > 0$. -/
theorem fraunhoferDistance_pos {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam) :
    0 < fraunhoferDistance L lam := by
  rw [fraunhoferDistance_def]; positivity

/-- Asymptotic maximum broadside beamfocusing distance
$D_{\max} \approx \frac{2\pi L^2}{3\lambda\sqrt{15}}$ for large $D / L$. -/
noncomputable def broadsideMaxDistApprox (L lam : ℝ) : ℝ :=
  2 * Real.pi * L ^ 2 / (3 * lam * Real.sqrt 15)

theorem broadsideMaxDistApprox_def (L lam : ℝ) :
    broadsideMaxDistApprox L lam = 2 * Real.pi * L ^ 2 / (3 * lam * Real.sqrt 15) := rfl

@[simp] theorem broadsideMaxDistApprox_zero_left (lam : ℝ) :
    broadsideMaxDistApprox 0 lam = 0 := by simp [broadsideMaxDistApprox_def]

@[simp] theorem broadsideMaxDistApprox_zero_right (L : ℝ) :
    broadsideMaxDistApprox L 0 = 0 := by simp [broadsideMaxDistApprox_def]

/-- Strict positivity of `broadsideMaxDistApprox` for $L > 0$ and $\lambda > 0$. -/
theorem broadsideMaxDistApprox_pos {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam) :
    0 < broadsideMaxDistApprox L lam := by
  rw [broadsideMaxDistApprox_def]; have := Real.pi_pos; positivity

/-- Exact proportionality between the asymptotic maximum broadside beamfocusing distance and the
Fraunhofer distance:
$D_{\max} = \frac{\pi}{12\sqrt{15}} D_{\mathrm{Fraun}}$. -/
theorem broadsideMaxDistApprox_eq_fraunhofer (L lam : ℝ) :
    broadsideMaxDistApprox L lam = (Real.pi / (12 * Real.sqrt 15)) * fraunhoferDistance L lam := by
  by_cases hlam : lam = 0
  · simp [hlam]
  · rw [broadsideMaxDistApprox_def, fraunhoferDistance_def]
    have hs15 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hlam, hs15]; ring

/-- Algebraic inversion of the small-$\varrho$ broadside threshold approximation:
$\frac{3\sqrt{15}}{2\pi (L / D)} = \frac{L}{\lambda} \iff D = \frac{2\pi L^2}{3\lambda\sqrt{15}}$
for $L, D, \lambda > 0$. -/
theorem broadsideSmallRhoApprox_eq_iff_maxDist {L D lam : ℝ}
    (hL : 0 < L) (hD : 0 < D) (hlam : 0 < lam) :
    3 * Real.sqrt 15 / (2 * Real.pi * (L / D)) = L / lam ↔
      D = broadsideMaxDistApprox L lam := by
  rw [broadsideMaxDistApprox_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  rw [show 3 * Real.sqrt 15 / (2 * Real.pi * (L / D)) =
      (3 * Real.sqrt 15 * D) / (2 * Real.pi * L) by field_simp [hL.ne', hD.ne', hpi.ne'],
    div_eq_div_iff (by positivity) hlam.ne']
  constructor
  · intro h
    rw [eq_div_iff (by positivity)]
    linarith [show (3 * Real.sqrt 15 * D) * lam = D * (3 * lam * Real.sqrt 15) by ring,
      show L * (2 * Real.pi * L) = 2 * Real.pi * L ^ 2 by ring]
  · intro h
    have h' : D * (3 * lam * Real.sqrt 15) = 2 * Real.pi * L ^ 2 :=
      (eq_div_iff (by positivity)).mp h
    linarith [show (3 * Real.sqrt 15 * D) * lam = D * (3 * lam * Real.sqrt 15) by ring,
      show L * (2 * Real.pi * L) = 2 * Real.pi * L ^ 2 by ring]

/-- Strict inequality form of the small-$\varrho$ maximum distance criterion:
$\frac{3\sqrt{15}}{2\pi (L / D)} < \frac{L}{\lambda} \iff D < D_{\max}$ for $L, D, \lambda > 0$. -/
theorem broadsideSmallRhoApprox_lt_iff_lt_maxDist {L D lam : ℝ}
    (hL : 0 < L) (hD : 0 < D) (hlam : 0 < lam) :
    3 * Real.sqrt 15 / (2 * Real.pi * (L / D)) < L / lam ↔
      D < broadsideMaxDistApprox L lam := by
  rw [broadsideMaxDistApprox_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  rw [show 3 * Real.sqrt 15 / (2 * Real.pi * (L / D)) =
      (3 * Real.sqrt 15 * D) / (2 * Real.pi * L) by field_simp [hL.ne', hD.ne', hpi.ne'],
    div_lt_div_iff₀ (by positivity) hlam, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;>
    linarith [show (3 * Real.sqrt 15 * D) * lam = D * (3 * lam * Real.sqrt 15) by ring,
      show L * (2 * Real.pi * L) = 2 * Real.pi * L ^ 2 by ring]

/-! ### Large-$\varrho$ ($\varrho \to +\infty$) Repaired Expansion and Minimum Distance -/

private lemma pi_sq_sub_eight_pos : 0 < Real.pi ^ 2 - 8 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

private noncomputable def largeRhoP (x u : ℝ) : ℝ :=
  7 * (1 + x ^ 2) ^ 2 * u ^ 2 + 3 * x * (5 * x ^ 2 + 3) * u + 2 * x ^ 2

private noncomputable def largeRhoQ (x u : ℝ) : ℝ :=
  4 * (1 + x ^ 2) * ((1 + x ^ 2) * u ^ 2 + x * u - 2)

private lemma largeRhoQ_lb {x u : ℝ} (hx0 : 0 < x) (hu : 1445 / 1000 ≤ u) :
    1 / 3 ≤ largeRhoQ x u := by
  have hu2 : (1445 / 1000 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
  have hxu : 0 ≤ x * u := mul_nonneg hx0.le (by linarith)
  have h1u2 : u ^ 2 ≤ (1 + x ^ 2) * u ^ 2 := by
    have := mul_nonneg (sq_nonneg x) (sq_nonneg u); linarith
  have h1 : (1445 / 1000 : ℝ) ^ 2 - 2 ≤ (1 + x ^ 2) * u ^ 2 + x * u - 2 := by linarith
  have h2 : (1 : ℝ) ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  rw [largeRhoQ]
  calc (1 / 3 : ℝ) ≤ 4 * 1 * ((1445 / 1000 : ℝ) ^ 2 - 2) := by norm_num
    _ ≤ 4 * (1 + x ^ 2) * ((1 + x ^ 2) * u ^ 2 + x * u - 2) :=
        mul_le_mul (by linarith) h1 (by norm_num) (by positivity)

private lemma broadsideThreshold_sq_eq_largeRho {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hQ : 0 < largeRhoQ ϱ⁻¹ (Real.arctan ϱ)) :
    broadsideThreshold ϱ ^ 2 =
      largeRhoP ϱ⁻¹ (Real.arctan ϱ) /
        (4 * Real.pi ^ 2 * (ϱ⁻¹) ^ 2 * largeRhoQ ϱ⁻¹ (Real.arctan ϱ)) := by
  have hden_pos : 0 < 4 * (1 + ϱ ^ 2) *
      (broadsidePhi2 ϱ ^ 2 * (1 + ϱ ^ 2) + broadsidePhi2 ϱ - 2) :=
    mul_pos (by positivity) (broadsideDenom_pos hϱ)
  have hnum_nn : 0 ≤ 7 * (1 + ϱ ^ 2) ^ 2 * broadsidePhi2 ϱ ^ 2 +
      3 * (5 + 3 * ϱ ^ 2) * broadsidePhi2 ϱ + 2 := by
    have := broadsidePhi2_pos hϱ; positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrhs_pos : 0 < 4 * Real.pi ^ 2 * (ϱ⁻¹) ^ 2 * largeRhoQ ϱ⁻¹ (Real.arctan ϱ) := by
    positivity
  rw [broadsideThreshold_def, mul_pow, Real.sq_sqrt (div_nonneg hnum_nn hden_pos.le),
    div_pow, ← mul_div_mul_comm, div_eq_div_iff (by positivity) hrhs_pos.ne']
  rw [broadsidePhi2_def, largeRhoP, largeRhoQ, inv_eq_one_div]
  field_simp [hϱ.ne']
  ring

private lemma pi_approx_sq_bounds {p : ℝ} (hp1 : 314 / 100 < p) (hp2 : p < 315 / 100) :
    985 / 100 < p ^ 2 ∧ p ^ 2 < 10 := by
  have hp_pos : 0 < p := by linarith
  have hp_sq1 : (314 / 100 : ℝ) ^ 2 < p ^ 2 :=
    pow_lt_pow_left₀ hp1 (by norm_num) (by decide : 2 ≠ 0)
  have hp_sq2 : p ^ 2 < (315 / 100 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hp2 hp_pos.le (by decide : 2 ≠ 0)
  exact ⟨by linarith, by linarith⟩

private lemma unit_pow_px_bounds {x p : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp1 : 314 / 100 < p) (hp2 : p < 315 / 100) :
    (0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1) ∧ (0 ≤ x ^ 4 ∧ x ^ 4 ≤ 1) ∧
      (0 ≤ p * x ∧ p * x ≤ 315 / 100) ∧ (0 ≤ p * x ^ 3 ∧ p * x ^ 3 ≤ 315 / 100) ∧
      (1 + x ^ 2) ^ 2 ≤ 4 := by
  have hp_pos : 0 < p := by linarith
  have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 :=
    ⟨sq_nonneg x, by simpa using pow_le_pow_left₀ hx0.le hx1 2⟩
  have hx3 : 0 ≤ x ^ 3 ∧ x ^ 3 ≤ 1 :=
    ⟨by positivity, by simpa using pow_le_pow_left₀ hx0.le hx1 3⟩
  have hx4 : 0 ≤ x ^ 4 ∧ x ^ 4 ≤ 1 :=
    ⟨by positivity, by simpa using pow_le_pow_left₀ hx0.le hx1 4⟩
  have h1x2 : (1 + x ^ 2) ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (by positivity) (by linarith [hx2.2] : 1 + x ^ 2 ≤ 2) 2).trans
      (by norm_num)
  exact ⟨hx2, hx4,
    ⟨by positivity, (mul_le_mul hp2.le hx1 hx0.le (by norm_num)).trans_eq (mul_one _)⟩,
    ⟨by positivity, (mul_le_mul hp2.le hx3.2 hx3.1 (by norm_num)).trans_eq (mul_one _)⟩,
    h1x2⟩

private lemma large_rho_dP_bound {x p du : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp1 : 314 / 100 < p) (hp2 : p < 315 / 100) (hdu0 : 0 ≤ du) (hdu : du ≤ x ^ 2) :
    |largeRhoP x (p / 2 - x + du) - (7 * p ^ 2 / 4 - (5 * p / 2) * x)| ≤ 320 * x ^ 2 := by
  have hid : largeRhoP x (p / 2 - x + du) - (7 * p ^ 2 / 4 - (5 * p / 2) * x) =
      (7 * p ^ 2 / 2 - (13 * p / 2) * x + (7 * p ^ 2 / 4 - 1) * x ^ 2 -
        7 * p * x ^ 3 + 7 * x ^ 4) * x ^ 2 +
      du * (7 * (1 + x ^ 2) ^ 2 * (p - 2 * x + du) + 3 * x * (5 * x ^ 2 + 3)) := by
    rw [largeRhoP]; ring
  have hp_sq := pi_approx_sq_bounds hp1 hp2
  rcases unit_pow_px_bounds hx0 hx1 hp1 hp2 with ⟨hx2, hx4, hpx, hpx3, h1x2⟩
  have hp2x2 : 0 ≤ (7 * p ^ 2 / 4 - 1) * x ^ 2 ∧ (7 * p ^ 2 / 4 - 1) * x ^ 2 ≤ 17 :=
    ⟨mul_nonneg (by linarith [hp_sq.1]) hx2.1,
     (mul_le_mul (by linarith [hp_sq.2] : 7 * p ^ 2 / 4 - 1 ≤ 17)
       hx2.2 hx2.1 (by norm_num)).trans_eq (mul_one 17)⟩
  have hc1 : |7 * p ^ 2 / 2 - (13 * p / 2) * x + (7 * p ^ 2 / 4 - 1) * x ^ 2 -
      7 * p * x ^ 3 + 7 * x ^ 4| ≤ 145 := by
    rw [abs_le]; constructor <;>
      linarith [hp_sq.1, hp_sq.2, hpx.1, hpx.2, hp2x2.1, hp2x2.2, hpx3.1, hpx3.2, hx4.1, hx4.2]
  have hdu1 : du ≤ 1 := hdu.trans hx2.2
  have hpm : 0 ≤ p - 2 * x + du ∧ p - 2 * x + du ≤ 415 / 100 := ⟨by linarith, by linarith⟩
  have hc2_nn : 0 ≤ 7 * (1 + x ^ 2) ^ 2 * (p - 2 * x + du) + 3 * x * (5 * x ^ 2 + 3) := by
    have := hpm.1; positivity
  have hc2_ub : 7 * (1 + x ^ 2) ^ 2 * (p - 2 * x + du) + 3 * x * (5 * x ^ 2 + 3) ≤ 175 := by
    have ht1 : 7 * (1 + x ^ 2) ^ 2 * (p - 2 * x + du) ≤ 28 * (415 / 100) :=
      mul_le_mul (by linarith) hpm.2 hpm.1 (by norm_num)
    have ht2 : 3 * x * (5 * x ^ 2 + 3) ≤ (3 * 1) * 8 :=
      mul_le_mul (by linarith) (by linarith [hx2.2]) (by positivity) (by norm_num)
    linarith
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hx2.1, abs_of_nonneg (mul_nonneg hdu0 hc2_nn)]
  linarith [mul_le_mul_of_nonneg_right hc1 hx2.1, mul_le_mul hdu hc2_ub hc2_nn hx2.1]

private lemma large_rho_dQ_bound {x p du : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp1 : 314 / 100 < p) (hp2 : p < 315 / 100) (hdu0 : 0 ≤ du) (hdu : du ≤ x ^ 2) :
    |largeRhoQ x (p / 2 - x + du) - ((p ^ 2 - 8) - 2 * p * x)| ≤ 180 * x ^ 2 := by
  have hid : largeRhoQ x (p / 2 - x + du) - ((p ^ 2 - 8) - 2 * p * x) =
      ((2 * p ^ 2 - 8) - 6 * p * x + (p ^ 2 + 4) * x ^ 2 - 4 * p * x ^ 3 + 4 * x ^ 4) * x ^ 2 +
      du * (4 * (1 + x ^ 2) ^ 2 * (p - 2 * x + du) + 4 * x * (1 + x ^ 2)) := by
    rw [largeRhoQ]; ring
  have hp_sq := pi_approx_sq_bounds hp1 hp2
  rcases unit_pow_px_bounds hx0 hx1 hp1 hp2 with ⟨hx2, hx4, hpx, hpx3, h1x2⟩
  have hp2x2 : 0 ≤ (p ^ 2 + 4) * x ^ 2 ∧ (p ^ 2 + 4) * x ^ 2 ≤ 14 :=
    ⟨mul_nonneg (by linarith [hp_sq.1]) hx2.1,
     (mul_le_mul (by linarith [hp_sq.2] : p ^ 2 + 4 ≤ 14)
       hx2.2 hx2.1 (by norm_num)).trans_eq (mul_one 14)⟩
  have hc1 : |(2 * p ^ 2 - 8) - 6 * p * x + (p ^ 2 + 4) * x ^ 2 -
      4 * p * x ^ 3 + 4 * x ^ 4| ≤ 90 := by
    rw [abs_le]; constructor <;>
      linarith [hp_sq.1, hp_sq.2, hpx.1, hpx.2, hp2x2.1, hp2x2.2, hpx3.1, hpx3.2, hx4.1, hx4.2]
  have hdu1 : du ≤ 1 := hdu.trans hx2.2
  have hpm : 0 ≤ p - 2 * x + du ∧ p - 2 * x + du ≤ 415 / 100 := ⟨by linarith, by linarith⟩
  have hc2_nn : 0 ≤ 4 * (1 + x ^ 2) ^ 2 * (p - 2 * x + du) + 4 * x * (1 + x ^ 2) := by
    have := hpm.1; positivity
  have hc2_ub : 4 * (1 + x ^ 2) ^ 2 * (p - 2 * x + du) + 4 * x * (1 + x ^ 2) ≤ 90 := by
    have ht1 : 4 * (1 + x ^ 2) ^ 2 * (p - 2 * x + du) ≤ 16 * (415 / 100) :=
      mul_le_mul (by linarith) hpm.2 hpm.1 (by norm_num)
    have ht2 : 4 * x * (1 + x ^ 2) ≤ 4 * 2 :=
      mul_le_mul (by linarith) (by linarith [hx2.2]) (by positivity) (by norm_num)
    linarith
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hx2.1, abs_of_nonneg (mul_nonneg hdu0 hc2_nn)]
  linarith [mul_le_mul_of_nonneg_right hc1 hx2.1, mul_le_mul hdu hc2_ub hc2_nn hx2.1]

private lemma large_rho_N_bound {x p P Q : ℝ} (hx0 : 0 < x) (hx8 : x ≤ 1 / 8)
    (hp1 : 314 / 100 < p) (hp2 : p < 315 / 100)
    (hdP : |P - (7 * p ^ 2 / 4 - (5 * p / 2) * x)| ≤ 320 * x ^ 2)
    (hdQ : |Q - ((p ^ 2 - 8) - 2 * p * x)| ≤ 180 * x ^ 2) :
    |196 * (p ^ 2 - 8) ^ 3 * P -
      7 * (7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x) ^ 2 * Q| ≤ 80000000 * x ^ 2 := by
  have hid : 196 * (p ^ 2 - 8) ^ 3 * P -
      7 * (7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x) ^ 2 * Q =
    (28 * (p ^ 2 + 20) * (p ^ 2 - 8) * (13 * p ^ 2 - 20) +
      56 * p * (p ^ 2 + 20) ^ 2 * x) * x ^ 2 +
    (196 * (p ^ 2 - 8) ^ 3 * (P - (7 * p ^ 2 / 4 - (5 * p / 2) * x)) +
      (-(7 * (7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x) ^ 2 *
        (Q - ((p ^ 2 - 8) - 2 * p * x))))) := by ring
  have hp_pos : 0 < p := by linarith
  have hp_sq := pi_approx_sq_bounds hp1 hp2
  have hp8 : 0 < p ^ 2 - 8 ∧ p ^ 2 - 8 < 2 := ⟨by linarith, by linarith⟩
  have hp20 : 0 < p ^ 2 + 20 ∧ p ^ 2 + 20 < 30 := ⟨by linarith, by linarith⟩
  have hp13 : 0 < 13 * p ^ 2 - 20 ∧ 13 * p ^ 2 - 20 < 110 := ⟨by linarith, by linarith⟩
  have ht1 : 0 < 28 * (p ^ 2 + 20) * (p ^ 2 - 8) * (13 * p ^ 2 - 20) ∧
      28 * (p ^ 2 + 20) * (p ^ 2 - 8) * (13 * p ^ 2 - 20) ≤ 200000 := by
    have ha : 28 * (p ^ 2 + 20) * (p ^ 2 - 8) ≤ (28 * 30) * 2 :=
      mul_le_mul (by linarith [hp20.2]) hp8.2.le hp8.1.le (by norm_num)
    have hb : 28 * (p ^ 2 + 20) * (p ^ 2 - 8) * (13 * p ^ 2 - 20) ≤ ((28 * 30) * 2) * 110 :=
      mul_le_mul ha hp13.2.le hp13.1.le (by norm_num)
    exact ⟨by have := hp20.1; have := hp8.1; have := hp13.1; positivity, by linarith⟩
  have ht2 : 0 ≤ 56 * p * (p ^ 2 + 20) ^ 2 * x ∧
      56 * p * (p ^ 2 + 20) ^ 2 * x ≤ 200000 := by
    have ha : (p ^ 2 + 20) ^ 2 ≤ 900 :=
      (pow_le_pow_left₀ hp20.1.le hp20.2.le 2).trans (by norm_num)
    have hb : 56 * p * (p ^ 2 + 20) ^ 2 ≤ (56 * (315 / 100)) * 900 :=
      mul_le_mul (by linarith) ha (sq_nonneg _) (by norm_num)
    have hc : 56 * p * (p ^ 2 + 20) ^ 2 * x ≤ ((56 * (315 / 100)) * 900) * (1 / 8) :=
      mul_le_mul hb hx8 hx0.le (by norm_num)
    exact ⟨by positivity, by linarith⟩
  have hlin_ub : |28 * (p ^ 2 + 20) * (p ^ 2 - 8) * (13 * p ^ 2 - 20) +
      56 * p * (p ^ 2 + 20) ^ 2 * x| ≤ 400000 := by
    rw [abs_le]; constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2]
  have hp3_ub : 196 * (p ^ 2 - 8) ^ 3 ≤ 1600 := by
    have hc : (p ^ 2 - 8) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hp8.1.le hp8.2.le 3
    linarith
  have hS_ub : 0 < 7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x ∧
      7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x ≤ 60 := by
    have ha : 7 * p * (p ^ 2 - 8) ≤ (7 * (315 / 100)) * 2 :=
      mul_le_mul (by linarith) hp8.2.le hp8.1.le (by norm_num)
    have hb : 2 * (p ^ 2 + 20) * x ≤ (2 * 30) * (1 / 8) :=
      mul_le_mul (by linarith [hp20.2]) hx8 hx0.le (by norm_num)
    exact ⟨by have := hp8.1; have := hp20.1; positivity, by linarith⟩
  have hS2_ub : 7 * (7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x) ^ 2 ≤ 25200 := by
    have hsq : (7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x) ^ 2 ≤ 60 ^ 2 :=
      pow_le_pow_left₀ hS_ub.1.le hS_ub.2 2
    linarith
  have hA_nn : 0 ≤ 196 * (p ^ 2 - 8) ^ 3 := by have := hp8.1; positivity
  have hB_nn : 0 ≤ 7 * (7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x) ^ 2 := by positivity
  rw [hid]
  calc |(28 * (p ^ 2 + 20) * (p ^ 2 - 8) * (13 * p ^ 2 - 20) +
          56 * p * (p ^ 2 + 20) ^ 2 * x) * x ^ 2 +
        (196 * (p ^ 2 - 8) ^ 3 * (P - (7 * p ^ 2 / 4 - (5 * p / 2) * x)) +
          (-(7 * (7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x) ^ 2 *
            (Q - ((p ^ 2 - 8) - 2 * p * x)))))|
      ≤ |28 * (p ^ 2 + 20) * (p ^ 2 - 8) * (13 * p ^ 2 - 20) +
          56 * p * (p ^ 2 + 20) ^ 2 * x| * x ^ 2 +
        (196 * (p ^ 2 - 8) ^ 3 * |P - (7 * p ^ 2 / 4 - (5 * p / 2) * x)| +
          7 * (7 * p * (p ^ 2 - 8) + 2 * (p ^ 2 + 20) * x) ^ 2 *
            |Q - ((p ^ 2 - 8) - 2 * p * x)|) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
        · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg hA_nn]
          · rw [abs_neg, abs_mul, abs_of_nonneg hB_nn]
    _ ≤ 400000 * x ^ 2 + (1600 * (320 * x ^ 2) + 25200 * (180 * x ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right hlin_ub (sq_nonneg x))
          (add_le_add (mul_le_mul hp3_ub hdP (abs_nonneg _) (by norm_num))
            (mul_le_mul hS2_ub hdQ (abs_nonneg _) (by norm_num)))
    _ ≤ 80000000 * x ^ 2 := by linarith [sq_nonneg x]

private lemma large_rho_den_lb {x p Q : ℝ} (hp1 : 314 / 100 < p) (hQ : 1 / 3 ≤ Q) :
    2000 * x ^ 2 ≤ 784 * p ^ 2 * (p ^ 2 - 8) ^ 3 * x ^ 2 * Q := by
  have hp_sq : (314 / 100 : ℝ) ^ 2 < p ^ 2 :=
    pow_lt_pow_left₀ hp1 (by norm_num) (by decide : 2 ≠ 0)
  have hp2_9 : (9 : ℝ) ≤ p ^ 2 := by linarith
  have hp8_lb : (185 / 100 : ℝ) ≤ p ^ 2 - 8 := by linarith
  have hp8_cube : (185 / 100 : ℝ) ^ 3 ≤ (p ^ 2 - 8) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hp8_lb 3
  have hp8_5 : (5 : ℝ) ≤ (p ^ 2 - 8) ^ 3 := by linarith
  have h1 : (784 * 9 : ℝ) * 5 ≤ (784 * p ^ 2) * (p ^ 2 - 8) ^ 3 :=
    mul_le_mul (by linarith) hp8_5 (by norm_num) (by positivity)
  have hprod : (2000 : ℝ) ≤ 784 * p ^ 2 * (p ^ 2 - 8) ^ 3 * Q := by
    have hq := mul_le_mul h1 hQ (by norm_num) (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg x)
  linarith [show 784 * p ^ 2 * (p ^ 2 - 8) ^ 3 * Q * x ^ 2 =
    784 * p ^ 2 * (p ^ 2 - 8) ^ 3 * x ^ 2 * Q by ring]

/-- Uniform boundedness of $\tau(\varrho)^2 - L_{\mathrm{lin}}(\varrho)^2$ for $\varrho \ge 8$,
where $L_{\mathrm{lin}}(\varrho) = \frac{1}{4}\sqrt{\frac{7}{\pi^2 - 8}}
\left(\varrho + \frac{2(\pi^2 + 20)}{7\pi(\pi^2 - 8)}\right)$. -/
private lemma broadsideThreshold_sq_sub_large_rho_abs_le {ϱ : ℝ} (hge8 : 8 ≤ ϱ) :
    |broadsideThreshold ϱ ^ 2 -
      ((1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        (ϱ + 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8)))) ^ 2| ≤ 40000 := by
  have hϱ : 0 < ϱ := by linarith
  have hx_pos : 0 < ϱ⁻¹ := inv_pos.mpr hϱ
  have hx_le8 : ϱ⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hge8
  have hx_le1 : ϱ⁻¹ ≤ 1 := by linarith
  have hp_gt : (314 / 100 : ℝ) < Real.pi :=
    (show (314 / 100 : ℝ) = 3.14 by norm_num).trans_lt Real.pi_gt_d2
  have hp_lt : Real.pi < 315 / 100 :=
    Real.pi_lt_d2.trans_eq (show (3.15 : ℝ) = 315 / 100 by norm_num)
  have hp_pos : 0 < Real.pi := Real.pi_pos
  have hp2_pos : 0 < Real.pi ^ 2 - 8 := pi_sq_sub_eight_pos
  have hu_eq : Real.arctan ϱ = Real.pi / 2 - Real.arctan ϱ⁻¹ := by
    linarith [Real.arctan_inv_of_pos hϱ]
  have hdu_nn : 0 ≤ ϱ⁻¹ - Real.arctan ϱ⁻¹ := sub_nonneg.mpr (Real.arctan_lt_self hx_pos).le
  have hdu_le_sq : ϱ⁻¹ - Real.arctan ϱ⁻¹ ≤ (ϱ⁻¹) ^ 2 := by
    have hphi := (broadsidePhi2_taylor_bounds hx_pos).1
    rw [broadsidePhi2_def, le_div_iff₀ hx_pos] at hphi
    have hcube : (ϱ⁻¹) ^ 3 ≤ (ϱ⁻¹) ^ 2 * 1 := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hx_le1 (sq_nonneg ϱ⁻¹)
    linarith [sq_nonneg ϱ⁻¹]
  have hu_decomp : Real.arctan ϱ = Real.pi / 2 - ϱ⁻¹ + (ϱ⁻¹ - Real.arctan ϱ⁻¹) := by
    linarith [hu_eq]
  have hu_lb : 1445 / 1000 ≤ Real.arctan ϱ := by
    have hatan_x : Real.arctan ϱ⁻¹ ≤ 1 / 8 := (Real.arctan_lt_self hx_pos).le.trans hx_le8
    linarith [hu_eq]
  have hQ_lb : 1 / 3 ≤ largeRhoQ ϱ⁻¹ (Real.arctan ϱ) := largeRhoQ_lb hx_pos hu_lb
  have hQ_pos : 0 < largeRhoQ ϱ⁻¹ (Real.arctan ϱ) := lt_of_lt_of_le (by norm_num) hQ_lb
  have htau_sq := broadsideThreshold_sq_eq_largeRho hϱ hQ_pos
  have hL_sq : ((1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
      (ϱ + 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8)))) ^ 2 =
      7 * (7 * Real.pi * (Real.pi ^ 2 - 8) + 2 * (Real.pi ^ 2 + 20) * ϱ⁻¹) ^ 2 /
        (784 * Real.pi ^ 2 * (Real.pi ^ 2 - 8) ^ 3 * (ϱ⁻¹) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) hp2_pos.le)]
    rw [inv_eq_one_div]
    field_simp [hϱ.ne', hp_pos.ne', hp2_pos.ne']
    ring
  have hdP : |largeRhoP ϱ⁻¹ (Real.arctan ϱ) -
      (7 * Real.pi ^ 2 / 4 - (5 * Real.pi / 2) * ϱ⁻¹)| ≤ 320 * (ϱ⁻¹) ^ 2 := by
    rw [hu_decomp]
    exact large_rho_dP_bound hx_pos hx_le1 hp_gt hp_lt hdu_nn hdu_le_sq
  have hdQ : |largeRhoQ ϱ⁻¹ (Real.arctan ϱ) -
      ((Real.pi ^ 2 - 8) - 2 * Real.pi * ϱ⁻¹)| ≤ 180 * (ϱ⁻¹) ^ 2 := by
    rw [hu_decomp]
    exact large_rho_dQ_bound hx_pos hx_le1 hp_gt hp_lt hdu_nn hdu_le_sq
  have hN_ub := large_rho_N_bound hx_pos hx_le8 hp_gt hp_lt hdP hdQ
  have hdiff_eq : broadsideThreshold ϱ ^ 2 -
      ((1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        (ϱ + 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8)))) ^ 2 =
      (196 * (Real.pi ^ 2 - 8) ^ 3 * largeRhoP ϱ⁻¹ (Real.arctan ϱ) -
        7 * (7 * Real.pi * (Real.pi ^ 2 - 8) + 2 * (Real.pi ^ 2 + 20) * ϱ⁻¹) ^ 2 *
          largeRhoQ ϱ⁻¹ (Real.arctan ϱ)) /
      (784 * Real.pi ^ 2 * (Real.pi ^ 2 - 8) ^ 3 * (ϱ⁻¹) ^ 2 *
        largeRhoQ ϱ⁻¹ (Real.arctan ϱ)) := by
    rw [htau_sq, hL_sq]
    field_simp [hp_pos.ne', hp2_pos.ne', hx_pos.ne', hQ_pos.ne']
    ring
  have hden_lb := large_rho_den_lb (x := ϱ⁻¹) hp_gt hQ_lb
  have hdenR_pos : 0 < 784 * Real.pi ^ 2 * (Real.pi ^ 2 - 8) ^ 3 * (ϱ⁻¹) ^ 2 *
      largeRhoQ ϱ⁻¹ (Real.arctan ϱ) := by positivity
  rw [hdiff_eq, abs_div, abs_of_pos hdenR_pos]
  calc |196 * (Real.pi ^ 2 - 8) ^ 3 * largeRhoP ϱ⁻¹ (Real.arctan ϱ) -
        7 * (7 * Real.pi * (Real.pi ^ 2 - 8) + 2 * (Real.pi ^ 2 + 20) * ϱ⁻¹) ^ 2 *
          largeRhoQ ϱ⁻¹ (Real.arctan ϱ)| /
      (784 * Real.pi ^ 2 * (Real.pi ^ 2 - 8) ^ 3 * (ϱ⁻¹) ^ 2 *
        largeRhoQ ϱ⁻¹ (Real.arctan ϱ))
      ≤ (80000000 * (ϱ⁻¹) ^ 2) / (2000 * (ϱ⁻¹) ^ 2) :=
        (div_le_div_of_nonneg_right hN_ub hdenR_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb)
    _ = 40000 := by field_simp [hx_pos.ne']; norm_num

/-- Repaired large-$\varrho$ ($\varrho \to +\infty$, small relative distance $D / L \to 0^+$)
asymptotic expansion of the broadside threshold:
$\lim_{\varrho \to +\infty} \left(\tau(\varrho) - \frac{1}{4}\sqrt{\frac{7}{\pi^2 - 8}}
\left(\varrho + \frac{2(\pi^2 + 20)}{7\pi(\pi^2 - 8)}\right)\right) = 0$. -/
theorem tendsto_broadsideThreshold_sub_large_rho :
    Filter.Tendsto (fun ϱ : ℝ ↦ broadsideThreshold ϱ -
      (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        (ϱ + 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8))))
      Filter.atTop (nhds 0) := by
  have hp2 : 0 < Real.pi ^ 2 - 8 := pi_sq_sub_eight_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  set s : ℝ := (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  refine tendsto_zero_atTop_of_abs_le_div (C := 40000 / s) (B := 8) (by norm_num) ?_
  intro ϱ hge8
  have hϱ : 0 < ϱ := by linarith
  set L_lin : ℝ := s * (ϱ + 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8)))
  have hc_pos : 0 < 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8)) := by positivity
  have hL_lb : s * ϱ ≤ L_lin := by dsimp [L_lin]; nlinarith
  have hL_pos : 0 < L_lin := lt_of_lt_of_le (mul_pos hs_pos hϱ) hL_lb
  have hτ_pos : 0 < broadsideThreshold ϱ := broadsideThreshold_pos hϱ
  have hrat : broadsideThreshold ϱ - L_lin =
      (broadsideThreshold ϱ ^ 2 - L_lin ^ 2) / (broadsideThreshold ϱ + L_lin) := by
    field_simp [(add_pos hτ_pos hL_pos).ne']; ring
  have habs_sq : |broadsideThreshold ϱ ^ 2 - L_lin ^ 2| ≤ 40000 :=
    broadsideThreshold_sq_sub_large_rho_abs_le hge8
  rw [hrat, abs_div, abs_of_pos (add_pos hτ_pos hL_pos)]
  calc |broadsideThreshold ϱ ^ 2 - L_lin ^ 2| / (broadsideThreshold ϱ + L_lin)
      ≤ 40000 / (s * ϱ) :=
        (div_le_div_of_nonneg_right habs_sq (add_pos hτ_pos hL_pos).le).trans
          (div_le_div_of_nonneg_left (by norm_num) (mul_pos hs_pos hϱ) (by linarith))
    _ = (40000 / s) / ϱ := by rw [div_div]

/-- Divergence of the broadside threshold $\tau(\varrho) \to +\infty$ as $\varrho \to +\infty$. -/
theorem tendsto_broadsideThreshold_atTop :
    Filter.Tendsto broadsideThreshold Filter.atTop Filter.atTop := by
  have hp2 : 0 < Real.pi ^ 2 - 8 := pi_sq_sub_eight_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  set s : ℝ := (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  refine tendsto_atTop_of_linear_le (a := s) (b := -1) (B := max 8 (40000 / s)) hs_pos ?_
  intro ϱ hϱ_max
  have hge8 : 8 ≤ ϱ := (le_max_left _ _).trans hϱ_max
  have hgeC : 40000 / s ≤ ϱ := (le_max_right _ _).trans hϱ_max
  have hϱ_pos : 0 < ϱ := by linarith
  set L_lin : ℝ := s * (ϱ + 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8)))
  have hc_pos : 0 < 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8)) := by positivity
  have hL_lb : s * ϱ ≤ L_lin := by dsimp [L_lin]; nlinarith
  have hL_pos : 0 < L_lin := lt_of_lt_of_le (mul_pos hs_pos hϱ_pos) hL_lb
  have hτ_pos : 0 < broadsideThreshold ϱ := broadsideThreshold_pos hϱ_pos
  have hsum_pos : 0 < broadsideThreshold ϱ + L_lin := add_pos hτ_pos hL_pos
  have habs_sq : |broadsideThreshold ϱ ^ 2 - L_lin ^ 2| ≤ 40000 :=
    broadsideThreshold_sq_sub_large_rho_abs_le hge8
  have hrat : broadsideThreshold ϱ - L_lin =
      (broadsideThreshold ϱ ^ 2 - L_lin ^ 2) / (broadsideThreshold ϱ + L_lin) := by
    field_simp [hsum_pos.ne']; ring
  have hdiff_ge : -1 ≤ broadsideThreshold ϱ - L_lin := by
    have hle1 : |broadsideThreshold ϱ - L_lin| ≤ 1 := by
      rw [hrat, abs_div, abs_of_pos hsum_pos]
      calc |broadsideThreshold ϱ ^ 2 - L_lin ^ 2| / (broadsideThreshold ϱ + L_lin)
          ≤ 40000 / (s * ϱ) :=
            (div_le_div_of_nonneg_right habs_sq hsum_pos.le).trans
              (div_le_div_of_nonneg_left (by norm_num) (mul_pos hs_pos hϱ_pos) (by linarith))
        _ ≤ 1 := (div_le_one (mul_pos hs_pos hϱ_pos)).mpr
            (by linarith [(div_le_iff₀ hs_pos).mp hgeC])
    linarith [(abs_le.mp hle1).1]
  linarith

/-- Repaired asymptotic minimum broadside beamfocusing distance
$D_{\min} \approx L \left(\frac{4L}{\lambda}\sqrt{\frac{\pi^2 - 8}{7}} -
\frac{2(\pi^2 + 20)}{7\pi(\pi^2 - 8)}\right)^{-1}$ for small $D / L$. -/
noncomputable def broadsideMinDistApprox (L lam : ℝ) : ℝ :=
  L * ((4 * L / lam) * Real.sqrt ((Real.pi ^ 2 - 8) / 7) -
    2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8)))⁻¹

theorem broadsideMinDistApprox_def (L lam : ℝ) :
    broadsideMinDistApprox L lam =
      L * ((4 * L / lam) * Real.sqrt ((Real.pi ^ 2 - 8) / 7) -
        2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8)))⁻¹ := rfl

@[simp] theorem broadsideMinDistApprox_zero_left (lam : ℝ) :
    broadsideMinDistApprox 0 lam = 0 := by simp [broadsideMinDistApprox_def]

private lemma sqrt_seven_div_mul_sqrt_inv :
    Real.sqrt (7 / (Real.pi ^ 2 - 8)) * Real.sqrt ((Real.pi ^ 2 - 8) / 7) = 1 := by
  have hp2 : 0 < Real.pi ^ 2 - 8 := pi_sq_sub_eight_pos
  rw [← Real.sqrt_mul (by positivity),
    show (7 / (Real.pi ^ 2 - 8)) * ((Real.pi ^ 2 - 8) / 7) = 1 by field_simp [hp2.ne'],
    Real.sqrt_one]

/-- Algebraic inversion of the repaired large-$\varrho$ broadside threshold approximation:
when the denominator of `broadsideMinDistApprox L lam` is positive, equality in the linear
threshold approximation holds iff $D = D_{\min}$. -/
theorem broadsideLargeRhoApprox_eq_iff_minDist {L D lam : ℝ} (hD : 0 < D)
    (hden : 0 < (4 * L / lam) * Real.sqrt ((Real.pi ^ 2 - 8) / 7) -
      2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8))) :
    (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        (L / D + 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8))) = L / lam ↔
      D = broadsideMinDistApprox L lam := by
  set s1 : ℝ := Real.sqrt (7 / (Real.pi ^ 2 - 8))
  set s2 : ℝ := Real.sqrt ((Real.pi ^ 2 - 8) / 7)
  set c0 : ℝ := 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8))
  set K : ℝ := (4 * L / lam) * s2 - c0
  have hs12 : s1 * s2 = 1 := sqrt_seven_div_mul_sqrt_inv
  rw [show broadsideMinDistApprox L lam = L * K⁻¹ from rfl]
  have heq1 : (1 / 4) * s1 * (L / D + c0) = L / lam ↔ L / D = K := by
    constructor
    · intro h
      have hm := congrArg (fun t ↦ 4 * s2 * t) h
      have hlhs : 4 * s2 * ((1 / 4) * s1 * (L / D + c0)) = L / D + c0 := by
        calc 4 * s2 * ((1 / 4) * s1 * (L / D + c0))
            = (s1 * s2) * (L / D + c0) := by ring
          _ = L / D + c0 := by rw [hs12, one_mul]
      rw [hlhs] at hm
      dsimp [K]; linarith [show 4 * s2 * (L / lam) = (4 * L / lam) * s2 by ring]
    · intro h
      have h' : L / D + c0 = (4 * L / lam) * s2 := by dsimp [K] at h; linarith
      rw [h']
      calc (1 / 4) * s1 * ((4 * L / lam) * s2)
          = (s1 * s2) * (L / lam) := by ring
        _ = L / lam := by rw [hs12, one_mul]
  rw [heq1, div_eq_iff hD.ne']
  constructor
  · intro h; rw [h]; field_simp [hden.ne']
  · intro h; rw [h]; field_simp [hden.ne']

/-- Strict inequality form of the repaired large-$\varrho$ minimum distance criterion:
when the denominator of `broadsideMinDistApprox L lam` is positive, the linear threshold
approximation is below $L / \lambda$ iff $D > D_{\min}$. -/
theorem broadsideLargeRhoApprox_lt_iff_minDist_lt {L D lam : ℝ} (hD : 0 < D)
    (hden : 0 < (4 * L / lam) * Real.sqrt ((Real.pi ^ 2 - 8) / 7) -
      2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8))) :
    (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        (L / D + 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8))) < L / lam ↔
      broadsideMinDistApprox L lam < D := by
  have hp2 : 0 < Real.pi ^ 2 - 8 := pi_sq_sub_eight_pos
  set s1 : ℝ := Real.sqrt (7 / (Real.pi ^ 2 - 8))
  set s2 : ℝ := Real.sqrt ((Real.pi ^ 2 - 8) / 7)
  set c0 : ℝ := 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8))
  set K : ℝ := (4 * L / lam) * s2 - c0
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by positivity)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by positivity)
  have hs12 : s1 * s2 = 1 := sqrt_seven_div_mul_sqrt_inv
  rw [show broadsideMinDistApprox L lam = L * K⁻¹ from rfl]
  have hlt1 : (1 / 4) * s1 * (L / D + c0) < L / lam ↔ L / D < K := by
    constructor
    · intro h
      have hm := mul_lt_mul_of_pos_left h (by positivity : 0 < 4 * s2)
      have hlhs : 4 * s2 * ((1 / 4) * s1 * (L / D + c0)) = L / D + c0 := by
        calc 4 * s2 * ((1 / 4) * s1 * (L / D + c0))
            = (s1 * s2) * (L / D + c0) := by ring
          _ = L / D + c0 := by rw [hs12, one_mul]
      rw [hlhs] at hm; dsimp [K]; linarith [show 4 * s2 * (L / lam) = (4 * L / lam) * s2 by ring]
    · intro h
      have h' : L / D + c0 < (4 * L / lam) * s2 := by dsimp [K] at h; linarith
      have hm := mul_lt_mul_of_pos_left h' (by positivity : 0 < (1 / 4) * s1)
      have hrhs : (1 / 4) * s1 * ((4 * L / lam) * s2) = L / lam := by
        calc (1 / 4) * s1 * ((4 * L / lam) * s2) = (s1 * s2) * (L / lam) := by ring
          _ = L / lam := by rw [hs12, one_mul]
      linarith
  rw [hlt1, div_lt_iff₀ hD]
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos.mpr hden)
    rwa [show K * D * K⁻¹ = D * (K * K⁻¹) by ring, mul_inv_cancel₀ hden.ne', mul_one] at hm
  · intro h
    have hm := mul_lt_mul_of_pos_left h hden
    rwa [show K * (L * K⁻¹) = L * (K * K⁻¹) by ring, mul_inv_cancel₀ hden.ne', mul_one] at hm

/-! ### Compiling Section III-A Errata Counterexamples -/

/-- Compiling errata counterexample for the transposed regime labels in Section III-A:
$\tau(\varrho) - \frac{3\sqrt{15}}{2\pi \varrho}$ does NOT converge to $0$ as
$\varrho \to +\infty$, and $\tau(\varrho) - \frac{1}{4}\sqrt{\frac{7}{\pi^2 - 8}}
\left(\varrho + \frac{\pi^2 + 20}{14\pi(\pi^2 - 8)}\right)$ does NOT converge to $0$ as
$\varrho \to 0^+$. -/
theorem not_tendsto_broadsideThreshold_paper_swapped_regimes :
    ¬ Filter.Tendsto
        (fun ϱ : ℝ ↦ broadsideThreshold ϱ - 3 * Real.sqrt 15 / (2 * Real.pi * ϱ))
        Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto
        (fun ϱ : ℝ ↦ broadsideThreshold ϱ -
          (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
            (ϱ + (Real.pi ^ 2 + 20) / (14 * Real.pi * (Real.pi ^ 2 - 8))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  constructor
  · intro hlim
    rcases (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one with ⟨N, hN⟩
    set ϱ : ℝ := max N 10
    have hϱ_geN : N ≤ ϱ := le_max_left _ _
    have hϱ_ge10 : 10 ≤ ϱ := le_max_right _ _
    have hϱ_pos : 0 < ϱ := by linarith
    have hdist := hN ϱ hϱ_geN
    rw [Real.dist_eq, sub_zero] at hdist
    have hlt1 : broadsideThreshold ϱ - 3 * Real.sqrt 15 / (2 * Real.pi * ϱ) < 1 :=
      (le_abs_self _).trans_lt hdist
    have hτ_gt : 2.20479 < broadsideThreshold ϱ := broadsideThreshold_gt hϱ_pos
    have hs15_lt : Real.sqrt 15 < 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hterm_lt : 3 * Real.sqrt 15 / (2 * Real.pi * ϱ) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  · intro hlim
    rcases (Metric.tendsto_nhdsWithin_nhds.mp hlim) 1 zero_lt_one with ⟨δ, hδ, hball⟩
    set ϱ : ℝ := min (δ / 2) (1 / 100)
    have hϱ_pos : 0 < ϱ := lt_min (by linarith) (by norm_num)
    have hϱ_lt_δ : dist ϱ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hϱ_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hϱ_le : ϱ ≤ 1 / 100 := min_le_right _ _
    have hdist := hball hϱ_pos hϱ_lt_δ
    rw [Real.dist_eq, sub_zero] at hdist
    have hlt1 : broadsideThreshold ϱ -
        (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
          (ϱ + (Real.pi ^ 2 + 20) / (14 * Real.pi * (Real.pi ^ 2 - 8))) < 1 :=
      (le_abs_self _).trans_lt hdist
    have hp2_gt : 1.85 < Real.pi ^ 2 - 8 := by
      have hp : 3.14 < Real.pi := Real.pi_gt_d2; nlinarith
    have hp_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hs_lt : Real.sqrt (7 / (Real.pi ^ 2 - 8)) < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ (by linarith)]; linarith)
    have hoff_lt : (Real.pi ^ 2 + 20) / (14 * Real.pi * (Real.pi ^ 2 - 8)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [Real.pi_gt_d2]
    have hlin_lt : (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        (ϱ + (Real.pi ^ 2 + 20) / (14 * Real.pi * (Real.pi ^ 2 - 8))) < 2 := by
      have hpos1 : 0 < ϱ + (Real.pi ^ 2 + 20) / (14 * Real.pi * (Real.pi ^ 2 - 8)) := by
        have := Real.pi_pos; positivity
      nlinarith [Real.sqrt_nonneg (7 / (Real.pi ^ 2 - 8))]
    have hτ_sq := broadsideThreshold_sq_gt_of_le_half hϱ_pos (by linarith)
    have hτ_gt10 : 10 < broadsideThreshold ϱ := by
      rw [← sq_lt_sq₀ (by norm_num) (broadsideThreshold_pos hϱ_pos).le]
      have hden : 4 * Real.pi ^ 2 * ϱ ^ 2 ≤ 4 * (3.15 : ℝ) ^ 2 * (1 / 100) ^ 2 := by
        have hpi_pos := Real.pi_pos
        exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ hϱ_pos.le hϱ_le 2)
          (sq_nonneg _) (by positivity)
      have h100 : (10 : ℝ) ^ 2 < (378 / 5 : ℝ) / (4 * (3.15 : ℝ) ^ 2 * (1 / 100) ^ 2) := by
        norm_num
      exact h100.trans ((div_le_div_of_nonneg_left (by norm_num)
        (by have := Real.pi_pos; positivity) hden).trans_lt hτ_sq)
    linarith

/-- With the paper's printed constant offset $\frac{\pi^2 + 20}{14\pi(\pi^2 - 8)}$, the
large-$\varrho$ difference converges to the strictly positive residual
$\frac{3}{56}\sqrt{\frac{7}{\pi^2 - 8}}\,\frac{\pi^2 + 20}{\pi(\pi^2 - 8)}$. -/
theorem tendsto_broadsideThreshold_sub_paper_unrepaired_const :
    Filter.Tendsto (fun ϱ : ℝ ↦ broadsideThreshold ϱ -
      (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        (ϱ + (Real.pi ^ 2 + 20) / (14 * Real.pi * (Real.pi ^ 2 - 8))))
      Filter.atTop
      (nhds ((3 / 56) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        ((Real.pi ^ 2 + 20) / (Real.pi * (Real.pi ^ 2 - 8))))) := by
  set res : ℝ := (3 / 56) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
    ((Real.pi ^ 2 + 20) / (Real.pi * (Real.pi ^ 2 - 8)))
  have hshift : ∀ ϱ : ℝ,
      (broadsideThreshold ϱ -
        (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
          (ϱ + (Real.pi ^ 2 + 20) / (14 * Real.pi * (Real.pi ^ 2 - 8)))) - res =
      broadsideThreshold ϱ -
        (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
          (ϱ + 2 * (Real.pi ^ 2 + 20) / (7 * Real.pi * (Real.pi ^ 2 - 8))) := fun ϱ ↦ by
    have hp2 := pi_sq_sub_eight_pos.ne'
    have hpi := Real.pi_ne_zero
    dsimp [res]; field_simp [hpi, hp2]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp tendsto_broadsideThreshold_sub_large_rho) ε hε with ⟨N, hN⟩
  refine ⟨N, fun ϱ hϱ ↦ ?_⟩
  have h := hN ϱ hϱ
  rwa [Real.dist_eq, sub_zero, ← hshift ϱ, ← Real.dist_eq] at h

/-- Strict positivity of the asymptotic residual produced by the unrepaired constant offset. -/
theorem tendsto_broadsideThreshold_sub_paper_unrepaired_const_ne_zero :
    0 < (3 / 56) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        ((Real.pi ^ 2 + 20) / (Real.pi * (Real.pi ^ 2 - 8))) ∧
      ¬ Filter.Tendsto (fun ϱ : ℝ ↦ broadsideThreshold ϱ -
        (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
          (ϱ + (Real.pi ^ 2 + 20) / (14 * Real.pi * (Real.pi ^ 2 - 8))))
        Filter.atTop (nhds 0) := by
  set res : ℝ := (3 / 56) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
    ((Real.pi ^ 2 + 20) / (Real.pi * (Real.pi ^ 2 - 8)))
  have hp2 : 0 < Real.pi ^ 2 - 8 := pi_sq_sub_eight_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hres_pos : 0 < res := by dsimp [res]; positivity
  refine ⟨hres_pos, fun h0 ↦ ?_⟩
  rcases (Metric.tendsto_atTop.mp tendsto_broadsideThreshold_sub_paper_unrepaired_const)
    (res / 2) (by positivity) with ⟨N₁, hN₁⟩
  rcases (Metric.tendsto_atTop.mp h0) (res / 2) (by positivity) with ⟨N₂, hN₂⟩
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  rw [Real.dist_eq] at h1 h2
  dsimp only [res] at h1 h2 hres_pos
  linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]

/-- Alias stating non-convergence to $0$ for the unrepaired large-$\varrho$ offset. -/
theorem not_tendsto_broadsideThreshold_sub_paper_unrepaired_const_zero :
    ¬ Filter.Tendsto (fun ϱ : ℝ ↦ broadsideThreshold ϱ -
      (1 / 4) * Real.sqrt (7 / (Real.pi ^ 2 - 8)) *
        (ϱ + (Real.pi ^ 2 + 20) / (14 * Real.pi * (Real.pi ^ 2 - 8))))
      Filter.atTop (nhds 0) :=
  tendsto_broadsideThreshold_sub_paper_unrepaired_const_ne_zero.2

/-! ### Section IV Benchmark ULA Broadside Feasibility and Infeasibility Witnesses -/

/-- Exact aperture identities for `benchmarkULA` ($M = 50$, $\Delta_T = 0.05\,\mathrm{m}$,
$\lambda = 0.1\,\mathrm{m}$): one-sided half-length $L = 25\lambda$ and total aperture
$2L = 50\lambda \neq 25\lambda$. -/
theorem benchmarkULA_aperture_identities :
    benchmarkULA.halfLength = 25 * benchmarkULA.wavelength ∧
      2 * benchmarkULA.halfLength = 50 * benchmarkULA.wavelength ∧
      2 * benchmarkULA.halfLength ≠ 25 * benchmarkULA.wavelength := by
  simp only [benchmarkULA_halfLength, benchmarkULA_wavelength]; norm_num

/-- Broadside holographic beamfocusing is feasible for `benchmarkULA` at receiver distance
$z_0 = 10\,\mathrm{m}$ ($\varrho = 1 / 4$, $\tau(1/4) \approx 7.56 < 25 = L / \lambda$). -/
theorem benchmarkULA_broadside_posDef_ten :
    (holoQuadricMatrix benchmarkULA.halfLength benchmarkULA.wavelength 0 10).PosDef := by
  simp only [benchmarkULA_halfLength, benchmarkULA_wavelength]
  rw [holoQuadricMatrix_broadside_posDef_iff_threshold_lt 2.5 0.1 10 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [show (2.5 : ℝ) / 0.1 = 25 by norm_num,
    ← sq_lt_sq₀ (broadsideThreshold_pos (by norm_num)).le (by norm_num)]
  have hub := (broadsideThreshold_sq_sub_small_rho_bounds (ϱ := 1 / 4)
    (by norm_num) (by norm_num)).2
  have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide : 2 ≠ 0)
  have hmain : 135 / (4 * Real.pi ^ 2 * (1 / 4 : ℝ) ^ 2) <
      135 / (4 * (3.14 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by have := Real.pi_pos; positivity)
      (by nlinarith)
  linarith [show 135 / (4 * (3.14 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) + 24 < (25 : ℝ) ^ 2 by norm_num]

/-- Broadside holographic beamfocusing is feasible for `benchmarkULA` at receiver distance
$z_0 = 20\,\mathrm{m}$ ($\varrho = 1 / 8$, $\tau(1/8) \approx 14.87 < 25 = L / \lambda$). -/
theorem benchmarkULA_broadside_posDef_twenty :
    (holoQuadricMatrix benchmarkULA.halfLength benchmarkULA.wavelength 0 20).PosDef := by
  simp only [benchmarkULA_halfLength, benchmarkULA_wavelength]
  rw [holoQuadricMatrix_broadside_posDef_iff_threshold_lt 2.5 0.1 20 (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [show (2.5 : ℝ) / 0.1 = 25 by norm_num,
    ← sq_lt_sq₀ (broadsideThreshold_pos (by norm_num)).le (by norm_num)]
  have hub := (broadsideThreshold_sq_sub_small_rho_bounds (ϱ := 1 / 8)
    (by norm_num) (by norm_num)).2
  have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide : 2 ≠ 0)
  have hmain : 135 / (4 * Real.pi ^ 2 * (1 / 8 : ℝ) ^ 2) <
      135 / (4 * (3.14 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by have := Real.pi_pos; positivity)
      (by nlinarith)
  linarith [show 135 / (4 * (3.14 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ 2) + 24 < (25 : ℝ) ^ 2 by norm_num]

/-- Under a hypothetical half-sized total aperture $2L = 25\lambda$ ($L = 1.25\,\mathrm{m}$),
broadside beamfocusing at $z_0 = 20\,\mathrm{m}$ ($\varrho = 1 / 16$) is infeasible
($\tau(1/16) \approx 29.63 > 12.5 = L / \lambda$), confirming that Section IV's figures use
$L = 25\lambda$ ($2L = 50\lambda$). -/
theorem not_holoQuadricMatrix_broadside_posDef_half_aperture_twenty :
    ¬ (holoQuadricMatrix (25 * benchmarkULA.wavelength / 2)
        benchmarkULA.wavelength 0 20).PosDef := by
  simp only [benchmarkULA_wavelength]
  rw [show (25 * 0.1 / 2 : ℝ) = 1.25 by norm_num,
    holoQuadricMatrix_broadside_posDef_iff_threshold_lt 1.25 0.1 20 (1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), not_lt,
    show (1.25 : ℝ) / 0.1 = 12.5 by norm_num,
    ← sq_le_sq₀ (by norm_num) (broadsideThreshold_pos (by norm_num)).le]
  have hlb := (broadsideThreshold_sq_sub_small_rho_bounds (ϱ := 1 / 16)
    (by norm_num) (by norm_num)).1
  have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 2 ≠ 0)
  have hmain : 135 / (4 * (3.15 : ℝ) ^ 2 * (1 / 16 : ℝ) ^ 2) <
      135 / (4 * Real.pi ^ 2 * (1 / 16 : ℝ) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by have := Real.pi_pos; positivity)
      (by nlinarith)
  linarith [show (12.5 : ℝ) ^ 2 < 135 / (4 * (3.15 : ℝ) ^ 2 * (1 / 16 : ℝ) ^ 2) - 8 by norm_num]

/-- Broadside holographic beamfocusing is infeasible for `benchmarkULA` beyond the feasibility
boundary at $z_0 = 45\,\mathrm{m}$ ($\varrho = 1 / 18$,
$\tau(1/18) \approx 33.32 > 25 = L / \lambda$). -/
theorem benchmarkULA_broadside_not_posDef_fortyFive :
    ¬ (holoQuadricMatrix benchmarkULA.halfLength benchmarkULA.wavelength 0 45).PosDef := by
  simp only [benchmarkULA_halfLength, benchmarkULA_wavelength]
  rw [holoQuadricMatrix_broadside_posDef_iff_threshold_lt 2.5 0.1 45 (1 / 18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), not_lt,
    show (2.5 : ℝ) / 0.1 = 25 by norm_num,
    ← sq_le_sq₀ (by norm_num) (broadsideThreshold_pos (by norm_num)).le]
  have hlb := (broadsideThreshold_sq_sub_small_rho_bounds (ϱ := 1 / 18)
    (by norm_num) (by norm_num)).1
  have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 2 ≠ 0)
  have hmain : 135 / (4 * (3.15 : ℝ) ^ 2 * (1 / 18 : ℝ) ^ 2) <
      135 / (4 * Real.pi ^ 2 * (1 / 18 : ℝ) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by have := Real.pi_pos; positivity)
      (by nlinarith)
  linarith [show (25 : ℝ) ^ 2 < 135 / (4 * (3.15 : ℝ) ^ 2 * (1 / 18 : ℝ) ^ 2) - 8 by norm_num]

end Papers.arxiv_2502_07318
