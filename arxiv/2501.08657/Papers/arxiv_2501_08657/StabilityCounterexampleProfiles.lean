module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2501_08657.OperatorCalculus
public import Papers.arxiv_2501_08657.StabilityCounterexampleMobius

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Counterexample Profiles and Pointwise Convergence (`Lemma \ref{stability}`)

Defines the counterexample profiles `bump1D`, `chi1D`, `etaScale`, the limit function
`stabilityCeLimit`, the smooth approximating family `stabilityCeApprox`, and the right-hand side
`stabilityCeRhs`, and establishes their regularity, growth-space membership, lower
semicontinuity on $\mathbb{R}^2_+$, and pointwise convergence.

## Main declarations

* `Papers.«arxiv-2501.08657».bump1D`, `Papers.«arxiv-2501.08657».chi1D`,
  `Papers.«arxiv-2501.08657».etaScale`: horizontal cutoff, vertical bump in $(-3, -1)$, and
  concentration scale $\eta_\varepsilon = \min(\varepsilon, 1)^8$.
* `Papers.«arxiv-2501.08657».stabilityCeLimit`,
  `Papers.«arxiv-2501.08657».stabilityCeApprox`,
  `Papers.«arxiv-2501.08657».stabilityCeRhs`: two-dimensional counterexample functions for
  $\mathcal{I}^+_2$, $s = 1/4$, and $q = 2$.
* `Papers.«arxiv-2501.08657».lowerSemicontinuousOn_stabilityCeLimit`,
  `Papers.«arxiv-2501.08657».tendsto_stabilityCeApprox`: half-space lower semicontinuity and
  pointwise convergence $v_\varepsilon \to v$ from above.

## Source correspondence

Supports the erratum counterexample for `arXiv:2501.08657` (`main.tex`): Appendix A
(`Lemma \ref{stability}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Set Topology

/-! ### One-dimensional cutoff profiles and counterexample functions -/

section CounterexampleDefs

/-- Smooth compactly supported horizontal cutoff $\beta(t) = \rho(1 - t^2)$. -/
def bump1D (t : ℝ) : ℝ := Real.smoothTransition (1 - t ^ 2)

/-- Definitional equation for `bump1D`. -/
theorem bump1D_def : bump1D = fun t : ℝ ↦ Real.smoothTransition (1 - t ^ 2) := by rfl

/-- Pointwise evaluation for `bump1D`. -/
theorem bump1D_apply (t : ℝ) : bump1D t = Real.smoothTransition (1 - t ^ 2) := by rfl

/-- Smooth vertical bump $\chi(t) = \rho(1 - (t + 2)^2)$ supported in $(-3, -1)$. -/
def chi1D (t : ℝ) : ℝ := Real.smoothTransition (1 - (t + 2) ^ 2)

/-- Definitional equation for `chi1D`. -/
theorem chi1D_def : chi1D = fun t : ℝ ↦ Real.smoothTransition (1 - (t + 2) ^ 2) := by rfl

/-- Pointwise evaluation for `chi1D`. -/
theorem chi1D_apply (t : ℝ) : chi1D t = Real.smoothTransition (1 - (t + 2) ^ 2) := by rfl

/-- Horizontal concentration scale $\eta_\varepsilon = \min(\varepsilon, 1)^8$. -/
def etaScale (ε : ℝ) : ℝ := (min ε 1) ^ 8

/-- Definitional equation for `etaScale`. -/
theorem etaScale_def : etaScale = fun ε : ℝ ↦ (min ε 1) ^ 8 := by rfl

/-- Pointwise evaluation for `etaScale`. -/
theorem etaScale_apply (ε : ℝ) : etaScale ε = (min ε 1) ^ 8 := by rfl

/-- Limit function $v(x_1, x_2) = \chi(x_2)$ if $x_1 = 0$ and $0$ otherwise. -/
def stabilityCeLimit (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  by classical exact if x 0 = 0 then chi1D (x 1) else 0

/-- Definitional equation for `stabilityCeLimit`. -/
theorem stabilityCeLimit_def :
    stabilityCeLimit =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ by
        classical exact if x 0 = 0 then chi1D (x 1) else 0 := by rfl

/-- Pointwise evaluation for `stabilityCeLimit`. -/
theorem stabilityCeLimit_apply (x : EuclideanSpace ℝ (Fin 2)) :
    stabilityCeLimit x = by classical exact if x 0 = 0 then chi1D (x 1) else 0 := by rfl

/-- Approximating sequence $v_\varepsilon(x) = \varepsilon + \varepsilon g(x_1 / \eta_\varepsilon)
+ \beta(x_1 / \eta_\varepsilon)\chi(x_2)$. -/
def stabilityCeApprox (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ε + ε * g1D (x 0 / etaScale ε) + bump1D (x 0 / etaScale ε) * chi1D (x 1)

/-- Definitional equation for `stabilityCeApprox`. -/
theorem stabilityCeApprox_def (ε : ℝ) :
    stabilityCeApprox ε =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        ε + ε * g1D (x 0 / etaScale ε) + bump1D (x 0 / etaScale ε) * chi1D (x 1) := by rfl

/-- Pointwise evaluation for `stabilityCeApprox`. -/
theorem stabilityCeApprox_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabilityCeApprox ε x =
      ε + ε * g1D (x 0 / etaScale ε) + bump1D (x 0 / etaScale ε) * chi1D (x 1) := by rfl

/-- Nonnegative right-hand side $g_\varepsilon(x) = \max(0, \mathcal{I}^+_2 v_\varepsilon(x)
+ v_\varepsilon(x)^2)$. -/
def stabilityCeRhs (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (truncFracOp (.max 2) (1 / 4) (stabilityCeApprox ε) x +
    (stabilityCeApprox ε x) ^ (2 : ℝ))

/-- Definitional equation for `stabilityCeRhs`. -/
theorem stabilityCeRhs_def (ε : ℝ) :
    stabilityCeRhs ε =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        max 0 (truncFracOp (.max 2) (1 / 4) (stabilityCeApprox ε) x +
          (stabilityCeApprox ε x) ^ (2 : ℝ)) := by rfl

/-- Pointwise evaluation for `stabilityCeRhs`. -/
theorem stabilityCeRhs_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stabilityCeRhs ε x =
      max 0 (truncFracOp (.max 2) (1 / 4) (stabilityCeApprox ε) x +
        (stabilityCeApprox ε x) ^ (2 : ℝ)) := by rfl

/-- Product upper bound `a * b ≤ 1` when `a ≤ 1` and `b ∈ [0, 1]`. -/
theorem unit_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha1).trans hb1

/-- Nonnegativity of `bump1D`. -/
theorem bump1D_nonneg (t : ℝ) : 0 ≤ bump1D t := Real.smoothTransition.nonneg _

/-- Upper bound `bump1D t ≤ 1`. -/
theorem bump1D_le_one (t : ℝ) : bump1D t ≤ 1 := Real.smoothTransition.le_one _

/-- Value of `bump1D` at zero. -/
theorem bump1D_zero : bump1D 0 = 1 := by simp [bump1D_apply]

/-- Vanishing of `bump1D` for `|t| ≥ 1`. -/
theorem bump1D_eq_zero_of_abs_ge {t : ℝ} (ht : 1 ≤ |t|) : bump1D t = 0 := by
  rw [bump1D_apply]
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hsq : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  linarith

/-- Support localization `|t| < 1` when `bump1D t ≠ 0`. -/
theorem abs_lt_one_of_bump1D_ne_zero {t : ℝ} (ht : bump1D t ≠ 0) : |t| < 1 :=
  by_contra fun h ↦ ht (bump1D_eq_zero_of_abs_ge (not_lt.mp h))

/-- $C^2$ regularity of `bump1D`. -/
theorem contDiff_bump1D : ContDiff ℝ 2 bump1D := by
  rw [bump1D_def]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- Nonnegativity of `chi1D`. -/
theorem chi1D_nonneg (t : ℝ) : 0 ≤ chi1D t := Real.smoothTransition.nonneg _

/-- Upper bound `chi1D t ≤ 1`. -/
theorem chi1D_le_one (t : ℝ) : chi1D t ≤ 1 := Real.smoothTransition.le_one _

/-- Vanishing of `chi1D` for `t ≥ -1`. -/
theorem chi1D_eq_zero_of_ge_neg_one {t : ℝ} (ht : -1 ≤ t) : chi1D t = 0 := by
  rw [chi1D_apply]; exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- Support localization `t ∈ (-3, -1)` when `chi1D t ≠ 0`. -/
theorem chi1D_mem_Ioo_of_ne_zero {t : ℝ} (ht : chi1D t ≠ 0) : t ∈ Set.Ioo (-3) (-1) := by
  rw [chi1D_apply] at ht
  have hpos : 0 < 1 - (t + 2) ^ 2 :=
    by_contra fun h ↦ ht (Real.smoothTransition.zero_of_nonpos (not_lt.mp h))
  have habs : |t + 2| < 1 := (sq_lt_one_iff_abs_lt_one _).mp (by linarith)
  rw [abs_lt] at habs
  exact ⟨by linarith, by linarith⟩

/-- $C^2$ regularity of `chi1D`. -/
theorem contDiff_chi1D : ContDiff ℝ 2 chi1D := by
  rw [chi1D_def]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.add contDiff_const).pow 2))

/-- Strict positivity of `etaScale ε` for `ε > 0`. -/
theorem etaScale_pos {ε : ℝ} (hε : 0 < ε) : 0 < etaScale ε := by
  rw [etaScale_apply]; exact pow_pos (lt_min hε zero_lt_one) 8

/-- Explicit value `etaScale ε = ε ^ 8` for `ε ≤ 1`. -/
theorem etaScale_eq_of_le_one {ε : ℝ} (hε : ε ≤ 1) : etaScale ε = ε ^ 8 := by
  rw [etaScale_apply, min_eq_left hε]

/-- Limit `etaScale ε → 0` as `ε → 0⁺`. -/
theorem tendsto_etaScale : Tendsto etaScale (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous etaScale := by
    rw [etaScale_def]; exact (continuous_id.min continuous_const).pow 8
  have h0 : etaScale 0 = 0 := by simp [etaScale_apply]
  have ht : Tendsto etaScale (𝓝 0) (𝓝 (etaScale 0)) := hcont.continuousAt.tendsto
  rw [h0] at ht
  exact ht.mono_left nhdsWithin_le_nhds

private lemma lastCoord_fin2 (x : EuclideanSpace ℝ (Fin 2)) : lastCoord x = x 1 := by
  rw [lastCoord_apply (by norm_num)]; rfl

private lemma continuous_coord2 (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

/-- $C^2$ regularity of coordinate projections on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_coord2 (i : Fin 2) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

/-- Vanishing of `stabilityCeLimit` on the upper half-space $\mathbb{R}^2_+$. -/
theorem stabilityCeLimit_eq_zero_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfSpacePos 2) : stabilityCeLimit x = 0 := by
  classical
  rw [mem_halfSpacePos_iff, lastCoord_fin2] at hx
  rw [stabilityCeLimit_apply]
  split_ifs
  · exact chi1D_eq_zero_of_ge_neg_one (by linarith)
  · rfl

/-- Nonnegativity of `stabilityCeLimit` everywhere on $\mathbb{R}^2$. -/
theorem stabilityCeLimit_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ stabilityCeLimit x := by
  classical
  rw [stabilityCeLimit_apply]; split_ifs <;> [exact chi1D_nonneg _; exact le_rfl]

/-- Upper bound `stabilityCeLimit x ≤ 1`. -/
theorem stabilityCeLimit_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    stabilityCeLimit x ≤ 1 := by
  classical
  rw [stabilityCeLimit_apply]; split_ifs <;> [exact chi1D_le_one _; exact zero_le_one]

/-- Membership of `stabilityCeLimit` in $\mathcal{S}$ for $s = 1/4$. -/
theorem memGrowthSpace_stabilityCeLimit : MemGrowthSpace (1 / 4) stabilityCeLimit := by
  classical
  refine MemGrowthSpaceOn.of_bounded (by norm_num) (halfSpacePos 2) ?_ (M := 1) fun x ↦ ?_
  · rw [stabilityCeLimit_def]
    exact Measurable.ite (isClosed_eq (continuous_coord2 0) continuous_const).measurableSet
      (contDiff_chi1D.continuous.comp (continuous_coord2 1)).measurable measurable_const
  · rw [abs_of_nonneg (stabilityCeLimit_nonneg x)]; exact stabilityCeLimit_le_one x

/-- Lower semicontinuity of `stabilityCeLimit` on the open half-space $\mathbb{R}^2_+$. -/
theorem lowerSemicontinuousOn_stabilityCeLimit :
    LowerSemicontinuousOn stabilityCeLimit (halfSpacePos 2) := fun x hx y hy ↦ by
  dsimp only at hy
  rw [stabilityCeLimit_eq_zero_of_mem hx] at hy
  exact Eventually.of_forall fun z ↦ lt_of_lt_of_le hy (stabilityCeLimit_nonneg z)

/-- $C^2$ regularity of `stabilityCeApprox ε`. -/
theorem contDiff_stabilityCeApprox (ε : ℝ) : ContDiff ℝ 2 (stabilityCeApprox ε) := by
  rw [stabilityCeApprox_def]
  have hg : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ g1D (x 0 / etaScale ε)) :=
    contDiff_g1D.comp ((contDiff_coord2 0).div_const (etaScale ε))
  have hb : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ bump1D (x 0 / etaScale ε)) :=
    contDiff_bump1D.comp ((contDiff_coord2 0).div_const (etaScale ε))
  have hc : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ chi1D (x 1)) :=
    contDiff_chi1D.comp (contDiff_coord2 1)
  exact (contDiff_const.add (contDiff_const.mul hg)).add (hb.mul hc)

/-- Strict positivity of `stabilityCeApprox ε` for `ε > 0`. -/
theorem stabilityCeApprox_pos {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < stabilityCeApprox ε x := by
  rw [stabilityCeApprox_apply]
  have h1 : 0 < ε * g1D (x 0 / etaScale ε) := mul_pos hε (g1D_pos _)
  have h2 : 0 ≤ bump1D (x 0 / etaScale ε) * chi1D (x 1) :=
    mul_nonneg (bump1D_nonneg _) (chi1D_nonneg _)
  linarith

/-- Global upper bound `stabilityCeApprox ε x ≤ 2 * ε + 1`. -/
theorem stabilityCeApprox_le {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 2)) :
    stabilityCeApprox ε x ≤ 2 * ε + 1 := by
  rw [stabilityCeApprox_apply]
  have h1 : ε * g1D (x 0 / etaScale ε) ≤ ε := mul_le_of_le_one_right hε.le (g1D_le_one _)
  have h2 : bump1D (x 0 / etaScale ε) * chi1D (x 1) ≤ 1 :=
    unit_mul_le_one (bump1D_le_one _) (chi1D_nonneg _) (chi1D_le_one _)
  linarith

/-- Half-space upper bound `stabilityCeApprox ε x ≤ 2 * ε` for $x \in \mathbb{R}^2_+$. -/
theorem stabilityCeApprox_le_two_mul_of_mem {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfSpacePos 2) :
    stabilityCeApprox ε x ≤ 2 * ε := by
  rw [mem_halfSpacePos_iff, lastCoord_fin2] at hx
  rw [stabilityCeApprox_apply, chi1D_eq_zero_of_ge_neg_one (by linarith), mul_zero, add_zero]
  linarith [mul_le_of_le_one_right hε.le (g1D_le_one (x 0 / etaScale ε))]

/-- Membership of `stabilityCeApprox ε` in $\mathcal{S}$ for $s = 1/4$. -/
theorem memGrowthSpace_stabilityCeApprox {ε : ℝ} (hε : 0 < ε) :
    MemGrowthSpace (1 / 4) (stabilityCeApprox ε) :=
  MemGrowthSpaceOn.of_bounded (by norm_num) (halfSpacePos 2)
    (contDiff_stabilityCeApprox ε).continuous.measurable (M := 2 * ε + 1) fun x ↦ by
    rw [abs_of_pos (stabilityCeApprox_pos hε x)]; exact stabilityCeApprox_le hε x

/-- Strict monotonicity `stabilityCeLimit x < stabilityCeApprox ε x` for `ε > 0`. -/
theorem stabilityCeLimit_lt_stabilityCeApprox {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 2)) : stabilityCeLimit x < stabilityCeApprox ε x := by
  classical
  rw [stabilityCeLimit_apply, stabilityCeApprox_apply]
  have hg : 0 < ε + ε * g1D (x 0 / etaScale ε) := by
    nlinarith [g1D_pos (x 0 / etaScale ε)]
  split_ifs with h0
  · simp only [h0, zero_div, g1D_zero, mul_one, bump1D_zero, one_mul]; linarith
  · linarith [mul_nonneg (bump1D_nonneg (x 0 / etaScale ε)) (chi1D_nonneg (x 1))]

/-- Pointwise convergence `stabilityCeApprox ε x → stabilityCeLimit x` as `ε → 0⁺`. -/
theorem tendsto_stabilityCeApprox (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε ↦ stabilityCeApprox ε x) (𝓝[>] 0) (𝓝 (stabilityCeLimit x)) := by
  classical
  by_cases h0 : x 0 = 0
  · have hlim : stabilityCeLimit x = chi1D (x 1) := by rw [stabilityCeLimit_apply]; simp [h0]
    rw [hlim]
    have hev : ∀ᶠ ε in 𝓝[>] 0, stabilityCeApprox ε x = 2 * ε + chi1D (x 1) := by
      filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
      rw [stabilityCeApprox_apply]
      simp only [h0, zero_div, g1D_zero, mul_one, bump1D_zero, one_mul]; ring
    have ht : Tendsto (fun ε : ℝ ↦ 2 * ε + chi1D (x 1)) (𝓝 0) (𝓝 (2 * 0 + chi1D (x 1))) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto
    rw [mul_zero, zero_add] at ht
    exact (ht.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm hev)
  · have hlim : stabilityCeLimit x = 0 := by rw [stabilityCeLimit_apply]; simp [h0]
    rw [hlim]
    have hev_eta : ∀ᶠ ε in 𝓝[>] 0, etaScale ε ≤ |x 0| :=
      tendsto_etaScale.eventually (Iic_mem_nhds (abs_pos.mpr h0))
    have hev_eq : ∀ᶠ ε in 𝓝[>] 0,
        stabilityCeApprox ε x = ε + ε * g1D (x 0 / etaScale ε) := by
      filter_upwards [self_mem_nhdsWithin, hev_eta] with ε (hε : 0 < ε) hle
      have heta : 0 < etaScale ε := etaScale_pos hε
      have hratio : 1 ≤ |x 0 / etaScale ε| := by
        rw [abs_div, abs_of_pos heta]; exact (one_le_div heta).mpr hle
      rw [stabilityCeApprox_apply, bump1D_eq_zero_of_abs_ge hratio, zero_mul, add_zero]
    have hbd : ∀ᶠ ε in 𝓝[>] 0, ‖ε + ε * g1D (x 0 / etaScale ε)‖ ≤ 2 * ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [g1D_pos (x 0 / etaScale ε)])]
      nlinarith [g1D_le_one (x 0 / etaScale ε)]
    have hzero : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      rw [mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    exact (squeeze_zero_norm' hbd hzero).congr' (EventuallyEq.symm hev_eq)

end CounterexampleDefs

end Papers.arxiv_2501_08657

end
