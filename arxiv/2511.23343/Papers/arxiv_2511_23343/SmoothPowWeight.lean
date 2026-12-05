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

public import PaperLib.Analysis.Complex.HadamardFactorization.Factorization
public import PaperLib.Analysis.Complex.ThreeCircles
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2511_23343.Parameters
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.Complex.SubharmonicGluing.Radial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth Radial Base Weight and Proposition 4.5 Growth Erratum (`arXiv:2511.23343v1`)

Defines the globally smooth radial base potential `smoothPowWeight` replacing `‖z‖ ^ α` in the
inductive puncture construction, establishes shared logarithmic/collar-radius helpers for the
inductive step, and formalizes the counterexample to the misstated `τ_k` growth bound in
Proposition 4.5 (`\label{prop:gk}`, `\label{item:growth_k}`, `L994`) under standard Lean axioms.

## Main declarations

* `lt_log_of_exp`, `lt_log_log_of_exp_exp`, `log_c1_le_rpow`, `one_lt_midRadius`,
  `midRadius_lt_two`, `norm_annulus_of_sub`: shared logarithmic, `(C1)`, mid-radius, and annulus
  inequalities used across the inductive construction.
* `smoothPowWeight` (`z ↦ (1 + ‖z‖ ^ 2) ^ (α / 2)`): globally `C^∞` strictly subharmonic radial
  potential with explicit Laplacian formula and two-sided comparison against `‖z‖ ^ α`.
* `exists_admissible_exp_log_pow_seven_le`, `prop_gk_tauk_growth_disproof`,
  `prop_gk_tauk_growth_disproof_witness`: disproof and non-vacuity witness for the misstated
  `τ_k` growth bound in `\label{prop:gk}` (`\label{item:growth_k}`).

## Source correspondence

Formalizes the smoothed base potential replacing `|z|^α` in Section 4.3 Part 1 and the
`τ_k`-versus-`τ_{k+1}` growth discrepancy in Proposition 4.5 (`\label{prop:gk}`) of
`arXiv:2511.23343v1`.

## Formalization notes

* `\label{prop:gk}` (`\label{item:growth_k}`, `L994`): the printed bound
  `M(τ_k / 3, g_k) < exp(log^7(τ_k)) / r_k` is incompatible with `(ii_k)(a)` at `0` whenever
  `exp(log^7(τ_k)) + 1 ≤ τ_{k+1}` (`prop_gk_tauk_growth_disproof`,
  `prop_gk_tauk_growth_disproof_witness`); the true bound is `exp(log^7(τ_{k+1})) / r_k`.
-/

namespace Papers.arxiv_2511_23343

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Laplacian Real Topology

public section

/-! ### 1. Shared Logarithmic and Collar-Radius Helpers -/

/-- If `Real.exp L < x`, then `L < Real.log x`. -/
theorem lt_log_of_exp {x L : ℝ} (hL : Real.exp L < x) : L < Real.log x :=
  (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hL)).mpr hL

/-- If `Real.exp (Real.exp L) < x`, then `L < Real.log (Real.log x)`. -/
theorem lt_log_log_of_exp_exp {x L : ℝ} (hL : Real.exp (Real.exp L) < x) :
    L < Real.log (Real.log x) := lt_log_of_exp (lt_log_of_exp hL)

/-- Logarithmic consequence of condition `(C1)`: `11 * log (τ (k + 1)) ≤ τ k ^ (α / 7)`. -/
theorem log_c1_le_rpow {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    {k : ℕ} (hk : 1 ≤ k) : 11 * Real.log (τ (k + 1)) ≤ τ k ^ (α / 7) := by
  have h := Real.log_le_log (pow_pos (lt_trans zero_lt_one (one_lt_tau hτ (by omega))) 11)
    (((isAdmissibleScaleSeq_iff α τ).1 hτ).2.2.1 k hk)
  rwa [Real.log_pow, Real.log_exp] at h

/-- Strict lower bound `1 < midRadius τ k` for any admissible scale sequence. -/
theorem one_lt_midRadius {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) :
    1 < midRadius τ k := by
  linarith [(midRadius_bounds hτ k).1, collarRadius_pos hτ (k + 1)]

/-- Strict upper bound `midRadius τ k < 2` for any admissible scale sequence. -/
theorem midRadius_lt_two {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) :
    midRadius τ k < 2 := by linarith [(midRadius_bounds hτ k).2, collarRadius_lt_one hτ k]

/-- Annulus membership of `x` from `‖x - y‖ < d` and `‖y‖ = R`. -/
theorem norm_annulus_of_sub {x y : ℂ} {R d : ℝ} (hxy : ‖x - y‖ < d) (hy : ‖y‖ = R) :
    R - d < ‖x‖ ∧ ‖x‖ < R + d := by
  have h1 := norm_sub_norm_le y (y - x); rw [sub_sub_cancel, norm_sub_rev] at h1
  have h2 := norm_add_le (x - y) y; rw [sub_add_cancel] at h2
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Smooth Radial Base Weight `smoothPowWeight` -/

/-- Smooth radial base potential `v(z) = (1 + ‖z‖ ^ 2) ^ (α / 2)` on `ℂ`, agreeing
asymptotically with `‖z‖ ^ α` while remaining `C^∞` and strictly subharmonic across `0`. -/
noncomputable def smoothPowWeight (α : ℝ) (z : ℂ) : ℝ := (1 + ‖z‖ ^ 2) ^ (α / 2)

/-- Unapplied definitional equation for `smoothPowWeight`. -/
theorem smoothPowWeight_def : smoothPowWeight = fun α z ↦ (1 + ‖z‖ ^ 2) ^ (α / 2) := by rfl

/-- Applied definitional equation for `smoothPowWeight`. -/
@[simp]
theorem smoothPowWeight_apply (α : ℝ) (z : ℂ) :
    smoothPowWeight α z = (1 + ‖z‖ ^ 2) ^ (α / 2) := by rfl

/-- `smoothPowWeight α` is `C^∞` everywhere on `ℂ`. -/
theorem contDiff_smoothPowWeight (α : ℝ) : ContDiff ℝ ∞ (smoothPowWeight α) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity

private noncomputable def smoothPowRad (α r : ℝ) : ℝ := (1 + r ^ 2) ^ (α / 2)

private lemma hasDerivAt_smoothPowRad (α r : ℝ) :
    HasDerivAt (smoothPowRad α) (α * r * (1 + r ^ 2) ^ (α / 2 - 1)) r :=
  ((by simpa [mul_comm] using (hasDerivAt_pow 2 r).const_add (1 : ℝ) :
      HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r).rpow_const
    (p := α / 2) (Or.inl (by positivity))).congr_deriv (by ring)

private lemma hasDerivAt_deriv_smoothPowRad (α r : ℝ) :
    HasDerivAt (deriv (smoothPowRad α))
      (α * (1 + r ^ 2) ^ (α / 2 - 2) * ((α - 1) * r ^ 2 + 1)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
    simpa [mul_comm] using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
  have hd : HasDerivAt (fun t ↦ (α * t) * (1 + t ^ 2) ^ (α / 2 - 1))
      (α * (1 + r ^ 2) ^ (α / 2 - 2) * ((α - 1) * r ^ 2 + 1)) r := by
    convert ((hasDerivAt_id' r).const_mul α).fun_mul
      (h1.rpow_const (p := α / 2 - 1) (Or.inl (by positivity))) using 1
    rw [show α / 2 - 1 - 1 = α / 2 - 2 by ring, show (1 + r ^ 2) ^ (α / 2 - 1) = (1 + r ^ 2) ^
      (α / 2 - 2) * (1 + r ^ 2) by rw [show α / 2 - 1 = (α / 2 - 2) + 1 by ring,
      Real.rpow_add_one (by positivity)]]; ring
  exact hd.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (hasDerivAt_smoothPowRad α t).deriv)

/-- Explicit planar Laplacian formula for `smoothPowWeight α` on all of `ℂ`. -/
theorem laplacian_smoothPowWeight_eq (α : ℝ) (z : ℂ) :
    Δ (smoothPowWeight α) z = α * (1 + ‖z‖ ^ 2) ^ (α / 2 - 2) * (α * ‖z‖ ^ 2 + 2) := by
  have hne : ∀ w : ℂ, w ≠ 0 → Δ (smoothPowWeight α) w =
      α * (1 + ‖w‖ ^ 2) ^ (α / 2 - 2) * (α * ‖w‖ ^ 2 + 2) := fun w hw ↦ by
    have hrad : ContDiff ℝ 2 (smoothPowRad α) :=
      (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun _ ↦ by positivity
    change Δ (fun y : ℂ ↦ smoothPowRad α ‖y‖) w = _
    rw [Complex.laplacian_comp_norm_complex_eq hrad.contDiffAt hw,
      (hasDerivAt_deriv_smoothPowRad α ‖w‖).deriv, (hasDerivAt_smoothPowRad α ‖w‖).deriv]
    rw [show (1 + ‖w‖ ^ 2) ^ (α / 2 - 1) = (1 + ‖w‖ ^ 2) ^ (α / 2 - 2) * (1 + ‖w‖ ^ 2) by
      rw [show α / 2 - 1 = (α / 2 - 2) + 1 by ring, Real.rpow_add_one (by positivity)]]
    field_simp [norm_ne_zero_iff.mpr hw]; ring
  by_cases hz : z = 0
  · subst hz
    have hl : Tendsto (Δ (smoothPowWeight α)) (𝓝[{(0 : ℂ)}ᶜ] 0)
        (𝓝 (Δ (smoothPowWeight α) 0)) :=
      (((contDiff_smoothPowWeight α).of_le
        (by simp)).continuous_laplacian.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hcr : Continuous fun w : ℂ ↦
        α * (1 + ‖w‖ ^ 2) ^ (α / 2 - 2) * (α * ‖w‖ ^ 2 + 2) :=
      (continuous_const.mul (Continuous.rpow (continuous_const.add (continuous_norm.pow 2))
        continuous_const fun w ↦ Or.inl (by positivity : (1 + ‖w‖ ^ 2 : ℝ) ≠ 0))).mul
        ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
    exact tendsto_nhds_unique (hl.congr' (eventually_of_mem self_mem_nhdsWithin hne))
      (hcr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · exact hne z hz

/-- For `0 ≤ α`, `smoothPowWeight α` is globally plurisubharmonic on `ℂ`. -/
theorem isPlurisubharmonicOn_smoothPowWeight {α : ℝ} (hα : 0 ≤ α) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (smoothPowWeight α z : EReal)) Set.univ := by
  refine (Complex.isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn isOpen_univ
    ((contDiff_smoothPowWeight α).of_le (by simp)).contDiffOn).2 fun z _ ↦ ?_
  rw [laplacian_smoothPowWeight_eq]; positivity

/-- Pointwise lower bound `‖z‖ ^ α ≤ smoothPowWeight α z` for `0 ≤ α`. -/
theorem norm_rpow_le_smoothPowWeight {α : ℝ} (hα : 0 ≤ α) (z : ℂ) :
    ‖z‖ ^ α ≤ smoothPowWeight α z := by
  rw [smoothPowWeight_apply]; rcases eq_or_lt_of_le hα with rfl | _
  · simp
  · rw [show ‖z‖ ^ α = (‖z‖ ^ (2 : ℕ)) ^ (α / 2) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]; congr 1; ring]
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)

/-- Pointwise upper bound `smoothPowWeight α z ≤ ‖z‖ ^ α + 1` for `α ∈ [0, 2]`. -/
theorem smoothPowWeight_le_norm_rpow_add_one {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 2) (z : ℂ) :
    smoothPowWeight α z ≤ ‖z‖ ^ α + 1 := by
  have h1 := Real.rpow_add_le_add_rpow zero_le_one (sq_nonneg ‖z‖)
    (p := α / 2) (by linarith [hα.1]) (by linarith [hα.2])
  rw [Real.one_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z),
    show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring] at h1
  rw [smoothPowWeight_apply]; norm_num at h1; linarith

/-! ### 3. Erratum Disproof for `prop:gk` (`\label{item:growth_k}`, `L994`) -/

/-- For every `α ∈ (0, 1)` and lower bound `M`, there exists an admissible scale sequence `τ`
with `M < τ 1` satisfying `Real.exp (Real.log (τ k) ^ 7) + 1 ≤ τ (k + 1)` for all `k ≥ 1`. -/
theorem exists_admissible_exp_log_pow_seven_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∃ τ : ℕ → ℝ, M < τ 1 ∧ IsAdmissibleScaleSeq α τ ∧
      ∀ k : ℕ, 1 ≤ k → Real.exp (Real.log (τ k) ^ 7) + 1 ≤ τ (k + 1) := by
  let β : ℝ := α / 7; have hβ_pos : 0 < β := by dsimp [β]; linarith [hα.1]
  obtain ⟨τ, hτB, hrec, hτ⟩ := exists_iteratedExp_alpha_div_seven_admissible hα
    ⟨by norm_num, le_rfl⟩ (max M (Real.exp (max 1 (22 * 40320 / β ^ 8))))
  refine ⟨τ, lt_of_le_of_lt (le_max_left _ _) hτB, hτ, fun k hk ↦ ?_⟩
  have hτ_ge := lt_of_le_of_lt (le_max_right M _) (hτB.trans_le (tau_mono hτ le_rfl hk))
  have hL := lt_log_of_exp hτ_ge; set L : ℝ := Real.log (τ k)
  have hL_pos := lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) hL
  have h8fact : (β * L) ^ 8 / 40320 ≤ τ k ^ β := by
    have hsum := (Finset.single_le_sum (f := fun i : ℕ ↦ (β * L) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (show 8 < 9 by decide))).trans
      (Real.sum_le_exp_of_nonneg (show 0 ≤ β * L by positivity) 9)
    rw [show (Nat.factorial 8 : ℝ) = 40320 by norm_num [Nat.factorial]] at hsum
    rwa [Real.rpow_def_of_pos (lt_trans (Real.exp_pos _) hτ_ge), mul_comm L β]
  have hmul : 22 * 40320 ≤ β ^ 8 * L := by
    linarith [(div_lt_iff₀ (pow_pos hβ_pos 8)).mp (lt_of_le_of_lt (le_max_right _ _) hL)]
  have h22_le : 22 * L ^ 7 ≤ τ k ^ β :=
    (by nlinarith [pow_nonneg hL_pos.le 7] : 22 * L ^ 7 ≤ (β * L) ^ 8 / 40320).trans h8fact
  have hexp_add_one : Real.exp (L ^ 7) + 1 ≤ Real.exp (L ^ 7 + 1) := by
    rw [Real.exp_add]; nlinarith [Real.exp_one_gt_d9, Real.one_le_exp (pow_nonneg hL_pos.le 7)]
  have h1_le_L7 := one_le_pow₀ (lt_of_le_of_lt (le_max_left _ _) hL).le (n := 7)
  rw [hrec k hk]; exact hexp_add_one.trans (Real.exp_le_exp.mpr (by linarith))

/-- **Erratum disproof for `\label{prop:gk}` (`\label{item:growth_k}`, `L994`):**
Whenever `exp (log (τ k) ^ 7) + 1 ≤ τ (k + 1)`, `(3 : ℝ) ^ k / τ k ≤ τ k / 3`, and `F`
satisfies `(S_c)(iii)` at `0`, no entire `g` satisfies both `(ii_k)(a)` on
`closure (collarDomain U τ (k + 1))` and the printed `L994` `τ_k` growth bound. -/
theorem prop_gk_tauk_growth_disproof
    {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) {k : ℕ} (hk : 2 ≤ k)
    (hk_growth : Real.exp (Real.log (τ k) ^ 7) + 1 ≤ τ (k + 1))
    (h3k : (3 : ℝ) ^ k / τ k ≤ τ k / 3)
    {F : ℂ → ℂ} (hF0 : ‖F 0 - (riemannMapInv U 0 + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) :
    ¬ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ z ∈ closure (collarDomain U τ (k + 1)),
        ‖(midRadius τ k : ℂ) * g ((F z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
          (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1)) ∧
      Complex.maxModulus g (τ k / 3) < Real.exp (Real.log (τ k) ^ 7) / midRadius τ k := by
  rintro ⟨g, hg, hiia, hiii⟩
  have hrk_gt1 := one_lt_midRadius hτ k; have hrk_pos : 0 < midRadius τ k := by linarith
  have hτk_pos := lt_trans zero_lt_one (one_lt_tau hτ (by omega : 1 ≤ k))
  have hτk1_gt1 := one_lt_tau hτ (by omega : 1 ≤ k + 1)
  let w₀ : ℂ := (F 0 - (τ k : ℂ)) / (midRadius τ k : ℂ)
  have hw₀_norm : ‖w₀‖ ≤ τ k / 3 := by
    rw [riemannMapInv_zero hU, zero_add] at hF0
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    exact (div_le_div_of_nonneg_right hF0.le hrk_pos.le).trans
      ((div_le_self (div_nonneg (by positivity) hτk_pos.le) hrk_gt1.le).trans h3k)
  have hg_le := Complex.norm_le_maxModulus_of_mem_closedBall hg
    (mem_closedBall_zero_iff.mpr hw₀_norm)
  have hiia0 := hiia 0 (subset_closure (subset_collarDomain hU hτ (k + 1)
    ((isNormalizedAnalyticDomain_iff U).1 hU).2.2.2.2))
  rw [riemannMapInv_zero hU, zero_add] at hiia0
  have h1 : 1 / τ (k + 1) < 1 := (div_lt_one (by linarith)).mpr hτk1_gt1
  have hlow : τ (k + 1) - 1 < midRadius τ k * ‖g w₀‖ := by
    have htri := norm_sub_norm_le (τ (k + 1) : ℂ) ((midRadius τ k : ℂ) * g w₀)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hrk_pos.le] at htri
    change ‖(midRadius τ k : ℂ) * g w₀ - (τ (k + 1) : ℂ)‖ < 1 / τ (k + 1) at hiia0; linarith
  have hup := (mul_lt_mul_of_pos_left (hg_le.trans_lt hiii) hrk_pos).trans_eq
    (mul_div_cancel₀ _ hrk_pos.ne'); linarith

/-- Non-vacuity witness for `prop_gk_tauk_growth_disproof`. -/
theorem prop_gk_tauk_growth_disproof_witness
    {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ ∧
      collarRadius τ 0 < riemannExtRadius U ∧
      (∀ k : ℕ, 1 ≤ k → Real.exp (Real.log (τ k) ^ 7) + 1 ≤ τ (k + 1)) ∧
      ∀ k : ℕ, 2 ≤ k →
        let F : ℂ → ℂ := fun z ↦ riemannMapInv U z + (τ k : ℂ)
        DifferentiableOn ℂ F (collarDomain U τ k) ∧
        (∀ z ∈ closure (collarDomain U τ k),
          ‖F z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) ∧
        ¬ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)),
            ‖(midRadius τ k : ℂ) * g ((F z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
              (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1)) ∧
          Complex.maxModulus g (τ k / 3) < Real.exp (Real.log (τ k) ^ 7) / midRadius τ k := by
  obtain ⟨T0, _, hρ0⟩ := collarRadius_zero_lt_riemannExtRadius hU α
  obtain ⟨T3, _, h3b⟩ := tau_three_pow_mul_log_lt_collarRadius hα
  obtain ⟨τ, hτM, hτ, hgrowth⟩ :=
    exists_admissible_exp_log_pow_seven_le hα (max (max T0 T3) (Real.exp 2))
  have hρ_lt := hρ0 τ hτ (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hτM)
  have h3_lt := h3b τ hτ (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hτM)
  have he2_lt := lt_of_le_of_lt (le_max_right _ _) hτM
  refine ⟨τ, hτ, hρ_lt, hgrowth, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (by omega); have hτk_pos := lt_trans zero_lt_one (one_lt_tau hτ hk1)
  have hsub : collarDomain U τ k ⊆ riemannMapExt U '' ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
    collarDomain_apply U τ k ▸ image_mono (ball_subset_ball
      (by linarith [collarRadius_anti hτ (Nat.zero_le k), riemannExtRadius_pos hU]))
  have h3k_le : (3 : ℝ) ^ k / τ k ≤ τ k / 3 := by
    have hlog2 := lt_log_of_exp (he2_lt.trans_le (tau_mono hτ le_rfl hk1))
    have h1 := le_mul_of_one_le_right (show (0 : ℝ) ≤ (3 : ℝ) ^ k / τ k by positivity)
      (by nlinarith only [hlog2] : 1 ≤ Real.log (τ k) ^ 2)
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
    exact (h1.trans (h3_lt k hk1).1.le).trans ((collarRadius_lt_one hτ k).le.trans
      (by linarith [hexp2.trans (he2_lt.trans_le (tau_mono hτ le_rfl hk1))]))
  refine ⟨(differentiableOn_riemannMapInv hU).mono hsub |>.add (differentiableOn_const _),
    fun _ _ ↦ by simp only [sub_self, norm_zero]; exact div_pos (by positivity) hτk_pos,
    prop_gk_tauk_growth_disproof hU hτ hk (hgrowth k hk1) h3k_le
      (by simp only [sub_self, norm_zero]; exact div_pos (by positivity) hτk_pos)⟩

end

end Papers.arxiv_2511_23343
