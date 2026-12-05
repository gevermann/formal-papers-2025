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
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Complex.PlanarHormander.DbarApprox
import PaperLib.Analysis.Complex.PlanarHormander.SingularWeight
import PaperLib.Analysis.Complex.SubharmonicGluing.Basic
import PaperLib.Analysis.Complex.SubharmonicGluing.Puncture
import PaperLib.Analysis.Complex.SubharmonicGluing.Radial
import PaperLib.Analysis.Complex.WarschawskiApprox
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Local Construction Lemma (`arXiv:2511.23343v1`, Section 3)

Formalization of Lemma 3.1 (`\label{lem:small_disks}` in `Boundaries_of_WD_v16.tex`,
`arXiv:2511.23343v1`), constructing an entire function `g : ℂ → ℂ` mapping small discs around
`a n` into a neighbourhood of `-A`, approximating `φ⁻¹ + τ` and its derivative on
`closedBall 0 (1 - κ * η)` for a near-circle conformal map `φ : 𝔻 → W`, and obeying a controlled
maximum-modulus bound for `R ≥ 3`, under standard Lean axioms.

## Main declarations

* `localConstS`, `localConstS_mem_Ioo`, `localConstD`, `one_lt_localConstD`: universal constants
  `s ∈ (0, 1)` and `D > 1`.
* `localErrE1`, `localErrE2` (with `_def` and `@[simp]` `_apply` lemmas): error scales `E₁`, `E₂`.
* `exists_entire_local_construction`: local construction lemma with repaired inverse-derivative
  target `(deriv φ 0)⁻¹ * ‖deriv φ 0‖` in `(L_2)(b)` and unconditional prefactor `E₁ * E₂` in
  `(L_3)`.
* `exists_entire_local_construction_of_err_le_one`: specialization under `E₁ * E₂ ≤ 1` yielding
  `maxModulus g R ≤ τ + R ^ (D / η * exp (1 / η))`.
* `local_lemma_unconjugated_deriv_disproof`, `local_lemma_unconditional_growth_disproof`:
  compiling counterexamples to the unconjugated derivative ratio in `(L_2)(b)` and the
  unconditional unprefactored growth bound in `(L_3)`.

## Formalization notes

1. `(L_2)(b)`: the preprint prints `|g'(z) - φ'(0)/|φ'(0)||`, whereas the proof approximates
   `φ⁻¹(z) + τ ≈ e^{-i t_φ} z + τ`, whose derivative is `e^{-i t_φ} = (deriv φ 0)⁻¹ * ‖deriv φ 0‖`.
   Refuted by `local_lemma_unconjugated_deriv_disproof`.
2. `(L_3)`: the proof omits `E₁ * E₂` without assuming `E₁ * E₂ ≤ 1`. For fixed `(κ, η)` and
   large `τ`, Schwarz's lemma refutes the unprefactored bound
   (`local_lemma_unconditional_growth_disproof`). Retaining `E₁ * E₂` holds unconditionally.
-/

namespace Papers.arxiv_2511_23343

open Metric Set MeasureTheory Filter Topology
open scoped ContDiff Laplacian

public section

/-! ### 1. Universal Constants and Error Quantities -/

private noncomputable def cutoffConst : ℝ :=
  Classical.choose Complex.exists_contDiff_cutoff_of_separated

private lemma cutoffConst_pos : 0 < cutoffConst :=
  (Classical.choose_spec Complex.exists_contDiff_cutoff_of_separated).1

private lemma exists_cutoff_with_const (Ω : ℕ → Set ℂ) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ j k : ℕ, j ≠ k → ∀ z ∈ Ω j, ∀ w ∈ Ω k, 4 * ε ≤ dist z w) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z : ℂ, χ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ k : ℕ, ∀ z ∈ Ω k, χ z = 1) ∧
      (∀ z : ℂ, z ∉ (⋃ k : ℕ, thickening ε (Ω k)) → χ z = 0) ∧
      tsupport (fderiv ℝ χ) ⊆ (⋃ k : ℕ, thickening ε (Ω k) \ Ω k) ∧
      ∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ cutoffConst / ε :=
  (Classical.choose_spec Complex.exists_contDiff_cutoff_of_separated).2 Ω ε hε hsep

/-- Universal shrinking constant `s ∈ (0, 1)` for the punctured attracting discs in the local
construction lemma. -/
noncomputable def localConstS : ℝ :=
  (5 / 6 : ℝ) * Real.exp (-192 * Real.exp 2)

/-- The shrinking constant `localConstS` lies strictly in `(0, 1)`. -/
theorem localConstS_mem_Ioo : localConstS ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨by unfold localConstS; positivity, ?_⟩
  have h1 : Real.exp (-192 * Real.exp 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.exp_pos 2])
  dsimp [localConstS]; linarith

/-- Universal numerical constant `D > 1` controlling the error factor `localErrE1`, the puncture
decay exponent in `(L_1)`, and the maximum-modulus growth exponent in `(L_3)`. -/
noncomputable def localConstD : ℝ :=
  max 384 (1600 * cutoffConst / localConstS)

/-- The numerical constant `localConstD` is strictly greater than `1`. -/
theorem one_lt_localConstD : 1 < localConstD :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- First error scale `E₁ = D * τ / (η^(3/2) * √κ)` in the local construction lemma. -/
noncomputable def localErrE1 (κ η τ : ℝ) : ℝ :=
  localConstD * τ / (η ^ ((3 : ℝ) / 2) * Real.sqrt κ)

/-- Unapplied definitional equation for `localErrE1`. -/
theorem localErrE1_def :
    localErrE1 = fun κ η τ ↦ localConstD * τ / (η ^ ((3 : ℝ) / 2) * Real.sqrt κ) := by rfl

@[simp]
theorem localErrE1_apply (κ η τ : ℝ) :
    localErrE1 κ η τ = localConstD * τ / (η ^ ((3 : ℝ) / 2) * Real.sqrt κ) := by rfl

/-- Second error scale `E₂ = exp (-(κ / 2) * exp (1 / η - κ / 2))` in the local construction
lemma. -/
noncomputable def localErrE2 (κ η : ℝ) : ℝ :=
  Real.exp (-(κ / 2) * Real.exp (1 / η - κ / 2))

/-- Unapplied definitional equation for `localErrE2`. -/
theorem localErrE2_def :
    localErrE2 = fun κ η ↦ Real.exp (-(κ / 2) * Real.exp (1 / η - κ / 2)) := by rfl

@[simp]
theorem localErrE2_apply (κ η : ℝ) :
    localErrE2 κ η = Real.exp (-(κ / 2) * Real.exp (1 / η - κ / 2)) := by rfl

private noncomputable def localIerr (κ η τ : ℝ) : ℝ :=
  (localConstS * η / 100) * localErrE1 κ η τ *
    Real.exp (-(1 / 2 : ℝ) * Real.exp (1 / η - κ / 2))

private noncomputable def localUhol (κ η : ℝ) : Set ℂ :=
  Metric.ball 0 (1 - κ * η / 4) ∪ {z : ℂ | 1 + κ * η / 4 < ‖z‖}

private lemma one_le_sqrt_pi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])

private lemma exp_half_le_localErrE2 {κ η : ℝ} (hκ : κ < 1 / 5) :
    Real.exp (-(1 / 2 : ℝ) * Real.exp (1 / η - κ / 2)) ≤ localErrE2 κ η := by
  rw [localErrE2_apply]; exact Real.exp_le_exp.mpr (by nlinarith [Real.exp_pos (1 / η - κ / 2)])

/-! ### 2. Extended Inverse Near-Circle Riemann Map Estimate -/

private lemma two_lt_log_inv_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-2))) :
    2 < Real.log (1 / ε) := by
  have hlt : Real.exp 2 < 1 / ε := (lt_div_iff₀ hε.1).mpr (by
    calc Real.exp 2 * ε < Real.exp 2 * Real.exp (-2) :=
          mul_lt_mul_of_pos_left hε.2 (Real.exp_pos 2)
      _ = 1 := by rw [← Real.exp_add]; simp)
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hlt

private lemma warschawski_extended_key_ineq {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-2))) :
    let r₀ : ℝ := 1 - ε
    let L : ℝ := Real.log (1 / ε)
    0 < r₀ ∧ r₀ < 1 ∧ 2 < L ∧
      r₀ * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) <
        ε * ((9 / 4 : ℝ) * L - 1) := by
  intro r₀ L
  have hε0 : 0 < ε := hε.1
  have hexp2 : (7 : ℝ) < Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hε_lt : ε < 1 / 7 := hε.2.trans (by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) hexp2)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hL_gt : 2 < L := two_lt_log_inv_of_mem_Ioo hε
  have hexp_ε : Real.exp ε < 7 / 6 := by
    have hadd := Real.add_one_lt_exp (neg_ne_zero.mpr hε0.ne')
    rw [Real.exp_neg] at hadd
    exact ((lt_inv_comm₀ (Real.exp_pos ε) (by linarith)).mpr (by linarith)).trans
      ((inv_strictAnti₀ (by norm_num) (by linarith : (6 / 7 : ℝ) < 1 - ε)).trans_eq (by norm_num))
  have hlog_cmp : Real.log ((1 + r₀) / (1 - r₀)) < 1 + L := by
    rw [show (1 + r₀) / (1 - r₀) = (2 - ε) / ε by dsimp [r₀]; field_simp [hε0.ne']; ring]
    have hlt1 := Real.log_lt_log (div_pos (by linarith) hε0)
      (div_lt_div_of_pos_right (by linarith : 2 - ε < 2) hε0)
    have hlog2 : Real.log 2 < 1 := by
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num)
        (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
    have hsplit : Real.log (2 / ε) = Real.log 2 + L := by
      dsimp [L]
      rw [show (2 : ℝ) / ε = 2 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hlog_nn : 0 ≤ Real.log ((1 + r₀) / (1 - r₀)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hr₀_lt)).mpr (by dsimp [r₀]; linarith))
  have hbracket_lt :
      1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀)) < 1 + 2 / 3 * (1 + L) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_cmp.le (show 0 ≤ 2 / Real.pi by positivity)
    have h2 := mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
        Real.pi_gt_three) (by linarith : 0 < 1 + L)
    linarith
  have hmain : r₀ * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) <
      (9 / 4 : ℝ) * L - 1 := by
    have h1 : r₀ * Real.exp ε < 7 / 6 := by
      linarith [mul_lt_mul' hr₀_lt.le hexp_ε (Real.exp_pos ε).le (by norm_num)]
    have h2 := (mul_lt_mul_of_pos_right h1 (show 0 < 1 + 2 / Real.pi *
      Real.log ((1 + r₀) / (1 - r₀)) by positivity)).trans
      (mul_lt_mul_of_pos_left hbracket_lt (by norm_num))
    linarith
  refine ⟨hr₀_pos, hr₀_lt, hL_gt, ?_⟩
  calc r₀ * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀)))
      = ε * (r₀ * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀)))) := by ring
    _ < ε * ((9 / 4 : ℝ) * L - 1) := mul_lt_mul_of_pos_left hmain hε0

private lemma norm_invFun_sub_unit_mul_id_lt_extended {W : Set ℂ} {φ : ℂ → ℂ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-2)))
    (hWo : IsOpen W) (hWsc : IsSimplyConnected W) (h0W : (0 : ℂ) ∈ W)
    (hfr : frontier W ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_bij : Set.BijOn φ (Metric.ball 0 1) W) (hφ0 : φ 0 = 0)
    {z : ℂ} (hz : ‖z‖ < 1 - (9 / 4 : ℝ) * ε * Real.log (1 / ε)) :
    z ∈ W ∧
      ‖Function.invFunOn φ (Metric.ball 0 1) z -
        ((deriv φ 0)⁻¹ * (‖deriv φ 0‖ : ℂ)) * z‖ < 3 * ε * Real.log (1 / ε) := by
  have hd0 : deriv φ 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_ball hφ_bij.injOn (mem_ball_self one_pos)
  have hd0_norm : 0 < ‖deriv φ 0‖ := norm_pos_iff.mpr hd0
  let u : ℂ := (deriv φ 0)⁻¹ * (‖deriv φ 0‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd0_norm.le,
      inv_mul_cancel₀ hd0_norm.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  let h : ℂ → ℂ := fun w ↦ φ (u * w)
  have hrot_bij : Set.BijOn (fun w : ℂ ↦ u * w) (Metric.ball 0 1) (Metric.ball 0 1) :=
    ⟨fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]; exact mem_ball_zero_iff.mp hw,
     fun _ _ _ _ heq ↦ mul_left_cancel₀ hu_ne heq,
     fun w hw ↦ ⟨u⁻¹ * w, by
       rw [mem_ball_zero_iff, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
       exact mem_ball_zero_iff.mp hw,
       by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]⟩⟩
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hφ_diff.comp ((differentiableOn_const u).mul differentiableOn_id) hrot_bij.mapsTo
  have hh_bij : Set.BijOn h (Metric.ball 0 1) W := hφ_bij.comp hrot_bij
  have hh0 : h 0 = 0 := by simp [h, hφ0]
  have hh_deriv : deriv h 0 = (‖deriv φ 0‖ : ℂ) := by
    have hdφ : HasDerivAt φ (deriv φ 0) (u * 0) := by
      simpa using
        (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hdrot : HasDerivAt (fun w : ℂ ↦ u * w) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
    rw [show h = φ ∘ fun w : ℂ ↦ u * w from rfl, (hdφ.comp 0 hdrot).deriv]
    dsimp [u]; field_simp [hd0]
  have hhd_im : (deriv h 0).im = 0 := by rw [hh_deriv]; simp
  have hhd_re : 0 < (deriv h 0).re := by rw [hh_deriv]; simpa using hd0_norm
  set r₀ : ℝ := 1 - ε
  set L : ℝ := Real.log (1 / ε)
  obtain ⟨hr₀_pos, hr₀_lt, hL_gt, hkey⟩ := warschawski_extended_key_ineq hε
  have hε0 : 0 < ε := hε.1
  have hr₀_mem : r₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨hr₀_pos.le, hr₀_lt⟩
  have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) r₀, ‖(w - z) - (h w - z)‖ < ‖w - z‖ := by
    intro w hw
    have hw_norm : ‖w‖ = r₀ := mem_sphere_zero_iff_norm.mp hw
    have hwar := Complex.norm_sub_id_le_of_frontier_subset_annulus hε0 hWo hWsc h0W hfr hh_diff
      hh_bij hh0 hhd_im hhd_re hr₀_mem (sphere_subset_closedBall hw)
    have hlt_gap : r₀ * ε * Real.exp ε * (1 + 2 / Real.pi * Real.log ((1 + r₀) / (1 - r₀))) <
        r₀ - ‖z‖ := by
      have : r₀ - (1 - (9 / 4 : ℝ) * ε * L) = ε * ((9 / 4 : ℝ) * L - 1) := by ring
      linarith
    calc ‖(w - z) - (h w - z)‖ = ‖h w - w‖ := by
          rw [show (w - z) - (h w - z) = -(h w - w) by ring, norm_neg]
      _ < r₀ - ‖z‖ := hwar.trans_lt hlt_gap
      _ ≤ ‖w - z‖ := by rw [← hw_norm]; exact norm_sub_norm_le w z
  obtain ⟨w, hw_ball, hw_zero⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff (analyticOnNhd_id.sub analyticOnNhd_const)
      (((hh_diff.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hr₀_lt)).sub
        analyticOnNhd_const) hsphere).mp
      ⟨z, mem_ball_zero_iff.mpr (by change ‖z‖ < 1 - ε; nlinarith), sub_self z⟩
  have hw_eq : h w = z := sub_eq_zero.mp hw_zero
  have hw_unit : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr₀_lt.le hw_ball
  have hinv_eq : Function.invFunOn φ (Metric.ball 0 1) z = u * w := by
    rw [← hw_eq]; exact hφ_bij.injOn.leftInvOn_invFunOn (hrot_bij.mapsTo hw_unit)
  refine ⟨hw_eq ▸ hh_bij.mapsTo hw_unit, ?_⟩
  rw [hinv_eq, show u * w - u * z = u * (w - z) by ring, norm_mul, hu_norm, one_mul,
    ← hw_eq, norm_sub_rev]
  exact (Complex.norm_sub_id_le_of_frontier_subset_annulus hε0 hWo hWsc h0W hfr hh_diff hh_bij
    hh0 hhd_im hhd_re hr₀_mem (ball_subset_closedBall hw_ball)).trans_lt
    (hkey.trans (by nlinarith))

/-! ### 3. Subharmonic Weight, Smooth Cutoff, and Measure Helpers -/

private lemma exists_local_subharmonic_weight {η ε : ℝ} {N : ℕ} {a : Fin N → ℂ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hε_pos : 0 < ε) (hε_lt : ε < η / 30)
    (ha_mem : ∀ n : Fin N, a n ∈ Complex.openAnnulusAt 0 (1 + η - ε) (1 + η + ε))
    (ha_disj : Pairwise fun m n ↦ Disjoint (Metric.ball (a m) (η / 5))
      (Metric.ball (a n) (η / 5))) :
    ∃ u : ℂ → EReal,
      Complex.IsPlurisubharmonicOn u Set.univ ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 + (3 / 5 : ℝ) * η → u z = (Real.exp (‖z‖ / η) : EReal)) ∧
      (∀ n : Fin N, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ z ∈ Metric.ball (a n) ((1 / 5 : ℝ) * δ * localConstS * η),
          u z ≤ ((-(1 / 192 : ℝ) * Real.exp (1 / η) * Real.log (1 / δ) : ℝ) : EReal)) ∧
      (∀ z : ℂ, 1 + 3 * η ≤ ‖z‖ →
        u z = ((2 * Real.exp 3 / η * Real.exp (1 / η) *
          Real.log (‖z‖ / (1 + 2 * η)) : ℝ) : EReal)) := by
  classical
  let h0 : ℝ → ℝ := fun r ↦ Real.exp (r / η)
  let u0 : ℂ → ℝ := fun z ↦ h0 ‖z‖
  let rp : ℝ := (1 / 6 : ℝ) * η
  let mp : ℝ := Real.exp (1 / η) / η ^ 2
  have hrp_pos : 0 < rp := by positivity
  have hh0_c2 : ContDiff ℝ 2 h0 := Real.contDiff_exp.comp (contDiff_id.div_const η)
  have hdh0 : ∀ r : ℝ, deriv h0 r = Real.exp (r / η) / η := fun r ↦ by
    rw [show deriv h0 r = deriv (fun x : ℝ ↦ Real.exp (x / η)) r from rfl,
      (((hasDerivAt_id' r).div_const η).exp).deriv]; ring
  have hd2h0 : ∀ r : ℝ, deriv (deriv h0) r = Real.exp (r / η) / η ^ 2 := fun r ↦ by
    rw [show deriv h0 = fun x : ℝ ↦ Real.exp (x / η) / η from funext hdh0,
      ((((hasDerivAt_id' r).div_const η).exp).div_const η).deriv]; ring
  have hu0_psh : Complex.IsPlurisubharmonicOn (fun z : ℂ ↦ (u0 z : EReal)) Set.univ :=
    Complex.isPlurisubharmonicOn_radial_of_laplacian_nonneg
      hh0_c2.continuous.continuousOn hh0_c2.contDiffOn fun r _ ↦ by
        rw [hd2h0 r, hdh0 r]; positivity
  have hcb_ann : ∀ n : Fin N, ∀ z ∈ Metric.closedBall (a n) rp,
      1 + (3 / 5 : ℝ) * η < ‖z‖ ∧ ‖z‖ < 1 + (7 / 5 : ℝ) * η := by
    intro n z hz
    have hna := Complex.mem_openAnnulusAt.mp (ha_mem n); rw [sub_zero] at hna
    have hdist : ‖z - a n‖ ≤ rp := mem_closedBall_iff_norm.mp hz
    have hlo : ‖a n‖ - rp ≤ ‖z‖ := by
      have := norm_sub_norm_le (a n) z; rw [norm_sub_rev] at this; linarith
    have hhi : ‖z‖ ≤ ‖a n‖ + rp := by
      have := norm_add_le (z - a n) (a n); rw [sub_add_cancel] at this; linarith
    dsimp [rp] at hlo hhi; constructor <;> linarith
  have hdisj_cb : Pairwise fun m n ↦
      Disjoint (Metric.closedBall (a m) rp) (Metric.closedBall (a n) rp) := fun _ _ hmn ↦
    (ha_disj hmn).mono (closedBall_subset_ball (by dsimp [rp]; linarith))
      (closedBall_subset_ball (by dsimp [rp]; linarith))
  have hu0_c2 : ∀ n : Fin N, ContDiffOn ℝ 2 u0 (Metric.ball (a n) rp) := fun n z hz ↦
    (hh0_c2.contDiffAt.comp z (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by
      have := (hcb_ann n z (ball_subset_closedBall hz)).1; linarith)))).contDiffWithinAt
  have hu0_lap : ∀ n : Fin N, ∀ z ∈ Metric.ball (a n) rp, mp ≤ Δ u0 z := by
    intro n z hz
    have h1lt : 1 < ‖z‖ := by have := (hcb_ann n z (ball_subset_closedBall hz)).1; linarith
    rw [Complex.laplacian_comp_norm_complex_eq hh0_c2.contDiffAt
      (norm_ne_zero_iff.mp (by linarith)), hd2h0 ‖z‖, hdh0 ‖z‖]
    have h1 : mp ≤ Real.exp (‖z‖ / η) / η ^ 2 :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right h1lt.le hη_pos.le)) (sq_nonneg η)
    linarith [show 0 ≤ Real.exp (‖z‖ / η) / η / ‖z‖ by positivity]
  obtain ⟨hu1_psh, hu1_out, hu1_in⟩ :=
    Complex.punctureLemma_fin_of_contDiffOn (u := u0) (a := a) (r := fun _ ↦ rp)
      (m := fun _ ↦ mp) (fun _ ↦ hrp_pos) (fun _ ↦ by positivity) hdisj_cb
      (hh0_c2.continuous.comp continuous_norm) hu0_psh hu0_c2 hu0_lap
  let u1 : ℂ → EReal := Complex.puncturePotential u0 a (fun _ ↦ rp) (fun _ ↦ mp)
  have hu1_eq_u0_of_out : ∀ z : ℂ,
      (‖z‖ ≤ 1 + (3 / 5 : ℝ) * η ∨ 1 + (7 / 5 : ℝ) * η ≤ ‖z‖) → u1 z = (u0 z : EReal) :=
    fun z hz ↦ hu1_out z fun n hmem ↦ by
      have h := hcb_ann n z (ball_subset_closedBall hmem); rcases hz with h1 | h2 <;> linarith
  let Cv : ℝ := 2 * Real.exp 3 / η * Real.exp (1 / η)
  let v : ℂ → ℝ := fun z ↦ Cv * Real.log (‖z‖ / (1 + 2 * η))
  let U1 : Set ℂ := Metric.ball (0 : ℂ) (1 + 3 * η)
  let U2 : Set ℂ := {z : ℂ | 1 + 2 * η < ‖z‖}
  have hU_cover : U1 ∪ U2 = Set.univ := by
    ext z; simp only [mem_union, mem_univ, iff_true, U1, U2, mem_ball_zero_iff, Set.mem_ofPred_eq]
    exact lt_or_ge ‖z‖ (1 + 3 * η) |>.imp_right fun h ↦ by linarith
  have hv_psh : Complex.IsPlurisubharmonicOn (fun z : ℂ ↦ (v z : EReal)) U2 := by
    let g : ℝ → ℝ := fun t ↦ Cv * (t - Real.log (1 + 2 * η))
    have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      dsimp [g]
      have : a * (Cv * (x - Real.log (1 + 2 * η))) + b * (Cv * (y - Real.log (1 + 2 * η))) =
          Cv * (a * x + b * y - (a + b) * Real.log (1 + 2 * η)) := by ring
      rw [this, hab, one_mul]⟩
    have hbase := (Complex.isPlurisubharmonicOn_comp_log_norm_of_convexOn_univ hg_conv).mono
      (show U2 ⊆ ({(0 : ℂ)}ᶜ) from fun z hz h0 ↦ by
        rw [mem_singleton_iff] at h0; subst h0
        simp only [U2, Set.mem_ofPred_eq, norm_zero] at hz; linarith)
    refine hbase.congr fun z hz ↦ congrArg ((↑) : ℝ → EReal) ?_
    have hz_pos : 0 < ‖z‖ := by have : 1 + 2 * η < ‖z‖ := hz; linarith
    dsimp [v, g]; rw [Real.log_div hz_pos.ne' (by positivity)]
  have hlim1 : ∀ ζ ∈ U1 ∩ frontier U2,
      Filter.limsup (fun z : ℂ ↦ (v z : EReal)) (𝓝[U2] ζ) ≤ u1 ζ := by
    intro ζ ⟨_, hζ_cl, hζ_nint⟩
    have hζ_ge : 1 + 2 * η ≤ ‖ζ‖ :=
      closure_minimal (show U2 ⊆ {z : ℂ | 1 + 2 * η ≤ ‖z‖} from
        fun _ hz ↦ show 1 + 2 * η ≤ ‖_‖ from le_of_lt hz)
        (isClosed_le continuous_const continuous_norm) hζ_cl
    have hζ_norm : ‖ζ‖ = 1 + 2 * η := le_antisymm (by
      by_contra! hgt
      exact hζ_nint (by rwa [(isOpen_lt continuous_const continuous_norm).interior_eq])) hζ_ge
    have hv_cont : ContinuousAt (fun z : ℂ ↦ (v z : EReal)) ζ :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.comp
        ((continuousAt_const.mul ((Real.continuousAt_log (by
          rw [hζ_norm]; positivity)).comp (continuous_norm.continuousAt.div_const _))))
    have : (𝓝[U2] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hζ_cl
    rw [(hv_cont.tendsto.mono_left nhdsWithin_le_nhds).limsup_eq,
      hu1_eq_u0_of_out ζ (Or.inr (by linarith)),
      show v ζ = 0 by dsimp [v]; rw [hζ_norm, div_self (by positivity), Real.log_one, mul_zero]]
    exact EReal.coe_le_coe_iff.mpr (Real.exp_pos _).le
  have hlim2 : ∀ ζ ∈ U2 ∩ frontier U1, Filter.limsup u1 (𝓝[U1] ζ) ≤ (v ζ : EReal) := by
    intro ζ ⟨_, hζ_cl, hζ_nint⟩
    have hζ_norm : ‖ζ‖ = 1 + 3 * η := le_antisymm
      (by simpa [U1, closure_ball (0 : ℂ) (show 1 + 3 * η ≠ 0 by linarith),
        mem_closedBall_zero_iff] using hζ_cl)
      (by by_contra! hlt
          exact hζ_nint (by simpa [U1, isOpen_ball.interior_eq, mem_ball_zero_iff] using hlt))
    have hev : u1 =ᶠ[𝓝[U1] ζ] fun z ↦ (u0 z : EReal) := by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (by simp only [Set.mem_ofPred_eq, hζ_norm]; linarith :
          ζ ∈ {z : ℂ | 1 + (7 / 5 : ℝ) * η < ‖z‖}))] with z hz
      exact hu1_eq_u0_of_out z (Or.inr (le_of_lt hz))
    have : (𝓝[U1] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hζ_cl
    have hu0_tend : Tendsto (fun z : ℂ ↦ (u0 z : EReal)) (𝓝[U1] ζ) (𝓝 (u0 ζ : EReal)) :=
      ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.comp
        (hh0_c2.continuous.comp continuous_norm).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    rw [Filter.limsup_congr hev, hu0_tend.limsup_eq, EReal.coe_le_coe_iff]
    have hlog_ge : η / 2 ≤ Real.log ((1 + 3 * η) / (1 + 2 * η)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < (1 + 3 * η) / (1 + 2 * η) by positivity)
      have h2 : 1 - ((1 + 3 * η) / (1 + 2 * η))⁻¹ = η / (1 + 3 * η) := by
        field_simp [show (1 + 2 * η : ℝ) ≠ 0 by linarith, show (1 + 3 * η : ℝ) ≠ 0 by linarith]
        ring
      linarith [div_le_div_of_nonneg_left hη_pos.le (show 0 < 1 + 3 * η by positivity)
        (by linarith : 1 + 3 * η ≤ 2)]
    have hu0_eq : u0 ζ = Real.exp 3 * Real.exp (1 / η) := by
      dsimp [u0, h0]; rw [hζ_norm, show (1 + 3 * η) / η = 3 + 1 / η by
        field_simp [hη_pos.ne']; ring, Real.exp_add]
    have hv_eq : v ζ = Real.exp 3 * Real.exp (1 / η) *
        (2 / η * Real.log ((1 + 3 * η) / (1 + 2 * η))) := by dsimp [v, Cv]; rw [hζ_norm]; ring
    have hfac : 1 ≤ 2 / η * Real.log ((1 + 3 * η) / (1 + 2 * η)) := by
      have := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ 2 / η by positivity)
      have hsimp : 2 / η * (η / 2) = 1 := by field_simp [hη_pos.ne']
      linarith
    rw [hu0_eq, hv_eq]; exact le_mul_of_one_le_right (by positivity) hfac
  let u : ℂ → EReal := fun z ↦
    if z ∈ U1 then (if z ∈ U2 then max (u1 z) (v z : EReal) else u1 z) else (v z : EReal)
  refine ⟨u, hU_cover ▸ Complex.isPlurisubharmonicOn_gluing isOpen_ball
    (isOpen_lt continuous_const continuous_norm) (hu1_psh.mono (subset_univ _)) hv_psh hlim1 hlim2,
    ?_, ?_, ?_⟩
  · intro z hz
    simp only [u, show z ∈ U1 by simp only [U1, mem_ball_zero_iff]; linarith,
      show z ∉ U2 by simp only [U2, Set.mem_ofPred_eq, not_lt]; linarith, ↓reduceIte]
    exact hu1_eq_u0_of_out z (Or.inl hz)
  · intro n δ hδ z hz
    have hδ0 : 0 < δ := hδ.1
    have hs_pos : 0 < localConstS := localConstS_mem_Ioo.1
    let δ' : ℝ := (6 / 5 : ℝ) * localConstS * δ
    have h65s : (6 / 5 : ℝ) * localConstS = Real.exp (-192 * Real.exp 2) := by
      dsimp [localConstS]; ring
    have hδ'_mem : δ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by
      have h1 : (6 / 5 : ℝ) * localConstS < 1 := by
        rw [h65s]; exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.exp_pos 2])
      dsimp [δ']; nlinarith [hδ.2]⟩
    have hz_ball' : z ∈ Metric.ball (a n) (δ' * rp) := by
      rwa [show δ' * rp = (1 / 5 : ℝ) * δ * localConstS * η by dsimp [δ', rp]; ring]
    have hz_norm := (hcb_ann n z (ball_subset_closedBall (Metric.ball_subset_ball
      (by nlinarith [hδ'_mem.2]) hz_ball'))).2
    simp only [u, show z ∈ U1 by simp only [U1, mem_ball_zero_iff]; linarith,
      show z ∉ U2 by simp only [U2, Set.mem_ofPred_eq, not_lt]; linarith, ↓reduceIte]
    have hsup_le : sSup (u0 '' Metric.closedBall (a n) rp) ≤ Real.exp (1 / η) * Real.exp 2 := by
      refine csSup_le ((nonempty_closedBall.mpr hrp_pos.le).image u0) ?_
      rintro _ ⟨w, hw, rfl⟩
      dsimp [u0, h0]; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ((div_le_iff₀ hη_pos).mpr ?_)
      have : (1 / η + 2) * η = 1 + 2 * η := by field_simp [hη_pos.ne']
      linarith [(hcb_ann n w hw).2]
    have hcoeff : (3 / 16 : ℝ) * rp ^ 2 * mp = (1 / 192 : ℝ) * Real.exp (1 / η) := by
      dsimp [rp, mp]; field_simp [hη_pos.ne']; ring
    have hlog_eq : Real.log (1 / δ') = 192 * Real.exp 2 + Real.log (1 / δ) := by
      have hdiv : 1 / δ' = Real.exp (192 * Real.exp 2) * (1 / δ) := by
        dsimp [δ']
        rw [mul_assoc, ← mul_assoc (6 / 5 : ℝ), h65s,
          show (-192 : ℝ) * Real.exp 2 = -(192 * Real.exp 2) by ring, Real.exp_neg]
        field_simp [hδ0.ne', (Real.exp_pos (192 * Real.exp 2)).ne']
      rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    exact (hu1_in n δ' hδ'_mem z hz_ball').trans (EReal.coe_le_coe_iff.mpr (by
      rw [hcoeff, hlog_eq]; linarith))
  · intro z hz
    simp only [u, show z ∉ U1 by simp only [U1, mem_ball_zero_iff, not_lt]; exact hz,
      ↓reduceIte, v, Cv]

private lemma norm_conjWirtingerDeriv_ofReal_le {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (z : ℂ) :
    ‖TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ)) z 1‖ ≤ ‖fderiv ℝ χ z‖ := by
  have hfd : fderiv ℝ (fun w : ℂ ↦ (χ w : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ χ z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (hχ.differentiable one_ne_zero z).hasFDerivAt).fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, hfd]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, mul_one]
  have h1 : ‖(fderiv ℝ χ z 1 : ℂ)‖ ≤ ‖fderiv ℝ χ z‖ := by
    rw [Complex.norm_real]; simpa using (fderiv ℝ χ z).le_opNorm (1 : ℂ)
  have h2 : ‖Complex.I * (fderiv ℝ χ z Complex.I : ℂ)‖ ≤ ‖fderiv ℝ χ z‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    simpa using (fderiv ℝ χ z).le_opNorm Complex.I
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  linarith [norm_add_le (fderiv ℝ χ z 1 : ℂ) (Complex.I * (fderiv ℝ χ z Complex.I : ℂ))]

private lemma volume_real_closedBall_sdiff_ball {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    volume.real (Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁) =
      Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
  have hsub : Metric.ball (0 : ℂ) r₁ ⊆ Metric.closedBall (0 : ℂ) r₂ :=
    (Metric.ball_subset_ball h12).trans ball_subset_closedBall
  have hfin : volume (Metric.ball (0 : ℂ) r₁) ≠ ⊤ := by rw [Complex.volume_ball]; finiteness
  have hfin2 : volume (Metric.closedBall (0 : ℂ) r₂) ≠ ⊤ := by
    rw [Complex.volume_closedBall]; finiteness
  rw [Measure.real, measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfin2, Complex.volume_closedBall,
    Complex.volume_ball]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi,
    ENNReal.toReal_ofReal hr₁, ENNReal.toReal_ofReal (hr₁.trans h12)]
  ring

private lemma exists_local_cutoff {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    let Sann : Set ℂ := Metric.closedBall 0 (1 + κ * η / 2) \ Metric.ball 0 (1 - κ * η / 2)
    ∃ χ : ℂ → ℝ,
      ContDiff ℝ 1 χ ∧ (∀ z : ℂ, χ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 - κ * η / 2 → χ z = 1) ∧
      (∀ z : ℂ, 1 + κ * η / 2 ≤ ‖z‖ → χ z = 1) ∧
      (∀ z : ℂ, z ∉ localUhol κ η → χ z = 0) ∧
      tsupport (fderiv ℝ χ) ⊆ localUhol κ η ∧
      tsupport (fderiv ℝ χ) ⊆ Sann ∧
      (∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ 4 * cutoffConst / (κ * η)) := by
  intro Sann
  let Ω : ℕ → Set ℂ := fun k ↦
    if k = 0 then Metric.closedBall 0 (1 - κ * η / 2)
    else if k = 1 then {z : ℂ | 1 + κ * η / 2 ≤ ‖z‖} else ∅
  have hsep : ∀ j k : ℕ, j ≠ k → ∀ z ∈ Ω j, ∀ w ∈ Ω k, 4 * (κ * η / 4) ≤ dist z w := by
    intro j k hjk z hz w hw
    rcases j with _ | _ | j
    · rcases k with _ | _ | k
      · exact absurd rfl hjk
      · simp only [Ω, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          mem_closedBall_zero_iff, Set.mem_ofPred_eq] at hz hw
        have := norm_sub_norm_le w z; rw [dist_eq_norm, norm_sub_rev]; linarith
      · simp [Ω] at hw
    · rcases k with _ | _ | k
      · simp only [Ω, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          mem_closedBall_zero_iff, Set.mem_ofPred_eq] at hz hw
        have := norm_sub_norm_le z w; rw [dist_eq_norm]; linarith
      · exact absurd rfl hjk
      · simp [Ω] at hw
    · simp [Ω] at hz
  obtain ⟨χ, hχ_inf, hχ_mem, hχ_one, hχ_zero, hχ_supp, hχ_grad⟩ :=
    exists_cutoff_with_const Ω (by positivity : 0 < κ * η / 4) hsep
  have htri_le : ∀ z y : ℂ, ‖z‖ ≤ ‖y‖ + dist z y := fun z y ↦ by
    have := norm_add_le (z - y) y; rw [sub_add_cancel, ← dist_eq_norm] at this; linarith
  have hthick_sub : (⋃ k : ℕ, thickening (κ * η / 4) (Ω k)) ⊆ localUhol κ η := by
    rintro z ⟨_, ⟨k, rfl⟩, hz⟩
    obtain ⟨y, hy, hdist⟩ := mem_thickening_iff.mp hz
    rcases k with _ | _ | k
    · simp only [Ω, ↓reduceIte, mem_closedBall_zero_iff] at hy
      exact Or.inl (mem_ball_zero_iff.mpr (by linarith [htri_le z y]))
    · simp only [Ω, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Set.mem_ofPred_eq] at hy
      exact Or.inr (show 1 + κ * η / 4 < ‖z‖ by
        have := norm_sub_norm_le y z; rw [← dist_eq_norm, dist_comm] at this; linarith)
    · simp [Ω] at hy
  have hdiff_sub : (⋃ k : ℕ, thickening (κ * η / 4) (Ω k) \ Ω k) ⊆ Sann := by
    rintro z ⟨_, ⟨k, rfl⟩, hz_th, hz_not⟩
    obtain ⟨y, hy, hdist⟩ := mem_thickening_iff.mp hz_th
    rcases k with _ | _ | k
    · simp only [Ω, ↓reduceIte, mem_closedBall_zero_iff, not_le] at hy hz_not
      exact ⟨mem_closedBall_zero_iff.mpr (by linarith [htri_le z y]),
        by simp only [mem_ball_zero_iff, not_lt]; exact hz_not.le⟩
    · simp only [Ω, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Set.mem_ofPred_eq,
        not_le] at hy hz_not
      exact ⟨mem_closedBall_zero_iff.mpr hz_not.le, by
        simp only [mem_ball_zero_iff, not_lt]
        have := norm_sub_norm_le y z; rw [← dist_eq_norm, dist_comm] at this; linarith⟩
    · simp [Ω] at hy
  exact ⟨χ, hχ_inf.of_le (by simp), hχ_mem,
    fun z hz ↦ hχ_one 0 z (by simpa [Ω, mem_closedBall_zero_iff] using hz),
    fun z hz ↦ hχ_one 1 z (by simpa [Ω] using hz),
    fun z hz ↦ hχ_zero z fun hm ↦ hz (hthick_sub hm),
    hχ_supp.trans ((iUnion_mono fun _ ↦ sdiff_subset).trans hthick_sub),
    hχ_supp.trans hdiff_sub, fun z ↦ (hχ_grad z).trans_eq (by ring)⟩

/-! ### 4. Factored `∂̄`-Estimate Helpers and Main Local Construction Theorem -/

private lemma local_dbar_integral_bound {κ η τ : ℝ} {χ : ℂ → ℝ} {h : ℂ → ℂ} {u : ℂ → EReal}
    (hκ0 : 0 < κ) (hκ_lt : κ < 1 / 5) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hτ_pos : 0 < τ)
    (hχ_c1 : ContDiff ℝ 1 χ)
    (hχ_supp_U : tsupport (fderiv ℝ χ) ⊆ localUhol κ η)
    (hχ_supp_S : tsupport (fderiv ℝ χ) ⊆
      Metric.closedBall 0 (1 + κ * η / 2) \ Metric.ball 0 (1 - κ * η / 2))
    (hχ_grad : ∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ 4 * cutoffConst / (κ * η))
    (hh_hol : DifferentiableOn ℂ h (localUhol κ η))
    (hh_bound : ∀ z : ℂ, ‖h z‖ ≤ 2 * τ)
    (hu_inner : ∀ z : ℂ, ‖z‖ ≤ 1 + (3 / 5 : ℝ) * η → u z = (Real.exp (‖z‖ / η) : EReal)) :
    let dbarH : ℂ → ℂ := fun z ↦ TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ)) z 1 * h z
    (∀ᵐ z ∂volume, u z = ⊥ → dbarH z = 0) ∧
    Integrable (fun z : ℂ ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u z).toReal)) volume ∧
    2⁻¹ * ∫ z : ℂ, ‖dbarH z‖ ^ 2 * Real.exp (-(u z).toReal) ≤ localIerr κ η τ ^ 2 := by
  intro dbarH
  let Sann : Set ℂ := Metric.closedBall 0 (1 + κ * η / 2) \ Metric.ball 0 (1 - κ * η / 2)
  have hUhol_open : IsOpen (localUhol κ η) :=
    isOpen_ball.union (isOpen_lt continuous_const continuous_norm)
  have hdbar_zero_out : ∀ z : ℂ, z ∉ Sann → dbarH z = 0 := fun z hz ↦ by
    have hf0 : fderiv ℝ χ z = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (hχ_supp_S hm)).self_of_nhds
    have h0 := norm_conjWirtingerDeriv_ofReal_le hχ_c1 z
    rw [hf0, norm_zero] at h0; simp [dbarH, norm_le_zero_iff.mp h0]
  have hu_on_Sann : ∀ z ∈ Sann,
      u z = (Real.exp (‖z‖ / η) : EReal) ∧ Real.exp (1 / η - κ / 2) ≤ (u z).toReal := fun z hz ↦ by
    have hhi : ‖z‖ ≤ 1 + κ * η / 2 := mem_closedBall_zero_iff.mp hz.1
    have hlo : 1 - κ * η / 2 ≤ ‖z‖ := by
      have := hz.2; simp only [mem_ball_zero_iff, not_lt] at this; exact this
    have hu_eq := hu_inner z (by nlinarith)
    refine ⟨hu_eq, ?_⟩
    rw [hu_eq, EReal.toReal_coe]
    refine Real.exp_le_exp.mpr ((le_div_iff₀ hη_pos).mpr ?_)
    have : (1 / η - κ / 2) * η = 1 - κ * η / 2 := by field_simp [hη_pos.ne']
    linarith
  have hg_bot : ∀ᵐ z ∂volume, u z = ⊥ → dbarH z = 0 := Filter.Eventually.of_forall fun z hbot ↦ by
    by_cases hz : z ∈ Sann
    · exfalso; rw [(hu_on_Sann z hz).1] at hbot; exact EReal.coe_ne_bot _ hbot
    · exact hdbar_zero_out z hz
  let M_int : ℝ := (4 * cutoffConst / (κ * η) * (2 * τ)) ^ 2 *
    Real.exp (-Real.exp (1 / η - κ / 2))
  have hSann_meas : MeasurableSet Sann := measurableSet_closedBall.diff measurableSet_ball
  have hpointwise : ∀ z : ℂ,
      ‖dbarH z‖ ^ 2 * Real.exp (-(u z).toReal) ≤ Sann.indicator (fun _ ↦ M_int) z := fun z ↦ by
    by_cases hz : z ∈ Sann
    · rw [indicator_of_mem hz]
      have hd_le : ‖dbarH z‖ ≤ 4 * cutoffConst / (κ * η) * (2 * τ) := by
        dsimp [dbarH]; rw [norm_mul]
        exact mul_le_mul ((norm_conjWirtingerDeriv_ofReal_le hχ_c1 z).trans (hχ_grad z))
          (hh_bound z) (norm_nonneg _) (by have := cutoffConst_pos; positivity)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hd_le 2)
        (Real.exp_le_exp.mpr (neg_le_neg (hu_on_Sann z hz).2)) (Real.exp_pos _).le (sq_nonneg _)
    · rw [indicator_of_notMem hz, hdbar_zero_out z hz]; simp
  have hind_int : Integrable (Sann.indicator fun _ : ℂ ↦ M_int) volume :=
    (integrableOn_const (ne_top_of_le_ne_top (by rw [Complex.volume_closedBall]; finiteness)
      (measure_mono sdiff_subset))).integrable_indicator hSann_meas
  have hfun_meas : AEStronglyMeasurable
      (fun z : ℂ ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u z).toReal)) volume := by
    have heq : (fun z : ℂ ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u z).toReal)) =
        Sann.indicator (fun z : ℂ ↦ ‖dbarH z‖ ^ 2 * Real.exp (-Real.exp (‖z‖ / η))) := by
      ext z; by_cases hz : z ∈ Sann
      · rw [indicator_of_mem hz, (hu_on_Sann z hz).1, EReal.toReal_coe]
      · rw [indicator_of_notMem hz, hdbar_zero_out z hz]; simp
    rw [heq]
    have hχ_c : ContDiff ℝ 1 (fun w : ℂ ↦ (χ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_c1
    have hdbar_cont : Continuous (fun z : ℂ ↦
        TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (χ w : ℂ)) z 1) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (hχ_c.contDiffAt.conjWirtingerDeriv_apply (m := 0) (by norm_num) 1).continuousAt
    have hdbarH_meas : AEStronglyMeasurable dbarH volume := by
      have hind_d : dbarH = (localUhol κ η).indicator dbarH := by
        ext z; by_cases hz : z ∈ localUhol κ η
        · simp [indicator_of_mem hz]
        · simp only [indicator_of_notMem hz]
          have hf0 : fderiv ℝ χ z = 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (hχ_supp_U hm)).self_of_nhds
          have h0 := norm_conjWirtingerDeriv_ofReal_le hχ_c1 z
          rw [hf0, norm_zero] at h0; simp [dbarH, norm_le_zero_iff.mp h0]
      rw [hind_d]
      exact (aestronglyMeasurable_indicator_iff hUhol_open.measurableSet).mpr
        ((hdbar_cont.continuousOn.mul hh_hol.continuousOn).aestronglyMeasurable
          hUhol_open.measurableSet)
    exact ((hdbarH_meas.norm.pow 2).mul (Real.continuous_exp.comp
      (Real.continuous_exp.comp (continuous_norm.div_const η)).neg).aestronglyMeasurable).indicator
      hSann_meas
  have hg_int : Integrable (fun z : ℂ ↦ ‖dbarH z‖ ^ 2 * Real.exp (-(u z).toReal)) volume :=
    hind_int.mono' hfun_meas (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpointwise z)
  refine ⟨hg_bot, hg_int, ?_⟩
  have hint_le : ∫ z : ℂ, ‖dbarH z‖ ^ 2 * Real.exp (-(u z).toReal) ≤ M_int * volume.real Sann :=
    (integral_mono hg_int hind_int hpointwise).trans_eq
      (by rw [integral_indicator_const _ hSann_meas, smul_eq_mul, mul_comm])
  have hvol : volume.real Sann = 2 * Real.pi * (κ * η) := by
    rw [volume_real_closedBall_sdiff_ball (by nlinarith) (by nlinarith)]; ring
  have hpi_sq : 64 * Real.pi * cutoffConst ^ 2 ≤ (localConstS * localConstD / 100) ^ 2 := by
    have hD_cut : 16 * cutoffConst ≤ localConstS * localConstD / 100 := by
      have := (div_le_iff₀ localConstS_mem_Ioo.1).mp (le_max_right 384
        (1600 * cutoffConst / localConstS))
      dsimp [localConstD] at this ⊢; linarith
    exact (by nlinarith [Real.pi_lt_four, sq_nonneg cutoffConst] :
      64 * Real.pi * cutoffConst ^ 2 ≤ (16 * cutoffConst) ^ 2).trans
      (pow_le_pow_left₀ (by have := cutoffConst_pos; positivity) hD_cut 2)
  have hIerr_sq : localIerr κ η τ ^ 2 = (localConstS * localConstD / 100) ^ 2 *
      (τ ^ 2 / (κ * η)) * Real.exp (-Real.exp (1 / η - κ / 2)) := by
    dsimp [localIerr, localErrE1]
    have hη_rpow : (η ^ ((3 : ℝ) / 2)) ^ 2 = η ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη_pos.le]; norm_num
    have hsq_exp : Real.exp (-(1 / 2 : ℝ) * Real.exp (1 / η - κ / 2)) ^ 2 =
        Real.exp (-Real.exp (1 / η - κ / 2)) := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow,
      hη_rpow, Real.sq_sqrt hκ0.le, hsq_exp]
    field_simp [hη_pos.ne', hκ0.ne']
  calc 2⁻¹ * ∫ z : ℂ, ‖dbarH z‖ ^ 2 * Real.exp (-(u z).toReal)
      ≤ 2⁻¹ * (M_int * volume.real Sann) := mul_le_mul_of_nonneg_left hint_le (by norm_num)
    _ = (64 * Real.pi * cutoffConst ^ 2) * (τ ^ 2 / (κ * η)) *
          Real.exp (-Real.exp (1 / η - κ / 2)) := by
        dsimp [M_int]; rw [hvol]; field_simp [hκ0.ne', hη_pos.ne']; ring
    _ ≤ (localConstS * localConstD / 100) ^ 2 * (τ ^ 2 / (κ * η)) *
          Real.exp (-Real.exp (1 / η - κ / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_sq (by positivity))
          (Real.exp_pos _).le
    _ = localIerr κ η τ ^ 2 := hIerr_sq.symm

private lemma local_inner_err_bound {κ η τ : ℝ} {χ : ℂ → ℝ} {h g : ℂ → ℂ} {u : ℂ → EReal}
    (hκ0 : 0 < κ) (hκ_lt : κ < 1 / 5) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hτ_pos : 0 < τ)
    (hχ_in : ∀ z : ℂ, ‖z‖ ≤ 1 - κ * η / 2 → χ z = 1)
    (hu_inner : ∀ z : ℂ, ‖z‖ ≤ 1 + (3 / 5 : ℝ) * η → u z = (Real.exp (‖z‖ / η) : EReal))
    (hg_err : ∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) →
      (∀ w ∈ Metric.ball z r, χ w = 1) → (∀ w ∈ Metric.ball z r, w ∈ localUhol κ η) →
      ∀ Mu : ℝ, 0 ≤ Mu → (∀ w ∈ Metric.ball z r, u w ≠ ⊥ → Real.exp (2⁻¹ * (u w).toReal) ≤ Mu) →
      ‖g z - h z‖ ≤ (3 + 2 * ‖z‖ ^ 2) / (Real.sqrt Real.pi * r) * localIerr κ η τ * Mu)
    {z : ℂ} (hz : ‖z‖ ≤ 1 - (3 / 4 : ℝ) * κ * η) :
    ‖g z - h z‖ ≤
      (localConstS / (4 * κ)) * localErrE1 κ η τ * (localErrE2 κ η) ^ ((1 : ℝ) / 40) := by
  let r : ℝ := κ * η / 5
  let Mu : ℝ := Real.exp (2⁻¹ * Real.exp (1 / η - (11 / 20 : ℝ) * κ))
  have hr_pos : 0 < r := by positivity
  have hw_norm : ∀ w ∈ Metric.ball z r, ‖w‖ < 1 - (11 / 20 : ℝ) * κ * η := fun w hw ↦ by
    have hd : ‖w - z‖ < r := mem_ball_iff_norm.mp hw
    have := norm_add_le (w - z) z; rw [sub_add_cancel] at this; dsimp [r] at hd; linarith
  have hMu_bound : ∀ w ∈ Metric.ball z r, u w ≠ ⊥ →
      Real.exp (2⁻¹ * (u w).toReal) ≤ Mu := fun w hw _ ↦ by
    rw [hu_inner w (by have := hw_norm w hw; nlinarith), EReal.toReal_coe]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((div_le_iff₀ hη_pos).mpr ?_)) (by norm_num))
    have : (1 / η - (11 / 20 : ℝ) * κ) * η = 1 - (11 / 20 : ℝ) * κ * η := by field_simp [hη_pos.ne']
    linarith [hw_norm w hw]
  have hbound := hg_err z r hr_pos (le_trans (by dsimp [r]; nlinarith) (le_max_left _ _))
    (fun w hw ↦ hχ_in w (by have := hw_norm w hw; nlinarith))
    (fun w hw ↦ Or.inl (mem_ball_zero_iff.mpr (by have := hw_norm w hw; nlinarith)))
    Mu (Real.exp_pos _).le hMu_bound
  have hnum_le : (3 + 2 * ‖z‖ ^ 2) / (Real.sqrt Real.pi * r) ≤ 25 / (κ * η) := by
    have hzn1 : ‖z‖ ≤ 1 := by nlinarith
    have htop : 3 + 2 * ‖z‖ ^ 2 ≤ 5 := by nlinarith [norm_nonneg z]
    calc (3 + 2 * ‖z‖ ^ 2) / (Real.sqrt Real.pi * r)
        ≤ 5 / (1 * r) := div_le_div₀ (by norm_num) htop (by positivity)
          (mul_le_mul_of_nonneg_right one_le_sqrt_pi hr_pos.le)
      _ = 25 / (κ * η) := by dsimp [r]; field_simp [hκ0.ne', hη_pos.ne']; ring
  have hexp_comb : Real.exp (-(1 / 2 : ℝ) * Real.exp (1 / η - κ / 2)) * Mu ≤
      (localErrE2 κ η) ^ ((1 : ℝ) / 40) := by
    dsimp [Mu]; rw [← Real.exp_add, localErrE2_apply, ← Real.exp_mul]
    refine Real.exp_le_exp.mpr ?_
    have hx : Real.exp (-(κ / 20)) ≤ 1 - κ / 40 := by
      rw [Real.exp_neg]
      have h2 := inv_anti₀ (show 0 < 1 + κ / 20 by linarith)
        (show 1 + κ / 20 ≤ Real.exp (κ / 20) by linarith [Real.add_one_le_exp (κ / 20)])
      have h3 : (1 + κ / 20)⁻¹ ≤ 1 - κ / 40 := by
        rw [inv_le_comm₀ (by positivity) (by linarith), inv_le_iff_one_le_mul₀' (by linarith)]
        nlinarith
      exact h2.trans h3
    rw [show Real.exp (1 / η - (11 / 20 : ℝ) * κ) =
      Real.exp (1 / η - κ / 2) * Real.exp (-(κ / 20)) by rw [← Real.exp_add]; congr 1; ring]
    nlinarith [Real.exp_pos (1 / η - κ / 2)]
  have hE1_nn : 0 ≤ localErrE1 κ η τ := by
    rw [localErrE1_apply]; have := one_lt_localConstD; positivity
  have hs_pos : 0 < localConstS := localConstS_mem_Ioo.1
  have hIerr_nn : 0 ≤ localIerr κ η τ := by dsimp [localIerr]; positivity
  calc ‖g z - h z‖
      ≤ 25 / (κ * η) * localIerr κ η τ * Mu :=
        hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_le hIerr_nn)
          (Real.exp_pos _).le)
    _ = (localConstS / (4 * κ)) * localErrE1 κ η τ *
          (Real.exp (-(1 / 2 : ℝ) * Real.exp (1 / η - κ / 2)) * Mu) := by
        dsimp [localIerr]; field_simp [hκ0.ne', hη_pos.ne']; ring
    _ ≤ (localConstS / (4 * κ)) * localErrE1 κ η τ * (localErrE2 κ η) ^ ((1 : ℝ) / 40) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)

private lemma local_puncture_bound {κ η A τ ε : ℝ} {N : ℕ} {a : Fin N → ℂ}
    {χ : ℂ → ℝ} {h g : ℂ → ℂ} {u : ℂ → EReal}
    (hκ0 : 0 < κ) (hκ_lt : κ < 1 / 5) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hτ_pos : 0 < τ)
    (hε_lt : ε < η / 30)
    (ha_mem : ∀ n : Fin N, a n ∈ Complex.openAnnulusAt 0 (1 + η - ε) (1 + η + ε))
    (hχ_out : ∀ z : ℂ, 1 + κ * η / 2 ≤ ‖z‖ → χ z = 1)
    (hh_out : ∀ z : ℂ, 1 - κ * η / 4 ≤ ‖z‖ → h z = -(A : ℂ))
    (hu_punc : ∀ n : Fin N, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z ∈ Metric.ball (a n) ((1 / 5 : ℝ) * δ * localConstS * η),
        u z ≤ ((-(1 / 192 : ℝ) * Real.exp (1 / η) * Real.log (1 / δ) : ℝ) : EReal))
    (hg_err : ∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) →
      (∀ w ∈ Metric.ball z r, χ w = 1) → (∀ w ∈ Metric.ball z r, w ∈ localUhol κ η) →
      ∀ Mu : ℝ, 0 ≤ Mu → (∀ w ∈ Metric.ball z r, u w ≠ ⊥ → Real.exp (2⁻¹ * (u w).toReal) ≤ Mu) →
      ‖g z - h z‖ ≤ (3 + 2 * ‖z‖ ^ 2) / (Real.sqrt Real.pi * r) * localIerr κ η τ * Mu) :
    ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : Fin N,
      Set.MapsTo g (Metric.ball (a n) ((1 / 10 : ℝ) * δ * localConstS * η))
        (Metric.ball (-(A : ℂ))
          (localErrE1 κ η τ * localErrE2 κ η *
            δ ^ (1 / localConstD * Real.exp (1 / η) - 1))) := by
  intro δ hδ n z hz
  have hδ0 : 0 < δ := hδ.1
  have hs_pos : 0 < localConstS := localConstS_mem_Ioo.1
  have hδs_lt : δ * localConstS < 1 := by nlinarith [hδ.2, localConstS_mem_Ioo.2]
  have hD_ge384 : (384 : ℝ) ≤ localConstD := le_max_left _ _
  rw [mem_ball, dist_eq_norm]
  let r : ℝ := (1 / 10 : ℝ) * δ * localConstS * η
  have hr_pos : 0 < r := by positivity
  have hr_lt_η5 : r < (1 / 5 : ℝ) * η := by
    have : r = (1 / 10 : ℝ) * (δ * localConstS) * η := by dsimp [r]; ring
    nlinarith
  have hna := Complex.mem_openAnnulusAt.mp (ha_mem n); rw [sub_zero] at hna
  have hz_an : ‖z - a n‖ < r := mem_ball_iff_norm.mp hz
  have hw_an : ∀ w ∈ Metric.ball z r,
      w ∈ Metric.ball (a n) ((1 / 5 : ℝ) * δ * localConstS * η) := fun w hw ↦ by
    rw [mem_ball_iff_norm]
    have := norm_add_le (w - z) (z - a n); rw [sub_add_sub_cancel] at this
    have h1 : ‖w - z‖ < r := mem_ball_iff_norm.mp hw
    dsimp [r] at h1 hz_an; linarith
  have hw_lo : ∀ w ∈ Metric.ball z r, 1 + (3 / 5 : ℝ) * η < ‖w‖ := fun w hw ↦ by
    have h1 : ‖w - a n‖ < (1 / 5 : ℝ) * η := by
      have hlt := mem_ball_iff_norm.mp (hw_an w hw)
      have : (1 / 5 : ℝ) * δ * localConstS * η = (1 / 5 : ℝ) * (δ * localConstS) * η := by ring
      nlinarith
    have := norm_sub_norm_le (a n) w; rw [norm_sub_rev] at this; linarith
  let Mu : ℝ := δ ^ ((1 / 384 : ℝ) * Real.exp (1 / η))
  have hMu_bound : ∀ w ∈ Metric.ball z r, u w ≠ ⊥ → Real.exp (2⁻¹ * (u w).toReal) ≤ Mu :=
    fun w hw hne ↦ by
      have htr := EReal.toReal_le_toReal (hu_punc n δ hδ w (hw_an w hw)) hne (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at htr
      dsimp [Mu]; rw [Real.rpow_def_of_pos hδ0]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub] at htr; linarith
  have hbound := hg_err z r hr_pos (le_trans (by linarith) (le_max_left _ _))
    (fun w hw ↦ hχ_out w (by have := hw_lo w hw; nlinarith))
    (fun w hw ↦ Or.inr (show 1 + κ * η / 4 < ‖w‖ by have := hw_lo w hw; nlinarith))
    Mu (Real.rpow_pos_of_pos hδ0 _).le hMu_bound
  rw [hh_out z (by have := hw_lo z (mem_ball_self hr_pos); nlinarith)] at hbound
  have hz_hi : ‖z‖ < 3 / 2 := by
    have := norm_add_le (z - a n) (a n); rw [sub_add_cancel] at this; linarith
  have hE1_pos : 0 < localErrE1 κ η τ := by
    rw [localErrE1_apply]; have := one_lt_localConstD; positivity
  have hE2_pos : 0 < localErrE2 κ η := by rw [localErrE2_apply]; positivity
  have hfac_lt : (3 + 2 * ‖z‖ ^ 2) / (Real.sqrt Real.pi * r) * localIerr κ η τ <
      δ⁻¹ * localErrE1 κ η τ * localErrE2 κ η := by
    have h1 : (3 + 2 * ‖z‖ ^ 2) / (Real.sqrt Real.pi * r) < 8 / r :=
      (div_lt_div_of_pos_right (by nlinarith [norm_nonneg z] : 3 + 2 * ‖z‖ ^ 2 < 8)
        (by positivity)).trans_le
        ((div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by positivity)
          (mul_le_mul_of_nonneg_right one_le_sqrt_pi hr_pos.le)).trans_eq (by rw [one_mul]))
    have h2 := mul_lt_mul_of_pos_right h1
      (show 0 < localIerr κ η τ by dsimp [localIerr]; positivity)
    have h3 : (8 / r) * localIerr κ η τ = (4 / 5 : ℝ) * (δ⁻¹ * localErrE1 κ η τ *
        Real.exp (-(1 / 2 : ℝ) * Real.exp (1 / η - κ / 2))) := by
      dsimp [r, localIerr]; field_simp [hδ0.ne', hs_pos.ne', hη_pos.ne']; ring
    have h4 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_half_le_localErrE2 (η := η) hκ_lt)
        (show 0 ≤ δ⁻¹ * localErrE1 κ η τ by positivity)) (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    have h5 : (4 / 5 : ℝ) * (δ⁻¹ * localErrE1 κ η τ * localErrE2 κ η) <
        δ⁻¹ * localErrE1 κ η τ * localErrE2 κ η := by
      nlinarith [mul_pos (mul_pos (inv_pos.mpr hδ0) hE1_pos) hE2_pos]
    exact h2.trans_le (h3 ▸ h4.trans h5.le)
  have hMu_le : Mu ≤ δ ^ (1 / localConstD * Real.exp (1 / η)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ0 hδ.2.le (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 384) hD_ge384)
      (Real.exp_pos _).le)
  have hδ_comb : δ⁻¹ * δ ^ (1 / localConstD * Real.exp (1 / η)) =
      δ ^ (1 / localConstD * Real.exp (1 / η) - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hδ0, Real.rpow_neg_one, mul_comm]
  calc ‖g z - -(A : ℂ)‖
      < (δ⁻¹ * localErrE1 κ η τ * localErrE2 κ η) * Mu :=
        hbound.trans_lt (mul_lt_mul_of_pos_right hfac_lt (Real.rpow_pos_of_pos hδ0 _))
    _ ≤ (δ⁻¹ * localErrE1 κ η τ * localErrE2 κ η) * δ ^ (1 / localConstD * Real.exp (1 / η)) :=
        mul_le_mul_of_nonneg_left hMu_le (by positivity)
    _ = localErrE1 κ η τ * localErrE2 κ η * δ ^ (1 / localConstD * Real.exp (1 / η) - 1) := by
        rw [← hδ_comb]; ring

private lemma local_growth_bound {κ η A τ : ℝ} {h g : ℂ → ℂ} {u : ℂ → EReal}
    (hκ0 : 0 < κ) (hκ_lt : κ < 1 / 5) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (hA : 2 < A) (hAτ : A ≤ τ) (hg_diff : Differentiable ℂ g)
    (hh_out : ∀ z : ℂ, 1 - κ * η / 4 ≤ ‖z‖ → h z = -(A : ℂ))
    (hu_outer : ∀ z : ℂ, 1 + 3 * η ≤ ‖z‖ →
      u z = ((2 * Real.exp 3 / η * Real.exp (1 / η) *
        Real.log (‖z‖ / (1 + 2 * η)) : ℝ) : EReal))
    (hg_growth : ∀ z : ℂ, ∀ Mh Mu : ℝ, 0 ≤ Mu →
      (∀ w ∈ Metric.ball z 1, ‖h w‖ ≤ Mh) →
      (∀ w ∈ Metric.ball z 1, u w ≠ ⊥ → Real.exp (2⁻¹ * (u w).toReal) ≤ Mu) →
      ‖g z‖ ≤ Mh + (3 + 2 * ‖z‖ ^ 2) / Real.sqrt Real.pi * localIerr κ η τ * Mu) :
    ∀ R : ℝ, 3 ≤ R →
      Complex.maxModulus g R ≤
        τ + localErrE1 κ η τ * localErrE2 κ η * R ^ (localConstD / η * Real.exp (1 / η)) := by
  intro R hR
  have hτ_pos : 0 < τ := by linarith
  have hD_ge384 : (384 : ℝ) ≤ localConstD := le_max_left _ _
  have hE1_nn : 0 ≤ localErrE1 κ η τ := by
    rw [localErrE1_apply]; have := one_lt_localConstD; positivity
  have hE2_nn : 0 ≤ localErrE2 κ η := by rw [localErrE2_apply]; positivity
  rw [Complex.maxModulus_le_iff hg_diff.continuous (by linarith)]
  intro z hz
  have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
  have hw_bounds : ∀ w ∈ Metric.ball z 1, 1 + 3 * η ≤ ‖w‖ ∧ ‖w‖ < R + 1 := fun w hw ↦ by
    have hd : ‖w - z‖ < 1 := mem_ball_iff_norm.mp hw
    have hlo : R - 1 < ‖w‖ := by
      have := norm_sub_norm_le z w; rw [hzn, norm_sub_rev] at this; linarith
    have hhi : ‖w‖ < R + 1 := by
      have := norm_add_le (w - z) z; rw [sub_add_cancel, hzn] at this; linarith
    exact ⟨by linarith, hhi⟩
  let Mu : ℝ := (R + 1) ^ (Real.exp 3 / η * Real.exp (1 / η))
  have hMu_bound : ∀ w ∈ Metric.ball z 1, u w ≠ ⊥ → Real.exp (2⁻¹ * (u w).toReal) ≤ Mu :=
    fun w hw _ ↦ by
      obtain ⟨hlo, hhi⟩ := hw_bounds w hw
      rw [hu_outer w hlo, EReal.toReal_coe]
      dsimp [Mu]; rw [Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.mpr ?_
      have hlog_le : Real.log (‖w‖ / (1 + 2 * η)) ≤ Real.log (R + 1) :=
        Real.log_le_log (div_pos (by linarith) (by positivity))
          ((div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)).trans (by linarith))
      rw [← mul_assoc, show (2⁻¹ : ℝ) * (2 * Real.exp 3 / η * Real.exp (1 / η)) =
        Real.exp 3 / η * Real.exp (1 / η) by ring, mul_comm (Real.log (R + 1))]
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hbound := hg_growth z τ Mu (Real.rpow_pos_of_pos (by linarith) _).le
    (fun w hw ↦ by
      rw [hh_out w (by have := (hw_bounds w hw).1; nlinarith), norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact hAτ) hMu_bound
  rw [hzn] at hbound
  have hMu_le : Mu ≤ R ^ (2 * Real.exp 3 / η * Real.exp (1 / η)) :=
    (Real.rpow_le_rpow (by linarith) (by nlinarith : R + 1 ≤ R ^ 2) (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring)
  have hpoly_le : (3 + 2 * R ^ 2) / Real.sqrt Real.pi ≤ R ^ (3 : ℝ) :=
    ((div_le_div_of_nonneg_left (by positivity) zero_lt_one one_le_sqrt_pi).trans
      (by nlinarith : (3 + 2 * R ^ 2) / 1 ≤ R ^ 3)).trans_eq
      (by rw [← Real.rpow_natCast]; norm_num)
  have hexp_le_D : 3 + 2 * Real.exp 3 / η * Real.exp (1 / η) ≤
      localConstD / η * Real.exp (1 / η) := by
    have he3 : Real.exp 3 < 27 := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have h3_le : (3 : ℝ) ≤ 1 / η * Real.exp (1 / η) := by
      nlinarith [(le_div_iff₀ hη_pos).mpr (by linarith : (4 : ℝ) * η ≤ 1),
        Real.one_le_exp (show 0 ≤ 1 / η by positivity)]
    have h2e := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith : 1 + 2 * Real.exp 3 ≤ localConstD) hη_pos.le)
      (Real.exp_pos (1 / η)).le
    have hsum : 1 / η * Real.exp (1 / η) + 2 * Real.exp 3 / η * Real.exp (1 / η) =
        (1 + 2 * Real.exp 3) / η * Real.exp (1 / η) := by ring
    linarith
  have hIerr_le : localIerr κ η τ ≤ localErrE1 κ η τ * localErrE2 κ η := by
    have hsη : localConstS * η / 100 ≤ 1 := by nlinarith [localConstS_mem_Ioo.2]
    calc localIerr κ η τ = (localConstS * η / 100) * (localErrE1 κ η τ *
            Real.exp (-(1 / 2 : ℝ) * Real.exp (1 / η - κ / 2))) := by dsimp [localIerr]; ring
      _ ≤ 1 * (localErrE1 κ η τ * localErrE2 κ η) :=
          mul_le_mul hsη (mul_le_mul_of_nonneg_left (exp_half_le_localErrE2 hκ_lt) hE1_nn)
            (by positivity) zero_le_one
      _ = localErrE1 κ η τ * localErrE2 κ η := one_mul _
  have hIerr_nn : 0 ≤ localIerr κ η τ := by
    dsimp [localIerr]; have := localConstS_mem_Ioo.1; positivity
  have htail : (3 + 2 * R ^ 2) / Real.sqrt Real.pi * localIerr κ η τ * Mu ≤
      localErrE1 κ η τ * localErrE2 κ η * R ^ (localConstD / η * Real.exp (1 / η)) :=
    (mul_le_mul (mul_le_mul hpoly_le hIerr_le hIerr_nn (by positivity)) hMu_le
      (Real.rpow_pos_of_pos (by linarith) _).le (by positivity)).trans
      (by rw [show R ^ (3 : ℝ) * (localErrE1 κ η τ * localErrE2 κ η) *
            R ^ (2 * Real.exp 3 / η * Real.exp (1 / η)) =
            localErrE1 κ η τ * localErrE2 κ η *
              (R ^ (3 : ℝ) * R ^ (2 * Real.exp 3 / η * Real.exp (1 / η))) by ring,
          ← Real.rpow_add (by linarith)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le_D) (by positivity))
  linarith

/-- **Local construction lemma (`arXiv:2511.23343v1`, `\label{lem:small_disks}`):**
Given parameters `κ ∈ (0, 1 / 5)`, `η ∈ [0, 1 / 4]`, `2 < A ≤ τ`, an open simply connected
domain `W ⊆ ℂ` with near-circle boundary `frontier W ⊆ openAnnulusAt 0 (1 / (1 + ε)) (1 + ε)`
for `ε ∈ (0, exp (-2))` satisfying `3 * ε * log (1 / ε) < κ * η`, a conformal map
`φ : Metric.ball 0 1 → W` fixing `0`, and a finite family `a : Fin N → ℂ` in
`openAnnulusAt 0 (1 + η - ε) (1 + η + ε)` with pairwise disjoint discs `ball (a n) (η / 5)`,
there exists an entire function `g : ℂ → ℂ` satisfying `(L_1)`, `(L_2)(a)`, the repaired
inverse-derivative estimate `(L_2)(b)` with target `(deriv φ 0)⁻¹ * ‖deriv φ 0‖`, and the sharp
unconditional maximum-modulus growth bound `(L_3)` carrying the factor `E₁ * E₂`. -/
theorem exists_entire_local_construction
    {κ η A τ ε : ℝ} {W : Set ℂ} {φ : ℂ → ℂ} {N : ℕ} {a : Fin N → ℂ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 5)) (hη : η ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hA : 2 < A) (hAτ : A ≤ τ)
    (hWo : IsOpen W) (hWsc : IsSimplyConnected W)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_bij : Set.BijOn φ (Metric.ball 0 1) W) (hφ0 : φ 0 = 0)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)))
    (hfr : frontier W ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hε_small : 3 * ε * Real.log (1 / ε) < κ * η)
    (ha_mem : ∀ n : Fin N, a n ∈ Complex.openAnnulusAt 0 (1 + η - ε) (1 + η + ε))
    (ha_disj : Pairwise fun m n ↦ Disjoint (Metric.ball (a m) (η / 5))
      (Metric.ball (a n) (η / 5))) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : Fin N,
        Set.MapsTo g (Metric.ball (a n) ((1 / 10 : ℝ) * δ * localConstS * η))
          (Metric.ball (-(A : ℂ))
            (localErrE1 κ η τ * localErrE2 κ η *
              δ ^ (1 / localConstD * Real.exp (1 / η) - 1)))) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 - κ * η →
        ‖g z - (Function.invFunOn φ (Metric.ball 0 1) z + (τ : ℂ))‖ ≤
          localErrE1 κ η τ / κ * (localErrE2 κ η) ^ ((1 : ℝ) / 40)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 - κ * η →
        ‖deriv g z - (deriv φ 0)⁻¹ * (‖deriv φ 0‖ : ℂ)‖ ≤
          localErrE1 κ η τ / (κ ^ 2 * η) * (localErrE2 κ η) ^ ((1 : ℝ) / 40) +
            12 / (κ * η) * ε * Real.log (1 / ε)) ∧
      (∀ R : ℝ, 3 ≤ R →
        Complex.maxModulus g R ≤
          τ + localErrE1 κ η τ * localErrE2 κ η *
            R ^ (localConstD / η * Real.exp (1 / η))) := by
  classical
  have hκ0 : 0 < κ := hκ.1
  have hκ_lt : κ < 1 / 5 := hκ.2
  have hε0 : 0 < ε := hε.1
  have hL_gt : 2 < Real.log (1 / ε) := two_lt_log_inv_of_mem_Ioo hε
  have h6ε_lt : 6 * ε < κ * η := by nlinarith
  have hη_pos : 0 < η := by nlinarith
  have hη_le : η ≤ 1 / 4 := hη.2
  have hε_lt_η30 : ε < η / 30 := by nlinarith
  have hτ_pos : 0 < τ := by linarith
  have h0W : (0 : ℂ) ∈ W := hφ0 ▸ hφ_bij.mapsTo (mem_ball_self one_pos)
  obtain ⟨u, hu_psh, hu_inner, hu_punc, hu_outer⟩ :=
    exists_local_subharmonic_weight hη_pos hη_le hε0 hε_lt_η30 ha_mem ha_disj
  have hUhol_open : IsOpen (localUhol κ η) :=
    isOpen_ball.union (isOpen_lt continuous_const continuous_norm)
  obtain ⟨χ, hχ_c1, hχ_mem, hχ_in, hχ_out, hχ_zero, hχ_supp_U, hχ_supp_S, hχ_grad⟩ :=
    exists_local_cutoff hκ0 hη_pos
  let φinv : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1)
  let h : ℂ → ℂ := fun z ↦ if ‖z‖ < 1 - κ * η / 4 then φinv z + (τ : ℂ) else -(A : ℂ)
  have hball_W : Metric.ball (0 : ℂ) (1 - κ * η / 4) ⊆ W := by
    have hdisj_fr : Disjoint (frontier W) (Metric.ball (0 : ℂ) (1 / (1 + ε))) :=
      disjoint_left.mpr fun z hzf hzb ↦ by
        have hz_ann := Complex.mem_openAnnulusAt.mp (hfr hzf); rw [sub_zero] at hz_ann
        linarith [mem_ball_zero_iff.mp hzb]
    exact (Metric.ball_subset_ball ((le_div_iff₀ (by linarith)).mpr (by nlinarith))).trans
      (Complex.ball_subset_of_frontier_disjoint hWo h0W (by positivity) hdisj_fr)
  have hh_hol : DifferentiableOn ℂ h (localUhol κ η) := by
    have hφinv_diff : DifferentiableOn ℂ φinv W := by
      have hd := DifferentiableOn.invFunOn hφ_diff isOpen_ball hφ_bij.injOn
      rwa [hφ_bij.image_eq] at hd
    have h1 : DifferentiableOn ℂ h (Metric.ball 0 (1 - κ * η / 4)) :=
      ((hφinv_diff.mono hball_W).add (differentiableOn_const (τ : ℂ))).congr fun z hz ↦ by
        simp only [h, mem_ball_zero_iff.mp hz, ↓reduceIte]; rfl
    have h2 : DifferentiableOn ℂ h {z : ℂ | 1 + κ * η / 4 < ‖z‖} :=
      (differentiableOn_const (-(A : ℂ))).congr fun z hz ↦ by
        have hnot : ¬ ‖z‖ < 1 - κ * η / 4 := by
          simp only [Set.mem_ofPred_eq] at hz; linarith
        simp only [h, hnot, ↓reduceIte]
    exact h1.union_of_isOpen h2 isOpen_ball (isOpen_lt continuous_const continuous_norm)
  have hh_bound : ∀ z : ℂ, ‖h z‖ ≤ 2 * τ := fun z ↦ by
    dsimp [h]; split_ifs with hz
    · have hlt : ‖φinv z‖ < 1 :=
        mem_ball_zero_iff.mp (hφ_bij.surjOn.mapsTo_invFunOn (hball_W (mem_ball_zero_iff.mpr hz)))
      calc ‖φinv z + (τ : ℂ)‖ ≤ ‖φinv z‖ + ‖(τ : ℂ)‖ := norm_add_le _ _
        _ = ‖φinv z‖ + τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ_pos.le]
        _ ≤ 2 * τ := by linarith
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hh_out : ∀ z : ℂ, 1 - κ * η / 4 ≤ ‖z‖ → h z = -(A : ℂ) := fun z hz ↦ by
    simp only [h, not_lt.mpr hz, ↓reduceIte]
  obtain ⟨hg_bot, hg_int, hg_bound⟩ :=
    local_dbar_integral_bound hκ0 hκ_lt hη_pos hη_le hτ_pos hχ_c1 hχ_supp_U hχ_supp_S hχ_grad
      hh_hol hh_bound hu_inner
  have hIerr_nn : 0 ≤ localIerr κ η τ := by
    dsimp [localIerr]; rw [localErrE1_apply]
    have := localConstS_mem_Ioo.1; have := one_lt_localConstD; positivity
  obtain ⟨g, hg_diff, hg_err, hg_growth⟩ :=
    Complex.exists_entire_dbar_approx_ereal hχ_c1 hχ_mem hUhol_open hχ_zero hχ_supp_U
      hh_hol hu_psh hIerr_nn hg_bot hg_int hg_bound
  have hL2a_ext : ∀ z : ℂ, ‖z‖ ≤ 1 - (3 / 4 : ℝ) * κ * η →
      ‖g z - (φinv z + (τ : ℂ))‖ ≤
        (localConstS / (4 * κ)) * localErrE1 κ η τ * (localErrE2 κ η) ^ ((1 : ℝ) / 40) :=
    fun z hz ↦ by
      have := local_inner_err_bound hκ0 hκ_lt hη_pos hη_le hτ_pos hχ_in hu_inner hg_err hz
      simpa only [h, show ‖z‖ < 1 - κ * η / 4 by nlinarith, ↓reduceIte] using this
  refine ⟨g, hg_diff,
    local_puncture_bound hκ0 hκ_lt hη_pos hη_le hτ_pos hε_lt_η30 ha_mem hχ_out hh_out hu_punc
      hg_err,
    ?_, ?_,
    local_growth_bound hκ0 hκ_lt hη_pos hη_le hA hAτ hg_diff hh_out hu_outer hg_growth⟩
  · intro z hz
    have hE1_nn : 0 ≤ localErrE1 κ η τ := by
      rw [localErrE1_apply]; have := one_lt_localConstD; positivity
    have hE2_nn : 0 ≤ (localErrE2 κ η) ^ ((1 : ℝ) / 40) := by rw [localErrE2_apply]; positivity
    have hcoeff : localConstS / (4 * κ) ≤ 1 / κ := by
      rw [div_le_div_iff₀ (by positivity) hκ0]; nlinarith [localConstS_mem_Ioo.2]
    exact (hL2a_ext z (by nlinarith)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hE1_nn) hE2_nn).trans_eq
        (by ring))
  · intro z hz
    have hd0 : deriv φ 0 ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hφ_diff isOpen_ball hφ_bij.injOn (mem_ball_self one_pos)
    have hd0_norm : 0 < ‖deriv φ 0‖ := norm_pos_iff.mpr hd0
    let rot : ℂ := (deriv φ 0)⁻¹ * (‖deriv φ 0‖ : ℂ)
    have hrot_norm : ‖rot‖ = 1 := by
      dsimp [rot]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd0_norm.le,
        inv_mul_cancel₀ hd0_norm.ne']
    have hrot_ne : rot ≠ 0 := norm_ne_zero_iff.mp (by rw [hrot_norm]; exact one_ne_zero)
    let M : ℝ := (localConstS / (4 * κ)) * localErrE1 κ η τ *
      (localErrE2 κ η) ^ ((1 : ℝ) / 40) + 3 * ε * Real.log (1 / ε)
    have hf_bound : ∀ w ∈ Metric.ball (0 : ℂ) (1 - (3 / 4 : ℝ) * κ * η),
        ‖rot⁻¹ * g w - (w + rot⁻¹ * (τ : ℂ))‖ ≤ M := fun w hw ↦ by
      have hwn : ‖w‖ < 1 - (3 / 4 : ℝ) * κ * η := mem_ball_zero_iff.mp hw
      have hwar := (norm_invFun_sub_unit_mul_id_lt_extended (z := w) hε hWo hWsc h0W hfr
        hφ_diff hφ_bij hφ0 (by linarith)).2
      have heq : rot⁻¹ * g w - (w + rot⁻¹ * (τ : ℂ)) =
          rot⁻¹ * ((g w - (φinv w + (τ : ℂ))) + (φinv w - rot * w)) := by
        field_simp [hrot_ne]; ring
      rw [heq, norm_mul, norm_inv, hrot_norm, inv_one, one_mul]
      exact (norm_add_le _ _).trans (add_le_add (hL2a_ext w hwn.le) hwar.le)
    have hcauchy := Complex.norm_deriv_sub_one_le_of_norm_sub_affine_le
      (r := 1 - κ * η) (R := 1 - (3 / 4 : ℝ) * κ * η) (c := rot⁻¹ * (τ : ℂ))
      (by nlinarith) (by nlinarith) (hg_diff.const_mul rot⁻¹).differentiableOn hf_bound
      (mem_closedBall_zero_iff.mpr hz)
    have hderiv_eq : ‖deriv (fun w : ℂ ↦ rot⁻¹ * g w) z - 1‖ = ‖deriv g z - rot‖ := by
      rw [((hg_diff z).hasDerivAt.const_mul rot⁻¹).deriv,
        show rot⁻¹ * deriv g z - 1 = rot⁻¹ * (deriv g z - rot) by field_simp [hrot_ne],
        norm_mul, norm_inv, hrot_norm, inv_one, one_mul]
    rw [hderiv_eq, show (1 - (3 / 4 : ℝ) * κ * η) - (1 - κ * η) = κ * η / 4 by ring] at hcauchy
    have hE1_nn : 0 ≤ localErrE1 κ η τ := by
      rw [localErrE1_apply]; have := one_lt_localConstD; positivity
    have hE2_nn : 0 ≤ (localErrE2 κ η) ^ ((1 : ℝ) / 40) := by rw [localErrE2_apply]; positivity
    have hstep1 : M / (κ * η / 4) =
        localConstS * (localErrE1 κ η τ / (κ ^ 2 * η) * (localErrE2 κ η) ^ ((1 : ℝ) / 40)) +
          12 / (κ * η) * ε * Real.log (1 / ε) := by
      dsimp [M]; field_simp [hκ0.ne', hη_pos.ne']; ring
    have hstep2 :
        localConstS * (localErrE1 κ η τ / (κ ^ 2 * η) * (localErrE2 κ η) ^ ((1 : ℝ) / 40)) ≤
          localErrE1 κ η τ / (κ ^ 2 * η) * (localErrE2 κ η) ^ ((1 : ℝ) / 40) :=
      mul_le_of_le_one_left (by positivity) localConstS_mem_Ioo.2.le
    linarith

/-- Specialization of `exists_entire_local_construction` under the regime `E₁ * E₂ ≤ 1`,
recovering the unprefactored growth bound
`Complex.maxModulus g R ≤ τ + R ^ (localConstD / η * Real.exp (1 / η))`. -/
theorem exists_entire_local_construction_of_err_le_one
    {κ η A τ ε : ℝ} {W : Set ℂ} {φ : ℂ → ℂ} {N : ℕ} {a : Fin N → ℂ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 5)) (hη : η ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hA : 2 < A) (hAτ : A ≤ τ)
    (hWo : IsOpen W) (hWsc : IsSimplyConnected W)
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_bij : Set.BijOn φ (Metric.ball 0 1) W) (hφ0 : φ 0 = 0)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)))
    (hfr : frontier W ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε))
    (hε_small : 3 * ε * Real.log (1 / ε) < κ * η)
    (ha_mem : ∀ n : Fin N, a n ∈ Complex.openAnnulusAt 0 (1 + η - ε) (1 + η + ε))
    (ha_disj : Pairwise fun m n ↦ Disjoint (Metric.ball (a m) (η / 5))
      (Metric.ball (a n) (η / 5)))
    (herr : localErrE1 κ η τ * localErrE2 κ η ≤ 1) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : Fin N,
        Set.MapsTo g (Metric.ball (a n) ((1 / 10 : ℝ) * δ * localConstS * η))
          (Metric.ball (-(A : ℂ))
            (localErrE1 κ η τ * localErrE2 κ η *
              δ ^ (1 / localConstD * Real.exp (1 / η) - 1)))) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 - κ * η →
        ‖g z - (Function.invFunOn φ (Metric.ball 0 1) z + (τ : ℂ))‖ ≤
          localErrE1 κ η τ / κ * (localErrE2 κ η) ^ ((1 : ℝ) / 40)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 - κ * η →
        ‖deriv g z - (deriv φ 0)⁻¹ * (‖deriv φ 0‖ : ℂ)‖ ≤
          localErrE1 κ η τ / (κ ^ 2 * η) * (localErrE2 κ η) ^ ((1 : ℝ) / 40) +
            12 / (κ * η) * ε * Real.log (1 / ε)) ∧
      (∀ R : ℝ, 3 ≤ R →
        Complex.maxModulus g R ≤ τ + R ^ (localConstD / η * Real.exp (1 / η))) := by
  obtain ⟨g, hg_diff, hL1, hL2a, hL2b, hL3⟩ :=
    exists_entire_local_construction hκ hη hA hAτ hWo hWsc hφ_diff hφ_bij hφ0 hε hfr
      hε_small ha_mem ha_disj
  refine ⟨g, hg_diff, hL1, hL2a, hL2b, fun R hR ↦ ?_⟩
  have h2 := mul_le_of_le_one_left
    (Real.rpow_pos_of_pos (by linarith : 0 < R) (localConstD / η * Real.exp (1 / η))).le herr
  linarith [hL3 R hR]

/-! ### 5. Source Discrepancy Counterexamples -/

private lemma isSimplyConnected_unitBall : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact SimplyConnectedSpace.ofContractible _

private lemma frontier_unitBall_subset_annulus {ε : ℝ} (hε : 0 < ε) :
    frontier (Metric.ball (0 : ℂ) 1) ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) := by
  intro z hz
  rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
  rw [Complex.mem_openAnnulusAt, sub_zero, hz]
  exact ⟨(div_lt_one (by linarith)).mpr (by linarith), by linarith⟩

private lemma localErrE2_tenth_rpow (η : ℝ) :
    (localErrE2 (1 / 10) η) ^ ((1 : ℝ) / 40) =
      Real.exp (-(1 / 800 : ℝ) * Real.exp (1 / η - 1 / 20)) := by
  have h1 : (1 / η - (1 / 10 : ℝ) / 2) = 1 / η - 1 / 20 := by ring
  rw [localErrE2_apply, ← Real.exp_mul, h1]; congr 1; ring

private lemma exists_small_eta_exp_bound {M D : ℝ} (hM : 0 < M) :
    ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 4),
      D ≤ Real.exp (1 / η) ∧
        M * (1 / η) ^ 3 * Real.exp (-(1 / 800 : ℝ) * Real.exp (1 / η - 1 / 20)) < 1 / 10 := by
  let x : ℝ := max 5 (max D (32768000 * M + 1))
  have hx5 : 5 ≤ x := le_max_left _ _
  have hxD : D ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hxM : 32768000 * M + 1 ≤ x := (le_max_right _ _).trans (le_max_right _ _)
  have hx_pos : 0 < x := by linarith
  refine ⟨1 / x, ⟨by positivity, (div_lt_iff₀ hx_pos).mpr (by linarith)⟩,
    by rw [one_div_one_div]; exact hxD.trans (by linarith [Real.add_one_le_exp x]), ?_⟩
  rw [one_div_one_div]
  have hpow4 : x ^ 4 / 4096 ≤ Real.exp (x - 1 / 20) := by
    have h2 := pow_le_pow_left₀ (by positivity)
      (show x / 8 ≤ Real.exp (x / 8) by linarith [Real.add_one_le_exp (x / 8)]) 4
    rw [show (x / 8) ^ 4 = x ^ 4 / 4096 by ring, ← Real.exp_nat_mul,
      show (4 : ℕ) * (x / 8) = x / 2 by push_cast; ring] at h2
    exact h2.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp_inv : Real.exp (-(1 / 800 : ℝ) * Real.exp (x - 1 / 20)) ≤ 3276800 / x ^ 4 := by
    set t : ℝ := (1 / 800 : ℝ) * Real.exp (x - 1 / 20)
    have ht_ge : x ^ 4 / 3276800 ≤ t := by dsimp [t]; linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
    rw [show -(1 / 800 : ℝ) * Real.exp (x - 1 / 20) = -t by dsimp [t]; ring, Real.exp_neg]
    calc (Real.exp t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos (by linarith [Real.add_one_le_exp t])
      _ ≤ (x ^ 4 / 3276800)⁻¹ := inv_anti₀ (by positivity) ht_ge
      _ = 3276800 / x ^ 4 := by field_simp [hx_pos.ne']
  calc M * x ^ 3 * Real.exp (-(1 / 800 : ℝ) * Real.exp (x - 1 / 20))
      ≤ M * x ^ 3 * (3276800 / x ^ 4) := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = 3276800 * M / x := by field_simp [hx_pos.ne']
    _ < 1 / 10 := (div_lt_iff₀ hx_pos).mpr (by linarith)

private lemma exists_small_eps_log_bound {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)), C * ε * Real.log (1 / ε) < B := by
  let ε : ℝ := min (Real.exp (-3)) ((B / (4 * C)) ^ 2)
  have hε_pos : 0 < ε := lt_min (Real.exp_pos _) (sq_pos_of_pos (by positivity))
  have hsqrt_le : Real.sqrt ε ≤ B / (4 * C) :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hlog_le : Real.log (1 / ε) ≤ 2 / Real.sqrt ε := by
    rw [show 1 / ε = (1 / Real.sqrt ε) ^ 2 by rw [div_pow, one_pow, Real.sq_sqrt hε_pos.le],
      Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / Real.sqrt ε by positivity)
    have h2 : 2 * (1 / Real.sqrt ε - 1) = 2 / Real.sqrt ε - 2 := by ring
    push_cast; linarith
  refine ⟨ε, ⟨hε_pos, (min_le_left _ _).trans_lt (Real.exp_lt_exp.mpr (by norm_num))⟩, ?_⟩
  have hmul : C * ε * (2 / Real.sqrt ε) = 2 * C * Real.sqrt ε := by
    rw [show C * ε * (2 / Real.sqrt ε) = 2 * C * (ε / Real.sqrt ε) by ring,
      show ε / Real.sqrt ε = Real.sqrt ε by
        rw [div_eq_iff (Real.sqrt_pos.mpr hε_pos).ne', Real.mul_self_sqrt hε_pos.le]]
  calc C * ε * Real.log (1 / ε)
      ≤ C * ε * (2 / Real.sqrt ε) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 2 * C * Real.sqrt ε := hmul
    _ ≤ 2 * C * (B / (4 * C)) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = B / 2 := by field_simp [hC.ne']; ring
    _ < B := by linarith

/-- **Errata disproof for `(L_2)(b)` (`\label{subitm:derivative}`):**
For every `D > 1`, there exist parameters with `W = Metric.ball 0 1` and `φ(z) = I * z` satisfying
all hypotheses of the local construction lemma such that no entire `g : ℂ → ℂ` satisfies both
`(L_2)(a)` and the unconjugated derivative estimate
`‖deriv g 0 - deriv φ 0 / ‖deriv φ 0‖‖ ≤ E₁/(κ²*η) * E₂^(1/40) + 12/(κ*η) * ε * log (1 / ε)`. -/
theorem local_lemma_unconjugated_deriv_disproof :
    ∀ D : ℝ, 1 < D →
      ∃ (κ η A τ ε : ℝ) (W : Set ℂ) (φ : ℂ → ℂ) (N : ℕ) (a : Fin N → ℂ),
        κ ∈ Set.Ioo (0 : ℝ) (1 / 5) ∧ η ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
        2 < A ∧ A ≤ τ ∧
        IsOpen W ∧ IsSimplyConnected W ∧ (0 : ℂ) ∈ W ∧
        DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ Set.BijOn φ (Metric.ball 0 1) W ∧ φ 0 = 0 ∧
        ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)) ∧
        frontier W ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) ∧
        3 * ε * Real.log (1 / ε) < κ * η ∧
        (∀ n : Fin N, a n ∈ Complex.openAnnulusAt 0 (1 + η - ε) (1 + η + ε)) ∧
        Pairwise (fun m n ↦ Disjoint (Metric.ball (a m) (η / 5)) (Metric.ball (a n) (η / 5))) ∧
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          let E1 := D * τ / (η ^ ((3 : ℝ) / 2) * Real.sqrt κ)
          let E2 := localErrE2 κ η
          (∀ z : ℂ, ‖z‖ ≤ 1 - κ * η →
            ‖g z - (Function.invFunOn φ (Metric.ball 0 1) z + (τ : ℂ))‖ ≤
              E1 / κ * E2 ^ ((1 : ℝ) / 40)) →
          ¬ (‖deriv g 0 - deriv φ 0 / (‖deriv φ 0‖ : ℂ)‖ ≤
              E1 / (κ ^ 2 * η) * E2 ^ ((1 : ℝ) / 40) +
                12 / (κ * η) * ε * Real.log (1 / ε)) := by
  intro D hD
  let κ : ℝ := 1 / 10
  let M : ℝ := 300 * D / Real.sqrt κ
  obtain ⟨η, ⟨hη0, hη4⟩, _, hη_bound⟩ := exists_small_eta_exp_bound (D := D) (by positivity : 0 < M)
  obtain ⟨ε, hε_mem, hε_bound⟩ :=
    exists_small_eps_log_bound (show 0 < 12 / (κ * η) by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  let φ : ℂ → ℂ := fun z ↦ Complex.I * z
  let a : Fin 1 → ℂ := fun _ ↦ ((1 + η : ℝ) : ℂ)
  have hφ_bij : Set.BijOn φ (Metric.ball 0 1) (Metric.ball 0 1) :=
    ⟨fun z hz ↦ by rw [mem_ball_zero_iff] at hz ⊢; simp [φ, hz],
     fun _ _ _ _ heq ↦ mul_left_cancel₀ Complex.I_ne_zero heq,
     fun z hz ↦ ⟨-Complex.I * z, by rw [mem_ball_zero_iff] at hz ⊢; simp [hz],
       by simp [φ, ← mul_assoc]⟩⟩
  refine ⟨κ, η, 3, 3, ε, Metric.ball 0 1, φ, 1, a, ⟨by norm_num, by norm_num⟩,
    ⟨hη0.le, hη4.le⟩, by norm_num, le_rfl, isOpen_ball, isSimplyConnected_unitBall,
    mem_ball_self one_pos, (differentiable_id.const_mul Complex.I).differentiableOn,
    hφ_bij, by simp [φ], hε_mem, frontier_unitBall_subset_annulus hε_mem.1, ?_, ?_,
    fun m n hmn ↦ absurd (Subsingleton.elim m n) hmn, ?_⟩
  · have hmul := mul_lt_mul_of_pos_left hε_bound (show 0 < κ * η / 4 by positivity)
    have h1 : κ * η / 4 * (12 / (κ * η) * ε * Real.log (1 / ε)) = 3 * ε * Real.log (1 / ε) := by
      field_simp [hη0.ne']; ring
    linarith
  · intro _; rw [Complex.mem_openAnnulusAt, sub_zero]
    simp only [a, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + η)]
    exact ⟨by linarith [hε_mem.1], by linarith [hε_mem.1]⟩
  · intro g hg E1 E2 hL2a hL2b
    have h1le : (1 : ℝ) ≤ 1 / η := (one_le_div hη0).mpr (by linarith)
    have hη_pow : (1 / η) ^ ((5 : ℝ) / 2) ≤ (1 / η) ^ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1le (show (5 : ℝ) / 2 ≤ (3 : ℕ) by norm_num)
    have herr_lt : E1 / (κ ^ 2 * η) * E2 ^ ((1 : ℝ) / 40) < 1 / 10 := by
      have hrew : E1 / (κ ^ 2 * η) = M * (1 / η) ^ ((5 : ℝ) / 2) := by
        dsimp [E1, M]
        have h1 : η ^ ((3 : ℝ) / 2) * η = η ^ ((5 : ℝ) / 2) := by
          rw [← Real.rpow_add_one hη0.ne']; norm_num
        rw [one_div, Real.inv_rpow hη0.le, show κ ^ 2 = (1 / 100 : ℝ) by dsimp [κ]; norm_num]
        field_simp [hη0.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < κ)).ne',
          (Real.rpow_pos_of_pos hη0 (3 / 2 : ℝ)).ne', (Real.rpow_pos_of_pos hη0 (5 / 2 : ℝ)).ne']
        rw [← h1]; ring
      rw [hrew, show E2 ^ ((1 : ℝ) / 40) = _ from localErrE2_tenth_rpow η]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hη_pow (by positivity)) (Real.exp_pos _).le).trans_lt hη_bound
    have hL2a_small : E1 / κ * E2 ^ ((1 : ℝ) / 40) < 1 / 4 := by
      rw [show E1 / κ * E2 ^ ((1 : ℝ) / 40) =
        (κ * η) * (E1 / (κ ^ 2 * η) * E2 ^ ((1 : ℝ) / 40)) by
        field_simp [hη0.ne', show κ ≠ 0 by norm_num]]
      nlinarith [show κ * η < 1 by dsimp [κ]; linarith,
        show 0 ≤ E1 / (κ ^ 2 * η) * E2 ^ ((1 : ℝ) / 40) by
          dsimp [E1, E2]; rw [localErrE2_apply]; positivity]
    have hf_bound : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
        ‖Complex.I * g w - (w + 3 * Complex.I)‖ ≤ 1 / 4 := fun w hw ↦ by
      have hwn : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hw
      have hinv : Function.invFunOn φ (Metric.ball 0 1) w = -Complex.I * w := by
        conv_lhs => rw [← (by simp [φ, ← mul_assoc] : φ (-Complex.I * w) = w)]
        exact hφ_bij.injOn.leftInvOn_invFunOn (by rw [mem_ball_zero_iff]; simp; linarith)
      have h1 := (hL2a w (by dsimp [κ]; linarith)).trans hL2a_small.le
      rw [hinv] at h1
      have heq : Complex.I * g w - (w + 3 * Complex.I) =
          Complex.I * (g w - (-Complex.I * w + (3 : ℂ))) := by
        rw [mul_sub, mul_add, ← mul_assoc, mul_neg, Complex.I_mul_I]; ring
      rw [heq, norm_mul, Complex.norm_I, one_mul]; exact h1
    have hcauchy := Complex.norm_deriv_sub_one_le_of_norm_sub_affine_le
      (r := 0) (R := 1 / 2) (c := 3 * Complex.I) le_rfl (by norm_num)
      (hg.const_mul Complex.I).differentiableOn hf_bound (mem_closedBall_self le_rfl)
    have hd_negI : ‖deriv g 0 - (-Complex.I)‖ ≤ 1 / 2 := by
      rw [((hg 0).hasDerivAt.const_mul Complex.I).deriv] at hcauchy
      have heq : Complex.I * deriv g 0 - 1 = Complex.I * (deriv g 0 - (-Complex.I)) := by
        rw [mul_sub, mul_neg, Complex.I_mul_I]; ring
      rw [heq, norm_mul, Complex.norm_I, one_mul] at hcauchy; linarith
    have hdφ0 : deriv φ 0 / (‖deriv φ 0‖ : ℂ) = Complex.I := by
      rw [(by simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I :
        HasDerivAt φ Complex.I 0).deriv, Complex.norm_I]; simp
    rw [hdφ0] at hL2b
    have htri := norm_sub_le (deriv g 0 - (-Complex.I)) (deriv g 0 - Complex.I)
    rw [show (deriv g 0 - (-Complex.I)) - (deriv g 0 - Complex.I) = (2 : ℂ) * Complex.I by ring,
      norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at htri
    linarith

/-- **Errata disproof for unconditional `(L_3)` (`\label{item:growth}`):**
For every `s ∈ (0, 1)` and `D > 1`, there exist parameters with `W = Metric.ball 0 1`, `φ = id`,
and large `τ` satisfying all hypotheses of the local construction lemma such that no entire
`g : ℂ → ℂ` simultaneously satisfies `(L_1)`, `(L_2)(a)`, and the unprefactored growth bound
`∀ R ≥ 3, Complex.maxModulus g R ≤ τ + R ^ (D / η * Real.exp (1 / η))`. -/
theorem local_lemma_unconditional_growth_disproof :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ D : ℝ, 1 < D →
      ∃ (κ η A τ ε : ℝ) (W : Set ℂ) (φ : ℂ → ℂ) (N : ℕ) (a : Fin N → ℂ),
        κ ∈ Set.Ioo (0 : ℝ) (1 / 5) ∧ η ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
        2 < A ∧ A ≤ τ ∧
        IsOpen W ∧ IsSimplyConnected W ∧ (0 : ℂ) ∈ W ∧
        DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ Set.BijOn φ (Metric.ball 0 1) W ∧ φ 0 = 0 ∧
        ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)) ∧
        frontier W ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) ∧
        3 * ε * Real.log (1 / ε) < κ * η ∧
        (∀ n : Fin N, a n ∈ Complex.openAnnulusAt 0 (1 + η - ε) (1 + η + ε)) ∧
        Pairwise (fun m n ↦ Disjoint (Metric.ball (a m) (η / 5)) (Metric.ball (a n) (η / 5))) ∧
        ∀ g : ℂ → ℂ, Differentiable ℂ g →
          let E1 := D * τ / (η ^ ((3 : ℝ) / 2) * Real.sqrt κ)
          let E2 := localErrE2 κ η
          (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : Fin N,
            Set.MapsTo g (Metric.ball (a n) ((1 / 10 : ℝ) * δ * s * η))
              (Metric.ball (-(A : ℂ)) (E1 * E2 * δ ^ (1 / D * Real.exp (1 / η) - 1)))) →
          (∀ z : ℂ, ‖z‖ ≤ 1 - κ * η →
            ‖g z - (Function.invFunOn φ (Metric.ball 0 1) z + (τ : ℂ))‖ ≤
              E1 / κ * E2 ^ ((1 : ℝ) / 40)) →
          ¬ (∀ R : ℝ, 3 ≤ R →
              Complex.maxModulus g R ≤ τ + R ^ (D / η * Real.exp (1 / η))) := by
  intro s hs D hD
  let κ : ℝ := 1 / 10
  let M : ℝ := 10 * D / Real.sqrt κ
  obtain ⟨η, ⟨hη0, hη4⟩, hD_le_exp, hη_bound⟩ :=
    exists_small_eta_exp_bound (D := D) (by positivity : 0 < M)
  obtain ⟨ε, hε_mem, hε_bound⟩ :=
    exists_small_eps_log_bound (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < κ * η)
  let K : ℝ := (3 : ℝ) ^ (D / η * Real.exp (1 / η))
  let τ : ℝ := max 300 (100 * K)
  have hτ_ge300 : 300 ≤ τ := le_max_left _ _
  have hτ_geK : 100 * K ≤ τ := le_max_right _ _
  have hτ_pos : 0 < τ := by linarith
  let a : Fin 1 → ℂ := fun _ ↦ ((1 + η : ℝ) : ℂ)
  refine ⟨κ, η, 3, τ, ε, Metric.ball 0 1, id, 1, a, ⟨by norm_num, by norm_num⟩,
    ⟨hη0.le, hη4.le⟩, by norm_num, by linarith, isOpen_ball, isSimplyConnected_unitBall,
    mem_ball_self one_pos, differentiableOn_id, Set.bijOn_id _, rfl, hε_mem,
    frontier_unitBall_subset_annulus hε_mem.1, hε_bound, ?_,
    fun m n hmn ↦ absurd (Subsingleton.elim m n) hmn, ?_⟩
  · intro _; rw [Complex.mem_openAnnulusAt, sub_zero]
    simp only [a, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + η)]
    exact ⟨by linarith [hε_mem.1], by linarith [hε_mem.1]⟩
  · intro g hg E1 E2 hL1 hL2a hL3
    have h1le : (1 : ℝ) ≤ 1 / η := (one_le_div hη0).mpr (by linarith)
    have hη_pow : (1 / η) ^ ((3 : ℝ) / 2) ≤ (1 / η) ^ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1le (show (3 : ℝ) / 2 ≤ (3 : ℕ) by norm_num)
    have hθ_lt : E1 / κ * E2 ^ ((1 : ℝ) / 40) < (1 / 10 : ℝ) * τ := by
      have hrew : E1 / κ = τ * (M * (1 / η) ^ ((3 : ℝ) / 2)) := by
        dsimp [E1, M]
        rw [one_div, Real.inv_rpow hη0.le, show κ = (1 / 10 : ℝ) by rfl]
        field_simp [hη0.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < (1 / 10 : ℝ))).ne',
          (Real.rpow_pos_of_pos hη0 (3 / 2 : ℝ)).ne']
      rw [hrew, show E2 ^ ((1 : ℝ) / 40) = _ from localErrE2_tenth_rpow η, mul_assoc,
        mul_comm (1 / 10 : ℝ)]
      exact mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hη_pow (by positivity)) (Real.exp_pos _).le).trans_lt hη_bound)
        hτ_pos
    have hg0_gt : (9 / 10 : ℝ) * τ < ‖g 0‖ := by
      have hinv0 : Function.invFunOn id (Metric.ball (0 : ℂ) 1) 0 = 0 :=
        (Set.bijOn_id _).injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
      have h0 := hL2a 0 (by rw [norm_zero]; dsimp [κ]; linarith)
      rw [hinv0, zero_add] at h0
      have htri := norm_sub_norm_le (τ : ℂ) (g 0)
      rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le] at htri; linarith
    have hga0_lt : ‖g (a 0)‖ < (11 / 100 : ℝ) * τ := by
      have h1 := mem_ball_iff_norm.mp (hL1 (1 / 2) ⟨by norm_num, by norm_num⟩ 0
        (mem_ball_self (by have := hs.1; positivity)))
      have hexp_nn : 0 ≤ 1 / D * Real.exp (1 / η) - 1 := by
        rw [one_div_mul_eq_div]; linarith [(one_le_div (by linarith : 0 < D)).mpr hD_le_exp]
      have hE2_pos : 0 < E2 := by
        rw [show E2 = localErrE2 κ η from rfl, localErrE2_apply]; positivity
      have hE2_le : E2 ≤ E2 ^ ((1 : ℝ) / 40) := by
        have hle1 : E2 ≤ 1 := by
          rw [show E2 = localErrE2 κ η from rfl, localErrE2_apply]
          exact Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (1 / η - κ / 2)])
        conv_lhs => rw [← Real.rpow_one E2]
        exact Real.rpow_le_rpow_of_exponent_ge hE2_pos hle1 (by norm_num)
      have hE1_nn : 0 ≤ E1 := by dsimp [E1]; positivity
      have hE1_le : E1 ≤ E1 / κ :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < κ)).mpr (by dsimp [κ]; linarith)
      have hrhs : E1 * E2 * (1 / 2 : ℝ) ^ (1 / D * Real.exp (1 / η) - 1) < (1 / 10 : ℝ) * τ := by
        have h2 : E1 * E2 * 1 ≤ (E1 / κ) * E2 ^ ((1 : ℝ) / 40) := by
          rw [mul_one]; exact mul_le_mul hE1_le hE2_le hE2_pos.le (by positivity)
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one (by norm_num) (by norm_num) hexp_nn)
          (by positivity)).trans_lt (h2.trans_lt hθ_lt)
      have htri := norm_add_le (g (a 0) - -((3 : ℝ) : ℂ)) (-((3 : ℝ) : ℂ))
      rw [sub_add_cancel, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at htri
      linarith
    have hg_max : ∀ z ∈ Metric.closedBall (0 : ℂ) 3, ‖g z‖ ≤ (101 / 100 : ℝ) * τ := fun z hz ↦ by
      linarith [Complex.norm_le_maxModulus_of_mem_closedBall hg hz, hL3 3 le_rfl]
    let Mden : ℝ := (102 / 100 : ℝ) * τ
    have hMden_pos : 0 < Mden := by positivity
    let f : ℂ → ℂ := fun z ↦ g z / (Mden : ℂ)
    let w0 : ℂ := f 0
    have hf_lt : ∀ z ∈ Metric.closedBall (0 : ℂ) 3, ‖f z‖ ≤ 101 / 102 := fun z hz ↦ by
      dsimp [f]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hMden_pos.le,
        div_le_iff₀ hMden_pos]; dsimp [Mden]; linarith [hg_max z hz]
    have hw0_lt : ‖w0‖ ≤ 101 / 102 := hf_lt 0 (mem_closedBall_self (by norm_num))
    have hw0_gt : (90 / 102 : ℝ) < ‖w0‖ := by
      dsimp [w0, f]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hMden_pos.le,
        lt_div_iff₀ hMden_pos]; dsimp [Mden]; linarith
    have hfa0_lt : ‖f (a 0)‖ < 11 / 102 := by
      dsimp [f]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hMden_pos.le,
        div_lt_iff₀ hMden_pos]; dsimp [Mden]; linarith
    let F : ℂ → ℂ := fun w ↦ (f (3 * w) - w0) / (1 - starRingEnd ℂ w0 * f (3 * w))
    have h3w_cb : ∀ w ∈ Metric.ball (0 : ℂ) 1, 3 * w ∈ Metric.closedBall (0 : ℂ) 3 := fun w hw ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]; linarith [mem_ball_zero_iff.mp hw]
    have hdenom_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - starRingEnd ℂ w0 * f (3 * w) ≠ 0 :=
      fun w hw heq ↦ lt_irrefl (1 : ℝ) (by
        have hprod : ‖starRingEnd ℂ w0 * f (3 * w)‖ < 1 := by
          rw [norm_mul, Complex.norm_conj]
          nlinarith [hf_lt (3 * w) (h3w_cb w hw), norm_nonneg w0, norm_nonneg (f (3 * w))]
        rwa [(sub_eq_zero.mp heq).symm, norm_one] at hprod)
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
      have hf3 : Differentiable ℂ (fun w : ℂ ↦ f (3 * w)) :=
        (hg.comp (differentiable_id.const_mul (3 : ℂ))).div_const (Mden : ℂ)
      exact (hf3.sub (differentiable_const w0)).differentiableOn.div
        ((differentiable_const (1 : ℂ)).sub (hf3.const_mul (starRingEnd ℂ w0))).differentiableOn
        hdenom_ne
    have hF0 : F 0 = 0 := by simp [F, w0]
    have hF_maps : Set.MapsTo F (Metric.ball 0 1) (Metric.closedBall (F 0) 1) := by
      rw [hF0]; intro w hw; rw [mem_closedBall_zero_iff]; dsimp [F]
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hdenom_ne w hw))]
      have hfa : ‖f (3 * w)‖ < 1 := (hf_lt (3 * w) (h3w_cb w hw)).trans_lt (by norm_num)
      have hwb : ‖w0‖ < 1 := hw0_lt.trans_lt (by norm_num)
      have h_id : ‖1 - starRingEnd ℂ w0 * f (3 * w)‖ ^ 2 - ‖f (3 * w) - w0‖ ^ 2 =
          (1 - ‖f (3 * w)‖ ^ 2) * (1 - ‖w0‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
          Complex.conj_re, Complex.conj_im]; ring
      nlinarith [mul_nonneg (by nlinarith [norm_nonneg (f (3 * w))] : 0 ≤ 1 - ‖f (3 * w)‖ ^ 2)
        (by nlinarith [norm_nonneg w0] : 0 ≤ 1 - ‖w0‖ ^ 2),
        norm_nonneg (f (3 * w) - w0), norm_nonneg (1 - starRingEnd ℂ w0 * f (3 * w))]
    have hw_le : ‖a 0 / 3‖ ≤ 5 / 12 := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ 1 + η)]; linarith
    have hw_mem : a 0 / 3 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have hschw := Complex.dist_le_div_mul_dist_of_mapsTo_ball hF_diff hF_maps hw_mem
    rw [hF0, dist_zero_right, dist_zero_right, div_one, one_mul] at hschw
    have h3a : (3 : ℂ) * (a 0 / 3) = a 0 := by ring
    have hF_eval : ‖f (a 0) - w0‖ / ‖1 - starRingEnd ℂ w0 * f (a 0)‖ ≤ 5 / 12 := by
      dsimp [F] at hschw; rw [h3a, norm_div] at hschw; exact hschw.trans hw_le
    have hden_le : ‖1 - starRingEnd ℂ w0 * f (a 0)‖ ≤ 1 + 11 / 102 :=
      (norm_sub_le _ _).trans (by
        rw [norm_one, norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg w0, norm_nonneg (f (a 0))])
    have hupper := ((div_le_iff₀ (norm_pos_iff.mpr (h3a ▸ hdenom_ne (a 0 / 3) hw_mem))).mp
      hF_eval).trans (mul_le_mul_of_nonneg_left hden_le (by norm_num))
    have hlower := norm_sub_norm_le w0 (f (a 0)); rw [norm_sub_rev] at hlower
    linarith

end

end Papers.arxiv_2511_23343
