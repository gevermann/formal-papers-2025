module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.SchauderExistence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Global Sector Contraction, Uniqueness, Error Estimates, and Stability for the Melan Equation

This module establishes under standard Lean axioms the global order-sector `C²` contraction of the
monotone iteration operator `Φ = melanIterOp`, uniqueness of strong solutions in `[α, β]`, uniform
convergence of the monotone and arbitrary-initial-value iterative sequences, explicit geometric a
priori and a posteriori error bounds, operator `T`-stability (including exclusion of spurious
non-fixed-point limits), and perturbed nested-interval numerical stability for the normalized
classical Melan suspension-bridge boundary value problem in `arXiv:2512.24915v1`.

## Main declarations

* `Papers.arxiv_2512_24915.inDomainD0_of_inOrderSector`,
  `Papers.arxiv_2512_24915.supNormIcc_le_of_inDomainD0`,
  `Papers.arxiv_2512_24915.supNormIcc_sub_le_of_inOrderSector`,
  `Papers.arxiv_2512_24915.abs_integral_sub_le_of_inOrderSector`: Dirichlet domain membership and
  second-order Green operator `L^∞` and integral bounds on `[α, β]`.
* `Papers.arxiv_2512_24915.melanContractionRho`,
  `Papers.arxiv_2512_24915.sSup_deriv2_le_zero`,
  `Papers.arxiv_2512_24915.melanContractionRho_nonneg`,
  `Papers.arxiv_2512_24915.melanContractionRho_lt_one_of_le`,
  `Papers.arxiv_2512_24915.melanContractionRho_lt_one`: hyperbolic contraction factor `ρ` and
  nonnegativity / strict sub-unity estimates.
* `Papers.arxiv_2512_24915.supNormIcc_deriv2_melanIterOp_sub_le`: global `C²` contraction of
  `melanIterOp` across arbitrary (possibly unordered) pairs `u, v ∈ [α, β]`.
* `Papers.arxiv_2512_24915.eqOn_of_isMelanNormalizedSol_inOrderSector`,
  `Papers.arxiv_2512_24915.unique_monotone_iteration_of_le`,
  `Papers.arxiv_2512_24915.theorem_4_2_unique_monotone_iteration`: uniqueness in `[α, β]` and
  uniform convergence from lower, upper, and arbitrary initial functions `y₀ ∈ [α, β]`.
* `Papers.arxiv_2512_24915.remark_4_3_upper_lower_dist`,
  `Papers.arxiv_2512_24915.error_bounds_of_isMelanNormalizedSol`,
  `Papers.arxiv_2512_24915.corollary_4_1_error_bounds`: upper-lower distance decay and two-sided
  a priori / a posteriori geometric error bounds.
* `Papers.arxiv_2512_24915.remark_4_4_t_stability`,
  `Papers.arxiv_2512_24915.remark_4_4_no_spurious_limit`,
  `Papers.arxiv_2512_24915.remark_4_5_perturbed_interval_stability`: Harder–Hicks `T`-stability,
  fixed-point consistency of limits, and numerical damping in perturbed nested intervals.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 4: Theorem 4.2, Remark 4.3,
  Remark 4.4, Corollary 4.1, and Remark 4.5, equations `(4.20)`–`(4.36)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Dirichlet Domain Membership and Second-Order Green Supremum Estimates -/

section GreenZeroSupBounds

/-- Every function `u` in the order sector `[α, β]` between a lower solution `α` and an upper
solution `β` satisfies homogeneous Dirichlet boundary conditions and belongs to `InDomainD0 L`. -/
theorem inDomainD0_of_inOrderSector {a b c L : ℝ} (hL : 0 ≤ L) {p α β u : ℝ → ℝ}
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β) (hu : InOrderSector L α β u) :
    InDomainD0 L u := by
  obtain ⟨hα_dk, -⟩ := isLowerSol_iff.mp hα
  obtain ⟨hβ_dk, -⟩ := isUpperSol_iff.mp hβ
  obtain ⟨hu_c2, hu_ord⟩ := inOrderSector_iff.mp hu
  have hα_bc := isNavierBC_iff.mp (inDomainDK_iff.mp hα_dk).2
  have hβ_bc := isNavierBC_iff.mp (inDomainDK_iff.mp hβ_dk).2
  have h0 := hu_ord 0 (left_mem_Icc.mpr hL)
  have hL_pt := hu_ord L (right_mem_Icc.mpr hL)
  refine inDomainD0_iff.mpr ⟨MemW21Icc.of_contDiffOn hL hu_c2, ?_, ?_⟩
  · linarith [h0.1, h0.2.1, hα_bc.1, hβ_bc.1]
  · linarith [hL_pt.1, hL_pt.2.1, hα_bc.2.1, hβ_bc.2.1]

/-- Pointwise bound `|w(x)| ≤ (L / 4) ∫₀^L |w''(s)| ds` on `[0, L]` for `w ∈ D(K₀) ∩ C²[0, L]`. -/
theorem abs_le_quarter_mul_integral_abs_deriv2_of_inDomainD0 {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : InDomainD0 L w) (hw_c2 : ContDiffOn ℝ 2 w (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |w x| ≤ (L / 4) * ∫ s in 0..L, |iteratedDerivWithin 2 w (Icc 0 L) s| := by
  have hd2_cont : ContinuousOn (iteratedDerivWithin 2 w (Icc 0 L)) (Icc 0 L) :=
    hw_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hg_cont : ContinuousOn (fun s ↦ green0 L x s) (Icc 0 L) :=
    ((continuous_uncurry_green0 L).comp (Continuous.prodMk_right x)).continuousOn
  have hprod_ii : IntervalIntegrable (fun s ↦ green0 L x s * opK0 L w s) volume 0 L :=
    (hg_cont.mul (hd2_cont.neg.congr fun s _ ↦ opK0_apply L w s)).intervalIntegrable_of_Icc hL.le
  have habs_ii : IntervalIntegrable _ volume 0 L := hd2_cont.abs.intervalIntegrable_of_Icc hL.le
  rw [eq_green0Op_opK0 hL hw hx, green0Op_apply]
  calc |∫ s in 0..L, green0 L x s * opK0 L w s|
      ≤ ∫ s in 0..L, |green0 L x s * opK0 L w s| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ s in 0..L, (L / 4) * |iteratedDerivWithin 2 w (Icc 0 L) s| := by
        refine intervalIntegral.integral_mono_on hL.le hprod_ii.abs
          (habs_ii.const_mul (L / 4)) fun s hs ↦ ?_
        have hg_ub :=
          (green0_le_diag hL hx s).trans ((green0_diag_le_mid hL x).trans_eq (green0_mid hL))
        rw [opK0_apply, abs_mul, abs_neg, abs_of_nonneg (green0_nonneg hL hx hs)]
        exact mul_le_mul_of_nonneg_right hg_ub (abs_nonneg _)
    _ = (L / 4) * ∫ s in 0..L, |iteratedDerivWithin 2 w (Icc 0 L) s| :=
        intervalIntegral.integral_const_mul _ _

/-- Supremum norm Poincaré–Green inequality `‖w‖_∞ ≤ (L² / 4) ‖w''‖_∞` for
`w ∈ D(K₀) ∩ C²[0, L]`. -/
theorem supNormIcc_le_of_inDomainD0 {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : InDomainD0 L w) (hw_c2 : ContDiffOn ℝ 2 w (Icc 0 L)) :
    supNormIcc L w ≤ (L ^ 2 / 4) * supNormIcc L (iteratedDerivWithin 2 w (Icc 0 L)) := by
  have hd2_cont : ContinuousOn (iteratedDerivWithin 2 w (Icc 0 L)) (Icc 0 L) :=
    hw_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  refine (supNormIcc_le_iff hL.le hw_c2.continuousOn).mpr fun x hx ↦ ?_
  have hint_le : ∫ s in 0..L, |iteratedDerivWithin 2 w (Icc 0 L) s| ≤
      L * supNormIcc L (iteratedDerivWithin 2 w (Icc 0 L)) := by
    calc ∫ s in 0..L, |iteratedDerivWithin 2 w (Icc 0 L) s|
        ≤ ∫ _s in 0..L, supNormIcc L (iteratedDerivWithin 2 w (Icc 0 L)) :=
          intervalIntegral.integral_mono_on hL.le (hd2_cont.abs.intervalIntegrable_of_Icc hL.le)
            intervalIntegrable_const fun s hs ↦ abs_le_supNormIcc hd2_cont hs
      _ = L * supNormIcc L (iteratedDerivWithin 2 w (Icc 0 L)) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  calc |w x|
      ≤ (L / 4) * ∫ s in 0..L, |iteratedDerivWithin 2 w (Icc 0 L) s| :=
        abs_le_quarter_mul_integral_abs_deriv2_of_inDomainD0 hL hw hw_c2 hx
    _ ≤ (L / 4) * (L * supNormIcc L (iteratedDerivWithin 2 w (Icc 0 L))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (L ^ 2 / 4) * supNormIcc L (iteratedDerivWithin 2 w (Icc 0 L)) := by ring

/-- For any `u, v ∈ [α, β]`, `‖u - v‖_∞ ≤ (L² / 4) ‖u'' - v''‖_∞` on `[0, L]`. -/
theorem supNormIcc_sub_le_of_inOrderSector {a b c L : ℝ} (hL : 0 < L) {p α β u v : ℝ → ℝ}
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hu : InOrderSector L α β u) (hv : InOrderSector L α β v) :
    supNormIcc L (fun x ↦ u x - v x) ≤ (L ^ 2 / 4) * supNormIcc L
      (fun s ↦ iteratedDerivWithin 2 u (Icc 0 L) s - iteratedDerivWithin 2 v (Icc 0 L) s) := by
  have hu_c2 := (inOrderSector_iff.mp hu).1
  have hv_c2 := (inOrderSector_iff.mp hv).1
  have hsub_d0 := (inDomainD0_of_inOrderSector hL.le hα hβ hu).sub hL
    (inDomainD0_of_inOrderSector hL.le hα hβ hv)
  rw [← supNormIcc_congr (fun _ hs ↦ iteratedDerivWithin_sub_Icc hL hu_c2 hv_c2 hs)]
  exact supNormIcc_le_of_inDomainD0 hL hsub_d0 (hu_c2.sub hv_c2)

/-- Integral difference bound `|∫₀^L u - ∫₀^L v| ≤ (L³ / 4) ‖u'' - v''‖_∞` for `u, v ∈ [α, β]`. -/
theorem abs_integral_sub_le_of_inOrderSector {a b c L : ℝ} (hL : 0 < L) {p α β u v : ℝ → ℝ}
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hu : InOrderSector L α β u) (hv : InOrderSector L α β v) :
    |(∫ t in 0..L, u t) - (∫ t in 0..L, v t)| ≤ (L ^ 3 / 4) * supNormIcc L
      (fun s ↦ iteratedDerivWithin 2 u (Icc 0 L) s - iteratedDerivWithin 2 v (Icc 0 L) s) := by
  have hu_c2 := (inOrderSector_iff.mp hu).1
  have hv_c2 := (inOrderSector_iff.mp hv).1
  have hsub_cont : ContinuousOn (fun t ↦ u t - v t) (Icc 0 L) :=
    hu_c2.continuousOn.sub hv_c2.continuousOn
  rw [← intervalIntegral.integral_sub (hu_c2.continuousOn.intervalIntegrable_of_Icc hL.le)
    (hv_c2.continuousOn.intervalIntegrable_of_Icc hL.le)]
  calc |∫ t in 0..L, (u t - v t)|
      ≤ ∫ t in 0..L, |u t - v t| := intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ _t in 0..L, supNormIcc L (fun x ↦ u x - v x) :=
        intervalIntegral.integral_mono_on hL.le (hsub_cont.abs.intervalIntegrable_of_Icc hL.le)
          intervalIntegrable_const fun t ht ↦ abs_le_supNormIcc hsub_cont ht
    _ = L * supNormIcc L (fun x ↦ u x - v x) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ L * ((L ^ 2 / 4) * supNormIcc L
          (fun s ↦ iteratedDerivWithin 2 u (Icc 0 L) s - iteratedDerivWithin 2 v (Icc 0 L) s)) :=
        mul_le_mul_of_nonneg_left (supNormIcc_sub_le_of_inOrderSector hL hα hβ hu hv) hL.le
    _ = (L ^ 3 / 4) * supNormIcc L
          (fun s ↦ iteratedDerivWithin 2 u (Icc 0 L) s - iteratedDerivWithin 2 v (Icc 0 L) s) := by
        ring

end GreenZeroSupBounds

/-! ### Hyperbolic Sector Contraction Factor `melanContractionRho` -/

section ContractionFactor

/-- Sector `C²` contraction factor
`ρ = L (tanh(√M L / 2) / (2 √M)) [M - (a + b ∫₀^L α) + (L³ / 4) (N - c + b sup_{[0, L]} α'')]`. -/
noncomputable def melanContractionRho (a b c M N L : ℝ) (α : ℝ → ℝ) : ℝ :=
  L * (Real.tanh (√M * L / 2) / (2 * √M)) *
    (M - (a + b * ∫ t in 0..L, α t) +
      L ^ 3 / 4 * (N - c + b * sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L)))

/-- Definitional unfolding of `melanContractionRho`. -/
theorem melanContractionRho_def (a b c M N L : ℝ) (α : ℝ → ℝ) :
    melanContractionRho a b c M N L α =
      L * (Real.tanh (√M * L / 2) / (2 * √M)) *
        (M - (a + b * ∫ t in 0..L, α t) +
          L ^ 3 / 4 * (N - c + b * sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L))) := by
  rfl

/-- Pointwise upper bound `α''(x) ≤ sSup (α'' '' [0, L])` on `[0, L]` (`0 < L`, `α ∈ C²[0, L]`). -/
theorem le_sSup_deriv2 {L : ℝ} (hL : 0 < L) {α : ℝ → ℝ} (hα : ContDiffOn ℝ 2 α (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 α (Icc 0 L) x ≤
      sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L) :=
  le_csSup ((isCompact_Icc.image_of_continuousOn
    (hα.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL))).bddAbove) ⟨x, hx, rfl⟩

/-- Upper-bound equivalence for `sSup (α'' '' [0, L])` (`0 < L`, `α ∈ C²[0, L]`). -/
theorem sSup_deriv2_le_iff {L C : ℝ} (hL : 0 < L) {α : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α (Icc 0 L)) :
    sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L) ≤ C ↔
      ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ C := by
  have hbdd : BddAbove (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L) :=
    (isCompact_Icc.image_of_continuousOn
      (hα.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL))).bddAbove
  rw [csSup_le_iff hbdd ((nonempty_Icc.mpr hL.le).image _)]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ ↦ hy ▸ h x hx⟩

/-- If `0 < L`, `α ∈ C²[0, L]`, and `α'' ≤ 0` on `[0, L]`, then `sSup (α'' '' [0, L]) ≤ 0`. -/
theorem sSup_deriv2_le_zero {L : ℝ} (hL : 0 < L) {α : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α (Icc 0 L))
    (hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0) :
    sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L) ≤ 0 :=
  (sSup_deriv2_le_iff hL hα).mpr hα_np

private lemma melanContractionBracket_nonneg {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    {α β : ℝ → ℝ} (hα : ContDiffOn ℝ 2 α (Icc 0 L)) (hβ : ContDiffOn ℝ 2 β (Icc 0 L))
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    0 ≤ M - (a + b * ∫ t in 0..L, α t) +
      L ^ 3 / 4 * (N - c + b * sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hI_le : ∫ t in 0..L, α t ≤ ∫ t in 0..L, β t :=
    intervalIntegral.integral_mono_on hL.le (hα.continuousOn.intervalIntegrable_of_Icc hL.le)
      (hβ.continuousOn.intervalIntegrable_of_Icc hL.le) fun t ht ↦ (hord t ht).1
  have hd2_le := (sInf_deriv2_le hL hβ h0).trans ((hord 0 h0).2.trans (le_sSup_deriv2 hL hα h0))
  have h1 : 0 ≤ M - (a + b * ∫ t in 0..L, α t) := by
    linarith [mul_le_mul_of_nonneg_left hI_le hb]
  have h2 : 0 ≤ N - c + b * sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L) := by
    linarith [mul_le_mul_of_nonneg_left hd2_le hb]
  exact add_nonneg h1 (mul_nonneg (by positivity) h2)

/-- Nonnegativity `0 ≤ melanContractionRho a b c M N L α` for an ordered pair `(α, β)` satisfying
the shift thresholds. -/
theorem melanContractionRho_nonneg {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L) (hM : 0 < M)
    {α β : ℝ → ℝ} (hα : ContDiffOn ℝ 2 α (Icc 0 L)) (hβ : ContDiffOn ℝ 2 β (Icc 0 L))
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    0 ≤ melanContractionRho a b c M N L α := by
  have hμ : 0 < √M := Real.sqrt_pos.mpr hM
  have htanh : 0 ≤ Real.tanh (√M * L / 2) := tanh_nonneg_of_nonneg (by positivity)
  rw [melanContractionRho_def]
  exact mul_nonneg (mul_nonneg hL.le (div_nonneg htanh (by positivity)))
    (melanContractionBracket_nonneg hb hL hα hβ hM_bd hN_bd hord)

/-- Strict sub-unity `melanContractionRho a b c M N L α < 1` under the non-strict uniqueness
threshold `L³ N / 4 + M - 4 / L² ≤ a + b ∫₀^L α + (L³ / 4) c` and `α'' ≤ 0` on `[0, L]`. -/
theorem melanContractionRho_lt_one_of_le {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L) (hM : 0 < M)
    {α β : ℝ → ℝ} (hα : ContDiffOn ℝ 2 α (Icc 0 L)) (hβ : ContDiffOn ℝ 2 β (Icc 0 L))
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x)
    (hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 ≤
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c) :
    melanContractionRho a b c M N L α < 1 := by
  rw [melanContractionRho_def]
  set B : ℝ := M - (a + b * ∫ t in 0..L, α t) +
    L ^ 3 / 4 * (N - c + b * sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L))
  have hB_nn : 0 ≤ B := melanContractionBracket_nonneg hb hL hα hβ hM_bd hN_bd hord
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · rw [← hB0, mul_zero]; exact zero_lt_one
  · have hμ : 0 < √M := Real.sqrt_pos.mpr hM
    have htanh_lt : Real.tanh (√M * L / 2) / (2 * √M) < L / 4 := by
      calc Real.tanh (√M * L / 2) / (2 * √M)
          < (√M * L / 2) / (2 * √M) :=
            div_lt_div_of_pos_right (tanh_lt_self_of_pos (by positivity)) (by positivity)
        _ = L / 4 := by field_simp [hμ.ne']; ring
    have hB_le : B ≤ 4 / L ^ 2 := by
      have hterm : L ^ 3 / 4 * (b * sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos hb (sSup_deriv2_le_zero hL hα hα_np))
      dsimp only [B]; linarith
    calc L * (Real.tanh (√M * L / 2) / (2 * √M)) * B
        < L * (L / 4) * B :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left htanh_lt hL) hB_pos
      _ = (L ^ 2 / 4) * B := by ring
      _ ≤ (L ^ 2 / 4) * (4 / L ^ 2) := mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 1 := by field_simp [hL.ne']

/-- Strict sub-unity `melanContractionRho a b c M N L α < 1` under the strict uniqueness
inequality `L³ N / 4 + M - 4 / L² < a + b ∫₀^L α + (L³ / 4) c`. -/
theorem melanContractionRho_lt_one {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L) (hM : 0 < M)
    {α β : ℝ → ℝ} (hα : ContDiffOn ℝ 2 α (Icc 0 L)) (hβ : ContDiffOn ℝ 2 β (Icc 0 L))
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x)
    (hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 <
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c) :
    melanContractionRho a b c M N L α < 1 :=
  melanContractionRho_lt_one_of_le hb hL hM hα hβ hM_bd hN_bd hord hα_np huniq.le

end ContractionFactor

/-! ### Master Global Sector `C²`-Contraction of `melanIterOp` -/

section GlobalSectorContraction

private lemma deriv2_lessStiffAnalyticSol_sub_eq {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IntegrableOn f₁ (Icc 0 L)) (hf₂ : IntegrableOn f₂ (Icc 0 L))
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f₂) (Icc 0 L) x -
      iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f₁) (Icc 0 L) x =
      iteratedDerivWithin 2 (lessStiffAnalyticSol M N L (f₂ - f₁)) (Icc 0 L) x := by
  have hgk_sub : ∀ z, greenKOp M L f₂ z - greenKOp M L f₁ z = greenKOp M L (f₂ - f₁) z :=
    fun z ↦ by
      have hg1 : ContinuousOn (fun s ↦ greenK M L z s) (Icc 0 L) :=
        ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right z)).continuousOn
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
        (hf₂.continuousOn_mul hg1 isCompact_Icc)
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
        (hf₁.continuousOn_mul hg1 isCompact_Icc)
      rw [greenKOp_apply, greenKOp_apply, greenKOp_apply, ← intervalIntegral.integral_sub hi2 hi1]
      exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [Pi.sub_apply]; ring
  have hgk_ii2 : IntervalIntegrable _ volume 0 L := ((memW41Icc_iff.mp (inDomainDK_iff.mp
    (greenKOp_inDomainDK hM hL hf₂)).1).1.continuousOn).intervalIntegrable_of_Icc hL.le
  have hgk_ii1 : IntervalIntegrable _ volume 0 L := ((memW41Icc_iff.mp (inDomainDK_iff.mp
    (greenKOp_inDomainDK hM hL hf₁)).1).1.continuousOn).intervalIntegrable_of_Icc hL.le
  have heq : EqOn (fun t ↦ lessStiffAnalyticSol M N L f₂ t - lessStiffAnalyticSol M N L f₁ t)
      (lessStiffAnalyticSol M N L (f₂ - f₁)) (Icc 0 L) := fun t _ ↦ by
    have hint_sub : (∫ u in 0..L, greenKOp M L f₂ u) - (∫ u in 0..L, greenKOp M L f₁ u) =
        ∫ u in 0..L, greenKOp M L (f₂ - f₁) u := by
      rw [← intervalIntegral.integral_sub hgk_ii2 hgk_ii1]
      exact intervalIntegral.integral_congr fun u _ ↦ hgk_sub u
    dsimp only
    rw [lessStiffAnalyticSol_apply, lessStiffAnalyticSol_apply, lessStiffAnalyticSol_apply,
      ← hgk_sub t, ← hint_sub]
    ring
  have hc2_1 :=
    (inDomainDK_iff.mp (lessStiffAnalyticSol_inDomainDK (N := N) hM hL hf₁)).1.contDiffOn_two
  have hc2_2 :=
    (inDomainDK_iff.mp (lessStiffAnalyticSol_inDomainDK (N := N) hM hL hf₂)).1.contDiffOn_two
  rw [← iteratedDerivWithin_sub_Icc hL hc2_2 hc2_1 hx, iteratedDerivWithin_congr heq hx]

private lemma deriv2_lessStiffAnalyticSol_antitone {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN0 : 0 ≤ N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IntegrableOn f₁ (Icc 0 L)) (hf₂ : IntegrableOn f₂ (Icc 0 L))
    (hle : ∀ s ∈ Icc 0 L, f₁ s ≤ f₂ s) {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f₂) (Icc 0 L) x ≤
      iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f₁) (Icc 0 L) x := by
  have hd2_np := (theorem_3_1_nonneg_of_forall hM hL hN0 hN_sigma (hf₂.sub hf₁)
    (fun s hs ↦ sub_nonneg.mpr (hle s hs)) hx).2
  linarith [deriv2_lessStiffAnalyticSol_sub_eq (N := N) hM hL hf₁ hf₂ hx]

private lemma deriv2_sol_diff_le_greenMOp_of_nonneg {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN0 : 0 ≤ N) {f₁ f₂ : ℝ → ℝ} (hf₁ : IntegrableOn f₁ (Icc 0 L))
    (hf₂ : IntegrableOn f₂ (Icc 0 L)) (hle : ∀ s ∈ Icc 0 L, f₁ s ≤ f₂ s)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f₁) (Icc 0 L) x -
        iteratedDerivWithin 2 (lessStiffAnalyticSol M N L f₂) (Icc 0 L) x ≤
      greenMOp M L (f₂ - f₁) x := by
  have hd2_eq := deriv2_lessStiffAnalyticSol_sub_eq (N := N) hM hL hf₁ hf₂ hx
  have hgk_nn : 0 ≤ ∫ u in 0..L, greenKOp M L (f₂ - f₁) u :=
    intervalIntegral.integral_nonneg hL.le fun u hu ↦ by
      rw [greenKOp_apply]
      exact intervalIntegral.integral_nonneg hL.le fun s hs ↦
        mul_nonneg (greenK_nonneg hM hL hu hs) (sub_nonneg.mpr (hle s hs))
  have hgm_nn : 0 ≤ ∫ s in 0..L, greenM M L x s :=
    intervalIntegral.integral_nonneg hL.le fun s hs ↦ greenM_nonneg hL hM hx hs
  have hden_pos : 0 < 1 + N * melanZeta M L := by
    linarith [mul_nonneg hN0 (melanZeta_pos hM hL).le]
  have hrem_nn : 0 ≤ (N * ∫ u in 0..L, greenKOp M L (f₂ - f₁) u) /
      (1 + N * melanZeta M L) * ∫ s in 0..L, greenM M L x s :=
    mul_nonneg (div_nonneg (mul_nonneg hN0 hgk_nn) hden_pos.le) hgm_nn
  have hform := iteratedDerivWithin_two_lessStiffAnalyticSol (N := N) hM hL (hf₂.sub hf₁) hx
  rw [double_integral_greenK hM hL] at hform
  linarith

private lemma max_sub_min_eq_abs (x y : ℝ) : max x y - min x y = |x - y| := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- **Global order-sector `C²` contraction**: for any (not necessarily ordered) pair `u, v` in
`[α, β]`, `‖(Φ u)'' - (Φ v)''‖_∞ ≤ melanContractionRho a b c M N L α * ‖u'' - v''‖_∞`. -/
theorem supNormIcc_deriv2_melanIterOp_sub_le {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 ≤ N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β u v : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hu : InOrderSector L α β u) (hv : InOrderSector L α β v) :
    supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (melanIterOp a b c M N L p u) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanIterOp a b c M N L p v) (Icc 0 L) x) ≤
      melanContractionRho a b c M N L α *
        supNormIcc L (fun x ↦
          iteratedDerivWithin 2 u (Icc 0 L) x - iteratedDerivWithin 2 v (Icc 0 L) x) := by
  obtain ⟨hu_c2, hu_ord⟩ := inOrderSector_iff.mp hu
  obtain ⟨hv_c2, hv_ord⟩ := inOrderSector_iff.mp hv
  have hα_c2 := (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two
  have hβ_c2 := (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
  have hdu_cont := hu_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hdv_cont := hv_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hφu_c2 := (inDomainDK_iff.mp
    (melanIterOp_inDomainDK (a := a) (b := b) (c := c) (N := N) hM hL hp hu_c2)).1.contDiffOn_two
  have hφv_c2 := (inDomainDK_iff.mp
    (melanIterOp_inDomainDK (a := a) (b := b) (c := c) (N := N) hM hL hp hv_c2)).1.contDiffOn_two
  have hdφ_cont : ContinuousOn (fun x ↦
      iteratedDerivWithin 2 (melanIterOp a b c M N L p u) (Icc 0 L) x -
        iteratedDerivWithin 2 (melanIterOp a b c M N L p v) (Icc 0 L) x) (Icc 0 L) :=
    (hφu_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)).sub
      (hφv_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL))
  set Iu : ℝ := ∫ t in 0..L, u t
  set Iv : ℝ := ∫ t in 0..L, v t
  set I₁ : ℝ := min Iu Iv
  set I₂ : ℝ := max Iu Iv
  let w₁ : ℝ → ℝ := fun s ↦
    max (iteratedDerivWithin 2 u (Icc 0 L) s) (iteratedDerivWithin 2 v (Icc 0 L) s)
  let w₂ : ℝ → ℝ := fun s ↦
    min (iteratedDerivWithin 2 u (Icc 0 L) s) (iteratedDerivWithin 2 v (Icc 0 L) s)
  let F_lo : ℝ → ℝ := fun s ↦ p s + (a + b * I₁ - M) * w₁ s + (N - c) * I₁
  let F_hi : ℝ → ℝ := fun s ↦ p s + (a + b * I₂ - M) * w₂ s + (N - c) * I₂
  have hFlo_int : IntegrableOn F_lo (Icc 0 L) :=
    (hp.add (continuousOn_const.mul (hdu_cont.sup hdv_cont)).integrableOn_Icc).add
      continuousOn_const.integrableOn_Icc
  have hFhi_int : IntegrableOn F_hi (Icc 0 L) :=
    (hp.add (continuousOn_const.mul (hdu_cont.inf hdv_cont)).integrableOn_Icc).add
      continuousOn_const.integrableOn_Icc
  have hFu_int := integrableOn_melanShiftedF (a := a) (b := b) (c := c) (M := M) (N := N)
    hL hp hu_c2
  have hFv_int := integrableOn_melanShiftedF (a := a) (b := b) (c := c) (M := M) (N := N)
    hL hp hv_c2
  have hI_sec : ∀ z, InOrderSector L α β z →
      (∫ t in 0..L, α t) ≤ (∫ t in 0..L, z t) ∧ (∫ t in 0..L, z t) ≤ ∫ t in 0..L, β t :=
    fun z hz ↦ by
      obtain ⟨hz_c2, hz_ord⟩ := inOrderSector_iff.mp hz
      exact ⟨intervalIntegral.integral_mono_on hL.le
          (hα_c2.continuousOn.intervalIntegrable_of_Icc hL.le)
          (hz_c2.continuousOn.intervalIntegrable_of_Icc hL.le) fun t ht ↦ (hz_ord t ht).1,
        intervalIntegral.integral_mono_on hL.le
          (hz_c2.continuousOn.intervalIntegrable_of_Icc hL.le)
          (hβ_c2.continuousOn.intervalIntegrable_of_Icc hL.le) fun t ht ↦ (hz_ord t ht).2.1⟩
  have hI₁_ge : ∫ t in 0..L, α t ≤ I₁ := le_min (hI_sec u hu).1 (hI_sec v hv).1
  have hI₂_le : I₂ ≤ ∫ t in 0..L, β t := max_le (hI_sec u hu).2 (hI_sec v hv).2
  have hI₁_le_I₂ : I₁ ≤ I₂ := (min_le_left Iu Iv).trans (le_max_left Iu Iv)
  have henv : ∀ (z : ℝ → ℝ),
      (I₁ ≤ (∫ t in 0..L, z t) ∧ (∫ t in 0..L, z t) ≤ I₂) →
      (∀ s ∈ Icc 0 L, w₂ s ≤ iteratedDerivWithin 2 z (Icc 0 L) s ∧
        iteratedDerivWithin 2 z (Icc 0 L) s ≤ w₁ s) →
      ∀ s ∈ Icc 0 L,
        F_lo s ≤ melanShiftedF a b c M N L p z s ∧ melanShiftedF a b c M N L p z s ≤ F_hi s := by
    intro z hIz hdz s hs
    have hw₂_ge_β : sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ w₂ s :=
      (sInf_deriv2_le hL hβ_c2 hs).trans (le_min (hu_ord s hs).2.2.1 (hv_ord s hs).2.2.1)
    have hdz_ge_β := hw₂_ge_β.trans (hdz s hs).1
    have hc_M1 : 0 ≤ M - (a + b * I₁) := by
      linarith [mul_le_mul_of_nonneg_left (hI₁_le_I₂.trans hI₂_le) hb]
    have hc_Mz : 0 ≤ M - (a + b * ∫ t in 0..L, z t) := by
      linarith [mul_le_mul_of_nonneg_left (hIz.2.trans hI₂_le) hb]
    have hc_Nz : 0 ≤ N - c + b * iteratedDerivWithin 2 z (Icc 0 L) s := by
      linarith [mul_le_mul_of_nonneg_left hdz_ge_β hb]
    have hc_N2 : 0 ≤ N - c + b * w₂ s := by linarith [mul_le_mul_of_nonneg_left hw₂_ge_β hb]
    have hid_lo : melanShiftedF a b c M N L p z s - F_lo s =
        (M - (a + b * I₁)) * (w₁ s - iteratedDerivWithin 2 z (Icc 0 L) s) +
          (N - c + b * iteratedDerivWithin 2 z (Icc 0 L) s) * ((∫ t in 0..L, z t) - I₁) := by
      dsimp only [F_lo]; rw [melanShiftedF_apply, melanRhsF_apply]; ring
    have hid_hi : F_hi s - melanShiftedF a b c M N L p z s =
        (M - (a + b * ∫ t in 0..L, z t)) * (iteratedDerivWithin 2 z (Icc 0 L) s - w₂ s) +
          (N - c + b * w₂ s) * (I₂ - ∫ t in 0..L, z t) := by
      dsimp only [F_hi]; rw [melanShiftedF_apply, melanRhsF_apply]; ring
    exact ⟨by linarith [mul_nonneg hc_M1 (sub_nonneg.mpr (hdz s hs).2),
        mul_nonneg hc_Nz (sub_nonneg.mpr hIz.1)],
      by linarith [mul_nonneg hc_Mz (sub_nonneg.mpr (hdz s hs).1),
        mul_nonneg hc_N2 (sub_nonneg.mpr hIz.2)]⟩
  have henv_u := henv u ⟨min_le_left _ _, le_max_left _ _⟩
    (fun _ _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩)
  have henv_v := henv v ⟨min_le_right _ _, le_max_right _ _⟩
    (fun _ _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩)
  have hFlo_le_Fhi : ∀ s ∈ Icc 0 L, F_lo s ≤ F_hi s :=
    fun s hs ↦ (henv_u s hs).1.trans (henv_u s hs).2
  set D : ℝ := supNormIcc L
    (fun s ↦ iteratedDerivWithin 2 u (Icc 0 L) s - iteratedDerivWithin 2 v (Icc 0 L) s)
  set B_ρ : ℝ := M - (a + b * ∫ t in 0..L, α t) +
    L ^ 3 / 4 * (N - c + b * sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L))
  have hduv_cont : ContinuousOn
      (fun s ↦ iteratedDerivWithin 2 u (Icc 0 L) s - iteratedDerivWithin 2 v (Icc 0 L) s)
      (Icc 0 L) := hdu_cont.sub hdv_cont
  have hI_diff : I₂ - I₁ ≤ (L ^ 3 / 4) * D := by
    rw [show I₂ - I₁ = |Iu - Iv| from max_sub_min_eq_abs Iu Iv]
    exact abs_integral_sub_le_of_inOrderSector hL hα hβ hu hv
  have hΔF_le : ∀ s ∈ Icc 0 L, (F_hi - F_lo) s ≤ B_ρ * D := fun s hs ↦ by
    have hid : (F_hi - F_lo) s =
        (M - (a + b * I₁)) * (w₁ s - w₂ s) + (N - c + b * w₂ s) * (I₂ - I₁) := by
      dsimp only [Pi.sub_apply, F_hi, F_lo]; ring
    have hw_diff : w₁ s - w₂ s ≤ D := by
      rw [show w₁ s - w₂ s =
        |iteratedDerivWithin 2 u (Icc 0 L) s - iteratedDerivWithin 2 v (Icc 0 L) s| from
          max_sub_min_eq_abs _ _]
      exact abs_le_supNormIcc hduv_cont hs
    have hc1_nn : 0 ≤ M - (a + b * I₁) := by
      linarith [mul_le_mul_of_nonneg_left (hI₁_le_I₂.trans hI₂_le) hb]
    have hc1_ub : M - (a + b * I₁) ≤ M - (a + b * ∫ t in 0..L, α t) := by
      linarith [mul_le_mul_of_nonneg_left hI₁_ge hb]
    have hw₂_ge_β : sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ w₂ s :=
      (sInf_deriv2_le hL hβ_c2 hs).trans (le_min (hu_ord s hs).2.2.1 (hv_ord s hs).2.2.1)
    have hw₂_le_α : w₂ s ≤ sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L) :=
      (min_le_left _ _).trans ((hu_ord s hs).2.2.2.trans (le_sSup_deriv2 hL hα_c2 hs))
    have hc2_nn : 0 ≤ N - c + b * w₂ s := by linarith [mul_le_mul_of_nonneg_left hw₂_ge_β hb]
    have hc2_ub : N - c + b * w₂ s ≤
        N - c + b * sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L) := by
      linarith [mul_le_mul_of_nonneg_left hw₂_le_α hb]
    rw [hid]
    calc (M - (a + b * I₁)) * (w₁ s - w₂ s) + (N - c + b * w₂ s) * (I₂ - I₁)
        ≤ (M - (a + b * ∫ t in 0..L, α t)) * D +
            (N - c + b * sSup (iteratedDerivWithin 2 α (Icc 0 L) '' Icc 0 L)) *
              ((L ^ 3 / 4) * D) :=
          add_le_add
            (mul_le_mul hc1_ub hw_diff (sub_nonneg.mpr min_le_max) (hc1_nn.trans hc1_ub))
            (mul_le_mul hc2_ub hI_diff (sub_nonneg.mpr hI₁_le_I₂) (hc2_nn.trans hc2_ub))
      _ = B_ρ * D := by dsimp only [B_ρ]; ring
  refine (supNormIcc_le_iff hL.le hdφ_cont).mpr fun x hx ↦ ?_
  have hu_lo := deriv2_lessStiffAnalyticSol_antitone hM hL hN0 hN_sigma hFlo_int hFu_int
    (fun s hs ↦ (henv_u s hs).1) hx
  have hu_hi := deriv2_lessStiffAnalyticSol_antitone hM hL hN0 hN_sigma hFu_int hFhi_int
    (fun s hs ↦ (henv_u s hs).2) hx
  have hv_lo := deriv2_lessStiffAnalyticSol_antitone hM hL hN0 hN_sigma hFlo_int hFv_int
    (fun s hs ↦ (henv_v s hs).1) hx
  have hv_hi := deriv2_lessStiffAnalyticSol_antitone hM hL hN0 hN_sigma hFv_int hFhi_int
    (fun s hs ↦ (henv_v s hs).2) hx
  rw [← melanIterOp_def] at hu_lo hu_hi hv_lo hv_hi
  have habs_le : |iteratedDerivWithin 2 (melanIterOp a b c M N L p u) (Icc 0 L) x -
      iteratedDerivWithin 2 (melanIterOp a b c M N L p v) (Icc 0 L) x| ≤
      iteratedDerivWithin 2 (lessStiffAnalyticSol M N L F_lo) (Icc 0 L) x -
        iteratedDerivWithin 2 (lessStiffAnalyticSol M N L F_hi) (Icc 0 L) x :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hgm_int : IntervalIntegrable (fun s ↦ greenM M L x s * (F_hi - F_lo) s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      ((hFhi_int.sub hFlo_int).continuousOn_mul
        ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right x)).continuousOn
        isCompact_Icc)
  calc |iteratedDerivWithin 2 (melanIterOp a b c M N L p u) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanIterOp a b c M N L p v) (Icc 0 L) x|
      ≤ greenMOp M L (F_hi - F_lo) x :=
        habs_le.trans (deriv2_sol_diff_le_greenMOp_of_nonneg hM hL hN0 hFlo_int hFhi_int
          hFlo_le_Fhi hx)
    _ = ∫ s in 0..L, greenM M L x s * (F_hi - F_lo) s := greenMOp_apply M L _ x
    _ ≤ ∫ _s in 0..L, (Real.tanh (√M * L / 2) / (2 * √M)) * (B_ρ * D) := by
        refine intervalIntegral.integral_mono_on hL.le hgm_int intervalIntegrable_const
          fun s hs ↦ ?_
        have hg_ub := (greenM_le_diag hL hM hx s).trans
          ((greenM_diag_le_mid hL hM x).trans_eq (greenM_mid hL hM))
        have hμ : 0 < √M := Real.sqrt_pos.mpr hM
        exact mul_le_mul hg_ub (hΔF_le s hs) (sub_nonneg.mpr (hFlo_le_Fhi s hs))
          (div_nonneg (tanh_nonneg_of_nonneg (by positivity)) (by positivity))
    _ = melanContractionRho a b c M N L α * D := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, melanContractionRho_def]
        dsimp only [B_ρ]; ring

end GlobalSectorContraction

/-! ### Uniqueness, Error Bounds, `T`-Stability, and Numerical Damping -/

section UniquenessErrorAndStability

/-- Uniqueness of strong solutions on `[α, β]` whenever `melanContractionRho a b c M N L α < 1`. -/
theorem eqOn_of_isMelanNormalizedSol_inOrderSector {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 ≤ N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β w₁ w₂ : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hρ_lt : melanContractionRho a b c M N L α < 1)
    (hw₁ : IsMelanNormalizedSol a b c L p w₁) (hw₁_sec : InOrderSector L α β w₁)
    (hw₂ : IsMelanNormalizedSol a b c L p w₂) (hw₂_sec : InOrderSector L α β w₂) :
    EqOn w₁ w₂ (Icc 0 L) := by
  obtain ⟨hw₁_c2, hfix₁⟩ := (isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0 hL hp).mp hw₁
  obtain ⟨hw₂_c2, hfix₂⟩ := (isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0 hL hp).mp hw₂
  have hd2_cont : ContinuousOn
      (fun x ↦ iteratedDerivWithin 2 w₁ (Icc 0 L) x - iteratedDerivWithin 2 w₂ (Icc 0 L) x)
      (Icc 0 L) :=
    (hw₁_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)).sub
      (hw₂_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL))
  have hd2_congr : EqOn (fun x ↦
      iteratedDerivWithin 2 (melanIterOp a b c M N L p w₁) (Icc 0 L) x -
        iteratedDerivWithin 2 (melanIterOp a b c M N L p w₂) (Icc 0 L) x)
      (fun x ↦ iteratedDerivWithin 2 w₁ (Icc 0 L) x - iteratedDerivWithin 2 w₂ (Icc 0 L) x)
      (Icc 0 L) := fun x hx ↦ by
    dsimp only; rw [iteratedDerivWithin_congr hfix₁ hx, iteratedDerivWithin_congr hfix₂ hx]
  have hcontr := supNormIcc_deriv2_melanIterOp_sub_le hb hL hM hN0 hN_sigma hp hα hβ
    hM_bd hN_bd hw₁_sec hw₂_sec
  rw [supNormIcc_congr hd2_congr] at hcontr
  have hd2_nn := supNormIcc_nonneg hL.le hd2_cont
  have hd2_zero : supNormIcc L
      (fun x ↦ iteratedDerivWithin 2 w₁ (Icc 0 L) x - iteratedDerivWithin 2 w₂ (Icc 0 L) x) =
      0 := by nlinarith
  have hw_sub_le := supNormIcc_sub_le_of_inOrderSector hL hα hβ hw₁_sec hw₂_sec
  rw [hd2_zero, mul_zero] at hw_sub_le
  have hw_cont : ContinuousOn (fun x ↦ w₁ x - w₂ x) (Icc 0 L) :=
    hw₁_c2.continuousOn.sub hw₂_c2.continuousOn
  have hw_zero := le_antisymm hw_sub_le (supNormIcc_nonneg hL.le hw_cont)
  exact fun x hx ↦ sub_eq_zero.mp (eqOn_zero_of_supNormIcc_eq_zero hw_cont hw_zero hx)

private lemma eqOn_melanIterSeq_of_isMelanNormalizedSol {a b c M N L : ℝ} (hM : 0 < M)
    (hN0 : 0 ≤ N) (hL : 0 < L) {p w : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hw : IsMelanNormalizedSol a b c L p w) (n : ℕ) :
    EqOn (melanIterSeq a b c M N L p w n) w (Icc 0 L) := by
  obtain ⟨_, hfix⟩ := (isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0 hL hp).mp hw
  induction n with
  | zero => intro _ _; simp only [melanIterSeq_zero]
  | succ k ih => intro x hx; rw [melanIterSeq_succ, melanIterOp_congr hL ih x]; exact hfix hx

private lemma sector_bounds_of_sol {a b c L : ℝ} {p α β w : ℝ → ℝ}
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β) (hw_sec : InOrderSector L α β w) :
    (∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) ∧
    ContDiffOn ℝ 2 α (Icc 0 L) ∧ ContDiffOn ℝ 2 β (Icc 0 L) := by
  have hw_ord := (inOrderSector_iff.mp hw_sec).2
  exact ⟨fun x hx ↦ ⟨(hw_ord x hx).1.trans (hw_ord x hx).2.1,
      (hw_ord x hx).2.2.1.trans (hw_ord x hx).2.2.2⟩,
    (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two,
    (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two⟩

private lemma supNormIcc_deriv2_melanIterSeq_sub_le {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β y₀ z₀ : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hy₀ : InOrderSector L α β y₀) (hz₀ : InOrderSector L α β z₀) (n : ℕ) :
    supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p z₀ n) (Icc 0 L) x) ≤
      melanContractionRho a b c M N L α ^ n *
        supNormIcc L (fun x ↦
          iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 z₀ (Icc 0 L) x) := by
  obtain ⟨hord, hα_c2, hβ_c2⟩ := sector_bounds_of_sol hα hβ hy₀
  have hρ_nn := melanContractionRho_nonneg hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord
  induction n with
  | zero => simp
  | succ k ih =>
    have hyk := melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hy₀ k
    have hzk := melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hz₀ k
    calc supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ (k + 1)) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanIterSeq a b c M N L p z₀ (k + 1)) (Icc 0 L) x)
        ≤ melanContractionRho a b c M N L α * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ k) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanIterSeq a b c M N L p z₀ k) (Icc 0 L) x) := by
          simpa only [melanIterSeq_succ] using supNormIcc_deriv2_melanIterOp_sub_le
            hb hL hM hN0.le hN_sigma hp hα hβ hM_bd hN_bd hyk hzk
      _ ≤ melanContractionRho a b c M N L α ^ (k + 1) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 z₀ (Icc 0 L) x) := by
          rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih hρ_nn

private lemma tendsto_const_mul_pow_zero {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C * ρ ^ n) atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul C

private lemma melanIterSeq_conv_to_sol {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β w y₀ : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hρ_lt : melanContractionRho a b c M N L α < 1)
    (hw : IsMelanNormalizedSol a b c L p w) (hw_sec : InOrderSector L α β w)
    (hy₀ : InOrderSector L α β y₀) :
    (∀ n, supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x -
          iteratedDerivWithin 2 w (Icc 0 L) x) ≤
      melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
        iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)) ∧
    (∀ n, supNormIcc L (fun x ↦ melanIterSeq a b c M N L p y₀ n x - w x) ≤
      (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
        iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)) ∧
    TendstoUniformlyOn (melanIterSeq a b c M N L p y₀) w atTop (Icc 0 L) := by
  obtain ⟨hord, hα_c2, hβ_c2⟩ := sector_bounds_of_sol hα hβ hw_sec
  have hw_c2 := (inOrderSector_iff.mp hw_sec).1
  have hρ_nn := melanContractionRho_nonneg hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord
  have hd2_bd : ∀ n, supNormIcc L (fun x ↦
      iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x -
        iteratedDerivWithin 2 w (Icc 0 L) x) ≤
      melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
        iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x) := fun n ↦ by
    have hwn_eq := eqOn_melanIterSeq_of_isMelanNormalizedSol hM hN0.le hL hp hw n
    have hcongr : EqOn (fun x ↦
        iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p w n) (Icc 0 L) x)
        (fun x ↦ iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x -
          iteratedDerivWithin 2 w (Icc 0 L) x) (Icc 0 L) := fun x hx ↦ by
      dsimp only; rw [iteratedDerivWithin_congr hwn_eq hx]
    rw [← supNormIcc_congr hcongr]
    exact supNormIcc_deriv2_melanIterSeq_sub_le hb hL hM hN0 hN_sigma hp hα hβ
      hM_bd hN_bd hy₀ hw_sec n
  have hu_bd : ∀ n, supNormIcc L (fun x ↦ melanIterSeq a b c M N L p y₀ n x - w x) ≤
      (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
        iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x) := fun n ↦ by
    have hyn := melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hy₀ n
    calc supNormIcc L (fun x ↦ melanIterSeq a b c M N L p y₀ n x - w x)
        ≤ (L ^ 2 / 4) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x -
              iteratedDerivWithin 2 w (Icc 0 L) x) :=
          supNormIcc_sub_le_of_inOrderSector hL hα hβ hyn hw_sec
      _ ≤ (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hd2_bd n) (by positivity)
  have hyn_cont : ∀ n, ContinuousOn (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) := fun n ↦
    (inOrderSector_iff.mp
      (melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hy₀ n)).1
      |>.continuousOn
  refine ⟨hd2_bd, hu_bd, (tendstoUniformlyOn_iff_tendsto_supNormIcc_sub hL.le hyn_cont
    hw_c2.continuousOn).mpr ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_mul_pow_zero hρ_nn hρ_lt
      ((L ^ 2 / 4) * supNormIcc L (fun x ↦
        iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x))).congr
      fun _ ↦ by ring)
    (fun n ↦ supNormIcc_nonneg hL.le ((hyn_cont n).sub hw_c2.continuousOn)) hu_bd

/-- **Existence, uniqueness, and uniform iterative convergence under the non-strict threshold**:
when `L³ N / 4 + M - 4 / L² ≤ a + b ∫₀^L α + (L³ / 4) c` and `α'' ≤ 0` on `[0, L]`, the
normalized Melan BVP admits a strong solution `w` in `[α, β]`, unique on `[0, L]` among all
solutions in `[α, β]`, and for every `y₀ ∈ [α, β]` (including `α` and `β`) the iterates `y_n`
are sandwiched between `α_n` and `β_n` and converge uniformly to `w` with geometric rates. -/
theorem unique_monotone_iteration_of_le {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x)
    (hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 ≤
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c) :
    ∃ w, IsMelanNormalizedSol a b c L p w ∧ InOrderSector L α β w ∧
      (∀ v, IsMelanNormalizedSol a b c L p v → InOrderSector L α β v → EqOn v w (Icc 0 L)) ∧
      TendstoUniformlyOn (melanLowerSeq a b c M N L p α) w atTop (Icc 0 L) ∧
      TendstoUniformlyOn (melanUpperSeq a b c M N L p β) w atTop (Icc 0 L) ∧
      (∀ y₀, InOrderSector L α β y₀ →
        (∀ n, ∀ x ∈ Icc 0 L,
          melanLowerSeq a b c M N L p α n x ≤ melanIterSeq a b c M N L p y₀ n x ∧
          melanIterSeq a b c M N L p y₀ n x ≤ melanUpperSeq a b c M N L p β n x ∧
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x ≤
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x ∧
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x ≤
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) ∧
        (∀ n, supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x -
              iteratedDerivWithin 2 w (Icc 0 L) x) ≤
          melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)) ∧
        (∀ n, supNormIcc L (fun x ↦ melanIterSeq a b c M N L p y₀ n x - w x) ≤
          (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)) ∧
        TendstoUniformlyOn (melanIterSeq a b c M N L p y₀) w atTop (Icc 0 L)) := by
  have hα_c2 := (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two
  have hβ_c2 := (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
  have hρ_lt := melanContractionRho_lt_one_of_le hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord hα_np huniq
  obtain ⟨w, hw_sol, hw_sec⟩ := exists_sol_inOrderSector_schauder hb hL hM hN0 hN_sigma hp
    hα hβ hM_bd hN_bd hord
  have hα_sec := inOrderSector_left hα_c2 hord
  have hβ_sec := inOrderSector_right hβ_c2 hord
  refine ⟨w, hw_sol, hw_sec,
    fun v hv_sol hv_sec ↦ eqOn_of_isMelanNormalizedSol_inOrderSector hb hL hM hN0.le hN_sigma
      hp hα hβ hM_bd hN_bd hρ_lt hv_sol hv_sec hw_sol hw_sec,
    melanLowerSeq_def a b c M N L p α ▸ (melanIterSeq_conv_to_sol hb hL hM hN0 hN_sigma hp hα hβ
      hM_bd hN_bd hρ_lt hw_sol hw_sec hα_sec).2.2,
    melanUpperSeq_def a b c M N L p β ▸ (melanIterSeq_conv_to_sol hb hL hM hN0 hN_sigma hp hα hβ
      hM_bd hN_bd hρ_lt hw_sol hw_sec hβ_sec).2.2,
    fun y₀ hy₀ ↦ ⟨fun n x hx ↦ ?_,
      melanIterSeq_conv_to_sol hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hρ_lt
        hw_sol hw_sec hy₀⟩⟩
  have hy₀_ord := (inOrderSector_iff.mp hy₀).2
  have hl := melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
    hα_sec hy₀ (fun z hz ↦ ⟨(hy₀_ord z hz).1, (hy₀_ord z hz).2.2.2⟩) n x hx
  have hr := melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
    hy₀ hβ_sec (fun z hz ↦ ⟨(hy₀_ord z hz).2.1, (hy₀_ord z hz).2.2.1⟩) n x hx
  rw [melanLowerSeq_def, melanUpperSeq_def]
  exact ⟨hl.1, hr.1, hr.2, hl.2⟩

/-- **Uniqueness and uniform monotone iterative convergence**: under `0 ≤ α ≤ β`, `β'' ≤ α'' ≤ 0`
on `[0, L]`, the shift thresholds, and the strict uniqueness inequality
`L³ N / 4 + M - 4 / L² < a + b ∫₀^L α + (L³ / 4) c`, the normalized Melan BVP has a unique strong
solution `w` in `[α, β]`, and `{α_n}`, `{β_n}`, and `{y_n}` for every `y₀ ∈ [α, β]` converge
uniformly on `[0, L]` to `w`. -/
theorem theorem_4_2_unique_monotone_iteration {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hord : ∀ x ∈ Icc 0 L, 0 ≤ α x ∧ α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x ∧
      iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 <
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c) :
    ∃ w, IsMelanNormalizedSol a b c L p w ∧ InOrderSector L α β w ∧
      (∀ v, IsMelanNormalizedSol a b c L p v → InOrderSector L α β v → EqOn v w (Icc 0 L)) ∧
      TendstoUniformlyOn (melanLowerSeq a b c M N L p α) w atTop (Icc 0 L) ∧
      TendstoUniformlyOn (melanUpperSeq a b c M N L p β) w atTop (Icc 0 L) ∧
      (∀ y₀, InOrderSector L α β y₀ →
        (∀ n, ∀ x ∈ Icc 0 L,
          melanLowerSeq a b c M N L p α n x ≤ melanIterSeq a b c M N L p y₀ n x ∧
          melanIterSeq a b c M N L p y₀ n x ≤ melanUpperSeq a b c M N L p β n x ∧
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x ≤
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x ∧
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x ≤
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) ∧
        (∀ n, supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p y₀ n) (Icc 0 L) x -
              iteratedDerivWithin 2 w (Icc 0 L) x) ≤
          melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)) ∧
        (∀ n, supNormIcc L (fun x ↦ melanIterSeq a b c M N L p y₀ n x - w x) ≤
          (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 y₀ (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)) ∧
        TendstoUniformlyOn (melanIterSeq a b c M N L p y₀) w atTop (Icc 0 L)) :=
  unique_monotone_iteration_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
    (fun x hx ↦ ⟨(hord x hx).2.1, (hord x hx).2.2.1⟩) (fun x hx ↦ (hord x hx).2.2.2) huniq.le

/-- Distance decay between the lower and upper iterative sequences:
`‖α_n - β_n‖_∞ ≤ (L² / 4) ‖α_n'' - β_n''‖_∞ ≤ (L² / 4) ρ^n ‖α'' - β''‖_∞ → 0`. -/
theorem remark_4_3_upper_lower_dist {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x)
    (hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 ≤
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c) :
    (∀ n, supNormIcc L (fun x ↦
        melanLowerSeq a b c M N L p α n x - melanUpperSeq a b c M N L p β n x) ≤
      (L ^ 2 / 4) * supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x)) ∧
    (∀ n, supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ≤
      melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
        iteratedDerivWithin 2 α (Icc 0 L) x - iteratedDerivWithin 2 β (Icc 0 L) x)) ∧
    Tendsto (fun n ↦ (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n * supNormIcc L (fun x ↦
      iteratedDerivWithin 2 α (Icc 0 L) x - iteratedDerivWithin 2 β (Icc 0 L) x)) atTop (𝓝 0) := by
  have hα_c2 := (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two
  have hβ_c2 := (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
  have hα_sec := inOrderSector_left hα_c2 hord
  have hβ_sec := inOrderSector_right hβ_c2 hord
  have hρ_nn := melanContractionRho_nonneg hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord
  have hρ_lt := melanContractionRho_lt_one_of_le hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord hα_np huniq
  simp only [melanLowerSeq_def, melanUpperSeq_def]
  refine ⟨fun n ↦ supNormIcc_sub_le_of_inOrderSector hL hα hβ
    (melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hα_sec n)
    (melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hβ_sec n),
    fun n ↦ supNormIcc_deriv2_melanIterSeq_sub_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
      hα_sec hβ_sec n,
    (tendsto_const_mul_pow_zero hρ_nn hρ_lt
      ((L ^ 2 / 4) * supNormIcc L (fun x ↦
        iteratedDerivWithin 2 α (Icc 0 L) x - iteratedDerivWithin 2 β (Icc 0 L) x))).congr
      fun _ ↦ by ring⟩

/-- Explicit step-difference and true-solution error bounds for any strong solution `w` in `[α, β]`
under the non-strict uniqueness threshold. -/
theorem error_bounds_of_isMelanNormalizedSol {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β w : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 ≤
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c)
    (hw : IsMelanNormalizedSol a b c L p w) (hw_sec : InOrderSector L α β w) :
    let ρ := melanContractionRho a b c M N L α
    let D₀ := supNormIcc L (fun x ↦
      iteratedDerivWithin 2 α (Icc 0 L) x - iteratedDerivWithin 2 β (Icc 0 L) x)
    TendstoUniformlyOn (melanLowerSeq a b c M N L p α) w atTop (Icc 0 L) ∧
    TendstoUniformlyOn (melanUpperSeq a b c M N L p β) w atTop (Icc 0 L) ∧
    (∀ n, supNormIcc L (fun x ↦
          melanLowerSeq a b c M N L p α (n + 1) x - melanLowerSeq a b c M N L p α n x) ≤
        (L ^ 2 / 4) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (n + 1)) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) ∧
      supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (n + 1)) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) ≤
        ρ ^ n * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α 1) (Icc 0 L) x -
            iteratedDerivWithin 2 α (Icc 0 L) x) ∧
      ρ ^ n * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α 1) (Icc 0 L) x -
            iteratedDerivWithin 2 α (Icc 0 L) x) ≤ ρ ^ n * D₀) ∧
    (∀ n, supNormIcc L (fun x ↦ melanLowerSeq a b c M N L p α n x - w x) ≤
        (L ^ 2 / 4) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x) ∧
      supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x) ≤
        (1 / (1 - ρ)) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (n + 1)) (Icc 0 L) x) ∧
      (1 / (1 - ρ)) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (n + 1)) (Icc 0 L) x) ≤
        (ρ ^ n / (1 - ρ)) * D₀) ∧
    (∀ n, supNormIcc L (fun x ↦
          melanUpperSeq a b c M N L p β (n + 1) x - melanUpperSeq a b c M N L p β n x) ≤
        (L ^ 2 / 4) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (n + 1)) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ∧
      supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (n + 1)) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ≤
        ρ ^ n * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β 1) (Icc 0 L) x -
            iteratedDerivWithin 2 β (Icc 0 L) x) ∧
      ρ ^ n * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β 1) (Icc 0 L) x -
            iteratedDerivWithin 2 β (Icc 0 L) x) ≤ ρ ^ n * D₀) ∧
    (∀ n, supNormIcc L (fun x ↦ melanUpperSeq a b c M N L p β n x - w x) ≤
        (L ^ 2 / 4) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x) ∧
      supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x) ≤
        (1 / (1 - ρ)) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (n + 1)) (Icc 0 L) x) ∧
      (1 / (1 - ρ)) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (n + 1)) (Icc 0 L) x) ≤
        (ρ ^ n / (1 - ρ)) * D₀) ∧
    Tendsto (fun n ↦ (L ^ 2 / 4) * (ρ ^ n / (1 - ρ)) * D₀) atTop (𝓝 0) := by
  obtain ⟨hord, hα_c2, hβ_c2⟩ := sector_bounds_of_sol hα hβ hw_sec
  have hw_c2 := (inOrderSector_iff.mp hw_sec).1
  have hfix := ((isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0.le hL hp).mp hw).2
  set ρ := melanContractionRho a b c M N L α
  set D₀ := supNormIcc L (fun x ↦
    iteratedDerivWithin 2 α (Icc 0 L) x - iteratedDerivWithin 2 β (Icc 0 L) x)
  have hρ_nn : 0 ≤ ρ := melanContractionRho_nonneg hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord
  have hρ_lt : ρ < 1 :=
    melanContractionRho_lt_one_of_le hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord hα_np huniq
  have hshift : ∀ (u : ℝ → ℝ) (n : ℕ),
      melanIterSeq a b c M N L p (melanIterSeq a b c M N L p u 1) n =
        melanIterSeq a b c M N L p u (n + 1) := fun u n ↦ by
    induction n with
    | zero => simp only [melanIterSeq_zero, zero_add]
    | succ k ih => rw [melanIterSeq_succ, ih, ← melanIterSeq_succ]
  have hstep_chain : ∀ (u₀ : ℝ → ℝ), InOrderSector L α β u₀ → ∀ n,
      (supNormIcc L (fun x ↦
          melanIterSeq a b c M N L p u₀ (n + 1) x - melanIterSeq a b c M N L p u₀ n x) ≤
        (L ^ 2 / 4) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x) ∧
      supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x) ≤
        ρ ^ n * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ 1) (Icc 0 L) x -
            iteratedDerivWithin 2 u₀ (Icc 0 L) x) ∧
      ρ ^ n * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ 1) (Icc 0 L) x -
            iteratedDerivWithin 2 u₀ (Icc 0 L) x) ≤ ρ ^ n * D₀) ∧
      (supNormIcc L (fun x ↦ melanIterSeq a b c M N L p u₀ n x - w x) ≤
        (L ^ 2 / 4) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x) ∧
      supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x) ≤
        (1 / (1 - ρ)) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x) ∧
      (1 / (1 - ρ)) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x) ≤
        (ρ ^ n / (1 - ρ)) * D₀) := by
    intro u₀ hu₀ n
    have hu_n := melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hu₀ n
    have hu_n1 := melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hu₀
      (n + 1)
    have hu_1 := melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hu₀ 1
    have hb2 : supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x) ≤
        ρ ^ n * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ 1) (Icc 0 L) x -
            iteratedDerivWithin 2 u₀ (Icc 0 L) x) := by
      have h := supNormIcc_deriv2_melanIterSeq_sub_le hb hL hM hN0 hN_sigma hp hα hβ
        hM_bd hN_bd hu_1 hu₀ n
      rwa [hshift u₀ n] at h
    have hd_le_D₀ : supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ 1) (Icc 0 L) x -
          iteratedDerivWithin 2 u₀ (Icc 0 L) x) ≤ D₀ := by
      have hc_10 : ContinuousOn (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ 1) (Icc 0 L) x -
            iteratedDerivWithin 2 u₀ (Icc 0 L) x) (Icc 0 L) :=
        (((inOrderSector_iff.mp hu_1).1).continuousOn_iteratedDerivWithin le_rfl
          (uniqueDiffOn_Icc hL)).sub
          (((inOrderSector_iff.mp hu₀).1).continuousOn_iteratedDerivWithin le_rfl
            (uniqueDiffOn_Icc hL))
      have hc_ab : ContinuousOn (fun x ↦
          iteratedDerivWithin 2 α (Icc 0 L) x - iteratedDerivWithin 2 β (Icc 0 L) x) (Icc 0 L) :=
        (hα_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)).sub
          (hβ_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL))
      refine (supNormIcc_le_iff hL.le hc_10).mpr fun x hx ↦ ?_
      have ho1 := (inOrderSector_iff.mp hu_1).2 x hx
      have ho0 := (inOrderSector_iff.mp hu₀).2 x hx
      have hle_ab := abs_le_supNormIcc hc_ab hx
      rw [abs_of_nonneg (sub_nonneg.mpr (hord x hx).2)] at hle_ab
      exact (abs_sub_le_iff.mpr ⟨by linarith [ho1.2.2.1, ho0.2.2.2],
        by linarith [ho1.2.2.2, ho0.2.2.1]⟩).trans hle_ab
    have hb3 := mul_le_mul_of_nonneg_left hd_le_D₀ (pow_nonneg hρ_nn n)
    have hpost : supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x -
          iteratedDerivWithin 2 w (Icc 0 L) x) ≤
        (1 / (1 - ρ)) * supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x) := by
      have hc_n := ((inOrderSector_iff.mp hu_n).1).continuousOn_iteratedDerivWithin
        le_rfl (uniqueDiffOn_Icc hL)
      have hc_n1 := ((inOrderSector_iff.mp hu_n1).1).continuousOn_iteratedDerivWithin
        le_rfl (uniqueDiffOn_Icc hL)
      have hc_w := hw_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
      have heq_add : EqOn (fun x ↦
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x)
          (fun x ↦ (iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x) +
            (iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x -
              iteratedDerivWithin 2 w (Icc 0 L) x)) (Icc 0 L) := fun _ _ ↦ by dsimp only; ring
      have htri := (supNormIcc_congr heq_add).trans_le
        (supNormIcc_add_le hL.le (hc_n.sub hc_n1) (hc_n1.sub hc_w))
      have hcongr_w : EqOn (fun x ↦
          iteratedDerivWithin 2 (melanIterOp a b c M N L p (melanIterSeq a b c M N L p u₀ n))
              (Icc 0 L) x -
            iteratedDerivWithin 2 (melanIterOp a b c M N L p w) (Icc 0 L) x)
          (fun x ↦ iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x) (Icc 0 L) := fun x hx ↦ by
        dsimp only; rw [melanIterSeq_succ, iteratedDerivWithin_congr hfix hx]
      have hcontr := (supNormIcc_congr hcongr_w).symm.trans_le
        (supNormIcc_deriv2_melanIterOp_sub_le hb hL hM hN0.le hN_sigma hp hα hβ
          hM_bd hN_bd hu_n hw_sec)
      rw [one_div_mul_eq_div, le_div_iff₀' (sub_pos.mpr hρ_lt)]
      linarith
    have hb6 : (1 / (1 - ρ)) * supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L) x) ≤
        (ρ ^ n / (1 - ρ)) * D₀ := by
      rw [supNormIcc_sub_comm L
        (iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ n) (Icc 0 L))
        (iteratedDerivWithin 2 (melanIterSeq a b c M N L p u₀ (n + 1)) (Icc 0 L)),
        show ρ ^ n / (1 - ρ) * D₀ = (1 / (1 - ρ)) * (ρ ^ n * D₀) by ring]
      exact mul_le_mul_of_nonneg_left (hb2.trans hb3)
        (div_nonneg zero_le_one (sub_pos.mpr hρ_lt).le)
    exact ⟨⟨supNormIcc_sub_le_of_inOrderSector hL hα hβ hu_n1 hu_n, hb2, hb3⟩,
      ⟨supNormIcc_sub_le_of_inOrderSector hL hα hβ hu_n hw_sec, hpost, hb6⟩⟩
  have hα_sec := inOrderSector_left hα_c2 hord
  have hβ_sec := inOrderSector_right hβ_c2 hord
  dsimp only
  simp only [melanLowerSeq_def, melanUpperSeq_def]
  exact ⟨(melanIterSeq_conv_to_sol hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hρ_lt
      hw hw_sec hα_sec).2.2,
    (melanIterSeq_conv_to_sol hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hρ_lt
      hw hw_sec hβ_sec).2.2,
    fun n ↦ (hstep_chain α hα_sec n).1, fun n ↦ (hstep_chain α hα_sec n).2,
    fun n ↦ (hstep_chain β hβ_sec n).1, fun n ↦ (hstep_chain β hβ_sec n).2,
    (tendsto_const_mul_pow_zero hρ_nn hρ_lt ((L ^ 2 / 4) * (1 / (1 - ρ)) * D₀)).congr
      fun _ ↦ by ring⟩

/-- **Two-sided geometric error bounds for the lower and upper monotone iterative sequences**:
under `0 ≤ α ≤ β`, `β'' ≤ α'' ≤ 0` on `[0, L]`, the shift thresholds, and the strict uniqueness
inequality `L³ N / 4 + M - 4 / L² < a + b ∫₀^L α + (L³ / 4) c`, `{α_n}` and `{β_n}` converge
uniformly to the unique solution `w` in `[α, β]` and satisfy all four step-difference and
a posteriori / a priori geometric error chains. -/
theorem corollary_4_1_error_bounds {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hord : ∀ x ∈ Icc 0 L, 0 ≤ α x ∧ α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x ∧
      iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 <
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c) :
    let ρ := melanContractionRho a b c M N L α
    let D₀ := supNormIcc L (fun x ↦
      iteratedDerivWithin 2 α (Icc 0 L) x - iteratedDerivWithin 2 β (Icc 0 L) x)
    ∃ w, IsMelanNormalizedSol a b c L p w ∧ InOrderSector L α β w ∧
      (∀ v, IsMelanNormalizedSol a b c L p v → InOrderSector L α β v → EqOn v w (Icc 0 L)) ∧
      TendstoUniformlyOn (melanLowerSeq a b c M N L p α) w atTop (Icc 0 L) ∧
      TendstoUniformlyOn (melanUpperSeq a b c M N L p β) w atTop (Icc 0 L) ∧
      (∀ n, supNormIcc L (fun x ↦
            melanLowerSeq a b c M N L p α (n + 1) x - melanLowerSeq a b c M N L p α n x) ≤
          (L ^ 2 / 4) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (n + 1)) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) ∧
        supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (n + 1)) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) ≤
          ρ ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α 1) (Icc 0 L) x -
              iteratedDerivWithin 2 α (Icc 0 L) x) ∧
        ρ ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α 1) (Icc 0 L) x -
              iteratedDerivWithin 2 α (Icc 0 L) x) ≤ ρ ^ n * D₀) ∧
      (∀ n, supNormIcc L (fun x ↦ melanLowerSeq a b c M N L p α n x - w x) ≤
          (L ^ 2 / 4) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
              iteratedDerivWithin 2 w (Icc 0 L) x) ∧
        supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
              iteratedDerivWithin 2 w (Icc 0 L) x) ≤
          (1 / (1 - ρ)) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (n + 1)) (Icc 0 L) x) ∧
        (1 / (1 - ρ)) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (n + 1)) (Icc 0 L) x) ≤
          (ρ ^ n / (1 - ρ)) * D₀) ∧
      (∀ n, supNormIcc L (fun x ↦
            melanUpperSeq a b c M N L p β (n + 1) x - melanUpperSeq a b c M N L p β n x) ≤
          (L ^ 2 / 4) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (n + 1)) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ∧
        supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (n + 1)) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ≤
          ρ ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β 1) (Icc 0 L) x -
              iteratedDerivWithin 2 β (Icc 0 L) x) ∧
        ρ ^ n * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β 1) (Icc 0 L) x -
              iteratedDerivWithin 2 β (Icc 0 L) x) ≤ ρ ^ n * D₀) ∧
      (∀ n, supNormIcc L (fun x ↦ melanUpperSeq a b c M N L p β n x - w x) ≤
          (L ^ 2 / 4) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x -
              iteratedDerivWithin 2 w (Icc 0 L) x) ∧
        supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x -
              iteratedDerivWithin 2 w (Icc 0 L) x) ≤
          (1 / (1 - ρ)) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (n + 1)) (Icc 0 L) x) ∧
        (1 / (1 - ρ)) * supNormIcc L (fun x ↦
            iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x -
              iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (n + 1)) (Icc 0 L) x) ≤
          (ρ ^ n / (1 - ρ)) * D₀) ∧
      Tendsto (fun n ↦ (L ^ 2 / 4) * (ρ ^ n / (1 - ρ)) * D₀) atTop (𝓝 0) := by
  obtain ⟨w, hw_sol, hw_sec, hw_uniq, -, -, -⟩ :=
    theorem_4_2_unique_monotone_iteration hb hL hM hN0 hN_sigma hp hα hβ hord hM_bd hN_bd huniq
  exact ⟨w, hw_sol, hw_sec, hw_uniq,
    error_bounds_of_isMelanNormalizedSol hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
      (fun x hx ↦ (hord x hx).2.2.2) huniq.le hw_sol hw_sec⟩

private lemma tendsto_zero_of_sublinear_rec {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    {d ε : ℕ → ℝ} (hd_nn : ∀ n, 0 ≤ d n) (hrec : ∀ n, d (n + 1) ≤ ρ * d n + ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hε) _ (mul_pos (sub_pos.mpr hρ_lt) (half_pos hη)))
  have hind : ∀ k : ℕ, d (N₀ + k) ≤ ρ ^ k * d N₀ + η / 2 := fun k ↦ by
    induction k with
    | zero => simp; linarith [half_pos hη]
    | succ j ih =>
      have hdist := hN₀ (N₀ + j) (Nat.le_add_right N₀ j)
      rw [Real.dist_eq, sub_zero] at hdist
      calc d (N₀ + (j + 1))
          ≤ ρ * d (N₀ + j) + ε (N₀ + j) := by rw [← Nat.add_assoc]; exact hrec (N₀ + j)
        _ ≤ ρ * (ρ ^ j * d N₀ + η / 2) + (1 - ρ) * (η / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ih hρ_nn) ((le_abs_self _).trans hdist.le)
        _ = ρ ^ (j + 1) * d N₀ + η / 2 := by rw [pow_succ']; ring
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_const_mul_pow_zero hρ_nn hρ_lt (d N₀))) (η / 2)
      (half_pos hη))
  rw [eventually_atTop]
  refine ⟨N₀ + K, fun n hn ↦ ?_⟩
  have hn_eq : n = N₀ + (n - N₀) := (Nat.add_sub_of_le ((Nat.le_add_right N₀ K).trans hn)).symm
  have hpk := hK (n - N₀) (Nat.le_sub_of_add_le' hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hd_nn N₀) (pow_nonneg hρ_nn _)),
    mul_comm] at hpk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn n), hn_eq]
  linarith [hind (n - N₀), hpk]

/-- **Operator `T`-stability (`Φ`-stability)**: for any sequence `z : ℕ → ℝ → ℝ` remaining in
`[α, β]` whose one-step curvature residuals `‖z_{n+1}'' - (Φ z_n)''‖_∞` tend to `0`, `z_n`
converges uniformly to `w` on `[0, L]` and `‖z_n'' - w''‖_∞ → 0`. -/
theorem remark_4_4_t_stability {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 ≤ N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β w : ℝ → ℝ} {z : ℕ → ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 ≤
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c)
    (hw : IsMelanNormalizedSol a b c L p w) (hw_sec : InOrderSector L α β w)
    (hz : ∀ n, InOrderSector L α β (z n))
    (hres : Tendsto (fun n ↦ supNormIcc L (fun x ↦
      iteratedDerivWithin 2 (z (n + 1)) (Icc 0 L) x -
        iteratedDerivWithin 2 (melanIterOp a b c M N L p (z n)) (Icc 0 L) x)) atTop (𝓝 0)) :
    TendstoUniformlyOn z w atTop (Icc 0 L) ∧
      Tendsto (fun n ↦ supNormIcc L (fun x ↦
        iteratedDerivWithin 2 (z n) (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x))
        atTop (𝓝 0) := by
  obtain ⟨hord, hα_c2, hβ_c2⟩ := sector_bounds_of_sol hα hβ hw_sec
  have hw_c2 := (inOrderSector_iff.mp hw_sec).1
  have hfix := ((isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0 hL hp).mp hw).2
  have hρ_nn := melanContractionRho_nonneg hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord
  have hρ_lt := melanContractionRho_lt_one_of_le hb hL hM hα_c2 hβ_c2 hM_bd hN_bd hord hα_np huniq
  let d : ℕ → ℝ := fun n ↦ supNormIcc L (fun x ↦
    iteratedDerivWithin 2 (z n) (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦ supNormIcc_nonneg hL.le
    ((((inOrderSector_iff.mp (hz n)).1).continuousOn_iteratedDerivWithin
      le_rfl (uniqueDiffOn_Icc hL)).sub
      (hw_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)))
  have hrec : ∀ n, d (n + 1) ≤ melanContractionRho a b c M N L α * d n +
      supNormIcc L (fun x ↦ iteratedDerivWithin 2 (z (n + 1)) (Icc 0 L) x -
        iteratedDerivWithin 2 (melanIterOp a b c M N L p (z n)) (Icc 0 L) x) := fun n ↦ by
    have hzn_c2 := (inOrderSector_iff.mp (hz n)).1
    have hzn1_c2 := (inOrderSector_iff.mp (hz (n + 1))).1
    have hφzn_c2 : ContDiffOn ℝ 2 (melanIterOp a b c M N L p (z n)) (Icc 0 L) :=
      (inDomainDK_iff.mp
        (melanIterOp_inDomainDK (a := a) (b := b) (c := c) (N := N) hM hL hp hzn_c2)).1
        |>.contDiffOn_two
    have hc1 := (hzn1_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)).sub
      (hφzn_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL))
    have hc2 := (hφzn_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)).sub
      (hw_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL))
    have heq_add : EqOn (fun x ↦
        iteratedDerivWithin 2 (z (n + 1)) (Icc 0 L) x - iteratedDerivWithin 2 w (Icc 0 L) x)
        (fun x ↦ (iteratedDerivWithin 2 (z (n + 1)) (Icc 0 L) x -
            iteratedDerivWithin 2 (melanIterOp a b c M N L p (z n)) (Icc 0 L) x) +
          (iteratedDerivWithin 2 (melanIterOp a b c M N L p (z n)) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x)) (Icc 0 L) := fun _ _ ↦ by dsimp only; ring
    have htri : d (n + 1) ≤
        supNormIcc L (fun x ↦ iteratedDerivWithin 2 (z (n + 1)) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanIterOp a b c M N L p (z n)) (Icc 0 L) x) +
        supNormIcc L (fun x ↦
          iteratedDerivWithin 2 (melanIterOp a b c M N L p (z n)) (Icc 0 L) x -
            iteratedDerivWithin 2 w (Icc 0 L) x) :=
      (supNormIcc_congr heq_add).trans_le (supNormIcc_add_le hL.le hc1 hc2)
    have hcongr_w : EqOn (fun x ↦
        iteratedDerivWithin 2 (melanIterOp a b c M N L p (z n)) (Icc 0 L) x -
          iteratedDerivWithin 2 (melanIterOp a b c M N L p w) (Icc 0 L) x)
        (fun x ↦ iteratedDerivWithin 2 (melanIterOp a b c M N L p (z n)) (Icc 0 L) x -
          iteratedDerivWithin 2 w (Icc 0 L) x) (Icc 0 L) := fun x hx ↦ by
      dsimp only; rw [iteratedDerivWithin_congr hfix hx]
    have hcontr := (supNormIcc_congr hcongr_w).symm.trans_le
      (supNormIcc_deriv2_melanIterOp_sub_le hb hL hM hN0 hN_sigma hp hα hβ
        hM_bd hN_bd (hz n) hw_sec)
    linarith
  have hd_tendsto := tendsto_zero_of_sublinear_rec hρ_nn hρ_lt hd_nn hrec hres
  have hz_cont : ∀ n, ContinuousOn (z n) (Icc 0 L) :=
    fun n ↦ (inOrderSector_iff.mp (hz n)).1.continuousOn
  refine ⟨(tendstoUniformlyOn_iff_tendsto_supNormIcc_sub hL.le hz_cont hw_c2.continuousOn).mpr ?_,
    hd_tendsto⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hd_tendsto.const_mul (L ^ 2 / 4))
    (fun n ↦ supNormIcc_nonneg hL.le ((hz_cont n).sub hw_c2.continuousOn))
    fun n ↦ supNormIcc_sub_le_of_inOrderSector hL hα hβ (hz n) hw_sec

/-- **Exclusion of spurious limits**: without assuming any uniqueness or sector condition, if a
sequence `z_n ∈ C²[0, L]` converges uniformly in `C²[0, L]` to `z_lim ∈ C²[0, L]` and is
asymptotically consistent with `Φ` (`‖z_{n+1} - Φ z_n‖_∞ → 0`), then `z_lim` is a genuine strong
solution of the normalized Melan BVP. -/
theorem remark_4_4_no_spurious_limit {a b c M N L : ℝ} (hM : 0 < M) (hN0 : 0 ≤ N) (hL : 0 < L)
    {p z_lim : ℝ → ℝ} {z : ℕ → ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hz_c2 : ∀ n, ContDiffOn ℝ 2 (z n) (Icc 0 L)) (hlim_c2 : ContDiffOn ℝ 2 z_lim (Icc 0 L))
    (hconv_u : TendstoUniformlyOn z z_lim atTop (Icc 0 L))
    (hconv_d2 : TendstoUniformlyOn (fun n ↦ iteratedDerivWithin 2 (z n) (Icc 0 L))
      (iteratedDerivWithin 2 z_lim (Icc 0 L)) atTop (Icc 0 L))
    (hres : Tendsto (fun n ↦ supNormIcc L (fun x ↦
      z (n + 1) x - melanIterOp a b c M N L p (z n) x)) atTop (𝓝 0)) :
    IsMelanNormalizedSol a b c L p z_lim := by
  refine (isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0 hL hp).mpr ⟨hlim_c2, fun x hx ↦ ?_⟩
  have hu_cont : ∀ n, ContinuousOn (z n) (Icc 0 L) := fun n ↦ (hz_c2 n).continuousOn
  have hd2_cont : ∀ n, ContinuousOn (iteratedDerivWithin 2 (z n) (Icc 0 L)) (Icc 0 L) :=
    fun n ↦ (hz_c2 n).continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hlim_d2_cont := hlim_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  let u_err (n : ℕ) := supNormIcc L (fun t ↦ z n t - z_lim t)
  let d2_err (n : ℕ) := supNormIcc L (fun t ↦
    iteratedDerivWithin 2 (z n) (Icc 0 L) t - iteratedDerivWithin 2 z_lim (Icc 0 L) t)
  have hu_err : Tendsto u_err atTop (𝓝 0) :=
    (tendstoUniformlyOn_iff_tendsto_supNormIcc_sub hL.le hu_cont hlim_c2.continuousOn).mp hconv_u
  have hd2_err : Tendsto d2_err atTop (𝓝 0) :=
    (tendstoUniformlyOn_iff_tendsto_supNormIcc_sub hL.le hd2_cont hlim_d2_cont).mp hconv_d2
  set B₂ : ℝ := supNormIcc L (iteratedDerivWithin 2 z_lim (Icc 0 L))
  have hI_diff : ∀ n, |(∫ t in 0..L, z n t) - (∫ t in 0..L, z_lim t)| ≤ L * u_err n := fun n ↦ by
    have hsub_c : ContinuousOn (fun s ↦ z n s - z_lim s) (Icc 0 L) :=
      (hu_cont n).sub hlim_c2.continuousOn
    rw [← intervalIntegral.integral_sub ((hu_cont n).intervalIntegrable_of_Icc hL.le)
      (hlim_c2.continuousOn.intervalIntegrable_of_Icc hL.le)]
    calc |∫ t in 0..L, (z n t - z_lim t)|
        ≤ ∫ t in 0..L, |z n t - z_lim t| := intervalIntegral.abs_integral_le_integral_abs hL.le
      _ ≤ ∫ _t in 0..L, u_err n := intervalIntegral.integral_mono_on hL.le
          (hsub_c.abs.intervalIntegrable_of_Icc hL.le) intervalIntegrable_const
          fun _ ht ↦ abs_le_supNormIcc hsub_c ht
      _ = L * u_err n := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hI_abs_tendsto : Tendsto (fun n ↦ |∫ t in 0..L, z n t|) atTop
      (𝓝 |∫ t in 0..L, z_lim t|) := by
    refine (tendsto_sub_nhds_zero_iff.mp <| tendsto_zero_iff_norm_tendsto_zero.mpr ?_).abs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hu_err.const_mul L) (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [Real.norm_eq_abs]; exact hI_diff n
  let maj (n : ℕ) : ℝ := L * ((|a - M| + |b| * |∫ t in 0..L, z n t|) * d2_err n +
    (|b| * B₂ + |N - c|) * (L * u_err n))
  have hF_L1_le : ∀ n, ∫ s in 0..L,
      |melanShiftedF a b c M N L p (z n) s - melanShiftedF a b c M N L p z_lim s| ≤ maj n :=
    fun n ↦ by
      have hf_ii : IntervalIntegrable
          (fun s ↦ |melanShiftedF a b c M N L p (z n) s - melanShiftedF a b c M N L p z_lim s|)
          volume 0 L :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
          ((integrableOn_melanShiftedF (a := a) (b := b) (c := c) (M := M) (N := N)
              hL hp (hz_c2 n)).sub
            (integrableOn_melanShiftedF (a := a) (b := b) (c := c) (M := M) (N := N)
              hL hp hlim_c2)).abs
      calc ∫ s in 0..L, |melanShiftedF a b c M N L p (z n) s -
              melanShiftedF a b c M N L p z_lim s|
          ≤ ∫ _s in 0..L, ((|a - M| + |b| * |∫ t in 0..L, z n t|) * d2_err n +
              (|b| * B₂ + |N - c|) * (L * u_err n)) := by
            refine intervalIntegral.integral_mono_on hL.le hf_ii intervalIntegrable_const
              fun s hs ↦ ?_
            have hid : melanShiftedF a b c M N L p (z n) s - melanShiftedF a b c M N L p z_lim s =
                ((a - M) + b * ∫ t in 0..L, z n t) *
                    (iteratedDerivWithin 2 (z n) (Icc 0 L) s -
                      iteratedDerivWithin 2 z_lim (Icc 0 L) s) +
                  (b * iteratedDerivWithin 2 z_lim (Icc 0 L) s + (N - c)) *
                    ((∫ t in 0..L, z n t) - ∫ t in 0..L, z_lim t) := by
              rw [melanShiftedF_apply, melanRhsF_apply, melanShiftedF_apply, melanRhsF_apply]; ring
            have hc1 : |(a - M) + b * ∫ t in 0..L, z n t| ≤
                |a - M| + |b| * |∫ t in 0..L, z n t| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul])
            have hc2 : |b * iteratedDerivWithin 2 z_lim (Icc 0 L) s + (N - c)| ≤
                |b| * B₂ + |N - c| :=
              ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans
                (add_le_add (mul_le_mul_of_nonneg_left (abs_le_supNormIcc hlim_d2_cont hs)
                  (abs_nonneg b)) le_rfl)
            have hd2_sub_c : ContinuousOn (fun t ↦
                iteratedDerivWithin 2 (z n) (Icc 0 L) t - iteratedDerivWithin 2 z_lim (Icc 0 L) t)
                (Icc 0 L) := (hd2_cont n).sub hlim_d2_cont
            have hd2_s : |iteratedDerivWithin 2 (z n) (Icc 0 L) s -
                iteratedDerivWithin 2 z_lim (Icc 0 L) s| ≤ d2_err n :=
              abs_le_supNormIcc hd2_sub_c hs
            have hB₂_nn : 0 ≤ B₂ := supNormIcc_nonneg hL.le hlim_d2_cont
            rw [hid]
            refine ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans ?_
            exact add_le_add (mul_le_mul hc1 hd2_s (abs_nonneg _) (by positivity))
              (mul_le_mul hc2 (hI_diff n) (abs_nonneg _) (by positivity))
        _ = maj n := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hmaj_zero : Tendsto
      (fun n ↦ (L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2) * maj n) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ (|a - M| + |b| * |∫ t in 0..L, z n t|) * d2_err n)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds.add (hI_abs_tendsto.const_mul |b|)).mul hd2_err
    have ht2 : Tendsto (fun n ↦ (|b| * B₂ + |N - c|) * (L * u_err n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hu_err.const_mul L).const_mul (|b| * B₂ + |N - c|)
    simpa only [add_zero, mul_zero] using
      ((ht1.add ht2).const_mul L).const_mul (L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2)
  have hφ_tendsto : Tendsto (fun n ↦ melanIterOp a b c M N L p (z n) x) atTop
      (𝓝 (melanIterOp a b c M N L p z_lim x)) := by
    refine tendsto_sub_nhds_zero_iff.mp <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj_zero
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs, melanIterOp_apply, melanIterOp_apply]
    exact (abs_lessStiffAnalyticSol_sub_le hM hN0 hL
      (integrableOn_melanShiftedF hL hp (hz_c2 n))
      (integrableOn_melanShiftedF hL hp hlim_c2) hx).trans
      (mul_le_mul_of_nonneg_left (hF_L1_le n) (by positivity))
  have hres_pt : Tendsto (fun n ↦ z (n + 1) x - melanIterOp a b c M N L p (z n) x)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hφ_c : ContinuousOn (melanIterOp a b c M N L p (z n)) (Icc 0 L) :=
      ((inDomainDK_iff.mp
        (melanIterOp_inDomainDK (a := a) (b := b) (c := c) (N := N) hM hL hp (hz_c2 n))).1
        |>.contDiffOn_two).continuousOn
    have hsub_c : ContinuousOn (fun t ↦ z (n + 1) t - melanIterOp a b c M N L p (z n) t)
        (Icc 0 L) := (hu_cont (n + 1)).sub hφ_c
    rw [Real.norm_eq_abs]; exact abs_le_supNormIcc hsub_c hx
  exact tendsto_nhds_unique
    (by simpa only [zero_add, sub_add_cancel] using hres_pt.add hφ_tendsto)
    ((tendsto_add_atTop_iff_nat 1).mpr (hconv_u.tendsto_at hx))

/-- **Numerical damping in perturbed nested intervals**: if a computed sequence `z_n` lies within
`δ_n` of the nested interval `[α_n(x), β_n(x)]` on `[0, L]`, then
`|z_n(x) - w(x)| ≤ (L² / 4) ρ^n ‖α'' - β''‖_∞ + δ_n` for all `n` and `x ∈ [0, L]`, and
`δ_n → 0` implies uniform convergence `z_n → w` on `[0, L]`. -/
theorem remark_4_5_perturbed_interval_stability {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β w : ℝ → ℝ} {z : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hα_np : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0)
    (huniq : L ^ 3 * N / 4 + M - 4 / L ^ 2 ≤
      a + b * (∫ x in 0..L, α x) + L ^ 3 / 4 * c)
    (hw : IsMelanNormalizedSol a b c L p w) (hw_sec : InOrderSector L α β w)
    (hz : ∀ n, ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α n x - δ n ≤ z n x ∧
        z n x ≤ melanUpperSeq a b c M N L p β n x + δ n) :
    (∀ n, ∀ x ∈ Icc 0 L,
      |z n x - w x| ≤ (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n *
        supNormIcc L (fun s ↦
          iteratedDerivWithin 2 α (Icc 0 L) s - iteratedDerivWithin 2 β (Icc 0 L) s) + δ n) ∧
    (Tendsto δ atTop (𝓝 0) → TendstoUniformlyOn z w atTop (Icc 0 L)) := by
  obtain ⟨hord, hα_c2, hβ_c2⟩ := sector_bounds_of_sol hα hβ hw_sec
  have hw_ord := (inOrderSector_iff.mp hw_sec).2
  have hα_sec := inOrderSector_left hα_c2 hord
  have hβ_sec := inOrderSector_right hβ_c2 hord
  obtain ⟨hdist1, hdist2, hdist_zero⟩ :=
    remark_4_3_upper_lower_dist hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord hα_np huniq
  have hpt : ∀ n, ∀ x ∈ Icc 0 L,
      |z n x - w x| ≤ (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n *
        supNormIcc L (fun s ↦
          iteratedDerivWithin 2 α (Icc 0 L) s - iteratedDerivWithin 2 β (Icc 0 L) s) + δ n := by
    intro n x hx
    have hwn_eq := eqOn_melanIterSeq_of_isMelanNormalizedSol hM hN0.le hL hp hw n hx
    have hl := (melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
      hα_sec hw_sec (fun u hu ↦ ⟨(hw_ord u hu).1, (hw_ord u hu).2.2.2⟩) n x hx).1
    have hr := (melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
      hw_sec hβ_sec (fun u hu ↦ ⟨(hw_ord u hu).2.1, (hw_ord u hu).2.2.1⟩) n x hx).1
    rw [hwn_eq, ← melanLowerSeq_def] at hl
    rw [hwn_eq, ← melanUpperSeq_def] at hr
    have hsub_c : ContinuousOn (fun t ↦
        melanLowerSeq a b c M N L p α n t - melanUpperSeq a b c M N L p β n t) (Icc 0 L) := by
      simp only [melanLowerSeq_def, melanUpperSeq_def]
      exact (inOrderSector_iff.mp
          (melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hα_sec n)).1
          |>.continuousOn.sub
        ((inOrderSector_iff.mp
          (melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hβ_sec n)).1
          |>.continuousOn)
    have hdiff_le : melanUpperSeq a b c M N L p β n x - melanLowerSeq a b c M N L p α n x ≤
        (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n * supNormIcc L (fun s ↦
          iteratedDerivWithin 2 α (Icc 0 L) s - iteratedDerivWithin 2 β (Icc 0 L) s) := by
      calc melanUpperSeq a b c M N L p β n x - melanLowerSeq a b c M N L p α n x
          ≤ |melanLowerSeq a b c M N L p α n x - melanUpperSeq a b c M N L p β n x| := by
            rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ supNormIcc L (fun t ↦
              melanLowerSeq a b c M N L p α n t - melanUpperSeq a b c M N L p β n t) :=
            abs_le_supNormIcc hsub_c hx
        _ ≤ (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n * supNormIcc L (fun s ↦
              iteratedDerivWithin 2 α (Icc 0 L) s - iteratedDerivWithin 2 β (Icc 0 L) s) := by
            rw [mul_assoc]
            exact (hdist1 n).trans (mul_le_mul_of_nonneg_left (hdist2 n) (by positivity))
    have hzx := hz n x hx
    exact abs_le.mpr ⟨by linarith [hzx.1, hr, hdiff_le], by linarith [hzx.2, hl, hdiff_le]⟩
  refine ⟨hpt, fun hδ_zero ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  have hmaj : Tendsto (fun n ↦ (L ^ 2 / 4) * melanContractionRho a b c M N L α ^ n *
      supNormIcc L (fun s ↦
        iteratedDerivWithin 2 α (Icc 0 L) s - iteratedDerivWithin 2 β (Icc 0 L) s) + δ n)
      atTop (𝓝 0) := by simpa only [add_zero] using hdist_zero.add hδ_zero
  filter_upwards [(Metric.tendsto_nhds.mp hmaj) ε hε] with n hn x hx
  rw [Real.dist_eq, sub_zero] at hn
  rw [Real.dist_eq, abs_sub_comm]
  exact (hpt n x hx).trans_lt ((le_abs_self _).trans_lt hn)

end UniquenessErrorAndStability

end Papers.arxiv_2512_24915

end
