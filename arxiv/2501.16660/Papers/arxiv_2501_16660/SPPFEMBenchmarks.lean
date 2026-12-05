module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Li, Wenjun Ying, Yulin Zhang, "A
   structure-preserving parametric finite element method with optimal energy stability condition
   for anisotropic surface diffusion", arXiv:2501.16660 (v1), https://arxiv.org/abs/2501.16660,
   DOI: https://doi.org/10.1007/s10915-025-02996-w. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2501_16660.SPPFEM

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# SP-PFEM Diagnostics, Piecewise BGN Anisotropy, and Witnesses (`arXiv:2501.16660v1`)

This module formalizes the mesh/area/energy diagnostic indicators, the asymmetric piecewise BGN
surface energy density (`ContDiff ℝ 1`, piecewise `ContDiffOn ℝ 2`, and not `ContDiffAt ℝ 2` at
`0`), and concrete $N > 2$ polygon trajectory and strict energy-dissipation step witnesses for the
structure-preserving parametric finite element method (`arXiv:2501.16660v1`, Sections 3 and 6)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_16660.weightedMeshRatio`, `Papers.arxiv_2501_16660.normalizedAreaLoss`,
  `Papers.arxiv_2501_16660.normalizedEnergy`: discrete mesh-quality, area-loss, and energy
  indicators and their SP-PFEM trajectory laws.
* `Papers.arxiv_2501_16660.piecewiseBgnAnisotropy`,
  `Papers.arxiv_2501_16660.contDiff_one_piecewiseBgnAnisotropy`,
  `Papers.arxiv_2501_16660.not_contDiffAt_two_piecewiseBgnAnisotropy_zero`: asymmetric piecewise
  BGN anisotropy and its sharp global $C^1$ / piecewise $C^2$ regularity.
* `Papers.arxiv_2501_16660.equilateralTrianglePolygon`,
  `Papers.arxiv_2501_16660.threefold_threshold_sppfem_trajectory_witness`,
  `Papers.arxiv_2501_16660.rhombusInitialPolygon`,
  `Papers.arxiv_2501_16660.rhombusNextPolygon`,
  `Papers.arxiv_2501_16660.rhombus_strict_dissipation_sppfem_step_witness`: intended-domain
  non-vacuity witnesses ($N = 3$ and $N = 4$).

## Source correspondence (`arXiv:2501.16660v1`, `SymPFEM.tex`)

* `\label{sec:numer}`: `Papers.arxiv_2501_16660.weightedMeshRatio`,
  `Papers.arxiv_2501_16660.normalizedAreaLoss`, `Papers.arxiv_2501_16660.normalizedEnergy`,
  `Papers.arxiv_2501_16660.piecewiseBgnAnisotropy`,
  `Papers.arxiv_2501_16660.contDiff_one_piecewiseBgnAnisotropy`,
  `Papers.arxiv_2501_16660.contDiffOn_two_piecewiseBgnAnisotropy_Icc_zero_pi`,
  `Papers.arxiv_2501_16660.contDiffOn_two_piecewiseBgnAnisotropy_Icc_neg_pi_zero`,
  `Papers.arxiv_2501_16660.not_contDiffAt_two_piecewiseBgnAnisotropy_zero`.
* `\label{thm:structure-preserving}`:
  `Papers.arxiv_2501_16660.threefold_threshold_sppfem_trajectory_witness`,
  `Papers.arxiv_2501_16660.rhombus_strict_dissipation_sppfem_step_witness`.
-/

public section

namespace Papers.arxiv_2501_16660

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

/-! ### 1. Diagnostic Indicators and Piecewise BGN Anisotropy -/

/-- Weighted mesh ratio `R_γ^h = (max_j γ(θ_j) ‖h_j‖) / (min_j γ(θ_j) ‖h_j‖)` of
`X : PeriodicFemVec N` with `0 < N`. -/
noncomputable def weightedMeshRatio {N : ℕ} (hN : 0 < N) (γ : ℝ → ℝ) (X : PeriodicFemVec N) : ℝ :=
  let weights := Finset.univ.image (fun j : Fin N ↦ γ (discreteAngle X j) * ‖edgeVec X j‖)
  have hne : weights.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩).image _
  weights.max' hne / weights.min' hne

/-- Definitional expansion of `weightedMeshRatio`. -/
theorem weightedMeshRatio_def {N : ℕ} (hN : 0 < N) (γ : ℝ → ℝ) (X : PeriodicFemVec N) :
    weightedMeshRatio hN γ X =
      (Finset.univ.image (fun j : Fin N ↦ γ (discreteAngle X j) * ‖edgeVec X j‖)).max'
        ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩).image _) /
      (Finset.univ.image (fun j : Fin N ↦ γ (discreteAngle X j) * ‖edgeVec X j‖)).min'
        ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩).image _) := by rw [weightedMeshRatio]

/-- For `γ > 0` and a non-degenerate polygon `X` (`0 < N`), `1 ≤ weightedMeshRatio hN γ X` with
strictly positive denominator. -/
theorem one_le_weightedMeshRatio {N : ℕ} (hN : 0 < N) {γ : ℝ → ℝ} (hpos : ∀ θ : ℝ, 0 < γ θ)
    {X : PeriodicFemVec N} (hX : IsNondegPolygon X) : 1 ≤ weightedMeshRatio hN γ X := by
  rw [weightedMeshRatio_def]
  set weights := Finset.univ.image (fun j : Fin N ↦ γ (discreteAngle X j) * ‖edgeVec X j‖)
  set hne : weights.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩).image _
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem weights hne)
  have hmin_pos : 0 < weights.min' hne := hj ▸ mul_pos (hpos _) (hX.norm_edgeVec_pos j)
  exact (one_le_div hmin_pos).mpr (Finset.min'_le weights _ (Finset.max'_mem weights hne))

/-- Normalized discrete enclosed-area loss `(A_c^m - A_c^0) / A_c^0` relative to `X0`. -/
noncomputable def normalizedAreaLoss {N : ℕ} (X0 Xm : PeriodicFemVec N) : ℝ :=
  (discreteArea Xm - discreteArea X0) / discreteArea X0

/-- Definitional expansion of `normalizedAreaLoss`. -/
theorem normalizedAreaLoss_def {N : ℕ} (X0 Xm : PeriodicFemVec N) :
    normalizedAreaLoss X0 Xm = (discreteArea Xm - discreteArea X0) / discreteArea X0 := by
  rw [normalizedAreaLoss]

@[simp, grind =] theorem normalizedAreaLoss_self {N : ℕ} (X0 : PeriodicFemVec N) :
    normalizedAreaLoss X0 X0 = 0 := by simp [normalizedAreaLoss_def]

/-- If `discreteArea X0 ≠ 0`, `normalizedAreaLoss X0 Xm = 0 ↔ discreteArea Xm = discreteArea X0`. -/
theorem normalizedAreaLoss_eq_zero_iff {N : ℕ} {X0 Xm : PeriodicFemVec N}
    (hA0 : discreteArea X0 ≠ 0) :
    normalizedAreaLoss X0 Xm = 0 ↔ discreteArea Xm = discreteArea X0 := by
  rw [normalizedAreaLoss_def, div_eq_zero_iff, or_iff_left hA0, sub_eq_zero]

/-- Vanishing of `normalizedAreaLoss` along any non-degenerate SP-PFEM trajectory (`τ ≠ 0`). -/
theorem normalizedAreaLoss_eq_zero_of_isSPPFEMTrajectory {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ}
    {X : ℕ → PeriodicFemVec N} {μ : ℕ → PeriodicFem N} (hτ : τ ≠ 0)
    (hnondeg : ∀ m : ℕ, IsNondegPolygon (X m)) (htraj : IsSPPFEMTrajectory γ k τ X μ) (m : ℕ) :
    normalizedAreaLoss (X 0) (X m) = 0 := by
  rw [normalizedAreaLoss_def, discreteArea_eq_initial_of_isSPPFEMTrajectory hτ hnondeg htraj m,
    sub_self, zero_div]

/-- Normalized discrete anisotropic free energy `W_c^m / W_c^0` relative to `X0`. -/
noncomputable def normalizedEnergy {N : ℕ} (γ : ℝ → ℝ) (X0 Xm : PeriodicFemVec N) : ℝ :=
  discreteEnergy γ Xm / discreteEnergy γ X0

/-- Definitional expansion of `normalizedEnergy`. -/
theorem normalizedEnergy_def {N : ℕ} (γ : ℝ → ℝ) (X0 Xm : PeriodicFemVec N) :
    normalizedEnergy γ X0 Xm = discreteEnergy γ Xm / discreteEnergy γ X0 := by
  rw [normalizedEnergy]

/-- At `Xm = X0`, `normalizedEnergy γ X0 X0 = 1` when `0 < N`, `γ > 0`, and `IsNondegPolygon X0`. -/
theorem normalizedEnergy_self {N : ℕ} (hN : 0 < N) {γ : ℝ → ℝ} (hpos : ∀ θ : ℝ, 0 < γ θ)
    {X0 : PeriodicFemVec N} (hX0 : IsNondegPolygon X0) : normalizedEnergy γ X0 X0 = 1 := by
  rw [normalizedEnergy_def]; exact div_self (discreteEnergy_pos hN hpos hX0).ne'

/-- Monotonicity (`Antitone`), positivity, and upper bound `≤ 1` of `normalizedEnergy` along any
non-degenerate SP-PFEM trajectory when `0 < N`. -/
theorem antitone_and_le_one_normalizedEnergy_of_isSPPFEMTrajectory {N : ℕ} (hN : 0 < N)
    {γ k : ℝ → ℝ} {τ : ℝ} {X : ℕ → PeriodicFemVec N} {μ : ℕ → PeriodicFem N}
    (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < γ θ)
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi))
    (hk : ∀ θ : ℝ, minStabilizingFun γ θ ≤ k θ) (hτ : 0 < τ)
    (hnondeg : ∀ m : ℕ, IsNondegPolygon (X m)) (htraj : IsSPPFEMTrajectory γ k τ X μ) :
    Antitone (fun m : ℕ ↦ normalizedEnergy γ (X 0) (X m)) ∧
      ∀ m : ℕ, 0 < normalizedEnergy γ (X 0) (X m) ∧ normalizedEnergy γ (X 0) (X m) ≤ 1 := by
  have hW0 : 0 < discreteEnergy γ (X 0) := discreteEnergy_pos hN hpos (hnondeg 0)
  have hantE := antitone_discreteEnergy_of_isSPPFEMTrajectory hγ hper hpos hstab hk hτ hnondeg htraj
  have hant : Antitone (fun m : ℕ ↦ normalizedEnergy γ (X 0) (X m)) := fun _ _ hab ↦ by
    dsimp only; rw [normalizedEnergy_def, normalizedEnergy_def]
    exact div_le_div_of_nonneg_right (hantE hab) hW0.le
  refine ⟨hant, fun m ↦ ⟨?_, ?_⟩⟩
  · rw [normalizedEnergy_def]; exact div_pos (discreteEnergy_pos hN hpos (hnondeg m)) hW0
  · simpa only [normalizedEnergy_self hN hpos (hnondeg 0)] using hant (Nat.zero_le m)

/-- The asymmetric piecewise BGN surface energy density
`γ(θ) = √((5 / 2 + (3 / 2) sign(-sin θ)) (-sin θ)² + cos² θ)` in terms of `n = (-sin θ, cos θ)`. -/
noncomputable def piecewiseBgnAnisotropy (θ : ℝ) : ℝ :=
  Real.sqrt ((5 / 2 + 3 / 2 * Real.sign (-Real.sin θ)) * (-Real.sin θ) ^ 2 + Real.cos θ ^ 2)

/-- Definitional expansion of `piecewiseBgnAnisotropy`. -/
theorem piecewiseBgnAnisotropy_def (θ : ℝ) :
    piecewiseBgnAnisotropy θ = Real.sqrt
      ((5 / 2 + 3 / 2 * Real.sign (-Real.sin θ)) * (-Real.sin θ) ^ 2 + Real.cos θ ^ 2) := by
  rw [piecewiseBgnAnisotropy]

/-- Simplified representation `piecewiseBgnAnisotropy θ = √(1 + 3 * min 0 (sin θ) ^ 2)`. -/
theorem piecewiseBgnAnisotropy_eq_sqrt_min (θ : ℝ) :
    piecewiseBgnAnisotropy θ = Real.sqrt (1 + 3 * min 0 (Real.sin θ) ^ 2) := by
  rw [piecewiseBgnAnisotropy_def]; congr 1
  have hsc := Real.sin_sq_add_cos_sq θ
  obtain hs | hs | hs := lt_trichotomy (Real.sin θ) 0
  · rw [Real.sign_of_pos (neg_pos.mpr hs), min_eq_right hs.le]; linear_combination hsc
  · simp only [hs, neg_zero, Real.sign_zero, min_self] at hsc ⊢; linear_combination hsc
  · rw [Real.sign_of_neg (neg_lt_zero.mpr hs), min_eq_left hs.le]; linear_combination hsc

/-- `piecewiseBgnAnisotropy` is `2π`-periodic. -/
theorem periodic_piecewiseBgnAnisotropy :
    Function.Periodic piecewiseBgnAnisotropy (2 * Real.pi) := fun θ ↦ by
  simp [piecewiseBgnAnisotropy_def, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Lower bound `1 ≤ piecewiseBgnAnisotropy θ` for all `θ ∈ ℝ`. -/
theorem one_le_piecewiseBgnAnisotropy (θ : ℝ) : 1 ≤ piecewiseBgnAnisotropy θ := by
  rw [piecewiseBgnAnisotropy_eq_sqrt_min]
  nth_rw 1 [← Real.sqrt_one]
  have hnn : 0 ≤ 3 * min 0 (Real.sin θ) ^ 2 := by positivity
  exact Real.sqrt_le_sqrt (by linarith)

/-- `piecewiseBgnAnisotropy` is strictly positive everywhere. -/
theorem piecewiseBgnAnisotropy_pos (θ : ℝ) : 0 < piecewiseBgnAnisotropy θ :=
  zero_lt_one.trans_le (one_le_piecewiseBgnAnisotropy θ)

/-- Upper bound `piecewiseBgnAnisotropy θ ≤ 2` for all `θ ∈ ℝ`. -/
theorem piecewiseBgnAnisotropy_le_two (θ : ℝ) : piecewiseBgnAnisotropy θ ≤ 2 := by
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [piecewiseBgnAnisotropy_eq_sqrt_min, h2]
  have hlo : -1 ≤ min 0 (Real.sin θ) := le_min (by norm_num) (Real.neg_one_le_sin θ)
  have hhi : min 0 (Real.sin θ) ≤ 0 := min_le_left 0 (Real.sin θ)
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- `piecewiseBgnAnisotropy` satisfies the optimal energy stability condition
`0 ≤ 3 * piecewiseBgnAnisotropy θ - piecewiseBgnAnisotropy (θ - π)`. -/
theorem three_mul_piecewiseBgnAnisotropy_sub_shift_pi_nonneg (θ : ℝ) :
    0 ≤ 3 * piecewiseBgnAnisotropy θ - piecewiseBgnAnisotropy (θ - Real.pi) := by
  linarith [one_le_piecewiseBgnAnisotropy θ, piecewiseBgnAnisotropy_le_two (θ - Real.pi)]

private lemma hasDerivAt_min_zero_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ min 0 x ^ 2) (2 * min 0 t) t := by
  obtain ht | rfl | ht := lt_trichotomy t 0
  · refine (by simpa [min_eq_right ht.le] using hasDerivAt_pow 2 t :
        HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * min 0 t) t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds ht] with x (hx : x < 0)
    simp [min_eq_right hx.le]
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto]
    have hlo : ∀ x : ℝ,
        0 ≤ ‖x - 0‖⁻¹ * ‖min 0 x ^ 2 - min 0 (0 : ℝ) ^ 2 - (x - 0) • (0 : ℝ)‖ :=
      fun _ ↦ by positivity
    have hhi : ∀ x : ℝ,
        ‖x - 0‖⁻¹ * ‖min 0 x ^ 2 - min 0 (0 : ℝ) ^ 2 - (x - 0) • (0 : ℝ)‖ ≤ |x| := fun x ↦ by
      simp only [sub_zero, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        smul_zero, Real.norm_eq_abs, abs_sq]
      have hsq : min 0 x ^ 2 ≤ |x| ^ 2 := by
        rw [sq_abs]
        rcases le_total x 0 with hx | hx
        · rw [min_eq_right hx]
        · rw [min_eq_left hx]; simpa using sq_nonneg x
      calc |x|⁻¹ * min 0 x ^ 2 ≤ |x|⁻¹ * |x| ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg x))
        _ ≤ |x| := by
            rcases eq_or_ne |x| 0 with h0 | hne
            · simp [h0]
            · rw [sq, inv_mul_cancel_left₀ hne]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto) hlo hhi
  · refine (by simpa [min_eq_left ht.le] using hasDerivAt_const t (0 : ℝ) :
        HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * min 0 t) t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x (hx : 0 < x)
    simp [min_eq_left hx.le]

private lemma contDiff_one_min_zero_sq : ContDiff ℝ 1 (fun x : ℝ ↦ min 0 x ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_min_zero_sq t).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ min 0 x ^ 2) = fun t ↦ 2 * min 0 t from
    funext fun t ↦ (hasDerivAt_min_zero_sq t).deriv]
  fun_prop

/-- Global `C¹` regularity of `piecewiseBgnAnisotropy` on `ℝ`. -/
theorem contDiff_one_piecewiseBgnAnisotropy : ContDiff ℝ 1 piecewiseBgnAnisotropy := by
  rw [funext piecewiseBgnAnisotropy_eq_sqrt_min]
  refine ContDiff.sqrt
    (contDiff_const.add (contDiff_const.mul (contDiff_one_min_zero_sq.comp Real.contDiff_sin)))
    fun θ ↦ ?_
  have hnn : 0 ≤ 3 * min 0 (Real.sin θ) ^ 2 := by positivity
  linarith

/-- Piecewise `C²` regularity of `piecewiseBgnAnisotropy` on `[0, π]`, where it equals `1`. -/
theorem contDiffOn_two_piecewiseBgnAnisotropy_Icc_zero_pi :
    ContDiffOn ℝ 2 piecewiseBgnAnisotropy (Set.Icc 0 Real.pi) := by
  refine (contDiffOn_const (c := (1 : ℝ))).congr fun θ hθ ↦ ?_
  rw [piecewiseBgnAnisotropy_eq_sqrt_min, min_eq_left (Real.sin_nonneg_of_mem_Icc hθ)]; simp

/-- Piecewise `C²` regularity of `piecewiseBgnAnisotropy` on `[-π, 0]`, where it equals
`√(1 + 3 sin² θ)`. -/
theorem contDiffOn_two_piecewiseBgnAnisotropy_Icc_neg_pi_zero :
    ContDiffOn ℝ 2 piecewiseBgnAnisotropy (Set.Icc (-Real.pi) 0) := by
  have hsmooth : ContDiff ℝ 2 (fun θ : ℝ ↦ Real.sqrt (1 + 3 * Real.sin θ ^ 2)) :=
    ContDiff.sqrt (by fun_prop) fun θ ↦ by
      have hnn : 0 ≤ 3 * Real.sin θ ^ 2 := by positivity
      linarith
  refine hsmooth.contDiffOn.congr fun θ hθ ↦ ?_
  have hsin_le : Real.sin θ ≤ 0 := by
    have hmem : -θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    linarith [Real.sin_nonneg_of_mem_Icc hmem, Real.sin_neg θ]
  rw [piecewiseBgnAnisotropy_eq_sqrt_min, min_eq_right hsin_le]

/-- `piecewiseBgnAnisotropy` fails to be `C²` at `θ = 0`, confirming that it is globally `C¹` and
piecewise `C²` without being globally `C²`. -/
theorem not_contDiffAt_two_piecewiseBgnAnisotropy_zero :
    ¬ ContDiffAt ℝ 2 piecewiseBgnAnisotropy 0 := by
  intro h2
  let F : ℝ → ℝ := fun θ ↦ piecewiseBgnAnisotropy θ ^ 2
  have hF2 : ContDiffAt ℝ 2 F 0 := h2.pow 2
  have hF_eq : ∀ θ : ℝ, F θ = 1 + 3 * min 0 (Real.sin θ) ^ 2 := fun θ ↦ by
    dsimp [F]
    have hnn : 0 ≤ 1 + 3 * min 0 (Real.sin θ) ^ 2 := by positivity
    rw [piecewiseBgnAnisotropy_eq_sqrt_min, Real.sq_sqrt hnn]
  have hs₁ : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) Real.pi) := uniqueDiffOn_Icc Real.pi_pos
  have h0_s₁ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have heq₁ : Set.EqOn F (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) Real.pi) := fun θ hθ ↦ by
    rw [hF_eq, min_eq_left (Real.sin_nonneg_of_mem_Icc hθ)]; ring
  have hd₁ : iteratedDeriv 2 F 0 = 0 := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hs₁ hF2 h0_s₁,
      iteratedDerivWithin_congr heq₁ h0_s₁,
      iteratedDerivWithin_eq_iteratedDeriv hs₁ contDiffAt_const h0_s₁,
      iteratedDeriv_succ, iteratedDeriv_one]; simp
  have hs₂ : UniqueDiffOn ℝ (Set.Icc (-Real.pi) 0) :=
    uniqueDiffOn_Icc (neg_lt_zero.mpr Real.pi_pos)
  have h0_s₂ : (0 : ℝ) ∈ Set.Icc (-Real.pi) 0 := ⟨neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩
  let G : ℝ → ℝ := fun θ ↦ 1 + 3 * Real.sin θ ^ 2
  have hG_c2 : ContDiff ℝ 2 G := by dsimp [G]; fun_prop
  have heq₂ : Set.EqOn F G (Set.Icc (-Real.pi) 0) := fun θ hθ ↦ by
    have hsin_le : Real.sin θ ≤ 0 := by
      have hmem : -θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      linarith [Real.sin_nonneg_of_mem_Icc hmem, Real.sin_neg θ]
    rw [hF_eq, min_eq_right hsin_le]
  have hdG : iteratedDeriv 2 G 0 = 6 := by
    have hd1 : deriv G = fun θ ↦ 6 * Real.sin θ * Real.cos θ := funext fun θ ↦ by
      have hhas : HasDerivAt G (0 + 3 * (2 * Real.sin θ ^ (2 - 1) * Real.cos θ)) θ :=
        (hasDerivAt_const θ (1 : ℝ)).add (((Real.hasDerivAt_sin θ).pow 2).const_mul 3)
      exact hhas.deriv.trans (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hhas2 : HasDerivAt (fun θ ↦ 6 * Real.sin θ * Real.cos θ)
        ((6 * Real.cos 0) * Real.cos 0 + (6 * Real.sin 0) * (-Real.sin 0)) 0 :=
      ((Real.hasDerivAt_sin 0).const_mul 6).mul (Real.hasDerivAt_cos 0)
    rw [hhas2.deriv, Real.cos_zero, Real.sin_zero]; norm_num
  have hd₂ : iteratedDeriv 2 F 0 = 6 := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hs₂ hF2 h0_s₂,
      iteratedDerivWithin_congr heq₂ h0_s₂,
      iteratedDerivWithin_eq_iteratedDeriv hs₂ hG_c2.contDiffAt h0_s₂, hdG]
  linarith

/-! ### 2. Concrete Intended-Domain Non-Vacuity Witnesses (`N > 2`) -/

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sub_fin2 (u v : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (hsq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = r ^ 2) : ‖u - v‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rw [hsq, Real.sqrt_sq hr]

private lemma trig_two_pi_div_three :
    Real.cos (2 * Real.pi / 3) = -1 / 2 ∧ Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 ∧
      Real.cos (-2 * Real.pi / 3) = -1 / 2 ∧ Real.sin (-2 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  refine ⟨hc, hs, ?_, ?_⟩
  · rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg, hc]
  · rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg, hs]; ring

private noncomputable def equilateralTriangleNodes : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0] | 1 => !₂[1, 0] | 2 => !₂[1 / 2, -Real.sqrt 3 / 2]

/-- Clockwise unit-side equilateral triangle in `PeriodicFemVec 3` (`N = 3 > 2`) with vertices
`(0, 0)`, `(1, 0)`, and `(1 / 2, -√3 / 2)`. -/
noncomputable def equilateralTrianglePolygon : PeriodicFemVec 3 :=
  (periodicFemVecNodalEquiv (Nat.zero_lt_succ 2)).symm equilateralTriangleNodes

/-- Definitional expansion of `equilateralTrianglePolygon`. -/
theorem equilateralTrianglePolygon_def :
    equilateralTrianglePolygon = (periodicFemVecNodalEquiv (Nat.zero_lt_succ 2)).symm
      (fun | 0 => !₂[0, 0] | 1 => !₂[1, 0] | 2 => !₂[1 / 2, -Real.sqrt 3 / 2]) := by
  rw [equilateralTrianglePolygon]; rfl

private lemma edgeVec_equilateralTrianglePolygon_eq :
    edgeVec equilateralTrianglePolygon 0 = (1 : ℝ) • unitTangent 0 ∧
      edgeVec equilateralTrianglePolygon 1 = (1 : ℝ) • unitTangent (-2 * Real.pi / 3) ∧
      edgeVec equilateralTrianglePolygon 2 = (1 : ℝ) • unitTangent (2 * Real.pi / 3) := by
  obtain ⟨hc, hs, hcn, hsn⟩ := trig_two_pi_div_three
  refine ⟨?_, ?_, ?_⟩
  · ext i; rw [equilateralTrianglePolygon, edgeVec_periodicFemVecNodalEquiv_symm]
    fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, equilateralTriangleNodes]
  · ext i; rw [equilateralTrianglePolygon, edgeVec_periodicFemVecNodalEquiv_symm]
    fin_cases i
    · simp only [Fin.zero_eta, equilateralTriangleNodes, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, one_mul, unitTangent_apply_zero, hcn, Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, equilateralTriangleNodes, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, one_mul, unitTangent_apply_one, hsn, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring
  · ext i; rw [equilateralTrianglePolygon, edgeVec_periodicFemVecNodalEquiv_symm]
    fin_cases i
    · simp only [Fin.zero_eta, equilateralTriangleNodes, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, one_mul, unitTangent_apply_zero, hc, Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, equilateralTriangleNodes, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, one_mul, unitTangent_apply_one, hs, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring

private lemma norm_edgeVec_equilateralTrianglePolygon (j : Fin 3) :
    ‖edgeVec equilateralTrianglePolygon j‖ = 1 := by
  obtain ⟨h0, h1, h2⟩ := edgeVec_equilateralTrianglePolygon_eq
  fin_cases j
  · rw [Fin.zero_eta, h0, one_smul, norm_unitTangent]
  · rw [Fin.mk_one, h1, one_smul, norm_unitTangent]
  · change ‖edgeVec equilateralTrianglePolygon 2‖ = 1; rw [h2, one_smul, norm_unitTangent]

/-- `equilateralTrianglePolygon` is a non-degenerate polygon in `PeriodicFemVec 3`. -/
theorem isNondegPolygon_equilateralTrianglePolygon :
    IsNondegPolygon equilateralTrianglePolygon := isNondegPolygon_iff.mpr fun j ↦ by
  rw [← norm_ne_zero_iff, norm_edgeVec_equilateralTrianglePolygon j]; exact one_ne_zero

private lemma discreteArea_symm {N : ℕ} (hN : 0 < N) (v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    discreteArea ((periodicFemVecNodalEquiv hN).symm v) = (1 / 2 : ℝ) * ∑ j : Fin N,
      (v ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ 0 - v j 0) *
        (v ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ 1 + v j 1) := by
  have hev_c : ∀ (i : Fin 2) (j : Fin N),
      PeriodicH1.eval (((periodicFemVecNodalEquiv hN).symm v) i).1 (meshNode N j.castSucc) =
        v j i := fun i j ↦ by
    simpa only [PeriodicH1Vec.eval_apply, PeriodicFemVec.toPeriodicH1Vec_apply] using
      congrArg (· i) (eval_toPeriodicH1Vec_periodicFemVecNodalEquiv_symm_castSucc hN v j)
  have hev_s : ∀ (i : Fin 2) (j : Fin N),
      PeriodicH1.eval (((periodicFemVecNodalEquiv hN).symm v) i).1 (meshNode N j.succ) =
        v ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ i := fun i j ↦ by
    simpa only [PeriodicH1Vec.eval_apply, PeriodicFemVec.toPeriodicH1Vec_apply] using
      congrArg (· i) (eval_toPeriodicH1Vec_periodicFemVecNodalEquiv_symm_succ hN v j)
  rw [discreteArea_def]; simp only [hev_c, hev_s]

/-- Strongly anisotropic asymmetric threshold trajectory witness (`N = 3 > 2`): for
`γ = threeFoldAnisotropy (1 / 2)` (attaining `3 γ(π / 3) - γ(π / 3 - π) = 0`),
`k = stabilizingUpperBound γ`, `τ = 1`, `μ = fun _ ↦ PeriodicFem.const 3 (3 * √3)`, and
`X = fun _ ↦ equilateralTrianglePolygon`, all hypotheses of
`sppfem_area_conservation_and_energy_stability` hold jointly with `discreteArea = √3 / 4 > 0`,
`discreteEnergy = 9 / 2`, and `weightedMeshRatio = 1`. -/
theorem threefold_threshold_sppfem_trajectory_witness :
    let γ := threeFoldAnisotropy (1 / 2)
    let k := stabilizingUpperBound γ
    let X : ℕ → PeriodicFemVec 3 := fun _ ↦ equilateralTrianglePolygon
    let μ : ℕ → PeriodicFem 3 := fun _ ↦ PeriodicFem.const 3 (3 * Real.sqrt 3)
    ContDiff ℝ 2 γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ θ : ℝ, 0 < γ θ) ∧
      (∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) ∧
      3 * γ (Real.pi / 3) - γ (Real.pi / 3 - Real.pi) = 0 ∧
      (∀ θ : ℝ, minStabilizingFun γ θ ≤ k θ) ∧ (∀ m : ℕ, IsNondegPolygon (X m)) ∧
      IsSPPFEMTrajectory γ k 1 X μ ∧ discreteArea equilateralTrianglePolygon = Real.sqrt 3 / 4 ∧
      0 < discreteArea equilateralTrianglePolygon ∧
      discreteEnergy γ equilateralTrianglePolygon = 9 / 2 ∧
      weightedMeshRatio (Nat.zero_lt_succ 2) γ equilateralTrianglePolygon = 1 := by
  intro γ k X μ
  have hγ_eq : γ = mFoldAnisotropy 3 (1 / 2) 0 := funext (threeFoldAnisotropy_def (1 / 2))
  have hγ : ContDiff ℝ 2 γ := hγ_eq ▸ contDiff_mFoldAnisotropy 3 (1 / 2) 0
  have hper : Function.Periodic γ (2 * Real.pi) := hγ_eq ▸ periodic_mFoldAnisotropy 3 (1 / 2) 0
  have hpos : ∀ θ : ℝ, 0 < γ θ :=
    hγ_eq ▸ mFoldAnisotropy_pos_of_abs_lt_one (m := 3) (β := 1 / 2) (by norm_num) 0
  have hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi) :=
    (forall_three_mul_threeFoldAnisotropy_sub_shift_pi_nonneg_iff (1 / 2)).mpr (by norm_num)
  have hcrit : 3 * γ (Real.pi / 3) - γ (Real.pi / 3 - Real.pi) = 0 := by
    simp only [γ, threeFoldAnisotropy_apply]
    rw [show 3 * (Real.pi / 3) = Real.pi by ring,
      show 3 * (Real.pi / 3 - Real.pi) = -(2 * Real.pi) by ring,
      Real.cos_pi, Real.cos_neg, Real.cos_two_pi]; norm_num
  have hk : ∀ θ : ℝ, minStabilizingFun γ θ ≤ k θ :=
    minStabilizingFun_le_stabilizingUpperBound hγ hper hpos hstab
  obtain ⟨he0, he1, he2⟩ := edgeVec_equilateralTrianglePolygon_eq
  obtain ⟨hcos_p1, hsin_p1, hcos_m1, hsin_m1⟩ := trig_two_pi_div_three
  have hZ_per : Function.Periodic (surfaceEnergyLin γ k) (2 * Real.pi) :=
    periodic_surfaceEnergyLin hper (periodic_stabilizingUpperBound hper)
  have hγ_val : ∀ θ : ℝ, Real.cos (3 * θ) = 1 → γ θ = 3 / 2 := fun θ hc3 ↦ by
    simp only [γ, threeFoldAnisotropy_apply, hc3]; norm_num
  have hd_val : ∀ θ : ℝ, Real.sin (3 * θ) = 0 → deriv γ θ = 0 := fun θ hs3 ↦ by
    rw [hγ_eq, deriv_mFoldAnisotropy]; simp [hs3]
  have hc0 : Real.cos (3 * (0 : ℝ)) = 1 ∧ Real.sin (3 * (0 : ℝ)) = 0 := by simp
  have hc1 : Real.cos (3 * (-2 * Real.pi / 3)) = 1 ∧ Real.sin (3 * (-2 * Real.pi / 3)) = 0 := by
    rw [show 3 * (-2 * Real.pi / 3) = -(2 * Real.pi) by ring, Real.cos_neg, Real.cos_two_pi,
      Real.sin_neg, Real.sin_two_pi, neg_zero]; exact ⟨rfl, rfl⟩
  have hc2 : Real.cos (3 * (2 * Real.pi / 3)) = 1 ∧ Real.sin (3 * (2 * Real.pi / 3)) = 0 := by
    rw [show 3 * (2 * Real.pi / 3) = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi]
    exact ⟨rfl, rfl⟩
  have hγ0 : γ (discreteAngle equilateralTrianglePolygon 0) = 3 / 2 := by
    rw [discreteAngle_def, periodic_apply_vecAngle_of_pos_smul hper zero_lt_one he0]
    exact hγ_val 0 hc0.1
  have hγ1 : γ (discreteAngle equilateralTrianglePolygon 1) = 3 / 2 := by
    rw [discreteAngle_def, periodic_apply_vecAngle_of_pos_smul hper zero_lt_one he1]
    exact hγ_val _ hc1.1
  have hγ2 : γ (discreteAngle equilateralTrianglePolygon 2) = 3 / 2 := by
    rw [discreteAngle_def, periodic_apply_vecAngle_of_pos_smul hper zero_lt_one he2]
    exact hγ_val _ hc2.1
  have hZ_edge : ∀ (j : Fin 3) (θ : ℝ),
      edgeVec equilateralTrianglePolygon j = (1 : ℝ) • unitTangent θ →
      Real.cos (3 * θ) = 1 → Real.sin (3 * θ) = 0 →
      surfaceEnergyLin γ k (discreteAngle equilateralTrianglePolygon j)
        (discreteDerivVec equilateralTrianglePolygon equilateralTrianglePolygon j) =
        (3 / 2 : ℝ) • unitTangent θ ∧
      discreteNormal equilateralTrianglePolygon j = unitNormal θ := fun j θ he hc hs ↦
    ⟨by rw [discreteAngle_def, periodic_apply_vecAngle_of_pos_smul hZ_per zero_lt_one he,
          discreteDerivVec_def, norm_edgeVec_equilateralTrianglePolygon j, inv_one, one_smul, he,
          one_smul, surfaceEnergyLin_unitTangent, hγ_val θ hc, hd_val θ hs, zero_smul, add_zero],
      by rw [discreteNormal_def, norm_edgeVec_equilateralTrianglePolygon j, inv_one, one_smul, he,
          one_smul, neg_perpVec_unitTangent]⟩
  obtain ⟨hZ0, hn0⟩ := hZ_edge 0 0 he0 hc0.1 hc0.2
  obtain ⟨hZ1, hn1⟩ := hZ_edge 1 (-2 * Real.pi / 3) he1 hc1.1 hc1.2
  obtain ⟨hZ2, hn2⟩ := hZ_edge 2 (2 * Real.pi / 3) he2 hc2.1 hc2.2
  have hstep : IsSPPFEMStep γ k 1 equilateralTrianglePolygon equilateralTrianglePolygon
      (PeriodicFem.const 3 (3 * Real.sqrt 3)) := isSPPFEMStep_iff.mpr ⟨fun φ ↦ by simp [sub_self],
    fun W ↦ by
      have hw0 : ∀ i : Fin 2, PeriodicH1.eval (W i).1 (meshNode 3 (0 : Fin 3).succ) =
          PeriodicH1.eval (W i).1 (meshNode 3 (1 : Fin 3).castSucc) := fun _ ↦ rfl
      have hw1 : ∀ i : Fin 2, PeriodicH1.eval (W i).1 (meshNode 3 (1 : Fin 3).succ) =
          PeriodicH1.eval (W i).1 (meshNode 3 (2 : Fin 3).castSucc) := fun _ ↦ rfl
      have hw2 : ∀ i : Fin 2, PeriodicH1.eval (W i).1 (meshNode 3 (2 : Fin 3).succ) =
          PeriodicH1.eval (W i).1 (meshNode 3 (0 : Fin 3).castSucc) :=
        fun i ↦ PeriodicH1.eval_meshNode_succ (Nat.zero_lt_succ 2) (W i).1 2
      rw [nodalScalarCellVecInner_def, cellConstInnerVec_eq_sum, Fin.sum_univ_three,
        Fin.sum_univ_three, hZ0, hZ1, hZ2]
      simp only [midpointNormal_self, hn0, hn1, hn2, PeriodicFem.eval_const,
        discreteDerivVec_def, norm_edgeVec_equilateralTrianglePolygon, inv_one, one_smul,
        inner_fin2, PiLp.smul_apply, smul_eq_mul, edgeVec_apply, PeriodicH1Vec.eval_apply,
        PeriodicFemVec.toPeriodicH1Vec_apply, hw0, hw1, hw2, unitTangent_apply_zero,
        unitTangent_apply_one, unitNormal_apply_zero, unitNormal_apply_one, Real.cos_zero,
        Real.sin_zero, hcos_m1, hsin_m1, hcos_p1, hsin_p1]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linear_combination (norm := ring)
        ((3 / 4 : ℝ) * (PeriodicH1.eval (W 0).1 (meshNode 3 (1 : Fin 3).castSucc) +
            PeriodicH1.eval (W 0).1 (meshNode 3 (2 : Fin 3).castSucc)) -
          (3 / 4 : ℝ) * (PeriodicH1.eval (W 0).1 (meshNode 3 (2 : Fin 3).castSucc) +
            PeriodicH1.eval (W 0).1 (meshNode 3 (0 : Fin 3).castSucc))) * hsq3⟩
  have harea : discreteArea equilateralTrianglePolygon = Real.sqrt 3 / 4 := by
    rw [equilateralTrianglePolygon, discreteArea_symm, Fin.sum_univ_three]
    simp only [equilateralTriangleNodes, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have henergy : discreteEnergy γ equilateralTrianglePolygon = 9 / 2 := by
    rw [discreteEnergy_def, Fin.sum_univ_three, norm_edgeVec_equilateralTrianglePolygon 0,
      norm_edgeVec_equilateralTrianglePolygon 1, norm_edgeVec_equilateralTrianglePolygon 2,
      hγ0, hγ1, hγ2]; norm_num
  have hratio : weightedMeshRatio (Nat.zero_lt_succ 2) γ equilateralTrianglePolygon = 1 := by
    have himg : Finset.univ.image (fun j : Fin 3 ↦ γ (discreteAngle equilateralTrianglePolygon j) *
        ‖edgeVec equilateralTrianglePolygon j‖) = {3 / 2} := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨by rintro ⟨j, rfl⟩; fin_cases j <;>
          simp [Fin.zero_eta, Fin.mk_one, norm_edgeVec_equilateralTrianglePolygon, hγ0, hγ1, hγ2],
        by rintro rfl; exact ⟨0, by simp [norm_edgeVec_equilateralTrianglePolygon 0, hγ0]⟩⟩
    rw [weightedMeshRatio_def]; simp only [himg, Finset.max'_singleton, Finset.min'_singleton]
    norm_num
  exact ⟨hγ, hper, hpos, hstab, hcrit, hk, fun _ ↦ isNondegPolygon_equilateralTrianglePolygon,
    isSPPFEMTrajectory_iff.mpr fun _ ↦ hstep, harea, by rw [harea]; positivity, henergy, hratio⟩

private noncomputable def rhombusInitialNodes : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 4] | 1 => !₂[3, 0] | 2 => !₂[0, -4] | 3 => !₂[-3, 0]

private noncomputable def rhombusNextNodes : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 15 / 4] | 1 => !₂[16 / 5, 0] | 2 => !₂[0, -15 / 4] | 3 => !₂[-16 / 5, 0]

private noncomputable def rhombusCurvatureNodes : Fin 4 → ℝ
  | 0 => 15 / 31 | 1 => 256 / 775 | 2 => 15 / 31 | 3 => 256 / 775

/-- Initial clockwise `3`-`4`-`5` rhombus in `PeriodicFemVec 4` (`N = 4 > 2`) with vertices
`(0, 4)`, `(3, 0)`, `(0, -4)`, and `(-3, 0)`. -/
noncomputable def rhombusInitialPolygon : PeriodicFemVec 4 :=
  (periodicFemVecNodalEquiv (Nat.zero_lt_succ 3)).symm rhombusInitialNodes

/-- Definitional expansion of `rhombusInitialPolygon`. -/
theorem rhombusInitialPolygon_def :
    rhombusInitialPolygon = (periodicFemVecNodalEquiv (Nat.zero_lt_succ 3)).symm
      (fun | 0 => !₂[0, 4] | 1 => !₂[3, 0] | 2 => !₂[0, -4] | 3 => !₂[-3, 0]) := by
  rw [rhombusInitialPolygon]; rfl

/-- Updated clockwise rhombus in `PeriodicFemVec 4` with vertices `(0, 15 / 4)`, `(16 / 5, 0)`,
`(0, -15 / 4)`, and `(-16 / 5, 0)`. -/
noncomputable def rhombusNextPolygon : PeriodicFemVec 4 :=
  (periodicFemVecNodalEquiv (Nat.zero_lt_succ 3)).symm rhombusNextNodes

/-- Definitional expansion of `rhombusNextPolygon`. -/
theorem rhombusNextPolygon_def :
    rhombusNextPolygon = (periodicFemVecNodalEquiv (Nat.zero_lt_succ 3)).symm
      (fun | 0 => !₂[0, 15 / 4] | 1 => !₂[16 / 5, 0]
           | 2 => !₂[0, -15 / 4] | 3 => !₂[-16 / 5, 0]) := by
  rw [rhombusNextPolygon]; rfl

/-- Discrete weighted curvature `μ₁ : PeriodicFem 4` with nodal values
`(15 / 31, 256 / 775, 15 / 31, 256 / 775)` for the rational rhombus SP-PFEM step. -/
noncomputable def rhombusStepCurvature : PeriodicFem 4 :=
  (periodicFemNodalEquiv (Nat.zero_lt_succ 3)).symm rhombusCurvatureNodes

/-- Definitional expansion of `rhombusStepCurvature`. -/
theorem rhombusStepCurvature_def :
    rhombusStepCurvature = (periodicFemNodalEquiv (Nat.zero_lt_succ 3)).symm
      (fun | 0 => 15 / 31 | 1 => 256 / 775 | 2 => 15 / 31 | 3 => 256 / 775) := by
  rw [rhombusStepCurvature]; rfl

private lemma eval_succ_fin4 (g : PeriodicH1) :
    PeriodicH1.eval g (meshNode 4 (0 : Fin 4).succ) =
      PeriodicH1.eval g (meshNode 4 (1 : Fin 4).castSucc) ∧
    PeriodicH1.eval g (meshNode 4 (1 : Fin 4).succ) =
      PeriodicH1.eval g (meshNode 4 (2 : Fin 4).castSucc) ∧
    PeriodicH1.eval g (meshNode 4 (2 : Fin 4).succ) =
      PeriodicH1.eval g (meshNode 4 (3 : Fin 4).castSucc) ∧
    PeriodicH1.eval g (meshNode 4 (3 : Fin 4).succ) =
      PeriodicH1.eval g (meshNode 4 (0 : Fin 4).castSucc) :=
  ⟨rfl, rfl, rfl, PeriodicH1.eval_meshNode_succ (Nat.zero_lt_succ 3) g 3⟩

/-- Non-stationary strictly energy-dissipating rational rhombus step witness (`N = 4 > 2`):
`rhombusInitialPolygon` and `rhombusNextPolygon` are distinct non-degenerate four-edge polygons
that, together with `rhombusStepCurvature`, solve `IsSPPFEMStep` for isotropic surface diffusion
(`γ = fun _ ↦ 1`, `k = fun _ ↦ 0`, `τ = 24025 / 1904 > 0`), conserving enclosed area (`= 24 > 0`)
while strictly decreasing `discreteEnergy`. -/
theorem rhombus_strict_dissipation_sppfem_step_witness :
    IsNondegPolygon rhombusInitialPolygon ∧ IsNondegPolygon rhombusNextPolygon ∧
      rhombusNextPolygon ≠ rhombusInitialPolygon ∧
      IsSPPFEMStep (fun _ ↦ 1) (fun _ ↦ 0) (24025 / 1904)
        rhombusInitialPolygon rhombusNextPolygon rhombusStepCurvature ∧
      discreteArea rhombusInitialPolygon = 24 ∧
      discreteArea rhombusNextPolygon = discreteArea rhombusInitialPolygon ∧
      discreteEnergy (fun _ ↦ 1) rhombusNextPolygon <
        discreteEnergy (fun _ ↦ 1) rhombusInitialPolygon := by
  have he0 : ∀ j : Fin 4, edgeVec rhombusInitialPolygon j =
      rhombusInitialNodes ⟨(j.val + 1) % 4, Nat.mod_lt _ (Nat.zero_lt_succ 3)⟩ -
        rhombusInitialNodes j :=
    edgeVec_periodicFemVecNodalEquiv_symm (Nat.zero_lt_succ 3) rhombusInitialNodes
  have he1 : ∀ j : Fin 4, edgeVec rhombusNextPolygon j =
      rhombusNextNodes ⟨(j.val + 1) % 4, Nat.mod_lt _ (Nat.zero_lt_succ 3)⟩ - rhombusNextNodes j :=
    edgeVec_periodicFemVecNodalEquiv_symm (Nat.zero_lt_succ 3) rhombusNextNodes
  have hnorm0 : ∀ j : Fin 4, ‖edgeVec rhombusInitialPolygon j‖ = 5
    | 0 => by rw [he0]; exact norm_sub_fin2 _ _ (by norm_num) (by simp [rhombusInitialNodes]; ring)
    | 1 => by rw [he0]; exact norm_sub_fin2 _ _ (by norm_num) (by simp [rhombusInitialNodes]; ring)
    | 2 => by rw [he0]; exact norm_sub_fin2 _ _ (by norm_num) (by simp [rhombusInitialNodes]; ring)
    | 3 => by rw [he0]; exact norm_sub_fin2 _ _ (by norm_num) (by simp [rhombusInitialNodes]; ring)
  have hr : 0 ≤ Real.sqrt 9721 / 20 := by positivity
  have hsq_r : (Real.sqrt 9721 / 20) ^ 2 = 9721 / 400 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnorm1 : ∀ j : Fin 4, ‖edgeVec rhombusNextPolygon j‖ = Real.sqrt 9721 / 20
    | 0 => by rw [he1]; exact norm_sub_fin2 _ _ hr (by rw [hsq_r]; simp [rhombusNextNodes]; ring)
    | 1 => by rw [he1]; exact norm_sub_fin2 _ _ hr (by rw [hsq_r]; simp [rhombusNextNodes]; ring)
    | 2 => by rw [he1]; exact norm_sub_fin2 _ _ hr (by rw [hsq_r]; simp [rhombusNextNodes]; ring)
    | 3 => by rw [he1]; exact norm_sub_fin2 _ _ hr (by rw [hsq_r]; simp [rhombusNextNodes]; ring)
  have hnd0 : IsNondegPolygon rhombusInitialPolygon := isNondegPolygon_iff.mpr fun j ↦ by
    rw [← norm_ne_zero_iff, hnorm0 j]; norm_num
  have hnd1 : IsNondegPolygon rhombusNextPolygon := isNondegPolygon_iff.mpr fun j ↦ by
    rw [← norm_ne_zero_iff, hnorm1 j]
    exact div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)
  have hX0c : ∀ (i : Fin 2) (j : Fin 4),
      PeriodicH1.eval (rhombusInitialPolygon i).1 (meshNode 4 j.castSucc) =
        rhombusInitialNodes j i := fun i j ↦ by
    rw [rhombusInitialPolygon]
    simpa only [PeriodicH1Vec.eval_apply, PeriodicFemVec.toPeriodicH1Vec_apply] using
      congrArg (· i) (eval_toPeriodicH1Vec_periodicFemVecNodalEquiv_symm_castSucc
        (Nat.zero_lt_succ 3) rhombusInitialNodes j)
  have hX1c : ∀ (i : Fin 2) (j : Fin 4),
      PeriodicH1.eval (rhombusNextPolygon i).1 (meshNode 4 j.castSucc) =
        rhombusNextNodes j i := fun i j ↦ by
    rw [rhombusNextPolygon]
    simpa only [PeriodicH1Vec.eval_apply, PeriodicFemVec.toPeriodicH1Vec_apply] using
      congrArg (· i) (eval_toPeriodicH1Vec_periodicFemVecNodalEquiv_symm_castSucc
        (Nat.zero_lt_succ 3) rhombusNextNodes j)
  have hμc : ∀ j : Fin 4,
      PeriodicH1.eval rhombusStepCurvature.1 (meshNode 4 j.castSucc) = rhombusCurvatureNodes j :=
    fun j ↦ by rw [rhombusStepCurvature, eval_periodicFemNodalEquiv_symm_castSucc]
  have hne : rhombusNextPolygon ≠ rhombusInitialPolygon := fun heq ↦ by
    have h0 := congrArg (fun Y : PeriodicFemVec 4 ↦
      PeriodicH1.eval (Y 1).1 (meshNode 4 (0 : Fin 4).castSucc)) heq
    simp only [hX1c, hX0c, rhombusNextNodes, rhombusInitialNodes, Matrix.cons_val_one] at h0
    norm_num at h0
  have hZ_id : ∀ (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      surfaceEnergyLin (fun _ ↦ 1) (fun _ ↦ 0) θ v = v := fun θ v ↦ by
    rw [surfaceEnergyLin_def, surfaceEnergyMatrix_eq_decomp]; simp
  have hmid : ∀ (j : Fin 4) (i : Fin 2),
      midpointNormal rhombusInitialPolygon rhombusNextPolygon j i =
        -(1 / 10 : ℝ) *
          perpVec (edgeVec rhombusInitialPolygon j + edgeVec rhombusNextPolygon j) i :=
    fun j i ↦ by
      rw [midpointNormal_eq_neg_div_perpVec, hnorm0 j]; simp only [PiLp.smul_apply, smul_eq_mul]
      ring
  obtain ⟨hx00, hx01, hx02, hx03⟩ := eval_succ_fin4 (rhombusInitialPolygon 0).1
  obtain ⟨hy00, hy01, hy02, hy03⟩ := eval_succ_fin4 (rhombusInitialPolygon 1).1
  obtain ⟨hx10, hx11, hx12, hx13⟩ := eval_succ_fin4 (rhombusNextPolygon 0).1
  obtain ⟨hy10, hy11, hy12, hy13⟩ := eval_succ_fin4 (rhombusNextPolygon 1).1
  obtain ⟨hu0, hu1, hu2, hu3⟩ := eval_succ_fin4 rhombusStepCurvature.1
  have hstep : IsSPPFEMStep (fun _ ↦ 1) (fun _ ↦ 0) (24025 / 1904)
      rhombusInitialPolygon rhombusNextPolygon rhombusStepCurvature := by
    refine isSPPFEMStep_iff.mpr ⟨fun φ ↦ ?_, fun W ↦ ?_⟩
    · obtain ⟨hw0, hw1, hw2, hw3⟩ := eval_succ_fin4 φ.1
      rw [cellNormalNodalInner_smul_vec, cellNormalNodalInner_def, cellConstInner_eq_sum,
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [hnorm0, discreteDeriv_def, inner_fin2, hmid, perpVec_apply_zero, perpVec_apply_one,
        PiLp.add_apply, PiLp.sub_apply, edgeVec_apply, PeriodicFemVec.toPeriodicH1Vec_sub,
        PeriodicH1Vec.eval_sub, PeriodicH1Vec.eval_apply, PeriodicFemVec.toPeriodicH1Vec_apply,
        hw0, hw1, hw2, hw3, hx00, hx01, hx02, hx03, hy00, hy01, hy02, hy03,
        hx10, hx11, hx12, hx13, hy10, hy11, hy12, hy13, hu0, hu1, hu2, hu3,
        hX0c, hX1c, hμc, rhombusInitialNodes, rhombusNextNodes, rhombusCurvatureNodes,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · obtain ⟨hw00, hw01, hw02, hw03⟩ := eval_succ_fin4 (W 0).1
      obtain ⟨hw10, hw11, hw12, hw13⟩ := eval_succ_fin4 (W 1).1
      rw [nodalScalarCellVecInner_def, cellConstInnerVec_eq_sum, Fin.sum_univ_four,
        Fin.sum_univ_four]
      simp only [hnorm0, hZ_id, discreteDerivVec_def, inner_fin2, PiLp.smul_apply, smul_eq_mul,
        hmid, perpVec_apply_zero, perpVec_apply_one, PiLp.add_apply, edgeVec_apply,
        PeriodicH1Vec.eval_apply, PeriodicFemVec.toPeriodicH1Vec_apply,
        hw00, hw01, hw02, hw03, hw10, hw11, hw12, hw13,
        hx00, hx01, hx02, hx03, hy00, hy01, hy02, hy03,
        hx10, hx11, hx12, hx13, hy10, hy11, hy12, hy13, hu0, hu1, hu2, hu3,
        hX0c, hX1c, hμc, rhombusInitialNodes, rhombusNextNodes, rhombusCurvatureNodes,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have harea0 : discreteArea rhombusInitialPolygon = 24 := by
    rw [rhombusInitialPolygon, discreteArea_symm, Fin.sum_univ_four]
    simp only [rhombusInitialNodes, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have harea_eq : discreteArea rhombusNextPolygon = discreteArea rhombusInitialPolygon :=
    discreteArea_eq_of_isSPPFEMStep (by norm_num) hnd0 hstep
  have henergy_lt : discreteEnergy (fun _ ↦ 1) rhombusNextPolygon <
      discreteEnergy (fun _ ↦ 1) rhombusInitialPolygon := by
    rw [discreteEnergy_def, discreteEnergy_def, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [one_mul, hnorm0, hnorm1]
    have hsqrt_lt : Real.sqrt 9721 < 100 := by
      rw [show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hnd0, hnd1, hne, hstep, harea0, harea_eq, henergy_lt⟩

end Papers.arxiv_2501_16660
