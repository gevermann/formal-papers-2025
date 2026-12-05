module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyScaling
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.FluxDifferencing
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.EntropyFirstDerivatives
public import Papers.arxiv_2508_21427.EntropyHessian
public import Papers.arxiv_2508_21427.FluxAndEntropy

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `SSPRK(4,3)` Time Integration and Zhang–Shu Pressure Limiter

Continuation of Section 4.1 (`\label{sec:dg}`, `lines 777–781`) of Ferdinand Thein and Hendrik
Ranocha, *Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Kraaijevanger 4-stage, 3rd-order SSP Runge–Kutta (`lines 777–778`)**: `ssprk43Alpha`,
  `ssprk43Beta`, `ssprk43Tableau`, `ssprk43Tableau_isNodeConsistent`,
  `ssprk43Tableau_isExplicit`, `ssprk43Tableau_isOrderThree`, `IsRKOrderFour`,
  `ssprk43Tableau_orderFour_tree_eq`, `not_ssprk43Tableau_isOrderFour`,
  `ssprk43Tableau_isStageSolution`, `ssprk43Stages_four_eq_stageOut`, `ssprk43_strong_stability`,
  `ssprk43_strong_stability_on`, `convex_nodalAdmissibleSet`, `convexOn_discreteEntropy_math`,
  `ssprk43_discreteEntropy_stability`.
* **Concavity of pressure and Zhang–Shu positivity-preserving limiter (`line 779`)**:
  `concaveOn_consPressure`, `convexOn_neg_consPressure`, `zhangShuNodeParam`,
  `zhangShuNodeParam_eq_singleEntropyLimiterParam`, `zhangShuPressureLimiterParam`,
  `zhangShuPressureLimiterParam_mem_Icc`, `zhangShuPressureLimiterParam_le_node`,
  `weightedSum_entropyScalingPath`, `gllCellAvg`, `sum_gllCellWeight_eq_one`,
  `setAverage_entropyScalingPath_zhangShu`, `entropyScalingPath_zhangShu_mem`,
  `le_consPressure_entropyScalingPath_zhangShu`, `consPressure_pos_entropyScalingPath_zhangShu`,
  `consMargin`, `concaveOn_consMargin`, `consMarginNodeParam`,
  `zhangShuAdmissibilityLimiterParam`, `zhangShu_twoStage_admissible_and_pressure`.
* **Non-vacuity and sharpness witnesses**: `witness_2D_zhangShuLimiter`,
  `witness_and_sharpness_ssprk43_cfl`, `witness_sharpness_zhangShu_infeasible`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 4.1
  (`\label{sec:dg}`, lines 777–781):
  - `lines 777–778`: `ssprk43Alpha`, `ssprk43Beta`, `ssprk43Tableau`,
    `ssprk43Tableau_isOrderThree`, `not_ssprk43Tableau_isOrderFour`,
    `ssprk43_strong_stability`, `ssprk43_discreteEntropy_stability`.
  - `line 779`: `concaveOn_consPressure`, `zhangShuNodeParam`,
    `zhangShuNodeParam_eq_singleEntropyLimiterParam`, `zhangShuPressureLimiterParam`,
    `setAverage_entropyScalingPath_zhangShu`, `entropyScalingPath_zhangShu_mem`,
    `le_consPressure_entropyScalingPath_zhangShu`,
    `zhangShu_twoStage_admissible_and_pressure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology
open NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin

/-! ### 2. Kraaijevanger 4-Stage, 3rd-Order Explicit SSP Runge–Kutta (`SSPRK(4,3)`) -/

section KraaijevangerSSPRK43

/-- Shu–Osher convex-combination coefficients `α_{ik}` of Kraaijevanger's `SSPRK(4,3)` (`c = 2`).
-/
noncomputable def ssprk43Alpha : ℕ → ℕ → ℝ
  | 1, 0 => 1 | 2, 1 => 1 | 3, 0 => 2 / 3 | 3, 2 => 1 / 3 | 4, 3 => 1 | _, _ => 0

/-- Shu–Osher forward-Euler coefficients `β_{ik}` of Kraaijevanger's `SSPRK(4,3)` (`c = 2`). -/
noncomputable def ssprk43Beta : ℕ → ℕ → ℝ
  | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 / 6 | 4, 3 => 1 / 2 | _, _ => 0

/-- Butcher tableau `(A, b, c)` of Kraaijevanger's 4-stage, 3rd-order explicit SSP Runge–Kutta
method. -/
noncomputable def ssprk43Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 2 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2
    | 3, 0 => 1 / 6 | 3, 1 => 1 / 6 | 3, 2 => 1 / 6 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 6 | 2 => 1 / 6 | _ => 1 / 2
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 | _ => 1 / 2

theorem ssprk43Tableau_def :
    ssprk43Tableau =
      ⟨Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 2 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2
        | 3, 0 => 1 / 6 | 3, 1 => 1 / 6 | 3, 2 => 1 / 6 | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 6 | 2 => 1 / 6 | _ => 1 / 2,
        fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 | _ => 1 / 2⟩ := rfl

/-- Node consistency (`c_i = ∑_j a_{ij}`) of `ssprk43Tableau`. -/
theorem ssprk43Tableau_isNodeConsistent : ssprk43Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [ssprk43Tableau]

/-- Explicitness (`a_{ij} = 0` for `i ≤ j`) of `ssprk43Tableau`. -/
theorem ssprk43Tableau_isExplicit : ssprk43Tableau.IsExplicit := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ssprk43Tableau]

/-- Classical 3rd-order Butcher conditions (`IsOrderThree`) for `ssprk43Tableau`. -/
theorem ssprk43Tableau_isOrderThree : ssprk43Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]; norm_num [ssprk43Tableau]

/-- Classical 4th-order Butcher conditions for an `s`-stage tableau. -/
def IsRKOrderFour {s : ℕ} (T : ButcherTableau s) : Prop :=
  T.IsOrderThree ∧
    (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24

/-- Exact evaluation `∑_i ∑_j b_i c_i a_{ij} c_j = 5 / 48 ≠ 1 / 8` for `ssprk43Tableau`. -/
theorem ssprk43Tableau_orderFour_tree_eq :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ssprk43Tableau.weights i * ssprk43Tableau.nodes i *
        ssprk43Tableau.matrix i j * ssprk43Tableau.nodes j) = 5 / 48 := by
  simp only [Fin.sum_univ_four]; norm_num [ssprk43Tableau]

/-- Sharpness: `ssprk43Tableau` is strictly 3rd-order and violates `IsRKOrderFour`. -/
theorem not_ssprk43Tableau_isOrderFour : ¬ IsRKOrderFour ssprk43Tableau := by
  intro h4; have htree := h4.2.2.1
  rw [ssprk43Tableau_orderFour_tree_eq] at htree; norm_num at htree

section SSPRK43Stages

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma ssprk43_stage_one (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ 1 = u₀ + (Δt / 2) • L u₀ := by
  rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one]
  simp [ssprk43Alpha, ssprk43Beta, div_eq_mul_inv]

private lemma ssprk43_stage_two (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ 2 = u₀ + (Δt / 2) • L u₀ +
      (Δt / 2) • L (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ 1) := by
  rw [shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  nth_rw 1 [ssprk43_stage_one]; simp [ssprk43Alpha, ssprk43Beta, div_eq_mul_inv]

private lemma ssprk43_stage_three (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ 3 = u₀ + (Δt / 6) • L u₀ +
      (Δt / 6) • L (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ 1) +
      (Δt / 6) • L (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ 2) := by
  rw [shuOsherStages_succ (i := 2), Fin.sum_univ_three]
  nth_rw 1 [ssprk43_stage_two]; simp [ssprk43Alpha, ssprk43Beta, div_eq_mul_inv]; module

private lemma ssprk43Tableau_matrix_eval (i j : Fin 4) :
    ssprk43Tableau.matrix i j =
      if i.1 = 1 ∧ j.1 = 0 then 1 / 2
      else if i.1 = 2 ∧ (j.1 = 0 ∨ j.1 = 1) then 1 / 2
      else if i.1 = 3 ∧ (j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) then 1 / 6 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma ssprk43Tableau_weights_eval (i : Fin 4) :
    ssprk43Tableau.weights i = if i.1 = 3 then 1 / 2 else 1 / 6 := by
  fin_cases i <;> rfl

/-- The first four Shu–Osher stages satisfy the Butcher stage equation of `ssprk43Tableau`. -/
theorem ssprk43Tableau_isStageSolution (L : V → V) (Δt : ℝ) (u₀ : V) :
    ssprk43Tableau.IsStageSolution L Δt u₀
      (fun i : Fin 4 ↦ shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ i) := by
  rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_four]
  simp_rw [ssprk43Tableau_matrix_eval]
  fin_cases i
  · simp [shuOsherStages_zero]
  · rw [show ((1 : Fin 4) : ℕ) = 1 from rfl, ssprk43_stage_one]; norm_num [Fin.isValue]; module
  · rw [show ((2 : Fin 4) : ℕ) = 2 from rfl, ssprk43_stage_two]; norm_num [Fin.isValue]; module
  · rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, ssprk43_stage_three]; norm_num [Fin.isValue]; module

/-- The 4th Shu–Osher stage `u^{(4)}` coincides with the Butcher readout of `ssprk43Tableau`. -/
theorem ssprk43Stages_four_eq_stageOut (L : V → V) (Δt : ℝ) (u₀ : V) :
    shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ 4 =
      ssprk43Tableau.stageOut L Δt u₀
        (fun i : Fin 4 ↦ shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ i) := by
  rw [shuOsherStages_succ (i := 3), Fin.sum_univ_four, ButcherTableau.stageOut_apply,
    Fin.sum_univ_four]
  simp_rw [ssprk43Tableau_weights_eval]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, ssprk43_stage_three]
  norm_num [Fin.isValue, ssprk43Alpha, ssprk43Beta]; module

private lemma ssprk43_coeff_props (i k : ℕ) :
    0 ≤ ssprk43Alpha i k ∧ 0 ≤ ssprk43Beta i k ∧ 2 * ssprk43Beta i k ≤ ssprk43Alpha i k := by
  match i, k with
  | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 | 4, 0 | 4, 1 | 4, 2 | 4, 3 =>
    norm_num [ssprk43Alpha, ssprk43Beta]
  | 0, _ | 1, _ + 1 | 2, _ + 2 | 3, _ + 3 | 4, _ + 4 | _ + 5, _ =>
    simp [ssprk43Alpha, ssprk43Beta]

private lemma ssprk43Alpha_sum_eq_one {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    (∑ k : Fin i, ssprk43Alpha i k) = 1 := by
  interval_cases i <;>
    simp [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four, ssprk43Alpha]; norm_num

private lemma ssprk43_cfl {τ_FE Δt : ℝ} (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ 2 * τ_FE)
    (i k : ℕ) : Δt * ssprk43Beta i k ≤ τ_FE * ssprk43Alpha i k := by
  have hτ : 0 ≤ τ_FE := by linarith
  calc Δt * ssprk43Beta i k ≤ (2 * τ_FE) * ssprk43Beta i k :=
        mul_le_mul_of_nonneg_right hΔt_le (ssprk43_coeff_props i k).2.1
    _ = τ_FE * (2 * ssprk43Beta i k) := by ring
    _ ≤ τ_FE * ssprk43Alpha i k := mul_le_mul_of_nonneg_left (ssprk43_coeff_props i k).2.2 hτ

/-- **Kraaijevanger `SSPRK(4,3)` Strong Stability** (`c_SSP = 2`) via `gottlieb_shu_osher_ssp`. -/
theorem ssprk43_strong_stability {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u₀ : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ 2 * τ_FE) :
    (∀ i ≤ 4, J (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ i) ≤ J u₀) ∧
      J (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ 4) ≤ J u₀ := by
  have hall := gottlieb_shu_osher_ssp u₀ hJ hFE
    (fun i _ _ k ↦ (ssprk43_coeff_props i k).1)
    (fun _ hi1 hi4 ↦ ssprk43Alpha_sum_eq_one hi1 hi4)
    (fun i _ _ k ↦ (ssprk43_coeff_props i k).2.1) hΔt_nonneg
    (fun i _ _ k ↦ ssprk43_cfl hΔt_nonneg hΔt_le i k)
  exact ⟨hall, hall 4 le_rfl⟩

/-- **Convex-invariant-region Strong Stability of `SSPRK(4,3)`** (`c_SSP = 2`). -/
theorem ssprk43_strong_stability_on {C : Set V} {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} {u₀ : V}
    (hC : Convex ℝ C) (hJ : ConvexOn ℝ C J) (hu₀ : u₀ ∈ C)
    (hFE_mem : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u ∈ C, forwardEulerStep L τ u ∈ C)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u ∈ C, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ 2 * τ_FE) :
    ∀ i ≤ 4, shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ i ∈ C ∧
      J (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ i) ≤ J u₀ := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [shuOsherStages_zero]; exact ⟨hu₀, le_rfl⟩
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      let τ : Fin (m + 1) → ℝ := fun k ↦
        if ssprk43Alpha (m + 1) k = 0 then 0
        else Δt * ssprk43Beta (m + 1) k / ssprk43Alpha (m + 1) k
      have hterm : ∀ k : Fin (m + 1),
          ssprk43Alpha (m + 1) k • shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ k +
              (Δt * ssprk43Beta (m + 1) k) •
                L (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ k) =
            ssprk43Alpha (m + 1) k •
              forwardEulerStep L (τ k) (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ k) :=
        fun k ↦ by
          by_cases hα0 : ssprk43Alpha (m + 1) k = 0
          · have hΔβ0 : Δt * ssprk43Beta (m + 1) k = 0 := le_antisymm
              (by simpa [hα0] using ssprk43_cfl hΔt_nonneg hΔt_le (m + 1) k)
              (mul_nonneg hΔt_nonneg (ssprk43_coeff_props (m + 1) k).2.1)
            simp [τ, hα0, hΔβ0]
          · simp only [τ, hα0, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
            rw [mul_div_cancel₀ _ hα0]
      let v : Fin (m + 1) → V :=
        fun k ↦ forwardEulerStep L (τ k) (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ k)
      have hstage_eq : shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ (m + 1) =
          ∑ k : Fin (m + 1), ssprk43Alpha (m + 1) k • v k :=
        (shuOsherStages_succ _ _ L Δt u₀ m).trans (Finset.sum_congr rfl fun k _ ↦ hterm k)
      have hτ_mem : ∀ k : Fin (m + 1), τ k ∈ Set.Icc 0 τ_FE := fun k ↦ by
        by_cases hα0 : ssprk43Alpha (m + 1) k = 0
        · simp [τ, hα0]; linarith
        · have hα_pos : 0 < ssprk43Alpha (m + 1) k :=
            lt_of_le_of_ne (ssprk43_coeff_props (m + 1) k).1 (Ne.symm hα0)
          simp only [τ, hα0, ↓reduceIte, Set.mem_Icc]
          exact ⟨div_nonneg (mul_nonneg hΔt_nonneg (ssprk43_coeff_props (m + 1) k).2.1)
            hα_pos.le, (div_le_iff₀ hα_pos).mpr (ssprk43_cfl hΔt_nonneg hΔt_le (m + 1) k)⟩
      have hv_mem : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), v k ∈ C := fun k _ ↦
        hFE_mem (τ k) (hτ_mem k) _
          (ih k k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi))).1
      have hα_sum := ssprk43Alpha_sum_eq_one hm1 hi
      refine ⟨hstage_eq ▸ hC.sum_mem (fun k _ ↦ (ssprk43_coeff_props (m + 1) k).1) hα_sum hv_mem,
        ?_⟩
      have hjensen := hJ.map_sum_le (t := Finset.univ)
        (w := fun k : Fin (m + 1) ↦ ssprk43Alpha (m + 1) k) (p := v)
        (fun k _ ↦ (ssprk43_coeff_props (m + 1) k).1) hα_sum hv_mem
      have hsum_le : (∑ k : Fin (m + 1), ssprk43Alpha (m + 1) k • J (v k)) ≤
          ∑ k : Fin (m + 1), ssprk43Alpha (m + 1) k • J u₀ := Finset.sum_le_sum fun k _ ↦ by
        simp only [smul_eq_mul]
        have hk_ih := ih k k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi))
        exact mul_le_mul_of_nonneg_left
          ((hFE (τ k) (hτ_mem k) _ hk_ih.1).trans hk_ih.2) (ssprk43_coeff_props (m + 1) k).1
      rw [hstage_eq]; refine hjensen.trans (hsum_le.trans_eq ?_)
      simp_rw [smul_eq_mul, ← Finset.sum_mul, hα_sum, one_mul]

end SSPRK43Stages

/-- Admissible nodal state set `{u | ∀ i, u i ∈ consAdmissibleSet d}` is convex. -/
theorem convex_nodalAdmissibleSet (d N : ℕ) :
    Convex ℝ {u : Fin N → Fin (d + 1) → ℝ | ∀ i, u i ∈ consAdmissibleSet d} :=
  fun _ hu _ hv _ _ ha hb hab i ↦ convex_consAdmissibleSet d (hu i) (hv i) ha hb hab

/-- Convexity of `discreteEntropy p mathEntropy` on the admissible nodal set (`0 ≤ p i`). -/
theorem convexOn_discreteEntropy_math {d N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ConvexOn ℝ {u : Fin N → Fin (d + 1) → ℝ | ∀ i, u i ∈ consAdmissibleSet d}
      (discreteEntropy p mathEntropy) := by
  refine ⟨convex_nodalAdmissibleSet d N, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [discreteEntropy_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hconv := (strictConvexOn_mathEntropy (d := d)).convexOn.2 (hu i) (hv i) ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconv ⊢; nlinarith [hp i]

/-- **`SSPRK(4,3)` discrete entropy stability and admissibility preservation** (`0 ≤ Δt ≤ 2*τ_FE`).
-/
theorem ssprk43_discreteEntropy_stability {d P : ℕ} (hP : 1 ≤ P)
    {L : (Fin (P + 1) → Fin (d + 1) → ℝ) → Fin (P + 1) → Fin (d + 1) → ℝ}
    {τ_FE Δt : ℝ} {u₀ : Fin (P + 1) → Fin (d + 1) → ℝ}
    (hu₀ : ∀ j, u₀ j ∈ consAdmissibleSet d)
    (hFE_mem : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : Fin (P + 1) → Fin (d + 1) → ℝ,
      (∀ j, u j ∈ consAdmissibleSet d) → ∀ j, forwardEulerStep L τ u j ∈ consAdmissibleSet d)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : Fin (P + 1) → Fin (d + 1) → ℝ,
      (∀ j, u j ∈ consAdmissibleSet d) →
      discreteEntropy (gllRefWeights P) mathEntropy (forwardEulerStep L τ u) ≤
        discreteEntropy (gllRefWeights P) mathEntropy u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ 2 * τ_FE) :
    ∀ i ≤ 4, (∀ j, shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ i j ∈ consAdmissibleSet d) ∧
      discreteEntropy (gllRefWeights P) mathEntropy
        (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ i) ≤
          discreteEntropy (gllRefWeights P) mathEntropy u₀ ∧
      discreteEntropy (gllRefWeights P) physEntropy u₀ ≤
        discreteEntropy (gllRefWeights P) physEntropy
          (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ i) := by
  intro i hi
  have hres := ssprk43_strong_stability_on (convex_nodalAdmissibleSet d (P + 1))
    (convexOn_discreteEntropy_math (fun j ↦ (gllRefWeights_pos hP j).le))
    hu₀ hFE_mem hFE hΔt_nonneg hΔt_le i hi
  have hphys : discreteEntropy (gllRefWeights P) physEntropy u₀ ≤
      discreteEntropy (gllRefWeights P) physEntropy
        (shuOsherStages ssprk43Alpha ssprk43Beta L Δt u₀ i) := by
    have hneg : ∀ u : Fin (P + 1) → Fin (d + 1) → ℝ,
        discreteEntropy (gllRefWeights P) physEntropy u =
          -discreteEntropy (gllRefWeights P) mathEntropy u := fun u ↦ by
      simp [discreteEntropy_def, mathEntropy_apply, Finset.sum_neg_distrib]
    rw [hneg, hneg]; linarith [hres.2]
  exact ⟨hres.1, hres.2, hphys⟩

end KraaijevangerSSPRK43

/-! ### 3. Concavity of Conservative Pressure and Zhang–Shu Positivity-Preserving Limiter -/

section ZhangShuLimiter

open MeasureTheory

private lemma sqrt_discriminant_concave_comb {A₁ r₁ A₂ r₂ a b : ℝ} (hA₁ : r₁ < A₁) (hA₂ : r₂ < A₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.sqrt (4 * A₁ ^ 2 - 3 * r₁ ^ 2) + b * Real.sqrt (4 * A₂ ^ 2 - 3 * r₂ ^ 2) ≤
      Real.sqrt (4 * (a * A₁ + b * A₂) ^ 2 - 3 * (a * r₁ + b * r₂) ^ 2) := by
  have hD₁ : 0 ≤ 4 * A₁ ^ 2 - 3 * r₁ ^ 2 := by nlinarith
  have hD₂ : 0 ≤ 4 * A₂ ^ 2 - 3 * r₂ ^ 2 := by nlinarith
  have hcs : Real.sqrt (4 * A₁ ^ 2 - 3 * r₁ ^ 2) * Real.sqrt (4 * A₂ ^ 2 - 3 * r₂ ^ 2) ≤
      4 * A₁ * A₂ - 3 * r₁ * r₂ := by
    refine Real.sqrt_mul hD₁ _ ▸ Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩
    nlinarith [sq_nonneg (A₁ * r₂ - A₂ * r₁)]
  refine Real.le_sqrt_of_sq_le ?_
  calc (a * Real.sqrt (4 * A₁ ^ 2 - 3 * r₁ ^ 2) + b * Real.sqrt (4 * A₂ ^ 2 - 3 * r₂ ^ 2)) ^ 2
      = a ^ 2 * (Real.sqrt (4 * A₁ ^ 2 - 3 * r₁ ^ 2)) ^ 2 +
          b ^ 2 * (Real.sqrt (4 * A₂ ^ 2 - 3 * r₂ ^ 2)) ^ 2 +
          2 * a * b * (Real.sqrt (4 * A₁ ^ 2 - 3 * r₁ ^ 2) *
            Real.sqrt (4 * A₂ ^ 2 - 3 * r₂ ^ 2)) := by ring
    _ ≤ a ^ 2 * (4 * A₁ ^ 2 - 3 * r₁ ^ 2) + b ^ 2 * (4 * A₂ ^ 2 - 3 * r₂ ^ 2) +
          2 * a * b * (4 * A₁ * A₂ - 3 * r₁ * r₂) := by
        rw [Real.sq_sqrt hD₁, Real.sq_sqrt hD₂]; gcongr
    _ = 4 * (a * A₁ + b * A₂) ^ 2 - 3 * (a * r₁ + b * r₂) ^ 2 := by ring

/-- **Concavity of the conservative pressure** `consPressure` on `consAdmissibleSet d`. -/
theorem concaveOn_consPressure {d : ℕ} :
    ConcaveOn ℝ (consAdmissibleSet d) (consPressure (d := d)) := by
  refine ⟨convex_consAdmissibleSet d, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  have hE₁ := (mem_consAdmissibleSet.mp hw₁)
  have hE₂ := (mem_consAdmissibleSet.mp hw₂)
  have hE_lin : energyComp (a • w₁ + b • w₂) = a * energyComp w₁ + b * energyComp w₂ := by
    simp [energyComp_apply]
  have hm_lin : momentumVec (a • w₁ + b • w₂) = a • momentumVec w₁ + b • momentumVec w₂ := by
    ext j; simp [momentumVec_apply]
  have hm_le : ‖momentumVec (a • w₁ + b • w₂)‖ ≤
      a * ‖momentumVec w₁‖ + b * ‖momentumVec w₂‖ := by
    rw [hm_lin]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hdisc_le :
      4 * (a * energyComp w₁ + b * energyComp w₂) ^ 2 -
          3 * (a * ‖momentumVec w₁‖ + b * ‖momentumVec w₂‖) ^ 2 ≤
        consDiscriminant (a • w₁ + b • w₂) := by
    rw [consDiscriminant_apply, hE_lin]
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (momentumVec (a • w₁ + b • w₂)), hm_le]) hm_le]
  have hsqrt := (sqrt_discriminant_concave_comb hE₁ hE₂ (norm_nonneg _) (norm_nonneg _) ha hb).trans
    (Real.sqrt_le_sqrt hdisc_le)
  rw [← consDiscriminant_apply, ← consDiscriminant_apply] at hsqrt
  rw [smul_eq_mul, smul_eq_mul, consPressure_apply, consPressure_apply, consPressure_apply,
    hE_lin]
  linarith

/-- **Convexity of negative conservative pressure** `fun w ↦ -consPressure w` on
`consAdmissibleSet d`. -/
theorem convexOn_neg_consPressure {d : ℕ} :
    ConvexOn ℝ (consAdmissibleSet d) (fun w ↦ -consPressure w) :=
  neg_convexOn_iff.mpr (concaveOn_consPressure (d := d))

/-- Pointwise Zhang–Shu linear scaling parameter at node state `wNode` around admissible cell
average `wBar` for target pressure lower bound `pMin` (`line 779`). -/
noncomputable def zhangShuNodeParam {d : ℕ} (wBar wNode : Fin (d + 1) → ℝ) (pMin : ℝ) : ℝ :=
  have := Classical.propDecidable (pMin ≤ consPressure wNode)
  if pMin ≤ consPressure wNode then 1
  else (consPressure wBar - pMin) / (consPressure wBar - consPressure wNode)

theorem zhangShuNodeParam_def {d : ℕ} (wBar wNode : Fin (d + 1) → ℝ) (pMin : ℝ) :
    zhangShuNodeParam wBar wNode pMin =
      have := Classical.propDecidable (pMin ≤ consPressure wNode)
      if pMin ≤ consPressure wNode then 1
      else (consPressure wBar - pMin) / (consPressure wBar - consPressure wNode) := rfl

private lemma setAverage_count_singleton {ι E : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (i : ι) (f : ι → E) :
    (⨍ x in ({i} : Set ι), f x ∂Measure.count) = f i := by
  rw [setAverage_eq, Measure.restrict_singleton, measureReal_def,
    Measure.count_apply (MeasurableSet.singleton i), Set.encard_singleton]
  simp [integral_dirac]

/-- Exact identification of `zhangShuNodeParam` with `EntropyScaling.singleEntropyLimiterParam`
on the singleton `{i}` under counting measure for `η w = -consPressure w` with budget `-pMin`. -/
theorem zhangShuNodeParam_eq_singleEntropyLimiterParam {d : ℕ} {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (wBar : Fin (d + 1) → ℝ) (q : ι → Fin (d + 1) → ℝ) (pMin : ℝ) (i : ι) :
    zhangShuNodeParam wBar (q i) pMin =
      singleEntropyLimiterParam Measure.count ({i} : Set ι) (fun w ↦ -consPressure w) wBar q
        (-pMin) := by
  have hprof : entropyScalingProfile Measure.count ({i} : Set ι) (fun w ↦ -consPressure w)
      wBar q 1 = -consPressure (q i) := by
    rw [entropyScalingProfile_one, setAverage_count_singleton]
  rw [zhangShuNodeParam_def, singleEntropyLimiterParam_def, hprof]
  simp only [neg_le_neg_iff]
  split_ifs with h
  · rfl
  · field_simp; ring

/-- Cell-wide **Zhang–Shu positivity-preserving pressure limiter parameter** (`line 779`). -/
noncomputable def zhangShuPressureLimiterParam {d : ℕ} {ι : Type*}
    (wBar : Fin (d + 1) → ℝ) (q : ι → Fin (d + 1) → ℝ) (pMin : ℝ) : ℝ :=
  have := Classical.propDecidable (Nonempty ι)
  if Nonempty ι then ⨅ i : ι, zhangShuNodeParam wBar (q i) pMin else 1

theorem zhangShuPressureLimiterParam_def {d : ℕ} {ι : Type*}
    (wBar : Fin (d + 1) → ℝ) (q : ι → Fin (d + 1) → ℝ) (pMin : ℝ) :
    zhangShuPressureLimiterParam wBar q pMin =
      have := Classical.propDecidable (Nonempty ι)
      if Nonempty ι then ⨅ i : ι, zhangShuNodeParam wBar (q i) pMin else 1 := rfl

private lemma zhangShuNodeParam_mem_Icc {d : ℕ} {wBar wNode : Fin (d + 1) → ℝ} {pMin : ℝ}
    (hpMin : pMin ≤ consPressure wBar) :
    zhangShuNodeParam wBar wNode pMin ∈ Set.Icc (0 : ℝ) 1 := by
  rw [zhangShuNodeParam_def]
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h
    have hden : 0 < consPressure wBar - consPressure wNode := by linarith
    exact ⟨div_nonneg (sub_nonneg.mpr hpMin) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Under `pMin ≤ consPressure wBar`, `zhangShuPressureLimiterParam` lies in `[0, 1]`. -/
theorem zhangShuPressureLimiterParam_mem_Icc {d : ℕ} {ι : Type*}
    {wBar : Fin (d + 1) → ℝ} {q : ι → Fin (d + 1) → ℝ} {pMin : ℝ}
    (hpMin : pMin ≤ consPressure wBar) :
    zhangShuPressureLimiterParam wBar q pMin ∈ Set.Icc (0 : ℝ) 1 := by
  rw [zhangShuPressureLimiterParam_def]
  split_ifs with hι
  · obtain ⟨i₀⟩ := hι
    refine ⟨@le_ciInf _ _ _ ⟨i₀⟩ _ _ fun i ↦ (zhangShuNodeParam_mem_Icc hpMin).1, ?_⟩
    exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun i ↦ (zhangShuNodeParam_mem_Icc hpMin).1⟩
      i₀).trans (zhangShuNodeParam_mem_Icc hpMin).2
  · exact ⟨zero_le_one, le_rfl⟩

/-- At every node `i : ι`, `zhangShuPressureLimiterParam ≤ zhangShuNodeParam wBar (q i) pMin`. -/
theorem zhangShuPressureLimiterParam_le_node {d : ℕ} {ι : Type*}
    {wBar : Fin (d + 1) → ℝ} {q : ι → Fin (d + 1) → ℝ} {pMin : ℝ}
    (hpMin : pMin ≤ consPressure wBar) (i : ι) :
    zhangShuPressureLimiterParam wBar q pMin ≤ zhangShuNodeParam wBar (q i) pMin := by
  rw [zhangShuPressureLimiterParam_def]
  split_ifs with hι
  · exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ (zhangShuNodeParam_mem_Icc hpMin).1⟩ i
  · exact absurd ⟨i⟩ hι

/-- **(a) Discrete weighted cell-average preservation** along `entropyScalingPath`. -/
theorem weightedSum_entropyScalingPath {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    {ω : ι → ℝ} (hω : ∑ i : ι, ω i = 1) (q : ι → E) (θ : ℝ) :
    ∑ i : ι, ω i • entropyScalingPath (∑ j : ι, ω j • q j) q θ i = ∑ j : ι, ω j • q j := by
  set wBar := ∑ j : ι, ω j • q j
  simp_rw [entropyScalingPath_eq_convex_comb, smul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : ι, ω i • (1 - θ) • wBar) = (1 - θ) • wBar := by
    simp_rw [smul_smul, ← Finset.sum_smul, ← Finset.sum_mul, hω, one_mul]
  have h2 : (∑ i : ι, ω i • θ • q i) = θ • wBar := by
    dsimp only [wBar]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul, mul_comm]
  rw [h1, h2, ← add_smul, sub_add_cancel, one_smul]

/-- Normalized GLL tensor-product cell average `(2 ^ d : ℝ)⁻¹ • ∑ idx, tensorWeight ω idx • q idx`.
-/
noncomputable def gllCellAvg {d P : ℕ} (q : (Fin d → Fin (P + 1)) → Fin (d + 1) → ℝ) :
    Fin (d + 1) → ℝ :=
  (2 ^ d : ℝ)⁻¹ • ∑ idx : Fin d → Fin (P + 1), tensorWeight (gllRefWeights P) idx • q idx

/-- Normalized GLL tensor-product quadrature weights sum to `1` (`1 ≤ P`). -/
theorem sum_gllCellWeight_eq_one (d : ℕ) {P : ℕ} (hP : 1 ≤ P) :
    ∑ idx : Fin d → Fin (P + 1), (2 ^ d : ℝ)⁻¹ * tensorWeight (gllRefWeights P) idx = 1 := by
  rw [← Finset.mul_sum, sum_tensorWeight, sum_gllRefWeights hP, inv_mul_cancel₀ (by positivity)]

/-- **(a') Measure-theoretic cell-average preservation** for the Zhang–Shu scaling path via
`EntropyScaling.setAverage_entropyScalingPath`. -/
theorem setAverage_entropyScalingPath_zhangShu {d : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K : Set X} {q : X → Fin (d + 1) → ℝ} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    (hq : IntegrableOn q K μ) (pMin : ℝ) :
    ⨍ x in K, entropyScalingPath (⨍ y in K, q y ∂μ) q
        (zhangShuPressureLimiterParam (⨍ y in K, q y ∂μ) q pMin) x ∂μ =
      ⨍ y in K, q y ∂μ :=
  setAverage_entropyScalingPath hK0 hKtop hq _

/-- **(b) Admissibility preservation**: under `wBar ∈ consAdmissibleSet d`,
`∀ i, q i ∈ consAdmissibleSet d`, and `pMin ≤ consPressure wBar`, every Zhang–Shu limited node
lies in `consAdmissibleSet d`. -/
theorem entropyScalingPath_zhangShu_mem {d : ℕ} {ι : Type*}
    {wBar : Fin (d + 1) → ℝ} {q : ι → Fin (d + 1) → ℝ} {pMin : ℝ}
    (hwBar : wBar ∈ consAdmissibleSet d) (hq : ∀ i, q i ∈ consAdmissibleSet d)
    (hpMin : pMin ≤ consPressure wBar) (i : ι) :
    entropyScalingPath wBar q (zhangShuPressureLimiterParam wBar q pMin) i ∈
      consAdmissibleSet d :=
  entropyScalingPath_mem (convex_consAdmissibleSet d) hwBar (hq i)
    (zhangShuPressureLimiterParam_mem_Icc hpMin)

/-- **(c) Pointwise pressure lower bound**: under `wBar ∈ consAdmissibleSet d`,
`∀ i, q i ∈ consAdmissibleSet d`, and `pMin ≤ consPressure wBar`, every Zhang–Shu limited node
satisfies `pMin ≤ consPressure (limited i)`. -/
theorem le_consPressure_entropyScalingPath_zhangShu {d : ℕ} {ι : Type*}
    {wBar : Fin (d + 1) → ℝ} {q : ι → Fin (d + 1) → ℝ} {pMin : ℝ}
    (hwBar : wBar ∈ consAdmissibleSet d) (hq : ∀ i, q i ∈ consAdmissibleSet d)
    (hpMin : pMin ≤ consPressure wBar) (i : ι) :
    pMin ≤ consPressure
      (entropyScalingPath wBar q (zhangShuPressureLimiterParam wBar q pMin) i) := by
  let θ := zhangShuPressureLimiterParam wBar q pMin
  have hθ_mem := zhangShuPressureLimiterParam_mem_Icc (q := q) hpMin
  have hθ_le := zhangShuPressureLimiterParam_le_node (q := q) hpMin i
  have hconc := concaveOn_consPressure.2 hwBar (hq i) (sub_nonneg.mpr hθ_mem.2) hθ_mem.1
    (sub_add_cancel 1 θ)
  rw [← entropyScalingPath_eq_convex_comb wBar q θ i] at hconc
  refine le_trans ?_ hconc
  simp only [smul_eq_mul]
  rw [zhangShuNodeParam_def] at hθ_le
  split_ifs at hθ_le with h
  · have h1 : (1 - θ) * pMin ≤ (1 - θ) * consPressure wBar :=
      mul_le_mul_of_nonneg_left hpMin (sub_nonneg.mpr hθ_mem.2)
    have h2 : θ * pMin ≤ θ * consPressure (q i) := mul_le_mul_of_nonneg_left h hθ_mem.1
    linarith
  · push Not at h
    have hden : 0 < consPressure wBar - consPressure (q i) := by linarith
    have hmul : θ * (consPressure wBar - consPressure (q i)) ≤ consPressure wBar - pMin :=
      (le_div_iff₀ hden).mp hθ_le
    linarith

/-- Strict pressure positivity `0 < consPressure (limited i)` when `0 < pMin ≤ consPressure wBar`.
-/
theorem consPressure_pos_entropyScalingPath_zhangShu {d : ℕ} {ι : Type*}
    {wBar : Fin (d + 1) → ℝ} {q : ι → Fin (d + 1) → ℝ} {pMin : ℝ}
    (hwBar : wBar ∈ consAdmissibleSet d) (hq : ∀ i, q i ∈ consAdmissibleSet d)
    (hpMin_pos : 0 < pMin) (hpMin : pMin ≤ consPressure wBar) (i : ι) :
    0 < consPressure (entropyScalingPath wBar q (zhangShuPressureLimiterParam wBar q pMin) i) :=
  hpMin_pos.trans_le (le_consPressure_entropyScalingPath_zhangShu hwBar hq hpMin i)

/-- Admissibility margin `E - ‖m‖`: positive iff `w ∈ consAdmissibleSet d`. -/
noncomputable def consMargin {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  energyComp w - ‖momentumVec w‖

theorem consMargin_pos_iff {d : ℕ} (w : Fin (d + 1) → ℝ) :
    0 < consMargin w ↔ w ∈ consAdmissibleSet d := by
  rw [consMargin, sub_pos, mem_consAdmissibleSet]

/-- Concavity of `consMargin` on all of `Fin (d + 1) → ℝ`. -/
theorem concaveOn_consMargin {d : ℕ} : ConcaveOn ℝ Set.univ (consMargin (d := d)) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb _ ↦ ?_⟩
  have hE : energyComp (a • w₁ + b • w₂) = a * energyComp w₁ + b * energyComp w₂ := by
    simp [energyComp_apply]
  have hm : momentumVec (a • w₁ + b • w₂) = a • momentumVec w₁ + b • momentumVec w₂ := by
    ext j; simp [momentumVec_apply]
  have htri : ‖momentumVec (a • w₁ + b • w₂)‖ ≤ a * ‖momentumVec w₁‖ + b * ‖momentumVec w₂‖ := by
    rw [hm]; exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  simp only [consMargin, smul_eq_mul]; linarith

/-- Pointwise Stage-1 Zhang–Shu admissibility scaling parameter at `wNode` around `wBar` for
margin threshold `ε`. -/
noncomputable def consMarginNodeParam {d : ℕ} (wBar wNode : Fin (d + 1) → ℝ) (ε : ℝ) : ℝ :=
  have := Classical.propDecidable (ε ≤ consMargin wNode)
  if ε ≤ consMargin wNode then 1 else (consMargin wBar - ε) / (consMargin wBar - consMargin wNode)

private lemma consMarginNodeParam_mem_Icc {d : ℕ} {wBar wNode : Fin (d + 1) → ℝ} {ε : ℝ}
    (hε : ε ≤ consMargin wBar) : consMarginNodeParam wBar wNode ε ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [consMarginNodeParam]; split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h
    have hden : 0 < consMargin wBar - consMargin wNode := by linarith
    exact ⟨div_nonneg (sub_nonneg.mpr hε) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Stage-1 Zhang–Shu admissibility limiter parameter enforcing `ε ≤ consMargin` for arbitrary
(possibly inadmissible) nodal states `q : ι → Fin (d + 1) → ℝ` (`0 < ε ≤ consMargin wBar`). -/
noncomputable def zhangShuAdmissibilityLimiterParam {d : ℕ} {ι : Type*}
    (wBar : Fin (d + 1) → ℝ) (q : ι → Fin (d + 1) → ℝ) (ε : ℝ) : ℝ :=
  have := Classical.propDecidable (Nonempty ι)
  if Nonempty ι then ⨅ i : ι, consMarginNodeParam wBar (q i) ε else 1

/-- Two-stage Zhang–Shu limiting brings arbitrary nodal states `q` strictly into
`consAdmissibleSet d` and then enforces `pMin ≤ consPressure`, equivalent to a single scaling
`θ₁ * θ₂ ∈ [0, 1]` around `wBar`. -/
theorem zhangShu_twoStage_admissible_and_pressure {d : ℕ} {ι : Type*}
    {wBar : Fin (d + 1) → ℝ} (q : ι → Fin (d + 1) → ℝ) {ε pMin : ℝ}
    (hwBar : wBar ∈ consAdmissibleSet d) (hε_pos : 0 < ε) (hε : ε ≤ consMargin wBar)
    (hpMin : pMin ≤ consPressure wBar) (i : ι) :
    let θ₁ := zhangShuAdmissibilityLimiterParam wBar q ε
    let q₁ := entropyScalingPath wBar q θ₁
    let θ₂ := zhangShuPressureLimiterParam wBar q₁ pMin
    (θ₁ * θ₂) ∈ Set.Icc (0 : ℝ) 1 ∧
      entropyScalingPath wBar q (θ₁ * θ₂) i ∈ consAdmissibleSet d ∧
      pMin ≤ consPressure (entropyScalingPath wBar q (θ₁ * θ₂) i) := by
  intro θ₁ q₁ θ₂
  have hθ₁_mem : θ₁ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [θ₁, zhangShuAdmissibilityLimiterParam]; split_ifs with hι
    · obtain ⟨i₀⟩ := hι
      exact ⟨@le_ciInf _ _ _ ⟨i₀⟩ _ _ fun _ ↦ (consMarginNodeParam_mem_Icc hε).1,
        (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ (consMarginNodeParam_mem_Icc hε).1⟩
          i₀).trans (consMarginNodeParam_mem_Icc hε).2⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hq₁_adm : ∀ j : ι, q₁ j ∈ consAdmissibleSet d := fun j ↦ by
    rw [← consMargin_pos_iff]; refine hε_pos.trans_le ?_
    have hθ₁_le : θ₁ ≤ consMarginNodeParam wBar (q j) ε := by
      dsimp only [θ₁, zhangShuAdmissibilityLimiterParam]; split_ifs with hι
      · exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ (consMarginNodeParam_mem_Icc hε).1⟩ j
      · exact absurd ⟨j⟩ hι
    have hconc := concaveOn_consMargin.2 (Set.mem_univ wBar) (Set.mem_univ (q j))
      (sub_nonneg.mpr hθ₁_mem.2) hθ₁_mem.1 (sub_add_cancel 1 θ₁)
    rw [← entropyScalingPath_eq_convex_comb wBar q θ₁ j] at hconc
    refine le_trans ?_ hconc; simp only [smul_eq_mul]; dsimp only [consMarginNodeParam] at hθ₁_le
    split_ifs at hθ₁_le with h
    · nlinarith [mul_le_mul_of_nonneg_left hε (sub_nonneg.mpr hθ₁_mem.2),
        mul_le_mul_of_nonneg_left h hθ₁_mem.1]
    · push Not at h
      have hden : 0 < consMargin wBar - consMargin (q j) := by linarith
      linarith [(le_div_iff₀ hden).mp hθ₁_le]
  have hcomp : entropyScalingPath wBar q (θ₁ * θ₂) i = entropyScalingPath wBar q₁ θ₂ i := by
    simp only [entropyScalingPath_apply, q₁]; module
  have hθ₂_mem := zhangShuPressureLimiterParam_mem_Icc (q := q₁) hpMin
  refine ⟨⟨mul_nonneg hθ₁_mem.1 hθ₂_mem.1, by nlinarith [hθ₁_mem.1, hθ₁_mem.2,
    hθ₂_mem.1, hθ₂_mem.2]⟩, ?_, ?_⟩
  · rw [hcomp]; exact entropyScalingPath_zhangShu_mem hwBar hq₁_adm hpMin i
  · rw [hcomp]; exact le_consPressure_entropyScalingPath_zhangShu hwBar hq₁_adm hpMin i

end ZhangShuLimiter

/-! ### 4. Non-Vacuity and Sharpness Witnesses (`SSPRK(4,3)` and Zhang–Shu Limiter) -/

section Witnesses

/-- **2D `P = 3` Zhang–Shu pressure limiter witness**: with `w₀ = primToCons 1 0`,
`w₁ = primToCons 3 0`, cell average `w̄ = primToCons 2 0` (`consPressure w̄ = 2`), and target
`pMin = 3 / 2`, the limiter gives `θ = 1 / 2 ∈ (0, 1)` and enforces `3 / 2 ≤ consPressure`. -/
theorem witness_2D_zhangShuLimiter :
    let w₀ : Fin 3 → ℝ := primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    let w₁ : Fin 3 → ℝ := primToCons (3 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    let wBar : Fin 3 → ℝ := primToCons (2 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    let q : Fin 2 → Fin 3 → ℝ := ![w₀, w₁]
    let θ := zhangShuPressureLimiterParam wBar q (3 / 2)
    (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ = wBar ∧
      θ = 1 / 2 ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ i : Fin 2, entropyScalingPath wBar q θ i ∈ consAdmissibleSet 2 ∧
        (3 / 2 : ℝ) ≤ consPressure (entropyScalingPath wBar q θ i) := by
  intro w₀ w₁ wBar q θ
  have havg : (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w₁ = wBar := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₀, w₁, wBar]
    fin_cases i <;> dsimp
    · rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, primToCons_castSucc,
        primToCons_castSucc, primToCons_castSucc]; simp
    · rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, primToCons_castSucc,
        primToCons_castSucc, primToCons_castSucc]; simp
    · rw [show (2 : Fin 3) = Fin.last 2 from rfl, primToCons_last, primToCons_last,
        primToCons_last]; norm_num
  have hp0 : consPressure w₀ = 1 := consPressure_primToCons one_pos 0
  have hp1 : consPressure w₁ = 3 := consPressure_primToCons (by norm_num) 0
  have hpB : consPressure wBar = 2 := consPressure_primToCons (by norm_num) 0
  have hnode0 : zhangShuNodeParam wBar (q 0) (3 / 2) = 1 / 2 := by
    rw [zhangShuNodeParam_def]; dsimp only [q]; simp [hp0, hpB]; norm_num
  have hnode1 : zhangShuNodeParam wBar (q 1) (3 / 2) = 1 := by
    rw [zhangShuNodeParam_def]; dsimp only [q]; simp [hp1]
  have hθ : θ = 1 / 2 := by
    dsimp only [θ]; rw [zhangShuPressureLimiterParam_def]
    split_ifs with hι
    · refine le_antisymm ((ciInf_le ⟨0, Set.forall_mem_range.mpr fun j ↦ by
        fin_cases j
        · dsimp; rw [hnode0]; norm_num
        · dsimp; rw [hnode1]; norm_num⟩ 0).trans_eq hnode0)
        (le_ciInf fun j ↦ by
          fin_cases j
          · dsimp; rw [hnode0]
          · dsimp; rw [hnode1]; norm_num)
    · exact absurd ⟨0⟩ hι
  have hwB : wBar ∈ consAdmissibleSet 2 := primToCons_mem_consAdmissibleSet (by norm_num) 0
  have hq : ∀ i : Fin 2, q i ∈ consAdmissibleSet 2 := fun i ↦ by
    fin_cases i <;> exact primToCons_mem_consAdmissibleSet (by norm_num) 0
  have hpMin : (3 / 2 : ℝ) ≤ consPressure wBar := by rw [hpB]; norm_num
  exact ⟨havg, hθ, ⟨by linarith, by linarith⟩, fun i ↦
    ⟨by dsimp only [θ]; exact entropyScalingPath_zhangShu_mem hwB hq hpMin i,
     by dsimp only [θ]; exact le_consPressure_entropyScalingPath_zhangShu hwB hq hpMin i⟩⟩

/-- **`SSPRK(4,3)` CFL sharpness witness**: for `L(x) = -x` on `ℝ` (`τ_FE = 2`), at the maximal
CFL step `Δt = 4 = 2 * τ_FE` we have `|u^{(i)}| ≤ 1` for all `i ≤ 4` with `u^{(4)} = -1 / 3`,
whereas for `Δt = 6 > 2 * τ_FE` strong stability fails (`1 < |u^{(4)}| = 4`). -/
theorem witness_and_sharpness_ssprk43_cfl :
    let L : ℝ → ℝ := fun x ↦ -x
    (∀ i ≤ 4, |shuOsherStages ssprk43Alpha ssprk43Beta L 4 1 i| ≤ 1) ∧
      shuOsherStages ssprk43Alpha ssprk43Beta L 4 1 4 = -1 / 3 ∧
      1 < |shuOsherStages ssprk43Alpha ssprk43Beta L 6 1 4| := by
  intro L
  have hFE : ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ u : ℝ, |forwardEulerStep L τ u| ≤ |u| := fun τ hτ u ↦ by
    rw [forwardEulerStep_apply, show u + τ • L u = (1 - τ) * u by simp [L]; ring, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg u) (abs_le.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  have hconv : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (abs_add_le _ _).trans_eq (by simp only [smul_eq_mul]; rw [abs_mul, abs_mul,
      abs_of_nonneg ha, abs_of_nonneg hb])⟩
  have hstab := (ssprk43_strong_stability (J := abs) (L := L) (τ_FE := 2) (Δt := 4) 1 hconv hFE
    (by norm_num) (by norm_num)).1
  have h4 : shuOsherStages ssprk43Alpha ssprk43Beta L 4 1 4 = -1 / 3 := by
    rw [shuOsherStages_succ (i := 3), Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, show ((2 : Fin 4) : ℕ) = 2 from rfl,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, ssprk43Alpha, ssprk43Beta, zero_smul, zero_add,
      one_smul]
    rw [ssprk43_stage_three, ssprk43_stage_two, ssprk43_stage_one]
    simp only [L]; norm_num
  have hfail : shuOsherStages ssprk43Alpha ssprk43Beta L 6 1 4 = 4 := by
    rw [shuOsherStages_succ (i := 3), Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, show ((2 : Fin 4) : ℕ) = 2 from rfl,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, ssprk43Alpha, ssprk43Beta, zero_smul, zero_add,
      one_smul]
    rw [ssprk43_stage_three, ssprk43_stage_two, ssprk43_stage_one]
    simp only [L]; norm_num
  refine ⟨fun i hi ↦ (hstab i hi).trans_eq abs_one, h4, ?_⟩
  rw [hfail]; norm_num

/-- **Sharpness witness for infeasible Zhang–Shu pressure target (`pMin > consPressure wBar`)**:
returns a strictly negative limiter parameter (`< 0`). -/
theorem witness_sharpness_zhangShu_infeasible :
    let w₀ : Fin 3 → ℝ := primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    let w₁ : Fin 3 → ℝ := primToCons (3 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    let wBar : Fin 3 → ℝ := primToCons (2 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    zhangShuPressureLimiterParam wBar ![w₀, w₁] 3 < 0 := by
  intro w₀ w₁ wBar
  have hp0 : consPressure w₀ = 1 := consPressure_primToCons one_pos 0
  have hp1 : consPressure w₁ = 3 := consPressure_primToCons (by norm_num) 0
  have hpB : consPressure wBar = 2 := consPressure_primToCons (by norm_num) 0
  have hle : zhangShuPressureLimiterParam wBar ![w₀, w₁] 3 ≤
      zhangShuNodeParam wBar (![w₀, w₁] 0) 3 := by
    rw [zhangShuPressureLimiterParam_def]
    split_ifs with hι
    · exact ciInf_le ⟨-1, Set.forall_mem_range.mpr fun j ↦ by
        fin_cases j <;> dsimp <;> rw [zhangShuNodeParam_def] <;> simp [hp0, hp1, hpB];
          norm_num⟩ (0 : Fin 2)
    · exact absurd ⟨0⟩ hι
  have hn0 : zhangShuNodeParam wBar (![w₀, w₁] 0) 3 = -1 := by
    rw [zhangShuNodeParam_def]; simp [hp0, hpB]; norm_num
  linarith


end Witnesses

end Papers.arxiv_2508_21427
