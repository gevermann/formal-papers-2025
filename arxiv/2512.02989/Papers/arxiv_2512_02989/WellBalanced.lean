module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Tenna, "Relaxation Schemes for
   Flows in Networks: Application to Shallow Water and Blood Flow Equations", arXiv:2512.02989
   (v1), https://arxiv.org/abs/2512.02989. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2512_02989.DiscreteKinetic
public import Papers.arxiv_2512_02989.Models
public import Papers.arxiv_2512_02989.SchemeProperties

import PaperLib.NumericalAnalysis.FiniteVolume.KineticFlux
import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Well-Balanced Preservation on 2-Canal Networks (`arXiv:2512.02989v1`, Proposition 3 & Sec. 6)

Formalization under standard Lean axioms of exact steady-state preservation (well-balancing) for
the Audusse–Perthame shallow water and Delestre–Lagrée arterial blood flow 2-canal relaxation
schemes of Tommaso Tenna (2025), *Relaxation Schemes for Flows in Networks: Application to Shallow
Water and Blood Flow Equations* (`arXiv:2512.02989v1`), covering Section 4.3.2, Section 4.4
Proposition 3 (`main_Tenna.tex:661-698, 748-754`), Section 6.1.4 (`main_Tenna.tex:1067-1075`), and
Section 6.2.1 (`main_Tenna.tex:1266-1299`).

## Main declarations

* `swWBFluxLeft_lake_at_rest`, `swWBFluxRight_lake_at_rest`: exact interface fluxes of the
  Audusse–Perthame 2-canal scheme on lake-at-rest data (`k ≤ NL` on the left canal, `0 ≤ k` on
  the right canal).
* `twoCanalStepSWWB_lake_at_rest`, `twoCanalIterSWWB_lake_at_rest`: single-step and `n`-step
  exact lake-at-rest preservation (Proposition 3).
* `sw_discontinuous_topography_lake_at_rest`: `n`-step lake-at-rest preservation over the
  discontinuous bottom topography `zL = 4, zR = 0` (Section 6.1.4).
* `counterexample_nonWB_not_lake_at_rest`,
  `counterexample_solve_before_reconstruct_not_lake_at_rest`:
  failure of the homogeneous scheme and of junction-before-reconstruction (`main_Tenna.tex:595`)
  to preserve a discontinuous-topography lake at rest.
* `bf_eternal_rest_pde_iff`: smooth arterial eternal-rest PDE equivalence
  `∂_x ((β / (3 ρ)) a^{3/2}) - (β a / ρ) ∂_x √a₀ = 0 ↔ ∂_x (√a - √a₀) = 0`.
* `bfWBFluxLeft_eternal_rest`, `bfWBFluxRight_eternal_rest`: exact interface fluxes of the
  Delestre–Lagrée 2-canal scheme on eternal-rest data (`k ≤ NL` left, `0 ≤ k` right).
* `twoCanalStepBFWB_eternal_rest`, `twoCanalIterBFWB_eternal_rest`: single-step and `n`-step
  exact eternal-rest preservation.
* `bfImplicitFrictionStep`, `bfImplicitFrictionStep_eternal_rest`,
  `bfImplicitFrictionStep_kineticEnergy_le`: implicit arterial viscous friction step
  (`main_Tenna.tex:697`), eternal-rest preservation, and kinetic energy dissipation.
* `bfBenchmarkRadiusLeft`, `bfBenchmarkRadiusRight`, `bfBenchmarkRadiusLeft_pos`,
  `bfBenchmarkRadiusRight_pos`, `bf_man_at_eternal_rest_preserved`,
  `bf_man_at_eternal_rest_benchmark_preserved`: instantiation for the arterial eternal-rest
  benchmark parameters `β = 1e8, ρ = 1060` with circular cross-section `a₀ = π r²` and exact
  Section 6.2.1 bottleneck radius profiles.

## Source correspondence

* Section 4.4 Proposition 3 (`main_Tenna.tex:748-754`) and Section 6.1.4
  (`main_Tenna.tex:1067-1075`):
  `swWBFluxLeft_lake_at_rest`, `swWBFluxRight_lake_at_rest`, `twoCanalStepSWWB_lake_at_rest`,
  `twoCanalIterSWWB_lake_at_rest`, `sw_discontinuous_topography_lake_at_rest`.
* Section 4.3.2 (`main_Tenna.tex:661-698`) and Section 6.2.1
  (`main_Tenna.tex:1266-1299`): `bf_eternal_rest_pde_iff`, `bfWBFluxLeft_eternal_rest`,
  `bfWBFluxRight_eternal_rest`, `twoCanalStepBFWB_eternal_rest`,
  `twoCanalIterBFWB_eternal_rest`, `bfImplicitFrictionStep`,
  `bfImplicitFrictionStep_eternal_rest`, `bfImplicitFrictionStep_kineticEnergy_le`,
  `bfBenchmarkRadiusLeft`, `bfBenchmarkRadiusRight`, `bf_man_at_eternal_rest_preserved`,
  `bf_man_at_eternal_rest_benchmark_preserved`.

## Formalization notes

* In `main_Tenna.tex:595`, hydrostatic reconstruction is described as running after solving the
  junction system; `swWBFluxLeft/Right` and `bfWBFluxLeft/Right` reconstruct *before*
  `junctionSolveSW`, which is essential when topography jumps across the junction (Section 6.1.4,
  `counterexample_solve_before_reconstruct_not_lake_at_rest`).
* In Section 6.2.1 (`main_Tenna.tex:1267`), the initial cross-section formula prints
  `a_ℓ(x, 0) = π R_ℓ(x, 0)` omitting the square (`π R_ℓ(x, 0)²`, as confirmed by the plot scale
  `π (4 × 10⁻³)² ≈ 5.0265 × 10⁻⁵` in `Test_WB_Height.pdf`), and `main_Tenna.tex:1278` mislabels
  the right-artery radius `R_r` as `R_ℓ`; `bf_man_at_eternal_rest_preserved` uses the
  dimensionally consistent cross-section `π r²`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_02989

open NumericalAnalysis.FiniteVolume

/-! ### 1. Shallow Water Lake-at-Rest Well-Balancing (Proposition 3 & Section 6.1.4) -/

section ShallowWaterWellBalanced

private lemma extLeft_lake_at_rest {NL : ℤ} (hNL : 1 ≤ NL) (lamL lamR : ℝ)
    (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (W : ℝ)
    (hUL : ∀ i ∈ Finset.Icc 1 NL, UL i 1 = 0 ∧ UL i 0 + zL i = W)
    {i : ℤ} (hi : i ≤ NL) :
    extLeft NL lamL lamR UL UR i 1 = 0 ∧
      extLeft NL lamL lamR UL UR i 0 + extTopoLeft NL zL zR i = W := by
  by_cases hi0 : i ≤ 0
  · have h1 : (1 : ℤ) ∈ Finset.Icc 1 NL := Finset.mem_Icc.mpr ⟨le_rfl, hNL⟩
    have hU1 := hUL 1 h1
    rw [extLeft_of_le_zero NL lamL lamR UL UR hi0, extTopoLeft_of_le_zero NL zL zR hi0,
      reflectiveGhost_one, reflectiveGhost_zero]
    exact ⟨by simp [hU1.1], hU1.2⟩
  · have hi1 : 1 ≤ i := by omega
    rw [extLeft_of_mem_Icc lamL lamR UL UR hi1 hi, extTopoLeft_of_mem_Icc zL zR hi1 hi]
    exact hUL i (Finset.mem_Icc.mpr ⟨hi1, hi⟩)

private lemma extRight_lake_at_rest (NL : ℤ) {NR : ℤ} (hNR : 1 ≤ NR) (lamL lamR : ℝ)
    (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (W : ℝ)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, UR j 1 = 0 ∧ UR j 0 + zR j = W)
    {j : ℤ} (hj : 1 ≤ j) :
    extRight NL NR lamL lamR UL UR j 1 = 0 ∧
      extRight NL NR lamL lamR UL UR j 0 + extTopoRight NL NR zL zR j = W := by
  by_cases hjNR : j ≤ NR
  · rw [extRight_of_mem_Icc NL lamL lamR UL UR hj hjNR,
      extTopoRight_of_mem_Icc NL zL zR hj hjNR]
    exact hUR j (Finset.mem_Icc.mpr ⟨hj, hjNR⟩)
  · have hNR_pos : 0 ≤ NR := by omega
    have hj_gt : NR < j := by omega
    have hNR_mem : NR ∈ Finset.Icc 1 NR := Finset.mem_Icc.mpr ⟨hNR, le_rfl⟩
    have hUNR := hUR NR hNR_mem
    rw [extRight_of_gt NL lamL lamR UL UR hNR_pos hj_gt,
      extTopoRight_of_gt NL zL zR hNR_pos hj_gt, reflectiveGhost_one, reflectiveGhost_zero]
    exact ⟨by simp [hUNR.1], hUNR.2⟩

private lemma junctionSolveSW_eq_self_of_zero {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0)
    (hLR : lamL + lamR ≠ 0) {u : Fin 2 → ℝ} (hu1 : u 1 = 0) :
    junctionSolveSW lamL lamR u u = u := by
  refine (junctionSolveSW_unique hL hR hLR u u u u rfl rfl ?_ ?_).1.symm
  · rw [phiL_def, hu1]; simp
  · rw [phiR_def, hu1]; simp

private lemma swFlux_of_discharge_zero (g : ℝ) {u : Fin 2 → ℝ} (hu1 : u 1 = 0) :
    swFlux g u = ![0, (g / 2) * u 0 ^ 2] := by
  ext i; revert i; rw [Fin.forall_fin_two]
  refine ⟨by simp [hu1], ?_⟩
  simp only [swFlux_one, hu1, zero_pow two_ne_zero, zero_div, zero_add,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Exact Audusse–Perthame numerical interface flux on the incoming canal under a lake-at-rest
profile (`h + z = W`, `q = 0`), valid for every interface `k ≤ NL`. -/
theorem swWBFluxLeft_lake_at_rest (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0)
    (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (W : ℝ)
    (hUL : ∀ i ∈ Finset.Icc 1 NL, UL i 1 = 0 ∧ UL i 0 + zL i = W)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, UR j 1 = 0 ∧ UR j 0 + zR j = W)
    {k : ℤ} (hk : k ≤ NL) :
    swWBFluxLeft g NL lamL lamR zL zR UL UR k =
      ![0, (g / 2) * hydrostaticDepthLeft (extTopoLeft NL zL zR k)
        (extTopoLeft NL zL zR (k + 1)) (extLeft NL lamL lamR UL UR k 0) ^ 2] := by
  rw [swWBFluxLeft_def]
  by_cases hkNL : k = NL
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkNL).elim), hkNL]
    have hLmem := hUL NL (Finset.mem_Icc.mpr ⟨hNL, le_rfl⟩)
    have hRmem := hUR 1 (Finset.mem_Icc.mpr ⟨le_rfl, hNR⟩)
    let j := reconstructSWStates (zL NL) (zR 1) (UL NL) (UR 1)
    have hj_eq : j.1 = j.2 :=
      reconstructSWStates_lake_at_rest (hLmem.2.trans hRmem.2.symm) hLmem.1 hRmem.1
    have hj1 : j.1 1 = 0 := by
      simp only [j, reconstructSWStates_fst_one, hLmem.1, zero_div, mul_zero, ite_self]
    have hjunc : junctionSolveSW lamL lamR j.1 j.2 = j.1 := by
      rw [← hj_eq]; exact junctionSolveSW_eq_self_of_zero hL hR hLR hj1
    dsimp only
    change laxFriedrichsFlux (swFlux g) lamL j.1 (junctionSolveSW lamL lamR j.1 j.2) = _
    rw [hjunc, laxFriedrichsFlux_self, swFlux_of_discharge_zero g hj1,
      extTopoLeft_of_mem_Icc zL zR hNL le_rfl, extTopoLeft_of_gt zL zR (by omega) (by omega),
      extLeft_of_mem_Icc lamL lamR UL UR hNL le_rfl]
    simp [j, reconstructSWStates_fst_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hkNL h).elim)]
    have h0 := extLeft_lake_at_rest hNL lamL lamR zL zR UL UR W hUL hk
    have h1 := extLeft_lake_at_rest hNL lamL lamR zL zR UL UR W hUL (by omega : k + 1 ≤ NL)
    let p := reconstructSWStates (extTopoLeft NL zL zR k) (extTopoLeft NL zL zR (k + 1))
      (extLeft NL lamL lamR UL UR k) (extLeft NL lamL lamR UL UR (k + 1))
    have hp_eq : p.1 = p.2 :=
      reconstructSWStates_lake_at_rest (h0.2.trans h1.2.symm) h0.1 h1.1
    have hp1 : p.1 1 = 0 := by
      simp only [p, reconstructSWStates_fst_one, h0.1, zero_div, mul_zero, ite_self]
    dsimp only
    change laxFriedrichsFlux (swFlux g) lamL p.1 p.2 = _
    rw [← hp_eq, laxFriedrichsFlux_self, swFlux_of_discharge_zero g hp1]
    simp [p, reconstructSWStates_fst_zero]

/-- Exact Audusse–Perthame numerical interface flux on the outgoing canal under a lake-at-rest
profile (`h + z = W`, `q = 0`), valid for every interface `0 ≤ k`. -/
theorem swWBFluxRight_lake_at_rest (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0)
    (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (W : ℝ)
    (hUL : ∀ i ∈ Finset.Icc 1 NL, UL i 1 = 0 ∧ UL i 0 + zL i = W)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, UR j 1 = 0 ∧ UR j 0 + zR j = W)
    {k : ℤ} (hk : 0 ≤ k) :
    swWBFluxRight g NL NR lamL lamR zL zR UL UR k =
      ![0, (g / 2) * hydrostaticDepthRight (extTopoRight NL NR zL zR k)
        (extTopoRight NL NR zL zR (k + 1)) (extRight NL NR lamL lamR UL UR (k + 1) 0) ^ 2] := by
  rw [swWBFluxRight_def]
  by_cases hk0 : k = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk0).elim), hk0]
    have hLmem := hUL NL (Finset.mem_Icc.mpr ⟨hNL, le_rfl⟩)
    have hRmem := hUR 1 (Finset.mem_Icc.mpr ⟨le_rfl, hNR⟩)
    let j := reconstructSWStates (zL NL) (zR 1) (UL NL) (UR 1)
    have hj_eq : j.1 = j.2 :=
      reconstructSWStates_lake_at_rest (hLmem.2.trans hRmem.2.symm) hLmem.1 hRmem.1
    have hj2 : j.2 1 = 0 := by
      simp only [j, reconstructSWStates_snd_one, hRmem.1, zero_div, mul_zero, ite_self]
    have hjunc : junctionSolveSW lamL lamR j.1 j.2 = j.2 := by
      rw [hj_eq]; exact junctionSolveSW_eq_self_of_zero hL hR hLR hj2
    dsimp only
    change laxFriedrichsFlux (swFlux g) lamR (junctionSolveSW lamL lamR j.1 j.2) j.2 = _
    rw [hjunc, laxFriedrichsFlux_self, swFlux_of_discharge_zero g hj2,
      extTopoRight_of_le_zero NL NR zL zR le_rfl, zero_add,
      extTopoRight_of_mem_Icc NL zL zR le_rfl hNR,
      extRight_of_mem_Icc NL lamL lamR UL UR le_rfl hNR]
    simp [j, reconstructSWStates_snd_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim)]
    have h0 := extRight_lake_at_rest NL hNR lamL lamR zL zR UL UR W hUR (by omega : 1 ≤ k)
    have h1 := extRight_lake_at_rest NL hNR lamL lamR zL zR UL UR W hUR (by omega : 1 ≤ k + 1)
    let p := reconstructSWStates (extTopoRight NL NR zL zR k)
      (extTopoRight NL NR zL zR (k + 1)) (extRight NL NR lamL lamR UL UR k)
      (extRight NL NR lamL lamR UL UR (k + 1))
    have hp_eq : p.1 = p.2 :=
      reconstructSWStates_lake_at_rest (h0.2.trans h1.2.symm) h0.1 h1.1
    have hp2 : p.2 1 = 0 := by
      simp only [p, reconstructSWStates_snd_one, h1.1, zero_div, mul_zero, ite_self]
    dsimp only
    change laxFriedrichsFlux (swFlux g) lamR p.1 p.2 = _
    rw [hp_eq, laxFriedrichsFlux_self, swFlux_of_discharge_zero g hp2]
    simp [p, reconstructSWStates_snd_zero]

/-- Proposition 3 (`main_Tenna.tex:748-754`): one step of the Audusse–Perthame well-balanced
shallow water 2-canal relaxation scheme preserves any lake-at-rest state identically. -/
theorem twoCanalStepSWWB_lake_at_rest (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dt dx : ℝ) {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0)
    (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (W : ℝ)
    (hUL : ∀ i ∈ Finset.Icc 1 NL, UL i 1 = 0 ∧ UL i 0 + zL i = W)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, UR j 1 = 0 ∧ UR j 0 + zR j = W) :
    let p := twoCanalStepSWWB g NL NR dt dx lamL lamR zL zR UL UR
    (∀ i ∈ Finset.Icc 1 NL, p.1 i = UL i) ∧ (∀ j ∈ Finset.Icc 1 NR, p.2 j = UR j) := by
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hip1 : i - 1 ≤ NL := by omega
    have h0 := extLeft_lake_at_rest hNL lamL lamR zL zR UL UR W hUL hip1
    have h1 := extLeft_lake_at_rest hNL lamL lamR zL zR UL UR W hUL hi2
    have hdepth :
        hydrostaticDepthLeft (extTopoLeft NL zL zR (i - 1)) (extTopoLeft NL zL zR i)
            (extLeft NL lamL lamR UL UR (i - 1) 0) =
          hydrostaticDepthRight (extTopoLeft NL zL zR (i - 1)) (extTopoLeft NL zL zR i)
            (extLeft NL lamL lamR UL UR i 0) :=
      hydrostaticDepth_lake_at_rest (h0.2.trans h1.2.symm)
    rw [twoCanalStepSWWB_fst_apply]
    dsimp only
    rw [conservativeUpdate_def,
      swWBFluxLeft_lake_at_rest g hNL hNR hL hR hLR zL zR UL UR W hUL hUR hi2,
      swWBFluxLeft_lake_at_rest g hNL hNR hL hR hLR zL zR UL UR W hUL hUR hip1,
      sub_add_cancel, hdepth, extLeft_of_mem_Icc lamL lamR UL UR hi1 hi2]
    ext c; revert c; rw [Fin.forall_fin_two]
    refine ⟨by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        swWellBalancedSource_zero, Matrix.cons_val_zero]; ring,
      by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        swWellBalancedSource_one, hydrostaticCellSource_def,
        Matrix.cons_val_one, Matrix.cons_val_zero]; ring⟩
  · obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hjm0 : 0 ≤ j - 1 := by omega
    have hj0 : 0 ≤ j := by omega
    have h1 := extRight_lake_at_rest NL hNR lamL lamR zL zR UL UR W hUR hj1
    have h2 := extRight_lake_at_rest NL hNR lamL lamR zL zR UL UR W hUR (by omega : 1 ≤ j + 1)
    have hdepth :
        hydrostaticDepthRight (extTopoRight NL NR zL zR j) (extTopoRight NL NR zL zR (j + 1))
            (extRight NL NR lamL lamR UL UR (j + 1) 0) =
          hydrostaticDepthLeft (extTopoRight NL NR zL zR j) (extTopoRight NL NR zL zR (j + 1))
            (extRight NL NR lamL lamR UL UR j 0) :=
      (hydrostaticDepth_lake_at_rest (h1.2.trans h2.2.symm)).symm
    rw [twoCanalStepSWWB_snd_apply]
    dsimp only
    rw [conservativeUpdate_def,
      swWBFluxRight_lake_at_rest g hNL hNR hL hR hLR zL zR UL UR W hUL hUR hj0,
      swWBFluxRight_lake_at_rest g hNL hNR hL hR hLR zL zR UL UR W hUL hUR hjm0,
      sub_add_cancel, hdepth, extRight_of_mem_Icc NL lamL lamR UL UR hj1 hj2]
    ext c; revert c; rw [Fin.forall_fin_two]
    refine ⟨by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        swWellBalancedSource_zero, Matrix.cons_val_zero]; ring,
      by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        swWellBalancedSource_one, hydrostaticCellSource_def,
        Matrix.cons_val_one, Matrix.cons_val_zero]; ring⟩

/-- Multi-step lake-at-rest preservation (`twoCanalIterSWWB`) over arbitrary time steps `dt` and
nonzero relaxation speeds `lamL, lamR` satisfying `lamL n + lamR n ≠ 0`. -/
theorem twoCanalIterSWWB_lake_at_rest (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (hL : ∀ n, lamL n ≠ 0) (hR : ∀ n, lamR n ≠ 0)
    (hLR : ∀ n, lamL n + lamR n ≠ 0) (zL zR : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (W : ℝ)
    (hUL : ∀ i ∈ Finset.Icc 1 NL, UL₀ i 1 = 0 ∧ UL₀ i 0 + zL i = W)
    (hUR : ∀ j ∈ Finset.Icc 1 NR, UR₀ j 1 = 0 ∧ UR₀ j 0 + zR j = W) (n : ℕ) :
    let p := twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ n
    (∀ i ∈ Finset.Icc 1 NL, p.1 i = UL₀ i) ∧ (∀ j ∈ Finset.Icc 1 NR, p.2 j = UR₀ j) := by
  induction n with
  | zero =>
    dsimp only; rw [twoCanalIterSWWB_zero]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    dsimp only; rw [twoCanalIterSWWB_succ]
    set p := twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ k
    have hpL : ∀ i ∈ Finset.Icc 1 NL, p.1 i 1 = 0 ∧ p.1 i 0 + zL i = W := fun i hi ↦ by
      rw [ih.1 i hi]; exact hUL i hi
    have hpR : ∀ j ∈ Finset.Icc 1 NR, p.2 j 1 = 0 ∧ p.2 j 0 + zR j = W := fun j hj ↦ by
      rw [ih.2 j hj]; exact hUR j hj
    have hstep := twoCanalStepSWWB_lake_at_rest g hNL hNR (dt k) dx (hL k) (hR k) (hLR k)
      zL zR p.1 p.2 W hpL hpR
    exact ⟨fun i hi ↦ (hstep.1 i hi).trans (ih.1 i hi),
      fun j hj ↦ (hstep.2 j hj).trans (ih.2 j hj)⟩

/-- Section 6.1.4 (`main_Tenna.tex:1067-1075`): exact `n`-step preservation of a constant free
surface `w ≥ 4` with discontinuous bottom topography `zL = 4` and `zR = 0` at the junction. -/
theorem sw_discontinuous_topography_lake_at_rest (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL)
    (hNR : 1 ≤ NR) (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (hL : ∀ n, lamL n ≠ 0)
    (hR : ∀ n, lamR n ≠ 0) (hLR : ∀ n, lamL n + lamR n ≠ 0) {w : ℝ} (hw : 4 ≤ w) (n : ℕ) :
    let zL : ℤ → ℝ := fun _ ↦ 4
    let zR : ℤ → ℝ := fun _ ↦ 0
    let UL₀ : ℤ → Fin 2 → ℝ := fun _ ↦ ![w - 4, 0]
    let UR₀ : ℤ → Fin 2 → ℝ := fun _ ↦ ![w, 0]
    let p := twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ n
    (∀ i ∈ Finset.Icc 1 NL, p.1 i = ![w - 4, 0] ∧ 0 ≤ p.1 i 0) ∧
      (∀ j ∈ Finset.Icc 1 NR, p.2 j = ![w, 0] ∧ 0 ≤ p.2 j 0) := by
  intro zL zR UL₀ UR₀ p
  have hUL : ∀ i ∈ Finset.Icc 1 NL, UL₀ i 1 = 0 ∧ UL₀ i 0 + zL i = w := fun _ _ ↦
    ⟨rfl, by simp [UL₀, zL]⟩
  have hUR : ∀ j ∈ Finset.Icc 1 NR, UR₀ j 1 = 0 ∧ UR₀ j 0 + zR j = w := fun _ _ ↦
    ⟨rfl, by simp [UR₀, zR]⟩
  have hiter := twoCanalIterSWWB_lake_at_rest g hNL hNR dx dt lamL lamR hL hR hLR zL zR
    UL₀ UR₀ w hUL hUR n
  refine ⟨fun i hi ↦ ⟨hiter.1 i hi, ?_⟩, fun j hj ↦ ⟨hiter.2 j hj, ?_⟩⟩
  · rw [hiter.1 i hi]; simp only [UL₀, Matrix.cons_val_zero]; linarith
  · rw [hiter.2 j hj]; simp only [UR₀, Matrix.cons_val_zero]; linarith

/-- Counterexample showing that the non-well-balanced homogeneous 2-canal scheme `twoCanalStep`
fails to preserve a stationary water profile `UL = ![1, 0]`, `UR = ![5, 0]` (`w = 5` over
`zL = 4, zR = 0`) even under strict CFL `(dt / dx) * lam = 1 / 2 < 1` and wave-speed bounds. -/
theorem counterexample_nonWB_not_lake_at_rest :
    let g := (1 : ℝ)
    let dx := (1 : ℝ)
    let dt := (1 / 8 : ℝ)
    let lamL := (4 : ℝ)
    let lamR := (4 : ℝ)
    let UL : ℤ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let UR : ℤ → Fin 2 → ℝ := fun _ ↦ ![5, 0]
    0 < g ∧ 0 < dt ∧ 0 < dx ∧ 0 < lamL ∧ 0 < lamR ∧
      0 < UL 1 0 ∧ 0 < UR 1 0 ∧ UL 1 1 = 0 ∧ UR 1 1 = 0 ∧
      UL 1 0 + 4 = UR 1 0 + 0 ∧
      (dt / dx) * lamL < 1 ∧ (dt / dx) * lamR < 1 ∧
      (|swVel (UL 1)| + Real.sqrt (g * UL 1 0) < lamL) ∧
      (|swVel (UR 1)| + Real.sqrt (g * UR 1 0) < lamR) ∧
      (twoCanalStep (swFlux g) 1 1 dt dx lamL lamR UL UR).1 1 ≠ UL 1 := by
  intro g dx dt lamL lamR UL UR
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [UL], by norm_num [UR], rfl, rfl, by norm_num [UL, UR],
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · norm_num [UL, g, lamL, swVel_def]
  · simp only [UR, g, lamR, swVel_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show |(0 : ℝ) / 5| = 0 by norm_num, zero_add, Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro hEq
    have h0 := congrFun hEq 0
    rw [twoCanalStep_fst_apply] at h0; dsimp only at h0; rw [conservativeUpdate_def] at h0
    have he0 : extLeft 1 lamL lamR UL UR 0 = ![1, 0] := by
      rw [extLeft_of_le_zero 1 lamL lamR UL UR le_rfl]
      ext i; revert i; rw [Fin.forall_fin_two]; simp [UL]
    have he1 : extLeft 1 lamL lamR UL UR 1 = ![1, 0] :=
      extLeft_of_mem_Icc lamL lamR UL UR le_rfl le_rfl
    have he2 : extLeft 1 lamL lamR UL UR 2 = junctionSolveSW lamL lamR ![1, 0] ![5, 0] :=
      extLeft_of_gt lamL lamR UL UR zero_le_one (by omega)
    rw [show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 1 = 2 by omega, he0, he1, he2] at h0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, laxFriedrichsFlux_def,
      junctionSolveSW_zero, UL, dt, dx, lamL, lamR, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0
    norm_num at h0

/-- Counterexample showing that solving `junctionSolveSW` *before* Audusse–Perthame hydrostatic
reconstruction (`main_Tenna.tex:595`) violates Section 6.1.4 discontinuous-topography
lake-at-rest preservation (`zL = 4, zR = 0, UL = ![1, 0], UR = ![5, 0], lamL = lamR = 4`,
`dt = 1 / 8, dx = 1`, strict CFL `1 / 2 < 1`): `junctionSolveSW` returns `![3, -8]` with nonzero
discharge `q^* = -8`, moving cell `1`'s water height away from `1` whether the junction ghost
topography is `zR 1 = 0` or `zL NL = 4`. -/
theorem counterexample_solve_before_reconstruct_not_lake_at_rest :
    let dt := (1 / 8 : ℝ)
    let dx := (1 : ℝ)
    let lam := (4 : ℝ)
    let uL : Fin 2 → ℝ := ![1, 0]
    let uR : Fin 2 → ℝ := ![5, 0]
    let uStar := junctionSolveSW lam lam uL uR
    let stepWith : ℝ → Fin 2 → ℝ := fun zGhost ↦
      let uExt := extLeft 1 lam lam (fun _ ↦ uL) (fun _ ↦ uR)
      let zExt : ℤ → ℝ := fun k ↦ if k ≤ 1 then 4 else zGhost
      let flux : ℤ → Fin 2 → ℝ := fun k ↦
        let p := reconstructSWStates (zExt k) (zExt (k + 1)) (uExt k) (uExt (k + 1))
        laxFriedrichsFlux (swFlux 1) lam p.1 p.2
      conservativeUpdate dt dx uExt flux 1 +
        (dt / dx) • swWellBalancedSource 1 (zExt 0) (zExt 1) (zExt 2) (uExt 1 0)
    0 < dt ∧ 0 < dx ∧ 0 < lam ∧ 0 < uL 0 ∧ 0 < uR 0 ∧
      uL 1 = 0 ∧ uR 1 = 0 ∧ uL 0 + 4 = uR 0 + 0 ∧
      (dt / dx) * lam < 1 ∧
      (|swVel uL| + Real.sqrt (1 * uL 0) < lam) ∧
      (|swVel uR| + Real.sqrt (1 * uR 0) < lam) ∧
      uStar = ![3, -8] ∧ stepWith 0 0 ≠ uL 0 ∧ stepWith 4 0 ≠ uL 0 := by
  intro dt dx lam uL uR uStar stepWith
  have huStar : uStar = ![3, -8] := by
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [uStar, uL, uR, lam, junctionSolveSW_zero, junctionSolveSW_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> norm_num
  have hExt0 : extLeft 1 lam lam (fun _ ↦ uL) (fun _ ↦ uR) 0 = ![1, 0] := by
    rw [extLeft_of_le_zero 1 lam lam _ _ le_rfl]
    ext i; revert i; rw [Fin.forall_fin_two]; simp [uL]
  have hExt1 : extLeft 1 lam lam (fun _ ↦ uL) (fun _ ↦ uR) 1 = ![1, 0] :=
    extLeft_of_mem_Icc lam lam _ _ le_rfl le_rfl
  have hExt2 : extLeft 1 lam lam (fun _ ↦ uL) (fun _ ↦ uR) 2 = ![3, -8] := by
    rw [extLeft_of_gt lam lam _ _ zero_le_one (by omega)]
    exact huStar
  have hwsR : |swVel uR| + Real.sqrt (1 * uR 0) < lam := by
    simp only [uR, lam, swVel_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show |(0 : ℝ) / 5| = 0 by norm_num, zero_add, Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [uL], by norm_num [uR],
    rfl, rfl, by norm_num [uL, uR], by norm_num [dt, dx, lam],
    by norm_num [uL, lam, swVel_def], hwsR, huStar, ?_, ?_⟩ <;>
    · simp only [stepWith, Pi.add_apply, Pi.smul_apply, smul_eq_mul, swWellBalancedSource_zero,
        mul_zero, add_zero, conservativeUpdate_def, Pi.sub_apply, show (1 : ℤ) - 1 = 0 by omega,
        show (0 : ℤ) + 1 = 1 by omega, show (1 : ℤ) + 1 = 2 by omega, hExt0, hExt1, hExt2]
      simp only [laxFriedrichsFlux_def, swFlux_zero, reconstructSWStates_fst_zero,
        reconstructSWStates_fst_one, reconstructSWStates_snd_zero, reconstructSWStates_snd_one,
        hydrostaticDepthLeft_def, hydrostaticDepthRight_def, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_eq_mul, dt, dx, lam, uL, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

end ShallowWaterWellBalanced

/-! ### 2. Arterial Blood Flow Eternal-Rest Well-Balancing (Sections 4.3.2 & 6.2.1) -/

section BloodFlowWellBalanced

/-- Smooth arterial "man at eternal rest" PDE equivalence (`main_Tenna.tex:672-678`): for `β ≠ 0`,
`ρ ≠ 0`, and positive differentiable `a, a₀`,
`∂_x ((β / (3 ρ)) a^{3/2}) - (β a / ρ) ∂_x √a₀ = 0 ↔ ∂_x (√a - √a₀) = 0`. -/
theorem bf_eternal_rest_pde_iff {β ρ x : ℝ} (hβ : β ≠ 0) (hρ : ρ ≠ 0) {a a₀ : ℝ → ℝ}
    (haPos : 0 < a x) (ha0Pos : 0 < a₀ x) (haDiff : DifferentiableAt ℝ a x)
    (ha0Diff : DifferentiableAt ℝ a₀ x) :
    deriv (fun y ↦ (β / (3 * ρ)) * (a y * Real.sqrt (a y))) x -
        (β * a x / ρ) * deriv (fun y ↦ Real.sqrt (a₀ y)) x = 0 ↔
      deriv (fun y ↦ Real.sqrt (a y) - Real.sqrt (a₀ y)) x = 0 := by
  have hSqrtA :
      HasDerivAt (fun y ↦ Real.sqrt (a y)) (deriv a x / (2 * Real.sqrt (a x))) x :=
    haDiff.hasDerivAt.sqrt haPos.ne'
  have hSqrtA0 :
      HasDerivAt (fun y ↦ Real.sqrt (a₀ y)) (deriv a₀ x / (2 * Real.sqrt (a₀ x))) x :=
    ha0Diff.hasDerivAt.sqrt ha0Pos.ne'
  have hScaled : HasDerivAt (fun y ↦ (β / (3 * ρ)) * (a y * Real.sqrt (a y)))
      ((β / (3 * ρ)) *
        (deriv a x * Real.sqrt (a x) + a x * (deriv a x / (2 * Real.sqrt (a x))))) x :=
    (haDiff.hasDerivAt.mul hSqrtA).const_mul (β / (3 * ρ))
  have hSub : HasDerivAt (fun y ↦ Real.sqrt (a y) - Real.sqrt (a₀ y))
      (deriv a x / (2 * Real.sqrt (a x)) - deriv a₀ x / (2 * Real.sqrt (a₀ x))) x :=
    hSqrtA.sub hSqrtA0
  have hs : Real.sqrt (a x) ≠ 0 := (Real.sqrt_pos.mpr haPos).ne'
  have hsq : Real.sqrt (a x) ^ 2 = a x := Real.sq_sqrt haPos.le
  have hFactor :
      (β / (3 * ρ)) *
          (deriv a x * Real.sqrt (a x) + a x * (deriv a x / (2 * Real.sqrt (a x)))) =
        (β * a x / ρ) * (deriv a x / (2 * Real.sqrt (a x))) := by
    field_simp [hρ, hs]; ring_nf; rw [hsq]; ring
  rw [hScaled.deriv, hSqrtA0.deriv, hSub.deriv, hFactor, ← mul_sub]
  have hcoeff : β * a x / ρ ≠ 0 := div_ne_zero (mul_ne_zero hβ haPos.ne') hρ
  simp [hcoeff]

private lemma extLeft_bf_eternal_rest {NL : ℤ} (hNL : 1 ≤ NL) (lamL lamR : ℝ)
    (a0L a0R : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (C : ℝ)
    (ha0L : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ a0L i)
    (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL i 0 ∧ UL i 1 = 0 ∧ Real.sqrt (UL i 0) - Real.sqrt (a0L i) = C)
    {i : ℤ} (hi : i ≤ NL) :
    0 ≤ extTopoLeft NL a0L a0R i ∧ 0 ≤ extLeft NL lamL lamR UL UR i 0 ∧
      extLeft NL lamL lamR UL UR i 1 = 0 ∧
      Real.sqrt (extLeft NL lamL lamR UL UR i 0) - Real.sqrt (extTopoLeft NL a0L a0R i) = C := by
  by_cases hi0 : i ≤ 0
  · have h1 : (1 : ℤ) ∈ Finset.Icc 1 NL := Finset.mem_Icc.mpr ⟨le_rfl, hNL⟩
    have hU1 := hUL 1 h1
    rw [extLeft_of_le_zero NL lamL lamR UL UR hi0, extTopoLeft_of_le_zero NL a0L a0R hi0,
      reflectiveGhost_zero, reflectiveGhost_one]
    exact ⟨ha0L 1 h1, hU1.1, by simp [hU1.2.1], hU1.2.2⟩
  · have hi1 : 1 ≤ i := by omega
    have him : i ∈ Finset.Icc 1 NL := Finset.mem_Icc.mpr ⟨hi1, hi⟩
    rw [extLeft_of_mem_Icc lamL lamR UL UR hi1 hi, extTopoLeft_of_mem_Icc a0L a0R hi1 hi]
    exact ⟨ha0L i him, hUL i him⟩

private lemma extRight_bf_eternal_rest (NL : ℤ) {NR : ℤ} (hNR : 1 ≤ NR) (lamL lamR : ℝ)
    (a0L a0R : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (C : ℝ)
    (ha0R : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ a0R j)
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR j 0 ∧ UR j 1 = 0 ∧ Real.sqrt (UR j 0) - Real.sqrt (a0R j) = C)
    {j : ℤ} (hj : 1 ≤ j) :
    0 ≤ extTopoRight NL NR a0L a0R j ∧ 0 ≤ extRight NL NR lamL lamR UL UR j 0 ∧
      extRight NL NR lamL lamR UL UR j 1 = 0 ∧
      Real.sqrt (extRight NL NR lamL lamR UL UR j 0) -
        Real.sqrt (extTopoRight NL NR a0L a0R j) = C := by
  by_cases hjNR : j ≤ NR
  · have hjm : j ∈ Finset.Icc 1 NR := Finset.mem_Icc.mpr ⟨hj, hjNR⟩
    rw [extRight_of_mem_Icc NL lamL lamR UL UR hj hjNR,
      extTopoRight_of_mem_Icc NL a0L a0R hj hjNR]
    exact ⟨ha0R j hjm, hUR j hjm⟩
  · have hNR_pos : 0 ≤ NR := by omega
    have hj_gt : NR < j := by omega
    have hNR_mem : NR ∈ Finset.Icc 1 NR := Finset.mem_Icc.mpr ⟨hNR, le_rfl⟩
    have hUNR := hUR NR hNR_mem
    rw [extRight_of_gt NL lamL lamR UL UR hNR_pos hj_gt,
      extTopoRight_of_gt NL a0L a0R hNR_pos hj_gt, reflectiveGhost_zero, reflectiveGhost_one]
    exact ⟨ha0R NR hNR_mem, hUNR.1, by simp [hUNR.2.1], hUNR.2.2⟩

private lemma bfDelestreFlux_of_discharge_zero (α β ρ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    {u : Fin 2 → ℝ} (hu0 : u 0 = r ^ 2) (hu1 : u 1 = 0) :
    bfDelestreFlux α β ρ u = ![0, (β / (3 * ρ)) * r ^ 3] := by
  ext i; revert i; rw [Fin.forall_fin_two]
  refine ⟨by simp [bfDelestreFlux_zero, hu1], ?_⟩
  simp only [bfDelestreFlux_one, hu0, hu1, zero_pow two_ne_zero, mul_zero, zero_div, zero_add,
    Real.sqrt_sq hr, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Exact Delestre–Lagrée numerical interface flux on the incoming canal under an eternal-rest
profile (`√a - √a₀ = C`, `q = 0`), valid for every interface `k ≤ NL`. -/
theorem bfWBFluxLeft_eternal_rest (α β ρ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0)
    (a0L a0R : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (C : ℝ)
    (ha0L : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ a0L i)
    (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL i 0 ∧ UL i 1 = 0 ∧ Real.sqrt (UL i 0) - Real.sqrt (a0L i) = C)
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR j 0 ∧ UR j 1 = 0 ∧ Real.sqrt (UR j 0) - Real.sqrt (a0R j) = C)
    {k : ℤ} (hk : k ≤ NL) :
    bfWBFluxLeft α β ρ NL lamL lamR a0L a0R UL UR k =
      ![0, (β / (3 * ρ)) * bfHydrostaticRadiusLeft (extLeft NL lamL lamR UL UR k 0)
        (extTopoLeft NL a0L a0R k) (extTopoLeft NL a0L a0R (k + 1)) ^ 3] := by
  rw [bfWBFluxLeft_def]
  by_cases hkNL : k = NL
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkNL).elim), hkNL]
    have hLmem := hUL NL (Finset.mem_Icc.mpr ⟨hNL, le_rfl⟩)
    have hRmem := hUR 1 (Finset.mem_Icc.mpr ⟨le_rfl, hNR⟩)
    let j := reconstructBFStates (a0L NL) (a0R 1) (UL NL) (UR 1)
    have hj_eq : j.1 = j.2 := reconstructBFStates_eternal_rest
      (hLmem.2.2.trans hRmem.2.2.symm) hLmem.2.1 hRmem.2.1
    have hj1 : j.1 1 = 0 := by
      simp only [j, reconstructBFStates_fst_one, hLmem.2.1, zero_div, mul_zero, ite_self]
    have hjunc : junctionSolveSW lamL lamR j.1 j.2 = j.1 := by
      rw [← hj_eq]; exact junctionSolveSW_eq_self_of_zero hL hR hLR hj1
    have hj0 : j.1 0 = bfHydrostaticRadiusLeft (UL NL 0) (a0L NL) (a0R 1) ^ 2 := by
      rw [reconstructBFStates_fst_zero, bfHydrostaticAreaLeft_def]
    dsimp only
    change laxFriedrichsFlux (bfDelestreFlux α β ρ) lamL j.1
      (junctionSolveSW lamL lamR j.1 j.2) = _
    rw [hjunc, laxFriedrichsFlux_self,
      bfDelestreFlux_of_discharge_zero α β ρ (bfHydrostaticRadiusLeft_nonneg _ _ _) hj0 hj1,
      extTopoLeft_of_mem_Icc a0L a0R hNL le_rfl, extTopoLeft_of_gt a0L a0R (by omega) (by omega),
      extLeft_of_mem_Icc lamL lamR UL UR hNL le_rfl]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hkNL h).elim)]
    have h0 := extLeft_bf_eternal_rest hNL lamL lamR a0L a0R UL UR C ha0L hUL hk
    have h1 := extLeft_bf_eternal_rest hNL lamL lamR a0L a0R UL UR C ha0L hUL
      (by omega : k + 1 ≤ NL)
    let p := reconstructBFStates (extTopoLeft NL a0L a0R k) (extTopoLeft NL a0L a0R (k + 1))
      (extLeft NL lamL lamR UL UR k) (extLeft NL lamL lamR UL UR (k + 1))
    have hp_eq : p.1 = p.2 :=
      reconstructBFStates_eternal_rest (h0.2.2.2.trans h1.2.2.2.symm) h0.2.2.1 h1.2.2.1
    have hp1 : p.1 1 = 0 := by
      simp only [p, reconstructBFStates_fst_one, h0.2.2.1, zero_div, mul_zero, ite_self]
    have hp0 : p.1 0 = bfHydrostaticRadiusLeft (extLeft NL lamL lamR UL UR k 0)
        (extTopoLeft NL a0L a0R k) (extTopoLeft NL a0L a0R (k + 1)) ^ 2 := by
      rw [reconstructBFStates_fst_zero, bfHydrostaticAreaLeft_def]
    dsimp only
    change laxFriedrichsFlux (bfDelestreFlux α β ρ) lamL p.1 p.2 = _
    rw [← hp_eq, laxFriedrichsFlux_self,
      bfDelestreFlux_of_discharge_zero α β ρ (bfHydrostaticRadiusLeft_nonneg _ _ _) hp0 hp1]

/-- Exact Delestre–Lagrée numerical interface flux on the outgoing canal under an eternal-rest
profile (`√a - √a₀ = C`, `q = 0`), valid for every interface `0 ≤ k`. -/
theorem bfWBFluxRight_eternal_rest (α β ρ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0)
    (a0L a0R : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (C : ℝ)
    (ha0R : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ a0R j)
    (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL i 0 ∧ UL i 1 = 0 ∧ Real.sqrt (UL i 0) - Real.sqrt (a0L i) = C)
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR j 0 ∧ UR j 1 = 0 ∧ Real.sqrt (UR j 0) - Real.sqrt (a0R j) = C)
    {k : ℤ} (hk : 0 ≤ k) :
    bfWBFluxRight α β ρ NL NR lamL lamR a0L a0R UL UR k =
      ![0, (β / (3 * ρ)) * bfHydrostaticRadiusRight
        (extRight NL NR lamL lamR UL UR (k + 1) 0)
        (extTopoRight NL NR a0L a0R k) (extTopoRight NL NR a0L a0R (k + 1)) ^ 3] := by
  rw [bfWBFluxRight_def]
  by_cases hk0 : k = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk0).elim), hk0]
    have hLmem := hUL NL (Finset.mem_Icc.mpr ⟨hNL, le_rfl⟩)
    have hRmem := hUR 1 (Finset.mem_Icc.mpr ⟨le_rfl, hNR⟩)
    let j := reconstructBFStates (a0L NL) (a0R 1) (UL NL) (UR 1)
    have hj_eq : j.1 = j.2 := reconstructBFStates_eternal_rest
      (hLmem.2.2.trans hRmem.2.2.symm) hLmem.2.1 hRmem.2.1
    have hj2 : j.2 1 = 0 := by
      simp only [j, reconstructBFStates_snd_one, hRmem.2.1, zero_div, mul_zero, ite_self]
    have hjunc : junctionSolveSW lamL lamR j.1 j.2 = j.2 := by
      rw [hj_eq]; exact junctionSolveSW_eq_self_of_zero hL hR hLR hj2
    have hj0 : j.2 0 = bfHydrostaticRadiusRight (UR 1 0) (a0L NL) (a0R 1) ^ 2 := by
      rw [reconstructBFStates_snd_zero, bfHydrostaticAreaRight_def]
    dsimp only
    change laxFriedrichsFlux (bfDelestreFlux α β ρ) lamR
      (junctionSolveSW lamL lamR j.1 j.2) j.2 = _
    rw [hjunc, laxFriedrichsFlux_self,
      bfDelestreFlux_of_discharge_zero α β ρ (bfHydrostaticRadiusRight_nonneg _ _ _) hj0 hj2,
      extTopoRight_of_le_zero NL NR a0L a0R le_rfl, zero_add,
      extTopoRight_of_mem_Icc NL a0L a0R le_rfl hNR,
      extRight_of_mem_Icc NL lamL lamR UL UR le_rfl hNR]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim)]
    have h0 := extRight_bf_eternal_rest NL hNR lamL lamR a0L a0R UL UR C ha0R hUR
      (by omega : 1 ≤ k)
    have h1 := extRight_bf_eternal_rest NL hNR lamL lamR a0L a0R UL UR C ha0R hUR
      (by omega : 1 ≤ k + 1)
    let p := reconstructBFStates (extTopoRight NL NR a0L a0R k)
      (extTopoRight NL NR a0L a0R (k + 1)) (extRight NL NR lamL lamR UL UR k)
      (extRight NL NR lamL lamR UL UR (k + 1))
    have hp_eq : p.1 = p.2 :=
      reconstructBFStates_eternal_rest (h0.2.2.2.trans h1.2.2.2.symm) h0.2.2.1 h1.2.2.1
    have hp2 : p.2 1 = 0 := by
      simp only [p, reconstructBFStates_snd_one, h1.2.2.1, zero_div, mul_zero, ite_self]
    have hp0 : p.2 0 = bfHydrostaticRadiusRight (extRight NL NR lamL lamR UL UR (k + 1) 0)
        (extTopoRight NL NR a0L a0R k) (extTopoRight NL NR a0L a0R (k + 1)) ^ 2 := by
      rw [reconstructBFStates_snd_zero, bfHydrostaticAreaRight_def]
    dsimp only
    change laxFriedrichsFlux (bfDelestreFlux α β ρ) lamR p.1 p.2 = _
    rw [hp_eq, laxFriedrichsFlux_self,
      bfDelestreFlux_of_discharge_zero α β ρ (bfHydrostaticRadiusRight_nonneg _ _ _) hp0 hp2]

/-- One step of the Delestre–Lagrée well-balanced arterial blood flow 2-canal relaxation scheme
preserves any eternal-rest state (`√a - √a₀ = C`, `q = 0`) identically. -/
theorem twoCanalStepBFWB_eternal_rest (α β ρ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dt dx : ℝ) {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0)
    (a0L a0R : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (C : ℝ)
    (ha0L : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ a0L i)
    (ha0R : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ a0R j)
    (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL i 0 ∧ UL i 1 = 0 ∧ Real.sqrt (UL i 0) - Real.sqrt (a0L i) = C)
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR j 0 ∧ UR j 1 = 0 ∧ Real.sqrt (UR j 0) - Real.sqrt (a0R j) = C) :
    let p := twoCanalStepBFWB α β ρ NL NR dt dx lamL lamR a0L a0R UL UR
    (∀ i ∈ Finset.Icc 1 NL, p.1 i = UL i) ∧ (∀ j ∈ Finset.Icc 1 NR, p.2 j = UR j) := by
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hip1 : i - 1 ≤ NL := by omega
    have h0 := extLeft_bf_eternal_rest hNL lamL lamR a0L a0R UL UR C ha0L hUL hip1
    have h1 := extLeft_bf_eternal_rest hNL lamL lamR a0L a0R UL UR C ha0L hUL hi2
    have hrad :
        bfHydrostaticRadiusLeft (extLeft NL lamL lamR UL UR (i - 1) 0)
            (extTopoLeft NL a0L a0R (i - 1)) (extTopoLeft NL a0L a0R i) =
          bfHydrostaticRadiusRight (extLeft NL lamL lamR UL UR i 0)
            (extTopoLeft NL a0L a0R (i - 1)) (extTopoLeft NL a0L a0R i) :=
      bfHydrostaticRadius_eternal_rest (h0.2.2.2.trans h1.2.2.2.symm)
    rw [twoCanalStepBFWB_fst_apply]
    dsimp only
    rw [conservativeUpdate_def,
      bfWBFluxLeft_eternal_rest α β ρ hNL hNR hL hR hLR a0L a0R UL UR C ha0L hUL hUR hi2,
      bfWBFluxLeft_eternal_rest α β ρ hNL hNR hL hR hLR a0L a0R UL UR C ha0L hUL hUR hip1,
      sub_add_cancel, hrad, extLeft_of_mem_Icc lamL lamR UL UR hi1 hi2]
    ext c; revert c; rw [Fin.forall_fin_two]
    refine ⟨by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        bfWellBalancedSource_zero, Matrix.cons_val_zero]; ring,
      by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        bfWellBalancedSource_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring⟩
  · obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hjm0 : 0 ≤ j - 1 := by omega
    have hj0 : 0 ≤ j := by omega
    have h1 := extRight_bf_eternal_rest NL hNR lamL lamR a0L a0R UL UR C ha0R hUR hj1
    have h2 := extRight_bf_eternal_rest NL hNR lamL lamR a0L a0R UL UR C ha0R hUR
      (by omega : 1 ≤ j + 1)
    have hrad :
        bfHydrostaticRadiusRight (extRight NL NR lamL lamR UL UR (j + 1) 0)
            (extTopoRight NL NR a0L a0R j) (extTopoRight NL NR a0L a0R (j + 1)) =
          bfHydrostaticRadiusLeft (extRight NL NR lamL lamR UL UR j 0)
            (extTopoRight NL NR a0L a0R j) (extTopoRight NL NR a0L a0R (j + 1)) :=
      (bfHydrostaticRadius_eternal_rest (h1.2.2.2.trans h2.2.2.2.symm)).symm
    rw [twoCanalStepBFWB_snd_apply]
    dsimp only
    rw [conservativeUpdate_def,
      bfWBFluxRight_eternal_rest α β ρ hNL hNR hL hR hLR a0L a0R UL UR C ha0R hUL hUR hj0,
      bfWBFluxRight_eternal_rest α β ρ hNL hNR hL hR hLR a0L a0R UL UR C ha0R hUL hUR hjm0,
      sub_add_cancel, hrad, extRight_of_mem_Icc NL lamL lamR UL UR hj1 hj2]
    ext c; revert c; rw [Fin.forall_fin_two]
    refine ⟨by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        bfWellBalancedSource_zero, Matrix.cons_val_zero]; ring,
      by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        bfWellBalancedSource_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring⟩

/-- Multi-step preservation of any eternal-rest state (`√a - √a₀ = C`, `q = 0`) under
`twoCanalIterBFWB` with time-varying `dt`, `lamL`, `lamR`. -/
theorem twoCanalIterBFWB_eternal_rest (α β ρ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (hL : ∀ n, lamL n ≠ 0) (hR : ∀ n, lamR n ≠ 0)
    (hLR : ∀ n, lamL n + lamR n ≠ 0) (a0L a0R : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (C : ℝ)
    (ha0L : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ a0L i)
    (ha0R : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ a0R j)
    (hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL₀ i 0 ∧ UL₀ i 1 = 0 ∧ Real.sqrt (UL₀ i 0) - Real.sqrt (a0L i) = C)
    (hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR₀ j 0 ∧ UR₀ j 1 = 0 ∧ Real.sqrt (UR₀ j 0) - Real.sqrt (a0R j) = C) (n : ℕ) :
    let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
    (∀ i ∈ Finset.Icc 1 NL, p.1 i = UL₀ i) ∧ (∀ j ∈ Finset.Icc 1 NR, p.2 j = UR₀ j) := by
  induction n with
  | zero =>
    dsimp only; rw [twoCanalIterBFWB_zero]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    dsimp only; rw [twoCanalIterBFWB_succ]
    set p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ k
    have hpL : ∀ i ∈ Finset.Icc 1 NL,
        0 ≤ p.1 i 0 ∧ p.1 i 1 = 0 ∧ Real.sqrt (p.1 i 0) - Real.sqrt (a0L i) = C :=
      fun i hi ↦ by rw [ih.1 i hi]; exact hUL i hi
    have hpR : ∀ j ∈ Finset.Icc 1 NR,
        0 ≤ p.2 j 0 ∧ p.2 j 1 = 0 ∧ Real.sqrt (p.2 j 0) - Real.sqrt (a0R j) = C :=
      fun j hj ↦ by rw [ih.2 j hj]; exact hUR j hj
    have hstep := twoCanalStepBFWB_eternal_rest α β ρ hNL hNR (dt k) dx (hL k) (hR k) (hLR k)
      a0L a0R p.1 p.2 C ha0L ha0R hpL hpR
    exact ⟨fun i hi ↦ (hstep.1 i hi).trans (ih.1 i hi),
      fun j hj ↦ (hstep.2 j hj).trans (ih.2 j hj)⟩

/-- Section 6.2.1 (`main_Tenna.tex:1267-1282`): exact `n`-step preservation of the "man at eternal
rest" benchmark (`β = 1e8`, `ρ = 1060`, circular cross-section `a₀ = π r²`, initial state
`(a₀, 0)ᵀ`) on both arteries. -/
theorem bf_man_at_eternal_rest_preserved (α : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (hL : ∀ n, lamL n ≠ 0) (hR : ∀ n, lamR n ≠ 0)
    (hLR : ∀ n, lamL n + lamR n ≠ 0) (rL rR : ℤ → ℝ)
    (hrL : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ rL i) (hrR : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ rR j) (n : ℕ) :
    let β := (1e8 : ℝ)
    let ρ := (1060 : ℝ)
    let a0L : ℤ → ℝ := fun i ↦ Real.pi * rL i ^ 2
    let a0R : ℤ → ℝ := fun j ↦ Real.pi * rR j ^ 2
    let UL₀ : ℤ → Fin 2 → ℝ := fun i ↦ ![a0L i, 0]
    let UR₀ : ℤ → Fin 2 → ℝ := fun j ↦ ![a0R j, 0]
    let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
    (∀ i ∈ Finset.Icc 1 NL,
        p.1 i = ![a0L i, 0] ∧ Real.sqrt (p.1 i 0) = Real.sqrt Real.pi * rL i) ∧
      (∀ j ∈ Finset.Icc 1 NR,
        p.2 j = ![a0R j, 0] ∧ Real.sqrt (p.2 j 0) = Real.sqrt Real.pi * rR j) := by
  intro β ρ a0L a0R UL₀ UR₀ p
  have ha0L : ∀ i ∈ Finset.Icc 1 NL, 0 ≤ a0L i := fun i _ ↦
    mul_nonneg Real.pi_pos.le (sq_nonneg _)
  have ha0R : ∀ j ∈ Finset.Icc 1 NR, 0 ≤ a0R j := fun j _ ↦
    mul_nonneg Real.pi_pos.le (sq_nonneg _)
  have hUL : ∀ i ∈ Finset.Icc 1 NL,
      0 ≤ UL₀ i 0 ∧ UL₀ i 1 = 0 ∧ Real.sqrt (UL₀ i 0) - Real.sqrt (a0L i) = 0 :=
    fun i hi ↦ ⟨ha0L i hi, rfl, sub_self _⟩
  have hUR : ∀ j ∈ Finset.Icc 1 NR,
      0 ≤ UR₀ j 0 ∧ UR₀ j 1 = 0 ∧ Real.sqrt (UR₀ j 0) - Real.sqrt (a0R j) = 0 :=
    fun j hj ↦ ⟨ha0R j hj, rfl, sub_self _⟩
  have hiter := twoCanalIterBFWB_eternal_rest α β ρ hNL hNR dx dt lamL lamR hL hR hLR a0L a0R
    UL₀ UR₀ 0 ha0L ha0R hUL hUR n
  refine ⟨fun i hi ↦ ⟨hiter.1 i hi, ?_⟩, fun j hj ↦ ⟨hiter.2 j hj, ?_⟩⟩
  · rw [hiter.1 i hi]
    simp only [UL₀, a0L, Matrix.cons_val_zero, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (hrL i hi)]
  · rw [hiter.2 j hj]
    simp only [UR₀, a0R, Matrix.cons_val_zero, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (hrR j hj)]

/-- Implicit arterial viscous friction step (`main_Tenna.tex:697`), updating `(a, q)ᵀ` via
`q^{n+1} = q^n / (1 + Δt · 2 (α / (α - 1)) ν / a^n)` when `a^n ≠ 0` and `![0, 0]` when
`a^n = 0`. -/
def bfImplicitFrictionStep (α ν dt : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if u 0 = 0 then ![0, 0] else ![u 0, u 1 / (1 + dt * (2 * (α / (α - 1)) * ν / u 0))]

theorem bfImplicitFrictionStep_def (α ν dt : ℝ) (u : Fin 2 → ℝ) :
    bfImplicitFrictionStep α ν dt u =
      if u 0 = 0 then ![0, 0] else ![u 0, u 1 / (1 + dt * (2 * (α / (α - 1)) * ν / u 0))] := by
  rfl

@[simp, grind =]
theorem bfImplicitFrictionStep_zero (α ν dt : ℝ) (u : Fin 2 → ℝ) :
    bfImplicitFrictionStep α ν dt u 0 = u 0 := by
  rw [bfImplicitFrictionStep_def]
  split_ifs with h
  · simp [h]
  · simp

@[simp, grind =]
theorem bfImplicitFrictionStep_one (α ν dt : ℝ) (u : Fin 2 → ℝ) :
    bfImplicitFrictionStep α ν dt u 1 =
      if u 0 = 0 then 0 else u 1 / (1 + dt * (2 * (α / (α - 1)) * ν / u 0)) := by
  rw [bfImplicitFrictionStep_def]
  split_ifs <;> simp

/-- Implicit arterial viscous friction (`main_Tenna.tex:697`) preserves zero-discharge states
(`q = 0`) identically. -/
theorem bfImplicitFrictionStep_eternal_rest (α ν dt : ℝ) {u : Fin 2 → ℝ} (hu1 : u 1 = 0) :
    bfImplicitFrictionStep α ν dt u = ![u 0, 0] := by
  rw [bfImplicitFrictionStep_def]
  split_ifs with hu0
  · simp [hu0]
  · simp [hu1]

/-- Kinetic energy dissipation `(1 / 2) q₊² / a₊ ≤ (1 / 2) q² / a` of the implicit viscous
friction step (`main_Tenna.tex:697`) for `1 < α`, `0 ≤ ν`, `0 ≤ dt`, and `0 < a`. -/
theorem bfImplicitFrictionStep_kineticEnergy_le {α ν dt : ℝ} (hα : 1 < α) (hν : 0 ≤ ν)
    (hdt : 0 ≤ dt) {u : Fin 2 → ℝ} (hu0 : 0 < u 0) :
    (1 / 2 : ℝ) * (bfImplicitFrictionStep α ν dt u) 1 ^ 2 /
        (bfImplicitFrictionStep α ν dt u) 0 ≤
      (1 / 2 : ℝ) * u 1 ^ 2 / u 0 := by
  rw [bfImplicitFrictionStep_zero, bfImplicitFrictionStep_one,
    ite_eq_right_iff.mpr (fun h ↦ (hu0.ne' h).elim)]
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hfrac : 0 ≤ dt * (2 * (α / (α - 1)) * ν / u 0) :=
    mul_nonneg hdt
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hα0.le hα1.le)) hν) hu0.le)
  set d := 1 + dt * (2 * (α / (α - 1)) * ν / u 0)
  have hd1 : 1 ≤ d := by linarith
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hq2 : (u 1 / d) ^ 2 ≤ u 1 ^ 2 := by
    rw [div_pow]
    exact div_le_self (sq_nonneg (u 1)) hd2
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 (by norm_num)) hu0.le

/-- Left-artery reference radius profile `R_ℓ(x, 0)` from Section 6.2.1
(`main_Tenna.tex:1269-1276`), with `R₀ = 4e-3`, `ΔR = 1e-3`, `x₁ = 1e-2`, `x₂ = 3.05e-2`,
`x₃ = 4.95e-2`, `x₄ = 7e-2`, `L = 0.14`, `x_c = L / 2`, defaulting to `R₀` outside `[0, x_c]`. -/
def bfBenchmarkRadiusLeft (x : ℝ) : ℝ :=
  let R₀ : ℝ := 4e-3
  let ΔR : ℝ := 1e-3
  let x₁ : ℝ := 1e-2
  let x₂ : ℝ := 3.05e-2
  let x₃ : ℝ := 4.95e-2
  let x₄ : ℝ := 7e-2
  let L : ℝ := 0.14
  let xc : ℝ := L / 2
  if 0 ≤ x ∧ x ≤ x₁ then R₀
  else if x₁ < x ∧ x < x₂ then
    R₀ + (ΔR / 2) * (Real.sin ((x - x₁) / (x₂ - x₁) * Real.pi - Real.pi / 2) + 1)
  else if x₂ ≤ x ∧ x ≤ x₃ then R₀ + ΔR
  else if x₃ < x ∧ x ≤ xc then
    R₀ + (ΔR / 2) * (Real.cos ((x - x₃) / (x₄ - x₃) * Real.pi) + 1)
  else R₀

theorem bfBenchmarkRadiusLeft_def (x : ℝ) :
    bfBenchmarkRadiusLeft x =
      let R₀ : ℝ := 4e-3
      let ΔR : ℝ := 1e-3
      let x₁ : ℝ := 1e-2
      let x₂ : ℝ := 3.05e-2
      let x₃ : ℝ := 4.95e-2
      let x₄ : ℝ := 7e-2
      let L : ℝ := 0.14
      let xc : ℝ := L / 2
      if 0 ≤ x ∧ x ≤ x₁ then R₀
      else if x₁ < x ∧ x < x₂ then
        R₀ + (ΔR / 2) * (Real.sin ((x - x₁) / (x₂ - x₁) * Real.pi - Real.pi / 2) + 1)
      else if x₂ ≤ x ∧ x ≤ x₃ then R₀ + ΔR
      else if x₃ < x ∧ x ≤ xc then
        R₀ + (ΔR / 2) * (Real.cos ((x - x₃) / (x₄ - x₃) * Real.pi) + 1)
      else R₀ := by
  rfl

/-- Right-artery reference radius profile `R_r(x, 0)` from Section 6.2.1
(`main_Tenna.tex:1278-1281`), with `R₀ = 4e-3`, `ΔR = 1e-3`, `x₃ = 4.95e-2`, `x₄ = 7e-2`,
`L = 0.14`, `x_c = L / 2`, defaulting to `R₀` outside `[x_c, L]`. -/
def bfBenchmarkRadiusRight (x : ℝ) : ℝ :=
  let R₀ : ℝ := 4e-3
  let ΔR : ℝ := 1e-3
  let x₃ : ℝ := 4.95e-2
  let x₄ : ℝ := 7e-2
  let L : ℝ := 0.14
  let xc : ℝ := L / 2
  if x₄ ≤ x ∧ x ≤ L then R₀
  else if xc ≤ x ∧ x < x₄ then
    R₀ + (ΔR / 2) * (Real.cos ((x - x₃) / (x₄ - x₃) * Real.pi) + 1)
  else R₀

theorem bfBenchmarkRadiusRight_def (x : ℝ) :
    bfBenchmarkRadiusRight x =
      let R₀ : ℝ := 4e-3
      let ΔR : ℝ := 1e-3
      let x₃ : ℝ := 4.95e-2
      let x₄ : ℝ := 7e-2
      let L : ℝ := 0.14
      let xc : ℝ := L / 2
      if x₄ ≤ x ∧ x ≤ L then R₀
      else if xc ≤ x ∧ x < x₄ then
        R₀ + (ΔR / 2) * (Real.cos ((x - x₃) / (x₄ - x₃) * Real.pi) + 1)
      else R₀ := by
  rfl

/-- Positivity `0 < R_ℓ(x, 0)` of the Section 6.2.1 left-artery benchmark radius profile. -/
theorem bfBenchmarkRadiusLeft_pos (x : ℝ) : 0 < bfBenchmarkRadiusLeft x := by
  rw [bfBenchmarkRadiusLeft_def]
  dsimp only
  split_ifs
  · norm_num
  · have hs := Real.neg_one_le_sin ((x - 1e-2) / (3.05e-2 - 1e-2) * Real.pi - Real.pi / 2)
    linarith
  · norm_num
  · have hc := Real.neg_one_le_cos ((x - 4.95e-2) / (7e-2 - 4.95e-2) * Real.pi)
    linarith
  · norm_num

/-- Positivity `0 < R_r(x, 0)` of the Section 6.2.1 right-artery benchmark radius profile. -/
theorem bfBenchmarkRadiusRight_pos (x : ℝ) : 0 < bfBenchmarkRadiusRight x := by
  rw [bfBenchmarkRadiusRight_def]
  dsimp only
  split_ifs
  · norm_num
  · have hc := Real.neg_one_le_cos ((x - 4.95e-2) / (7e-2 - 4.95e-2) * Real.pi)
    linarith
  · norm_num

/-- Section 6.2.1 (`main_Tenna.tex:1267-1282`): exact `n`-step preservation of the "man at eternal
rest" benchmark on the exact piecewise bottleneck radius profiles `bfBenchmarkRadiusLeft` and
`bfBenchmarkRadiusRight` evaluated at arbitrary grid points `xL, xR : ℤ → ℝ`. -/
theorem bf_man_at_eternal_rest_benchmark_preserved (α : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL)
    (hNR : 1 ≤ NR) (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (hL : ∀ n, lamL n ≠ 0)
    (hR : ∀ n, lamR n ≠ 0) (hLR : ∀ n, lamL n + lamR n ≠ 0) (xL xR : ℤ → ℝ) (n : ℕ) :
    let β := (1e8 : ℝ)
    let ρ := (1060 : ℝ)
    let a0L : ℤ → ℝ := fun i ↦ Real.pi * bfBenchmarkRadiusLeft (xL i) ^ 2
    let a0R : ℤ → ℝ := fun j ↦ Real.pi * bfBenchmarkRadiusRight (xR j) ^ 2
    let UL₀ : ℤ → Fin 2 → ℝ := fun i ↦ ![a0L i, 0]
    let UR₀ : ℤ → Fin 2 → ℝ := fun j ↦ ![a0R j, 0]
    let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
    (∀ i ∈ Finset.Icc 1 NL,
        p.1 i = ![a0L i, 0] ∧
          Real.sqrt (p.1 i 0) = Real.sqrt Real.pi * bfBenchmarkRadiusLeft (xL i)) ∧
      (∀ j ∈ Finset.Icc 1 NR,
        p.2 j = ![a0R j, 0] ∧
          Real.sqrt (p.2 j 0) = Real.sqrt Real.pi * bfBenchmarkRadiusRight (xR j)) :=
  bf_man_at_eternal_rest_preserved α hNL hNR dx dt lamL lamR hL hR hLR
    (fun i ↦ bfBenchmarkRadiusLeft (xL i)) (fun j ↦ bfBenchmarkRadiusRight (xR j))
    (fun i _ ↦ (bfBenchmarkRadiusLeft_pos (xL i)).le)
    (fun j _ ↦ (bfBenchmarkRadiusRight_pos (xR j)).le) n

end BloodFlowWellBalanced

end Papers.arxiv_2512_02989
