module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Koellermeier, Michael Redle, Manuel
   Torrilhon, "Moment Approximations to Magnetic Rotating Shallow Flows", arXiv:2511.23153,
   https://arxiv.org/abs/2511.23153. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Path-Conservative Central-Upwind Scheme, Exact Integrals, and Discrete Couplings

This module formalizes the numerical discretization of the 1-D MRSWME system and the 2-D
$y\zeta$ MRSW reference system (`\S 5.1`–`\S 5.2` of `MRSWME.tex`), reusing the canonical
central-upwind reconstruction/flux library (`PaperLib.NumericalAnalysis.FiniteVolume`) and the
Shu–Osher SSP-RK3 time-integration library (`PaperLib.NumericalAnalysis.TimeIntegration`).

## Main contents

1. **1-D PCCU semi-discretization, wave speeds, and SSP-RK3 preservation**
   (`\eqref{eq:PCCU}`–`\eqref{eq:minmod}`): `pccuSemiDiscreteRhs`, `speedPlus`, `speedMinus`,
   `cuFlux_consistent`, `hllStarFlux_consistent`, `pccu_constant_component_preserved`,
   `sspRK3_preserves_invariant_coord`, `pccu_sspRK3_preserves_constant_coord`,
   `sspRK3_cfl_stability`, and `sspRK3_cfl2D_stability`.
2. **Exact nonconservative cell and linear-path integrals** (`\eqref{eq:intQ}`):
   `noncons_cell_integral_const_h`, `noncons_cell_integral_varying_h`,
   `noncons_path_integral_const_h`, and `noncons_path_integral_varying_h`.
3. **2-D reference scheme, flux/jump errata, magnetic slope limiter, and vertical couplings**
   (`\eqref{eq:flux2D}`, `\eqref{eq:PCCU2D}`, `\eqref{eq:CUfluxz}`, `\eqref{eq:recB}`,
   `\eqref{eq:omega_rec}`–`\eqref{eq:mcC_rec}`):
   - 2-D fluxes `refFluxYPrinted`, `refFluxYRepaired`, `refFluxZ`, 2-D PCCU RHS
     `pccu2DSemiDiscreteRhs`, and `counterexample_eq_flux2D_hv_typo`.
   - Printed vertical CU flux `printedVerticalCUFlux` and
     `counterexample_eq_CUfluxz_jump_inconsistent`.
   - Slope-limited magnetic reconstruction `magLimiterSigma`, `hbReconN`, `hbReconS`
     (`magLimiterSigma_mem_Icc`, `abs_mul_magLimiterSigma_le`, `hbRecon_avg`, `hbRecon_slope`).
   - Discrete vertical velocity coupling `discreteHvmY`, `discreteHOmegaInterface`,
     `discreteOmegaInterface` (`discreteHOmegaInterface_zero`, `discreteHOmegaInterface_top`,
     `discreteHOmegaInterface_step`).
   - Repaired discrete magnetic vertical coupling `repairedHCCenter`, `repairedHC_U`,
     `repairedHC_D` (`repairedHC_D_zero`, `repairedHC_interface_continuous`,
     `repairedHC_local_div_free`, `repairedHC_trapezoid`) alongside `printedHCCenter` and
     `counterexample_eq_mcC_cen_discontinuous`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2511_23153

open NumericalAnalysis.FiniteVolume MeasureTheory intervalIntegral
open scoped BigOperators

public section

noncomputable section

/-! ### 1. 1-D PCCU Scheme, Wave Speeds, Consistency, and SSP-RK3 Preservation -/

section PCCU1D

/-- Semi-discrete 1-D path-conservative central-upwind (PCCU) right-hand side on a uniform grid
with cell width `dy`. Interface index `j` corresponds to `j + 1/2` and `j - 1` to `j - 1/2`. -/
def pccuSemiDiscreteRhs {m : ℕ} (dy : ℝ) (flux qCell qPath : ℤ → Fin m → ℝ)
    (sMinus sPlus : ℤ → ℝ) (j : ℤ) : Fin m → ℝ :=
  fun k ↦ -(1 / dy) * (flux j k - flux (j - 1) k - qCell j k -
    (sPlus (j - 1) / (sPlus (j - 1) - sMinus (j - 1))) * qPath (j - 1) k +
    (sMinus j / (sPlus j - sMinus j)) * qPath j k)
theorem pccuSemiDiscreteRhs_def {m : ℕ} (dy : ℝ) (flux qCell qPath : ℤ → Fin m → ℝ)
    (sMinus sPlus : ℤ → ℝ) (j : ℤ) :
    pccuSemiDiscreteRhs dy flux qCell qPath sMinus sPlus j =
      fun k ↦ -(1 / dy) * (flux j k - flux (j - 1) k - qCell j k -
        (sPlus (j - 1) / (sPlus (j - 1) - sMinus (j - 1))) * qPath (j - 1) k +
        (sMinus j / (sPlus j - sMinus j)) * qPath j k) := by rfl
@[simp, grind =] theorem pccuSemiDiscreteRhs_apply {m : ℕ} (dy : ℝ)
    (flux qCell qPath : ℤ → Fin m → ℝ) (sMinus sPlus : ℤ → ℝ) (j : ℤ) (k : Fin m) :
    pccuSemiDiscreteRhs dy flux qCell qPath sMinus sPlus j k =
      -(1 / dy) * (flux j k - flux (j - 1) k - qCell j k -
        (sPlus (j - 1) / (sPlus (j - 1) - sMinus (j - 1))) * qPath (j - 1) k +
        (sMinus j / (sPlus j - sMinus j)) * qPath j k) := by rfl

/-- When both nonconservative cell and path integrals vanish, `pccuSemiDiscreteRhs` reduces to the
conservative finite-volume right-hand side `cuSemiDiscreteRhs`. -/
theorem pccuSemiDiscreteRhs_eq_cuSemiDiscreteRhs {m : ℕ} (dy : ℝ)
    (flux : ℤ → Fin m → ℝ) (sMinus sPlus : ℤ → ℝ) (j : ℤ) :
    pccuSemiDiscreteRhs dy flux (fun _ _ ↦ 0) (fun _ _ ↦ 0) sMinus sPlus j =
      cuSemiDiscreteRhs dy flux j := by
  ext k
  simp [pccuSemiDiscreteRhs_apply, cuSemiDiscreteRhs_apply]

/-- Right-going one-sided local speed of propagation
$\max_i \{\lambda_i^L, \lambda_i^R, 0\}$. -/
def speedPlus {n : ℕ} (eigsL eigsR : Fin n → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i : Fin n ↦ max (eigsL i) (eigsR i))
theorem speedPlus_def {n : ℕ} (eigsL eigsR : Fin n → ℝ) :
    speedPlus eigsL eigsR =
      Finset.univ.fold max 0 (fun i : Fin n ↦ max (eigsL i) (eigsR i)) := by rfl

/-- Left-going one-sided local speed of propagation
$\min_i \{\lambda_i^L, \lambda_i^R, 0\}$. -/
def speedMinus {n : ℕ} (eigsL eigsR : Fin n → ℝ) : ℝ :=
  Finset.univ.fold min 0 (fun i : Fin n ↦ min (eigsL i) (eigsR i))
theorem speedMinus_def {n : ℕ} (eigsL eigsR : Fin n → ℝ) :
    speedMinus eigsL eigsR =
      Finset.univ.fold min 0 (fun i : Fin n ↦ min (eigsL i) (eigsR i)) := by rfl

private lemma le_fold_max_props {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    b ≤ s.fold max b f ∧ ∀ a ∈ s, f a ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | insert x t hx ih =>
    rw [Finset.fold_insert hx]
    refine ⟨ih.1.trans (le_max_right _ _), fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | hat
    · exact le_max_left _ _
    · exact (ih.2 a hat).trans (le_max_right _ _)

private lemma fold_min_le_props {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    s.fold min b f ≤ b ∧ ∀ a ∈ s, s.fold min b f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | insert x t hx ih =>
    rw [Finset.fold_insert hx]
    refine ⟨(min_le_right _ _).trans ih.1, fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | hat
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2 a hat)

/-- The right-going local propagation speed is nonnegative. -/
theorem speedPlus_nonneg {n : ℕ} (eigsL eigsR : Fin n → ℝ) :
    0 ≤ speedPlus eigsL eigsR := by
  rw [speedPlus_def]
  exact (le_fold_max_props Finset.univ 0 (fun i : Fin n ↦ max (eigsL i) (eigsR i))).1

/-- The left-going local propagation speed is nonpositive. -/
theorem speedMinus_nonpos {n : ℕ} (eigsL eigsR : Fin n → ℝ) :
    speedMinus eigsL eigsR ≤ 0 := by
  rw [speedMinus_def]
  exact (fold_min_le_props Finset.univ 0 (fun i : Fin n ↦ min (eigsL i) (eigsR i))).1

/-- Ordering between the left-going and right-going local wave speeds. -/
theorem speedMinus_le_speedPlus {n : ℕ} (eigsL eigsR : Fin n → ℝ) :
    speedMinus eigsL eigsR ≤ speedPlus eigsL eigsR :=
  (speedMinus_nonpos eigsL eigsR).trans (speedPlus_nonneg eigsL eigsR)

/-- Every left-state and right-state eigenvalue lies in `[speedMinus, speedPlus]`. -/
theorem eig_mem_Icc_speedMinus_speedPlus {n : ℕ} (eigsL eigsR : Fin n → ℝ) (i : Fin n) :
    eigsL i ∈ Set.Icc (speedMinus eigsL eigsR) (speedPlus eigsL eigsR) ∧
      eigsR i ∈ Set.Icc (speedMinus eigsL eigsR) (speedPlus eigsL eigsR) := by
  rw [speedMinus_def, speedPlus_def]
  have hmax :=
    (le_fold_max_props Finset.univ 0 (fun j : Fin n ↦ max (eigsL j) (eigsR j))).2 i
      (Finset.mem_univ i)
  have hmin :=
    (fold_min_le_props Finset.univ 0 (fun j : Fin n ↦ min (eigsL j) (eigsR j))).2 i
      (Finset.mem_univ i)
  exact ⟨⟨hmin.trans (min_le_left _ _), (le_max_left _ _).trans hmax⟩,
    ⟨hmin.trans (min_le_right _ _), (le_max_right _ _).trans hmax⟩⟩

/-- Consistency of the central-upwind numerical flux `cuFlux` on matching interface states. -/
theorem cuFlux_consistent {m : ℕ} {sMinus sPlus : ℝ} (hs : sMinus < sPlus)
    (u f : Fin m → ℝ) : cuFlux sMinus sPlus u u f f = f :=
  cuFlux_self hs.ne u f

/-- Consistency of the HLL/central-upwind numerical flux `hllStarFlux` (without anti-diffusion)
on matching interface states. -/
theorem hllStarFlux_consistent {m : ℕ} {sMinus sPlus : ℝ} (hs : sMinus < sPlus)
    (u f : Fin m → ℝ) : hllStarFlux sMinus sPlus u u f f = f :=
  hllStarFlux_self hs.ne u f

private lemma hllState_coord_const {m : ℕ} {sMinus sPlus c : ℝ} (hs : sMinus < sPlus)
    {uL uR fL fR : Fin m → ℝ} {k : Fin m}
    (huL : uL k = c) (huR : uR k = c) (hfL : fL k = 0) (hfR : fR k = 0) :
    hllState sMinus sPlus uL uR fL fR k = c := by
  have hne : sPlus - sMinus ≠ 0 := sub_ne_zero.mpr hs.ne'
  rw [hllState_def]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, huL, huR, hfL, hfR]
  field_simp [hne]
  ring

/-- Componentwise preservation of a spatially constant conservative variable (such as `hb_m` in
1-D MRSWME) under generalized minmod reconstruction, central-upwind flux evaluation, and the
PCCU semi-discrete right-hand side. -/
theorem pccu_constant_component_preserved {m : ℕ} (θ dy c : ℝ) (k : Fin m)
    (uBar : ℤ → Fin m → ℝ) (f : (Fin m → ℝ) → Fin m → ℝ)
    (qCell qPath : ℤ → Fin m → ℝ) (sMinus sPlus : ℤ → ℝ)
    (hconst : ∀ j : ℤ, uBar j k = c)
    (hs : ∀ j : ℤ, sMinus j < sPlus j)
    (hfN : ∀ j : ℤ,
      f (piGenMusclRightMinus θ (uBar (j - 1)) (uBar j) (uBar (j + 1))) k = 0)
    (hfS : ∀ j : ℤ,
      f (piGenMusclLeftPlus θ (uBar (j - 1)) (uBar j) (uBar (j + 1))) k = 0)
    (hqCell : ∀ j : ℤ, qCell j k = 0)
    (hqPath : ∀ j : ℤ, qPath j k = 0) :
    let uN : ℤ → Fin m → ℝ :=
      fun j ↦ piGenMusclRightMinus θ (uBar (j - 1)) (uBar j) (uBar (j + 1))
    let uS : ℤ → Fin m → ℝ :=
      fun j ↦ piGenMusclLeftPlus θ (uBar (j - 1)) (uBar j) (uBar (j + 1))
    let fluxCU : ℤ → Fin m → ℝ :=
      fun j ↦ cuFlux (sMinus j) (sPlus j) (uN j) (uS (j + 1)) (f (uN j)) (f (uS (j + 1)))
    let fluxHLL : ℤ → Fin m → ℝ :=
      fun j ↦ hllStarFlux (sMinus j) (sPlus j) (uN j) (uS (j + 1)) (f (uN j)) (f (uS (j + 1)))
    (∀ j : ℤ, uN j k = c ∧ uS j k = c) ∧
      (∀ j : ℤ, fluxCU j k = 0 ∧ fluxHLL j k = 0) ∧
      (∀ j : ℤ, pccuSemiDiscreteRhs dy fluxCU qCell qPath sMinus sPlus j k = 0) ∧
      (∀ j : ℤ, pccuSemiDiscreteRhs dy fluxHLL qCell qPath sMinus sPlus j k = 0) := by
  intro uN uS fluxCU fluxHLL
  have hrec : ∀ j : ℤ, uN j k = c ∧ uS j k = c := fun j ↦
    ⟨by simp only [uN, piGenMusclRightMinus_apply, hconst]; exact genMusclRightMinus_const θ c,
     by simp only [uS, piGenMusclLeftPlus_apply, hconst]; exact genMusclLeftPlus_const θ c⟩
  have hflux : ∀ j : ℤ, fluxCU j k = 0 ∧ fluxHLL j k = 0 := fun j ↦ by
    have huN := (hrec j).1
    have huS := (hrec (j + 1)).2
    have hfNj : f (uN j) k = 0 := hfN j
    have hfSjp1 : f (uS (j + 1)) k = 0 := hfS (j + 1)
    have hst := hllState_coord_const (hs j) huN huS hfNj hfSjp1
    have hQ : cuAntiDiffusion (sMinus j) (sPlus j) (uN j) (uS (j + 1))
        (f (uN j)) (f (uS (j + 1))) k = 0 := by
      rw [cuAntiDiffusion_apply, huN, huS, hst, sub_self, minmod_self]
    refine ⟨?_, ?_⟩
    · simp only [fluxCU, cuFlux_apply, hfNj, hfSjp1, huN, huS, hQ]
      ring
    · simp only [fluxHLL, hllStarFlux_def, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul, hfNj, hfSjp1, huN, huS]
      ring
  refine ⟨hrec, hflux, ?_, ?_⟩
  · intro j
    simp only [pccuSemiDiscreteRhs_apply, (hflux j).1, (hflux (j - 1)).1,
      hqCell j, hqPath (j - 1), hqPath j]
    ring
  · intro j
    simp only [pccuSemiDiscreteRhs_apply, (hflux j).2, (hflux (j - 1)).2,
      hqCell j, hqPath (j - 1), hqPath j]
    ring

private lemma shuOsherRK3Alpha_sum_eq_one_local {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    (∑ r : Fin i, shuOsherRK3Alpha i r) = 1 := by
  interval_cases i
  · rw [Fin.sum_univ_one]; exact show shuOsherRK3Alpha 1 0 = 1 by rfl
  · rw [Fin.sum_univ_two]
    have h0 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
    have h1 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
    rw [Fin.val_zero, Fin.val_one, h0, h1]; norm_num
  · rw [Fin.sum_univ_three]
    have h0 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
    have h1 : shuOsherRK3Alpha 3 1 = 0 := rfl
    have h2 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
    rw [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]; norm_num

/-- Any spatially constant coordinate `k` whose semi-discrete right-hand side vanishes on constant
profiles is preserved identically across all stages `0, 1, 2, 3` of the 3-stage SSP-RK3
time integrator. -/
theorem sspRK3_preserves_invariant_coord {m : ℕ}
    (L : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ) (Δt c : ℝ) (k : Fin m)
    (u₀ : ℤ → Fin m → ℝ) (hu₀ : ∀ j : ℤ, u₀ j k = c)
    (hL : ∀ u : ℤ → Fin m → ℝ, (∀ j : ℤ, u j k = c) → ∀ j : ℤ, L u j k = 0) :
    (∀ s ≤ 3, ∀ j : ℤ,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s j k = c) ∧
      (∀ j : ℤ,
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 j k = c) := by
  have hall : ∀ s ≤ 3, ∀ j : ℤ,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s j k = c := by
    intro s hs
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      cases s with
      | zero => intro j; rw [shuOsherStages_zero]; exact hu₀ j
      | succ r =>
        intro j
        rw [shuOsherStages_succ]
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ i : Fin (r + 1),
            shuOsherRK3Alpha (r + 1) i *
              shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i j k +
            Δt * shuOsherRK3Beta (r + 1) i *
              L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) j k =
            shuOsherRK3Alpha (r + 1) i * c := fun i ↦ by
          have hi := ih i i.isLt ((Nat.le_of_lt_succ i.isLt).trans (Nat.le_of_succ_le hs))
          rw [hi j, hL _ hi j, mul_zero, add_zero]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul,
          shuOsherRK3Alpha_sum_eq_one_local (Nat.succ_pos r) hs, one_mul]
  exact ⟨hall, hall 3 le_rfl⟩

/-- Combined 1-D PCCU + SSP-RK3 preservation of a spatially constant conservative component
(establishing discrete preservation of constant `hb_m` for all time stages). -/
theorem pccu_sspRK3_preserves_constant_coord {m : ℕ} (θ dy Δt c : ℝ) (k : Fin m)
    (u₀ : ℤ → Fin m → ℝ) (f : (Fin m → ℝ) → Fin m → ℝ)
    (qCellOp qPathOp : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ)
    (sMinusOp sPlusOp : (ℤ → Fin m → ℝ) → ℤ → ℝ)
    (hu₀ : ∀ j : ℤ, u₀ j k = c)
    (hs : ∀ u : ℤ → Fin m → ℝ, (∀ j : ℤ, u j k = c) → ∀ j : ℤ, sMinusOp u j < sPlusOp u j)
    (hf : ∀ v : Fin m → ℝ, v k = c → f v k = 0)
    (hqCell : ∀ u : ℤ → Fin m → ℝ, (∀ j : ℤ, u j k = c) → ∀ j : ℤ, qCellOp u j k = 0)
    (hqPath : ∀ u : ℤ → Fin m → ℝ, (∀ j : ℤ, u j k = c) → ∀ j : ℤ, qPathOp u j k = 0) :
    let L : (ℤ → Fin m → ℝ) → ℤ → Fin m → ℝ := fun u ↦
      let uN := fun j ↦ piGenMusclRightMinus θ (u (j - 1)) (u j) (u (j + 1))
      let uS := fun j ↦ piGenMusclLeftPlus θ (u (j - 1)) (u j) (u (j + 1))
      let flux := fun j ↦
        cuFlux (sMinusOp u j) (sPlusOp u j) (uN j) (uS (j + 1)) (f (uN j)) (f (uS (j + 1)))
      pccuSemiDiscreteRhs dy flux (qCellOp u) (qPathOp u) (sMinusOp u) (sPlusOp u)
    ∀ s ≤ 3, ∀ j : ℤ,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s j k = c := by
  intro L
  refine (sspRK3_preserves_invariant_coord L Δt c k u₀ hu₀ ?_).1
  intro u hu
  have hrecN : ∀ j : ℤ,
      piGenMusclRightMinus θ (u (j - 1)) (u j) (u (j + 1)) k = c := fun j ↦ by
    rw [piGenMusclRightMinus_apply, hu, hu, hu]; exact genMusclRightMinus_const θ c
  have hrecS : ∀ j : ℤ,
      piGenMusclLeftPlus θ (u (j - 1)) (u j) (u (j + 1)) k = c := fun j ↦ by
    rw [piGenMusclLeftPlus_apply, hu, hu, hu]; exact genMusclLeftPlus_const θ c
  exact (pccu_constant_component_preserved θ dy c k u f (qCellOp u) (qPathOp u)
    (sMinusOp u) (sPlusOp u) hu (hs u hu) (fun j ↦ hf _ (hrecN j))
    (fun j ↦ hf _ (hrecS j)) (hqCell u hu) (hqPath u hu)).2.2.1

/-- 1-D CFL strong-stability preservation for 3-stage SSP-RK3: under `Δt ≤ ν * (dy / sMax)` with
`ν ≤ 1 / 2`, every stage preserves any convex functional `J` stabilized by forward Euler up to
`τ_FE = (1 / 2) * (dy / sMax)`. -/
theorem sspRK3_cfl_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {dy sMax ν Δt : ℝ} (u₀ : V)
    (hdy : 0 < dy) (hsMax : 0 < sMax) (hν : ν ≤ 1 / 2)
    (hΔt_nonneg : 0 ≤ Δt) (hcfl : Δt ≤ ν * (dy / sMax))
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 ((1 / 2) * (dy / sMax)), ∀ u : V,
      J (forwardEulerStep L τ u) ≤ J u) :
    (∀ i ≤ 3, J (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) ≤ J u₀) ∧
      J (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3) ≤ J u₀ :=
  shuOsherRK3_strong_stability u₀ hJ hFE hΔt_nonneg
    (hcfl.trans (mul_le_mul_of_nonneg_right hν (div_nonneg hdy.le hsMax.le)))

/-- 2-D CFL strong-stability preservation for 3-stage SSP-RK3 under
`Δt ≤ min (ν * dy / sMaxY) (ν * dz / sMaxZ)` with `ν ≤ 1 / 2`. -/
theorem sspRK3_cfl2D_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {dy dz sMaxY sMaxZ ν Δt : ℝ} (u₀ : V)
    (hdy : 0 < dy) (hdz : 0 < dz) (hsY : 0 < sMaxY) (hsZ : 0 < sMaxZ) (hν : ν ≤ 1 / 2)
    (hΔt_nonneg : 0 ≤ Δt) (hcfl : Δt ≤ min (ν * dy / sMaxY) (ν * dz / sMaxZ))
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 (min ((1 / 2) * dy / sMaxY) ((1 / 2) * dz / sMaxZ)), ∀ u : V,
      J (forwardEulerStep L τ u) ≤ J u) :
    (∀ i ≤ 3, J (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) ≤ J u₀) ∧
      J (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3) ≤ J u₀ := by
  have hY : ν * dy / sMaxY ≤ (1 / 2) * dy / sMaxY :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hν hdy.le) hsY.le
  have hZ : ν * dz / sMaxZ ≤ (1 / 2) * dz / sMaxZ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hν hdz.le) hsZ.le
  exact shuOsherRK3_strong_stability u₀ hJ hFE hΔt_nonneg (hcfl.trans (min_le_min hY hZ))

end PCCU1D

/-! ### 2. Exact Nonconservative Cell and Linear-Path Integrals -/

section NonconservativeIntegrals

/-- Exact evaluation of the nonconservative cell integral over `[y_j - dy/2, y_j + dy/2]` when the
reconstructed height slope vanishes (`h_y = 0`). -/
theorem noncons_cell_integral_const_h {y_j dy h_bar h_y χ_bar χ_y ψ_y : ℝ}
    (hhy : h_y = 0) (hh : h_bar ≠ 0) :
    ∫ y in (y_j - dy / 2)..(y_j + dy / 2),
      ((χ_bar + χ_y * (y - y_j)) / (h_bar + h_y * (y - y_j))) * ψ_y =
      (χ_bar / h_bar) * ψ_y * dy := by
  subst hhy
  let F : ℝ → ℝ := fun y ↦
    ((χ_bar * (y - y_j) + (χ_y / 2) * (y - y_j) ^ 2) / h_bar) * ψ_y
  have hderiv : ∀ y ∈ Set.uIcc (y_j - dy / 2) (y_j + dy / 2),
      HasDerivAt F (((χ_bar + χ_y * (y - y_j)) / (h_bar + 0 * (y - y_j))) * ψ_y) y := by
    intro y _
    have h1 : HasDerivAt (fun t ↦ t - y_j) 1 y := (hasDerivAt_id y).sub_const y_j
    have hF : HasDerivAt F
        (((χ_bar * 1 + (χ_y / 2) * ((2 : ℕ) * (y - y_j) ^ (2 - 1) * 1)) / h_bar) * ψ_y) y :=
      (((h1.const_mul χ_bar).add
        ((h1.pow 2).const_mul (χ_y / 2))).div_const h_bar).mul_const ψ_y
    refine hF.congr_deriv ?_
    simp only [zero_mul, add_zero, Nat.cast_ofNat]; field_simp; ring
  have hint : IntervalIntegrable
      (fun y ↦ ((χ_bar + χ_y * (y - y_j)) / (h_bar + 0 * (y - y_j))) * ψ_y)
      volume (y_j - dy / 2) (y_j + dy / 2) := by
    have hcont : Continuous (fun y ↦ ((χ_bar + χ_y * (y - y_j)) / h_bar) * ψ_y) := by fun_prop
    exact (hcont.congr fun y ↦ by ring_nf).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; field_simp; ring

private lemma affine_pos_on_cell {y_j dy h_bar h_y y : ℝ} (hdy : 0 < dy)
    (hhS : 0 < h_bar - (dy / 2) * h_y) (hhN : 0 < h_bar + (dy / 2) * h_y)
    (hy : y ∈ Set.uIcc (y_j - dy / 2) (y_j + dy / 2)) :
    0 < h_bar + h_y * (y - y_j) := by
  rw [Set.uIcc_of_le (by linarith : y_j - dy / 2 ≤ y_j + dy / 2)] at hy
  rcases le_or_gt 0 h_y with hnn | hneg
  · linarith [mul_le_mul_of_nonneg_left (show -dy / 2 ≤ y - y_j by linarith [hy.1]) hnn]
  · linarith [mul_le_mul_of_nonpos_left (show y - y_j ≤ dy / 2 by linarith [hy.2]) hneg.le]

/-- Exact evaluation of the nonconservative cell integral over `[y_j - dy/2, y_j + dy/2]` when the
reconstructed height slope is nonzero (`h_y ≠ 0`) and both cell-edge heights are positive. -/
theorem noncons_cell_integral_varying_h {y_j dy h_bar h_y χ_bar χ_y ψ_y : ℝ}
    (hdy : 0 < dy) (hhy : h_y ≠ 0)
    (hhS : 0 < h_bar - (dy / 2) * h_y) (hhN : 0 < h_bar + (dy / 2) * h_y) :
    ∫ y in (y_j - dy / 2)..(y_j + dy / 2),
      ((χ_bar + χ_y * (y - y_j)) / (h_bar + h_y * (y - y_j))) * ψ_y =
      (ψ_y / h_y) * ((χ_bar - (χ_y / h_y) * h_bar) *
        Real.log |(h_bar + (dy / 2) * h_y) / (h_bar - (dy / 2) * h_y)| + χ_y * dy) := by
  let F : ℝ → ℝ := fun y ↦
    (ψ_y / h_y) * ((χ_bar - (χ_y / h_y) * h_bar) * Real.log (h_bar + h_y * (y - y_j)) +
      χ_y * (y - y_j))
  have hpos : ∀ y ∈ Set.uIcc (y_j - dy / 2) (y_j + dy / 2),
      0 < h_bar + h_y * (y - y_j) := fun y hy ↦ affine_pos_on_cell hdy hhS hhN hy
  have hderiv : ∀ y ∈ Set.uIcc (y_j - dy / 2) (y_j + dy / 2),
      HasDerivAt F (((χ_bar + χ_y * (y - y_j)) / (h_bar + h_y * (y - y_j))) * ψ_y) y := by
    intro y hy
    have hne : h_bar + h_y * (y - y_j) ≠ 0 := (hpos y hy).ne'
    have h1 : HasDerivAt (fun t ↦ t - y_j) 1 y := (hasDerivAt_id y).sub_const y_j
    have hlog := (((h1.const_mul h_y).const_add h_bar).log hne).const_mul
      (χ_bar - (χ_y / h_y) * h_bar)
    have hF : HasDerivAt F
        ((ψ_y / h_y) * ((χ_bar - (χ_y / h_y) * h_bar) *
          ((h_y * 1) / (h_bar + h_y * (y - y_j))) + χ_y * 1)) y :=
      (hlog.add (h1.const_mul χ_y)).const_mul (ψ_y / h_y)
    refine hF.congr_deriv ?_
    generalize hD : h_bar + h_y * (y - y_j) = D at hne ⊢
    field_simp; rw [← hD]; ring
  have hint : IntervalIntegrable
      (fun y ↦ ((χ_bar + χ_y * (y - y_j)) / (h_bar + h_y * (y - y_j))) * ψ_y)
      volume (y_j - dy / 2) (y_j + dy / 2) :=
    (((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun y hy ↦ (hpos y hy).ne').mul continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [show h_bar + h_y * (y_j + dy / 2 - y_j) = h_bar + (dy / 2) * h_y by ring,
    show h_bar + h_y * (y_j - dy / 2 - y_j) = h_bar - (dy / 2) * h_y by ring,
    ← show Real.log (h_bar + (dy / 2) * h_y) - Real.log (h_bar - (dy / 2) * h_y) =
      Real.log |(h_bar + (dy / 2) * h_y) / (h_bar - (dy / 2) * h_y)| by
        rw [← Real.log_div hhN.ne' hhS.ne', abs_of_pos (div_pos hhN hhS)]]
  ring

/-- Exact evaluation of the linear-path integral over `[0, 1]` when the height jump across the
interface vanishes (`h_S - h_N = 0`). -/
theorem noncons_path_integral_const_h {h_N h_S χ_N χ_S ψ_N ψ_S : ℝ}
    (hdh : h_S - h_N = 0) (hhN : h_N ≠ 0) :
    ∫ s in (0 : ℝ)..1,
      ((χ_N + s * (χ_S - χ_N)) / (h_N + s * (h_S - h_N))) * (ψ_S - ψ_N) =
      (1 / 2) * (1 / h_N) * (χ_S + χ_N) * (ψ_S - ψ_N) := by
  let F : ℝ → ℝ := fun s ↦
    ((χ_N * s + (χ_S - χ_N) * (s ^ 2 / 2)) / h_N) * (ψ_S - ψ_N)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F
        (((χ_N + s * (χ_S - χ_N)) / (h_N + s * (h_S - h_N))) * (ψ_S - ψ_N)) s := by
    intro s _
    have hF : HasDerivAt F
        (((χ_N * 1 + (χ_S - χ_N) * (((2 : ℕ) * s ^ (2 - 1)) / 2)) / h_N) * (ψ_S - ψ_N)) s :=
      ((((hasDerivAt_id s).const_mul χ_N).add
        (((hasDerivAt_pow 2 s).div_const 2).const_mul (χ_S - χ_N))).div_const h_N).mul_const
        (ψ_S - ψ_N)
    refine hF.congr_deriv ?_
    rw [hdh]; simp only [mul_zero, add_zero, Nat.cast_ofNat]; field_simp; ring
  have hint : IntervalIntegrable
      (fun s ↦ ((χ_N + s * (χ_S - χ_N)) / (h_N + s * (h_S - h_N))) * (ψ_S - ψ_N))
      volume (0 : ℝ) 1 := by
    have hcont : Continuous
        (fun s : ℝ ↦ ((χ_N + s * (χ_S - χ_N)) / h_N) * (ψ_S - ψ_N)) := by fun_prop
    exact (hcont.congr fun s ↦ by rw [hdh]; ring_nf).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; field_simp; ring

/-- Exact evaluation of the linear-path integral over `[0, 1]` when the height jump across the
interface is nonzero (`h_S - h_N ≠ 0`) and both interface heights are positive. -/
theorem noncons_path_integral_varying_h {h_N h_S χ_N χ_S ψ_N ψ_S : ℝ}
    (hdh : h_S - h_N ≠ 0) (hhN : 0 < h_N) (hhS : 0 < h_S) :
    ∫ s in (0 : ℝ)..1,
      ((χ_N + s * (χ_S - χ_N)) / (h_N + s * (h_S - h_N))) * (ψ_S - ψ_N) =
      ((ψ_S - ψ_N) / (h_S - h_N)) *
        (((χ_N * (h_S - h_N) - h_N * (χ_S - χ_N)) / (h_S - h_N)) *
          Real.log |h_S / h_N| + (χ_S - χ_N)) := by
  set dh : ℝ := h_S - h_N
  set dχ : ℝ := χ_S - χ_N
  set dψ : ℝ := ψ_S - ψ_N
  let F : ℝ → ℝ := fun s ↦
    (dψ / dh) * (((χ_N * dh - h_N * dχ) / dh) * Real.log (h_N + s * dh) + dχ * s)
  have hpos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < h_N + s * dh := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    rw [show h_N + s * dh = (1 - s) * h_N + s * h_S by simp only [dh]; ring]
    rcases hs.1.eq_or_lt with h0 | hspos
    · rw [← h0]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) hhN.le) (mul_pos hspos hhS)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (((χ_N + s * dχ) / (h_N + s * dh)) * dψ) s := by
    intro s hs
    have hne : h_N + s * dh ≠ 0 := (hpos s hs).ne'
    have hlog := ((((hasDerivAt_id s).mul_const dh).const_add h_N).log hne).const_mul
      ((χ_N * dh - h_N * dχ) / dh)
    have hF : HasDerivAt F
        ((dψ / dh) * (((χ_N * dh - h_N * dχ) / dh) * ((1 * dh) / (h_N + s * dh)) + dχ * 1)) s :=
      (hlog.add ((hasDerivAt_id s).const_mul dχ)).const_mul (dψ / dh)
    refine hF.congr_deriv ?_
    generalize hD : h_N + s * dh = D at hne ⊢
    field_simp; rw [← hD]; ring
  have hint : IntervalIntegrable
      (fun s ↦ ((χ_N + s * dχ) / (h_N + s * dh)) * dψ) volume (0 : ℝ) 1 :=
    (((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun s hs ↦ (hpos s hs).ne').mul continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [show h_N + 1 * dh = h_S by simp only [dh]; ring, show h_N + 0 * dh = h_N by ring,
    ← show Real.log h_S - Real.log h_N = Real.log |h_S / h_N| by
        rw [← Real.log_div hhS.ne' hhN.ne', abs_of_pos (div_pos hhS hhN)]]
  ring

end NonconservativeIntegrals

/-! ### 3. 2-D Reference Scheme: Flux/Jump Errata, Magnetic Limiter, and Vertical Couplings -/

section ReferenceScheme2D

/-- Printed $y$-direction physical flux vector for the 2-D reference system, containing the
`h * u ^ 2` typo in the `hv` momentum entry. -/
def refFluxYPrinted (g h u v a b : ℝ) : Fin 5 → ℝ :=
  ![h * v, h * u * v - h * a * b, h * u ^ 2 + (g / 2) * h ^ 2 - h * b ^ 2,
    h * a * v - h * b * u, 0]
theorem refFluxYPrinted_def (g h u v a b : ℝ) :
    refFluxYPrinted g h u v a b =
      ![h * v, h * u * v - h * a * b, h * u ^ 2 + (g / 2) * h ^ 2 - h * b ^ 2,
        h * a * v - h * b * u, 0] := by rfl

/-- Repaired $y$-direction physical flux vector for the 2-D reference system, using `h * v ^ 2`
in the `hv` momentum entry. -/
def refFluxYRepaired (g h u v a b : ℝ) : Fin 5 → ℝ :=
  ![h * v, h * u * v - h * a * b, h * v ^ 2 + (g / 2) * h ^ 2 - h * b ^ 2,
    h * a * v - h * b * u, 0]
theorem refFluxYRepaired_def (g h u v a b : ℝ) :
    refFluxYRepaired g h u v a b =
      ![h * v, h * u * v - h * a * b, h * v ^ 2 + (g / 2) * h ^ 2 - h * b ^ 2,
        h * a * v - h * b * u, 0] := by rfl

/-- Vertical ($\zeta$-direction) physical flux vector for the 2-D reference system. -/
def refFluxZ (h u v a b ω C : ℝ) : Fin 5 → ℝ :=
  ![h * ω, h * u * ω - h * a * C, h * v * ω - h * b * C,
    h * a * ω - h * u * C, h * b * ω - h * v * C]
theorem refFluxZ_def (h u v a b ω C : ℝ) :
    refFluxZ h u v a b ω C =
      ![h * ω, h * u * ω - h * a * C, h * v * ω - h * b * C,
        h * a * ω - h * u * C, h * b * ω - h * v * C] := by rfl

/-- Counterexample showing that the printed `hv`-flux entry `h * u^2 + (g/2) * h^2 - h * b^2`
disagrees with the true `hv`-flux entry `h * v^2 + (g/2) * h^2 - h * b^2` at
`(g, h, u, v, a, b) = (1, 1, 0, 1, 0, 0)`. -/
theorem counterexample_eq_flux2D_hv_typo :
    refFluxYPrinted 1 1 0 1 0 0 2 ≠ refFluxYRepaired 1 1 0 1 0 0 2 ∧
      refFluxYPrinted 1 1 0 1 0 0 2 = 1 / 2 ∧
      refFluxYRepaired 1 1 0 1 0 0 2 = 3 / 2 := by
  have hp : refFluxYPrinted 1 1 0 1 0 0 2 = 1 / 2 := by
    rw [refFluxYPrinted_def]; norm_num [Matrix.cons_val_two]
  have hr : refFluxYRepaired 1 1 0 1 0 0 2 = 3 / 2 := by
    rw [refFluxYRepaired_def]; norm_num [Matrix.cons_val_two]
  exact ⟨by rw [hp, hr]; norm_num, hp, hr⟩

/-- Semi-discrete 2-D PCCU right-hand side on a uniform $y\zeta$-mesh with cell dimensions
`(dy, dz)`, decomposed into horizontal (`y`) and vertical (`ζ`) 1-D PCCU contributions. -/
def pccu2DSemiDiscreteRhs {m : ℕ} (dy dz : ℝ)
    (fluxY fluxZ qCellY qCellZ qPathY qPathZ : ℤ → ℤ → Fin m → ℝ)
    (sMinusY sPlusY sMinusZ sPlusZ : ℤ → ℤ → ℝ) (j k : ℤ) : Fin m → ℝ :=
  pccuSemiDiscreteRhs dy (fun i ↦ fluxY i k) (fun i ↦ qCellY i k) (fun i ↦ qPathY i k)
      (fun i ↦ sMinusY i k) (fun i ↦ sPlusY i k) j +
    pccuSemiDiscreteRhs dz (fun ℓ ↦ fluxZ j ℓ) (fun ℓ ↦ qCellZ j ℓ) (fun ℓ ↦ qPathZ j ℓ)
      (fun ℓ ↦ sMinusZ j ℓ) (fun ℓ ↦ sPlusZ j ℓ) k
theorem pccu2DSemiDiscreteRhs_def {m : ℕ} (dy dz : ℝ)
    (fluxY fluxZ qCellY qCellZ qPathY qPathZ : ℤ → ℤ → Fin m → ℝ)
    (sMinusY sPlusY sMinusZ sPlusZ : ℤ → ℤ → ℝ) (j k : ℤ) :
    pccu2DSemiDiscreteRhs dy dz fluxY fluxZ qCellY qCellZ qPathY qPathZ
        sMinusY sPlusY sMinusZ sPlusZ j k =
      pccuSemiDiscreteRhs dy (fun i ↦ fluxY i k) (fun i ↦ qCellY i k) (fun i ↦ qPathY i k)
          (fun i ↦ sMinusY i k) (fun i ↦ sPlusY i k) j +
        pccuSemiDiscreteRhs dz (fun ℓ ↦ fluxZ j ℓ) (fun ℓ ↦ qCellZ j ℓ) (fun ℓ ↦ qPathZ j ℓ)
          (fun ℓ ↦ sMinusZ j ℓ) (fun ℓ ↦ sPlusZ j ℓ) k := by rfl
@[simp, grind =] theorem pccu2DSemiDiscreteRhs_apply {m : ℕ} (dy dz : ℝ)
    (fluxY fluxZ qCellY qCellZ qPathY qPathZ : ℤ → ℤ → Fin m → ℝ)
    (sMinusY sPlusY sMinusZ sPlusZ : ℤ → ℤ → ℝ) (j k : ℤ) (c : Fin m) :
    pccu2DSemiDiscreteRhs dy dz fluxY fluxZ qCellY qCellZ qPathY qPathZ
        sMinusY sPlusY sMinusZ sPlusZ j k c =
      pccuSemiDiscreteRhs dy (fun i ↦ fluxY i k) (fun i ↦ qCellY i k) (fun i ↦ qPathY i k)
          (fun i ↦ sMinusY i k) (fun i ↦ sPlusY i k) j c +
        pccuSemiDiscreteRhs dz (fun ℓ ↦ fluxZ j ℓ) (fun ℓ ↦ qCellZ j ℓ) (fun ℓ ↦ qPathZ j ℓ)
          (fun ℓ ↦ sMinusZ j ℓ) (fun ℓ ↦ sPlusZ j ℓ) k c := by rfl

/-- Printed vertical central-upwind numerical flux using the swapped cell-edge jump
`uK1U - uKD` instead of the interface jump `uK1D - uKU`. -/
def printedVerticalCUFlux {m : ℕ} (sMinus sPlus : ℝ)
    (uKD uK1U fKU fK1D : Fin m → ℝ) : Fin m → ℝ :=
  (sPlus / (sPlus - sMinus)) • fKU - (sMinus / (sPlus - sMinus)) • fK1D +
    ((sPlus * sMinus) / (sPlus - sMinus)) • (uK1U - uKD)
theorem printedVerticalCUFlux_def {m : ℕ} (sMinus sPlus : ℝ)
    (uKD uK1U fKU fK1D : Fin m → ℝ) :
    printedVerticalCUFlux sMinus sPlus uKD uK1U fKU fK1D =
      (sPlus / (sPlus - sMinus)) • fKU - (sMinus / (sPlus - sMinus)) • fK1D +
        ((sPlus * sMinus) / (sPlus - sMinus)) • (uK1U - uKD) := by rfl
@[simp, grind =] theorem printedVerticalCUFlux_apply {m : ℕ} (sMinus sPlus : ℝ)
    (uKD uK1U fKU fK1D : Fin m → ℝ) (i : Fin m) :
    printedVerticalCUFlux sMinus sPlus uKD uK1U fKU fK1D i =
      (sPlus / (sPlus - sMinus)) * fKU i - (sMinus / (sPlus - sMinus)) * fK1D i +
        ((sPlus * sMinus) / (sPlus - sMinus)) * (uK1U i - uKD i) := by rfl

/-- Counterexample demonstrating inconsistency of the printed vertical central-upwind jump term
on a continuous linear profile with interface value `uStar` and nonzero slope `s`: the canonical
central-upwind flux recovers `fStar`, whereas the printed jump adds a nonzero spurious term
`(sPlus * sMinus / (sPlus - sMinus)) * (2 * dz * s)`. -/
theorem counterexample_eq_CUfluxz_jump_inconsistent {m : ℕ}
    {sMinus sPlus dz : ℝ} (hsM : sMinus < 0) (hsP : 0 < sPlus) (hdz : 0 < dz)
    (uStar fStar s : Fin m → ℝ) {i : Fin m} (hsi : s i ≠ 0) :
    cuFlux sMinus sPlus uStar uStar fStar fStar = fStar ∧
      hllStarFlux sMinus sPlus uStar uStar fStar fStar = fStar ∧
      printedVerticalCUFlux sMinus sPlus (uStar - dz • s) (uStar + dz • s) fStar fStar =
        fStar + ((sPlus * sMinus) / (sPlus - sMinus)) • ((2 * dz) • s) ∧
      printedVerticalCUFlux sMinus sPlus (uStar - dz • s) (uStar + dz • s) fStar fStar i ≠
        fStar i := by
  have hs : sMinus < sPlus := hsM.trans hsP
  have hne : sPlus - sMinus ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hformula :
      printedVerticalCUFlux sMinus sPlus (uStar - dz • s) (uStar + dz • s) fStar fStar =
        fStar + ((sPlus * sMinus) / (sPlus - sMinus)) • ((2 * dz) • s) := by
    ext j
    simp only [printedVerticalCUFlux_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp
    ring
  refine ⟨cuFlux_consistent hs uStar fStar, hllStarFlux_consistent hs uStar fStar, hformula, ?_⟩
  rw [hformula]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  intro heq
  have hzero : (sPlus * sMinus) / (sPlus - sMinus) * (2 * dz * s i) = 0 := by linarith
  have hcoeff : (sPlus * sMinus) / (sPlus - sMinus) ≠ 0 :=
    div_ne_zero (mul_ne_zero hsP.ne' hsM.ne) hne
  exact mul_ne_zero hcoeff (mul_ne_zero (mul_ne_zero (by norm_num) hdz.ne') hsi) hzero

/-- Magnetic slope limiter factor `σ` controlling the locally divergence-free $y$-reconstruction
of `hb` from the evolved derivative `B` and the generalized minmod slope `hb_y`. -/
def magLimiterSigma (hb_y B : ℝ) : ℝ :=
  if 0 < hb_y * B then min 1 (hb_y / B) else 0
theorem magLimiterSigma_def (hb_y B : ℝ) :
    magLimiterSigma hb_y B = if 0 < hb_y * B then min 1 (hb_y / B) else 0 := by rfl

/-- Right (north) reconstructed interface value of `hb` using the slope-limited magnetic slope. -/
def hbReconN (hb_bar dy B hb_y : ℝ) : ℝ :=
  hb_bar + (dy / 2) * (B * magLimiterSigma hb_y B)
theorem hbReconN_def (hb_bar dy B hb_y : ℝ) :
    hbReconN hb_bar dy B hb_y = hb_bar + (dy / 2) * (B * magLimiterSigma hb_y B) := by rfl

/-- Left (south) reconstructed interface value of `hb` using the slope-limited magnetic slope. -/
def hbReconS (hb_bar dy B hb_y : ℝ) : ℝ :=
  hb_bar - (dy / 2) * (B * magLimiterSigma hb_y B)
theorem hbReconS_def (hb_bar dy B hb_y : ℝ) :
    hbReconS hb_bar dy B hb_y = hb_bar - (dy / 2) * (B * magLimiterSigma hb_y B) := by rfl

/-- The magnetic limiter factor `magLimiterSigma` always lies in `[0, 1]`. -/
theorem magLimiterSigma_mem_Icc (hb_y B : ℝ) :
    magLimiterSigma hb_y B ∈ Set.Icc 0 1 := by
  rw [magLimiterSigma_def]
  split_ifs with hpos
  · have hdiv : 0 < hb_y / B := by
      rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos h1 h2
      · exact div_pos_of_neg_of_neg h1 h2
    exact ⟨le_min (by norm_num) hdiv.le, min_le_left _ _⟩
  · exact ⟨le_refl 0, by norm_num⟩

/-- The limited magnetic slope `B * magLimiterSigma hb_y B` is bounded in magnitude by `|hb_y|`. -/
theorem abs_mul_magLimiterSigma_le (hb_y B : ℝ) :
    |B * magLimiterSigma hb_y B| ≤ |hb_y| := by
  have hmem := magLimiterSigma_mem_Icc hb_y B
  rw [abs_mul, abs_of_nonneg hmem.1, magLimiterSigma_def]
  split_ifs with hpos
  · have hstep : |B| * min 1 (hb_y / B) ≤ |B| * (hb_y / B) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg B)
    have heq : |B| * (hb_y / B) = |hb_y| := by
      rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h2, abs_of_pos h1, mul_div_cancel₀ _ h2.ne']
      · rw [abs_of_neg h2, abs_of_neg h1, neg_mul, mul_div_cancel₀ _ h2.ne]
    exact hstep.trans_eq heq
  · simp [abs_nonneg]

/-- The limited magnetic slope is also bounded in magnitude by `|B|`. -/
theorem abs_mul_magLimiterSigma_le_abs_B (hb_y B : ℝ) :
    |B * magLimiterSigma hb_y B| ≤ |B| := by
  have hmem := magLimiterSigma_mem_Icc hb_y B
  rw [abs_mul, abs_of_nonneg hmem.1]
  exact mul_le_of_le_one_right (abs_nonneg B) hmem.2

/-- Exact cell-average conservation of the slope-limited `hb` reconstruction. -/
theorem hbRecon_avg (hb_bar dy B hb_y : ℝ) :
    (hbReconN hb_bar dy B hb_y + hbReconS hb_bar dy B hb_y) / 2 = hb_bar := by
  rw [hbReconN_def, hbReconS_def]; ring

/-- The discrete slope across cell `dy ≠ 0` of the reconstructed `hb` values equals the limited
magnetic slope `B * magLimiterSigma hb_y B`. -/
theorem hbRecon_slope {dy : ℝ} (hdy : dy ≠ 0) (hb_bar B hb_y : ℝ) :
    (hbReconN hb_bar dy B hb_y - hbReconS hb_bar dy B hb_y) / dy =
      B * magLimiterSigma hb_y B := by
  rw [hbReconN_def, hbReconS_def]; field_simp; ring

/-- Vertically averaged horizontal height-flux divergence `((hv_m)_y)_j` across `N` vertical layers
of thickness `dz`. -/
def discreteHvmY (N : ℕ) (dz : ℝ) (fluxDiff : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, dz * fluxDiff k
theorem discreteHvmY_def (N : ℕ) (dz : ℝ) (fluxDiff : ℕ → ℝ) :
    discreteHvmY N dz fluxDiff = ∑ k ∈ Finset.range N, dz * fluxDiff k := by rfl

/-- Discrete vertical mass-flux coupling `(hω)_{j, k-1/2}` at vertical interface `k` (with `k = 0`
at the bottom boundary `ζ = 0` and `k = N` at the free surface `ζ = 1`). -/
def discreteHOmegaInterface (N : ℕ) (dz : ℝ) (fluxDiff : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range k, dz * (discreteHvmY N dz fluxDiff - fluxDiff ℓ)
theorem discreteHOmegaInterface_def (N : ℕ) (dz : ℝ) (fluxDiff : ℕ → ℝ) (k : ℕ) :
    discreteHOmegaInterface N dz fluxDiff k =
      ∑ ℓ ∈ Finset.range k, dz * (discreteHvmY N dz fluxDiff - fluxDiff ℓ) := by rfl

/-- Discrete vertical velocity coupling `ω_{j, k-1/2}` obtained by dividing the interface mass flux
by the arithmetic average `(h_U + h_D) / 2` of adjacent interface heights. -/
def discreteOmegaInterface (N : ℕ) (dz : ℝ) (fluxDiff : ℕ → ℝ) (hU hD : ℝ) (k : ℕ) : ℝ :=
  (2 / (hD + hU)) * discreteHOmegaInterface N dz fluxDiff k
theorem discreteOmegaInterface_def (N : ℕ) (dz : ℝ) (fluxDiff : ℕ → ℝ)
    (hU hD : ℝ) (k : ℕ) :
    discreteOmegaInterface N dz fluxDiff hU hD k =
      (2 / (hD + hU)) * discreteHOmegaInterface N dz fluxDiff k := by rfl

/-- Bottom kinematic boundary condition: the discrete vertical coupling vanishes at `ζ = 0`. -/
theorem discreteHOmegaInterface_zero (N : ℕ) (dz : ℝ) (fluxDiff : ℕ → ℝ) :
    discreteHOmegaInterface N dz fluxDiff 0 = 0 := by
  simp [discreteHOmegaInterface_def]

/-- Top kinematic boundary condition: when `N * dz = 1`, the discrete vertical coupling vanishes at
the free surface `ζ = 1`. -/
theorem discreteHOmegaInterface_top {N : ℕ} {dz : ℝ} (hN : (N : ℝ) * dz = 1)
    (fluxDiff : ℕ → ℝ) :
    discreteHOmegaInterface N dz fluxDiff N = 0 := by
  rw [discreteHOmegaInterface_def]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← discreteHvmY_def,
    show (N : ℝ) * (dz * discreteHvmY N dz fluxDiff) =
      ((N : ℝ) * dz) * discreteHvmY N dz fluxDiff by ring,
    hN, one_mul, sub_self]

/-- Discrete vertical divergence balance: across layer `k`, the vertical difference of
`discreteHOmegaInterface` divided by `dz` plus `fluxDiff k` equals `discreteHvmY`. -/
theorem discreteHOmegaInterface_step (N : ℕ) {dz : ℝ} (hdz : dz ≠ 0)
    (fluxDiff : ℕ → ℝ) (k : ℕ) :
    (discreteHOmegaInterface N dz fluxDiff (k + 1) -
        discreteHOmegaInterface N dz fluxDiff k) / dz + fluxDiff k =
      discreteHvmY N dz fluxDiff := by
  rw [discreteHOmegaInterface_def, discreteHOmegaInterface_def, Finset.sum_range_succ,
    add_sub_cancel_left, mul_div_cancel_left₀ _ hdz]
  ring

/-- Repaired cell-centered vertical magnetic coupling `(hC)_{j, k}` with proper layer thickness
`dz` and strictly lower-layer partial sum over `Finset.range k`. -/
def repairedHCCenter (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) : ℝ :=
  -dz * ((1 / 2) * sB k + ∑ ℓ ∈ Finset.range k, sB ℓ)
theorem repairedHCCenter_def (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) :
    repairedHCCenter dz sB k =
      -dz * ((1 / 2) * sB k + ∑ ℓ ∈ Finset.range k, sB ℓ) := by rfl

/-- Repaired upper interface value `(hC)_{j, k}^U` reconstructed with slope `-sB k`. -/
def repairedHC_U (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) : ℝ :=
  repairedHCCenter dz sB k + (dz / 2) * (-sB k)
theorem repairedHC_U_def (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) :
    repairedHC_U dz sB k = repairedHCCenter dz sB k + (dz / 2) * (-sB k) := by rfl

/-- Repaired lower interface value `(hC)_{j, k}^D` reconstructed with slope `-sB k`. -/
def repairedHC_D (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) : ℝ :=
  repairedHCCenter dz sB k - (dz / 2) * (-sB k)
theorem repairedHC_D_def (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) :
    repairedHC_D dz sB k = repairedHCCenter dz sB k - (dz / 2) * (-sB k) := by rfl

/-- Printed cell-centered vertical magnetic coupling omitting `dz` and summing inclusively up to
layer `k` (`Finset.range (k + 1)`). -/
def printedHCCenter (sB : ℕ → ℝ) (k : ℕ) : ℝ :=
  -((1 / 2) * sB k + ∑ ℓ ∈ Finset.range (k + 1), sB ℓ)
theorem printedHCCenter_def (sB : ℕ → ℝ) (k : ℕ) :
    printedHCCenter sB k = -((1 / 2) * sB k + ∑ ℓ ∈ Finset.range (k + 1), sB ℓ) := by rfl

/-- Closed form of `repairedHC_D` as a cumulative sum over layers strictly below `k`. -/
theorem repairedHC_D_eq_neg_dz_sum (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) :
    repairedHC_D dz sB k = -dz * ∑ ℓ ∈ Finset.range k, sB ℓ := by
  rw [repairedHC_D_def, repairedHCCenter_def]; ring

/-- Closed form of `repairedHC_U` as a cumulative sum through layer `k`. -/
theorem repairedHC_U_eq_neg_dz_sum (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) :
    repairedHC_U dz sB k = -dz * ∑ ℓ ∈ Finset.range (k + 1), sB ℓ := by
  rw [repairedHC_U_def, repairedHCCenter_def, Finset.sum_range_succ]; ring

/-- Bottom magnetic boundary condition: the repaired lower interface value vanishes at `k = 0`. -/
theorem repairedHC_D_zero (dz : ℝ) (sB : ℕ → ℝ) :
    repairedHC_D dz sB 0 = 0 := by
  rw [repairedHC_D_eq_neg_dz_sum]; simp

/-- Exact vertical interface continuity of the repaired `hC` reconstruction between cells `k` and
`k + 1`. -/
theorem repairedHC_interface_continuous (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) :
    repairedHC_U dz sB k = repairedHC_D dz sB (k + 1) := by
  rw [repairedHC_U_eq_neg_dz_sum, repairedHC_D_eq_neg_dz_sum]

/-- Exact discrete local divergence-free condition `(hC_U - hC_D) / dz + sB = 0` inside every
vertical cell `k`. -/
theorem repairedHC_local_div_free {dz : ℝ} (hdz : dz ≠ 0) (sB : ℕ → ℝ) (k : ℕ) :
    (repairedHC_U dz sB k - repairedHC_D dz sB k) / dz + sB k = 0 := by
  rw [repairedHC_U_def, repairedHC_D_def]; field_simp; ring

/-- Exact trapezoidal averaging identity `repairedHCCenter = (repairedHC_D + repairedHC_U) / 2`. -/
theorem repairedHC_trapezoid (dz : ℝ) (sB : ℕ → ℝ) (k : ℕ) :
    repairedHCCenter dz sB k = (repairedHC_D dz sB k + repairedHC_U dz sB k) / 2 := by
  rw [repairedHC_D_def, repairedHC_U_def]; ring

/-- Counterexample demonstrating that the printed cell-centered formula `printedHCCenter` paired
with the interface reconstruction violates both interface continuity between layers `0` and `1`
and the bottom boundary condition at `k = 0` for `sB = fun _ ↦ 1` and `dz = 1 / 10`. -/
theorem counterexample_eq_mcC_cen_discontinuous :
    let sB : ℕ → ℝ := fun _ ↦ 1
    let dz : ℝ := 1 / 10
    printedHCCenter sB 0 + (dz / 2) * (-sB 0) ≠
        printedHCCenter sB 1 - (dz / 2) * (-sB 1) ∧
      printedHCCenter sB 0 - (dz / 2) * (-sB 0) ≠ 0 := by
  intro sB dz
  have h0 : printedHCCenter sB 0 = -3 / 2 := by
    rw [printedHCCenter_def, Finset.sum_range_one]; norm_num [sB]
  have h1 : printedHCCenter sB 1 = -5 / 2 := by
    rw [printedHCCenter_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num [sB]
  exact ⟨by rw [h0, h1]; norm_num [sB, dz], by rw [h0]; norm_num [sB, dz]⟩

end ReferenceScheme2D

end

end

end Papers.arxiv_2511_23153
