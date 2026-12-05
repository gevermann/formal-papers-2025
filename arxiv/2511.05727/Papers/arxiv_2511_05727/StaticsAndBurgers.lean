module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirone Mallick, Gabriel Téllez, Frédéric
   van Wijland, "Weakly universal dynamical correlations between eigenvalues of large random
   matrices", arXiv:2511.05727 (v1), https://arxiv.org/abs/2511.05727. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleHilbert
public import Papers.arxiv_2511_05727.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Statics, Noisy Burgers Equation, Equilibrium Factorizations, and Free-Potential Characteristics

Formalization of Sections 2.1, 2.2, 3, and 6 of Mallick, Téllez, and van Wijland, *Weakly
universal dynamical correlations between eigenvalues of large random matrices*,
`arXiv:2511.05727v1`.

## Main declarations

* `boltzmannLogGasWeight_eq_exp_discreteLogGasEnergy`,
  `dysonLogGasEnergy_eq_mul_discreteLogGasEnergy`,
  `discreteLogGasEnergy_sign_vs_plus_counterexample`
* `hasDerivAt_discreteLogGasEnergy_update`, `fpStationaryFlux_boltzmann_eq_zero`,
  `fpStationaryFlux_boltzmann_sqrt_one_div_ne_zero`, `discreteBurgers_identity`,
  `discreteBurgers_ito_correction`
* `tendsto_pv_doubleIntegral_stieltjesTransform`, `integral_stdSemicircleDensity_mul_regHilbert`,
  `tendsto_intervalIntegral_im_stieltjesTransform`,
  `tendsto_oneCutEquilibriumResolvent_stieltjesPerron`
* `integral_inv_sub_mul_inv_sub`, `dirac_zero_noise_covariance_deriv_ne`,
  `weightedResolvent_succ`, `integral_eval_mul_inv_sub_eq`, `potentialCounterterm_quartic`,
  `potentialCounterterm_sextic`
* `isOneCutEquilibrium_harmonic`, `isOneCutEquilibrium_quartic`, `isOneCutEquilibrium_sextic`,
  `isOneCutEquilibrium_octic`, `not_isOneCutEquilibrium_octic_typo`,
  `oneCutEquilibriumResolvent_quadratic`, `tendsto_mul_oneCutEquilibriumResolvent_cobounded`
* `semicircleSpreadResolvent_char`, `diracSpreadResolvent_char`,
  `semicircleSpreadResolvent_burgers`, `diracSpreadResolvent_burgers`

## Source correspondence

`mainNPB.tex` (v1, lines 197–359, 692–700).
-/

public section

namespace Papers.arxiv_2511_05727

open Bornology Complex Filter MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Real Topology

private lemma ev_norm_gt (R : ℝ) : ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ :=
  tendsto_norm_cobounded_atTop.eventually_gt_atTop R

/-! ### Section 2.1: Log-gas Boltzmann weight and energy sign -/
/-- Boltzmann log-gas eigenvalue density weight
`exp(-β N ∑_i V(λ_i)) ∏_{i < j} |λ_i - λ_j|^β`. -/
noncomputable def boltzmannLogGasWeight (β : ℝ) (V : ℝ → ℝ) {N : ℕ}
    (lam : Fin N → ℝ) : ℝ :=
  Real.exp (-β * (N : ℝ) * ∑ i : Fin N, V (lam i)) *
    ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), |lam i - lam j| ^ β
theorem boltzmannLogGasWeight_def (β : ℝ) (V : ℝ → ℝ) {N : ℕ} (lam : Fin N → ℝ) :
    boltzmannLogGasWeight β V lam =
      Real.exp (-β * (N : ℝ) * ∑ i : Fin N, V (lam i)) *
        ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), |lam i - lam j| ^ β := (rfl)
private lemma sum_erase_eq_two_mul_sum_filter_lt {N : ℕ} (g : Fin N → Fin N → ℝ)
    (hg : ∀ i j, g i j = g j i) : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
  have hs (i : Fin N) : (∑ j ∈ Finset.univ.erase i, g i j) = (∑ j : Fin N,
      if i < j then g i j else 0) + ∑ j : Fin N, if j < i then g i j else 0 := by
    rw [← Finset.sum_add_distrib, show Finset.univ.erase i = Finset.univ.filter (· ≠ i) by
      ext; simp, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by rcases lt_trichotomy i j with h | rfl | h <;>
      [simp [h, h.ne', h.not_gt]; simp; simp [h, h.ne, h.not_gt]]
  simp_rw [hs, Finset.sum_add_distrib]
  rw [show (∑ x : Fin N, ∑ y : Fin N, if y < x then g x y else 0) = ∑ x : Fin N, ∑ y : Fin N,
      if x < y then g x y else 0 from Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [hg]), ← two_mul]; simp_rw [← Finset.sum_filter]
/-- Pairwise repulsion identity expressing the Vandermonde-type product over `i < j` as an
exponential of the symmetric off-diagonal logarithmic double sum. -/
theorem prod_lt_rpow_eq_exp (β : ℝ) {N : ℕ} {lam : Fin N → ℝ} (hlam : Function.Injective lam) :
    (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), |lam i - lam j| ^ β) =
      Real.exp ((β / 2) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Real.log |lam i - lam j|) := by
  rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ by rw [Real.rpow_def_of_pos
      (abs_pos.mpr (sub_ne_zero.mpr (hlam.ne (Finset.mem_filter.mp hj).2.ne))), mul_comm]]
  simp_rw [← Real.exp_sum, ← Finset.mul_sum]
  rw [sum_erase_eq_two_mul_sum_filter_lt (fun i j ↦ Real.log |lam i - lam j|) fun _ _ ↦
    congrArg Real.log (abs_sub_comm _ _)]; congr 1; ring
/-- Equivalence between the multiplicative Boltzmann log-gas density and
`exp(-β N^2 discreteLogGasEnergy V lam)` for pairwise distinct eigenvalues. -/
theorem boltzmannLogGasWeight_eq_exp_discreteLogGasEnergy (β : ℝ) (V : ℝ → ℝ) {N : ℕ}
    (hN : 0 < N) {lam : Fin N → ℝ} (hlam : Function.Injective lam) :
    boltzmannLogGasWeight β V lam =
      Real.exp (-β * (N : ℝ) ^ 2 * discreteLogGasEnergy V lam) := by
  rw [boltzmannLogGasWeight_def, prod_lt_rpow_eq_exp β hlam, ← Real.exp_add,
    discreteLogGasEnergy_def]; congr 1; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
/-- Cross-check equating `ProbabilityTheory.dysonLogGasEnergy (2 / N) 2` to
`N * discreteLogGasEnergy (fun x ↦ x ^ 2 / 2)`. -/
theorem dysonLogGasEnergy_eq_mul_discreteLogGasEnergy {N : ℕ} (hN : 0 < N) (lam : Fin N → ℝ) :
    ProbabilityTheory.dysonLogGasEnergy (2 / (N : ℝ)) 2 lam =
      (N : ℝ) * discreteLogGasEnergy (fun x ↦ x ^ 2 / 2) lam := by
  rw [dysonLogGasEnergy_def, discreteLogGasEnergy_def, ← Finset.sum_div]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
/-- Cross-check equating `ProbabilityTheory.dysonLogGasEnergy 2 (2 * N)` to
`N ^ 2 * discreteLogGasEnergy (fun x ↦ x ^ 2 / 2)`. -/
theorem dysonLogGasEnergy_two_eq_sq_mul_discreteLogGasEnergy {N : ℕ} (hN : 0 < N)
    (lam : Fin N → ℝ) :
    ProbabilityTheory.dysonLogGasEnergy 2 (2 * (N : ℝ)) lam =
      (N : ℝ) ^ 2 * discreteLogGasEnergy (fun x ↦ x ^ 2 / 2) lam := by
  rw [dysonLogGasEnergy_def, discreteLogGasEnergy_def, ← Finset.sum_div]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
/-- Explicit two-eigenvalue witness showing why the logarithmic energy term requires a minus sign
(matching `discreteLogGasEnergy` and `continuumCoulombEnergy`) rather than a plus sign. -/
theorem discreteLogGasEnergy_sign_vs_plus_counterexample :
    let lam : Fin 2 → ℝ := ![0, 2]
    boltzmannLogGasWeight 1 (fun _ ↦ 0) lam =
        Real.exp (-1 * (2 : ℝ) ^ 2 * discreteLogGasEnergy (fun _ ↦ 0) lam) ∧
      Real.exp (-1 * (2 : ℝ) ^ 2 * ((2 : ℝ)⁻¹ * ∑ _i : Fin 2, (0 : ℝ) +
        (2 * (2 : ℝ) ^ 2)⁻¹ * ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
          Real.log |lam i - lam j|)) ≠
        boltzmannLogGasWeight 1 (fun _ ↦ 0) lam := by
  intro lam; rw [boltzmannLogGasWeight_eq_exp_discreteLogGasEnergy 1 (fun _ ↦ 0) (by norm_num)
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lam], discreteLogGasEnergy_def,
    show (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, Real.log |lam i - lam j|) = 2 * Real.log 2
      by simp [Fin.sum_univ_two, lam, two_mul]]
  norm_num; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-! ### Section 2.2: DBM coordinate gradient, Fokker–Planck flux, and discrete Burgers -/
private lemma discreteLogGasEnergy_update_eq (V : ℝ → ℝ) {N : ℕ} (lam : Fin N → ℝ) (i : Fin N)
    (s : ℝ) : discreteLogGasEnergy V (Function.update lam i s) =
      (N : ℝ)⁻¹ * (V s + ∑ r ∈ Finset.univ.erase i, V (lam r)) - (2 * (N : ℝ) ^ 2)⁻¹ *
        (2 * ∑ q ∈ Finset.univ.erase i, Real.log |s - lam q| + ∑ r ∈ Finset.univ.erase i,
          ∑ q ∈ (Finset.univ.erase r).erase i, Real.log |lam r - lam q|) := by
  rw [discreteLogGasEnergy_def]; congr 2
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, two_mul,
      add_assoc]; refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]) ?_; rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun r hr ↦ ?_).symm; have hri := Finset.ne_of_mem_erase hr
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩),
      Function.update_of_ne hri, Function.update_self, abs_sub_comm]; exact congrArg (_ + ·)
      (Finset.sum_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hq).1])
/-- Coordinate partial derivative of `discreteLogGasEnergy V` along eigenvalue `i` equals
`-N⁻¹ * dbmDrift Vp lam i`. -/
theorem hasDerivAt_discreteLogGasEnergy_update {V : ℝ → ℝ} {Vp : ℝ → ℝ} {N : ℕ}
    (hN : 0 < N) {lam : Fin N → ℝ} (hlam : Function.Injective lam) (i : Fin N)
    (hV : HasDerivAt V (Vp (lam i)) (lam i)) :
    HasDerivAt (fun s : ℝ ↦ discreteLogGasEnergy V (Function.update lam i s))
      (-(N : ℝ)⁻¹ * dbmDrift Vp lam i) (lam i) := by
  rw [funext (discreteLogGasEnergy_update_eq V lam i)]
  refine (((hV.add_const _).const_mul (N : ℝ)⁻¹).sub ((((HasDerivAt.fun_sum fun q hq ↦ by
    rw [funext fun s ↦ Real.log_abs (s - lam q)]
    exact ((Real.hasDerivAt_log (sub_ne_zero.mpr (hlam.ne (Finset.ne_of_mem_erase
      hq)).symm)).comp (lam i) ((hasDerivAt_id (lam i)).sub_const _)).congr_deriv
      (mul_one _)).const_mul 2).add_const _).const_mul (2 * (N : ℝ) ^ 2)⁻¹)).congr_deriv ?_
  rw [dbmDrift_def]; field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
/-- Coordinate derivative of the Boltzmann weight `exp(-β N^2 discreteLogGasEnergy V lam)`. -/
theorem hasDerivAt_boltzmann_energy_update (β : ℝ) {V Vp : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {lam : Fin N → ℝ} (hlam : Function.Injective lam) (i : Fin N)
    (hV : HasDerivAt V (Vp (lam i)) (lam i)) :
    HasDerivAt
      (fun s : ℝ ↦
        Real.exp (-β * (N : ℝ) ^ 2 * discreteLogGasEnergy V (Function.update lam i s)))
      (β * (N : ℝ) * dbmDrift Vp lam i *
        Real.exp (-β * (N : ℝ) ^ 2 * discreteLogGasEnergy V lam)) (lam i) := by
  have hd := ((hasDerivAt_discreteLogGasEnergy_update hN hlam i hV).const_mul (-β *
    (N : ℝ) ^ 2)).exp; rw [Function.update_eq_self] at hd
  exact hd.congr_deriv (by field_simp [Nat.cast_ne_zero.mpr hN.ne'])
/-- One-particle coordinate Fokker–Planck stationary current `F_i w - (σ^2 / 2) ∂_i w`. -/
noncomputable def fpStationaryFlux (Vp : ℝ → ℝ) (σ : ℝ) {N : ℕ} (lam : Fin N → ℝ) (i : Fin N)
    (w : (Fin N → ℝ) → ℝ) : ℝ :=
  dbmDrift Vp lam i * w lam -
    (σ ^ 2 / 2) * deriv (fun s : ℝ ↦ w (Function.update lam i s)) (lam i)
theorem fpStationaryFlux_def (Vp : ℝ → ℝ) (σ : ℝ) {N : ℕ} (lam : Fin N → ℝ) (i : Fin N)
    (w : (Fin N → ℝ) → ℝ) :
    fpStationaryFlux Vp σ lam i w =
      dbmDrift Vp lam i * w lam -
        (σ ^ 2 / 2) * deriv (fun s : ℝ ↦ w (Function.update lam i s)) (lam i) := (rfl)
/-- Exact Fokker–Planck stationary flux of the Boltzmann density at noise amplitude `σ`. -/
theorem fpStationaryFlux_boltzmann (β σ : ℝ) {V Vp : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {lam : Fin N → ℝ} (hlam : Function.Injective lam) (i : Fin N)
    (hV : HasDerivAt V (Vp (lam i)) (lam i)) :
    fpStationaryFlux Vp σ lam i (fun x ↦ Real.exp (-β * (N : ℝ) ^ 2 * discreteLogGasEnergy V x)) =
      (1 - β * (N : ℝ) * σ ^ 2 / 2) * dbmDrift Vp lam i *
        Real.exp (-β * (N : ℝ) ^ 2 * discreteLogGasEnergy V lam) := by
  rw [fpStationaryFlux_def, (hasDerivAt_boltzmann_energy_update β hN hlam i hV).deriv]; ring
/-- The Boltzmann weight has vanishing Fokker–Planck stationary flux exactly at
`σ = √(2 / (β N))`, matching the Dean–Kawasaki noise variance prefactor `2 / (β N^2)`. -/
theorem fpStationaryFlux_boltzmann_eq_zero {β : ℝ} (hβ : 0 < β) {V Vp : ℝ → ℝ} {N : ℕ}
    (hN : 0 < N) {lam : Fin N → ℝ} (hlam : Function.Injective lam) (i : Fin N)
    (hV : HasDerivAt V (Vp (lam i)) (lam i)) :
    fpStationaryFlux Vp (Real.sqrt (2 / (β * (N : ℝ)))) lam i
      (fun x ↦ Real.exp (-β * (N : ℝ) ^ 2 * discreteLogGasEnergy V x)) = 0 := by
  rw [fpStationaryFlux_boltzmann β _ hN hlam i hV, Real.sq_sqrt (by positivity),
    show 1 - β * (N : ℝ) * (2 / (β * (N : ℝ))) / 2 = 0 by
      field_simp [hβ.ne', Nat.cast_ne_zero.mpr hN.ne']; ring, zero_mul, zero_mul]
/-- The unadjusted amplitude `√(1 / (β N))` leaves a nonzero flux `(1 / 2) F_i w` wherever
`F_i ≠ 0` and instead equilibrates at inverse temperature `2 β`. -/
theorem fpStationaryFlux_boltzmann_sqrt_one_div_ne_zero {β : ℝ} (hβ : 0 < β) {V Vp : ℝ → ℝ}
    {N : ℕ} (hN : 0 < N) {lam : Fin N → ℝ} (hlam : Function.Injective lam) (i : Fin N)
    (hV : HasDerivAt V (Vp (lam i)) (lam i)) (hF : dbmDrift Vp lam i ≠ 0) :
    fpStationaryFlux Vp (Real.sqrt (1 / (β * (N : ℝ)))) lam i
        (fun x ↦ Real.exp (-β * (N : ℝ) ^ 2 * discreteLogGasEnergy V x)) ≠ 0 ∧
      fpStationaryFlux Vp (Real.sqrt (1 / (β * (N : ℝ)))) lam i
        (fun x ↦ Real.exp (-(2 * β) * (N : ℝ) ^ 2 * discreteLogGasEnergy V x)) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; refine ⟨?_, ?_⟩
  · rw [fpStationaryFlux_boltzmann β _ hN hlam i hV, Real.sq_sqrt (by positivity), show 1 -
        β * (N : ℝ) * (1 / (β * (N : ℝ))) / 2 = (1 / 2 : ℝ) by field_simp [hβ.ne', hN0]; ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hF) (Real.exp_pos _).ne'
  · rw [fpStationaryFlux_boltzmann (2 * β) _ hN hlam i hV, Real.sq_sqrt (by positivity), show 1 -
        2 * β * (N : ℝ) * (1 / (β * (N : ℝ))) / 2 = 0 by field_simp [hβ.ne', hN0]; ring,
      zero_mul, zero_mul]
/-- First complex derivative of `empiricalResolvent lam` away from the eigenvalues `lam`. -/
theorem hasDerivAt_empiricalResolvent {N : ℕ} (lam : Fin N → ℝ) {z : ℂ}
    (hz : ∀ i : Fin N, z ≠ (lam i : ℂ)) :
    HasDerivAt (empiricalResolvent lam)
      (-((N : ℂ)⁻¹) * ∑ i : Fin N, ((z - (lam i : ℂ)) ^ 2)⁻¹) z := by
  rw [funext (empiricalResolvent_def lam)]; refine ((HasDerivAt.fun_sum fun i _ ↦
    ((hasDerivAt_id' z).sub_const (lam i : ℂ)).fun_inv (sub_ne_zero.mpr (hz i))).const_mul
    ((N : ℂ)⁻¹)).congr_deriv (by simp only [neg_div, one_div, Finset.sum_neg_distrib]; ring)
theorem deriv_empiricalResolvent {N : ℕ} (lam : Fin N → ℝ) {z : ℂ}
    (hz : ∀ i : Fin N, z ≠ (lam i : ℂ)) :
    deriv (empiricalResolvent lam) z =
      -((N : ℂ)⁻¹) * ∑ i : Fin N, ((z - (lam i : ℂ)) ^ 2)⁻¹ :=
  (hasDerivAt_empiricalResolvent lam hz).deriv
/-- Second complex derivative of `empiricalResolvent lam` away from the eigenvalues `lam`. -/
theorem hasDerivAt_deriv_empiricalResolvent {N : ℕ} (lam : Fin N → ℝ) {z : ℂ}
    (hz : ∀ i : Fin N, z ≠ (lam i : ℂ)) :
    HasDerivAt (deriv (empiricalResolvent lam))
      (2 * ((N : ℂ)⁻¹) * ∑ i : Fin N, ((z - (lam i : ℂ)) ^ 3)⁻¹) z := by
  have hsum : HasDerivAt (fun w : ℂ ↦ ∑ i : Fin N, ((w - (lam i : ℂ)) ^ 2)⁻¹)
      (∑ i : Fin N, -2 * ((z - (lam i : ℂ)) ^ 3)⁻¹) z := HasDerivAt.fun_sum fun i _ ↦
    ((((hasDerivAt_id' z).sub_const (lam i : ℂ)).fun_pow 2).fun_inv (pow_ne_zero 2
      (sub_ne_zero.mpr (hz i)))).congr_deriv (by field_simp [sub_ne_zero.mpr (hz i)]; ring)
  exact ((hsum.const_mul (-((N : ℂ)⁻¹))).congr_deriv (by rw [← Finset.mul_sum]; ring)
    ).congr_of_eventuallyEq <| eventually_of_mem ((isOpen_iInter_of_finite fun i : Fin N ↦
      isClosed_singleton.isOpen_compl).mem_nhds (by simpa using hz)) fun _ hw ↦
    deriv_empiricalResolvent lam (by simpa using hw)
theorem deriv_deriv_empiricalResolvent {N : ℕ} (lam : Fin N → ℝ) {z : ℂ}
    (hz : ∀ i : Fin N, z ≠ (lam i : ℂ)) :
    deriv (deriv (empiricalResolvent lam)) z =
      2 * ((N : ℂ)⁻¹) * ∑ i : Fin N, ((z - (lam i : ℂ)) ^ 3)⁻¹ :=
  (hasDerivAt_deriv_empiricalResolvent lam hz).deriv
/-- Exact finite-`N` discrete Burgers identity:
`N⁻¹ ∑_i (z - λ_i)⁻¹ (N⁻¹ ∑_{j≠i} (λ_i - λ_j)⁻¹) = (1/2) (Ĝ(z)^2 + N⁻¹ ∂_z Ĝ(z))`. -/
theorem discreteBurgers_identity {N : ℕ} {lam : Fin N → ℝ} (hlam : Function.Injective lam)
    {z : ℂ} (hz : ∀ i : Fin N, z ≠ (lam i : ℂ)) :
    ((N : ℂ)⁻¹ * ∑ i : Fin N, (z - (lam i : ℂ))⁻¹ *
        ((N : ℂ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ((lam i : ℂ) - (lam j : ℂ))⁻¹)) =
      (1 / 2 : ℂ) *
        (empiricalResolvent lam z ^ 2 + (N : ℂ)⁻¹ * deriv (empiricalResolvent lam) z) := by
  let f := fun k : Fin N ↦ (z - (lam k : ℂ))⁻¹
  have htwo : 2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i * ((lam i : ℂ) - (lam j : ℂ))⁻¹) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i * f j := by
    rw [two_mul]; nth_rw 2 [show ∀ g : Fin N → Fin N → ℂ, (∑ i, ∑ j ∈ Finset.univ.erase i,
      g i j) = ∑ i, ∑ j ∈ Finset.univ.erase i, g j i from fun g ↦ by
      simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
      rw [Finset.sum_comm]]; simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : (lam i : ℂ) - (lam j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (ofReal_injective.ne (hlam.ne (Finset.ne_of_mem_erase hj).symm))
    dsimp only [f]; field_simp [sub_ne_zero.mpr (hz i), sub_ne_zero.mpr (hz j), hij,
      show (lam j : ℂ) - (lam i : ℂ) ≠ 0 from fun h ↦ hij (by linear_combination -h)]; ring
  have hsq : (∑ i : Fin N, f i) ^ 2 = (∑ i : Fin N, ((z - (lam i : ℂ)) ^ 2)⁻¹) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i * f j := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Finset.sum_sub_distrib, f, ← mul_inv, ← sq]; ring
  dsimp only [f] at htwo hsq; rw [empiricalResolvent_def, deriv_empiricalResolvent lam hz, show
      ((N : ℂ)⁻¹ * ∑ i : Fin N, (z - (lam i : ℂ))⁻¹ * ((N : ℂ)⁻¹ * ∑ j ∈
        Finset.univ.erase i, ((lam i : ℂ) - (lam j : ℂ))⁻¹)) = ((N : ℂ)⁻¹) ^ 2 * ∑ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, (z - (lam i : ℂ))⁻¹ * ((lam i : ℂ) - (lam j : ℂ))⁻¹ by
    simp_rw [Finset.mul_sum, ← mul_assoc]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  linear_combination ((1 / 2 : ℂ) * ((N : ℂ)⁻¹) ^ 2) * (htwo - hsq)
/-- Combining the `-∂_z` divergence of the discrete Burgers term with the Itô second-derivative
contribution at `σ = √(2 / (β N))` produces `-Ĝ ∂_z Ĝ + ((2 - β) / (2 β N)) ∂_z² Ĝ`. -/
theorem discreteBurgers_ito_correction {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N)
    (lam : Fin N → ℝ) {z : ℂ} (hz : ∀ i : Fin N, z ≠ (lam i : ℂ)) :
    -(deriv (fun w : ℂ ↦ (1 / 2 : ℂ) *
        (empiricalResolvent lam w ^ 2 + (N : ℂ)⁻¹ * deriv (empiricalResolvent lam) w)) z) +
      (((Real.sqrt (2 / (β * (N : ℝ))) ^ 2 / 2 : ℝ) : ℂ)) *
        deriv (deriv (empiricalResolvent lam)) z =
      -(empiricalResolvent lam z * deriv (empiricalResolvent lam) z) +
        ((2 - (β : ℂ)) / (2 * (β : ℂ) * (N : ℂ))) * deriv (deriv (empiricalResolvent lam)) z := by
  have hd1 := hasDerivAt_empiricalResolvent lam hz
  have hd2 := hasDerivAt_deriv_empiricalResolvent lam hz
  rw [((((hd1.fun_pow 2).fun_add (hd2.const_mul (N : ℂ)⁻¹)).const_mul (1 / 2 : ℂ)).deriv),
    hd1.deriv, hd2.deriv, Real.sq_sqrt (by positivity)]
  push_cast; field_simp [ofReal_ne_zero.mpr hβ.ne', Nat.cast_ne_zero.mpr hN.ne']; ring

/-! ### Section 3: Continuum Hilbert–Burgers identity and Stieltjes–Perron inversion -/
/-- Continuum Hilbert–Burgers identity via symmetric principal-value truncation: for any atomless
finite measure `μ` on `ℝ` and `z` with `(z - x)⁻¹` `μ`-integrable, the truncated double integral
`∫ x, (z - x)⁻¹ (∫_{|x - y| > ε} (x - y)⁻¹ dμ(y)) dμ(x)` converges to `(1 / 2) G_μ(z)^2`
as `ε → 0⁺`. -/
theorem tendsto_pv_doubleIntegral_stieltjesTransform {μ : Measure ℝ} [IsFiniteMeasure μ]
    [NullSingletonClass μ] {z : ℂ} (hint : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (z - (x : ℂ))⁻¹ *
        ∫ y in {y : ℝ | ε < |x - y|}, ((x : ℂ) - (y : ℂ))⁻¹ ∂μ ∂μ)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * stieltjesTransform μ z ^ 2)) := by
  let K : ℝ → ℝ × ℝ → ℂ := fun ε p ↦
    if ε < |p.1 - p.2| then (z - (p.1 : ℂ))⁻¹ * ((p.1 : ℂ) - (p.2 : ℂ))⁻¹ else 0
  have hK_int {ε : ℝ} (hε : 0 < ε) : Integrable (K ε) (μ.prod μ) :=
    ((hint.norm.const_mul ε⁻¹).comp_fst (ν := μ)).mono' (Measurable.ite (measurableSet_lt
      measurable_const (by fun_prop)) (by fun_prop) measurable_const).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [K]; split_ifs with hp
        · simpa [norm_mul, norm_inv, mul_comm ε⁻¹] using mul_le_mul_of_nonneg_left (inv_anti₀ hε
            (by simpa [← ofReal_sub, norm_real] using hp.le)) (by positivity)
        · rw [norm_zero]; positivity)
  have hnull_z : ∀ᵐ x : ℝ ∂μ, z - (x : ℂ) ≠ 0 := ae_iff.mpr <| measure_mono_null (fun x hx ↦
    (congrArg re (sub_eq_zero.mp (not_not.mp hx))).symm) (measure_singleton z.re)
  have hae1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae hnull_z
  have hae2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae hnull_z
  have hker {a b : ℝ} (hab : a ≠ b) (ha : z - (a : ℂ) ≠ 0) (hb : z - (b : ℂ) ≠ 0) :
      (z - (a : ℂ))⁻¹ * ((a : ℂ) - (b : ℂ))⁻¹ + (z - (b : ℂ))⁻¹ * ((b : ℂ) - (a : ℂ))⁻¹ =
        (z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹ := by
    field_simp [ha, hb, sub_ne_zero.mpr (ofReal_injective.ne hab),
      sub_ne_zero.mpr (ofReal_injective.ne hab.symm)]; ring
  have hdouble : Tendsto (fun ε : ℝ ↦ ∫ p : ℝ × ℝ, (K ε p + K ε (p.2, p.1)) ∂(μ.prod μ))
      (𝓝[>] 0) (𝓝 (stieltjesTransform μ z ^ 2)) := by
    rw [sq, stieltjesTransform_apply, ← integral_prod_mul (f := fun x : ℝ ↦ (z - (x : ℂ))⁻¹)]
    refine tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ ↦ ‖(z - (p.1 : ℂ))⁻¹‖ *
        ‖(z - (p.2 : ℂ))⁻¹‖) (Eventually.mono self_mem_nhdsWithin fun ε hε ↦
        ((hK_int hε).add (hK_int hε).swap).aestronglyMeasurable) (Eventually.mono
        self_mem_nhdsWithin fun ε hε ↦ (hae1.and hae2).mono fun p ⟨hp1, hp2⟩ ↦ by
          dsimp only [K]; rw [abs_sub_comm p.2 p.1]; split_ifs with hp
          · rw [hker (fun h ↦ hε.not_ge (by simpa [h] using hp.le)) hp1 hp2, norm_mul]
          · rw [add_zero, norm_zero]; positivity) (hint.norm.mul_prod hint.norm) ?_
    filter_upwards [compl_mem_ae_iff.mpr ((Measure.measure_prod_null (measurableSet_eq_fun
      measurable_fst measurable_snd)).mpr (ae_of_all _ fun _ ↦ by simp [preimage])), hae1, hae2]
      with p hne hp1 hp2
    exact tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsGT (abs_pos.mpr
      (sub_ne_zero.mpr hne))) fun ε hε ↦ by dsimp only [K]; rw [ite_eq_left_iff.mpr fun h ↦
        absurd hε.2 h, ite_eq_left_iff.mpr fun h ↦ absurd (abs_sub_comm p.2 p.1 ▸ hε.2) h,
        hker hne hp1 hp2])
  refine (hdouble.const_mul (1 / 2 : ℂ)).congr' (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ by
    dsimp only; have hsw : Integrable (fun p : ℝ × ℝ ↦ K ε (p.2, p.1)) (μ.prod μ) :=
      (hK_int hε).swap
    rw [show (∫ x : ℝ, (z - (x : ℂ))⁻¹ * ∫ y in {y : ℝ | ε < |x - y|}, ((x : ℂ) -
        (y : ℂ))⁻¹ ∂μ ∂μ) = ∫ p : ℝ × ℝ, K ε p ∂(μ.prod μ) by
      rw [integral_prod (K ε) (hK_int hε)]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [← integral_indicator (measurableSet_lt (f := fun _ ↦ ε) (g := fun y ↦
        |x - y|) measurable_const (by fun_prop)), ← integral_const_mul]
      exact integral_congr_ae
        (ae_of_all _ fun y ↦ by by_cases hxy : ε < |x - y| <;> simp [K, hxy]),
      integral_add (hK_int hε) hsw, (integral_prod _ hsw).trans ((integral_integral_swap
        hsw).trans (integral_prod _ (hK_int hε)).symm)]; ring)
/-- Continuum Hilbert–Burgers identity for the standard semicircle density using
`ProbabilityTheory.regHilbert`. -/
theorem integral_stdSemicircleDensity_mul_regHilbert {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-2 : ℝ) 2) :
    (∫ x in (-2 : ℝ)..2, (z - (x : ℂ))⁻¹ * (ProbabilityTheory.stdSemicircleDensity x : ℂ) *
        (ProbabilityTheory.regHilbert (-2) 2 ProbabilityTheory.stdSemicircleDensity x : ℂ)) =
      (1 / 2 : ℂ) * stieltjesTransform (TauCeti.Probability.semicircleReal 0 1) z ^ 2 := by
  set μ := semicircleReal 0 1; have hae : ∀ᵐ x : ℝ ∂μ, x ∈ Icc (-2 : ℝ) 2 := by
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hquad : stieltjesTransform μ z ^ 2 - z * stieltjesTransform μ z + 1 = 0 := by
    have hq := resolventTransform_semicircleReal_quadratic_eq_zero (a := 0) (v := 1) (z := z)
      (by simpa using hz)
    rw [stieltjesTransform_eq_neg_resolventTransform]; simp at hq ⊢; linear_combination hq
  have hint_inv : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ := Integrable.of_bound (by fun_prop)
    (Metric.infDist z (ofReal '' Icc (-2 : ℝ) 2))⁻¹ <| hae.mono fun x hx ↦ by
      rw [norm_inv]; exact inv_anti₀ (((isCompact_Icc.image
        continuous_ofReal).isClosed.notMem_iff_infDist_pos ⟨0, 0, ⟨by norm_num, by norm_num⟩,
        by simp⟩).mp hz) <| (Metric.infDist_le_dist_of_mem (x := z)
        (mem_image_of_mem ofReal hx)).trans_eq (dist_eq_norm z (x : ℂ))
  trans (1 / 2 : ℂ) * ∫ x in Ioc (-2 : ℝ) 2, (stdSemicircleDensity x : ℂ) * ((z - (x : ℂ))⁻¹ *
      (x : ℂ))
  · rw [← integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    refine intervalIntegral.integral_congr_ae ?_; filter_upwards [compl_mem_ae_iff.mpr
      (measure_singleton (-2 : ℝ)), compl_mem_ae_iff.mpr (measure_singleton (2 : ℝ))] with x
      hx1 hx2 hx; rw [uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hx
    rw [regHilbert_stdSemicircleDensity ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx1),
      lt_of_le_of_ne hx.2 hx2⟩]; push_cast; ring
  trans (1 / 2 : ℂ) * ∫ x : ℝ, ((z - (x : ℂ))⁻¹ * (x : ℂ)) ∂μ
  · congr 1; dsimp only [μ]; rw [semicircleReal_zero_one_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ ↦
        ENNReal.ofReal_lt_top)]; simp_rw [ENNReal.toReal_ofReal (stdSemicircleDensity_nonneg _),
      real_smul]; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp only [mem_Ioc, not_and, not_le] at hx; rw [stdSemicircleDensity_def,
      Real.sqrt_eq_zero_of_nonpos (by
        rcases le_or_gt x (-2) with h | h <;> [nlinarith; nlinarith [hx h]])]; simp
  rw [show (∫ x : ℝ, (z - (x : ℂ))⁻¹ * (x : ℂ) ∂μ) = ∫ x : ℝ, (z * (z - (x : ℂ))⁻¹ - 1) ∂μ
      from integral_congr_ae (hae.mono fun x hx ↦ by
        field_simp [sub_ne_zero.mpr fun h ↦ hz ⟨x, hx, h.symm⟩]; ring),
    integral_sub (hint_inv.const_mul z) (integrable_const 1), integral_const_mul, integral_const,
    probReal_univ, one_smul, ← stieltjesTransform_apply]
  linear_combination (1 / 2 : ℂ) * (-hquad)
/-- Measure-theoretic Stieltjes–Perron inversion on intervals:
`(1 / π) ∫_a^b Im G_μ(x - i η) dx → μ((a, b)) + (μ({a}) + μ({b})) / 2` as `η → 0⁺`,
along with the symmetric difference `(2 i π)⁻¹ ∫_a^b (G_μ(x - i η) - G_μ(x + i η)) dx`. -/
theorem tendsto_intervalIntegral_im_stieltjesTransform (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) :
    Tendsto (fun η : ℝ ↦
        (Real.pi)⁻¹ * ∫ x in a..b, (stieltjesTransform μ ((x : ℂ) - (η : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 (μ.real (Set.Ioo a b) + (μ.real {a} + μ.real {b}) / 2)) ∧
    Tendsto (fun η : ℝ ↦
        (2 * I * (Real.pi : ℂ))⁻¹ * ∫ x in a..b,
          (stieltjesTransform μ ((x : ℂ) - (η : ℂ) * I) -
            stieltjesTransform μ ((x : ℂ) + (η : ℂ) * I)))
      (𝓝[>] 0) (𝓝 ((μ.real (Set.Ioo a b) + (μ.real {a} + μ.real {b}) / 2 : ℝ) : ℂ)) := by
  have hconj (x η : ℝ) : stieltjesTransform μ ((x : ℂ) - (η : ℂ) * I) =
      starRingEnd ℂ (stieltjesTransform μ ((x : ℂ) + (η : ℂ) * I)) := by
    simp_rw [stieltjesTransform_eq_neg_resolventTransform]
    rw [show (x : ℂ) - (η : ℂ) * I = starRingEnd ℂ ((x : ℂ) + (η : ℂ) * I) by
        simp [sub_eq_add_neg], Measure.resolventTransform_conj, map_neg]
  have h1 : Tendsto (fun η : ℝ ↦ (Real.pi)⁻¹ * ∫ x in a..b,
        (stieltjesTransform μ ((x : ℂ) - (η : ℂ) * I)).im) (𝓝[>] 0)
      (𝓝 (μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2)) :=
    (tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab).congr fun η ↦
      congrArg ((Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun x _ ↦ by
        rw [hconj, conj_im, stieltjesTransform_eq_neg_resolventTransform, neg_im, neg_neg])
  refine ⟨h1, (continuous_ofReal.continuousAt.tendsto.comp h1).congr'
    (Eventually.mono self_mem_nhdsWithin fun η _ ↦ ?_)⟩
  dsimp only [Function.comp_apply]; simp_rw [show ∀ x : ℝ, stieltjesTransform μ ((x : ℂ) -
      (η : ℂ) * I) - stieltjesTransform μ ((x : ℂ) + (η : ℂ) * I) = 2 * I *
      ((stieltjesTransform μ ((x : ℂ) - (η : ℂ) * I)).im : ℂ) from fun x ↦ by
      rw [hconj]; apply Complex.ext <;> simp; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_pos.ne', I_ne_zero]

/-! ### Section 3b: Boundary limits of `cutSqrt` and `oneCutEquilibriumResolvent` -/
private lemma eq_mul_joukowsky_outer {a : ℝ} (ha : a ≠ 0) (z : ℂ) :
    z = (a : ℂ) * ((joukowskyOuter (z / (a : ℂ)) + (joukowskyOuter (z / (a : ℂ)))⁻¹) / 2) := by
  have hj := joukowsky_joukowskyOuter (z / (a : ℂ))
  rw [joukowsky_def] at hj; rw [hj, mul_div_cancel₀ _ (ofReal_ne_zero.mpr ha)]
private lemma notMem_Icc_of_one_lt_joukowskyOuter {a : ℝ} (ha : 0 < a) {w v : ℂ} (hv : 1 < ‖v‖)
    (hw : w / (a : ℂ) = joukowsky v) : w ∉ ofReal '' Icc (-a) a := by
  rintro ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hs_eq⟩ : ((x / a : ℝ) : ℂ) ∈ joukowsky '' Metric.sphere (0 : ℂ) 1 :=
    image_joukowsky_sphere_one.symm ▸
      ⟨x / a, ⟨(le_div_iff₀ ha).mpr (by linarith [hx.1]), (div_le_one ha).mpr hx.2⟩, rfl⟩
  have hsn : ‖s‖ = 1 := by simpa using Metric.mem_sphere.mp hs
  rcases (joukowsky_eq_joukowsky_iff (norm_pos_iff.mp (zero_lt_one.trans hv))
    (norm_pos_iff.mp (hsn ▸ zero_lt_one))).mp (by rw [← hw, hs_eq]; simp) with rfl | hmul <;>
    [linarith; nlinarith [show ‖v‖ * ‖s‖ = 1 by rw [← norm_mul, hmul, norm_one], hsn]]
/-- In the upper half-plane (`0 < z.im`), both `cutSqrt a z` and `cutSqrt a z - z` have strictly
positive imaginary part whenever `0 < a`. -/
theorem im_cutSqrt_pos_of_im_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) :
    0 < (cutSqrt a z).im ∧ 0 < (cutSqrt a z - z).im := by
  set u := joukowskyOuter (z / (a : ℂ))
  have hnsq : 1 < normSq u := normSq_eq_norm_sq u ▸ one_lt_pow₀
    (one_lt_norm_joukowskyOuter_of_notMem_Icc ha fun ⟨_, _, hx⟩ ↦ by simp [← hx] at hz)
    two_ne_zero
  have hz_im : z.im = (a / 2) * u.im * (1 - (normSq u)⁻¹) := by
    rw [eq_mul_joukowsky_outer ha.ne' z]; simp [mul_im]; ring
  have hu_im : 0 < u.im := pos_of_mul_pos_left (by nlinarith [half_pos ha])
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hnsq)).le
  have hcut_im : (cutSqrt a z).im = (a / 2) * u.im * (1 + (normSq u)⁻¹) := by
    rw [cutSqrt_def a z]; simp [mul_im]; ring
  exact ⟨by rw [hcut_im]; positivity, by rw [sub_im, hcut_im, hz_im]; ring_nf; positivity⟩
/-- Conjugation symmetry `cutSqrt a (conj z) = conj (cutSqrt a z)` off the branch cut
`[-a, a]`. -/
theorem cutSqrt_conj {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    cutSqrt a (starRingEnd ℂ z) = starRingEnd ℂ (cutSqrt a z) := by
  set u := joukowskyOuter (z / (a : ℂ))
  rw [cutSqrt_def, show (starRingEnd ℂ z) / (a : ℂ) = joukowsky (starRingEnd ℂ u) by
      rw [joukowsky_conj, joukowsky_joukowskyOuter, map_div₀, conj_ofReal],
    joukowskyOuter_joukowsky (by simpa using one_lt_norm_joukowskyOuter_of_notMem_Icc ha hz),
    cutSqrt_def]; simp [u, map_div₀, map_mul, map_sub, map_inv₀, map_ofNat, conj_ofReal]
/-- In the lower half-plane (`z.im < 0`), `cutSqrt a z` has strictly negative imaginary part. -/
theorem im_cutSqrt_neg_of_im_neg {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.im < 0) :
    (cutSqrt a z).im < 0 := by
  have hpos := (im_cutSqrt_pos_of_im_pos ha (show 0 < (starRingEnd ℂ z).im by simpa using hz)).1
  rw [cutSqrt_conj ha (fun ⟨_, _, hx⟩ ↦ by simp [← hx] at hz), conj_im] at hpos; linarith
/-- Continuity of `joukowskyOuter` on `ℂ \ [-1, 1]`. -/
theorem continuousAt_joukowskyOuter {w : ℂ} (hw : w ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    ContinuousAt joukowskyOuter w := by
  have hmem : ∀ᶠ w' in 𝓝 w, joukowskyOuter w' ∈ Metric.closedBall (0 : ℂ) (2 * ‖w‖ + 3) := by
    filter_upwards [Metric.ball_mem_nhds w zero_lt_one] with w' hw'
    have hj := joukowsky_joukowskyOuter w'; rw [joukowsky_def] at hj
    rw [Metric.mem_closedBall, dist_zero_right, show joukowskyOuter w' = 2 * w' -
        (joukowskyOuter w')⁻¹ by linear_combination 2 * hj]; refine (norm_sub_le _ _).trans ?_
    have := (norm_inv (joukowskyOuter w')).symm ▸ inv_le_one_of_one_le₀
      (one_le_norm_joukowskyOuter w')
    rw [norm_mul, norm_ofNat]; linarith [norm_le_norm_add_norm_sub' w' w,
      show ‖w' - w‖ < 1 by simpa [dist_eq_norm] using Metric.mem_ball.mp hw']
  refine (isCompact_closedBall (0 : ℂ) (2 * ‖w‖ + 3)).tendsto_nhds_of_unique_mapClusterPt hmem
    fun c _ hc ↦ ?_
  have hc1 : 1 ≤ ‖c‖ := (isClosed_le continuous_const continuous_norm).mem_of_mapClusterPt hc
    (Eventually.of_forall one_le_norm_joukowskyOuter)
  have hmap := (differentiableAt_joukowsky (norm_pos_iff.mp (zero_lt_one.trans_le
    hc1))).continuousAt.mapClusterPt hc
  rw [mapClusterPt_def, Filter.map_map, show joukowsky ∘ joukowskyOuter = id from funext
    joukowsky_joukowskyOuter, ← mapClusterPt_def, mapClusterPt_id_iff] at hmap
  refine hc1.eq_or_lt.elim (fun heq ↦ absurd (eq_of_nhds_neBot hmap ▸ image_joukowsky_sphere_one ▸
    ⟨c, Metric.mem_sphere.mpr (by simpa using heq.symm), rfl⟩) hw) fun hlt ↦ ?_
  rw [← eq_of_nhds_neBot hmap, joukowskyOuter_joukowsky hlt]
private lemma continuousAt_cutSqrt_of_continuousAt {α : Type*} [TopologicalSpace α] {a : α → ℝ}
    {f : α → ℂ} {t : α} (ha : ContinuousAt a t) (hf : ContinuousAt f t) (ha_pos : 0 < a t)
    (hz : f t ∉ ofReal '' Icc (-(a t)) (a t)) : ContinuousAt (fun x ↦ cutSqrt (a x) (f x)) t := by
  have haC : ContinuousAt (fun x ↦ (a x : ℂ)) t := continuous_ofReal.continuousAt.comp ha
  have hu := (continuousAt_joukowskyOuter fun ⟨s, hs, hsq⟩ ↦ hz ⟨a t * s,
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, by
      have hm := congrArg ((a t : ℂ) * ·) hsq
      rwa [mul_div_cancel₀ _ (ofReal_ne_zero.mpr ha_pos.ne'), ← ofReal_mul] at hm⟩).comp
    (f := fun x ↦ f x / (a x : ℂ)) (hf.div₀ haC (ofReal_ne_zero.mpr ha_pos.ne'))
  simpa only [Function.comp_def, ← cutSqrt_def] using
    (haC.fun_mul (hu.fun_sub (hu.fun_inv₀ (joukowskyOuter_ne_zero _)))).div_const 2
/-- Upper boundary limit of `cutSqrt a` on `(-a, a)`:
`cutSqrt a (x + i η) → i √(a^2 - x^2)` as `η → 0⁺`. -/
theorem tendsto_cutSqrt_add_mul_I {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioo (-a) a) :
    Tendsto (fun η : ℝ ↦ cutSqrt a ((x : ℂ) + (η : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (I * (Real.sqrt (a ^ 2 - x ^ 2) : ℂ))) := by
  let f : ℝ → ℂ := fun η ↦ cutSqrt a ((x : ℂ) + (η : ℂ) * I)
  have hmem : ∀ᶠ η in 𝓝[>] 0, f η ∈ Metric.closedBall (0 : ℂ) (|x| + 1 + a) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with η hη
    have h1 : ‖(x : ℂ) + (η : ℂ) * I‖ ≤ |x| + 1 :=
      (norm_add_le _ _).trans (by simp [abs_of_pos hη.1, hη.2])
    rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ (by positivity)
    rw [← norm_pow, cutSqrt_sq ha.ne']; refine (norm_sub_le _ _).trans ?_
    simp only [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos ha]
    nlinarith [sq_le_sq' (by linarith [norm_nonneg ((x : ℂ) + (η : ℂ) * I)]) h1, abs_nonneg x,
      ha.le]
  refine (isCompact_closedBall (0 : ℂ) (|x| + 1 + a)).tendsto_nhds_of_unique_mapClusterPt hmem
    fun c _ hc ↦ ?_
  have hc_im : 0 ≤ c.im := (isClosed_le continuous_const continuous_im).mem_of_mapClusterPt hc
    (Eventually.mono self_mem_nhdsWithin fun η hη ↦ (im_cutSqrt_pos_of_im_pos ha (by
      simpa using hη)).1.le)
  have hlim' : Tendsto (fun η : ℝ ↦ f η ^ 2) (𝓝[>] 0) (𝓝 (-((a ^ 2 - x ^ 2 : ℝ) : ℂ))) := by
    refine Tendsto.congr' (Eventually.of_forall fun η ↦ (cutSqrt_sq ha.ne' _).symm) ?_
    convert ((by fun_prop : Continuous fun η : ℝ ↦ ((x : ℂ) + (η : ℂ) * I) ^ 2 -
      (a : ℂ) ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds using 2; push_cast; ring
  have hpow := ((continuous_pow 2).continuousAt).mapClusterPt hc; rw [mapClusterPt_def] at hpow
  have hpos : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show c ^ 2 = (I * (Real.sqrt (a ^ 2 - x ^ 2) : ℂ)) ^ 2 by
      rw [eq_of_nhds_neBot (hpow.mono hlim'), mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hpos.le]
      ring) with rfl | rfl <;> [rfl; exact absurd hc_im (by simp [Real.sqrt_pos.mpr hpos])]
/-- Lower boundary limit of `cutSqrt a` on `(-a, a)`:
`cutSqrt a (x - i η) → -i √(a^2 - x^2)` as `η → 0⁺`. -/
theorem tendsto_cutSqrt_sub_mul_I {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioo (-a) a) :
    Tendsto (fun η : ℝ ↦ cutSqrt a ((x : ℂ) - (η : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (-I * (Real.sqrt (a ^ 2 - x ^ 2) : ℂ))) := by
  rw [show (-I * (Real.sqrt (a ^ 2 - x ^ 2) : ℂ)) =
      starRingEnd ℂ (I * (Real.sqrt (a ^ 2 - x ^ 2) : ℂ)) by simp [conj_ofReal]]
  refine (continuous_conj.continuousAt.tendsto.comp (tendsto_cutSqrt_add_mul_I ha hx)).congr'
    (Eventually.mono self_mem_nhdsWithin fun η hη ↦ ?_)
  dsimp only [Function.comp_apply]; rw [← cutSqrt_conj ha fun ⟨_, _, ht⟩ ↦
    (mem_Ioi.mp hη).ne (by simpa using congrArg im ht)]; simp [sub_eq_add_neg]
/-- Explicit Stieltjes–Perron boundary inversion for `oneCutEquilibriumResolvent Vp Q a` inside
`(-a, a)`, recovering `oneCutEquilibriumDensity Q a x` (`eq:PerronStieltjes`). -/
theorem tendsto_oneCutEquilibriumResolvent_stieltjesPerron (Vp Q : ℝ[X]) {a x : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Ioo (-a) a) :
    Tendsto (fun η : ℝ ↦
        (Real.pi)⁻¹ * (oneCutEquilibriumResolvent Vp Q a ((x : ℂ) - (η : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 (oneCutEquilibriumDensity Q a x)) ∧
    Tendsto (fun η : ℝ ↦
        (2 * I * (Real.pi : ℂ))⁻¹ *
          (oneCutEquilibriumResolvent Vp Q a ((x : ℂ) - (η : ℂ) * I) -
            oneCutEquilibriumResolvent Vp Q a ((x : ℂ) + (η : ℂ) * I)))
      (𝓝[>] 0) (𝓝 (oneCutEquilibriumDensity Q a x : ℂ)) := by
  let G := oneCutEquilibriumResolvent Vp Q a
  have hpoly (P : ℝ[X]) (c : ℂ) : Tendsto (fun η : ℝ ↦ (P.map (algebraMap ℝ ℂ)).eval
      ((x : ℂ) + (η : ℂ) * c)) (𝓝[>] 0) (𝓝 ((P.eval x : ℝ) : ℂ)) := by
    simpa [Function.comp_def, eval_map, ← coe_algebraMap, eval₂_at_apply] using
      (((P.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop : Continuous fun η : ℝ ↦ (x : ℂ) +
        (η : ℂ) * c)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hG (c l : ℂ) (hl : Tendsto (fun η : ℝ ↦ cutSqrt a ((x : ℂ) + (η : ℂ) * c)) (𝓝[>] 0)
      (𝓝 l)) : Tendsto (fun η : ℝ ↦ G ((x : ℂ) + (η : ℂ) * c)) (𝓝[>] 0)
      (𝓝 (((Vp.eval x : ℝ) : ℂ) - ((Q.eval x : ℝ) : ℂ) * l)) := by
    simpa [G, oneCutEquilibriumResolvent_def] using (hpoly Vp c).sub ((hpoly Q c).mul hl)
  have hdens : oneCutEquilibriumDensity Q a x =
      (Real.pi)⁻¹ * Q.eval x * Real.sqrt (a ^ 2 - x ^ 2) := by
    simp [oneCutEquilibriumDensity_def, abs_le, hx.1.le, hx.2.le]
  have hG_sub := hG (-I) _ (by simpa [sub_eq_add_neg] using tendsto_cutSqrt_sub_mul_I ha hx)
  refine ⟨by simpa [Function.comp_apply, hdens, mul_assoc, sub_eq_add_neg] using
      (continuous_im.continuousAt.tendsto.comp hG_sub).const_mul (Real.pi)⁻¹, ?_⟩
  convert (hG_sub.sub (hG I _ (tendsto_cutSqrt_add_mul_I ha hx))).const_mul
    (2 * I * (Real.pi : ℂ))⁻¹ using 2 <;> [simp [G, sub_eq_add_neg];
    (rw [hdens]; push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_pos.ne', I_ne_zero]; ring)]

/-! ### Section 4: Noise covariance divided-difference identity (`Eqs. (22)–(23), (32)`) -/
/-- Exact partial-fraction kernel identity:
`((z - x)(z' - x))⁻¹ = -(((z - x)⁻¹ - (z' - x)⁻¹) / (z - z'))`. -/
theorem inv_sub_mul_inv_sub {z z' x : ℂ} (hzz' : z ≠ z') (hx : z - x ≠ 0) (hx' : z' - x ≠ 0) :
    ((z - x) * (z' - x))⁻¹ = -(((z - x)⁻¹ - (z' - x)⁻¹) / (z - z')) := by
  field_simp [sub_ne_zero.mpr hzz', hx, hx']; ring
/-- Measure-level noise covariance divided difference (`eq:bruit`, `Eq. (23)`, `mainNPB.tex:295`):
`∫ ((z - x)(z' - x))⁻¹ dμ(x) = -((G_μ(z) - G_μ(z')) / (z - z'))`. -/
theorem integral_inv_sub_mul_inv_sub (μ : Measure ℝ) {z z' : ℂ} (hzz' : z ≠ z')
    (hint : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ)
    (hint' : Integrable (fun x : ℝ ↦ (z' - (x : ℂ))⁻¹) μ)
    (hz : ∀ᵐ x : ℝ ∂μ, z - (x : ℂ) ≠ 0) (hz' : ∀ᵐ x : ℝ ∂μ, z' - (x : ℂ) ≠ 0) :
    ∫ x : ℝ, ((z - (x : ℂ)) * (z' - (x : ℂ)))⁻¹ ∂μ =
      -((stieltjesTransform μ z - stieltjesTransform μ z') / (z - z')) := by
  rw [integral_congr_ae ((hz.and hz').mono fun x ⟨hx, hx'⟩ ↦ inv_sub_mul_inv_sub hzz' hx hx'),
    integral_neg, integral_div, integral_sub hint hint']; simp only [stieltjesTransform_apply]
/-- For the point mass `δ_0`, applying `∂_z ∂_{z'}` to the divided difference
`-((G(z) - G(z')) / (z - z'))` yields `(z^2 z'^2)⁻¹`. -/
theorem deriv_deriv_neg_div_stieltjesTransform_dirac_zero {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0)
    (hzz' : z ≠ z') :
    deriv (fun w : ℂ ↦ deriv (fun w' : ℂ ↦
        -((stieltjesTransform (Measure.dirac 0) w -
            stieltjesTransform (Measure.dirac 0) w') / (w - w'))) z') z =
      (z ^ 2 * z' ^ 2)⁻¹ := by
  have hinner {w : ℂ} (hw : w ≠ 0) (hwz' : w ≠ z') : deriv (fun w' : ℂ ↦
      -((stieltjesTransform (Measure.dirac (0 : ℝ)) w - stieltjesTransform (Measure.dirac 0) w') /
        (w - w'))) z' = -(w * z' ^ 2)⁻¹ :=
    ((((hasDerivAt_id' z').const_mul w).fun_inv (mul_ne_zero hw hz')).congr_deriv
      (by field_simp [hw, hz'])).congr_of_eventuallyEq (Eventually.mono
        ((isOpen_ne.inter isOpen_ne).mem_nhds ⟨hz', hwz'.symm⟩) fun w' h ↦ by
          have hw0 : w' ≠ 0 := h.1; have hww : w' ≠ w := h.2
          simp only [stieltjesTransform_apply, integral_dirac, ofReal_zero, sub_zero]
          field_simp [hw, hw0, sub_ne_zero.mpr hww.symm]; ring) |>.deriv
  exact ((((hasDerivAt_id' z).mul_const (z' ^ 2)).fun_inv (mul_ne_zero hz (pow_ne_zero 2 hz'))
    ).neg.congr_deriv (by field_simp [hz, hz'])).congr_of_eventuallyEq (Eventually.mono
    ((isOpen_ne.inter isOpen_ne).mem_nhds ⟨hz, hzz'⟩) fun _ h ↦ hinner h.1 h.2) |>.deriv
/-- Counterexample showing why `Eqs. (23)` and `(32)` (`mainNPB.tex:295, 340`) must NOT include
extra `∂_z ∂_{z'}` derivatives: for `μ = δ_0` at `z = 2, z' = 3`, the covariance integral is `6⁻¹`,
whereas differentiating gives `36⁻¹`. -/
theorem dirac_zero_noise_covariance_deriv_ne :
    deriv (fun w : ℂ ↦ deriv (fun w' : ℂ ↦
        -((stieltjesTransform (Measure.dirac (0 : ℝ)) w -
            stieltjesTransform (Measure.dirac 0) w') / (w - w'))) 3) 2 ≠
      ∫ x : ℝ, (((2 : ℂ) - (x : ℂ)) * ((3 : ℂ) - (x : ℂ)))⁻¹ ∂(Measure.dirac (0 : ℝ)) := by
  rw [deriv_deriv_neg_div_stieltjesTransform_dirac_zero (by norm_num) (by norm_num) (by norm_num),
    integral_dirac]; norm_num

/-! ### Section 5: Weighted resolvent recursion and polynomial counterterms (`Eqs. (24)–(29)`) -/
@[simp]
theorem weightedResolvent_zero (μ : Measure ℝ) (z : ℂ) :
    weightedResolvent μ 0 z = stieltjesTransform μ z := by
  simp [weightedResolvent_def, stieltjesTransform_apply]
private lemma integrable_ofReal_pow {μ : Measure ℝ} {k : ℕ}
    (hm : Integrable (fun x : ℝ ↦ x ^ k) μ) : Integrable (fun x : ℝ ↦ (x : ℂ) ^ k) μ :=
  hm.ofReal.congr (Eventually.of_forall fun x ↦ ofReal_pow x k)
/-- Moment-weighted resolvent recursion `γ_{k+1}(z) = z γ_k(z) - m_k` (`mainNPB.tex:304`). -/
theorem weightedResolvent_succ (μ : Measure ℝ) (k : ℕ) (z : ℂ)
    (hk : Integrable (fun x : ℝ ↦ ((x : ℂ) ^ k) * (z - (x : ℂ))⁻¹) μ)
    (hm : Integrable (fun x : ℝ ↦ x ^ k) μ) (hz : ∀ᵐ x : ℝ ∂μ, z - (x : ℂ) ≠ 0) :
    weightedResolvent μ (k + 1) z = z * weightedResolvent μ k z - (moment μ k : ℂ) := by
  rw [weightedResolvent_def, integral_congr_ae (g := fun x : ℝ ↦ z * (((x : ℂ) ^ k) *
      (z - (x : ℂ))⁻¹) - (x : ℂ) ^ k) (hz.mono fun x hx ↦ by
      dsimp only; rw [pow_succ]; field_simp [hx]; ring), integral_sub (hk.const_mul z)
    (integrable_ofReal_pow hm), integral_const_mul, ← weightedResolvent_def, moment_def]
  congr 1; simp_rw [← ofReal_pow, integral_complex_ofReal]
private lemma weightedResolvent_and_integrable (μ : Measure ℝ) (k : ℕ) (z : ℂ)
    (hint : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ)
    (hm : ∀ j < k, Integrable (fun x : ℝ ↦ x ^ j) μ) (hz : ∀ᵐ x : ℝ ∂μ, z - (x : ℂ) ≠ 0) :
    Integrable (fun x : ℝ ↦ ((x : ℂ) ^ k) * (z - (x : ℂ))⁻¹) μ ∧ weightedResolvent μ k z =
      z ^ k * stieltjesTransform μ z -
        ∑ j ∈ Finset.range k, z ^ (k - 1 - j) * (moment μ j : ℂ) := by
  induction k with
  | zero => exact ⟨by simpa using hint, by simp⟩
  | succ m ih =>
    obtain ⟨hi, he⟩ := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj); have hms := hm m m.lt_succ_self
    refine ⟨((hi.const_mul z).sub (integrable_ofReal_pow hms)).congr (hz.mono fun x hx ↦ by
      simp only [Pi.sub_apply, pow_succ]; field_simp [hx]; ring), ?_⟩
    rw [weightedResolvent_succ μ m z hi hms hz, he, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_mul, mul_sub, Finset.mul_sum, Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [← mul_assoc, ← pow_succ', show m - 1 - j + 1 = m - j by omega], pow_succ']; ring
/-- Closed telescoping identity `γ_k(z) = z^k G(z) - ∑_{j < k} z^{k - 1 - j} m_j`
(`mainNPB.tex:308`). -/
theorem weightedResolvent_eq_pow_mul_stieltjesTransform_sub (μ : Measure ℝ) (k : ℕ) (z : ℂ)
    (hint : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ)
    (hm : ∀ j < k, Integrable (fun x : ℝ ↦ x ^ j) μ)
    (hz : ∀ᵐ x : ℝ ∂μ, z - (x : ℂ) ≠ 0) :
    weightedResolvent μ k z =
      z ^ k * stieltjesTransform μ z -
        ∑ j ∈ Finset.range k, z ^ (k - 1 - j) * (moment μ j : ℂ) :=
  (weightedResolvent_and_integrable μ k z hint hm hz).2
private lemma eval_mul_stieltjesTransform_sub_counterterm_eq (Vp : ℝ[X]) (μ : Measure ℝ) (z : ℂ)
    (hint : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ)
    (hm : ∀ j < Vp.natDegree, Integrable (fun x : ℝ ↦ x ^ j) μ)
    (hz : ∀ᵐ x : ℝ ∂μ, z - (x : ℂ) ≠ 0) :
    (Vp.map (algebraMap ℝ ℂ)).eval z * stieltjesTransform μ z -
        ((potentialCounterterm Vp μ).map (algebraMap ℝ ℂ)).eval z =
      ∑ k ∈ Finset.range (Vp.natDegree + 1), (Vp.coeff k : ℂ) * weightedResolvent μ k z := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), potentialCounterterm_def]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, coeff_map,
    coe_algebraMap, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl fun k hk ↦ by
    rw [weightedResolvent_eq_pow_mul_stieltjesTransform_sub μ k z hint (fun j hj ↦ hm j
      (by have := Finset.mem_range.mp hk; omega)) hz,
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring).symm
/-- Exact polynomial counterterm decomposition (`mainNPB.tex:316`):
`∫ V'(x) / (z - x) dμ(x) = V'(z) G_μ(z) - P(z)`. -/
theorem integral_eval_mul_inv_sub_eq (Vp : ℝ[X]) (μ : Measure ℝ) (z : ℂ)
    (hint : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) μ)
    (hm : ∀ j < Vp.natDegree, Integrable (fun x : ℝ ↦ x ^ j) μ)
    (hz : ∀ᵐ x : ℝ ∂μ, z - (x : ℂ) ≠ 0) :
    ∫ x : ℝ, ((Vp.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ ∂μ =
      (Vp.map (algebraMap ℝ ℂ)).eval z * stieltjesTransform μ z -
        ((potentialCounterterm Vp μ).map (algebraMap ℝ ℂ)).eval z := by
  rw [show (fun x : ℝ ↦ ((Vp.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹) = fun x : ℝ ↦ ∑ k ∈
      Finset.range (Vp.natDegree + 1), (Vp.coeff k : ℂ) * (((x : ℂ) ^ k) * (z - (x : ℂ))⁻¹)
      from funext fun x ↦ by
        rw [Vp.eval_eq_sum_range]; push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring,
    integral_finsetSum _ fun k hk ↦ (weightedResolvent_and_integrable μ k z hint (fun j hj ↦ hm
      j (by have := Finset.mem_range.mp hk; omega)) hz).1.const_mul _]
  simp_rw [integral_const_mul, ← weightedResolvent_def]
  exact (eval_mul_stieltjesTransform_sub_counterterm_eq Vp μ z hint hm hz).symm
private lemma integrable_pow_of_ae_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) μ :=
  Integrable.of_bound (by fun_prop) (max R 0 ^ k) <| hR.mono fun x hx ↦ by
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg x)
      (hx.trans (le_max_left _ _)) k
private lemma ae_sub_ne_zero_of_norm_gt {μ : Measure ℝ} {R : ℝ} (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R)
    {z : ℂ} (hz : R < ‖z‖) : ∀ᵐ x : ℝ ∂μ, z - (x : ℂ) ≠ 0 := hR.mono fun x hx h0 ↦ by
  rw [sub_eq_zero.mp h0, norm_real, Real.norm_eq_abs] at hz; linarith
private lemma integrable_pow_mul_inv_sub_of_norm_gt {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) {z : ℂ} (hz : max R 0 < ‖z‖) (k : ℕ) :
    Integrable (fun x : ℝ ↦ ((x : ℂ) ^ k) * (z - (x : ℂ))⁻¹) μ := by
  refine ((Integrable.of_bound (f := fun x : ℝ ↦ (z - (x : ℂ))⁻¹) (by fun_prop) (‖z‖ - max R 0)⁻¹
      <| hR.mono fun x hx ↦ by
        rw [norm_inv]; refine inv_anti₀ (sub_pos.mpr hz) ?_; linarith [norm_sub_norm_le z (x : ℂ),
          show ‖(x : ℂ)‖ ≤ max R 0 by simpa using hx.trans (le_max_left R 0)]).norm.const_mul
      (max R 0 ^ k)).mono' (by fun_prop) <| hR.mono fun x hx ↦ ?_
  rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg x) (hx.trans (le_max_left _ _)) k) (norm_nonneg _)
/-- Asymptotic moment recovery `z * γ_k(z) → m_k` along `cobounded ℂ` for compactly supported
finite measures (`mainNPB.tex:302, 312`). -/
theorem tendsto_mul_weightedResolvent_cobounded (μ : Measure ℝ) [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) (k : ℕ) :
    Tendsto (fun z : ℂ ↦ z * weightedResolvent μ k z) (cobounded ℂ) (𝓝 (moment μ k : ℂ)) := by
  set R' := max R 0; have hR' : ∀ᵐ x : ℝ ∂μ, |x| ≤ R' := hR.mono fun x hx ↦ hx.trans
    (le_max_left _ _); rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa [sub_eq_add_neg] using ((tendsto_const_nhds (x := R' ^ (k + 1))).div_atTop
      ((tendsto_norm_cobounded_atTop (E := ℂ)).atTop_add (tendsto_const_nhds
        (x := -R')))).mul_const (μ.real univ))
  filter_upwards [ev_norm_gt R'] with z hz; rw [weightedResolvent_def, ← integral_const_mul,
    show (moment μ k : ℂ) = ∫ x : ℝ, (x : ℂ) ^ k ∂μ by rw [moment_def]; simp_rw
      [← ofReal_pow, integral_complex_ofReal], ← integral_sub
      ((integrable_pow_mul_inv_sub_of_norm_gt hR hz k).const_mul z) (integrable_ofReal_pow
        (integrable_pow_of_ae_abs_le hR k)), integral_congr_ae (g := fun x : ℝ ↦
      ((x : ℂ) ^ (k + 1)) * (z - (x : ℂ))⁻¹) ((ae_sub_ne_zero_of_norm_gt hR' hz).mono
      fun x hx ↦ by dsimp only; rw [pow_succ]; field_simp [hx]; ring)]
  refine norm_integral_le_of_norm_le_const <| hR'.mono fun x hx ↦ ?_
  rw [norm_mul, norm_pow, norm_inv, norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
  exact div_le_div₀ (pow_nonneg (le_max_right _ _) _) (pow_le_pow_left₀ (abs_nonneg x) hx (k + 1))
    (sub_pos.mpr hz)
    (by linarith [norm_sub_norm_le z (x : ℂ), show ‖(x : ℂ)‖ ≤ R' by simpa using hx])
/-- Cobounded `O(1/z)` decay of `V'(z) G_μ(z) - P(z)` (`mainNPB.tex:319`):
`z * (V'(z) G_μ(z) - P(z)) → ∫ V'(x) dμ(x)` and `V'(z) G_μ(z) - P(z) → 0` along `cobounded ℂ`. -/
theorem tendsto_eval_mul_stieltjesTransform_sub_counterterm_cobounded (Vp : ℝ[X]) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {R : ℝ} (hR : ∀ᵐ x : ℝ ∂μ, |x| ≤ R) :
    Tendsto (fun z : ℂ ↦
        z * ((Vp.map (algebraMap ℝ ℂ)).eval z * stieltjesTransform μ z -
          ((potentialCounterterm Vp μ).map (algebraMap ℝ ℂ)).eval z))
      (cobounded ℂ) (𝓝 ((∫ x : ℝ, Vp.eval x ∂μ : ℝ) : ℂ)) ∧
    Tendsto (fun z : ℂ ↦
        (Vp.map (algebraMap ℝ ℂ)).eval z * stieltjesTransform μ z -
          ((potentialCounterterm Vp μ).map (algebraMap ℝ ℂ)).eval z)
      (cobounded ℂ) (𝓝 0) := by
  let F : ℂ → ℂ := fun z ↦ (Vp.map (algebraMap ℝ ℂ)).eval z * stieltjesTransform μ z -
    ((potentialCounterterm Vp μ).map (algebraMap ℝ ℂ)).eval z
  have heval_int : (∑ k ∈ Finset.range (Vp.natDegree + 1), (Vp.coeff k : ℂ) * (moment μ k : ℂ)) =
      ((∫ x : ℝ, Vp.eval x ∂μ : ℝ) : ℂ) := by
    simp_rw [moment_def, ← ofReal_mul, ← ofReal_sum]; congr 1; simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ (integrable_pow_of_ae_abs_le hR k).const_mul _]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Vp.eval_eq_sum_range])
  have h1 : Tendsto (fun z : ℂ ↦ z * F z) (cobounded ℂ) (𝓝 ((∫ x : ℝ, Vp.eval x ∂μ : ℝ) : ℂ)) :=
    (heval_int ▸ tendsto_finsetSum _ fun k _ ↦ (tendsto_mul_weightedResolvent_cobounded μ hR
      k).const_mul (Vp.coeff k : ℂ)).congr' <| Eventually.mono (ev_norm_gt (max R 0)) fun z hz ↦
      by
        dsimp only [F]; rw [eval_mul_stieltjesTransform_sub_counterterm_eq Vp μ z (by
            simpa using integrable_pow_mul_inv_sub_of_norm_gt hR hz 0) (fun j _ ↦
            integrable_pow_of_ae_abs_le hR j) (ae_sub_ne_zero_of_norm_gt (hR.mono fun x hx ↦
            hx.trans (le_max_left _ _)) hz), Finset.mul_sum]
        exact (Finset.sum_congr rfl fun k _ ↦ by ring).symm
  refine ⟨h1, (by simpa using tendsto_inv₀_cobounded.mul h1 : Tendsto
    (fun z : ℂ ↦ z⁻¹ * (z * F z)) (cobounded ℂ) (𝓝 0)).congr' (Eventually.mono (ev_norm_gt 0)
    fun z hz ↦ by dsimp only [F]; field_simp [norm_pos_iff.mp hz])⟩
/-- Explicit counterterm polynomial for monomial `V'(X) = X ^ k`. -/
theorem potentialCounterterm_X_pow (k : ℕ) (μ : Measure ℝ) :
    potentialCounterterm (Polynomial.X ^ k : ℝ[X]) μ =
      ∑ j ∈ Finset.range k, Polynomial.C (moment μ j) * Polynomial.X ^ (k - 1 - j) := by
  rw [potentialCounterterm_def, natDegree_X_pow, Finset.sum_range_succ, Finset.sum_eq_zero
      fun x hx ↦ by simp [coeff_X_pow, (Finset.mem_range.mp hx).ne],
    zero_add, coeff_X_pow_self, map_one, one_mul]
/-- Counterterm `P(z) = 1` for the harmonic potential `V'(X) = X` (`mainNPB.tex:321`). -/
theorem potentialCounterterm_quadratic (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    potentialCounterterm (Polynomial.X : ℝ[X]) μ = 1 := by
  simpa [moment_def] using potentialCounterterm_X_pow 1 μ
/-- Counterterm `P(z) = z^2 + m_1 z + m_2` for the quartic potential `V'(X) = X^3`
(`Eq. (28)`, `mainNPB.tex:322`). -/
theorem potentialCounterterm_quartic (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    potentialCounterterm (Polynomial.X ^ 3 : ℝ[X]) μ =
      Polynomial.X ^ 2 + Polynomial.C (moment μ 1) * Polynomial.X +
        Polynomial.C (moment μ 2) := by
  simp [potentialCounterterm_X_pow, Finset.sum_range_succ, moment_def]
/-- Counterterm `P(z) = z^4 + m_1 z^3 + m_2 z^2 + m_3 z + m_4` for the sextic potential
`V'(X) = X^5` (`Eq. (29)`, `mainNPB.tex:326`). -/
theorem potentialCounterterm_sextic (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    potentialCounterterm (Polynomial.X ^ 5 : ℝ[X]) μ =
      Polynomial.X ^ 4 + Polynomial.C (moment μ 1) * Polynomial.X ^ 3 +
        Polynomial.C (moment μ 2) * Polynomial.X ^ 2 + Polynomial.C (moment μ 3) * Polynomial.X +
        Polynomial.C (moment μ 4) := by
  simp [potentialCounterterm_X_pow, Finset.sum_range_succ, moment_def]

/-! ### Section 6: One-cut equilibrium witnesses, resolvent quadratic, and `regHilbert` -/
private lemma integral_cos_pow_two_mul_succ (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * (k + 1)) =
      ((2 * k + 1 : ℝ) / (2 * k + 2)) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) := by
  have h := integral_cos_pow (a := 0) (b := Real.pi) (n := 2 * k)
  simp only [Real.sin_zero, Real.sin_pi, mul_zero, sub_zero, zero_div, zero_add] at h
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, h]; push_cast; ring
private lemma integral_Icc_even_pow_mul_realCutSqrt_eq_cos_div {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (Real.pi)⁻¹ * ∫ x in Icc (-a) a, x ^ (2 * k) * realCutSqrt a x =
      (Real.pi)⁻¹ * (a ^ (2 * k + 2) / (2 * k + 2)) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := Real.pi)
    (f := fun θ ↦ a * Real.cos θ) (f' := fun θ ↦ -(a * Real.sin θ))
    (g := fun x ↦ x ^ (2 * k) * realCutSqrt a x)
    (fun θ _ ↦ ((Real.hasDerivAt_cos θ).const_mul a).congr_deriv (by ring))
    (Real.continuous_sin.const_mul a).neg.continuousOn (by simp_rw [realCutSqrt_def]; fun_prop :
      Continuous fun x : ℝ ↦ x ^ (2 * k) * realCutSqrt a x).continuousOn
  simp only [Real.cos_zero, Real.cos_pi, mul_one, mul_neg_one, Function.comp_def,
    intervalIntegral.integral_symm (-a) a] at hsub
  have hneg := congrArg Neg.neg hsub; rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), ← hneg,
    intervalIntegral.integral_congr (g := fun θ ↦ a ^ (2 * k + 2) * (Real.cos θ ^ (2 * k) -
      Real.cos θ ^ (2 * (k + 1)))) fun θ hθ ↦ by
      dsimp only; rw [uIcc_of_le Real.pi_pos.le] at hθ; rw [realCutSqrt_def,
        show a ^ 2 - (a * Real.cos θ) ^ 2 = (a * Real.sin θ) ^ 2 by
          linear_combination -(a ^ 2) * Real.sin_sq_add_cos_sq θ,
        Real.sqrt_sq (mul_nonneg ha.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)),
        show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, mul_pow]
      linear_combination a ^ (2 * k + 2) * Real.cos θ ^ (2 * k) * Real.sin_sq_add_cos_sq θ,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_pow_two_mul_succ]
  field_simp [show (2 * k + 2 : ℝ) ≠ 0 by positivity]; ring
/-- Closed-form moment integrals `(1/π) ∫_{-a}^a x^{2k} √(a^2 - x^2) dx` for `k = 0, 1, 2, 3`. -/
theorem integral_Icc_even_pow_mul_realCutSqrt {a : ℝ} (ha : 0 < a) :
    ((Real.pi)⁻¹ * ∫ x in Set.Icc (-a) a, realCutSqrt a x = a ^ 2 / 2) ∧
    ((Real.pi)⁻¹ * ∫ x in Set.Icc (-a) a, x ^ 2 * realCutSqrt a x = a ^ 4 / 8) ∧
    ((Real.pi)⁻¹ * ∫ x in Set.Icc (-a) a, x ^ 4 * realCutSqrt a x = a ^ 6 / 16) ∧
    ((Real.pi)⁻¹ * ∫ x in Set.Icc (-a) a, x ^ 6 * realCutSqrt a x = 5 * a ^ 8 / 128) := by
  have h0 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * 0) = Real.pi := by simp
  have h1 := integral_cos_pow_two_mul_succ 0; have h2 := integral_cos_pow_two_mul_succ 1
  have hs := integral_Icc_even_pow_mul_realCutSqrt_eq_cos_div ha; have hs0 := hs 0
  rw [h0] at hs0; simp only [mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero] at hs0
  refine ⟨by rw [hs0]; field_simp [Real.pi_pos.ne'],
    by rw [show (2 : ℕ) = 2 * 1 from rfl, hs 1, h1, h0]; field_simp [Real.pi_pos.ne']; ring,
    by rw [show (4 : ℕ) = 2 * 2 from rfl, hs 2, h2, h1, h0]; field_simp [Real.pi_pos.ne']; ring,
    by rw [show (6 : ℕ) = 2 * 3 from rfl, hs 3, integral_cos_pow_two_mul_succ 2, h2, h1, h0]
       field_simp [Real.pi_pos.ne']; ring⟩
/-- Counterterm polynomial `P_W(z) = 1` for the harmonic potential `V'(X) = X`. -/
noncomputable def harmonicPW : ℝ[X] := Polynomial.C 1
/-- Counterterm polynomial `P_W(z) = z^2 + a^6 / 8` for the quartic potential `V'(X) = X^3`
(`P_W(z) = z^2 + √(8/27)` at `a = quarticEdge`). -/
noncomputable def quarticPW (a : ℝ) : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C (a ^ 6 / 8)
/-- Counterterm polynomial `P_W(z) = z^4 + (15/128) a^8 z^2 + (9/128) a^{10}` for the sextic
potential `V'(X) = X^5`. -/
noncomputable def sexticPW (a : ℝ) : ℝ[X] :=
  Polynomial.X ^ 4 + Polynomial.C (15 / 128 * a ^ 8) * Polynomial.X ^ 2 +
    Polynomial.C (9 / 128 * a ^ 10)
/-- Counterterm polynomial `P_W(z) = z^6 + (7/64) a^{10} z^4 + (35/512) a^{12} z^2 +
(25/512) a^{14}` for the octic potential `V'(X) = X^7`. -/
noncomputable def octicPW (a : ℝ) : ℝ[X] :=
  Polynomial.X ^ 6 + Polynomial.C (7 / 64 * a ^ 10) * Polynomial.X ^ 4 +
    Polynomial.C (35 / 512 * a ^ 12) * Polynomial.X ^ 2 + Polynomial.C (25 / 512 * a ^ 14)
private lemma integral_oneCutEquilibriumDensity_even {Q : ℝ[X]} {a : ℝ} (ha : 0 < a)
    (c0 c1 c2 c3 : ℝ) (hQ : ∀ x, Q.eval x = c0 + c1 * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6) :
    ∫ x in Icc (-a) a, oneCutEquilibriumDensity Q a x =
      c0 * (a ^ 2 / 2) + c1 * (a ^ 4 / 8) + c2 * (a ^ 6 / 16) + c3 * (5 * a ^ 8 / 128) := by
  let t : Fin 4 → ℝ × ℕ := ![(c0, 0), (c1, 2), (c2, 4), (c3, 6)]
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun x ↦ ∑ k : Fin 4, (Real.pi)⁻¹ * (t k).1
      * (x ^ (t k).2 * realCutSqrt a x)) fun x hx ↦ by
      dsimp only; rw [oneCutEquilibriumDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd
        (abs_le.mpr hx) h, hQ, ← realCutSqrt_def, Fin.sum_univ_four]; simp [t]; ring,
    integral_finsetSum _ fun k _ ↦ ((by simp_rw [realCutSqrt_def]; fun_prop : Continuous fun
      x : ℝ ↦ x ^ (t k).2 * realCutSqrt a x).continuousOn.integrableOn_Icc).const_mul _]
  simp only [integral_const_mul, Fin.sum_univ_four, t, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, pow_zero, one_mul]
  have hI := integral_Icc_even_pow_mul_realCutSqrt ha
  linear_combination c0 * hI.1 + c1 * hI.2.1 + c2 * hI.2.2.1 + c3 * hI.2.2.2
private lemma isOneCutEquilibrium_even_witness {Vp Q PW : ℝ[X]} {a : ℝ} (ha : 0 < a)
    (c0 c1 c2 c3 : ℝ) (hQ : ∀ x, Q.eval x = c0 + c1 * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6)
    (hm : Q.Monic) (hpoly : ∀ x : ℝ, Vp.eval x ^ 2 - 2 * PW.eval x =
      (c0 + c1 * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6) ^ 2 * (x ^ 2 - a ^ 2))
    (hmass : c0 * (a ^ 2 / 2) + c1 * (a ^ 4 / 8) + c2 * (a ^ 6 / 16) +
      c3 * (5 * a ^ 8 / 128) = 1) : IsOneCutEquilibrium Vp Q PW a :=
  ⟨ha, Polynomial.funext fun x ↦ by simpa [hQ] using hpoly x, hm.leadingCoeff ▸ zero_lt_one,
    (integral_oneCutEquilibriumDensity_even ha c0 c1 c2 c3 hQ).trans hmass⟩
/-- One-cut equilibrium witness for the harmonic potential `V(λ) = λ^2 / 2`
(`mainNPB.tex:220`). -/
theorem isOneCutEquilibrium_harmonic :
    IsOneCutEquilibrium Polynomial.X 1 harmonicPW harmonicEdge :=
  isOneCutEquilibrium_even_witness harmonicEdge_pos 1 0 0 0 (fun _ ↦ by simp)
    monic_one (fun _ ↦ by simp [harmonicPW, harmonicEdge_sq]) (by rw [harmonicEdge_sq]; norm_num)
/-- One-cut equilibrium witness for the quartic potential `V(λ) = λ^4 / 4` (`mainNPB.tex:220`),
with explicit `P_W(z) = z^2 + √(8/27)`. -/
theorem isOneCutEquilibrium_quartic :
    IsOneCutEquilibrium (Polynomial.X ^ 3) (quarticQ quarticEdge)
      (Polynomial.X ^ 2 + Polynomial.C (Real.sqrt (8 / 27))) quarticEdge := by
  have h6 : quarticEdge ^ 6 / 8 = Real.sqrt (8 / 27) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ quarticEdge ^ 6 / 8),
      show (quarticEdge ^ 6 / 8) ^ 2 = (quarticEdge ^ 4) ^ 3 / 64 by ring, quarticEdge_pow_four]
    norm_num
  exact isOneCutEquilibrium_even_witness quarticEdge_pos (quarticEdge ^ 2 / 2) 1 0 0
    (fun _ ↦ by simp [quarticQ_def]; ring) (quarticQ_def _ ▸ monic_X_pow_add_C _ two_ne_zero)
    (fun x ↦ by rw [← h6]; simp only [eval_add, eval_pow, eval_X, eval_C]
                linear_combination x ^ 2 * (3 / 4 * quarticEdge_pow_four))
    (by linear_combination (3 / 8 : ℝ) * quarticEdge_pow_four)
/-- One-cut equilibrium witness for the sextic potential `V(λ) = λ^6 / 6` (`mainNPB.tex:327`). -/
theorem isOneCutEquilibrium_sextic :
    IsOneCutEquilibrium (Polynomial.X ^ 5) (sexticQ sexticEdge) (sexticPW sexticEdge)
      sexticEdge :=
  isOneCutEquilibrium_even_witness sexticEdge_pos (3 / 8 * sexticEdge ^ 4) (sexticEdge ^ 2 / 2)
    1 0 (fun _ ↦ by simp [sexticQ_def]; ring)
    (by rw [sexticQ_def, add_assoc]; exact monic_X_pow_add (by compute_degree!))
    (fun x ↦ by simp [sexticPW]; linear_combination x ^ 4 * (5 / 8 * sexticEdge_pow_six))
    (by linear_combination (5 / 16 : ℝ) * sexticEdge_pow_six)
/-- One-cut equilibrium witness for the octic potential `V(λ) = λ^8 / 8` with the true edge
parameter `a^8 = 128/35` (`octicEdge`). -/
theorem isOneCutEquilibrium_octic :
    IsOneCutEquilibrium (Polynomial.X ^ 7) (octicQ octicEdge) (octicPW octicEdge) octicEdge := by
  exact isOneCutEquilibrium_even_witness octicEdge_pos (5 / 16 * octicEdge ^ 6)
    (3 / 8 * octicEdge ^ 4) (octicEdge ^ 2 / 2) 1 (fun _ ↦ by simp [octicQ_def]; ring)
    (by rw [octicQ_def, add_assoc, add_assoc]; exact monic_X_pow_add (by compute_degree!))
    (fun x ↦ by simp [octicPW]; linear_combination x ^ 6 * (35 / 64 * octicEdge_pow_eight))
    (by linear_combination (35 / 128 : ℝ) * octicEdge_pow_eight)
/-- Refutation of the `a^8 = 64/35` typo in `mainNPB.tex:683`: the resulting octic equilibrium
density integrates to `1/2 ≠ 1` for every counterterm polynomial `PW`. -/
theorem not_isOneCutEquilibrium_octic_typo (PW : ℝ[X]) :
    ¬ IsOneCutEquilibrium (Polynomial.X ^ 7) (octicQ ((64 / 35 : ℝ) ^ ((8 : ℝ)⁻¹))) PW
      ((64 / 35 : ℝ) ^ ((8 : ℝ)⁻¹)) := by
  intro h; have hum := h.unit_mass
  rw [integral_oneCutEquilibriumDensity_even h.a_pos (5 / 16 * _ ^ 6) (3 / 8 * _ ^ 4) (_ ^ 2 / 2)
    1 (fun _ ↦ by simp [octicQ_def]; ring)] at hum
  have h35 : 35 / 128 * ((64 / 35 : ℝ) ^ ((8 : ℝ)⁻¹)) ^ 8 = 1 := by linear_combination hum
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h35; norm_num at h35
/-- Algebraic quadratic equation `-V'(z) G_W(z) + G_W(z)^2 / 2 + P_W(z) = 0` (`eq:solresol`,
`mainNPB.tex:348`). -/
theorem oneCutEquilibriumResolvent_quadratic {Vp Q PW : ℝ[X]} {a : ℝ}
    (h : IsOneCutEquilibrium Vp Q PW a) (z : ℂ) :
    -((Vp.map (algebraMap ℝ ℂ)).eval z) * oneCutEquilibriumResolvent Vp Q a z +
        oneCutEquilibriumResolvent Vp Q a z ^ 2 / 2 + (PW.map (algebraMap ℝ ℂ)).eval z = 0 := by
  have hpoly := congrArg (aeval z) h.poly_factor
  rw [oneCutEquilibriumResolvent_def]
  simp only [map_sub, map_pow, map_mul, map_ofNat, aeval_X, aeval_C,
    eval_map_algebraMap, coe_algebraMap] at hpoly ⊢
  rw [← cutSqrt_sq h.a_pos.ne' z] at hpoly; linear_combination -hpoly / 2
/-- Coincidence between `TauCeti.Probability.semicircleReal 0 (2⁻¹)` and the measure with density
`oneCutEquilibriumDensity 1 harmonicEdge`. -/
theorem semicircleReal_half_eq_withDensity_oneCut :
    TauCeti.Probability.semicircleReal 0 (2⁻¹ : ℝ≥0) =
      volume.withDensity
        (fun x : ℝ ↦ ENNReal.ofReal (oneCutEquilibriumDensity 1 harmonicEdge x)) := by
  rw [semicircleReal_eq_withDensity 0 (by norm_num : (0 : ℝ≥0) < 2⁻¹)]; congr 1; ext x; congr 1
  rw [oneCutEquilibriumDensity_def, harmonicEdge_sq]; simp only [NNReal.coe_inv,
    NNReal.coe_ofNat, sub_zero, eval_one, mul_one]; split_ifs with hx
  · rw [show (4 : ℝ) * 2⁻¹ = 2 by norm_num]; ring
  · push Not at hx; rw [Real.sqrt_eq_zero_of_nonpos (by
      rw [← sq_abs]; nlinarith [harmonicEdge_pos, harmonicEdge_sq, abs_nonneg x]), mul_zero]
/-- Identification of `stieltjesTransform (semicircleReal 0 (2⁻¹))` with
`oneCutEquilibriumResolvent Polynomial.X 1 harmonicEdge` outside `[-√2, √2]`. -/
theorem stieltjesTransform_semicircleReal_half {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge) :
    stieltjesTransform (TauCeti.Probability.semicircleReal 0 (2⁻¹ : ℝ≥0)) z =
      oneCutEquilibriumResolvent Polynomial.X 1 harmonicEdge z := by
  set μ := semicircleReal 0 (2⁻¹ : ℝ≥0)
  have hpos {w : ℂ} (hw : 0 < w.im) :
      stieltjesTransform μ w = oneCutEquilibriumResolvent Polynomial.X 1 harmonicEdge w := by
    set G := oneCutEquilibriumResolvent Polynomial.X 1 harmonicEdge w
    have hq := oneCutEquilibriumResolvent_quadratic isOneCutEquilibrium_harmonic w
    simp only [harmonicPW, Polynomial.map_X, Polynomial.map_C, eval_X, eval_C,
      coe_algebraMap, ofReal_one] at hq
    rw [stieltjesTransform_eq_neg_resolventTransform,
      ← (eq_resolventTransform_semicircleReal_iff (a := 0) (v := 2⁻¹) (w := -G) hw).mpr ⟨by
        simpa [G, oneCutEquilibriumResolvent_def, neg_sub] using
          (im_cutSqrt_pos_of_im_pos harmonicEdge_pos hw).2, by
        simpa [one_div] using
          show (1 / 2 : ℂ) * (-G * -G) + (w - 0) * -G + 1 = 0 by linear_combination hq⟩,
      neg_neg]
  rcases lt_trichotomy 0 z.im with hz_pos | hz_zero | hz_neg
  · exact hpos hz_pos
  · have hx_abs : harmonicEdge < |z.re| := by
      by_contra! hle; exact hz ⟨z.re, abs_le.mp hle, Complex.ext rfl (by simp [hz_zero])⟩
    have hae : ∀ᵐ t : ℝ ∂μ, |t| ≤ harmonicEdge := (ae_mem_Icc_semicircleReal 0 2⁻¹).mono fun t
      ht ↦ abs_le.mpr <| by
        simpa [show 2 * (Real.sqrt 2)⁻¹ = harmonicEdge by
          rw [harmonicEdge_def]; field_simp; norm_num] using ht
    have hadd : Tendsto (fun η : ℝ ↦ z + (η : ℂ) * I) (𝓝[>] 0) (𝓝 z) := by
      simpa using ((by fun_prop : Continuous fun η : ℝ ↦ z + (η : ℂ) * I).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hst : Tendsto (fun η : ℝ ↦ stieltjesTransform μ (z + (η : ℂ) * I)) (𝓝[>] 0)
        (𝓝 (stieltjesTransform μ z)) := by
      simp_rw [stieltjesTransform_apply]; refine tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (|z.re| - harmonicEdge)⁻¹) (Eventually.of_forall fun _ ↦ by fun_prop)
        (Eventually.mono self_mem_nhdsWithin fun η _ ↦ hae.mono fun t _ ↦ by
          rw [norm_inv]; exact inv_anti₀ (sub_pos.mpr hx_abs) <| (by
            linarith [abs_sub_abs_le_abs_sub z.re t] :
              |z.re| - harmonicEdge ≤ |z.re - t|).trans
            (by simpa using abs_re_le_norm (z + (η : ℂ) * I - t))) (integrable_const _)
        (hae.mono fun t ht ↦ ((continuousAt_id.sub continuousAt_const).inv₀ fun h ↦ hz
          ⟨t, abs_le.mp ht, (sub_eq_zero.mp h).symm⟩).tendsto.comp hadd)
    exact tendsto_nhds_unique (hst.congr' (by
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact hpos (by simpa [← hz_zero] using hη))) (by
      simpa [oneCutEquilibriumResolvent_def, Function.comp_def] using (continuousAt_id.sub
        (continuousAt_cutSqrt_of_continuousAt continuousAt_const continuousAt_id
          harmonicEdge_pos hz)).tendsto.comp hadd)
  · have hz_star : starRingEnd ℂ z ∉ ofReal '' Icc (-harmonicEdge) harmonicEdge :=
      fun ⟨_, _, hx⟩ ↦ by simpa [hz_neg.ne] using congrArg im hx
    rw [show stieltjesTransform μ z = starRingEnd ℂ (stieltjesTransform μ (starRingEnd ℂ z)) by
        simp_rw [stieltjesTransform_eq_neg_resolventTransform, Measure.resolventTransform_conj,
          map_neg]; simp, show oneCutEquilibriumResolvent Polynomial.X 1 harmonicEdge z =
        starRingEnd ℂ (oneCutEquilibriumResolvent Polynomial.X 1 harmonicEdge (starRingEnd ℂ z))
        by simp [oneCutEquilibriumResolvent_def, ← cutSqrt_conj harmonicEdge_pos hz_star],
      hpos (show 0 < (starRingEnd ℂ z).im by simpa using hz_neg)]
private lemma tendsto_eval_map_div_pow_cobounded (P : ℝ[X]) :
    Tendsto (fun z : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval z / z ^ P.natDegree) (cobounded ℂ)
      (𝓝 (P.leadingCoeff : ℂ)) := by
  have hsum : Tendsto (fun z : ℂ ↦ (∑ k ∈ Finset.range P.natDegree, (P.coeff k : ℂ) * z⁻¹ ^
      (P.natDegree - k)) + (P.leadingCoeff : ℂ)) (cobounded ℂ) (𝓝 ((∑ _k ∈ Finset.range
      P.natDegree, (0 : ℂ)) + P.leadingCoeff)) := (tendsto_finsetSum _ fun k hk ↦ by
    simpa [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne'] using
      (tendsto_inv₀_cobounded.pow (P.natDegree - k)).const_mul (P.coeff k : ℂ)).add
    tendsto_const_nhds
  rw [Finset.sum_const_zero, zero_add] at hsum; refine hsum.congr' (Eventually.mono
    (ev_norm_gt 0) fun z hz ↦ ?_); dsimp only; have hz0 := norm_pos_iff.mp hz
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), Finset.sum_range_succ, add_div,
    Finset.sum_div, coeff_map, coe_algebraMap, coeff_natDegree,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hz0)]
  refine congrArg (· + (P.leadingCoeff : ℂ)) (Finset.sum_congr rfl fun k hk ↦ by rw [coeff_map,
    coe_algebraMap, inv_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hz0)
    (pow_ne_zero _ hz0), mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hk).le])
private lemma tendsto_cutSqrt_div_cobounded {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℂ ↦ cutSqrt a z / z) (cobounded ℂ) (𝓝 1) := by
  have hu_inv : Tendsto (fun z : ℂ ↦ (joukowskyOuter (z / (a : ℂ)))⁻¹) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) (Eventually.mono (ev_norm_gt a) fun z hz ↦ ?_) (tendsto_inv_atTop_zero.comp
      (by simpa [sub_eq_add_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        (Tendsto.const_mul_atTop (div_pos two_pos ha) (tendsto_norm_cobounded_atTop
          (E := ℂ))).atTop_add tendsto_const_nhds : Tendsto (fun z : ℂ ↦ 2 * ‖z‖ / a - 1)
        (cobounded ℂ) atTop))
    set u := joukowskyOuter (z / (a : ℂ)); have hj : 2 * (z / (a : ℂ)) = u + u⁻¹ := by
      have := joukowsky_joukowskyOuter (z / (a : ℂ)); rw [joukowsky_def] at this
      dsimp [u]; linear_combination -2 * this
    have hnorm := (norm_add_le u u⁻¹).trans (add_le_add_right ((norm_inv u).symm ▸
      inv_le_one_of_one_le₀ (one_le_norm_joukowskyOuter _)) ‖u‖)
    rw [← hj, norm_mul, norm_div, norm_real, Real.norm_of_nonneg ha.le, norm_ofNat,
      ← mul_div_assoc] at hnorm
    exact (norm_inv u).symm ▸ inv_anti₀ (by rw [sub_pos, lt_div_iff₀ ha]; linarith) (by linarith)
  have hrat : Tendsto (fun z : ℂ ↦ (1 - (joukowskyOuter (z / (a : ℂ)))⁻¹ ^ 2) /
      (1 + (joukowskyOuter (z / (a : ℂ)))⁻¹ ^ 2)) (cobounded ℂ) (𝓝 1) := by
    convert ((tendsto_const_nhds (x := (1 : ℂ))).sub (hu_inv.pow 2)).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add (hu_inv.pow 2)) (by norm_num) using 2; norm_num
  refine hrat.congr' (Eventually.mono (ev_norm_gt a) fun z hz ↦ ?_); dsimp only
  set u := joukowskyOuter (z / (a : ℂ)); have hu0 : u ≠ 0 := joukowskyOuter_ne_zero _
  have hu_sq : u + u⁻¹ ≠ 0 := fun h0 ↦ (norm_pos_iff.mp (ha.trans hz)) (by
    dsimp [u] at h0; rw [eq_mul_joukowsky_outer ha.ne' z, h0, zero_div, mul_zero])
  have hu2 : u ^ 2 + 1 ≠ 0 := fun h0 ↦ hu_sq (by rw [show u + u⁻¹ = u⁻¹ * (u ^ 2 + 1) by
    field_simp [hu0], h0, mul_zero])
  rw [show (1 - u⁻¹ ^ 2) / (1 + u⁻¹ ^ 2) = ((a : ℂ) * (u - u⁻¹) / 2) /
      ((a : ℂ) * ((u + u⁻¹) / 2)) from by rw [inv_pow]; field_simp [ofReal_ne_zero.mpr ha.ne',
      hu0, hu_sq, hu2], ← eq_mul_joukowsky_outer ha.ne' z, cutSqrt_def a z]
/-- Cobounded large-`z` normalization `z * G_W(z) → 1` for a one-cut equilibrium
(`mainNPB.tex:350`). -/
theorem tendsto_mul_oneCutEquilibriumResolvent_cobounded {Vp Q PW : ℝ[X]} {a : ℝ}
    (h : IsOneCutEquilibrium Vp Q PW a) (hVp_pos : 0 < Vp.leadingCoeff)
    (hPW_deg : PW.natDegree + 1 = Vp.natDegree) (hPW_lead : PW.leadingCoeff = Vp.leadingCoeff) :
    Tendsto (fun z : ℂ ↦ z * oneCutEquilibriumResolvent Vp Q a z) (cobounded ℂ) (𝓝 1) := by
  set d := PW.natDegree; have h2P : (2 * PW).natDegree ≤ d := natDegree_mul_le.trans (by simp [d])
  have hX2m : (X ^ 2 - C (a ^ 2) : ℝ[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hV2 : (Vp ^ 2).natDegree = 2 * d + 2 := by
    rw [natDegree_pow' (pow_ne_zero 2 hVp_pos.ne'), hPW_deg.symm]; ring
  have hQ_deg : Q.natDegree = d := by
    have hdeg := congrArg natDegree h.poly_factor; rw [natDegree_sub_eq_left_of_natDegree_lt
      (by omega), natDegree_mul (pow_ne_zero 2 (leadingCoeff_ne_zero.mp h.leading_pos.ne'))
      hX2m.ne_zero, natDegree_pow' (pow_ne_zero 2 h.leading_pos.ne'), natDegree_sub_C,
      natDegree_X_pow] at hdeg; omega
  have hQ_lead : Q.leadingCoeff = Vp.leadingCoeff := (sq_eq_sq₀ h.leading_pos.le hVp_pos.le).mp
    (by have hl := congrArg leadingCoeff h.poly_factor; rw [leadingCoeff_sub_of_degree_lt
      (degree_lt_degree (by omega)), leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_pow,
      hX2m.leadingCoeff, mul_one] at hl; exact hl.symm)
  have hden : Tendsto (fun z : ℂ ↦ ((Vp.map (algebraMap ℝ ℂ)).eval z +
      (Q.map (algebraMap ℝ ℂ)).eval z * cutSqrt a z) / z ^ (d + 1)) (cobounded ℂ)
      (𝓝 (2 * (Vp.leadingCoeff : ℂ))) := by
    have hs := (hPW_deg.symm ▸ tendsto_eval_map_div_pow_cobounded Vp).add ((hQ_deg ▸
      tendsto_eval_map_div_pow_cobounded Q).mul (tendsto_cutSqrt_div_cobounded h.a_pos))
    rw [hQ_lead, mul_one, ← two_mul] at hs; exact hs.congr' (Eventually.mono (ev_norm_gt 0) fun
      z hz ↦ by dsimp only; rw [pow_succ]; field_simp [norm_pos_iff.mp hz])
  have hc2 : 2 * (Vp.leadingCoeff : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hVp_pos.ne')
  refine (div_self hc2 ▸ (((hPW_lead ▸ tendsto_eval_map_div_pow_cobounded PW).const_mul 2).congr'
    (Eventually.mono (ev_norm_gt 0) fun z hz ↦ by
      dsimp only; rw [pow_succ]; field_simp [norm_pos_iff.mp hz]; ring) :
      Tendsto (fun z : ℂ ↦ 2 * z * (PW.map (algebraMap ℝ ℂ)).eval z / z ^ (d + 1))
        (cobounded ℂ) (𝓝 (2 * (Vp.leadingCoeff : ℂ)))).div hden hc2).congr'
    (Eventually.mono ((ev_norm_gt 0).and (hden.eventually_ne hc2)) fun z ⟨hz, hden_div⟩ ↦ ?_)
  have hprod : oneCutEquilibriumResolvent Vp Q a z * ((Vp.map (algebraMap ℝ ℂ)).eval z +
      (Q.map (algebraMap ℝ ℂ)).eval z * cutSqrt a z) = 2 * (PW.map (algebraMap ℝ ℂ)).eval z := by
    have hq := oneCutEquilibriumResolvent_quadratic h z
    rw [oneCutEquilibriumResolvent_def] at hq ⊢; linear_combination -2 * hq
  simp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ (pow_ne_zero _ (norm_pos_iff.mp hz)),
    show 2 * z * (PW.map (algebraMap ℝ ℂ)).eval z = z * (2 * (PW.map (algebraMap ℝ ℂ)).eval z) by
      ring, ← hprod, ← mul_assoc]
  exact mul_div_cancel_right₀ _ fun h0 ↦ hden_div (by rw [h0, zero_div])
private lemma real_sqrt_sub_sq_div {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Real.sqrt (a ^ 2 - t ^ 2) = a * Real.sqrt (1 - (t / a) ^ 2) := by
  rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  congr 1; field_simp [ha.ne']
private lemma regHilbert_scale {a c : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Ioo (-a) a) (Q : ℝ[X])
    (g : ℝ → ℝ) (hg : EqOn (oneCutEquilibriumDensity Q a) (fun t ↦ c * g (t / a)) (Icc (-a) a)) :
    regHilbert (-a) a (oneCutEquilibriumDensity Q a) x = c * regHilbert (-1) 1 g (x / a) := by
  have haff := regHilbert_affine ha.ne' (m := 0) (a := -1) (b := 1) (ξ := x / a)
    (fun t ↦ c * g (t / a))
  simp only [zero_add, mul_neg_one, mul_one, mul_div_cancel₀ _ ha.ne',
    mul_div_cancel_left₀ _ ha.ne'] at haff
  rw [regHilbert_def, hg ⟨hx.1.le, hx.2.le⟩, intervalIntegral.integral_congr fun t ht ↦ by
      rw [hg (uIcc_of_le (hx.1.le.trans hx.2.le) ▸ ht)], ← regHilbert_def, haff, regHilbert_def,
    regHilbert_def]; simp_rw [← mul_sub, mul_div_assoc, intervalIntegral.integral_const_mul]; ring
/-- Equilibrium Hilbert transform identity `V'(λ) = P ∫ μ_W(λ') / (λ - λ') dλ'` (`eq:distrib`,
`mainNPB.tex:214`) for the harmonic potential `V'(λ) = λ`. -/
theorem regHilbert_harmonic_eq {x : ℝ} (hx : x ∈ Set.Ioo (-harmonicEdge) harmonicEdge) :
    ProbabilityTheory.regHilbert (-harmonicEdge) harmonicEdge
        (oneCutEquilibriumDensity 1 harmonicEdge) x = x := by
  have ha := harmonicEdge_pos
  rw [regHilbert_scale (c := harmonicEdge * (Real.pi)⁻¹) ha hx 1 (fun t ↦ Real.sqrt (1 - t ^ 2))
      fun t ht ↦ by rw [oneCutEquilibriumDensity_def, ite_eq_left_iff.mpr fun h ↦
        absurd (abs_le.mpr ht) h, real_sqrt_sub_sq_div ha]; simp; ring,
    regHilbert_unitSemicircle ⟨(lt_div_iff₀ ha).mpr (by linarith [hx.1]),
      (div_lt_one ha).mpr hx.2⟩]
  field_simp [ha.ne', Real.pi_pos.ne']
/-- Equilibrium Hilbert transform identity `V'(λ) = P ∫ μ_W(λ') / (λ - λ') dλ'` (`eq:distrib`,
`mainNPB.tex:214`) for the quartic potential `V'(λ) = λ^3`. -/
theorem regHilbert_quartic_eq {x : ℝ} (hx : x ∈ Set.Ioo (-quarticEdge) quarticEdge) :
    ProbabilityTheory.regHilbert (-quarticEdge) quarticEdge
        (oneCutEquilibriumDensity (quarticQ quarticEdge) quarticEdge) x = x ^ 3 := by
  have ha := quarticEdge_pos; set w := x / quarticEdge
  have hw : w ∈ Ioo (-1 : ℝ) 1 := ⟨(lt_div_iff₀ ha).mpr (by linarith [hx.1]),
    (div_lt_one ha).mpr hx.2⟩
  rw [regHilbert_scale (c := quarticEdge ^ 3 * (Real.pi)⁻¹) ha hx (quarticQ quarticEdge)
    (fun t ↦ (t ^ 2 + 1 / 2) * Real.sqrt (1 - t ^ 2)) fun t ht ↦ by
      rw [oneCutEquilibriumDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ht) h,
        quarticQ_def, real_sqrt_sub_sq_div ha]; simp only [eval_add, eval_pow, eval_X, eval_C]
      field_simp [ha.ne', Real.pi_pos.ne']]
  have h1mw : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hden (t : ℝ) : Real.sqrt (1 - t ^ 2) + Real.sqrt (1 - w ^ 2) ≠ 0 := by
    linarith [Real.sqrt_nonneg (1 - t ^ 2), Real.sqrt_pos.mpr h1mw]
  have hsemi_int : IntervalIntegrable (fun t ↦ (Real.sqrt (1 - t ^ 2) - Real.sqrt (1 - w ^ 2)) /
      (w - t)) volume (-1) 1 := ((Continuous.div (by fun_prop : Continuous fun t : ℝ ↦ w + t)
      (by fun_prop) hden).intervalIntegrable (-1) 1).congr_ae ((ae_restrict_iff'
      measurableSet_uIoc).mpr <| by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton w)] with t hne ht
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        simp only [Pi.div_apply]; field_simp [sub_ne_zero.mpr (Ne.symm hne), hden t]
        nlinarith [Real.sq_sqrt (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2),
          Real.sq_sqrt h1mw.le])
  have hreg := regHilbert_unitSemicircle hw; rw [regHilbert_def] at hreg ⊢
  rw [show (∫ t in (-1 : ℝ)..1, ((t ^ 2 + 1 / 2) * Real.sqrt (1 - t ^ 2) - (w ^ 2 + 1 / 2) *
      Real.sqrt (1 - w ^ 2)) / (w - t)) + (w ^ 2 + 1 / 2) * Real.sqrt (1 - w ^ 2) *
      Real.log ((w - -1) / (1 - w)) = Real.pi * w ^ 3 by
    rw [intervalIntegral.integral_congr_ae (g := fun t ↦ (w ^ 2 + 1 / 2) * ((Real.sqrt (1 - t ^ 2)
        - Real.sqrt (1 - w ^ 2)) / (w - t)) - (t * Real.sqrt (1 - t ^ 2) + w * Real.sqrt
        (1 - t ^ 2))) (by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton w)] with t hne _
          field_simp [sub_ne_zero.mpr (Ne.symm hne)]; ring), intervalIntegral.integral_sub
      (hsemi_int.const_mul _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable
        (by fun_prop) _ _), show ∫ t in (-1 : ℝ)..1, t * Real.sqrt (1 - t ^ 2) = 0 from by
        have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) fun t ↦ t * Real.sqrt
          (1 - t ^ 2); simp only [neg_neg, neg_sq, neg_mul, intervalIntegral.integral_neg] at h
        linarith, zero_add, intervalIntegral.integral_const_mul, show ∫ t in (-1 : ℝ)..1,
        Real.sqrt (1 - t ^ 2) = Real.pi / 2 from by
        have hm := (integral_Icc_even_pow_mul_realCutSqrt (a := 1) zero_lt_one).1
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)] at hm
        simp only [realCutSqrt_def, one_pow] at hm
        linarith [(inv_mul_eq_iff_eq_mul₀ Real.pi_pos.ne').mp hm]]
    linear_combination (w ^ 2 + 1 / 2) * hreg]
  simp only [w]; field_simp [ha.ne', Real.pi_pos.ne']

/-! ### Section 7: Free-potential Burgers characteristics and PDE (`mainNPB.tex:696, 700`) -/
/-- Diffusive semicircle spreading resolvent `G_t(z, t) = (z - √(z^2 - 2 - 4t)) / (1 + 2t)`
without confining potential (`mainNPB.tex:696`). -/
noncomputable def semicircleSpreadResolvent (z : ℂ) (t : ℝ) : ℂ :=
  (z - cutSqrt (Real.sqrt (2 + 4 * t)) z) / (1 + 2 * (t : ℂ))
theorem semicircleSpreadResolvent_def (z : ℂ) (t : ℝ) :
    semicircleSpreadResolvent z t =
      (z - cutSqrt (Real.sqrt (2 + 4 * t)) z) / (1 + 2 * (t : ℂ)) := (rfl)
/-- Spreading resolvent from a point mass at the origin:
`G_ts(z, t) = (z - √(z^2 - 4t)) / (2t)` (`mainNPB.tex:696`). -/
noncomputable def diracSpreadResolvent (z : ℂ) (t : ℝ) : ℂ :=
  (z - cutSqrt (Real.sqrt (4 * t)) z) / (2 * (t : ℂ))
theorem diracSpreadResolvent_def (z : ℂ) (t : ℝ) :
    diracSpreadResolvent z t = (z - cutSqrt (Real.sqrt (4 * t)) z) / (2 * (t : ℂ)) := (rfl)
@[simp]
theorem semicircleSpreadResolvent_zero (z : ℂ) :
    semicircleSpreadResolvent z 0 = oneCutEquilibriumResolvent Polynomial.X 1 harmonicEdge z := by
  rw [semicircleSpreadResolvent_def, oneCutEquilibriumResolvent_def, harmonicEdge_def]; simp
private lemma sub_cutSqrt_eq_mul_inv {a : ℝ} (ha : a ≠ 0) (z : ℂ) :
    z - cutSqrt a z = (a : ℂ) * (joukowskyOuter (z / (a : ℂ)))⁻¹ := by
  have hj := eq_mul_joukowsky_outer ha z; rw [cutSqrt_def a z]; nth_rw 1 [hj]; ring
/-- Characteristic fixed-point relation `G_t(z, t) = G_0(z - G_t(z, t) t)` for the spreading
semicircle (`mainNPB.tex:696`). -/
theorem semicircleSpreadResolvent_char {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-Real.sqrt (2 + 4 * t)) (Real.sqrt (2 + 4 * t))) :
    let w := z - semicircleSpreadResolvent z t * (t : ℂ)
    w ∉ Complex.ofReal '' Set.Icc (-harmonicEdge) harmonicEdge ∧
      semicircleSpreadResolvent z t = semicircleSpreadResolvent w 0 := by
  set a_t := Real.sqrt (2 + 4 * t); set r := Real.sqrt (1 + 2 * t)
  have hat_pos : 0 < a_t := Real.sqrt_pos.mpr (by linarith)
  have hat_eq : a_t = harmonicEdge * r := by
    dsimp [a_t, r]; rw [harmonicEdge_def, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  let u := joukowskyOuter (z / (a_t : ℂ)); set v := (r : ℂ) * u
  have hGt : semicircleSpreadResolvent z t = (a_t : ℂ) * u⁻¹ / (1 + 2 * (t : ℂ)) := by
    rw [semicircleSpreadResolvent_def, sub_cutSqrt_eq_mul_inv hat_pos.ne']
  have hne : (harmonicEdge : ℂ) ≠ 0 ∧ (r : ℂ) ≠ 0 ∧ u ≠ 0 ∧ (1 + 2 * (t : ℂ)) ≠ 0 :=
    ⟨by exact_mod_cast harmonicEdge_pos.ne', by exact_mod_cast (by positivity : r ≠ 0),
      joukowskyOuter_ne_zero _, by exact_mod_cast (by linarith : 0 < 1 + 2 * t).ne'⟩
  have hrsq : (r : ℂ) ^ 2 = 1 + 2 * (t : ℂ) := by exact_mod_cast Real.sq_sqrt (by linarith)
  have hv1 : 1 < ‖v‖ := by
    simpa [v, norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r)] using one_lt_mul_of_le_of_lt
      (Real.one_le_sqrt.mpr (by linarith)) (one_lt_norm_joukowskyOuter_of_notMem_Icc hat_pos hz)
  have hw_eq : (z - semicircleSpreadResolvent z t * (t : ℂ)) / (harmonicEdge : ℂ) =
      joukowsky v := by
    rw [hGt, eq_mul_joukowsky_outer hat_pos.ne' z, joukowsky_def]; dsimp only [v, u]; rw [hat_eq]
    push_cast; field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]; rw [hrsq]; ring
  refine ⟨notMem_Icc_of_one_lt_joukowskyOuter harmonicEdge_pos hv1 hw_eq, ?_⟩
  rw [semicircleSpreadResolvent_zero, oneCutEquilibriumResolvent_def, Polynomial.map_X,
    Polynomial.map_one, eval_X, eval_one, one_mul, sub_cutSqrt_eq_mul_inv harmonicEdge_pos.ne',
    hw_eq, joukowskyOuter_joukowsky hv1, hGt]; dsimp only [v, u]; rw [hat_eq]
  push_cast; field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]; rw [hrsq]
/-- Characteristic fixed-point relation `G_ts(z, t) = (z - G_ts(z, t) t)⁻¹` for the Dirac
point-mass spreading (`mainNPB.tex:696`). -/
theorem diracSpreadResolvent_char {t : ℝ} (ht : 0 < t) (z : ℂ) :
    let w := z - diracSpreadResolvent z t * (t : ℂ)
    w ≠ 0 ∧ diracSpreadResolvent z t = stieltjesTransform (Measure.dirac 0) w := by
  set a_t := Real.sqrt (4 * t); let u := joukowskyOuter (z / (a_t : ℂ))
  have hat_pos : 0 < a_t := Real.sqrt_pos.mpr (by positivity)
  have hne : (a_t : ℂ) ≠ 0 ∧ u ≠ 0 ∧ (t : ℂ) ≠ 0 :=
    ⟨by exact_mod_cast hat_pos.ne', joukowskyOuter_ne_zero _, by exact_mod_cast ht.ne'⟩
  have hGt : diracSpreadResolvent z t = (a_t : ℂ) * u⁻¹ / (2 * (t : ℂ)) := by
    rw [diracSpreadResolvent_def, sub_cutSqrt_eq_mul_inv hat_pos.ne']
  have hw_eq : z - diracSpreadResolvent z t * (t : ℂ) = (a_t : ℂ) * u / 2 := by
    rw [hGt]; nth_rw 1 [eq_mul_joukowsky_outer hat_pos.ne' z]
    rw [show joukowskyOuter (z / (a_t : ℂ)) = u from rfl]; field_simp [hne.2.2, hne.2.1]; ring
  refine ⟨hw_eq ▸ div_ne_zero (mul_ne_zero hne.1 hne.2.1) two_ne_zero, ?_⟩
  rw [stieltjesTransform_apply, integral_dirac, ofReal_zero, sub_zero, hw_eq, hGt]
  field_simp [hne.1, hne.2.1, hne.2.2]; rw [show (a_t : ℂ) ^ 2 = 4 * (t : ℂ) by
    exact_mod_cast Real.sq_sqrt (by positivity)]; norm_num
private lemma hasDerivAt_cutSqrt_gen {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {a : 𝕜 → ℝ} {f : 𝕜 → ℂ} {t : 𝕜} {a' f' : ℂ} (ha_cont : ContinuousAt a t)
    (haC : HasDerivAt (fun s ↦ (a s : ℂ)) a' t) (hf : HasDerivAt f f' t) (ha_pos : 0 < a t)
    (hz : f t ∉ ofReal '' Icc (-(a t)) (a t)) : HasDerivAt (fun s ↦ cutSqrt (a s) (f s))
      ((f t * f' - (a t : ℂ) * a') / cutSqrt (a t) (f t)) t := by
  have hcont := continuousAt_cutSqrt_of_continuousAt ha_cont hf.continuousAt ha_pos hz
  have hcut0 := cutSqrt_ne_zero_of_notMem_Icc ha_pos hz; rw [hasDerivAt_iff_tendsto_slope]
  have hsum0 : cutSqrt (a t) (f t) + cutSqrt (a t) (f t) ≠ 0 := by simpa [two_mul] using hcut0
  refine ((by
    convert (hasDerivAt_iff_tendsto_slope.mp ((hf.fun_pow 2).fun_sub (haC.fun_pow 2))).div
      ((hcont.fun_add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds) hsum0 using 2
    field_simp [hcut0]; ring : Tendsto (fun s ↦ slope (fun x ↦ f x ^ 2 - (a x : ℂ) ^ 2) t s /
      (cutSqrt (a s) (f s) + cutSqrt (a t) (f t))) (𝓝[≠] t) _)).congr' ?_
  filter_upwards [((ha_cont.eventually (Ioi_mem_nhds ha_pos)).and ((hcont.fun_add
    continuousAt_const).eventually_ne hsum0)).filter_mono nhdsWithin_le_nhds] with s ⟨hp, hs⟩
  rw [slope, slope, vsub_eq_sub, vsub_eq_sub, smul_div_assoc]; exact congrArg _ (div_eq_of_eq_mul
    hs (by linear_combination cutSqrt_sq ha_pos.ne' (f t) - cutSqrt_sq hp.ne' (f s)))
/-- Complex derivative `∂_z (cutSqrt a z) = z / cutSqrt a z` off the cut `[-a, a]`. -/
theorem hasDerivAt_cutSqrt_complex {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    HasDerivAt (cutSqrt a) (z / cutSqrt a z) z := by
  simpa using hasDerivAt_cutSqrt_gen continuousAt_const (hasDerivAt_const z (a : ℂ))
    (hasDerivAt_id z) ha hz
/-- Edge-parameter derivative `∂_t (cutSqrt (a t) z) = -(a t * a') / cutSqrt (a t) z`
off the cut `[-(a t), a t]`. -/
theorem hasDerivAt_cutSqrt_edge {a : ℝ → ℝ} {a' t : ℝ} (ha_deriv : HasDerivAt a a' t)
    (ha_pos : 0 < a t) {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-(a t)) (a t)) :
    HasDerivAt (fun s : ℝ ↦ cutSqrt (a s) z) (-((a t * a' : ℝ) : ℂ) / cutSqrt (a t) z) t := by
  simpa [mul_comm] using (hasDerivAt_cutSqrt_gen ha_deriv.continuousAt ha_deriv.ofReal_comp
    (hasDerivAt_const t z) ha_pos hz).congr_deriv (by ring)
private lemma spreadResolvent_burgers (d0 : ℝ) {t : ℝ} (ht : 0 < d0 + 2 * t) {z : ℂ}
    (hz : z ∉ ofReal '' Icc (-Real.sqrt (2 * d0 + 4 * t)) (Real.sqrt (2 * d0 + 4 * t))) :
    let G : ℝ → ℂ → ℂ := fun s w ↦ (w - cutSqrt (Real.sqrt (2 * d0 + 4 * s)) w) /
      ((d0 : ℂ) + 2 * (s : ℂ))
    deriv (fun s : ℝ ↦ G s z) t + G t z * deriv (fun w : ℂ ↦ G t w) z = 0 := by
  intro G; have ht2 : 0 < 2 * d0 + 4 * t := by linarith
  have hat_pos : 0 < Real.sqrt (2 * d0 + 4 * t) := Real.sqrt_pos.mpr ht2
  have htC : (d0 : ℂ) + 2 * (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd_t := ((hasDerivAt_cutSqrt_edge ((((hasDerivAt_id' t).const_mul 4).congr_deriv
      (mul_one 4)).const_add (2 * d0) |>.sqrt ht2.ne') hat_pos hz).const_sub z).fun_div
    (by simpa using (((hasDerivAt_id' t).const_mul 2).const_add d0).ofReal_comp :
      HasDerivAt (fun s : ℝ ↦ (d0 : ℂ) + 2 * (s : ℂ)) 2 t) htC
  have hSsq := cutSqrt_sq hat_pos.ne' z; rw [← ofReal_pow, Real.sq_sqrt ht2.le] at hSsq
  rw [hd_t.deriv, (((hasDerivAt_id' z).fun_sub (hasDerivAt_cutSqrt_complex hat_pos hz)).div_const
      _).deriv, show Real.sqrt (2 * d0 + 4 * t) * (4 / (2 * Real.sqrt (2 * d0 + 4 * t))) = 2 by
      field_simp [hat_pos.ne']; ring]; dsimp only [G]; push_cast at hSsq ⊢
  field_simp [htC, cutSqrt_ne_zero_of_notMem_Icc hat_pos hz]; linear_combination hSsq
/-- Inviscid Burgers PDE `∂_t G_t + G_t ∂_z G_t = 0` for the spreading semicircle resolvent
(`mainNPB.tex:696`). -/
theorem semicircleSpreadResolvent_burgers {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-Real.sqrt (2 + 4 * t)) (Real.sqrt (2 + 4 * t))) :
    deriv (fun s : ℝ ↦ semicircleSpreadResolvent z s) t +
      semicircleSpreadResolvent z t *
        deriv (fun w : ℂ ↦ semicircleSpreadResolvent w t) z = 0 := by
  simpa only [show ∀ s w, semicircleSpreadResolvent w s = (w - cutSqrt (Real.sqrt (2 * 1 + 4 * s))
      w) / ((1 : ℝ) + 2 * (s : ℂ)) from fun s w ↦ by rw [semicircleSpreadResolvent_def]; norm_num]
    using spreadResolvent_burgers 1 (by linarith) (by simpa using hz)
/-- Inviscid Burgers PDE `∂_t G_ts + G_ts ∂_z G_ts = 0` for the Dirac point-mass spreading
(`mainNPB.tex:696`). -/
theorem diracSpreadResolvent_burgers {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-Real.sqrt (4 * t)) (Real.sqrt (4 * t))) :
    deriv (fun s : ℝ ↦ diracSpreadResolvent z s) t +
      diracSpreadResolvent z t * deriv (fun w : ℂ ↦ diracSpreadResolvent w t) z = 0 := by
  simpa only [show ∀ s w, diracSpreadResolvent w s = (w - cutSqrt (Real.sqrt (2 * 0 + 4 * s)) w)
      / (((0 : ℝ) : ℂ) + 2 * (s : ℂ)) from fun s w ↦ by rw [diracSpreadResolvent_def]; simp]
    using spreadResolvent_burgers 0 (by linarith) (by simpa using hz)
/-- Free `R`-transform relation `G_W(R(w) + w⁻¹) = w` (`mainNPB.tex:700`) for the harmonic
equilibrium `G_W(z) = z - √(z^2 - 2)` where `R(w) = w / 2` (`0 < ‖w‖ < √2`). -/
theorem oneCutEquilibriumResolvent_harmonic_rTransform {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ < harmonicEdge) :
    oneCutEquilibriumResolvent Polynomial.X 1 harmonicEdge (w / 2 + w⁻¹) = w := by
  set u := (harmonicEdge : ℂ) / w; have heC : (harmonicEdge : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr harmonicEdge_pos.ne'
  simp only [oneCutEquilibriumResolvent_def, Polynomial.map_X, Polynomial.map_one, eval_X,
    eval_one, one_mul, sub_cutSqrt_eq_mul_inv harmonicEdge_pos.ne']
  rw [show (w / 2 + w⁻¹) / (harmonicEdge : ℂ) = joukowsky u by
      rw [joukowsky_def]; dsimp [u]; field_simp [hw0, heC]
      rw [show (harmonicEdge : ℂ) ^ 2 = 2 by exact_mod_cast harmonicEdge_sq]; ring,
    joukowskyOuter_joukowsky (by
      rw [norm_div, norm_real, Real.norm_of_nonneg harmonicEdge_pos.le]
      exact (one_lt_div (norm_pos_iff.mpr hw0)).mpr hw)]
  dsimp [u]; field_simp [hw0, heC]

end Papers.arxiv_2511_05727
