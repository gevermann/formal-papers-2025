module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import PaperLib.Analysis.SpecificLimits.KummerRaabe
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecificLimits.Catalan

/-!
# Large-`N` Stirling Prefactor Asymptotics and Signed Saddle-Point Rate Function

This module formalizes the large-`N` asymptotic prefactor analysis, the signed four-fermion
Schwinger-Dyson saddle-point equation, the Catalan generating-function expansion, and the universal
rate function `h_p(x)` from Section 7 of Delporte, La Scala, Sasakura, and Toriumi
(`arXiv:2510.20398v1`).

## Main declarations

* `Papers.arxiv_2510_20398.normDensityPrefactor`: exact finite-`N` norm-distribution prefactor.
* `Papers.arxiv_2510_20398.prefactorLimit`: leading large-`N` exponential rate of the prefactor.
* `Papers.arxiv_2510_20398.tendsto_log_gamma_half_sub_stirling`: Stirling asymptotic expansion
  for `log Γ((N + c) / 2)`.
* `Papers.arxiv_2510_20398.tendsto_log_normDensityPrefactor_div`: cancellation of `N log N`
  terms and convergence of `(log normDensityPrefactor) / (N p)` to `prefactorLimit`.
* `Papers.arxiv_2510_20398.universalRate`, `Papers.arxiv_2510_20398.universalRateC`: real and
  complex universal rate function `h_p(x)`.
* `Papers.arxiv_2510_20398.signedEffAction`, `Papers.arxiv_2510_20398.signedSaddle`: transverse
  signed effective action and physical saddle branch, stationary equation, Catalan series expansion,
  and combination with `prefactorLimit` into `universalRateC`.

## Source correspondence

* `arXiv:2510.20398v1`, Section 7 (`eq:gamma-large-n`, `eq:large-N-constants-contrib`,
  `eq:seff-of-q-matrix`, `eq:defofxifirst`, `eq:subcritical-signed-saddle`,
  `eq:supercritial-signed-conjugate-saddlepoints`, `eq:four-fermi-saddlepoint-qstar-contrib`,
  `eq:nhb`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20398

open Filter Topology

/-! ### Part 1: Prefactor Stirling Asymptotics and Universal Rate Function -/

/-- Exact finite-`N` prefactor of the signed and genuine eigenvector-norm distributions (all
factors multiplying `Z_⊥` up to overall sign). -/
noncomputable def normDensityPrefactor (N p : ℕ) (α ν : ℝ) : ℝ :=
  ((∏ i ∈ Finset.Icc 1 p, TauCeti.roundSphereVolume (N - i)) /
    TauCeti.specialOrthogonalGroupVolume p) *
  ((p : ℝ) - 2) *
  ((α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2)) *
  ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ) + ((p * (N - 1) : ℕ) : ℝ)) *
  Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2)))

theorem normDensityPrefactor_def (N p : ℕ) (α ν : ℝ) :
    normDensityPrefactor N p α ν =
      ((∏ i ∈ Finset.Icc 1 p, TauCeti.roundSphereVolume (N - i)) /
        TauCeti.specialOrthogonalGroupVolume p) *
      ((p : ℝ) - 2) *
      ((α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2)) *
      ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ) + ((p * (N - 1) : ℕ) : ℝ)) *
      Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) := by
  rfl

private lemma specialOrthogonalGroupVolume_pos_of_pos {p : ℕ} (hp : 1 ≤ p) :
    0 < TauCeti.specialOrthogonalGroupVolume p := by
  have h1 := TauCeti.orthogonalGroupVolume_pos p
  have h2 := TauCeti.orthogonalGroupVolume_eq_two_mul_specialOrthogonalGroupVolume hp
  linarith

/-- Strict positivity of `normDensityPrefactor` in the physical regime `p ≥ 3`, `α > 0`, `ν > 0`. -/
theorem normDensityPrefactor_pos (N : ℕ) {p : ℕ} (hp : 3 ≤ p) {α ν : ℝ} (hα : 0 < α)
    (hν : 0 < ν) : 0 < normDensityPrefactor N p α ν := by
  rw [normDensityPrefactor_def]
  have hprod : 0 < ∏ i ∈ Finset.Icc 1 p, TauCeti.roundSphereVolume (N - i) :=
    Finset.prod_pos fun i _ ↦ TauCeti.roundSphereVolume_pos (N - i)
  have hso : 0 < TauCeti.specialOrthogonalGroupVolume p :=
    specialOrthogonalGroupVolume_pos_of_pos (by omega)
  have hp2 : 0 < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hfac : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hbase : 0 < α * (p.factorial : ℝ) / Real.pi :=
    div_pos (mul_pos hα hfac) Real.pi_pos
  exact mul_pos (mul_pos (mul_pos (mul_pos (div_pos hprod hso) hp2)
    (Real.rpow_pos_of_pos hbase _)) (Real.rpow_pos_of_pos hν _)) (Real.exp_pos _)

/-- Leading large-`N` exponential rate per `N p` of `normDensityPrefactor` under the scaling
`ν = νtilde / N ^ (1 / (2 (p - 2)))`. -/
noncomputable def prefactorLimit (p : ℕ) (α νtilde : ℝ) : ℝ :=
  (1 / 2) * Real.log (2 * Real.exp 1 * α * (p.factorial : ℝ) / νtilde ^ (2 * (p - 2))) -
    α * (p.factorial : ℝ) / ((p : ℝ) * νtilde ^ (2 * (p - 2)))

theorem prefactorLimit_def (p : ℕ) (α νtilde : ℝ) :
    prefactorLimit p α νtilde =
      (1 / 2) * Real.log (2 * Real.exp 1 * α * (p.factorial : ℝ) / νtilde ^ (2 * (p - 2))) -
        α * (p.factorial : ℝ) / ((p : ℝ) * νtilde ^ (2 * (p - 2))) := by
  rfl

/-- Stirling asymptotic formula for `log Γ((N + c) / 2)` as `N → ∞` with fixed shift `c : ℝ`. -/
theorem tendsto_log_gamma_half_sub_stirling (c : ℝ) :
    Tendsto
      (fun N : ℕ ↦ Real.log (Real.Gamma (((N : ℝ) + c) / 2)) -
        ((((N : ℝ) + c - 1) / 2) * Real.log (((N : ℝ) + c) / 2) -
          ((N : ℝ) + c) / 2 + Real.log (2 * Real.pi) / 2))
      atTop (𝓝 0) := by
  have hx_top : Tendsto (fun N : ℕ ↦ ((N : ℝ) + c) / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbound_zero : Tendsto (fun N : ℕ ↦ 2 / ((1 - Real.cos (Real.pi / 2)) ^ 3 *
      (((N : ℝ) + c) / 2))) atTop (𝓝 0) := by
    rw [Real.cos_pi_div_two]
    simpa using tendsto_const_nhds.div_atTop hx_top
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_zero
  filter_upwards [hx_top.eventually_gt_atTop 0] with N hNpos
  set x : ℝ := ((N : ℝ) + c) / 2
  have hs0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hNpos)
  have harg : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt hNpos), abs_zero]
    linarith [Real.pi_pos]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (x : ℂ)) (δ := Real.pi / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) harg hs0
  have hgamma_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hNpos
  have hnorm_gamma : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hgamma_pos)]
  have hnorm_x : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hNpos)]
  rw [hnorm_gamma, hnorm_x, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hst
  have hlin : x - 1 / 2 = ((N : ℝ) + c - 1) / 2 := by
    dsimp [x]
    ring
  rw [hlin] at hst
  simpa [Real.norm_eq_abs] using hst

private lemma tendsto_log_sphere_sub_half_mul_log_div (i : ℕ) :
    Tendsto
      (fun N : ℕ ↦ (Real.log (TauCeti.roundSphereVolume (N - i)) +
        ((N : ℝ) / 2) * Real.log (N : ℝ)) / (N : ℝ))
      atTop (𝓝 ((Real.log Real.pi + Real.log 2 + 1) / 2)) := by
  set c : ℝ := 1 - (i : ℝ)
  have hst := (tendsto_log_gamma_half_sub_stirling c).div_atTop tendsto_natCast_atTop_atTop
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  have hinvN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1c : Tendsto (fun N : ℕ ↦ 1 + c / (N : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinvN)
  have hlog1c : Tendsto (fun N : ℕ ↦ Real.log (1 + c / (N : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1c
  have hcoef : Tendsto (fun N : ℕ ↦ ((N : ℝ) + c - 1) / (2 * (N : ℝ))) atTop (𝓝 (1 / 2)) := by
    have heq : (fun N : ℕ ↦ ((N : ℝ) + c - 1) / (2 * (N : ℝ))) =ᶠ[atTop]
        (fun N : ℕ ↦ 1 / 2 + ((c - 1) / 2) * (N : ℝ)⁻¹) := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      field_simp
      ring
    refine Tendsto.congr' heq.symm ?_
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinvN)
  have hrem : Tendsto
      (fun N : ℕ ↦ (Real.log 2 + ((c / 2) * Real.log Real.pi + c / 2 -
        Real.log (2 * Real.pi) / 2 + ((c - 1) / 2) * Real.log 2)) * (N : ℝ)⁻¹ +
        ((-(c - 1) / 2) * (Real.log (N : ℝ) / (N : ℝ))) -
        (((N : ℝ) + c - 1) / (2 * (N : ℝ))) * Real.log (1 + c / (N : ℝ)) -
        (Real.log (Real.Gamma (((N : ℝ) + c) / 2)) -
          ((((N : ℝ) + c - 1) / 2) * Real.log (((N : ℝ) + c) / 2) -
            ((N : ℝ) + c) / 2 + Real.log (2 * Real.pi) / 2)) / (N : ℝ) +
        (Real.log Real.pi + Real.log 2 + 1) / 2)
      atTop (𝓝 ((Real.log Real.pi + Real.log 2 + 1) / 2)) := by
    have h0a : Tendsto (fun N : ℕ ↦ (Real.log 2 + ((c / 2) * Real.log Real.pi + c / 2 -
        Real.log (2 * Real.pi) / 2 + ((c - 1) / 2) * Real.log 2)) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinvN
    have h0b : Tendsto (fun N : ℕ ↦ (-(c - 1) / 2) * (Real.log (N : ℝ) / (N : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(c - 1) / 2)).mul hlogN
    have h0c : Tendsto (fun N : ℕ ↦ (((N : ℝ) + c - 1) / (2 * (N : ℝ))) *
        Real.log (1 + c / (N : ℝ))) atTop (𝓝 0) := by
      simpa using hcoef.mul hlog1c
    simpa using (((h0a.add h0b).sub h0c).sub hst).add tendsto_const_nhds
  refine hrem.congr' ?_
  filter_upwards [eventually_ge_atTop (i + 2)] with N hN
  have hNi : i ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNc_pos : 0 < (N : ℝ) + c := by
    have : (i : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [c]
    linarith
  have h1c_pos : 0 < 1 + c / (N : ℝ) := by
    have : (1 + c / (N : ℝ)) * (N : ℝ) = (N : ℝ) + c := by
      field_simp [ne_of_gt hNpos]
    nlinarith
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hcast : ((N - i : ℕ) : ℝ) + 1 = (N : ℝ) + c := by
    rw [Nat.cast_sub hNi]
    dsimp [c]
    ring
  rw [hcast]
  have hgamma_pos : 0 < Real.Gamma (((N : ℝ) + c) / 2) :=
    Real.Gamma_pos_of_pos (half_pos hNc_pos)
  have hpi_pos : 0 < Real.pi ^ (((N : ℝ) + c) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  rw [Real.log_div (ne_of_gt (mul_pos zero_lt_two hpi_pos)) (ne_of_gt hgamma_pos),
    Real.log_mul two_ne_zero (ne_of_gt hpi_pos), Real.log_rpow Real.pi_pos]
  have hsplit_arg : ((N : ℝ) + c) / 2 = ((N : ℝ) / 2) * (1 + c / (N : ℝ)) := by
    field_simp [ne_of_gt hNpos]
  have hlog_arg : Real.log (((N : ℝ) + c) / 2) =
      Real.log (N : ℝ) - Real.log 2 + Real.log (1 + c / (N : ℝ)) := by
    rw [hsplit_arg, Real.log_mul (ne_of_gt (half_pos hNpos)) (ne_of_gt h1c_pos),
      Real.log_div (ne_of_gt hNpos) two_ne_zero]
  rw [hlog_arg]
  field_simp [ne_of_gt hNpos]
  ring

/-- Large-`N` asymptotic limit of `(log normDensityPrefactor) / (N p)` under the scaling
`ν = νtilde / N ^ (1 / (2 (p - 2)))`, showing exact cancellation of the `N log N` contributions
from the sphere volumes and the `ν` power. -/
theorem tendsto_log_normDensityPrefactor_div
    {p : ℕ} (hp : 3 ≤ p) {α νtilde : ℝ} (hα : 0 < α) (hν : 0 < νtilde) :
    Tendsto
      (fun N : ℕ ↦ Real.log (normDensityPrefactor N p α
        (νtilde / (N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2))))) / ((N : ℝ) * p))
      atTop
      (𝓝 ((1 / 2) * Real.log (2 * Real.exp 1 * α * p.factorial / νtilde ^ (2 * (p - 2))) -
        α * p.factorial / ((p : ℝ) * νtilde ^ (2 * (p - 2))))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp2_pos : 0 < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hfac_pos : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hνpow_pos : 0 < νtilde ^ (2 * (p - 2)) := pow_pos hν _
  have hfin_sum : ∀ s : Finset ℕ, Tendsto
      (fun N : ℕ ↦ ∑ i ∈ s,
        (Real.log (TauCeti.roundSphereVolume (N - i)) + ((N : ℝ) / 2) * Real.log (N : ℝ)) /
          (N : ℝ))
      atTop (𝓝 ((s.card : ℝ) * ((Real.log Real.pi + Real.log 2 + 1) / 2))) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      simp_rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_one_mul]
      rw [add_comm ((t.card : ℝ) * _)]
      exact (tendsto_log_sphere_sub_half_mul_log_div a).add ih
  have hsum_spheres : Tendsto
      (fun N : ℕ ↦ (∑ i ∈ Finset.Icc 1 p,
        (Real.log (TauCeti.roundSphereVolume (N - i)) + ((N : ℝ) / 2) * Real.log (N : ℝ)) /
          (N : ℝ)) / (p : ℝ))
      atTop (𝓝 ((Real.log Real.pi + Real.log 2 + 1) / 2)) := by
    have hcard : ((Finset.Icc 1 p).card : ℝ) = (p : ℝ) := by
      rw [Nat.card_Icc]
      have : p + 1 - 1 = p := by omega
      simp [this]
    simpa [hcard, mul_div_cancel_left₀ _ (ne_of_gt hp_pos)] using
      (hfin_sum (Finset.Icc 1 p)).div_const (p : ℝ)
  have hinvN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
  set Cp : ℝ := (p : ℝ) ^ 2 * ((p : ℝ) - 1) - ((p : ℝ) ^ 2 - 1) - (p : ℝ)
  set A : ℝ := Real.log (α * (p.factorial : ℝ) / Real.pi)
  set constRem : ℝ := -Real.log (TauCeti.specialOrthogonalGroupVolume p) +
    Real.log ((p : ℝ) - 2) + ((1 - (p : ℝ) ^ 2) / 2) * A + Cp * Real.log νtilde
  set logRem : ℝ := -(Cp / (2 * ((p : ℝ) - 2)))
  have hmain_lim : Tendsto
      (fun N : ℕ ↦ (∑ i ∈ Finset.Icc 1 p,
          (Real.log (TauCeti.roundSphereVolume (N - i)) + ((N : ℝ) / 2) * Real.log (N : ℝ)) /
            (N : ℝ)) / (p : ℝ) +
        (constRem / (p : ℝ)) * (N : ℝ)⁻¹ +
        (logRem / (p : ℝ)) * (Real.log (N : ℝ) / (N : ℝ)) +
        ((1 / 2) * A - ((p : ℝ) - 2) * Real.log νtilde -
          α * (p.factorial : ℝ) / ((p : ℝ) * νtilde ^ (2 * (p - 2)))))
      atTop
      (𝓝 ((Real.log Real.pi + Real.log 2 + 1) / 2 + 0 + 0 +
        ((1 / 2) * A - ((p : ℝ) - 2) * Real.log νtilde -
          α * (p.factorial : ℝ) / ((p : ℝ) * νtilde ^ (2 * (p - 2)))))) :=
    (((hsum_spheres.add (by simpa using tendsto_const_nhds.mul hinvN)).add
      (by simpa using tendsto_const_nhds.mul hlogN)).add tendsto_const_nhds)
  have hlim_eq : (Real.log Real.pi + Real.log 2 + 1) / 2 + 0 + 0 +
      ((1 / 2) * A - ((p : ℝ) - 2) * Real.log νtilde -
        α * (p.factorial : ℝ) / ((p : ℝ) * νtilde ^ (2 * (p - 2)))) =
      (1 / 2) * Real.log (2 * Real.exp 1 * α * p.factorial / νtilde ^ (2 * (p - 2))) -
        α * p.factorial / ((p : ℝ) * νtilde ^ (2 * (p - 2))) := by
    have hA : A = Real.log (α * (p.factorial : ℝ)) - Real.log Real.pi :=
      Real.log_div (ne_of_gt (mul_pos hα hfac_pos)) (ne_of_gt Real.pi_pos)
    have hlog_rhs : Real.log (2 * Real.exp 1 * α * (p.factorial : ℝ) / νtilde ^ (2 * (p - 2))) =
        Real.log 2 + 1 + Real.log (α * (p.factorial : ℝ)) -
          (2 * ((p : ℝ) - 2)) * Real.log νtilde := by
      have hnum : 2 * Real.exp 1 * α * (p.factorial : ℝ) =
          (2 * Real.exp 1) * (α * (p.factorial : ℝ)) := by ring
      rw [hnum, Real.log_div (ne_of_gt (mul_pos (mul_pos zero_lt_two (Real.exp_pos 1))
        (mul_pos hα hfac_pos))) (ne_of_gt hνpow_pos),
        Real.log_mul (ne_of_gt (mul_pos zero_lt_two (Real.exp_pos 1)))
          (ne_of_gt (mul_pos hα hfac_pos)),
        Real.log_mul two_ne_zero (ne_of_gt (Real.exp_pos 1)), Real.log_exp,
        Real.log_pow]
      have hp2_nat : ((2 * (p - 2) : ℕ) : ℝ) = 2 * ((p : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        norm_num
      rw [hp2_nat]
    rw [hA, hlog_rhs]
    ring
  rw [← hlim_eq]
  refine hmain_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (p + 1)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set rN : ℝ := (N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2)))
  have hrN_pos : 0 < rN := Real.rpow_pos_of_pos hNpos _
  set νN : ℝ := νtilde / rN
  have hνN_pos : 0 < νN := div_pos hν hrN_pos
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 p, TauCeti.roundSphereVolume (N - i) :=
    Finset.prod_pos fun i _ ↦ TauCeti.roundSphereVolume_pos (N - i)
  have hso_pos : 0 < TauCeti.specialOrthogonalGroupVolume p :=
    specialOrthogonalGroupVolume_pos_of_pos (by omega)
  have hbase_pos : 0 < α * (p.factorial : ℝ) / Real.pi :=
    div_pos (mul_pos hα hfac_pos) Real.pi_pos
  have hf1_pos : 0 < (∏ i ∈ Finset.Icc 1 p, TauCeti.roundSphereVolume (N - i)) /
      TauCeti.specialOrthogonalGroupVolume p := div_pos hprod_pos hso_pos
  have hf3_pos : 0 < (α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hf4_pos : 0 < νN ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ) +
      ((p * (N - 1) : ℕ) : ℝ)) := Real.rpow_pos_of_pos hνN_pos _
  have hf5_pos : 0 < Real.exp (-(α * (p.factorial : ℝ)) / νN ^ (2 * (p - 2))) := Real.exp_pos _
  rw [normDensityPrefactor_def,
    Real.log_mul (ne_of_gt (mul_pos (mul_pos (mul_pos hf1_pos hp2_pos) hf3_pos) hf4_pos))
      (ne_of_gt hf5_pos),
    Real.log_mul (ne_of_gt (mul_pos (mul_pos hf1_pos hp2_pos) hf3_pos)) (ne_of_gt hf4_pos),
    Real.log_mul (ne_of_gt (mul_pos hf1_pos hp2_pos)) (ne_of_gt hf3_pos),
    Real.log_mul (ne_of_gt hf1_pos) (ne_of_gt hp2_pos),
    Real.log_div (ne_of_gt hprod_pos) (ne_of_gt hso_pos),
    Real.log_prod fun i _ ↦ ne_of_gt (TauCeti.roundSphereVolume_pos (N - i)),
    Real.log_rpow hbase_pos, Real.log_rpow hνN_pos, Real.log_exp]
  have hlog_νN : Real.log νN =
      Real.log νtilde - (1 / (2 * ((p : ℝ) - 2))) * Real.log (N : ℝ) := by
    dsimp [νN, rN]
    rw [Real.log_div (ne_of_gt hν) (ne_of_gt hrN_pos), Real.log_rpow hNpos]
  have hrN_pow : rN ^ (2 * (p - 2)) = (N : ℝ) := by
    dsimp [rN]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNpos)]
    have hp2_nat : ((2 * (p - 2) : ℕ) : ℝ) = 2 * ((p : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      norm_num
    rw [hp2_nat, one_div_mul_cancel (ne_of_gt (mul_pos zero_lt_two hp2_pos)), Real.rpow_one]
  have hνN_pow : νN ^ (2 * (p - 2)) = νtilde ^ (2 * (p - 2)) / (N : ℝ) := by
    dsimp [νN]
    rw [div_pow, hrN_pow]
  have hexp1 : ((p * (N - p) + 1 : ℕ) : ℝ) = (p : ℝ) * (N : ℝ) - (p : ℝ) ^ 2 + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hexp2 : -((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ) +
      ((p * (N - 1) : ℕ) : ℝ) = -(p : ℝ) * ((p : ℝ) - 2) * (N : ℝ) + Cp := by
    have hp1 : 1 ≤ p := by omega
    have hp21 : 1 ≤ p ^ 2 := by nlinarith
    have hN1 : 1 ≤ N := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub (by omega),
      Nat.cast_sub hp21, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hN1, Nat.cast_one]
    dsimp [Cp]
    ring
  have hsum_split : (∑ i ∈ Finset.Icc 1 p,
      (Real.log (TauCeti.roundSphereVolume (N - i)) + ((N : ℝ) / 2) * Real.log (N : ℝ)) /
        (N : ℝ)) =
      (∑ i ∈ Finset.Icc 1 p, Real.log (TauCeti.roundSphereVolume (N - i))) / (N : ℝ) +
        ((p : ℝ) / 2) * Real.log (N : ℝ) := by
    have hcard : ((Finset.Icc 1 p).card : ℝ) = (p : ℝ) := by
      rw [Nat.card_Icc]
      have : p + 1 - 1 = p := by omega
      simp [this]
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
      hcard]
    field_simp [ne_of_gt hNpos]
  rw [hsum_split, hlog_νN, hνN_pow, hexp1, hexp2]
  dsimp [constRem, logRem, A]
  field_simp [ne_of_gt hNpos, ne_of_gt hp_pos, ne_of_gt hp2_pos, ne_of_gt hνpow_pos]
  ring

/-- Principal square root of `1 - x` for real `x`, equal to `√(1 - x)` for `x ≤ 1` and
`i √(x - 1)` for `x > 1` (matching the standard branch cut along `(-∞, 0)`). -/
noncomputable def sqrtOneSub (x : ℝ) : ℂ :=
  if x ≤ 1 then (Real.sqrt (1 - x) : ℂ) else Complex.I * (Real.sqrt (x - 1) : ℂ)

theorem sqrtOneSub_def (x : ℝ) :
    sqrtOneSub x =
      if x ≤ 1 then (Real.sqrt (1 - x) : ℂ) else Complex.I * (Real.sqrt (x - 1) : ℂ) := by
  rfl

@[simp]
theorem sqrtOneSub_of_le_one {x : ℝ} (hx : x ≤ 1) :
    sqrtOneSub x = (Real.sqrt (1 - x) : ℂ) := by
  simp [sqrtOneSub_def, hx]

@[simp]
theorem sqrtOneSub_of_one_lt {x : ℝ} (hx : 1 < x) :
    sqrtOneSub x = Complex.I * (Real.sqrt (x - 1) : ℂ) := by
  simp [sqrtOneSub_def, not_le.mpr hx]

@[simp]
theorem sqrtOneSub_sq (x : ℝ) : sqrtOneSub x ^ 2 = 1 - (x : ℂ) := by
  rw [sqrtOneSub_def]
  split_ifs with hx
  · have hnonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnonneg, Complex.ofReal_sub, Complex.ofReal_one]
  · have hnonneg : 0 ≤ x - 1 := by linarith
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hnonneg, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring

/-- Agreement of `sqrtOneSub x` with Mathlib's principal complex power `(1 - x) ^ (1 / 2)`. -/
theorem sqrtOneSub_eq_cpow (x : ℝ) : sqrtOneSub x = (1 - (x : ℂ)) ^ (1 / 2 : ℂ) := by
  have h1x : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [sqrtOneSub_def, h1x]
  split_ifs with hx
  · rw [Real.sqrt_eq_rpow, hhalf, Complex.ofReal_cpow (sub_nonneg.mpr hx)]
  · have hneg : 1 - x ≤ 0 := by linarith
    have hpos : 0 ≤ x - 1 := by linarith
    have hneg_eq : -((1 - x : ℝ) : ℂ) = ((x - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.ofReal_cpow_of_nonpos hneg, hneg_eq, hhalf, ← Complex.ofReal_cpow hpos,
      ← Real.sqrt_eq_rpow]
    have hexp : Complex.exp (Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Complex.I := by
      have : Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp, mul_comm]

/-- Real universal rate function `h_p(x)` on the subcritical interval `0 < x ≤ 1`. -/
noncomputable def universalRate (p : ℕ) (x : ℝ) : ℝ :=
  (1 / 2) * Real.log ((p : ℝ) - 1) + (1 / x) * (-1 + 2 / (p : ℝ) - Real.sqrt (1 - x)) +
    (1 / 2) * Real.log x - Real.log (1 - Real.sqrt (1 - x))

theorem universalRate_def (p : ℕ) (x : ℝ) :
    universalRate p x =
      (1 / 2) * Real.log ((p : ℝ) - 1) + (1 / x) * (-1 + 2 / (p : ℝ) - Real.sqrt (1 - x)) +
        (1 / 2) * Real.log x - Real.log (1 - Real.sqrt (1 - x)) := by
  rfl

/-- Complex universal rate function `h_p(x)` for all `x > 0`, governing both the oscillatory
supercritical signed asymptotic and (through its real part) the genuine rate function. -/
noncomputable def universalRateC (p : ℕ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.log ((p : ℂ) - 1) +
    (1 / (x : ℂ)) * (-1 + 2 / (p : ℂ) - sqrtOneSub x) +
    (1 / 2 : ℂ) * Complex.log (x : ℂ) - Complex.log (1 - sqrtOneSub x)

theorem universalRateC_def (p : ℕ) (x : ℝ) :
    universalRateC p x =
      (1 / 2 : ℂ) * Complex.log ((p : ℂ) - 1) +
        (1 / (x : ℂ)) * (-1 + 2 / (p : ℂ) - sqrtOneSub x) +
        (1 / 2 : ℂ) * Complex.log (x : ℂ) - Complex.log (1 - sqrtOneSub x) := by
  rfl

/-- Representation of `universalRateC` directly in terms of Mathlib's principal square root
`(1 - x) ^ (1 / 2)`. -/
theorem universalRateC_eq_cpow (p : ℕ) (x : ℝ) :
    universalRateC p x =
      (1 / 2 : ℂ) * Complex.log ((p : ℂ) - 1) +
        (1 / (x : ℂ)) * (-1 + 2 / (p : ℂ) - (1 - (x : ℂ)) ^ (1 / 2 : ℂ)) +
        (1 / 2 : ℂ) * Complex.log (x : ℂ) - Complex.log (1 - (1 - (x : ℂ)) ^ (1 / 2 : ℂ)) := by
  rw [universalRateC_def, sqrtOneSub_eq_cpow]

/-- On `0 < x ≤ 1` with `p ≥ 2`, `universalRateC p x` is real and coincides with `universalRate`. -/
theorem universalRateC_eq_ofReal {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    universalRateC p x = (universalRate p x : ℂ) := by
  rw [universalRateC_def, universalRate_def, sqrtOneSub_of_le_one hx1]
  have hp1_nonneg : 0 ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hsqrt_lt : Real.sqrt (1 - x) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have h1s_nonneg : 0 ≤ 1 - Real.sqrt (1 - x) := by linarith
  have hp_sub : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  have h1s_sub : (1 - (Real.sqrt (1 - x) : ℂ)) = ((1 - Real.sqrt (1 - x) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hp_sub, h1s_sub, ← Complex.ofReal_log hp1_nonneg, ← Complex.ofReal_log (le_of_lt hx0),
    ← Complex.ofReal_log h1s_nonneg]
  push_cast
  ring

/-- On `x ≥ 1` with `p ≥ 2`, the logarithmic terms in `Re(h_p(x))` cancel identically, leaving the
purely Gaussian tail `(1 / 2) log (p - 1) + (1 / x) (-1 + 2 / p)`. -/
theorem universalRateC_re_of_one_le {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx1 : 1 ≤ x) :
    (universalRateC p x).re =
      (1 / 2) * Real.log ((p : ℝ) - 1) + (1 / x) * (-1 + 2 / (p : ℝ)) := by
  rw [universalRateC_def]
  have hp1_nonneg : 0 ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hx0 : 0 < x := by linarith
  have hp_sub : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hp_sub, ← Complex.ofReal_log hp1_nonneg, ← Complex.ofReal_log (le_of_lt hx0)]
  rcases eq_or_lt_of_le hx1 with rfl | hx_gt
  · simp
  · rw [sqrtOneSub_of_one_lt hx_gt]
    have hnorm : ‖(1 : ℂ) - Complex.I * (Real.sqrt (x - 1) : ℂ)‖ = Real.sqrt x := by
      have hz : (1 : ℂ) - Complex.I * (Real.sqrt (x - 1) : ℂ) =
          (1 : ℝ) + ((-Real.sqrt (x - 1) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hz, Complex.norm_add_mul_I, one_pow, neg_sq, Real.sq_sqrt (by linarith)]
      congr 1
      ring
    have hlog_re : (Complex.log (1 - Complex.I * (Real.sqrt (x - 1) : ℂ))).re =
        (1 / 2) * Real.log x := by
      rw [Complex.log_re, hnorm, Real.log_sqrt (le_of_lt hx0)]
      ring
    have hmul_re : ((1 / (x : ℂ)) * (-1 + 2 / (p : ℂ) -
        Complex.I * (Real.sqrt (x - 1) : ℂ))).re =
        (1 / x) * (-1 + 2 / (p : ℝ)) := by
      have hdecomp : (1 / (x : ℂ)) * (-1 + 2 / (p : ℂ) -
          Complex.I * (Real.sqrt (x - 1) : ℂ)) =
          (((1 / x) * (-1 + 2 / (p : ℝ)) : ℝ) : ℂ) +
            ((-(Real.sqrt (x - 1) / x) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hdecomp]
      simp
    simp only [Complex.add_re, Complex.sub_re, hmul_re, hlog_re]
    have hhalf1 : ((1 / 2 : ℂ) * (Real.log ((p : ℝ) - 1) : ℂ)).re =
        (1 / 2) * Real.log ((p : ℝ) - 1) := by
      have : (1 / 2 : ℂ) * (Real.log ((p : ℝ) - 1) : ℂ) =
          (((1 / 2) * Real.log ((p : ℝ) - 1) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have hhalf2 : ((1 / 2 : ℂ) * (Real.log x : ℂ)).re = (1 / 2) * Real.log x := by
      have : (1 / 2 : ℂ) * (Real.log x : ℂ) = (((1 / 2) * Real.log x : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hhalf1, hhalf2]
    ring

/-! ### Part 2: Signed Effective Action and Saddle-Point Analysis -/

/-- Transverse signed Schwinger-Dyson effective action per `N p`,
`s_eff(ξ, q) = -(ξ / 2) q^2 + q - log q - 1`. -/
noncomputable def signedEffAction (ξ : ℝ) (q : ℂ) : ℂ :=
  -(ξ : ℂ) / 2 * q ^ 2 + q - Complex.log q - 1

theorem signedEffAction_def (ξ : ℝ) (q : ℂ) :
    signedEffAction ξ q = -(ξ : ℂ) / 2 * q ^ 2 + q - Complex.log q - 1 := by
  rfl

/-- Physical branch `(1 - sqrtOneSub (4 ξ)) / (2 ξ)` of the signed saddle-point equation
`q - ξ q^2 - 1 = 0`. -/
noncomputable def signedSaddle (ξ : ℝ) : ℂ :=
  (1 - sqrtOneSub (4 * ξ)) / (2 * (ξ : ℂ))

theorem signedSaddle_def (ξ : ℝ) :
    signedSaddle ξ = (1 - sqrtOneSub (4 * ξ)) / (2 * (ξ : ℂ)) := by
  rfl

/-- Subcritical real form `(1 - √(1 - 4 ξ)) / (2 ξ)` of `signedSaddle ξ` for `ξ ≤ 1 / 4`. -/
theorem signedSaddle_eq_subcritical {ξ : ℝ} (hξ : ξ ≤ 1 / 4) :
    signedSaddle ξ = (((1 - Real.sqrt (1 - 4 * ξ)) / (2 * ξ) : ℝ) : ℂ) := by
  rw [signedSaddle_def, sqrtOneSub_of_le_one (by linarith)]
  push_cast
  ring

/-- Supercritical complex form `(1 - i √(4 ξ - 1)) / (2 ξ)` of `signedSaddle ξ` for `ξ > 1 / 4`,
whose complex conjugate `(1 + i √(4 ξ - 1)) / (2 ξ)` is the partner conjugate saddle `q_1`. -/
theorem signedSaddle_eq_supercritical {ξ : ℝ} (hξ : 1 / 4 < ξ) :
    signedSaddle ξ = (1 - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ)) := by
  rw [signedSaddle_def, sqrtOneSub_of_one_lt (by linarith)]

/-- Strict positivity of `(signedSaddle ξ).re` for all `ξ > 0`. -/
theorem signedSaddle_re_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < (signedSaddle ξ).re := by
  rcases le_or_gt ξ (1 / 4) with hle | hgt
  · rw [signedSaddle_eq_subcritical hle, Complex.ofReal_re]
    have hsqrt_lt : Real.sqrt (1 - 4 * ξ) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith
    exact div_pos (by linarith) (by linarith)
  · rw [signedSaddle_eq_supercritical hgt]
    have hdecomp : (1 - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ)) =
        ((1 / (2 * ξ) : ℝ) : ℂ) + ((-(Real.sqrt (4 * ξ - 1) / (2 * ξ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hdecomp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    positivity

/-- Membership of `signedSaddle ξ` in `Complex.slitPlane` for all `ξ > 0`. -/
theorem signedSaddle_mem_slitPlane {ξ : ℝ} (hξ : 0 < ξ) :
    signedSaddle ξ ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (signedSaddle_re_pos hξ))

/-- Quadratic Schwinger-Dyson equation `q - ξ q^2 - 1 = 0` satisfied by `signedSaddle ξ`. -/
theorem signedSaddle_quad {ξ : ℝ} (hξ : ξ ≠ 0) :
    signedSaddle ξ - (ξ : ℂ) * signedSaddle ξ ^ 2 - 1 = 0 := by
  have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hsq : sqrtOneSub (4 * ξ) ^ 2 = 1 - 4 * (ξ : ℂ) := by simp
  rw [signedSaddle_def]
  calc (1 - sqrtOneSub (4 * ξ)) / (2 * (ξ : ℂ)) -
        (ξ : ℂ) * ((1 - sqrtOneSub (4 * ξ)) / (2 * (ξ : ℂ))) ^ 2 - 1
      = (-(ξ : ℂ) * (sqrtOneSub (4 * ξ) ^ 2 - (1 - 4 * (ξ : ℂ)))) /
          (4 * (ξ : ℂ) ^ 2) := by
        field_simp [hξC]
        ring
    _ = 0 := by rw [hsq, sub_self, mul_zero, zero_div]

/-- Stationarity `(∂ s_eff / ∂ q)(signedSaddle ξ) = 0` of `signedEffAction ξ` for `ξ > 0`. -/
theorem signedSaddle_is_stationary {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (signedEffAction ξ) 0 (signedSaddle ξ) := by
  set q := signedSaddle ξ
  have hslit : q ∈ Complex.slitPlane := signedSaddle_mem_slitPlane hξ
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd1 : HasDerivAt (fun z : ℂ ↦ -(ξ : ℂ) / 2 * z ^ 2) (-(ξ : ℂ) / 2 * (2 * q)) q := by
    simpa using (hasDerivAt_pow 2 q).const_mul (-(ξ : ℂ) / 2)
  have hd : HasDerivAt (signedEffAction ξ)
      (-(ξ : ℂ) / 2 * (2 * q) + 1 - q⁻¹ - 0) q :=
    (((hd1.add (hasDerivAt_id q)).sub (Complex.hasDerivAt_log hslit)).sub
      (hasDerivAt_const q (1 : ℂ)))
  have hzero : -(ξ : ℂ) / 2 * (2 * q) + 1 - q⁻¹ - 0 = 0 := by
    have hquad := signedSaddle_quad (ne_of_gt hξ)
    change q - (ξ : ℂ) * q ^ 2 - 1 = 0 at hquad
    field_simp [hq0]
    linear_combination hquad
  rwa [hzero] at hd

/-- Free-theory boundary condition `signedSaddle ξ → 1` as `ξ → 0⁺`. -/
theorem tendsto_signedSaddle_zero :
    Tendsto signedSaddle (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun ξ : ℝ ↦ (((2 / (1 + Real.sqrt (1 - 4 * ξ)) : ℝ) : ℂ))) 0 := by
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    refine ContinuousAt.div continuousAt_const ?_ (by simp)
    exact continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
  have hval : (((2 / (1 + Real.sqrt (1 - 4 * (0 : ℝ))) : ℝ) : ℂ)) = 1 := by norm_num
  have hlim : Tendsto (fun ξ : ℝ ↦ (((2 / (1 + Real.sqrt (1 - 4 * ξ)) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 1) :=
    hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ξ hξ
  rw [signedSaddle_eq_subcritical (le_of_lt hξ.2)]
  congr 1
  have hpos : 0 < 1 + Real.sqrt (1 - 4 * ξ) := by positivity
  have hsq : Real.sqrt (1 - 4 * ξ) ^ 2 = 1 - 4 * ξ := Real.sq_sqrt (by linarith [hξ.2])
  field_simp [ne_of_gt hξ.1, ne_of_gt hpos]
  nlinarith

/-- Real-part formulation `(signedSaddle ξ).re → 1` of the free-theory boundary condition as
`ξ → 0⁺`. -/
theorem tendsto_signedSaddle_re_zero :
    Tendsto (fun ξ : ℝ ↦ (signedSaddle ξ).re) (𝓝[>] 0) (𝓝 1) := by
  simpa [Function.comp_def] using
    Complex.continuous_re.continuousAt.tendsto.comp tendsto_signedSaddle_zero

/-- Catalan generating-function representation of the subcritical saddle `(1 - √(1 - 4 ξ)) / (2 ξ)`
for `0 < ξ ≤ 1 / 4`. -/
theorem hasSum_catalan_mul_pow {ξ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 4) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * ξ ^ n) ((1 - Real.sqrt (1 - 4 * ξ)) / (2 * ξ)) := by
  rcases eq_or_lt_of_le hξ with rfl | hlt
  · have htarget : (1 - Real.sqrt (1 - 4 * (1 / 4 : ℝ))) / (2 * (1 / 4 : ℝ)) = 2 := by norm_num
    rw [htarget]
    refine Real.hasSum_catalan_div_four_pow.congr_fun fun n ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  · have hnorm : ‖ξ‖ < (4 : ℝ)⁻¹ := by
      rw [Real.norm_of_nonneg (le_of_lt hξ0)]
      linarith
    have hsum : Summable (fun n : ℕ ↦ (catalan n : ℝ) * ξ ^ n) :=
      (TauCeti.summable_norm_catalan_mul_pow hnorm).of_norm
    set S : ℝ := ∑' n : ℕ, (catalan n : ℝ) * ξ ^ n
    have hquad : S ^ 2 * ξ + 1 = S := TauCeti.tsum_catalan_mul_pow_sq_mul_add_one hnorm
    have hle2 : S ≤ 2 := by
      rw [← Real.tsum_catalan_div_four_pow]
      refine hsum.tsum_le_tsum (fun n ↦ ?_) Real.summable_catalan_div_four_pow
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_of_lt hξ0) (by linarith) n) (Nat.cast_nonneg _)
    set s : ℝ := Real.sqrt (1 - 4 * ξ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 1 - 4 * ξ := Real.sq_sqrt (by linarith)
    have hfactor : (2 * ξ * S - (1 - s)) * (2 * ξ * S - (1 + s)) = 0 := by
      nlinarith [hquad, hs_sq]
    have h_not_plus : 2 * ξ * S - (1 + s) ≠ 0 := by
      have : 2 * ξ * S ≤ 4 * ξ := by nlinarith
      linarith
    have h_minus : 2 * ξ * S - (1 - s) = 0 :=
      (mul_eq_zero.mp hfactor).resolve_right h_not_plus
    have hS : S = (1 - s) / (2 * ξ) := by
      field_simp [ne_of_gt hξ0]
      linarith
    exact hS ▸ hsum.hasSum

/-- Exact complex identity combining `prefactorLimit p α νtilde` and the saddle action
`signedEffAction ξ (signedSaddle ξ)` into the universal rate function `universalRateC p (4 ξ)`
for all `p ≥ 3`, `α > 0`, `νtilde > 0`. -/
theorem prefactorLimit_add_signedEffAction {p : ℕ} (hp : 3 ≤ p) {α νtilde : ℝ}
    (hα : 0 < α) (hν : 0 < νtilde) :
    let ξ := νtilde ^ (2 * (p - 2)) / (2 * α * (p : ℝ) * ((p - 2).factorial : ℝ))
    (prefactorLimit p α νtilde : ℂ) + signedEffAction ξ (signedSaddle ξ) =
      universalRateC p (4 * ξ) := by
  intro ξ
  set x : ℝ := 4 * ξ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1_pos : 0 < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hpm2_fac_pos : 0 < ((p - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p - 2)
  have hνpow_pos : 0 < νtilde ^ (2 * (p - 2)) := pow_pos hν _
  have hξ_pos : 0 < ξ :=
    div_pos hνpow_pos (mul_pos (mul_pos (mul_pos zero_lt_two hα) hp_pos) hpm2_fac_pos)
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hpfac : (p.factorial : ℝ) = (p : ℝ) * ((p : ℝ) - 1) * ((p - 2).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    simp only [show k + 3 - 2 = k + 1 by omega,
      show k + 3 = (k + 2) + 1 from rfl, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  have hratio : α * (p.factorial : ℝ) / νtilde ^ (2 * (p - 2)) = 2 * ((p : ℝ) - 1) / x := by
    dsimp [x, ξ]
    rw [hpfac]
    field_simp [ne_of_gt hα, ne_of_gt hp_pos, ne_of_gt hpm2_fac_pos, ne_of_gt hνpow_pos]
    ring
  have hpref : prefactorLimit p α νtilde =
      Real.log 2 + 1 / 2 + (1 / 2) * Real.log ((p : ℝ) - 1) - (1 / 2) * Real.log x +
        (1 / x) * (-2 + 2 / (p : ℝ)) := by
    rw [prefactorLimit_def]
    have harg : 2 * Real.exp 1 * α * (p.factorial : ℝ) / νtilde ^ (2 * (p - 2)) =
        4 * Real.exp 1 * ((p : ℝ) - 1) / x := by
      calc 2 * Real.exp 1 * α * (p.factorial : ℝ) / νtilde ^ (2 * (p - 2))
          = 2 * Real.exp 1 * (α * (p.factorial : ℝ) / νtilde ^ (2 * (p - 2))) := by ring
        _ = 2 * Real.exp 1 * (2 * ((p : ℝ) - 1) / x) := by rw [hratio]
        _ = 4 * Real.exp 1 * ((p : ℝ) - 1) / x := by ring
    have h2 : α * (p.factorial : ℝ) / ((p : ℝ) * νtilde ^ (2 * (p - 2))) =
        2 * ((p : ℝ) - 1) / ((p : ℝ) * x) := by
      calc α * (p.factorial : ℝ) / ((p : ℝ) * νtilde ^ (2 * (p - 2)))
          = (α * (p.factorial : ℝ) / νtilde ^ (2 * (p - 2))) / (p : ℝ) := by ring
        _ = (2 * ((p : ℝ) - 1) / x) / (p : ℝ) := by rw [hratio]
        _ = 2 * ((p : ℝ) - 1) / ((p : ℝ) * x) := by ring
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4, Real.log_mul two_ne_zero two_ne_zero]
      ring
    rw [harg, h2,
      Real.log_div (ne_of_gt (mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) hp1_pos))
        (ne_of_gt hx_pos),
      Real.log_mul (ne_of_gt (mul_pos (by norm_num) (Real.exp_pos 1))) (ne_of_gt hp1_pos),
      Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos 1)), Real.log_exp, hlog4]
    field_simp [ne_of_gt hx_pos, ne_of_gt hp_pos]
    ring
  set q := signedSaddle ξ
  have hquad : (ξ : ℂ) * q ^ 2 = q - 1 := by
    have h := signedSaddle_quad (ne_of_gt hξ_pos)
    change q - (ξ : ℂ) * q ^ 2 - 1 = 0 at h
    linear_combination -h
  have hseff : signedEffAction ξ q = (1 / 2 : ℂ) * q - 1 / 2 - Complex.log q := by
    rw [signedEffAction_def]
    linear_combination -(1 / 2 : ℂ) * hquad
  have h1s_ne : 1 - sqrtOneSub x ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by
      dsimp [q]
      rw [signedSaddle_def, show 4 * ξ = x from rfl, h0, zero_div]
    exact Complex.slitPlane_ne_zero (signedSaddle_mem_slitPlane hξ_pos) hq0
  have hq_eq : q = ((2 / x : ℝ) : ℂ) * (1 - sqrtOneSub x) := by
    dsimp [q, x]
    rw [signedSaddle_def]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hξ_pos)]
    ring
  have hlog_q : Complex.log q =
      (Real.log 2 : ℂ) - (Real.log x : ℂ) + Complex.log (1 - sqrtOneSub x) := by
    rw [hq_eq, Complex.log_ofReal_mul (div_pos zero_lt_two hx_pos) h1s_ne,
      Real.log_div two_ne_zero (ne_of_gt hx_pos), Complex.ofReal_sub]
  have hp_sub : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hpref, hseff, hlog_q, universalRateC_def, hp_sub,
    ← Complex.ofReal_log (le_of_lt hp1_pos), ← Complex.ofReal_log (le_of_lt hx_pos), hq_eq]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos),
    Complex.ofReal_ne_zero.mpr (ne_of_gt hp_pos)]
  ring

end Papers.arxiv_2510_20398
