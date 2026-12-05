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

public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.FluxAndEntropy

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Entropy-Conservative Two-Point Numerical Flux for Ultra-Relativistic Euler

Formalization of Section 3 (`\label{sec:deriv_consflux}`, `lines 394–671`) of Ferdinand Thein
and Hendrik Ranocha, *Computing
Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with Entropy-Stable
Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Two-point jump and arithmetic mean**: `twoPointJump`, `twoPointMean`, `twoPointJump_swap`,
  `twoPointJump_self`, `twoPointMean_comm`, `twoPointMean_self`, `twoPointJump_mul`,
  `twoPointJump_sq`, `twoPointJump_sqrt`, `neg_mul_twoPointJump_inv_sqrt`,
  `twoPointJump_inv_sqrt_eq`, `twoPointJump_inv_sqrt_div`.
* **Jump expansions and Tadmor residual**: `twoPointJump_physEntropyVarsPrim_castSucc`,
  `twoPointJump_physEntropyVarsPrim_last`, `twoPointJump_physFluxPotential_prim`,
  `tadmorResidual_prim_eq`.
* **Entropy-conservative flux and main theorem**: `ecPressureTerm`, `ecPressureTerm_comm`,
  `ecPressureTerm_pos`, `ecFluxPrim`, `ecFlux`, `ecFlux_primToCons`, `isConsistentFlux_ecFlux`,
  `isSymmetricFlux_ecFlux`, `isEntropyConservativeFlux_ecFlux_phys`,
  `isEntropyConservativeFlux_ecFlux_math`, `ecFlux_isEntropyStable_math`,
  `ecFlux_castSucc_pressure_mean`, `ecFlux_primToCons_zero_castSucc`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 3
  (`\label{sec:deriv_consflux}`, lines 394–671):
  - `lines 407, 448–492` (`\eqref{eq:jump-sqrt}`, `\eqref{eq:jump-a-1/2-over-jump-a}`):
    `twoPointJump`, `twoPointMean`, `twoPointJump_mul`, `twoPointJump_sq`, `twoPointJump_sqrt`,
    `neg_mul_twoPointJump_inv_sqrt`, `twoPointJump_inv_sqrt_div`.
  - `lines 494–568`: `twoPointJump_physEntropyVarsPrim_castSucc`,
    `twoPointJump_physEntropyVarsPrim_last`, `twoPointJump_physFluxPotential_prim`,
    `tadmorResidual_prim_eq`.
  - `lines 570–658` (`\label{thm:entropy-conservative-flux}`,
    `\eqref{eq:entropy-conservative-flux}`): `ecPressureTerm`, `ecFluxPrim`, `ecFlux`,
    `ecFlux_primToCons`, `isConsistentFlux_ecFlux`, `isSymmetricFlux_ecFlux`,
    `isEntropyConservativeFlux_ecFlux_phys`, `isEntropyConservativeFlux_ecFlux_math`,
    `ecFlux_isEntropyStable_math`.
  - `lines 660–669`: `ecFlux_castSucc_pressure_mean`, `ecFlux_primToCons_zero_castSucc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology
open NumericalAnalysis.SummationByParts

/-! ### 1. Two-Point Jump and Arithmetic Mean Operators -/

section JumpAndMean

/-- Two-point jump `⟦a⟧ = aR - aL`. -/
noncomputable def twoPointJump (aL aR : ℝ) : ℝ := aR - aL
theorem twoPointJump_def : twoPointJump = fun aL aR ↦ aR - aL := rfl
@[simp, grind =]
theorem twoPointJump_apply (aL aR : ℝ) : twoPointJump aL aR = aR - aL := rfl

/-- Two-point arithmetic mean `{{a}} = (aR + aL) / 2`. -/
noncomputable def twoPointMean (aL aR : ℝ) : ℝ := (aR + aL) / 2
theorem twoPointMean_def : twoPointMean = fun aL aR ↦ (aR + aL) / 2 := rfl
@[simp, grind =]
theorem twoPointMean_apply (aL aR : ℝ) : twoPointMean aL aR = (aR + aL) / 2 := rfl

/-- Antisymmetry of the two-point jump under swapping states. -/
theorem twoPointJump_swap (aL aR : ℝ) : twoPointJump aR aL = -twoPointJump aL aR := by
  simp only [twoPointJump_apply]; ring

/-- Vanishing of the two-point jump on equal states. -/
theorem twoPointJump_self (a : ℝ) : twoPointJump a a = 0 := by
  simp only [twoPointJump_apply, sub_self]

/-- Symmetry of the two-point arithmetic mean. -/
theorem twoPointMean_comm (aL aR : ℝ) : twoPointMean aR aL = twoPointMean aL aR := by
  simp only [twoPointMean_apply, add_comm]

/-- Idempotence of the two-point arithmetic mean on equal states. -/
theorem twoPointMean_self (a : ℝ) : twoPointMean a a = a := by
  simp only [twoPointMean_apply]; ring

/-- Discrete product rule for two-point jumps: `⟦a b⟧ = {{a}} ⟦b⟧ + ⟦a⟧ {{b}}`. -/
theorem twoPointJump_mul (aL aR bL bR : ℝ) :
    twoPointJump (aL * bL) (aR * bR) =
      twoPointMean aL aR * twoPointJump bL bR + twoPointJump aL aR * twoPointMean bL bR := by
  simp only [twoPointJump_apply, twoPointMean_apply]; ring

/-- Discrete square rule for two-point jumps: `⟦a²⟧ = 2 {{a}} ⟦a⟧`. -/
theorem twoPointJump_sq (aL aR : ℝ) :
    twoPointJump (aL ^ 2) (aR ^ 2) = 2 * twoPointMean aL aR * twoPointJump aL aR := by
  simp only [twoPointJump_apply, twoPointMean_apply]; ring

/-- Square-root jump identity `\eqref{eq:jump-sqrt}` for positive states:
`⟦√a⟧ = ⟦a⟧ / (2 {{√a}})`. -/
theorem twoPointJump_sqrt {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    twoPointJump (Real.sqrt aL) (Real.sqrt aR) =
      twoPointJump aL aR / (2 * twoPointMean (Real.sqrt aL) (Real.sqrt aR)) := by
  have hsL : 0 < Real.sqrt aL := Real.sqrt_pos.mpr haL
  have hsR : 0 < Real.sqrt aR := Real.sqrt_pos.mpr haR
  have hden : 2 * twoPointMean (Real.sqrt aL) (Real.sqrt aR) ≠ 0 := by
    simp only [twoPointMean_apply]; linarith
  rw [eq_div_iff hden]
  simp only [twoPointJump_apply, twoPointMean_apply]
  calc
    (Real.sqrt aR - Real.sqrt aL) * (2 * ((Real.sqrt aR + Real.sqrt aL) / 2))
        = (Real.sqrt aR) ^ 2 - (Real.sqrt aL) ^ 2 := by ring
    _ = aR - aL := by rw [Real.sq_sqrt haR.le, Real.sq_sqrt haL.le]

private lemma rpow_neg_half_eq_inv_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
  rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow]

/-- Inverse-square-root jump product identity (`lines 475–479`):
`-(aL √aR + aR √aL) ⟦a^(-1/2)⟧ = ⟦a⟧` for positive `aL, aR`. -/
theorem neg_mul_twoPointJump_inv_sqrt {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    -(aL * Real.sqrt aR + aR * Real.sqrt aL) *
        twoPointJump (aL ^ (-(1 / 2 : ℝ))) (aR ^ (-(1 / 2 : ℝ))) = twoPointJump aL aR := by
  have hsL : Real.sqrt aL ≠ 0 := (Real.sqrt_pos.mpr haL).ne'
  have hsR : Real.sqrt aR ≠ 0 := (Real.sqrt_pos.mpr haR).ne'
  simp only [twoPointJump_apply, rpow_neg_half_eq_inv_sqrt haL, rpow_neg_half_eq_inv_sqrt haR]
  calc
    -(aL * Real.sqrt aR + aR * Real.sqrt aL) * ((Real.sqrt aR)⁻¹ - (Real.sqrt aL)⁻¹)
        = -((Real.sqrt aL) ^ 2 * Real.sqrt aR + (Real.sqrt aR) ^ 2 * Real.sqrt aL) *
            ((Real.sqrt aR)⁻¹ - (Real.sqrt aL)⁻¹) := by
          rw [Real.sq_sqrt haL.le, Real.sq_sqrt haR.le]
    _ = (Real.sqrt aR) ^ 2 - (Real.sqrt aL) ^ 2 := by field_simp [hsL, hsR]; ring
    _ = aR - aL := by rw [Real.sq_sqrt haR.le, Real.sq_sqrt haL.le]

private lemma crossSqrt_pos {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    0 < aL * Real.sqrt aR + aR * Real.sqrt aL := by
  have hsL := Real.sqrt_pos.mpr haL
  have hsR := Real.sqrt_pos.mpr haR
  positivity

/-- Product form of `\eqref{eq:jump-a-1/2-over-jump-a}` valid for all positive `aL, aR`
(including `aL = aR`): `⟦a^(-1/2)⟧ = -(1 / (aL √aR + aR √aL)) ⟦a⟧`. -/
theorem twoPointJump_inv_sqrt_eq {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) :
    twoPointJump (aL ^ (-(1 / 2 : ℝ))) (aR ^ (-(1 / 2 : ℝ))) =
      -(1 / (aL * Real.sqrt aR + aR * Real.sqrt aL)) * twoPointJump aL aR := by
  have hpos := crossSqrt_pos haL haR
  have hprod := neg_mul_twoPointJump_inv_sqrt haL haR
  calc
    twoPointJump (aL ^ (-(1 / 2 : ℝ))) (aR ^ (-(1 / 2 : ℝ)))
        = -(1 / (aL * Real.sqrt aR + aR * Real.sqrt aL)) *
            (-(aL * Real.sqrt aR + aR * Real.sqrt aL) *
              twoPointJump (aL ^ (-(1 / 2 : ℝ))) (aR ^ (-(1 / 2 : ℝ)))) := by field_simp [hpos.ne']
    _ = -(1 / (aL * Real.sqrt aR + aR * Real.sqrt aL)) * twoPointJump aL aR := by rw [hprod]

/-- Ratio identity `\eqref{eq:jump-a-1/2-over-jump-a}` for distinct positive states:
`⟦a^(-1/2)⟧ / ⟦a⟧ = -1 / (aL √aR + aR √aL)`. -/
theorem twoPointJump_inv_sqrt_div {aL aR : ℝ} (haL : 0 < aL) (haR : 0 < aR) (hne : aL ≠ aR) :
    twoPointJump (aL ^ (-(1 / 2 : ℝ))) (aR ^ (-(1 / 2 : ℝ))) / twoPointJump aL aR =
      -(1 / (aL * Real.sqrt aR + aR * Real.sqrt aL)) := by
  have hne' : twoPointJump aL aR ≠ 0 := by
    simp only [twoPointJump_apply]; exact sub_ne_zero.mpr hne.symm
  rw [twoPointJump_inv_sqrt_eq haL haR, mul_div_cancel_right₀ _ hne']

end JumpAndMean

/-! ### 2. Exact Jump Expansions and Tadmor Residual Decomposition -/

section JumpExpansions

private lemma rpow_neg_quarter_sq {p : ℝ} (hp : 0 < p) :
    (p ^ (-(1 / 4 : ℝ))) ^ 2 = p ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num

private lemma mul_rpow_neg_quarter_eq_three_fourths {p : ℝ} (hp : 0 < p) :
    p * p ^ (-(1 / 4 : ℝ)) = p ^ (3 / 4 : ℝ) := by
  nth_rw 1 [← Real.rpow_one p]; rw [← Real.rpow_add hp]; norm_num

private lemma rpow_neg_quarter_mul_lorentzFactor_eq_sqrt {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    p ^ (-(1 / 4 : ℝ)) * lorentzFactor u =
      Real.sqrt (p ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (u i * p ^ (-(1 / 4 : ℝ))) ^ 2) := by
  have hq : 0 < p ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hp _
  have hrad : (p ^ (-(1 / 4 : ℝ))) ^ 2 * (1 + ‖u‖ ^ 2) =
      p ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (u i * p ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_add, mul_one, Finset.mul_sum,
      rpow_neg_quarter_sq hp]
    refine congrArg (p ^ (-(1 / 2 : ℝ)) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← rpow_neg_quarter_sq hp]; ring
  rw [lorentzFactor_apply]
  nth_rw 1 [← Real.sqrt_sq hq.le]
  rw [← Real.sqrt_mul (sq_nonneg _), hrad]

/-- Jump of the spatial entropy variable `h_j` in primitive variables (`line 499`):
`⟦h_j⟧ = -(1/4) ⟦u_j p^(-1/4)⟧`. -/
theorem twoPointJump_physEntropyVarsPrim_castSucc {d : ℕ} {pL pR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (uL uR : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    twoPointJump (physEntropyVarsPrim pL uL j.castSucc)
        (physEntropyVarsPrim pR uR j.castSucc) =
      -(1 / 4 : ℝ) *
        twoPointJump (uL j * pL ^ (-(1 / 4 : ℝ))) (uR j * pR ^ (-(1 / 4 : ℝ))) := by
  simp only [twoPointJump_apply, physEntropyVarsPrim_castSucc_eq hpL,
    physEntropyVarsPrim_castSucc_eq hpR]
  ring

private lemma twoPointMean_rpow_lorentz_pos {d : ℕ} {pL pR : ℝ} (hpL : 0 < pL) (hpR : 0 < pR)
    (uL uR : EuclideanSpace ℝ (Fin d)) :
    0 < twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
      (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR) := by
  have hqL := mul_pos (Real.rpow_pos_of_pos hpL (-(1 / 4 : ℝ))) (lorentzFactor_pos uL)
  have hqR := mul_pos (Real.rpow_pos_of_pos hpR (-(1 / 4 : ℝ))) (lorentzFactor_pos uR)
  simp only [twoPointMean_apply]; linarith

/-- Jump of the energy entropy variable `h_{d+1}` in primitive variables (`lines 509–520`). -/
theorem twoPointJump_physEntropyVarsPrim_last {d : ℕ} {pL pR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (uL uR : EuclideanSpace ℝ (Fin d)) :
    twoPointJump (physEntropyVarsPrim pL uL (Fin.last d))
        (physEntropyVarsPrim pR uR (Fin.last d)) =
      (1 / (8 * twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
        (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR))) *
        (-(1 / (pL * Real.sqrt pR + pR * Real.sqrt pL)) * twoPointJump pL pR +
          ∑ i : Fin d,
            2 * twoPointMean (uL i * pL ^ (-(1 / 4 : ℝ))) (uR i * pR ^ (-(1 / 4 : ℝ))) *
              twoPointJump (uL i * pL ^ (-(1 / 4 : ℝ))) (uR i * pR ^ (-(1 / 4 : ℝ)))) := by
  have haL : 0 < pL ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (uL i * pL ^ (-(1 / 4 : ℝ))) ^ 2 :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hpL _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have haR : 0 < pR ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (uR i * pR ^ (-(1 / 4 : ℝ))) ^ 2 :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hpR _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hm := twoPointMean_rpow_lorentz_pos hpL hpR uL uR
  have hLHS : twoPointJump (physEntropyVarsPrim pL uL (Fin.last d))
      (physEntropyVarsPrim pR uR (Fin.last d)) = (1 / 4 : ℝ) * twoPointJump
      (Real.sqrt (pL ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (uL i * pL ^ (-(1 / 4 : ℝ))) ^ 2))
      (Real.sqrt (pR ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (uR i * pR ^ (-(1 / 4 : ℝ))) ^ 2)) := by
    simp only [twoPointJump_apply, physEntropyVarsPrim_last_eq hpL,
      physEntropyVarsPrim_last_eq hpR, ← rpow_neg_quarter_mul_lorentzFactor_eq_sqrt hpL uL,
      ← rpow_neg_quarter_mul_lorentzFactor_eq_sqrt hpR uR]; ring
  rw [hLHS, twoPointJump_sqrt haL haR]
  have hmean : twoPointMean
      (Real.sqrt (pL ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (uL i * pL ^ (-(1 / 4 : ℝ))) ^ 2))
      (Real.sqrt (pR ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (uR i * pR ^ (-(1 / 4 : ℝ))) ^ 2)) =
      twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
        (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR) := by
    rw [← rpow_neg_quarter_mul_lorentzFactor_eq_sqrt hpL uL,
      ← rpow_neg_quarter_mul_lorentzFactor_eq_sqrt hpR uR]
  have hrad : twoPointJump (pL ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (uL i * pL ^ (-(1 / 4 : ℝ))) ^ 2)
      (pR ^ (-(1 / 2 : ℝ)) + ∑ i : Fin d, (uR i * pR ^ (-(1 / 4 : ℝ))) ^ 2) =
      twoPointJump (pL ^ (-(1 / 2 : ℝ))) (pR ^ (-(1 / 2 : ℝ))) +
        ∑ i : Fin d, twoPointJump ((uL i * pL ^ (-(1 / 4 : ℝ))) ^ 2)
          ((uR i * pR ^ (-(1 / 4 : ℝ))) ^ 2) := by
    simp only [twoPointJump_apply]; rw [Finset.sum_sub_distrib]; ring
  rw [hmean, hrad, twoPointJump_inv_sqrt_eq hpL hpR]
  simp_rw [twoPointJump_sq]
  set S := ∑ i : Fin d, 2 * twoPointMean (uL i * pL ^ (-(1 / 4 : ℝ)))
    (uR i * pR ^ (-(1 / 4 : ℝ))) *
    twoPointJump (uL i * pL ^ (-(1 / 4 : ℝ))) (uR i * pR ^ (-(1 / 4 : ℝ)))
  set mE := twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
    (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR)
  change (1 / 4 : ℝ) *
      ((-(1 / (pL * Real.sqrt pR + pR * Real.sqrt pL)) * twoPointJump pL pR + S) / (2 * mE)) =
    (1 / (8 * mE)) * (-(1 / (pL * Real.sqrt pR + pR * Real.sqrt pL)) * twoPointJump pL pR + S)
  field_simp [hm.ne']; ring

/-- Jump of the physical flux potential `ψ_k` in primitive variables (`lines 532–540`):
`⟦ψ_k⟧ = -(1/4) {{p}} ⟦u_k p^(-1/4)⟧ - (1/4) ⟦p⟧ {{u_k p^(-1/4)}}`. -/
theorem twoPointJump_physFluxPotential_prim {d : ℕ} (k : Fin d) {pL pR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (uL uR : EuclideanSpace ℝ (Fin d)) :
    twoPointJump (physFluxPotential k (primToCons pL uL))
        (physFluxPotential k (primToCons pR uR)) =
      -(1 / 4 : ℝ) * twoPointMean pL pR *
          twoPointJump (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))) -
        (1 / 4 : ℝ) * twoPointJump pL pR *
          twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))) := by
  have hψ : ∀ (p : ℝ), 0 < p → ∀ (u : EuclideanSpace ℝ (Fin d)),
      physFluxPotential k (primToCons p u) = -(1 / 4 : ℝ) * (p * (u k * p ^ (-(1 / 4 : ℝ)))) :=
    fun p hp u ↦ by
      have hΓ : lorentzFactor u ≠ 0 := (lorentzFactor_pos u).ne'
      rw [physFluxPotential_eq_prim k hp, physEntropyPrim_apply]
      calc -(1 / 4 : ℝ) * (p ^ (3 / 4 : ℝ) * lorentzFactor u) * (u k / lorentzFactor u)
            = -(1 / 4 : ℝ) * (p ^ (3 / 4 : ℝ) * u k) * (lorentzFactor u / lorentzFactor u) := by
              ring
        _ = -(1 / 4 : ℝ) * (p * (u k * p ^ (-(1 / 4 : ℝ)))) := by
            rw [div_self hΓ, mul_one, ← mul_rpow_neg_quarter_eq_three_fourths hp]; ring
  have hj : twoPointJump (-(1 / 4 : ℝ) * (pL * (uL k * pL ^ (-(1 / 4 : ℝ)))))
      (-(1 / 4 : ℝ) * (pR * (uR k * pR ^ (-(1 / 4 : ℝ))))) =
      -(1 / 4 : ℝ) * twoPointJump (pL * (uL k * pL ^ (-(1 / 4 : ℝ))))
        (pR * (uR k * pR ^ (-(1 / 4 : ℝ)))) := by
    simp only [twoPointJump_apply]; ring
  rw [hψ pL hpL uL, hψ pR hpR uR, hj, twoPointJump_mul]; ring

/-- Exact Tadmor residual decomposition (`lines 549–565`) for any candidate flux `FNum`:
`⟦h⟧ ⬝ᵥ FNum - ⟦ψ_k⟧` expressed linearly in `⟦u_i p^(-1/4)⟧` (`i : Fin d`) and `⟦p⟧`. -/
theorem tadmorResidual_prim_eq {d : ℕ} (k : Fin d) {pL pR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (uL uR : EuclideanSpace ℝ (Fin d))
    (FNum : Fin (d + 1) → ℝ) :
    (physEntropyVarsPrim pR uR - physEntropyVarsPrim pL uL) ⬝ᵥ FNum -
        twoPointJump (physFluxPotential k (primToCons pL uL))
          (physFluxPotential k (primToCons pR uR)) =
      (∑ i : Fin d,
        (-(1 / 4 : ℝ) * FNum i.castSucc +
          twoPointMean (uL i * pL ^ (-(1 / 4 : ℝ))) (uR i * pR ^ (-(1 / 4 : ℝ))) /
            (4 * twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
              (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR)) * FNum (Fin.last d) +
          (if i = k then (1 / 4 : ℝ) * twoPointMean pL pR else 0)) *
        twoPointJump (uL i * pL ^ (-(1 / 4 : ℝ))) (uR i * pR ^ (-(1 / 4 : ℝ)))) +
      (-(1 / (8 * twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
          (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR) *
          (pL * Real.sqrt pR + pR * Real.sqrt pL))) * FNum (Fin.last d) +
        (1 / 4 : ℝ) *
          twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ)))) *
        twoPointJump pL pR := by
  set mE := twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
    (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR)
  set mu : Fin d → ℝ := fun i ↦
    twoPointMean (uL i * pL ^ (-(1 / 4 : ℝ))) (uR i * pR ^ (-(1 / 4 : ℝ)))
  set ju : Fin d → ℝ := fun i ↦
    twoPointJump (uL i * pL ^ (-(1 / 4 : ℝ))) (uR i * pR ^ (-(1 / 4 : ℝ)))
  have hmE := twoPointMean_rpow_lorentz_pos hpL hpR uL uR
  have hP := crossSqrt_pos hpL hpR
  rw [dotProduct, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin d,
      (physEntropyVarsPrim pR uR - physEntropyVarsPrim pL uL) i.castSucc = -(1 / 4 : ℝ) * ju i :=
    fun i ↦ by rw [Pi.sub_apply]; exact twoPointJump_physEntropyVarsPrim_castSucc hpL hpR uL uR i
  have hlast : (physEntropyVarsPrim pR uR - physEntropyVarsPrim pL uL) (Fin.last d) =
      (1 / (8 * mE)) * (-(1 / (pL * Real.sqrt pR + pR * Real.sqrt pL)) * twoPointJump pL pR +
        ∑ i : Fin d, 2 * mu i * ju i) := by
    rw [Pi.sub_apply]; exact twoPointJump_physEntropyVarsPrim_last hpL hpR uL uR
  simp_rw [hcast]
  rw [hlast, twoPointJump_physFluxPotential_prim k hpL hpR uL uR]
  have hsplit_sum :
      (∑ i : Fin d,
        (-(1 / 4 : ℝ) * FNum i.castSucc + mu i / (4 * mE) * FNum (Fin.last d) +
          (if i = k then (1 / 4 : ℝ) * twoPointMean pL pR else 0)) * ju i) =
      (∑ i : Fin d, -(1 / 4 : ℝ) * ju i * FNum i.castSucc) +
        (∑ i : Fin d, (1 / (8 * mE)) * (2 * mu i * ju i) * FNum (Fin.last d)) +
        (1 / 4 : ℝ) * twoPointMean pL pR * ju k := by
    have hterm : ∀ i : Fin d,
        (-(1 / 4 : ℝ) * FNum i.castSucc + mu i / (4 * mE) * FNum (Fin.last d) +
          (if i = k then (1 / 4 : ℝ) * twoPointMean pL pR else 0)) * ju i =
        (-(1 / 4 : ℝ) * ju i * FNum i.castSucc +
          (1 / (8 * mE)) * (2 * mu i * ju i) * FNum (Fin.last d)) +
          (if i = k then (1 / 4 : ℝ) * twoPointMean pL pR * ju k else 0) := fun i ↦ by
      split_ifs with hik <;> · (try subst hik); field_simp [hmE.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
  rw [hsplit_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  set S₁ := ∑ i : Fin d, -(1 / 4 : ℝ) * ju i * FNum i.castSucc
  set S₂ := ∑ i : Fin d, 2 * mu i * ju i
  change S₁ + (1 / (8 * mE)) * (-(1 / (pL * Real.sqrt pR + pR * Real.sqrt pL)) *
      twoPointJump pL pR + S₂) * FNum (Fin.last d) -
    (-(1 / 4 : ℝ) * twoPointMean pL pR * ju k - (1 / 4 : ℝ) * twoPointJump pL pR * mu k) =
    S₁ + (1 / (8 * mE)) * S₂ * FNum (Fin.last d) + (1 / 4 : ℝ) * twoPointMean pL pR * ju k +
    (-(1 / (8 * mE * (pL * Real.sqrt pR + pR * Real.sqrt pL))) * FNum (Fin.last d) +
      (1 / 4 : ℝ) * mu k) * twoPointJump pL pR
  field_simp [hmE.ne', hP.ne']; ring

end JumpExpansions

/-! ### 3. Entropy-Conservative Two-Point Flux and Main Theorem -/

section EntropyConservativeFlux

/-- Pressure cross-term `2 (pL √pR + pR √pL)` appearing in
`\eqref{eq:entropy-conservative-flux}`. -/
noncomputable def ecPressureTerm (pL pR : ℝ) : ℝ :=
  2 * (pL * Real.sqrt pR + pR * Real.sqrt pL)
theorem ecPressureTerm_def :
    ecPressureTerm = fun pL pR ↦ 2 * (pL * Real.sqrt pR + pR * Real.sqrt pL) := rfl
@[simp, grind =]
theorem ecPressureTerm_apply (pL pR : ℝ) :
    ecPressureTerm pL pR = 2 * (pL * Real.sqrt pR + pR * Real.sqrt pL) := rfl

/-- Symmetry of `ecPressureTerm`. -/
theorem ecPressureTerm_comm (pL pR : ℝ) : ecPressureTerm pR pL = ecPressureTerm pL pR := by
  simp only [ecPressureTerm_apply]; ring

/-- Diagonal evaluation `ecPressureTerm p p = 4 p √p`. -/
theorem ecPressureTerm_self (p : ℝ) : ecPressureTerm p p = 4 * p * Real.sqrt p := by
  simp only [ecPressureTerm_apply]; ring

/-- Strict positivity of `ecPressureTerm pL pR` for positive pressures `pL, pR`. -/
theorem ecPressureTerm_pos {pL pR : ℝ} (hpL : 0 < pL) (hpR : 0 < pR) :
    0 < ecPressureTerm pL pR := by
  have hsL : 0 < Real.sqrt pL := Real.sqrt_pos.mpr hpL
  have hsR : 0 < Real.sqrt pR := Real.sqrt_pos.mpr hpR
  simp only [ecPressureTerm_apply]; positivity

/-- Entropy-conservative two-point flux `\eqref{eq:entropy-conservative-flux}` in primitive
variables `(pL, uL)` and `(pR, uR)`. -/
noncomputable def ecFluxPrim {d : ℕ} (k : Fin d) (pL : ℝ) (uL : EuclideanSpace ℝ (Fin d))
    (pR : ℝ) (uR : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.lastCases
    (ecPressureTerm pL pR *
      twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
        (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR) *
      twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))))
    (fun j ↦ ecPressureTerm pL pR *
      twoPointMean (uL j * pL ^ (-(1 / 4 : ℝ))) (uR j * pR ^ (-(1 / 4 : ℝ))) *
      twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))) +
      if j = k then twoPointMean pL pR else 0)

theorem ecFluxPrim_def {d : ℕ} (k : Fin d) :
    ecFluxPrim k = fun pL uL pR uR ↦ Fin.lastCases
      (ecPressureTerm pL pR *
        twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
          (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR) *
        twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))))
      (fun j ↦ ecPressureTerm pL pR *
        twoPointMean (uL j * pL ^ (-(1 / 4 : ℝ))) (uR j * pR ^ (-(1 / 4 : ℝ))) *
        twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))) +
        if j = k then twoPointMean pL pR else 0) := rfl

theorem ecFluxPrim_apply {d : ℕ} (k : Fin d) (pL : ℝ) (uL : EuclideanSpace ℝ (Fin d))
    (pR : ℝ) (uR : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    ecFluxPrim k pL uL pR uR i = Fin.lastCases
      (ecPressureTerm pL pR *
        twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
          (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR) *
        twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))))
      (fun j ↦ ecPressureTerm pL pR *
        twoPointMean (uL j * pL ^ (-(1 / 4 : ℝ))) (uR j * pR ^ (-(1 / 4 : ℝ))) *
        twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))) +
        if j = k then twoPointMean pL pR else 0) i := rfl

/-- Spatial momentum component `j` of `ecFluxPrim k pL uL pR uR`. -/
theorem ecFluxPrim_castSucc {d : ℕ} (k : Fin d) (pL : ℝ) (uL : EuclideanSpace ℝ (Fin d))
    (pR : ℝ) (uR : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ecFluxPrim k pL uL pR uR j.castSucc =
      ecPressureTerm pL pR *
        twoPointMean (uL j * pL ^ (-(1 / 4 : ℝ))) (uR j * pR ^ (-(1 / 4 : ℝ))) *
        twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))) +
      if j = k then twoPointMean pL pR else 0 := by simp [ecFluxPrim_apply]

/-- Energy component of `ecFluxPrim k pL uL pR uR`. -/
theorem ecFluxPrim_last {d : ℕ} (k : Fin d) (pL : ℝ) (uL : EuclideanSpace ℝ (Fin d))
    (pR : ℝ) (uR : EuclideanSpace ℝ (Fin d)) :
    ecFluxPrim k pL uL pR uR (Fin.last d) =
      ecPressureTerm pL pR *
        twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
          (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR) *
        twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))) := by
  simp [ecFluxPrim_apply]

/-- Symmetry of `ecFluxPrim` under swapping left and right primitive states. -/
theorem ecFluxPrim_symm {d : ℕ} (k : Fin d) (pL : ℝ) (uL : EuclideanSpace ℝ (Fin d))
    (pR : ℝ) (uR : EuclideanSpace ℝ (Fin d)) :
    ecFluxPrim k pR uR pL uL = ecFluxPrim k pL uL pR uR := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [ecFluxPrim_last, ecPressureTerm_comm, twoPointMean_comm]
  · simp only [ecFluxPrim_castSucc, ecPressureTerm_comm, twoPointMean_comm]

private lemma sqrt_mul_rpow_neg_quarter_sq {p : ℝ} (hp : 0 < p) :
    Real.sqrt p * (p ^ (-(1 / 4 : ℝ))) ^ 2 = 1 := by
  rw [Real.sqrt_eq_rpow, rpow_neg_quarter_sq hp, ← Real.rpow_add hp]
  norm_num

/-- Diagonal consistency of `ecFluxPrim` with `primFlux` for `0 < p`. -/
theorem ecFluxPrim_self {d : ℕ} (k : Fin d) {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    ecFluxPrim k p u p u = primFlux k p u := by
  have h1 := sqrt_mul_rpow_neg_quarter_sq hp
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [ecFluxPrim_last, primFlux_last, ecPressureTerm_self, twoPointMean_self, twoPointMean_self]
    linear_combination (4 * p * u k * lorentzFactor u) * h1
  · rw [ecFluxPrim_castSucc, primFlux_castSucc, ecPressureTerm_self, twoPointMean_self,
      twoPointMean_self, twoPointMean_self]
    linear_combination (4 * p * u j * u k) * h1

/-- Entropy-conservative two-point numerical flux `\eqref{eq:entropy-conservative-flux}` on
conserved variables `wL, wR`. -/
noncomputable def ecFlux {d : ℕ} (k : Fin d) (wL wR : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  ecFluxPrim k (consPressure wL) (consVelocity wL) (consPressure wR) (consVelocity wR)

theorem ecFlux_def {d : ℕ} (k : Fin d) :
    ecFlux k = fun wL wR ↦
      ecFluxPrim k (consPressure wL) (consVelocity wL) (consPressure wR) (consVelocity wR) := rfl

theorem ecFlux_apply {d : ℕ} (k : Fin d) (wL wR : Fin (d + 1) → ℝ) :
    ecFlux k wL wR =
      ecFluxPrim k (consPressure wL) (consVelocity wL) (consPressure wR) (consVelocity wR) := rfl

/-- Spatial momentum component `j` of `ecFlux k wL wR`. -/
theorem ecFlux_castSucc {d : ℕ} (k : Fin d) (wL wR : Fin (d + 1) → ℝ) (j : Fin d) :
    ecFlux k wL wR j.castSucc =
      ecPressureTerm (consPressure wL) (consPressure wR) *
        twoPointMean (consVelocity wL j * (consPressure wL) ^ (-(1 / 4 : ℝ)))
          (consVelocity wR j * (consPressure wR) ^ (-(1 / 4 : ℝ))) *
        twoPointMean (consVelocity wL k * (consPressure wL) ^ (-(1 / 4 : ℝ)))
          (consVelocity wR k * (consPressure wR) ^ (-(1 / 4 : ℝ))) +
      if j = k then twoPointMean (consPressure wL) (consPressure wR) else 0 :=
  ecFluxPrim_castSucc k _ _ _ _ j

/-- Energy component of `ecFlux k wL wR`. -/
theorem ecFlux_last {d : ℕ} (k : Fin d) (wL wR : Fin (d + 1) → ℝ) :
    ecFlux k wL wR (Fin.last d) =
      ecPressureTerm (consPressure wL) (consPressure wR) *
        twoPointMean ((consPressure wL) ^ (-(1 / 4 : ℝ)) * lorentzFactor (consVelocity wL))
          ((consPressure wR) ^ (-(1 / 4 : ℝ)) * lorentzFactor (consVelocity wR)) *
        twoPointMean (consVelocity wL k * (consPressure wL) ^ (-(1 / 4 : ℝ)))
          (consVelocity wR k * (consPressure wR) ^ (-(1 / 4 : ℝ))) :=
  ecFluxPrim_last k _ _ _ _

/-- Evaluation of `ecFlux k` on primitive-to-conservative states (`0 < pL, pR`). -/
theorem ecFlux_primToCons {d : ℕ} (k : Fin d) {pL pR : ℝ} (hpL : 0 < pL) (hpR : 0 < pR)
    (uL uR : EuclideanSpace ℝ (Fin d)) :
    ecFlux k (primToCons pL uL) (primToCons pR uR) = ecFluxPrim k pL uL pR uR := by
  rw [ecFlux_apply, consPressure_primToCons hpL, consVelocity_primToCons hpL,
    consPressure_primToCons hpR, consVelocity_primToCons hpR]

/-- Consistency of `ecFlux k` with `consFlux k` on `consAdmissibleSet d`. -/
theorem isConsistentFlux_ecFlux {d : ℕ} (k : Fin d) :
    IsConsistentFlux (consAdmissibleSet d) (consFlux k) (ecFlux k) := fun w hw ↦ by
  rw [ecFlux_apply, ecFluxPrim_self k (consPressure_pos_of_mem hw) (consVelocity w),
    consFlux_eq_primFlux k hw]

/-- Symmetry of `ecFlux k` on `consAdmissibleSet d`. -/
theorem isSymmetricFlux_ecFlux {d : ℕ} (k : Fin d) :
    IsSymmetricFlux (consAdmissibleSet d) (ecFlux k) := fun _ _ _ _ ↦
  ecFluxPrim_symm k _ _ _ _

private theorem tadmor_eq_prim {d : ℕ} (k : Fin d) {pL pR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (uL uR : EuclideanSpace ℝ (Fin d)) :
    (physEntropyVarsPrim pR uR - physEntropyVarsPrim pL uL) ⬝ᵥ ecFluxPrim k pL uL pR uR -
        twoPointJump (physFluxPotential k (primToCons pL uL))
          (physFluxPotential k (primToCons pR uR)) = 0 := by
  have hmE := twoPointMean_rpow_lorentz_pos hpL hpR uL uR
  have hP := crossSqrt_pos hpL hpR
  rw [tadmorResidual_prim_eq k hpL hpR uL uR (ecFluxPrim k pL uL pR uR)]
  have hmom : ∀ i : Fin d, -(1 / 4 : ℝ) * ecFluxPrim k pL uL pR uR i.castSucc +
      twoPointMean (uL i * pL ^ (-(1 / 4 : ℝ))) (uR i * pR ^ (-(1 / 4 : ℝ))) /
        (4 * twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
          (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR)) * ecFluxPrim k pL uL pR uR (Fin.last d) +
      (if i = k then (1 / 4 : ℝ) * twoPointMean pL pR else 0) = 0 := fun i ↦ by
    simp only [ecFluxPrim_castSucc, ecFluxPrim_last, ecPressureTerm_apply]
    split_ifs <;> · field_simp [hmE.ne']; ring
  have henr : -(1 / (8 * twoPointMean (pL ^ (-(1 / 4 : ℝ)) * lorentzFactor uL)
        (pR ^ (-(1 / 4 : ℝ)) * lorentzFactor uR) * (pL * Real.sqrt pR + pR * Real.sqrt pL))) *
      ecFluxPrim k pL uL pR uR (Fin.last d) +
      (1 / 4 : ℝ) * twoPointMean (uL k * pL ^ (-(1 / 4 : ℝ))) (uR k * pR ^ (-(1 / 4 : ℝ))) = 0 := by
    simp only [ecFluxPrim_last, ecPressureTerm_apply]
    field_simp [hmE.ne', hP.ne']; ring
  simp_rw [hmom, zero_mul, Finset.sum_const_zero, henr, zero_mul, add_zero]

/-- Physical entropy conservation of `ecFlux k` on
`consAdmissibleSet d`. -/
theorem isEntropyConservativeFlux_ecFlux_phys {d : ℕ} (k : Fin d) :
    IsEntropyConservativeFlux (consAdmissibleSet d) (consFlux k) (physEntropyFlux k)
      physEntropyVars (ecFlux k) := by
  refine ⟨isConsistentFlux_ecFlux k, isSymmetricFlux_ecFlux k, fun wL hwL wR hwR ↦ ?_⟩
  have hres := tadmor_eq_prim k (consPressure_pos_of_mem hwL) (consPressure_pos_of_mem hwR)
    (consVelocity wL) (consVelocity wR)
  rw [← ecFlux_apply k wL wR, ← physEntropyVars_apply wL, ← physEntropyVars_apply wR,
    primToCons_consPrim hwL, primToCons_consPrim hwR, twoPointJump_apply,
    physFluxPotential_apply, physFluxPotential_apply] at hres
  have hneg : physEntropyVars wL - physEntropyVars wR =
      -(physEntropyVars wR - physEntropyVars wL) := by abel
  rw [hneg, neg_dotProduct]; linarith

/-- Mathematical entropy conservation of `ecFlux k` on
`consAdmissibleSet d`. -/
theorem isEntropyConservativeFlux_ecFlux_math {d : ℕ} (k : Fin d) :
    IsEntropyConservativeFlux (consAdmissibleSet d) (consFlux k) (mathEntropyFlux k)
      mathEntropyVars (ecFlux k) :=
  (isEntropyConservativeFlux_phys_iff_math k (ecFlux k)).mp
    (isEntropyConservativeFlux_ecFlux_phys k)

/-- Every entropy-conservative flux `ecFlux k` is entropy-stable with respect to the mathematical
entropy on `consAdmissibleSet d`. -/
theorem ecFlux_isEntropyStable_math {d : ℕ} (k : Fin d) :
    IsEntropyStableFlux (consAdmissibleSet d) (consFlux k) (mathEntropyFlux k)
      mathEntropyVars (ecFlux k) :=
  (isEntropyConservativeFlux_ecFlux_math k).isEntropyStableFlux

/-- Diagonal momentum component `k` (`lines 660–669`): the pressure contribution in `ecFlux k`
is the arithmetic mean `twoPointMean (consPressure wL) (consPressure wR)`. -/
theorem ecFlux_castSucc_pressure_mean {d : ℕ} (k : Fin d) (wL wR : Fin (d + 1) → ℝ) :
    ecFlux k wL wR k.castSucc =
      ecPressureTerm (consPressure wL) (consPressure wR) *
        (twoPointMean (consVelocity wL k * (consPressure wL) ^ (-(1 / 4 : ℝ)))
          (consVelocity wR k * (consPressure wR) ^ (-(1 / 4 : ℝ)))) ^ 2 +
        twoPointMean (consPressure wL) (consPressure wR) := by
  simp only [ecFlux_castSucc, ↓reduceIte]
  ring

/-- At zero velocity (`uL = uR = 0`), the momentum flux of `ecFlux k` reduces purely to the
arithmetic-mean pressure `twoPointMean pL pR` along coordinate `k` (`lines 660–669`). -/
theorem ecFlux_primToCons_zero_castSucc {d : ℕ} (k : Fin d) {pL pR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (j : Fin d) :
    ecFlux k (primToCons pL (0 : EuclideanSpace ℝ (Fin d)))
        (primToCons pR (0 : EuclideanSpace ℝ (Fin d))) j.castSucc =
      if j = k then twoPointMean pL pR else 0 := by
  rw [ecFlux_primToCons k hpL hpR, ecFluxPrim_castSucc]
  simp [twoPointMean_apply]

end EntropyConservativeFlux

end Papers.arxiv_2508_21427
