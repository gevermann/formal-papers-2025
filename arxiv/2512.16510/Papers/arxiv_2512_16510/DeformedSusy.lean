module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne, "Rationally-extended
   radial harmonic oscillator in a position-dependent mass background", arXiv:2512.16510 (v1),
   https://arxiv.org/abs/2512.16510. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16510.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Deformed Supersymmetry and Shape Invariance of the PDM Radial Oscillator

Formalizes Section 2.2 of Christiane Quesne's *Rationally-extended radial harmonic oscillator in a
position-dependent mass background* (`arXiv:2512.16510v1`):

* Ground-state superpotential `pdmSuperpotential` derived from `ψ_0^{(α)}(r; L, ω)` via
  `W_α(r; L, ω) = -f(α; r) d/dr log ψ_0^{(α)} - (1/2) f'(α; r)`.
* First-order deformed ladder operators `deformedLadderPlus` (`A_α^+`) and `deformedLadderMinus`
  (`A_α^-`), general deformed Darboux–SUSY operator factorizations
  `D_W^+ D_W^- = π_r^2 + W^2 - f W'` and `D_W^- D_W^+ = π_r^2 + W^2 + f W'`, and the
  factorization `H_0 = A_α^+ A_α^- + E_0^{(α)}(L, ω)`.
* Partner Hamiltonian `H_1 = A_α^- A_α^+ + E_0^{(α)}(L, ω) = π_r^2 + V_1(r)` and the deformed
  shape invariance identity `V_1(r) = V(r; L + 1, ω') + α (2 L + 3 + Δ / α)`.
* Full hierarchy of Hamiltonians `H_i`, shifted frequencies `ω^{(i)}`, step energies `ε_i`,
  deformed shape invariance intertwining `A_α^-(L + i, ω^{(i)}) A_α^+(L + i, ω^{(i)}) =
  A_α^+(L + i + 1, ω^{(i+1)}) A_α^-(L + i + 1, ω^{(i+1)}) + ε_{i+1}`, and telescoping eigenvalue
  formula `E_n^{(α)}(L, ω) = ∑_{i=0}^n ε_i`.

## Main declarations

* `Papers.arxiv_2512_16510.pdmSuperpotential`,
  `Papers.arxiv_2512_16510.pdmSuperpotential_eq_log_deriv`.
* `Papers.arxiv_2512_16510.deformedLadderGenPlus`,
  `Papers.arxiv_2512_16510.deformedLadderGenMinus`,
  `Papers.arxiv_2512_16510.deformedLadderGen_plus_minus`,
  `Papers.arxiv_2512_16510.deformedLadderGen_minus_plus`.
* `Papers.arxiv_2512_16510.deformedLadderPlus`,
  `Papers.arxiv_2512_16510.deformedLadderMinus`,
  `Papers.arxiv_2512_16510.deformedLadderMinus_ground`,
  `Papers.arxiv_2512_16510.deformedLadder_factorization_zero`,
  `Papers.arxiv_2512_16510.partnerPotential_eq_shifted`,
  `Papers.arxiv_2512_16510.deformedLadder_partner_zero`.
* `Papers.arxiv_2512_16510.stepFreq`, `Papers.arxiv_2512_16510.stepEnergy`,
  `Papers.arxiv_2512_16510.hierarchyPotential`,
  `Papers.arxiv_2512_16510.deformedShapeInvariance_hierarchy`,
  `Papers.arxiv_2512_16510.pdmEigenvalue_eq_sum_stepEnergies`.

## Source correspondence

* `RHO-PDM.tex` (`arXiv:2512.16510v1`, Section 2.2):
  - Eqs. (2.26)–(2.27) (`pdmSuperpotential`, `pdmSuperpotential_eq_log_deriv`).
  - Eqs. (2.28)–(2.29) (`deformedLadderPlus`, `deformedLadderMinus`,
    `deformedLadderMinus_ground`, `deformedLadder_factorization_zero`).
  - Eqs. (2.30)–(2.31) (`partnerPotential_eq_shifted`, `deformedLadder_partner_zero`).
  - Eqs. (2.32)–(2.38) (`stepFreq`, `stepEnergy`, `hierarchyPotential`,
    `deformedShapeInvariance_hierarchy`, `pdmEigenvalue_eq_sum_stepEnergies`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2512_16510

/-! ### 1. Superpotential and General Deformed SUSY Factorizations -/

/-- Superpotential `W_α(r; L, ω) = -(L + 1) f(α; r)/r + α (L + 3/2 + Δ/(2 α)) r` of the
deformed radial harmonic oscillator (Eq. (2.27)). -/
def pdmSuperpotential (α L ω r : ℝ) : ℝ :=
  -(L + 1) * (deformingFn α r / r) + α * (L + 3 / 2 + ptDelta α ω / (2 * α)) * r

/-- Definitional formula for `pdmSuperpotential`. -/
theorem pdmSuperpotential_def (α L ω r : ℝ) :
    pdmSuperpotential α L ω r =
      -(L + 1) * (deformingFn α r / r) + α * (L + 3 / 2 + ptDelta α ω / (2 * α)) * r := rfl

private lemma hasDerivAt_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_of_one {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deformingFn (α r : ℝ) :
    HasDerivAt (deformingFn α) (2 * α * r) r := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + α * s ^ 2) (0 + α * (2 * r ^ 1)) r :=
    (hasDerivAt_const r (1 : ℝ)).add (((hasDerivAt_pow 2 r).const_mul α))
  exact hd.congr_deriv (by ring)

private lemma deriv_deformingFn (α r : ℝ) : deriv (deformingFn α) r = 2 * α * r :=
  (hasDerivAt_deformingFn α r).deriv

/-- Derivation of `pdmSuperpotential` from the ground-state seed wavefunction
`W_α(r; L, ω) = -f(α; r) d/dr log ψ_0^{(α)}(r; L, ω) - (1/2) f'(α; r)` (Eqs. (2.26)–(2.27)). -/
theorem pdmSuperpotential_eq_log_deriv {α r L : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hL : 0 < L + 3 / 2) (ω : ℝ) :
    -deformingFn α r * deriv (fun s ↦ Real.log (pdmWavefunction α L ω 0 s)) r -
        (1 / 2 : ℝ) * deriv (deformingFn α) r =
      pdmSuperpotential α L ω r := by
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hnorm_pos : 0 < pdmNormConst α L ω 0 := by
    rw [pdmNormConst_def]
    refine Real.sqrt_pos.mpr ?_
    have hb : 0 < ptDelta α ω / (2 * α) := div_pos hD (by positivity)
    exact div_pos
      (mul_pos (mul_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hα _))
        (Nat.cast_pos.mpr (Nat.factorial_pos 0))) (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by simpa using hL))
        (Real.Gamma_pos_of_pos (by linarith)))
  have hlog_ev : (fun s ↦ Real.log (pdmWavefunction α L ω 0 s)) =ᶠ[𝓝 r]
      fun s ↦ Real.log (pdmNormConst α L ω 0) + (L + 1) * Real.log s +
        (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) * Real.log (deformingFn α s) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    have hf := deformingFn_pos hα s
    rw [pdmWavefunction_def, Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one,
      Real.log_mul (mul_ne_zero hnorm_pos.ne' (Real.rpow_pos_of_pos hs _).ne')
        (Real.rpow_pos_of_pos hf _).ne',
      Real.log_mul hnorm_pos.ne' (Real.rpow_pos_of_pos hs _).ne',
      Real.log_rpow hs, Real.log_rpow hf]
  have hd : HasDerivAt
      (fun s ↦ Real.log (pdmNormConst α L ω 0) + (L + 1) * Real.log s +
        (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) * Real.log (deformingFn α s))
      ((L + 1) * r⁻¹ +
        (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
          ((2 * α * r) / deformingFn α r)) r := by
    have h1 := ((Real.hasDerivAt_log hr.ne').const_mul (L + 1)).const_add
      (Real.log (pdmNormConst α L ω 0))
    have h2 := (((Real.hasDerivAt_log (deformingFn_ne_zero hα r)).comp r
      (hasDerivAt_deformingFn α r)).const_mul
      (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))))
    refine (h1.add h2).congr_deriv ?_
    field_simp [hr.ne', deformingFn_ne_zero hα r]
  rw [hlog_ev.deriv_eq, hd.deriv, deriv_deformingFn, pdmSuperpotential_def]
  have hf := deformingFn_ne_zero hα r
  field_simp [hr.ne', hf]; ring

/-- General first-order deformed raising operator
`D_W^+ ψ(r) = -√f(α; r) d/dr (√f(α; r) ψ(r)) + W(r) ψ(r)` for an arbitrary superpotential `W`. -/
def deformedLadderGenPlus (α : ℝ) (W ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(Real.sqrt (deformingFn α r) * deriv (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) r) +
    W r * ψ r

/-- Definitional formula for `deformedLadderGenPlus`. -/
theorem deformedLadderGenPlus_def (α : ℝ) (W ψ : ℝ → ℝ) (r : ℝ) :
    deformedLadderGenPlus α W ψ r =
      -(Real.sqrt (deformingFn α r) * deriv (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) r) +
        W r * ψ r := rfl

/-- General first-order deformed lowering operator
`D_W^- ψ(r) = √f(α; r) d/dr (√f(α; r) ψ(r)) + W(r) ψ(r)` for an arbitrary superpotential `W`. -/
def deformedLadderGenMinus (α : ℝ) (W ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.sqrt (deformingFn α r) * deriv (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) r +
    W r * ψ r

/-- Definitional formula for `deformedLadderGenMinus`. -/
theorem deformedLadderGenMinus_def (α : ℝ) (W ψ : ℝ → ℝ) (r : ℝ) :
    deformedLadderGenMinus α W ψ r =
      Real.sqrt (deformingFn α r) * deriv (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) r +
        W r * ψ r := rfl

/-- **Deformed SUSY factorization `D_W^+ D_W^- = π_r^2 + W^2 - f W'`** for any `C^2`
superpotential `W` and `C^2` wavefunction `ψ` (`α > 0`). -/
theorem deformedLadderGen_plus_minus {α r : ℝ} (hα : 0 < α) {W ψ : ℝ → ℝ}
    (hW : ContDiffAt ℝ 2 W r) (hψ : ContDiffAt ℝ 2 ψ r) :
    deformedLadderGenPlus α W (deformedLadderGenMinus α W ψ) r =
      deformedKineticOp α ψ r + (W r ^ 2 - deformingFn α r * deriv W r) * ψ r := by
  have hf_cd : ContDiffAt ℝ 2 (deformingFn α) r :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hsqrt_cd : ContDiffAt ℝ 2 (fun s ↦ Real.sqrt (deformingFn α s)) r := by
    simpa only [Real.sqrt_eq_rpow] using hf_cd.rpow_const_of_ne (deformingFn_ne_zero hα r)
  have hg_cd : ContDiffAt ℝ 2 (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) r :=
    hsqrt_cd.mul hψ
  have hprod_ev :
      (fun s ↦ Real.sqrt (deformingFn α s) * deformedLadderGenMinus α W ψ s) =ᶠ[𝓝 r]
        fun s ↦ deformingFn α s * deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s +
          W s * (Real.sqrt (deformingFn α s) * ψ s) := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hf := deformingFn_pos hα s
    simp only [deformedLadderGenMinus_def]
    rw [mul_add, ← mul_assoc, ← sq, Real.sq_sqrt hf.le]; ring
  have hd_term := (hasDerivAt_of_two hW).fun_mul (hasDerivAt_of_two hg_cd)
  have hd_kin := hasDerivAt_of_one
    ((hf_cd.of_le (by norm_num)).mul (hg_cd.derivWithin (m := 1) (by norm_num)))
  rw [deformedLadderGenPlus_def, hprod_ev.deriv_eq, (hd_kin.fun_add hd_term).deriv,
    deformedLadderGenMinus_def, deformedKineticOp_def]
  have hsq : Real.sqrt (deformingFn α r) * Real.sqrt (deformingFn α r) = deformingFn α r :=
    Real.mul_self_sqrt (deformingFn_pos hα r).le
  calc -(Real.sqrt (deformingFn α r) *
          (deriv (fun s ↦ deformingFn α s *
              deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s) r +
            (deriv W r * (Real.sqrt (deformingFn α r) * ψ r) +
              W r * deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) r))) +
        W r * (Real.sqrt (deformingFn α r) *
            deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) r + W r * ψ r)
      = -(Real.sqrt (deformingFn α r) *
            deriv (fun s ↦ deformingFn α s *
              deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s) r) +
          (W r ^ 2 - (Real.sqrt (deformingFn α r) * Real.sqrt (deformingFn α r)) *
            deriv W r) * ψ r := by ring
    _ = _ := by rw [hsq]

/-- **Deformed SUSY partner factorization `D_W^- D_W^+ = π_r^2 + W^2 + f W'`** for any `C^2`
superpotential `W` and `C^2` wavefunction `ψ` (`α > 0`). -/
theorem deformedLadderGen_minus_plus {α r : ℝ} (hα : 0 < α) {W ψ : ℝ → ℝ}
    (hW : ContDiffAt ℝ 2 W r) (hψ : ContDiffAt ℝ 2 ψ r) :
    deformedLadderGenMinus α W (deformedLadderGenPlus α W ψ) r =
      deformedKineticOp α ψ r + (W r ^ 2 + deformingFn α r * deriv W r) * ψ r := by
  have hf_cd : ContDiffAt ℝ 2 (deformingFn α) r :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hsqrt_cd : ContDiffAt ℝ 2 (fun s ↦ Real.sqrt (deformingFn α s)) r := by
    simpa only [Real.sqrt_eq_rpow] using hf_cd.rpow_const_of_ne (deformingFn_ne_zero hα r)
  have hg_cd : ContDiffAt ℝ 2 (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) r :=
    hsqrt_cd.mul hψ
  have hprod_ev :
      (fun s ↦ Real.sqrt (deformingFn α s) * deformedLadderGenPlus α W ψ s) =ᶠ[𝓝 r]
        fun s ↦ (-deformingFn α s) * deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s +
          W s * (Real.sqrt (deformingFn α s) * ψ s) := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hf := deformingFn_pos hα s
    simp only [deformedLadderGenPlus_def]
    rw [mul_add, mul_neg, ← mul_assoc, ← sq, Real.sq_sqrt hf.le]; ring
  have hd_term := (hasDerivAt_of_two hW).fun_mul (hasDerivAt_of_two hg_cd)
  have hd_kin := hasDerivAt_of_one
    ((hf_cd.neg.of_le (by norm_num)).mul (hg_cd.derivWithin (m := 1) (by norm_num)))
  have hneg :
      deriv (fun x ↦
          -deformingFn α x * deriv (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) x) r =
        -deriv (fun s ↦
          deformingFn α s * deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s) r := by
    have hfun :
        (fun x ↦
          -deformingFn α x *
            deriv (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) x) =
          -(fun s ↦ deformingFn α s * deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s) := by
      ext x; simp [neg_mul]
    rw [hfun]
    exact (hasDerivAt_of_one
      ((hf_cd.of_le (by norm_num)).mul (hg_cd.derivWithin (m := 1) (by norm_num)))).neg.deriv
  rw [deformedLadderGenMinus_def, hprod_ev.deriv_eq, (hd_kin.fun_add hd_term).deriv, hneg,
    deformedLadderGenPlus_def, deformedKineticOp_def]
  have hsq : Real.sqrt (deformingFn α r) * Real.sqrt (deformingFn α r) = deformingFn α r :=
    Real.mul_self_sqrt (deformingFn_pos hα r).le
  calc Real.sqrt (deformingFn α r) *
          (-deriv (fun s ↦ deformingFn α s *
              deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s) r +
            (deriv W r * (Real.sqrt (deformingFn α r) * ψ r) +
              W r * deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) r)) +
        W r * (-(Real.sqrt (deformingFn α r) *
            deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) r) + W r * ψ r)
      = -(Real.sqrt (deformingFn α r) *
            deriv (fun s ↦ deformingFn α s *
              deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s) r) +
          (W r ^ 2 + (Real.sqrt (deformingFn α r) * Real.sqrt (deformingFn α r)) *
            deriv W r) * ψ r := by ring
    _ = _ := by rw [hsq]

/-! ### 2. Deformed Ladder Operators and Partner Potentials `H_0, H_1` -/

/-- Deformed raising operator `A_α^+(L, ω)` for the PDM radial harmonic oscillator (Eq. (2.28)). -/
def deformedLadderPlus (α L ω : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deformedLadderGenPlus α (pdmSuperpotential α L ω) ψ r

/-- Definitional formula for `deformedLadderPlus`. -/
theorem deformedLadderPlus_def (α L ω : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    deformedLadderPlus α L ω ψ r =
      -(Real.sqrt (deformingFn α r) * deriv (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) r) +
        pdmSuperpotential α L ω r * ψ r := rfl

/-- Deformed lowering operator `A_α^-(L, ω)` for the PDM radial harmonic oscillator (Eq. (2.28)). -/
def deformedLadderMinus (α L ω : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deformedLadderGenMinus α (pdmSuperpotential α L ω) ψ r

/-- Definitional formula for `deformedLadderMinus`. -/
theorem deformedLadderMinus_def (α L ω : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    deformedLadderMinus α L ω ψ r =
      Real.sqrt (deformingFn α r) * deriv (fun s ↦ Real.sqrt (deformingFn α s) * ψ s) r +
        pdmSuperpotential α L ω r * ψ r := rfl

/-- Annihilation of the ground state `A_α^-(L, ω) ψ_0^{(α)} = 0` on `(0, ∞)`. -/
theorem deformedLadderMinus_ground {α r L : ℝ} (hα : 0 < α) (hr : 0 < r) (ω : ℝ) :
    deformedLadderMinus α L ω (pdmWavefunction α L ω 0) r = 0 := by
  have hprod_ev : (fun s ↦ Real.sqrt (deformingFn α s) * pdmWavefunction α L ω 0 s) =ᶠ[𝓝 r]
      fun s ↦ pdmNormConst α L ω 0 * s ^ (L + 1) *
        deformingFn α s ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α))) := by
    filter_upwards [Ioi_mem_nhds hr] with s _
    have hf := deformingFn_pos hα s
    rw [pdmWavefunction_def, Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one,
      Real.sqrt_eq_rpow]
    have hp : deformingFn α s ^ (1 / 2 : ℝ) *
        deformingFn α s ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) =
        deformingFn α s ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α))) := by
      rw [← Real.rpow_add hf]; congr 1; ring
    calc deformingFn α s ^ (1 / 2 : ℝ) *
            (pdmNormConst α L ω 0 * s ^ (L + 1) *
              deformingFn α s ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))))
        = pdmNormConst α L ω 0 * s ^ (L + 1) *
            (deformingFn α s ^ (1 / 2 : ℝ) *
              deformingFn α s ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α)))) := by ring
      _ = _ := by rw [hp]
  have hd : HasDerivAt
      (fun s ↦ pdmNormConst α L ω 0 * s ^ (L + 1) *
        deformingFn α s ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α))))
      ((pdmNormConst α L ω 0 * ((L + 1) * r ^ (L + 1 - 1))) *
          deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α))) +
        (pdmNormConst α L ω 0 * r ^ (L + 1)) *
          ((-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α))) *
            deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α)) - 1) *
            (2 * α * r))) r := by
    have h1 := (((hasDerivAt_id r).rpow_const (p := L + 1) (Or.inl hr.ne')).const_mul
      (pdmNormConst α L ω 0)).fun_mul
      ((hasDerivAt_deformingFn α r).rpow_const
        (p := -(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α)))
        (Or.inl (deformingFn_ne_zero hα r)))
    refine h1.congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  rw [deformedLadderMinus_def, hprod_ev.deriv_eq, hd.deriv, pdmWavefunction_def,
    Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one, pdmSuperpotential_def]
  have hf := deformingFn_pos hα r
  have hsq : Real.sqrt (deformingFn α r) *
      deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α))) =
      deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
        deformingFn α r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hf, ← Real.rpow_add_one hf.ne']; congr 1; ring
  have hsq2 : Real.sqrt (deformingFn α r) *
      deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α)) - 1) =
      deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hf]; congr 1; ring
  have hrpow : r ^ (L + 1 - 1) = r ^ (L + 1) / r := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  rw [hrpow]
  calc Real.sqrt (deformingFn α r) *
          ((pdmNormConst α L ω 0 * ((L + 1) * (r ^ (L + 1) / r))) *
              deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α))) +
            (pdmNormConst α L ω 0 * r ^ (L + 1)) *
              ((-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α))) *
                deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α)) - 1) *
                (2 * α * r))) +
        (-(L + 1) * (deformingFn α r / r) + α * (L + 3 / 2 + ptDelta α ω / (2 * α)) * r) *
          (pdmNormConst α L ω 0 * r ^ (L + 1) *
            deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))))
      = pdmNormConst α L ω 0 * ((L + 1) * (r ^ (L + 1) / r)) *
            (Real.sqrt (deformingFn α r) *
              deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α)))) +
          (pdmNormConst α L ω 0 * r ^ (L + 1)) *
            (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α)) * (2 * α * r)) *
            (Real.sqrt (deformingFn α r) *
              deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 3 / 2 + ptDelta α ω / (2 * α)) - 1)) +
          (-(L + 1) * (deformingFn α r / r) + α * (L + 3 / 2 + ptDelta α ω / (2 * α)) * r) *
            (pdmNormConst α L ω 0 * r ^ (L + 1) *
              deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α)))) := by ring
    _ = 0 := by rw [hsq, hsq2]; ring

private lemma deriv_pdmSuperpotential {α r : ℝ} (hr : r ≠ 0) (L ω : ℝ) :
    deriv (pdmSuperpotential α L ω) r =
      (L + 1) / r ^ 2 + α * (1 / 2 + ptDelta α ω / (2 * α)) := by
  have hrewrite : pdmSuperpotential α L ω =
      fun s ↦ -(L + 1) * s⁻¹ + α * (1 / 2 + ptDelta α ω / (2 * α)) * s := by
    ext s
    rw [pdmSuperpotential_def, deformingFn_def]
    by_cases hs : s = 0
    · simp [hs]
    · field_simp [hs]; ring
  have hd : HasDerivAt (fun s : ℝ ↦ -(L + 1) * s⁻¹ + α * (1 / 2 + ptDelta α ω / (2 * α)) * s)
      (-(L + 1) * (-(r ^ 2)⁻¹) + α * (1 / 2 + ptDelta α ω / (2 * α)) * 1) r :=
    ((hasDerivAt_inv hr).const_mul (-(L + 1))).add
      ((hasDerivAt_id r).const_mul (α * (1 / 2 + ptDelta α ω / (2 * α))))
  rw [hrewrite, hd.deriv]; field_simp [hr]

private lemma contDiffAt_pdmSuperpotential {α r : ℝ} (hr : r ≠ 0) (L ω : ℝ) :
    ContDiffAt ℝ 2 (pdmSuperpotential α L ω) r := by
  have hrewrite : pdmSuperpotential α L ω =
      fun s ↦ -(L + 1) * s⁻¹ + α * (1 / 2 + ptDelta α ω / (2 * α)) * s := by
    ext s
    rw [pdmSuperpotential_def, deformingFn_def]
    by_cases hs : s = 0
    · simp [hs]
    · field_simp [hs]; ring
  rw [hrewrite]
  exact (contDiffAt_const.mul (contDiffAt_id.inv hr)).add (contDiffAt_const.mul contDiffAt_id)

/-- Riccati identity `W_α^2 - f W_α' + E_0^{(α)} = V(r; L, ω)` (Eq. (2.29)). -/
theorem pdmSuperpotential_riccati_minus {α r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) (L ω : ℝ) :
    pdmSuperpotential α L ω r ^ 2 - deformingFn α r * deriv (pdmSuperpotential α L ω) r +
        pdmEigenvalue α L ω 0 =
      radialOscPotential L ω r := by
  rw [deriv_pdmSuperpotential hr, pdmSuperpotential_def, deformingFn_def, pdmEigenvalue_def,
    radialOscPotential_def]
  have hD : ptDelta α ω ^ 2 = ω ^ 2 + α ^ 2 := ptDelta_sq α ω
  field_simp [hα, hr]
  ring_nf
  rw [hD]; ring

/-- **Hamiltonian factorization** `H_0 = A_α^+(L, ω) A_α^-(L, ω) + E_0^{(α)}(L, ω)` (Eq. (2.29)). -/
theorem deformedLadder_factorization_zero {α r : ℝ} (hα : 0 < α) (hr : r ≠ 0) (L ω : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ 2 ψ r) :
    deformedLadderPlus α L ω (deformedLadderMinus α L ω ψ) r + pdmEigenvalue α L ω 0 * ψ r =
      deformedOscillatorOp α L ω ψ r := by
  change deformedLadderGenPlus α (pdmSuperpotential α L ω)
      (deformedLadderGenMinus α (pdmSuperpotential α L ω) ψ) r +
    pdmEigenvalue α L ω 0 * ψ r = deformedOscillatorOp α L ω ψ r
  rw [deformedLadderGen_plus_minus hα (contDiffAt_pdmSuperpotential hr L ω) hψ,
    deformedOscillatorOp_def, ← pdmSuperpotential_riccati_minus hα.ne' hr L ω]
  ring

/-- **Partner potential shift** (Eqs. (2.30)–(2.31)):
`V_1(r) = V(r; L, ω) + 2 f W_α' = V(r; L + 1, ω') + α (2 L + 3 + Δ / α)` where
`ω' = √(ω^2 + 4 α^2 + 4 α Δ)`. -/
theorem partnerPotential_eq_shifted {α r : ℝ} (hα : 0 < α) (hr : r ≠ 0) (L ω : ℝ) :
    radialOscPotential L ω r + 2 * deformingFn α r * deriv (pdmSuperpotential α L ω) r =
      radialOscPotential (L + 1) (Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω)) r +
        α * (2 * L + 3 + ptDelta α ω / α) := by
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω) ^ 2 =
      ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω := Real.sq_sqrt (by positivity)
  rw [deriv_pdmSuperpotential hr, deformingFn_def, radialOscPotential_def, radialOscPotential_def,
    hsq]
  field_simp [hα.ne', hr]; ring

/-- **Partner Hamiltonian identity** (Eqs. (2.30)–(2.31)):
`A_α^-(L, ω) A_α^+(L, ω) + E_0^{(α)}(L, ω) = π_r^2 + V_1(r)`. -/
theorem deformedLadder_partner_zero {α r : ℝ} (hα : 0 < α) (hr : r ≠ 0) (L ω : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ 2 ψ r) :
    deformedLadderMinus α L ω (deformedLadderPlus α L ω ψ) r + pdmEigenvalue α L ω 0 * ψ r =
      deformedKineticOp α ψ r +
        (radialOscPotential (L + 1) (Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω)) r +
          α * (2 * L + 3 + ptDelta α ω / α)) * ψ r := by
  change deformedLadderGenMinus α (pdmSuperpotential α L ω)
      (deformedLadderGenPlus α (pdmSuperpotential α L ω) ψ) r +
    pdmEigenvalue α L ω 0 * ψ r = _
  rw [deformedLadderGen_minus_plus hα (contDiffAt_pdmSuperpotential hr L ω) hψ,
    ← partnerPotential_eq_shifted hα hr L ω, ← pdmSuperpotential_riccati_minus hα.ne' hr L ω]
  ring

/-! ### 3. Deformed Shape Invariance Hierarchy and Telescoping Spectrum -/

/-- Shifted oscillator frequency `ω^{(i)} = √(ω^2 + 4 i α Δ + 4 i^2 α^2)` at hierarchy level `i`
(Eq. (2.34)). -/
def stepFreq (α ω : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (ω ^ 2 + 4 * (i : ℝ) * α * ptDelta α ω + 4 * (i : ℝ) ^ 2 * α ^ 2)

/-- Definitional formula for `stepFreq`. -/
theorem stepFreq_def (α ω : ℝ) (i : ℕ) :
    stepFreq α ω i =
      Real.sqrt (ω ^ 2 + 4 * (i : ℝ) * α * ptDelta α ω + 4 * (i : ℝ) ^ 2 * α ^ 2) := rfl

@[simp]
theorem stepFreq_zero (α : ℝ) {ω : ℝ} (hω : 0 ≤ ω) : stepFreq α ω 0 = ω := by
  simp [stepFreq_def, Real.sqrt_sq hω]

/-- Key identity `Δ(α, ω^{(i)}) = Δ(α, ω) + 2 i α` for `α ≥ 0` (Eq. (2.31)). -/
theorem ptDelta_stepFreq {α : ℝ} (hα : 0 ≤ α) (ω : ℝ) (i : ℕ) :
    ptDelta α (stepFreq α ω i) = ptDelta α ω + 2 * (i : ℝ) * α := by
  have hD : 0 ≤ ptDelta α ω := Real.sqrt_nonneg _
  have hnonneg : 0 ≤ ω ^ 2 + 4 * (i : ℝ) * α * ptDelta α ω + 4 * (i : ℝ) ^ 2 * α ^ 2 := by
    positivity
  rw [ptDelta_def, stepFreq_def, Real.sq_sqrt hnonneg]
  have hsq : ω ^ 2 + 4 * (i : ℝ) * α * ptDelta α ω + 4 * (i : ℝ) ^ 2 * α ^ 2 + α ^ 2 =
      (ptDelta α ω + 2 * (i : ℝ) * α) ^ 2 := by
    have hDsq := ptDelta_sq α ω
    linear_combination -hDsq
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Energy step `ε_i` in the deformed SUSY hierarchy: `ε_0 = E_0^{(α)}(L, ω)` and
`ε_i = α (4 L + 8 i + 2) + 2 Δ` for `i ≥ 1` (Eq. (2.33)). -/
def stepEnergy (α L ω : ℝ) : ℕ → ℝ
  | 0 => pdmEigenvalue α L ω 0
  | i + 1 => α * (4 * L + 8 * ((i + 1 : ℕ) : ℝ) + 2) + 2 * ptDelta α ω

/-- Definitional formula for `stepEnergy` at `0`. -/
theorem stepEnergy_zero (α L ω : ℝ) : stepEnergy α L ω 0 = pdmEigenvalue α L ω 0 := rfl

/-- Definitional formula for `stepEnergy` at `i + 1`. -/
theorem stepEnergy_succ (α L ω : ℝ) (i : ℕ) :
    stepEnergy α L ω (i + 1) = α * (4 * L + 8 * ((i + 1 : ℕ) : ℝ) + 2) + 2 * ptDelta α ω := rfl

/-- Hierarchy potential `V_i(r) = V(r; L + i, ω^{(i)}) + i α (2 L + 2 i + 1 + Δ / α)`
(Eq. (2.36)). -/
def hierarchyPotential (α L ω : ℝ) (i : ℕ) (r : ℝ) : ℝ :=
  radialOscPotential (L + (i : ℝ)) (stepFreq α ω i) r +
    (i : ℝ) * α * (2 * L + 2 * (i : ℝ) + 1 + ptDelta α ω / α)

/-- Definitional formula for `hierarchyPotential`. -/
theorem hierarchyPotential_def (α L ω : ℝ) (i : ℕ) (r : ℝ) :
    hierarchyPotential α L ω i r =
      radialOscPotential (L + (i : ℝ)) (stepFreq α ω i) r +
        (i : ℝ) * α * (2 * L + 2 * (i : ℝ) + 1 + ptDelta α ω / α) := rfl

/-- Superpotential identity at hierarchy level `i` (Eq. (2.34)). -/
theorem pdmSuperpotential_stepFreq {α : ℝ} (hα : 0 < α) (L ω : ℝ) (i : ℕ) (r : ℝ) :
    pdmSuperpotential α (L + (i : ℝ)) (stepFreq α ω i) r =
      -(L + (i : ℝ) + 1) * (deformingFn α r / r) +
        α * (L + 2 * (i : ℝ) + 3 / 2 + ptDelta α ω / (2 * α)) * r := by
  rw [pdmSuperpotential_def, ptDelta_stepFreq hα.le]
  field_simp [hα.ne']; ring

/-- **Deformed shape invariance operator identity** (Eq. (2.37)): for every `i : ℕ`,
`A_α^-(L + i, ω^{(i)}) A_α^+(L + i, ω^{(i)}) =
 A_α^+(L + i + 1, ω^{(i+1)}) A_α^-(L + i + 1, ω^{(i+1)}) + ε_{i+1}`. -/
theorem deformedShapeInvariance_hierarchy {α r : ℝ} (hα : 0 < α) (hr : r ≠ 0) (L ω : ℝ)
    (i : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ 2 ψ r) :
    deformedLadderMinus α (L + (i : ℝ)) (stepFreq α ω i)
        (deformedLadderPlus α (L + (i : ℝ)) (stepFreq α ω i) ψ) r =
      deformedLadderPlus α (L + ((i + 1 : ℕ) : ℝ)) (stepFreq α ω (i + 1))
        (deformedLadderMinus α (L + ((i + 1 : ℕ) : ℝ)) (stepFreq α ω (i + 1)) ψ) r +
        stepEnergy α L ω (i + 1) * ψ r := by
  change deformedLadderGenMinus α (pdmSuperpotential α (L + (i : ℝ)) (stepFreq α ω i))
      (deformedLadderGenPlus α (pdmSuperpotential α (L + (i : ℝ)) (stepFreq α ω i)) ψ) r =
    deformedLadderGenPlus α (pdmSuperpotential α (L + ((i + 1 : ℕ) : ℝ)) (stepFreq α ω (i + 1)))
      (deformedLadderGenMinus α
        (pdmSuperpotential α (L + ((i + 1 : ℕ) : ℝ)) (stepFreq α ω (i + 1))) ψ) r +
      stepEnergy α L ω (i + 1) * ψ r
  rw [deformedLadderGen_minus_plus hα (contDiffAt_pdmSuperpotential hr _ _) hψ,
    deformedLadderGen_plus_minus hα (contDiffAt_pdmSuperpotential hr _ _) hψ,
    deriv_pdmSuperpotential hr, deriv_pdmSuperpotential hr,
    ptDelta_stepFreq hα.le, ptDelta_stepFreq hα.le,
    pdmSuperpotential_stepFreq hα L ω i r, pdmSuperpotential_stepFreq hα L ω (i + 1) r,
    stepEnergy_succ, deformingFn_def]
  push_cast
  field_simp [hα.ne', hr]; ring

/-- **Telescoping energy eigenvalue formula** (Eq. (2.38)):
`E_n^{(α)}(L, ω) = ∑_{i=0}^n ε_i` for every `n : ℕ`. -/
theorem pdmEigenvalue_eq_sum_stepEnergies (α L ω : ℝ) (n : ℕ) :
    pdmEigenvalue α L ω n = ∑ i ∈ Finset.range (n + 1), stepEnergy α L ω i := by
  induction n with
  | zero => simp [stepEnergy_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, stepEnergy_succ, pdmEigenvalue_def, pdmEigenvalue_def]
    push_cast; ring

end Papers.arxiv_2512_16510
