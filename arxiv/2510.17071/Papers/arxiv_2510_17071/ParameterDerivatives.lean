module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Sergio A.
   Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn, "Differentiating Through Power Flow
   Solutions for Admittance and Topology Control", arXiv:2510.17071 (v1),
   https://arxiv.org/abs/2510.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17071.Defs
public import Papers.arxiv_2510_17071.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Admittance Parameter Derivatives of Power Injections

Formalization of Appendix A (`\label{apdx:diff-power-to-params}`, Eqs. (35)--(37)) of
Talkington, Turizo, Dorado-Rojas, Gupta, and Molzahn, *Differentiating Through Power Flow
Solutions for Admittance and Topology Control* (`arXiv:2510.17071v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_17071.symRealBranch`: symmetric branch parameter extension to
  `Fin n × Fin n` with zero diagonal.
- `Papers.arxiv_2510_17071.activePowerOfParams`,
  `Papers.arxiv_2510_17071.reactivePowerOfParams`,
  `Papers.arxiv_2510_17071.activePowerOfParams_eq_re_star_injection`,
  `Papers.arxiv_2510_17071.reactivePowerOfParams_eq_neg_im_star_injection`: polar nodal active
  and reactive power injection formulas and exact agreement with `completePowerFlowMatrix` via
  `lemma_special_pf_eqns`.
- `Papers.arxiv_2510_17071.apdx_p_to_gBr_deriv`,
  `Papers.arxiv_2510_17071.apdx_p_to_gBr_pair_deriv`,
  `Papers.arxiv_2510_17071.apdx_p_to_gSh_deriv`,
  `Papers.arxiv_2510_17071.apdx_p_to_bBr_deriv`,
  `Papers.arxiv_2510_17071.apdx_p_to_bBr_pair_deriv`,
  `Papers.arxiv_2510_17071.apdx_p_to_bSh_deriv`,
  `Papers.arxiv_2510_17071.apdx_q_to_gBr_deriv`,
  `Papers.arxiv_2510_17071.apdx_q_to_gBr_pair_deriv`,
  `Papers.arxiv_2510_17071.apdx_q_to_gSh_deriv`,
  `Papers.arxiv_2510_17071.apdx_q_to_bBr_deriv`,
  `Papers.arxiv_2510_17071.apdx_q_to_bBr_pair_deriv`,
  `Papers.arxiv_2510_17071.apdx_q_to_bSh_deriv`: closed-form partial derivatives of active and
  reactive nodal power injections with respect to branch and shunt conductances and susceptances.
- `Papers.arxiv_2510_17071.paramJacobian_complete_eq_apdx`: exact identification of every
  block entry of `paramJacobian` for the complete augmented network with the Appendix A
  closed-form derivative formulas (accounting for the $\mathrm{Im}(\bar{s}_i) = -q_i$ sign
  convention of `reducedKappa` on reactive rows).
- `Papers.arxiv_2510_17071.erratum_apdx_q_to_b_eq_typo`: two-bus and three-bus
  compiled-source erratum witness for the missing equality sign and repeated
  `∂q_i/∂g_{kj} = 0` line in Eqs. (37c)--(37d) of `arXiv:2510.17071v1`.

## Source correspondence

Appendix A (`apdx:diff-power-to-params`, lines 813--865) of
`main_r4.tex` (`arXiv:2510.17071v1`):
- Eq. (35): `paramJacobian_complete_eq_apdx`.
- Eq. (36) (`eq:p-to-w-derivatives`): `apdx_p_to_gBr_deriv`, `apdx_p_to_gBr_pair_deriv`,
  `apdx_p_to_gSh_deriv`, `apdx_p_to_bBr_deriv`, `apdx_p_to_bBr_pair_deriv`, `apdx_p_to_bSh_deriv`.
- Eq. (37) (`eq:q-to-w-derivatives`): `apdx_q_to_gBr_deriv`, `apdx_q_to_gBr_pair_deriv`,
  `apdx_q_to_gSh_deriv`, `apdx_q_to_bBr_deriv`, `apdx_q_to_bBr_pair_deriv`, `apdx_q_to_bSh_deriv`.

## Formalization Notes

In Eqs. (37c)--(37d) (`main_r4.tex`, lines 860--861 of `arXiv:2510.17071v1`), Eq. (37c) omits
the second `=` sign and reads
$\frac{\partial q_i}{\partial b_{ij}} = \frac{\partial q_i}{\partial b_{ji}} - v_i^2 +
\mathds{1}\{j \neq i\} v_i v_j \cos(\delta_{ij})$, which algebraically forces
$0 = -v_i^2 + \mathds{1}\{j \neq i\} v_i v_j \cos(\delta_{ij})$ because $b_{ij} = b_{ji}$, and
Eq. (37d) repeats $\frac{\partial q_i}{\partial g_{kj}} = 0$ in place of
$\frac{\partial q_i}{\partial b_{kj}} = 0$. The witness `erratum_apdx_q_to_b_eq_typo` exhibits a
two-bus network refuting the un-equated subtraction at `v = ![2, 1]`, `δ = ![0, 0]`, while
verifying the corrected formula `apdx_q_to_bBr_deriv` and the disjoint-bus zero derivative for
`∂q_i/∂b_{kj}`.
-/

public section

namespace Papers.arxiv_2510_17071

open Filter Matrix

/-! ### 1. Symmetric Branch Parameters and Polar Power Injections -/

section PolarPowerInjections

/-- Symmetrizes real branch parameters `aBr : ElectricalNetwork.OrderedPair n → ℝ` onto
`Fin n × Fin n` with `0` on the diagonal. -/
def symRealBranch {n : ℕ} (aBr : ElectricalNetwork.OrderedPair n → ℝ) (i j : Fin n) : ℝ :=
  if h : i < j then aBr ⟨(i, j), h⟩
  else if h' : j < i then aBr ⟨(j, i), h'⟩
  else 0

theorem symRealBranch_def {n : ℕ} (aBr : ElectricalNetwork.OrderedPair n → ℝ) :
    symRealBranch aBr = fun i j ↦
      if h : i < j then aBr ⟨(i, j), h⟩
      else if h' : j < i then aBr ⟨(j, i), h'⟩
      else 0 := by rfl

@[simp, grind =]
theorem symRealBranch_apply {n : ℕ} (aBr : ElectricalNetwork.OrderedPair n → ℝ) (i j : Fin n) :
    symRealBranch aBr i j =
      if h : i < j then aBr ⟨(i, j), h⟩
      else if h' : j < i then aBr ⟨(j, i), h'⟩
      else 0 := by rfl

/-- Symmetry of `symRealBranch aBr`. -/
theorem symRealBranch_symm {n : ℕ} (aBr : ElectricalNetwork.OrderedPair n → ℝ) (i j : Fin n) :
    symRealBranch aBr i j = symRealBranch aBr j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp
  · simp [hji, not_lt_of_gt hji]

/-- Diagonal vanishing of `symRealBranch aBr`. -/
theorem symRealBranch_self {n : ℕ} (aBr : ElectricalNetwork.OrderedPair n → ℝ) (i : Fin n) :
    symRealBranch aBr i i = 0 := by
  simp

/-- Equivalence between `symBranchWeight` on complexified weights and `complexWeightOfReal` of
`symRealBranch`. -/
theorem symBranchWeight_complexWeightOfReal {n : ℕ}
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (i j : Fin n) :
    ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j =
      (symRealBranch gBr i j : ℂ) + Complex.I * (symRealBranch bBr i j : ℂ) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, ElectricalNetwork.symBranchWeight_apply, complexWeightOfReal_apply]
  · simp [ElectricalNetwork.symBranchWeight_apply]
  · simp [hji, not_lt_of_gt hji, ElectricalNetwork.symBranchWeight_apply,
      complexWeightOfReal_apply]

/-- Active nodal power injection `p_i(v, δ; g, b)` at bus `i` for a complete `n`-bus network
without phase-shifting transformers. -/
noncomputable def activePowerOfParams (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i ^ 2 * gSh i +
    ∑ j ∈ Finset.univ.erase i,
      (v i ^ 2 * symRealBranch gBr i j -
        v i * v j *
          (symRealBranch gBr i j * Real.cos (δ i - δ j) +
            symRealBranch bBr i j * Real.sin (δ i - δ j)))

theorem activePowerOfParams_def (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh : Fin n → ℝ) :
    activePowerOfParams n v δ gBr bBr gSh = fun i ↦
      v i ^ 2 * gSh i +
        ∑ j ∈ Finset.univ.erase i,
          (v i ^ 2 * symRealBranch gBr i j -
            v i * v j *
              (symRealBranch gBr i j * Real.cos (δ i - δ j) +
                symRealBranch bBr i j * Real.sin (δ i - δ j))) := by rfl

@[simp, grind =]
theorem activePowerOfParams_apply (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh : Fin n → ℝ) (i : Fin n) :
    activePowerOfParams n v δ gBr bBr gSh i =
      v i ^ 2 * gSh i +
        ∑ j ∈ Finset.univ.erase i,
          (v i ^ 2 * symRealBranch gBr i j -
            v i * v j *
              (symRealBranch gBr i j * Real.cos (δ i - δ j) +
                symRealBranch bBr i j * Real.sin (δ i - δ j))) := by rfl

/-- Reactive nodal power injection `q_i(v, δ; g, b)` at bus `i` for a complete `n`-bus network
without phase-shifting transformers. -/
noncomputable def reactivePowerOfParams (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (bSh : Fin n → ℝ) (i : Fin n) : ℝ :=
  -v i ^ 2 * bSh i +
    ∑ j ∈ Finset.univ.erase i,
      (-v i ^ 2 * symRealBranch bBr i j -
        v i * v j *
          (symRealBranch gBr i j * Real.sin (δ i - δ j) -
            symRealBranch bBr i j * Real.cos (δ i - δ j)))

theorem reactivePowerOfParams_def (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (bSh : Fin n → ℝ) :
    reactivePowerOfParams n v δ gBr bBr bSh = fun i ↦
      -v i ^ 2 * bSh i +
        ∑ j ∈ Finset.univ.erase i,
          (-v i ^ 2 * symRealBranch bBr i j -
            v i * v j *
              (symRealBranch gBr i j * Real.sin (δ i - δ j) -
                symRealBranch bBr i j * Real.cos (δ i - δ j))) := by rfl

@[simp, grind =]
theorem reactivePowerOfParams_apply (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (bSh : Fin n → ℝ) (i : Fin n) :
    reactivePowerOfParams n v δ gBr bBr bSh i =
      -v i ^ 2 * bSh i +
        ∑ j ∈ Finset.univ.erase i,
          (-v i ^ 2 * symRealBranch bBr i j -
            v i * v j *
              (symRealBranch gBr i j * Real.sin (δ i - δ j) -
                symRealBranch bBr i j * Real.cos (δ i - δ j))) := by rfl

private lemma star_polar_mul_polar (v_i v_j δ_i δ_j : ℝ) :
    star ((v_i : ℂ) * Complex.exp (Complex.I * δ_i)) *
        ((v_j : ℂ) * Complex.exp (Complex.I * δ_j)) =
      (v_i * v_j : ℂ) * Complex.exp (Complex.I * (-(δ_i - δ_j) : ℝ)) := by
  have hconj : star (Complex.exp (Complex.I * δ_i)) = Complex.exp (Complex.I * (-δ_i : ℝ)) := by
    change (starRingEnd ℂ) (Complex.exp (Complex.I * δ_i)) = _
    rw [← Complex.exp_conj]
    simp [mul_comm]
  have hexp : Complex.exp (Complex.I * (-δ_i : ℝ)) * Complex.exp (Complex.I * δ_j) =
      Complex.exp (Complex.I * (-(δ_i - δ_j) : ℝ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hconj,
    mul_mul_mul_comm, hexp]

private lemma star_polar_mul_self (v_i δ_i : ℝ) :
    star ((v_i : ℂ) * Complex.exp (Complex.I * δ_i)) *
        ((v_i : ℂ) * Complex.exp (Complex.I * δ_i)) =
      (v_i ^ 2 : ℂ) := by
  rw [star_polar_mul_polar]
  simp [sq]

private lemma exp_I_neg_re (θ : ℝ) :
    (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))).re = Real.cos θ := by
  have h : Complex.I * ((-θ : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma exp_I_neg_im (θ : ℝ) :
    (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))).im = -Real.sin θ := by
  have h : Complex.I * ((-θ : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma polar_powerFlow_mulVec_apply (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh bSh : Fin n → ℝ) (i : Fin n) :
    (ElectricalNetwork.powerFlowMatrix (completeAugmentedIncidenceFin n)
        (ElectricalNetwork.polarVoltage v δ) *ᵥ
      completeAdmittanceWeight n (complexWeightOfReal gBr bBr)
        (complexWeightOfReal gSh bSh)) i =
      (v i ^ 2 : ℂ) * complexWeightOfReal gSh bSh i +
        ∑ j ∈ Finset.univ.erase i,
          ((v i ^ 2 : ℂ) -
            (v i * v j : ℂ) * Complex.exp (Complex.I * (-(δ i - δ j) : ℝ))) *
          ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j := by
  let x := ElectricalNetwork.polarVoltage v δ
  let w := completeAdmittanceWeight n (complexWeightOfReal gBr bBr)
    (complexWeightOfReal gSh bSh)
  let Y := ElectricalNetwork.admittanceMatrix (completeAugmentedIncidenceFin n) w
  have hpf := congrFun (lemma_special_pf_eqns n x w) i
  rw [Function.comp_apply, ElectricalNetwork.star_busPowerInjection_apply,
    completePowerFlowMatrix_def] at hpf
  rw [← hpf]
  have hY : Y = ElectricalNetwork.admittanceMatrix (ElectricalNetwork.completeAugmentedIncidence n)
      (Sum.elim (complexWeightOfReal gBr bBr) (complexWeightOfReal gSh bSh)) :=
    admittanceMatrix_completeAdmittanceWeight n
      (complexWeightOfReal gBr bBr) (complexWeightOfReal gSh bSh)
  change star (x i) * (Y *ᵥ x) i = _
  rw [hY, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ElectricalNetwork.admittanceMatrix_complete_apply_self]
  have hxx : star (x i) * x i = (v i ^ 2 : ℂ) := by
    simpa [x, ElectricalNetwork.polarVoltage_apply] using star_polar_mul_self (v i) (δ i)
  have hself :
      star (x i) *
          ((complexWeightOfReal gSh bSh i +
            ∑ j ∈ Finset.univ.erase i,
              ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j) *
            x i) =
        (v i ^ 2 : ℂ) * complexWeightOfReal gSh bSh i +
          ∑ j ∈ Finset.univ.erase i,
            (v i ^ 2 : ℂ) *
              ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j := by
    calc
      star (x i) *
          ((complexWeightOfReal gSh bSh i +
            ∑ j ∈ Finset.univ.erase i,
              ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j) *
            x i)
        = (star (x i) * x i) *
            (complexWeightOfReal gSh bSh i +
              ∑ j ∈ Finset.univ.erase i,
                ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j) := by ring
      _ = (v i ^ 2 : ℂ) * complexWeightOfReal gSh bSh i +
            ∑ j ∈ Finset.univ.erase i,
              (v i ^ 2 : ℂ) *
                ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j := by
          rw [hxx, mul_add, Finset.mul_sum]
  rw [hself, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [ElectricalNetwork.admittanceMatrix_complete_apply_ne _ _ hji]
  have hxy : star (x i) * x j =
      (v i * v j : ℂ) * Complex.exp (Complex.I * (-(δ i - δ j) : ℝ)) := by
    simpa [x, ElectricalNetwork.polarVoltage_apply] using
      star_polar_mul_polar (v i) (v j) (δ i) (δ j)
  calc
    (v i ^ 2 : ℂ) * ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j +
        star (x i) *
          (-ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j * x j)
      = ((v i ^ 2 : ℂ) - star (x i) * x j) *
          ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j := by ring
    _ = ((v i ^ 2 : ℂ) -
          (v i * v j : ℂ) * Complex.exp (Complex.I * (-(δ i - δ j) : ℝ))) *
          ElectricalNetwork.symBranchWeight (complexWeightOfReal gBr bBr) i j := by rw [hxy]

/-- The real part of the `completePowerFlowMatrix *ᵥ completeAdmittanceWeight` entry at bus `i`
equals `activePowerOfParams n v δ gBr bBr gSh i`. -/
theorem activePowerOfParams_eq_re_star_injection (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh bSh : Fin n → ℝ) (i : Fin n) :
    activePowerOfParams n v δ gBr bBr gSh i =
      ((ElectricalNetwork.powerFlowMatrix (completeAugmentedIncidenceFin n)
          (ElectricalNetwork.polarVoltage v δ) *ᵥ
        completeAdmittanceWeight n (complexWeightOfReal gBr bBr)
          (complexWeightOfReal gSh bSh)) i).re := by
  rw [polar_powerFlow_mulVec_apply, Complex.add_re, Complex.re_sum, activePowerOfParams_apply]
  have hsh :
      ((v i ^ 2 : ℂ) * complexWeightOfReal gSh bSh i).re = v i ^ 2 * gSh i := by
    simp only [complexWeightOfReal_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, ← Complex.ofReal_pow]
    ring
  rw [hsh]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symBranchWeight_complexWeightOfReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, exp_I_neg_re, exp_I_neg_im]
  ring

/-- The negated imaginary part of the `completePowerFlowMatrix *ᵥ completeAdmittanceWeight` entry
at bus `i` equals `reactivePowerOfParams n v δ gBr bBr bSh i`. -/
theorem reactivePowerOfParams_eq_neg_im_star_injection (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh bSh : Fin n → ℝ) (i : Fin n) :
    reactivePowerOfParams n v δ gBr bBr bSh i =
      -((ElectricalNetwork.powerFlowMatrix (completeAugmentedIncidenceFin n)
          (ElectricalNetwork.polarVoltage v δ) *ᵥ
        completeAdmittanceWeight n (complexWeightOfReal gBr bBr)
          (complexWeightOfReal gSh bSh)) i).im := by
  rw [polar_powerFlow_mulVec_apply, Complex.add_im, neg_add, Complex.im_sum,
    ← Finset.sum_neg_distrib, reactivePowerOfParams_apply]
  have hsh :
      -((v i ^ 2 : ℂ) * complexWeightOfReal gSh bSh i).im = -v i ^ 2 * bSh i := by
    simp only [complexWeightOfReal_apply, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, ← Complex.ofReal_pow]
    ring
  rw [hsh]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symBranchWeight_complexWeightOfReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, exp_I_neg_re, exp_I_neg_im]
  ring

end PolarPowerInjections

/-! ### 2. Closed-Form Partial Derivatives (Appendix A, Eqs. (36)--(37)) -/

section ClosedFormPartialDerivatives

private lemma symRealBranch_update_self {n : ℕ} (aBr : ElectricalNetwork.OrderedPair n → ℝ)
    (e : ElectricalNetwork.OrderedPair n) (t : ℝ) (i j : Fin n) :
    symRealBranch (Function.update aBr e t) i j =
      if (i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1) then t
      else symRealBranch aBr i j := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  change a < b at hab
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [symRealBranch_apply, hij, ↓reduceDIte]
    by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact absurd (lt_trans hij hab) (lt_irrefl _)
    · simp only [h1, ↓reduceIte]
      refine Function.update_of_ne (fun heq ↦ h1 (Or.inl ?_)) t aBr
      exact Prod.ext_iff.mp (Subtype.ext_iff.mp heq)
  · have hnot : ¬((i = a ∧ i = b) ∨ (i = b ∧ i = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact absurd hab (lt_irrefl _)
    simp [hnot]
  · simp only [symRealBranch_apply, not_lt_of_gt hji, hji, ↓reduceDIte]
    by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (lt_trans hji hab) (lt_irrefl _)
      · simp
    · simp only [h1, ↓reduceIte]
      refine Function.update_of_ne (fun heq ↦ h1 (Or.inr ?_)) t aBr
      have hpair := Prod.ext_iff.mp (Subtype.ext_iff.mp heq)
      exact ⟨hpair.2, hpair.1⟩

private lemma symRealBranch_update_incident {n : ℕ} (aBr : ElectricalNetwork.OrderedPair n → ℝ)
    (e : ElectricalNetwork.OrderedPair n) {i j : Fin n} (hi : i = e.1.1 ∨ i = e.1.2) (t : ℝ) :
    symRealBranch (Function.update aBr e t) i j =
      if j = (if i = e.1.1 then e.1.2 else e.1.1) then t else symRealBranch aBr i j := by
  have hene : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  rw [symRealBranch_update_self]
  rcases hi with rfl | rfl
  · simp [hene]
  · simp [hene.symm]

private lemma symRealBranch_update_not_incident {n : ℕ}
    (aBr : ElectricalNetwork.OrderedPair n → ℝ) (e : ElectricalNetwork.OrderedPair n)
    {i j : Fin n} (hi : ¬(i = e.1.1 ∨ i = e.1.2)) (t : ℝ) :
    symRealBranch (Function.update aBr e t) i j = symRealBranch aBr i j := by
  rw [symRealBranch_update_self]
  have hnot : ¬((i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hi (by simp [h])
  simp [hnot]

private lemma sum_erase_symRealBranch_update {n : ℕ}
    (aBr : ElectricalNetwork.OrderedPair n → ℝ) (e : ElectricalNetwork.OrderedPair n)
    (i : Fin n) (c d : Fin n → ℝ) :
    ∃ constTerm : ℝ, ∀ t : ℝ,
      ∑ j ∈ Finset.univ.erase i, (c j * symRealBranch (Function.update aBr e t) i j + d j) =
        constTerm +
          (if i = e.1.1 ∨ i = e.1.2 then c (if i = e.1.1 then e.1.2 else e.1.1) else 0) * t := by
  have hene : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  by_cases hi : i = e.1.1 ∨ i = e.1.2
  · let other : Fin n := if i = e.1.1 then e.1.2 else e.1.1
    have hne_other : other ≠ i := by
      dsimp only [other]
      rcases hi with rfl | rfl
      · simp [hene.symm]
      · simp [hene.symm, hene]
    have hmem : other ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hne_other, Finset.mem_univ _⟩
    refine ⟨d other + ∑ j ∈ (Finset.univ.erase i).erase other,
      (c j * symRealBranch aBr i j + d j), fun t ↦ ?_⟩
    simp only [hi, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest :
        ∑ j ∈ (Finset.univ.erase i).erase other,
          (c j * symRealBranch (Function.update aBr e t) i j + d j) =
        ∑ j ∈ (Finset.univ.erase i).erase other,
          (c j * symRealBranch aBr i j + d j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ (if i = e.1.1 then e.1.2 else e.1.1) := (Finset.mem_erase.mp hj).1
      rw [symRealBranch_update_incident aBr e hi t, ite_eq_right_iff.mpr (fun h ↦ absurd h hjne)]
    rw [hrest, symRealBranch_update_incident aBr e hi t]
    change c other * (if other = other then t else symRealBranch aBr i other) + d other + _ = _
    simp only [↓reduceIte]
    ring
  · refine ⟨∑ j ∈ Finset.univ.erase i, (c j * symRealBranch aBr i j + d j), fun t ↦ ?_⟩
    simp only [hi, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [symRealBranch_update_not_incident aBr e hi t]

private lemma deriv_linear_const {c a : ℝ} (f : ℝ → ℝ) (hf : ∃ d : ℝ, ∀ t, f t = d + c * t) :
    deriv f a = c := by
  obtain ⟨d, hfd⟩ := hf
  have hfun : f = fun t ↦ d + c * t := funext hfd
  rw [hfun]
  have hd : HasDerivAt (fun t ↦ d + c * t) (0 + c * 1) a :=
    (hasDerivAt_const a d).add ((hasDerivAt_id a).const_mul c)
  simp only [zero_add, mul_one] at hd
  exact hd.deriv

/-- Eq. (36a)--(36b): partial derivative of active power `p_i` with respect to branch conductance
`g_{e}`. -/
theorem apdx_p_to_gBr_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh : Fin n → ℝ)
    (e : ElectricalNetwork.OrderedPair n) (i : Fin n) :
    deriv (fun t ↦ activePowerOfParams n v δ (Function.update gBr e t) bBr gSh i) (gBr e) =
      if i = e.1.1 ∨ i = e.1.2 then
        v i ^ 2 -
          v i * v (if i = e.1.1 then e.1.2 else e.1.1) *
            Real.cos (δ i - δ (if i = e.1.1 then e.1.2 else e.1.1))
      else 0 := by
  refine deriv_linear_const _ ?_
  obtain ⟨constTerm, hsum⟩ := sum_erase_symRealBranch_update gBr e i
    (fun j ↦ v i ^ 2 - v i * v j * Real.cos (δ i - δ j))
    (fun j ↦ -v i * v j * symRealBranch bBr i j * Real.sin (δ i - δ j))
  refine ⟨v i ^ 2 * gSh i + constTerm, fun t ↦ ?_⟩
  rw [activePowerOfParams_apply, add_assoc, ← hsum t]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetric pair formulation of Eq. (36a)--(36b) for `k < l`, matching
`v_i^2 - 𝟙{j ≠ i} v_i v_j cos(δ_{ij})` when `i ∈ {k, l}` and `0` when `k ≠ i ∧ l ≠ i`. -/
theorem apdx_p_to_gBr_pair_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh : Fin n → ℝ)
    {k l : Fin n} (hkl : k < l) (i : Fin n) :
    let e : ElectricalNetwork.OrderedPair n := ⟨(k, l), hkl⟩
    deriv (fun t ↦ activePowerOfParams n v δ (Function.update gBr e t) bBr gSh i) (gBr e) =
      if i = k then v i ^ 2 - (if l ≠ i then 1 else 0) * v i * v l * Real.cos (δ i - δ l)
      else if i = l then v i ^ 2 - (if k ≠ i then 1 else 0) * v i * v k * Real.cos (δ i - δ k)
      else 0 := by
  intro e
  rw [apdx_p_to_gBr_deriv]
  have hne : k ≠ l := ne_of_lt hkl
  by_cases hik : i = k
  · subst hik; simp [e, hne.symm]
  · by_cases hil : i = l
    · subst hil; simp [e, hik, hne]
    · simp [e, hik, hil]

/-- Eq. (36a) on nodal shunt conductance `g_k`: `∂p_i/∂g_k = 𝟙{i = k} v_i^2`. -/
theorem apdx_p_to_gSh_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh : Fin n → ℝ)
    (k i : Fin n) :
    deriv (fun t ↦ activePowerOfParams n v δ gBr bBr (Function.update gSh k t) i) (gSh k) =
      if i = k then v i ^ 2 else 0 := by
  refine deriv_linear_const _ ?_
  by_cases hik : i = k
  · subst hik
    refine ⟨activePowerOfParams n v δ gBr bBr gSh i - v i ^ 2 * gSh i, fun t ↦ ?_⟩
    simp only [activePowerOfParams_apply, Function.update_self, ↓reduceIte]
    ring
  · refine ⟨activePowerOfParams n v δ gBr bBr gSh i, fun t ↦ ?_⟩
    simp only [activePowerOfParams_apply, hik, ↓reduceIte, zero_mul, add_zero]
    rw [Function.update_of_ne hik]

/-- Eq. (36c)--(36d): partial derivative of active power `p_i` with respect to branch susceptance
`b_{e}`. -/
theorem apdx_p_to_bBr_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh : Fin n → ℝ)
    (e : ElectricalNetwork.OrderedPair n) (i : Fin n) :
    deriv (fun t ↦ activePowerOfParams n v δ gBr (Function.update bBr e t) gSh i) (bBr e) =
      if i = e.1.1 ∨ i = e.1.2 then
        -v i * v (if i = e.1.1 then e.1.2 else e.1.1) *
          Real.sin (δ i - δ (if i = e.1.1 then e.1.2 else e.1.1))
      else 0 := by
  refine deriv_linear_const _ ?_
  obtain ⟨constTerm, hsum⟩ := sum_erase_symRealBranch_update bBr e i
    (fun j ↦ -v i * v j * Real.sin (δ i - δ j))
    (fun j ↦ v i ^ 2 * symRealBranch gBr i j - v i * v j * symRealBranch gBr i j *
      Real.cos (δ i - δ j))
  refine ⟨v i ^ 2 * gSh i + constTerm, fun t ↦ ?_⟩
  rw [activePowerOfParams_apply, add_assoc, ← hsum t]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetric pair formulation of Eq. (36c)--(36d) for `k < l`. -/
theorem apdx_p_to_bBr_pair_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh : Fin n → ℝ)
    {k l : Fin n} (hkl : k < l) (i : Fin n) :
    let e : ElectricalNetwork.OrderedPair n := ⟨(k, l), hkl⟩
    deriv (fun t ↦ activePowerOfParams n v δ gBr (Function.update bBr e t) gSh i) (bBr e) =
      if i = k then -(if l ≠ i then 1 else 0) * v i * v l * Real.sin (δ i - δ l)
      else if i = l then -(if k ≠ i then 1 else 0) * v i * v k * Real.sin (δ i - δ k)
      else 0 := by
  intro e
  rw [apdx_p_to_bBr_deriv]
  have hne : k ≠ l := ne_of_lt hkl
  by_cases hik : i = k
  · subst hik; simp [e, hne.symm]
  · by_cases hil : i = l
    · subst hil; simp [e, hik, hne]
    · simp [e, hik, hil]

/-- Eq. (36c) on nodal shunt susceptance `b_k`: active power `p_i` is independent of `b_k`, so
its derivative is `0` (matching `-𝟙{k ≠ i} v_i v_k sin(δ_{ii}) = 0`). -/
theorem apdx_p_to_bSh_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh bSh : Fin n → ℝ)
    (k i : Fin n) :
    deriv (fun _ : ℝ ↦ activePowerOfParams n v δ gBr bBr gSh i) (bSh k) = 0 := by
  simp

/-- Eq. (37a)--(37b): partial derivative of reactive power `q_i` with respect to branch conductance
`g_{e}`. -/
theorem apdx_q_to_gBr_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (bSh : Fin n → ℝ)
    (e : ElectricalNetwork.OrderedPair n) (i : Fin n) :
    deriv (fun t ↦ reactivePowerOfParams n v δ (Function.update gBr e t) bBr bSh i) (gBr e) =
      if i = e.1.1 ∨ i = e.1.2 then
        -v i * v (if i = e.1.1 then e.1.2 else e.1.1) *
          Real.sin (δ i - δ (if i = e.1.1 then e.1.2 else e.1.1))
      else 0 := by
  refine deriv_linear_const _ ?_
  obtain ⟨constTerm, hsum⟩ := sum_erase_symRealBranch_update gBr e i
    (fun j ↦ -v i * v j * Real.sin (δ i - δ j))
    (fun j ↦ -v i ^ 2 * symRealBranch bBr i j + v i * v j * symRealBranch bBr i j *
      Real.cos (δ i - δ j))
  refine ⟨-v i ^ 2 * bSh i + constTerm, fun t ↦ ?_⟩
  rw [reactivePowerOfParams_apply, add_assoc, ← hsum t]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetric pair formulation of Eq. (37a)--(37b) for `k < l`. -/
theorem apdx_q_to_gBr_pair_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (bSh : Fin n → ℝ)
    {k l : Fin n} (hkl : k < l) (i : Fin n) :
    let e : ElectricalNetwork.OrderedPair n := ⟨(k, l), hkl⟩
    deriv (fun t ↦ reactivePowerOfParams n v δ (Function.update gBr e t) bBr bSh i) (gBr e) =
      if i = k then -(if l ≠ i then 1 else 0) * v i * v l * Real.sin (δ i - δ l)
      else if i = l then -(if k ≠ i then 1 else 0) * v i * v k * Real.sin (δ i - δ k)
      else 0 := by
  intro e
  rw [apdx_q_to_gBr_deriv]
  have hne : k ≠ l := ne_of_lt hkl
  by_cases hik : i = k
  · subst hik; simp [e, hne.symm]
  · by_cases hil : i = l
    · subst hil; simp [e, hik, hne]
    · simp [e, hik, hil]

/-- Eq. (37a) on nodal shunt conductance `g_k`: reactive power `q_i` is independent of `g_k`, so
its derivative is `0` (matching `-𝟙{k ≠ i} v_i v_k sin(δ_{ii}) = 0`). -/
theorem apdx_q_to_gSh_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (gSh bSh : Fin n → ℝ)
    (k i : Fin n) :
    deriv (fun _ : ℝ ↦ reactivePowerOfParams n v δ gBr bBr bSh i) (gSh k) = 0 := by
  simp

/-- Corrected Eq. (37c)--(37d): partial derivative of reactive power `q_i` with respect to branch
susceptance `b_{e}`. -/
theorem apdx_q_to_bBr_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (bSh : Fin n → ℝ)
    (e : ElectricalNetwork.OrderedPair n) (i : Fin n) :
    deriv (fun t ↦ reactivePowerOfParams n v δ gBr (Function.update bBr e t) bSh i) (bBr e) =
      if i = e.1.1 ∨ i = e.1.2 then
        -v i ^ 2 +
          v i * v (if i = e.1.1 then e.1.2 else e.1.1) *
            Real.cos (δ i - δ (if i = e.1.1 then e.1.2 else e.1.1))
      else 0 := by
  refine deriv_linear_const _ ?_
  obtain ⟨constTerm, hsum⟩ := sum_erase_symRealBranch_update bBr e i
    (fun j ↦ -v i ^ 2 + v i * v j * Real.cos (δ i - δ j))
    (fun j ↦ -v i * v j * symRealBranch gBr i j * Real.sin (δ i - δ j))
  refine ⟨-v i ^ 2 * bSh i + constTerm, fun t ↦ ?_⟩
  rw [reactivePowerOfParams_apply, add_assoc, ← hsum t]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetric pair formulation of corrected Eq. (37c)--(37d) for `k < l`, matching
`-v_i^2 + 𝟙{j ≠ i} v_i v_j cos(δ_{ij})` when `i ∈ {k, l}` and `0` when `k ≠ i ∧ l ≠ i`. -/
theorem apdx_q_to_bBr_pair_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (bSh : Fin n → ℝ)
    {k l : Fin n} (hkl : k < l) (i : Fin n) :
    let e : ElectricalNetwork.OrderedPair n := ⟨(k, l), hkl⟩
    deriv (fun t ↦ reactivePowerOfParams n v δ gBr (Function.update bBr e t) bSh i) (bBr e) =
      if i = k then -v i ^ 2 + (if l ≠ i then 1 else 0) * v i * v l * Real.cos (δ i - δ l)
      else if i = l then -v i ^ 2 + (if k ≠ i then 1 else 0) * v i * v k * Real.cos (δ i - δ k)
      else 0 := by
  intro e
  rw [apdx_q_to_bBr_deriv]
  have hne : k ≠ l := ne_of_lt hkl
  by_cases hik : i = k
  · subst hik; simp [e, hne.symm]
  · by_cases hil : i = l
    · subst hil; simp [e, hik, hne]
    · simp [e, hik, hil]

/-- Eq. (37c) on nodal shunt susceptance `b_k`: `∂q_i/∂b_k = -𝟙{i = k} v_i^2`. -/
theorem apdx_q_to_bSh_deriv (n : ℕ) (v δ : Fin n → ℝ)
    (gBr bBr : ElectricalNetwork.OrderedPair n → ℝ) (bSh : Fin n → ℝ)
    (k i : Fin n) :
    deriv (fun t ↦ reactivePowerOfParams n v δ gBr bBr (Function.update bSh k t) i) (bSh k) =
      if i = k then -v i ^ 2 else 0 := by
  refine deriv_linear_const _ ?_
  by_cases hik : i = k
  · subst hik
    refine ⟨reactivePowerOfParams n v δ gBr bBr bSh i - (-v i ^ 2) * bSh i, fun t ↦ ?_⟩
    simp only [reactivePowerOfParams_apply, Function.update_self, ↓reduceIte]
    ring
  · refine ⟨reactivePowerOfParams n v δ gBr bBr bSh i, fun t ↦ ?_⟩
    simp only [reactivePowerOfParams_apply, hik, ↓reduceIte, zero_mul, add_zero]
    rw [Function.update_of_ne hik]

end ClosedFormPartialDerivatives

/-! ### 3. Link to `paramJacobian` (Appendix A, Eq. (35)) -/

section ParamJacobianLink

private lemma differentiableAt_reducedKappaProd {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (q₀ : (R ⊕ R → ℝ) × (Fin ((n - 1) + bp.pSet.card) → ℝ)) :
    DifferentiableAt ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec) q₀ := by
  let Q := (R ⊕ R → ℝ) × (Fin ((n - 1) + bp.pSet.card) → ℝ)
  have hcoordS : ∀ c : Fin ((n - 1) + bp.pSet.card),
      DifferentiableAt ℝ (fun q : Q ↦ q.2 c) q₀ := fun c ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) c).comp
      (ContinuousLinearMap.snd ℝ (R ⊕ R → ℝ) (Fin ((n - 1) + bp.pSet.card) → ℝ))).differentiableAt
  have hcoordP : ∀ c : R ⊕ R, DifferentiableAt ℝ (fun q : Q ↦ q.1 c) q₀ := fun c ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) c).comp
      (ContinuousLinearMap.fst ℝ (R ⊕ R → ℝ) (Fin ((n - 1) + bp.pSet.card) → ℝ))).differentiableAt
  have hv : ∀ i : Fin n, DifferentiableAt ℝ
      (fun q : Q ↦ assembleVoltageMag bp (unpackMagState bp q.2) vV i) q₀ := by
    intro i
    by_cases hi : i ∈ bp.pSet
    · simp only [assembleVoltageMag_apply_mem_pSet bp _ vV hi, unpackMagState_apply]
      exact hcoordS _
    · have hv_mem : i ∈ bp.vSet :=
        (Finset.mem_union.mp (bp.union_univ ▸ Finset.mem_univ i)).resolve_right hi
      simp only [assembleVoltageMag_apply_mem_vSet bp _ vV hv_mem]
      exact differentiableAt_const _
  have hδ : ∀ i : Fin n, DifferentiableAt ℝ
      (fun q : Q ↦ assembleAngle bp δSlack (unpackAngleState bp q.2) i) q₀ := by
    intro i
    by_cases hi : i = bp.slack
    · subst hi
      simp only [assembleAngle_slack]
      exact differentiableAt_const _
    · simp only [assembleAngle_of_ne bp δSlack _ hi, unpackAngleState_apply]
      exact hcoordS _
  have hx : ∀ i : Fin n, DifferentiableAt ℝ
      (fun q : Q ↦ ElectricalNetwork.polarVoltage
        (assembleVoltageMag bp (unpackMagState bp q.2) vV)
        (assembleAngle bp δSlack (unpackAngleState bp q.2)) i) q₀ := by
    intro i
    simp only [ElectricalNetwork.polarVoltage_apply]
    have hvC : DifferentiableAt ℝ
        (fun q : Q ↦ (assembleVoltageMag bp (unpackMagState bp q.2) vV i : ℂ)) q₀ :=
      Complex.ofRealCLM.differentiableAt.comp q₀ (hv i)
    have hδC : DifferentiableAt ℝ
        (fun q : Q ↦ Complex.I * (assembleAngle bp δSlack (unpackAngleState bp q.2) i : ℂ)) q₀ :=
      (Complex.ofRealCLM.differentiableAt.comp q₀ (hδ i)).const_mul Complex.I
    have hexp : DifferentiableAt ℝ (Complex.exp : ℂ → ℂ)
        (Complex.I * (assembleAngle bp δSlack (unpackAngleState bp q₀.2) i : ℂ)) :=
      Complex.differentiableAt_exp (𝕜 := ℝ)
    exact hvC.mul (hexp.comp q₀ hδC)
  have hstar : ∀ i : Fin n, DifferentiableAt ℝ
      (fun q : Q ↦ star (ElectricalNetwork.polarVoltage
        (assembleVoltageMag bp (unpackMagState bp q.2) vV)
        (assembleAngle bp δSlack (unpackAngleState bp q.2)) i)) q₀ := fun i ↦
    Complex.conjCLE.differentiableAt.comp q₀ (hx i)
  have hs : ∀ i : Fin n, DifferentiableAt ℝ
      (fun q : Q ↦ (ElectricalNetwork.powerFlowMatrix A
        (ElectricalNetwork.polarVoltage
          (assembleVoltageMag bp (unpackMagState bp q.2) vV)
          (assembleAngle bp δSlack (unpackAngleState bp q.2))) *ᵥ
        complexWeightOfReal (fun r ↦ q.1 (Sum.inl r)) (fun r ↦ q.1 (Sum.inr r))) i) q₀ := by
    intro i
    simp only [Matrix.mulVec, dotProduct, ElectricalNetwork.powerFlowMatrix_apply,
      complexWeightOfReal_apply]
    refine DifferentiableAt.fun_sum fun r _ ↦ ?_
    have hAx : DifferentiableAt ℝ
        (fun q : Q ↦ (A *ᵥ ElectricalNetwork.polarVoltage
          (assembleVoltageMag bp (unpackMagState bp q.2) vV)
          (assembleAngle bp δSlack (unpackAngleState bp q.2))) r) q₀ := by
      simp only [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun j _ ↦ (hx j).const_mul (A r j)
    have hF : DifferentiableAt ℝ
        (fun q : Q ↦ star (ElectricalNetwork.polarVoltage
          (assembleVoltageMag bp (unpackMagState bp q.2) vV)
          (assembleAngle bp δSlack (unpackAngleState bp q.2)) i) *
          star (A r i) *
          (A *ᵥ ElectricalNetwork.polarVoltage
            (assembleVoltageMag bp (unpackMagState bp q.2) vV)
            (assembleAngle bp δSlack (unpackAngleState bp q.2))) r) q₀ :=
      ((hstar i).mul_const (star (A r i))).mul hAx
    have hw : DifferentiableAt ℝ
        (fun q : Q ↦ (q.1 (Sum.inl r) : ℂ) + Complex.I * (q.1 (Sum.inr r) : ℂ)) q₀ :=
      (Complex.ofRealCLM.differentiableAt.comp q₀ (hcoordP (Sum.inl r))).add
        ((Complex.ofRealCLM.differentiableAt.comp q₀ (hcoordP (Sum.inr r))).const_mul Complex.I)
    exact hF.mul hw
  rw [differentiableAt_pi]
  intro k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · have hfun :
        (fun q : Q ↦ reducedKappaProd A bp vV δSlack pSpec qSpec q (finSumFinEquiv (Sum.inl i))) =
        fun q : Q ↦ ((ElectricalNetwork.powerFlowMatrix A
          (ElectricalNetwork.polarVoltage
            (assembleVoltageMag bp (unpackMagState bp q.2) vV)
            (assembleAngle bp δSlack (unpackAngleState bp q.2))) *ᵥ
          complexWeightOfReal (fun r ↦ q.1 (Sum.inl r)) (fun r ↦ q.1 (Sum.inr r)))
            (bp.nonSlackOrder i).1).re - pSpec i := by
      ext q
      rw [reducedKappaProd_apply, reducedKappa_apply_inl]
    rw [hfun]
    exact (Complex.reCLM.differentiableAt.comp q₀ (hs (bp.nonSlackOrder i).1)).sub_const
      (pSpec i)
  · have hfun :
        (fun q : Q ↦ reducedKappaProd A bp vV δSlack pSpec qSpec q (finSumFinEquiv (Sum.inr j))) =
        fun q : Q ↦ ((ElectricalNetwork.powerFlowMatrix A
          (ElectricalNetwork.polarVoltage
            (assembleVoltageMag bp (unpackMagState bp q.2) vV)
            (assembleAngle bp δSlack (unpackAngleState bp q.2))) *ᵥ
          complexWeightOfReal (fun r ↦ q.1 (Sum.inl r)) (fun r ↦ q.1 (Sum.inr r)))
            (bp.pOrder j).1).im + qSpec j := by
      ext q
      rw [reducedKappaProd_apply, reducedKappa_apply_inr]
    rw [hfun]
    exact (Complex.imCLM.differentiableAt.comp q₀ (hs (bp.pOrder j).1)).add_const (qSpec j)

private lemma paramJacobian_eq_deriv_add_single {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ)
    (r : Fin ((n - 1) + bp.pSet.card)) (c : R ⊕ R) :
    paramJacobian A bp vV δSlack pSpec qSpec vP δRed g b r c =
      deriv (fun t : ℝ ↦
        reducedKappaProd A bp vV δSlack pSpec qSpec
          (Sum.elim g b + t • (Pi.single c (1 : ℝ) : R ⊕ R → ℝ),
            packReducedState bp δRed vP) r) 0 := by
  rw [paramJacobian_apply]
  have hDiff := differentiableAt_reducedKappaProd A bp vV δSlack pSpec qSpec
    (Sum.elim g b, packReducedState bp δRed vP)
  have hF : HasFDerivAt
      (fun q : (R ⊕ R → ℝ) × (Fin ((n - 1) + bp.pSet.card) → ℝ) ↦
        reducedKappaProd A bp vV δSlack pSpec qSpec q r)
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin ((n - 1) + bp.pSet.card) ↦ ℝ) r).comp
        (fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
          (Sum.elim g b, packReducedState bp δRed vP)))
      (Sum.elim g b, packReducedState bp δRed vP) :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin ((n - 1) + bp.pSet.card) ↦ ℝ) r).hasFDerivAt.comp _
      hDiff.hasFDerivAt
  have hcurve : HasDerivAt
      (fun t : ℝ ↦
        (Sum.elim g b + t • (Pi.single c (1 : ℝ) : R ⊕ R → ℝ),
          packReducedState bp δRed vP))
      ((Pi.single c (1 : ℝ) : R ⊕ R → ℝ), 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const 0 _)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single c (1 : ℝ) : R ⊕ R → ℝ)).const_add (Sum.elim g b)
  have h0 :
      (Sum.elim g b + (0 : ℝ) • (Pi.single c (1 : ℝ) : R ⊕ R → ℝ),
        packReducedState bp δRed vP) =
      (Sum.elim g b, packReducedState bp δRed vP) := by simp
  have hcomp : HasDerivAt
      (fun t : ℝ ↦
        reducedKappaProd A bp vV δSlack pSpec qSpec
          (Sum.elim g b + t • (Pi.single c (1 : ℝ) : R ⊕ R → ℝ),
            packReducedState bp δRed vP) r)
      (((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin ((n - 1) + bp.pSet.card) ↦ ℝ) r).comp
        (fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
          (Sum.elim g b, packReducedState bp δRed vP)))
          ((Pi.single c (1 : ℝ) : R ⊕ R → ℝ), 0)) 0 :=
    hF.comp_hasDerivAt_of_eq 0 hcurve h0.symm
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using hcomp.deriv.symm

private lemma complexWeightOfReal_complete_eq {n : ℕ}
    (p : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) → ℝ) :
    let gBr : ElectricalNetwork.OrderedPair n → ℝ :=
      fun e ↦ p (Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e)))
    let gSh : Fin n → ℝ :=
      fun k ↦ p (Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k)))
    let bBr : ElectricalNetwork.OrderedPair n → ℝ :=
      fun e ↦ p (Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e)))
    let bSh : Fin n → ℝ :=
      fun k ↦ p (Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k)))
    complexWeightOfReal (fun r ↦ p (Sum.inl r)) (fun r ↦ p (Sum.inr r)) =
      completeAdmittanceWeight n (complexWeightOfReal gBr bBr)
        (complexWeightOfReal gSh bSh) := by
  ext r
  rw [complexWeightOfReal_apply, completeAdmittanceWeight_apply]
  rcases h : (ElectricalNetwork.orderedPairAddFinEquivFin n).symm r with e | k
  · have hr : r = ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e) :=
      (Equiv.symm_apply_eq _).mp h
    subst hr
    simp [complexWeightOfReal_apply]
  · have hr : r = ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k) :=
      (Equiv.symm_apply_eq _).mp h
    subst hr
    simp [complexWeightOfReal_apply]

private lemma deriv_comp_add_shift (f : ℝ → ℝ) (a c : ℝ) :
    deriv (fun t ↦ f (a + t) + c) 0 = deriv f a := by
  rw [deriv_add_const, deriv_comp_const_add f a 0, add_zero]

private lemma deriv_neg_comp_add_shift (f : ℝ → ℝ) (a c : ℝ) :
    deriv (fun t ↦ -f (a + t) + c) 0 = -deriv f a := by
  rw [deriv_add_const, show (fun t ↦ -f (a + t)) = fun t ↦ (-f) (a + t) from rfl,
    deriv_comp_const_add (-f) a 0, add_zero]
  exact deriv.neg

private lemma sum_elim_add_single_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : α → ℝ) (b : β → ℝ) (c : α ⊕ β) (t : ℝ) (x : α ⊕ β) :
    (Sum.elim g b + t • (Pi.single c (1 : ℝ) : α ⊕ β → ℝ)) x =
      Sum.elim g b x + (if x = c then t else 0) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp

private lemma update_g_proj {I : Type*} [DecidableEq I] {n : ℕ}
    (κ : I → Fin (n * (n + 1) / 2)) (hκ : Function.Injective κ)
    (g : Fin (n * (n + 1) / 2) → ℝ) (i₀ : I) (t : ℝ) :
    (fun i ↦ g (κ i) +
        if (Sum.inl (κ i) : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2)) = Sum.inl (κ i₀)
        then t else 0) =
      Function.update (fun i ↦ g (κ i)) i₀ (g (κ i₀) + t) := by
  ext i
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi, hκ.ne hi]

private lemma update_b_proj {I : Type*} [DecidableEq I] {n : ℕ}
    (κ : I → Fin (n * (n + 1) / 2)) (hκ : Function.Injective κ)
    (b : Fin (n * (n + 1) / 2) → ℝ) (i₀ : I) (t : ℝ) :
    (fun i ↦ b (κ i) +
        if (Sum.inr (κ i) : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2)) = Sum.inr (κ i₀)
        then t else 0) =
      Function.update (fun i ↦ b (κ i)) i₀ (b (κ i₀) + t) := by
  ext i
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi, hκ.ne hi]

private lemma const_g_proj {I : Type*} {n : ℕ}
    (g : Fin (n * (n + 1) / 2) → ℝ) (κ : I → Fin (n * (n + 1) / 2))
    {c : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2)}
    (hc : ∀ i, Sum.inl (κ i) ≠ c) (t : ℝ) :
    (fun i ↦ g (κ i) + if Sum.inl (κ i) = c then t else 0) = fun i ↦ g (κ i) := by
  ext i
  simp [hc i]

private lemma const_b_proj {I : Type*} {n : ℕ}
    (b : Fin (n * (n + 1) / 2) → ℝ) (κ : I → Fin (n * (n + 1) / 2))
    {c : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2)}
    (hc : ∀ i, Sum.inr (κ i) ≠ c) (t : ℝ) :
    (fun i ↦ b (κ i) + if Sum.inr (κ i) = c then t else 0) = fun i ↦ b (κ i) := by
  ext i
  simp [hc i]

private lemma inl_inj_eqv (n : ℕ) :
    Function.Injective (fun e : ElectricalNetwork.OrderedPair n ↦
      ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e)) :=
  fun _ _ h ↦ Sum.inl.inj ((ElectricalNetwork.orderedPairAddFinEquivFin n).injective h)

private lemma inr_inj_eqv (n : ℕ) :
    Function.Injective (fun k : Fin n ↦
      ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k)) :=
  fun _ _ h ↦ Sum.inr.inj ((ElectricalNetwork.orderedPairAddFinEquivFin n).injective h)

private lemma reducedKappaProd_complete_inl_eq {n : ℕ} (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ)
    (p : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) → ℝ) (i : Fin (n - 1)) :
    let v := assembleVoltageMag bp vP vV
    let δ := assembleAngle bp δSlack δRed
    let gBr := fun e ↦ p (Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e)))
    let gSh := fun k ↦ p (Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k)))
    let bBr := fun e ↦ p (Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e)))
    reducedKappaProd (completeAugmentedIncidenceFin n) bp vV δSlack pSpec qSpec
        (p, packReducedState bp δRed vP) (finSumFinEquiv (Sum.inl i)) =
      activePowerOfParams n v δ gBr bBr gSh (bp.nonSlackOrder i).1 - pSpec i := by
  rw [reducedKappaProd_apply, unpackMagState_packReducedState, unpackAngleState_packReducedState,
    reducedKappa_apply_inl, complexWeightOfReal_complete_eq,
    ← activePowerOfParams_eq_re_star_injection]

private lemma reducedKappaProd_complete_inr_eq {n : ℕ} (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ)
    (p : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) → ℝ) (j : Fin bp.pSet.card) :
    let v := assembleVoltageMag bp vP vV
    let δ := assembleAngle bp δSlack δRed
    let gBr := fun e ↦ p (Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e)))
    let bBr := fun e ↦ p (Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e)))
    let bSh := fun k ↦ p (Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k)))
    reducedKappaProd (completeAugmentedIncidenceFin n) bp vV δSlack pSpec qSpec
        (p, packReducedState bp δRed vP) (finSumFinEquiv (Sum.inr j)) =
      -reactivePowerOfParams n v δ gBr bBr bSh (bp.pOrder j).1 + qSpec j := by
  rw [reducedKappaProd_apply, unpackMagState_packReducedState, unpackAngleState_packReducedState,
    reducedKappa_apply_inr, complexWeightOfReal_complete_eq]
  have him := reactivePowerOfParams_eq_neg_im_star_injection n
    (assembleVoltageMag bp vP vV) (assembleAngle bp δSlack δRed)
    (fun e ↦ p (Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e))))
    (fun e ↦ p (Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e))))
    (fun k ↦ p (Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k))))
    (fun k ↦ p (Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k))))
    (bp.pOrder j).1
  linarith

private lemma eq_inl_ne_of_inr {n : ℕ} (e : ElectricalNetwork.OrderedPair n) (k : Fin n) :
    ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e) ≠
      ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k) :=
  fun h ↦ by cases (ElectricalNetwork.orderedPairAddFinEquivFin n).injective h

private lemma eq_inr_ne_of_inl {n : ℕ} (k : Fin n) (e : ElectricalNetwork.OrderedPair n) :
    ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k) ≠
      ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e) :=
  fun h ↦ by cases (ElectricalNetwork.orderedPairAddFinEquivFin n).injective h

/-- Eq. (35)--(37): every entry of `paramJacobian` for the complete augmented network equals the
corresponding closed-form Appendix A partial derivative (with `-1` on reactive rows because
`reducedKappa` uses `Im(conj(s)) + qSpec = -q + qSpec`). -/
theorem paramJacobian_complete_eq_apdx {n : ℕ} (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ)
    (g b : Fin (n * (n + 1) / 2) → ℝ) :
    let J := paramJacobian (completeAugmentedIncidenceFin n) bp vV δSlack pSpec qSpec
      vP δRed g b
    let v := assembleVoltageMag bp vP vV
    let δ := assembleAngle bp δSlack δRed
    let gBr : ElectricalNetwork.OrderedPair n → ℝ :=
      fun e ↦ g (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e))
    let gSh : Fin n → ℝ :=
      fun k ↦ g (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k))
    let bBr : ElectricalNetwork.OrderedPair n → ℝ :=
      fun e ↦ b (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e))
    let bSh : Fin n → ℝ :=
      fun k ↦ b (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k))
    (∀ (i : Fin (n - 1)) (e : ElectricalNetwork.OrderedPair n),
      let r := finSumFinEquiv (Sum.inl i)
      let c := Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e))
      let bus := (bp.nonSlackOrder i).1
      J r c = deriv (fun t ↦ activePowerOfParams n v δ (Function.update gBr e t) bBr gSh bus)
        (gBr e) ∧
      J r c = if bus = e.1.1 ∨ bus = e.1.2 then
        v bus ^ 2 -
          v bus * v (if bus = e.1.1 then e.1.2 else e.1.1) *
            Real.cos (δ bus - δ (if bus = e.1.1 then e.1.2 else e.1.1))
        else 0) ∧
    (∀ (i : Fin (n - 1)) (k : Fin n),
      let r := finSumFinEquiv (Sum.inl i)
      let c := Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k))
      let bus := (bp.nonSlackOrder i).1
      J r c = deriv (fun t ↦ activePowerOfParams n v δ gBr bBr (Function.update gSh k t) bus)
        (gSh k) ∧
      J r c = if bus = k then v bus ^ 2 else 0) ∧
    (∀ (i : Fin (n - 1)) (e : ElectricalNetwork.OrderedPair n),
      let r := finSumFinEquiv (Sum.inl i)
      let c := Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e))
      let bus := (bp.nonSlackOrder i).1
      J r c = deriv (fun t ↦ activePowerOfParams n v δ gBr (Function.update bBr e t) gSh bus)
        (bBr e) ∧
      J r c = if bus = e.1.1 ∨ bus = e.1.2 then
        -v bus * v (if bus = e.1.1 then e.1.2 else e.1.1) *
          Real.sin (δ bus - δ (if bus = e.1.1 then e.1.2 else e.1.1))
        else 0) ∧
    (∀ (i : Fin (n - 1)) (k : Fin n),
      let r := finSumFinEquiv (Sum.inl i)
      let c := Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k))
      J r c = 0) ∧
    (∀ (j : Fin bp.pSet.card) (e : ElectricalNetwork.OrderedPair n),
      let r := finSumFinEquiv (Sum.inr j)
      let c := Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e))
      let bus := (bp.pOrder j).1
      J r c = -deriv (fun t ↦ reactivePowerOfParams n v δ (Function.update gBr e t) bBr bSh bus)
        (gBr e) ∧
      J r c = -(if bus = e.1.1 ∨ bus = e.1.2 then
        -v bus * v (if bus = e.1.1 then e.1.2 else e.1.1) *
          Real.sin (δ bus - δ (if bus = e.1.1 then e.1.2 else e.1.1))
        else 0)) ∧
    (∀ (j : Fin bp.pSet.card) (k : Fin n),
      let r := finSumFinEquiv (Sum.inr j)
      let c := Sum.inl (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k))
      J r c = 0) ∧
    (∀ (j : Fin bp.pSet.card) (e : ElectricalNetwork.OrderedPair n),
      let r := finSumFinEquiv (Sum.inr j)
      let c := Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inl e))
      let bus := (bp.pOrder j).1
      J r c = -deriv (fun t ↦ reactivePowerOfParams n v δ gBr (Function.update bBr e t) bSh bus)
        (bBr e) ∧
      J r c = -(if bus = e.1.1 ∨ bus = e.1.2 then
        -v bus ^ 2 +
          v bus * v (if bus = e.1.1 then e.1.2 else e.1.1) *
            Real.cos (δ bus - δ (if bus = e.1.1 then e.1.2 else e.1.1))
        else 0)) ∧
    (∀ (j : Fin bp.pSet.card) (k : Fin n),
      let r := finSumFinEquiv (Sum.inr j)
      let c := Sum.inr (ElectricalNetwork.orderedPairAddFinEquivFin n (Sum.inr k))
      let bus := (bp.pOrder j).1
      J r c = -deriv (fun t ↦ reactivePowerOfParams n v δ gBr bBr (Function.update bSh k t) bus)
        (bSh k) ∧
      J r c = -(if bus = k then -v bus ^ 2 else 0)) := by
  intro J v δ gBr gSh bBr bSh
  let φ := ElectricalNetwork.orderedPairAddFinEquivFin n
  let vec (c : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2)) :
      Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) → ℝ := Pi.single c (1 : ℝ)
  have hAct (i : Fin (n - 1)) (c : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2)) :
      J (finSumFinEquiv (Sum.inl i)) c =
        deriv (fun t : ℝ ↦
          activePowerOfParams n v δ
            (fun e ↦ (Sum.elim g b + t • vec c) (Sum.inl (φ (Sum.inl e))))
            (fun e ↦ (Sum.elim g b + t • vec c) (Sum.inr (φ (Sum.inl e))))
            (fun k ↦ (Sum.elim g b + t • vec c) (Sum.inl (φ (Sum.inr k))))
            (bp.nonSlackOrder i).1 + (-pSpec i)) 0 := by
    dsimp only [J]; rw [paramJacobian_eq_deriv_add_single]
    simp_rw [reducedKappaProd_complete_inl_eq, sub_eq_add_neg]; rfl
  have hRea (j : Fin bp.pSet.card) (c : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2)) :
      J (finSumFinEquiv (Sum.inr j)) c =
        deriv (fun t : ℝ ↦
          -reactivePowerOfParams n v δ
            (fun e ↦ (Sum.elim g b + t • vec c) (Sum.inl (φ (Sum.inl e))))
            (fun e ↦ (Sum.elim g b + t • vec c) (Sum.inr (φ (Sum.inl e))))
            (fun k ↦ (Sum.elim g b + t • vec c) (Sum.inr (φ (Sum.inr k))))
            (bp.pOrder j).1 + qSpec j) 0 := by
    dsimp only [J]; rw [paramJacobian_eq_deriv_add_single]
    simp_rw [reducedKappaProd_complete_inr_eq]; rfl
  refine ⟨fun i e ↦ ?_, fun i k ↦ ?_, fun i e ↦ ?_, fun i k ↦ ?_,
    fun j e ↦ ?_, fun j k ↦ ?_, fun j e ↦ ?_, fun j k ↦ ?_⟩
  · have hd : J (finSumFinEquiv (Sum.inl i)) (Sum.inl (φ (Sum.inl e))) =
        deriv (fun t ↦ activePowerOfParams n v δ (Function.update gBr e t) bBr gSh
          (bp.nonSlackOrder i).1) (gBr e) := by
      rw [hAct]
      let c₀ : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) := Sum.inl (φ (Sum.inl e))
      have hf : (fun t : ℝ ↦ activePowerOfParams n v δ
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inl e'))))
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inl e'))))
            (fun k' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inr k'))))
            (bp.nonSlackOrder i).1 + (-pSpec i)) =
          fun t ↦ activePowerOfParams n v δ (Function.update gBr e (gBr e + t)) bBr gSh
            (bp.nonSlackOrder i).1 + (-pSpec i) := by
        ext t
        simp only [vec, c₀, sum_elim_add_single_apply, Sum.elim_inl, Sum.elim_inr]
        rw [update_g_proj _ (inl_inj_eqv n) g e t, const_b_proj b _ (fun _ h ↦ by cases h) t,
          const_g_proj g _ (fun k' h ↦ eq_inr_ne_of_inl k' e (Sum.inl.inj h)) t]
      rw [hf]; exact deriv_comp_add_shift
        (fun s ↦ activePowerOfParams n v δ (Function.update gBr e s) bBr gSh
          (bp.nonSlackOrder i).1) (gBr e) (-pSpec i)
    exact ⟨hd, hd.trans (apdx_p_to_gBr_deriv n v δ gBr bBr gSh e _)⟩
  · have hd : J (finSumFinEquiv (Sum.inl i)) (Sum.inl (φ (Sum.inr k))) =
        deriv (fun t ↦ activePowerOfParams n v δ gBr bBr (Function.update gSh k t)
          (bp.nonSlackOrder i).1) (gSh k) := by
      rw [hAct]
      let c₀ : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) := Sum.inl (φ (Sum.inr k))
      have hf : (fun t : ℝ ↦ activePowerOfParams n v δ
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inl e'))))
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inl e'))))
            (fun k' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inr k'))))
            (bp.nonSlackOrder i).1 + (-pSpec i)) =
          fun t ↦ activePowerOfParams n v δ gBr bBr (Function.update gSh k (gSh k + t))
            (bp.nonSlackOrder i).1 + (-pSpec i) := by
        ext t
        simp only [vec, c₀, sum_elim_add_single_apply, Sum.elim_inl, Sum.elim_inr]
        rw [update_g_proj _ (inr_inj_eqv n) g k t,
          const_g_proj g _ (fun e' h ↦ eq_inl_ne_of_inr e' k (Sum.inl.inj h)) t,
          const_b_proj b _ (fun _ h ↦ by cases h) t]
      rw [hf]; exact deriv_comp_add_shift
        (fun s ↦ activePowerOfParams n v δ gBr bBr (Function.update gSh k s)
          (bp.nonSlackOrder i).1) (gSh k) (-pSpec i)
    exact ⟨hd, hd.trans (apdx_p_to_gSh_deriv n v δ gBr bBr gSh k _)⟩
  · have hd : J (finSumFinEquiv (Sum.inl i)) (Sum.inr (φ (Sum.inl e))) =
        deriv (fun t ↦ activePowerOfParams n v δ gBr (Function.update bBr e t) gSh
          (bp.nonSlackOrder i).1) (bBr e) := by
      rw [hAct]
      let c₀ : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) := Sum.inr (φ (Sum.inl e))
      have hf : (fun t : ℝ ↦ activePowerOfParams n v δ
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inl e'))))
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inl e'))))
            (fun k' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inr k'))))
            (bp.nonSlackOrder i).1 + (-pSpec i)) =
          fun t ↦ activePowerOfParams n v δ gBr (Function.update bBr e (bBr e + t)) gSh
            (bp.nonSlackOrder i).1 + (-pSpec i) := by
        ext t
        simp only [vec, c₀, sum_elim_add_single_apply, Sum.elim_inl, Sum.elim_inr]
        rw [update_b_proj _ (inl_inj_eqv n) b e t,
          const_g_proj g _ (fun _ h ↦ by cases h) t, const_g_proj g _ (fun _ h ↦ by cases h) t]
      rw [hf]; exact deriv_comp_add_shift
        (fun s ↦ activePowerOfParams n v δ gBr (Function.update bBr e s) gSh
          (bp.nonSlackOrder i).1) (bBr e) (-pSpec i)
    exact ⟨hd, hd.trans (apdx_p_to_bBr_deriv n v δ gBr bBr gSh e _)⟩
  · intro r c
    change J (finSumFinEquiv (Sum.inl i)) (Sum.inr (φ (Sum.inr k))) = 0
    rw [hAct]
    let c₀ : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) := Sum.inr (φ (Sum.inr k))
    have hf : (fun t : ℝ ↦ activePowerOfParams n v δ
          (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inl e'))))
          (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inl e'))))
          (fun k' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inr k'))))
          (bp.nonSlackOrder i).1 + (-pSpec i)) =
        fun _ : ℝ ↦ activePowerOfParams n v δ gBr bBr gSh (bp.nonSlackOrder i).1 + (-pSpec i) := by
      ext t
      simp only [vec, c₀, sum_elim_add_single_apply, Sum.elim_inl, Sum.elim_inr]
      rw [const_g_proj g _ (fun _ h ↦ by cases h) t, const_g_proj g _ (fun _ h ↦ by cases h) t,
        const_b_proj b _ (fun e' h ↦ eq_inl_ne_of_inr e' k (Sum.inr.inj h)) t]
    rw [hf]; simp
  · have hd : J (finSumFinEquiv (Sum.inr j)) (Sum.inl (φ (Sum.inl e))) =
        -deriv (fun t ↦ reactivePowerOfParams n v δ (Function.update gBr e t) bBr bSh
          (bp.pOrder j).1) (gBr e) := by
      rw [hRea]
      let c₀ : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) := Sum.inl (φ (Sum.inl e))
      have hf : (fun t : ℝ ↦ -reactivePowerOfParams n v δ
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inl e'))))
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inl e'))))
            (fun k' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inr k'))))
            (bp.pOrder j).1 + qSpec j) =
          fun t ↦ -reactivePowerOfParams n v δ (Function.update gBr e (gBr e + t)) bBr bSh
            (bp.pOrder j).1 + qSpec j := by
        ext t
        simp only [vec, c₀, sum_elim_add_single_apply, Sum.elim_inl, Sum.elim_inr]
        rw [update_g_proj _ (inl_inj_eqv n) g e t,
          const_b_proj b _ (fun _ h ↦ by cases h) t, const_b_proj b _ (fun _ h ↦ by cases h) t]
      rw [hf]; exact deriv_neg_comp_add_shift
        (fun s ↦ reactivePowerOfParams n v δ (Function.update gBr e s) bBr bSh
          (bp.pOrder j).1) (gBr e) (qSpec j)
    exact ⟨hd, hd.trans (congrArg Neg.neg (apdx_q_to_gBr_deriv n v δ gBr bBr bSh e _))⟩
  · intro r c
    change J (finSumFinEquiv (Sum.inr j)) (Sum.inl (φ (Sum.inr k))) = 0
    rw [hRea]
    let c₀ : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) := Sum.inl (φ (Sum.inr k))
    have hf : (fun t : ℝ ↦ -reactivePowerOfParams n v δ
          (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inl e'))))
          (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inl e'))))
          (fun k' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inr k'))))
          (bp.pOrder j).1 + qSpec j) =
        fun _ : ℝ ↦ -reactivePowerOfParams n v δ gBr bBr bSh (bp.pOrder j).1 + qSpec j := by
      ext t
      simp only [vec, c₀, sum_elim_add_single_apply, Sum.elim_inl, Sum.elim_inr]
      rw [const_g_proj g _ (fun e' h ↦ eq_inl_ne_of_inr e' k (Sum.inl.inj h)) t,
        const_b_proj b _ (fun _ h ↦ by cases h) t, const_b_proj b _ (fun _ h ↦ by cases h) t]
    rw [hf]; simp
  · have hd : J (finSumFinEquiv (Sum.inr j)) (Sum.inr (φ (Sum.inl e))) =
        -deriv (fun t ↦ reactivePowerOfParams n v δ gBr (Function.update bBr e t) bSh
          (bp.pOrder j).1) (bBr e) := by
      rw [hRea]
      let c₀ : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) := Sum.inr (φ (Sum.inl e))
      have hf : (fun t : ℝ ↦ -reactivePowerOfParams n v δ
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inl e'))))
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inl e'))))
            (fun k' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inr k'))))
            (bp.pOrder j).1 + qSpec j) =
          fun t ↦ -reactivePowerOfParams n v δ gBr (Function.update bBr e (bBr e + t)) bSh
            (bp.pOrder j).1 + qSpec j := by
        ext t
        simp only [vec, c₀, sum_elim_add_single_apply, Sum.elim_inl, Sum.elim_inr]
        rw [update_b_proj _ (inl_inj_eqv n) b e t, const_g_proj g _ (fun _ h ↦ by cases h) t,
          const_b_proj b _ (fun k' h ↦ eq_inr_ne_of_inl k' e (Sum.inr.inj h)) t]
      rw [hf]; exact deriv_neg_comp_add_shift
        (fun s ↦ reactivePowerOfParams n v δ gBr (Function.update bBr e s) bSh
          (bp.pOrder j).1) (bBr e) (qSpec j)
    exact ⟨hd, hd.trans (congrArg Neg.neg (apdx_q_to_bBr_deriv n v δ gBr bBr bSh e _))⟩
  · have hd : J (finSumFinEquiv (Sum.inr j)) (Sum.inr (φ (Sum.inr k))) =
        -deriv (fun t ↦ reactivePowerOfParams n v δ gBr bBr (Function.update bSh k t)
          (bp.pOrder j).1) (bSh k) := by
      rw [hRea]
      let c₀ : Fin (n * (n + 1) / 2) ⊕ Fin (n * (n + 1) / 2) := Sum.inr (φ (Sum.inr k))
      have hf : (fun t : ℝ ↦ -reactivePowerOfParams n v δ
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inl (φ (Sum.inl e'))))
            (fun e' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inl e'))))
            (fun k' ↦ (Sum.elim g b + t • vec c₀) (Sum.inr (φ (Sum.inr k'))))
            (bp.pOrder j).1 + qSpec j) =
          fun t ↦ -reactivePowerOfParams n v δ gBr bBr (Function.update bSh k (bSh k + t))
            (bp.pOrder j).1 + qSpec j := by
        ext t
        simp only [vec, c₀, sum_elim_add_single_apply, Sum.elim_inl, Sum.elim_inr]
        rw [update_b_proj _ (inr_inj_eqv n) b k t, const_g_proj g _ (fun _ h ↦ by cases h) t,
          const_b_proj b _ (fun e' h ↦ eq_inl_ne_of_inr e' k (Sum.inr.inj h)) t]
      rw [hf]; exact deriv_neg_comp_add_shift
        (fun s ↦ reactivePowerOfParams n v δ gBr bBr (Function.update bSh k s)
          (bp.pOrder j).1) (bSh k) (qSpec j)
    exact ⟨hd, hd.trans (congrArg Neg.neg (apdx_q_to_bSh_deriv n v δ gBr bBr bSh k _))⟩

end ParamJacobianLink

/-! ### 4. Compiled-Source Erratum Witness (Eq. (37c)--(37d)) -/

section ErratumWitness

/-- Compiled-source erratum witness for Eqs. (37c)--(37d) (`main_r4.tex:860-861`):
Eq. (37c) drops the second `=` sign, printing
`∂q_i/∂b_{ij} = ∂q_i/∂b_{ji} - v_i^2 + 𝟙{j ≠ i} v_i v_j cos(δ_{ij})`
(which collapses to `0 = -v_i^2 + 𝟙{j ≠ i} v_i v_j cos(δ_{ij})`), and Eq. (37d) repeats
`∂q_i/∂g_{kj} = 0` in place of `∂q_i/∂b_{kj} = 0`.
On a two-bus complete network at `(v = ![1, 1], δ = ![0, 0])`, the actual partial derivative
`∂q_0/∂b_{01}` equals `0` and matches `-v_0^2 + v_0 v_1 cos(δ_{01}) = 0`, whereas at
`(v = ![2, 1], δ = ![0, 0])` the actual partial derivative is `-2 ≠ 0`, refuting the un-equated
subtraction `-v_0^2 + v_0 v_1 cos(δ_{01}) = 0` (and yielding `∂q_2/∂b_{01} = 0` on a three-bus
network for the disjoint bus `2`). -/
theorem erratum_apdx_q_to_b_eq_typo
    (gBr bBr : ElectricalNetwork.OrderedPair 2 → ℝ) (bSh : Fin 2 → ℝ)
    (gBr3 bBr3 : ElectricalNetwork.OrderedPair 3 → ℝ) (bSh3 : Fin 3 → ℝ)
    (v3 δ3 : Fin 3 → ℝ) :
    let e₀₁ : ElectricalNetwork.OrderedPair 2 := ⟨(0, 1), by decide⟩
    let e₃₀₁ : ElectricalNetwork.OrderedPair 3 := ⟨(0, 1), by decide⟩
    let vFlat : Fin 2 → ℝ := ![1, 1]
    let vNonUnit : Fin 2 → ℝ := ![2, 1]
    let δZero : Fin 2 → ℝ := ![0, 0]
    deriv (fun t ↦ reactivePowerOfParams 2 vFlat δZero gBr (Function.update bBr e₀₁ t) bSh 0)
        (bBr e₀₁) = 0 ∧
      (-(vFlat 0) ^ 2 + vFlat 0 * vFlat 1 * Real.cos (δZero 0 - δZero 1) = 0) ∧
      deriv (fun t ↦ reactivePowerOfParams 2 vNonUnit δZero gBr (Function.update bBr e₀₁ t) bSh 0)
        (bBr e₀₁) = -2 ∧
      (-(vNonUnit 0) ^ 2 + vNonUnit 0 * vNonUnit 1 * Real.cos (δZero 0 - δZero 1) = -2) ∧
      (-(vNonUnit 0) ^ 2 + vNonUnit 0 * vNonUnit 1 * Real.cos (δZero 0 - δZero 1) ≠ 0) ∧
      deriv (fun t ↦ reactivePowerOfParams 3 v3 δ3 gBr3 (Function.update bBr3 e₃₀₁ t) bSh3 2)
        (bBr3 e₃₀₁) = 0 := by
  intro e₀₁ e₃₀₁ vFlat vNonUnit δZero
  have hFlat :
      deriv (fun t ↦ reactivePowerOfParams 2 vFlat δZero gBr (Function.update bBr e₀₁ t) bSh 0)
        (bBr e₀₁) = 0 := by
    rw [apdx_q_to_bBr_deriv]
    simp [e₀₁, vFlat, δZero]
  have hNonUnit :
      deriv (fun t ↦ reactivePowerOfParams 2 vNonUnit δZero gBr (Function.update bBr e₀₁ t) bSh 0)
        (bBr e₀₁) = -2 := by
    rw [apdx_q_to_bBr_deriv]
    simp [e₀₁, vNonUnit, δZero]
    norm_num
  have hDisjoint :
      deriv (fun t ↦ reactivePowerOfParams 3 v3 δ3 gBr3 (Function.update bBr3 e₃₀₁ t) bSh3 2)
        (bBr3 e₃₀₁) = 0 := by
    rw [apdx_q_to_bBr_deriv]
    simp [e₃₀₁]
  refine ⟨hFlat, ?_, hNonUnit, ?_, ?_, hDisjoint⟩
  · simp [vFlat, δZero]
  · simp [vNonUnit, δZero]; norm_num
  · simp [vNonUnit, δZero]; norm_num

end ErratumWitness

end Papers.arxiv_2510_17071
