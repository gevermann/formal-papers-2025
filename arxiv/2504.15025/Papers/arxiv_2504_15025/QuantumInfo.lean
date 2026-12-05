module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDataProcessing
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDomination
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Quantum Information Foundations for `arXiv:2504.15025`

This module formalizes the core quantum information primitives from Section 2 (§2.1, §2.3) of
Alex B. Grilo and Álvaro Yángüez, *"Quantum pseudoresources imply cryptography"*
(`arXiv:2504.15025`), building on `CslibFrontier`, `TauCeti`, and `Mathlib` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2504_15025.fidelity`: squared fidelity `F(ρ, σ) = (rootFidelity ρ σ)²`
  (Section 2.1).
* `Papers.arxiv_2504_15025.binEntropyBits`: binary Shannon entropy in bits
  `h(p) = Real.binEntropy p / Real.log 2`.
* `Papers.arxiv_2504_15025.relativeEntropyBits`: base-2 Umegaki quantum relative entropy
  `D(ρ ‖ σ)` in `WithTop ℝ`.
* `Papers.arxiv_2504_15025.IsSeparable`: bipartite separable density matrices
  `ρ_{AB} = ∑ i, p i • (ρ_A i ⊗ₖ ρ_B i)` (Section 2.1).
* `Papers.arxiv_2504_15025.entanglementEntropy`: entanglement entropy
  `E_{A/B}(ρ_{AB}) = S(Tr_B ρ_{AB})` (Definition `def:entent`).

## Main results

* `fidelity_pureState_right`, `rootFidelity_pureState_right`: fidelity against a pure state.
* `vonNeumannEntropy_convex_le_add_binEntropyBits`: upper mixture bound in bits.
* `relativeEntropyBits_sum_smul_le`, `relativeEntropyBits_kraus_le`,
  `relativeEntropyBits_kronecker`: joint convexity, data processing, and tensor additivity.
* `rootFidelity_kroneckerPower`, `fidelity_kroneckerPower`: tensor-power multiplicativity.
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Fidelity and pure-state overlap -/

section Fidelity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared quantum fidelity `F(ρ, σ) = (rootFidelity ρ σ) ^ 2` (Section 2.1 of
`arXiv:2504.15025`). -/
noncomputable def fidelity (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (rootFidelity ρ σ) ^ 2

/-- Equation lemma for `fidelity`. -/
theorem fidelity_eq_rootFidelity_sq (ρ σ : Matrix ι ι ℂ) :
    fidelity ρ σ = (rootFidelity ρ σ) ^ 2 := by
  rfl

/-- Root fidelity is nonnegative. -/
theorem rootFidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ rootFidelity ρ σ :=
  traceNorm_nonneg _

/-- Squared fidelity is nonnegative. -/
theorem fidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ fidelity ρ σ :=
  sq_nonneg _

/-- Root fidelity is symmetric for positive semidefinite matrices. -/
theorem rootFidelity_comm (ρ σ : Matrix ι ι ℂ) :
    rootFidelity ρ σ = rootFidelity σ ρ := by
  have hP : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hQ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  unfold rootFidelity
  rw [← traceNorm_conjTranspose, conjTranspose_mul, hP, hQ]

/-- Squared fidelity is symmetric. -/
theorem fidelity_comm (ρ σ : Matrix ι ι ℂ) :
    fidelity ρ σ = fidelity σ ρ := by
  rw [fidelity, fidelity, rootFidelity_comm ρ σ]

/-- Root fidelity between density matrices is at most `1`. -/
theorem rootFidelity_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    rootFidelity ρ σ ≤ 1 := by
  obtain ⟨U, hU, hF, _⟩ := traceNorm_eq_max_re_trace (CFC.sqrt ρ * CFC.sqrt σ)
  change (Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ)).trace.re = rootFidelity ρ σ at hF
  have hP : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hQ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have hP2 : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self _ hρ.posSemidef.nonneg
  have hQ2 : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self _ hσ.posSemidef.nonneg
  have hUU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  let A := CFC.sqrt ρ * U
  have hAA : A * Aᴴ = ρ := by
    dsimp only [A]
    rw [conjTranspose_mul, hP, ← Matrix.mul_assoc, Matrix.mul_assoc (CFC.sqrt ρ), hUU,
      Matrix.mul_one, hP2]
  have hAQ : (A * (CFC.sqrt σ)ᴴ).trace.re = rootFidelity ρ σ := by
    rw [← conjTranspose_conjTranspose (A * (CFC.sqrt σ)ᴴ), trace_conjTranspose,
      Complex.star_def, Complex.conj_re, conjTranspose_mul, conjTranspose_conjTranspose,
      trace_mul_comm]
    simpa only [A, conjTranspose_mul, hP, Matrix.mul_assoc] using hF
  have hQA : (CFC.sqrt σ * Aᴴ).trace.re = rootFidelity ρ σ := by
    rw [trace_mul_comm]
    simpa only [A, conjTranspose_mul, hP, Matrix.mul_assoc] using hF
  have hpos := (Complex.nonneg_iff.mp
    (posSemidef_self_mul_conjTranspose (A - CFC.sqrt σ)).trace_nonneg).1
  rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, hAA, hQ, hQ2, trace_sub, trace_sub,
    trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, hρ.trace_eq_one, hσ.trace_eq_one,
    Complex.one_re, hQA, ← hQ, hAQ] at hpos
  linarith

/-- Squared fidelity between density matrices is at most `1`. -/
theorem fidelity_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    fidelity ρ σ ≤ 1 := by
  unfold fidelity
  nlinarith [rootFidelity_nonneg ρ σ, rootFidelity_le_one hρ hσ]

/-- Root fidelity of any density matrix with itself equals `1`. -/
theorem rootFidelity_self {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    rootFidelity ρ ρ = 1 := by
  have h1 := one_sub_rootFidelity_le_traceDistance hρ hρ
  rw [traceDistance_self] at h1
  linarith [rootFidelity_le_one hρ hρ]

/-- Squared fidelity of any density matrix with itself equals `1`. -/
theorem fidelity_self {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    fidelity ρ ρ = 1 := by
  rw [fidelity, rootFidelity_self hρ, one_pow]

/-- Upper Fuchs–van de Graaf inequality in squared-fidelity form:
`traceDistance ρ σ ≤ Real.sqrt (1 - fidelity ρ σ)`. -/
theorem traceDistance_le_sqrt_one_sub_fidelity {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    traceDistance ρ σ ≤ Real.sqrt (1 - fidelity ρ σ) :=
  traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ

/-- Rearranged upper Fuchs–van de Graaf:
`rootFidelity ρ σ ≤ Real.sqrt (1 - traceDistance ρ σ ^ 2)`. -/
theorem rootFidelity_le_sqrt_one_sub_traceDistance_sq {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    rootFidelity ρ σ ≤ Real.sqrt (1 - traceDistance ρ σ ^ 2) := by
  have h := traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ
  have hF1 : rootFidelity ρ σ ≤ 1 := rootFidelity_le_one hρ hσ
  have hF0 : 0 ≤ rootFidelity ρ σ := rootFidelity_nonneg ρ σ
  have hsq : traceDistance ρ σ ^ 2 ≤ 1 - rootFidelity ρ σ ^ 2 := by
    have h1 := pow_le_pow_left₀ (traceDistance_nonneg ρ σ) h 2
    rwa [Real.sq_sqrt (by nlinarith)] at h1
  have hnn : 0 ≤ 1 - traceDistance ρ σ ^ 2 := by nlinarith [sq_nonneg (rootFidelity ρ σ)]
  exact (Real.le_sqrt hF0 hnn).mpr (by linarith)

/-- Trace of `ρ * |ψ⟩⟨ψ|` equals the Rayleigh form `⟨ψ | ρ | ψ⟩`. -/
theorem trace_mul_pureState {α : Type*} [Fintype α] (ρ : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α) :
    (ρ * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For a positive semidefinite matrix `ρ` and a pure state `|ψ⟩⟨ψ|` (`‖ψ‖ = 1`),
`rootFidelity ρ (pureState ψ) = Real.sqrt (ρ * pureState ψ).trace.re`. -/
theorem rootFidelity_pureState_right {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    rootFidelity ρ (pureState ψ) = Real.sqrt (ρ * pureState ψ).trace.re := by
  have hP : (CFC.sqrt ρ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hP2 : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hQ : CFC.sqrt (pureState ψ) = pureState ψ := by
    apply CFC.sqrt_unique _ (posSemidef_pureState ψ).nonneg
    exact pureState_mul_self_of_norm_eq_one ψ hψ
  let v : EuclideanSpace ℂ ι := (CFC.sqrt ρ).toEuclideanLin ψ
  have hv_inner : inner ℂ v v = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hv_of : v.ofLp = (CFC.sqrt ρ) *ᵥ ψ.ofLp := rfl
    rw [hv_of, star_mulVec, dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, hP.isHermitian.eq,
      hP2, dotProduct_mulVec]
  have hv_norm_sq : ‖v‖ ^ 2 = (ρ * pureState ψ).trace.re := by
    have h1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 := congrArg Complex.re (h1.trans hv_inner)
    rw [Complex.ofReal_re, ← trace_mul_pureState] at h2
    exact h2
  have hv_eq : (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hv_inner, inner_self_eq_norm_sq_to_K]; simp
  have hmat : (CFC.sqrt ρ * pureState ψ)ᴴ * (CFC.sqrt ρ * pureState ψ) =
      (‖v‖ ^ 2 : ℝ) • pureState ψ := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply, Matrix.smul_apply,
      Complex.real_smul]
    calc
      ∑ k : ι, star (∑ l : ι, CFC.sqrt ρ k l * (ψ.ofLp l * star (ψ.ofLp i))) *
          ∑ m : ι, CFC.sqrt ρ k m * (ψ.ofLp m * star (ψ.ofLp j))
        = (ψ.ofLp i * star (ψ.ofLp j)) *
            ∑ k : ι, (∑ l : ι, star (CFC.sqrt ρ k l) * star (ψ.ofLp l)) *
              (∑ m : ι, CFC.sqrt ρ k m * ψ.ofLp m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hL : star (∑ l : ι, CFC.sqrt ρ k l * (ψ.ofLp l * star (ψ.ofLp i))) =
              ψ.ofLp i * ∑ l : ι, star (CFC.sqrt ρ k l) * star (ψ.ofLp l) := by
            rw [star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [mul_comm, mul_left_comm]
          have hR : ∑ m : ι, CFC.sqrt ρ k m * (ψ.ofLp m * star (ψ.ofLp j)) =
              star (ψ.ofLp j) * ∑ m : ι, CFC.sqrt ρ k m * ψ.ofLp m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [hL, hR]; ring
      _ = (ψ.ofLp i * star (ψ.ofLp j)) * (star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)) := by
          congr 1
          have hP' : ∀ k l, star (CFC.sqrt ρ k l) = CFC.sqrt ρ l k := fun k l => by
            simpa [conjTranspose_apply] using congrFun (congrFun hP.isHermitian.eq l) k
          simp_rw [hP']
          calc
            ∑ k : ι, (∑ l : ι, CFC.sqrt ρ l k * star (ψ.ofLp l)) *
                (∑ m : ι, CFC.sqrt ρ k m * ψ.ofLp m)
              = ∑ l : ι, star (ψ.ofLp l) *
                  ∑ m : ι, (∑ k : ι, CFC.sqrt ρ l k * CFC.sqrt ρ k m) * ψ.ofLp m := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
            _ = star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp) := by
                simp only [dotProduct, mulVec, Pi.star_apply, ← Matrix.mul_apply, hP2,
                  Finset.mul_sum]
      _ = ((‖v‖ ^ 2 : ℝ) : ℂ) * (ψ.ofLp i * star (ψ.ofLp j)) := by rw [hv_eq, mul_comm]
  have hsqrt : CFC.sqrt ((CFC.sqrt ρ * pureState ψ)ᴴ * (CFC.sqrt ρ * pureState ψ)) =
      ‖v‖ • pureState ψ := by
    rw [hmat]
    apply CFC.sqrt_unique _ ((posSemidef_pureState ψ).smul (norm_nonneg v)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, pureState_mul_self_of_norm_eq_one ψ hψ]
  unfold rootFidelity Matrix.traceNorm
  rw [hQ, hsqrt, trace_smul, trace_pureState, hψ, one_pow, Complex.ofReal_one,
    Complex.smul_re, smul_eq_mul, Complex.one_re, mul_one, ← hv_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]

/-- For a positive semidefinite matrix `ρ` and a unit vector `ψ`,
`fidelity ρ (pureState ψ) = (ρ * pureState ψ).trace.re`. -/
theorem fidelity_pureState_right {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    fidelity ρ (pureState ψ) = (ρ * pureState ψ).trace.re := by
  have hnonneg : 0 ≤ (ρ * pureState ψ).trace.re := by
    rw [trace_mul_pureState]
    exact (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg ψ.ofLp)).1
  rw [fidelity, rootFidelity_pureState_right hρ hψ, Real.sq_sqrt hnonneg]

end Fidelity

/-! ### Binary entropy in bits and base-2 relative entropy -/

section EntropyBits

/-- Binary Shannon entropy in bits: `h(p) = -p log₂ p - (1 - p) log₂ (1 - p)`. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Equation lemma for `binEntropyBits`. -/
theorem binEntropyBits_eq_div_log_two (p : ℝ) :
    binEntropyBits p = Real.binEntropy p / Real.log 2 := by
  rfl

theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

theorem binEntropyBits_le_one (p : ℝ) : binEntropyBits p ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits, div_le_one hlog2]
  exact Real.binEntropy_le_log_two

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binEntropyBits, one_div, Real.binEntropy_two_inv, div_self hlog2]

/-- Elementary upper bound `Real.binEntropy p ≤ 3 * Real.sqrt p` on `[0, 1]`. -/
theorem binEntropy_le_three_mul_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ≤ 3 * Real.sqrt p := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h1 : Real.negMulLog p ≤ 2 * Real.sqrt p := by
    rcases hp0.eq_or_lt with rfl | hp
    · simp
    · have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
      have hlog : Real.log (Real.sqrt p)⁻¹ ≤ (Real.sqrt p)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
      have hlogp : -Real.log p = 2 * Real.log (Real.sqrt p)⁻¹ := by
        rw [Real.log_inv, Real.log_sqrt hp.le]; ring
      have hnml : Real.negMulLog p = p * (-Real.log p) := by
        rw [Real.negMulLog]; ring
      rw [hnml, hlogp]
      have hmul : p * (2 * Real.log (Real.sqrt p)⁻¹) ≤ p * (2 * ((Real.sqrt p)⁻¹ - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
      have hsq : p * (Real.sqrt p)⁻¹ = Real.sqrt p := by
        calc
          p * (Real.sqrt p)⁻¹ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt p)⁻¹ := by
            rw [Real.mul_self_sqrt hp.le]
          _ = Real.sqrt p := by rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
      nlinarith
  have h2 : Real.negMulLog (1 - p) ≤ Real.sqrt p := by
    rcases hp1.eq_or_lt with rfl | hlt
    · simp
    · have hq : 0 < 1 - p := sub_pos.mpr hlt
      have hlog : Real.log (1 - p)⁻¹ ≤ (1 - p)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
      have hneg : Real.negMulLog (1 - p) = (1 - p) * Real.log (1 - p)⁻¹ := by
        rw [Real.negMulLog, Real.log_inv]; ring
      have hle : (1 - p) * Real.log (1 - p)⁻¹ ≤ p := by
        calc
          (1 - p) * Real.log (1 - p)⁻¹ ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
            mul_le_mul_of_nonneg_left hlog hq.le
          _ = 1 - (1 - p) := by rw [mul_sub, mul_inv_cancel₀ hq.ne', mul_one]
          _ = p := by ring
      have hp_le_sqrt : p ≤ Real.sqrt p := by
        have hsq : p * p ≤ p * 1 := mul_le_mul_of_nonneg_left hp1 hp0
        rw [mul_one, ← sq] at hsq
        exact (Real.le_sqrt hp0 hp0).mpr hsq
      linarith
  linarith

/-- Elementary upper bound `binEntropyBits p ≤ 5 * Real.sqrt p` on `[0, 1]`. -/
theorem binEntropyBits_le_five_mul_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropyBits p ≤ 5 * Real.sqrt p := by
  have hlog2 : (3 / 5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [binEntropyBits, div_le_iff₀ hlog2_pos]
  calc
    Real.binEntropy p ≤ 3 * Real.sqrt p := binEntropy_le_three_mul_sqrt hp0 hp1
    _ ≤ 5 * Real.sqrt p * Real.log 2 := by nlinarith [Real.sqrt_nonneg p]

/-- Winter's entropy correction term `g(t) = (1 + t) * h(t / (1 + t))` in nats is monotone on
`[0, ∞)`. -/
theorem winter_binEntropy_term_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    (1 + t₁) * Real.binEntropy (t₁ / (1 + t₁)) ≤
      (1 + t₂) * Real.binEntropy (t₂ / (1 + t₂)) := by
  have hform : ∀ t : ℝ, 0 ≤ t →
      (1 + t) * Real.binEntropy (t / (1 + t)) =
        (1 + t) * Real.log (1 + t) - t * Real.log t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht'
    · simp
    · have hpos : 0 < 1 + t := by linarith
      have h1sub : 1 - t / (1 + t) = 1 / (1 + t) := by
        field_simp [hpos.ne']; ring
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub]
      simp only [Real.negMulLog]
      rw [Real.log_div ht'.ne' hpos.ne', one_div, Real.log_inv]
      field_simp [hpos.ne']
      ring
  rw [hform t₁ ht₁, hform t₂ (ht₁.trans hle)]
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t * Real.log t
  have hcont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ Real.continuous_mul_log.continuousOn
    exact (continuous_const.add continuous_id).continuousOn.mul
      (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => by
          have ht0 : 0 ≤ t := ht
          exact ne_of_gt (by linarith)))
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.log (1 + t) - Real.log t) t := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x)) (Real.log (1 + t) + 1) t := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ha.log (by linarith)
      convert ha.mul hb using 1
      field_simp [show (1 + t) ≠ 0 by linarith]
    have h2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t := by
      have ha : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      convert ha.mul (Real.hasDerivAt_log ht.ne') using 1
      rw [one_mul, mul_inv_cancel₀ ht.ne']
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x hx).deriv]
      exact sub_nonneg.mpr (Real.log_le_log hx (by linarith))
  exact hmono ht₁ (ht₁.trans hle) hle

/-- Winter's entropy correction term in bits is monotone on `[0, ∞)`. -/
theorem winter_binEntropyBits_term_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    (1 + t₁) * binEntropyBits (t₁ / (1 + t₁)) ≤
      (1 + t₂) * binEntropyBits (t₂ / (1 + t₂)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [binEntropyBits, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (winter_binEntropy_term_mono ht₁ hle) hlog2.le

/-- For `t ∈ [0, 1]`, `(1 + t) * binEntropyBits (t / (1 + t)) ≤ 2`. -/
theorem winter_binEntropyBits_term_le_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) * binEntropyBits (t / (1 + t)) ≤ 2 := by
  have h1 := binEntropyBits_le_one (t / (1 + t))
  nlinarith

/-- Bridge between `Cslib.Quantum.vonNeumannEntropy` (in bits) and `Matrix.vonNeumannEntropy`
(in nats) from `TauCeti`. -/
theorem vonNeumannEntropy_eq_matrix_div_log_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    Cslib.Quantum.vonNeumannEntropy ρ = ρ.vonNeumannEntropy / Real.log 2 := by
  rw [Cslib.Quantum.vonNeumannEntropy, hρ.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
  rfl

/-- Upper mixture bound for `Cslib.Quantum.vonNeumannEntropy` (in bits) on a binary convex
combination of density matrices:
`S((1 - p) ρ + p τ) ≤ (1 - p) S(ρ) + p S(τ) + binEntropyBits p`. -/
theorem vonNeumannEntropy_convex_le_add_binEntropyBits {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Cslib.Quantum.vonNeumannEntropy ((1 - p) • ρ + p • τ) ≤
      (1 - p) * Cslib.Quantum.vonNeumannEntropy ρ +
        p * Cslib.Quantum.vonNeumannEntropy τ + binEntropyBits p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmix_psd : ((1 - p) • ρ + p • τ).PosSemidef :=
    (hρ.posSemidef.smul (sub_nonneg.mpr hp1)).add (hτ.posSemidef.smul hp0)
  rw [vonNeumannEntropy_eq_matrix_div_log_two hmix_psd.isHermitian,
    vonNeumannEntropy_eq_matrix_div_log_two hρ.posSemidef.isHermitian,
    vonNeumannEntropy_eq_matrix_div_log_two hτ.posSemidef.isHermitian, binEntropyBits]
  have hsum := Matrix.vonNeumannEntropy_sum_smul_le (s := (Finset.univ : Finset Bool))
    (p := fun b => if b then p else 1 - p)
    (ρ := fun b => if b then τ else ρ)
    (fun b _ => by cases b <;> simp [hp0, sub_nonneg.mpr hp1])
    (fun b _ => by cases b <;> simp [hρ.posSemidef, hτ.posSemidef])
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_comm (p • τ)] at hsum
  have htrρ : RCLike.re ρ.trace = 1 := by rw [hρ.trace_eq_one]; simp
  have htrτ : RCLike.re τ.trace = 1 := by rw [hτ.trace_eq_one]; simp
  rw [htrρ, htrτ, mul_one, mul_one] at hsum
  have hbin : Real.binEntropy p = Real.negMulLog p + Real.negMulLog (1 - p) :=
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p
  rw [div_le_iff₀ hlog2]
  have hEq :
      ((1 - p) * (ρ.vonNeumannEntropy / Real.log 2) + p * (τ.vonNeumannEntropy / Real.log 2) +
          Real.binEntropy p / Real.log 2) * Real.log 2 =
        (1 - p) * ρ.vonNeumannEntropy + p * τ.vonNeumannEntropy + Real.binEntropy p := by
    field_simp [hlog2.ne']
  rw [hEq, hbin]
  linarith

/-- Base-2 finite trace formula for quantum relative entropy. -/
noncomputable def relativeEntropyBitsReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  relativeEntropyReal ρ σ / Real.log 2

/-- Equation lemma for `relativeEntropyBitsReal`. -/
theorem relativeEntropyBitsReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) :
    relativeEntropyBitsReal ρ σ = relativeEntropyReal ρ σ / Real.log 2 := by
  rfl

/-- Base-2 Umegaki quantum relative entropy `D(ρ ‖ σ) = Tr[ρ(log₂ ρ - log₂ σ)]` in `WithTop ℝ`. -/
noncomputable def relativeEntropyBits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : WithTop ℝ :=
  WithTop.map (· / Real.log 2) (Cslib.Quantum.relativeEntropy ρ σ)

theorem relativeEntropyBits_of_supportLE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (h : SupportLE ρ σ) :
    relativeEntropyBits ρ σ = (relativeEntropyBitsReal ρ σ : WithTop ℝ) := by
  rw [relativeEntropyBits, relativeEntropy_of_supportLE h, WithTop.map_coe, relativeEntropyBitsReal]

theorem relativeEntropyBits_of_not_supportLE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (h : ¬ SupportLE ρ σ) :
    relativeEntropyBits ρ σ = ⊤ := by
  rw [relativeEntropyBits, relativeEntropy_of_not_supportLE h, WithTop.map_top]

theorem relativeEntropyBits_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) :
    relativeEntropyBits ρ ρ = (0 : ℝ) := by
  rw [relativeEntropyBits, Cslib.Quantum.relativeEntropy_self, ← WithTop.coe_zero,
    WithTop.map_coe, zero_div]

theorem relativeEntropyBits_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) {c : ℝ} (hc : 0 < c) :
    relativeEntropyBits ρ (c • σ) =
      relativeEntropyBits ρ σ + ((-(Real.logb 2 c * ρ.trace.re) : ℝ) : WithTop ℝ) := by
  unfold relativeEntropyBits
  rw [relativeEntropy_smul_right hρ hσ hc]
  cases Cslib.Quantum.relativeEntropy ρ σ with
  | top => simp
  | coe x =>
    rw [← WithTop.coe_add, WithTop.map_coe, WithTop.map_coe, ← WithTop.coe_add]
    congr 1
    rw [Real.logb, add_div]
    ring

theorem relativeEntropyBits_antitone_reference {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ τ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (h : σ ≤ τ) :
    relativeEntropyBits ρ τ ≤ relativeEntropyBits ρ σ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat := relativeEntropy_antitone_reference hρ hσ hτ h
  unfold relativeEntropyBits
  cases h1 : Cslib.Quantum.relativeEntropy ρ τ <;>
    cases h2 : Cslib.Quantum.relativeEntropy ρ σ <;>
    simp_all [div_le_div_iff_of_pos_right hlog2]

theorem relativeEntropyBits_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosSemidef) :
    relativeEntropyBits (Matrix.reindex e e ρ) (Matrix.reindex e e σ) =
      relativeEntropyBits ρ σ := by
  rw [relativeEntropyBits, relativeEntropyBits, relativeEntropy_reindex e hρ hσ]

theorem relativeEntropyBits_mono_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {ρ₁ σ₁ : Matrix ι₁ ι₁ ℂ} {ρ₂ σ₂ : Matrix ι₂ ι₂ ℂ} :
    relativeEntropyBits ρ₁ σ₁ ≤ relativeEntropyBits ρ₂ σ₂ ↔
      Cslib.Quantum.relativeEntropy ρ₁ σ₁ ≤ Cslib.Quantum.relativeEntropy ρ₂ σ₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold relativeEntropyBits
  cases h1 : Cslib.Quantum.relativeEntropy ρ₁ σ₁ <;>
    cases h2 : Cslib.Quantum.relativeEntropy ρ₂ σ₂ <;>
    simp [div_le_div_iff_of_pos_right hlog2]

theorem relativeEntropyBits_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    0 ≤ relativeEntropyBits ρ σ := by
  have h := relativeEntropy_nonneg hρ hσ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold relativeEntropyBits
  cases hval : Cslib.Quantum.relativeEntropy ρ σ with
  | top => simp
  | coe x =>
    rw [hval] at h
    have hx : 0 ≤ x := WithTop.coe_le_coe.mp h
    exact WithTop.coe_le_coe.mpr (div_nonneg hx hlog2.le)

/-- Joint convexity of base-2 quantum relative entropy. -/
theorem relativeEntropyBits_sum_smul_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (ρ σ : κ → Matrix ι ι ℂ)
    (hρ : ∀ k, (ρ k).PosSemidef) (hσ : ∀ k, (σ k).PosSemidef) :
    relativeEntropyBits (∑ k, w k • ρ k) (∑ k, w k • σ k) ≤
      ∑ k, (w k : WithTop ℝ) * relativeEntropyBits (ρ k) (σ k) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := relativeEntropy_sum_smul_le w hw ρ σ hρ hσ
  by_cases hs : ∀ k, w k ≠ 0 → SupportLE (ρ k) (σ k)
  · have hsum_s : SupportLE (∑ k, w k • ρ k) (∑ k, w k • σ k) := by
      let ρ' (k : κ) := if w k = 0 then 0 else ρ k
      let σ' (k : κ) := if w k = 0 then 0 else σ k
      have hEqρ : (∑ k, w k • ρ k) = ∑ k, w k • ρ' k :=
        Finset.sum_congr rfl fun k _ => by by_cases hk : w k = 0 <;> simp [ρ', hk]
      have hEqσ : (∑ k, w k • σ k) = ∑ k, w k • σ' k :=
        Finset.sum_congr rfl fun k _ => by by_cases hk : w k = 0 <;> simp [σ', hk]
      rw [hEqρ, hEqσ]
      exact SupportLE.sum_smul w hw
        (fun k => by by_cases hk : w k = 0 <;> simp [σ', hk, hσ k, PosSemidef.zero])
        (fun k => by by_cases hk : w k = 0 <;> simp [ρ', σ', hk, SupportLE.refl, hs k])
    rw [relativeEntropy_of_supportLE hsum_s] at h
    rw [relativeEntropyBits_of_supportLE hsum_s]
    have hrhs : ∀ k, (w k : WithTop ℝ) * Cslib.Quantum.relativeEntropy (ρ k) (σ k) =
        ((w k * relativeEntropyReal (ρ k) (σ k) : ℝ) : WithTop ℝ) := by
      intro k
      by_cases hk : w k = 0
      · simp [hk]
      · rw [relativeEntropy_of_supportLE (hs k hk), ← WithTop.coe_mul]
    have hrhsBits : ∀ k, (w k : WithTop ℝ) * relativeEntropyBits (ρ k) (σ k) =
        ((w k * relativeEntropyBitsReal (ρ k) (σ k) : ℝ) : WithTop ℝ) := by
      intro k
      by_cases hk : w k = 0
      · simp [hk]
      · rw [relativeEntropyBits_of_supportLE (hs k hk), ← WithTop.coe_mul]
    simp_rw [hrhs, ← WithTop.coe_sum, WithTop.coe_le_coe] at h
    simp_rw [hrhsBits, ← WithTop.coe_sum, WithTop.coe_le_coe, relativeEntropyBitsReal,
      ← mul_div_assoc, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right h hlog2.le
  · push Not at hs
    obtain ⟨k, hwk, hns⟩ := hs
    have hwk_pos : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hwk)
    have htop : (w k : WithTop ℝ) * relativeEntropyBits (ρ k) (σ k) = ⊤ := by
      rw [relativeEntropyBits_of_not_supportLE hns]
      exact WithTop.mul_top (by exact_mod_cast hwk_pos.ne')
    have hsum_top : ∑ j, (w j : WithTop ℝ) * relativeEntropyBits (ρ j) (σ j) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), htop, WithTop.top_add]
    rw [hsum_top]
    exact le_top

/-- Data processing for base-2 relative entropy under partial trace over the right system. -/
theorem relativeEntropyBits_partialTraceRight_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropyBits (Cslib.Quantum.partialTraceRight ρ)
        (Cslib.Quantum.partialTraceRight σ) ≤
      relativeEntropyBits ρ σ :=
  relativeEntropyBits_mono_iff.mpr (relativeEntropy_partialTraceRight_le hρ hσ)

/-- Data processing for base-2 relative entropy under partial trace over the left system. -/
theorem relativeEntropyBits_partialTraceLeft_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropyBits (Cslib.Quantum.partialTraceLeft ρ)
        (Cslib.Quantum.partialTraceLeft σ) ≤
      relativeEntropyBits ρ σ :=
  relativeEntropyBits_mono_iff.mpr (relativeEntropy_partialTraceLeft_le hρ hσ)

/-- Data processing for base-2 relative entropy under CPTP Kraus channels. -/
theorem relativeEntropyBits_kraus_le {ι ι' α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (s : Finset α) (K : α → Matrix ι' ι ℂ)
    (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropyBits (∑ a ∈ s, K a * ρ * (K a)ᴴ) (∑ a ∈ s, K a * σ * (K a)ᴴ) ≤
      relativeEntropyBits ρ σ :=
  relativeEntropyBits_mono_iff.mpr (relativeEntropy_kraus_le s K hK hρ hσ)

/-- Relative entropy of a density matrix `ρ` against the maximally mixed state `(|ι|⁻¹) • 1`
equals `log₂ |ι| - S(ρ)` in bits. -/
theorem relativeEntropyBits_maximallyMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyBits ρ ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) =
      ((Real.logb 2 (Fintype.card ι) - Cslib.Quantum.vonNeumannEntropy ρ : ℝ) : WithTop ℝ) := by
  have hc_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsupp : SupportLE ρ ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) := by
    intro v hv
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_zero] at hv
    have hv0 : v = 0 := hv.resolve_left (inv_ne_zero (by exact_mod_cast hc_pos.ne'))
    rw [hv0, mulVec_zero]
  rw [relativeEntropyBits_of_supportLE hsupp]
  congr 1
  have hsmul : ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) =
      algebraMap ℝ (Matrix ι ι ℂ) ((Fintype.card ι : ℝ)⁻¹) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [Complex.real_smul]
  have hcfc : cfc Real.log ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) =
      (Real.log (Fintype.card ι : ℝ)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [hsmul, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [Complex.real_smul]
  rw [relativeEntropyBitsReal, relativeEntropyReal, hcfc, Matrix.mul_sub, trace_sub,
    Complex.sub_re, Matrix.mul_smul, Matrix.mul_one, trace_smul, hρ.trace_eq_one,
    smul_eq_mul, mul_one, Complex.ofReal_re, Real.log_inv, sub_neg_eq_add,
    Cslib.Quantum.vonNeumannEntropy, Real.logb]
  ring

end EntropyBits

/-! ### Separable states and entanglement entropy (Section 2.1, Definition `def:entent`) -/

section SeparableAndEntanglement

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A bipartite matrix is a product density matrix `ρ_A ⊗ₖ ρ_B`. -/
def IsProductState (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  ∃ (ρA : Matrix ι ι ℂ) (ρB : Matrix κ κ ℂ),
    IsDensityMatrix ρA ∧ IsDensityMatrix ρB ∧ ρ = ρA ⊗ₖ ρB

/-- Characterisation of `IsProductState`. -/
theorem isProductState_iff {ρ : Matrix (ι × κ) (ι × κ) ℂ} :
    IsProductState ρ ↔
      ∃ (ρA : Matrix ι ι ℂ) (ρB : Matrix κ κ ℂ),
        IsDensityMatrix ρA ∧ IsDensityMatrix ρB ∧ ρ = ρA ⊗ₖ ρB := by
  rfl

/-- The set of bipartite separable states (Section 2.1 of `arXiv:2504.15025`): convex combinations
of product density matrices `∑ i, p i • (ρ_A i ⊗ₖ ρ_B i)`. -/
noncomputable def separableStates (α β : Type*) [Fintype α] [Fintype β] :
    Set (Matrix (α × β) (α × β) ℂ) :=
  convexHull ℝ {ρ | IsProductState ρ}

/-- Characterisation of `separableStates` as the convex hull of product states. -/
theorem separableStates_eq_convexHull :
    separableStates ι κ = convexHull ℝ {ρ : Matrix (ι × κ) (ι × κ) ℂ | IsProductState ρ} := by
  rfl

/-- Predicate stating that `ρ` is a separable bipartite state. -/
def IsSeparable (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  ρ ∈ separableStates ι κ

/-- Membership equivalence for `IsSeparable`. -/
theorem isSeparable_iff_mem_separableStates {ρ : Matrix (ι × κ) (ι × κ) ℂ} :
    IsSeparable ρ ↔ ρ ∈ separableStates ι κ := by
  rfl

theorem isSeparable_kronecker {ρA : Matrix ι ι ℂ} {ρB : Matrix κ κ ℂ}
    (hA : IsDensityMatrix ρA) (hB : IsDensityMatrix ρB) :
    IsSeparable (ρA ⊗ₖ ρB) :=
  subset_convexHull ℝ _ ⟨ρA, ρB, hA, hB, rfl⟩

theorem convex_separableStates : Convex ℝ (separableStates ι κ) :=
  convex_convexHull ℝ _

theorem isDensityMatrix_kronecker {ρA : Matrix ι ι ℂ} {ρB : Matrix κ κ ℂ}
    (hA : IsDensityMatrix ρA) (hB : IsDensityMatrix ρB) :
    IsDensityMatrix (ρA ⊗ₖ ρB) := by
  refine ⟨hA.posSemidef.kronecker hB.posSemidef, ?_⟩
  rw [trace_kronecker, hA.trace_eq_one, hB.trace_eq_one, mul_one]

theorem isDensityMatrix_of_isSeparable {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsSeparable ρ) :
    IsDensityMatrix ρ := by
  have hconv : Convex ℝ {σ : Matrix (ι × κ) (ι × κ) ℂ | IsDensityMatrix σ} := by
    intro σ₁ h₁ σ₂ h₂ a b ha hb hab
    refine ⟨(h₁.posSemidef.smul ha).add (h₂.posSemidef.smul hb), ?_⟩
    rw [trace_add, trace_smul, trace_smul, h₁.trace_eq_one, h₂.trace_eq_one]
    simp only [Complex.real_smul, mul_one]
    exact_mod_cast hab
  have hsub : {σ : Matrix (ι × κ) (ι × κ) ℂ | IsProductState σ} ⊆
      {σ | IsDensityMatrix σ} := by
    rintro _ ⟨ρA, ρB, hA, hB, rfl⟩
    exact isDensityMatrix_kronecker hA hB
  exact (convexHull_min hsub hconv) hρ

theorem isDensityMatrix_of_mem_separableStates {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ ∈ separableStates ι κ) :
    IsDensityMatrix ρ :=
  isDensityMatrix_of_isSeparable (isSeparable_iff_mem_separableStates.mpr hρ)

/-- Reindexing a density matrix by an equivalence preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Matrix.reindex e e ρ) := by
  refine ⟨hρ.posSemidef.submatrix e.symm, ?_⟩
  have htr : (Matrix.reindex e e ρ).trace = ρ.trace := by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
      e.symm.sum_comp fun i : α => ρ i i
  rw [htr, hρ.trace_eq_one]

/-- Partial trace over the right subsystem preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_partialTraceRight {α β : Type*} [Fintype α] [Fintype β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Cslib.Quantum.partialTraceRight ρ) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [IsHermitian]
      ext a b
      simp only [conjTranspose_apply, Cslib.Quantum.partialTraceRight_apply, star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hh := congrFun (congrFun hρ.posSemidef.isHermitian.eq (a, k)) (b, k)
      simpa [conjTranspose_apply] using hh
    · have hsum : star x ⬝ᵥ (Cslib.Quantum.partialTraceRight ρ *ᵥ x) =
          ∑ k : β, star (fun p : α × β => if p.2 = k then x p.1 else (0 : ℂ)) ⬝ᵥ
            (ρ *ᵥ fun p : α × β => if p.2 = k then x p.1 else (0 : ℂ)) := by
        symm
        have hterm : ∀ k : β,
            star (fun p : α × β => if p.2 = k then x p.1 else (0 : ℂ)) ⬝ᵥ
              (ρ *ᵥ fun p : α × β => if p.2 = k then x p.1 else (0 : ℂ)) =
            ∑ a : α, ∑ b : α, star (x a) * ρ (a, k) (b, k) * x b := by
          intro k
          simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single k]
            · simp only [↓reduceIte]; ring
            · intro l _ hlk; simp [hlk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          · intro l _ hlk; simp [hlk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        simp_rw [hterm]
        rw [Finset.sum_comm]
        simp only [dotProduct, mulVec, Pi.star_apply, Cslib.Quantum.partialTraceRight_apply,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      exact Finset.sum_nonneg fun k _ => hρ.posSemidef.dotProduct_mulVec_nonneg _
  · rw [Cslib.Quantum.trace_partialTraceRight, hρ.trace_eq_one]

/-- The maximally mixed state `(|ι × κ|⁻¹) • 1` is separable. -/
theorem isSeparable_maximallyMixed [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] :
    IsSeparable ((Fintype.card (ι × κ) : ℂ)⁻¹ • (1 : Matrix (ι × κ) (ι × κ) ℂ)) := by
  have hA : IsDensityMatrix ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) := by
    refine ⟨?_, ?_⟩
    · have h1 : ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) =
          ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [h1]
      exact PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
    · rw [trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀]
      exact_mod_cast Fintype.card_ne_zero
  have hB : IsDensityMatrix ((Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) := by
    refine ⟨?_, ?_⟩
    · have h1 : ((Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) =
          ((Fintype.card κ : ℝ)⁻¹ : ℝ) • (1 : Matrix κ κ ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [h1]
      exact PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
    · rw [trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀]
      exact_mod_cast Fintype.card_ne_zero
  have hEq : ((Fintype.card (ι × κ) : ℂ)⁻¹ • (1 : Matrix (ι × κ) (ι × κ) ℂ)) =
      ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) ⊗ₖ
        ((Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) := by
    rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, Fintype.card_prod,
      Nat.cast_mul, mul_inv]
  rw [hEq]
  exact isSeparable_kronecker hA hB

/-- **Entanglement entropy** (Definition `def:entent`, `main.tex:258–265`):
`E_{A/B}(ρ_{AB}) := S(Tr_B ρ_{AB})`. -/
noncomputable def entanglementEntropy [DecidableEq ι]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ)

/-- Equation lemma for `entanglementEntropy`. -/
theorem entanglementEntropy_eq [DecidableEq ι] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    entanglementEntropy ρ =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) := by
  rfl

/-- For any bipartite pure state `|ψ⟩⟨ψ|_{AB}`, the entanglement entropy agrees on both marginals:
`E_{A/B}(|ψ⟩⟨ψ|) = S(ρ_A) = S(ρ_B)` (Definition `def:entent`). -/
theorem entanglementEntropy_pureState_eq_left [DecidableEq ι] [DecidableEq κ]
    (ψ : EuclideanSpace ℂ (ι × κ)) :
    entanglementEntropy (pureState ψ) =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (pureState ψ)) :=
  vonNeumannEntropy_partialTrace_pureState_eq ψ

/-- The Bell state `|Φ⟩` has entanglement entropy `1` bit. -/
theorem entanglementEntropy_bell :
    entanglementEntropy (pureState bell) = 1 := by
  rw [entanglementEntropy, bell_eq_maxEntangled, partialTraceRight_pureState_maxEntangled,
    vonNeumannEntropy_maximallyMixed]
  simp

end SeparableAndEntanglement

/-! ### Tensor powers of density matrices, fidelity, and relative entropy -/

section TensorPowers

/-- Conjugate transpose commutes with `Matrix.kroneckerPower`. -/
theorem conjTranspose_kroneckerPower {ι μ : Type*} [Fintype μ] (A : Matrix ι ι ℂ) :
    (A.kroneckerPower μ)ᴴ = Aᴴ.kroneckerPower μ := by
  ext v u
  simp [conjTranspose_apply, kroneckerPower_apply]

/-- Trace of a Kronecker power equals the power of the trace. -/
theorem trace_kroneckerPower {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    (A : Matrix ι ι ℂ) :
    (A.kroneckerPower μ).trace = A.trace ^ Fintype.card μ := by
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [kroneckerPower_apply]
  rw [← Fintype.prod_sum (fun _ : μ => fun x : ι => A x x), Finset.prod_const, Finset.card_univ]

/-- Kronecker power of a Hermitian matrix is Hermitian. -/
theorem isHermitian_kroneckerPower {ι μ : Type*} [Fintype μ] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (A.kroneckerPower μ).IsHermitian := by
  rw [IsHermitian, conjTranspose_kroneckerPower, hA.eq]

/-- Kronecker power of a unitary matrix is unitary. -/
theorem kroneckerPower_mem_unitaryGroup {ι μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [DecidableEq μ] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    U.kroneckerPower μ ∈ unitaryGroup (μ → ι) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kroneckerPower,
    ← kroneckerPower_mul, show U * Uᴴ = 1 from mem_unitaryGroup_iff.mp hU, kroneckerPower_one]

/-- Kronecker power of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_kroneckerPower {ι μ : Type*} [Finite ι] [Fintype μ]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (A.kroneckerPower μ).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)
  have hDD : Dᴴ * D = diagonal fun i => (hA.isHermitian.eigenvalues i : ℂ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [D, Matrix.mul_apply, conjTranspose_apply, diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    · simp only [D, Matrix.mul_apply, conjTranspose_apply, diagonal_apply, h, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i <;> simp [hk, h]
  have hAeq : A = (D * Uᴴ)ᴴ * (D * Uᴴ) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Dᴴ D Uᴴ, hDD, ← Matrix.mul_assoc]
    have hspec := hA.isHermitian.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hspec
  rw [hAeq, kroneckerPower_mul, ← conjTranspose_kroneckerPower]
  exact posSemidef_conjTranspose_mul_self _

/-- Kronecker power of a density matrix is a density matrix. -/
theorem isDensityMatrix_kroneckerPower {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq μ]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ρ.kroneckerPower μ) :=
  ⟨posSemidef_kroneckerPower hρ.posSemidef, by
    rw [trace_kroneckerPower, hρ.trace_eq_one, one_pow]⟩

/-- Trace norm is multiplicative under `Matrix.kroneckerPower`. -/
theorem traceNorm_kroneckerPower {ι μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [DecidableEq μ] (A : Matrix ι ι ℂ) :
    (A.kroneckerPower μ).traceNorm = A.traceNorm ^ Fintype.card μ := by
  unfold Matrix.traceNorm
  have hS : (CFC.sqrt (Aᴴ * A)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((Aᴴ * A).kroneckerPower μ) = (CFC.sqrt (Aᴴ * A)).kroneckerPower μ :=
    CFC.sqrt_unique
      (by rw [← kroneckerPower_mul,
        CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg])
      (posSemidef_kroneckerPower hS).nonneg
  rw [conjTranspose_kroneckerPower, ← kroneckerPower_mul, hsqrt, trace_kroneckerPower]
  have him : (CFC.sqrt (Aᴴ * A)).trace.im = 0 := (Complex.nonneg_iff.mp hS.trace_nonneg).2.symm
  have htr : (CFC.sqrt (Aᴴ * A)).trace = ((CFC.sqrt (Aᴴ * A)).trace.re : ℂ) :=
    Complex.ext rfl him
  rw [htr, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]

/-- Root fidelity is multiplicative under `Matrix.kroneckerPower`. -/
theorem rootFidelity_kroneckerPower {ι μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [DecidableEq μ] {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity (ρ.kroneckerPower μ) (σ.kroneckerPower μ) =
      (rootFidelity ρ σ) ^ Fintype.card μ := by
  have hsqrtρ : CFC.sqrt (ρ.kroneckerPower μ) = (CFC.sqrt ρ).kroneckerPower μ :=
    CFC.sqrt_unique (by rw [← kroneckerPower_mul, CFC.sqrt_mul_sqrt_self _ hρ.nonneg])
      (posSemidef_kroneckerPower (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ))).nonneg
  have hsqrtσ : CFC.sqrt (σ.kroneckerPower μ) = (CFC.sqrt σ).kroneckerPower μ :=
    CFC.sqrt_unique (by rw [← kroneckerPower_mul, CFC.sqrt_mul_sqrt_self _ hσ.nonneg])
      (posSemidef_kroneckerPower (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ))).nonneg
  unfold rootFidelity
  rw [hsqrtρ, hsqrtσ, ← kroneckerPower_mul, traceNorm_kroneckerPower]

/-- Squared fidelity is multiplicative under `Matrix.kroneckerPower`. -/
theorem fidelity_kroneckerPower {ι μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [DecidableEq μ] {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity (ρ.kroneckerPower μ) (σ.kroneckerPower μ) =
      (fidelity ρ σ) ^ Fintype.card μ := by
  rw [fidelity, fidelity, rootFidelity_kroneckerPower hρ hσ, ← pow_mul, mul_comm, pow_mul]

/-- Canonical equivalence `(μ → ι × κ) ≃ (μ → ι) × (μ → κ)` splitting a tensor power of bipartite
indices into left and right subsystems. -/
@[expose] def arrowProdSplitEquiv (ι κ μ : Type*) : (μ → ι × κ) ≃ (μ → ι) × (μ → κ) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p := fun i => (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem arrowProdSplitEquiv_apply {ι κ μ : Type*} (f : μ → ι × κ) :
    arrowProdSplitEquiv ι κ μ f = (fun i => (f i).1, fun i => (f i).2) := by
  rfl

theorem arrowProdSplitEquiv_symm_apply {ι κ μ : Type*} (p : (μ → ι) × (μ → κ)) (i : μ) :
    (arrowProdSplitEquiv ι κ μ).symm p i = (p.1 i, p.2 i) := by
  rfl

/-- Partial trace over the right factor commutes with `Matrix.kroneckerPower` up to
`arrowProdSplitEquiv`. -/
theorem partialTraceRight_reindex_kroneckerPower {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq μ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Cslib.Quantum.partialTraceRight
      (Matrix.reindex (arrowProdSplitEquiv ι κ μ) (arrowProdSplitEquiv ι κ μ)
        (ρ.kroneckerPower μ)) =
      (Cslib.Quantum.partialTraceRight ρ).kroneckerPower μ := by
  ext v u
  simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    kroneckerPower_apply]
  change ∑ k : μ → κ, ∏ i : μ, ρ (v i, k i) (u i, k i) =
    ∏ i : μ, ∑ k : κ, ρ (v i, k) (u i, k)
  exact (Fintype.prod_sum (fun i k => ρ (v i, k) (u i, k))).symm

/-- Additivity of quantum relative entropy (in nats) under Kronecker products of density
matrices. -/
theorem relativeEntropy_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ₁ σ₁ : Matrix ι ι ℂ} {ρ₂ σ₂ : Matrix κ κ ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hσ₁ : IsDensityMatrix σ₁)
    (hρ₂ : IsDensityMatrix ρ₂) (hσ₂ : IsDensityMatrix σ₂) :
    Cslib.Quantum.relativeEntropy (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
      Cslib.Quantum.relativeEntropy ρ₁ σ₁ + Cslib.Quantum.relativeEntropy ρ₂ σ₂ := by
  have hσ₁_herm := hσ₁.posSemidef.isHermitian
  have hσ₂_herm := hσ₂.posSemidef.isHermitian
  have hsupp_iff : SupportLE (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) ↔ SupportLE ρ₁ σ₁ ∧ SupportLE ρ₂ σ₂ := by
    constructor
    · intro h
      have hρ₂_ne : ρ₂ ≠ 0 := fun h0 => by
        have := hρ₂.trace_eq_one; rw [h0, trace_zero] at this; exact zero_ne_one this
      have hρ₁_ne : ρ₁ ≠ 0 := fun h0 => by
        have := hρ₁.trace_eq_one; rw [h0, trace_zero] at this; exact zero_ne_one this
      obtain ⟨j₂, k₂, hρ₂jk⟩ : ∃ j k, ρ₂ j k ≠ 0 := by
        by_contra hall; push Not at hall; exact hρ₂_ne (Matrix.ext hall)
      obtain ⟨j₁, k₁, hρ₁jk⟩ : ∃ j k, ρ₁ j k ≠ 0 := by
        by_contra hall; push Not at hall; exact hρ₁_ne (Matrix.ext hall)
      refine ⟨fun v hv => ?_, fun w hw => ?_⟩
      · let x : ι × κ → ℂ := fun p => v p.1 * (if p.2 = k₂ then 1 else 0)
        have hx : (σ₁ ⊗ₖ σ₂) *ᵥ x = 0 := by
          ext ⟨a, b⟩
          simp only [mulVec, dotProduct, kroneckerMap_apply, x, Pi.zero_apply,
            Fintype.sum_prod_type]
          calc
            ∑ i : ι, ∑ k : κ, σ₁ a i * σ₂ b k * (v i * if k = k₂ then 1 else 0)
              = (∑ i : ι, σ₁ a i * v i) * σ₂ b k₂ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single k₂]
                · simp; ring
                · intro k _ hk; simp [hk]
                · intro hk; exact absurd (Finset.mem_univ k₂) hk
            _ = 0 := by rw [show ∑ i : ι, σ₁ a i * v i = 0 from congrFun hv a, zero_mul]
        have hres := h x hx
        ext a
        have ha := congrFun hres (a, j₂)
        simp only [mulVec, dotProduct, kroneckerMap_apply, x, Pi.zero_apply,
          Fintype.sum_prod_type] at ha ⊢
        have hfact : ∑ i : ι, ∑ k : κ, ρ₁ a i * ρ₂ j₂ k * (v i * if k = k₂ then 1 else 0) =
            (∑ i : ι, ρ₁ a i * v i) * ρ₂ j₂ k₂ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single k₂]
          · simp; ring
          · intro k _ hk; simp [hk]
          · intro hk; exact absurd (Finset.mem_univ k₂) hk
        rw [hfact, mul_eq_zero] at ha
        exact ha.resolve_right hρ₂jk
      · let x : ι × κ → ℂ := fun p => (if p.1 = k₁ then 1 else 0) * w p.2
        have hx : (σ₁ ⊗ₖ σ₂) *ᵥ x = 0 := by
          ext ⟨a, b⟩
          simp only [mulVec, dotProduct, kroneckerMap_apply, x, Pi.zero_apply,
            Fintype.sum_prod_type]
          calc
            ∑ i : ι, ∑ k : κ, σ₁ a i * σ₂ b k * ((if i = k₁ then 1 else 0) * w k)
              = σ₁ a k₁ * ∑ k : κ, σ₂ b k * w k := by
                rw [Finset.sum_eq_single k₁]
                · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp; ring
                · intro i _ hi; simp [hi]
                · intro hk; exact absurd (Finset.mem_univ k₁) hk
            _ = 0 := by rw [show ∑ k : κ, σ₂ b k * w k = 0 from congrFun hw b, mul_zero]
        have hres := h x hx
        ext b
        have hb := congrFun hres (j₁, b)
        simp only [mulVec, dotProduct, kroneckerMap_apply, x, Pi.zero_apply,
          Fintype.sum_prod_type] at hb ⊢
        have hfact : ∑ i : ι, ∑ k : κ, ρ₁ j₁ i * ρ₂ b k * ((if i = k₁ then 1 else 0) * w k) =
            ρ₁ j₁ k₁ * ∑ k : κ, ρ₂ b k * w k := by
          rw [Finset.sum_eq_single k₁]
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp; ring
          · intro i _ hi; simp [hi]
          · intro hk; exact absurd (Finset.mem_univ k₁) hk
        rw [hfact, mul_eq_zero] at hb
        exact hb.resolve_left hρ₁jk
    · rintro ⟨hs₁, hs₂⟩ x hx
      let U₁ : Matrix ι ι ℂ := hσ₁_herm.eigenvectorUnitary
      let U₂ : Matrix κ κ ℂ := hσ₂_herm.eigenvectorUnitary
      let U : Matrix (ι × κ) (ι × κ) ℂ := U₁ ⊗ₖ U₂
      have hU₁_mul : U₁ * U₁ᴴ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hσ₁_herm.eigenvectorUnitary
      have hU₂_mul : U₂ * U₂ᴴ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hσ₂_herm.eigenvectorUnitary
      have hU₁_star : U₁ᴴ * U₁ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hσ₁_herm.eigenvectorUnitary
      have hU₂_star : U₂ᴴ * U₂ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hσ₂_herm.eigenvectorUnitary
      have hU : U * Uᴴ = 1 := by
        rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU₁_mul, hU₂_mul, one_kronecker_one]
      have hUh : Uᴴ * U = 1 := by
        rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU₁_star, hU₂_star, one_kronecker_one]
      let y : ι × κ → ℂ := Uᴴ *ᵥ x
      have hxy : x = U *ᵥ y := by rw [mulVec_mulVec, hU, one_mulVec]
      let D12 : Matrix (ι × κ) (ι × κ) ℂ := diagonal fun p : ι × κ =>
        ((hσ₁_herm.eigenvalues p.1 * hσ₂_herm.eigenvalues p.2 : ℝ) : ℂ)
      have hD : (σ₁ ⊗ₖ σ₂) * U = U * D12 := by
        have h1 : σ₁ * U₁ = U₁ * diagonal (fun i => (hσ₁_herm.eigenvalues i : ℂ)) := by
          conv_lhs => rw [hσ₁_herm.spectral_theorem]
          change (U₁ * diagonal (fun i => (hσ₁_herm.eigenvalues i : ℂ)) * U₁ᴴ) * U₁ = _
          rw [Matrix.mul_assoc, hU₁_star, Matrix.mul_one]
        have h2 : σ₂ * U₂ = U₂ * diagonal (fun j => (hσ₂_herm.eigenvalues j : ℂ)) := by
          conv_lhs => rw [hσ₂_herm.spectral_theorem]
          change (U₂ * diagonal (fun j => (hσ₂_herm.eigenvalues j : ℂ)) * U₂ᴴ) * U₂ = _
          rw [Matrix.mul_assoc, hU₂_star, Matrix.mul_one]
        rw [← mul_kronecker_mul, h1, h2, mul_kronecker_mul]
        congr 1
        ext ⟨i, j⟩ ⟨i', j'⟩
        by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [D12, kroneckerMap_apply, hi, hj]
      have hy_zero : ∀ p : ι × κ,
          hσ₁_herm.eigenvalues p.1 * hσ₂_herm.eigenvalues p.2 ≠ 0 → y p = 0 := by
        intro p hp
        have hUy : D12 *ᵥ y = 0 := by
          calc
            D12 *ᵥ y = (Uᴴ * U * D12) *ᵥ y := by rw [hUh, Matrix.one_mul]
            _ = Uᴴ *ᵥ ((U * D12) *ᵥ y) := by rw [Matrix.mul_assoc, ← mulVec_mulVec]
            _ = Uᴴ *ᵥ (((σ₁ ⊗ₖ σ₂) * U) *ᵥ y) := by rw [← hD]
            _ = Uᴴ *ᵥ ((σ₁ ⊗ₖ σ₂) *ᵥ x) := by rw [← mulVec_mulVec, ← hxy]
            _ = 0 := by rw [hx, mulVec_zero]
        have hp' := congrFun hUy p
        simp only [D12, mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hp'
        exact hp'.resolve_left (by exact_mod_cast hp)
      have hρU : ∀ p : ι × κ, y p ≠ 0 → (ρ₁ ⊗ₖ ρ₂) *ᵥ (fun q => U q p) = 0 := by
        intro ⟨i, j⟩ hyp
        have hmul0 : hσ₁_herm.eigenvalues i * hσ₂_herm.eigenvalues j = 0 := by
          by_contra hne; exact hyp (hy_zero (i, j) hne)
        rcases mul_eq_zero.mp hmul0 with hi | hj
        · have hσ₁u : σ₁ *ᵥ (fun a => U₁ a i) = 0 := by
            have h0 := hσ₁_herm.mulVec_eigenvectorBasis i
            rw [hi, zero_smul] at h0
            simpa [U₁, IsHermitian.eigenvectorUnitary_apply] using h0
          have hρ₁u : ρ₁ *ᵥ (fun a => U₁ a i) = 0 := hs₁ _ hσ₁u
          ext ⟨a, b⟩
          simp only [mulVec, dotProduct, kroneckerMap_apply, U, Pi.zero_apply,
            Fintype.sum_prod_type]
          calc
            ∑ a' : ι, ∑ b' : κ, ρ₁ a a' * ρ₂ b b' * (U₁ a' i * U₂ b' j)
              = (∑ a' : ι, ρ₁ a a' * U₁ a' i) * (∑ b' : κ, ρ₂ b b' * U₂ b' j) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b' _ => by ring
            _ = 0 := by rw [show ∑ a' : ι, ρ₁ a a' * U₁ a' i = 0 from congrFun hρ₁u a, zero_mul]
        · have hσ₂v : σ₂ *ᵥ (fun b => U₂ b j) = 0 := by
            have h0 := hσ₂_herm.mulVec_eigenvectorBasis j
            rw [hj, zero_smul] at h0
            simpa [U₂, IsHermitian.eigenvectorUnitary_apply] using h0
          have hρ₂v : ρ₂ *ᵥ (fun b => U₂ b j) = 0 := hs₂ _ hσ₂v
          ext ⟨a, b⟩
          simp only [mulVec, dotProduct, kroneckerMap_apply, U, Pi.zero_apply,
            Fintype.sum_prod_type]
          calc
            ∑ a' : ι, ∑ b' : κ, ρ₁ a a' * ρ₂ b b' * (U₁ a' i * U₂ b' j)
              = (∑ a' : ι, ρ₁ a a' * U₁ a' i) * (∑ b' : κ, ρ₂ b b' * U₂ b' j) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b' _ => by ring
            _ = 0 := by rw [show ∑ b' : κ, ρ₂ b b' * U₂ b' j = 0 from congrFun hρ₂v b, mul_zero]
      rw [hxy]
      ext q
      simp only [mulVec, dotProduct, Pi.zero_apply]
      calc
        ∑ r : ι × κ, (ρ₁ ⊗ₖ ρ₂) q r * ∑ p : ι × κ, U r p * y p
          = ∑ p : ι × κ, y p * ∑ r : ι × κ, (ρ₁ ⊗ₖ ρ₂) q r * U r p := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := Finset.sum_eq_zero fun p _ => by
            by_cases hyp : y p = 0
            · simp [hyp]
            · have := congrFun (hρU p hyp) q
              simp only [mulVec, dotProduct, Pi.zero_apply] at this
              rw [this, mul_zero]
  by_cases hs : SupportLE ρ₁ σ₁ ∧ SupportLE ρ₂ σ₂
  · rcases hs with ⟨hs₁, hs₂⟩
    have hs12 : SupportLE (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) := hsupp_iff.mpr ⟨hs₁, hs₂⟩
    rw [relativeEntropy_of_supportLE hs12, relativeEntropy_of_supportLE hs₁,
      relativeEntropy_of_supportLE hs₂, ← WithTop.coe_add]
    congr 1
    have htr_cfc_log : ∀ (A₁ B₁ : Matrix ι ι ℂ) (A₂ B₂ : Matrix κ κ ℂ),
        IsDensityMatrix A₁ → IsDensityMatrix B₁ → IsDensityMatrix A₂ → IsDensityMatrix B₂ →
        SupportLE A₁ B₁ → SupportLE A₂ B₂ →
        ((A₁ ⊗ₖ A₂) * cfc Real.log (B₁ ⊗ₖ B₂)).trace.re =
          (A₁ * cfc Real.log B₁).trace.re + (A₂ * cfc Real.log B₂).trace.re := by
      intro A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂ hAB₁ hAB₂
      let hB₁' := hB₁.posSemidef.isHermitian
      let hB₂' := hB₂.posSemidef.isHermitian
      let U₁ : Matrix ι ι ℂ := hB₁'.eigenvectorUnitary
      let U₂ : Matrix κ κ ℂ := hB₂'.eigenvectorUnitary
      let D₁ : Matrix ι ι ℂ := diagonal fun i => (hB₁'.eigenvalues i : ℂ)
      let D₂ : Matrix κ κ ℂ := diagonal fun j => (hB₂'.eigenvalues j : ℂ)
      have hU₁_star : U₁ᴴ * U₁ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hB₁'.eigenvectorUnitary
      have hU₂_star : U₂ᴴ * U₂ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hB₂'.eigenvectorUnitary
      have hU₁_mul : U₁ * U₁ᴴ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hB₁'.eigenvectorUnitary
      have hU₂_mul : U₂ * U₂ᴴ = 1 := by
        simpa only [Unitary.coe_star, star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hB₂'.eigenvectorUnitary
      have hU : (U₁ ⊗ₖ U₂)ᴴ * (U₁ ⊗ₖ U₂) = 1 := by
        rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU₁_star, hU₂_star, one_kronecker_one]
      have hB12 : B₁ ⊗ₖ B₂ = (U₁ ⊗ₖ U₂) * (D₁ ⊗ₖ D₂) * (U₁ ⊗ₖ U₂)ᴴ := by
        conv_lhs => rw [hB₁'.spectral_theorem, hB₂'.spectral_theorem]
        change (U₁ * D₁ * U₁ᴴ) ⊗ₖ (U₂ * D₂ * U₂ᴴ) = _
        rw [conjTranspose_kronecker, mul_kronecker_mul, mul_kronecker_mul]
      have hD12 : D₁ ⊗ₖ D₂ = diagonal fun p : ι × κ =>
          ((hB₁'.eigenvalues p.1 * hB₂'.eigenvalues p.2 : ℝ) : ℂ) := by
        ext ⟨i, j⟩ ⟨i', j'⟩
        by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [D₁, D₂, kroneckerMap_apply, hi, hj]
      have hcfc_diag : ∀ (d : ι × κ → ℝ),
          cfc Real.log (diagonal fun i => (d i : ℂ)) =
            diagonal fun i => (Real.log (d i) : ℂ) := by
        intro d
        have hhd : (diagonal fun i => (d i : ℂ)).IsHermitian := by
          rw [IsHermitian, diagonal_conjTranspose]; ext i j; by_cases h : i = j <;> simp [h]
        have hT : (spectrum ℝ (diagonal fun i => (d i : ℂ)) ∪ Set.range d).Finite :=
          (diagonal fun i => (d i : ℂ)).finite_real_spectrum.union (Set.finite_range d)
        let P := Lagrange.interpolate hT.toFinset id Real.log
        have hp : ∀ r ∈ spectrum ℝ (diagonal fun i => (d i : ℂ)) ∪ Set.range d,
            P.eval r = Real.log r :=
          fun r hr => Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _)
            (hT.mem_toFinset.mpr hr)
        have hc : cfc Real.log (diagonal fun i => (d i : ℂ)) =
            Polynomial.aeval (diagonal fun i => (d i : ℂ)) P := by
          rw [← cfc_polynomial P _ hhd.isSelfAdjoint]
          exact cfc_congr fun r hr => (hp r (Or.inl hr)).symm
        have haeval : ∀ Q : Polynomial ℝ,
            Polynomial.aeval (diagonal fun i => (d i : ℂ)) Q =
              diagonal fun i => ((Q.eval (d i) : ℝ) : ℂ) := by
          intro Q
          induction Q using Polynomial.induction_on' with
          | add p q ihp ihq =>
            rw [map_add, ihp, ihq]; ext i j; by_cases h : i = j <;> simp [h, Polynomial.eval_add]
          | monomial n r =>
            rw [Polynomial.aeval_monomial]; ext i j
            by_cases h : i = j
            · subst h; simp [Algebra.algebraMap_eq_smul_one, diagonal_pow,
                Polynomial.eval_monomial, Complex.real_smul]
            · simp [Algebra.algebraMap_eq_smul_one, diagonal_pow, h]
        rw [hc, haeval P]
        congr 1; funext i
        exact congrArg Complex.ofReal (hp (d i) (Or.inr ⟨i, rfl⟩))
      have hU_mem : U₁ ⊗ₖ U₂ ∈ unitaryGroup (ι × κ) ℂ := by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; exact hU
      let U12 : unitary (Matrix (ι × κ) (ι × κ) ℂ) := ⟨U₁ ⊗ₖ U₂, hU_mem⟩
      have hcfc12 : cfc Real.log (B₁ ⊗ₖ B₂) =
          (U₁ ⊗ₖ U₂) * (diagonal fun p : ι × κ =>
            (Real.log (hB₁'.eigenvalues p.1 * hB₂'.eigenvalues p.2) : ℂ)) * (U₁ ⊗ₖ U₂)ᴴ := by
        rw [hB12, hD12]
        let f12 : ι × κ → ℝ := fun p => hB₁'.eigenvalues p.1 * hB₂'.eigenvalues p.2
        have hhd : (diagonal fun p : ι × κ => (f12 p : ℂ)).IsHermitian := by
          rw [IsHermitian, diagonal_conjTranspose]
          ext p q; by_cases h : p = q <;> simp [h]
        have hmap := StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℂ _ U12) Real.log
          (diagonal fun p : ι × κ => (f12 p : ℂ))
          ((diagonal fun p : ι × κ => (f12 p : ℂ)).finite_real_spectrum.continuousOn _)
          (Unitary.conjStarAlgAut ℂ _ U12).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
          hhd.isSelfAdjoint (hhd.isSelfAdjoint.map _)
        rw [hcfc_diag f12] at hmap
        simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose, U12,
          f12] using hmap.symm
      let C₁ := U₁ᴴ * A₁ * U₁
      let C₂ := U₂ᴴ * A₂ * U₂
      have hC₁_tr : ∑ i : ι, (C₁ i i).re = 1 := by
        have htr : C₁.trace = 1 := by
          dsimp only [C₁]
          rw [trace_mul_cycle, hU₁_mul, Matrix.one_mul, hA₁.trace_eq_one]
        simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re htr
      have hC₂_tr : ∑ j : κ, (C₂ j j).re = 1 := by
        have htr : C₂.trace = 1 := by
          dsimp only [C₂]
          rw [trace_mul_cycle, hU₂_mul, Matrix.one_mul, hA₂.trace_eq_one]
        simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re htr
      have hC₁_zero : ∀ i, hB₁'.eigenvalues i = 0 → C₁ i i = 0 := by
        intro i hi
        have hB₁v : B₁ *ᵥ (fun a => U₁ a i) = 0 := by
          have h0 := hB₁'.mulVec_eigenvectorBasis i
          rw [hi, zero_smul] at h0
          simpa [U₁, IsHermitian.eigenvectorUnitary_apply] using h0
        have hA₁v : A₁ *ᵥ (fun a => U₁ a i) = 0 := hAB₁ _ hB₁v
        change ((U₁ᴴ * A₁) * U₁) i i = 0
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun a _ => by
          have := congrFun hA₁v a
          simp only [mulVec, dotProduct, Pi.zero_apply] at this
          rw [this, mul_zero]
      have hC₂_zero : ∀ j, hB₂'.eigenvalues j = 0 → C₂ j j = 0 := by
        intro j hj
        have hB₂v : B₂ *ᵥ (fun b => U₂ b j) = 0 := by
          have h0 := hB₂'.mulVec_eigenvectorBasis j
          rw [hj, zero_smul] at h0
          simpa [U₂, IsHermitian.eigenvectorUnitary_apply] using h0
        have hA₂v : A₂ *ᵥ (fun b => U₂ b j) = 0 := hAB₂ _ hB₂v
        change ((U₂ᴴ * A₂) * U₂) j j = 0
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun b _ => by
          have := congrFun hA₂v b
          simp only [mulVec, dotProduct, Pi.zero_apply] at this
          rw [this, mul_zero]
      have hC₁_im : ∀ i, (C₁ i i).im = 0 := fun i => by
        have hpsd : C₁.PosSemidef := hA₁.posSemidef.conjTranspose_mul_mul_same U₁
        exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).2.symm
      have hC₂_im : ∀ j, (C₂ j j).im = 0 := fun j => by
        have hpsd : C₂.PosSemidef := hA₂.posSemidef.conjTranspose_mul_mul_same U₂
        exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := j))).2.symm
      have htr1 : (A₁ * cfc Real.log B₁).trace.re =
          ∑ i : ι, (C₁ i i).re * Real.log (hB₁'.eigenvalues i) := by
        rw [hB₁'.cfc_eq Real.log]
        have hEq : (A₁ * hB₁'.cfc Real.log).trace =
            (C₁ * diagonal fun i => (Real.log (hB₁'.eigenvalues i) : ℂ)).trace := by
          simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
            Function.comp_def, RCLike.ofReal_eq_complex_ofReal, C₁]
          rw [← Matrix.mul_assoc A₁, trace_mul_comm _ U₁ᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        rw [hEq]
        simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have htr2 : (A₂ * cfc Real.log B₂).trace.re =
          ∑ j : κ, (C₂ j j).re * Real.log (hB₂'.eigenvalues j) := by
        rw [hB₂'.cfc_eq Real.log]
        have hEq : (A₂ * hB₂'.cfc Real.log).trace =
            (C₂ * diagonal fun j => (Real.log (hB₂'.eigenvalues j) : ℂ)).trace := by
          simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
            Function.comp_def, RCLike.ofReal_eq_complex_ofReal, C₂]
          rw [← Matrix.mul_assoc A₂, trace_mul_comm _ U₂ᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        rw [hEq]
        simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have htr12 : ((A₁ ⊗ₖ A₂) * cfc Real.log (B₁ ⊗ₖ B₂)).trace.re =
          ∑ p : ι × κ, ((C₁ p.1 p.1).re * (C₂ p.2 p.2).re) *
            Real.log (hB₁'.eigenvalues p.1 * hB₂'.eigenvalues p.2) := by
        rw [hcfc12]
        have hEq : ((A₁ ⊗ₖ A₂) * ((U₁ ⊗ₖ U₂) * (diagonal fun p : ι × κ =>
              (Real.log (hB₁'.eigenvalues p.1 * hB₂'.eigenvalues p.2) : ℂ)) *
              (U₁ ⊗ₖ U₂)ᴴ)).trace =
            ((C₁ ⊗ₖ C₂) * diagonal fun p : ι × κ =>
              (Real.log (hB₁'.eigenvalues p.1 * hB₂'.eigenvalues p.2) : ℂ)).trace := by
          rw [← Matrix.mul_assoc (A₁ ⊗ₖ A₂), trace_mul_comm _ (U₁ ⊗ₖ U₂)ᴴ, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
        rw [hEq]
        simp only [Matrix.trace, Matrix.diag_apply, mul_diagonal, kroneckerMap_apply,
          Complex.re_sum,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hC₁_im, hC₂_im]
      rw [htr12, htr1, htr2, Fintype.sum_prod_type]
      have hterm : ∀ i j,
          (C₁ i i).re * (C₂ j j).re * Real.log (hB₁'.eigenvalues i * hB₂'.eigenvalues j) =
            (C₁ i i).re * Real.log (hB₁'.eigenvalues i) * (C₂ j j).re +
              (C₁ i i).re * ((C₂ j j).re * Real.log (hB₂'.eigenvalues j)) := by
        intro i j
        by_cases hi : hB₁'.eigenvalues i = 0
        · rw [hC₁_zero i hi]; simp
        · by_cases hj : hB₂'.eigenvalues j = 0
          · rw [hC₂_zero j hj]; simp
          · rw [Real.log_mul hi hj]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hC₁_tr, hC₂_tr,
        mul_one, one_mul]
    have hself12 := htr_cfc_log ρ₁ ρ₁ ρ₂ ρ₂ hρ₁ hρ₁ hρ₂ hρ₂ (SupportLE.refl _) (SupportLE.refl _)
    have hcross12 := htr_cfc_log ρ₁ σ₁ ρ₂ σ₂ hρ₁ hσ₁ hρ₂ hσ₂ hs₁ hs₂
    simp only [relativeEntropyReal, Matrix.mul_sub, trace_sub, Complex.sub_re] at hself12 hcross12 ⊢
    linarith
  · rw [relativeEntropy_of_not_supportLE (mt hsupp_iff.mp hs)]
    rw [not_and_or] at hs
    rcases hs with hs₁ | hs₂
    · rw [relativeEntropy_of_not_supportLE hs₁, WithTop.top_add]
    · rw [relativeEntropy_of_not_supportLE hs₂, WithTop.add_top]

/-- Additivity of base-2 quantum relative entropy under Kronecker products of density matrices. -/
theorem relativeEntropyBits_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ₁ σ₁ : Matrix ι ι ℂ} {ρ₂ σ₂ : Matrix κ κ ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hσ₁ : IsDensityMatrix σ₁)
    (hρ₂ : IsDensityMatrix ρ₂) (hσ₂ : IsDensityMatrix σ₂) :
    relativeEntropyBits (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
      relativeEntropyBits ρ₁ σ₁ + relativeEntropyBits ρ₂ σ₂ := by
  unfold relativeEntropyBits
  rw [relativeEntropy_kronecker hρ₁ hσ₁ hρ₂ hσ₂]
  cases Cslib.Quantum.relativeEntropy ρ₁ σ₁ with
  | top => simp
  | coe a =>
    cases Cslib.Quantum.relativeEntropy ρ₂ σ₂ with
    | top => simp
    | coe b =>
      rw [← WithTop.coe_add, WithTop.map_coe, WithTop.map_coe, WithTop.map_coe, ← WithTop.coe_add]
      congr 1
      exact add_div a b (Real.log 2)

end TensorPowers

end Papers.arxiv_2504_15025
