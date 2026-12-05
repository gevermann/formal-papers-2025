module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralFunction
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_13695.ConesAndAmann
public import Papers.arxiv_2501_13695.MultivariateDiff
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Matrix Determinant, Log-Determinant, Trace Functions, and Weyl/Schatten Monotonicity

Formalization of Corollaries 2, 3, and 4, Hansen's trace example, Remarks 2 and 3 of Section 2,
and Weyl's monotonicity principle and Schatten norm monotonicity from the Appendix of Constantin P.
Niculescu, *Old and New on Strongly Subadditive/Superadditive Functions* (`arXiv:2501.13695`),
under standard Lean axioms:

- `posSemidefCone`, `selfAdjointPosSemidefCone`: positive semidefinite matrix cones.
- **Corollary 2** (`det_mul_trace_inv_mono`, `det_mul_trace_mul_inv_mono`,
  `det_add_add_det_le_det_add_add_det`, `det_isStronglySuperadditiveOn_posSemidefCone`):
  Loewner monotonicity of `U ↦ det U * trace (C U⁻¹)` and strong superadditivity of `Matrix.det`
  on the positive semidefinite cone.
- **Remark 3 & Corollary 3** (`log_det_secondDiffOp_nonpos`,
  `not_log_det_secondDiffOp_nonneg_counterexample`, `log_det_not_subadditive_and_not_superadditive`,
  `log_det_linear_combination_secondDiffOp_nonpos_of_ne_zero`,
  `log_det_linear_combination_secondDiffOp_nonpos`,
  `not_log_det_linear_combination_isSubadditiveOn_pos`,
  `not_log_det_linear_combination_isStronglySubadditiveOn_pos`,
  `not_log_det_linear_combination_isStronglySubadditiveOn_nonneg`,
  `log_det_one_add_linear_combination_isStronglySubadditiveOn`): nonpositivity of second-order
  forward differences of `X ↦ Real.log X.det`, counterexamples to the reversed sign in Remark 3 and
  to subadditivity/strong subadditivity in Corollary 3, and the sharp shifted strong-subadditivity
  repair `w ↦ Real.log (1 + ∑ i, w i • A i).det`.
- **Corollary 4** (`trace_rpow_isStronglySubadditiveOn`, `trace_rpow_isStronglySuperadditiveOn`,
  `traceSpectralFun_rpow_isStronglySubadditiveOn`,
  `traceSpectralFun_rpow_isStronglySuperadditiveOn`): strong subadditivity of `A ↦ trace(A^p)` for
  `p ∈ [0, 1]` and strong superadditivity for `p ∈ [1, 2]` on the positive semidefinite cone.
- **Hansen's trace example** (`hansenDeriv`, `hansenPrimitive`,
  `hansenDeriv_isCompleteBernsteinFunction`, `hansenDeriv_cfc_mono`,
  `hansen_trace_integral_isStronglySuperadditiveOn`): complete Bernstein property and operator
  monotonicity of `t ↦ (1 + t ^ p) ^ p⁻¹` for `p ∈ (0, 1]`, and strong superadditivity of
  `A ↦ (cfc (hansenPrimitive p) A).trace` on `posSemidefCone n`.
- **Remark 2** (`vonNeumannEntropy_isStronglySubadditiveOn`,
  `vonNeumannEntropy_secondDiffOp_nonpos`): strong subadditivity of the von Neumann entropy
  `A ↦ Matrix.vonNeumannEntropy A` on the positive semidefinite cone.
- **Appendix (Weyl & Schatten monotonicity)** (`weyl_eigenvalues_mono`,
  `schatten_rpow_norm_mono`, `schatten_infty_norm_mono`, `schatten_infty_l2_opNorm_mono`):
  Weyl's monotonicity principle for decreasingly ordered eigenvalues and Loewner monotonicity of
  Schatten `p`-norms (`1 ≤ p ≤ ∞`) on `Sym⁺(n, ℝ)`.

## Formalization Notes

- In Section 2, Remark 3 (p. 9), the second-order inequality for `log det` is printed with the
  reversed sign `log det (A + B + C) + log det C ≥ log det (A + C) + log det (B + C)`. For `N = 1`
  and `A = B = C = 1`, the left-hand side is `log 3` while the right-hand side is `log 4 > log 3`
  (`not_log_det_secondDiffOp_nonneg_counterexample`); the true inequality has `≤`
  (`log_det_secondDiffOp_nonpos`).
- In Section 2, Corollary 3 (p. 7), `Φ(x) = log det(∑_{i=1}^n x_i A_i)` is stated to be strongly
  subadditive on `ℝ_+^N` (with dimension typo `N` for `n`). In fact, `Φ` is neither subadditive nor
  strongly subadditive even on `ℝ_{++}^n` (`m = n = 1, A_0 = 1`, `x = y = 1/2` gives
  `Φ(1) = 0 > -2 log 2 = Φ(1/2) + Φ(1/2)`): see
  `not_log_det_linear_combination_isSubadditiveOn_pos`,
  `not_log_det_linear_combination_isStronglySubadditiveOn_pos`, and
  `not_log_det_linear_combination_isStronglySubadditiveOn_nonneg`. What holds is nonpositivity of
  second-order differences away from `0`
  (`log_det_linear_combination_secondDiffOp_nonpos_of_ne_zero`,
  `log_det_linear_combination_secondDiffOp_nonpos`) and strong subadditivity of the shifted
  functional `x ↦ log det(1 + ∑ x_i A_i)` on `ℝ_+^m`
  (`log_det_one_add_linear_combination_isStronglySubadditiveOn`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped MatrixOrder Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2501_13695

/-! ### 1. Positive Semidefinite Matrix Cones -/

section Cones

/-- The convex cone of real `n × n` positive semidefinite matrices `Sym⁺(n, ℝ)`. -/
def posSemidefCone (n : ℕ) : ConvexCone ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.PosSemidef}
  add_mem' _ hA _ hB := hA.add hB
  smul_mem' _ hc _ hA := hA.smul hc.le

/-- Membership in `posSemidefCone n` is `Matrix.PosSemidef`. -/
@[simp]
theorem mem_posSemidefCone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ posSemidefCone n ↔ A.PosSemidef :=
  Iff.rfl

/-- The zero matrix belongs to `posSemidefCone n`. -/
theorem zero_mem_posSemidefCone (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∈ posSemidefCone n :=
  Matrix.PosSemidef.zero

/-- The convex cone of positive semidefinite elements in `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`.
-/
def selfAdjointPosSemidefCone (n : ℕ) :
    ConvexCone ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) where
  carrier := {X | (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef}
  add_mem' x hx y hy := by
    change ((x + y : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ).PosSemidef
    rw [AddSubgroup.coe_add]
    exact hx.add hy
  smul_mem' _ hc _ hX := hX.smul hc.le

/-- Membership in `selfAdjointPosSemidefCone n` is `Matrix.PosSemidef` of the underlying matrix. -/
@[simp]
theorem mem_selfAdjointPosSemidefCone {n : ℕ} {X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} :
    X ∈ selfAdjointPosSemidefCone n ↔ (X : Matrix (Fin n) (Fin n) ℝ).PosSemidef :=
  Iff.rfl

end Cones

section TraceHelpers

private lemma trace_mul_nonneg_of_posSemidef {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Q
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
  have hS_sq : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have htr : (P * Q).trace = (Sᴴ * P * S).trace := by
    calc (P * Q).trace = (P * (S * S)).trace := by rw [hS_sq]
      _ = ((P * S) * S).trace := by rw [Matrix.mul_assoc]
      _ = (S * (P * S)).trace := Matrix.trace_mul_comm (P * S) S
      _ = (Sᴴ * P * S).trace := by rw [hS_herm, Matrix.mul_assoc]
  rw [htr]
  exact (hP.conjTranspose_mul_mul_same S).trace_nonneg

private lemma trace_mul_le_trace_mul_of_le {n : ℕ} {P₁ P₂ Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P₁ ≤ P₂) (hQ : Q.PosSemidef) : (P₁ * Q).trace ≤ (P₂ * Q).trace := by
  have hdiff : 0 ≤ ((P₂ - P₁) * Q).trace :=
    trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp hP) hQ
  rw [Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at hdiff
  exact hdiff

private lemma exists_inv_sqrt_conj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ,
      Tᴴ = T ∧ T * M * T = 1 ∧ T * T = M⁻¹ ∧
      ∀ K : Matrix (Fin n) (Fin n) ℝ, (K + M).det = M.det * (T * K * T + 1).det := by
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
  have hS_pd : S.PosDef := hS_psd.posDef_iff_isUnit.mpr (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  let T : Matrix (Fin n) (Fin n) ℝ := S⁻¹
  let _ : Invertible S := hS_pd.isUnit.invertible
  let _ : Invertible T := hS_pd.inv.isUnit.invertible
  have hTMT : T * M * T = 1 := by
    calc T * M * T = S⁻¹ * (S * S) * S⁻¹ := by rw [← hS_sq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hTT : T * T = M⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc T * T * M = T * (S⁻¹ * (S * S)) := by rw [← hS_sq, Matrix.mul_assoc]
      _ = T * ((S⁻¹ * S) * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.inv_mul_of_invertible]
  have hTdet : T.det * T.det = M.det⁻¹ := by
    rw [← Matrix.det_mul, hTT, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  refine ⟨T, hS_pd.inv.isHermitian.eq, hTMT, hTT, fun K ↦ ?_⟩
  have h1 : (T * K * T + 1).det = M.det⁻¹ * (K + M).det := by
    have hconj : T * (K + M) * T = T * K * T + 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, hTMT]
    rw [← hconj, Matrix.det_mul, Matrix.det_mul]
    calc T.det * (K + M).det * T.det = (T.det * T.det) * (K + M).det := by ring
      _ = M.det⁻¹ * (K + M).det := by rw [hTdet]
  rw [h1, ← mul_assoc, mul_inv_cancel₀ hM.det_pos.ne', one_mul]

/-- **Weyl's monotonicity principle (Appendix)**: if `A, B : Matrix (Fin n) (Fin n) ℝ` are
symmetric (Hermitian) matrices with `A ≤ B` in the Loewner order, then their decreasingly
ordered eigenvalues (`hA.eigenvalues₀`, `hB.eigenvalues₀`) satisfy
`hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i` for every `i : Fin (Fintype.card (Fin n))`. -/
theorem weyl_eigenvalues_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hcard_pos : 0 < Fintype.card (Fin n) := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  let j : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hcard_pos Nat.one_pos⟩
  have hle := hA.le_eigenvalues₀_add hBA.isHermitian (i := i) (j := j) (k := i) (by
    dsimp [j]; omega)
  have hnn : 0 ≤ hBA.isHermitian.eigenvalues₀ j := hBA.eigenvalues₀_nonneg j
  have heq : (hA.add hBA.isHermitian).eigenvalues₀ i = hB.eigenvalues₀ i := by
    have haux : ∀ {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian),
        C = B → hC.eigenvalues₀ i = hB.eigenvalues₀ i := by
      rintro _ _ rfl; rfl
    exact haux (hA.add hBA.isHermitian) (add_sub_cancel A B)
  linarith

private lemma eigenvalues_le_of_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) (i : Fin n) :
    hA.eigenvalues i ≤ hB.eigenvalues i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hAeq : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
    simpa only [e, Equiv.apply_symm_apply] using hA.eigenvalues_apply_equivOfCardEq (e.symm i)
  have hBeq : hB.eigenvalues i = hB.eigenvalues₀ (e.symm i) := by
    simpa only [e, Equiv.apply_symm_apply] using hB.eigenvalues_apply_equivOfCardEq (e.symm i)
  rw [hAeq, hBeq]
  exact weyl_eigenvalues_mono hA hB hAB (e.symm i)

end TraceHelpers

/-! ### 2. Corollary 2: Strong Superadditivity of `Matrix.det` -/

section DetSuperadditivity

/-- **Key determinant-trace monotonicity (Corollary 2)**: if `U, V` are real symmetric positive
definite matrices with `U ≤ V` in the Loewner order, then
`U.det * U⁻¹.trace ≤ V.det * V⁻¹.trace`. -/
theorem det_mul_trace_inv_mono {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosDef) (hUV : U ≤ V) :
    U.det * U⁻¹.trace ≤ V.det * V⁻¹.trace := by
  have hV : V.PosDef := by
    simpa only [add_sub_cancel] using hU.add_posSemidef (Matrix.le_iff.mp hUV)
  have hdet_tr : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef),
      M.det * M⁻¹.trace =
        ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, hM.isHermitian.eigenvalues j := fun {M} hM ↦ by
    have h0 : (0 : ℝ) ∉ spectrum ℝ M := by
      rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro ⟨i, hi⟩
      exact (hM.eigenvalues_pos i).ne' hi
    have htr : M⁻¹.trace = ∑ k : Fin n, (hM.isHermitian.eigenvalues k)⁻¹ := by
      simpa only [zero_smul, sub_zero, RCLike.ofReal_real_eq_id, id_eq] using
        hM.isHermitian.trace_inv_sub_smul_one h0
    rw [hM.isHermitian.det_eq_prod_eigenvalues, htr, Finset.mul_sum]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      mul_comm (hM.isHermitian.eigenvalues k), mul_assoc,
      mul_inv_cancel₀ (hM.eigenvalues_pos k).ne', mul_one]
  rw [hdet_tr hU, hdet_tr hV]
  exact Finset.sum_le_sum fun k _ ↦ Finset.prod_le_prod₀
    (fun j _ ↦ (hU.eigenvalues_pos j).le)
    (fun j _ ↦ eigenvalues_le_of_le hU.isHermitian hV.isHermitian hUV j)

/-- **Weighted determinant-trace monotonicity (Corollary 2)**: if `U, V` are real symmetric
positive definite matrices with `U ≤ V` and `C` is positive semidefinite, then
`U.det * (C * U⁻¹).trace ≤ V.det * (C * V⁻¹).trace`. -/
theorem det_mul_trace_mul_inv_mono {n : ℕ} {U V C : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosDef) (hUV : U ≤ V) (hC : C.PosSemidef) :
    U.det * (C * U⁻¹).trace ≤ V.det * (C * V⁻¹).trace := by
  have hV : V.PosDef := by
    simpa only [add_sub_cancel] using hU.add_posSemidef (Matrix.le_iff.mp hUV)
  have hpd : ∀ {D : Matrix (Fin n) (Fin n) ℝ}, D.PosDef →
      U.det * (D * U⁻¹).trace ≤ V.det * (D * V⁻¹).trace := fun {D} hD ↦ by
    obtain ⟨T, hTh, hTDT, hTT, _⟩ := exists_inv_sqrt_conj hD
    let S : Matrix (Fin n) (Fin n) ℝ := D * T
    have hTS : T * S = 1 := by simp only [S, ← Matrix.mul_assoc, hTDT]
    have hST : S * T = 1 := by
      simp only [S, Matrix.mul_assoc, hTT,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne')]
    have hSS : S * S = D := by
      calc S * S = D * (T * D * T) := by simp only [S, Matrix.mul_assoc]
        _ = D := by rw [hTDT, Matrix.mul_one]
    have hT_inj : Function.Injective T.mulVec := fun x y hxy ↦ by
      simpa only [Matrix.mulVec_mulVec, hST, Matrix.one_mulVec] using congrArg S.mulVec hxy
    have hTdet : T.det * T.det = D.det⁻¹ := by
      rw [← Matrix.det_mul, hTT, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    have hconj : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M.PosDef →
        (T * M * T).det * (T * M * T)⁻¹.trace = D.det⁻¹ * (M.det * (D * M⁻¹).trace) :=
      fun {M} hM ↦ by
        have hinv : (T * M * T)⁻¹ = S * M⁻¹ * S := Matrix.inv_eq_right_inv (by
          calc (T * M * T) * (S * M⁻¹ * S) = T * (M * ((T * S) * M⁻¹)) * S := by
                simp only [Matrix.mul_assoc]
            _ = 1 := by
                rw [hTS, Matrix.one_mul,
                  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
                  Matrix.mul_one, hTS])
        have htr : (T * M * T)⁻¹.trace = (D * M⁻¹).trace := by
          rw [hinv, Matrix.trace_mul_comm (S * M⁻¹) S, ← Matrix.mul_assoc, hSS]
        rw [htr, Matrix.det_mul, Matrix.det_mul, ← hTdet]; ring
    have hUV' : T * U * T ≤ T * V * T := by
      rw [Matrix.le_iff, show T * V * T - T * U * T = Tᴴ * (V - U) * T by
        rw [hTh, Matrix.mul_sub, Matrix.sub_mul]]
      exact (Matrix.le_iff.mp hUV).conjTranspose_mul_mul_same T
    have hle := det_mul_trace_inv_mono
      (by simpa only [hTh] using hU.conjTranspose_mul_mul_same hT_inj) hUV'
    rw [hconj hU, hconj hV] at hle
    exact le_of_mul_le_mul_left hle (inv_pos.mpr hD.det_pos)
  have hlim : ∀ {M : Matrix (Fin n) (Fin n) ℝ},
      Tendsto (fun ε : ℝ ↦ M.det * (C * M⁻¹).trace + ε * (M.det * M⁻¹.trace)) (𝓝[>] 0)
        (𝓝 (M.det * (C * M⁻¹).trace)) := fun {M} ↦ by
    have hcont : Continuous fun ε : ℝ ↦ M.det * (C * M⁻¹).trace + ε * (M.det * M⁻¹.trace) := by
      fun_prop
    simpa only [zero_mul, add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  have h := hpd (by simpa only [add_comm] using (Matrix.PosDef.one.smul hε).add_posSemidef hC)
  simp only [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul, mul_add] at h
  linarith

/-- **Four-matrix determinant inequality on `posSemidefCone n` (Corollary 2)**: for all
`A, B, C ∈ posSemidefCone n`, `det (A + C) + det (B + C) ≤ det (A + B + C) + det C`. -/
theorem det_add_add_det_le_det_add_add_det {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (A + C).det + (B + C).det ≤ (A + B + C).det + C.det := by
  have hpd : ∀ {D : Matrix (Fin n) (Fin n) ℝ}, D.PosDef →
      (A + D).det + (B + D).det ≤ (A + B + D).det + D.det := fun {D} hD ↦ by
    let g : ℝ → ℝ := fun t ↦ (A + D + t • B).det - (D + t • B).det
    have hdet_d : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ), (X + t • B).PosDef →
        HasDerivAt (fun τ : ℝ ↦ (X + τ • B).det)
          ((X + t • B).det * (B * (X + t • B)⁻¹).trace) t := fun X t hXt ↦ by
      rw [Matrix.trace_mul_comm B (X + t • B)⁻¹]
      refine Matrix.hasDerivAt_det_of_entries (fun i j ↦ ?_)
        (isUnit_iff_ne_zero.mpr hXt.det_pos.ne')
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
        ((hasDerivAt_id' t).mul_const (B i j)).const_add (X i j)
    have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g
        ((A + D + t • B).det * (B * (A + D + t • B)⁻¹).trace -
          (D + t • B).det * (B * (D + t • B)⁻¹).trace) t := fun t ht ↦ by
      have hDt : (D + t • B).PosDef := hD.add_posSemidef (hB.smul ht.1)
      have hADt : (A + D + t • B).PosDef := by
        simpa only [add_comm, add_assoc] using hDt.add_posSemidef hA
      exact (hdet_d (A + D) t hADt).sub (hdet_d D t hDt)
    have hmono : MonotoneOn g (Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht' := interior_subset ht
          rw [(hg t ht').deriv, sub_nonneg]
          exact det_mul_trace_mul_inv_mono (hD.add_posSemidef (hB.smul ht'.1))
            (Matrix.le_iff.mpr (by simpa only [add_assoc, add_sub_cancel_right] using hA)) hB
    have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [g, zero_smul, add_zero, one_smul, add_comm D B, add_right_comm A D B] at h01
    linarith
  have hlim : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      Tendsto (fun ε : ℝ ↦ (M + (C + ε • 1)).det) (𝓝[>] 0) (𝓝 (M + C).det) := fun M ↦ by
    have hcont : Continuous fun ε : ℝ ↦ (M + (C + ε • 1)).det :=
      (continuous_const.add
        (continuous_const.add (continuous_id.smul continuous_const))).matrix_det
    simpa only [zero_smul, add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun ε : ℝ ↦ (C + ε • 1).det) (𝓝[>] 0) (𝓝 C.det) := by
    simpa only [zero_add] using hlim 0
  refine le_of_tendsto_of_tendsto ((hlim A).add (hlim B)) ((hlim (A + B)).add hlim0)
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      hpd (by simpa only [add_comm] using (Matrix.PosDef.one.smul hε).add_posSemidef hC))

/-- **Corollary 2** (Zhang, Sec. 7.2, Ex. 36): for every `n ≥ 1`, `Matrix.det` is strongly
superadditive on the positive semidefinite cone `posSemidefCone n`. (Note that for `n = 0`,
`(0 : Matrix (Fin 0) (Fin 0) ℝ).det = 1 > 0`, whereas the second-order inequality
`det_add_add_det_le_det_add_add_det` holds for all `n : ℕ`.) -/
theorem det_isStronglySuperadditiveOn_posSemidefCone {n : ℕ} (hn : 0 < n) :
    IsStronglySuperadditiveOn (posSemidefCone n) Matrix.det := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_posSemidefCone n)]
  refine ⟨?_, fun A B C hA hB hC ↦ det_add_add_det_le_det_add_add_det hA hB hC⟩
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [Matrix.det_zero]

end DetSuperadditivity

/-! ### 3. Remark 3 and Corollary 3: Log-Determinant Second Differences -/

section LogDet

/-- **Remark 3 (corrected second-order inequality)**: for `A, B, C : Matrix (Fin n) (Fin n) ℝ`
with `A.PosSemidef`, `B.PosSemidef`, and `C.PosDef`,
`Real.log (A + B + C).det + Real.log C.det ≤ Real.log (A + C).det + Real.log (B + C).det`. -/
theorem log_det_secondDiffOp_nonpos {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosDef) :
    Real.log (A + B + C).det + Real.log C.det ≤ Real.log (A + C).det + Real.log (B + C).det := by
  have hAC : (A + C).PosDef := by simpa only [add_comm] using hC.add_posSemidef hA
  have hBC : (B + C).PosDef := by simpa only [add_comm] using hC.add_posSemidef hB
  have hABC : (A + B + C).PosDef := by
    simpa only [add_assoc, add_comm] using hC.add_posSemidef (hA.add hB)
  rw [← Real.log_mul hABC.det_pos.ne' hC.det_pos.ne',
    ← Real.log_mul hAC.det_pos.ne' hBC.det_pos.ne']
  refine Real.log_le_log (mul_pos hABC.det_pos hC.det_pos) ?_
  obtain ⟨T, hTh, _, _, hC_det⟩ := exists_inv_sqrt_conj hC
  let X : Matrix (Fin n) (Fin n) ℝ := T * A * T
  let Y : Matrix (Fin n) (Fin n) ℝ := T * B * T
  have hX : X.PosSemidef := by
    have h1 : Tᴴ * A * T = X := by rw [hTh]
    exact h1 ▸ hA.conjTranspose_mul_mul_same T
  have hY : Y.PosSemidef := by
    have h1 : Tᴴ * B * T = Y := by rw [hTh]
    exact h1 ▸ hB.conjTranspose_mul_mul_same T
  have hABC_det : (A + B + C).det = C.det * (X + Y + 1).det := by
    have hsum : T * (A + B) * T = X + Y := by simp only [X, Y, Matrix.mul_add, Matrix.add_mul]
    rw [hC_det (A + B), hsum]
  rw [hC_det A, hC_det B, hABC_det]
  have hX1_pd : (X + 1).PosDef := by
    simpa only [add_comm] using Matrix.PosDef.one.add_posSemidef hX
  obtain ⟨Rinv, _, hRX1, hRRinv, _⟩ := exists_inv_sqrt_conj hX1_pd
  have hRdet_sq : Rinv.det * Rinv.det = (X + 1).det⁻¹ := by
    rw [← Matrix.det_mul, hRRinv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hdet_split : (X + Y + 1).det = (X + 1).det * (1 + Rinv * Y * Rinv).det := by
    have hRconj : Rinv * (X + Y + 1) * Rinv = 1 + Rinv * Y * Rinv := by
      rw [show X + Y + 1 = (X + 1) + Y by abel, Matrix.mul_add, Matrix.add_mul, hRX1]
    have h1 : (1 + Rinv * Y * Rinv).det = (X + 1).det⁻¹ * (X + Y + 1).det := by
      rw [← hRconj, Matrix.det_mul, Matrix.det_mul]
      calc Rinv.det * (X + Y + 1).det * Rinv.det =
            (Rinv.det * Rinv.det) * (X + Y + 1).det := by ring
        _ = (X + 1).det⁻¹ * (X + Y + 1).det := by rw [hRdet_sq]
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hX1_pd.det_pos.ne', one_mul]
  let W : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Y
  have hW_psd : W.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Y)
  have hW_sq : W * W = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hW_herm : Wᴴ = W := hW_psd.isHermitian.eq
  have hcomm : (1 + Rinv * Y * Rinv).det = (1 + W * (X + 1)⁻¹ * W).det := by
    have h1 : Rinv * Y * Rinv = (Rinv * W) * (W * Rinv) := by
      rw [← hW_sq]; simp only [Matrix.mul_assoc]
    have h2 : (W * Rinv) * (Rinv * W) = W * (X + 1)⁻¹ * W := by
      rw [← hRRinv]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.det_one_add_mul_comm, h2]
  have hinv_le : (X + 1)⁻¹ ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h1_le : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ X + 1 :=
      Matrix.le_iff.mpr (by simpa only [add_sub_cancel_right] using hX)
    simpa only [inv_one] using Matrix.PosDef.one.inv_le_inv h1_le
  have hW_le : 1 + W * (X + 1)⁻¹ * W ≤ Y + 1 := by
    have hconj_le : W * (X + 1)⁻¹ * W ≤ Y := by
      rw [← hW_sq, Matrix.le_iff]
      have hsub : W * W - W * (X + 1)⁻¹ * W = Wᴴ * (1 - (X + 1)⁻¹) * W := by
        rw [hW_herm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [hsub]
      exact (Matrix.le_iff.mp hinv_le).conjTranspose_mul_mul_same W
    simpa only [add_comm] using add_le_add_right hconj_le 1
  have hpsd_left : (1 + W * (X + 1)⁻¹ * W).PosSemidef := by
    have h1 : (Wᴴ * (X + 1)⁻¹ * W).PosSemidef :=
      hX1_pd.inv.posSemidef.conjTranspose_mul_mul_same W
    rw [hW_herm] at h1
    exact Matrix.PosSemidef.one.add h1
  have hred : (X + Y + 1).det ≤ (X + 1).det * (Y + 1).det := by
    rw [hdet_split, hcomm]
    exact mul_le_mul_of_nonneg_left (hpsd_left.det_le_det hW_le) hX1_pd.det_pos.le
  calc C.det * (X + Y + 1).det * C.det
      = (C.det * C.det) * (X + Y + 1).det := by ring
    _ ≤ (C.det * C.det) * ((X + 1).det * (Y + 1).det) :=
        mul_le_mul_of_nonneg_left hred (mul_nonneg hC.det_pos.le hC.det_pos.le)
    _ = C.det * (X + 1).det * (C.det * (Y + 1).det) := by ring

/-- Second-difference operator form of `log_det_secondDiffOp_nonpos`:
`secondDiffOp A B (fun X ↦ Real.log X.det) C ≤ 0`. -/
theorem log_det_secondDiffOp_nonpos' {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosDef) :
    secondDiffOp A B (fun X : Matrix (Fin n) (Fin n) ℝ ↦ Real.log X.det) C ≤ 0 := by
  rw [secondDiffOp_eq]
  linarith [log_det_secondDiffOp_nonpos hA hB hC]

/-- **Counterexample to the reversed inequality in Remark 3 (`arXiv:2501.13695`, p. 9)**: for
`n = 1` and `A = B = C = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `A, B, C` are positive definite, yet
`Real.log (A + C).det + Real.log (B + C).det = Real.log 4 > Real.log 3 =
Real.log (A + B + C).det + Real.log C.det`. -/
theorem not_log_det_secondDiffOp_nonneg_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    A.PosDef ∧ B.PosDef ∧ C.PosDef ∧
      ¬ (Real.log (A + C).det + Real.log (B + C).det ≤
        Real.log (A + B + C).det + Real.log C.det) := by
  dsimp only
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, fun h ↦ ?_⟩
  have h11 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1).det = 2 := by simp; norm_num
  have h111 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 + 1).det = 3 := by simp; norm_num
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := by simp
  rw [h11, h111, h1, Real.log_one, add_zero] at h
  have hlt : Real.log 3 < Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **Remark 3**: `X ↦ Real.log X.det` is neither subadditive nor superadditive on `PosDef`,
witnessed by `1 × 1` matrices `[[1/4]]` (failing subadditivity) and `[[4]]` (failing
superadditivity). -/
theorem log_det_not_subadditive_and_not_superadditive :
    (∃ A B : Matrix (Fin 1) (Fin 1) ℝ, A.PosDef ∧ B.PosDef ∧
      ¬ (Real.log (A + B).det ≤ Real.log A.det + Real.log B.det)) ∧
    (∃ A B : Matrix (Fin 1) (Fin 1) ℝ, A.PosDef ∧ B.PosDef ∧
      ¬ (Real.log A.det + Real.log B.det ≤ Real.log (A + B).det)) := by
  constructor
  · let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
    have hA : A.PosDef := Matrix.PosDef.one.smul (by norm_num)
    refine ⟨A, A, hA, hA, fun h ↦ ?_⟩
    have hdetA : A.det = 1 / 4 := by simp [A]
    have hdetAA : (A + A).det = 1 / 2 := by simp [A]; norm_num
    rw [hdetA, hdetAA, ← Real.log_mul (by norm_num) (by norm_num)] at h
    have hlt : Real.log (1 / 4 * (1 / 4)) < Real.log (1 / 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · let A : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    have hA : A.PosDef := Matrix.PosDef.one.smul (by norm_num)
    refine ⟨A, A, hA, hA, fun h ↦ ?_⟩
    have hdetA : A.det = 4 := by simp [A]
    have hdetAA : (A + A).det = 8 := by simp [A]; norm_num
    rw [hdetA, hdetAA, ← Real.log_mul (by norm_num) (by norm_num)] at h
    have hlt : Real.log 8 < Real.log (4 * 4) := Real.log_lt_log (by norm_num) (by norm_num)
    linarith

private lemma posSemidef_sum_smul {m n : ℕ} (s : Finset (Fin m))
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i ∈ s, (A i).PosSemidef) {x : Fin m → ℝ} (hx : x ∈ piNonnegCone m) :
    (∑ i ∈ s, x i • A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hA a (Finset.mem_insert_self a s)).smul (hx a)).add
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

private lemma posDef_sum_smul_of_ne_zero {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).PosDef) {z : Fin m → ℝ} (hz : z ∈ piNonnegCone m) (hz_ne : z ≠ 0) :
    (∑ i, z i • A i).PosDef := by
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀, z i₀ ≠ 0 := Function.ne_iff.mp hz_ne
  have hi₀_pos : 0 < z i₀ := lt_of_le_of_ne (hz i₀) (Ne.symm hi₀_ne)
  have hsplit : ∑ i : Fin m, z i • A i =
      z i₀ • A i₀ + ∑ i ∈ Finset.univ.erase i₀, z i • A i :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ z i • A i) (Finset.mem_univ i₀)).symm
  rw [hsplit]
  exact ((hA i₀).smul hi₀_pos).add_posSemidef
    (posSemidef_sum_smul (Finset.univ.erase i₀) (fun i _ ↦ (hA i).posSemidef) hz)

/-- **Corollary 3 (boundary-inclusive form on `ℝ₊^m \ {0}`)**: if `A₁, …, Aₘ` are positive
definite `n × n` real matrices, then `Φ(x) = Real.log (∑ i, x i • A i).det` satisfies
`secondDiffOp x y Φ z ≤ 0` for all `x, y ∈ piNonnegCone m` and all nonzero `z ∈ piNonnegCone m`. -/
theorem log_det_linear_combination_secondDiffOp_nonpos_of_ne_zero {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).PosDef)
    {x y z : Fin m → ℝ} (hx : x ∈ piNonnegCone m) (hy : y ∈ piNonnegCone m)
    (hz : z ∈ piNonnegCone m) (hz_ne : z ≠ 0) :
    secondDiffOp x y (fun w : Fin m → ℝ ↦ Real.log (∑ i, w i • A i).det) z ≤ 0 := by
  have hA_psd : ∀ i ∈ (Finset.univ : Finset (Fin m)), (A i).PosSemidef :=
    fun i _ ↦ (hA i).posSemidef
  have h1 := log_det_secondDiffOp_nonpos' (posSemidef_sum_smul Finset.univ hA_psd hx)
    (posSemidef_sum_smul Finset.univ hA_psd hy) (posDef_sum_smul_of_ne_zero hA hz hz_ne)
  have hsum_add : ∀ u v : Fin m → ℝ,
      ∑ i, (u + v) i • A i = (∑ i, u i • A i) + (∑ i, v i • A i) := fun u v ↦ by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  simpa only [secondDiffOp_eq, hsum_add] using h1

/-- **Corollary 3 (second-order difference form on `ℝ₊^m` and `ℝ₊₊^m`)**: if `A₁, …, Aₘ` are
positive definite `n × n` real matrices, then `Φ(x) = Real.log (∑ i, x i • A i).det` has
nonpositive second-order forward differences `secondDiffOp x y Φ z ≤ 0` for all
`x, y ∈ piNonnegCone m` and `z ∈ piPosCone m` (and in particular for all
`x, y, z ∈ piPosCone m`). -/
theorem log_det_linear_combination_secondDiffOp_nonpos {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).PosDef)
    {x y z : Fin m → ℝ} (hx : x ∈ piNonnegCone m) (hy : y ∈ piNonnegCone m)
    (hz : z ∈ piPosCone m) :
    secondDiffOp x y (fun w : Fin m → ℝ ↦ Real.log (∑ i, w i • A i).det) z ≤ 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [secondDiffOp_eq]
  · obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hm
    exact log_det_linear_combination_secondDiffOp_nonpos_of_ne_zero hA hx hy
      (fun i ↦ (hz i).le) (fun h0 ↦ (hz i₀).ne' (congrFun h0 i₀))

/-- **Counterexample to Corollary 3 (subadditivity fails on `ℝ₊₊¹`)**: for `m = n = 1` and
`A₀ = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `A₀` is positive definite, yet
`w ↦ Real.log (∑ i, w i • A i).det` is not subadditive on `piPosCone 1` (at `x = y = fun _ ↦ 1/2`,
`Φ(x + y) = log 1 = 0 > -2 log 2 = Φ(x) + Φ(y)`). -/
theorem not_log_det_linear_combination_isSubadditiveOn_pos :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    (∀ i, (A i).PosDef) ∧
      ¬ IsSubadditiveOn (piPosCone 1)
        (fun w : Fin 1 → ℝ ↦ Real.log (∑ i, w i • A i).det) := by
  dsimp only
  refine ⟨fun _ ↦ Matrix.PosDef.one, fun hsub ↦ ?_⟩
  let x : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hx : x ∈ piPosCone 1 := fun _ ↦ by norm_num [x]
  have hle := hsub hx hx
  dsimp only at hle
  have h1 : (∑ i : Fin 1, x i • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 / 2 := by simp [x]
  have h2 : (∑ i : Fin 1, (x + x) i • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 := by
    simp [x]; norm_num
  rw [h1, h2, Real.log_one, ← Real.log_mul (by norm_num) (by norm_num)] at hle
  have hneg : Real.log (1 / 2 * (1 / 2)) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- **Counterexample to Corollary 3 (strong subadditivity fails on `ℝ₊₊¹`)**: for `m = n = 1` and
`A₀ = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `w ↦ Real.log (∑ i, w i • A i).det` is not strongly
subadditive on `piPosCone 1`. -/
theorem not_log_det_linear_combination_isStronglySubadditiveOn_pos :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    (∀ i, (A i).PosDef) ∧
      ¬ IsStronglySubadditiveOn (piPosCone 1)
        (fun w : Fin 1 → ℝ ↦ Real.log (∑ i, w i • A i).det) :=
  ⟨not_log_det_linear_combination_isSubadditiveOn_pos.1,
    fun h ↦ not_log_det_linear_combination_isSubadditiveOn_pos.2 h.1⟩

/-- **Counterexample to Corollary 3 (strong subadditivity fails on `ℝ₊¹`)**: for `m = n = 1` and
`A₀ = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `w ↦ Real.log (∑ i, w i • A i).det` is not strongly
subadditive on `piNonnegCone 1`. -/
theorem not_log_det_linear_combination_isStronglySubadditiveOn_nonneg :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    (∀ i, (A i).PosDef) ∧
      ¬ IsStronglySubadditiveOn (piNonnegCone 1)
        (fun w : Fin 1 → ℝ ↦ Real.log (∑ i, w i • A i).det) :=
  ⟨not_log_det_linear_combination_isSubadditiveOn_pos.1, fun h ↦
    not_log_det_linear_combination_isSubadditiveOn_pos.2
      fun _ _ hx hy ↦ h.1 (fun i ↦ (hx i).le) (fun i ↦ (hy i).le)⟩

/-- **Corollary 3 (sharp shifted repair)**: if `A₁, …, Aₘ` are positive definite `n × n` real
matrices, then `w ↦ Real.log (1 + ∑ i, w i • A i).det` is strongly subadditive on
`piNonnegCone m`. -/
theorem log_det_one_add_linear_combination_isStronglySubadditiveOn {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).PosDef) :
    IsStronglySubadditiveOn (piNonnegCone m)
      (fun w : Fin m → ℝ ↦ Real.log (1 + ∑ i, w i • A i).det) := by
  rw [isStronglySubadditiveOn_iff_zero_nonneg (zero_mem_piNonnegCone m)]
  refine ⟨by simp, fun x y z hx hy hz ↦ ?_⟩
  have hA_psd : ∀ i ∈ (Finset.univ : Finset (Fin m)), (A i).PosSemidef :=
    fun i _ ↦ (hA i).posSemidef
  have hX : (∑ i, x i • A i).PosSemidef := posSemidef_sum_smul Finset.univ hA_psd hx
  have hY : (∑ i, y i • A i).PosSemidef := posSemidef_sum_smul Finset.univ hA_psd hy
  have hZ : (1 + ∑ i, z i • A i).PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_sum_smul Finset.univ hA_psd hz)
  have hsum_add : ∀ u v : Fin m → ℝ,
      ∑ i, (u + v) i • A i = (∑ i, u i • A i) + (∑ i, v i • A i) := fun u v ↦ by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) + ∑ i, (x + y + z) i • A i =
      (∑ i, x i • A i) + (∑ i, y i • A i) + (1 + ∑ i, z i • A i) := by
    rw [hsum_add, hsum_add]; abel
  have h2 : (1 : Matrix (Fin n) (Fin n) ℝ) + ∑ i, (x + z) i • A i =
      (∑ i, x i • A i) + (1 + ∑ i, z i • A i) := by
    rw [hsum_add]; abel
  have h3 : (1 : Matrix (Fin n) (Fin n) ℝ) + ∑ i, (y + z) i • A i =
      (∑ i, y i • A i) + (1 + ∑ i, z i • A i) := by
    rw [hsum_add]; abel
  rw [h1, h2, h3]
  exact log_det_secondDiffOp_nonpos hX hY hZ

end LogDet

/-! ### 4. Trace Spectral Functions, Corollary 4 (`trace(A^p)`), and Remark 2 (Entropy) -/

section TraceSpectralCones

open scoped Matrix.Norms.L2Operator

private lemma isClosed_selfAdjointPosSemidefCone (n : ℕ) :
    IsClosed (selfAdjointPosSemidefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) := by
  have heq : (selfAdjointPosSemidefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) =
      ⋂ v : Fin n → ℝ, {X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) |
        0 ≤ v ⬝ᵥ ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)} := by
    ext X
    simp only [SetLike.mem_coe, mem_selfAdjointPosSemidefCone, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hX v ↦ hX.re_dotProduct_nonneg v,
      fun hv ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg X.2 fun v ↦ hv v⟩
  rw [heq]
  exact isClosed_iInter fun v ↦ isClosed_le continuous_const (by fun_prop)

private lemma one_mem_interior_selfAdjointPosSemidefCone (n : ℕ) :
    (1 : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) ∈
      interior (selfAdjointPosSemidefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) := by
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, fun X hX ↦ ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hX
  rw [SetLike.mem_coe, mem_selfAdjointPosSemidefCone]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg X.2 fun v ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hnorm_sq : v ⬝ᵥ v = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [u, dotProduct, sq]
  have hinner : v ⬝ᵥ (((X : Matrix (Fin n) (Fin n) ℝ) - 1) *ᵥ v) =
      ⟪u, ((X : Matrix (Fin n) (Fin n) ℝ) - 1).toEuclideanLin u⟫_ℝ := by
    simp only [u, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
      RCLike.conj_to_real, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcs : |v ⬝ᵥ (((X : Matrix (Fin n) (Fin n) ℝ) - 1) *ᵥ v)| ≤ (1 / 2) * ‖u‖ ^ 2 := by
    rw [hinner, ← Real.norm_eq_abs]
    refine (abs_real_inner_le_norm u _).trans ?_
    have hmul : ‖((X : Matrix (Fin n) (Fin n) ℝ) - 1).toEuclideanLin u‖ ≤
        ‖(X : Matrix (Fin n) (Fin n) ℝ) - 1‖ * ‖u‖ :=
      ((X : Matrix (Fin n) (Fin n) ℝ) - 1).l2_opNorm_mulVec u
    have hnorm_le : ‖(X : Matrix (Fin n) (Fin n) ℝ) - 1‖ ≤ 1 / 2 := hX.le
    nlinarith [norm_nonneg u]
  have hsplit : v ⬝ᵥ ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) =
      v ⬝ᵥ v + v ⬝ᵥ (((X : Matrix (Fin n) (Fin n) ℝ) - 1) *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; ring
  rw [star_trivial, hsplit, hnorm_sq]
  linarith [(abs_le.mp hcs).1, sq_nonneg ‖u‖]

private lemma posDef_of_mem_interior_selfAdjointPosSemidefCone {n : ℕ}
    {X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)}
    (hX : X ∈ interior (selfAdjointPosSemidefCone n :
      Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)))) :
    (X : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hX
  obtain ⟨r, hr_pos, hr_sub⟩ := hX
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  let Y : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := X - δ • 1
  have hY_ball : Y ∈ Metric.ball X r := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hdiff : (Y : Matrix (Fin n) (Fin n) ℝ) - (X : Matrix (Fin n) (Fin n) ℝ) =
        (-δ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by simp [Y, sub_eq_add_neg, neg_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
    calc δ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ δ * 1 :=
          mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hδ_pos.le
      _ = δ := mul_one δ
      _ ≤ r / 2 := min_le_left _ _
      _ < r := half_lt_self hr_pos
  have hY_psd : ((X : Matrix (Fin n) (Fin n) ℝ) - δ • 1).PosSemidef :=
    mem_selfAdjointPosSemidefCone.mp (hr_sub hY_ball)
  rw [show (X : Matrix (Fin n) (Fin n) ℝ) =
    ((X : Matrix (Fin n) (Fin n) ℝ) - δ • 1) + δ • 1 from (sub_add_cancel _ _).symm]
  exact (Matrix.PosDef.one.smul hδ_pos).posSemidef_add hY_psd

private lemma continuousOn_traceSpectralFun_posSemidef {n : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) :
    ContinuousOn (Matrix.traceSpectralFun f :
      selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → ℝ)
      (selfAdjointPosSemidefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) := by
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let herm (X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
      (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2
  have heq : (Matrix.traceSpectralFun f :
      selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → ℝ) =
      fun X ↦ ∑ i : Fin n, f ((herm X).eigenvalues i) := by
    ext X; exact Matrix.traceSpectralFun_eq_sum_eigenvalues f X
  rw [heq]
  have hterm : ∀ i : Fin n, ContinuousOn
      (fun X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ f ((herm X).eigenvalues i))
      (selfAdjointPosSemidefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) := by
    intro i
    refine hf_cont.comp (Continuous.continuousOn ?_) fun X hX ↦ hX.eigenvalues_nonneg i
    rw [Metric.continuous_iff]
    refine fun X ε hε ↦ ⟨ε, hε, fun Y hY ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm] at hY
    rw [Real.dist_eq]
    exact (Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm (herm Y) (herm X)
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i)).trans_lt hY
  have hsum : ∀ s : Finset (Fin n), ContinuousOn
      (fun X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ ∑ i ∈ s, f ((herm X).eigenvalues i))
      (selfAdjointPosSemidefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hterm a).add ih
  exact hsum Finset.univ

private theorem trace_cfc_isStronglySuperadditiveOn {n : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_diff : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_zero : f 0 = 0)
    (hderiv_mono : ∀ ⦃X Y : Matrix (Fin n) (Fin n) ℝ⦄,
      X.PosDef → X ≤ Y → cfc (deriv f) X ≤ cfc (deriv f) Y) :
    IsStronglySuperadditiveOn (posSemidefCone n)
      (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (cfc f A).trace) := by
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_posSemidefCone n)]
  refine ⟨?_, fun A B C hA hB hC ↦ ?_⟩
  · simp [cfc_apply_zero, hf_zero]
  have hA' : A.PosSemidef := hA
  have hB' : B.PosSemidef := hB
  have hC' : C.PosSemidef := hC
  let S : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
    (selfAdjointPosSemidefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)))
  let Φ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → ℝ := Matrix.traceSpectralFun f
  let Asa : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := ⟨A, hA'.isHermitian⟩
  let Ψ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → ℝ := fun Y ↦ Φ (Asa + Y) - Φ Y
  have hadd_mem : ∀ {Y : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)}, Y ∈ S → Asa + Y ∈ S := by
    intro Y hY
    rw [SetLike.mem_coe, mem_selfAdjointPosSemidefCone] at hY ⊢
    rw [AddSubgroup.coe_add]; exact hA'.add hY
  have hadd_int : ∀ {Y : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)},
      Y ∈ interior S → Asa + Y ∈ interior S := by
    intro Y hY
    let U : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
      (fun Z : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ (-Asa) + Z) ⁻¹' interior S
    have hU_sub : U ⊆ S := fun Z hZ ↦ by
      rw [← add_neg_cancel_left Asa Z]; exact hadd_mem (interior_subset hZ)
    have hmem : Asa + Y ∈ U := by change (-Asa) + (Asa + Y) ∈ interior S; rwa [neg_add_cancel_left]
    exact interior_maximal hU_sub
      (isOpen_interior.preimage (continuous_const.add continuous_id)) hmem
  have hΦ_cont : ContinuousOn Φ S := continuousOn_traceSpectralFun_posSemidef hf_cont
  have hΨ_cont : ContinuousOn Ψ S :=
    (hΦ_cont.comp (continuous_const.add continuous_id).continuousOn fun _ hY ↦ hadd_mem hY).sub
      hΦ_cont
  have hΦ_diff : ∀ X ∈ interior S, HasFDerivAt Φ (Matrix.traceSpectralGradCLM f X) X := by
    intro X hX
    have hX_pd := posDef_of_mem_interior_selfAdjointPosSemidefCone hX
    have hspec : spectrum ℝ (X : Matrix (Fin n) (Fin n) ℝ) ⊆ Ioi 0 := fun r hr ↦ by
      rw [hX_pd.isHermitian.spectrum_real_eq_range_eigenvalues] at hr
      obtain ⟨i, rfl⟩ := hr; exact hX_pd.eigenvalues_pos i
    exact Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hf_diff hspec
  have hΨ_hasFDeriv : ∀ Y ∈ interior S,
      HasFDerivAt Ψ
        (Matrix.traceSpectralGradCLM f (Asa + Y) - Matrix.traceSpectralGradCLM f Y) Y := by
    intro Y hY
    have hd1 : HasFDerivAt (fun Z : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ Φ (Asa + Z))
        (Matrix.traceSpectralGradCLM f (Asa + Y)) Y := by
      have hcomp := (hΦ_diff (Asa + Y) (hadd_int hY)).comp Y ((hasFDerivAt_id Y).const_add Asa)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hcomp
    exact hd1.sub (hΦ_diff Y hY)
  have hΨ_deriv_nonneg : ∀ Y ∈ interior S, ∀ W ∈ selfAdjointPosSemidefCone n,
      fderiv ℝ Ψ Y W ∈ nonnegConeReal := by
    intro Y hY W hW
    have hW' : (W : Matrix (Fin n) (Fin n) ℝ).PosSemidef := hW
    rw [(hΨ_hasFDeriv Y hY).fderiv, mem_nonnegConeReal, sub_apply,
      Matrix.traceSpectralGradCLM_apply, Matrix.traceSpectralGradCLM_apply]
    have hY_pd := posDef_of_mem_interior_selfAdjointPosSemidefCone hY
    have hY_le : (Y : Matrix (Fin n) (Fin n) ℝ) ≤
        ((Asa + Y : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [AddSubgroup.coe_add]
      exact Matrix.le_iff.mpr (by simpa only [add_sub_cancel_right] using hA')
    exact sub_nonneg.mpr (trace_mul_le_trace_mul_of_le (hderiv_mono hY_pd hY_le) hW')
  have hmono := (amann_monotoneOn_iff_fderiv_nonneg
    (CE := selfAdjointPosSemidefCone n) (CF := nonnegConeReal)
    isClosed_Ici (selfAdjointPosSemidefCone n).convex
    ⟨1, one_mem_interior_selfAdjointPosSemidefCone n⟩ hΨ_cont
    (fun Y hY ↦ (hΨ_hasFDeriv Y hY).differentiableAt.differentiableWithinAt)).mpr hΨ_deriv_nonneg
  let Bsa : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := ⟨B, hB'.isHermitian⟩
  let Csa : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := ⟨C, hC'.isHermitian⟩
  have hBC_sub : (Bsa + Csa) - Csa ∈ selfAdjointPosSemidefCone n := by
    rw [mem_selfAdjointPosSemidefCone]
    have heq : (((Bsa + Csa) - Csa : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
        Matrix (Fin n) (Fin n) ℝ) = B := by simp [Bsa, Csa]
    rwa [heq]
  have hstep := hmono (show Csa ∈ S from hC')
    (by rw [SetLike.mem_coe, mem_selfAdjointPosSemidefCone, AddSubgroup.coe_add]; exact hB'.add hC')
    hBC_sub
  rw [mem_nonnegConeReal] at hstep
  have hstep' : (cfc f (A + C)).trace - (cfc f C).trace ≤
      (cfc f (A + B + C)).trace - (cfc f (B + C)).trace := by
    have hd : (Φ (Asa + (Bsa + Csa)) - Φ (Bsa + Csa)) - (Φ (Asa + Csa) - Φ Csa) ≥ 0 := hstep
    simpa only [Φ, Matrix.traceSpectralFun_def, AddSubgroup.coe_add, Asa, Bsa, Csa,
      add_assoc] using sub_nonneg.mp hd
  linarith

private theorem trace_cfc_isStronglySubadditiveOn {n : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_diff : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_zero : f 0 = 0)
    (hderiv_anti : ∀ ⦃X Y : Matrix (Fin n) (Fin n) ℝ⦄,
      X.PosDef → X ≤ Y → cfc (deriv f) Y ≤ cfc (deriv f) X) :
    IsStronglySubadditiveOn (posSemidefCone n)
      (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (cfc f A).trace) := by
  rw [← neg_neg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (cfc f A).trace),
    ← isStronglySuperadditiveOn_iff_neg]
  have heq : -(fun A : Matrix (Fin n) (Fin n) ℝ ↦ (cfc f A).trace) =
      fun A : Matrix (Fin n) (Fin n) ℝ ↦ (cfc (-f) A).trace := by ext A; simp [cfc_neg]
  rw [heq]
  refine trace_cfc_isStronglySuperadditiveOn hf_cont.neg hf_diff.neg (by simp [hf_zero]) ?_
  intro X Y hX hXY
  have hf_diff_oi : DifferentiableOn ℝ f (Ioi 0) := hf_diff.differentiableOn (by simp)
  have hneg_at : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M.PosDef →
      cfc (deriv (-f)) M = -cfc (deriv f) M := fun {M} hM ↦ by
    have hspec : spectrum ℝ M ⊆ Ioi 0 := fun r hr ↦ by
      rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hr
      obtain ⟨i, rfl⟩ := hr; exact hM.eigenvalues_pos i
    rw [← cfc_neg]
    exact cfc_congr fun r hr ↦
      ((hf_diff_oi r (hspec hr)).differentiableAt
        (isOpen_Ioi.mem_nhds (hspec hr))).hasDerivAt.neg.deriv
  have hY_pd : Y.PosDef := by
    simpa only [add_sub_cancel] using hX.add_posSemidef (Matrix.le_iff.mp hXY)
  rw [hneg_at hX, hneg_at hY_pd]
  exact neg_le_neg (hderiv_anti hX hXY)

private lemma cfc_rpow_eq_cfc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (p : ℝ) :
    CFC.rpow A p = cfc (fun t : ℝ ↦ t ^ p) A := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA.nonneg]

private lemma cfc_inv_add_const_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    cfc (fun r : ℝ ↦ (t + r)⁻¹) A = (t • (1 : Matrix (Fin n) (Fin n) ℝ) + A)⁻¹ := by
  have hfin := A.finite_real_spectrum
  have h1 : t • (1 : Matrix (Fin n) (Fin n) ℝ) + A = cfc (fun r : ℝ ↦ t + r) A := by
    rw [cfc_const_add (R := ℝ) t (fun r : ℝ ↦ r) A, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [h1]
  symm
  apply Matrix.inv_eq_right_inv
  rw [← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun r hr ↦
      mul_inv_cancel₀ (by linarith [spectrum_nonneg_of_nonneg hA.nonneg hr]),
    cfc_const (1 : ℝ) A, Algebra.algebraMap_eq_smul_one, one_smul]

private lemma rpow_le_rpow_of_mem_Icc_zero_one {n : ℕ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hab : A ≤ B) :
    CFC.rpow A q ≤ CFC.rpow B q := by
  simp only [CFC.rpow_eq_pow]
  have hA0 : 0 ≤ A := hA.nonneg
  have hB0 : 0 ≤ B := hA0.trans hab
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · rw [CFC.rpow_zero A hA0, CFC.rpow_zero B hB0]
  rcases eq_or_lt_of_le hq.2 with rfl | hq1
  · rwa [CFC.rpow_one A hA0, CFC.rpow_one B hB0]
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let qnn : ℝ≥0 := ⟨q, hq0.le⟩
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁
    (Matrix (Fin n) (Fin n) ℝ) (⟨hq0, hq1⟩ : qnn ∈ Ioo (0 : ℝ≥0) 1)
  have hterm : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M.PosSemidef → ∀ {t : ℝ}, 0 < t →
      cfcₙ (Real.rpowIntegrand₀₁ (qnn : ℝ) t) M =
        t ^ (q - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          t ^ q • (t • (1 : Matrix (Fin n) (Fin n) ℝ) + M)⁻¹ := by
    intro M hM t ht
    have hfin := M.finite_real_spectrum
    have hqfin : (quasispectrum ℝ M).Finite :=
      quasispectrum_eq_spectrum_union_zero ℝ M ▸ hfin.union (finite_singleton 0)
    rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := Real.rpowIntegrand₀₁_zero_right)]
    change cfc (Real.rpowIntegrand₀₁ q t) M = _
    rw [Real.rpowIntegrand₀₁_eq_sub hq1.ne ht,
      cfc_sub _ _ M (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_const (t ^ (q - 1)) M, cfc_const_mul (t ^ q) _ M (hfin.continuousOn _),
      Algebra.algebraMap_eq_smul_one, cfc_inv_add_const_real hM ht]
  have hrep : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, 0 ≤ M →
      M ^ q = ∫ t in Ioi 0, cfcₙ (Real.rpowIntegrand₀₁ (qnn : ℝ) t) M ∂μ := fun {M} hM ↦ by
    change M ^ (qnn : ℝ) = _
    rw [← CFC.nnrpow_eq_rpow (hq0 : 0 < qnn)]; exact (hμ M hM).2
  rw [hrep hA0, hrep hB0]
  refine MeasureTheory.integral_mono_ae (hμ A hA0).1 (hμ B hB0).1 ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  rw [hterm hA ht, hterm (Matrix.nonneg_iff_posSemidef.mp hB0) ht]
  have hAt := (Matrix.PosDef.one.smul ht).add_posSemidef hA
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left
    (hAt.inv_le_inv (add_le_add_right hab (t • (1 : Matrix (Fin n) (Fin n) ℝ))))
    (Real.rpow_nonneg ht.le q)) _

private lemma contDiffOn_rpow_Ioi (p : ℝ) : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ p) (Ioi 0) :=
  fun t ht ↦ ((Real.contDiffAt_rpow_const_of_ne (x := t) (p := p)
    (ne_of_gt (mem_Ioi.mp ht))).of_le le_top).contDiffWithinAt

private lemma cfc_deriv_rpow_eq {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (p : ℝ) :
    cfc (deriv (fun t : ℝ ↦ t ^ p)) X = p • CFC.rpow X (p - 1) := by
  have hspec : spectrum ℝ X ⊆ Ioi 0 := fun r hr ↦ by
    rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hr
    obtain ⟨i, rfl⟩ := hr; exact hX.eigenvalues_pos i
  rw [cfc_congr (g := fun t : ℝ ↦ p * t ^ (p - 1)) fun r hr ↦
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hspec hr)))).deriv,
    cfc_const_mul p (fun t : ℝ ↦ t ^ (p - 1)) X (X.finite_real_spectrum.continuousOn _),
    cfc_rpow_eq_cfc hX.posSemidef (p - 1)]

/-- **Corollary 4 (strongly subadditive regime, Bouhtou–Gaubert–Sagnol, Lemma 5.3)**:
for every `p ∈ [0, 1]`, `A ↦ (CFC.rpow A p).trace` is strongly subadditive on `posSemidefCone n`. -/
theorem trace_rpow_isStronglySubadditiveOn {n : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsStronglySubadditiveOn (posSemidefCone n)
      (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (CFC.rpow A p).trace) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · refine ⟨fun A B hA hB ↦ ?_, fun A B C hA hB hC ↦ ?_⟩
    · simp only [CFC.rpow_eq_pow, CFC.rpow_zero _ (hA.add hB).nonneg,
        CFC.rpow_zero _ hA.nonneg, CFC.rpow_zero _ hB.nonneg]
      rw [Matrix.trace_one (n := Fin n) (R := ℝ), Fintype.card_fin]
      exact le_add_of_nonneg_right (Nat.cast_nonneg n)
    · simp only [CFC.rpow_eq_pow, CFC.rpow_zero _ (hA.add hB |>.add hC).nonneg,
        CFC.rpow_zero _ hC.nonneg, CFC.rpow_zero _ (hA.add hC).nonneg,
        CFC.rpow_zero _ (hB.add hC).nonneg, le_rfl]
  · have hbase := trace_cfc_isStronglySubadditiveOn (n := n) (f := fun t : ℝ ↦ t ^ p)
      (Real.continuous_rpow_const hp.1).continuousOn (contDiffOn_rpow_Ioi p)
      (Real.zero_rpow hp_pos.ne') fun X Y hX hXY ↦ by
        rw [cfc_deriv_rpow_eq hX p, cfc_deriv_rpow_eq
          (by simpa only [add_sub_cancel] using hX.add_posSemidef (Matrix.le_iff.mp hXY)) p]
        exact smul_le_smul_of_nonneg_left
          (hX.rpow_le_rpow_of_mem_Icc_neg_one_zero ⟨by linarith [hp.1], by linarith [hp.2]⟩ hXY)
          hp.1
    refine ⟨fun A B hA hB ↦ ?_, fun A B C hA hB hC ↦ ?_⟩
    · simpa only [cfc_rpow_eq_cfc (hA.add hB) p, cfc_rpow_eq_cfc hA p,
        cfc_rpow_eq_cfc hB p] using hbase.1 hA hB
    · simpa only [cfc_rpow_eq_cfc (hA.add hB |>.add hC) p, cfc_rpow_eq_cfc hC p,
        cfc_rpow_eq_cfc (hA.add hC) p, cfc_rpow_eq_cfc (hB.add hC) p] using hbase.2 hA hB hC

/-- **Corollary 4 (strongly superadditive regime, Bouhtou–Gaubert–Sagnol, Lemma 5.3)**:
for every `p ∈ [1, 2]`, `A ↦ (CFC.rpow A p).trace` is strongly superadditive on `posSemidefCone n`.
-/
theorem trace_rpow_isStronglySuperadditiveOn {n : ℕ} {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    IsStronglySuperadditiveOn (posSemidefCone n)
      (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (CFC.rpow A p).trace) := by
  have hp_pos : 0 < p := by linarith [hp.1]
  have hbase := trace_cfc_isStronglySuperadditiveOn (n := n) (f := fun t : ℝ ↦ t ^ p)
    (Real.continuous_rpow_const hp_pos.le).continuousOn (contDiffOn_rpow_Ioi p)
    (Real.zero_rpow hp_pos.ne') fun X Y hX hXY ↦ by
      have hY_pd : Y.PosDef := by
        simpa only [add_sub_cancel] using hX.add_posSemidef (Matrix.le_iff.mp hXY)
      rw [cfc_deriv_rpow_eq hX p, cfc_deriv_rpow_eq hY_pd p]
      exact smul_le_smul_of_nonneg_left
        (rpow_le_rpow_of_mem_Icc_zero_one ⟨by linarith [hp.1], by linarith [hp.2]⟩
          hX.posSemidef hXY) hp_pos.le
  refine ⟨fun A B hA hB ↦ ?_, fun A B C hA hB hC ↦ ?_⟩
  · simpa only [cfc_rpow_eq_cfc (hA.add hB) p, cfc_rpow_eq_cfc hA p,
      cfc_rpow_eq_cfc hB p] using hbase.1 hA hB
  · simpa only [cfc_rpow_eq_cfc (hA.add hB |>.add hC) p, cfc_rpow_eq_cfc hC p,
      cfc_rpow_eq_cfc (hA.add hC) p, cfc_rpow_eq_cfc (hB.add hC) p] using hbase.2 hA hB hC

/-- `Matrix.traceSpectralFun` formulation of Corollary 4 for `p ∈ [0, 1]`. -/
theorem traceSpectralFun_rpow_isStronglySubadditiveOn {n : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsStronglySubadditiveOn (selfAdjointPosSemidefCone n)
      (Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ p)) := by
  have h := trace_rpow_isStronglySubadditiveOn (n := n) hp
  refine ⟨fun A B hA hB ↦ ?_, fun A B C hA hB hC ↦ ?_⟩
  · have hA' : (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hA
    have hB' : (B : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hB
    simpa only [Matrix.traceSpectralFun_def, AddSubgroup.coe_add,
      cfc_rpow_eq_cfc (hA'.add hB') p, cfc_rpow_eq_cfc hA' p, cfc_rpow_eq_cfc hB' p] using
      h.1 hA' hB'
  · have hA' : (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hA
    have hB' : (B : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hB
    have hC' : (C : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hC
    simpa only [Matrix.traceSpectralFun_def, AddSubgroup.coe_add,
      cfc_rpow_eq_cfc (hA'.add hB' |>.add hC') p, cfc_rpow_eq_cfc hC' p,
      cfc_rpow_eq_cfc (hA'.add hC') p, cfc_rpow_eq_cfc (hB'.add hC') p] using h.2 hA' hB' hC'

/-- `Matrix.traceSpectralFun` formulation of Corollary 4 for `p ∈ [1, 2]`. -/
theorem traceSpectralFun_rpow_isStronglySuperadditiveOn {n : ℕ} {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    IsStronglySuperadditiveOn (selfAdjointPosSemidefCone n)
      (Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ p)) := by
  have h := trace_rpow_isStronglySuperadditiveOn (n := n) hp
  refine ⟨fun A B hA hB ↦ ?_, fun A B C hA hB hC ↦ ?_⟩
  · have hA' : (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hA
    have hB' : (B : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hB
    simpa only [Matrix.traceSpectralFun_def, AddSubgroup.coe_add,
      cfc_rpow_eq_cfc (hA'.add hB') p, cfc_rpow_eq_cfc hA' p, cfc_rpow_eq_cfc hB' p] using
      h.1 hA' hB'
  · have hA' : (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hA
    have hB' : (B : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hB
    have hC' : (C : Matrix (Fin n) (Fin n) ℝ).PosSemidef := mem_selfAdjointPosSemidefCone.mp hC
    simpa only [Matrix.traceSpectralFun_def, AddSubgroup.coe_add,
      cfc_rpow_eq_cfc (hA'.add hB' |>.add hC') p, cfc_rpow_eq_cfc hC' p,
      cfc_rpow_eq_cfc (hA'.add hC') p, cfc_rpow_eq_cfc (hB'.add hC') p] using h.2 hA' hB' hC'

/-- **Remark 2**: the von Neumann entropy `A ↦ Matrix.vonNeumannEntropy A` (`S(A) = -tr(A log A)`)
is strongly subadditive on the positive semidefinite cone `posSemidefCone n`. -/
theorem vonNeumannEntropy_isStronglySubadditiveOn (n : ℕ) :
    IsStronglySubadditiveOn (posSemidefCone n)
      (Matrix.vonNeumannEntropy : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have heq : (Matrix.vonNeumannEntropy : Matrix (Fin n) (Fin n) ℝ → ℝ) =
      fun A : Matrix (Fin n) (Fin n) ℝ ↦ (cfc Real.negMulLog A).trace := by
    ext A; rw [Matrix.vonNeumannEntropy_def, RCLike.re_to_real]
  rw [heq]
  have hdiff : ContDiffOn ℝ 1 Real.negMulLog (Ioi 0) := by
    rw [Real.negMulLog_def]
    exact (contDiff_id.neg.contDiffOn).mul
      (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  refine trace_cfc_isStronglySubadditiveOn Real.continuous_negMulLog.continuousOn hdiff
    Real.negMulLog_zero fun X Y hX hXY ↦ ?_
  have hcfc_at : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M.PosDef →
      cfc (deriv Real.negMulLog) M = -cfc Real.log M - 1 := fun {M} hM ↦ by
    have hspec : spectrum ℝ M ⊆ Ioi 0 := fun r hr ↦ by
      rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hr
      obtain ⟨i, rfl⟩ := hr; exact hM.eigenvalues_pos i
    have hfin := M.finite_real_spectrum
    rw [cfc_congr (g := fun t : ℝ ↦ -Real.log t - 1) fun r hr ↦
          Real.deriv_negMulLog (ne_of_gt (hspec hr)),
        cfc_sub _ _ M (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_neg, cfc_const (1 : ℝ) M, map_one]
  have hY_pd : Y.PosDef := by
    simpa only [add_sub_cancel] using hX.add_posSemidef (Matrix.le_iff.mp hXY)
  rw [hcfc_at hX, hcfc_at hY_pd]
  exact sub_le_sub_right (neg_le_neg (Matrix.cfc_log_le_cfc_log_of_le hX hXY)) 1

/-- Explicit four-matrix inequality of Remark 2: for `A, B, C : Matrix (Fin n) (Fin n) ℝ`
positive semidefinite,
`(A + B + C).vonNeumannEntropy + C.vonNeumannEntropy ≤
(A + C).vonNeumannEntropy + (B + C).vonNeumannEntropy`. -/
theorem vonNeumannEntropy_secondDiffOp_nonpos {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (A + B + C).vonNeumannEntropy + C.vonNeumannEntropy ≤
      (A + C).vonNeumannEntropy + (B + C).vonNeumannEntropy :=
  (vonNeumannEntropy_isStronglySubadditiveOn n).2 hA hB hC

end TraceSpectralCones

/-! ### 5. Hansen's Trace Example (`f(t) = ∫₀ᵗ (1 + s^p)^(1/p) ds`, Section 2) -/

section HansenTraceExample

/-- Derivative `f'(t) = (1 + t ^ p) ^ p⁻¹` in Hansen's trace example (Section 2). -/
def hansenDeriv (p : ℝ) (t : ℝ) : ℝ :=
  (1 + t ^ p) ^ p⁻¹

/-- Primitive `f(t) = ∫ s in (0 : ℝ)..t, (1 + s ^ p) ^ p⁻¹` in Hansen's trace example
(Section 2). -/
def hansenPrimitive (p : ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, hansenDeriv p s

/-- Evaluative formula for `hansenDeriv`. -/
@[simp]
theorem hansenDeriv_apply (p t : ℝ) : hansenDeriv p t = (1 + t ^ p) ^ p⁻¹ := rfl

/-- The primitive `hansenPrimitive p` vanishes at `0`. -/
@[simp]
theorem hansenPrimitive_zero (p : ℝ) : hansenPrimitive p 0 = 0 :=
  intervalIntegral.integral_same

private lemma arg_cpow_of_mem_slitPlane {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    (z ^ (p : ℂ)).arg = p * z.arg ∧ z ^ (p : ℂ) ≠ 0 := by
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz_lt : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.mp hz).1
  have hz_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have hmem : p * z.arg ∈ Ioc (-Real.pi) Real.pi := by
    refine ⟨?_, ?_⟩
    · have h1 : p * (-Real.pi) < p * z.arg := mul_lt_mul_of_pos_left hz_gt hp.1
      have h2 : -Real.pi ≤ -(p * Real.pi) :=
        neg_le_neg (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.2 Real.pi_pos.le)
      linarith
    · have h1 : p * z.arg < p * Real.pi := mul_lt_mul_of_pos_left hz_lt hp.1
      have h2 : p * Real.pi ≤ Real.pi := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.2 Real.pi_pos.le
      linarith
  rw [Complex.cpow_def_of_ne_zero hz_ne]
  refine ⟨?_, Complex.exp_ne_zero _⟩
  rw [Complex.arg_exp]
  have him : (Complex.log z * (p : ℂ)).im = p * z.arg := by
    simp [Complex.mul_im, Complex.log_im, mul_comm]
  rw [him]
  exact (toIocMod_eq_self (hp := Real.two_pi_pos)).mpr (by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hmem)

private lemma one_add_cpow_mem_slitPlane {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    1 + z ^ (p : ℂ) ∈ Complex.slitPlane := by
  obtain ⟨harg, hne⟩ := arg_cpow_of_mem_slitPlane hp hz
  have hz_lt : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.mp hz).1
  have harg_lt : (z ^ (p : ℂ)).arg < Real.pi := by
    rw [harg]
    have h1 : p * z.arg < p * Real.pi := mul_lt_mul_of_pos_left hz_lt hp.1
    have h2 : p * Real.pi ≤ Real.pi := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.2 Real.pi_pos.le
    linarith
  have hw_slit : z ^ (p : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨harg_lt.ne, hne⟩
  rw [Complex.mem_slitPlane_iff] at hw_slit ⊢
  rcases hw_slit with hre | him
  · left; simp; linarith
  · right; simpa using him

private lemma arg_one_add_le_arg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    (1 + w).arg ≤ w.arg := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  have h1w_im : 0 < (1 + w).im := by simpa using hw
  have h1w_ne : 1 + w ≠ 0 := fun h ↦ by simp [h] at h1w_im
  have hw_arg_mem : w.arg ∈ Icc 0 Real.pi :=
    ⟨Complex.arg_nonneg_iff.mpr hw.le, Complex.arg_le_pi w⟩
  have h1w_arg_mem : (1 + w).arg ∈ Icc 0 Real.pi :=
    ⟨Complex.arg_nonneg_iff.mpr h1w_im.le, Complex.arg_le_pi (1 + w)⟩
  rw [← Real.strictAntiOn_cos.le_iff_ge hw_arg_mem h1w_arg_mem,
    Complex.cos_arg hw_ne, Complex.cos_arg h1w_ne,
    div_le_div_iff₀ (norm_pos_iff.mpr hw_ne) (norm_pos_iff.mpr h1w_ne)]
  simp only [Complex.add_re, Complex.one_re]
  have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn1w : ‖1 + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hn1w_pos : 0 < ‖1 + w‖ := norm_pos_iff.mpr h1w_ne
  have hdiff : ((1 + w.re) * ‖w‖) ^ 2 - (w.re * ‖1 + w‖) ^ 2 = (2 * w.re + 1) * w.im ^ 2 := by
    nlinarith [hnw, hn1w]
  by_cases h1 : 0 ≤ w.re
  · nlinarith [mul_nonneg h1 hn1w_pos.le, mul_nonneg (show 0 ≤ 1 + w.re by linarith) hnw_pos.le,
      sq_pos_of_pos hw]
  · by_cases h2 : 0 ≤ 1 + w.re
    · nlinarith [mul_nonneg h2 hnw_pos.le, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1)
        hn1w_pos.le]
    · push Not at h1 h2
      have hneg_sum : (1 + w.re) * ‖w‖ + w.re * ‖1 + w‖ < 0 := by
        nlinarith [mul_neg_of_neg_of_pos h2 hnw_pos, mul_neg_of_neg_of_pos h1 hn1w_pos]
      have hprod : ((1 + w.re) * ‖w‖ - w.re * ‖1 + w‖) *
          ((1 + w.re) * ‖w‖ + w.re * ‖1 + w‖) < 0 := by
        have h2x : 2 * w.re + 1 < 0 := by linarith
        nlinarith [mul_neg_of_neg_of_pos h2x (sq_pos_of_pos hw)]
      nlinarith

private lemma im_hansenComplex_nonneg {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 ≤ (((1 + z ^ (p : ℂ)) ^ ((p⁻¹ : ℝ) : ℂ)).im) := by
  have hz_im : 0 < z.im := hz
  have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz_im.ne')
  have hz_arg_pos : 0 < z.arg := by
    have hnn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz_im.le
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have := (Complex.arg_eq_zero_iff.mp h0.symm).2
    linarith
  have hz_arg_lt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz_im.ne')
  obtain ⟨hw_arg, hw_ne⟩ := arg_cpow_of_mem_slitPlane hp hz_slit
  have hw_arg_pos : 0 < (z ^ (p : ℂ)).arg := by rw [hw_arg]; exact mul_pos hp.1 hz_arg_pos
  have hw_arg_lt : (z ^ (p : ℂ)).arg < Real.pi := by
    rw [hw_arg]
    have h1 : p * z.arg < p * Real.pi := mul_lt_mul_of_pos_left hz_arg_lt hp.1
    have h2 : p * Real.pi ≤ Real.pi := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.2 Real.pi_pos.le
    linarith
  have hw_im_pos : 0 < (z ^ (p : ℂ)).im := by
    have hsin : 0 < Real.sin (z ^ (p : ℂ)).arg := Real.sin_pos_of_pos_of_lt_pi hw_arg_pos hw_arg_lt
    rw [Complex.sin_arg] at hsin
    have hnorm_pos : 0 < ‖z ^ (p : ℂ)‖ := norm_pos_iff.mpr hw_ne
    exact (div_pos_iff_of_pos_right hnorm_pos).mp hsin
  let u : ℂ := 1 + z ^ (p : ℂ)
  have hu_im_pos : 0 < u.im := by simpa [u] using hw_im_pos
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_im_pos
  have hu_arg_pos : 0 < u.arg := by
    have hnn : 0 ≤ u.arg := Complex.arg_nonneg_iff.mpr hu_im_pos.le
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have := (Complex.arg_eq_zero_iff.mp h0.symm).2
    linarith
  have hu_arg_le : u.arg ≤ p * z.arg := by
    simpa only [u, hw_arg] using arg_one_add_le_arg_of_im_pos hw_im_pos
  have hθ_pos : 0 < p⁻¹ * u.arg := mul_pos (inv_pos.mpr hp.1) hu_arg_pos
  have hθ_lt : p⁻¹ * u.arg < Real.pi := by
    have h1 : p⁻¹ * u.arg ≤ p⁻¹ * (p * z.arg) :=
      mul_le_mul_of_nonneg_left hu_arg_le (inv_nonneg.mpr hp.1.le)
    rw [inv_mul_cancel_left₀ hp.1.ne'] at h1
    exact lt_of_le_of_lt h1 hz_arg_lt
  change 0 ≤ (u ^ ((p⁻¹ : ℝ) : ℂ)).im
  rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.exp_im]
  have him : (Complex.log u * ((p⁻¹ : ℝ) : ℂ)).im = p⁻¹ * u.arg := by
    simp [Complex.mul_im, Complex.log_im, mul_comm]
  rw [him]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).le

/-- **Hansen's complete Bernstein function (Section 2)**: for every `p ∈ (0, 1]`, the function
`t ↦ (1 + t ^ p) ^ p⁻¹` is a Complete Bernstein Function (`TauCeti.IsCompleteBernsteinFunction`).
-/
theorem hansenDeriv_isCompleteBernsteinFunction {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) :
    TauCeti.IsCompleteBernsteinFunction (hansenDeriv p) := by
  rw [TauCeti.isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
  refine ⟨?_, fun t ht ↦ Real.rpow_nonneg (by positivity) _,
    fun z : ℂ ↦ (1 + z ^ (p : ℂ)) ^ ((p⁻¹ : ℝ) : ℂ), ?_, fun t ht ↦ ?_,
    fun z hz ↦ im_hansenComplex_nonneg hp hz⟩
  · have hcont : Continuous (hansenDeriv p) :=
      (Real.continuous_rpow_const (inv_nonneg.mpr hp.1.le)).comp
        (continuous_const.add (Real.continuous_rpow_const hp.1.le))
    exact hcont.continuousWithinAt
  · have hd1 : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (p : ℂ)) Complex.slitPlane :=
      differentiableOn_id.cpow_const fun _ hz ↦ hz
    have hd2 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + z ^ (p : ℂ)) Complex.slitPlane :=
      (differentiableOn_const 1).add hd1
    have hd3 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z ^ (p : ℂ)) ^ ((p⁻¹ : ℝ) : ℂ))
        Complex.slitPlane :=
      hd2.cpow_const fun _ hz ↦ one_add_cpow_mem_slitPlane hp hz
    exact hd3.analyticOnNhd Complex.isOpen_slitPlane
  · have htp : ((t : ℂ) ^ (p : ℂ)) = ((t ^ p : ℝ) : ℂ) :=
      (Complex.ofReal_cpow ht.le p).symm
    have h1tp : (1 : ℂ) + (t : ℂ) ^ (p : ℂ) = ((1 + t ^ p : ℝ) : ℂ) := by
      rw [htp, Complex.ofReal_add, Complex.ofReal_one]
    dsimp only
    rw [h1tp, ← Complex.ofReal_cpow (by positivity : 0 ≤ 1 + t ^ p) p⁻¹]
    rfl

private lemma dotProduct_cfc_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (f : ℝ → ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (cfc f M *ᵥ v) =
      ∑ i : Fin n,
        ((star (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) i) ^ 2 *
          f (hM.eigenvalues i) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
  have hcfc : cfc f M = U * Matrix.diagonal (f ∘ hM.eigenvalues) * star U := by
    rw [hM.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  rw [hcfc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hvec : v ᵥ* U = star U *ᵥ v := by rw [← Matrix.mulVec_transpose]; rfl
  rw [hvec]
  simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, sq]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma cfc_div_add_const_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {x : ℝ} (hx : 0 < x) :
    cfc (fun t : ℝ ↦ t / (t + x)) M =
      (1 : Matrix (Fin n) (Fin n) ℝ) - x • (x • (1 : Matrix (Fin n) (Fin n) ℝ) + M)⁻¹ := by
  have hfin := M.finite_real_spectrum
  have hcongr : cfc (fun t : ℝ ↦ t / (t + x)) M =
      cfc (fun t : ℝ ↦ (1 : ℝ) - x * (x + t)⁻¹) M := by
    refine cfc_congr fun r hr ↦ ?_
    have hr0 : 0 ≤ r := spectrum_nonneg_of_nonneg hM.nonneg hr
    have hne : r + x ≠ 0 := by linarith
    have hne' : x + r ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  rw [hcongr, cfc_sub _ _ M (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const (1 : ℝ) M, map_one, cfc_const_mul x _ M (hfin.continuousOn _),
    cfc_inv_add_const_real hM hx]

private lemma cfc_mono_of_isCompleteBernsteinFunction {n : ℕ} {f : ℝ → ℝ}
    (hf : TauCeti.IsCompleteBernsteinFunction f) {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hXY : X ≤ Y) :
    cfc f X ≤ cfc f Y := by
  obtain ⟨a, b, μ, hrep⟩ := TauCeti.isCompleteBernsteinFunction_iff.mp hf
  have hμ0 : μ {0} = 0 := hrep.measure_singleton_zero
  have hμw : MeasureTheory.Integrable TauCeti.stieltjesWeight μ := hrep.integrable_weight
  have hY : Y.PosDef := by
    simpa only [add_sub_cancel] using hX.add_posSemidef (Matrix.le_iff.mp hXY)
  have h_quad : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (v : Fin n → ℝ),
      MeasureTheory.Integrable
        (fun x : ℝ≥0 ↦ v ⬝ᵥ (cfc (fun t : ℝ ↦ t / (t + (x : ℝ))) M *ᵥ v)) μ ∧
      v ⬝ᵥ (cfc f M *ᵥ v) =
        (a : ℝ) * (v ⬝ᵥ v) + (b : ℝ) * (v ⬝ᵥ (M *ᵥ v)) +
          ∫ x : ℝ≥0, v ⬝ᵥ (cfc (fun t : ℝ ↦ t / (t + (x : ℝ))) M *ᵥ v) ∂μ := by
    intro M hM v
    let u : Fin n → ℝ := star (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ v
    have hint_i : ∀ i : Fin n, MeasureTheory.Integrable
        (fun x : ℝ≥0 ↦ u i ^ 2 * (hM.isHermitian.eigenvalues i /
          (hM.isHermitian.eigenvalues i + (x : ℝ)))) μ := fun i ↦ by
      have h1 := TauCeti.integrable_inv_add hμw (hM.eigenvalues_pos i)
      have h2 := h1.const_mul (u i ^ 2 * hM.isHermitian.eigenvalues i)
      refine h2.congr (.of_forall fun x ↦ ?_)
      simp only [div_eq_mul_inv, mul_assoc]
    have hfun_eq : (fun x : ℝ≥0 ↦ v ⬝ᵥ (cfc (fun t : ℝ ↦ t / (t + (x : ℝ))) M *ᵥ v)) =
        fun x : ℝ≥0 ↦ ∑ i : Fin n, u i ^ 2 * (hM.isHermitian.eigenvalues i /
          (hM.isHermitian.eigenvalues i + (x : ℝ))) := by
      ext x; exact dotProduct_cfc_mulVec hM.isHermitian _ v
    refine ⟨?_, ?_⟩
    · rw [hfun_eq]
      exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
    · have h1 : v ⬝ᵥ v = ∑ i : Fin n, u i ^ 2 := by
        have := dotProduct_cfc_mulVec hM.isHermitian (fun _ : ℝ ↦ (1 : ℝ)) v
        simpa only [cfc_const (1 : ℝ) M, map_one, Matrix.one_mulVec, mul_one] using this
      have hid : v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin n, u i ^ 2 * hM.isHermitian.eigenvalues i := by
        have := dotProduct_cfc_mulVec hM.isHermitian (fun t : ℝ ↦ t) v
        simpa only [cfc_id' ℝ M hM.isHermitian.isSelfAdjoint] using this
      rw [dotProduct_cfc_mulVec hM.isHermitian f v, hfun_eq, h1, hid]
      have hterm : ∀ i : Fin n,
          u i ^ 2 * f (hM.isHermitian.eigenvalues i) =
            (a : ℝ) * u i ^ 2 + (b : ℝ) * (u i ^ 2 * hM.isHermitian.eigenvalues i) +
              ∫ x : ℝ≥0, u i ^ 2 * (hM.isHermitian.eigenvalues i /
                (hM.isHermitian.eigenvalues i + (x : ℝ))) ∂μ := fun i ↦ by
        rw [hrep.eq_stieltjesBernsteinTransform (hM.eigenvalues_pos i).le,
          TauCeti.stieltjesBernsteinTransform_apply, mul_add, mul_add,
          ← MeasureTheory.integral_const_mul]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hherm : (cfc f Y - cfc f X).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    exact (cfc_predicate f Y).sub (cfc_predicate f X)
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
  obtain ⟨hintX, hqX⟩ := h_quad hX v
  obtain ⟨hintY, hqY⟩ := h_quad hY v
  rw [hqX, hqY]
  have hlin : (b : ℝ) * (v ⬝ᵥ (X *ᵥ v)) ≤ (b : ℝ) * (v ⬝ᵥ (Y *ᵥ v)) := by
    refine mul_le_mul_of_nonneg_left ?_ b.coe_nonneg
    have hsub : 0 ≤ v ⬝ᵥ ((Y - X) *ᵥ v) := (Matrix.le_iff.mp hXY).re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hsub
    exact hsub
  have hae_pos : ∀ᵐ x : ℝ≥0 ∂μ, (0 : ℝ) < (x : ℝ) := by
    have hae_ne : ∀ᵐ x : ℝ≥0 ∂μ, x ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using hμ0
    filter_upwards [hae_ne] with x hx
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
  have hint_le :
      ∫ x : ℝ≥0, v ⬝ᵥ (cfc (fun t : ℝ ↦ t / (t + (x : ℝ))) X *ᵥ v) ∂μ ≤
        ∫ x : ℝ≥0, v ⬝ᵥ (cfc (fun t : ℝ ↦ t / (t + (x : ℝ))) Y *ᵥ v) ∂μ := by
    refine MeasureTheory.integral_mono_ae hintX hintY ?_
    filter_upwards [hae_pos] with x hx
    have hmat : cfc (fun t : ℝ ↦ t / (t + (x : ℝ))) X ≤
        cfc (fun t : ℝ ↦ t / (t + (x : ℝ))) Y := by
      rw [cfc_div_add_const_real hX.posSemidef hx, cfc_div_add_const_real hY.posSemidef hx]
      have hXx : ((x : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + X).PosDef :=
        (Matrix.PosDef.one.smul hx).add_posSemidef hX.posSemidef
      exact sub_le_sub_left (smul_le_smul_of_nonneg_left
        (hXx.inv_le_inv (add_le_add_right hXY ((x : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))))
        hx.le) _
    have hsub : 0 ≤ v ⬝ᵥ ((cfc (fun t : ℝ ↦ t / (t + (x : ℝ))) Y -
        cfc (fun t : ℝ ↦ t / (t + (x : ℝ))) X) *ᵥ v) :=
      (Matrix.le_iff.mp hmat).re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hsub
    exact hsub
  linarith

/-- **Operator monotonicity of Hansen's derivative (Hansen 2014, p. 810)**: for every
`p ∈ (0, 1]`, the map `X ↦ cfc (hansenDeriv p) X` is Loewner-monotone on positive definite real
matrices. -/
theorem hansenDeriv_cfc_mono {n : ℕ} {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1)
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) (hXY : X ≤ Y) :
    cfc (hansenDeriv p) X ≤ cfc (hansenDeriv p) Y :=
  cfc_mono_of_isCompleteBernsteinFunction (hansenDeriv_isCompleteBernsteinFunction hp) hX hXY

/-- **Hansen's trace example (Section 2)**: for every `p ∈ (0, 1]`, the trace functional
`A ↦ (cfc (hansenPrimitive p) A).trace` associated to `f(t) = ∫₀ᵗ (1 + s^p)^(1/p) ds` is
strongly superadditive on the positive semidefinite cone `posSemidefCone n`. -/
theorem hansen_trace_integral_isStronglySuperadditiveOn {n : ℕ} {p : ℝ}
    (hp : p ∈ Ioc (0 : ℝ) 1) :
    IsStronglySuperadditiveOn (posSemidefCone n)
      (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (cfc (hansenPrimitive p) A).trace) := by
  have hderiv_cont : Continuous (hansenDeriv p) :=
    (Real.continuous_rpow_const (inv_nonneg.mpr hp.1.le)).comp
      (continuous_const.add (Real.continuous_rpow_const hp.1.le))
  have hhasDeriv : ∀ t : ℝ, HasDerivAt (hansenPrimitive p) (hansenDeriv p t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hderiv_cont.intervalIntegrable 0 t)
      (hderiv_cont.stronglyMeasurableAtFilter _ _) hderiv_cont.continuousAt
  have hprim_cont : Continuous (hansenPrimitive p) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hhasDeriv t).continuousAt
  have hderiv_eq : deriv (hansenPrimitive p) = hansenDeriv p :=
    funext fun t ↦ (hhasDeriv t).deriv
  have hprim_diff : ContDiffOn ℝ 1 (hansenPrimitive p) (Ioi 0) := by
    have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by simp
    rw [h1, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t _ ↦ (hhasDeriv t).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero, hderiv_eq]
    exact hderiv_cont.continuousOn
  refine trace_cfc_isStronglySuperadditiveOn hprim_cont.continuousOn hprim_diff
    (hansenPrimitive_zero p) fun X Y hX hXY ↦ ?_
  rw [hderiv_eq]
  exact hansenDeriv_cfc_mono hp hX hXY

end HansenTraceExample

/-! ### 6. Appendix: Weyl's Monotonicity Principle and Schatten Norm Monotonicity -/

section WeylAndSchatten

/-- **Schatten `p`-norm monotonicity (Appendix)**: if `0 ≤ A ≤ B` in `Sym⁺(n, ℝ)` and `1 ≤ p`,
then the Schatten `p`-norm is monotone:
`(∑ i, |hA.isHermitian.eigenvalues i| ^ p) ^ p⁻¹ ≤
(∑ i, |hB.isHermitian.eigenvalues i| ^ p) ^ p⁻¹`. -/
theorem schatten_rpow_norm_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i : Fin n, |hA.isHermitian.eigenvalues i| ^ p) ^ p⁻¹ ≤
      (∑ i : Fin n, |hB.isHermitian.eigenvalues i| ^ p) ^ p⁻¹ := by
  have hp0 : 0 ≤ p := by linarith
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hp0)
  rw [abs_of_nonneg (hA.eigenvalues_nonneg i), abs_of_nonneg (hB.eigenvalues_nonneg i)]
  exact Real.rpow_le_rpow (hA.eigenvalues_nonneg i)
    (eigenvalues_le_of_le hA.isHermitian hB.isHermitian hAB i) hp0

/-- **Schatten `∞`-norm monotonicity (Appendix, eigenvalue supremum form)**: if `0 ≤ A ≤ B` in
`Sym⁺(n, ℝ)`, then `⨆ i, |λᵢ(A)| ≤ ⨆ i, |λᵢ(B)|`. -/
theorem schatten_infty_norm_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) :
    (⨆ i : Fin n, |hA.isHermitian.eigenvalues i|) ≤
      ⨆ i : Fin n, |hB.isHermitian.eigenvalues i| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    refine ciSup_mono (Set.Finite.bddAbove (Set.finite_range _)) fun i ↦ ?_
    rw [abs_of_nonneg (hA.eigenvalues_nonneg i), abs_of_nonneg (hB.eigenvalues_nonneg i)]
    exact eigenvalues_le_of_le hA.isHermitian hB.isHermitian hAB i

/-- **Schatten `∞`-norm monotonicity (Appendix, operator-norm form)**: if `0 ≤ A ≤ B` in
`Sym⁺(n, ℝ)`, then `‖A‖ ≤ ‖B‖` in the `ℓ²`-operator norm. -/
theorem schatten_infty_l2_opNorm_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) :
    let _ : Norm (Matrix (Fin n) (Fin n) ℝ) := Matrix.instL2OpNormedAddCommGroup.toNorm
    ‖A‖ ≤ ‖B‖ := by
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : A = B := Subsingleton.elim A B
    rw [this]
  · let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [hA.l2_opNorm_eq_eigenvalues₀_zero, hB.l2_opNorm_eq_eigenvalues₀_zero]
    exact weyl_eigenvalues_mono hA.isHermitian hB.isHermitian hAB ⟨0, Fintype.card_pos⟩

end WeylAndSchatten

end Papers.arxiv_2501_13695
