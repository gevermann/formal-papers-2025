module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev Stambler, "Quantum One-Time Memories
   from Stateless Hardware, Random Access Codes, and Simple Nonconvex Optimization",
   arXiv:2501.04168, https://arxiv.org/abs/2501.04168. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04168.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Nonconvex Disturbance Optimization, Unconditional Proof of Conjecture 3.2, and
Distinguishing After Measurement

This module formalizes Section 3 (`main.tex:507-623`) of Lev Stambler (`arXiv:2501.04168`).
Beyond formalizing Program 1 (`fig:disturbance`), Claim 3.1 (`claim:nonconv`), and
Corollary 3.3 (`cor:guess`), we establish an exact closed-form analytical upper bound on
Program 1 for every single-qubit two-outcome POVM, proving Conjecture 3.2 (`conj:nonconv`)
**unconditionally under standard Lean axioms** (with exact optimum `√(161 / 2500) ≈ 0.25377 < 0.3`).

## Main definitions

* `Papers.arxiv_2501_04168.ludersChannel`: the Lüders post-measurement channel
  `ρ ↦ √E₀ ρ √E₀† + √E₁ ρ √E₁†` (`fig:disturbance`, `main.tex:518-521`).
* `Papers.arxiv_2501_04168.disturbanceObj`: objective of Program 1 (`main.tex:517-522`).
* `Papers.arxiv_2501_04168.recoveryProb0`: average `b₀`-recovery probability
  `(1/2) (Tr[E₀ ρ₀] + Tr[E₁ ρ₁])` (`main.tex:528`).
* `Papers.arxiv_2501_04168.QuantumInstrument.absorbAncilla`: absorbs an independent input
  ancilla density matrix `aux₀` into a quantum instrument.

## Main results

* `Papers.arxiv_2501_04168.disturbanceObj_le_exact`: exact analytical trade-off
  `disturbanceObj E ≤ √(1 - 2 (2 p - 1)²) / √2` whenever `recoveryProb0 E ≥ p ≥ 1/2`.
* `Papers.arxiv_2501_04168.conjecture_nonconv`: unconditional proof of Conjecture 3.2
  (`conj:nonconv`, `main.tex:544-554`): `disturbanceObj E ≤ 0.3` whenever `recoveryProb0 E ≥ 0.83`.
* `Papers.arxiv_2501_04168.disturbance_attained`: explicit feasible POVM attaining the exact
  optimum `√(161 / 2500)` at `recoveryProb0 = 0.83`.
* `Papers.arxiv_2501_04168.claim_nonconv_cq`, `Papers.arxiv_2501_04168.claim_nonconv`:
  unconditional proof of Claim 3.1 (`claim:nonconv`, `main.tex:535-542`) for arbitrary quantum
  instruments (both retaining and discarding the classical bit `c₀`).
* `Papers.arxiv_2501_04168.corollary_guess`: unconditional proof of Corollary 3.3
  (`cor:guess`, `main.tex:611-622`): guessing probability for `b₁` is at most `0.65`.
-/

public section

namespace Papers.arxiv_2501_04168

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### $2 \times 2$ Hermitian Determinant and Trace-Norm Identities -/

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit determinant formula for a `Bool × Bool` complex matrix. -/
private theorem det_bool (M : Matrix Bool Bool ℂ) :
    M.det = M false false * M true true - M false true * M true false := by
  rw [← Matrix.det_reindex_self boolEquivFin2 M, Matrix.det_fin_two]
  simp [Matrix.reindex_apply, boolEquivFin2]

/-- The determinant of a unitary conjugate equals the original determinant. -/
private theorem det_conjStarAlgAut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M).det = M.det := by
  rw [Unitary.conjStarAlgAut_apply]
  change ((U : Matrix ι ι ℂ) * M * (star U : Matrix ι ι ℂ)).det = M.det
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Unitary.coe_star,
    Unitary.coe_mul_star_self, Matrix.det_one, one_mul]

/-- The trace of a unitary conjugate equals the original trace. -/
private theorem trace_conjStarAlgAut' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M).trace = M.trace := by
  rw [Unitary.conjStarAlgAut_apply]
  change ((U : Matrix ι ι ℂ) * M * (star U : Matrix ι ι ℂ)).trace = M.trace
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- For a `2 × 2` Hermitian matrix `M` with nonpositive determinant, its trace norm equals
`√((Re Tr M)² - 4 Re det M)`. -/
private theorem traceNorm_two_by_two_of_det_nonpos {M : Matrix Bool Bool ℂ}
    (hH : M.IsHermitian) (hdet : M.det.re ≤ 0) :
    M.traceNorm = Real.sqrt (M.trace.re ^ 2 - 4 * M.det.re) := by
  let U := star hH.eigenvectorUnitary
  let e := hH.eigenvalues
  have hUD : Unitary.conjStarAlgAut ℂ (Matrix Bool Bool ℂ) U M =
      Matrix.diagonal (fun b ↦ (e b : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  have htr : M.trace.re = e true + e false := by
    have h := congrArg Matrix.trace hUD
    rw [trace_conjStarAlgAut', Matrix.trace_diagonal, Fintype.sum_bool] at h
    simpa only [Complex.add_re, Complex.ofReal_re] using congrArg Complex.re h
  have hdt : M.det.re = e true * e false := by
    have h := congrArg Matrix.det hUD
    rw [det_conjStarAlgAut, Matrix.det_diagonal, Fintype.prod_bool] at h
    simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using congrArg Complex.re h
  rw [hH.traceNorm_eq_sum_abs_eigenvalues, Fintype.sum_bool, htr, hdt]
  have habs : |e true| * |e false| = -(e true * e false) := by
    rw [← abs_mul, abs_of_nonpos (hdt ▸ hdet)]
  have hsq : (|e true| + |e false|) ^ 2 = (e true + e false) ^ 2 - 4 * (e true * e false) := by
    nlinarith [sq_abs (e true), sq_abs (e false), habs]
  rw [← hsq, Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]

/-- A `2 × 2` positive semidefinite complex matrix has nonnegative real determinant. -/
private theorem posSemidef_det_re_nonneg {E : Matrix Bool Bool ℂ} (hE : E.PosSemidef) :
    0 ≤ E.det.re := by
  let hH := hE.isHermitian
  let U := star hH.eigenvectorUnitary
  let e := hH.eigenvalues
  have hUD : Unitary.conjStarAlgAut ℂ (Matrix Bool Bool ℂ) U E =
      Matrix.diagonal (fun b ↦ (e b : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  have hdt : E.det.re = e true * e false := by
    have h := congrArg Matrix.det hUD
    rw [det_conjStarAlgAut, Matrix.det_diagonal, Fintype.prod_bool] at h
    simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using congrArg Complex.re h
  rw [hdt]
  exact mul_nonneg (hE.eigenvalues_nonneg true) (hE.eigenvalues_nonneg false)

/-- For any `2 × 2` positive semidefinite matrix `E`,
`‖√E X √E‖₁ ≤ √(4 · Re(E₀₀) · Re(E₁₁))`. -/
private theorem traceNorm_sqrt_mul_pauliX_mul_sqrt_le {E : Matrix Bool Bool ℂ}
    (hE : E.PosSemidef) :
    (CFC.sqrt E * pauliX * CFC.sqrt E).traceNorm ≤
      Real.sqrt (4 * (E false false).re * (E true true).re) := by
  let S := CFC.sqrt E
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
  have hSS : S * S = E := CFC.sqrt_mul_sqrt_self E hE.nonneg
  let M := S * pauliX * S
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_herm,
      pauliX_isHermitian.eq, ← Matrix.mul_assoc]
  have hM_tr : M.trace = (E * pauliX).trace := by
    change (S * pauliX * S).trace = (E * pauliX).trace
    rw [Matrix.trace_mul_cycle, hSS]
  have hX_det : pauliX.det = -1 := by
    rw [det_bool]
    simp [pauliX_apply]
  have hM_det : M.det = -E.det := by
    change (S * pauliX * S).det = -E.det
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hSS, hX_det]
    ring
  have hM_det_re : M.det.re ≤ 0 := by
    rw [hM_det, Complex.neg_re]
    linarith [posSemidef_det_re_nonneg hE]
  have hE_herm := hE.isHermitian
  have h00_im : (E false false).im = 0 := by
    have h := congrArg Complex.im (Matrix.IsHermitian.apply hE_herm false false)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have h11_im : (E true true).im = 0 := by
    have h := congrArg Complex.im (Matrix.IsHermitian.apply hE_herm true true)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have h10 : E true false = star (E false true) :=
    (Matrix.IsHermitian.apply hE_herm true false).symm
  have htr_re : M.trace.re = 2 * (E false true).re := by
    rw [hM_tr, Matrix.trace, Fintype.sum_bool, Matrix.diag_apply, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_bool, Fintype.sum_bool]
    simp only [pauliX_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, h10, Complex.add_re, Complex.star_def,
      Complex.conj_re]
    ring
  have hdet_re : E.det.re = (E false false).re * (E true true).re -
      ((E false true).re ^ 2 + (E false true).im ^ 2) := by
    rw [det_bool, h10]
    simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      h00_im, h11_im]
    ring
  rw [traceNorm_two_by_two_of_det_nonpos hM_herm hM_det_re, htr_re, hM_det, Complex.neg_re,
    hdet_re]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (E false true).im]

/-- Elementary inequality for `p, q ∈ [0, 1]`:
`√(p q) + √((1 - p)(1 - q)) ≤ √(1 - (p - q)²)`. -/
private theorem sqrt_prod_add_sqrt_one_sub_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q)) ≤ Real.sqrt (1 - (p - q) ^ 2) := by
  have hp1' : 0 ≤ 1 - p := by linarith
  have hq1' : 0 ≤ 1 - q := by linarith
  have hprod : Real.sqrt (p * q) * Real.sqrt ((1 - p) * (1 - q)) ≤
      (p * (1 - p) + q * (1 - q)) / 2 := by
    rw [← Real.sqrt_mul (mul_nonneg hp0 hq0)]
    have hrearr : p * q * ((1 - p) * (1 - q)) = (p * (1 - p)) * (q * (1 - q)) := by ring
    rw [hrearr, Real.sqrt_mul (mul_nonneg hp0 hp1')]
    have hsq := sq_nonneg (Real.sqrt (p * (1 - p)) - Real.sqrt (q * (1 - q)))
    nlinarith [Real.sq_sqrt (mul_nonneg hp0 hp1'), Real.sq_sqrt (mul_nonneg hq0 hq1')]
  have hsq_le : (Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q))) ^ 2 ≤ 1 - (p - q) ^ 2 := by
    nlinarith [Real.sq_sqrt (mul_nonneg hp0 hq0), Real.sq_sqrt (mul_nonneg hp1' hq1'), hprod]
  have hnn : 0 ≤ Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q)) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq_le

/-! ### Program 1 (`fig:disturbance`) and Unconditional Proof of Conjecture 3.2 -/

/-- The Lüders post-measurement channel `ρ ↦ √E₀ ρ √E₀† + √E₁ ρ √E₁†` in Program 1
(`fig:disturbance`, `main.tex:518-521`). -/
noncomputable def ludersChannel (E : POVM Bool Bool) (ρ : Matrix Bool Bool ℂ) :
    Matrix Bool Bool ℂ :=
  E.sqrtEffect false * ρ * (E.sqrtEffect false)ᴴ +
    E.sqrtEffect true * ρ * (E.sqrtEffect true)ᴴ

/-- Objective value of Program 1 (`fig:disturbance`, `main.tex:517-522`): maximum over
`b₀ ∈ {0, 1}` of the post-measurement trace distance between `E(b₀, 0)` and `E(b₀, 1)`. -/
noncomputable def disturbanceObj (E : POVM Bool Bool) : ℝ :=
  max
    (traceDistance (ludersChannel E (qracEnc (false, false)))
      (ludersChannel E (qracEnc (false, true))))
    (traceDistance (ludersChannel E (qracEnc (true, false)))
      (ludersChannel E (qracEnc (true, true))))

/-- Average `b₀`-recovery probability `(1/2) (Tr[E₀ ρ₀] + Tr[E₁ ρ₁])` (`main.tex:528`). -/
noncomputable def recoveryProb0 (E : POVM Bool Bool) : ℝ :=
  (1 / 2 : ℝ) * (E.densityProb (qracRho false) false + E.densityProb (qracRho true) true)

/-- Exact formula expressing `recoveryProb0 E` via the diagonal entries of `E.effect false`. -/
theorem recoveryProb0_eq (E : POVM Bool Bool) :
    recoveryProb0 E =
      (1 / 2 : ℝ) * (1 + (Real.sqrt 2 / 2) *
        ((E.effect false false false).re - (E.effect false true true).re)) := by
  have hsum := E.sum_densityProb (qracRho true)
  rw [Fintype.sum_bool, (isDensityMatrix_qracRho true).trace_eq_one, Complex.one_re] at hsum
  have hdiff : E.densityProb (qracRho false) false - E.densityProb (qracRho true) false =
      (Real.sqrt 2 / 2) * ((E.effect false false false).re - (E.effect false true true).re) := by
    simp only [POVM.densityProb, qracRho_eq, bitSign_false, bitSign_true, one_mul, neg_mul,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, pauliZ_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte,
      Complex.ofReal_neg, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    ring
  unfold recoveryProb0
  linarith

/-- Core trade-off bound for any two-outcome qubit POVM `E`: if `recoveryProb0 E ≥ p ≥ 1/2`, then
`(1/2) (‖√E₀ X √E₀‖₁ + ‖√E₁ X √E₁‖₁) ≤ √(1 - 2 (2p - 1)²)`. -/
theorem sum_sqrt_pauliX_traceNorm_le (E : POVM Bool Bool) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hrec : p ≤ recoveryProb0 E) :
    (1 / 2 : ℝ) * ((E.sqrtEffect false * pauliX * E.sqrtEffect false).traceNorm +
      (E.sqrtEffect true * pauliX * E.sqrtEffect true).traceNorm) ≤
      Real.sqrt (1 - 2 * (2 * p - 1) ^ 2) := by
  set a : ℝ := (E.effect false false false).re
  set b : ℝ := (E.effect false true true).re
  have hE0 := E.posSemidef false
  have hE1 := E.posSemidef true
  have hsum := E.sum_effect
  rw [Fintype.sum_bool] at hsum
  have ha0 : 0 ≤ a := (Complex.nonneg_iff.mp (hE0.diag_nonneg (i := false))).1
  have hb0 : 0 ≤ b := (Complex.nonneg_iff.mp (hE0.diag_nonneg (i := true))).1
  have h1a : (E.effect true false false).re = 1 - a := by
    have h := congrArg (fun M : Matrix Bool Bool ℂ ↦ (M false false).re) hsum
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at h
    linarith
  have h1b : (E.effect true true true).re = 1 - b := by
    have h := congrArg (fun M : Matrix Bool Bool ℂ ↦ (M true true).re) hsum
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at h
    linarith
  have ha1 : a ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (hE1.diag_nonneg (i := false))).1
    linarith
  have hb1 : b ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (hE1.diag_nonneg (i := true))).1
    linarith
  have h0 : (E.sqrtEffect false * pauliX * E.sqrtEffect false).traceNorm ≤
      2 * Real.sqrt (a * b) := by
    have h := traceNorm_sqrt_mul_pauliX_mul_sqrt_le hE0
    rw [show 4 * a * b = 2 ^ 2 * (a * b) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)] at h
    exact h
  have h1 : (E.sqrtEffect true * pauliX * E.sqrtEffect true).traceNorm ≤
      2 * Real.sqrt ((1 - a) * (1 - b)) := by
    have h := traceNorm_sqrt_mul_pauliX_mul_sqrt_le hE1
    rw [h1a, h1b, show 4 * (1 - a) * (1 - b) = 2 ^ 2 * ((1 - a) * (1 - b)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h
    exact h
  have hrec' := recoveryProb0_eq E
  have hdiff : Real.sqrt 2 * (2 * p - 1) ≤ a - b := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2 : 2 * p - 1 ≤ (Real.sqrt 2 / 2) * (a - b) := by linarith
    nlinarith [Real.sqrt_nonneg 2]
  have hsq_diff : 2 * (2 * p - 1) ^ 2 ≤ (a - b) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt 2 * (2 * p - 1) := mul_nonneg (Real.sqrt_nonneg 2) (by linarith)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hcs := sqrt_prod_add_sqrt_one_sub_le ha0 ha1 hb0 hb1
  calc
    (1 / 2 : ℝ) * ((E.sqrtEffect false * pauliX * E.sqrtEffect false).traceNorm +
        (E.sqrtEffect true * pauliX * E.sqrtEffect true).traceNorm)
        ≤ Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b)) := by linarith
    _ ≤ Real.sqrt (1 - (a - b) ^ 2) := hcs
    _ ≤ Real.sqrt (1 - 2 * (2 * p - 1) ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- Exact difference between `qracEnc (b₀, b₁)` and `qracEnc (b₀, !b₁)`. -/
theorem qracEnc_sub_flip_snd (b₀ b₁ : Bool) :
    qracEnc (b₀, b₁) - qracEnc (b₀, !b₁) =
      ((bitSign b₁ * (Real.sqrt 2 / 2) : ℝ) : ℂ) • pauliX := by
  rw [qracEnc_pauli_form b₀ b₁, qracEnc_pauli_form b₀ (!b₁)]
  ext i j
  cases b₀ <;> cases b₁ <;> cases i <;> cases j <;>
    simp only [Bool.not_false, Bool.not_true, bitSign_false, bitSign_true, one_mul, neg_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliZ_apply,
      pauliX_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.ofReal_neg] <;>
    ring

/-- Exact analytical upper bound on Program 1 (`fig:disturbance`): for every two-outcome qubit
POVM `E` with `recoveryProb0 E ≥ p ≥ 1/2`,
`disturbanceObj E ≤ √(1 - 2 (2 p - 1)²) / √2`. -/
theorem disturbanceObj_le_exact (E : POVM Bool Bool) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hrec : p ≤ recoveryProb0 E) :
    disturbanceObj E ≤ Real.sqrt (1 - 2 * (2 * p - 1) ^ 2) / Real.sqrt 2 := by
  have hbranch (b₀ : Bool) :
      traceDistance (ludersChannel E (qracEnc (b₀, false)))
        (ludersChannel E (qracEnc (b₀, true))) ≤
        Real.sqrt (1 - 2 * (2 * p - 1) ^ 2) / Real.sqrt 2 := by
    have hsub : ludersChannel E (qracEnc (b₀, false)) - ludersChannel E (qracEnc (b₀, true)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
          (E.sqrtEffect false * pauliX * E.sqrtEffect false +
            E.sqrtEffect true * pauliX * E.sqrtEffect true) := by
      unfold ludersChannel
      rw [E.conjTranspose_sqrtEffect false, E.conjTranspose_sqrtEffect true]
      have hd := qracEnc_sub_flip_snd b₀ false
      simp only [Bool.not_false, bitSign_false, one_mul] at hd
      calc
        E.sqrtEffect false * qracEnc (b₀, false) * E.sqrtEffect false +
            E.sqrtEffect true * qracEnc (b₀, false) * E.sqrtEffect true -
            (E.sqrtEffect false * qracEnc (b₀, true) * E.sqrtEffect false +
              E.sqrtEffect true * qracEnc (b₀, true) * E.sqrtEffect true)
            = E.sqrtEffect false * (qracEnc (b₀, false) - qracEnc (b₀, true)) *
                E.sqrtEffect false +
              E.sqrtEffect true * (qracEnc (b₀, false) - qracEnc (b₀, true)) *
                E.sqrtEffect true := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
          abel
        _ = _ := by
          rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
    rw [traceDistance_eq_traceNorm_div_two, hsub, Matrix.traceNorm_smul,
      Complex.norm_of_nonneg (by positivity)]
    have htri := Matrix.traceNorm_add_le
      (E.sqrtEffect false * pauliX * E.sqrtEffect false)
      (E.sqrtEffect true * pauliX * E.sqrtEffect true)
    have hbound := sum_sqrt_pauliX_traceNorm_le E hp hrec
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hdiv : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      rw [div_eq_div_iff (by norm_num) hpos2.ne', one_mul, hsq2]
    rw [hdiv]
    calc
      1 / Real.sqrt 2 *
          (E.sqrtEffect false * pauliX * E.sqrtEffect false +
            E.sqrtEffect true * pauliX * E.sqrtEffect true).traceNorm / 2
          ≤ 1 / Real.sqrt 2 *
            ((E.sqrtEffect false * pauliX * E.sqrtEffect false).traceNorm +
              (E.sqrtEffect true * pauliX * E.sqrtEffect true).traceNorm) / 2 := by
        gcongr
      _ = (1 / 2 * ((E.sqrtEffect false * pauliX * E.sqrtEffect false).traceNorm +
            (E.sqrtEffect true * pauliX * E.sqrtEffect true).traceNorm)) / Real.sqrt 2 := by
        ring
      _ ≤ Real.sqrt (1 - 2 * (2 * p - 1) ^ 2) / Real.sqrt 2 := by
        gcongr
  exact max_le (hbranch false) (hbranch true)

/-- Exact numerical optimum at `p = 0.83`: `√(1 - 2 (2 · 0.83 - 1)²) / √2 = √(161 / 2500)`. -/
theorem exact_disturbance_at_pBad :
    Real.sqrt (1 - 2 * (2 * (83 / 100 : ℝ) - 1) ^ 2) / Real.sqrt 2 = Real.sqrt (161 / 2500) := by
  rw [← Real.sqrt_div (by norm_num)]
  congr 1
  norm_num

/-- **Conjecture 3.2 (`conj:nonconv`, `main.tex:544-554`), proved unconditionally**: for every
single-qubit two-outcome POVM `E` with `recoveryProb0 E ≥ 0.83`, the objective of Program 1 is
at most `0.3` (in fact at most `√(161 / 2500) ≈ 0.25377 < 0.3`). -/
theorem conjecture_nonconv (E : POVM Bool Bool) (hrec : (83 / 100 : ℝ) ≤ recoveryProb0 E) :
    disturbanceObj E ≤ 3 / 10 := by
  have h1 := disturbanceObj_le_exact E (by norm_num) hrec
  rw [exact_disturbance_at_pBad] at h1
  have h2 : Real.sqrt (161 / 2500 : ℝ) ≤ 3 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 10)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact h1.trans h2

/-- Sharpness & feasibility witness for Program 1: the diagonal POVM with parameter
`z = 0.66 √2` satisfies `recoveryProb0 E = 0.83` and attains the exact optimum
`disturbanceObj E = √(161 / 2500) > 0.253`. -/
theorem disturbance_attained :
    ∃ E : POVM Bool Bool,
      recoveryProb0 E = 83 / 100 ∧ disturbanceObj E = Real.sqrt (161 / 2500) := by
  set z : ℝ := (66 / 100 : ℝ) * Real.sqrt 2 with hz_def
  have hz_lt : z < 1 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [hz_def]; nlinarith
  have hz_pos : 0 < z := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  set lp : ℝ := (1 + z) / 2 with hlp_def
  set lm : ℝ := (1 - z) / 2 with hlm_def
  have hlp0 : 0 ≤ lp := by rw [hlp_def]; linarith
  have hlm0 : 0 ≤ lm := by rw [hlm_def]; linarith
  let E : POVM Bool Bool :=
    { effect := fun c ↦ Matrix.diagonal fun b ↦
        if c = b then (lp : ℂ) else (lm : ℂ)
      posSemidef := fun c ↦ by
        apply Matrix.posSemidef_diagonal_iff.mpr
        intro b
        split_ifs
        · exact Complex.nonneg_iff.mpr ⟨hlp0, rfl⟩
        · exact Complex.nonneg_iff.mpr ⟨hlm0, rfl⟩
      sum_effect := by
        rw [Fintype.sum_bool]
        ext i j
        cases i <;> cases j <;>
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, Bool.false_eq_true,
            Bool.true_eq_false, ↓reduceIte, add_zero]
        · rw [← Complex.ofReal_add, hlp_def, hlm_def]
          have hsum : (1 - z) / 2 + (1 + z) / 2 = 1 := by ring
          rw [hsum, Complex.ofReal_one]
        · rw [← Complex.ofReal_add, hlp_def, hlm_def]
          have hsum : (1 + z) / 2 + (1 - z) / 2 = 1 := by ring
          rw [hsum, Complex.ofReal_one] }
  refine ⟨E, ?_, ?_⟩
  · rw [recoveryProb0_eq]
    have h00 : (E.effect false false false).re = lp := by simp [E]
    have h11 : (E.effect false true true).re = lm := by simp [E]
    rw [h00, h11, hlp_def, hlm_def, hz_def]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · have hsqrt_diag : ∀ c : Bool, E.sqrtEffect c =
        Matrix.diagonal fun b ↦ if c = b then (Real.sqrt lp : ℂ) else (Real.sqrt lm : ℂ) := by
      intro c
      unfold POVM.sqrtEffect
      apply (CFC.sqrt_eq_iff _ _ (E.posSemidef c).nonneg ?_).2
      · rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext b
        split_ifs <;> rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by assumption)]
      · apply Matrix.nonneg_iff_posSemidef.mpr
        apply Matrix.posSemidef_diagonal_iff.mpr
        intro b
        split_ifs <;> exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
    have hX_prod : E.sqrtEffect false * pauliX * E.sqrtEffect false +
        E.sqrtEffect true * pauliX * E.sqrtEffect true =
        ((2 * Real.sqrt (lp * lm) : ℝ) : ℂ) • pauliX := by
      rw [hsqrt_diag false, hsqrt_diag true]
      ext i j
      cases i <;> cases j <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply,
          pauliX_apply, Matrix.smul_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Bool.not_false, Bool.not_true, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, Real.sqrt_mul hlp0, Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
        ring
    have hX_tn : pauliX.traceNorm = 2 := by
      rw [traceNorm_two_by_two_of_det_nonpos pauliX_isHermitian]
      · have htr : pauliX.trace = 0 := by simp [Matrix.trace, pauliX_apply]
        have hdt : pauliX.det = -1 := by rw [det_bool]; simp [pauliX_apply]
        rw [htr, hdt]
        simp only [Complex.zero_re, Complex.neg_re, Complex.one_re, zero_pow (by norm_num : 2 ≠ 0),
          mul_neg, mul_one, sub_neg_eq_add, zero_add]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      · rw [det_bool]; simp [pauliX_apply]
    have hbranch (b₀ : Bool) :
        traceDistance (ludersChannel E (qracEnc (b₀, false)))
          (ludersChannel E (qracEnc (b₀, true))) = Real.sqrt (161 / 2500) := by
      have hsub : ludersChannel E (qracEnc (b₀, false)) - ludersChannel E (qracEnc (b₀, true)) =
          ((Real.sqrt 2 * Real.sqrt (lp * lm) : ℝ) : ℂ) • pauliX := by
        unfold ludersChannel
        rw [E.conjTranspose_sqrtEffect false, E.conjTranspose_sqrtEffect true]
        have hd := qracEnc_sub_flip_snd b₀ false
        simp only [Bool.not_false, bitSign_false, one_mul] at hd
        have h1 : E.sqrtEffect false * qracEnc (b₀, false) * E.sqrtEffect false +
            E.sqrtEffect true * qracEnc (b₀, false) * E.sqrtEffect true -
            (E.sqrtEffect false * qracEnc (b₀, true) * E.sqrtEffect false +
              E.sqrtEffect true * qracEnc (b₀, true) * E.sqrtEffect true) =
            ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
              (E.sqrtEffect false * pauliX * E.sqrtEffect false +
                E.sqrtEffect true * pauliX * E.sqrtEffect true) := by
          calc
            _ = E.sqrtEffect false * (qracEnc (b₀, false) - qracEnc (b₀, true)) *
                  E.sqrtEffect false +
                E.sqrtEffect true * (qracEnc (b₀, false) - qracEnc (b₀, true)) *
                  E.sqrtEffect true := by
              simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
            _ = _ := by
              rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
        rw [h1, hX_prod, smul_smul, ← Complex.ofReal_mul]
        congr 1; congr 1; ring
      rw [traceDistance_eq_traceNorm_div_two, hsub, Matrix.traceNorm_smul,
        Complex.norm_of_nonneg (by positivity), hX_tn]
      have hmul : Real.sqrt 2 * Real.sqrt (lp * lm) * 2 / 2 = Real.sqrt (2 * (lp * lm)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hmul]
      congr 1
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [hlp_def, hlm_def, hz_def]
      nlinarith
    simp only [disturbanceObj, hbranch, max_self]

/-! ### Auxiliary States, Instrument Compression, Claim 3.1, and Corollary 3.3 -/

/-- Kraus operator `1_ι ⊗ |v_j⟩` built from a unitary `U` and nonnegative weights `e`. -/
private noncomputable def spectralTensorKraus {ι κ : Type*} [DecidableEq ι]
    (U : Matrix κ κ ℂ) (e : κ → ℝ) (j : κ) : Matrix (ι × κ) ι ℂ :=
  fun p i₂ ↦ if p.1 = i₂ then (Real.sqrt (e j) : ℂ) * U p.2 j else 0

private theorem spectralTensorKraus_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (e : κ → ℝ)
    (hU : Uᴴ * U = 1) (he : ∀ j, 0 ≤ e j) (htr : ∑ j : κ, (e j : ℂ) = 1) :
    ∑ j : κ, (spectralTensorKraus (ι := ι) U e j)ᴴ *
        spectralTensorKraus (ι := ι) U e j = 1 := by
  ext i₁ i₂
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hterm (j : κ) :
      ((spectralTensorKraus (ι := ι) U e j)ᴴ *
        spectralTensorKraus (ι := ι) U e j) i₁ i₂ =
      if i₁ = i₂ then (e j : ℂ) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hconj (i : ι) (k : κ) :
        (spectralTensorKraus (ι := ι) U e j)ᴴ i₁ (i, k) =
          if i = i₁ then (Real.sqrt (e j) : ℂ) * star (U k j) else 0 := by
      rw [Matrix.conjTranspose_apply, spectralTensorKraus]
      split_ifs
      · simp [mul_comm]
      · simp
    simp_rw [hconj, spectralTensorKraus]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i₁]
      · simp only [↓reduceIte]
        have hcol : ∑ k : κ, star (U k j) * U k j = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
            congrFun (congrFun hU j) j
        calc
          ∑ k : κ, (Real.sqrt (e j) : ℂ) * star (U k j) * ((Real.sqrt (e j) : ℂ) * U k j)
              = ((Real.sqrt (e j) : ℂ) * (Real.sqrt (e j) : ℂ)) *
                  ∑ k : κ, star (U k j) * U k j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (e j : ℂ) := by
            rw [hcol, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (he j)]
      · intro i _ hne
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : i = i₁
      · subst h1; simp [hi]
      · simp [h1]
  simp_rw [hterm]
  split_ifs
  · exact htr
  · simp

private theorem spectralTensorKraus_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (U : Matrix κ κ ℂ) (e : κ → ℝ) (aux : Matrix κ κ ℂ)
    (he : ∀ j, 0 ≤ e j)
    (hspec : ∀ k₁ k₂, aux k₁ k₂ = ∑ j : κ, (e j : ℂ) * U k₁ j * star (U k₂ j))
    (Δ : Matrix ι ι ℂ) :
    ∑ j : κ, spectralTensorKraus U e j * Δ * (spectralTensorKraus U e j)ᴴ = Δ ⊗ₖ aux := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  rw [Matrix.sum_apply, Matrix.kroneckerMap_apply, hspec k₁ k₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ x : ι, (spectralTensorKraus (ι := ι) U e j * Δ) (i₁, k₁) x =
      (Real.sqrt (e j) : ℂ) * U k₁ j * Δ i₁ x := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp [spectralTensorKraus]
    · intro a _ ha; simp [spectralTensorKraus, ha.symm]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  have h2 : (spectralTensorKraus (ι := ι) U e j)ᴴ i₂ (i₂, k₂) =
      (Real.sqrt (e j) : ℂ) * star (U k₂ j) := by
    rw [Matrix.conjTranspose_apply, spectralTensorKraus]
    simp [mul_comm]
  have h3 : ∀ x : ι, x ≠ i₂ → (spectralTensorKraus (ι := ι) U e j)ᴴ x (i₂, k₂) = 0 := by
    intro x hx
    rw [Matrix.conjTranspose_apply, spectralTensorKraus]
    simp [hx.symm]
  rw [Matrix.mul_apply, Finset.sum_eq_single i₂]
  · rw [h1 i₂, h2]
    have hsq : (Real.sqrt (e j) : ℂ) * (Real.sqrt (e j) : ℂ) = (e j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (he j)]
    calc
      (Real.sqrt (e j) : ℂ) * U k₁ j * Δ i₁ i₂ * ((Real.sqrt (e j) : ℂ) * star (U k₂ j))
          = Δ i₁ i₂ * (((Real.sqrt (e j) : ℂ) * (Real.sqrt (e j) : ℂ)) *
              U k₁ j * star (U k₂ j)) := by ring
      _ = Δ i₁ i₂ * ((e j : ℂ) * U k₁ j * star (U k₂ j)) := by rw [hsq]
  · intro x _ hx; rw [h3 x hx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i₂) h

/-- Spectral decomposition data for a density matrix `aux`: unitary `U` and eigenvalues `e`
reproducing `aux k₁ k₂ = ∑_j e_j U_{k₁ j} conj(U_{k₂ j})`. -/
private theorem densityMatrix_spectral_entries {κ : Type*} [Fintype κ] [DecidableEq κ]
    {aux : Matrix κ κ ℂ} (haux : IsDensityMatrix aux) :
    let hH := haux.posSemidef.isHermitian
    let U : Matrix κ κ ℂ := hH.eigenvectorUnitary
    let e := hH.eigenvalues
    Uᴴ * U = 1 ∧ (∀ j, 0 ≤ e j) ∧ (∑ j : κ, (e j : ℂ) = 1) ∧
      (∀ k₁ k₂, aux k₁ k₂ = ∑ j : κ, (e j : ℂ) * U k₁ j * star (U k₂ j)) := by
  intro hH U e
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have htr : ∑ j : κ, (e j : ℂ) = 1 := by
    have h := congrArg Matrix.trace hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [trace_conjStarAlgAut', haux.trace_eq_one, Matrix.trace_diagonal] at h
    exact h.symm
  have hspec : aux = U * Matrix.diagonal (fun j ↦ (e j : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, Complex.coe_algebraMap,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  refine ⟨hU, haux.posSemidef.eigenvalues_nonneg, htr, fun k₁ k₂ ↦ ?_⟩
  conv_lhs => rw [hspec]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Matrix.conjTranspose_apply, mul_comm]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Tensoring a matrix with an auxiliary density matrix preserves the trace norm exactly. -/
theorem traceNorm_kronecker_density {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Δ : Matrix ι ι ℂ) {aux : Matrix κ κ ℂ}
    (haux : IsDensityMatrix aux) :
    (Δ ⊗ₖ aux).traceNorm = Δ.traceNorm := by
  apply le_antisymm
  · obtain ⟨hU, he, htr, hspec⟩ := densityMatrix_spectral_entries haux
    let hH := haux.posSemidef.isHermitian
    let U : Matrix κ κ ℂ := hH.eigenvectorUnitary
    let e := hH.eigenvalues
    rw [← spectralTensorKraus_apply U e aux he hspec Δ]
    exact traceNorm_kraus_le Finset.univ (spectralTensorKraus U e)
      (spectralTensorKraus_sum U e hU he htr) Δ
  · have hpt : partialTraceRight (Δ ⊗ₖ aux) = Δ := by
      rw [partialTraceRight_kronecker, haux.trace_eq_one, one_smul]
    simpa only [hpt] using traceNorm_partialTraceRight_le (Δ ⊗ₖ aux)

/-- Tensoring two states with the same independent auxiliary density matrix preserves their trace
distance (`main.tex:540`, `610`). -/
theorem traceDistance_kronecker_density {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ σ : Matrix ι ι ℂ) {aux : Matrix κ κ ℂ}
    (haux : IsDensityMatrix aux) :
    traceDistance (ρ ⊗ₖ aux) (σ ⊗ₖ aux) = traceDistance ρ σ := by
  rw [traceDistance_eq_traceNorm_div_two, traceDistance_eq_traceNorm_div_two]
  have hsub : ρ ⊗ₖ aux - σ ⊗ₖ aux = (ρ - σ) ⊗ₖ aux := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [Matrix.kroneckerMap_apply, sub_mul]
  rw [hsub, traceNorm_kronecker_density (ρ - σ) haux]

/-- Absorb an independent input ancilla density matrix `aux₀` into a quantum instrument acting on
`ι × κ₀`, yielding an equivalent quantum instrument acting directly on `ι`. -/
noncomputable def QuantumInstrument.absorbAncilla {A ι κ₀ ι' κ : Type*} [Fintype A]
    [Fintype ι] [DecidableEq ι] [Fintype κ₀] [DecidableEq κ₀] [Fintype ι'] [Fintype κ]
    (I : QuantumInstrument A (ι × κ₀) ι' κ) (aux₀ : Matrix κ₀ κ₀ ℂ)
    (haux₀ : IsDensityMatrix aux₀) : QuantumInstrument A ι ι' (κ × κ₀) where
  kraus a kj :=
    let hH := haux₀.posSemidef.isHermitian
    I.kraus a kj.1 * spectralTensorKraus hH.eigenvectorUnitary hH.eigenvalues kj.2
  sum_kraus := by
    obtain ⟨hU, he, htr, _⟩ := densityMatrix_spectral_entries haux₀
    let hH := haux₀.posSemidef.isHermitian
    let U : Matrix κ₀ κ₀ ℂ := hH.eigenvectorUnitary
    let e := hH.eigenvalues
    let K := spectralTensorKraus (ι := ι) U e
    have hstep : ∀ j : κ₀,
        ∑ a : A, ∑ k : κ, (I.kraus a k * K j)ᴴ * (I.kraus a k * K j) = (K j)ᴴ * K j := by
      intro j
      calc
        ∑ a : A, ∑ k : κ, (I.kraus a k * K j)ᴴ * (I.kraus a k * K j)
            = (K j)ᴴ * (∑ a : A, ∑ k : κ, (I.kraus a k)ᴴ * I.kraus a k) * K j := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        _ = (K j)ᴴ * K j := by rw [I.sum_kraus, Matrix.mul_one]
    calc
      ∑ a : A, ∑ kj : κ × κ₀, (I.kraus a kj.1 * K kj.2)ᴴ * (I.kraus a kj.1 * K kj.2)
          = ∑ j : κ₀, ∑ a : A, ∑ k : κ, (I.kraus a k * K j)ᴴ * (I.kraus a k * K j) := by
        simp_rw [Fintype.sum_prod_type]
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ j : κ₀, (K j)ᴴ * K j := Finset.sum_congr rfl fun j _ ↦ hstep j
      _ = 1 := spectralTensorKraus_sum U e hU he htr

/-- Applying `I.absorbAncilla aux₀` to `ρ` matches applying `I` to `ρ ⊗ₖ aux₀`. -/
theorem QuantumInstrument.absorbAncilla_apply {A ι κ₀ ι' κ : Type*} [Fintype A]
    [Fintype ι] [DecidableEq ι] [Fintype κ₀] [DecidableEq κ₀] [Fintype ι'] [Fintype κ]
    (I : QuantumInstrument A (ι × κ₀) ι' κ) (aux₀ : Matrix κ₀ κ₀ ℂ)
    (haux₀ : IsDensityMatrix aux₀) (a : A) (ρ : Matrix ι ι ℂ) :
    (I.absorbAncilla aux₀ haux₀).apply a ρ = I.apply a (ρ ⊗ₖ aux₀) := by
  obtain ⟨_, he, _, hspec⟩ := densityMatrix_spectral_entries haux₀
  rw [QuantumInstrument.apply_eq_sum, QuantumInstrument.apply_eq_sum,
    ← spectralTensorKraus_apply (ι := ι)
      (haux₀.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ₀ κ₀ ℂ)
      haux₀.posSemidef.isHermitian.eigenvalues aux₀ he hspec ρ]
  simp only [QuantumInstrument.absorbAncilla, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The classical-quantum channel of `I.absorbAncilla aux₀` matches `I.cqChannel (ρ ⊗ₖ aux₀)`. -/
theorem QuantumInstrument.absorbAncilla_cqChannel {A ι κ₀ ι' κ : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] [Fintype κ₀] [DecidableEq κ₀] [Fintype ι'] [Fintype κ]
    (I : QuantumInstrument A (ι × κ₀) ι' κ) (aux₀ : Matrix κ₀ κ₀ ℂ)
    (haux₀ : IsDensityMatrix aux₀) (ρ : Matrix ι ι ℂ) :
    (I.absorbAncilla aux₀ haux₀).cqChannel ρ = I.cqChannel (ρ ⊗ₖ aux₀) := by
  simp only [QuantumInstrument.cqChannel_eq_sum, QuantumInstrument.absorbAncilla_apply]

/-- For every branch `a` of a quantum instrument `I` and every operator `Δ`,
`‖I_a(Δ)‖₁ ≤ ‖√E_a Δ √E_a‖₁`, where `E_a = I.toPOVM.effect a`. -/
theorem traceNorm_instrument_apply_le_sqrtEffect {A ι ι' κ : Type*} [Fintype A]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
    (I : QuantumInstrument A ι ι' κ) (a : A) (Δ : Matrix ι ι ℂ) :
    (I.apply a Δ).traceNorm ≤
      (I.toPOVM.sqrtEffect a * Δ * I.toPOVM.sqrtEffect a).traceNorm := by
  classical
  let V : Matrix (ι' × κ) ι ℂ := fun p i ↦ I.kraus a p.2 p.1 i
  let S : Matrix ι ι ℂ := I.toPOVM.sqrtEffect a
  let Jinl : Matrix ((ι' × κ) ⊕ ι) (ι' × κ) ℂ :=
    fun x pk ↦ match x with | Sum.inl pk' => if pk' = pk then 1 else 0 | Sum.inr _ => 0
  let Jinr : Matrix ((ι' × κ) ⊕ ι) ι ℂ :=
    fun x i ↦ match x with | Sum.inl _ => 0 | Sum.inr i' => if i' = i then 1 else 0
  have hJinl : Jinlᴴ * Jinl = 1 := by
    ext pk₁ pk₂
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simp [Jinl, eq_comm]
  have hJinr : Jinrᴴ * Jinr = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    simp [Jinr, eq_comm]
  have hVV : Vᴴ * V = I.toPOVM.effect a := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, I.toPOVM_effect,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  have hGram : (Jinr * S)ᴴ * (Jinr * S) = (Jinl * V)ᴴ * (Jinl * V) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Jinrᴴ Jinr, hJinr, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Jinlᴴ Jinl, hJinl, Matrix.one_mul, hVV,
      I.toPOVM.conjTranspose_sqrtEffect a, I.toPOVM.sqrtEffect_mul_self a]
  obtain ⟨U, hU, hUB⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq (Jinr * S) (Jinl * V)
    hGram
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hpt : partialTraceRight (V * Δ * Vᴴ) = I.apply a Δ := by
    ext p₁ p₂
    rw [partialTraceRight_apply, I.apply_eq_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  have hnorm_eq : (V * Δ * Vᴴ).traceNorm = (S * Δ * S).traceNorm := by
    calc
      (V * Δ * Vᴴ).traceNorm = (Jinl * (V * Δ * Vᴴ) * Jinlᴴ).traceNorm :=
        (Matrix.traceNorm_isometry_conj hJinl _).symm
      _ = ((Jinl * V) * Δ * (Jinl * V)ᴴ).traceNorm := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((U * (Jinr * S)) * Δ * (U * (Jinr * S))ᴴ).traceNorm := by rw [hUB]
      _ = (U * ((Jinr * S) * Δ * (Jinr * S)ᴴ) * Uᴴ).traceNorm := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((Jinr * S) * Δ * (Jinr * S)ᴴ).traceNorm :=
        Matrix.traceNorm_isometry_conj hUU _
      _ = (Jinr * (S * Δ * Sᴴ) * Jinrᴴ).traceNorm := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (S * Δ * Sᴴ).traceNorm := Matrix.traceNorm_isometry_conj hJinr _
      _ = (S * Δ * S).traceNorm := by rw [I.toPOVM.conjTranspose_sqrtEffect a]
  rw [← hpt, ← hnorm_eq]
  exact traceNorm_partialTraceRight_le (V * Δ * Vᴴ)

/-- Trace norm of a single classical-register block `|a⟩⟨a| ⊗ M` equals `‖M‖₁`. -/
private theorem traceNorm_single_kronecker {A ι' : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι'] [DecidableEq ι'] (a : A) (M : Matrix ι' ι' ℂ) :
    (Matrix.single a a (1 : ℂ) ⊗ₖ M).traceNorm = M.traceNorm := by
  let J : Matrix (A × ι') ι' ℂ := fun p j ↦ if p.1 = a ∧ p.2 = j then 1 else 0
  have hJ : Jᴴ * J = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp_rw [Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single i₁]
      · by_cases h : i₁ = i₂ <;> simp [J, h]
      · intro k _ hk; simp [J, hk]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    · intro b _ hb; exact Finset.sum_eq_zero fun k _ ↦ by simp [J, hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hJM : J * M * Jᴴ = Matrix.single a a (1 : ℂ) ⊗ₖ M := by
    ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
    rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    simp_rw [Matrix.conjTranspose_apply]
    by_cases hb1 : b₁ = a <;> by_cases hb2 : b₂ = a
    · subst hb1 hb2
      rw [Finset.sum_eq_single i₂]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
        · simp [J]
        · intro k _ hk; simp [J, hk.symm]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · intro k _ hk; simp [J, hk.symm]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · simp only [hb1, Ne.symm hb2, and_false, ↓reduceIte, zero_mul]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [J, hb2]
    · simp only [Ne.symm hb1, false_and, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h0 : (J * M) (b₁, i₁) k = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [J, hb1]
      rw [h0, zero_mul]
    · simp only [Ne.symm hb1, false_and, ↓reduceIte, zero_mul]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [J, hb2]
  rw [← hJM]
  exact Matrix.traceNorm_isometry_conj hJ M

/-- **Claim 3.1 (`claim:nonconv`, `main.tex:535-542`), classical-quantum form**: for any quantum
instrument `M` outputting a classical bit `c₀` and post-measurement quantum state, and any
auxiliary density matrix `aux` independent of `b₁`, if `M` recovers `b₀` with probability
`≥ 0.83`, then for all `b₀, b₁ ∈ {0, 1}`,
`T(M.cqChannel(E(b₀, b₁)) ⊗ aux, M.cqChannel(E(b₀, 1 - b₁)) ⊗ aux) ≤ 0.3`. -/
theorem claim_nonconv_cq {ι' κ κ₁ : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype κ]
    [Fintype κ₁] [DecidableEq κ₁]
    (M : QuantumInstrument Bool Bool ι' κ) {aux : Matrix κ₁ κ₁ ℂ} (haux : IsDensityMatrix aux)
    (hrec : (83 / 100 : ℝ) ≤ recoveryProb0 M.toPOVM) (b₀ b₁ : Bool) :
    traceDistance (M.cqChannel (qracEnc (b₀, b₁)) ⊗ₖ aux)
      (M.cqChannel (qracEnc (b₀, !b₁)) ⊗ₖ aux) ≤ 3 / 10 := by
  rw [traceDistance_kronecker_density _ _ haux]
  have hsub : M.cqChannel (qracEnc (b₀, b₁)) - M.cqChannel (qracEnc (b₀, !b₁)) =
      ((bitSign b₁ * (Real.sqrt 2 / 2) : ℝ) : ℂ) •
        (Matrix.single false false (1 : ℂ) ⊗ₖ M.apply false pauliX +
          Matrix.single true true (1 : ℂ) ⊗ₖ M.apply true pauliX) := by
    rw [← M.cqChannel_sub, qracEnc_sub_flip_snd b₀ b₁, M.cqChannel_smul, M.cqChannel_eq_sum,
      Fintype.sum_bool, add_comm]
  rw [traceDistance_eq_traceNorm_div_two, hsub, Matrix.traceNorm_smul]
  have hnorm_coeff : ‖((bitSign b₁ * (Real.sqrt 2 / 2) : ℝ) : ℂ)‖ = Real.sqrt 2 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hbs : |bitSign b₁| = 1 := by cases b₁ <;> simp
    rw [hbs, one_mul, abs_of_nonneg (by positivity)]
  rw [hnorm_coeff]
  have htri := Matrix.traceNorm_add_le
    (Matrix.single false false (1 : ℂ) ⊗ₖ M.apply false pauliX)
    (Matrix.single true true (1 : ℂ) ⊗ₖ M.apply true pauliX)
  rw [traceNorm_single_kronecker false, traceNorm_single_kronecker true] at htri
  have hb0 := traceNorm_instrument_apply_le_sqrtEffect M false pauliX
  have hb1 := traceNorm_instrument_apply_le_sqrtEffect M true pauliX
  have hbound := sum_sqrt_pauliX_traceNorm_le M.toPOVM (by norm_num) hrec
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff (by norm_num) hpos2.ne', one_mul, hsq2]
  have hnum : Real.sqrt (1 - 2 * (2 * (83 / 100 : ℝ) - 1) ^ 2) / Real.sqrt 2 ≤ 3 / 10 := by
    rw [exact_disturbance_at_pBad, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 10)]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc
    Real.sqrt 2 / 2 *
        (Matrix.single false false (1 : ℂ) ⊗ₖ M.apply false pauliX +
          Matrix.single true true (1 : ℂ) ⊗ₖ M.apply true pauliX).traceNorm / 2
        ≤ Real.sqrt 2 / 2 *
          ((M.apply false pauliX).traceNorm + (M.apply true pauliX).traceNorm) / 2 := by
      gcongr
    _ ≤ Real.sqrt 2 / 2 *
          ((M.toPOVM.sqrtEffect false * pauliX * M.toPOVM.sqrtEffect false).traceNorm +
            (M.toPOVM.sqrtEffect true * pauliX * M.toPOVM.sqrtEffect true).traceNorm) / 2 := by
      gcongr
    _ = (1 / 2 * ((M.toPOVM.sqrtEffect false * pauliX * M.toPOVM.sqrtEffect false).traceNorm +
          (M.toPOVM.sqrtEffect true * pauliX * M.toPOVM.sqrtEffect true).traceNorm)) /
          Real.sqrt 2 := by
      rw [hdiv]; ring
    _ ≤ Real.sqrt (1 - 2 * (2 * (83 / 100 : ℝ) - 1) ^ 2) / Real.sqrt 2 := by gcongr
    _ ≤ 3 / 10 := hnum

/-- **Claim 3.1 (`claim:nonconv`, `main.tex:535-542`)**: for any quantum instrument `M` whose
marginal post-measurement state is `M.marginalChannel` and any auxiliary density matrix `aux`
independent of `b₁`, if `M` recovers `b₀` with probability `≥ 0.83`, then
`T(M.marginalChannel(E(b₀, b₁)) ⊗ aux, M.marginalChannel(E(b₀, 1 - b₁)) ⊗ aux) ≤ 0.3`. -/
theorem claim_nonconv {ι' κ κ₁ : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype κ]
    [Fintype κ₁] [DecidableEq κ₁]
    (M : QuantumInstrument Bool Bool ι' κ) {aux : Matrix κ₁ κ₁ ℂ} (haux : IsDensityMatrix aux)
    (hrec : (83 / 100 : ℝ) ≤ recoveryProb0 M.toPOVM) (b₀ b₁ : Bool) :
    traceDistance (M.marginalChannel (qracEnc (b₀, b₁)) ⊗ₖ aux)
      (M.marginalChannel (qracEnc (b₀, !b₁)) ⊗ₖ aux) ≤ 3 / 10 := by
  rw [traceDistance_kronecker_density _ _ haux, ← M.partialTraceLeft_cqChannel,
    ← M.partialTraceLeft_cqChannel]
  have hdp := traceDistance_partialTraceLeft_le (M.cqChannel (qracEnc (b₀, b₁)))
    (M.cqChannel (qracEnc (b₀, !b₁)))
  have hcq := claim_nonconv_cq M haux hrec b₀ b₁
  rw [traceDistance_kronecker_density _ _ haux] at hcq
  exact hdp.trans hcq

/-- **Corollary 3.3 (`cor:guess`, `main.tex:611-622`)**: suppose a quantum instrument `M` acts on
`E(b₀, b₁) ⊗ aux₀` (with `aux₀` independent of `(b₀, b₁)`) and recovers `b₀` with average
probability `≥ 0.83`. Then for any auxiliary state `aux₁` independent of `b₁` and any subsequent
measurement `M'` given `(M(E(b₀, b₁) ⊗ aux₀), b₀, aux₁)`, the probability of correctly guessing
`b₁` is at most `0.65`. -/
theorem corollary_guess {κ₀ ι' κ κ₁ : Type*} [Fintype κ₀] [DecidableEq κ₀] [Fintype ι']
    [DecidableEq ι'] [Fintype κ] [Fintype κ₁] [DecidableEq κ₁]
    (M : QuantumInstrument Bool (Bool × κ₀) ι' κ)
    {aux₀ : Matrix κ₀ κ₀ ℂ} (haux₀ : IsDensityMatrix aux₀)
    {aux₁ : Matrix κ₁ κ₁ ℂ} (haux₁ : IsDensityMatrix aux₁)
    (hrec : (83 / 100 : ℝ) ≤
      (1 / 4 : ℝ) * ∑ b : Bool × Bool, M.toPOVM.densityProb (qracEnc b ⊗ₖ aux₀) b.1)
    (M' : Bool → POVM Bool ((Bool × ι') × κ₁)) :
    (1 / 4 : ℝ) * ∑ b : Bool × Bool,
        (M' b.1).densityProb (M.cqChannel (qracEnc b ⊗ₖ aux₀) ⊗ₖ aux₁) b.2 ≤
      65 / 100 := by
  let M₀ := M.absorbAncilla aux₀ haux₀
  have hrec0 : (83 / 100 : ℝ) ≤ recoveryProb0 M₀.toPOVM := by
    have heq : recoveryProb0 M₀.toPOVM =
        (1 / 4 : ℝ) * ∑ b : Bool × Bool, M.toPOVM.densityProb (qracEnc b ⊗ₖ aux₀) b.1 := by
      have hprob (b : Bool × Bool) :
          M₀.toPOVM.densityProb (qracEnc b) b.1 = M.toPOVM.densityProb (qracEnc b ⊗ₖ aux₀) b.1 := by
        rw [← M₀.re_trace_apply, M.absorbAncilla_apply, M.re_trace_apply]
      have hrho (b₀ : Bool) :
          M₀.toPOVM.densityProb (qracRho b₀) b₀ =
            (1 / 2 : ℝ) * (M₀.toPOVM.densityProb (qracEnc (b₀, false)) b₀ +
              M₀.toPOVM.densityProb (qracEnc (b₀, true)) b₀) := by
        rw [qracRho_eq_avg]
        rw [show (2⁻¹ : ℂ) • (qracEnc (b₀, false) + qracEnc (b₀, true)) =
            (2⁻¹ : ℝ) • (qracEnc (b₀, false) + qracEnc (b₀, true)) by
          ext i j; simp [Complex.real_smul, mul_add]]
        rw [POVM.densityProb_smul, POVM.densityProb_add]
        ring
      rw [recoveryProb0, hrho false, hrho true, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_bool, Fintype.sum_bool]
      simp only [hprob]
      ring
    linarith
  have hforb (b₀ : Bool) :
      (1 / 2 : ℝ) *
        ((M' b₀).densityProb (M.cqChannel (qracEnc (b₀, false) ⊗ₖ aux₀) ⊗ₖ aux₁) false +
          (M' b₀).densityProb (M.cqChannel (qracEnc (b₀, true) ⊗ₖ aux₀) ⊗ₖ aux₁) true) ≤
        65 / 100 := by
    rw [← M.absorbAncilla_cqChannel aux₀ haux₀, ← M.absorbAncilla_cqChannel aux₀ haux₀]
    have hdm0 : IsDensityMatrix (M₀.cqChannel (qracEnc (b₀, false)) ⊗ₖ aux₁) :=
      ⟨(M₀.cqChannel_isDensityMatrix (isDensityMatrix_qracEnc _)).posSemidef.kronecker
          haux₁.posSemidef,
        by rw [Matrix.trace_kronecker,
            (M₀.cqChannel_isDensityMatrix (isDensityMatrix_qracEnc _)).trace_eq_one,
            haux₁.trace_eq_one, mul_one]⟩
    have hdm1 : IsDensityMatrix (M₀.cqChannel (qracEnc (b₀, true)) ⊗ₖ aux₁) :=
      ⟨(M₀.cqChannel_isDensityMatrix (isDensityMatrix_qracEnc _)).posSemidef.kronecker
          haux₁.posSemidef,
        by rw [Matrix.trace_kronecker,
            (M₀.cqChannel_isDensityMatrix (isDensityMatrix_qracEnc _)).trace_eq_one,
            haux₁.trace_eq_one, mul_one]⟩
    have hhel := distinguish_prob_le (M' b₀) hdm0 hdm1
    have htd := claim_nonconv_cq M₀ haux₁ hrec0 b₀ false
    simp only [Bool.not_false] at htd
    linarith
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  linarith [hforb false, hforb true]

end Papers.arxiv_2501_04168
