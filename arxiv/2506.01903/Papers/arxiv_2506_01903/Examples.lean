module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han-Hsuan Lin, Ronald de Wolf, "Getting
   almost all the bits from a quantum random access code", arXiv:2506.01903,
   https://arxiv.org/abs/2506.01903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import Papers.arxiv_2506_01903.Defs
public import Papers.arxiv_2506_01903.PGM
public import Papers.arxiv_2506_01903.MaxInfo
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Concrete 2-to-1 QRAC Example, PGM Tightness, and Non-Vacuity Witnesses

This module formalizes the standard 2-to-1 QRAC example from Section 1.1 and Figure 1
(`main.tex:150-173`) and its exact Pretty Good Measurement (PGM) analysis from Section 2.1
(`main.tex:263-267`) of Han-Hsuan Lin and Ronald de Wolf, *Getting almost all the bits from a
quantum random access code* (`arXiv:2506.01903`). It also provides unconditional non-degenerate
joint non-vacuity witnesses for the core structures (`QRAC`, `ClassicalRAC`, `ClassicalChannel`,
`CPTPMap`, `OneWayProtocol`).

## Main definitions

* `Papers.arxiv_2506_01903.twoToOneVec`: the four pure qubit states
  `cos(π/8)|0⟩ + (-1)^b sin(π/8)|1⟩` and `(-1)^b sin(π/8)|0⟩ + cos(π/8)|1⟩` (`main.tex:150-152`).
* `Papers.arxiv_2506_01903.twoToOneQRAC`: the `(2, 1, cos²(π/8))`-QRAC (Figure 1).
* `Papers.arxiv_2506_01903.bscClassicalChannel`: a non-degenerate binary symmetric channel
  with crossover probability `1 / 4`.
* `Papers.arxiv_2506_01903.bscClassicalRAC`: a non-degenerate randomized `(2, 2, 3/4)` classical
  random access code.

## Main results

* `Papers.arxiv_2506_01903.twoToOneQRAC_prob_bounds`: `1 / 2 < cos²(π/8) < 1`.
* `Papers.arxiv_2506_01903.twoToOneQRAC_uniform_avg`: the uniform average state is `(1 / 2) • I`
  (`main.tex:264`).
* `Papers.arxiv_2506_01903.twoToOneQRAC_pgm_effect`: `Q_y = (1 / 2) • ρ_y` (`main.tex:264`).
* `Papers.arxiv_2506_01903.twoToOneQRAC_pgm_successProb` and
  `Papers.arxiv_2506_01903.twoToOneQRAC_maxSuccessProb`: `p_PGM = p_max = 1 / 2`
  (`main.tex:265`).
* `Papers.arxiv_2506_01903.twoToOneQRAC_pgm_bit_accuracy`: exact per-bit PGM accuracy `3 / 4 =
  1 - 2 p (1 - p)` (`main.tex:266`).
* `Papers.arxiv_2506_01903.twoToOneQRAC_pgm_expectedHammingDistAt`: exact expected Hamming
  distance `1 / 2 = 2 p (1 - p) * 2`, showing tightness of Theorems 2 and 3.
-/

public section

namespace Papers.arxiv_2506_01903

open Matrix Finset
open Cslib.Quantum
open Cslib.Probability.PMF

/-! ### Trigonometric identities for `π / 8` -/

section TrigPiDiv8

private theorem cos_sq_sub_sin_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 = Real.sqrt 2 / 2 := by
  have h := Real.cos_two_mul' (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h
  linarith

private theorem two_mul_sin_mul_cos_pi_div_eight :
    2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 2 := by
  have h := Real.sin_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
  linarith

private theorem cos_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 = (1 + Real.sqrt 2 / 2) / 2 := by
  have h1 := Real.cos_sq_add_sin_sq (Real.pi / 8)
  have h2 := cos_sq_sub_sin_sq_pi_div_eight
  linarith

private theorem sin_sq_pi_div_eight :
    Real.sin (Real.pi / 8) ^ 2 = (1 - Real.sqrt 2 / 2) / 2 := by
  have h1 := Real.cos_sq_add_sin_sq (Real.pi / 8)
  have h2 := cos_sq_sub_sin_sq_pi_div_eight
  linarith

/-- The 2-to-1 QRAC success probability `p = cos²(π/8)` satisfies `1 / 2 < p < 1`. -/
theorem twoToOneQRAC_prob_bounds :
    1 / 2 < Real.cos (Real.pi / 8) ^ 2 ∧ Real.cos (Real.pi / 8) ^ 2 < 1 := by
  rw [cos_sq_pi_div_eight]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  constructor <;> linarith

/-- Exact identity `2 p (1 - p) = 1 / 4` for `p = cos²(π/8)`. -/
theorem two_mul_prob_mul_one_sub_pi_div_eight :
    2 * Real.cos (Real.pi / 8) ^ 2 * (1 - Real.cos (Real.pi / 8) ^ 2) = 1 / 4 := by
  rw [cos_sq_pi_div_eight]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

end TrigPiDiv8

/-! ### Finite-sum helpers on `Fin 1 → Bool` and `Fin 2 → Bool` -/

section FinBoolHelpers

private theorem fin1_bool_eq (q : Fin 1 → Bool) :
    q = (fun _ ↦ false) ∨ q = (fun _ ↦ true) := by
  cases h : q 0 with
  | false => left; funext i; fin_cases i; exact h
  | true => right; funext i; fin_cases i; exact h

private theorem sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ q : Fin 1 → Bool, f q = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool, add_comm]
  rfl

private def fin2BoolEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun p := ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv p := by rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private theorem sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← Equiv.sum_comp fin2BoolEquiv, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (f ![true, true] + f ![true, false]) + (f ![false, true] + f ![false, false]) = _
  abel

end FinBoolHelpers

/-! ### Standard 2-to-1 QRAC (Section 1.1, Figure 1, `main.tex:150-173`) -/

section TwoToOneQRAC

/-- Real amplitude of the `2`-to-`1` QRAC pure state `|ψ_x⟩` on computational basis state `q`. -/
@[expose] noncomputable def twoToOneAmp (x : Fin 2 → Bool) (q : Fin 1 → Bool) : ℝ :=
  if x 0 = q 0 then Real.cos (Real.pi / 8)
  else (if x 1 then -1 else 1) * Real.sin (Real.pi / 8)

/-- Pure 1-qubit state `|ψ_x⟩` of the standard 2-to-1 QRAC (`main.tex:150-152`, Figure 1):
`|ψ_{0b}⟩ = cos(π/8)|0⟩ + (-1)^b sin(π/8)|1⟩`, `|ψ_{1b}⟩ = (-1)^b sin(π/8)|0⟩ + cos(π/8)|1⟩`. -/
@[expose] noncomputable def twoToOneVec (x : Fin 2 → Bool) : EuclideanSpace ℂ (Fin 1 → Bool) :=
  WithLp.toLp 2 fun q ↦ (twoToOneAmp x q : ℂ)

/-- Every 2-to-1 QRAC state vector is a unit vector. -/
theorem norm_twoToOneVec (x : Fin 2 → Bool) : ‖twoToOneVec x‖ = 1 := by
  have hsq : ‖twoToOneVec x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool]
    simp only [twoToOneVec, Complex.norm_real, Real.norm_eq_abs, sq_abs, twoToOneAmp]
    have hcs := Real.cos_sq_add_sin_sq (Real.pi / 8)
    cases x 0 <;> cases x 1 <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false] <;>
      nlinarith
  nlinarith [norm_nonneg (twoToOneVec x)]

/-- The Hadamard basis unit vectors `|+⟩` and `|-⟩` on `1` qubit. -/
@[expose] noncomputable def hadamardVec (b : Bool) : EuclideanSpace ℂ (Fin 1 → Bool) :=
  WithLp.toLp 2 fun q ↦
    ((if b && q 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2 : ℝ) : ℂ)

/-- Hadamard basis 2-outcome POVM `{|+⟩⟨+|, |-⟩⟨-|}` on `1` qubit. -/
@[expose] noncomputable def hadamardBasisPOVM : POVM Bool (Fin 1 → Bool) where
  effect b := pureState (hadamardVec b)
  posSemidef b := posSemidef_pureState (hadamardVec b)
  sum_effect := by
    ext q₁ q₂
    rw [Matrix.sum_apply, Fintype.sum_bool]
    simp only [pureState_apply, hadamardVec, Complex.star_def, Complex.conj_ofReal]
    have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rcases fin1_bool_eq q₁ with rfl | rfl <;> rcases fin1_bool_eq q₂ with rfl | rfl
    · simp only [Matrix.one_apply_eq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false]
      exact_mod_cast (by linarith : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 : ℝ))
    · have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦
        Bool.false_ne_true (congrFun h 0)
      rw [Matrix.one_apply_ne hne]
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
      exact_mod_cast (by ring : (1 / Real.sqrt 2) * -(1 / Real.sqrt 2) +
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (0 : ℝ))
    · have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦
        Bool.false_ne_true (congrFun h 0).symm
      rw [Matrix.one_apply_ne hne]
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
      exact_mod_cast (by ring : -(1 / Real.sqrt 2) * (1 / Real.sqrt 2) +
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (0 : ℝ))
    · simp only [Matrix.one_apply_eq, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ite_true, ite_false]
      exact_mod_cast (by linarith : -(1 / Real.sqrt 2) * -(1 / Real.sqrt 2) +
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 : ℝ))

private theorem trace_pureState_mul_pureState {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) :
    (pureState u * pureState v).trace =
      (∑ i : ι, u.ofLp i * star (v.ofLp i)) * (∑ j : ι, star (u.ofLp j) * v.ofLp j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem pureState_densityProb_real {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) :
    ((pureState (WithLp.toLp 2 fun i ↦ (u i : ℂ)) *
        pureState (WithLp.toLp 2 fun i ↦ (v i : ℂ))).trace).re =
      (∑ i : ι, u i * v i) ^ 2 := by
  rw [trace_pureState_mul_pureState]
  simp only [Complex.star_def, Complex.conj_ofReal]
  have h1 : (∑ i : ι, (u i : ℂ) * (v i : ℂ)) = ((∑ i : ι, u i * v i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

/-- The standard `(2, 1, cos²(π/8))`-QRAC (`main.tex:150-173`, Figure 1). -/
noncomputable def twoToOneQRAC : QRAC 2 1 (Real.cos (Real.pi / 8) ^ 2) where
  encode x := pureState (twoToOneVec x)
  isDensityMatrix x := isDensityMatrix_pureState (norm_twoToOneVec x)
  decodable i := by
    fin_cases i
    · refine ⟨diagonalDecoderPOVM (fun q : Fin 1 → Bool ↦ q 0), fun x ↦ ?_⟩
      rw [POVM.densityProb, diagonalDecoderPOVM_effect, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.re_sum]
      rw [sum_fin1_bool]
      simp only [pureState_apply, twoToOneVec, Complex.star_def,
        Complex.conj_ofReal, twoToOneAmp]
      cases hx0 : x 0 <;> simp [hx0, sq]
    · refine ⟨hadamardBasisPOVM, fun x ↦ ?_⟩
      rw [POVM.densityProb, hadamardBasisPOVM]
      change ((pureState (WithLp.toLp 2 fun q : Fin 1 → Bool ↦
          ((if x 1 && q 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2 : ℝ) : ℂ)) *
        pureState (WithLp.toLp 2 fun q : Fin 1 → Bool ↦ (twoToOneAmp x q : ℂ))).trace).re ≥ _
      rw [pureState_densityProb_real, sum_fin1_bool]
      simp only [twoToOneAmp, Bool.and_false, Bool.and_true]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2sc := two_mul_sin_mul_cos_pi_div_eight
      have hcs := cos_sq_pi_div_eight
      have hss := sin_sq_pi_div_eight
      have hinv2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [one_div, inv_pow, hsq, one_div]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        simp only [ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
      · have hval :
            (1 / Real.sqrt 2 * Real.cos (Real.pi / 8) +
                1 / Real.sqrt 2 * (1 * Real.sin (Real.pi / 8))) ^ 2 =
              (1 / Real.sqrt 2) ^ 2 *
                (Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2 +
                  2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8)) := by ring
        rw [hval, hinv2, hcs, hss, h2sc]
        linarith
      · have hval :
            (1 / Real.sqrt 2 * Real.cos (Real.pi / 8) +
                -(1 / Real.sqrt 2) * (-1 * Real.sin (Real.pi / 8))) ^ 2 =
              (1 / Real.sqrt 2) ^ 2 *
                (Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2 +
                  2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8)) := by ring
        rw [hval, hinv2, hcs, hss, h2sc]
        linarith
      · have hval :
            (1 / Real.sqrt 2 * (1 * Real.sin (Real.pi / 8)) +
                1 / Real.sqrt 2 * Real.cos (Real.pi / 8)) ^ 2 =
              (1 / Real.sqrt 2) ^ 2 *
                (Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2 +
                  2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8)) := by ring
        rw [hval, hinv2, hcs, hss, h2sc]
        linarith
      · have hval :
            (1 / Real.sqrt 2 * (-1 * Real.sin (Real.pi / 8)) +
                -(1 / Real.sqrt 2) * Real.cos (Real.pi / 8)) ^ 2 =
              (1 / Real.sqrt 2) ^ 2 *
                (Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2 +
                  2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8)) := by ring
        rw [hval, hinv2, hcs, hss, h2sc]
        linarith

/-! ### Exact PGM analysis for the 2-to-1 QRAC (`main.tex:263-267`) -/

/-- Under the uniform distribution on `{0, 1}^2`, the average density matrix of the 2-to-1 QRAC is
the maximally mixed state `(1 / 2) • I` (`main.tex:264`). -/
theorem twoToOneQRAC_uniform_avg :
    ensembleAvg (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext q₁ q₂
  rw [ensembleAvg_eq_sum, Matrix.sum_apply, sum_fin2_bool]
  have hu (x : Fin 2 → Bool) :
      ((uniformOfFintype (Fin 2 → Bool) x).toReal : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
    rw [uniformOfFintype_apply]
    have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
    rw [hcard]
    norm_num
  simp only [Matrix.smul_apply, Complex.real_smul, hu, twoToOneQRAC, pureState_apply,
    twoToOneVec, Complex.star_def, Complex.conj_ofReal, twoToOneAmp]
  have h1 := Real.cos_sq_add_sin_sq (Real.pi / 8)
  rcases fin1_bool_eq q₁ with rfl | rfl <;> rcases fin1_bool_eq q₂ with rfl | rfl
  · simp only [Matrix.one_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
    exact_mod_cast (by nlinarith : (1 / 4 : ℝ) * (Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8)) +
      (1 / 4 : ℝ) * (Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8)) +
      (1 / 4 : ℝ) * ((1 * Real.sin (Real.pi / 8)) * (1 * Real.sin (Real.pi / 8))) +
      (1 / 4 : ℝ) * ((-1 * Real.sin (Real.pi / 8)) * (-1 * Real.sin (Real.pi / 8))) =
      (1 / 2 : ℝ) * 1)
  · have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦
      Bool.false_ne_true (congrFun h 0)
    rw [Matrix.one_apply_ne hne]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true]
    exact_mod_cast (by ring :
      (1 / 4 : ℝ) * (Real.cos (Real.pi / 8) * (1 * Real.sin (Real.pi / 8))) +
      (1 / 4 : ℝ) * (Real.cos (Real.pi / 8) * (-1 * Real.sin (Real.pi / 8))) +
      (1 / 4 : ℝ) * ((1 * Real.sin (Real.pi / 8)) * Real.cos (Real.pi / 8)) +
      (1 / 4 : ℝ) * ((-1 * Real.sin (Real.pi / 8)) * Real.cos (Real.pi / 8)) =
      (1 / 2 : ℝ) * 0)
  · have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦
      Bool.false_ne_true (congrFun h 0).symm
    rw [Matrix.one_apply_ne hne]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true]
    exact_mod_cast (by ring :
      (1 / 4 : ℝ) * ((1 * Real.sin (Real.pi / 8)) * Real.cos (Real.pi / 8)) +
      (1 / 4 : ℝ) * ((-1 * Real.sin (Real.pi / 8)) * Real.cos (Real.pi / 8)) +
      (1 / 4 : ℝ) * (Real.cos (Real.pi / 8) * (1 * Real.sin (Real.pi / 8))) +
      (1 / 4 : ℝ) * (Real.cos (Real.pi / 8) * (-1 * Real.sin (Real.pi / 8))) =
      (1 / 2 : ℝ) * 0)
  · simp only [Matrix.one_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, ite_false, Bool.false_eq_true]
    exact_mod_cast (by nlinarith :
      (1 / 4 : ℝ) * ((1 * Real.sin (Real.pi / 8)) * (1 * Real.sin (Real.pi / 8))) +
      (1 / 4 : ℝ) * ((-1 * Real.sin (Real.pi / 8)) * (-1 * Real.sin (Real.pi / 8))) +
      (1 / 4 : ℝ) * (Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8)) +
      (1 / 4 : ℝ) * (Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8)) =
      (1 / 2 : ℝ) * 1)

/-- The PGM operators for the uniform 2-to-1 QRAC ensemble are `Q_y = (1 / 2) • ρ_y`
(`main.tex:264`). -/
theorem twoToOneQRAC_pgm_effect (y : Fin 2 → Bool) :
    (pgmPOVM (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode
        twoToOneQRAC.isDensityMatrix).effect y =
      (1 / 2 : ℝ) • twoToOneQRAC.encode y := by
  have havg := twoToOneQRAC_uniform_avg
  have hρ_eq :
      ensembleAvg (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode =
        algebraMap ℝ (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (1 / 2 : ℝ) := by
    rw [havg, Algebra.algebraMap_eq_smul_one]
  have hinv : invSqrtPosSemidef (ensembleAvg (uniformOfFintype (Fin 2 → Bool))
      twoToOneQRAC.encode) = (Real.sqrt 2 : ℝ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    rw [invSqrtPosSemidef_eq_cfc, hρ_eq, cfc_algebraMap (R := ℝ), Algebra.algebraMap_eq_smul_one]
    congr 1
    rw [one_div, Real.sqrt_inv, inv_inv]
  have hsupp : suppProj (ensembleAvg (uniformOfFintype (Fin 2 → Bool))
      twoToOneQRAC.encode) = (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    rw [suppProj_eq_cfc, hρ_eq, cfc_algebraMap (R := ℝ), Algebra.algebraMap_eq_smul_one]
    simp
  have hu : (uniformOfFintype (Fin 2 → Bool) y).toReal = (1 / 4 : ℝ) := by
    rw [uniformOfFintype_apply]
    have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
    rw [hcard]
    norm_num
  rw [pgmPOVM_effect, hinv, hsupp, sub_self, add_zero, hu]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  congr 1
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Explicit overlap `Tr(Q_y ρ_x)` for the 2-to-1 QRAC PGM (`main.tex:265-266`):
`1 / 2` if `y = x`, `1 / 4` if `d_H(x, y) = 1`, and `0` if `d_H(x, y) = 2`. -/
theorem twoToOneQRAC_pgm_densityProb (x y : Fin 2 → Bool) :
    (pgmPOVM (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode
        twoToOneQRAC.isDensityMatrix).densityProb (twoToOneQRAC.encode x) y =
      if y = x then 1 / 2 else if y 0 = x 0 ∨ y 1 = x 1 then 1 / 4 else 0 := by
  rw [POVM.densityProb, twoToOneQRAC_pgm_effect, Matrix.smul_mul, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (1 / 2 : ℝ) *
    ((pureState (WithLp.toLp 2 fun q : Fin 1 → Bool ↦ (twoToOneAmp y q : ℂ)) *
        pureState (WithLp.toLp 2 fun q : Fin 1 → Bool ↦ (twoToOneAmp x q : ℂ))).trace).re = _
  rw [pureState_densityProb_real, sum_fin1_bool]
  simp only [twoToOneAmp]
  have h1 := Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hcs := cos_sq_sub_sin_sq_pi_div_eight
  have h2sc := two_mul_sin_mul_cos_pi_div_eight
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hyx_iff : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
  simp only [hyx_iff]
  cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
    simp only [ite_true, ite_false, and_self, and_false, false_and,
      or_self, or_true, true_or, Bool.true_eq_false, Bool.false_eq_true] <;>
    nlinarith

/-- The PGM identification success probability for the uniform 2-to-1 QRAC is `p_PGM = 1 / 2`
(`main.tex:265`). -/
theorem twoToOneQRAC_pgm_successProb :
    ensembleSuccessProb (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode
        (pgmPOVM (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode
          twoToOneQRAC.isDensityMatrix) = 1 / 2 := by
  rw [ensembleSuccessProb_eq_sum]
  have hu (x : Fin 2 → Bool) : (uniformOfFintype (Fin 2 → Bool) x).toReal = (1 / 4 : ℝ) := by
    rw [uniformOfFintype_apply]
    have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
    rw [hcard]
    norm_num
  simp_rw [hu, twoToOneQRAC_pgm_densityProb, ite_true]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
  rw [hcard]
  norm_num

/-- Matching Nayak's bound (Footnote 2, `main.tex:196, 265`), the optimal identification
probability for the uniform 2-to-1 QRAC is `p_max = 1 / 2 = p_PGM`. -/
theorem twoToOneQRAC_maxSuccessProb :
    maxSuccessProb (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode = 1 / 2 := by
  have hle : maxSuccessProb (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode ≤ 1 / 2 := by
    rw [maxSuccessProb_eq_sSup]
    refine csSup_le ⟨_, ⟨pgmPOVM (uniformOfFintype _) twoToOneQRAC.encode
        twoToOneQRAC.isDensityMatrix, rfl⟩⟩ ?_
    rintro _ ⟨Q, rfl⟩
    have hnayak :=
      nayak_full_identification_bound twoToOneQRAC.encode twoToOneQRAC.isDensityMatrix Q
    norm_num at hnayak
    exact hnayak
  have hge : 1 / 2 ≤ maxSuccessProb (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode := by
    rw [← twoToOneQRAC_pgm_successProb]
    refine le_csSup ?_ ⟨_, rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨Q, rfl⟩
    have hnayak :=
      nayak_full_identification_bound twoToOneQRAC.encode twoToOneQRAC.isDensityMatrix Q
    linarith
  exact le_antisymm hle hge

/-- For every input `x ∈ {0, 1}^2` and every bit index `i ∈ {0, 1}`, the PGM recovers `x_i` with
exact probability `3 / 4 = 1 - 2 p (1 - p)` (`main.tex:266`). -/
theorem twoToOneQRAC_pgm_bit_accuracy (x : Fin 2 → Bool) (i : Fin 2) :
    (∑ y : Fin 2 → Bool,
        if y i = x i then
          (pgmPOVM (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode
            twoToOneQRAC.isDensityMatrix).densityProb (twoToOneQRAC.encode x) y
        else 0) = 3 / 4 := by
  simp_rw [twoToOneQRAC_pgm_densityProb]
  rw [sum_fin2_bool]
  have heq (a b : Bool) : (![a, b] = x) ↔ (a = x 0 ∧ b = x 1) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> assumption
  simp only [heq]
  fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hx0, hx1, Matrix.cons_val_zero,
      Matrix.cons_val_one, ite_true, ite_false, and_self, and_false, false_and, or_self,
      or_true, true_or, Bool.true_eq_false, Bool.false_eq_true] <;>
    norm_num

/-- Exact tightness of Theorems 2 and 3 on the 2-to-1 QRAC: for every `x ∈ {0, 1}^2`,
`E_{y ~ Tr(Q_y ρ_x)} [d_H(x, y)] = 1 / 2 = 2 p (1 - p) * 2`. -/
theorem twoToOneQRAC_pgm_expectedHammingDistAt (x : Fin 2 → Bool) :
    expectedHammingDistAt twoToOneQRAC
        (pgmPOVM (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode
          twoToOneQRAC.isDensityMatrix) x =
      2 * Real.cos (Real.pi / 8) ^ 2 * (1 - Real.cos (Real.pi / 8) ^ 2) * (2 : ℕ) := by
  rw [two_mul_prob_mul_one_sub_pi_div_eight]
  rw [expectedHammingDistAt_eq_sum_bit_error, Fin.sum_univ_two]
  have hbit (i : Fin 2) :
      (∑ y : Fin 2 → Bool,
          if y i ≠ x i then
            (pgmPOVM (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode
              twoToOneQRAC.isDensityMatrix).densityProb (twoToOneQRAC.encode x) y
          else 0) = 1 / 4 := by
    let Q := pgmPOVM (uniformOfFintype (Fin 2 → Bool)) twoToOneQRAC.encode
      twoToOneQRAC.isDensityMatrix
    have hsum :
        (∑ y : Fin 2 → Bool, if y i = x i then Q.densityProb (twoToOneQRAC.encode x) y else 0) +
        (∑ y : Fin 2 → Bool, if y i ≠ x i then Q.densityProb (twoToOneQRAC.encode x) y else 0) =
          1 := by
      rw [← Finset.sum_add_distrib]
      have hterm (y : Fin 2 → Bool) :
          (if y i = x i then Q.densityProb (twoToOneQRAC.encode x) y else 0) +
          (if y i ≠ x i then Q.densityProb (twoToOneQRAC.encode x) y else 0) =
            Q.densityProb (twoToOneQRAC.encode x) y := by
        by_cases h : y i = x i <;> simp [h]
      simp_rw [hterm, Q.sum_densityProb, (twoToOneQRAC.isDensityMatrix x).trace_eq_one,
        Complex.one_re]
    linarith [twoToOneQRAC_pgm_bit_accuracy x i]
  rw [hbit 0, hbit 1]
  norm_num

end TwoToOneQRAC

/-! ### Non-degenerate witnesses for `ClassicalChannel`, `ClassicalRAC`, `CPTPMap` -/

section NonVacuityWitnesses

/-- A non-degenerate binary symmetric channel (`Bool → PMF Bool`) with crossover probability
`1 / 4` (flip probability `1 / 4`, preservation probability `3 / 4`). -/
@[expose] noncomputable def bscClassicalChannel : ClassicalChannel Bool Bool :=
  fun x ↦
    (Cslib.Probability.PMF.coin ⟨1 / 4, by norm_num, by norm_num⟩).map (fun flip ↦ xor x flip)

/-- The binary symmetric channel preserves each bit with probability `3 / 4`. -/
theorem bscClassicalChannel_preserve (x : Bool) :
    (bscClassicalChannel x x).toReal = 3 / 4 := by
  rw [bscClassicalChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases x <;>
    simp [Cslib.Probability.PMF.coin_apply_toReal] <;>
    norm_num

/-- A non-degenerate randomized `(2, 2, 3/4)` classical random access code applying the `1 / 4`-BSC
independently to each bit. -/
noncomputable def bscClassicalRAC : ClassicalRAC 2 2 (3 / 4) where
  encode x := Cslib.Probability.PMF.pi fun i : Fin 2 ↦ bscClassicalChannel (x i)
  decodable i := by
    refine ⟨fun y ↦ y i, fun x ↦ ?_⟩
    rw [Cslib.Probability.PMF.pi_map_eval, bscClassicalChannel_preserve]

/-- Non-degenerate joint non-vacuity witness for `QRAC` (`n = 2, m = 1, p = cos²(π/8) ∈ (1/2, 1)`),
`ClassicalRAC` (`n = 2, m = 2, p = 3/4 ∈ (1/2, 1)`), `ClassicalChannel`, and `CPTPMap`. -/
theorem nonvacuity_core_carriers :
    (∃ (p : ℝ), 1 / 2 < p ∧ p < 1 ∧ Nonempty (QRAC 2 1 p)) ∧
    (∃ (p : ℝ), 1 / 2 < p ∧ p < 1 ∧ Nonempty (ClassicalRAC 2 2 p)) ∧
    (∃ E : ClassicalChannel Bool Bool, ∀ x, (E x x).toReal = 3 / 4) ∧
    Nonempty (CPTPMap (Fin 1 → Bool) Bool) := by
  refine ⟨⟨Real.cos (Real.pi / 8) ^ 2, twoToOneQRAC_prob_bounds.1, twoToOneQRAC_prob_bounds.2,
      ⟨twoToOneQRAC⟩⟩,
    ⟨3 / 4, by norm_num, by norm_num, ⟨bscClassicalRAC⟩⟩,
    ⟨bscClassicalChannel, bscClassicalChannel_preserve⟩,
    ⟨povmMeasurementCPTP hadamardBasisPOVM⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2506_01903
