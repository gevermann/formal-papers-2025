module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxia Liu, Zhiyong Zheng, Oleksiy
   Zhedanov, Yi Zhang, Heng Guo, Kun Tian, Zixian Gong, Zhiming Zheng, Zhe Hu, "Authenticated
   Sublinear Quantum Private Information Retrieval", arXiv:2504.04041v1,
   https://arxiv.org/abs/2504.04041v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2504_04041.PinskerUhlmann
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.Entropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 3 (Main Theorem): Single-Server QPIR Communication Lower Bounds

This module formalizes Theorem 1 of Liu et al., *Authenticated Sublinear Quantum Private
Information Retrieval* (`arXiv:2504.04041`, `main.tex:258-277`):

- **Refutation of Literal Theorem 1**: An explicit 1-round `2 ↦ 1` quantum random
  access code (`qracTwoToOneQPIR`) achieves `C = 1 < 2 = (1 - 0) · 2` with `S₂(ρ_adv ‖ ρ_prior) = 0`
  and worst-case recovery probability `1/2 + √2/4 > 0.85`.
- **Proof-step counterexamples**: Refutations of the reverse-Pinsker step (`main.tex:264-265`)
  and the additive mutual-information step (`main.tex:269`).
- **Repaired Theorem 1**: Combining Generalized Uhlmann (Lemma 2) with Nayak's QRAC bound
  establishes `(1 - H₂(δ + √(1 - 2^{-ε}))) · n ≤ χ(Unif {0,1}ⁿ, ρ_B(·, 0)) ≤ log₂ |B|`
  (and the Lemma-2 form with `(ln 2 · ε / 2)^(1/4)`), specializing to `log₂ |B| ≥ n` at
  `δ = 0, ε = 0`.

## Main definitions

- `qracAngle`, `qracKet`, `qracTwoToOneQPIR`, `qracDecodePOVM`: Explicit `2 ↦ 1` QRAC witness.
- `databaseSuperposition`: Database-superposition purified state `|Ψ_i⟩_{(C × A) × B}`.

## Main results

- `qrac_recovery_prob`, `theorem1_literal_refuted`
- `reverse_pinsker_step_refuted`, `mutual_info_chain_rule_refuted`
- `qpir_holevo_lower_bound_relativeEntropy`, `qpir_comm_lower_bound_relativeEntropy`,
  `qpir_comm_lower_bound_uhlmann`, `qpir_comm_lower_bound_exact`
-/

public section

namespace Papers.arxiv_2504_04041

open scoped BigOperators ComplexOrder Matrix Kronecker
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Section 3.5: Theorem 1 (Refutation of Literal Statement & Repaired Lower Bound) -/

section Theorem1

/-- Angle `θ(x)` for the 2-to-1 Wiesner / Ambainis–Nayak–Ta-Shma–Vazirani QRAC encoding
of a 2-bit database `x : Fin 2 → Bool`. -/
noncomputable def qracAngle (x : Fin 2 → Bool) : ℝ :=
  match x 0, x 1 with
  | false, false => Real.pi / 8
  | false, true  => -(Real.pi / 8)
  | true, false  => 3 * Real.pi / 8
  | true, true   => 5 * Real.pi / 8

/-- Single-qubit QRAC encoding vector `|ψ_x⟩ = cos(θ_x)|0⟩ + sin(θ_x)|1⟩`. -/
noncomputable def qracKet (x : Fin 2 → Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if b then (Real.sin (qracAngle x) : ℂ) else (Real.cos (qracAngle x) : ℂ)

/-- Every 2-to-1 QRAC state `|ψ_x⟩` has unit norm. -/
theorem norm_qracKet (x : Fin 2 → Bool) : ‖qracKet x‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [qracKet, WithLp.ofLp_toLp, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- Server encoding isometry `|x, ()⟩ ↦ |x⟩ ⊗ |ψ_x⟩` for the 1-round `2 ↦ 1` QRAC QPIR
protocol. -/
noncomputable def qracServerIsometry :
    Matrix ((Fin 2 → Bool) × Bool) ((Fin 2 → Bool) × Unit) ℂ :=
  Matrix.of fun out inp =>
    if out.1 = inp.1 then (qracKet inp.1).ofLp out.2 else 0

/-- `qracServerIsometry` is a matrix isometry (`Vᴴ * V = 1`). -/
theorem qracServerIsometry_isometry : qracServerIsometryᴴ * qracServerIsometry = 1 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  cases u; cases v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, qracServerIsometry]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, qracKet, WithLp.ofLp_toLp, Fintype.sum_bool, Bool.false_eq_true,
        Complex.star_def, Complex.conj_ofReal]
      have h : (Real.sin (qracAngle a) : ℂ) * Real.sin (qracAngle a) +
          (Real.cos (qracAngle a) : ℂ) * Real.cos (qracAngle a) = 1 := by
        exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq (qracAngle a)] :
          Real.sin (qracAngle a) * Real.sin (qracAngle a) +
            Real.cos (qracAngle a) * Real.cos (qracAngle a) = 1)
      exact h
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hne : (a, ()) ≠ (b, ()) := fun h => hab (congrArg Prod.fst h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h1 h2
    · exact (hab (h1.symm.trans h2)).elim
    · simp
    · simp
    · simp

/-- Client space family for the 1-round `2 ↦ 1` QRAC protocol. -/
abbrev qracClientSpace (t : Fin 2) : Type :=
  if t.val = 0 then Fin 2 else Fin 2 × Bool

/-- Explicit 1-round `2 ↦ 1` QRAC packaged as a genuine `SingleServerQPIR` protocol
(`C = 1` qubit communicated, `0` client-to-server bits). -/
@[expose] noncomputable def qracTwoToOneQPIR : SingleServerQPIR where
  rounds := 1
  A := fun _ => Fin 2 → Bool
  B := qracClientSpace
  X := fun _ => Bool
  Y := fun _ => Unit
  instFintypeA := fun _ => inferInstance
  instDecEqA := fun _ => inferInstance
  instFintypeB := fun r => by unfold qracClientSpace; split_ifs <;> infer_instance
  instDecEqB := fun r => by unfold qracClientSpace; split_ifs <;> infer_instance
  instFintypeX := fun _ => inferInstance
  instDecEqX := fun _ => inferInstance
  instFintypeY := fun _ => inferInstance
  instDecEqY := fun _ => inferInstance
  Y_zero_equiv := Equiv.refl Unit
  Y_last_equiv := Equiv.refl Unit
  serverOp := fun _ => QuantumChannel.ofIsometry qracServerIsometry qracServerIsometry_isometry
  clientOp := fun r => by
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    change QuantumChannel (Fin 2 × Bool) ((Fin 2 × Bool) × Unit)
    exact QuantumChannel.ofEquiv
      { toFun := fun p => (p, ())
        invFun := fun (p, _) => p
        left_inv := fun _ => rfl
        right_inv := fun (_, u) => by cases u; rfl }

/-- `qracTwoToOneQPIR` uses exactly `1` qubit of total communication. -/
theorem totalCommQubits_qracTwoToOneQPIR : qracTwoToOneQPIR.totalCommQubits = 1 := by
  rw [SingleServerQPIR.totalCommQubits_eq_sum]
  decide

/-- Register equivalence for `qracTwoToOneQPIR.A 0`. -/
@[expose] def qracA0 : qracTwoToOneQPIR.A 0 ≃ (Fin 2 → Bool) := Equiv.refl _

/-- Register equivalence for `qracTwoToOneQPIR.B 0`. -/
@[expose] def qracB0 : qracTwoToOneQPIR.B 0 ≃ Fin 2 := Equiv.refl _

/-- Register equivalence for `qracTwoToOneQPIR.A (Fin.last 1)`. -/
@[expose] def qracAk :
    qracTwoToOneQPIR.A (Fin.last qracTwoToOneQPIR.rounds) ≃ (Fin 2 → Bool) :=
  Equiv.refl _

/-- Register equivalence for `qracTwoToOneQPIR.B (Fin.last 1)`. -/
@[expose] def qracBk :
    qracTwoToOneQPIR.B (Fin.last qracTwoToOneQPIR.rounds) ≃ Fin 2 × Bool :=
  Equiv.refl _

/-- Final joint pure state of `qracTwoToOneQPIR` on classical database `x` and index `i`:
`|x⟩_A ⊗ |(i, ψ_x)⟩_B ⊗ |()⟩_C`. -/
theorem finalState_qracTwoToOneQPIR (x : Fin 2 → Bool) (i : Fin 2) :
    let _ := qracTwoToOneQPIR.instDecEqA
    let _ := qracTwoToOneQPIR.instDecEqB
    qracTwoToOneQPIR.finalState Unit
      (pureState (ket (qracA0.symm x, (qracB0.symm i, ())))) =
    pureState (WithLp.toLp 2 fun z =>
      if z.1 = qracAk.symm x ∧ (qracBk z.2.1).1 = i then
        (qracKet x).ofLp (qracBk z.2.1).2
      else 0) := by
  intro _ _
  let _ := qracTwoToOneQPIR.instFintypeA
  let _ := qracTwoToOneQPIR.instFintypeB
  let _ := qracTwoToOneQPIR.instFintypeX
  let _ := qracTwoToOneQPIR.instDecEqX
  let _ := qracTwoToOneQPIR.instFintypeY
  let _ := qracTwoToOneQPIR.instDecEqY
  have h0 : 0 < qracTwoToOneQPIR.rounds := Nat.zero_lt_one
  let r0 : Fin qracTwoToOneQPIR.rounds := ⟨0, h0⟩
  rw [SingleServerQPIR.finalState_eq_ofEquiv]
  have hstep : qracTwoToOneQPIR.evenStepState Unit
      (pureState (ket (qracA0.symm x, (qracB0.symm i, ()))))
      (Fin.last qracTwoToOneQPIR.rounds) =
      (qracTwoToOneQPIR.roundChannel Unit r0).apply
        (qracTwoToOneQPIR.evenStepState Unit
          (pureState (ket (qracA0.symm x, (qracB0.symm i, ()))))
          r0.castSucc) :=
    SingleServerQPIR.evenStepState_succ _ _ _ r0
  let z0 : (qracTwoToOneQPIR.A r0.castSucc × qracTwoToOneQPIR.Y r0.castSucc) ×
      (qracTwoToOneQPIR.B r0.castSucc × Unit) :=
    (qracTwoToOneQPIR.initEquiv Unit) (qracA0.symm x, (qracB0.symm i, ()))
  have hinit : qracTwoToOneQPIR.evenStepState Unit
      (pureState (ket (qracA0.symm x, (qracB0.symm i, ()))))
      r0.castSucc = pureState (ket z0) := by
    change qracTwoToOneQPIR.evenStepState Unit _ 0 = _
    rw [SingleServerQPIR.evenStepState_zero, QuantumChannel.apply_ofEquiv_pureState_ket]
    rfl
  rw [hstep, hinit, SingleServerQPIR.roundChannel_apply]
  let v1 : EuclideanSpace ℂ
      ((qracTwoToOneQPIR.A r0.succ × qracTwoToOneQPIR.X r0) ×
        (qracTwoToOneQPIR.B r0.castSucc × Unit)) :=
    WithLp.toLp 2 fun p =>
      if qracB0 p.2.1 = i then qracServerIsometry p.1 (x, ()) else 0
  have hserver :
      ((qracTwoToOneQPIR.serverOp r0).tensorId
        (qracTwoToOneQPIR.B r0.castSucc × Unit)).apply (pureState (ket z0)) =
      pureState v1 := by
    have hz0 : z0 = ((qracA0.symm x, ()), (qracB0.symm i, ())) := by
      apply (qracTwoToOneQPIR.initEquiv Unit).symm.injective
      simp only [z0, Equiv.symm_apply_apply]
      exact (SingleServerQPIR.initEquiv_symm_apply qracTwoToOneQPIR Unit
        (qracA0.symm x) () (qracB0.symm i) ()).symm
    rw [hz0]
    have h1 := QuantumChannel.apply_tensorId_ofIsometry_pureState
      qracServerIsometry qracServerIsometry_isometry (x, ()) (i, ())
    refine h1.trans ?_
    congr 1
    ext ⟨p1, ⟨b, u⟩⟩
    cases u
    simp only [v1, Prod.mk.injEq, and_true]
    rfl
  rw [hserver, QuantumChannel.apply_ofEquiv_pureState]
  let eC : (qracTwoToOneQPIR.B r0.castSucc × qracTwoToOneQPIR.X r0) ≃
      (qracTwoToOneQPIR.B r0.succ × qracTwoToOneQPIR.Y r0.succ) :=
    { toFun := fun p => (p, ())
      invFun := fun (p, _) => p
      left_inv := fun _ => rfl
      right_inv := fun (_, u) => by cases u; rfl }
  have hclient :
      ((qracTwoToOneQPIR.clientOp r0).tensorId
        (qracTwoToOneQPIR.A r0.succ × Unit)).apply
        (pureState (WithLp.toLp 2 fun y =>
          v1.ofLp ((qracTwoToOneQPIR.swapToClient r0 Unit).symm y))) =
      pureState (WithLp.toLp 2 fun p :
          (qracTwoToOneQPIR.B r0.succ × qracTwoToOneQPIR.Y r0.succ) ×
            (qracTwoToOneQPIR.A r0.succ × Unit) =>
        v1.ofLp ((qracTwoToOneQPIR.swapToClient r0 Unit).symm (eC.symm p.1, p.2))) :=
    QuantumChannel.apply_tensorId_ofEquiv_pureState eC _
  rw [hclient, QuantumChannel.apply_ofEquiv_pureState]
  let v2 : EuclideanSpace ℂ
      ((qracTwoToOneQPIR.A (Fin.last qracTwoToOneQPIR.rounds) ×
          qracTwoToOneQPIR.Y (Fin.last qracTwoToOneQPIR.rounds)) ×
        (qracTwoToOneQPIR.B (Fin.last qracTwoToOneQPIR.rounds) × Unit)) :=
    WithLp.toLp 2 fun y =>
      (WithLp.toLp 2 fun p :
          (qracTwoToOneQPIR.B r0.succ × qracTwoToOneQPIR.Y r0.succ) ×
            (qracTwoToOneQPIR.A r0.succ × Unit) =>
        v1.ofLp ((qracTwoToOneQPIR.swapToClient r0 Unit).symm (eC.symm p.1, p.2))).ofLp
          ((qracTwoToOneQPIR.swapToServer r0 Unit).symm y)
  change (QuantumChannel.ofEquiv (qracTwoToOneQPIR.finalEquiv Unit)).apply (pureState v2) = _
  rw [QuantumChannel.apply_ofEquiv_pureState]
  congr 1
  ext ⟨a, ⟨b, u⟩⟩
  cases u
  have hchain :
      (qracTwoToOneQPIR.swapToClient r0 Unit).symm
        (eC.symm ((qracTwoToOneQPIR.swapToServer r0 Unit).symm
            ((qracTwoToOneQPIR.finalEquiv Unit).symm (a, (b, ())))).1,
          ((qracTwoToOneQPIR.swapToServer r0 Unit).symm
            ((qracTwoToOneQPIR.finalEquiv Unit).symm (a, (b, ())))).2) =
      ((a, (qracBk b).2), (qracB0.symm (qracBk b).1, ())) := by
    have h1 : (qracTwoToOneQPIR.finalEquiv Unit).symm (a, (b, ())) = ((a, ()), (b, ())) :=
      SingleServerQPIR.finalEquiv_symm_apply qracTwoToOneQPIR Unit a b ()
    have h2 : (qracTwoToOneQPIR.swapToServer r0 Unit).symm
        ((qracTwoToOneQPIR.finalEquiv Unit).symm (a, (b, ()))) = ((b, ()), (a, ())) := by
      rw [h1]
      exact SingleServerQPIR.swapToServer_symm_apply qracTwoToOneQPIR r0 Unit a () b ()
    rw [h2]
    change (qracTwoToOneQPIR.swapToClient r0 Unit).symm (eC.symm (b, ()), (a, ())) = _
    have h3 : eC.symm (b, ()) = (qracB0.symm (qracBk b).1, (qracBk b).2) := rfl
    rw [h3]
    exact SingleServerQPIR.swapToClient_symm_apply qracTwoToOneQPIR r0 Unit
      (qracB0.symm (qracBk b).1) (qracBk b).2 a ()
  dsimp only [v2, v1]
  rw [hchain]
  simp only [Equiv.apply_symm_apply]
  by_cases hj : (qracBk b).1 = i
  · simp only [hj, ↓reduceIte, and_true]
    change (if a = qracAk.symm x then (qracKet x).ofLp (qracBk b).2 else 0) =
      if a = qracAk.symm x then (qracKet x).ofLp (qracBk b).2 else 0
    rfl
  · simp only [hj, and_false, ↓reduceIte]

/-- Helper: `cos²(π / 8) = 1 / 2 + √2 / 4`. -/
theorem cos_pi_div_eight_sq : Real.cos (Real.pi / 8) ^ 2 = 1 / 2 + Real.sqrt 2 / 4 := by
  have h := Real.cos_sq' (Real.pi / 8)
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have hcos : Real.cos (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
    rw [h2, Real.cos_pi_div_four]
  have hdouble : Real.cos (2 * (Real.pi / 8)) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 :=
    Real.cos_two_mul (Real.pi / 8)
  linarith

/-- Hadamard basis state `|+⟩ = (|0⟩ + |1⟩)/√2` (`b = false`) and `|-⟩ = (|0⟩ - |1⟩)/√2`
(`b = true`). -/
private noncomputable def hadamardKet (b : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun q : Bool =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if q && b then (-1 : ℂ) else 1

/-- Hadamard-basis measurement POVM on one qubit. -/
private noncomputable def hadamardPOVM : POVM Bool Bool where
  effect := fun b => pureState (hadamardKet b)
  posSemidef := fun _ => posSemidef_pureState _
  sum_effect := by
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    ext p q
    simp only [Fintype.sum_bool, Matrix.add_apply, pureState_apply, hadamardKet, Matrix.one_apply]
    cases p <;> cases q
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one, hsq]; norm_num
    · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
        star_neg]
      ring
    · simp only [Bool.false_and, Bool.true_and, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
        mul_one, mul_neg, neg_mul]
      ring
    · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, star_neg,
        neg_mul, neg_neg, hsq]
      norm_num

/-- Decoding POVMs for the 2-to-1 QRAC: computational basis for `i = 0`, Hadamard basis for
`i = 1`. -/
noncomputable def qracDecodePOVM (i : Fin 2) : POVM Bool Bool :=
  if i = 0 then POVM.basis (ι := Bool) else hadamardPOVM

/-- Every database `x : Fin 2 → Bool` and index `i : Fin 2` is recovered by `qracDecodePOVM i`
on `pureState (qracKet x)` with exact probability `cos²(π / 8) = 1 / 2 + √2 / 4 > 0.85`. -/
theorem qrac_recovery_prob (x : Fin 2 → Bool) (i : Fin 2) :
    (qracDecodePOVM i).densityProb (pureState (qracKet x)) (x i) = 1 / 2 + Real.sqrt 2 / 4 := by
  have hcos_sq := cos_pi_div_eight_sq
  have hsin_sq : Real.sin (Real.pi / 8) ^ 2 = 1 / 2 - Real.sqrt 2 / 4 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
  have hsin_3 : Real.sin (3 * Real.pi / 8) = Real.cos (Real.pi / 8) := by
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.sin_pi_div_two_sub]
  have hcos_3 : Real.cos (3 * Real.pi / 8) = Real.sin (Real.pi / 8) := by
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
  have hsin_5 : Real.sin (5 * Real.pi / 8) = Real.cos (Real.pi / 8) := by
    rw [show 5 * Real.pi / 8 = Real.pi / 8 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have hcos_5 : Real.cos (5 * Real.pi / 8) = -Real.sin (Real.pi / 8) := by
    rw [show 5 * Real.pi / 8 = Real.pi / 8 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hprod : 2 * Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = Real.sqrt 2 / 2 := by
    have h := Real.sin_two_mul (Real.pi / 8)
    have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [h2, Real.sin_pi_div_four] at h
    linarith
  have hi_cases : i = 0 ∨ i = 1 := by
    fin_cases i
    · left; rfl
    · right; rfl
  rcases hi_cases with rfl | rfl
  · -- `i = 0`: computational basis measurement
    simp only [qracDecodePOVM, ↓reduceIte, POVM.densityProb_basis, pureState_apply, qracKet]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp only [qracAngle, hx0, hx1, Bool.false_eq_true, ↓reduceIte,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
        Real.cos_neg, hsin_3, hsin_5] <;>
      nlinarith [hcos_sq, hsin_sq]
  · -- `i = 1`: Hadamard basis measurement
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [qracDecodePOVM, hne, ↓reduceIte]
    have hhad : ∀ (v : EuclideanSpace ℂ Bool) (b : Bool),
        hadamardPOVM.densityProb (pureState v) b =
          ‖inner ℂ (hadamardKet b) v‖ ^ 2 := fun v b => by
      simp only [POVM.densityProb, hadamardPOVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        pureState_apply, Fintype.sum_bool]
      have hfactor :
          ((hadamardKet b).ofLp true * star ((hadamardKet b).ofLp true) *
              (v.ofLp true * star (v.ofLp true)) +
            (hadamardKet b).ofLp true * star ((hadamardKet b).ofLp false) *
              (v.ofLp false * star (v.ofLp true)) +
          ((hadamardKet b).ofLp false * star ((hadamardKet b).ofLp true) *
              (v.ofLp true * star (v.ofLp false)) +
            (hadamardKet b).ofLp false * star ((hadamardKet b).ofLp false) *
              (v.ofLp false * star (v.ofLp false)))) =
          inner ℂ (hadamardKet b) v * star (inner ℂ (hadamardKet b) v) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Fintype.sum_bool, star_add, star_mul', star_star]
        ring
      rw [hfactor, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [hhad]
    have hsqrt2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hval : ∀ (b : Bool),
        inner ℂ (hadamardKet b) (qracKet x) =
          (((Real.sqrt 2)⁻¹ * (Real.cos (qracAngle x) +
            (if b then -Real.sin (qracAngle x) else Real.sin (qracAngle x))) : ℝ) : ℂ) :=
      fun b => by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          Fintype.sum_bool, hadamardKet, qracKet, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, Complex.star_def]
        cases b <;> simp <;> ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hsqrt2]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp only [qracAngle, hx0, hx1, Bool.false_eq_true, ↓reduceIte,
        Real.cos_neg, Real.sin_neg, hsin_3, hcos_3, hsin_5, hcos_5] <;>
      nlinarith [hcos_sq, hsin_sq, hprod]

/-- **Refutation of Literal Theorem 1** (`arXiv:2504.04041`, `main.tex:258-277`):
There exists a genuine 1-round `SingleServerQPIR` protocol (`qracTwoToOneQPIR`) on `n = 2`
database bits whose total communication is `C = 1` qubit, whose actual final server reduced
state `ρ_adv(x, i) = Tr_{B_k, C}(P.finalState Unit |x, i, ()⟩⟨x, i, ()|)` is identical across
all query indices (`S₂(ρ_adv(x, i) ‖ ρ_prior(x)) = 0`), and whose actual final client reduced
state `ρ_client(x, i)` recovers `x i` with worst-case probability `1/2 + √2/4 > 0.85`, strictly
violating the literal bound `C ≥ (1 - S₂(ρ_adv ‖ ρ_prior)) · n = 2`. -/
theorem theorem1_literal_refuted :
    ∃ (P : SingleServerQPIR)
      (eA0 : P.A 0 ≃ (Fin 2 → Bool))
      (eB0 : P.B 0 ≃ Fin 2)
      (eAk : P.A (Fin.last P.rounds) ≃ (Fin 2 → Bool))
      (eBk : P.B (Fin.last P.rounds) ≃ Fin 2 × Bool)
      (M : Fin 2 → POVM Bool Bool)
      (ρ_prior : (Fin 2 → Bool) → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ),
      let _ := P.instFintypeA
      let _ := P.instDecEqA
      let _ := P.instFintypeB
      let _ := P.instDecEqB
      let final := fun (x : Fin 2 → Bool) (i : Fin 2) =>
        P.finalState Unit (pureState (ket (eA0.symm x, (eB0.symm i, ()))))
      let ρ_adv := fun x i => (QuantumChannel.ofEquiv eAk).apply (partialTraceRight (final x i))
      let ρ_client := fun x i =>
        partialTraceLeft ((QuantumChannel.ofEquiv eBk).apply
          (partialTraceRight (partialTraceLeft (final x i))))
      (∀ x i, IsDensityMatrix (ρ_client x i)) ∧
      (∀ x i, IsDensityMatrix (ρ_adv x i)) ∧
      (∀ x, IsDensityMatrix (ρ_prior x)) ∧
      (∀ x i, ρ_adv x i = ρ_prior x) ∧
      (∀ x i, relativeEntropyBase2 (ρ_adv x i) (ρ_prior x) = 0) ∧
      (∀ x i, (1 / 2 + Real.sqrt 2 / 4 : ℝ) ≤ (M i).densityProb (ρ_client x i) (x i)) ∧
      (P.totalCommQubits : ℝ) < (1 - (0 : ℝ)) * (2 : ℝ) := by
  refine ⟨qracTwoToOneQPIR, qracA0, qracB0, qracAk, qracBk, qracDecodePOVM,
    fun x => pureState (ket x), ?_⟩
  intro _ _ _ _ final ρ_adv ρ_client
  have hρ_adv : ∀ x i, ρ_adv x i = pureState (ket x) := fun x i => by
    dsimp only [ρ_adv, final]
    rw [finalState_qracTwoToOneQPIR x i, QuantumChannel.apply_ofEquiv]
    ext a₁ a₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, partialTraceRight_apply,
      pureState_apply, ket_apply, Fintype.sum_prod_type, Fintype.sum_unique]
    rw [← Equiv.sum_comp qracBk.symm]
    simp only [Equiv.apply_symm_apply, qracAk.symm.injective.eq_iff, Fintype.sum_prod_type]
    by_cases h1 : a₁ = x <;> by_cases h2 : a₂ = x
    · rw [h1, h2]
      simp only [true_and, ↓reduceIte, mul_one, star_one]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hnorm := norm_qracKet x
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
        have hsum : ∑ q : Bool, (qracKet x).ofLp q * star ((qracKet x).ofLp q) = 1 := by
          have : ∀ q : Bool, (qracKet x).ofLp q * star ((qracKet x).ofLp q) =
              ((‖(qracKet x).ofLp q‖ ^ 2 : ℝ) : ℂ) := fun q => by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp_rw [this, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
        exact hsum
      · intro j _ hj; refine Finset.sum_eq_zero fun q _ => ?_; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [h1, h2, false_and, ↓reduceIte, mul_zero, star_zero]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => ?_
      simp
    · simp only [h1, false_and, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => ?_
      simp
    · simp only [h1, false_and, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => ?_
      simp
  have hρ_client : ∀ x i, ρ_client x i = pureState (qracKet x) := fun x i => by
    dsimp only [ρ_client, final]
    rw [finalState_qracTwoToOneQPIR x i, QuantumChannel.apply_ofEquiv]
    ext q₁ q₂
    simp only [partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      partialTraceRight_apply, pureState_apply, Fintype.sum_unique, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single (qracAk.symm x)]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj; refine Finset.sum_eq_zero fun a _ => ?_; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨fun x i => by rw [hρ_client x i]; exact isDensityMatrix_pureState (norm_qracKet x),
    fun x i => by rw [hρ_adv x i]; exact isDensityMatrix_pureState (norm_ket x),
    fun x => isDensityMatrix_pureState (norm_ket x),
    hρ_adv,
    fun x i => by rw [hρ_adv x i]; exact relativeEntropyBase2_self _,
    fun x i => by rw [hρ_client x i]; exact le_of_eq (qrac_recovery_prob x i).symm,
    by rw [totalCommQubits_qracTwoToOneQPIR]; norm_num⟩

/-- **Formalization note witness (`main.tex:264-265`)**: small trace distance does NOT imply an
upper bound on relative entropy `S₂(ρ ‖ σ)` (counterexample: `ρ₀ = diag(9/10, 1/10)` vs
`ρ₁ = diag(1, 0)` has `‖ρ₀ - ρ₁‖₁ = 1/5`, yet `S₂(ρ₀ ‖ ρ₁) = ⊤`). -/
theorem reverse_pinsker_step_refuted :
    ∃ ρ₀ ρ₁ : Matrix Bool Bool ℂ,
      IsDensityMatrix ρ₀ ∧ IsDensityMatrix ρ₁ ∧
      (ρ₀ - ρ₁).traceNorm ≤ 1 / 5 ∧
      relativeEntropyBase2 ρ₀ ρ₁ = ⊤ := by
  let ρ₀ : Matrix Bool Bool ℂ := Matrix.diagonal fun b => if b then (1 / 10 : ℂ) else (9 / 10 : ℂ)
  let ρ₁ : Matrix Bool Bool ℂ := Matrix.diagonal fun b => if b then (0 : ℂ) else (1 : ℂ)
  have hρ₀ : IsDensityMatrix ρ₀ := by
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => ?_, ?_⟩
    · cases b <;> simp [Complex.le_def]
      norm_num
    · simp [ρ₀, Matrix.trace, Matrix.diag]; norm_num
  have hρ₁ : IsDensityMatrix ρ₁ := by
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => ?_, ?_⟩
    · cases b <;> simp
    · simp [ρ₁, Matrix.trace, Matrix.diag]
  have htn : (ρ₀ - ρ₁).traceNorm ≤ 1 / 5 := by
    have hdiff : ρ₀ - ρ₁ = Matrix.diagonal fun b => if b then (1 / 10 : ℂ) else (-1 / 10 : ℂ) := by
      ext a b; cases a <;> cases b <;> simp [ρ₀, ρ₁]
      norm_num
    have hsum : (ρ₀ - ρ₁).traceNorm = 1 / 5 := by
      rw [hdiff]
      have hsmul : (Matrix.diagonal fun b : Bool => if b then (1 / 10 : ℂ) else (-1 / 10 : ℂ)) =
          (1 / 10 : ℂ) • Matrix.diagonal (fun b : Bool => if b then (1 : ℂ) else (-1 : ℂ)) := by
        ext a b; cases a <;> cases b <;> simp
        ring
      have hU : Matrix.diagonal (fun b : Bool => if b then (1 : ℂ) else (-1 : ℂ)) ∈
          Matrix.unitaryGroup Bool ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        ext a b; cases a <;> cases b <;> simp
      rw [hsmul, Matrix.traceNorm_smul]
      have hU_tn : (Matrix.diagonal (fun b : Bool => if b then (1 : ℂ) else (-1 : ℂ))).traceNorm =
          (1 : Matrix Bool Bool ℂ).traceNorm := by
        have h1 := Matrix.traceNorm_isometry_mul (Matrix.mem_unitaryGroup_iff'.mp hU)
          (1 : Matrix Bool Bool ℂ)
        simpa using h1
      have h1_tn : (1 : Matrix Bool Bool ℂ).traceNorm = 2 := by
        have h1h : (1 : Matrix Bool Bool ℂ).IsHermitian := Matrix.isHermitian_one
        rw [h1h.traceNorm_eq_sum_abs_eigenvalues]
        have htr := h1h.trace_eq_sum_eigenvalues
        have hnn : ∀ i, 0 ≤ h1h.eigenvalues i := Matrix.PosSemidef.one.eigenvalues_nonneg
        simp_rw [abs_of_nonneg (hnn _)]
        have htr' : (∑ i : Bool, h1h.eigenvalues i) = 2 := by
          have := congrArg Complex.re htr
          simpa [Matrix.trace, Matrix.diag, Fintype.sum_bool] using this.symm
        exact htr'
      rw [hU_tn, h1_tn]
      norm_num
    linarith
  have hns : ¬ SupportLE ρ₀ ρ₁ := by
    intro hs
    have hker : ρ₁ *ᵥ (ket true).ofLp = 0 := by
      ext b; cases b <;> simp [ρ₁, ket, Matrix.mulVec, dotProduct]
    have h0 := hs (ket true).ofLp hker
    have htrue := congrFun h0 true
    simp [ρ₀, ket, Matrix.mulVec, dotProduct] at htrue
  refine ⟨ρ₀, ρ₁, hρ₀, hρ₁, htn, relativeEntropyBase2_of_not_supportLE hns⟩

/-- **Formalization note witness (`main.tex:269`)**: conditional mutual information does NOT split
additively as `I(Q : X, E | K) = I(Q : X | K) + I(Q : E | K)` without independence of `X` and
`E` (counterexample: `Q = X = E` a uniform bit with trivial `K`, where `LHS = 1` and
`RHS = 2`). -/
theorem mutual_info_chain_rule_refuted :
    ∃ (ν : PMF Bool) (Q X E : Bool → Bool),
      mutualInfo (ν.map fun ω => (Q ω, (X ω, E ω))) ≠
        mutualInfo (ν.map fun ω => (Q ω, X ω)) +
          mutualInfo (ν.map fun ω => (Q ω, E ω)) := by
  let ν := uniformOfFintype Bool
  refine ⟨ν, id, id, id, ?_⟩
  have hent_bool : entropy ν = 1 := by
    have h2 : (2 : ENNReal).toReal = 2 := by simp
    simp only [entropy_eq_sum, ν, uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
      Nat.cast_ofNat, h2, Real.negMulLog, Real.log_inv, Fintype.sum_bool]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp [hlog2]
    ring
  have hmap_id : ν.map (fun ω : Bool => ω) = ν := PMF.map_id ν
  have hmi_pair : mutualInfo (ν.map fun ω => (ω, ω)) = 1 := by
    rw [mutualInfo_map]
    have hdiag : entropy (ν.map fun ω => (ω, ω)) = entropy ν := by
      have h := entropy_map_eq_of_comp ν (F := id) (G := fun ω => (ω, ω))
        (e := fun ω => (ω, ω)) (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ => rfl)
      simpa [PMF.map_id] using h
    rw [hdiag, hmap_id, hent_bool]
    ring
  have hmi_triple : mutualInfo (ν.map fun ω => (ω, (ω, ω))) = 1 := by
    rw [mutualInfo_map]
    have h1 : entropy (ν.map fun ω => (ω, ω)) = entropy ν := by
      have h := entropy_map_eq_of_comp ν (F := id) (G := fun ω => (ω, ω))
        (e := fun ω => (ω, ω)) (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ => rfl)
      simpa [PMF.map_id] using h
    have h2 : entropy (ν.map fun ω => (ω, (ω, ω))) = entropy ν := by
      have h := entropy_map_eq_of_comp ν (F := id) (G := fun ω => (ω, (ω, ω)))
        (e := fun ω => (ω, (ω, ω))) (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ => rfl)
      simpa [PMF.map_id] using h
    rw [h1, h2, hmap_id, hent_bool]
    ring
  change mutualInfo (ν.map fun ω => (ω, (ω, ω))) ≠
    mutualInfo (ν.map fun ω => (ω, ω)) + mutualInfo (ν.map fun ω => (ω, ω))
  rw [hmi_triple, hmi_pair]
  norm_num

/-- Database-superposition purified state
`|Ψ_i⟩_{(C × A) × B} = 2^{-n/2} ∑_x |x⟩_C ⊗ |ψ_{x,i}⟩_{AB}`
associated to a family of per-database pure final states `ψ x i : EuclideanSpace ℂ (A × B)`. -/
noncomputable def databaseSuperposition {A B : Type*} (n : ℕ)
    (ψ : (Fin n → Bool) → EuclideanSpace ℂ (A × B)) :
    EuclideanSpace ℂ (((Fin n → Bool) × A) × B) :=
  WithLp.toLp 2 fun z => (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (ψ z.1.1).ofLp (z.1.2, z.2)

/-- `databaseSuperposition n ψ` is a unit vector whenever every `ψ x` is a unit vector. -/
theorem norm_databaseSuperposition {A B : Type*} [Fintype A] [Fintype B] (n : ℕ)
    {ψ : (Fin n → Bool) → EuclideanSpace ℂ (A × B)} (hψ : ∀ x, ‖ψ x‖ = 1) :
    ‖databaseSuperposition n ψ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [databaseSuperposition, WithLp.ofLp_toLp, Fintype.sum_prod_type, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hsq_c : |(Real.sqrt (2 ^ n : ℝ))⁻¹| ^ 2 = (2 ^ n : ℝ)⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (le_of_lt hpos)]
  have hinner : ∀ x : Fin n → Bool,
      ∑ a : A, ∑ b : B,
        |(Real.sqrt (2 ^ n : ℝ))⁻¹| ^ 2 * ‖(ψ x).ofLp (a, b)‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := fun x => by
    rw [hsq_c]
    have hnorm : ∑ a : A, ∑ b : B, ‖(ψ x).ofLp (a, b)‖ ^ 2 = 1 := by
      have h := hψ x
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
      simpa [Fintype.sum_prod_type] using h
    simp_rw [← Finset.mul_sum, hnorm, mul_one]
  have hsum_x :
      ∑ x : Fin n → Bool, ∑ a : A, ∑ b : B,
        (|(Real.sqrt (2 ^ n : ℝ))⁻¹| * ‖(ψ x).ofLp (a, b)‖) ^ 2 = 1 := by
    simp_rw [mul_pow, hinner]
    simp [Fintype.card_bool]
  rw [hsum_x, Real.sqrt_one]

/-- Dephasing channel on `C` and tracing out `A` maps `pureState (databaseSuperposition n ψ)`
to `classicalQuantumState unif (fun x => partialTraceLeft (pureState (ψ x)))`, with `U` acting
locally on `B` conjugating each block by `U`. -/
private theorem traceDistance_cq_le_of_unitary_overlap {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (n : ℕ)
    {ψ φ : (Fin n → Bool) → EuclideanSpace ℂ (A × B)}
    (hψ : ∀ x, ‖ψ x‖ = 1) (hφ : ∀ x, ‖φ x‖ = 1)
    {U : Matrix B B ℂ} (hU : U ∈ Matrix.unitaryGroup B ℂ) :
    let unif := uniformOfFintype (Fin n → Bool)
    let cq₁ := classicalQuantumState unif (fun x => partialTraceLeft (pureState (ψ x)))
    let cq₂ := classicalQuantumState unif (fun x => U * partialTraceLeft (pureState (φ x)) * Uᴴ)
    traceDistance cq₁ cq₂ ≤
      Real.sqrt (1 - ‖inner ℂ (databaseSuperposition n ψ)
        (WithLp.toLp 2 (((1 : Matrix ((Fin n → Bool) × A) ((Fin n → Bool) × A) ℂ) ⊗ₖ U) *ᵥ
          (databaseSuperposition n φ).ofLp))‖ ^ 2) := by
  intro unif cq₁ cq₂
  let Ψ := databaseSuperposition n ψ
  let ΦU : EuclideanSpace ℂ (((Fin n → Bool) × A) × B) :=
    WithLp.toLp 2 (((1 : Matrix ((Fin n → Bool) × A) ((Fin n → Bool) × A) ℂ) ⊗ₖ U) *ᵥ
      (databaseSuperposition n φ).ofLp)
  have hΨ : ‖Ψ‖ = 1 := norm_databaseSuperposition n hψ
  have hΦ : ‖databaseSuperposition n φ‖ = 1 := norm_databaseSuperposition n hφ
  have hIU : ((1 : Matrix ((Fin n → Bool) × A) ((Fin n → Bool) × A) ℂ) ⊗ₖ U) ∈
      Matrix.unitaryGroup (((Fin n → Bool) × A) × B) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_kronecker_one]
  have hΦU_norm : ‖ΦU‖ = 1 := by
    have hinner_eq :
        inner ℂ ΦU ΦU = inner ℂ (databaseSuperposition n φ) (databaseSuperposition n φ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, ΦU]
      rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hIU,
        Matrix.vecMul_one, dotProduct_comm]
    have hre1 : (inner ℂ ΦU ΦU).re = ‖ΦU‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) ΦU
    have hre2 : (inner ℂ (databaseSuperposition n φ) (databaseSuperposition n φ)).re = 1 := by
      simp [hΦ]
    have hsq : ‖ΦU‖ ^ 2 = 1 := by
      rw [← hre1, hinner_eq, hre2]
    nlinarith [norm_nonneg ΦU]
  -- Kraus channel `K (x, a) : Matrix (B × (Fin n → Bool)) (((Fin n → Bool) × A) × B) ℂ`
  -- measuring `C` in the computational basis and tracing out `A`
  let K (xa : (Fin n → Bool) × A) :
      Matrix (B × (Fin n → Bool)) (((Fin n → Bool) × A) × B) ℂ :=
    Matrix.of fun out inp =>
      if out.2 = xa.1 ∧ inp.1 = xa ∧ out.1 = inp.2 then (1 : ℂ) else 0
  have hK : ∑ xa : (Fin n → Bool) × A, (K xa)ᴴ * K xa = 1 := by
    ext ⟨⟨x₁, a₁⟩, b₁⟩ ⟨⟨x₂, a₂⟩, b₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type, K]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single x₁]
          · by_cases hx : x₁ = x₂ <;> by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
              simp [hx, ha, hb, Ne.symm]
          · intro x' _ hx'; simp [hx']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b' _ hb'; refine Finset.sum_eq_zero fun x' _ => ?_; simp [hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun x' _ => ?_
        have : (x₁, a₁) ≠ (x₁, a') := fun h => ha' (congrArg Prod.snd h).symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
        Finset.sum_eq_zero fun y' _ => ?_
      have : (x₁, a₁) ≠ (x', a') := fun h => hx' (congrArg Prod.fst h).symm
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have happly_K : ∀ v : EuclideanSpace ℂ (((Fin n → Bool) × A) × B),
      (∑ xa : (Fin n → Bool) × A, K xa * pureState v * (K xa)ᴴ) =
        Matrix.of fun (p q : B × (Fin n → Bool)) =>
          if p.2 = q.2 then
            ∑ a : A, v.ofLp ((p.2, a), p.1) * star (v.ofLp ((p.2, a), q.1))
          else 0 := fun v => by
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      pureState_apply, Fintype.sum_prod_type, K]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single x₁]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b₂]
            · rw [Finset.sum_eq_single x₁]
              · rw [Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single b₁]
                  · simp
                  · intro b' _ hb'; simp [Ne.symm hb']
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · intro a' _ ha'
                  refine Finset.sum_eq_zero fun b' _ => ?_
                  have : (x₁, a') ≠ (x₁, a) := fun h => ha' (congrArg Prod.snd h)
                  simp [this]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro x' _ hx'
                refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
                have : (x', a') ≠ (x₁, a) := fun h => hx' (congrArg Prod.fst h)
                simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro a' _ ha'
            refine Finset.sum_eq_zero fun b' _ => ?_
            have : (x₁, a') ≠ (x₁, a) := fun h => ha' (congrArg Prod.snd h)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x' _ hx'
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
          have : (x', a') ≠ (x₁, a) := fun h => hx' (congrArg Prod.fst h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y₁ _ =>
          Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun b₁' _ => ?_
        simp [Ne.symm hx']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun a₁ _ =>
          Finset.sum_eq_zero fun b₁' _ => ?_
      by_cases h1 : x₁ = x'
      · have h2 : x₂ ≠ x' := fun h => hx (h1.trans h.symm)
        simp [h2]
      · simp [h1]
  have hcq1 : ∑ xa : (Fin n → Bool) × A, K xa * pureState Ψ * (K xa)ᴴ = cq₁ := by
    rw [happly_K Ψ]
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [cq₁, classicalQuantumState, Matrix.blockDiagonal_apply, Matrix.of_apply,
      Matrix.smul_apply, partialTraceLeft_apply, pureState_apply, Ψ, databaseSuperposition,
      WithLp.ofLp_toLp, unif, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat]
    split_ifs with hx
    · subst hx
      simp only [Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsc : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          star (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]
      calc
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (ψ x₁).ofLp (a, b₁) *
            star ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (ψ x₁).ofLp (a, b₂))
          = ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
              star (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) *
              ((ψ x₁).ofLp (a, b₁) * star ((ψ x₁).ofLp (a, b₂))) := by
              rw [star_mul']; ring
        _ = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * ((ψ x₁).ofLp (a, b₁) * star ((ψ x₁).ofLp (a, b₂))) := by
              rw [hsc]
    · rfl
  have hcq2 : ∑ xa : (Fin n → Bool) × A, K xa * pureState ΦU * (K xa)ᴴ = cq₂ := by
    rw [happly_K ΦU]
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [cq₂, classicalQuantumState, Matrix.blockDiagonal_apply, Matrix.of_apply,
      Matrix.smul_apply, unif, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat]
    split_ifs with hx
    · subst hx
      have hΦU_entry : ∀ a b,
          ΦU.ofLp ((x₁, a), b) =
            (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
              ∑ d : B, U b d * (φ x₁).ofLp (a, d) := fun a b => by
        simp only [ΦU, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
          Matrix.one_apply, databaseSuperposition, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte, one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
          · intro a' _ ha'
            refine Finset.sum_eq_zero fun d _ => ?_
            have : (x₁, a) ≠ (x₁, a') := fun h => ha' (congrArg Prod.snd h).symm
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x' _ hx'
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun d _ => ?_
          have : (x₁, a) ≠ (x', a') := fun h => hx' (congrArg Prod.fst h).symm
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hΦU_entry]
      have hsc : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          star (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ n)]
      simp only [Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
        partialTraceLeft_apply, pureState_apply]
      calc
        ∑ a : A, ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * ∑ d : B, U b₁ d * (φ x₁).ofLp (a, d)) *
            star ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * ∑ e : B, U b₂ e * (φ x₁).ofLp (a, e))
          = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : A,
              (∑ d : B, U b₁ d * (φ x₁).ofLp (a, d)) *
                (∑ e : B, star (U b₂ e) * star ((φ x₁).ofLp (a, e))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [star_mul', star_sum]
              simp_rw [star_mul']
              calc
                (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (∑ d : B, U b₁ d * (φ x₁).ofLp (a, d)) *
                    (star (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
                      ∑ e : B, star (U b₂ e) * star ((φ x₁).ofLp (a, e)))
                  = ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
                      star (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) *
                      ((∑ d : B, U b₁ d * (φ x₁).ofLp (a, d)) *
                        (∑ e : B, star (U b₂ e) * star ((φ x₁).ofLp (a, e)))) := by
                      ring
                _ = _ := by rw [hsc]
        _ = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ e : B, (∑ d : B, U b₁ d * ∑ a : A, (φ x₁).ofLp (a, d) *
                star ((φ x₁).ofLp (a, e))) * star (U b₂ e) := by
              congr 1
              calc
                ∑ a : A, (∑ d : B, U b₁ d * (φ x₁).ofLp (a, d)) *
                    (∑ e : B, star (U b₂ e) * star ((φ x₁).ofLp (a, e)))
                  = ∑ a : A, ∑ d : B, ∑ e : B,
                      U b₁ d * ((φ x₁).ofLp (a, d) * star ((φ x₁).ofLp (a, e))) *
                        star (U b₂ e) := by
                      refine Finset.sum_congr rfl fun a _ => ?_
                      simp_rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
                _ = ∑ d : B, ∑ a : A, ∑ e : B,
                      U b₁ d * ((φ x₁).ofLp (a, d) * star ((φ x₁).ofLp (a, e))) *
                        star (U b₂ e) := Finset.sum_comm
                _ = ∑ d : B, ∑ e : B, ∑ a : A,
                      U b₁ d * ((φ x₁).ofLp (a, d) * star ((φ x₁).ofLp (a, e))) *
                        star (U b₂ e) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ e : B, ∑ d : B, ∑ a : A,
                      U b₁ d * ((φ x₁).ofLp (a, d) * star ((φ x₁).ofLp (a, e))) *
                        star (U b₂ e) := Finset.sum_comm
                _ = ∑ e : B, (∑ d : B, U b₁ d * ∑ a : A, (φ x₁).ofLp (a, d) *
                      star ((φ x₁).ofLp (a, e))) * star (U b₂ e) := by
                      refine Finset.sum_congr rfl fun e _ => ?_
                      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    · rfl
  -- Data processing + Fuchs–van de Graaf for pure states
  have hdp := traceDistance_kraus_le Finset.univ K hK (pureState Ψ) (pureState ΦU)
  rw [hcq1, hcq2] at hdp
  have hfvg := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (isDensityMatrix_pureState hΨ) (isDensityMatrix_pureState hΦU_norm)
  -- `rootFidelity (pureState Ψ) (pureState ΦU) = ‖inner ℂ Ψ ΦU‖`
  have hrf : ‖inner ℂ Ψ ΦU‖ ≤ rootFidelity (pureState Ψ) (pureState ΦU) := by
    -- Use `inner_localUnitary_re_le_rootFidelity` with trivial ancilla `Unit`
    let Ψ' : EuclideanSpace ℂ ((((Fin n → Bool) × A) × B) × Unit) :=
      WithLp.toLp 2 fun z => Ψ.ofLp z.1
    let ΦU' : EuclideanSpace ℂ ((((Fin n → Bool) × A) × B) × Unit) :=
      WithLp.toLp 2 fun z => ΦU.ofLp z.1
    have hpt1 : partialTraceRight (pureState Ψ') = pureState Ψ := by
      ext p q; simp [partialTraceRight_apply, pureState_apply, Ψ']
    have hpt2 : partialTraceRight (pureState ΦU') = pureState ΦU := by
      ext p q; simp [partialTraceRight_apply, pureState_apply, ΦU']
    by_cases h0 : inner ℂ Ψ ΦU = 0
    · rw [h0, norm_zero]
      have h := inner_localUnitary_re_le_rootFidelity Ψ' ΦU' 1 (OneMemClass.one_mem _)
      rw [hpt1, hpt2] at h
      have hre :
          (inner ℂ (WithLp.toLp 2
            (((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ Ψ'.ofLp)) ΦU').re = 0 := by
        have heq :
            inner ℂ (WithLp.toLp 2
              (((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ Ψ'.ofLp)) ΦU' =
              inner ℂ Ψ ΦU := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Ψ', ΦU', Fintype.sum_prod_type]
        rw [heq, h0, Complex.zero_re]
      linarith
    · let phase : ℂ := inner ℂ Ψ ΦU / (‖inner ℂ Ψ ΦU‖ : ℂ)
      have hphase_norm : ‖phase‖ = 1 := by
        simp [phase, Complex.norm_real, div_self (ne_of_gt (norm_pos_iff.mpr h0))]
      let W : Matrix Unit Unit ℂ := Matrix.of fun _ _ => phase
      have hW : W ∈ Matrix.unitaryGroup Unit ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        ext u v; cases u; cases v
        simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply, Fintype.sum_unique, ↓reduceIte]
        have h1 : star phase * phase = (‖phase‖ ^ 2 : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        rw [h1, hphase_norm]; simp
      have h := inner_localUnitary_re_le_rootFidelity Ψ' ΦU' W hW
      rw [hpt1, hpt2] at h
      have hval : inner ℂ (WithLp.toLp 2 (((1 : Matrix _ _ ℂ) ⊗ₖ W) *ᵥ Ψ'.ofLp)) ΦU' =
          (‖inner ℂ Ψ ΦU‖ : ℂ) := by
        have hmul : WithLp.toLp 2 (((1 : Matrix _ _ ℂ) ⊗ₖ W) *ᵥ Ψ'.ofLp) = phase • Ψ' := by
          ext ⟨p, u⟩; cases u
          simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
            Matrix.one_apply, W, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Ψ']
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_unique]
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hq; simp [Ne.symm hq]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hmul, inner_smul_left]
        have hinner' : inner ℂ Ψ' ΦU' = inner ℂ Ψ ΦU := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Ψ', ΦU', Fintype.sum_prod_type]
        rw [hinner']
        simp only [phase, Complex.conj_ofReal, map_div₀]
        have hnz : (‖inner ℂ Ψ ΦU‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
        field_simp [hnz]
        rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [hval, Complex.ofReal_re] at h
      exact h
  have hsq_le : 1 - rootFidelity (pureState Ψ) (pureState ΦU) ^ 2 ≤ 1 - ‖inner ℂ Ψ ΦU‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hrf 2
    linarith
  exact le_trans hdp (le_trans hfvg (Real.sqrt_le_sqrt hsq_le))

/-- **Repaired Theorem 1 (Holevo lower bound under purified relative-entropy privacy)**:
Let `ψ : (Fin n → Bool) → Fin n → EuclideanSpace ℂ (A × B)` be the purified joint final states
of a single-server QPIR execution (`n ≥ 1`), with database-superposition states
`Ψ i = databaseSuperposition n (fun x => ψ x i)` and server reduced states
`ρ_adv i = partialTraceRight (pureState (Ψ i))`.
If Client's decoding POVMs `M : Fin n → POVM Bool B` recover `x i` with average probability
at least `1 - δ` for every `i`, and `S₂(ρ_adv i ‖ ρ_adv 0) ≤ ε` for every `i` with
`δ + √(1 - exp (-ε ln 2)) ≤ 1/2`, then the Holevo information of Client's `i = 0` ensemble
`x ↦ Tr_A(|ψ_{x,0}⟩⟨ψ_{x,0}|)` satisfies
`(1 - H₂(δ + √(1 - exp (-ε ln 2)))) · n ≤ χ(Unif {0,1}ⁿ, ρ_B(·, 0))`. -/
theorem qpir_holevo_lower_bound_relativeEntropy {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {n : ℕ} (hn : 0 < n)
    (ψ : (Fin n → Bool) → Fin n → EuclideanSpace ℂ (A × B))
    (hψ : ∀ x i, ‖ψ x i‖ = 1)
    (M : Fin n → POVM Bool B)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ)
    (hsum_half : δ + Real.sqrt (1 - Real.exp (-(Real.log 2 * ε))) ≤ 1 / 2)
    (hcorr : ∀ i : Fin n,
      1 - δ ≤ (∑ x : Fin n → Bool,
        (M i).densityProb (partialTraceLeft (pureState (ψ x i))) (x i)) / (2 ^ n : ℝ))
    (hpriv : ∀ i : Fin n,
      relativeEntropyBase2
        (partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x i))))
        (partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x ⟨0, hn⟩)))) ≤
        (ε : WithTop ℝ)) :
    (1 - Real.binEntropy (δ + Real.sqrt (1 - Real.exp (-(Real.log 2 * ε)))) / Real.log 2) *
        (n : ℝ) ≤
      holevoInformation (uniformOfFintype (Fin n → Bool))
        (fun x => partialTraceLeft (pureState (ψ x ⟨0, hn⟩))) := by
  let i0 : Fin n := ⟨0, hn⟩
  let η : ℝ := Real.sqrt (1 - Real.exp (-(Real.log 2 * ε)))
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  -- For each `i`, apply Generalized Uhlmann to find a local unitary `U i` on `B`
  have hU_ex : ∀ i : Fin n, ∃ U ∈ Matrix.unitaryGroup B ℂ,
      1 - (δ + η) ≤ (∑ x : Fin n → Bool,
        (M i).densityProb (U * partialTraceLeft (pureState (ψ x i0)) * Uᴴ) (x i)) /
          (2 ^ n : ℝ) := by
    intro i
    obtain ⟨U, hU, hoverlap⟩ := generalized_uhlmann_exp
      (ρ := partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x i))))
      (σ := partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x i0))))
      rfl rfl
      (norm_databaseSuperposition n (fun x => hψ x i))
      (norm_databaseSuperposition n (fun x => hψ x i0))
      (hpriv i)
    refine ⟨U, hU, ?_⟩
    have htd := traceDistance_cq_le_of_unitary_overlap n
      (fun x => hψ x i) (fun x => hψ x i0) hU
    have htd_le : traceDistance
        (classicalQuantumState (uniformOfFintype (Fin n → Bool))
          (fun x => partialTraceLeft (pureState (ψ x i))))
        (classicalQuantumState (uniformOfFintype (Fin n → Bool))
          (fun x => U * partialTraceLeft (pureState (ψ x i0)) * Uᴴ)) ≤ η :=
      le_trans htd (Real.sqrt_le_sqrt (by linarith))
    -- Construct the joint success/failure POVM on `B × (Fin n → Bool)`
    let N : POVM Bool (B × (Fin n → Bool)) :=
      { effect := fun b =>
          Matrix.blockDiagonal fun x : Fin n → Bool =>
            (M i).effect (if b then x i else !(x i))
        posSemidef := fun b =>
          Matrix.posSemidef_blockDiagonal fun x => (M i).posSemidef _
        sum_effect := by
          ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
          simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.blockDiagonal_apply,
            Matrix.one_apply]
          by_cases hx : x₁ = x₂
          · subst hx
            simp only [↓reduceIte, Bool.false_eq_true]
            have hsum := congrFun (congrFun (M i).sum_effect b₁) b₂
            simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.one_apply] at hsum
            cases x₁ i <;>
              (simp only [Bool.not_false, Bool.not_true] at hsum ⊢;
               have : (b₁ = b₂ ∧ True) ↔ b₁ = b₂ := by simp
               simpa [add_comm] using hsum)
          · have hne : (b₁, x₁) ≠ (b₂, x₂) := fun h => hx (congrArg Prod.snd h)
            simp [hx, hne] }
    have hN_prob : ∀ (τ : (Fin n → Bool) → Matrix B B ℂ),
        N.densityProb (classicalQuantumState (uniformOfFintype (Fin n → Bool)) τ) true =
          (∑ x : Fin n → Bool, (M i).densityProb (τ x) (x i)) / (2 ^ n : ℝ) := fun τ => by
      have htr :
          (N.effect true * classicalQuantumState (uniformOfFintype (Fin n → Bool)) τ).trace =
            (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : Fin n → Bool, ((M i).effect (x i) * τ x).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, classicalQuantumState, N,
          Matrix.blockDiagonal_apply, ↓reduceIte, Matrix.smul_apply, uniformOfFintype_apply,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ENNReal.toReal_inv,
          Nat.cast_pow, Nat.cast_ofNat, Complex.real_smul, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single x]
        · simp [mul_left_comm]
        · intro x' _ hx'; simp [Ne.symm hx']
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [POVM.densityProb, htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum, div_eq_inv_mul]
    have hdm1 : IsDensityMatrix (classicalQuantumState (uniformOfFintype (Fin n → Bool))
        (fun x => partialTraceLeft (pureState (ψ x i)))) :=
      isDensityMatrix_classicalQuantumState _ fun x =>
        (isDensityMatrix_pureState (hψ x i)).partialTraceLeft
    have hdm2 : IsDensityMatrix (classicalQuantumState (uniformOfFintype (Fin n → Bool))
        (fun x => U * partialTraceLeft (pureState (ψ x i0)) * Uᴴ)) :=
      isDensityMatrix_classicalQuantumState _ fun x => by
        simpa [QuantumChannel.apply_ofUnitary] using
          QuantumChannel.isDensityMatrix_apply (QuantumChannel.ofUnitary U hU)
            (isDensityMatrix_pureState (hψ x i0)).partialTraceLeft
    have habs := N.abs_sum_densityProb_sub_le_traceDistance {true} hdm1 hdm2
    simp only [Finset.sum_singleton, hN_prob] at habs
    have h1 : (∑ x : Fin n → Bool,
          (M i).densityProb (partialTraceLeft (pureState (ψ x i))) (x i)) / (2 ^ n : ℝ) -
        (∑ x : Fin n → Bool,
          (M i).densityProb (U * partialTraceLeft (pureState (ψ x i0)) * Uᴴ) (x i)) / (2 ^ n : ℝ) ≤
        η := le_trans (le_trans (le_abs_self _) habs) htd_le
    linarith [hcorr i]
  choose U hU hU_acc using hU_ex
  -- Conjugate each decoding POVM `M i` by `(U i)ᴴ` to obtain a POVM acting directly on `ψ x i0`
  let M' (i : Fin n) : POVM Bool B :=
    { effect := fun b => (U i)ᴴ * (M i).effect b * U i
      posSemidef := fun b => ((M i).posSemidef b).conjTranspose_mul_mul_same (U i)
      sum_effect := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, (M i).sum_effect, Matrix.mul_one]
        exact Matrix.mem_unitaryGroup_iff'.mp (hU i) }
  have hM'_prob : ∀ i x b,
      (M' i).densityProb (partialTraceLeft (pureState (ψ x i0))) b =
        (M i).densityProb (U i * partialTraceLeft (pureState (ψ x i0)) * (U i)ᴴ) b :=
    fun i x b => by
      simp only [POVM.densityProb, M']
      congr 1
      calc
        ((U i)ᴴ * (M i).effect b * U i * partialTraceLeft (pureState (ψ x i0))).trace
          = ((U i)ᴴ * ((M i).effect b * U i * partialTraceLeft (pureState (ψ x i0)))).trace := by
              simp [Matrix.mul_assoc]
        _ = (((M i).effect b * U i * partialTraceLeft (pureState (ψ x i0))) * (U i)ᴴ).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((M i).effect b * (U i * partialTraceLeft (pureState (ψ x i0)) * (U i)ᴴ)).trace := by
              simp [Matrix.mul_assoc]
  have hacc' : ∀ i : Fin n,
      1 - (δ + η) ≤ (∑ x : Fin n → Bool,
        (M' i).densityProb (partialTraceLeft (pureState (ψ x i0))) (x i)) / (2 ^ n : ℝ) :=
    fun i => by
    simp_rw [hM'_prob]
    exact hU_acc i
  exact nayak_holevo_lower_bound n
    (fun x => (isDensityMatrix_pureState (hψ x i0)).partialTraceLeft)
    M' (by linarith) hsum_half hacc'

/-- **Repaired Theorem 1 (Client Hilbert-space dimension lower bound)**:
under the hypotheses of `qpir_holevo_lower_bound_relativeEntropy`, Client's final register `B`
satisfies `(1 - H₂(δ + √(1 - 2^{-ε}))) · n ≤ log₂ |B|`. -/
theorem qpir_comm_lower_bound_relativeEntropy {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {n : ℕ} (hn : 0 < n)
    (ψ : (Fin n → Bool) → Fin n → EuclideanSpace ℂ (A × B))
    (hψ : ∀ x i, ‖ψ x i‖ = 1)
    (M : Fin n → POVM Bool B)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ)
    (hsum_half : δ + Real.sqrt (1 - Real.exp (-(Real.log 2 * ε))) ≤ 1 / 2)
    (hcorr : ∀ i : Fin n,
      1 - δ ≤ (∑ x : Fin n → Bool,
        (M i).densityProb (partialTraceLeft (pureState (ψ x i))) (x i)) / (2 ^ n : ℝ))
    (hpriv : ∀ i : Fin n,
      relativeEntropyBase2
        (partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x i))))
        (partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x ⟨0, hn⟩)))) ≤
        (ε : WithTop ℝ)) :
    (1 - Real.binEntropy (δ + Real.sqrt (1 - Real.exp (-(Real.log 2 * ε)))) / Real.log 2) *
        (n : ℝ) ≤
      Real.logb 2 (Fintype.card B) :=
  le_trans
    (qpir_holevo_lower_bound_relativeEntropy hn ψ hψ M hδ0 hsum_half hcorr hpriv)
    (holevoInformation_le_logb_card _ fun x =>
      (isDensityMatrix_pureState (hψ x ⟨0, hn⟩)).partialTraceLeft)

/-- **Repaired Theorem 1 (Generalized Uhlmann form using Lemma 2's bound)**:
replacing `√(1 - 2^{-ε})` by Lemma 2's `(ln 2 · ε / 2)^(1/4)` yields
`(1 - H₂(δ + √(√(ln 2 · ε / 2)))) · n ≤ log₂ |B|`. -/
theorem qpir_comm_lower_bound_uhlmann {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {n : ℕ} (hn : 0 < n)
    (ψ : (Fin n → Bool) → Fin n → EuclideanSpace ℂ (A × B))
    (hψ : ∀ x i, ‖ψ x i‖ = 1)
    (M : Fin n → POVM Bool B)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε)
    (hsum_half : δ + Real.sqrt (Real.sqrt (Real.log 2 * ε / 2)) ≤ 1 / 2)
    (hcorr : ∀ i : Fin n,
      1 - δ ≤ (∑ x : Fin n → Bool,
        (M i).densityProb (partialTraceLeft (pureState (ψ x i))) (x i)) / (2 ^ n : ℝ))
    (hpriv : ∀ i : Fin n,
      relativeEntropyBase2
        (partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x i))))
        (partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x ⟨0, hn⟩)))) ≤
        (ε : WithTop ℝ)) :
    (1 - Real.binEntropy (δ + Real.sqrt (Real.sqrt (Real.log 2 * ε / 2))) / Real.log 2) *
        (n : ℝ) ≤
      Real.logb 2 (Fintype.card B) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_le : 1 - Real.exp (-(Real.log 2 * ε)) ≤ Real.sqrt (Real.log 2 * ε / 2) := by
    have h := one_sub_le_exp_neg_two_sq (Real.sqrt_nonneg (Real.log 2 * ε / 2))
    have hsq : -2 * Real.sqrt (Real.log 2 * ε / 2) ^ 2 = -(Real.log 2 * ε) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    rw [hsq] at h
    linarith
  have hsqrt_le : Real.sqrt (1 - Real.exp (-(Real.log 2 * ε))) ≤
      Real.sqrt (Real.sqrt (Real.log 2 * ε / 2)) :=
    Real.sqrt_le_sqrt hexp_le
  have hbase := qpir_comm_lower_bound_relativeEntropy hn ψ hψ M hδ0
    (by linarith) hcorr hpriv
  have hmono :
      Real.binEntropy (δ + Real.sqrt (1 - Real.exp (-(Real.log 2 * ε)))) ≤
        Real.binEntropy (δ + Real.sqrt (Real.sqrt (Real.log 2 * ε / 2))) :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨by linarith [Real.sqrt_nonneg (1 - Real.exp (-(Real.log 2 * ε)))], by linarith⟩
      ⟨by linarith [Real.sqrt_nonneg (Real.sqrt (Real.log 2 * ε / 2))], by linarith⟩
      (by linarith)
  have hdiv := div_le_div_of_nonneg_right hmono (le_of_lt hlog2)
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **Exact-correctness, perfect-privacy specialization (`δ = 0, ε = 0`)**:
any perfectly private (`S₂ = 0`), perfectly correct (`δ = 0`) purified single-server QPIR
protocol requires `log₂ |B| ≥ n` qubits in Client's final space. -/
theorem qpir_comm_lower_bound_exact {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {n : ℕ} (hn : 0 < n)
    (ψ : (Fin n → Bool) → Fin n → EuclideanSpace ℂ (A × B))
    (hψ : ∀ x i, ‖ψ x i‖ = 1)
    (M : Fin n → POVM Bool B)
    (hcorr : ∀ i : Fin n,
      1 ≤ (∑ x : Fin n → Bool,
        (M i).densityProb (partialTraceLeft (pureState (ψ x i))) (x i)) / (2 ^ n : ℝ))
    (hpriv : ∀ i : Fin n,
      relativeEntropyBase2
        (partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x i))))
        (partialTraceRight (pureState (databaseSuperposition n (fun x => ψ x ⟨0, hn⟩)))) ≤
        ((0 : ℝ) : WithTop ℝ)) :
    (n : ℝ) ≤ Real.logb 2 (Fintype.card B) := by
  have h := qpir_comm_lower_bound_relativeEntropy hn ψ hψ M le_rfl
    (by simp)
    (by intro i; simpa using hcorr i) hpriv
  simpa [Real.binEntropy_zero] using h

end Theorem1

end Papers.arxiv_2504_04041

end
