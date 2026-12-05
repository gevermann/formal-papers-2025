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

public import Papers.arxiv_2504_15025.Pseudoresources
public import Papers.arxiv_2504_15025.LOCCDeferred

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Explicit Bell-Basis Projection Distinguisher for LOCC Circuits (`arXiv:2504.15025`, §5.3)

This module constructs an explicit polynomial-size `NonUniformQPTDistinguisher`
(`loccBellDistinguisher`) that executes the deferred-measurement unitary dilation
`C.deferredGates` of an `EfficientLOCCFamily`, uncomputes the `m`-EPR Bell state via CNOT and
Hadamard gates (`bellUncomputeGates`), and tests all `2 m` output qubits for `|0^{2 m}⟩` via a
classical NOT + CNOT + Toffoli AND-chain (`allZerosDetectGates`), achieving exact acceptance
probability `F(Γ^λ(ρ), Φ^{⊗ d(λ)})` (`loccBellDistinguisher_acceptProb`).
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum Cslib.Crypto Turing.MultiTapeTM Filter
open scoped MatrixOrder ComplexOrder Kronecker NNReal Topology

section BellBasisDistinguisher

/-! ### Explicit Bell-basis projection circuit for an `LOCCCircuit` -/

/-- Two-gate Bell-basis uncomputation circuit `H_a ∘ CNOT_{a → b}` mapping `|Φ⁺⟩_{a,b} ↦ |00⟩`. -/
@[expose] def bellPairGates (a b : ℕ) : List GateCode :=
  [(false, b, [a]), (true, a, [])]

/-- Bell-basis uncomputation on all `m` output qubit pairs `(aOut j, bOut j)` of `C`. -/
@[expose] def bellUncomputeGates {nA nB m : ℕ} (C : LOCCCircuit nA nB m m) : List GateCode :=
  (List.range m).flatMap fun j => bellPairGates (C.aliceWireFn j) (C.bobWireFn j)

/-- Wire list of all `2 m` output wires of `C`: `[aOut 0, bOut 0, ..., aOut (m-1), bOut (m-1)]`. -/
@[expose] def outputWireList {nA nB m : ℕ} (C : LOCCCircuit nA nB m m) : List ℕ :=
  (List.range m).flatMap fun j => [C.aliceWireFn j, C.bobWireFn j]

/-- Pairwise distinctness of Alice's and Bob's output wire indices inside `Fin C.deferredWidth`. -/
private theorem aliceWireFn_ne_bobWireFn {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    {i j : ℕ} (hi : i < nA + C.tA) (hj : j < nB + C.tB) :
    C.aliceWireFn i ≠ C.bobWireFn j := by
  rw [LOCCCircuit.aliceWireFn_eq, LOCCCircuit.bobWireFn_eq]
  split_ifs <;> omega

private theorem aliceWireFn_lt_deferredWidth {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) {j : ℕ} (hj : j < nA + C.tA) :
    C.aliceWireFn j < C.deferredWidth :=
  (C.aliceEmb ⟨j, by omega⟩).2

private theorem bobWireFn_lt_deferredWidth {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) {j : ℕ} (hj : j < nB + C.tB) :
    C.bobWireFn j < C.deferredWidth :=
  (C.bobEmb ⟨j, by omega⟩).2

private theorem aliceWireFn_inj {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    {i j : ℕ} (hi : i < nA + C.tA) (hj : j < nA + C.tA)
    (h : C.aliceWireFn i = C.aliceWireFn j) : i = j := by
  have hemb : C.aliceEmb ⟨i, by omega⟩ = C.aliceEmb ⟨j, by omega⟩ := Fin.ext h
  exact congrArg Fin.val (C.aliceEmb.injective hemb)

private theorem bobWireFn_inj {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    {i j : ℕ} (hi : i < nB + C.tB) (hj : j < nB + C.tB)
    (h : C.bobWireFn i = C.bobWireFn j) : i = j := by
  have hemb : C.bobEmb ⟨i, by omega⟩ = C.bobEmb ⟨j, by omega⟩ := Fin.ext h
  exact congrArg Fin.val (C.bobEmb.injective hemb)

private theorem outputWireList_nodup {nA nB m : ℕ} (C : LOCCCircuit nA nB m m) :
    (outputWireList C).Nodup := by
  rw [outputWireList, List.nodup_flatMap]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [List.mem_range] at hj
    have hne := aliceWireFn_ne_bobWireFn C (i := j) (j := j)
      (by have := C.houtA; omega) (by have := C.houtB; omega)
    simp [hne]
  · refine (List.nodup_range (n := m)).imp_of_mem fun {i j} hi hj hij x hx1 hx2 => ?_
    rw [List.mem_range] at hi hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
    have hiA : i < nA + C.tA := by have := C.houtA; omega
    have hjA : j < nA + C.tA := by have := C.houtA; omega
    have hiB : i < nB + C.tB := by have := C.houtB; omega
    have hjB : j < nB + C.tB := by have := C.houtB; omega
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hij (aliceWireFn_inj C hiA hjA h)
    · exact aliceWireFn_ne_bobWireFn C hiA hjB h
    · exact aliceWireFn_ne_bobWireFn C hjA hiB h.symm
    · exact hij (bobWireFn_inj C hiB hjB h)

private theorem outputWireList_lt {nA nB m : ℕ} (C : LOCCCircuit nA nB m m)
    {w : ℕ} (hw : w ∈ outputWireList C) : w < C.deferredWidth := by
  simp only [outputWireList, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  obtain ⟨j, hj, rfl | rfl⟩ := hw
  · exact aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)
  · exact bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)

private theorem outputWireList_length {nA nB m : ℕ} (C : LOCCCircuit nA nB m m) :
    (outputWireList C).length = 2 * m := by
  simp [outputWireList, List.length_flatMap, Nat.mul_comm]

private theorem bellUncomputeGates_length {nA nB m : ℕ} (C : LOCCCircuit nA nB m m) :
    (bellUncomputeGates C).length = 2 * m := by
  simp [bellUncomputeGates, bellPairGates, List.length_flatMap, Nat.mul_comm]

private theorem bellUncomputeGates_wellFormed {nA nB m : ℕ} (C : LOCCCircuit nA nB m m) :
    ∀ g ∈ bellUncomputeGates C, GateCode.WellFormed C.deferredWidth g := by
  intro g hg
  simp only [bellUncomputeGates, bellPairGates, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  obtain ⟨j, hj, rfl | rfl⟩ := hg
  · have ha : C.aliceWireFn j < C.deferredWidth :=
      aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)
    have hb : C.bobWireFn j < C.deferredWidth :=
      bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)
    have hne : C.bobWireFn j ≠ C.aliceWireFn j :=
      (aliceWireFn_ne_bobWireFn C (by have := C.houtA; omega) (by have := C.houtB; omega)).symm
    refine ⟨by simp, by simp [hne], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption
  · exact ⟨aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega), rfl⟩

/-- Matrix row for a single Bell-uncomputation pair `[(false, b, [a]), (true, a, [])]` when
`y a = false` and `y b = false`. -/
private theorem matrix_bellPair_of_zero {W : ℕ} {a b : Fin W} (hne : a ≠ b)
    (y x : Fin W → Bool) (hya : y a = false) (hyb : y b = false) :
    (Circuit.matrix (Circuit.ofCodes W (bellPairGates a b))).1 y x =
      if (∀ w : Fin W, w ≠ a → w ≠ b → y w = x w) ∧ x a = x b then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  have hwf_cnot : GateCode.WellFormed W (false, (b : ℕ), [(a : ℕ)]) := by
    refine ⟨by simp, by simp [Fin.ext_iff] at hne; simp [Ne.symm hne], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact b.2
    · exact a.2
  have hwf_h : GateCode.WellFormed W (true, (a : ℕ), []) := ⟨a.2, rfl⟩
  obtain ⟨pgC, hpgC⟩ := Option.isSome_iff_exists.mp
    ((GateCode.isSome_toPlacedGate?_iff (m := W)).mpr hwf_cnot)
  obtain ⟨pgH, hpgH⟩ := Option.isSome_iff_exists.mp
    ((GateCode.isSome_toPlacedGate?_iff (m := W)).mpr hwf_h)
  have hof : Circuit.ofCodes W (bellPairGates a b) = [pgC, pgH] := by
    simp [Circuit.ofCodes, bellPairGates, hpgC, hpgH]
  have hev_cnot : pgC.eval (ket x) = ket (Function.update x b (x b ^^ x a)) := by
    have h := GateCode.eval_toPlacedGate_ket hpgC b.2 x
    have hread : (List.ofFn x).getD (a : ℕ) false = x a := by
      simp [List.getD_eq_getElem?_getD]
    simpa only [List.all_cons, List.all_nil, Bool.and_true, hread, Fin.eta] using h
  have hev : (Circuit.ofCodes W (bellPairGates a b)).eval (ket x) =
      ∑ c : Bool, ((if (Function.update x b (x b ^^ x a)) a && c then -1 else 1) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update (Function.update x b (x b ^^ x a)) a c) := by
    rw [hof, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil, hev_cnot]
    have hh := GateCode.eval_toPlacedGate_hadamard_ket hpgH a.2 (Function.update x b (x b ^^ x a))
    simpa only [Fin.eta] using hh
  have hlhs : ((Circuit.ofCodes W (bellPairGates a b)).eval (ket x)).ofLp y =
      (Circuit.matrix (Circuit.ofCodes W (bellPairGates a b))).1 y x := by
    simp [Circuit.eval, mulVec, dotProduct]
  rw [← hlhs, hev, Fintype.sum_bool]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply, smul_eq_mul]
  have hne_t : y ≠ Function.update (Function.update x b (x b ^^ x a)) a true := fun heq => by
    have := congrFun heq a
    rw [hya, Function.update_self] at this
    exact Bool.false_ne_true this
  rw [ite_eq_right hne_t, mul_zero, zero_add]
  have hiff : y = Function.update (Function.update x b (x b ^^ x a)) a false ↔
      (∀ w : Fin W, w ≠ a → w ≠ b → y w = x w) ∧ x a = x b := by
    constructor
    · intro h
      refine ⟨fun w hwa hwb => ?_, ?_⟩
      · rw [h, Function.update_of_ne hwa, Function.update_of_ne hwb]
      · have hb := congrFun h b
        rw [hyb, Function.update_of_ne hne.symm, Function.update_self] at hb
        cases hxa : x a <;> cases hxb : x b <;> simp [hxa, hxb] at hb ⊢
    · rintro ⟨hag, hab⟩
      funext w
      by_cases hwa : w = a
      · subst hwa; rw [hya, Function.update_self]
      · by_cases hwb : w = b
        · subst hwb
          rw [hyb, Function.update_of_ne hwa, Function.update_self, hab, Bool.xor_self]
        · rw [Function.update_of_ne hwa, Function.update_of_ne hwb, hag w hwa hwb]
  by_cases hc : (∀ w : Fin W, w ≠ a → w ≠ b → y w = x w) ∧ x a = x b
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    simp
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, mul_zero]

/-- Matrix row of a list of pairwise-disjoint Bell-uncomputation pairs when every pair wire is
`false` in `y`. -/
private theorem matrix_bellPairs_of_zero {W : ℕ} (ps : List (Fin W × Fin W))
    (hnd : (ps.flatMap fun p => [p.1, p.2]).Nodup)
    (y x : Fin W → Bool) (hy : ∀ p ∈ ps, y p.1 = false ∧ y p.2 = false) :
    ((∀ w : Fin W, (∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) → y w = x w) ∧ (∀ p ∈ ps, x p.1 = x p.2) →
      (Circuit.matrix (Circuit.ofCodes W (ps.flatMap fun p => bellPairGates p.1 p.2))).1 y x =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ps.length) ∧
    (¬((∀ w : Fin W, (∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) → y w = x w) ∧
        (∀ p ∈ ps, x p.1 = x p.2)) →
      (Circuit.matrix (Circuit.ofCodes W (ps.flatMap fun p => bellPairGates p.1 p.2))).1 y x =
        0) := by
  classical
  have hmain : ∀ (ps : List (Fin W × Fin W)),
      (ps.flatMap fun p => [p.1, p.2]).Nodup →
      ∀ (y x : Fin W → Bool), (∀ p ∈ ps, y p.1 = false ∧ y p.2 = false) →
      (Circuit.matrix (Circuit.ofCodes W (ps.flatMap fun p => bellPairGates p.1 p.2))).1 y x =
        if (∀ w : Fin W, (∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) → y w = x w) ∧
            (∀ p ∈ ps, x p.1 = x p.2) then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ps.length
        else 0 := by
    intro ps hnd y x hy
    induction ps generalizing y x with
    | nil =>
      simp only [List.flatMap_nil, Circuit.ofCodes_nil, Circuit.matrix_nil, OneMemClass.coe_one,
        Matrix.one_apply, List.not_mem_nil, false_implies, forall_const, implies_true, and_true,
        List.length_nil, pow_zero]
      have hiff : y = x ↔ ∀ w : Fin W, y w = x w := ⟨fun h w => congrFun h w, fun h => funext h⟩
      by_cases h : y = x
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hnd
      obtain ⟨⟨hne_ab, ha_rest⟩, hb_rest, hnd_rest⟩ := hnd
      have ha_ne : ∀ q ∈ rest, a ≠ q.1 ∧ a ≠ q.2 := fun q hq => by
        have h := ha_rest q hq
        exact ⟨h.1, h.2.1⟩
      have hb_ne : ∀ q ∈ rest, b ≠ q.1 ∧ b ≠ q.2 := fun q hq => by
        have h := hb_rest q hq
        exact ⟨h.1, h.2.1⟩
      have hy_ab : y a = false ∧ y b = false := hy (a, b) (by simp)
      have hy_rest : ∀ q ∈ rest, y q.1 = false ∧ y q.2 = false :=
        fun q hq => hy q (List.mem_cons_of_mem _ hq)
      rw [List.flatMap_cons, Circuit.ofCodes_append, Circuit.matrix_append, MulMemClass.coe_mul,
        Matrix.mul_apply]
      simp_rw [ih hnd_rest y _ hy_rest]
      let z₀ : Fin W → Bool := fun w => if w = a ∨ w = b then false else x w
      have hz₀_a : z₀ a = false := by simp [z₀]
      have hz₀_b : z₀ b = false := by simp [z₀]
      have hzero_ne : ∀ z : Fin W → Bool, z ≠ z₀ →
          (if (∀ w : Fin W, (∀ q ∈ rest, w ≠ q.1 ∧ w ≠ q.2) → y w = z w) ∧
                (∀ q ∈ rest, z q.1 = z q.2) then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ rest.length else 0) *
            (Circuit.matrix (Circuit.ofCodes W (bellPairGates a b))).1 z x = 0 := by
        intro z hne
        by_cases hcond : (∀ w : Fin W, (∀ q ∈ rest, w ≠ q.1 ∧ w ≠ q.2) → y w = z w) ∧
            (∀ q ∈ rest, z q.1 = z q.2)
        · have hza : z a = false := by rw [← hcond.1 a ha_ne, hy_ab.1]
          have hzb : z b = false := by rw [← hcond.1 b hb_ne, hy_ab.2]
          rw [ite_eq_left hcond, matrix_bellPair_of_zero hne_ab z x hza hzb]
          by_cases hpair : (∀ w : Fin W, w ≠ a → w ≠ b → z w = x w) ∧ x a = x b
          · exfalso; apply hne; funext w
            dsimp only [z₀]
            by_cases hwa : w = a
            · subst hwa; simp [hza]
            · by_cases hwb : w = b
              · subst hwb; simp [hzb]
              · simp only [hwa, hwb, or_self, ↓reduceIte]; exact hpair.1 w hwa hwb
          · rw [ite_eq_right hpair, mul_zero]
        · rw [ite_eq_right hcond, zero_mul]
      rw [Finset.sum_eq_single z₀ (fun z _ hne => hzero_ne z hne)
        (fun hm => absurd (Finset.mem_univ _) hm)]
      rw [matrix_bellPair_of_zero hne_ab z₀ x hz₀_a hz₀_b]
      have hz₀_agree : ∀ w : Fin W, w ≠ a → w ≠ b → z₀ w = x w := fun w hwa hwb => by
        simp [z₀, hwa, hwb]
      have hcond_iff :
          ((∀ w : Fin W, (∀ q ∈ rest, w ≠ q.1 ∧ w ≠ q.2) → y w = z₀ w) ∧
              (∀ q ∈ rest, z₀ q.1 = z₀ q.2) ∧ x a = x b) ↔
            ((∀ w : Fin W, (∀ q ∈ (a, b) :: rest, w ≠ q.1 ∧ w ≠ q.2) → y w = x w) ∧
              (∀ q ∈ (a, b) :: rest, x q.1 = x q.2)) := by
        constructor
        · rintro ⟨h1, h2, hab⟩
          refine ⟨fun w hw => ?_, fun q hq => ?_⟩
          · have hwab := hw (a, b) (by simp)
            have hwrest : ∀ q ∈ rest, w ≠ q.1 ∧ w ≠ q.2 := fun q hq => hw q (by simp [hq])
            rw [h1 w hwrest, hz₀_agree w hwab.1 hwab.2]
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact hab
            · have h1q := ha_ne q hq
              have h2q := hb_ne q hq
              have hq1 := hz₀_agree q.1 h1q.1.symm h2q.1.symm
              have hq2 := hz₀_agree q.2 h1q.2.symm h2q.2.symm
              rw [← hq1, ← hq2]; exact h2 q hq
        · rintro ⟨h1, h2⟩
          refine ⟨fun w hw => ?_, fun q hq => ?_, h2 (a, b) (by simp)⟩
          · by_cases hwa : w = a
            · subst hwa; rw [hy_ab.1, hz₀_a]
            · by_cases hwb : w = b
              · subst hwb; rw [hy_ab.2, hz₀_b]
              · rw [hz₀_agree w hwa hwb]
                refine h1 w fun q hq => ?_
                rcases List.mem_cons.mp hq with rfl | hq
                · exact ⟨hwa, hwb⟩
                · exact hw q hq
          · have h1q := ha_ne q hq
            have h2q := hb_ne q hq
            rw [hz₀_agree q.1 h1q.1.symm h2q.1.symm, hz₀_agree q.2 h1q.2.symm h2q.2.symm]
            exact h2 q (List.mem_cons_of_mem _ hq)
      by_cases hfull : (∀ w : Fin W, (∀ q ∈ (a, b) :: rest, w ≠ q.1 ∧ w ≠ q.2) → y w = x w) ∧
          (∀ q ∈ (a, b) :: rest, x q.1 = x q.2)
      · obtain ⟨hc1, hc2, hcab⟩ := hcond_iff.mpr hfull
        rw [ite_eq_left ⟨hc1, hc2⟩, ite_eq_left ⟨hz₀_agree, hcab⟩, ite_eq_left hfull,
          List.length_cons, pow_succ]
      · rw [ite_eq_right hfull]
        by_cases h1 : (∀ w : Fin W, (∀ q ∈ rest, w ≠ q.1 ∧ w ≠ q.2) → y w = z₀ w) ∧
            (∀ q ∈ rest, z₀ q.1 = z₀ q.2)
        · have hnab : ¬(x a = x b) := fun hab => hfull (hcond_iff.mp ⟨h1.1, h1.2, hab⟩)
          rw [ite_eq_left h1, ite_eq_right (fun h => hnab h.2), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
  exact ⟨fun h => by rw [hmain ps hnd y x hy, ite_eq_left h],
    fun h => by rw [hmain ps hnd y x hy, ite_eq_right h]⟩

/-- Ancilla wire count for the classical all-zeros detector on a list `xs` of wires. -/
@[expose] def allZerosExtraAnc (xs : List ℕ) : ℕ :=
  if xs = [] then 1 else xs.length

/-- Classical Toffoli AND-chain computing the cumulative AND of wires `rest` starting from
accumulator wire `acc`. -/
@[expose] def andChainGates : ℕ → List ℕ → List GateCode
  | _, [] => []
  | acc, w :: rest => (false, acc + 1, [acc, w]) :: andChainGates (acc + 1) rest

/-- Classical gate list on `W₀ + allZerosExtraAnc xs` qubits writing `∀ w ∈ xs, x_w = false` into
ancilla wire `W₀ + allZerosExtraAnc xs - 1` (assuming all wires `≥ W₀` start in `|0⟩`). -/
@[expose] def allZerosDetectGates (W₀ : ℕ) : List ℕ → List GateCode
  | [] => [(false, W₀, [])]
  | x₀ :: rest =>
      (x₀ :: rest).map (fun w => (false, w, [])) ++
        [(false, W₀, [x₀])] ++
        andChainGates W₀ rest

private theorem andChainGates_length (acc : ℕ) (rest : List ℕ) :
    (andChainGates acc rest).length = rest.length := by
  induction rest generalizing acc with
  | nil => rfl
  | cons w ws ih => simp [andChainGates, ih]

private theorem allZerosDetectGates_length (W₀ : ℕ) (xs : List ℕ) :
    (allZerosDetectGates W₀ xs).length = if xs = [] then 1 else 2 * xs.length := by
  cases xs with
  | nil => rfl
  | cons x₀ rest =>
    simp [allZerosDetectGates, andChainGates_length]
    omega

private theorem andChainGates_isClassical {N : ℕ} (acc : ℕ) (rest : List ℕ)
    (hrest_lt : ∀ w ∈ rest, w < acc) (hbound : acc + rest.length < N) :
    GateCode.IsClassical N (andChainGates acc rest) := by
  induction rest generalizing acc with
  | nil => intro g hg; cases hg
  | cons w ws ih =>
    rw [andChainGates, GateCode.IsClassical.cons]
    refine ⟨⟨rfl, ?_⟩, ih (acc + 1) (fun u hu => by have := hrest_lt u (by simp [hu]); omega)
      (by simp at hbound; omega)⟩
    have hw : w < acc := hrest_lt w (by simp)
    refine ⟨by simp, by simp [show acc + 1 ≠ w by omega, show acc ≠ w by omega], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> (simp at hbound; omega)

private theorem allZerosExtraAnc_pos (xs : List ℕ) : 0 < allZerosExtraAnc xs := by
  cases xs with
  | nil => simp [allZerosExtraAnc]
  | cons _ _ => simp [allZerosExtraAnc]

private theorem allZerosDetectGates_isClassical {W₀ : ℕ} (xs : List ℕ)
    (hxs_lt : ∀ w ∈ xs, w < W₀) :
    GateCode.IsClassical (W₀ + allZerosExtraAnc xs) (allZerosDetectGates W₀ xs) := by
  cases xs with
  | nil =>
    simp only [allZerosDetectGates, allZerosExtraAnc, ↓reduceIte, GateCode.IsClassical.cons]
    refine ⟨⟨trivial, by simp, by simp, fun i hi => by
      simp only [List.mem_singleton] at hi; subst hi; omega⟩,
      fun g hg => by cases hg⟩
  | cons x₀ rest =>
    simp only [allZerosDetectGates, allZerosExtraAnc, reduceCtorEq, ↓reduceIte, List.length_cons]
    rw [GateCode.IsClassical.append, GateCode.IsClassical.append]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro g hg
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
      refine ⟨rfl, by simp, by simp, fun i hi => ?_⟩
      simp only [List.mem_singleton] at hi
      have hlt := hxs_lt w hw
      omega
    · rw [GateCode.IsClassical.cons]
      have hx₀ : x₀ < W₀ := hxs_lt x₀ (by simp)
      refine ⟨⟨rfl, by simp, by simp [show W₀ ≠ x₀ by omega], fun i hi => ?_⟩,
        fun g hg => by cases hg⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
    · exact andChainGates_isClassical W₀ rest (fun w hw => hxs_lt w (by simp [hw])) (by omega)

private theorem readBit_classicalRun_andChain {N : ℕ} (acc : ℕ) (rest : List ℕ)
    (hrest_lt : ∀ w ∈ rest, w < acc) (hbound : acc + rest.length < N)
    (x : Fin N → Bool) (hzero : ∀ j : ℕ, acc < j → j < N → readBit x j = false) :
    readBit (GateCode.classicalRun (andChainGates acc rest) x) (acc + rest.length) =
      (readBit x acc && rest.all (readBit x)) := by
  induction rest generalizing acc x with
  | nil => simp [andChainGates, GateCode.classicalRun_nil]
  | cons w ws ih =>
    rw [andChainGates, GateCode.classicalRun_cons]
    have hw : w < acc := hrest_lt w (by simp)
    have hstep_lt : acc + 1 + ws.length < N := by simp at hbound; omega
    let x' := GateCode.classicalStep (false, acc + 1, [acc, w]) x
    have hx'_acc1 : readBit x' (acc + 1) = (readBit x acc && readBit x w) := by
      dsimp only [x']
      rw [GateCode.readBit_classicalStep]
      have hz : readBit x (acc + 1) = false := hzero (acc + 1) (by omega) (by simp at hbound; omega)
      simp only [hz, GateCode.target_mk, GateCode.controls_mk, true_and,
        List.all_cons, List.all_nil, Bool.and_true, Bool.false_xor]
      have hlt : acc + 1 < N := by simp at hbound; omega
      simp [hlt]
    have hx'_below : ∀ u : ℕ, u < acc + 1 → readBit x' u = readBit x u := fun u hu => by
      dsimp only [x']
      rw [GateCode.readBit_classicalStep]
      have hne : u ≠ acc + 1 := by omega
      simp [hne]
    have hx'_zero : ∀ j : ℕ, acc + 1 < j → j < N → readBit x' j = false := fun j hj1 hjN => by
      dsimp only [x']
      rw [GateCode.readBit_classicalStep]
      have hne : j ≠ acc + 1 := by omega
      simp [hne, hzero j (by omega) hjN]
    have hws_lt : ∀ u ∈ ws, u < acc + 1 := fun u hu => by
      have := hrest_lt u (by simp [hu]); omega
    have hrec := ih (acc + 1) hws_lt hstep_lt x' hx'_zero
    have heq_idx : acc + 1 + ws.length = acc + (w :: ws).length := by simp; omega
    rw [heq_idx] at hrec
    rw [hrec, hx'_acc1]
    have hall : ws.all (readBit x') = ws.all (readBit x) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun h u hu => by rw [← hx'_below u (hws_lt u hu)]; exact h u hu,
        fun h u hu => by rw [hx'_below u (hws_lt u hu)]; exact h u hu⟩
    rw [hall, List.all_cons, Bool.and_assoc]

private theorem readBit_classicalRun_flipList {N : ℕ} (xs : List ℕ) (hnd : xs.Nodup)
    (hxs_lt : ∀ w ∈ xs, w < N) (x : Fin N → Bool) (p : ℕ) :
    readBit (GateCode.classicalRun (xs.map fun w => (false, w, [])) x) p =
      if p ∈ xs then !(readBit x p) else readBit x p := by
  induction xs generalizing x with
  | nil => simp [GateCode.classicalRun_nil]
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, GateCode.classicalRun_cons]
    rw [ih hnd.2 (fun u hu => hxs_lt u (by simp [hu]))]
    rw [GateCode.readBit_classicalStep]
    have hwN : w < N := hxs_lt w (by simp)
    by_cases hp : p = w
    · subst hp
      simp [hnd.1, hwN]
    · simp only [List.mem_cons, hp, false_or, GateCode.target_mk, GateCode.controls_mk,
        false_and, decide_false, Bool.false_and, Bool.xor_false]

/-- Exact output bit of `allZerosDetectGates W₀ xs` on any state whose ancillas `≥ W₀` are `0`. -/
private theorem readBit_classicalRun_allZerosDetect {W₀ N : ℕ} (xs : List ℕ)
    (hN : N = W₀ + allZerosExtraAnc xs) (hnd : xs.Nodup)
    (hxs_lt : ∀ w ∈ xs, w < W₀) (z : Fin N → Bool)
    (hz : ∀ w : Fin N, W₀ ≤ (w : ℕ) → z w = false) :
    readBit (GateCode.classicalRun (allZerosDetectGates W₀ xs) z)
        (W₀ + allZerosExtraAnc xs - 1) =
      xs.all (fun w => !(readBit z w)) := by
  cases xs with
  | nil =>
    simp only [allZerosExtraAnc, ↓reduceIte] at hN ⊢
    rw [allZerosDetectGates, Nat.add_sub_cancel, List.all_nil, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    have hlt : W₀ < N := by omega
    have hzw : readBit z W₀ = false := by
      rw [readBit_of_lt z hlt]; exact hz ⟨W₀, hlt⟩ le_rfl
    simp [hzw, hlt]
  | cons x₀ rest =>
    simp only [allZerosExtraAnc, reduceCtorEq, ↓reduceIte, List.length_cons] at hN ⊢
    rw [allZerosDetectGates, show W₀ + (rest.length + 1) - 1 = W₀ + rest.length by omega]
    rw [GateCode.classicalRun_append, GateCode.classicalRun_append]
    let z₁ := GateCode.classicalRun ((x₀ :: rest).map fun w => (false, w, [])) z
    let z₂ := GateCode.classicalRun [(false, W₀, [x₀])] z₁
    have hltN : ∀ w ∈ x₀ :: rest, w < N := fun w hw => by have := hxs_lt w hw; omega
    have hz₁_bit : ∀ p : ℕ, readBit z₁ p =
        if p ∈ x₀ :: rest then !(readBit z p) else readBit z p :=
      readBit_classicalRun_flipList (x₀ :: rest) hnd hltN z
    have hz₁_ge : ∀ j : ℕ, W₀ ≤ j → j < N → readBit z₁ j = false := by
      intro j hj1 hj2
      rw [hz₁_bit j]
      have hnot : j ∉ x₀ :: rest := fun hm => by have := hxs_lt j hm; omega
      rw [ite_eq_right hnot, readBit_of_lt z hj2]
      exact hz ⟨j, hj2⟩ hj1
    have hz₂_W0 : readBit z₂ W₀ = !(readBit z x₀) := by
      dsimp only [z₂]
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      have h0 := hz₁_ge W₀ le_rfl (by omega)
      simp only [h0, GateCode.target_mk, GateCode.controls_mk, true_and,
        List.all_cons, List.all_nil, Bool.and_true, Bool.false_xor]
      have hlt : W₀ < N := by omega
      simp [hlt, hz₁_bit x₀]
    have hz₂_lt : ∀ w : ℕ, w < W₀ → readBit z₂ w = readBit z₁ w := fun w hw => by
      dsimp only [z₂]
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      have hne : w ≠ W₀ := by omega
      simp [hne]
    have hz₂_gt : ∀ j : ℕ, W₀ < j → j < N → readBit z₂ j = false := by
      intro j hj1 hj2
      dsimp only [z₂]
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      have hne : j ≠ W₀ := by omega
      simp [hne, hz₁_ge j (by omega) hj2]
    have hchain := readBit_classicalRun_andChain W₀ rest
      (fun w hw => hxs_lt w (by simp [hw])) (by omega) z₂ hz₂_gt
    change readBit (GateCode.classicalRun (andChainGates W₀ rest) z₂) (W₀ + rest.length) = _
    rw [hchain, hz₂_W0, List.all_cons]
    congr 1
    have hall : ∀ u ∈ rest, readBit z₂ u = !(readBit z u) := fun u hu => by
      rw [hz₂_lt u (hxs_lt u (by simp [hu])), hz₁_bit u, ite_eq_left (by simp [hu])]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    exact ⟨fun h u hu => by rw [← hall u hu]; exact h u hu,
      fun h u hu => by rw [hall u hu]; exact h u hu⟩

/-- Appending a classical circuit `gs` transforms the wire-`t` measurement sum into the sum over
preimages with `(classicalRun gs x) ⟨t, ht⟩ = true`. -/
private theorem sum_diag_conj_classical {N t : ℕ} (ht : t < N) {gs : List GateCode}
    (hcl : GateCode.IsClassical N gs) (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    let P := (Circuit.matrix (Circuit.ofCodes N gs)).1
    ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool => y ⟨t, ht⟩ = true),
        ((P * M * Pᴴ) y y).re =
      ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool =>
          GateCode.classicalRun gs x ⟨t, ht⟩ = true), (M x x).re := by
  intro P
  have hP : ∀ y x : Fin N → Bool, P y x = if y = GateCode.classicalRun gs x then 1 else 0 := by
    intro y x
    have hev := Circuit.eval_ofCodes_ket hcl x
    have hentry := congrArg (fun v : Qubits N => v.ofLp y) hev
    have hlhs : ((Circuit.ofCodes N gs).eval (ket x)).ofLp y = P y x := by
      simp [P, Circuit.eval, mulVec, dotProduct]
    rw [hlhs, ket_apply] at hentry
    exact hentry
  have hiff : ∀ y x : Fin N → Bool,
      y = GateCode.classicalRun gs x ↔ x = GateCode.classicalUnrun gs y := fun y x => by
    constructor
    · intro h; rw [h, GateCode.classicalUnrun_classicalRun hcl]
    · intro h; rw [h, GateCode.classicalRun_classicalUnrun hcl]
  have hP' : ∀ y x : Fin N → Bool,
      P y x = if x = GateCode.classicalUnrun gs y then 1 else 0 := fun y x => by
    rw [hP y x]
    by_cases h : y = GateCode.classicalRun gs x
    · rw [ite_eq_left h, ite_eq_left ((hiff y x).mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt (hiff y x).mpr h)]
  have hdiag : ∀ y : Fin N → Bool,
      (P * M * Pᴴ) y y = M (GateCode.classicalUnrun gs y) (GateCode.classicalUnrun gs y) := by
    intro y
    rw [Matrix.mul_apply]
    have hPH : ∀ x : Fin N → Bool, Pᴴ x y = if x = GateCode.classicalUnrun gs y then 1 else 0 := by
      intro x
      rw [conjTranspose_apply, hP' y x]
      split_ifs <;> simp
    simp_rw [hPH]
    rw [Finset.sum_eq_single (GateCode.classicalUnrun gs y)]
    · simp only [↓reduceIte, mul_one, Matrix.mul_apply]
      simp_rw [hP' y]
      rw [Finset.sum_eq_single (GateCode.classicalUnrun gs y)]
      · simp
      · intro x _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hdiag]
  refine Finset.sum_nbij' (GateCode.classicalUnrun gs) (GateCode.classicalRun gs)
    (fun y hy => ?_) (fun x hx => ?_)
    (fun y _ => GateCode.classicalRun_classicalUnrun hcl y)
    (fun x _ => GateCode.classicalUnrun_classicalRun hcl x)
    (fun _ _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rwa [GateCode.classicalRun_classicalUnrun hcl]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx

/-- Explicit non-uniform QPT distinguisher implementing the deferred-measurement LOCC circuit
`Γ.circuits lam` followed by a Bell-basis projection onto `Φ^{⊗ d(λ)}`. -/
noncomputable def loccBellDistinguisher {n d : ℕ → ℕ}
    (hpoly_n : ∃ p : Polynomial ℕ, ∀ lam, n lam ≤ p.eval lam)
    (Γ : EfficientLOCCFamily n n d d) :
    NonUniformQPTDistinguisher (fun lam => n lam + n lam) where
  advQubits := fun _ => 0
  ancQubits := fun lam =>
    let C := Γ.circuits lam
    (C.deferredWidth - (n lam + n lam)) + allZerosExtraAnc (outputWireList C)
  advice := fun _ => 1
  advice_isDensity := fun _ => by
    refine ⟨Matrix.PosSemidef.one, ?_⟩
    simp [Matrix.trace_one]
  gates := fun lam =>
    let C := Γ.circuits lam
    let W₀ := C.deferredWidth
    let xs := outputWireList C
    let outW := W₀ + allZerosExtraAnc xs - 1
    C.deferredGates ++ bellUncomputeGates C ++ allZerosDetectGates W₀ xs ++ swapGates outW
  hwidth_pos := fun lam => by
    dsimp only
    have := allZerosExtraAnc_pos (outputWireList (Γ.circuits lam))
    omega
  wf := fun lam g hg => by
    let C := Γ.circuits lam
    let W₀ := C.deferredWidth
    let xs := outputWireList C
    let ext := allZerosExtraAnc xs
    have hW_ge : n lam + n lam ≤ W₀ := by dsimp only [W₀]; rw [LOCCCircuit.deferredWidth_eq]; omega
    have hext_pos : 0 < ext := allZerosExtraAnc_pos xs
    have hN_eq : n lam + n lam + 0 + ((W₀ - (n lam + n lam)) + ext) = W₀ + ext := by omega
    rw [hN_eq]
    have hmono : ∀ g', GateCode.WellFormed W₀ g' → GateCode.WellFormed (W₀ + ext) g' := by
      intro g' hg'
      rcases g' with ⟨h, t, cs⟩
      cases h with
      | true => exact ⟨by have := hg'.1; omega, hg'.2⟩
      | false => exact ⟨hg'.1, hg'.2.1, fun i hi => by have := hg'.2.2 i hi; omega⟩
    simp only [List.mem_append] at hg
    rcases hg with ((hdef | hbell) | hdet) | hsw
    · exact hmono g (C.deferredGates_wellFormed g hdef)
    · exact hmono g (bellUncomputeGates_wellFormed C g hbell)
    · exact (allZerosDetectGates_isClassical xs (fun w hw => outputWireList_lt C hw) g hdet).2
    · have hout_lt : W₀ + allZerosExtraAnc xs - 1 < W₀ + ext := by
        dsimp only [ext]; omega
      exact swapGates_wellFormed (by omega) hout_lt g hsw
  poly_size := by
    obtain ⟨pN, hpN⟩ := hpoly_n
    obtain ⟨pG, hpG⟩ := Γ.poly_gateCount
    refine ⟨Polynomial.C 14 * pG + Polynomial.C 10 * pN + Polynomial.C 10, fun lam => ?_⟩
    have hW_le : (Γ.circuits lam).deferredWidth ≤ n lam + n lam + 2 * (Γ.circuits lam).gateCount :=
      (Γ.circuits lam).deferredWidth_le
    have hdef_le : (Γ.circuits lam).deferredGates.length ≤ (Γ.circuits lam).gateCount :=
      (Γ.circuits lam).deferredGates_length_le
    have hd_le : d lam ≤ n lam + (Γ.circuits lam).gateCount := by
      have h1 := (Γ.circuits lam).houtA
      rw [LOCCCircuit.gateCount_eq]
      omega
    have hext_le : allZerosExtraAnc (outputWireList (Γ.circuits lam)) ≤ 2 * d lam + 1 := by
      dsimp only [allZerosExtraAnc]
      rw [outputWireList_length]
      split_ifs <;> omega
    have hdet_le : (allZerosDetectGates (Γ.circuits lam).deferredWidth
        (outputWireList (Γ.circuits lam))).length ≤ 4 * d lam + 1 := by
      rw [allZerosDetectGates_length, outputWireList_length]
      split_ifs <;> omega
    have hsw_le : (swapGates ((Γ.circuits lam).deferredWidth +
        allZerosExtraAnc (outputWireList (Γ.circuits lam)) - 1)).length ≤ 3 :=
      swapGates_length_le _
    simp only [List.length_append, bellUncomputeGates_length, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    have h1 := hpN lam
    have h2 := hpG lam
    omega

/-- Matrix entry of `bellUncomputeGates C` from `((a, b), tr')` to `((0, 0), tr)` on
`C.deferredWidth` qubits. -/
private theorem matrix_bellUncompute_eval {nA nB m : ℕ} (C : LOCCCircuit nA nB m m)
    (tr tr' : C.TrashState) (a b : Fin m → Bool) :
    (Circuit.matrix (Circuit.ofCodes C.deferredWidth (bellUncomputeGates C))).1
        (C.deferredOutputEquiv.symm (((fun _ => false), (fun _ => false)), tr))
        (C.deferredOutputEquiv.symm ((a, b), tr')) =
      if tr' = tr ∧ a = b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m else 0 := by
  let ps : List (Fin C.deferredWidth × Fin C.deferredWidth) :=
    (List.finRange m).map fun (j : Fin m) =>
      (⟨C.aliceWireFn j.1, aliceWireFn_lt_deferredWidth C (by have := C.houtA; have := j.2; omega)⟩,
       ⟨C.bobWireFn j.1, bobWireFn_lt_deferredWidth C (by have := C.houtB; have := j.2; omega)⟩)
  have hmap_fr : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) (fun i h1 h2 => by simp)
  have hps_len : ps.length = m := by simp [ps]
  have hps_gates : ps.flatMap (fun p => bellPairGates p.1 p.2) = bellUncomputeGates C := by
    rw [bellUncomputeGates, ← hmap_fr, List.flatMap_map]
    simp only [List.flatMap_map]
  have hps_nodup : (ps.flatMap fun p => [p.1, p.2]).Nodup := by
    refine List.Nodup.of_map Fin.val ?_
    have hmap : (ps.flatMap fun p => [p.1, p.2]).map Fin.val = outputWireList C := by
      rw [outputWireList, ← hmap_fr, List.flatMap_map]
      simp only [List.map_flatMap, List.flatMap_map, List.map_cons, List.map_nil]
    rw [hmap]
    exact outputWireList_nodup C
  let y := C.deferredOutputEquiv.symm (((fun _ => false), (fun _ => false)), tr)
  let x := C.deferredOutputEquiv.symm ((a, b), tr')
  have hrt_y := C.deferredOutputEquiv.apply_symm_apply (((fun _ => false), (fun _ => false)), tr)
  have hrt_x := C.deferredOutputEquiv.apply_symm_apply ((a, b), tr')
  have hy_out : ∀ j : Fin m,
      y ⟨C.aliceWireFn j.1, aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)⟩ = false ∧
      y ⟨C.bobWireFn j.1, bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)⟩ = false := by
    intro j
    exact ⟨congrFun (congrArg (fun q => q.1.1) hrt_y) j,
      congrFun (congrArg (fun q => q.1.2) hrt_y) j⟩
  have hxA : ∀ j : Fin m,
      x ⟨C.aliceWireFn j.1, aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)⟩ = a j :=
    fun j => congrFun (congrArg (fun q => q.1.1) hrt_x) j
  have hxB : ∀ j : Fin m,
      x ⟨C.bobWireFn j.1, bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)⟩ = b j :=
    fun j => congrFun (congrArg (fun q => q.1.2) hrt_x) j
  have hy_ps : ∀ p ∈ ps, y p.1 = false ∧ y p.2 = false := by
    intro p hp
    simp only [ps, List.mem_map] at hp
    obtain ⟨j, _, rfl⟩ := hp
    exact hy_out j
  have hmat := matrix_bellPairs_of_zero ps hps_nodup y x hy_ps
  rw [hps_gates, hps_len] at hmat
  change (Circuit.matrix (Circuit.ofCodes C.deferredWidth (bellUncomputeGates C))).1 y x = _
  have hiff :
      ((∀ w : Fin C.deferredWidth, (∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) → y w = x w) ∧
        (∀ p ∈ ps, x p.1 = x p.2)) ↔ (tr' = tr ∧ a = b) := by
    constructor
    · rintro ⟨hag, heq⟩
      have hab : a = b := funext fun j => by
        have hp : (⟨C.aliceWireFn j.1,
              aliceWireFn_lt_deferredWidth C (by have := C.houtA; have := j.2; omega)⟩,
            ⟨C.bobWireFn j.1,
              bobWireFn_lt_deferredWidth C (by have := C.houtB; have := j.2; omega)⟩) ∈ ps := by
          simp only [ps, List.mem_map]
          exact ⟨j, List.mem_finRange j, rfl⟩
        have h := heq _ hp
        rwa [hxA j, hxB j] at h
      have htr : tr' = tr := by
        have htr_y : (C.deferredOutputEquiv y).2 = tr := congrArg Prod.snd hrt_y
        have htr_x : (C.deferredOutputEquiv x).2 = tr' := congrArg Prod.snd hrt_x
        rw [← htr_x, ← htr_y]
        have hnot_ps : ∀ w : Fin C.deferredWidth,
            (∀ j : Fin m, (w : ℕ) ≠ C.aliceWireFn j.1 ∧ (w : ℕ) ≠ C.bobWireFn j.1) →
            x w = y w := by
          intro w hw
          symm
          refine hag w fun p hp => ?_
          simp only [ps, List.mem_map] at hp
          obtain ⟨j, _, rfl⟩ := hp
          exact ⟨fun h => (hw j).1 (congrArg Fin.val h), fun h => (hw j).2 (congrArg Fin.val h)⟩
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_)
          (Prod.ext (funext fun c => ?_) (funext fun r => Prod.ext (funext fun c => ?_)
            (funext fun c => ?_))))
        · refine hnot_ps _ fun k => ⟨fun h => ?_, fun h => ?_⟩
          · have := aliceWireFn_inj C (i := m + i.1) (j := k.1)
              (by have := C.houtA; have := i.2; omega)
              (by have := C.houtA; have := k.2; omega) h
            have := k.2; omega
          · exact aliceWireFn_ne_bobWireFn C (i := m + i.1) (j := k.1)
              (by have := C.houtA; have := i.2; omega)
              (by have := C.houtB; have := k.2; omega) h
        · refine hnot_ps _ fun k => ⟨fun h => ?_, fun h => ?_⟩
          · exact aliceWireFn_ne_bobWireFn C (i := k.1) (j := m + j.1)
              (by have := C.houtA; have := k.2; omega)
              (by have := C.houtB; have := j.2; omega) h.symm
          · have := bobWireFn_inj C (i := m + j.1) (j := k.1)
              (by have := C.houtB; have := j.2; omega)
              (by have := C.houtB; have := k.2; omega) h
            have := k.2; omega
        · refine hnot_ps _ fun k => ⟨?_, ?_⟩
          · rw [LOCCCircuit.aliceWireFn_eq]; dsimp only
            have := C.houtA; have := k.2; split_ifs <;> omega
          · rw [LOCCCircuit.bobWireFn_eq]; dsimp only
            have := C.houtB; have := k.2; split_ifs <;> omega
        · refine hnot_ps _ fun k => ⟨?_, ?_⟩
          · rw [LOCCCircuit.aliceWireFn_eq]; dsimp only
            have := C.houtA; have := k.2; split_ifs <;> omega
          · rw [LOCCCircuit.bobWireFn_eq]; dsimp only
            have := C.houtB; have := k.2; split_ifs <;> omega
        · refine hnot_ps _ fun k => ⟨?_, ?_⟩
          · rw [LOCCCircuit.aliceWireFn_eq]; dsimp only
            have := C.houtA; have := k.2; split_ifs <;> omega
          · rw [LOCCCircuit.bobWireFn_eq]; dsimp only
            have := C.houtB; have := k.2; split_ifs <;> omega
      exact ⟨htr, hab⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun w hw => ?_, fun p hp => ?_⟩
      · have hw_out : ∀ j : Fin m,
            (w : ℕ) ≠ C.aliceWireFn j.1 ∧ (w : ℕ) ≠ C.bobWireFn j.1 := by
          intro j
          have hp : (⟨C.aliceWireFn j.1,
                aliceWireFn_lt_deferredWidth C (by have := C.houtA; have := j.2; omega)⟩,
              ⟨C.bobWireFn j.1,
                bobWireFn_lt_deferredWidth C (by have := C.houtB; have := j.2; omega)⟩) ∈ ps := by
            simp only [ps, List.mem_map]
            exact ⟨j, List.mem_finRange j, rfl⟩
          have h := hw _ hp
          exact ⟨fun h1 => h.1 (Fin.ext h1), fun h2 => h.2 (Fin.ext h2)⟩
        exact C.deferredOutputEquiv_symm_eq_of_ne_output _ _ _ _ tr' w
          (fun j => (hw_out j).1) (fun j => (hw_out j).2)
      · simp only [ps, List.mem_map] at hp
        obtain ⟨j, _, rfl⟩ := hp
        rw [hxA j, hxB j]
  by_cases hc : tr' = tr ∧ a = b
  · rw [ite_eq_left hc]; exact hmat.1 (hiff.mpr hc)
  · rw [ite_eq_right hc]; exact hmat.2 (mt hiff.mp hc)

/-- On `C.deferredWidth` qubits, running `C.deferredGates ++ bellUncomputeGates C` on
`C.padInputState ρ` and summing the diagonal entries where all `2 m` output qubits are `false`
yields `fidelity (C.apply ρ) (eprState m)`. -/
private theorem sum_bellUncompute_eq_fidelity {nA nB m : ℕ} (C : LOCCCircuit nA nB m m)
    {ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool)) ((Fin nA → Bool) × (Fin nB → Bool)) ℂ}
    (hρ : IsDensityMatrix ρ) :
    let UQ : Matrix (Fin C.deferredWidth → Bool) (Fin C.deferredWidth → Bool) ℂ :=
      (Circuit.matrix (Circuit.ofCodes C.deferredWidth
        (C.deferredGates ++ bellUncomputeGates C))).1
    ∑ y ∈ Finset.univ.filter (fun y : Fin C.deferredWidth → Bool =>
        ∀ j : Fin m,
          y ⟨C.aliceWireFn j, aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)⟩ =
            false ∧
          y ⟨C.bobWireFn j, bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)⟩ = false),
      ((UQ * C.padInputState ρ * UQᴴ) y y).re =
      fidelity (C.apply ρ) (eprState m) := by
  intro UQ
  let U₀ : Matrix (Fin C.deferredWidth → Bool) (Fin C.deferredWidth → Bool) ℂ :=
    (Circuit.matrix (Circuit.ofCodes C.deferredWidth C.deferredGates)).1
  let UB : Matrix (Fin C.deferredWidth → Bool) (Fin C.deferredWidth → Bool) ℂ :=
    (Circuit.matrix (Circuit.ofCodes C.deferredWidth (bellUncomputeGates C))).1
  let σ : Matrix (Fin C.deferredWidth → Bool) (Fin C.deferredWidth → Bool) ℂ :=
    U₀ * C.padInputState ρ * U₀ᴴ
  have hUQ_split : UQ * C.padInputState ρ * UQᴴ = UB * σ * UBᴴ := by
    have hsplit : UQ = UB * U₀ := by
      dsimp only [UQ, UB, U₀]
      rw [Circuit.ofCodes_append, Circuit.matrix_append, MulMemClass.coe_mul]
    rw [hsplit, conjTranspose_mul]
    simp only [σ, Matrix.mul_assoc]
  rw [hUQ_split]
  let y₀ : C.TrashState → (Fin C.deferredWidth → Bool) :=
    fun tr => C.deferredOutputEquiv.symm (((fun _ => false), (fun _ => false)), tr)
  have hy₀_out : ∀ tr (j : Fin m),
      y₀ tr ⟨C.aliceWireFn j, aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)⟩ =
        false ∧
      y₀ tr ⟨C.bobWireFn j, bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)⟩ = false := by
    intro tr j
    have hrt := C.deferredOutputEquiv.apply_symm_apply (((fun _ => false), (fun _ => false)), tr)
    exact ⟨congrFun (congrArg (fun q => q.1.1) hrt) j,
      congrFun (congrArg (fun q => q.1.2) hrt) j⟩
  have hsum_tr :
      ∑ y ∈ Finset.univ.filter (fun y : Fin C.deferredWidth → Bool =>
          ∀ j : Fin m,
            y ⟨C.aliceWireFn j, aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)⟩ =
              false ∧
            y ⟨C.bobWireFn j, bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)⟩ = false),
        ((UB * σ * UBᴴ) y y).re =
      ∑ tr : C.TrashState, ((UB * σ * UBᴴ) (y₀ tr) (y₀ tr)).re := by
    symm
    refine Finset.sum_nbij' y₀ (fun y => (C.deferredOutputEquiv y).2)
      (fun tr _ => ?_) (fun _ _ => Finset.mem_univ _)
      (fun tr _ => by simp [y₀]) (fun y hy => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy₀_out tr
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h1 : (C.deferredOutputEquiv y).1 = ((fun _ => false), (fun _ => false)) := by
        ext j
        · exact (hy j).1
        · exact (hy j).2
      dsimp only [y₀]
      rw [← h1, Prod.mk.eta, C.deferredOutputEquiv.symm_apply_apply]
  rw [hsum_tr]
  have hUB_eval : ∀ (tr tr' : C.TrashState) (a b : Fin m → Bool),
      UB (y₀ tr) (C.deferredOutputEquiv.symm ((a, b), tr')) =
        if tr' = tr ∧ a = b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m else 0 :=
    matrix_bellUncompute_eval C
  have hsq2_pow : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) *
      star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) = ((2 : ℝ) ^ m : ℂ)⁻¹ := by
    rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← mul_pow, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt (by norm_num), Complex.ofReal_inv, inv_pow]
  have hterm_tr : ∀ tr : C.TrashState,
      (UB * σ * UBᴴ) (y₀ tr) (y₀ tr) =
        (((2 : ℝ) ^ m : ℂ)⁻¹) *
          ∑ a₁ : Fin m → Bool, ∑ a₂ : Fin m → Bool,
            σ (C.deferredOutputEquiv.symm ((a₁, a₁), tr))
              (C.deferredOutputEquiv.symm ((a₂, a₂), tr)) := by
    intro tr
    simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [Fintype.sum_equiv C.deferredOutputEquiv
      (fun x₂ => (∑ x₁, UB (y₀ tr) x₁ * σ x₁ x₂) * star (UB (y₀ tr) x₂))
      (fun p₂ => (∑ x₁, UB (y₀ tr) x₁ * σ x₁ (C.deferredOutputEquiv.symm p₂)) *
        star (UB (y₀ tr) (C.deferredOutputEquiv.symm p₂)))
      (fun x₂ => by rw [C.deferredOutputEquiv.symm_apply_apply]),
      Fintype.sum_prod_type]
    have hinner : ∀ p₂ : (Fin m → Bool) × (Fin m → Bool),
        ∑ tr₂ : C.TrashState,
          (∑ x₁ : Fin C.deferredWidth → Bool,
              UB (y₀ tr) x₁ * σ x₁ (C.deferredOutputEquiv.symm (p₂, tr₂))) *
            star (UB (y₀ tr) (C.deferredOutputEquiv.symm (p₂, tr₂))) =
        if p₂.1 = p₂.2 then
          (((2 : ℝ) ^ m : ℂ)⁻¹) *
            ∑ a₁ : Fin m → Bool,
              σ (C.deferredOutputEquiv.symm ((a₁, a₁), tr))
                (C.deferredOutputEquiv.symm ((p₂.1, p₂.1), tr))
        else 0 := by
      intro ⟨a₂, b₂⟩
      rw [Finset.sum_eq_single tr]
      · rw [hUB_eval tr tr a₂ b₂]
        by_cases hab₂ : a₂ = b₂
        · subst hab₂
          rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
          rw [Fintype.sum_equiv C.deferredOutputEquiv
            (fun x₁ => UB (y₀ tr) x₁ * σ x₁ (C.deferredOutputEquiv.symm ((a₂, a₂), tr)))
            (fun p₁ => UB (y₀ tr) (C.deferredOutputEquiv.symm p₁) *
              σ (C.deferredOutputEquiv.symm p₁) (C.deferredOutputEquiv.symm ((a₂, a₂), tr)))
            (fun x₁ => by rw [C.deferredOutputEquiv.symm_apply_apply]),
            Fintype.sum_prod_type]
          have hleft : ∀ p₁ : (Fin m → Bool) × (Fin m → Bool),
              ∑ tr₁ : C.TrashState,
                UB (y₀ tr) (C.deferredOutputEquiv.symm (p₁, tr₁)) *
                  σ (C.deferredOutputEquiv.symm (p₁, tr₁))
                    (C.deferredOutputEquiv.symm ((a₂, a₂), tr)) =
              if p₁.1 = p₁.2 then
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
                  σ (C.deferredOutputEquiv.symm ((p₁.1, p₁.1), tr))
                    (C.deferredOutputEquiv.symm ((a₂, a₂), tr))
              else 0 := by
            intro ⟨a₁, b₁⟩
            rw [Finset.sum_eq_single tr]
            · rw [hUB_eval tr tr a₁ b₁]
              by_cases hab₁ : a₁ = b₁
              · subst hab₁; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
              · rw [ite_eq_right (fun h => hab₁ h.2), ite_eq_right hab₁, zero_mul]
            · intro tr₁ _ hne
              rw [hUB_eval tr tr₁ a₁ b₁, ite_eq_right (fun h => hne h.1),
                zero_mul]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hleft, Fintype.sum_prod_type]
          have hdiag1 : ∀ a₁ : Fin m → Bool,
              ∑ b₁ : Fin m → Bool,
                (if a₁ = b₁ then
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
                    σ (C.deferredOutputEquiv.symm ((a₁, a₁), tr))
                      (C.deferredOutputEquiv.symm ((a₂, a₂), tr))
                else 0) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
                σ (C.deferredOutputEquiv.symm ((a₁, a₁), tr))
                  (C.deferredOutputEquiv.symm ((a₂, a₂), tr)) := fun a₁ => by
            rw [Finset.sum_eq_single a₁]
            · rw [ite_eq_left rfl]
            · intro b₁ _ hne; rw [ite_eq_right (Ne.symm hne)]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hdiag1, ← Finset.mul_sum]
          calc
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
                ∑ a₁, σ (C.deferredOutputEquiv.symm ((a₁, a₁), tr))
                  (C.deferredOutputEquiv.symm ((a₂, a₂), tr))) *
              star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m)
              = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m * star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m)) *
                  ∑ a₁, σ (C.deferredOutputEquiv.symm ((a₁, a₁), tr))
                    (C.deferredOutputEquiv.symm ((a₂, a₂), tr)) := by ring
            _ = _ := by rw [hsq2_pow]
        · rw [ite_eq_right (fun h => hab₂ h.2), ite_eq_right hab₂, star_zero, mul_zero]
      · intro tr₂ _ hne
        rw [hUB_eval tr tr₂ a₂ b₂, ite_eq_right (fun h => hne h.1),
          star_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner, Fintype.sum_prod_type]
    have hdiag2 : ∀ a₂ : Fin m → Bool,
        ∑ b₂ : Fin m → Bool,
          (if a₂ = b₂ then
            (((2 : ℝ) ^ m : ℂ)⁻¹) *
              ∑ a₁ : Fin m → Bool,
                σ (C.deferredOutputEquiv.symm ((a₁, a₁), tr))
                  (C.deferredOutputEquiv.symm ((a₂, a₂), tr))
          else 0) =
        (((2 : ℝ) ^ m : ℂ)⁻¹) *
          ∑ a₁ : Fin m → Bool,
            σ (C.deferredOutputEquiv.symm ((a₁, a₁), tr))
              (C.deferredOutputEquiv.symm ((a₂, a₂), tr)) := fun a₂ => by
      rw [Finset.sum_eq_single a₂]
      · rw [ite_eq_left rfl]
      · intro b₂ _ hne; rw [ite_eq_right (Ne.symm hne)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hdiag2, ← Finset.mul_sum]
    exact congrArg ((((2 : ℝ) ^ m : ℂ)⁻¹) * ·) Finset.sum_comm
  simp_rw [hterm_tr, ← Complex.re_sum, ← Finset.mul_sum]
  have hpt := C.deferred_partialTrace_eq_apply ρ
  have hsum_apply :
      ∑ tr : C.TrashState, ∑ a₁ : Fin m → Bool, ∑ a₂ : Fin m → Bool,
        σ (C.deferredOutputEquiv.symm ((a₁, a₁), tr))
          (C.deferredOutputEquiv.symm ((a₂, a₂), tr)) =
      ∑ a₁ : Fin m → Bool, ∑ a₂ : Fin m → Bool,
        C.apply ρ (a₁, a₁) (a₂, a₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    have hent := congrFun (congrFun hpt (a₁, a₁)) (a₂, a₂)
    rw [Cslib.Quantum.partialTraceRight_apply] at hent
    exact hent
  rw [hsum_apply]
  have hdens_apply : IsDensityMatrix (C.apply ρ) := by
    rw [LOCCCircuit.apply_eq_toLOCCMap]
    exact C.toLOCCMap.isDensityMatrix_apply hρ
  rw [eprState_eq, fidelity_pureState_right hdens_apply.posSemidef norm_maxEntangled]
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply, maxEntangled_apply,
    Fintype.sum_prod_type]
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
  have hsq_card : (((Real.sqrt (Fintype.card (Fin m → Bool)))⁻¹ : ℝ) : ℂ) *
      star (((Real.sqrt (Fintype.card (Fin m → Bool)))⁻¹ : ℝ) : ℂ) = ((2 : ℝ) ^ m : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, hcard, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
    push_cast; rfl
  have hinner_tr : ∀ a₁ b₁ : Fin m → Bool,
      ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
        C.apply ρ (a₁, b₁) (a₂, b₂) *
          ((if a₂ = b₂ then (((Real.sqrt (Fintype.card (Fin m → Bool)))⁻¹ : ℝ) : ℂ) else 0) *
            star (if a₁ = b₁ then
              (((Real.sqrt (Fintype.card (Fin m → Bool)))⁻¹ : ℝ) : ℂ) else 0)) =
      if a₁ = b₁ then
        (((2 : ℝ) ^ m : ℂ)⁻¹) * ∑ a₂ : Fin m → Bool, C.apply ρ (a₁, a₁) (a₂, a₂)
      else 0 := by
    intro a₁ b₁
    by_cases h1 : a₁ = b₁
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single a₂]
      · rw [ite_eq_left rfl, hsq_card, mul_comm]
      · intro b₂ _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right h1, ite_eq_right h1, star_zero]
      simp
  simp_rw [hinner_tr]
  have houter : ∀ a₁ : Fin m → Bool,
      ∑ b₁ : Fin m → Bool,
        (if a₁ = b₁ then
          (((2 : ℝ) ^ m : ℂ)⁻¹) * ∑ a₂ : Fin m → Bool, C.apply ρ (a₁, a₁) (a₂, a₂)
        else 0) =
      (((2 : ℝ) ^ m : ℂ)⁻¹) * ∑ a₂ : Fin m → Bool, C.apply ρ (a₁, a₁) (a₂, a₂) := fun a₁ => by
    rw [Finset.sum_eq_single a₁]
    · rw [ite_eq_left rfl]
    · intro b₁ _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [houter, ← Finset.mul_sum]

/-- **Exact acceptance probability of `loccBellDistinguisher`**: on input `flattenBipartite n n ρ`
for any bipartite density matrix `ρ`, `loccBellDistinguisher` accepts with probability equal to the
fidelity `F((Γ.circuits λ).apply ρ, Φ^{⊗ d(λ)})`. -/
theorem loccBellDistinguisher_acceptProb {n d : ℕ → ℕ}
    (hpoly_n : ∃ p : Polynomial ℕ, ∀ lam, n lam ≤ p.eval lam)
    (Γ : EfficientLOCCFamily n n d d) (lam : ℕ)
    {ρ : Matrix ((Fin (n lam) → Bool) × (Fin (n lam) → Bool))
      ((Fin (n lam) → Bool) × (Fin (n lam) → Bool)) ℂ}
    (hρ : IsDensityMatrix ρ) :
    (loccBellDistinguisher hpoly_n Γ).acceptProb lam (flattenBipartite (n lam) (n lam) ρ) =
      fidelity ((Γ.circuits lam).apply ρ) (eprState (d lam)) := by
  let D := loccBellDistinguisher hpoly_n Γ
  let C := Γ.circuits lam
  let W₀ := C.deferredWidth
  let xs := outputWireList C
  let ext := allZerosExtraAnc xs
  let N := W₀ + ext
  let outW := W₀ + ext - 1
  have hW_ge : n lam + n lam ≤ W₀ := by dsimp only [W₀]; rw [LOCCCircuit.deferredWidth_eq]; omega
  have hext_pos : 0 < ext := allZerosExtraAnc_pos xs
  have hN_pos : 0 < N := by omega
  have hout_lt : outW < N := by omega
  have hwidth_eq : D.width lam = N := by
    change n lam + n lam + 0 + ((W₀ - (n lam + n lam)) + ext) = W₀ + ext
    omega
  let eW : (Fin (D.width lam) → Bool) ≃ (Fin N → Bool) :=
    Equiv.arrowCongr (finCongr hwidth_eq) (Equiv.refl Bool)
  let gsQ : List GateCode := C.deferredGates ++ bellUncomputeGates C
  let gsDet : List GateCode := allZerosDetectGates W₀ xs
  let gsAll : List GateCode := gsQ ++ gsDet ++ swapGates outW
  let UQ_W0 : Matrix (Fin W₀ → Bool) (Fin W₀ → Bool) ℂ :=
    (Circuit.matrix (Circuit.ofCodes W₀ gsQ)).1
  let UQ_N : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    (Circuit.matrix (Circuit.ofCodes N gsQ)).1
  let PDet : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    (Circuit.matrix (Circuit.ofCodes N gsDet)).1
  let ρIn_N : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    Matrix.reindex eW eW (D.fullInputState lam (flattenBipartite (n lam) (n lam) ρ))
  have hacc_N : D.acceptProb lam (flattenBipartite (n lam) (n lam) ρ) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool => y ⟨outW, hout_lt⟩ = true),
        ((PDet * (UQ_N * ρIn_N * UQ_Nᴴ) * PDetᴴ) y y).re := by
    rw [NonUniformQPTDistinguisher.acceptProb_eq]
    have hreidx_sum :
        let U := (Circuit.matrix (Circuit.ofCodes (D.width lam) gsAll)).1
        let U' := (Circuit.matrix (Circuit.ofCodes N gsAll)).1
        ∑ y ∈ Finset.univ.filter (fun y : Fin (D.width lam) → Bool =>
            y ⟨0, D.hwidth_pos lam⟩ = true),
          ((U * D.fullInputState lam (flattenBipartite (n lam) (n lam) ρ) * Uᴴ) y y).re =
        ∑ y ∈ Finset.univ.filter (fun y : Fin N → Bool => y ⟨0, hN_pos⟩ = true),
          ((U' * ρIn_N * U'ᴴ) y y).re := by
      intro U U'
      refine Finset.sum_nbij' (fun y => eW y) (fun y => eW.symm y)
        (fun y hy => ?_) (fun y hy => ?_)
        (fun y _ => eW.symm_apply_apply y) (fun y _ => eW.apply_symm_apply y)
        (fun y _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
      · congr 1
        have hU_eq : ∀ a b : Fin (D.width lam) → Bool, U' (eW a) (eW b) = U a b := by
          intro a b; exact ofCodes_matrix_finCongr hwidth_eq gsAll a b
        have hρ_eq : ∀ a b : Fin (D.width lam) → Bool,
            ρIn_N (eW a) (eW b) = D.fullInputState lam (flattenBipartite (n lam) (n lam) ρ) a b :=
          fun a b => by simp [ρIn_N, Matrix.reindex_apply, Matrix.submatrix_apply]
        simp only [Matrix.mul_apply, conjTranspose_apply]
        refine Fintype.sum_equiv eW
          (fun b => (∑ a, U y a * D.fullInputState lam (flattenBipartite (n lam) (n lam) ρ) a b) *
            star (U y b))
          (fun b' => (∑ a', U' (eW y) a' * ρIn_N a' b') * star (U' (eW y) b'))
          (fun b => ?_)
        rw [← hU_eq y b]
        congr 1
        exact Fintype.sum_equiv eW
          (fun a => U y a * D.fullInputState lam (flattenBipartite (n lam) (n lam) ρ) a b)
          (fun a' => U' (eW y) a' * ρIn_N a' (eW b))
          (fun a => by rw [← hU_eq y a, ← hρ_eq a b])
    refine hreidx_sum.trans ?_
    have hsw := sum_diag_append_swapGates hN_pos hout_lt (gsQ ++ gsDet) ρIn_N
    refine hsw.trans ?_
    have hsplit : (Circuit.matrix (Circuit.ofCodes N (gsQ ++ gsDet))).1 = PDet * UQ_N := by
      rw [Circuit.ofCodes_append, Circuit.matrix_append, MulMemClass.coe_mul]
    rw [hsplit, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hρIn_eq : ∀ x₁ x₂ : Fin N → Bool,
      ρIn_N x₁ x₂ =
        if (∀ w : Fin N, W₀ ≤ (w : ℕ) → x₁ w = false) ∧
            (∀ w : Fin N, W₀ ≤ (w : ℕ) → x₂ w = false) then
          C.padInputState ρ (fun i : Fin W₀ => x₁ ⟨i, by omega⟩)
            (fun i : Fin W₀ => x₂ ⟨i, by omega⟩)
        else 0 := by
    intro x₁ x₂
    let eF : ((Fin (n lam + n lam) → Bool) × (Fin 0 → Bool)) ×
        (Fin ((W₀ - (n lam + n lam)) + ext) → Bool) ≃
        (Fin (n lam + n lam + 0 + ((W₀ - (n lam + n lam)) + ext)) → Bool) :=
      (Equiv.prodCongr (bitAppendEquiv (n lam + n lam) 0) (Equiv.refl _)).trans
        (bitAppendEquiv (n lam + n lam + 0) ((W₀ - (n lam + n lam)) + ext))
    change ((flattenBipartite (n lam) (n lam) ρ ⊗ₖ
          (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)) ⊗ₖ
        pureState (ket (fun _ : Fin ((W₀ - (n lam + n lam)) + ext) => false)))
        (eF.symm (x₁ ∘ finCongr hwidth_eq)) (eF.symm (x₂ ∘ finCongr hwidth_eq)) = _
    simp only [kroneckerMap_apply, flattenBipartite_apply, pureState_apply, ket_apply,
      LOCCCircuit.padInputState_apply]
    have htriv : ∀ (u v : Fin 0 → Bool), (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) u v = 1 :=
      fun u v => by rw [Matrix.one_apply, ite_eq_left (funext fun i => i.elim0)]
    simp only [htriv, mul_one]
    have hanc_iff : ∀ x : Fin N → Bool,
        (eF.symm (x ∘ finCongr hwidth_eq)).2 = (fun _ => false) ↔
          ∀ w : Fin N, n lam + n lam ≤ (w : ℕ) → x w = false := by
      intro x
      constructor
      · intro h w hw
        have hw' : x ⟨n lam + n lam + 0 + ((w : ℕ) - (n lam + n lam)), by omega⟩ = false :=
          congrFun h ⟨(w : ℕ) - (n lam + n lam), by omega⟩
        have heq : (⟨n lam + n lam + 0 + ((w : ℕ) - (n lam + n lam)), by omega⟩ : Fin N) = w :=
          Fin.ext (by dsimp; omega)
        rw [← heq]
        exact hw'
      · intro h; funext j
        exact h ⟨n lam + n lam + 0 + (j : ℕ), by omega⟩ (by dsimp; omega)
    have hsplit_zero : ∀ x : Fin N → Bool,
        (∀ w : Fin N, n lam + n lam ≤ (w : ℕ) → x w = false) ↔
          (∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = false) ∧
          (∀ w : Fin W₀, n lam + n lam ≤ (w : ℕ) → x ⟨w, by omega⟩ = false) := by
      intro x
      constructor
      · intro h; exact ⟨fun w hw => h w (by omega), fun w hw => h ⟨w, by omega⟩ hw⟩
      · rintro ⟨h1, h2⟩ w hw
        by_cases hlt : (w : ℕ) < W₀
        · exact h2 ⟨w, hlt⟩ hw
        · exact h1 w (by omega)
    by_cases hz1 : ∀ w : Fin N, n lam + n lam ≤ (w : ℕ) → x₁ w = false
    · by_cases hz2 : ∀ w : Fin N, n lam + n lam ≤ (w : ℕ) → x₂ w = false
      · have h1 := (hsplit_zero x₁).mp hz1
        have h2 := (hsplit_zero x₂).mp hz2
        rw [ite_eq_left ((hanc_iff x₁).mpr hz1), ite_eq_left ((hanc_iff x₂).mpr hz2),
          ite_eq_left ⟨h1.1, h2.1⟩, ite_eq_left ⟨h1.2, h2.2⟩]
        simp only [star_one, mul_one]
        rfl
      · rw [ite_eq_right (mt (hanc_iff x₂).mp hz2), star_zero, mul_zero, mul_zero]
        by_cases hhi : (∀ w : Fin N, W₀ ≤ (w : ℕ) → x₁ w = false) ∧
            (∀ w : Fin N, W₀ ≤ (w : ℕ) → x₂ w = false)
        · have hnot : ¬((∀ w : Fin W₀, n lam + n lam ≤ (w : ℕ) → x₁ ⟨w, by omega⟩ = false) ∧
              (∀ w : Fin W₀, n lam + n lam ≤ (w : ℕ) → x₂ ⟨w, by omega⟩ = false)) :=
            fun h => hz2 ((hsplit_zero x₂).mpr ⟨hhi.2, h.2⟩)
          rw [ite_eq_left hhi, ite_eq_right hnot]
        · rw [ite_eq_right hhi]
    · rw [ite_eq_right (mt (hanc_iff x₁).mp hz1), zero_mul, mul_zero]
      by_cases hhi : (∀ w : Fin N, W₀ ≤ (w : ℕ) → x₁ w = false) ∧
          (∀ w : Fin N, W₀ ≤ (w : ℕ) → x₂ w = false)
      · have hnot : ¬((∀ w : Fin W₀, n lam + n lam ≤ (w : ℕ) → x₁ ⟨w, by omega⟩ = false) ∧
            (∀ w : Fin W₀, n lam + n lam ≤ (w : ℕ) → x₂ ⟨w, by omega⟩ = false)) :=
          fun h => hz1 ((hsplit_zero x₁).mpr ⟨hhi.1, h.1⟩)
        rw [ite_eq_left hhi, ite_eq_right hnot]
      · rw [ite_eq_right hhi]
  let embW : Fin W₀ ↪ Fin N := Fin.castAddEmb ext
  have hUQ_map : Circuit.ofCodes N gsQ = (Circuit.ofCodes W₀ gsQ).mapWires embW := by
    have hwfQ : ∀ g ∈ gsQ, GateCode.WellFormed W₀ g := fun g hg => by
      rcases List.mem_append.mp hg with h1 | h2
      · exact C.deferredGates_wellFormed g h1
      · exact bellUncomputeGates_wellFormed C g h2
    have hremap : gsQ.map (remapGateCode id) = gsQ := by
      refine List.map_id'' (fun g => ?_) gsQ
      rcases g with ⟨h, t, cs⟩; simp [remapGateCode_eq]
    have h := Circuit.ofCodes_map_remap (f := id) (gs := gsQ) embW (fun _ => rfl) hwfQ
    rwa [hremap] at h
  have hUQ_apply : ∀ y x : Fin N → Bool,
      UQ_N y x = if (∀ w : Fin N, W₀ ≤ (w : ℕ) → y w = x w) then
          UQ_W0 (fun i : Fin W₀ => y ⟨i, by omega⟩) (fun i : Fin W₀ => x ⟨i, by omega⟩)
        else 0 := by
    intro y x
    change (Circuit.matrix (Circuit.ofCodes N gsQ)).1 y x = _
    rw [hUQ_map, Circuit.matrix_mapWires]
    have hiff : AgreeOff embW y x ↔ ∀ w : Fin N, W₀ ≤ (w : ℕ) → y w = x w := by
      constructor
      · intro h w hw
        refine h w fun i hi => ?_
        have hv := congrArg Fin.val hi
        dsimp only [embW] at hv
        rw [Fin.castAddEmb_apply, Fin.val_castAdd] at hv
        have := i.2; omega
      · intro h w hnot
        refine h w ?_
        by_contra hlt; push Not at hlt
        exact hnot ⟨w, hlt⟩ (Fin.ext rfl)
    by_cases hc : ∀ w : Fin N, W₀ ≤ (w : ℕ) → y w = x w
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; rfl
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  have hM_diag : ∀ x : Fin N → Bool,
      (UQ_N * ρIn_N * UQ_Nᴴ) x x =
        if ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = false then
          (UQ_W0 * C.padInputState ρ * UQ_W0ᴴ) (fun i : Fin W₀ => x ⟨i, by omega⟩)
            (fun i : Fin W₀ => x ⟨i, by omega⟩)
        else 0 := by
    intro x
    simp only [Matrix.mul_apply, conjTranspose_apply, hUQ_apply, hρIn_eq]
    by_cases hx0 : ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = false
    · rw [ite_eq_left hx0]
      let pad : (Fin W₀ → Bool) → (Fin N → Bool) := fun u => bitAppend u (fun _ => false)
      have hpad_inj : Function.Injective pad := fun u₁ u₂ h => by
        change bitAppendEquiv W₀ ext (u₁, fun _ => false) =
          bitAppendEquiv W₀ ext (u₂, fun _ => false) at h
        exact congrArg Prod.fst ((bitAppendEquiv W₀ ext).injective h)
      have hrestrict : ∀ f : (Fin N → Bool) → ℂ,
          (∀ z, ¬(∀ w : Fin N, W₀ ≤ (w : ℕ) → z w = false) → f z = 0) →
          ∑ z : Fin N → Bool, f z = ∑ u : Fin W₀ → Bool, f (pad u) := by
        intro f hf
        rw [← Finset.sum_image (f := f) (g := pad) (fun a _ b _ h => hpad_inj h)]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hni => hf z fun hz => hni ?_
        refine Finset.mem_image.mpr
          ⟨fun i => z ⟨i, by omega⟩, Finset.mem_univ _, funext fun w => ?_⟩
        dsimp only [pad]; rw [bitAppend_apply]
        split_ifs with hw
        · rfl
        · exact (hz w (by omega)).symm
      rw [hrestrict]
      · refine Finset.sum_congr rfl fun u₂ _ => ?_
        have hu₂_zero : ∀ w : Fin N, W₀ ≤ (w : ℕ) → pad u₂ w = false := fun w hw => by
          dsimp only [pad]; rw [bitAppend_apply]
          simp only [show ¬((w : ℕ) < W₀) by omega, ↓reduceDIte]
        have hxeq2 : ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = pad u₂ w :=
          fun w hw => by rw [hx0 w hw, hu₂_zero w hw]
        have hu₂_left : (fun i : Fin W₀ => pad u₂ ⟨i, by omega⟩) = u₂ := by
          funext i; dsimp only [pad]; rw [bitAppend_apply]; simp only [i.2, ↓reduceDIte]
        rw [ite_eq_left hxeq2, hu₂_left]
        congr 1
        rw [hrestrict]
        · refine Finset.sum_congr rfl fun u₁ _ => ?_
          have hu₁_zero : ∀ w : Fin N, W₀ ≤ (w : ℕ) → pad u₁ w = false := fun w hw => by
            dsimp only [pad]; rw [bitAppend_apply]
            simp only [show ¬((w : ℕ) < W₀) by omega, ↓reduceDIte]
          have hxeq1 : ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = pad u₁ w :=
            fun w hw => by rw [hx0 w hw, hu₁_zero w hw]
          have hu₁_left : (fun i : Fin W₀ => pad u₁ ⟨i, by omega⟩) = u₁ := by
            funext i; dsimp only [pad]; rw [bitAppend_apply]; simp only [i.2, ↓reduceDIte]
          rw [ite_eq_left hxeq1, ite_eq_left ⟨hu₁_zero, hu₂_zero⟩, hu₁_left]
        · intro z₁ hz₁
          have hnot : ¬((∀ w : Fin N, W₀ ≤ (w : ℕ) → z₁ w = false) ∧
              (∀ w : Fin N, W₀ ≤ (w : ℕ) → pad u₂ w = false)) := fun h => hz₁ h.1
          simp only [hnot, ↓reduceIte, mul_zero]
      · intro z₂ hz₂
        have h0 : ∑ z₁ : Fin N → Bool,
            (if ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = z₁ w then
                UQ_W0 (fun i : Fin W₀ => x ⟨i, by omega⟩) (fun i : Fin W₀ => z₁ ⟨i, by omega⟩)
              else 0) *
            (if (∀ w : Fin N, W₀ ≤ (w : ℕ) → z₁ w = false) ∧
                (∀ w : Fin N, W₀ ≤ (w : ℕ) → z₂ w = false) then
                C.padInputState ρ (fun i : Fin W₀ => z₁ ⟨i, by omega⟩)
                  (fun i : Fin W₀ => z₂ ⟨i, by omega⟩)
              else 0) = 0 :=
          Finset.sum_eq_zero fun z₁ _ => by
            have hnot : ¬((∀ w : Fin N, W₀ ≤ (w : ℕ) → z₁ w = false) ∧
                (∀ w : Fin N, W₀ ≤ (w : ℕ) → z₂ w = false)) := fun h => hz₂ h.2
            simp only [hnot, ↓reduceIte, mul_zero]
        rw [h0, zero_mul]
    · rw [ite_eq_right hx0]
      refine Finset.sum_eq_zero fun z₂ _ => ?_
      by_cases hz₂ : ∀ w : Fin N, W₀ ≤ (w : ℕ) → z₂ w = false
      · have hne : ¬(∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = z₂ w) :=
          fun h => hx0 fun w hw => (h w hw).trans (hz₂ w hw)
        rw [ite_eq_right hne, star_zero, mul_zero]
      · have h0 : ∑ z₁ : Fin N → Bool,
            (if ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = z₁ w then
                UQ_W0 (fun i : Fin W₀ => x ⟨i, by omega⟩) (fun i : Fin W₀ => z₁ ⟨i, by omega⟩)
              else 0) *
            (if (∀ w : Fin N, W₀ ≤ (w : ℕ) → z₁ w = false) ∧
                (∀ w : Fin N, W₀ ≤ (w : ℕ) → z₂ w = false) then
                C.padInputState ρ (fun i : Fin W₀ => z₁ ⟨i, by omega⟩)
                  (fun i : Fin W₀ => z₂ ⟨i, by omega⟩)
              else 0) = 0 :=
          Finset.sum_eq_zero fun z₁ _ => by
            have hnot : ¬((∀ w : Fin N, W₀ ≤ (w : ℕ) → z₁ w = false) ∧
                (∀ w : Fin N, W₀ ≤ (w : ℕ) → z₂ w = false)) := fun h => hz₂ h.2
            simp only [hnot, ↓reduceIte, mul_zero]
        rw [h0, zero_mul]
  have hdet_cl : GateCode.IsClassical N gsDet :=
    allZerosDetectGates_isClassical xs (fun w hw => outputWireList_lt C hw)
  rw [hacc_N, sum_diag_conj_classical hout_lt hdet_cl (UQ_N * ρIn_N * UQ_Nᴴ)]
  simp_rw [hM_diag]
  have hsum_W0 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool =>
          GateCode.classicalRun gsDet x ⟨outW, hout_lt⟩ = true),
        (if ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = false then
            (UQ_W0 * C.padInputState ρ * UQ_W0ᴴ) (fun i : Fin W₀ => x ⟨i, by omega⟩)
              (fun i : Fin W₀ => x ⟨i, by omega⟩)
          else 0).re =
      ∑ y ∈ Finset.univ.filter (fun y : Fin W₀ → Bool =>
          ∀ j : Fin (d lam),
            y ⟨C.aliceWireFn j, aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)⟩ =
              false ∧
            y ⟨C.bobWireFn j, bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)⟩ = false),
        ((UQ_W0 * C.padInputState ρ * UQ_W0ᴴ) y y).re := by
    let pad : (Fin W₀ → Bool) → (Fin N → Bool) := fun y => bitAppend y (fun _ => false)
    have hpad_zero : ∀ y (w : Fin N), W₀ ≤ (w : ℕ) → pad y w = false := fun y w hw => by
      dsimp only [pad]; rw [bitAppend_apply]; simp only [show ¬((w : ℕ) < W₀) by omega, ↓reduceDIte]
    have hpad_left : ∀ y (i : Fin W₀), pad y ⟨i, by omega⟩ = y i := fun y i => by
      dsimp only [pad]; rw [bitAppend_apply]; simp only [i.2, ↓reduceDIte]
    have hpad_cond : ∀ y : Fin W₀ → Bool,
        GateCode.classicalRun gsDet (pad y) ⟨outW, hout_lt⟩ = true ↔
          ∀ j : Fin (d lam),
            y ⟨C.aliceWireFn j, aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)⟩ =
              false ∧
            y ⟨C.bobWireFn j, bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)⟩ =
              false := by
      intro y
      have hrb := readBit_classicalRun_allZerosDetect xs rfl (outputWireList_nodup C)
        (fun w hw => outputWireList_lt C hw) (pad y) (hpad_zero y)
      rw [readBit_of_lt _ hout_lt] at hrb
      change GateCode.classicalRun gsDet (pad y) ⟨outW, hout_lt⟩ = true ↔ _
      rw [hrb, List.all_eq_true]
      constructor
      · intro h j
        have haW : C.aliceWireFn j < W₀ :=
          aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)
        have hbW : C.bobWireFn j < W₀ := bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)
        have hja := h (C.aliceWireFn j) (by
          simp only [xs, outputWireList, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨j, j.2, Or.inl rfl⟩)
        have hjb := h (C.bobWireFn j) (by
          simp only [xs, outputWireList, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨j, j.2, Or.inr rfl⟩)
        rw [readBit_of_lt _ (by omega : C.aliceWireFn j < N),
          hpad_left y ⟨C.aliceWireFn j, haW⟩] at hja
        rw [readBit_of_lt _ (by omega : C.bobWireFn j < N),
          hpad_left y ⟨C.bobWireFn j, hbW⟩] at hjb
        exact ⟨by simpa using hja, by simpa using hjb⟩
      · intro h w hw
        simp only [xs, outputWireList, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        obtain ⟨j, hj, rfl | rfl⟩ := hw
        · have haW : C.aliceWireFn j < W₀ :=
            aliceWireFn_lt_deferredWidth C (by have := C.houtA; omega)
          rw [readBit_of_lt _ (by omega : C.aliceWireFn j < N),
            hpad_left y ⟨C.aliceWireFn j, haW⟩, (h ⟨j, hj⟩).1]; rfl
        · have hbW : C.bobWireFn j < W₀ :=
            bobWireFn_lt_deferredWidth C (by have := C.houtB; omega)
          rw [readBit_of_lt _ (by omega : C.bobWireFn j < N),
            hpad_left y ⟨C.bobWireFn j, hbW⟩, (h ⟨j, hj⟩).2]; rfl
    have hfilter_zero :
        ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool =>
            GateCode.classicalRun gsDet x ⟨outW, hout_lt⟩ = true),
          (if ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = false then
              (UQ_W0 * C.padInputState ρ * UQ_W0ᴴ) (fun i : Fin W₀ => x ⟨i, by omega⟩)
                (fun i : Fin W₀ => x ⟨i, by omega⟩)
            else 0).re =
        ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool =>
            GateCode.classicalRun gsDet x ⟨outW, hout_lt⟩ = true ∧
              ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = false),
          ((UQ_W0 * C.padInputState ρ * UQ_W0ᴴ) (fun i : Fin W₀ => x ⟨i, by omega⟩)
            (fun i : Fin W₀ => x ⟨i, by omega⟩)).re := by
      have hre : ∀ x : Fin N → Bool,
          (if ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = false then
              (UQ_W0 * C.padInputState ρ * UQ_W0ᴴ) (fun i : Fin W₀ => x ⟨i, by omega⟩)
                (fun i : Fin W₀ => x ⟨i, by omega⟩)
            else 0).re =
          if ∀ w : Fin N, W₀ ≤ (w : ℕ) → x w = false then
            ((UQ_W0 * C.padInputState ρ * UQ_W0ᴴ) (fun i : Fin W₀ => x ⟨i, by omega⟩)
              (fun i : Fin W₀ => x ⟨i, by omega⟩)).re
          else 0 := fun x => by split_ifs <;> simp
      simp_rw [hre, ← Finset.sum_filter, Finset.filter_filter]
    rw [hfilter_zero]
    symm
    refine Finset.sum_nbij' pad (fun x => fun i : Fin W₀ => x ⟨i, by omega⟩)
      (fun y hy => ?_) (fun x hx => ?_)
      (fun y _ => funext (hpad_left y)) (fun x hx => ?_) (fun y _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨(hpad_cond y).mpr hy, hpad_zero y⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hx_eq : pad (fun i : Fin W₀ => x ⟨i, by omega⟩) = x := by
        funext w; dsimp only [pad]; rw [bitAppend_apply]
        split_ifs with hw
        · rfl
        · exact (hx.2 w (by omega)).symm
      exact (hpad_cond _).mp (by rw [hx_eq]; exact hx.1)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      funext w; dsimp only [pad]; rw [bitAppend_apply]
      split_ifs with hw
      · rfl
      · exact (hx.2 w (by omega)).symm
    · congr 1
      have hleft : (fun i : Fin W₀ => pad y ⟨i, by omega⟩) = y := funext (hpad_left y)
      rw [hleft]
  rw [hsum_W0]
  exact sum_bellUncompute_eq_fidelity C hρ

end BellBasisDistinguisher

end Papers.arxiv_2504_15025
