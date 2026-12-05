module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic J. Williamson, "Partial
   Self-Correction in Layer Codes", arXiv:2510.09218, https://arxiv.org/abs/2510.09218. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09218.DaviesBath

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bravyi–Haah Partial Self-Correction Memory Bound

This module formalizes the recovery channel, Heisenberg-picture Davies adjoint generator, and
the Bravyi–Haah Section V.B partial self-correction memory-error bound (`arXiv:2510.09218`,
Appendix A, Eqs. (446)–(467)) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_09218.recoveryMap`: syndrome-measurement and Pauli recovery channel
  `Φ_ec(ρ) = ∑_s R(s) Π_s ρ Π_s R(s)ᴴ`.
* `Papers.arxiv_2510_09218.heisenbergGen`: Heisenberg-picture adjoint Davies generator `L†`.
* `Papers.arxiv_2510_09218.LowEnergyReachable`: low-energy syndrome reachability predicate.

## Main results

* `trace_mul_masterGen`: Hilbert–Schmidt duality `Tr(X · L(ρ)) = Tr(L†(X) · ρ)`.
* `bravyi_haah_memory_error_bound`:
  `‖ρ₀ - Φ_ec(ρ(t))‖₁ ≤ 4 (2 f + 1) hMax |α| t · Re Tr(Q_m e^{-β H})`.
* `bravyi_haah_chernoff_memory_error_bound`: full Appendix A Chernoff thermal memory bound
  `‖ρ₀ - Φ_ec(ρ(t))‖₁ ≤ 4 (2 f + 1) hMax |α| t · 2^k e^{-a β m} (1 + e^{-(1-a) β})^N`.
-/

public section

namespace Papers.arxiv_2510_09218

open Finset Matrix InformationTheory.Coding
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

private lemma zmod2_add_self₆ (a : ZMod 2) : a + a = 0 := by
  revert a; decide

section BravyiHaah

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]

/-- Syndrome-measurement and Pauli recovery channel `Φ_ec(ρ) = ∑_s R(s) Π_s ρ Π_s R(s)ᴴ`
(`arXiv:2510.09218`, Eq. (446)). -/
@[expose] noncomputable def recoveryMap (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  ∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
    (dec.decode s).toMatrix * syndromeProj C s * ρ * syndromeProj C s * (dec.decode s).toMatrixᴴ

/-- Heisenberg-picture adjoint generator `L†(X)` satisfying
`Tr(X · L(ρ)) = Tr(L†(X) · ρ)` (`arXiv:2510.09218`, Appendix A). -/
@[expose] noncomputable def heisenbergGen {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    (X : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  Complex.I • (cssHamiltonian C * X - X * cssHamiltonian C) +
    ∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
      (bath.rate a ω : ℂ) •
        ((bohrJump bath a ω)ᴴ * X * bohrJump bath a ω -
          (1 / 2 : ℂ) • (X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
            ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * X))

/-- Hilbert–Schmidt adjoint relation `Tr(X · L(ρ)) = Tr(L†(X) · ρ)`. -/
theorem trace_mul_masterGen {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    (X ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    (X * masterGen bath ρ).trace = (heisenbergGen bath X * ρ).trace := by
  rw [masterGen_eq_sum]
  simp only [heisenbergGen, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Finset.mul_sum, Finset.sum_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_sum, smul_eq_mul]
  congr 1
  · have h1 : (X * (cssHamiltonian C * ρ)).trace = (X * cssHamiltonian C * ρ).trace := by
      rw [Matrix.mul_assoc]
    have h2 : (X * (ρ * cssHamiltonian C)).trace = (cssHamiltonian C * X * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rw [h1, h2]; ring
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
    congr 1
    have h1 : (X * (bohrJump bath a ω * ρ * (bohrJump bath a ω)ᴴ)).trace =
        ((bohrJump bath a ω)ᴴ * X * bohrJump bath a ω * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc]
    have h2 : (X * (ρ * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω))).trace =
        (((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * X * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    have h3 : (X * (((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * ρ)).trace =
        (X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * ρ).trace := by
      rw [← Matrix.mul_assoc]
    rw [h1, h2, h3]; ring

/-- Reachable low-energy syndrome predicate: `s` can be reached from `(0, 0)` by a sequence of
Paulis of weight `≤ s₀` whose partial products all have energy penalty strictly below `Emax`. -/
@[expose] def LowEnergyReachable (C : CSSCode rowX rowZ Q) (s₀ Emax : ℕ)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) : Prop :=
  ∃ steps : List (PauliOp Q),
    (∀ P ∈ steps, P.weight ≤ s₀) ∧
    (∀ j ≤ steps.length, pauliEnergyPenalty C (pauliPartialProd steps j) < Emax) ∧
    pauliSyndrome C steps.prod = s

omit [DecidableEq rowX] [DecidableEq rowZ] in
private lemma pauliSyndrome_mul (C : CSSCode rowX rowZ Q) (P₁ P₂ : PauliOp Q) :
    pauliSyndrome C (P₁ * P₂) = pauliSyndrome C P₁ + pauliSyndrome C P₂ := by
  ext i <;> simp [PauliOp.xVec_mul, PauliOp.zVec_mul, Matrix.mulVec_add]

omit [DecidableEq rowX] [DecidableEq rowZ] in
private lemma pauliSyndrome_decode_of_valid (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    {s : (rowZ → ZMod 2) × (rowX → ZMod 2)} (hval : ∃ E : PauliOp Q, pauliSyndrome C E = s) :
    pauliSyndrome C (dec.decode s) = s := by
  obtain ⟨E, rfl⟩ := hval
  ext i
  · change (C.hZ *ᵥ (dec.decode (pauliSyndrome C E)).xVec) i = (C.hZ *ᵥ E.xVec) i
    rw [CSSPauliDecoder.decode_xVec, pauliSyndrome_fst, dec.xDec.syndrome_decode]
  · change (C.hX *ᵥ (dec.decode (pauliSyndrome C E)).zVec) i = (C.hX *ᵥ E.zVec) i
    rw [CSSPauliDecoder.decode_zVec, pauliSyndrome_snd]
    have h := dec.zDec.syndrome_decode E.zVec
    rw [CSSCode.hZ_swapXZ] at h
    exact congrFun h i

omit [DecidableEq rowX] [DecidableEq rowZ] in
private lemma decode_toMatrix_isHermitian (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    (dec.decode s).toMatrixᴴ = (dec.decode s).toMatrix :=
  pauliOp_toMatrix_conjTranspose_of_mul_self (dec.decode_mul_self s)

omit [DecidableEq rowX] [DecidableEq rowZ] in
private lemma decode_toMatrix_mul_self (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    (dec.decode s).toMatrix * (dec.decode s).toMatrix = 1 := by
  rw [← PauliOp.toMatrix_mul, dec.decode_mul_self, PauliOp.toMatrix_one]

private lemma decode_conj_syndromeProj_zero (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    {s : (rowZ → ZMod 2) × (rowX → ZMod 2)} (hval : ∃ E : PauliOp Q, pauliSyndrome C E = s) :
    (dec.decode s).toMatrix * syndromeProj C (0, 0) * (dec.decode s).toMatrix =
      syndromeProj C s := by
  have h := pauli_conj_syndromeProj C (dec.decode s) (0, 0)
  rw [decode_toMatrix_isHermitian, pauliSyndrome_decode_of_valid C dec hval] at h
  have h0 : ((0 : rowZ → ZMod 2), (0 : rowX → ZMod 2)) + s = s :=
    Prod.ext (zero_add _) (zero_add _)
  rwa [h0] at h

omit [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q] in
private lemma syndromeEnergy_add_le (s₁ s₂ : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    syndromeEnergy (s₁ + s₂) ≤ syndromeEnergy s₁ + syndromeEnergy s₂ := by
  have h1 := hammingNorm_add_le_add s₁.1 s₂.1
  have h2 := hammingNorm_add_le_add s₁.2 s₂.2
  change hammingNorm (s₁.1 + s₂.1) + hammingNorm (s₁.2 + s₂.2) ≤
    (hammingNorm s₁.1 + hammingNorm s₁.2) + (hammingNorm s₂.1 + hammingNorm s₂.2)
  omega

omit [DecidableEq rowX] [DecidableEq rowZ] in
private lemma lowEnergyReachable_step_iff {C : CSSCode rowX rowZ Q} {s₀ m f : ℕ}
    {s : (rowZ → ZMod 2) × (rowX → ZMod 2)} (hs : syndromeEnergy s < m)
    {P : PauliOp Q} (hPw : P.weight ≤ s₀) (hPf : pauliEnergyPenalty C P ≤ f) :
    LowEnergyReachable C s₀ (m + f) (s + pauliSyndrome C P) ↔
      LowEnergyReachable C s₀ (m + f) s := by
  have hstep : ∀ (t : (rowZ → ZMod 2) × (rowX → ZMod 2)),
      LowEnergyReachable C s₀ (m + f) t → syndromeEnergy (t + pauliSyndrome C P) < m + f →
      LowEnergyReachable C s₀ (m + f) (t + pauliSyndrome C P) := by
    intro t ⟨steps, hloc, hpen, hprod⟩ hlt
    refine ⟨steps ++ [P], ?_, ?_, ?_⟩
    · intro R hR
      rcases List.mem_append.mp hR with h1 | h2
      · exact hloc R h1
      · rw [List.mem_singleton.mp h2]; exact hPw
    · intro j hj
      rw [List.length_append, List.length_singleton] at hj
      by_cases hle : j ≤ steps.length
      · have htake : (steps ++ [P]).take j = steps.take j := List.take_append_of_le_length hle
        simpa [pauliPartialProd_eq_take_prod, htake] using hpen j hle
      · have hjeq : j = steps.length + 1 := by omega
        subst hjeq
        have htake : (steps ++ [P]).take (steps.length + 1) = steps ++ [P] := by
          rw [List.take_of_length_le]; simp
        rw [pauliPartialProd_eq_take_prod, htake, List.prod_append, List.prod_singleton]
        change syndromeEnergy (pauliSyndrome C (steps.prod * P)) < m + f
        rwa [pauliSyndrome_mul, hprod]
    · rw [List.prod_append, List.prod_singleton, pauliSyndrome_mul, hprod]
  constructor
  · intro hreach
    have hadd : (s + pauliSyndrome C P) + pauliSyndrome C P = s := by
      ext i <;> simp [Pi.add_apply, add_assoc, zmod2_add_self₆]
    have hlt : syndromeEnergy ((s + pauliSyndrome C P) + pauliSyndrome C P) < m + f := by
      rw [hadd]; omega
    simpa [hadd] using hstep (s + pauliSyndrome C P) hreach hlt
  · intro hreach
    have hlt : syndromeEnergy (s + pauliSyndrome C P) < m + f := by
      have htri := syndromeEnergy_add_le s (pauliSyndrome C P)
      have hp : syndromeEnergy (pauliSyndrome C P) = pauliEnergyPenalty C P := rfl
      omega
    exact hstep s hreach hlt

omit [DecidableEq Q] in
private lemma pauli_phase_factor (P : PauliOp Q) :
    P.toMatrix = (Complex.I ^ P.phase.val) • (PauliOp.mk 0 P.xVec P.zVec).toMatrix := by
  classical
  ext u v
  simp only [PauliOp.toMatrix_apply, Matrix.smul_apply, smul_eq_mul, ZMod.val_zero, pow_zero,
    one_mul]
  split_ifs <;> ring

private lemma decoder_step_stabilizer_phase {C : CSSCode rowX rowZ Q} {dec : CSSPauliDecoder C}
    {s₀ m f : ℕ} (hbar : dec.HasEnergyBarrier s₀ (m + f))
    {s : (rowZ → ZMod 2) × (rowX → ZMod 2)} (hs : syndromeEnergy s < m)
    (hreach : LowEnergyReachable C s₀ (m + f) s)
    {P : PauliOp Q} (hPw : P.weight ≤ s₀) (hPf : pauliEnergyPenalty C P ≤ f) :
    ∃ ζ : ℂ,
      (dec.decode (s + pauliSyndrome C P)).toMatrix * P.toMatrix * (dec.decode s).toMatrix *
        syndromeProj C (0, 0) = ζ • syndromeProj C (0, 0) := by
  obtain ⟨steps, hloc, hpen, hprod⟩ := hreach
  have hdec1 : dec.Decodes steps.prod := hbar steps hloc hpen
  have hlt' : syndromeEnergy (s + pauliSyndrome C P) < m + f := by
    have htri := syndromeEnergy_add_le s (pauliSyndrome C P)
    have hp : syndromeEnergy (pauliSyndrome C P) = pauliEnergyPenalty C P := rfl
    omega
  have hdec2 : dec.Decodes (steps.prod * P) := by
    have h2 : dec.Decodes (steps ++ [P]).prod := by
      refine hbar (steps ++ [P]) ?_ ?_
      · intro R hR
        rcases List.mem_append.mp hR with h1 | h2
        · exact hloc R h1
        · rw [List.mem_singleton.mp h2]; exact hPw
      · intro j hj
        rw [List.length_append, List.length_singleton] at hj
        by_cases hle : j ≤ steps.length
        · have htake : (steps ++ [P]).take j = steps.take j := List.take_append_of_le_length hle
          simpa [pauliPartialProd_eq_take_prod, htake] using hpen j hle
        · have hjeq : j = steps.length + 1 := by omega
          subst hjeq
          have htake : (steps ++ [P]).take (steps.length + 1) = steps ++ [P] := by
            rw [List.take_of_length_le]; simp
          rw [pauliPartialProd_eq_take_prod, htake, List.prod_append, List.prod_singleton]
          change syndromeEnergy (pauliSyndrome C (steps.prod * P)) < m + f
          rwa [pauliSyndrome_mul, hprod]
    simpa [List.prod_append, List.prod_singleton] using h2
  let g₀ : PauliOp Q := dec.decode (s + pauliSyndrome C P) * P * dec.decode s
  have hgX : g₀.xVec ∈ C.hX.generatedBy := by
    have h1 : steps.prod.xVec + (dec.decode s).xVec ∈ C.hX.generatedBy := by
      have hx : (dec.decode s).xVec = dec.xDec.decode (C.hZ *ᵥ steps.prod.xVec) := by
        rw [← hprod, CSSPauliDecoder.decode_xVec, pauliSyndrome_fst]
      rw [hx]; exact hdec1.1
    have h2 : (steps.prod * P).xVec + (dec.decode (s + pauliSyndrome C P)).xVec ∈
        C.hX.generatedBy := by
      have hx : (dec.decode (s + pauliSyndrome C P)).xVec =
          dec.xDec.decode (C.hZ *ᵥ (steps.prod * P).xVec) := by
        have hs' : pauliSyndrome C (steps.prod * P) = s + pauliSyndrome C P := by
          rw [pauliSyndrome_mul, hprod]
        rw [← hs', CSSPauliDecoder.decode_xVec, pauliSyndrome_fst]
      rw [hx]; exact hdec2.1
    have hsum := C.hX.generatedBy.add_mem h1 h2
    have heq : g₀.xVec =
        (steps.prod.xVec + (dec.decode s).xVec) +
          ((steps.prod * P).xVec + (dec.decode (s + pauliSyndrome C P)).xVec) := by
      funext q
      simp only [g₀, PauliOp.xVec_mul, Pi.add_apply]
      have hself := zmod2_add_self₆ (steps.prod.xVec q)
      calc
        (dec.decode (s + pauliSyndrome C P)).xVec q + P.xVec q + (dec.decode s).xVec q
          = (dec.decode (s + pauliSyndrome C P)).xVec q + P.xVec q + (dec.decode s).xVec q +
              (steps.prod.xVec q + steps.prod.xVec q) := by rw [hself, add_zero]
        _ = steps.prod.xVec q + (dec.decode s).xVec q +
              (steps.prod.xVec q + P.xVec q + (dec.decode (s + pauliSyndrome C P)).xVec q) := by
            ring
    rwa [heq]
  have hgZ : g₀.zVec ∈ C.hZ.generatedBy := by
    have h1 : steps.prod.zVec + (dec.decode s).zVec ∈ C.hZ.generatedBy := by
      have hz : (dec.decode s).zVec = dec.zDec.decode (C.hX *ᵥ steps.prod.zVec) := by
        rw [← hprod, CSSPauliDecoder.decode_zVec, pauliSyndrome_snd]
      rw [hz]
      simpa [CSSXDecoder.decodes_iff, CSSCode.hX_swapXZ, CSSCode.hZ_swapXZ] using hdec1.2
    have h2 : (steps.prod * P).zVec + (dec.decode (s + pauliSyndrome C P)).zVec ∈
        C.hZ.generatedBy := by
      have hz : (dec.decode (s + pauliSyndrome C P)).zVec =
          dec.zDec.decode (C.hX *ᵥ (steps.prod * P).zVec) := by
        have hs' : pauliSyndrome C (steps.prod * P) = s + pauliSyndrome C P := by
          rw [pauliSyndrome_mul, hprod]
        rw [← hs', CSSPauliDecoder.decode_zVec, pauliSyndrome_snd]
      rw [hz]
      simpa [CSSXDecoder.decodes_iff, CSSCode.hX_swapXZ, CSSCode.hZ_swapXZ] using hdec2.2
    have hsum := C.hZ.generatedBy.add_mem h1 h2
    have heq : g₀.zVec =
        (steps.prod.zVec + (dec.decode s).zVec) +
          ((steps.prod * P).zVec + (dec.decode (s + pauliSyndrome C P)).zVec) := by
      funext q
      simp only [g₀, PauliOp.zVec_mul, Pi.add_apply]
      have hself := zmod2_add_self₆ (steps.prod.zVec q)
      calc
        (dec.decode (s + pauliSyndrome C P)).zVec q + P.zVec q + (dec.decode s).zVec q
          = (dec.decode (s + pauliSyndrome C P)).zVec q + P.zVec q + (dec.decode s).zVec q +
              (steps.prod.zVec q + steps.prod.zVec q) := by rw [hself, add_zero]
        _ = steps.prod.zVec q + (dec.decode s).zVec q +
              (steps.prod.zVec q + P.zVec q + (dec.decode (s + pauliSyndrome C P)).zVec q) := by
            ring
    rwa [heq]
  let g : PauliOp Q := PauliOp.mk 0 g₀.xVec g₀.zVec
  have hg_mem : g ∈ C.toStabilizerCode.stabilizer :=
    (CSSCode.mem_stabilizer_toStabilizerCode_iff).mpr ⟨rfl, hgX, hgZ⟩
  have hg_fix : g.toMatrix * syndromeProj C (0, 0) = syndromeProj C (0, 0) :=
    stabilizer_mul_syndromeProj_zero C hg_mem
  refine ⟨Complex.I ^ g₀.phase.val, ?_⟩
  have hmat : g₀.toMatrix = (dec.decode (s + pauliSyndrome C P)).toMatrix * P.toMatrix *
      (dec.decode s).toMatrix := by
    simp only [g₀, PauliOp.toMatrix_mul]
  rw [← hmat, pauli_phase_factor g₀, Matrix.smul_mul, hg_fix]

/-! ### Factored Bravyi–Haah Truncated Observable & Recovery Helpers -/

private noncomputable def bravyiRset (C : CSSCode rowX rowZ Q) (s₀ m f : ℕ) :
    Finset ((rowZ → ZMod 2) × (rowX → ZMod 2)) := by
  classical
  exact if m = 0 then {((0 : rowZ → ZMod 2), (0 : rowX → ZMod 2))}
    else Finset.univ.filter fun s ↦ LowEnergyReachable C s₀ (m + f) s

private noncomputable def bravyiXtilde (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s₀ m f : ℕ) (O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  ∑ s ∈ bravyiRset C s₀ m f,
    syndromeProj C s * ((dec.decode s).toMatrix * O * (dec.decode s).toMatrix) * syndromeProj C s

private noncomputable def bravyiPhitilde (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s₀ m f : ℕ) (ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  ∑ s ∈ bravyiRset C s₀ m f,
    (dec.decode s).toMatrix * syndromeProj C s * ρ * syndromeProj C s * (dec.decode s).toMatrixᴴ

private lemma bravyiRset_zero_mem (C : CSSCode rowX rowZ Q) (s₀ m f : ℕ) :
    ((0 : rowZ → ZMod 2), (0 : rowX → ZMod 2)) ∈ bravyiRset C s₀ m f := by
  classical
  unfold bravyiRset
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨[], by simp, fun j hj ↦ ?_, by ext i <;> simp⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp only [pauliPartialProd_zero, pauliEnergyPenalty_eq,
      PauliOp.xVec_one, PauliOp.zVec_one, Matrix.mulVec_zero, hammingNorm_zero, add_zero]
    omega

private lemma bravyiXtilde_conj (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s₀ m f : ℕ) (O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    (bravyiXtilde C dec s₀ m f O)ᴴ = bravyiXtilde C dec s₀ m f (Oᴴ) := by
  simp only [bravyiXtilde, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.conjTranspose_mul, (syndromeProj_isHermitian C s).eq,
    decode_toMatrix_isHermitian, Matrix.mul_assoc]

private lemma bravyiXtilde_norm (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s₀ m f : ℕ) {O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hO : ‖O‖ ≤ 1) :
    ‖bravyiXtilde C dec s₀ m f O‖ ≤ 1 := by
  refine norm_sum_ortho_proj_mul_le (bravyiRset C s₀ m f) (fun s ↦ syndromeProj C s)
    (fun s ↦ syndromeProj C s) (fun s ↦ (dec.decode s).toMatrix * O * (dec.decode s).toMatrix)
    zero_le_one (fun s _ ↦ syndromeProj_isHermitian C s) (fun s _ s' _ ↦ syndromeProj_mul C s s')
    (fun s _ ↦ syndromeProj_isHermitian C s) (fun s _ s' _ ↦ syndromeProj_mul C s s') fun s _ ↦ ?_
  have hR : ‖(dec.decode s).toMatrix‖ ≤ 1 := by
    have hsq : ‖(dec.decode s).toMatrix‖ * ‖(dec.decode s).toMatrix‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, PauliOp.toMatrix_conjTranspose_mul_self,
        Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (dec.decode s).toMatrix]
  calc
    ‖(dec.decode s).toMatrix * O * (dec.decode s).toMatrix‖
      ≤ ‖(dec.decode s).toMatrix * O‖ * ‖(dec.decode s).toMatrix‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(dec.decode s).toMatrix‖ * ‖O‖) * ‖(dec.decode s).toMatrix‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 :=
        mul_le_mul (mul_le_mul hR hO (norm_nonneg _) zero_le_one) hR (norm_nonneg _) (by positivity)
    _ = 1 := by ring

private lemma bravyiXtilde_mul_syndromeProj (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s₀ m f : ℕ) (O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    bravyiXtilde C dec s₀ m f O * syndromeProj C s =
      if s ∈ bravyiRset C s₀ m f then
        syndromeProj C s * ((dec.decode s).toMatrix * O * (dec.decode s).toMatrix) *
          syndromeProj C s
      else 0 := by
  simp only [bravyiXtilde, Finset.sum_mul]
  by_cases hs : s ∈ bravyiRset C s₀ m f
  · simp only [hs, ↓reduceIte]
    rw [Finset.sum_eq_single s]
    · rw [Matrix.mul_assoc, syndromeProj_mul]; simp
    · intro s' _ hne; rw [Matrix.mul_assoc, syndromeProj_mul]; simp [hne]
    · intro hnot; exact (hnot hs).elim
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hne : s' ≠ s := fun h ↦ hs (h ▸ hs')
    rw [Matrix.mul_assoc, syndromeProj_mul]; simp [hne]

private lemma syndromeProj_mul_bravyiXtilde (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s₀ m f : ℕ) (O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    syndromeProj C s * bravyiXtilde C dec s₀ m f O =
      if s ∈ bravyiRset C s₀ m f then
        syndromeProj C s * ((dec.decode s).toMatrix * O * (dec.decode s).toMatrix) *
          syndromeProj C s
      else 0 := by
  have h := congrArg Matrix.conjTranspose (bravyiXtilde_mul_syndromeProj C dec s₀ m f (Oᴴ) s)
  rw [Matrix.conjTranspose_mul, (syndromeProj_isHermitian C s).eq, bravyiXtilde_conj,
    Matrix.conjTranspose_conjTranspose] at h
  by_cases hs : s ∈ bravyiRset C s₀ m f
  · simp only [hs, ↓reduceIte, Matrix.conjTranspose_mul, (syndromeProj_isHermitian C s).eq,
      decode_toMatrix_isHermitian, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at h ⊢
    exact h
  · simp only [hs, ↓reduceIte, Matrix.conjTranspose_zero] at h ⊢; exact h

private lemma bravyiXtilde_comm_energyProj (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s₀ m f : ℕ) (O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) (E : ℤ) :
    bravyiXtilde C dec s₀ m f O * energyProj C E =
      energyProj C E * bravyiXtilde C dec s₀ m f O := by
  simp only [energyProj_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [bravyiXtilde_mul_syndromeProj, syndromeProj_mul_bravyiXtilde]

private lemma bravyiXtilde_comm_H (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s₀ m f : ℕ) (O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    cssHamiltonian C * bravyiXtilde C dec s₀ m f O -
      bravyiXtilde C dec s₀ m f O * cssHamiltonian C = 0 := by
  have hc : cssHamiltonian C * bravyiXtilde C dec s₀ m f O =
      bravyiXtilde C dec s₀ m f O * cssHamiltonian C := by
    rw [cssHamiltonian_eq_sum_syndromeProj, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, syndromeProj_mul_bravyiXtilde,
      bravyiXtilde_mul_syndromeProj]
  rw [hc, sub_self]

private lemma bravyiXtilde_comm_pauli {C : CSSCode rowX rowZ Q} {dec : CSSPauliDecoder C}
    {s₀ m f : ℕ} (hbar : dec.HasEnergyBarrier s₀ (m + f))
    {O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hO : syndromeProj C (0, 0) * O * syndromeProj C (0, 0) = O)
    {s : (rowZ → ZMod 2) × (rowX → ZMod 2)} (hs : syndromeEnergy s < m)
    {P : PauliOp Q} (hPw : P.weight ≤ s₀) (hPf : pauliEnergyPenalty C P ≤ f) :
    bravyiXtilde C dec s₀ m f O * P.toMatrix * syndromeProj C s =
      P.toMatrix * bravyiXtilde C dec s₀ m f O * syndromeProj C s := by
  classical
  have hmne : m ≠ 0 := by omega
  let s' := s + pauliSyndrome C P
  have hshift : P.toMatrix * syndromeProj C s = syndromeProj C s' * P.toMatrix :=
    pauli_mul_syndromeProj C P s
  have hs'_mem : s' ∈ bravyiRset C s₀ m f ↔ s ∈ bravyiRset C s₀ m f := by
    simp only [bravyiRset, hmne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lowEnergyReachable_step_iff hs hPw hPf
  by_cases hmem : s ∈ bravyiRset C s₀ m f
  · have hmem' : s' ∈ bravyiRset C s₀ m f := hs'_mem.mpr hmem
    have hreach : LowEnergyReachable C s₀ (m + f) s := by
      simp only [bravyiRset, hmne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    have hreach' : LowEnergyReachable C s₀ (m + f) s' :=
      (lowEnergyReachable_step_iff hs hPw hPf).mpr hreach
    have hval : ∃ E : PauliOp Q, pauliSyndrome C E = s :=
      let ⟨steps, _, _, hprod⟩ := hreach; ⟨steps.prod, hprod⟩
    have hval' : ∃ E : PauliOp Q, pauliSyndrome C E = s' :=
      let ⟨steps, _, _, hprod⟩ := hreach'; ⟨steps.prod, hprod⟩
    obtain ⟨ζ, hζL⟩ := decoder_step_stabilizer_phase hbar hs hreach hPw hPf
    have hP2 : syndromeProj C (0, 0) * syndromeProj C (0, 0) = syndromeProj C (0, 0) := by
      rw [syndromeProj_mul]; simp
    have hRs : syndromeProj C s =
        (dec.decode s).toMatrix * syndromeProj C (0, 0) * (dec.decode s).toMatrix :=
      (decode_conj_syndromeProj_zero C dec hval).symm
    have hRs' : syndromeProj C s' =
        (dec.decode s').toMatrix * syndromeProj C (0, 0) * (dec.decode s').toMatrix :=
      (decode_conj_syndromeProj_zero C dec hval').symm
    have hOP : O * syndromeProj C (0, 0) = O := by
      calc
        O * syndromeProj C (0, 0)
          = (syndromeProj C (0, 0) * O * syndromeProj C (0, 0)) * syndromeProj C (0, 0) := by
            rw [hO]
        _ = syndromeProj C (0, 0) * O * (syndromeProj C (0, 0) * syndromeProj C (0, 0)) := by
            simp only [Matrix.mul_assoc]
        _ = O := by rw [hP2, hO]
    have hPO : syndromeProj C (0, 0) * O = O := by
      calc
        syndromeProj C (0, 0) * O
          = syndromeProj C (0, 0) * (syndromeProj C (0, 0) * O * syndromeProj C (0, 0)) := by
            rw [hO]
        _ = (syndromeProj C (0, 0) * syndromeProj C (0, 0)) * O * syndromeProj C (0, 0) := by
            simp only [Matrix.mul_assoc]
        _ = O := by rw [hP2, hO]
    have hinv := decode_toMatrix_mul_self C dec s
    have hinv' := decode_toMatrix_mul_self C dec s'
    have hLHS : bravyiXtilde C dec s₀ m f O * P.toMatrix * syndromeProj C s =
        ζ • ((dec.decode s').toMatrix * O * (dec.decode s).toMatrix) := by
      calc
        bravyiXtilde C dec s₀ m f O * P.toMatrix * syndromeProj C s
          = bravyiXtilde C dec s₀ m f O * (syndromeProj C s' * P.toMatrix) := by
            rw [Matrix.mul_assoc, hshift]
        _ = (bravyiXtilde C dec s₀ m f O * syndromeProj C s') * P.toMatrix :=
            (Matrix.mul_assoc _ _ _).symm
        _ = (syndromeProj C s' * ((dec.decode s').toMatrix * O * (dec.decode s').toMatrix) *
              syndromeProj C s') * P.toMatrix := by
            rw [bravyiXtilde_mul_syndromeProj]; simp [hmem']
        _ = syndromeProj C s' * ((dec.decode s').toMatrix * O * (dec.decode s').toMatrix) *
              (P.toMatrix * syndromeProj C s) := by
            rw [Matrix.mul_assoc _ (syndromeProj C s') P.toMatrix, ← hshift]
        _ = (dec.decode s').toMatrix * O *
              ((dec.decode s').toMatrix * P.toMatrix * (dec.decode s).toMatrix *
                syndromeProj C (0, 0)) * (dec.decode s).toMatrix := by
            rw [hRs', hRs]
            calc
              (dec.decode s').toMatrix * syndromeProj C (0, 0) * (dec.decode s').toMatrix *
                  ((dec.decode s').toMatrix * O * (dec.decode s').toMatrix) *
                  (P.toMatrix * ((dec.decode s).toMatrix * syndromeProj C (0, 0) *
                    (dec.decode s).toMatrix))
                = (dec.decode s').toMatrix *
                    (syndromeProj C (0, 0) *
                      ((dec.decode s').toMatrix * (dec.decode s').toMatrix) * O) *
                    ((dec.decode s').toMatrix * P.toMatrix * (dec.decode s).toMatrix *
                      syndromeProj C (0, 0)) * (dec.decode s).toMatrix := by
                    simp only [Matrix.mul_assoc]
              _ = (dec.decode s').toMatrix * O *
                    ((dec.decode s').toMatrix * P.toMatrix * (dec.decode s).toMatrix *
                      syndromeProj C (0, 0)) * (dec.decode s).toMatrix := by
                    rw [hinv', Matrix.mul_one, hPO]
        _ = (dec.decode s').toMatrix * O * (ζ • syndromeProj C (0, 0)) *
              (dec.decode s).toMatrix := by rw [hζL]
        _ = ζ • ((dec.decode s').toMatrix * O * (dec.decode s).toMatrix) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            rw [Matrix.mul_assoc (dec.decode s').toMatrix O (syndromeProj C (0, 0)), hOP]
    have hRHS : P.toMatrix * bravyiXtilde C dec s₀ m f O * syndromeProj C s =
        ζ • ((dec.decode s').toMatrix * O * (dec.decode s).toMatrix) := by
      calc
        P.toMatrix * bravyiXtilde C dec s₀ m f O * syndromeProj C s
          = P.toMatrix * (bravyiXtilde C dec s₀ m f O * syndromeProj C s) :=
            Matrix.mul_assoc _ _ _
        _ = P.toMatrix * (syndromeProj C s *
              ((dec.decode s).toMatrix * O * (dec.decode s).toMatrix) * syndromeProj C s) := by
            rw [bravyiXtilde_mul_syndromeProj]; simp [hmem]
        _ = (dec.decode s').toMatrix *
              ((dec.decode s').toMatrix * P.toMatrix * (dec.decode s).toMatrix *
                syndromeProj C (0, 0)) * O * (dec.decode s).toMatrix := by
            rw [hRs]
            calc
              P.toMatrix * ((dec.decode s).toMatrix * syndromeProj C (0, 0) *
                  (dec.decode s).toMatrix *
                  ((dec.decode s).toMatrix * O * (dec.decode s).toMatrix) *
                  ((dec.decode s).toMatrix * syndromeProj C (0, 0) * (dec.decode s).toMatrix))
                = ((dec.decode s').toMatrix * (dec.decode s').toMatrix) * P.toMatrix *
                    ((dec.decode s).toMatrix * syndromeProj C (0, 0) *
                      ((dec.decode s).toMatrix * (dec.decode s).toMatrix) * O *
                      ((dec.decode s).toMatrix * (dec.decode s).toMatrix) *
                      syndromeProj C (0, 0) * (dec.decode s).toMatrix) := by
                    rw [hinv', Matrix.one_mul]; simp only [Matrix.mul_assoc]
              _ = (dec.decode s').toMatrix *
                    ((dec.decode s').toMatrix * P.toMatrix * (dec.decode s).toMatrix *
                      syndromeProj C (0, 0)) *
                    (O * syndromeProj C (0, 0)) * (dec.decode s).toMatrix := by
                    rw [hinv, Matrix.mul_one, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
              _ = (dec.decode s').toMatrix *
                    ((dec.decode s').toMatrix * P.toMatrix * (dec.decode s).toMatrix *
                      syndromeProj C (0, 0)) * O * (dec.decode s).toMatrix := by rw [hOP]
        _ = (dec.decode s').toMatrix * (ζ • syndromeProj C (0, 0)) * O *
              (dec.decode s).toMatrix := by rw [hζL]
        _ = ζ • ((dec.decode s').toMatrix * O * (dec.decode s).toMatrix) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
            congr 1
            rw [Matrix.mul_assoc (dec.decode s').toMatrix (syndromeProj C (0, 0)) O, hPO]
    rw [hLHS, hRHS]
  · have hmem' : s' ∉ bravyiRset C s₀ m f := fun h ↦ hmem (hs'_mem.mp h)
    rw [Matrix.mul_assoc (bravyiXtilde C dec s₀ m f O), hshift, ← Matrix.mul_assoc,
      bravyiXtilde_mul_syndromeProj, Matrix.mul_assoc P.toMatrix, bravyiXtilde_mul_syndromeProj]
    simp [hmem, hmem']

private lemma bravyiXtilde_comm_bohrJump {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ m f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) {dec : CSSPauliDecoder C}
    (hbar : dec.HasEnergyBarrier s₀ (m + f))
    {O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hO : syndromeProj C (0, 0) * O * syndromeProj C (0, 0) = O)
    {s : (rowZ → ZMod 2) × (rowX → ZMod 2)} (hs : syndromeEnergy s < m) (a : α) (ω : ℤ) :
    bravyiXtilde C dec s₀ m f O * bohrJump bath a ω * syndromeProj C s =
      bohrJump bath a ω * bravyiXtilde C dec s₀ m f O * syndromeProj C s := by
  let X := bravyiXtilde C dec s₀ m f O
  have hsE : energyProj C (syndromeEnergy s : ℤ) * syndromeProj C s = syndromeProj C s := by
    rw [energyProj_mul_syndromeProj]; simp
  have hE : bohrJump bath a ω * syndromeProj C s =
      energyProj C ((syndromeEnergy s : ℤ) - ω) * bath.jumpOp a * syndromeProj C s := by
    calc
      bohrJump bath a ω * syndromeProj C s
        = (bohrJump bath a ω * energyProj C (syndromeEnergy s : ℤ)) * syndromeProj C s := by
          rw [Matrix.mul_assoc, hsE]
      _ = energyProj C ((syndromeEnergy s : ℤ) - ω) * bath.jumpOp a *
            (energyProj C (syndromeEnergy s : ℤ) * syndromeProj C s) := by
          rw [bohrJump_mul_energyProj, Matrix.mul_assoc]
      _ = energyProj C ((syndromeEnergy s : ℤ) - ω) * bath.jumpOp a * syndromeProj C s := by
          rw [hsE]
  have hsE' : energyProj C (syndromeEnergy s : ℤ) * (X * syndromeProj C s) =
      X * syndromeProj C s := by
    rw [← Matrix.mul_assoc, ← bravyiXtilde_comm_energyProj, Matrix.mul_assoc, hsE]
  have hE' : bohrJump bath a ω * X * syndromeProj C s =
      energyProj C ((syndromeEnergy s : ℤ) - ω) * (bath.jumpOp a * X * syndromeProj C s) := by
    calc
      bohrJump bath a ω * X * syndromeProj C s
        = bohrJump bath a ω * (X * syndromeProj C s) := Matrix.mul_assoc _ _ _
      _ = (bohrJump bath a ω * energyProj C (syndromeEnergy s : ℤ)) * (X * syndromeProj C s) := by
          rw [Matrix.mul_assoc, hsE']
      _ = energyProj C ((syndromeEnergy s : ℤ) - ω) * bath.jumpOp a *
            (energyProj C (syndromeEnergy s : ℤ) * (X * syndromeProj C s)) := by
          rw [bohrJump_mul_energyProj, Matrix.mul_assoc]
      _ = energyProj C ((syndromeEnergy s : ℤ) - ω) * (bath.jumpOp a * X * syndromeProj C s) := by
          rw [hsE']; simp only [Matrix.mul_assoc]
  have hLHS : X * bohrJump bath a ω * syndromeProj C s =
      energyProj C ((syndromeEnergy s : ℤ) - ω) * (X * bath.jumpOp a * syndromeProj C s) := by
    calc
      X * bohrJump bath a ω * syndromeProj C s
        = X * (bohrJump bath a ω * syndromeProj C s) := Matrix.mul_assoc _ _ _
      _ = (X * energyProj C ((syndromeEnergy s : ℤ) - ω)) * (bath.jumpOp a * syndromeProj C s) := by
          rw [hE]; simp only [Matrix.mul_assoc]
      _ = energyProj C ((syndromeEnergy s : ℤ) - ω) * (X * bath.jumpOp a * syndromeProj C s) := by
          dsimp only [X]
          rw [bravyiXtilde_comm_energyProj]; simp only [Matrix.mul_assoc]
  rw [hLHS, hE']
  congr 1
  rw [bath.jumpOp_eq_pauliSum a, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  congr 1
  exact bravyiXtilde_comm_pauli hbar hO hs (bath.pauli_weight_le a P hP)
    (bath.pauli_energy_le a P hP)

private lemma heisenbergGen_bravyiXtilde_mul_low {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ m f : ℕ}
    {hMax : ℝ} {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    {dec : CSSPauliDecoder C} (hbar : dec.HasEnergyBarrier s₀ (m + f))
    {O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hO : syndromeProj C (0, 0) * O * syndromeProj C (0, 0) = O)
    {s : (rowZ → ZMod 2) × (rowX → ZMod 2)} (hs : syndromeEnergy s < m) :
    heisenbergGen bath (bravyiXtilde C dec s₀ m f O) * syndromeProj C s = 0 := by
  let X := bravyiXtilde C dec s₀ m f O
  have hO' : syndromeProj C (0, 0) * Oᴴ * syndromeProj C (0, 0) = Oᴴ := by
    have h := congrArg Matrix.conjTranspose hO
    simpa [Matrix.conjTranspose_mul, (syndromeProj_isHermitian C (0, 0)).eq,
      Matrix.mul_assoc] using h
  have hcomm_adj : ∀ (a : α) (ω : ℤ),
      energyProj C (syndromeEnergy s : ℤ) * (bohrJump bath a ω)ᴴ * X =
        energyProj C (syndromeEnergy s : ℤ) * X * (bohrJump bath a ω)ᴴ := by
    intro a ω
    simp only [energyProj_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    have hs'_lt : syndromeEnergy s' < m := by
      have heq := (Finset.mem_filter.mp hs').2; omega
    have hc := congrArg Matrix.conjTranspose
      (bravyiXtilde_comm_bohrJump bath hbar hO' hs'_lt a ω)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, (syndromeProj_isHermitian C s').eq, bravyiXtilde_conj,
      Matrix.conjTranspose_conjTranspose] at hc
    simpa [X, Matrix.mul_assoc] using hc
  simp only [heisenbergGen, bravyiXtilde_comm_H, smul_zero, zero_add, Finset.sum_mul,
    Matrix.smul_mul]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun ω _ ↦ ?_
  have h1 : (bohrJump bath a ω)ᴴ * X * bohrJump bath a ω * syndromeProj C s =
      (bohrJump bath a ω)ᴴ * bohrJump bath a ω * X * syndromeProj C s := by
    calc
      (bohrJump bath a ω)ᴴ * X * bohrJump bath a ω * syndromeProj C s
        = (bohrJump bath a ω)ᴴ * (X * bohrJump bath a ω * syndromeProj C s) := by
          simp only [Matrix.mul_assoc]
      _ = (bohrJump bath a ω)ᴴ * (bohrJump bath a ω * X * syndromeProj C s) := by
          rw [bravyiXtilde_comm_bohrJump bath hbar hO hs a ω]
      _ = (bohrJump bath a ω)ᴴ * bohrJump bath a ω * X * syndromeProj C s := by
          simp only [Matrix.mul_assoc]
  have h2 : (bohrJump bath a ω)ᴴ * X * bohrJump bath a ω * syndromeProj C s =
      X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * syndromeProj C s := by
    have hsE : energyProj C (syndromeEnergy s : ℤ) * syndromeProj C s = syndromeProj C s := by
      rw [energyProj_mul_syndromeProj]; simp
    have hEA : energyProj C (syndromeEnergy s : ℤ) * (bohrJump bath a ω)ᴴ *
          energyProj C ((syndromeEnergy s : ℤ) - ω) =
        (bohrJump bath a ω)ᴴ * energyProj C ((syndromeEnergy s : ℤ) - ω) := by
      rw [bohrJump_conjTranspose, Matrix.mul_assoc (energyProj C (syndromeEnergy s : ℤ)),
        bohrJump_mul_energyProj]
      have hsub : ((syndromeEnergy s : ℤ) - ω) - (-ω) = (syndromeEnergy s : ℤ) := by omega
      rw [hsub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, energyProj_mul]; simp
    have hAE : bohrJump bath a ω * syndromeProj C s =
        energyProj C ((syndromeEnergy s : ℤ) - ω) * (bohrJump bath a ω * syndromeProj C s) := by
      calc
        bohrJump bath a ω * syndromeProj C s
          = (bohrJump bath a ω * energyProj C (syndromeEnergy s : ℤ)) * syndromeProj C s := by
            rw [Matrix.mul_assoc, hsE]
        _ = energyProj C ((syndromeEnergy s : ℤ) - ω) * bath.jumpOp a *
              energyProj C (syndromeEnergy s : ℤ) * syndromeProj C s := by
            rw [bohrJump_mul_energyProj]
        _ = energyProj C ((syndromeEnergy s : ℤ) - ω) *
              (energyProj C ((syndromeEnergy s : ℤ) - ω) * bath.jumpOp a *
                energyProj C (syndromeEnergy s : ℤ) * syndromeProj C s) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, energyProj_mul]; simp
        _ = energyProj C ((syndromeEnergy s : ℤ) - ω) *
              (bohrJump bath a ω * syndromeProj C s) := by
            rw [← bohrJump_mul_energyProj, Matrix.mul_assoc, hsE]
    calc
      (bohrJump bath a ω)ᴴ * X * bohrJump bath a ω * syndromeProj C s
        = (bohrJump bath a ω)ᴴ * X *
            (energyProj C ((syndromeEnergy s : ℤ) - ω) *
              (bohrJump bath a ω * syndromeProj C s)) := by
          rw [Matrix.mul_assoc ((bohrJump bath a ω)ᴴ * X), ← hAE]
      _ = ((bohrJump bath a ω)ᴴ * energyProj C ((syndromeEnergy s : ℤ) - ω)) *
            (X * (bohrJump bath a ω * syndromeProj C s)) := by
          dsimp only [X]
          rw [Matrix.mul_assoc (bohrJump bath a ω)ᴴ,
            ← Matrix.mul_assoc (bravyiXtilde C dec s₀ m f O), bravyiXtilde_comm_energyProj]
          simp only [Matrix.mul_assoc]
      _ = (energyProj C (syndromeEnergy s : ℤ) * (bohrJump bath a ω)ᴴ *
            energyProj C ((syndromeEnergy s : ℤ) - ω)) *
            (X * (bohrJump bath a ω * syndromeProj C s)) := by rw [hEA]
      _ = (energyProj C (syndromeEnergy s : ℤ) * (bohrJump bath a ω)ᴴ * X) *
            (energyProj C ((syndromeEnergy s : ℤ) - ω) *
              (bohrJump bath a ω * syndromeProj C s)) := by
          dsimp only [X]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (energyProj C ((syndromeEnergy s : ℤ) - ω)),
            ← bravyiXtilde_comm_energyProj]
          simp only [Matrix.mul_assoc]
      _ = (energyProj C (syndromeEnergy s : ℤ) * X * (bohrJump bath a ω)ᴴ) *
            (bohrJump bath a ω * syndromeProj C s) := by rw [hcomm_adj a ω, ← hAE]
      _ = X * (energyProj C (syndromeEnergy s : ℤ) * (bohrJump bath a ω)ᴴ *
            energyProj C ((syndromeEnergy s : ℤ) - ω)) *
            (bohrJump bath a ω * syndromeProj C s) := by
          conv_lhs => rw [hAE]
          dsimp only [X]
          rw [← bravyiXtilde_comm_energyProj]
          simp only [Matrix.mul_assoc]
      _ = X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * syndromeProj C s := by
          rw [hEA, Matrix.mul_assoc X, Matrix.mul_assoc ((bohrJump bath a ω)ᴴ), ← hAE]
          simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul]
  change (bath.rate a ω : ℂ) •
      ((bohrJump bath a ω)ᴴ * X * bohrJump bath a ω * syndromeProj C s -
        (1 / 2 : ℂ) • (X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * syndromeProj C s +
          (bohrJump bath a ω)ᴴ * bohrJump bath a ω * X * syndromeProj C s)) = 0
  rw [← h1, ← h2, ← two_smul ℂ, smul_smul]
  norm_num

private lemma heisenbergGen_bravyiXtilde_compress {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ m f : ℕ}
    {hMax : ℝ} {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    {dec : CSSPauliDecoder C} (hbar : dec.HasEnergyBarrier s₀ (m + f))
    {O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hO : syndromeProj C (0, 0) * O * syndromeProj C (0, 0) = O) :
    heisenbergGen bath (bravyiXtilde C dec s₀ m f O) =
      highEnergyProj C m * heisenbergGen bath (bravyiXtilde C dec s₀ m f O) *
        highEnergyProj C m := by
  classical
  have hcompl : (1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) - highEnergyProj C m =
      ∑ s ∈ Finset.univ.filter (fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦
        syndromeEnergy s < m), syndromeProj C s := by
    rw [← sum_syndromeProj C, highEnergyProj_eq_sum]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦ m ≤ syndromeEnergy s)
      (fun s ↦ syndromeProj C s)
    have hlt_eq : (Finset.univ.filter fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦
        ¬ m ≤ syndromeEnergy s) =
        Finset.univ.filter fun s ↦ syndromeEnergy s < m := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hlt_eq] at hpart
    rw [← hpart]; abel
  have hright : ∀ O', syndromeProj C (0, 0) * O' * syndromeProj C (0, 0) = O' →
      heisenbergGen bath (bravyiXtilde C dec s₀ m f O') * highEnergyProj C m =
        heisenbergGen bath (bravyiXtilde C dec s₀ m f O') := by
    intro O' hO'
    have hzero : heisenbergGen bath (bravyiXtilde C dec s₀ m f O') * (1 - highEnergyProj C m) =
        0 := by
      rw [hcompl, Finset.mul_sum]
      exact Finset.sum_eq_zero fun s hs ↦
        heisenbergGen_bravyiXtilde_mul_low bath hbar hO' (Finset.mem_filter.mp hs).2
    rw [Matrix.mul_sub, Matrix.mul_one] at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hL_conj : ∀ Y, (heisenbergGen bath Y)ᴴ = heisenbergGen bath (Yᴴ) := fun Y ↦ by
    simp only [heisenbergGen, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      (cssHamiltonian_isHermitian C).eq, Matrix.conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
    congr 1
    · rw [neg_smul, ← smul_neg, neg_sub]
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [Matrix.mul_assoc, add_comm]
  have hO' : syndromeProj C (0, 0) * Oᴴ * syndromeProj C (0, 0) = Oᴴ := by
    have h := congrArg Matrix.conjTranspose hO
    simpa [Matrix.conjTranspose_mul, (syndromeProj_isHermitian C (0, 0)).eq,
      Matrix.mul_assoc] using h
  have hleft : highEnergyProj C m * heisenbergGen bath (bravyiXtilde C dec s₀ m f O) =
      heisenbergGen bath (bravyiXtilde C dec s₀ m f O) := by
    have h := congrArg Matrix.conjTranspose (hright (Oᴴ) hO')
    rw [Matrix.conjTranspose_mul, (highEnergyProj_isHermitian C m).eq, hL_conj, bravyiXtilde_conj,
      Matrix.conjTranspose_conjTranspose] at h
    exact h
  rw [hleft, hright O hO]

private lemma heisenbergGen_bravyiXtilde_norm {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ m f : ℕ}
    {hMax : ℝ} {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    (dec : CSSPauliDecoder C) (hhMax : 0 ≤ hMax)
    {O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hO : ‖O‖ ≤ 1) :
    ‖heisenbergGen bath (bravyiXtilde C dec s₀ m f O)‖ ≤
      2 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ) := by
  let X := bravyiXtilde C dec s₀ m f O
  have hXn : ‖X‖ ≤ 1 := bravyiXtilde_norm C dec s₀ m f hO
  simp only [heisenbergGen, bravyiXtilde_comm_H, smul_zero, zero_add]
  have hcard_Icc : (Finset.Icc (-(f : ℤ)) (f : ℤ)).card = 2 * f + 1 := by
    rw [Int.card_Icc]; omega
  calc
    ‖∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
        (bath.rate a ω : ℂ) •
          ((bohrJump bath a ω)ᴴ * X * bohrJump bath a ω -
            (1 / 2 : ℂ) • (X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
              ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * X))‖
      ≤ ∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
          ‖(bath.rate a ω : ℂ) •
            ((bohrJump bath a ω)ᴴ * X * bohrJump bath a ω -
              (1 / 2 : ℂ) • (X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
                ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * X))‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _a : α, ∑ _ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ), (hMax * 2) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun ω _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (bath.rate_nonneg a ω)]
        have hA : ‖bohrJump bath a ω‖ ≤ 1 := bohrJump_norm_le_one bath a ω
        have hA' : ‖(bohrJump bath a ω)ᴴ‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]; exact hA
        have hAA : ‖(bohrJump bath a ω)ᴴ * bohrJump bath a ω‖ ≤ 1 :=
          le_trans (Matrix.l2_opNorm_mul _ _)
            (by simpa using mul_le_mul hA' hA (norm_nonneg _) zero_le_one)
        have ht1 : ‖(bohrJump bath a ω)ᴴ * X * bohrJump bath a ω‖ ≤ 1 := by
          calc
            ‖(bohrJump bath a ω)ᴴ * X * bohrJump bath a ω‖
              ≤ ‖(bohrJump bath a ω)ᴴ * X‖ * ‖bohrJump bath a ω‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ (‖(bohrJump bath a ω)ᴴ‖ * ‖X‖) * ‖bohrJump bath a ω‖ :=
                mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
            _ ≤ (1 * 1) * 1 :=
                mul_le_mul (mul_le_mul hA' hXn (norm_nonneg _) zero_le_one) hA (norm_nonneg _)
                  (by positivity)
            _ = 1 := by ring
        have ht2 : ‖X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω)‖ ≤ 1 :=
          le_trans (Matrix.l2_opNorm_mul _ _)
            (by simpa using mul_le_mul hXn hAA (norm_nonneg _) zero_le_one)
        have ht3 : ‖((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * X‖ ≤ 1 :=
          le_trans (Matrix.l2_opNorm_mul _ _)
            (by simpa using mul_le_mul hAA hXn (norm_nonneg _) zero_le_one)
        have hsub : ‖(bohrJump bath a ω)ᴴ * X * bohrJump bath a ω -
            (1 / 2 : ℂ) • (X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
              ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * X)‖ ≤ 2 := by
          have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
          calc
            ‖(bohrJump bath a ω)ᴴ * X * bohrJump bath a ω -
                (1 / 2 : ℂ) • (X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
                  ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * X)‖
              ≤ ‖(bohrJump bath a ω)ᴴ * X * bohrJump bath a ω‖ +
                  ‖(1 / 2 : ℂ) • (X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
                    ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * X)‖ := norm_sub_le _ _
            _ ≤ 1 + (1 / 2 : ℝ) * (1 + 1) := by
                rw [norm_smul, hhalf]
                exact add_le_add ht1 (mul_le_mul_of_nonneg_left
                  (le_trans (norm_add_le _ _) (add_le_add ht2 ht3)) (by positivity))
            _ = 2 := by ring
        exact mul_le_mul (bath.rate_le a ω) hsub (norm_nonneg _) hhMax
    _ = 2 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, hcard_Icc, nsmul_eq_mul]; ring

private lemma trace_bravyiXtilde_eq (C : CSSCode rowX rowZ Q) (dec : CSSPauliDecoder C)
    (s₀ m f : ℕ) (O ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    (bravyiXtilde C dec s₀ m f O * ρ).trace = (O * bravyiPhitilde C dec s₀ m f ρ).trace := by
  simp only [bravyiXtilde, bravyiPhitilde, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [decode_toMatrix_isHermitian]
  calc
    (syndromeProj C s * ((dec.decode s).toMatrix * O * (dec.decode s).toMatrix) *
        syndromeProj C s * ρ).trace
      = ((syndromeProj C s * (dec.decode s).toMatrix) *
          (O * (dec.decode s).toMatrix * syndromeProj C s * ρ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((O * (dec.decode s).toMatrix * syndromeProj C s * ρ) *
          (syndromeProj C s * (dec.decode s).toMatrix)).trace := Matrix.trace_mul_comm _ _
    _ = (O * ((dec.decode s).toMatrix * syndromeProj C s * ρ * syndromeProj C s *
          (dec.decode s).toMatrix)).trace := by simp only [Matrix.mul_assoc]

private lemma bravyi_mvt_bound {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ m f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    {dec : CSSPauliDecoder C} (hbar : dec.HasEnergyBarrier s₀ (m + f))
    {ρ₀ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀)
    (hcode : syndromeProj C (0, 0) * ρ₀ * syndromeProj C (0, 0) = ρ₀)
    {t : ℝ} (ht : 0 ≤ t) (hhMax : 0 ≤ hMax)
    {O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hO : syndromeProj C (0, 0) * O * syndromeProj C (0, 0) = O) (hOnorm : ‖O‖ ≤ 1) :
    ‖(bravyiXtilde C dec s₀ m f O * evolveState bath ρ₀ t).trace - (O * ρ₀).trace‖ ≤
      (2 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ) *
        (highEnergyProj C m * NormedSpace.exp (-(β • cssHamiltonian C))).trace.re) * t := by
  let X := bravyiXtilde C dec s₀ m f O
  let B : ℝ := 2 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ) *
    (highEnergyProj C m * NormedSpace.exp (-(β • cssHamiltonian C))).trace.re
  have hP2 : syndromeProj C (0, 0) * syndromeProj C (0, 0) = syndromeProj C (0, 0) := by
    rw [syndromeProj_mul]; simp
  have hdec0 : (dec.decode ((0 : rowZ → ZMod 2), (0 : rowX → ZMod 2))).toMatrix = 1 := by
    rw [dec.decode_zero, PauliOp.toMatrix_one]
  have htrace_init : (X * ρ₀).trace = (O * ρ₀).trace := by
    have hρP : ρ₀ * syndromeProj C (0, 0) = ρ₀ := by
      calc
        ρ₀ * syndromeProj C (0, 0)
          = (syndromeProj C (0, 0) * ρ₀ * syndromeProj C (0, 0)) * syndromeProj C (0, 0) := by
            rw [hcode]
        _ = syndromeProj C (0, 0) * ρ₀ * (syndromeProj C (0, 0) * syndromeProj C (0, 0)) := by
            simp only [Matrix.mul_assoc]
        _ = ρ₀ := by rw [hP2, hcode]
    have hprod : X * ρ₀ = O * ρ₀ := by
      calc
        X * ρ₀ = X * (syndromeProj C (0, 0) * ρ₀ * syndromeProj C (0, 0)) := by rw [hcode]
        _ = (X * syndromeProj C (0, 0)) * (ρ₀ * syndromeProj C (0, 0)) := by
            simp only [Matrix.mul_assoc]
        _ = (syndromeProj C (0, 0) *
              ((dec.decode (0, 0)).toMatrix * O * (dec.decode (0, 0)).toMatrix) *
              syndromeProj C (0, 0)) * (ρ₀ * syndromeProj C (0, 0)) := by
            rw [bravyiXtilde_mul_syndromeProj]; simp [bravyiRset_zero_mem]
        _ = O * (ρ₀ * syndromeProj C (0, 0)) := by
            rw [hdec0, Matrix.one_mul, Matrix.mul_one, hO]
        _ = O * ρ₀ := by rw [hρP]
    rw [hprod]
  let evOC : (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →L[ℂ] Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) →L[ℂ]
      ℂ :=
    ({ toFun := fun T ↦ (X * T ρ₀).trace
       map_add' := fun T₁ T₂ ↦ by simp [Matrix.mul_add, Matrix.trace_add]
       map_smul' := fun c T ↦ by
         simp only [RingHom.id_apply, smul_apply, Matrix.mul_smul, Matrix.trace_smul] } :
      (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →L[ℂ]
        Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) →ₗ[ℂ] ℂ).toContinuousLinearMap
  let evO := evOC.restrictScalars ℝ
  let φ : ℝ → ℂ := fun u ↦ (X * evolveState bath ρ₀ u).trace
  have hderiv : ∀ u : ℝ, HasDerivAt φ
      (heisenbergGen bath X * evolveState bath ρ₀ u).trace u := fun u ↦ by
    have hmem : u • masterGen bath ∈ Metric.eball (0 : _)
        (NormedSpace.expSeries ℝ (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →L[ℂ]
          Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact Metric.mem_eball.mpr (edist_lt_top _ _)
    have h1 : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • masterGen bath))
        (masterGen bath * NormedSpace.exp (u • masterGen bath)) u :=
      hasDerivAt_exp_smul_const_of_mem_ball' (masterGen bath) u hmem
    have h2 : HasDerivAt (fun v : ℝ ↦ evO (NormedSpace.exp (v • masterGen bath)))
        (evO (masterGen bath * NormedSpace.exp (u • masterGen bath))) u :=
      HasFDerivAt.comp_hasDerivAt u evO.hasFDerivAt h1
    have hφ_eq : (fun v : ℝ ↦ evO (NormedSpace.exp (v • masterGen bath))) = φ := rfl
    have hev_eq : evO (masterGen bath * NormedSpace.exp (u • masterGen bath)) =
        (heisenbergGen bath X * evolveState bath ρ₀ u).trace := by
      change (X * masterGen bath (evolveState bath ρ₀ u)).trace =
        (heisenbergGen bath X * evolveState bath ρ₀ u).trace
      exact trace_mul_masterGen bath X (evolveState bath ρ₀ u)
    rwa [hφ_eq, hev_eq] at h2
  have hbound_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖(heisenbergGen bath X * evolveState bath ρ₀ u).trace‖ ≤ B := by
    intro u hu
    let Qm := highEnergyProj C m
    let ρu := evolveState bath ρ₀ u
    have hρu_pos : ρu.PosSemidef := evolveState_posSemidef bath hρ₀.posSemidef hu.1
    have hQρQ_pos : (Qm * ρu * Qm).PosSemidef := by
      have := hρu_pos.mul_mul_conjTranspose_same Qm
      rwa [(highEnergyProj_isHermitian C m).eq] at this
    have htr_eq : (heisenbergGen bath X * ρu).trace =
        (heisenbergGen bath X * (Qm * ρu * Qm)).trace := by
      have hcomp := heisenbergGen_bravyiXtilde_compress bath hbar hO
      calc
        (heisenbergGen bath X * ρu).trace
          = (Qm * heisenbergGen bath X * Qm * ρu).trace := by rw [← hcomp]
        _ = (Qm * (heisenbergGen bath X * Qm * ρu)).trace := by simp only [Matrix.mul_assoc]
        _ = (heisenbergGen bath X * Qm * ρu * Qm).trace := Matrix.trace_mul_comm _ _
        _ = (heisenbergGen bath X * (Qm * ρu * Qm)).trace := by simp only [Matrix.mul_assoc]
    have hle_gibbs : (Qm * ρu * Qm).trace.re ≤
        (Qm * NormedSpace.exp (-(β • cssHamiltonian C))).trace.re := by
      have hdiff_pos : (NormedSpace.exp (-(β • cssHamiltonian C)) - ρu).PosSemidef :=
        evolveState_le_gibbs bath hρ₀ hcode hu.1
      have hQdiff_pos :
          (Qm * (NormedSpace.exp (-(β • cssHamiltonian C)) - ρu) * Qm).PosSemidef := by
        have := hdiff_pos.mul_mul_conjTranspose_same Qm
        rwa [(highEnergyProj_isHermitian C m).eq] at this
      have htr_nonneg :
          0 ≤ (Qm * (NormedSpace.exp (-(β • cssHamiltonian C)) - ρu) * Qm).trace.re :=
        (Complex.nonneg_iff.mp hQdiff_pos.trace_nonneg).1
      have htr_G : (Qm * NormedSpace.exp (-(β • cssHamiltonian C)) * Qm).trace =
          (Qm * NormedSpace.exp (-(β • cssHamiltonian C))).trace := by
        rw [Matrix.trace_mul_cycle, highEnergyProj_mul_self]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, htr_G] at htr_nonneg
      linarith
    have htr_nonneg_u : 0 ≤ (Qm * ρu * Qm).trace.re :=
      (Complex.nonneg_iff.mp hQρQ_pos.trace_nonneg).1
    rw [htr_eq]
    calc
      ‖(heisenbergGen bath X * (Qm * ρu * Qm)).trace‖
        ≤ ‖heisenbergGen bath X‖ * (Qm * ρu * Qm).trace.re :=
          trace_norm_mul_posSemidef_le _ hQρQ_pos
      _ ≤ (2 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ)) *
            (Qm * NormedSpace.exp (-(β • cssHamiltonian C))).trace.re :=
          mul_le_mul (heisenbergGen_bravyiXtilde_norm bath dec hhMax hOnorm) hle_gibbs
            htr_nonneg_u (by positivity)
      _ = B := rfl
  have h0 : φ 0 = (O * ρ₀).trace := by
    have hev0 : evolveState bath ρ₀ 0 = ρ₀ := evolveState_zero bath ρ₀
    simp only [φ, hev0]
    exact htrace_init
  have hmvt_raw := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hderiv u).hasDerivWithinAt) hbound_deriv (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rw [h0, sub_zero, Real.norm_of_nonneg ht] at hmvt_raw
  exact hmvt_raw

/-- **Bravyi–Haah (2013) Section V.B Partial Self-Correction Memory Bound** (`arXiv:2510.09218`,
Appendix A, Eq. (455)): if a CSS Pauli decoder `dec` has `s₀`-local energy barrier `m + f`, then
under any local Davies thermal bath `bath` (locality `s₀`, max energy shift `f`, max rate `hMax`),
every code-space density matrix `ρ₀` satisfies
`‖ρ₀ - Φ_ec(ρ(t))‖₁ ≤ 4 (2 f + 1) hMax |α| t · Re Tr(Q_m exp (-β H_C))` for all `t ≥ 0`. -/
theorem bravyi_haah_memory_error_bound {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    (dec : CSSPauliDecoder C) {m : ℕ} (hbar : dec.HasEnergyBarrier s₀ (m + f))
    {ρ₀ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀)
    (hcode : syndromeProj C (0, 0) * ρ₀ * syndromeProj C (0, 0) = ρ₀)
    {t : ℝ} (ht : 0 ≤ t) (hhMax : 0 ≤ hMax) :
    (ρ₀ - recoveryMap C dec (evolveState bath ρ₀ t)).traceNorm ≤
      4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ) * t *
        (highEnergyProj C m * NormedSpace.exp (-(β • cssHamiltonian C))).trace.re := by
  let B : ℝ := 2 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ) *
    (highEnergyProj C m * NormedSpace.exp (-(β • cssHamiltonian C))).trace.re
  let ρt := evolveState bath ρ₀ t
  have hP2 : syndromeProj C (0, 0) * syndromeProj C (0, 0) = syndromeProj C (0, 0) := by
    rw [syndromeProj_mul]; simp
  have hPn : ‖syndromeProj C (0, 0)‖ ≤ 1 :=
    norm_proj_le_one (syndromeProj_isHermitian C (0, 0)) hP2
  have hcommL_valid : ∀ s, (∃ E : PauliOp Q, pauliSyndrome C E = s) →
      syndromeProj C (0, 0) * ((dec.decode s).toMatrix * syndromeProj C s) =
        (dec.decode s).toMatrix * syndromeProj C s := fun s hval ↦ by
    have h1 := pauli_mul_syndromeProj C (dec.decode s) s
    rw [pauliSyndrome_decode_of_valid C dec hval] at h1
    have hss : s + s = ((0 : rowZ → ZMod 2), (0 : rowX → ZMod 2)) := by
      ext i <;> simp [zmod2_add_self₆]
    rw [hss] at h1
    rw [h1, ← Matrix.mul_assoc, hP2]
  have hpart1 : (bravyiPhitilde C dec s₀ m f ρt - ρ₀).traceNorm ≤ B * t := by
    obtain ⟨U, hU, hmax, _⟩ :=
      Matrix.traceNorm_eq_max_re_trace (bravyiPhitilde C dec s₀ m f ρt - ρ₀)
    let O : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
      syndromeProj C (0, 0) * Uᴴ * syndromeProj C (0, 0)
    have hO_code : syndromeProj C (0, 0) * O * syndromeProj C (0, 0) = O := by
      simp only [O]
      calc
        syndromeProj C (0, 0) * (syndromeProj C (0, 0) * Uᴴ * syndromeProj C (0, 0)) *
            syndromeProj C (0, 0)
          = (syndromeProj C (0, 0) * syndromeProj C (0, 0)) * Uᴴ *
              (syndromeProj C (0, 0) * syndromeProj C (0, 0)) := by simp only [Matrix.mul_assoc]
        _ = syndromeProj C (0, 0) * Uᴴ * syndromeProj C (0, 0) := by rw [hP2]
    have hO_norm : ‖O‖ ≤ 1 := by
      have hUn : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitary_le_one hU
      calc
        ‖syndromeProj C (0, 0) * Uᴴ * syndromeProj C (0, 0)‖
          ≤ ‖syndromeProj C (0, 0) * Uᴴ‖ * ‖syndromeProj C (0, 0)‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖syndromeProj C (0, 0)‖ * ‖Uᴴ‖) * ‖syndromeProj C (0, 0)‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 :=
            mul_le_mul (mul_le_mul hPn hUn (norm_nonneg _) zero_le_one) hPn (norm_nonneg _)
              (by positivity)
        _ = 1 := by ring
    have hΦ_code : syndromeProj C (0, 0) * bravyiPhitilde C dec s₀ m f ρt *
        syndromeProj C (0, 0) = bravyiPhitilde C dec s₀ m f ρt := by
      simp only [bravyiPhitilde, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hval : ∃ E : PauliOp Q, pauliSyndrome C E = s
      · have hcommL := hcommL_valid s hval
        have hcommR : (syndromeProj C s * (dec.decode s).toMatrixᴴ) * syndromeProj C (0, 0) =
            syndromeProj C s * (dec.decode s).toMatrixᴴ := by
          have h := congrArg Matrix.conjTranspose hcommL
          simpa [Matrix.conjTranspose_mul, (syndromeProj_isHermitian C _).eq,
            Matrix.mul_assoc] using h
        calc
          syndromeProj C (0, 0) * ((dec.decode s).toMatrix * syndromeProj C s * ρt *
              syndromeProj C s * (dec.decode s).toMatrixᴴ) * syndromeProj C (0, 0)
            = (syndromeProj C (0, 0) * ((dec.decode s).toMatrix * syndromeProj C s)) * ρt *
                ((syndromeProj C s * (dec.decode s).toMatrixᴴ) * syndromeProj C (0, 0)) := by
              simp only [Matrix.mul_assoc]
          _ = (dec.decode s).toMatrix * syndromeProj C s * ρt *
                syndromeProj C s * (dec.decode s).toMatrixᴴ := by
              rw [hcommL, hcommR]; simp only [Matrix.mul_assoc]
      · rw [syndromeProj_eq_zero_of_invalid C hval]; simp
    have htr_eq : (Uᴴ * (bravyiPhitilde C dec s₀ m f ρt - ρ₀)).trace =
        (bravyiXtilde C dec s₀ m f O * ρt).trace - (O * ρ₀).trace := by
      rw [trace_bravyiXtilde_eq, ← Matrix.trace_sub, ← Matrix.mul_sub]
      have hdiff_code : syndromeProj C (0, 0) * (bravyiPhitilde C dec s₀ m f ρt - ρ₀) *
          syndromeProj C (0, 0) = bravyiPhitilde C dec s₀ m f ρt - ρ₀ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hΦ_code, hcode]
      calc
        (Uᴴ * (bravyiPhitilde C dec s₀ m f ρt - ρ₀)).trace
          = (Uᴴ * (syndromeProj C (0, 0) * (bravyiPhitilde C dec s₀ m f ρt - ρ₀) *
              syndromeProj C (0, 0))).trace := by rw [hdiff_code]
        _ = ((Uᴴ * syndromeProj C (0, 0) * (bravyiPhitilde C dec s₀ m f ρt - ρ₀)) *
              syndromeProj C (0, 0)).trace := by simp only [Matrix.mul_assoc]
        _ = (syndromeProj C (0, 0) *
              (Uᴴ * syndromeProj C (0, 0) * (bravyiPhitilde C dec s₀ m f ρt - ρ₀))).trace :=
            Matrix.trace_mul_comm _ _
        _ = (O * (bravyiPhitilde C dec s₀ m f ρt - ρ₀)).trace := by
            simp only [O, Matrix.mul_assoc]
    rw [← hmax, htr_eq]
    exact le_trans (Complex.re_le_norm _)
      (bravyi_mvt_bound bath hbar hρ₀ hcode ht hhMax hO_code hO_norm)
  have hpart2 : (recoveryMap C dec ρt - bravyiPhitilde C dec s₀ m f ρt).traceNorm ≤ B * t := by
    have hρt_pos : ρt.PosSemidef := evolveState_posSemidef bath hρ₀.posSemidef ht
    have hdiff_eq : recoveryMap C dec ρt - bravyiPhitilde C dec s₀ m f ρt =
        ∑ s ∈ (bravyiRset C s₀ m f)ᶜ,
          (dec.decode s).toMatrix * syndromeProj C s * ρt * syndromeProj C s *
            (dec.decode s).toMatrixᴴ := by
      simp only [recoveryMap, bravyiPhitilde]
      have hadd := Finset.sum_add_sum_compl (bravyiRset C s₀ m f)
        (fun s ↦ (dec.decode s).toMatrix * syndromeProj C s * ρt * syndromeProj C s *
          (dec.decode s).toMatrixᴴ)
      rw [← hadd]; abel
    have hdiff_pos : (recoveryMap C dec ρt - bravyiPhitilde C dec s₀ m f ρt).PosSemidef := by
      rw [hdiff_eq]
      refine posSemidef_sum _ _ fun s _ ↦ ?_
      have h1 := hρt_pos.mul_mul_conjTranspose_same ((dec.decode s).toMatrix * syndromeProj C s)
      simpa [Matrix.conjTranspose_mul, (syndromeProj_isHermitian C s).eq,
        Matrix.mul_assoc] using h1
    rw [traceNorm_posSemidef hdiff_pos, Matrix.trace_sub, Complex.sub_re]
    have htr_rec : (recoveryMap C dec ρt).trace = 1 := by
      simp only [recoveryMap, Matrix.trace_sum]
      have hterm : ∀ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
          ((dec.decode s).toMatrix * syndromeProj C s * ρt * syndromeProj C s *
            (dec.decode s).toMatrixᴴ).trace = (syndromeProj C s * ρt).trace := fun s ↦ by
        calc
          ((dec.decode s).toMatrix * syndromeProj C s * ρt * syndromeProj C s *
              (dec.decode s).toMatrixᴴ).trace
            = ((dec.decode s).toMatrixᴴ *
                ((dec.decode s).toMatrix * syndromeProj C s * ρt * syndromeProj C s)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (((dec.decode s).toMatrixᴴ * (dec.decode s).toMatrix) *
                (syndromeProj C s * ρt * syndromeProj C s)).trace := by simp only [Matrix.mul_assoc]
          _ = (syndromeProj C s * ρt * syndromeProj C s).trace := by
              rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
          _ = (syndromeProj C s * (syndromeProj C s * ρt)).trace := Matrix.trace_mul_comm _ _
          _ = (syndromeProj C s * ρt).trace := by
              rw [← Matrix.mul_assoc, syndromeProj_mul]; simp
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_syndromeProj, Matrix.one_mul,
        trace_evolveState, hρ₀.trace_eq_one]
    have hP_code : syndromeProj C (0, 0) * syndromeProj C (0, 0) * syndromeProj C (0, 0) =
        syndromeProj C (0, 0) := by rw [hP2, hP2]
    have htr_Pρ₀ : (syndromeProj C (0, 0) * ρ₀).trace = 1 := by
      have h1 : syndromeProj C (0, 0) * ρ₀ = ρ₀ := by
        calc
          syndromeProj C (0, 0) * ρ₀
            = syndromeProj C (0, 0) * (syndromeProj C (0, 0) * ρ₀ * syndromeProj C (0, 0)) := by
              rw [hcode]
          _ = (syndromeProj C (0, 0) * syndromeProj C (0, 0)) * ρ₀ * syndromeProj C (0, 0) := by
              simp only [Matrix.mul_assoc]
          _ = ρ₀ := by rw [hP2, hcode]
      rw [h1, hρ₀.trace_eq_one]
    have htr_Φ : (bravyiPhitilde C dec s₀ m f ρt).trace =
        (bravyiXtilde C dec s₀ m f (syndromeProj C (0, 0)) * ρt).trace := by
      rw [trace_bravyiXtilde_eq]
      simp only [bravyiPhitilde, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hval : ∃ E : PauliOp Q, pauliSyndrome C E = s
      · calc
          ((dec.decode s).toMatrix * syndromeProj C s * ρt * syndromeProj C s *
              (dec.decode s).toMatrixᴴ).trace
            = ((syndromeProj C (0, 0) * ((dec.decode s).toMatrix * syndromeProj C s)) * ρt *
                syndromeProj C s * (dec.decode s).toMatrixᴴ).trace := by rw [hcommL_valid s hval]
          _ = (syndromeProj C (0, 0) * ((dec.decode s).toMatrix * syndromeProj C s * ρt *
                syndromeProj C s * (dec.decode s).toMatrixᴴ)).trace := by
              simp only [Matrix.mul_assoc]
      · rw [syndromeProj_eq_zero_of_invalid C hval]; simp
    rw [htr_rec, htr_Φ, ← htr_Pρ₀, ← Complex.sub_re]
    have hre_le : ((syndromeProj C (0, 0) * ρ₀).trace -
        (bravyiXtilde C dec s₀ m f (syndromeProj C (0, 0)) * ρt).trace).re ≤
        ‖(bravyiXtilde C dec s₀ m f (syndromeProj C (0, 0)) * ρt).trace -
          (syndromeProj C (0, 0) * ρ₀).trace‖ := by
      rw [← norm_neg, neg_sub]
      exact Complex.re_le_norm _
    exact le_trans hre_le (bravyi_mvt_bound bath hbar hρ₀ hcode ht hhMax hP_code hPn)
  have hsplit : ρ₀ - recoveryMap C dec ρt =
      -(bravyiPhitilde C dec s₀ m f ρt - ρ₀) +
        -(recoveryMap C dec ρt - bravyiPhitilde C dec s₀ m f ρt) := by abel
  calc
    (ρ₀ - recoveryMap C dec ρt).traceNorm
      ≤ (-(bravyiPhitilde C dec s₀ m f ρt - ρ₀)).traceNorm +
          (-(recoveryMap C dec ρt - bravyiPhitilde C dec s₀ m f ρt)).traceNorm := by
          rw [hsplit]; exact traceNorm_add_le _ _
    _ = (bravyiPhitilde C dec s₀ m f ρt - ρ₀).traceNorm +
          (recoveryMap C dec ρt - bravyiPhitilde C dec s₀ m f ρt).traceNorm := by
          rw [traceNorm_neg, traceNorm_neg]
    _ ≤ B * t + B * t := add_le_add hpart1 hpart2
    _ = 4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ) * t *
          (highEnergyProj C m * NormedSpace.exp (-(β • cssHamiltonian C))).trace.re := by
          simp only [B]; ring

/-- **Appendix A Complete Chernoff Memory-Error Bound** (`arXiv:2510.09218`, Eqs. (455)–(467)):
for any `0 ≤ β`, `0 ≤ a`, any CSS Pauli decoder `dec` with `s₀`-local energy barrier `m + f`, and
any local Davies bath `bath`,
`‖ρ₀ - Φ_ec(ρ(t))‖₁ ≤ 4 (2 f + 1) hMax |α| t · 2^k e^{-a β m} (1 + e^{-(1-a) β})^N`. -/
theorem bravyi_haah_chernoff_memory_error_bound {C : CSSCode rowX rowZ Q} {β a : ℝ}
    {s₀ f : ℕ} {hMax : ℝ} {α : Type*} [Fintype α]
    (bath : DaviesBath C β s₀ f hMax α) (dec : CSSPauliDecoder C)
    {m : ℕ} (hbar : dec.HasEnergyBarrier s₀ (m + f))
    (hβ : 0 ≤ β) (ha : 0 ≤ a)
    {ρ₀ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀)
    (hcode : syndromeProj C (0, 0) * ρ₀ * syndromeProj C (0, 0) = ρ₀)
    {t : ℝ} (ht : 0 ≤ t) (hhMax : 0 ≤ hMax) :
    (ρ₀ - recoveryMap C dec (evolveState bath ρ₀ t)).traceNorm ≤
      4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ) * t *
        ((2 : ℝ) ^ C.toStabilizerCode.numLogicalQubits * Real.exp (-a * β * (m : ℝ)) *
          (1 + Real.exp (-(1 - a) * β)) ^ (Fintype.card rowZ + Fintype.card rowX)) :=
  le_trans (bravyi_haah_memory_error_bound bath dec hbar hρ₀ hcode ht hhMax)
    (mul_le_mul_of_nonneg_left (thermal_tail_chernoff_bound C hβ ha m) (by positivity))

end BravyiHaah

end Papers.arxiv_2510_09218
