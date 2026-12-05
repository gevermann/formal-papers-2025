module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Exact Spin Elimination
   for Quadratic and k-Local Ising Optimization", arXiv:2505.07163,
   https://arxiv.org/abs/2505.07163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07163.Elimination
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Integer Factorization via Exact Spin Elimination

This module formalizes Section 6 (`main.tex:619-783`) of Natalia G. Berloff, *Exact Spin
Elimination for Quadratic and k-Local Ising Optimization* (`arXiv:2505.07163`):

1. **Three-qubit to two-qubit factorization of `291311 = 523 × 557`** (Eqs. `HP` and `hp`,
   `main.tex:631-677`), reusing `Cslib.BitString.bitVal` and `Cslib.BitString.signVal` for the
   spin-to-bit dictionary `q_i = (1 - s_i) / 2`.
2. **Ten-qubit to three-qubit to two-qubit reduction of `H_c^{10}`** (Eq. `h10`,
   `main.tex:681-782`), proving the exact local block `C_{s_1}`, the exact 7-spin elimination
   to the cubic 3-qubit Hamiltonian `H_c^{(3)}`, the exact 8th-spin elimination to the quadratic
   2-qubit Hamiltonian `H_c^{(2)}`, and uniqueness of the global ground state
   `(1, -1, 1, 1, 1, -1, 1, 1, -1, 1)` (binary `0100010010`, energy `-504`).

## Main results

* `Papers.arxiv_2505_07163.factor291311_hp_eq_h3p`: exact equivalence between `H_p` (Eq. `HP`)
  and `H_{3p}` (Eq. `hp`) under `q_i = (1 - s_i) / 2`.
* `Papers.arxiv_2505_07163.factor291311_h2p_exact`: exact elimination of `s_1` from `H_{3p}`
  yielding `H_{2p} = 1 - s_2 s_3`.
* `Papers.arxiv_2505_07163.factor291311_groundStates`: exact ground states of `H_{3p}` and
  recovery of the prime factors `523` and `557` of `291311`.
* `Papers.arxiv_2505_07163.hc10_localPoly_s1`: exact local coefficient `C_{s_1}` of `s_1` in
  `H_c^{10}` (`main.tex:721-742`).
* `Papers.arxiv_2505_07163.hc3_exact`: exact 7-spin elimination of `s_1, ..., s_7` from
  `H_c^{10}` yielding `H_c^{(3)}` (`main.tex:751-768`).
* `Papers.arxiv_2505_07163.hc2_exact`: exact 8-spin elimination of `s_1, ..., s_8` from
  `H_c^{10}` yielding `H_c^{(2)}` (`main.tex:771-780`).
* `Papers.arxiv_2505_07163.hc10_unique_groundState`: exact ground energy `-504` and unique
  ground state of `H_c^{10}` matching `H_c^{(2)}` (`main.tex:781`).
-/

public section

namespace Papers.arxiv_2505_07163

open Cslib.BitString

/-! ### Factorization of `N = 291311` (`main.tex:631-677`, Eqs. `HP` and `hp`) -/

/-- Binary factorization Hamiltonian `H_p(q_1, q_2, q_5)` for `N = 291311`
(Section 6, Eq. `HP`, `main.tex:640-647`). -/
def factor291311HP (q1 q2 q5 : ℝ) : ℝ :=
  (q1 + q2 - 2 * q1 * q2 - 1) ^ 2 +
    (q2 + q5 - 2 * q2 * q5) ^ 2 +
    (q1 + q5 - 2 * q1 * q5 - 1) ^ 2

/-- Three-spin Ising Hamiltonian `H_{3p}(s_1, s_2, s_3)` for `N = 291311`
(Section 6, Eq. `hp`, `main.tex:660-666`). -/
noncomputable def factor291311H3p (s1 s2 s3 : ℝ) : ℝ :=
  3 / 2 + (1 / 2 : ℝ) * (s1 * s2 + s1 * s3 - s2 * s3)

/-- Reduced two-spin Ising Hamiltonian `H_{2p}(s_2, s_3) = 1 - s_2 s_3` (`main.tex:673-676`). -/
def factor291311H2p (s2 s3 : ℝ) : ℝ :=
  1 - s2 * s3

/-- `H_{3p}` as an `IsingHamiltonian (Fin 3)`. -/
noncomputable def factor291311Hamiltonian : IsingHamiltonian (Fin 3) :=
  IsingHamiltonian.ofFun fun s =>
    factor291311H3p (signVal (s 0)) (signVal (s 1)) (signVal (s 2))

/-- Binary reconstruction `q = (1000 q_5 01 q_2 q_1 1)_2` from bits `(q_1, q_2, q_5)`
(`main.tex:650`). -/
def factor291311Candidate (q1 q2 q5 : Bool) : ℕ :=
  512 + 32 * q5.toNat + 8 + 4 * q2.toNat + 2 * q1.toNat + 1

/-- Exact equivalence between `H_p` (Eq. `HP`) and `H_{3p}` (Eq. `hp`) under the spin-to-bit
mapping `q_i = (1 - s_i) / 2` (`Cslib.BitString.signVal_eq_one_sub_two_mul_bitVal`,
`main.tex:652-666`). -/
theorem factor291311_hp_eq_h3p (s : Fin 3 → Bool) :
    factor291311HP (bitVal ℝ (s 0)) (bitVal ℝ (s 1)) (bitVal ℝ (s 2)) =
      factor291311H3p (signVal (s 0)) (signVal (s 1)) (signVal (s 2)) := by
  unfold factor291311HP factor291311H3p
  cases s 0 <;> cases s 1 <;> cases s 2 <;> norm_num

/-- Exact elimination of `s_1` (index `0`) from `H_{3p}` yields `H_{2p}(s_2, s_3) = 1 - s_2 s_3`
(`main.tex:667-676`). -/
theorem factor291311_h2p_exact (s : Fin 3 → Bool) :
    (factor291311Hamiltonian.eliminate 0).eval s =
      factor291311H2p (signVal (s 1)) (signVal (s 2)) := by
  rw [IsingHamiltonian.eliminate_eval_eq_min, factor291311Hamiltonian,
    IsingHamiltonian.eval_ofFun, IsingHamiltonian.eval_ofFun]
  unfold factor291311H3p factor291311H2p
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), signVal_false, signVal_true]
  cases s 1 <;> cases s 2 <;> norm_num

/-- Exact ground states of `H_{3p}` and prime factorization `291311 = 523 × 557`
(`main.tex:676-677`): the two ground states of `H_{3p}` have energy `0`, satisfy `s_2 = s_3`
and `s_1 = -s_2`, and reconstruct the prime factors `523` (`1000001011_2`) and `557`
(`1000101101_2`). -/
theorem factor291311_groundStates :
    factor291311Hamiltonian.groundEnergy = 0 ∧
    (∀ s : Fin 3 → Bool,
      factor291311Hamiltonian.IsGroundState s ↔
        s = ![true, false, false] ∨ s = ![false, true, true]) ∧
    factor291311Candidate true false false = 523 ∧
    factor291311Candidate false true true = 557 ∧
    523 * 557 = 291311 ∧
    Nat.Prime 523 ∧
    Nat.Prime 557 := by
  have hge : factor291311Hamiltonian.groundEnergy = 0 := by
    rw [← factor291311Hamiltonian.groundEnergy_eliminate 0, IsingHamiltonian.groundEnergy_eq_iff]
    refine ⟨fun s => ?_, ![true, false, false], ?_⟩
    · rw [factor291311_h2p_exact]
      unfold factor291311H2p
      cases s 1 <;> cases s 2 <;> norm_num
    · rw [factor291311_h2p_exact]
      unfold factor291311H2p
      norm_num
  have hgs : ∀ s : Fin 3 → Bool,
      factor291311Hamiltonian.IsGroundState s ↔
        s = ![true, false, false] ∨ s = ![false, true, true] := by
    intro s
    rw [IsingHamiltonian.isGroundState_iff_eval_eq_groundEnergy, hge,
      factor291311Hamiltonian, IsingHamiltonian.eval_ofFun]
    unfold factor291311H3p
    constructor
    · intro h0
      cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs2 : s 2
      · simp [hs0, hs1, hs2] at h0; norm_num at h0
      · simp [hs0, hs1, hs2] at h0; norm_num at h0
      · simp [hs0, hs1, hs2] at h0; norm_num at h0
      · right; funext i; fin_cases i <;> simp [hs0, hs1, hs2]
      · left; funext i; fin_cases i <;> simp [hs0, hs1, hs2]
      · simp [hs0, hs1, hs2] at h0; norm_num at h0
      · simp [hs0, hs1, hs2] at h0; norm_num at h0
      · simp [hs0, hs1, hs2] at h0; norm_num at h0
    · rintro (rfl | rfl) <;> norm_num
  refine ⟨hge, hgs, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

/-! ### Ten-Qubit Factorization Hamiltonian `H_c^{10}` (`main.tex:681-782`, Eq. `h10`) -/

/-- Integer spin sign `false ↦ 1`, `true ↦ -1`. -/
private def intSign (b : Bool) : ℤ :=
  if b then -1 else 1

/-- Casting `intSign b` to `ℝ` equals `Cslib.BitString.signVal b`. -/
private theorem intSign_cast (b : Bool) : (intSign b : ℝ) = signVal b := by
  cases b <;> simp [intSign]

/-- Exact integer-valued 10-qubit factorization Hamiltonian `H_c^{10}`
(Section 6, Eq. `h10`, `main.tex:684-718`). -/
private def hc10Int (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℤ) : ℤ :=
  22 * s1 * s2 + 16 * s1 * s3 + 8 * s1 * s4 - 14 * s1 * s5 + 8 * s1 * s6 +
    4 * s1 * s7 - 8 * s1 * s8 - 10 * s1 * s9 - 22 * s1 * s10 - 46 * s1 -
  14 * s2 * s3 + 20 * s2 * s4 + 14 * s2 * s5 - 12 * s2 * s6 + 2 * s2 * s7 -
    24 * s2 * s8 - 28 * s2 * s9 + 2 * s2 * s10 - 16 * s2 -
  18 * s3 * s4 + 10 * s3 * s5 + 36 * s3 * s6 + 12 * s3 * s7 + 16 * s3 * s8 +
    6 * s3 * s9 - 30 * s3 * s10 - 78 * s3 +
  28 * s4 * s5 - 26 * s4 * s6 + 10 * s4 * s7 + 10 * s4 * s8 + 16 * s4 * s9 -
    4 * s4 * s10 - 72 * s4 +
  10 * s5 * s6 + 24 * s5 * s7 + 20 * s5 * s8 + 12 * s5 * s9 - 8 * s5 * s10 - 116 * s5 -
  8 * s6 * s7 + 22 * s6 * s8 - 6 * s6 * s9 - 36 * s6 * s10 - 12 * s6 -
  16 * s7 * s8 + 16 * s7 * s9 + 20 * s7 * s10 - 84 * s7 +
  34 * s8 * s9 - 42 * s8 * s10 - 36 * s8 +
  18 * s9 * s10 - 74 * s9 -
  24 * s10

/-- Real-valued 10-qubit factorization Hamiltonian `H_c^{10}` (Section 6, Eq. `h10`). -/
def hc10 (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ) : ℝ :=
  22 * s1 * s2 + 16 * s1 * s3 + 8 * s1 * s4 - 14 * s1 * s5 + 8 * s1 * s6 +
    4 * s1 * s7 - 8 * s1 * s8 - 10 * s1 * s9 - 22 * s1 * s10 - 46 * s1 -
  14 * s2 * s3 + 20 * s2 * s4 + 14 * s2 * s5 - 12 * s2 * s6 + 2 * s2 * s7 -
    24 * s2 * s8 - 28 * s2 * s9 + 2 * s2 * s10 - 16 * s2 -
  18 * s3 * s4 + 10 * s3 * s5 + 36 * s3 * s6 + 12 * s3 * s7 + 16 * s3 * s8 +
    6 * s3 * s9 - 30 * s3 * s10 - 78 * s3 +
  28 * s4 * s5 - 26 * s4 * s6 + 10 * s4 * s7 + 10 * s4 * s8 + 16 * s4 * s9 -
    4 * s4 * s10 - 72 * s4 +
  10 * s5 * s6 + 24 * s5 * s7 + 20 * s5 * s8 + 12 * s5 * s9 - 8 * s5 * s10 - 116 * s5 -
  8 * s6 * s7 + 22 * s6 * s8 - 6 * s6 * s9 - 36 * s6 * s10 - 12 * s6 -
  16 * s7 * s8 + 16 * s7 * s9 + 20 * s7 * s10 - 84 * s7 +
  34 * s8 * s9 - 42 * s8 * s10 - 36 * s8 +
  18 * s9 * s10 - 74 * s9 -
  24 * s10

/-- Coefficient `C_{s_1}` of `s_1` in `H_c^{10}` (`main.tex:721-742`). -/
def hc10CoeffS1 (s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℝ) : ℝ :=
  -46 - 22 * s10 + 22 * s2 + 16 * s3 + 8 * s4 - 14 * s5 + 8 * s6 + 4 * s7 - 8 * s8 - 10 * s9

/-- Integer-valued 3-qubit cubic Hamiltonian `H_c^{(3)}(s_8, s_9, s_{10})` (`main.tex:751-768`). -/
private def hc3Int (s8 s9 s10 : ℤ) : ℤ :=
  -405 - 52 * s10 - 11 * s8 - 18 * s10 * s8 - 25 * s9 +
    16 * s10 * s9 + 19 * s8 * s9 + 8 * s10 * s8 * s9

/-- Real-valued 3-qubit cubic Hamiltonian `H_c^{(3)}(s_8, s_9, s_{10})` (`main.tex:751-768`). -/
def hc3 (s8 s9 s10 : ℝ) : ℝ :=
  -405 - 52 * s10 - 11 * s8 - 18 * s10 * s8 - 25 * s9 +
    16 * s10 * s9 + 19 * s8 * s9 + 8 * s10 * s8 * s9

/-- Real-valued 2-qubit quadratic Hamiltonian `H_c^{(2)}(s_9, s_{10})` (`main.tex:771-780`). -/
def hc2 (s9 s10 : ℝ) : ℝ :=
  -425 - 61 * s10 - 15 * s9 + 33 * s10 * s9

/-- `H_c^{10}` as an `IsingHamiltonian (Fin 10)`. -/
noncomputable def hc10Hamiltonian : IsingHamiltonian (Fin 10) :=
  IsingHamiltonian.ofFun fun s =>
    hc10 (signVal (s 0)) (signVal (s 1)) (signVal (s 2)) (signVal (s 3)) (signVal (s 4))
      (signVal (s 5)) (signVal (s 6)) (signVal (s 7)) (signVal (s 8)) (signVal (s 9))

/-- Casting `hc10Int` to `ℝ` matches `hc10Hamiltonian.eval`. -/
private theorem hc10Int_cast_eq_eval (s : Fin 10 → Bool) :
    (hc10Int (intSign (s 0)) (intSign (s 1)) (intSign (s 2)) (intSign (s 3)) (intSign (s 4))
      (intSign (s 5)) (intSign (s 6)) (intSign (s 7)) (intSign (s 8)) (intSign (s 9)) : ℝ) =
    hc10Hamiltonian.eval s := by
  rw [hc10Hamiltonian, IsingHamiltonian.eval_ofFun]
  unfold hc10Int hc10
  push_cast
  simp only [intSign_cast]

/-- Casting `hc3Int` to `ℝ` matches `hc3`. -/
private theorem hc3Int_cast_eq (b8 b9 b10 : Bool) :
    (hc3Int (intSign b8) (intSign b9) (intSign b10) : ℝ) =
      hc3 (signVal b8) (signVal b9) (signVal b10) := by
  unfold hc3Int hc3
  push_cast
  simp only [intSign_cast]

/-- Exact verification of the `s_1` local polynomial `C_{s_1}` in `H_c^{10}`
(Section 6, `main.tex:721-742`): `H_c^{10}.localPoly 0 s = C_{s_1}(s_2, ..., s_{10})`. -/
theorem hc10_localPoly_s1 (s : Fin 10 → Bool) :
    hc10Hamiltonian.localPoly 0 s =
      hc10CoeffS1 (signVal (s 1)) (signVal (s 2)) (signVal (s 3)) (signVal (s 4))
        (signVal (s 5)) (signVal (s 6)) (signVal (s 7)) (signVal (s 8)) (signVal (s 9)) := by
  have h1 := hc10Hamiltonian.eval_eq_remEval_add_localPoly 0 (Function.update s 0 false)
  have h2 := hc10Hamiltonian.eval_eq_remEval_add_localPoly 0 (Function.update s 0 true)
  simp only [IsingHamiltonian.remEval_update, IsingHamiltonian.localPoly_update,
    Function.update_self, signVal_false, signVal_true, one_mul, neg_one_mul] at h1 h2
  have hdiff : hc10Hamiltonian.eval (Function.update s 0 false) -
      hc10Hamiltonian.eval (Function.update s 0 true) =
      2 * hc10Hamiltonian.localPoly 0 s := by linarith
  have heval : hc10Hamiltonian.eval (Function.update s 0 false) -
      hc10Hamiltonian.eval (Function.update s 0 true) =
      2 * hc10CoeffS1 (signVal (s 1)) (signVal (s 2)) (signVal (s 3)) (signVal (s 4))
        (signVal (s 5)) (signVal (s 6)) (signVal (s 7)) (signVal (s 8)) (signVal (s 9)) := by
    rw [hc10Hamiltonian, IsingHamiltonian.eval_ofFun, IsingHamiltonian.eval_ofFun]
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 10) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 10) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 10) ≠ 0),
      Function.update_of_ne (by decide : (4 : Fin 10) ≠ 0),
      Function.update_of_ne (by decide : (5 : Fin 10) ≠ 0),
      Function.update_of_ne (by decide : (6 : Fin 10) ≠ 0),
      Function.update_of_ne (by decide : (7 : Fin 10) ≠ 0),
      Function.update_of_ne (by decide : (8 : Fin 10) ≠ 0),
      Function.update_of_ne (by decide : (9 : Fin 10) ≠ 0),
      signVal_false, signVal_true]
    unfold hc10 hc10CoeffS1
    ring
  linarith

/-- Integer lower bound `hc3Int ≤ hc10Int` for fixed `(b8, b9, b10)` over all `2^7 = 128`
assignments to `(b1, ..., b7)` (each case checked on a 128-element Boolean domain). -/
private theorem hc3Int_le_hc10Int_aux (b8 b9 b10 : Bool) :
    ∀ b1 b2 b3 b4 b5 b6 b7 : Bool,
      hc3Int (intSign b8) (intSign b9) (intSign b10) ≤
        hc10Int (intSign b1) (intSign b2) (intSign b3) (intSign b4) (intSign b5)
          (intSign b6) (intSign b7) (intSign b8) (intSign b9) (intSign b10) := by
  cases b8 <;> cases b9 <;> cases b10 <;> decide

/-- Exact 7-spin elimination of `s_1, ..., s_7` (indices `0..6`) from `H_c^{10}` yields the
3-qubit cubic Hamiltonian `H_c^{(3)}(s_8, s_9, s_{10})` (`main.tex:749-768`). -/
theorem hc3_exact (s : Fin 10 → Bool) :
    (hc10Hamiltonian.eliminateSet {0, 1, 2, 3, 4, 5, 6}).eval s =
      hc3 (signVal (s 7)) (signVal (s 8)) (signVal (s 9)) := by
  rw [IsingHamiltonian.eliminateSet_eval]
  set I : Finset (Fin 10) := {0, 1, 2, 3, 4, 5, 6}
  have h0 : (0 : Fin 10) ∈ I := by decide
  have h1 : (1 : Fin 10) ∈ I := by decide
  have h2 : (2 : Fin 10) ∈ I := by decide
  have h3 : (3 : Fin 10) ∈ I := by decide
  have h4 : (4 : Fin 10) ∈ I := by decide
  have h5 : (5 : Fin 10) ∈ I := by decide
  have h6 : (6 : Fin 10) ∈ I := by decide
  have h7 : (7 : Fin 10) ∉ I := by decide
  have h8 : (8 : Fin 10) ∉ I := by decide
  have h9 : (9 : Fin 10) ∉ I := by decide
  refine le_antisymm ?_ ?_
  · -- Upper bound: exhibit an explicit attaining `(b1..b7)` witness for each `(s 7, s 8, s 9)`.
    let mkT : (Fin 7 → Bool) → ({x : Fin 10 // x ∈ I} → Bool) := fun w x =>
      if hx : x.1.1 < 7 then w ⟨x.1.1, hx⟩ else false
    have hw_eval : ∀ w : Fin 7 → Bool,
        Finset.univ.inf' Finset.univ_nonempty
          (fun t : {x : Fin 10 // x ∈ I} → Bool =>
            hc10Hamiltonian.eval (fun i => if hi : i ∈ I then t ⟨i, hi⟩ else s i)) ≤
        (hc10Int (intSign (w 0)) (intSign (w 1)) (intSign (w 2)) (intSign (w 3))
          (intSign (w 4)) (intSign (w 5)) (intSign (w 6))
          (intSign (s 7)) (intSign (s 8)) (intSign (s 9)) : ℝ) := by
      intro w
      refine (Finset.inf'_le _ (Finset.mem_univ (mkT w))).trans_eq ?_
      rw [← hc10Int_cast_eq_eval]
      simp [mkT, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rw [← hc3Int_cast_eq]
    cases hs7 : s 7 <;> cases hs8 : s 8 <;> cases hs9 : s 9
    · refine (hw_eval ![false, false, false, true, false, true, false]).trans_eq ?_
      rw [hs7, hs8, hs9]; norm_cast
    · refine (hw_eval ![false, false, false, true, false, true, false]).trans_eq ?_
      rw [hs7, hs8, hs9]; norm_cast
    · refine (hw_eval ![false, true, false, false, false, true, false]).trans_eq ?_
      rw [hs7, hs8, hs9]; norm_cast
    · refine (hw_eval ![false, true, false, false, false, true, false]).trans_eq ?_
      rw [hs7, hs8, hs9]; norm_cast
    · refine (hw_eval ![false, true, false, false, false, false, true]).trans_eq ?_
      rw [hs7, hs8, hs9]; norm_cast
    · refine (hw_eval ![false, true, false, false, false, true, false]).trans_eq ?_
      rw [hs7, hs8, hs9]; norm_cast
    · refine (hw_eval ![false, true, false, false, false, false, false]).trans_eq ?_
      rw [hs7, hs8, hs9]; norm_cast
    · refine (hw_eval ![false, true, false, false, false, true, false]).trans_eq ?_
      rw [hs7, hs8, hs9]; norm_cast
  · -- Lower bound: cast `hc3Int_le_hc10Int_aux` to `ℝ`.
    refine Finset.le_inf' Finset.univ_nonempty _ fun t _ => ?_
    rw [← hc3Int_cast_eq, ← hc10Int_cast_eq_eval]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceDIte]
    exact_mod_cast hc3Int_le_hc10Int_aux (s 7) (s 8) (s 9)
      (t ⟨0, h0⟩) (t ⟨1, h1⟩) (t ⟨2, h2⟩) (t ⟨3, h3⟩) (t ⟨4, h4⟩) (t ⟨5, h5⟩) (t ⟨6, h6⟩)

/-- Exact 8-spin elimination of `s_1, ..., s_8` (indices `0..7`) from `H_c^{10}` yields the
2-qubit quadratic Hamiltonian `H_c^{(2)}(s_9, s_{10}) = -425 - 61 s_{10} - 15 s_9 +
33 s_{10} s_9` (`main.tex:769-780`). -/
theorem hc2_exact (s : Fin 10 → Bool) :
    (hc10Hamiltonian.eliminateSet {0, 1, 2, 3, 4, 5, 6, 7}).eval s =
      hc2 (signVal (s 8)) (signVal (s 9)) := by
  have hset : ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) =
      insert 7 {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [hset, IsingHamiltonian.eliminateSet_insert, IsingHamiltonian.eliminate_eval_eq_min,
    hc3_exact, hc3_exact]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : (8 : Fin 10) ≠ 7),
    Function.update_of_ne (by decide : (9 : Fin 10) ≠ 7),
    signVal_false, signVal_true]
  unfold hc3 hc2
  cases s 8 <;> cases s 9 <;> norm_num

/-- Uniqueness of the 7-spin prefix achieving `-504` when `(s_8, s_9, s_{10}) = (+1, -1, +1)`
(checked on a 128-element Boolean domain). -/
private theorem hc10Int_eq_neg504_unique :
    ∀ b1 b2 b3 b4 b5 b6 b7 : Bool,
      hc10Int (intSign b1) (intSign b2) (intSign b3) (intSign b4) (intSign b5)
        (intSign b6) (intSign b7) (intSign false) (intSign true) (intSign false) = -504 →
      b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = true ∧ b7 = false := by
  intro b1 b2 b3 b4
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- **Unique ground state of `H_c^{10}` and exact 2-qubit recovery** (`main.tex:781`):
1. `H_c^{10}` has global ground-state energy `-504`.
2. `H_c^{(2)}(s_9, s_{10})` attains `-504` uniquely at `(s_9, s_{10}) = (-1, +1)`.
3. `H_c^{10}` attains `-504` uniquely at the 10-spin configuration
   `(1, -1, 1, 1, 1, -1, 1, 1, -1, 1)` (binary `0100010010`). -/
theorem hc10_unique_groundState :
    hc10Hamiltonian.groundEnergy = -504 ∧
    (∀ b9 b10 : Bool,
      hc2 (signVal b9) (signVal b10) = -504 ↔ b9 = true ∧ b10 = false) ∧
    (∀ s : Fin 10 → Bool,
      hc10Hamiltonian.IsGroundState s ↔
        s = ![false, true, false, false, false, true, false, false, true, false]) := by
  have hge : hc10Hamiltonian.groundEnergy = -504 := by
    rw [← hc10Hamiltonian.groundEnergy_eliminateSet {0, 1, 2, 3, 4, 5, 6, 7},
      IsingHamiltonian.groundEnergy_eq_iff]
    refine ⟨fun s => ?_, ![false, true, false, false, false, true, false, false, true, false], ?_⟩
    · rw [hc2_exact]
      unfold hc2
      cases s 8 <;> cases s 9 <;> norm_num
    · rw [hc2_exact]
      unfold hc2
      norm_num
  have h2uniq : ∀ b9 b10 : Bool,
      hc2 (signVal b9) (signVal b10) = -504 ↔ b9 = true ∧ b10 = false := by
    intro b9 b10
    unfold hc2
    cases b9 <;> cases b10 <;> norm_num
  refine ⟨hge, h2uniq, fun s => ?_⟩
  rw [IsingHamiltonian.isGroundState_iff_eval_eq_groundEnergy, hge]
  constructor
  · intro heval
    -- Stage 1: `hc2 ≤ hc3 ≤ hc10 = -504` forces `(s 8, s 9) = (true, false)`.
    have hle2 : hc2 (signVal (s 8)) (signVal (s 9)) ≤ -504 := by
      rw [← hc2_exact s, ← heval]
      rw [IsingHamiltonian.eliminateSet_eval]
      let t : {x : Fin 10 // x ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10))} → Bool :=
        fun x => s x.1
      refine (Finset.inf'_le _ (Finset.mem_univ t)).trans_eq (congrArg hc10Hamiltonian.eval ?_)
      funext i; by_cases hi : i ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) <;> simp [t, hi]
    have hge2 : (-504 : ℝ) ≤ hc2 (signVal (s 8)) (signVal (s 9)) := by
      unfold hc2; cases s 8 <;> cases s 9 <;> norm_num
    obtain ⟨hs8, hs9⟩ := (h2uniq (s 8) (s 9)).mp (le_antisymm hle2 hge2)
    -- Stage 2: `hc3(s 7, true, false) ≤ hc10 = -504` forces `s 7 = false`.
    have hle3 : hc3 (signVal (s 7)) (signVal (s 8)) (signVal (s 9)) ≤ -504 := by
      rw [← hc3_exact s, ← heval]
      rw [IsingHamiltonian.eliminateSet_eval]
      let t : {x : Fin 10 // x ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10))} → Bool :=
        fun x => s x.1
      refine (Finset.inf'_le _ (Finset.mem_univ t)).trans_eq (congrArg hc10Hamiltonian.eval ?_)
      funext i; by_cases hi : i ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10)) <;> simp [t, hi]
    have hs7 : s 7 = false := by
      rw [hs8, hs9] at hle3
      unfold hc3 at hle3
      cases h7 : s 7
      · rfl
      · rw [h7] at hle3; norm_num at hle3
    -- Stage 3: 128-element prefix check forces `(s 0, ..., s 6)`.
    have hint : hc10Int (intSign (s 0)) (intSign (s 1)) (intSign (s 2)) (intSign (s 3))
        (intSign (s 4)) (intSign (s 5)) (intSign (s 6))
        (intSign false) (intSign true) (intSign false) = -504 := by
      have hcast := hc10Int_cast_eq_eval s
      rw [hs7, hs8, hs9, heval] at hcast
      exact_mod_cast hcast
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ :=
      hc10Int_eq_neg504_unique (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) hint
    funext i
    fin_cases i <;> simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hs7, hs8, hs9]
  · rintro rfl
    rw [← hc10Int_cast_eq_eval]
    norm_cast

end Papers.arxiv_2505_07163
