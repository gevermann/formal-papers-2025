module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. C. Cem Say, "Short and useful quantum
   proofs for sublogarithmic-space verifiers", arXiv:2505.08462,
   https://arxiv.org/abs/2505.08462. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.Counting.Space
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Inclusions
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.QMA
public import CslibFrontier.Computability.Complexity.Classes.QMA.Counting
public import CslibFrontier.Computability.Complexity.Classes.QMA.MA
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import Papers.arxiv_2505_08462.BinaryPadding
public import Papers.arxiv_2505_08462.PaddingMachine
public import Papers.arxiv_2505_08462.QuantumVerifier
public import Papers.arxiv_2505_08462.ReductionComputability

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity-Theoretic Inclusions, ETH-QMA, and Theorem 5 (`thm:main`)

This module formalizes:
1. The Section 2 background complexity-class inclusions (`ma_subset_qma`, `bqp_subset_qma`,
   `qma_subset_pp`, `pp_subset_pspace`, `pspace_subset_exp`, `qma_subset_exp`, Eq. `eq:qma`),
   directly referencing `CslibFrontier`.
2. The promise complexity classes `PromiseBQP`, `PromiseBQTIME`, `PromiseMA`, `PromiseMATIME`,
   `IsQMAComplete`, Definition 4 (`def:F`: `FamilyF` and `FamilyFCeil`), and the Exponential Time
   Hypothesis for `QMA`-complete problems (`ETH_QMA`).
3. Explicit subexponential-time pullbacks along the Figure 1 reduction `padReduce` for both
   quantum circuit families (`PromiseBQP → PromiseBQTIME`) and classical Merlin–Arthur verifiers
   (`PromiseMA → PromiseMATIME`).
4. **Theorem 5 (`thm:main`)**: assuming `ETH_QMA`, neither `PromiseBQP` nor `PromiseMA` contains
   any member of `FamilyF` (and likewise for `FamilyFCeil`).
5. Concrete ground non-vacuity witnesses instantiating `QuantumVerifier`, `InQMASPACEWithProofLen`,
   `padded_mem_QMASPACE_sublog`, and `TimeUniformCircuitFamily`.
-/

public section

namespace Papers.arxiv_2505_08462

open Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Filter

/-! ### Section 2 Background Complexity-Class Inclusions -/

/-- Section 2: `MA ⊆ QMA` (re-exported from `CslibFrontier`). -/
theorem ma_subset_qma {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.MA enc ⊆ Cslib.Complexity.QMA enc :=
  Cslib.Complexity.MA_subset_QMA

/-- Section 2: `BQP ⊆ QMA` (re-exported from `CslibFrontier`). -/
theorem bqp_subset_qma {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.BQP enc ⊆ Cslib.Complexity.QMA enc :=
  Cslib.Complexity.BQP_subset_QMA

/-- Section 2 (`eq:qma`): `QMA ⊆ PP` (re-exported from `CslibFrontier`). -/
theorem qma_subset_pp {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.QMA enc ⊆ Cslib.Complexity.PP enc :=
  Cslib.Complexity.QMA_subset_PP

/-- Section 2 (`eq:qma`): `PP ⊆ PSPACE` (re-exported from `CslibFrontier`). -/
theorem pp_subset_pspace {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.PP enc ⊆ Cslib.Complexity.PSPACE enc :=
  Cslib.Complexity.PP_subset_PSPACE

/-- Section 2 (`eq:qma`): `PSPACE ⊆ EXP` (re-exported from `CslibFrontier`). -/
theorem pspace_subset_exp {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.PSPACE enc ⊆ Cslib.Complexity.EXP enc :=
  Cslib.Complexity.PSPACE_subset_EXP

/-- Section 2 (`eq:qma`): combined chain `QMA ⊆ EXP`. -/
theorem qma_subset_exp {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.QMA enc ⊆ Cslib.Complexity.EXP enc :=
  (qma_subset_pp enc).trans ((pp_subset_pspace enc).trans (pspace_subset_exp enc))

/-! ### Promise Complexity Classes `PromiseBQP`, `PromiseBQTIME`, `PromiseMA`, `PromiseMATIME` -/

/-- Promise `BQP`: promise problems solved with bounded error (`2/3` vs `1/3`) by a
polynomial-time uniform family of quantum circuits over `{H, NOT, CNOT, Toffoli}`. -/
@[expose] def PromiseBQP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  { Q | ∃ F : UniformCircuitFamily, ∀ a,
    (a ∈ Q.yes → 2 / 3 ≤ F.acceptProb (enc a)) ∧
    (a ∈ Q.no → F.acceptProb (enc a) ≤ 1 / 3) }

theorem ofSet_mem_PromiseBQP_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseBQP enc ↔ A ∈ Cslib.Complexity.BQP enc :=
  Iff.rfl

/-- A `t`-time uniform family of quantum circuits over `{H, NOT, CNOT, Toffoli}`: both the qubit
width `width n` and the gate list `gates n` are computed from `n` (in unary) in time and charged
space `O(t n)`. -/
structure TimeUniformCircuitFamily (t : ℕ → ℕ) where
  /-- Number of qubits used on inputs of length `n`. -/
  width : ℕ → ℕ
  /-- Well-formed gate codes applied first to last on inputs of length `n`. -/
  gates : ℕ → List GateCode
  computableInO_width : ComputableInO width encUnary encUnary t t
  computableInO_gates : ComputableInO gates encUnary (encList encGateCode) t t
  le_width : ∀ n, n ≤ width n
  width_pos : ∀ n, 0 < width n
  wellFormed : ∀ n, ∀ g ∈ gates n, g.WellFormed (width n)

/-- Acceptance probability of a `t`-time uniform quantum circuit family on input word `x`. -/
noncomputable def TimeUniformCircuitFamily.acceptProb {t : ℕ → ℕ}
    (F : TimeUniformCircuitFamily t) (x : List Bool) : ℝ :=
  Cslib.Quantum.acceptProb (F.width x.length) (F.gates x.length) x

/-- Promise `BQTIME(t(n))`: promise problems solved with bounded error by a `t`-time uniform
family of quantum circuits. -/
@[expose] def PromiseBQTIME (t : ℕ → ℕ) {α : Type} (enc : α ↪ List Bool) :
    Set (PromiseProblem α) :=
  { Q | ∃ F : TimeUniformCircuitFamily t, ∀ a,
    (a ∈ Q.yes → 2 / 3 ≤ F.acceptProb (enc a)) ∧
    (a ∈ Q.no → F.acceptProb (enc a) ≤ 1 / 3) }

/-- Bounded-error Merlin–Arthur verification condition for a promise problem `Q`, with proof length
`q(|enc a|)` and random-bit length `p(|enc a|)`. -/
@[expose] def IsPromiseMAVerifier {α : Type} (enc : α ↪ List Bool) (q p : ℕ → ℕ)
    (V : α × List Bool → Bool) (Q : PromiseProblem α) : Prop :=
  ∀ a,
    (a ∈ Q.yes → ∃ y : Fin (q (enc a).length) → Bool,
      2 * 2 ^ p (enc a).length ≤
        3 * (Finset.univ.filter fun r : Fin (p (enc a).length) → Bool =>
          V (a, List.ofFn y ++ List.ofFn r) = true).card) ∧
    (a ∈ Q.no → ∀ y : Fin (q (enc a).length) → Bool,
      2 * 2 ^ p (enc a).length ≤
        3 * (Finset.univ.filter fun r : Fin (p (enc a).length) → Bool =>
          V (a, List.ofFn y ++ List.ofFn r) = false).card)

/-- Promise `MA`: promise problems with a polynomial-time deterministic Merlin–Arthur verifier
using polynomially long proofs and random tapes. -/
@[expose] def PromiseMA {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  { Q | ∃ (q p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encPair enc encBits) encBool ∧
    IsPromiseMAVerifier enc q.eval p.eval V Q }

theorem ofSet_mem_PromiseMA_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseMA enc ↔ A ∈ Cslib.Complexity.MA enc :=
  Iff.rfl

/-- Promise `MATIME(t(n))`: promise problems with a Merlin–Arthur verifier whose proof length `q`,
random-bit length `p`, and deterministic multi-tape Turing machine runtime/workspace on every
valid `(a, y ++ r)` are all bounded by `t(|enc a|)`. -/
@[expose] def PromiseMATIME (t : ℕ → ℕ) {α : Type} (enc : α ↪ List Bool) :
    Set (PromiseProblem α) :=
  { Q | ∃ (q p : ℕ → ℕ) (V : α × List Bool → Bool),
    (∀ n, q n ≤ t n) ∧ (∀ n, p n ≤ t n) ∧
    (∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      ∀ a (y : Fin (q (enc a).length) → Bool) (r : Fin (p (enc a).length) → Bool),
        tm.ComputesInTimeAndSpace
          (encPair enc encBits (a, List.ofFn y ++ List.ofFn r))
          (encBool (V (a, List.ofFn y ++ List.ofFn r)))
          (t (enc a).length) (t (enc a).length)) ∧
    IsPromiseMAVerifier enc q p V Q }

/-! ### `QMA`-Completeness, Definition 4 (`def:F`), and `ETH-QMA` -/

/-- Classical polynomial-time Karp reduction between promise problems. -/
@[expose] def PromisePolyTimeReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseProblem α) (Q : PromiseProblem β) : Prop :=
  ∃ f : α → β,
    ComputableInPolyTime f encA encB ∧
    (∀ a ∈ P.yes, f a ∈ Q.yes) ∧
    (∀ a ∈ P.no, f a ∈ Q.no)

/-- A promise problem `A` over `{0, 1}^*` is `QMA`-complete if `A ∈ PromiseQMA(2/3, 1/3)` and every
problem in `PromiseQMA(2/3, 1/3)` Karp-reduces to `A` in deterministic polynomial time. -/
@[expose] def IsQMAComplete (A : PromiseProblem (List Bool)) : Prop :=
  A ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encBits ∧
  ∀ (α : Type) (enc : α ↪ List Bool) (P : PromiseProblem α),
    P ∈ Cslib.Complexity.PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc →
    PromisePolyTimeReducible enc encBits P A

/-- **Definition 4 (`def:F`)**: The problem family `ℱ` consisting of `padPromise A` (literal Eq. 1
padding) over all `QMA`-complete promise problems `A` on `{0, 1}^*`. -/
@[expose] def FamilyF : Set (PromiseProblem (List PadSym)) :=
  { Q | ∃ A : PromiseProblem (List Bool), IsQMAComplete A ∧ Q = padPromise A }

/-- The ceiling-padded counterpart `ℱ_⌈·⌉` consisting of `padPromiseCeil A` (matching the Section
3.2 verifier's bound `|w| ≤ 2 ^ ⌈m / |bin(m)|⌉`) over all `QMA`-complete promise problems `A`. -/
@[expose] def FamilyFCeil : Set (PromiseProblem (List PadSym)) :=
  { Q | ∃ A : PromiseProblem (List Bool), IsQMAComplete A ∧ Q = padPromiseCeil A }

/-- **Exponential Time Hypothesis for `QMA`-complete problems (`ETH-QMA`, Section 2)**:
for every subexponential function `t(n) ∈ 2^{n^{o(1)}}`, neither `PromiseMATIME(t)` nor
`PromiseBQTIME(t)` contains any `QMA`-complete promise problem. -/
@[expose] def ETH_QMA : Prop :=
  ∀ (t : ℕ → ℕ), IsSubexponential t →
    ∀ (A : PromiseProblem (List Bool)), IsQMAComplete A →
      A ∉ PromiseMATIME t encBits ∧ A ∉ PromiseBQTIME t encBits

/-! ### Explicit Pullback of `PromiseBQP` to Subexponential `PromiseBQTIME` -/

private theorem measureProb_embedState_accepting {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    (x : Fin N → Bool) (ψ : Qubits M) :
    let e : Fin M ↪ Fin N := blockEmb 0 (by omega)
    measureProb (embedState e x ψ) (accepting N) = measureProb ψ (accepting M) := by
  intro e
  have hsum : ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      ∑ y ∈ accepting n, f y = ∑ y : Fin n → Bool, if y ∈ accepting n then f y else 0 := by
    intro n f
    rw [← Finset.sum_filter]
    congr 1
    ext y; simp
  rw [measureProb, measureProb, hsum N, hsum M]
  have h1 : ∀ y : Fin N → Bool,
      (if y ∈ accepting N then ‖(embedState e x ψ).ofLp y‖ ^ 2 else 0) =
      if AgreeOff e y x then
        (if y ∘ e ∈ accepting M then ‖ψ.ofLp (y ∘ e)‖ ^ 2 else 0)
      else 0 := by
    intro y
    rw [embedState_apply]
    have h0eq : e ⟨0, hM⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [e, blockEmb])
    have hmem : y ∈ accepting N ↔ y ∘ e ∈ accepting M := by
      rw [mem_accepting (by omega), mem_accepting hM]
      change y ⟨0, by omega⟩ = true ↔ y (e ⟨0, hM⟩) = true
      rw [h0eq]
    by_cases hA : AgreeOff e y x
    · simp only [hA, ↓reduceIte, hmem]
    · simp [hA]
  simp_rw [h1]
  exact sum_agreeOff_comp e x (fun z => if z ∈ accepting M then ‖ψ.ofLp z‖ ^ 2 else 0)

private theorem acceptProb_prep_append_eq (F : UniformCircuitFamily) (w : List Bool) :
    let j := w.length
    let m := stage2 (stage1 j)
    let L := padReduceLen j
    let N := 4 * L
    let M := F.width N
    let baseBits := encPadWord (makePadding m (List.replicate j false))
    Cslib.Quantum.acceptProb (M + j) (prepGates j M baseBits ++ F.gates N) w =
      F.acceptProb (encPadWord (padReduce w)) := by
  intro j m L N M baseBits
  have hi : 2 ≤ stage1 j := two_le_stage1 j
  have hm : 1 ≤ m := stage2_pos hi
  have hj_le_u : j ≤ (uWord m).length := by
    have h1 := le_two_pow_stage1 j
    have h2 : stage1 j ≤ m := by
      have hd := stage2D_ge_three hi
      simp only [m, stage2_eq]; nlinarith
    exact h1.trans ((Nat.pow_le_pow_right (by norm_num) h2).trans (uWord_length_ge_two_pow_mul hm))
  have hL_eq : L = (uWord m).length := rfl
  have hlen_pad : (encPadWord (padReduce w)).length = N := by
    rw [encPadWord_length, padReduce_length]
  have hlen_base : baseBits.length = N := by
    rw [encPadWord_length, makePadding_length (by simp [hj_le_u])]
    exact congrArg (4 * ·) hL_eq.symm
  have hNM : N ≤ M := F.le_width N
  have h4j : 4 * j ≤ M := by
    have : 4 * j ≤ 4 * (uWord m).length := Nat.mul_le_mul_left 4 hj_le_u
    omega
  have hprep_cl : GateCode.IsClassical (M + j) (prepGates j M baseBits) :=
    isClassical_prepGates h4j (by omega)
  let e : Fin M ↪ Fin (M + j) := blockEmb 0 (by omega)
  set post := GateCode.classicalRun (prepGates j M baseBits) (inputState (M + j) w)
  have hpost_comp : post ∘ e = inputState M (encPadWord (padReduce w)) := by
    funext i
    have hbit := classicalRun_prepGates_readBit w (M := M) (by omega) i.1 i.2
    have hei : (e i : ℕ) = i.1 := by simp [e, blockEmb]
    have hrb : readBit post i.1 = post (e i) := by
      rw [← hei, readBit_fin]
    change post (e i) = inputState M (encPadWord (padReduce w)) i
    rw [← hrb]
    exact hbit
  have hket_embed : ket post =
      embedState e post (ket (inputState M (encPadWord (padReduce w)))) := by
    rw [embedState_ket, ← hpost_comp, glue_comp_of_agreeOff (.refl e post)]
  have hF_shift : Circuit.ofCodes (M + j) (F.gates N) =
      (Circuit.ofCodes M (F.gates N)).mapWires e := by
    have hmap : (F.gates N).map (GateCode.shift 0) = F.gates N := by
      simpa using List.map_congr_left (l := F.gates N) (f := GateCode.shift 0) (g := id)
        fun g _ => GateCode.shift_zero g
    conv_lhs => rw [← hmap]
    exact Circuit.ofCodes_map_shift (o := 0) (by omega) (F.wellFormed N)
  rw [Cslib.Quantum.acceptProb, UniformCircuitFamily.acceptProb, Cslib.Quantum.acceptProb,
    hlen_pad]
  have hrun :
      Circuit.run (Circuit.ofCodes (M + j) (prepGates j M baseBits ++ F.gates N))
        (inputState (M + j) w) =
      embedState e post
        (Circuit.run (Circuit.ofCodes M (F.gates N))
          (inputState M (encPadWord (padReduce w)))) := by
    rw [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_ofCodes_ket hprep_cl, hket_embed, hF_shift, Circuit.eval_mapWires_embedState]
    rfl
  rw [hrun]
  exact measureProb_embedState_accepting (F.width_pos N) (Nat.le_add_right M j) post _

/-- Pulling back a `UniformCircuitFamily` evaluated on `encPadWord (padReduce w)` yields a
subexponential-time `TimeUniformCircuitFamily` on `w`. -/
theorem mem_PromiseBQTIME_of_padReduce (A : PromiseProblem (List Bool))
    (F : UniformCircuitFamily)
    (hF : ∀ w : List Bool,
      (w ∈ A.yes → 2 / 3 ≤ F.acceptProb (encPadWord (padReduce w))) ∧
      (w ∈ A.no → F.acceptProb (encPadWord (padReduce w)) ≤ 1 / 3)) :
    ∃ t : ℕ → ℕ, IsSubexponential t ∧ A ∈ PromiseBQTIME t encBits := by
  let baseBitsOfPow : ℕ × ℕ → List Bool := fun p =>
    encPadWord (makePaddingFromPow (List.replicate p.1 false) p.2)
  have hrep_bits : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 false)
      (encPair encUnary encUnary) encBits := by
    obtain ⟨_, hrev_b⟩ := bits_encList_polyTime encBool
    exact hrev_b.comp (replicate (fst encUnary encUnary) (const false))
  have hbase : ComputableInPolyTime baseBitsOfPow (encPair encUnary encUnary) encBits := by
    have hmp := computableInPolyTime_makePaddingFromPow.comp
      (hrep_bits.prod (snd encUnary encUnary))
    exact (of_eq (f := encPadWord) (encIn := encPadWord) (encOut := encBits) fun _ => rfl).comp hmp
  let widthOfPow : ℕ × ℕ → ℕ := fun p => F.width (baseBitsOfPow p).length + p.1
  let gatesOfPow : ℕ × ℕ → List GateCode := fun p =>
    prepGates p.1 (F.width (baseBitsOfPow p).length) (baseBitsOfPow p) ++
      F.gates (baseBitsOfPow p).length
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ => (baseBitsOfPow p).length)
      (encPair encUnary encUnary) encUnary :=
    length_bits.comp hbase
  have hM : ComputableInPolyTime (fun p : ℕ × ℕ => F.width (baseBitsOfPow p).length)
      (encPair encUnary encUnary) encUnary :=
    F.computableInPolyTime_width.comp hN
  have hW_poly : ComputableInPolyTime widthOfPow (encPair encUnary encUnary) encUnary :=
    unary_add' hM (fst encUnary encUnary)
  have hG_poly : ComputableInPolyTime gatesOfPow (encPair encUnary encUnary)
      (encList encGateCode) := by
    have hprep := computableInPolyTime_prepGates.comp (((fst encUnary encUnary).prod hM).prod hbase)
    have hFg := F.computableInPolyTime_gates.comp hN
    exact (listAppend encGateCode).comp (hprep.prod hFg)
  obtain ⟨Cw, Dw, hW_O⟩ := hW_poly.exists_computableInO_pad computableInPolyTime_padExp_unary
  obtain ⟨Cg, Dg, hG_O⟩ := hG_poly.exists_computableInO_pad computableInPolyTime_padExp_unary
  let C := Cw + Cg
  let D := max Dw Dg
  let t : ℕ → ℕ := fun j => C * 2 ^ (D * stage2 (stage1 j)) * (j + 1) ^ D
  have hmono_w : ∀ j : ℕ,
      Cw * 2 ^ (Dw * stage2 (stage1 j)) * ((encUnary j).length + 1) ^ Dw ≤ t j := by
    intro j
    simp only [encUnary_apply, List.length_replicate, t, C, D]
    have h1 : Cw ≤ Cw + Cg := Nat.le_add_right _ _
    have h2 : 2 ^ (Dw * stage2 (stage1 j)) ≤ 2 ^ (max Dw Dg * stage2 (stage1 j)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (le_max_left _ _))
    have h3 : (j + 1) ^ Dw ≤ (j + 1) ^ max Dw Dg :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hmono_g : ∀ j : ℕ,
      Cg * 2 ^ (Dg * stage2 (stage1 j)) * ((encUnary j).length + 1) ^ Dg ≤ t j := by
    intro j
    simp only [encUnary_apply, List.length_replicate, t, C, D]
    have h1 : Cg ≤ Cw + Cg := Nat.le_add_left _ _
    have h2 : 2 ^ (Dg * stage2 (stage1 j)) ≤ 2 ^ (max Dw Dg * stage2 (stage1 j)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (le_max_right _ _))
    have h3 : (j + 1) ^ Dg ≤ (j + 1) ^ max Dw Dg :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hlen_base : ∀ j : ℕ, (baseBitsOfPow (j, 2 ^ stage2 (stage1 j))).length =
      4 * padReduceLen j := by
    intro j
    have hi : 2 ≤ stage1 j := two_le_stage1 j
    have hm : 1 ≤ stage2 (stage1 j) := stage2_pos hi
    have hj_le : j ≤ (uWord (stage2 (stage1 j))).length := by
      have h1 := le_two_pow_stage1 j
      have h2 : stage1 j ≤ stage2 (stage1 j) := by
        have hd := stage2D_ge_three hi
        simp only [stage2_eq]; nlinarith
      exact h1.trans
        ((Nat.pow_le_pow_right (by norm_num) h2).trans (uWord_length_ge_two_pow_mul hm))
    simp only [baseBitsOfPow, makePaddingFromPow_two_pow, encPadWord_length, padReduceLen_eq]
    rw [makePadding_length (by simp [hj_le])]
  let F' : TimeUniformCircuitFamily t :=
    { width := fun j => widthOfPow (j, 2 ^ stage2 (stage1 j))
      gates := fun j => gatesOfPow (j, 2 ^ stage2 (stage1 j))
      computableInO_width := hW_O.mono_le hmono_w hmono_w
      computableInO_gates := hG_O.mono_le hmono_g hmono_g
      le_width := fun j => by dsimp only [widthOfPow]; omega
      width_pos := fun j => by
        dsimp only [widthOfPow]
        have := F.width_pos (baseBitsOfPow (j, 2 ^ stage2 (stage1 j))).length
        omega
      wellFormed := fun j g hg => by
        dsimp only [gatesOfPow, widthOfPow] at hg ⊢
        rcases List.mem_append.mp hg with hg1 | hg2
        · have hi : 2 ≤ stage1 j := two_le_stage1 j
          have hm : 1 ≤ stage2 (stage1 j) := stage2_pos hi
          have hj_le : j ≤ (uWord (stage2 (stage1 j))).length := by
            have h1 := le_two_pow_stage1 j
            have h2 : stage1 j ≤ stage2 (stage1 j) := by
              have hd := stage2D_ge_three hi
              simp only [stage2_eq]; nlinarith
            exact h1.trans
              ((Nat.pow_le_pow_right (by norm_num) h2).trans (uWord_length_ge_two_pow_mul hm))
          have hNM := F.le_width (baseBitsOfPow (j, 2 ^ stage2 (stage1 j))).length
          have hlen := hlen_base j
          have h4j : 4 * j ≤ F.width (baseBitsOfPow (j, 2 ^ stage2 (stage1 j))).length := by
            have : 4 * j ≤ 4 * padReduceLen j := Nat.mul_le_mul_left 4 hj_le
            omega
          exact (isClassical_prepGates h4j hNM g hg1).2
        · have hwf := F.wellFormed (baseBitsOfPow (j, 2 ^ stage2 (stage1 j))).length g hg2
          have hsh := hwf.shift (o := 0)
            (N := F.width (baseBitsOfPow (j, 2 ^ stage2 (stage1 j))).length + j) (by omega)
          simpa using hsh }
  refine ⟨t, subexp_of_two_pow_padExp C D, F', fun w => ?_⟩
  have hprob : F'.acceptProb w = F.acceptProb (encPadWord (padReduce w)) := by
    simp only [TimeUniformCircuitFamily.acceptProb, F', widthOfPow, gatesOfPow]
    rw [hlen_base w.length]
    exact acceptProb_prep_append_eq F w
  simpa [encBits, hprob] using hF w

/-- Pulling back `padPromise A ∈ PromiseBQP` yields `A ∈ PromiseBQTIME(t)` for a subexponential
`t`. -/
theorem padPromise_mem_PromiseBQP_imp_subexp_BQTIME {A : PromiseProblem (List Bool)}
    (h : padPromise A ∈ PromiseBQP encPadWord) :
    ∃ t : ℕ → ℕ, IsSubexponential t ∧ A ∈ PromiseBQTIME t encBits := by
  obtain ⟨F, hF⟩ := h
  refine mem_PromiseBQTIME_of_padReduce A F fun w => ⟨fun hw => ?_, fun hw => ?_⟩
  · exact (hF (padReduce w)).1 ((padReduce_mem_yes_iff A w).mpr hw)
  · exact (hF (padReduce w)).2 ((padReduce_mem_no_iff A w).mpr hw)

/-- Pulling back `padPromiseCeil A ∈ PromiseBQP` yields `A ∈ PromiseBQTIME(t)` for a
subexponential `t`. -/
theorem padPromiseCeil_mem_PromiseBQP_imp_subexp_BQTIME {A : PromiseProblem (List Bool)}
    (h : padPromiseCeil A ∈ PromiseBQP encPadWord) :
    ∃ t : ℕ → ℕ, IsSubexponential t ∧ A ∈ PromiseBQTIME t encBits := by
  obtain ⟨F, hF⟩ := h
  refine mem_PromiseBQTIME_of_padReduce A F fun w => ⟨fun hw => ?_, fun hw => ?_⟩
  · exact (hF (padReduce w)).1 ((padReduce_mem_yes_ceil_iff A w).mpr hw)
  · exact (hF (padReduce w)).2 ((padReduce_mem_no_ceil_iff A w).mpr hw)

/-! ### Explicit Pullback of `PromiseMA` to Subexponential `PromiseMATIME` -/

private theorem poly_eval_le_const_mul_pow (p : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ x : ℕ, p.eval x ≤ C * (x + 1) ^ d := by
  refine ⟨(p.support.sum fun k => p.coeff k) + 1, p.natDegree, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc ∑ k ∈ p.support, p.coeff k * x ^ k
      ≤ ∑ k ∈ p.support, p.coeff k * (x + 1) ^ p.natDegree := by
        refine Finset.sum_le_sum fun k hk => Nat.mul_le_mul_left _ ?_
        exact (Nat.pow_le_pow_left (Nat.le_succ x) k).trans
          (Nat.pow_le_pow_right (by omega) (Polynomial.le_natDegree_of_mem_supp k hk))
    _ = (∑ k ∈ p.support, p.coeff k) * (x + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
    _ ≤ ((∑ k ∈ p.support, p.coeff k) + 1) * (x + 1) ^ p.natDegree :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Pulling back a `PromiseMA` verifier evaluated on `padReduce w` yields a subexponential-time
`PromiseMATIME` verifier for `A`. -/
theorem mem_PromiseMATIME_of_padReduce (A : PromiseProblem (List Bool))
    (q p : Polynomial ℕ) (V : List PadSym × List Bool → Bool)
    (hVpoly : ComputableInPolyTime V (encPair encPadWord encBits) encBool)
    (hV : ∀ w : List Bool,
      (w ∈ A.yes → ∃ y : Fin (q.eval (4 * padReduceLen w.length)) → Bool,
        2 * 2 ^ p.eval (4 * padReduceLen w.length) ≤
          3 * (Finset.univ.filter fun r : Fin (p.eval (4 * padReduceLen w.length)) → Bool =>
            V (padReduce w, List.ofFn y ++ List.ofFn r) = true).card) ∧
      (w ∈ A.no → ∀ y : Fin (q.eval (4 * padReduceLen w.length)) → Bool,
        2 * 2 ^ p.eval (4 * padReduceLen w.length) ≤
          3 * (Finset.univ.filter fun r : Fin (p.eval (4 * padReduceLen w.length)) → Bool =>
            V (padReduce w, List.ofFn y ++ List.ofFn r) = false).card)) :
    ∃ t : ℕ → ℕ, IsSubexponential t ∧ A ∈ PromiseMATIME t encBits := by
  let f : (List Bool × List Bool) × ℕ → Bool := fun z => V (makePaddingFromPow z.1.1 z.2, z.1.2)
  have hf : ComputableInPolyTime f (encPair (encPair encBits encBits) encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun z : (List Bool × List Bool) × ℕ => z.1.1)
        (encPair (encPair encBits encBits) encUnary) encBits :=
      (fst encBits encBits).comp (fst (encPair encBits encBits) encUnary)
    have h2 : ComputableInPolyTime (fun z : (List Bool × List Bool) × ℕ => z.1.2)
        (encPair (encPair encBits encBits) encUnary) encBits :=
      (snd encBits encBits).comp (fst (encPair encBits encBits) encUnary)
    have hN : ComputableInPolyTime (fun z : (List Bool × List Bool) × ℕ => z.2)
        (encPair (encPair encBits encBits) encUnary) encUnary :=
      snd (encPair encBits encBits) encUnary
    have hpad := computableInPolyTime_makePaddingFromPow.comp (h1.prod hN)
    exact hVpoly.comp (hpad.prod h2)
  let ν : List Bool × List Bool → ℕ := fun z => stage2 (stage1 z.1.length)
  have hν : ComputableInPolyTime ν (encPair encBits encBits) encUnary :=
    computableInPolyTime_padExp.comp (fst encBits encBits)
  obtain ⟨C, D, hO⟩ := hf.exists_computableInO_pad hν
  obtain ⟨c, ⟨k, State, hFin, tm, htm⟩, _⟩ := hO
  let q' : ℕ → ℕ := fun j => q.eval (4 * padReduceLen j)
  let p' : ℕ → ℕ := fun j => p.eval (4 * padReduceLen j)
  let t : ℕ → ℕ := fun j =>
    q' j + p' j + c * (C * 2 ^ (D * stage2 (stage1 j)) * (2 * j + 2 + q' j + p' j) ^ D + 1)
  have ht_subexp : IsSubexponential t := by
    obtain ⟨Cq, dq, hq_bd⟩ := poly_eval_le_const_mul_pow q
    obtain ⟨Cp, dp, hp_bd⟩ := poly_eval_le_const_mul_pow p
    let K := Cq * 4 ^ dq + Cp * 4 ^ dp + 3
    let E := max dq dp + 1
    let polyBound : Polynomial ℕ :=
      Polynomial.C (2 * K + c * (C * K ^ D + 1)) * (Polynomial.X + 1) ^ (D + D * E + E)
    have hp_sub := poly_padReduceLen_isSubexponential polyBound
    intro ε hε
    filter_upwards [hp_sub ε hε] with j hj
    have hi : 2 ≤ stage1 j := two_le_stage1 j
    have hm : 1 ≤ stage2 (stage1 j) := stage2_pos hi
    have h2m : 2 ^ stage2 (stage1 j) ≤ padReduceLen j := uWord_length_ge_two_pow_mul hm
    have hjle : j ≤ padReduceLen j := by
      have h1 := le_two_pow_stage1 j
      have h2 : stage1 j ≤ stage2 (stage1 j) := by
        have hd := stage2D_ge_three hi
        simp only [stage2_eq]; nlinarith
      exact h1.trans ((Nat.pow_le_pow_right (by norm_num) h2).trans h2m)
    set L := padReduceLen j
    have h4L : 4 * L + 1 ≤ 4 * (L + 1) := by omega
    have hqL : q' j ≤ Cq * 4 ^ dq * (L + 1) ^ E := by
      calc q' j ≤ Cq * (4 * L + 1) ^ dq := hq_bd (4 * L)
        _ ≤ Cq * (4 * (L + 1)) ^ dq := Nat.mul_le_mul_left Cq (Nat.pow_le_pow_left h4L dq)
        _ = Cq * 4 ^ dq * (L + 1) ^ dq := by rw [mul_pow, mul_assoc]
        _ ≤ Cq * 4 ^ dq * (L + 1) ^ E :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega))
    have hpL : p' j ≤ Cp * 4 ^ dp * (L + 1) ^ E := by
      calc p' j ≤ Cp * (4 * L + 1) ^ dp := hp_bd (4 * L)
        _ ≤ Cp * (4 * (L + 1)) ^ dp := Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left h4L dp)
        _ = Cp * 4 ^ dp * (L + 1) ^ dp := by rw [mul_pow, mul_assoc]
        _ ≤ Cp * 4 ^ dp * (L + 1) ^ E :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega))
    have h2j : 2 * j + 2 ≤ 3 * (L + 1) ^ E := by
      have hL1 : L + 1 ≤ (L + 1) ^ E := Nat.le_self_pow (by omega) (L + 1)
      omega
    have hsum : 2 * j + 2 + q' j + p' j ≤ K * (L + 1) ^ E := by
      dsimp only [K]
      have : (Cq * 4 ^ dq + Cp * 4 ^ dp + 3) * (L + 1) ^ E =
          Cq * 4 ^ dq * (L + 1) ^ E + Cp * 4 ^ dp * (L + 1) ^ E + 3 * (L + 1) ^ E := by ring
      omega
    have hpowD : (2 * j + 2 + q' j + p' j) ^ D ≤ K ^ D * (L + 1) ^ (D * E) := by
      calc (2 * j + 2 + q' j + p' j) ^ D ≤ (K * (L + 1) ^ E) ^ D := Nat.pow_le_pow_left hsum D
        _ = K ^ D * ((L + 1) ^ E) ^ D := mul_pow _ _ _
        _ = K ^ D * (L + 1) ^ (D * E) := by rw [← pow_mul, mul_comm E D]
    have h2mD : 2 ^ (D * stage2 (stage1 j)) ≤ (L + 1) ^ D := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (h2m.trans (Nat.le_succ L)) D
    have hterm2 :
        C * 2 ^ (D * stage2 (stage1 j)) * (2 * j + 2 + q' j + p' j) ^ D + 1 ≤
          (C * K ^ D + 1) * (L + 1) ^ (D + D * E + E) := by
      have h1 : 1 ≤ (L + 1) ^ (D + D * E + E) := Nat.one_le_pow _ _ (Nat.succ_pos L)
      have h2 : (L + 1) ^ (D + D * E) ≤ (L + 1) ^ (D + D * E + E) :=
        Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
      calc C * 2 ^ (D * stage2 (stage1 j)) * (2 * j + 2 + q' j + p' j) ^ D + 1
          ≤ C * (L + 1) ^ D * (K ^ D * (L + 1) ^ (D * E)) + 1 := by
            gcongr
        _ = C * K ^ D * (L + 1) ^ (D + D * E) + 1 := by rw [pow_add]; ring
        _ ≤ C * K ^ D * (L + 1) ^ (D + D * E + E) + (L + 1) ^ (D + D * E + E) := by
            gcongr
        _ = (C * K ^ D + 1) * (L + 1) ^ (D + D * E + E) := by ring
    have hqp : q' j + p' j ≤ 2 * K * (L + 1) ^ (D + D * E + E) := by
      have hE : (L + 1) ^ E ≤ (L + 1) ^ (D + D * E + E) :=
        Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
      have : q' j + p' j ≤ K * (L + 1) ^ E := by omega
      calc q' j + p' j ≤ K * (L + 1) ^ E := this
        _ ≤ K * (L + 1) ^ (D + D * E + E) := Nat.mul_le_mul_left K hE
        _ ≤ 2 * K * (L + 1) ^ (D + D * E + E) := by
            have := Nat.zero_le (K * (L + 1) ^ (D + D * E + E)); nlinarith
    have ht_le : t j ≤ polyBound.eval L := by
      have hpe : polyBound.eval L =
          (2 * K + c * (C * K ^ D + 1)) * (L + 1) ^ (D + D * E + E) := by
        simp [polyBound, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add]
      rw [hpe]
      dsimp only [t]
      have hc := Nat.mul_le_mul_left c hterm2
      have hdist :
          (2 * K + c * (C * K ^ D + 1)) * (L + 1) ^ (D + D * E + E) =
            2 * K * (L + 1) ^ (D + D * E + E) +
              c * ((C * K ^ D + 1) * (L + 1) ^ (D + D * E + E)) := by ring
      omega
    exact le_trans (by exact_mod_cast ht_le) hj
  refine ⟨t, ht_subexp, q', p', fun z => V (padReduce z.1, z.2),
    fun j => by dsimp only [t]; omega, fun j => by dsimp only [t]; omega, ?_, hV⟩
  refine ⟨k, State, hFin, tm, fun w y r => ?_⟩
  have hrun := htm (w, List.ofFn y ++ List.ofFn r)
  have hlen_pair :
      (encPair encBits encBits (w, List.ofFn y ++ List.ofFn r)).length + 1 =
        2 * w.length + 2 + q' w.length + p' w.length := by
    have hy : (List.ofFn y).length = q' w.length := List.length_ofFn
    have hr : (List.ofFn r).length = p' w.length := List.length_ofFn
    have h1 : (encBits w).length = w.length := rfl
    have h2 : (encBits (List.ofFn y ++ List.ofFn r)).length = q' w.length + p' w.length := by
      change (List.ofFn y ++ List.ofFn r).length = q' w.length + p' w.length
      rw [List.length_append, hy, hr]
    rw [length_encPair]
    dsimp only
    omega
  have hbound :
      c * (C * 2 ^ (D * ν (w, List.ofFn y ++ List.ofFn r)) *
          ((encPair encBits encBits (w, List.ofFn y ++ List.ofFn r)).length + 1) ^ D + 1) ≤
        t w.length := by
    rw [hlen_pair]
    dsimp only [ν, t]
    omega
  have hfeq : f ((w, List.ofFn y ++ List.ofFn r), 2 ^ ν (w, List.ofFn y ++ List.ofFn r)) =
      V (padReduce w, List.ofFn y ++ List.ofFn r) := by
    simp only [f, ν, padReduce_eq, makePaddingFromPow_two_pow]
  dsimp only at hrun
  rw [hfeq] at hrun
  exact ⟨hrun.1, hrun.2.1.mono hbound, hrun.2.2.mono hbound⟩

/-- Pulling back `padPromise A ∈ PromiseMA` yields `A ∈ PromiseMATIME(t)` for a subexponential
`t`. -/
theorem padPromise_mem_PromiseMA_imp_subexp_MATIME {A : PromiseProblem (List Bool)}
    (h : padPromise A ∈ PromiseMA encPadWord) :
    ∃ t : ℕ → ℕ, IsSubexponential t ∧ A ∈ PromiseMATIME t encBits := by
  obtain ⟨q, p, V, hVpoly, hV⟩ := h
  refine mem_PromiseMATIME_of_padReduce A q p V hVpoly fun w => ?_
  have hlen : (encPadWord (padReduce w)).length = 4 * padReduceLen w.length := by
    rw [encPadWord_length, padReduce_length]
  have hw := hV (padReduce w)
  rw [hlen] at hw
  exact ⟨fun hy => hw.1 ((padReduce_mem_yes_iff A w).mpr hy),
    fun hn => hw.2 ((padReduce_mem_no_iff A w).mpr hn)⟩

/-- Pulling back `padPromiseCeil A ∈ PromiseMA` yields `A ∈ PromiseMATIME(t)` for a subexponential
`t`. -/
theorem padPromiseCeil_mem_PromiseMA_imp_subexp_MATIME {A : PromiseProblem (List Bool)}
    (h : padPromiseCeil A ∈ PromiseMA encPadWord) :
    ∃ t : ℕ → ℕ, IsSubexponential t ∧ A ∈ PromiseMATIME t encBits := by
  obtain ⟨q, p, V, hVpoly, hV⟩ := h
  refine mem_PromiseMATIME_of_padReduce A q p V hVpoly fun w => ?_
  have hlen : (encPadWord (padReduce w)).length = 4 * padReduceLen w.length := by
    rw [encPadWord_length, padReduce_length]
  have hw := hV (padReduce w)
  rw [hlen] at hw
  exact ⟨fun hy => hw.1 ((padReduce_mem_yes_ceil_iff A w).mpr hy),
    fun hn => hw.2 ((padReduce_mem_no_ceil_iff A w).mpr hn)⟩

/-! ### Theorem 5 (`thm:main`): Neither `BQP` nor `MA` Contains Any Member of `ℱ` Under `ETH-QMA` -/

/-- **Theorem 5 (`thm:main`)**: If `ETH-QMA` holds, then neither `PromiseBQP` nor `PromiseMA`
contains any member of the problem family `ℱ` (`FamilyF`, literal Eq. 1 padding). -/
theorem thm_main (hETH : ETH_QMA) :
    ∀ Q ∈ FamilyF, Q ∉ PromiseBQP encPadWord ∧ Q ∉ PromiseMA encPadWord := by
  rintro Q ⟨A, hA, rfl⟩
  constructor
  · intro hBQP
    obtain ⟨t, ht, hmem⟩ := padPromise_mem_PromiseBQP_imp_subexp_BQTIME hBQP
    exact (hETH t ht A hA).2 hmem
  · intro hMA
    obtain ⟨t, ht, hmem⟩ := padPromise_mem_PromiseMA_imp_subexp_MATIME hMA
    exact (hETH t ht A hA).1 hmem

/-- **Theorem 5 (Section 3.2 ceiling variant)**: If `ETH-QMA` holds, then neither `PromiseBQP` nor
`PromiseMA` contains any member of `FamilyFCeil` (whose members are simultaneously verified in
`QMASPACE(O(log n / log log n))` with `o(n)`-qubit proofs via `padded_mem_QMASPACE_sublog`). -/
theorem thm_main_ceil (hETH : ETH_QMA) :
    ∀ Q ∈ FamilyFCeil, Q ∉ PromiseBQP encPadWord ∧ Q ∉ PromiseMA encPadWord := by
  rintro Q ⟨A, hA, rfl⟩
  constructor
  · intro hBQP
    obtain ⟨t, ht, hmem⟩ := padPromiseCeil_mem_PromiseBQP_imp_subexp_BQTIME hBQP
    exact (hETH t ht A hA).2 hmem
  · intro hMA
    obtain ⟨t, ht, hmem⟩ := padPromiseCeil_mem_PromiseMA_imp_subexp_MATIME hMA
    exact (hETH t ht A hA).1 hmem

/-! ### Concrete Ground Non-Vacuity Witnesses -/

/-- Concrete non-trivial promise problem on `{0, 1}^*`: accept binary strings whose first bit is
`true`, reject those starting with `false` or empty. -/
@[expose] def firstBitPromise : PromiseProblem (List Bool) :=
  PromiseProblem.ofSet { w : List Bool | w.head? = some true }

/-- Classical states of the concrete witness verifier `firstBitVerifier`. -/
inductive FirstBitState : Type where
  | q0
  | q1
  | acc
  | rej
  deriving DecidableEq, Repr

instance : Fintype FirstBitState where
  elems := {.q0, .q1, .acc, .rej}
  complete s := by cases s <;> simp

/-- Concrete 4-state quantum verifier (Definition 1) deciding `firstBitPromise` in 2 steps and
1 cell of classical/quantum work space with zero proof qubits. -/
noncomputable def firstBitVerifier : QuantumVerifier Bool where
  S := FirstBitState
  K := Unit
  blank := ()
  T := Unit
  k := 1
  hk := Nat.one_pos
  s₀ := .q0
  τ₀ := ()
  sAcc := .acc
  sRej := .rej
  hAccNeRej := by decide
  δ₁ _ _ _ := SelectiveQuantumOp.deterministic 1 ()
  δ₂ s σ _ _ :=
    match s.1 with
    | .q0 => (.q1, (), .right, .stay, .stay, false)
    | _ =>
      match σ with
      | .sym true => (.acc, (), .stay, .stay, .stay, false)
      | _ => (.rej, (), .stay, .stay, .stay, false)

private theorem branchMatrix_zero {α : Type} (V : QuantumVerifier α) (w : List α)
    {B m : ℕ} (c : QCfg V w.length B m) (hnh : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej) (τ : V.T) :
    V.branchMatrix w c hnh τ 0 = 0 := by
  simp only [QuantumVerifier.branchMatrix_eq]
  have h0 : (((V.δ₁ ⟨c.s, hnh⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ).map
      (fun E => embedMatrix (activeEmb V.k B m c.posQ) E * 0 *
        (embedMatrix (activeEmb V.k B m c.posQ) E).conjTranspose)).sum = 0 := by
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    induction ((V.δ₁ ⟨c.s, hnh⟩ (readInput w c.posI.1) (c.tapeC c.posC)).kraus τ) with
    | nil => rfl
    | cons _ l ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  rw [h0]
  split_ifs <;> simp

private theorem firstBitVerifier_branchMatrix (w : List Bool) {B m : ℕ}
    (c : QCfg firstBitVerifier w.length B m)
    (hnh : c.s ≠ firstBitVerifier.sAcc ∧ c.s ≠ firstBitVerifier.sRej)
    (ρ : Matrix (Fin (firstBitVerifier.k + B + m) → Bool)
      (Fin (firstBitVerifier.k + B + m) → Bool) ℂ) :
    firstBitVerifier.branchMatrix w c hnh () ρ = ρ := by
  have hdP :
      (firstBitVerifier.δ₂ ⟨c.s, hnh⟩ (readInput w c.posI.1) (c.tapeC c.posC) ()).2.2.2.2.2 =
        false := by
    dsimp [firstBitVerifier]
    cases hs : c.s
    · simp
    · cases readInput w c.posI.1 with
      | leftEnd | rightEnd => simp
      | sym b => cases b <;> simp
    · exact absurd hs hnh.1
    · exact absurd hs hnh.2
  change firstBitVerifier.branchMatrix w c hnh firstBitVerifier.τ₀ ρ = ρ
  rw [QuantumVerifier.branchMatrix_eq]
  simp only [show firstBitVerifier.τ₀ = () from rfl, hdP, Bool.false_eq_true, false_and,
    ↓reduceDIte]
  have hkraus : (firstBitVerifier.δ₁ ⟨c.s, hnh⟩ (readInput w c.posI.1)
      (c.tapeC c.posC)).kraus () = [1] := by
    change (SelectiveQuantumOp.deterministic 1 ()).kraus () = [1]
    simp [SelectiveQuantumOp.deterministic_kraus]
  rw [hkraus]
  simp [embedMatrix_one]

private theorem firstBitVerifier_stepQState_run (w : List Bool) {B : ℕ} (hB : 0 < B) (m : ℕ)
    (ψ : Qubits m) (t : ℕ) (c₁ c₂ : QCfg firstBitVerifier w.length B m)
    (ht : ∀ c, firstBitVerifier.runQState w hB m ψ t c =
      if c = c₁ then initDensityMatrix firstBitVerifier.k B m ψ else 0)
    (hnh : c₁.s ≠ firstBitVerifier.sAcc ∧ c₁.s ≠ firstBitVerifier.sRej)
    (hnext : firstBitVerifier.nextQCfg w hB c₁ hnh () = c₂) :
    ∀ c', firstBitVerifier.runQState w hB m ψ (t + 1) c' =
      if c' = c₂ then initDensityMatrix firstBitVerifier.k B m ψ else 0 := by
  intro c'
  rw [QuantumVerifier.runQState_eq, Function.iterate_succ_apply', ← QuantumVerifier.runQState_eq,
    QuantumVerifier.stepQState_eq]
  simp_rw [ht]
  rw [Finset.sum_eq_single c₁]
  · rw [dite_eq_left_of_eq_true (eq_true hnh), Fintype.sum_eq_single firstBitVerifier.τ₀]
    · have hτ0 : firstBitVerifier.τ₀ = () := rfl
      rw [hτ0, hnext, ite_eq_left rfl, firstBitVerifier_branchMatrix]
      by_cases hc' : c' = c₂
      · subst hc'; simp
      · simp [hc', Ne.symm hc']
    · intro τ hτ; exact absurd (Subsingleton.elim (α := Unit) τ firstBitVerifier.τ₀) hτ
  · intro d _ hd
    rw [ite_eq_right hd]
    by_cases hdn : d.s ≠ firstBitVerifier.sAcc ∧ d.s ≠ firstBitVerifier.sRej
    · rw [dite_eq_left_of_eq_true (eq_true hdn)]
      refine Finset.sum_eq_zero fun τ _ => ?_
      simp only [branchMatrix_zero, ite_self]
    · simp only [dite_eq_right_of_eq_false (eq_false hdn), ite_self]
  · intro h; exact absurd (Finset.mem_univ c₁) h

/-- Concrete non-vacuity witness: `firstBitPromise` lies in `InQMASPACEWithProofLen` with
logarithmic space and constant proof length `0`, and therefore `padPromiseCeil firstBitPromise`
instantiates `padded_mem_QMASPACE_sublog` unconditionally. -/
theorem firstBitPromise_inQMASPACE :
    InQMASPACEWithProofLen firstBitPromise (fun n => Nat.log 2 n + 1) (fun _ => 0) := by
  refine ⟨firstBitVerifier, 0, 0, Polynomial.C 2, ?_, ?_, ?_⟩
  · -- SafeWork on all inputs `w`
    intro w m ψ _ r c hne hnh τ
    let hpos := Nat.succ_pos (0 * (Nat.log 2 w.length + 1) + 0)
    have hc : c.s = FirstBitState.q0 ∨ c.s = FirstBitState.q1 := by
      cases hs : c.s with
      | q0 => exact Or.inl rfl
      | q1 => exact Or.inr rfl
      | acc => exact absurd hs hnh.1
      | rej => exact absurd hs hnh.2
    rcases hc with hs | hs
    · -- State `q0` is only reachable at step `r = 0`
      cases r with
      | zero =>
        simp only [QuantumVerifier.runQState_eq, Function.iterate_zero_apply,
          QuantumVerifier.initQState_eq] at hne
        have heq : c = firstBitVerifier.initQCfg w.length hpos m := by
          by_contra h
          exact hne (ite_eq_right h)
        subst heq
        simp only [QuantumVerifier.initQCfg_eq, firstBitVerifier]
        refine ⟨fun _ => by decide, fun h => by omega, fun _ => by decide,
          fun _ => by decide, fun _ => by decide, fun _ => by decide⟩
      | succ r' =>
        exfalso
        apply hne
        rw [QuantumVerifier.runQState_eq, Function.iterate_succ_apply',
          ← QuantumVerifier.runQState_eq, QuantumVerifier.stepQState_eq]
        refine Finset.sum_eq_zero fun d _ => ?_
        by_cases hd : d.s ≠ firstBitVerifier.sAcc ∧ d.s ≠ firstBitVerifier.sRej
        · rw [dite_eq_left_of_eq_true (eq_true hd)]
          refine Finset.sum_eq_zero fun τ' _ => ?_
          have hne_next : firstBitVerifier.nextQCfg w hpos d hd τ' ≠ c := by
            intro hnext
            have hs0 := congrArg QCfg.s hnext
            rw [hs] at hs0
            rw [QuantumVerifier.nextQCfg_eq] at hs0
            simp only [firstBitVerifier] at hs0
            cases hds : d.s <;> simp only [hds] at hs0
            · exact FirstBitState.noConfusion hs0
            · cases hro : readInput w d.posI.1 with
              | leftEnd | rightEnd => rw [hro] at hs0; exact FirstBitState.noConfusion hs0
              | sym b => cases b <;> (rw [hro] at hs0; exact FirstBitState.noConfusion hs0)
            · exact absurd hds hd.1
            · exact absurd hds hd.2
          simp [hne_next]
        · rw [dite_eq_right_of_eq_false (eq_false hd)]
          have hdc : d ≠ c := fun h => hd (h ▸ hnh)
          simp [hdc]
    · -- State `q1` never moves any head
      have hd2 : firstBitVerifier.δ₂ ⟨c.s, hnh⟩ (readInput w c.posI.1) (c.tapeC c.posC) τ =
          match readInput w c.posI.1 with
          | .sym true => (.acc, (), .stay, .stay, .stay, false)
          | _ => (.rej, (), .stay, .stay, .stay, false) := by
        dsimp [firstBitVerifier]
        cases hds : c.s
        · exact FirstBitState.noConfusion (hs.symm.trans hds)
        · rfl
        · exact absurd hds hnh.1
        · exact absurd hds hnh.2
      rw [hd2]
      cases readInput w c.posI.1 with
      | leftEnd | rightEnd =>
        refine ⟨fun _ => by decide, fun _ => by decide, fun _ => by decide,
          fun _ => by decide, fun _ => by decide, fun _ => by decide⟩
      | sym b =>
        cases b <;>
          refine ⟨fun _ => by decide, fun _ => by decide, fun _ => by decide,
            fun _ => by decide, fun _ => by decide, fun _ => by decide⟩
  · -- Completeness on `w ∈ firstBitPromise.yes` (`w.head? = some true`)
    intro w hw
    have hhead : w.head? = some true := hw
    cases w with
    | nil => simp at hhead
    | cons b bs =>
      have hb : b = true := by simpa using hhead
      subst hb
      refine ⟨0, le_rfl, ket default, norm_ket _, ?_⟩
      let hpos := Nat.succ_pos (0 * (Nat.log 2 (true :: bs).length + 1) + 0)
      let c0 := firstBitVerifier.initQCfg (true :: bs).length hpos 0
      let c1 : QCfg firstBitVerifier (true :: bs).length
          (Nat.succ (0 * (Nat.log 2 (true :: bs).length + 1) + 0)) 0 :=
        { s := FirstBitState.q1, τ := (), posI := ⟨1, by simp⟩,
          posC := ⟨0, hpos⟩, tapeC := fun _ => (), posQ := ⟨0, hpos⟩, posP := ⟨0, Nat.one_pos⟩ }
      let c2 : QCfg firstBitVerifier (true :: bs).length
          (Nat.succ (0 * (Nat.log 2 (true :: bs).length + 1) + 0)) 0 :=
        { s := FirstBitState.acc, τ := (), posI := ⟨1, by simp⟩,
          posC := ⟨0, hpos⟩, tapeC := fun _ => (), posQ := ⟨0, hpos⟩, posP := ⟨0, Nat.one_pos⟩ }
      have hnh0 : c0.s ≠ firstBitVerifier.sAcc ∧ c0.s ≠ firstBitVerifier.sRej := by
        simp [c0, QuantumVerifier.initQCfg_eq, firstBitVerifier]
      have hnh1 : c1.s ≠ firstBitVerifier.sAcc ∧ c1.s ≠ firstBitVerifier.sRej := by
        simp [c1, firstBitVerifier]
      have hnext0 : firstBitVerifier.nextQCfg (true :: bs) hpos c0 hnh0 () = c1 := by
        ext <;> simp [c0, c1, QuantumVerifier.nextQCfg_eq, QuantumVerifier.initQCfg_eq,
          firstBitVerifier, moveFin_eq]
      have hnext1 : firstBitVerifier.nextQCfg (true :: bs) hpos c1 hnh1 () = c2 := by
        ext <;> simp [c1, c2, QuantumVerifier.nextQCfg_eq, firstBitVerifier, moveFin_eq,
          readInput_eq]
      have hr0 : ∀ c, firstBitVerifier.runQState (true :: bs) hpos 0 (ket default) 0 c =
          if c = c0 then initDensityMatrix firstBitVerifier.k _ 0 (ket default) else 0 := by
        intro c; rfl
      have hr1 := firstBitVerifier_stepQState_run (true :: bs) hpos 0 (ket default) 0 c0 c1 hr0 hnh0
        hnext0
      have hr2 := firstBitVerifier_stepQState_run (true :: bs) hpos 0 (ket default) 1 c1 c2 hr1 hnh1
        hnext1
      simp only [Polynomial.eval_C, QuantumVerifier.acceptProbAt_eq]
      simp_rw [hr2]
      rw [Finset.sum_eq_single c2]
      · have hc2s : c2.s = firstBitVerifier.sAcc := rfl
        rw [ite_eq_left hc2s, ite_eq_left rfl, trace_initDensityMatrix, norm_ket]
        norm_num
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (Finset.mem_univ c2) h
  · -- Soundness on `w ∈ firstBitPromise.no` (`w.head? ≠ some true`)
    intro w hw m ψ hψ
    have hnot : w.head? ≠ some true := hw
    let hpos := Nat.succ_pos (0 * (Nat.log 2 w.length + 1) + 0)
    let c0 := firstBitVerifier.initQCfg w.length hpos m
    let c1 : QCfg firstBitVerifier w.length
        (Nat.succ (0 * (Nat.log 2 w.length + 1) + 0)) m :=
      { s := FirstBitState.q1, τ := (), posI := ⟨1, by omega⟩, posC := ⟨0, hpos⟩,
        tapeC := fun _ => (), posQ := ⟨0, hpos⟩, posP := ⟨0, Nat.succ_pos m⟩ }
    let c3 : QCfg firstBitVerifier w.length
        (Nat.succ (0 * (Nat.log 2 w.length + 1) + 0)) m :=
      { s := FirstBitState.rej, τ := (), posI := ⟨1, by omega⟩, posC := ⟨0, hpos⟩,
        tapeC := fun _ => (), posQ := ⟨0, hpos⟩, posP := ⟨0, Nat.succ_pos m⟩ }
    have hnh0 : c0.s ≠ firstBitVerifier.sAcc ∧ c0.s ≠ firstBitVerifier.sRej := by
      simp [c0, QuantumVerifier.initQCfg_eq, firstBitVerifier]
    have hnh1 : c1.s ≠ firstBitVerifier.sAcc ∧ c1.s ≠ firstBitVerifier.sRej := by
      simp [c1, firstBitVerifier]
    have hnext0 : firstBitVerifier.nextQCfg w hpos c0 hnh0 () = c1 := by
      ext <;> simp [c0, c1, QuantumVerifier.nextQCfg_eq, QuantumVerifier.initQCfg_eq,
        firstBitVerifier, moveFin_eq]
    have hread1 : readInput w 1 ≠ .sym true := by
      cases w with
      | nil => simp [readInput_eq]
      | cons b bs =>
        cases b
        · simp [readInput_eq]
        · exact absurd rfl hnot
    have hnext1 : firstBitVerifier.nextQCfg w hpos c1 hnh1 () = c3 := by
      cases hr : readInput w 1 with
      | leftEnd | rightEnd =>
        ext <;> simp [QuantumVerifier.nextQCfg_eq, c1, c3, firstBitVerifier, hr, moveFin_eq]
      | sym b =>
        cases b
        · ext <;> simp [QuantumVerifier.nextQCfg_eq, c1, c3, firstBitVerifier, hr, moveFin_eq]
        · exact absurd hr hread1
    have hr0 : ∀ c, firstBitVerifier.runQState w hpos m ψ 0 c =
        if c = c0 then initDensityMatrix firstBitVerifier.k _ m ψ else 0 := by
      intro c; rfl
    have hr1 := firstBitVerifier_stepQState_run w hpos m ψ 0 c0 c1 hr0 hnh0 hnext0
    have hr2 := firstBitVerifier_stepQState_run w hpos m ψ 1 c1 c3 hr1 hnh1 hnext1
    simp only [Polynomial.eval_C, QuantumVerifier.rejectProbAt_eq]
    simp_rw [hr2]
    rw [Finset.sum_eq_single c3]
    · have hc3s : c3.s = firstBitVerifier.sRej := rfl
      rw [ite_eq_left hc3s, ite_eq_left rfl, trace_initDensityMatrix, hψ]
      norm_num
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ c3) h

/-- Non-vacuous concrete instantiation of the Section 3.2 main verifier theorem
`padded_mem_QMASPACE_sublog` on `firstBitPromise`. -/
theorem padded_firstBitPromise_mem_QMASPACE_sublog :
    ∃ mBound : ℕ → ℕ,
      InQMASPACEWithProofLen (padPromiseCeil firstBitPromise) sublogSpace mBound ∧
      (fun n : ℕ => (mBound n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
  padded_mem_QMASPACE_sublog firstBitPromise 0 (by simpa using firstBitPromise_inQMASPACE)

/-- Every `UniformCircuitFamily` yields a polynomial-time `TimeUniformCircuitFamily`, confirming
that `PromiseBQP` embeds into `PromiseBQTIME` and `TimeUniformCircuitFamily` is inhabited. -/
theorem exists_timeUniformCircuitFamily_of_uniform (F : UniformCircuitFamily) :
    ∃ C D : ℕ, ∃ F' : TimeUniformCircuitFamily (fun n => C * (n + 1) ^ D),
      ∀ x : List Bool, F'.acceptProb x = F.acceptProb x := by
  obtain ⟨Tw, Sw, hTw, hSw, hOw⟩ := F.computableInPolyTime_width.exists_computableInO
  obtain ⟨Tg, Sg, hTg, hSg, hOg⟩ := F.computableInPolyTime_gates.exists_computableInO
  obtain ⟨c1, d1, h1⟩ := hTw.exists_le
  obtain ⟨c2, d2, h2⟩ := hSw.exists_le
  obtain ⟨c3, d3, h3⟩ := hTg.exists_le
  obtain ⟨c4, d4, h4⟩ := hSg.exists_le
  let C := c1 + c2 + c3 + c4
  let D := max (max d1 d2) (max d3 d4)
  have hle : ∀ (c d : ℕ), c ≤ C → d ≤ D →
      ∀ n, c * ((encUnary n).length + 1) ^ d ≤ C * (n + 1) ^ D :=
    fun c d hc hd n => by
      simp only [encUnary_apply, List.length_replicate]
      exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos n) hd)
  refine ⟨C, D,
    { width := F.width
      gates := F.gates
      computableInO_width := hOw.mono_le
        (fun n => (h1 n).trans (hle c1 d1 (by omega) (by omega) n))
        (fun n => (h2 n).trans (hle c2 d2 (by omega) (by omega) n))
      computableInO_gates := hOg.mono_le
        (fun n => (h3 n).trans (hle c3 d3 (by omega) (by omega) n))
        (fun n => (h4 n).trans (hle c4 d4 (by omega) (by omega) n))
      le_width := F.le_width
      width_pos := F.width_pos
      wellFormed := F.wellFormed },
    fun _ => rfl⟩

end Papers.arxiv_2505_08462
