module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.ExpBFSRun
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential QSETH and Linear Quantum Instance Complexity for `SAT`

This module derives the exponential-time part of **Theorem 4 (Part 2)**:
1. `ExpQDecidableInVarTime` and `ExpQSETH`: uniform quantum circuit families indexed by
   `(inputLength, numVars)` whose circuit generation time, space, and gate count are bounded by
   `O(T v · (n + v + 1)^e)`.
2. Bridges `expQSETH_implies_QSETH` (`ExpQSETH → QSETH`) and
   `expQSETH_implies_not_NP_subset_BQP` (`ExpQSETH → ¬ NP ⊆ BQP`).
3. Turnkey exponential padding compilation of `expBfsWidth`/`expBfsGates` via
   `ComputableInPolyTime.exists_computableInO_pad` and `binary_min_unary'`, producing a single
   universal compilation exponent `D_univ ≥ 1` independent of `δ, γ, V₀`.
4. `qicWithGap_sat_linear_of_ExpQSETH` and its `StrictMono` infinite-sequence corollary
   `qicWithGap_sat_linear_seq_of_ExpQSETH`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM GateCode Finset

/-! ### Section 1: Exponential QSETH Definition & Bridges -/

/-- A CNF decision problem `A` is quantum-decidable in variable-indexed time `T` if some circuit
pair `(width, gates)` indexed by `(n, v) = (|encCNF φ|, φ.numVars)` is computable in time and
charged space `C * (T v + 1) * (n + v + 1)^e` and decides `φ ∈ A` with gate count bounded by
`C * (T v + 1) * (n + v + 1)^e`. -/
@[expose] def ExpQDecidableInVarTime (A : Set (CNF ℕ)) (T : ℕ → ℕ) : Prop :=
  ∃ (width : ℕ × ℕ → ℕ) (gates : ℕ × ℕ → List GateCode) (C e : ℕ),
    ComputableInO width (encPair encUnary encUnary) encUnary
      (fun p => C * (T p.2 + 1) * (p.1 + p.2 + 1) ^ e)
      (fun p => C * (T p.2 + 1) * (p.1 + p.2 + 1) ^ e) ∧
    ComputableInO gates (encPair encUnary encUnary) (encList encGateCode)
      (fun p => C * (T p.2 + 1) * (p.1 + p.2 + 1) ^ e)
      (fun p => C * (T p.2 + 1) * (p.1 + p.2 + 1) ^ e) ∧
    ∀ φ : CNF ℕ,
      (encCNF φ).length ≤ width ((encCNF φ).length, φ.numVars) ∧
      0 < width ((encCNF φ).length, φ.numVars) ∧
      (∀ g ∈ gates ((encCNF φ).length, φ.numVars),
        g.WellFormed (width ((encCNF φ).length, φ.numVars))) ∧
      ((gates ((encCNF φ).length, φ.numVars)).length : ℝ) ≤
        C * ((T φ.numVars : ℝ) + 1) * (((encCNF φ).length : ℝ) + φ.numVars + 1) ^ e ∧
      (φ ∈ A →
        2 / 3 ≤ acceptProb (width ((encCNF φ).length, φ.numVars))
          (gates ((encCNF φ).length, φ.numVars)) (encCNF φ)) ∧
      (φ ∉ A →
        acceptProb (width ((encCNF φ).length, φ.numVars))
          (gates ((encCNF φ).length, φ.numVars)) (encCNF φ) ≤ 1 / 3)

/-- Exponential-time Quantum Strong Exponential Time Hypothesis (`ExpQSETH`): for every `ε > 0`,
`SAT` is not quantum-decidable in variable-indexed time `⌈2 ^ ((1 / 2 - ε) * v)⌉`. -/
@[expose] def ExpQSETH : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ExpQDecidableInVarTime SAT (fun v => Nat.ceil ((2 : ℝ) ^ ((1 / 2 - ε) * (v : ℝ))))

private lemma encPair_unary_length_le (p : ℕ × ℕ) :
    (encPair encUnary encUnary p).length ≤ 3 * (p.1 + p.2 + 1) := by
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

private lemma encPair_unary_add_one_pow_le (p : ℕ × ℕ) (d : ℕ) :
    ((encPair encUnary encUnary p).length + 1) ^ d ≤ 4 ^ d * (p.1 + p.2 + 1) ^ d := by
  have h1 : (encPair encUnary encUnary p).length + 1 ≤ 4 * (p.1 + p.2 + 1) := by
    have := encPair_unary_length_le p; omega
  simpa [Nat.mul_pow] using Nat.pow_le_pow_left h1 d

private theorem qDecidableInGateCount_implies_expQDecidable
    (A : Set (CNF ℕ)) {ε : ℝ}
    (h : QDecidableInGateCount A (fun φ => (2 : ℝ) ^ ((1 / 2 - ε) * (φ.numVars : ℝ)))) :
    ExpQDecidableInVarTime A (fun v => Nat.ceil ((2 : ℝ) ^ ((1 / 2 - ε) * (v : ℝ)))) := by
  obtain ⟨F, C, e, hlen, hacc⟩ := h
  let fstU : ℕ × ℕ → ℕ := Prod.fst
  have hfstU : ComputableInPolyTime fstU (encPair encUnary encUnary) encUnary := .fst _ _
  have hw_poly : ComputableInPolyTime (fun p : ℕ × ℕ => F.width p.1)
      (encPair encUnary encUnary) encUnary :=
    F.computableInPolyTime_width.comp hfstU
  have hg_poly : ComputableInPolyTime (fun p : ℕ × ℕ => F.gates p.1)
      (encPair encUnary encUnary) (encList encGateCode) :=
    F.computableInPolyTime_gates.comp hfstU
  obtain ⟨dw, hwO⟩ := qMainComputableInO_of_polyTime hw_poly
  obtain ⟨dg, hgO⟩ := qMainComputableInO_of_polyTime hg_poly
  let T : ℕ → ℕ := fun v => Nat.ceil ((2 : ℝ) ^ ((1 / 2 - ε) * (v : ℝ)))
  let E : ℕ := max e (max dw dg)
  let K : ℕ := max C (max (4 ^ dw) (4 ^ dg)) + 1
  have hpowE : ∀ (p : ℕ × ℕ) (d : ℕ), d ≤ E →
      ((encPair encUnary encUnary p).length + 1) ^ d ≤
        4 ^ d * (T p.2 + 1) * (p.1 + p.2 + 1) ^ E := by
    intro p d hd
    have h1 := encPair_unary_add_one_pow_le p d
    have h2 : (p.1 + p.2 + 1) ^ d ≤ (p.1 + p.2 + 1) ^ E :=
      Nat.pow_le_pow_right (by omega) hd
    have h3 : 1 ≤ T p.2 + 1 := Nat.succ_pos _
    calc ((encPair encUnary encUnary p).length + 1) ^ d
        ≤ 4 ^ d * (p.1 + p.2 + 1) ^ d := h1
      _ ≤ 4 ^ d * (p.1 + p.2 + 1) ^ E := Nat.mul_le_mul_left _ h2
      _ ≤ 4 ^ d * (T p.2 + 1) * (p.1 + p.2 + 1) ^ E := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h3)
  have hK_w : ∀ p : ℕ × ℕ, ((encPair encUnary encUnary p).length + 1) ^ dw ≤
      K * (T p.2 + 1) * (p.1 + p.2 + 1) ^ E := fun p => by
    have h := hpowE p dw (le_trans (le_max_left dw dg) (le_max_right e _))
    have h4 : 4 ^ dw ≤ K := by dsimp [K]; omega
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4))
  have hK_g : ∀ p : ℕ × ℕ, ((encPair encUnary encUnary p).length + 1) ^ dg ≤
      K * (T p.2 + 1) * (p.1 + p.2 + 1) ^ E := fun p => by
    have h := hpowE p dg (le_trans (le_max_right dw dg) (le_max_right e _))
    have h4 : 4 ^ dg ≤ K := by dsimp [K]; omega
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4))
  refine ⟨fun p => F.width p.1, fun p => F.gates p.1, K, E,
    hwO.mono_le hK_w hK_w, hgO.mono_le hK_g hK_g, fun φ => ?_⟩
  refine ⟨F.le_width _, F.width_pos _, F.wellFormed _, ?_, (hacc φ).1, (hacc φ).2⟩
  have h1 := hlen φ
  have h2pow : (2 : ℝ) ^ ((1 / 2 - ε) * (φ.numVars : ℝ)) + 1 ≤ (T φ.numVars : ℝ) + 1 := by
    have := Nat.le_ceil ((2 : ℝ) ^ ((1 / 2 - ε) * (φ.numVars : ℝ)))
    dsimp [T]; linarith
  have hlenR : ((encCNF φ).length : ℝ) + 1 ≤ ((encCNF φ).length : ℝ) + φ.numVars + 1 := by
    have : (0 : ℝ) ≤ φ.numVars := Nat.cast_nonneg _
    linarith
  have hpowR : (((encCNF φ).length : ℝ) + 1) ^ e ≤
      (((encCNF φ).length : ℝ) + φ.numVars + 1) ^ E := by
    have hp1 : (((encCNF φ).length : ℝ) + 1) ^ e ≤
        (((encCNF φ).length : ℝ) + φ.numVars + 1) ^ e :=
      pow_le_pow_left₀ (by positivity) hlenR e
    have hp2 : (((encCNF φ).length : ℝ) + φ.numVars + 1) ^ e ≤
        (((encCNF φ).length : ℝ) + φ.numVars + 1) ^ E :=
      pow_le_pow_right₀ (by have : (0 : ℝ) ≤ (encCNF φ).length := Nat.cast_nonneg _; linarith)
        (le_max_left e _)
    exact hp1.trans hp2
  have hCK : (C : ℝ) ≤ K := by exact_mod_cast (by dsimp [K]; omega : C ≤ K)
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 - ε) * (φ.numVars : ℝ)) + 1 := by positivity
  calc ((F.gates (encCNF φ).length).length : ℝ)
      ≤ C * ((2 : ℝ) ^ ((1 / 2 - ε) * (φ.numVars : ℝ)) + 1) * ((encCNF φ).length + 1) ^ e := h1
    _ ≤ K * ((T φ.numVars : ℝ) + 1) * (((encCNF φ).length : ℝ) + φ.numVars + 1) ^ E := by
      gcongr

/-- **Bridge 1**: Exponential-time `ExpQSETH` implies the gate-count `QSETH` of `Defs.lean`. -/
theorem expQSETH_implies_QSETH (hExp : ExpQSETH) : QSETH :=
  fun ε hε hQ => hExp ε hε (qDecidableInGateCount_implies_expQDecidable SAT hQ)

/-- **Bridge 2**: `ExpQSETH` implies `NP ⊈ BQP`. -/
theorem expQSETH_implies_not_NP_subset_BQP (hExp : ExpQSETH) :
    ¬ NP encBits ⊆ BQP encBits := by
  intro hsub
  have himg_NP : (encCNF '' SAT) ∈ NP encBits := by
    let V : List Bool × List Bool → Bool := fun p =>
      decide (encCNF (cnfDecoder.decode p.1) = p.1) &&
        SAT.verifier (cnfDecoder.decode p.1, p.2)
    have hV : ComputableInPolyTime V (encPair encBits encBits) encBool := by
      let encP := encPair encBits encBits
      have h1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encP encBits := .fst _ _
      have h2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encP encBits := .snd _ _
      have hφ := cnfDecoder.computableInPolyTime.comp h1
      have heq := ((ComputableInPolyTime.of_eq (f := encCNF) fun _ => rfl).comp hφ).decide_eq' h1
      have hva := SAT.computableInPolyTime_verifier.comp (hφ.prod h2)
      exact ComputableInPolyTime.bool_and.comp (heq.prod hva)
    refine ⟨Polynomial.X, V, hV, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨φ, hφ, rfl⟩
      obtain ⟨w, hw, hvw⟩ := (SAT.isVerifier φ).mp hφ
      refine ⟨w, by simpa using hw, ?_⟩
      simp only [V, cnfDecoder.decode_enc, decide_true, Bool.true_and, hvw]
    · rintro ⟨w, hw, hvw⟩
      have hand := Bool.and_eq_true_iff.mp hvw
      have hsat : cnfDecoder.decode x ∈ SAT :=
        (SAT.isVerifier _).mpr ⟨w, by simpa [of_decide_eq_true hand.1] using hw, hand.2⟩
      exact ⟨cnfDecoder.decode x, hsat, of_decide_eq_true hand.1⟩
  obtain ⟨F, hF⟩ : SAT ∈ BQP encCNF := SAT_mem_BQP_of_encCNF_image (hsub himg_NP)
  obtain ⟨d, hgO⟩ := qMainComputableInO_of_polyTime F.computableInPolyTime_gates
  obtain ⟨c_len, hc_len⟩ := hgO.length_le
  have hgate_le : ∀ φ : CNF ℕ,
      ((F.gates (encCNF φ).length).length : ℝ) ≤
        c_len * (4 ^ d + 1) * ((2 : ℝ) ^ ((1 / 2 - (1 / 4 : ℝ)) * (φ.numVars : ℝ)) + 1) *
          ((encCNF φ).length + 1) ^ d := by
    intro φ
    set n := (encCNF φ).length
    have h1 : (F.gates n).length ≤ (encList encGateCode (F.gates n)).length :=
      length_le_length_encList encGateCode (F.gates n)
    have h2 := hc_len n
    have h3 : (encUnary n).length + 1 ≤ 2 * (n + 1) := by
      simp only [encUnary_apply, List.length_replicate]; omega
    have h4 : ((encUnary n).length + 1) ^ d + 1 ≤ 4 ^ d * (n + 1) ^ d + 1 := by
      have hp : ((encUnary n).length + 1) ^ d ≤ 2 ^ d * (n + 1) ^ d := by
        simpa [Nat.mul_pow] using Nat.pow_le_pow_left h3 d
      have h24 : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by omega) d
      exact Nat.add_le_add_right (hp.trans (Nat.mul_le_mul_right _ h24)) 1
    have hnat : (F.gates n).length ≤ c_len * (4 ^ d + 1) * (n + 1) ^ d := by
      have h5 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos n)
      calc (F.gates n).length ≤ (encList encGateCode (F.gates n)).length := h1
        _ ≤ c_len * (((encUnary n).length + 1) ^ d + 1) := h2
        _ ≤ c_len * (4 ^ d * (n + 1) ^ d + 1) := Nat.mul_le_mul_left _ h4
        _ ≤ c_len * (4 ^ d * (n + 1) ^ d + (n + 1) ^ d) := by gcongr
        _ = c_len * (4 ^ d + 1) * (n + 1) ^ d := by ring
    have hR : ((F.gates n).length : ℝ) ≤ c_len * (4 ^ d + 1) * ((n : ℝ) + 1) ^ d := by
      exact_mod_cast hnat
    have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 - (1 / 4 : ℝ)) * (φ.numVars : ℝ)) + 1 := by
      have : (0 : ℝ) < (2 : ℝ) ^ ((1 / 2 - (1 / 4 : ℝ)) * (φ.numVars : ℝ)) := by positivity
      linarith
    calc ((F.gates n).length : ℝ)
        ≤ c_len * (4 ^ d + 1) * ((n : ℝ) + 1) ^ d := hR
      _ ≤ c_len * (4 ^ d + 1) * ((2 : ℝ) ^ ((1 / 2 - (1 / 4 : ℝ)) * (φ.numVars : ℝ)) + 1) *
            ((n : ℝ) + 1) ^ d := by
        nlinarith [show (0 : ℝ) ≤ c_len * (4 ^ d + 1) * ((n : ℝ) + 1) ^ d by positivity]
  exact expQSETH_implies_QSETH hExp (1 / 4) (by norm_num)
    ⟨F, c_len * (4 ^ d + 1), d, fun φ => by
      simpa [mul_assoc] using hgate_le φ, hF⟩

/-! ### Section 2: Classical Small-Variable `SAT` Circuit & CNF Variable Count Bounds -/

private def constEnumLe : ℕ → ℕ → List (List Bool)
  | 0, _ => []
  | k + 1, v => if v = k then Cslib.BitString.enumList k else constEnumLe k v

private lemma constEnumLe_eq_of_lt {V₀ v : ℕ} (hv : v < V₀) :
    constEnumLe V₀ v = Cslib.BitString.enumList v := by
  induction V₀ with
  | zero => cases hv
  | succ k ih =>
    simp only [constEnumLe]
    split_ifs with heq
    · subst heq; rfl
    · exact ih (by omega)

private lemma computableInPolyTime_constEnumLe (V₀ : ℕ) :
    ComputableInPolyTime (constEnumLe V₀) encUnary (encList encBits) := by
  induction V₀ with
  | zero => exact .const (encOut := encList encBits) []
  | succ k ih =>
    have htest : ComputableInPolyTime (fun v : ℕ => decide (v = k)) encUnary encBool :=
      ComputableInPolyTime.id'.decide_eq' (.const k)
    exact (ComputableInPolyTime.ite htest (.const (Cslib.BitString.enumList k)) ih).of_enc_eq
      fun v => by simp only [constEnumLe, decide_eq_true_eq]

private lemma smallSatFamily (V₀ : ℕ) :
    ∃ F : UniformCircuitFamily, ∀ φ : CNF ℕ, φ.numVars < V₀ →
      (φ ∈ SAT → F.acceptProb (encCNF φ) = 1) ∧
      (φ ∉ SAT → F.acceptProb (encCNF φ) = 0) := by
  let smallPred : ℕ × List Bool → Bool := fun p =>
    let φ := cnfDecoder.decode p.2
    decide (encCNF φ = p.2 ∧
      (constEnumLe V₀ φ.distinctVars.length).any (evalDistinctVars φ))
  let smallBits : ℕ × List Bool → List Bool := fun p => [smallPred p]
  have hsmallBits : ComputableInPolyTime smallBits (encPair encUnary encBits) encBits := by
    let encP := encPair encUnary encBits
    have hx : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encP encBits := .snd _ _
    have hφ := cnfDecoder.computableInPolyTime.comp hx
    have heq := ((ComputableInPolyTime.of_eq (f := encCNF) fun _ => rfl).comp hφ).decide_eq' hx
    have hdvlen := (ComputableInPolyTime.length_list encNat).comp
      (SAT.computableInPolyTime_distinctVars.comp hφ)
    have henum := (computableInPolyTime_constEnumLe V₀).comp hdvlen
    have hany : ComputableInPolyTime (fun p : ℕ × List Bool =>
        (constEnumLe V₀ (cnfDecoder.decode p.2).distinctVars.length).any
          (evalDistinctVars (cnfDecoder.decode p.2))) encP encBool := by
      refine ComputableInPolyTime.anyWithInput henum ?_
      have hr1 := (ComputableInPolyTime.fst encP encBits)
      have hr2 := (ComputableInPolyTime.snd encP encBits)
      exact computableInPolyTime_evalDistinctVars.comp ((hφ.comp hr1).prod hr2)
    have hand := ComputableInPolyTime.bool_and.comp (heq.prod hany)
    refine (ComputableInPolyTime.ite hand
      (.const (encOut := encBits) [true]) (.const (encOut := encBits) [false])).of_enc_eq
        fun p => by
      dsimp only [smallBits, smallPred, Function.comp_apply, encBits_apply]
      by_cases h1 : encCNF (cnfDecoder.decode p.2) = p.2 <;>
        by_cases h2 : (constEnumLe V₀ (cnfDecoder.decode p.2).distinctVars.length).any
          (evalDistinctVars (cnfDecoder.decode p.2)) = true <;>
        simp [h1, h2]
  obtain ⟨circ, hcode, heval⟩ := CircuitValue.exists_uniformCircuitFamily
    ComputableInPolyTime.id' (ComputableInPolyTime.const 1) hsmallBits
  let F := UniformCircuitFamily.ofBooleanCircuits (fun n => circ n) hcode
  refine ⟨F, fun φ hlt => ?_⟩
  have hprob : F.acceptProb (encCNF φ) =
      if smallPred ((encCNF φ).length, encCNF φ) then 1 else 0 := by
    rw [UniformCircuitFamily.acceptProb_ofBooleanCircuits _ hcode]
    have hv := heval (encCNF φ).length (fun i => (encCNF φ)[i]) 0
    rw [show (List.ofFn fun i : Fin (encCNF φ).length => (encCNF φ)[i]) = encCNF φ from
      List.ofFn_getElem] at hv
    by_cases hp : smallPred ((encCNF φ).length, encCNF φ) = true <;>
      simp [smallBits, hp] at hv <;> simp [hv, hp]
  have hpred : smallPred ((encCNF φ).length, encCNF φ) = true ↔ φ ∈ SAT := by
    dsimp only [smallPred]
    rw [cnfDecoder.decode_enc]
    have hdv_lt : φ.distinctVars.length < V₀ := by
      rw [CNF.length_distinctVars]; exact hlt
    rw [constEnumLe_eq_of_lt hdv_lt]
    simp only [decide_eq_true_eq, true_and, List.any_eq_true, Cslib.BitString.mem_enumList]
    exact (mem_SAT_iff_exists_evalDistinctVars φ).symm
  rw [hprob]
  exact ⟨fun h => by simp [hpred.mpr h], fun h => by simp [mt hpred.mp h]⟩

private lemma numVars_le_padCNFTo_assignPrefix (φ : CNF ℕ) (b : List Bool) (M : ℕ) :
    φ.numVars ≤ (padCNFTo (assignPrefix φ b) M).numVars := by
  classical
  have hsub : φ.distinctVars.toFinset ⊆ (padCNFTo (assignPrefix φ b) M).distinctVars.toFinset := by
    intro v hv
    rw [List.mem_toFinset, CNF.mem_distinctVars] at hv ⊢
    obtain ⟨c, hc, pol, hmem⟩ := CNF.mem_vars.mp hv
    have hc_asg : c ∈ assignPrefix φ b := List.mem_append_left _ hc
    have hc_pad : c ∈ padCNFTo (assignPrefix φ b) M := by
      rw [padCNFTo_eq]
      split_ifs with h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc_asg)
      · exact hc_asg
    exact CNF.mem_vars.mpr ⟨c, hc_pad, pol, hmem⟩
  have h1 : φ.numVars = φ.distinctVars.toFinset.card := by
    rw [← CNF.length_distinctVars, ← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  have h2 : (padCNFTo (assignPrefix φ b) M).numVars =
      (padCNFTo (assignPrefix φ b) M).distinctVars.toFinset.card := by
    rw [← CNF.length_distinctVars, ← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)]
  rw [h1, h2]
  exact Finset.card_le_card hsub

/-! ### Section 3: Universal Exponential-Padding Compiler for `ExpBFS` -/

private abbrev PadBfsKey := (ℕ × ℕ) × (ℕ × ℕ)

private abbrev encPadBfsKey : PadBfsKey ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

private noncomputable def padBfsWidthFun (δ₀ : ℝ) (q : PadBfsKey × ℕ) : ℕ :=
  let n := q.1.1.1
  let B := q.1.1.2
  let E_K := q.1.2.1
  let N_pad := q.2
  let S := min (2 ^ (B + 1) - 1) N_pad
  let K := min (2 ^ E_K) N_pad
  expBfsWidth δ₀ n S K

private noncomputable def padBfsGatesFun (δ₀ : ℝ) (q : PadBfsKey × ℕ) : List GateCode :=
  let n := q.1.1.1
  let B := q.1.1.2
  let E_K := q.1.2.1
  let N_pad := q.2
  let S := min (2 ^ (B + 1) - 1) N_pad
  let K := min (2 ^ E_K) N_pad
  expBfsGates δ₀ n S K

private lemma computableInPolyTime_padParamMap :
    ComputableInPolyTime (fun q : PadBfsKey × ℕ =>
        ((q.1.1.1, min (2 ^ (q.1.1.2 + 1) - 1) q.2), min (2 ^ q.1.2.1) q.2))
      (encPair encPadBfsKey encUnary) encExpParam := by
  let encQ := encPair encPadBfsKey encUnary
  have hkey : ComputableInPolyTime (fun q : PadBfsKey × ℕ => q.1) encQ encPadBfsKey := .fst _ _
  have hN : ComputableInPolyTime (fun q : PadBfsKey × ℕ => q.2) encQ encUnary := .snd _ _
  have hnb : ComputableInPolyTime (fun q : PadBfsKey × ℕ => q.1.1) encQ
      (encPair encUnary encUnary) :=
    (ComputableInPolyTime.fst _ _).comp hkey
  have hekm : ComputableInPolyTime (fun q : PadBfsKey × ℕ => q.1.2) encQ
      (encPair encUnary encUnary) :=
    (ComputableInPolyTime.snd _ _).comp hkey
  have hn : ComputableInPolyTime (fun q : PadBfsKey × ℕ => q.1.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hnb
  have hB : ComputableInPolyTime (fun q : PadBfsKey × ℕ => q.1.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hnb
  have hEK : ComputableInPolyTime (fun q : PadBfsKey × ℕ => q.1.2.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hekm
  have h2Bp1 : ComputableInPolyTime (fun q : PadBfsKey × ℕ => 2 ^ (q.1.1.2 + 1) - 1) encQ encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_two_pow.comp (hB.unary_add' (.const 1))) (.const 1)
  have hS : ComputableInPolyTime (fun q : PadBfsKey × ℕ => min (2 ^ (q.1.1.2 + 1) - 1) q.2)
      encQ encUnary :=
    (ComputableInPolyTime.binary_min_unary' hN h2Bp1).of_enc_eq fun q =>
      congrArg encUnary (Nat.min_comm _ _)
  have h2EK : ComputableInPolyTime (fun q : PadBfsKey × ℕ => 2 ^ q.1.2.1) encQ encNat :=
    ComputableInPolyTime.binary_two_pow.comp hEK
  have hK : ComputableInPolyTime (fun q : PadBfsKey × ℕ => min (2 ^ q.1.2.1) q.2)
      encQ encUnary :=
    (ComputableInPolyTime.binary_min_unary' hN h2EK).of_enc_eq fun q =>
      congrArg encUnary (Nat.min_comm _ _)
  exact ((hn.prod hS).prod hK).of_enc_eq fun _ => rfl

private lemma padBfs_eq_expBfs {δ₀ : ℝ} {n B E_K M : ℕ}
    (hBM : B + 1 ≤ M) (hEKM : E_K ≤ M) :
    padBfsWidthFun δ₀ (((n, B), (E_K, M)), 2 ^ M) =
        expBfsWidth δ₀ n (allEnumBitsLe B).length (2 ^ E_K) ∧
      padBfsGatesFun δ₀ (((n, B), (E_K, M)), 2 ^ M) =
        expBfsGates δ₀ n (allEnumBitsLe B).length (2 ^ E_K) := by
  have hS1 : 2 ^ (B + 1) - 1 ≤ 2 ^ M :=
    (Nat.sub_le _ 1).trans (Nat.pow_le_pow_right two_pos hBM)
  have hK1 : 2 ^ E_K ≤ 2 ^ M := Nat.pow_le_pow_right two_pos hEKM
  simp [padBfsWidthFun, padBfsGatesFun, min_eq_left hS1, min_eq_left hK1,
    length_allEnumBitsLe_eq]

private lemma exists_computableInO_padBfs (δ₀ : ℝ) :
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧
      ComputableInO (fun q : PadBfsKey => padBfsWidthFun δ₀ (q, 2 ^ q.2.2))
        encPadBfsKey encUnary
        (fun q => C * 2 ^ (D * q.2.2) * ((encPadBfsKey q).length + 1) ^ D)
        (fun q => C * 2 ^ (D * q.2.2) * ((encPadBfsKey q).length + 1) ^ D) ∧
      ComputableInO (fun q : PadBfsKey => padBfsGatesFun δ₀ (q, 2 ^ q.2.2))
        encPadBfsKey (encList encGateCode)
        (fun q => C * 2 ^ (D * q.2.2) * ((encPadBfsKey q).length + 1) ^ D)
        (fun q => C * 2 ^ (D * q.2.2) * ((encPadBfsKey q).length + 1) ^ D) := by
  have hν : ComputableInPolyTime (fun q : PadBfsKey => q.2.2) encPadBfsKey encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encUnary encUnary))
  have hw_poly : ComputableInPolyTime (padBfsWidthFun δ₀)
      (encPair encPadBfsKey encUnary) encUnary :=
    ((computableInPolyTime_expBfsWidth δ₀).comp computableInPolyTime_padParamMap).of_enc_eq fun q =>
      by rfl
  have hg_poly : ComputableInPolyTime (padBfsGatesFun δ₀)
      (encPair encPadBfsKey encUnary) (encList encGateCode) :=
    ((computableInPolyTime_expBfsGates δ₀).comp computableInPolyTime_padParamMap).of_enc_eq fun q =>
      by rfl
  obtain ⟨Cw, Dw, hwO⟩ := ComputableInPolyTime.exists_computableInO_pad hw_poly hν
  obtain ⟨Cg, Dg, hgO⟩ := ComputableInPolyTime.exists_computableInO_pad hg_poly hν
  let C := max Cw Cg + 1
  let D := max (max Dw Dg) 1
  have hCw : ∀ q : PadBfsKey, Cw * 2 ^ (Dw * q.2.2) * ((encPadBfsKey q).length + 1) ^ Dw ≤
      C * 2 ^ (D * q.2.2) * ((encPadBfsKey q).length + 1) ^ D := fun q => by
    have h1 : Cw ≤ C := by dsimp [C]; omega
    have h2 : 2 ^ (Dw * q.2.2) ≤ 2 ^ (D * q.2.2) :=
      Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _)
        (le_max_left _ _)))
    have h3 : ((encPadBfsKey q).length + 1) ^ Dw ≤ ((encPadBfsKey q).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
    gcongr
  have hCg : ∀ q : PadBfsKey, Cg * 2 ^ (Dg * q.2.2) * ((encPadBfsKey q).length + 1) ^ Dg ≤
      C * 2 ^ (D * q.2.2) * ((encPadBfsKey q).length + 1) ^ D := fun q => by
    have h1 : Cg ≤ C := by dsimp [C]; omega
    have h2 : 2 ^ (Dg * q.2.2) ≤ 2 ^ (D * q.2.2) :=
      Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _)
        (le_max_left _ _)))
    have h3 : ((encPadBfsKey q).length + 1) ^ Dg ≤ ((encPadBfsKey q).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))
    gcongr
  exact ⟨C, D, by dsimp [C]; omega, by dsimp [D]; omega, hwO.mono_le hCw hCw, hgO.mono_le hCg hCg⟩

/-! ### Section 4: Theorem 4, Part 2 — Linear `Qic` Lower Bound under `ExpQSETH` -/

private lemma exists_rational_upper_approx {D_univ : ℕ} (hD : 0 < D_univ)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hsum : (D_univ : ℝ) * (2 * δ + γ) < 1 / 2) :
    ∃ p_δ p_γ Q : ℕ, 1 ≤ Q ∧
      δ ≤ (p_δ : ℝ) / Q ∧ γ ≤ (p_γ : ℝ) / Q ∧
      (D_univ : ℝ) * (2 * ((p_δ : ℝ) / Q) + (p_γ : ℝ) / Q) < 1 / 2 := by
  have hgap : 0 < 1 / 2 - (D_univ : ℝ) * (2 * δ + γ) := by linarith
  have hDpos : (0 : ℝ) < D_univ := by exact_mod_cast hD
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) <
    (1 / 2 - (D_univ : ℝ) * (2 * δ + γ)) / (3 * D_univ) by positivity)
  refine ⟨Nat.ceil (δ * (Q₀ + 1)), Nat.ceil (γ * (Q₀ + 1)), Q₀ + 1, by omega, ?_, ?_, ?_⟩
  · have hQpos : (0 : ℝ) < (Q₀ + 1 : ℕ) := by positivity
    rw [le_div_iff₀ hQpos]
    simpa [Nat.cast_add, Nat.cast_one] using Nat.le_ceil (δ * (Q₀ + 1 : ℝ))
  · have hQpos : (0 : ℝ) < (Q₀ + 1 : ℕ) := by positivity
    rw [le_div_iff₀ hQpos]
    simpa [Nat.cast_add, Nat.cast_one] using Nat.le_ceil (γ * (Q₀ + 1 : ℝ))
  · have hQpos : (0 : ℝ) < (Q₀ + 1 : ℝ) := by positivity
    have hQlt : 1 / ((Q₀ : ℝ) + 1) < (1 / 2 - (D_univ : ℝ) * (2 * δ + γ)) / (3 * D_univ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hQ₀
    have hc1 : (Nat.ceil (δ * ((Q₀ : ℝ) + 1)) : ℝ) < δ * ((Q₀ : ℝ) + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hc2 : (Nat.ceil (γ * ((Q₀ : ℝ) + 1)) : ℝ) < γ * ((Q₀ : ℝ) + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hd1 : (Nat.ceil (δ * (Q₀ + 1)) : ℝ) / ((Q₀ + 1 : ℕ) : ℝ) < δ + 1 / ((Q₀ + 1 : ℝ)) := by
      push_cast; rw [div_lt_iff₀ hQpos]; field_simp [hQpos.ne']; linarith
    have hd2 : (Nat.ceil (γ * (Q₀ + 1)) : ℝ) / ((Q₀ + 1 : ℕ) : ℝ) < γ + 1 / ((Q₀ + 1 : ℝ)) := by
      push_cast; rw [div_lt_iff₀ hQpos]; field_simp [hQpos.ne']; linarith
    have h3 : 3 * (D_univ : ℝ) * (1 / ((Q₀ : ℝ) + 1)) <
        1 / 2 - (D_univ : ℝ) * (2 * δ + γ) := by
      rwa [lt_div_iff₀ (by positivity), mul_comm] at hQlt
    nlinarith

/-- **Theorem 4, Part 2 (`ExpQSETH` linear lower bound)**: for every fixed confidence gap `ε₀ > 0`,
assuming `ExpQSETH`, there exists a universal circuit-compilation degree `D_univ ≥ 1` (depending
only on `ε₀`) such that for all `δ, γ > 0` with `D_univ * (2 * δ + γ) < 1 / 2` and every variable
threshold `V₀`, there exists a satisfiable CNF formula `φ` with `V₀ ≤ φ.numVars` whose exponential
variable-time quantum instance complexity satisfies
`⌊δ * φ.numVars⌋ < QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) ε₀ (encCNF φ)`. -/
theorem qicWithGap_sat_linear_of_ExpQSETH (hQSETH : ExpQSETH) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ D_univ : ℕ, 0 < D_univ ∧ ∀ {δ γ : ℝ}, 0 < δ → 0 < γ →
      (D_univ : ℝ) * (2 * δ + γ) < 1 / 2 → ∀ V₀ : ℕ,
        ∃ φ : CNF ℕ, V₀ ≤ φ.numVars ∧ φ ∈ SAT ∧
          (Nat.floor (δ * (φ.numVars : ℝ)) : ℕ∞) <
            QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) ε₀ (encCNF φ) := by
  let δ₀ : ℝ := min ε₀ (1 / 2)
  have hδ0 : 0 < δ₀ := lt_min hε₀ (by norm_num)
  have hδ1 : δ₀ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C_pad, D_univ, hCpos, hDpos, hpadW, hpadG⟩ := exists_computableInO_padBfs δ₀
  refine ⟨D_univ, hDpos, fun {δ γ} hδ hγ hlin V₀ => ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨p_δ, p_γ, Q, hQ1, hδ_le, hγ_le, hrat⟩ :=
    exists_rational_upper_approx hDpos hδ hγ hlin
  let B_fn : ℕ → ℕ := fun v => (p_δ * (v + 1)) / Q
  let E_K_fn : ℕ → ℕ := fun v => (p_γ + Q - 1) / Q + (p_γ * v + Q - 1) / Q
  let M_fn : ℕ → ℕ := fun v => max (B_fn v + 1) (E_K_fn v)
  let keyFn : ℕ × ℕ → PadBfsKey := fun p => ((p.1, B_fn p.2), (E_K_fn p.2, M_fn p.2))
  have hB_poly : ComputableInPolyTime B_fn encUnary encUnary :=
    ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.unary_mul' (.const p_δ) (.unary_add' .id' (.const 1))) (.const Q)
  have hEK_poly : ComputableInPolyTime E_K_fn encUnary encUnary :=
    (ComputableInPolyTime.unary_div' (.const (p_γ + Q - 1)) (.const Q)).unary_add'
      (ComputableInPolyTime.unary_div'
        ((ComputableInPolyTime.unary_mul' (.const p_γ) .id').unary_add' (.const Q)
          |>.unary_sub' (.const 1)) (.const Q))
  have hM_poly : ComputableInPolyTime M_fn encUnary encUnary := by
    have hBp1 := hB_poly.unary_add' (.const 1)
    have hlt := ComputableInPolyTime.unary_lt.comp (hBp1.prod hEK_poly)
    exact (ComputableInPolyTime.ite' hlt hEK_poly hBp1).of_enc_eq fun v => by
      by_cases h : B_fn v + 1 < E_K_fn v
      · simp [M_fn, h, max_eq_right h.le]
      · simp [M_fn, h, max_eq_left (Nat.le_of_not_lt h)]
  have hkey_poly : ComputableInPolyTime keyFn (encPair encUnary encUnary) encPadBfsKey :=
    ((ComputableInPolyTime.fst encUnary encUnary).prod
      (hB_poly.comp (.snd encUnary encUnary))).prod
      ((hEK_poly.comp (.snd encUnary encUnary)).prod (hM_poly.comp (.snd encUnary encUnary)))
  obtain ⟨d_k, hkO⟩ := qMainComputableInO_of_polyTime hkey_poly
  obtain ⟨smallF, hsmallF⟩ := smallSatFamily V₀
  have hsw_poly : ComputableInPolyTime (fun p : ℕ × ℕ => smallF.width p.1)
      (encPair encUnary encUnary) encUnary :=
    smallF.computableInPolyTime_width.comp (.fst encUnary encUnary)
  have hsg_poly : ComputableInPolyTime (fun p : ℕ × ℕ => smallF.gates p.1)
      (encPair encUnary encUnary) (encList encGateCode) :=
    smallF.computableInPolyTime_gates.comp (.fst encUnary encUnary)
  obtain ⟨d_sw, hswO⟩ := qMainComputableInO_of_polyTime hsw_poly
  obtain ⟨d_sg, hsgO⟩ := qMainComputableInO_of_polyTime hsg_poly
  have hcond_poly : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < V₀))
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.snd encUnary encUnary).prod (.const V₀))
  obtain ⟨d_c, hcO⟩ := qMainComputableInO_of_polyTime hcond_poly
  obtain ⟨c_k_len, hc_k_len⟩ := hkO.length_le
  have hkey_len_bound : ∀ p : ℕ × ℕ,
      (encPadBfsKey (keyFn p)).length + 1 ≤
        (2 * c_k_len + 1) * 4 ^ d_k * (p.1 + p.2 + 1) ^ d_k := by
    intro p
    have h1 := hc_k_len p
    have h2 := encPair_unary_add_one_pow_le p d_k
    have h3 : 1 ≤ 4 ^ d_k * (p.1 + p.2 + 1) ^ d_k :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    calc (encPadBfsKey (keyFn p)).length + 1
        ≤ c_k_len * (((encPair encUnary encUnary p).length + 1) ^ d_k + 1) + 1 := by omega
      _ ≤ c_k_len * (4 ^ d_k * (p.1 + p.2 + 1) ^ d_k + 1) + 1 := by
          have := Nat.mul_le_mul_left c_k_len (Nat.add_le_add_right h2 1); omega
      _ ≤ (2 * c_k_len + 1) * (4 ^ d_k * (p.1 + p.2 + 1) ^ d_k) := by nlinarith
      _ = (2 * c_k_len + 1) * 4 ^ d_k * (p.1 + p.2 + 1) ^ d_k := by ring
  let ε : ℝ := 1 / 2 - (D_univ : ℝ) * (2 * ((p_δ : ℝ) / Q) + (p_γ : ℝ) / Q)
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let T_exp : ℕ → ℕ := fun v => Nat.ceil ((2 : ℝ) ^ ((1 / 2 - ε) * (v : ℝ)))
  have hM_bound : ∀ v : ℕ,
      (D_univ : ℝ) * (M_fn v : ℝ) ≤ (1 / 2 - ε) * (v : ℝ) + D_univ * (p_δ + 2 * p_γ + 3) := by
    intro v
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    have h1_B : (B_fn v : ℝ) + 1 ≤ (p_δ : ℝ) / Q * v + ((p_δ : ℝ) / Q + 1) := by
      have hdiv : (B_fn v : ℝ) ≤ (p_δ * ((v : ℝ) + 1)) / Q := by
        have := Nat.div_mul_le_self (p_δ * (v + 1)) Q
        have hmul : (B_fn v : ℝ) * Q ≤ p_δ * ((v : ℝ) + 1) := by exact_mod_cast this
        exact (le_div_iff₀ hQpos).mpr hmul
      have hpQ : (p_δ : ℝ) * ((v : ℝ) + 1) / Q = (p_δ : ℝ) / Q * v + (p_δ : ℝ) / Q := by ring
      linarith
    have h1_EK : (E_K_fn v : ℝ) ≤ (p_γ : ℝ) / Q * v + 2 * ((p_γ : ℝ) / Q) + 2 := by
      have hsub1 : p_γ + Q - 1 ≤ p_γ + Q := Nat.sub_le _ _
      have hsub2 : p_γ * v + Q - 1 ≤ p_γ * v + Q := Nat.sub_le _ _
      have hd1 : ((p_γ + Q - 1) / Q : ℕ) * Q ≤ p_γ + Q :=
        (Nat.div_mul_le_self _ _).trans hsub1
      have hd2 : ((p_γ * v + Q - 1) / Q : ℕ) * Q ≤ p_γ * v + Q :=
        (Nat.div_mul_le_self _ _).trans hsub2
      have hf1 : (((p_γ + Q - 1) / Q : ℕ) : ℝ) ≤ (p_γ : ℝ) / Q + 1 := by
        have hrew : (p_γ : ℝ) / Q + 1 = ((p_γ : ℝ) + Q) / Q := by field_simp [hQpos.ne']
        rw [hrew, le_div_iff₀ hQpos]
        exact_mod_cast hd1
      have hf2 : (((p_γ * v + Q - 1) / Q : ℕ) : ℝ) ≤ (p_γ : ℝ) / Q * v + 1 := by
        have hrew : (p_γ : ℝ) / Q * v + 1 = ((p_γ : ℝ) * v + Q) / Q := by field_simp [hQpos.ne']
        rw [hrew, le_div_iff₀ hQpos]
        exact_mod_cast hd2
      have hsum : (E_K_fn v : ℝ) = (((p_γ + Q - 1) / Q : ℕ) : ℝ) +
          (((p_γ * v + Q - 1) / Q : ℕ) : ℝ) := by push_cast [E_K_fn]; rfl
      have hpg_nn : (0 : ℝ) ≤ (p_γ : ℝ) / Q := by positivity
      have hpg1 : (p_γ : ℝ) / Q ≤ 2 * ((p_γ : ℝ) / Q) := by linarith
      linarith
    have hM_max : (M_fn v : ℝ) = max ((B_fn v : ℝ) + 1) (E_K_fn v : ℝ) := by
      dsimp only [M_fn]; push_cast; rfl
    have h_pδ_le : (p_δ : ℝ) / Q ≤ p_δ := div_le_self (by positivity) (by exact_mod_cast hQ1)
    have h_pγ_le : (p_γ : ℝ) / Q ≤ p_γ := div_le_self (by positivity) (by exact_mod_cast hQ1)
    have hM_le : (M_fn v : ℝ) ≤ (2 * ((p_δ : ℝ) / Q) + (p_γ : ℝ) / Q) * v +
        (p_δ + 2 * p_γ + 3) := by
      rw [hM_max, max_le_iff]
      constructor
      · have : (p_δ : ℝ) / Q * v ≤ (2 * ((p_δ : ℝ) / Q) + (p_γ : ℝ) / Q) * v := by
          have : (0 : ℝ) ≤ v := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ (p_δ : ℝ) / Q := by positivity
          have : (0 : ℝ) ≤ (p_γ : ℝ) / Q := by positivity
          nlinarith
        linarith
      · have : (p_γ : ℝ) / Q * v ≤ (2 * ((p_δ : ℝ) / Q) + (p_γ : ℝ) / Q) * v := by
          have : (0 : ℝ) ≤ v := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ (p_δ : ℝ) / Q := by positivity
          nlinarith
        linarith
    have hD_nn : (0 : ℝ) ≤ D_univ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hM_le hD_nn
    have heq : (D_univ : ℝ) * (2 * ((p_δ : ℝ) / Q) + (p_γ : ℝ) / Q) = 1 / 2 - ε := by
      dsimp [ε]; ring
    calc (D_univ : ℝ) * (M_fn v : ℝ)
        ≤ (D_univ : ℝ) * ((2 * ((p_δ : ℝ) / Q) + (p_γ : ℝ) / Q) * v +
            (p_δ + 2 * p_γ + 3)) := hmul
      _ = (1 / 2 - ε) * (v : ℝ) + D_univ * (p_δ + 2 * p_γ + 3) := by rw [← heq]; ring
  let C_2 := 2 ^ (D_univ * (p_δ + 2 * p_γ + 3)) + 1
  have htwo_pow_M_le : ∀ v : ℕ, 2 ^ (D_univ * M_fn v) ≤ C_2 * (T_exp v + 1) := fun v => by
    have hexpR := hM_bound v
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hrpow : (2 : ℝ) ^ ((D_univ : ℝ) * (M_fn v : ℝ)) ≤
        (2 : ℝ) ^ ((1 / 2 - ε) * (v : ℝ) + D_univ * (p_δ + 2 * p_γ + 3)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpR
    rw [Real.rpow_add h2pos] at hrpow
    have hc1 : (2 : ℝ) ^ ((D_univ : ℝ) * (M_fn v : ℝ)) = ((2 ^ (D_univ * M_fn v) : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Real.rpow_natCast]; push_cast; rfl
    have hc2 : (2 : ℝ) ^ ((D_univ : ℝ) * (p_δ + 2 * p_γ + 3 : ℝ)) =
        ((2 ^ (D_univ * (p_δ + 2 * p_γ + 3)) : ℕ) : ℝ) := by
      have hid : (D_univ : ℝ) * ((p_δ : ℝ) + 2 * p_γ + 3) =
          ((D_univ * (p_δ + 2 * p_γ + 3) : ℕ) : ℝ) := by push_cast; ring
      rw [hid, Real.rpow_natCast]; push_cast; rfl
    have hceil : (2 : ℝ) ^ ((1 / 2 - ε) * (v : ℝ)) ≤ T_exp v + 1 := by
      have := Nat.le_ceil ((2 : ℝ) ^ ((1 / 2 - ε) * (v : ℝ))); dsimp [T_exp]; linarith
    have hR : ((2 ^ (D_univ * M_fn v) : ℕ) : ℝ) ≤
        (C_2 : ℝ) * ((T_exp v : ℝ) + 1) := by
      rw [hc1] at hrpow
      have hp1 : (2 : ℝ) ^ ((1 / 2 - ε) * (v : ℝ)) *
            (2 : ℝ) ^ ((D_univ : ℝ) * (p_δ + 2 * p_γ + 3 : ℝ)) ≤
          ((T_exp v : ℝ) + 1) * ((2 ^ (D_univ * (p_δ + 2 * p_γ + 3)) : ℕ) : ℝ) := by
        rw [← hc2]
        exact mul_le_mul_of_nonneg_right hceil (by positivity)
      have hle_c2 : ((2 ^ (D_univ * (p_δ + 2 * p_γ + 3)) : ℕ) : ℝ) ≤ C_2 := by
        exact_mod_cast (Nat.le_add_right _ 1 : 2 ^ (D_univ * (p_δ + 2 * p_γ + 3)) ≤ C_2)
      nlinarith [show (0 : ℝ) ≤ (T_exp v : ℝ) + 1 by positivity]
    exact_mod_cast hR
  let Wbig : ℕ × ℕ → ℕ := fun p => padBfsWidthFun δ₀ (keyFn p, 2 ^ (keyFn p).2.2)
  let Gbig : ℕ × ℕ → List GateCode := fun p => padBfsGatesFun δ₀ (keyFn p, 2 ^ (keyFn p).2.2)
  let Wmain : ℕ × ℕ → ℕ := fun p => if decide (p.2 < V₀) then smallF.width p.1 else Wbig p
  let Gmain : ℕ × ℕ → List GateCode :=
    fun p => if decide (p.2 < V₀) then smallF.gates p.1 else Gbig p
  let E_all := max (max d_sw d_sg) (max d_c (d_k * D_univ))
  let C_poly := C_pad * ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ * C_2 +
    4 ^ d_sw + 4 ^ d_sg + 4 ^ d_c + 1
  have hbig_bound : ∀ p : ℕ × ℕ,
      C_pad * 2 ^ (D_univ * (keyFn p).2.2) * ((encPadBfsKey (keyFn p)).length + 1) ^ D_univ ≤
        C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all := fun p => by
    have hk := Nat.pow_le_pow_left (hkey_len_bound p) D_univ
    rw [Nat.mul_pow, ← Nat.pow_mul] at hk
    have hE : (p.1 + p.2 + 1) ^ (d_k * D_univ) ≤ (p.1 + p.2 + 1) ^ E_all :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hM := htwo_pow_M_le p.2
    have hC : C_pad * C_2 * ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ ≤ C_poly := by
      have hcomm : C_pad * C_2 * ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ =
          C_pad * ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ * C_2 := by ring
      rw [hcomm]; dsimp only [C_poly]
      exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    calc C_pad * 2 ^ (D_univ * (keyFn p).2.2) * ((encPadBfsKey (keyFn p)).length + 1) ^ D_univ
        ≤ C_pad * (C_2 * (T_exp p.2 + 1)) *
            (((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ * (p.1 + p.2 + 1) ^ (d_k * D_univ)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) hk
      _ ≤ (C_pad * C_2 * ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ) *
            (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all := by
          have : C_pad * (C_2 * (T_exp p.2 + 1)) *
              (((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ * (p.1 + p.2 + 1) ^ (d_k * D_univ)) =
              (C_pad * C_2 * ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ) *
              (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ (d_k * D_univ) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hE
      _ ≤ C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
  have hpoly_in_E : ∀ (p : ℕ × ℕ) (d : ℕ), d ≤ E_all →
      ((encPair encUnary encUnary p).length + 1) ^ d ≤
        4 ^ d * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all := fun p d hd => by
    have h1 := encPair_unary_add_one_pow_le p d
    have h2 : (p.1 + p.2 + 1) ^ d ≤ (p.1 + p.2 + 1) ^ E_all := Nat.pow_le_pow_right (by omega) hd
    calc ((encPair encUnary encUnary p).length + 1) ^ d
        ≤ 4 ^ d * (p.1 + p.2 + 1) ^ d := h1
      _ ≤ 4 ^ d * (p.1 + p.2 + 1) ^ E_all := Nat.mul_le_mul_left _ h2
      _ ≤ 4 ^ d * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h4dc : 4 ^ d_c ≤ C_poly := by
    dsimp only [C_poly]; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have h4dsw : 4 ^ d_sw ≤ C_poly := by
    dsimp only [C_poly]
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have h4dsg : 4 ^ d_sg ≤ C_poly := by
    dsimp only [C_poly]
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hc_mono := hcO.mono_le
    (fun p => (hpoly_in_E p d_c (le_trans (le_max_left _ _) (le_max_right _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4dc)))
    (fun p => (hpoly_in_E p d_c (le_trans (le_max_left _ _) (le_max_right _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4dc)))
  have hsw_mono := hswO.mono_le
    (fun p => (hpoly_in_E p d_sw (le_trans (le_max_left _ _) (le_max_left _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4dsw)))
    (fun p => (hpoly_in_E p d_sw (le_trans (le_max_left _ _) (le_max_left _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4dsw)))
  have hsg_mono := hsgO.mono_le
    (fun p => (hpoly_in_E p d_sg (le_trans (le_max_right _ _) (le_max_left _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4dsg)))
    (fun p => (hpoly_in_E p d_sg (le_trans (le_max_right _ _) (le_max_left _ _))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4dsg)))
  have h4k : 4 ^ d_k ≤ C_poly := by
    have h41 : 4 ^ d_k ≤ ((2 * c_k_len + 1) * 4 ^ d_k) := Nat.le_mul_of_pos_left _ (by omega)
    have h42 : ((2 * c_k_len + 1) * 4 ^ d_k) ≤ ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ :=
      Nat.le_self_pow hDpos.ne' _
    have hC2' : 1 ≤ C_2 := Nat.le_add_left 1 _
    have hprod : 4 ^ d_k ≤ C_pad * ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ * C_2 := by
      calc 4 ^ d_k ≤ ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ := h41.trans h42
        _ ≤ C_pad * ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ := Nat.le_mul_of_pos_left _ hCpos
        _ ≤ C_pad * ((2 * c_k_len + 1) * 4 ^ d_k) ^ D_univ * C_2 := Nat.le_mul_of_pos_right _ hC2'
    dsimp only [C_poly]
    exact hprod.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hbigW_O : ComputableInO Wbig (encPair encUnary encUnary) encUnary
      (fun p => C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)
      (fun p => C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all) := by
    have hcomp := hpadW.comp hkO
    refine hcomp.mono 2 (fun p => ?_) (fun p => ?_) <;>
    · have hp1 := hpoly_in_E p d_k (le_trans (Nat.le_mul_of_pos_right d_k hDpos)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hp2 := hbig_bound p
      have h1 : ((encPair encUnary encUnary p).length + 1) ^ d_k ≤
          C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all :=
        hp1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4k))
      omega
  have hbigG_O : ComputableInO Gbig (encPair encUnary encUnary) (encList encGateCode)
      (fun p => C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)
      (fun p => C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all) := by
    have hcomp := hpadG.comp hkO
    refine hcomp.mono 2 (fun p => ?_) (fun p => ?_) <;>
    · have hp1 := hpoly_in_E p d_k (le_trans (Nat.le_mul_of_pos_right d_k hDpos)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hp2 := hbig_bound p
      have h1 : ((encPair encUnary encUnary p).length + 1) ^ d_k ≤
          C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all :=
        hp1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4k))
      omega
  have hWmain_O_raw := hc_mono.ite hsw_mono hbigW_O
  have hGmain_O_raw := hc_mono.ite hsg_mono hbigG_O
  obtain ⟨c_gw, hc_gw⟩ := hGmain_O_raw.length_le
  let C_fin := max (3 * c_gw + 1) 4 * C_poly + c_gw + 4
  have hite : ∀ (b : Bool) (x : ℕ), x + (if b = true then x else x) = 2 * x := fun b x => by
    cases b <;> simp <;> ring
  have h2C : ∀ P : ℕ, 2 * (C_poly * P) ≤ C_fin * P := fun P => by
    have hm4 : 2 ≤ max (3 * c_gw + 1) 4 := le_trans (by decide) (le_max_right _ _)
    calc 2 * (C_poly * P) = 2 * C_poly * P := by ring
      _ ≤ max (3 * c_gw + 1) 4 * C_poly * P :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm4)
      _ ≤ C_fin * P := by
          dsimp only [C_fin]
          exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hWmain_O : ComputableInO Wmain (encPair encUnary encUnary) encUnary
      (fun p => C_fin * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)
      (fun p => C_fin * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all) :=
    hWmain_O_raw.mono 3 (fun p => by
      rw [hite]
      calc 2 * (C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)
          = 2 * (C_poly * ((T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)) := by ring
        _ ≤ C_fin * ((T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all) := h2C _
        _ ≤ 3 * (C_fin * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all + 1) := by
            rw [Nat.mul_assoc]; omega)
      (fun p => by
      rw [hite]
      calc 2 * (C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)
          = 2 * (C_poly * ((T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)) := by ring
        _ ≤ C_fin * ((T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all) := h2C _
        _ ≤ 3 * (C_fin * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all + 1) := by
            rw [Nat.mul_assoc]; omega)
  have hGmain_O : ComputableInO Gmain (encPair encUnary encUnary) (encList encGateCode)
      (fun p => C_fin * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)
      (fun p => C_fin * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all) :=
    hGmain_O_raw.mono 3 (fun p => by
      rw [hite]
      calc 2 * (C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)
          = 2 * (C_poly * ((T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)) := by ring
        _ ≤ C_fin * ((T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all) := h2C _
        _ ≤ 3 * (C_fin * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all + 1) := by
            rw [Nat.mul_assoc]; omega)
      (fun p => by
      rw [hite]
      calc 2 * (C_poly * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)
          = 2 * (C_poly * ((T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all)) := by ring
        _ ≤ C_fin * ((T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all) := h2C _
        _ ≤ 3 * (C_fin * (T_exp p.2 + 1) * (p.1 + p.2 + 1) ^ E_all + 1) := by
            rw [Nat.mul_assoc]; omega)
  refine hQSETH ε hε_pos ⟨Wmain, Gmain, C_fin, E_all, hWmain_O, hGmain_O, fun φ => ?_⟩
  set n := (encCNF φ).length
  set v := φ.numVars
  have hG_len : ((Gmain (n, v)).length : ℝ) ≤
      C_fin * ((T_exp v : ℝ) + 1) * ((n : ℝ) + v + 1) ^ E_all := by
    have hnat : (Gmain (n, v)).length ≤ C_fin * (T_exp v + 1) * (n + v + 1) ^ E_all := by
      have h1 : (Gmain (n, v)).length ≤ (encList encGateCode (Gmain (n, v))).length :=
        length_le_length_encList encGateCode _
      have h2 := hc_gw (n, v)
      dsimp only at h2
      rw [hite] at h2
      have h3 : 1 ≤ (T_exp v + 1) * (n + v + 1) ^ E_all :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
      have h4 : c_gw * (2 * (C_poly * (T_exp v + 1) * (n + v + 1) ^ E_all) + 1) ≤
          C_fin * (T_exp v + 1) * (n + v + 1) ^ E_all := by
        have hcm : 2 * c_gw ≤ max (3 * c_gw + 1) 4 :=
          le_trans (by omega) (le_max_left _ _)
        calc c_gw * (2 * (C_poly * (T_exp v + 1) * (n + v + 1) ^ E_all) + 1)
            = (2 * c_gw) * C_poly * ((T_exp v + 1) * (n + v + 1) ^ E_all) + c_gw * 1 := by ring
          _ ≤ max (3 * c_gw + 1) 4 * C_poly * ((T_exp v + 1) * (n + v + 1) ^ E_all) +
                c_gw * ((T_exp v + 1) * (n + v + 1) ^ E_all) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcm))
                (Nat.mul_le_mul_left _ h3)
          _ = (max (3 * c_gw + 1) 4 * C_poly + c_gw) *
                ((T_exp v + 1) * (n + v + 1) ^ E_all) := by ring
          _ ≤ C_fin * (T_exp v + 1) * (n + v + 1) ^ E_all := by
              dsimp only [C_fin]
              rw [Nat.mul_assoc]
              exact Nat.mul_le_mul_right _ (Nat.le_add_right _ 4)
      exact h1.trans (h2.trans h4)
    exact_mod_cast hnat
  by_cases hv : v < V₀
  · have hWge : n ≤ Wmain (n, v) ∧ 0 < Wmain (n, v) := by
      simp only [Wmain, hv, decide_true, ↓reduceIte]
      exact ⟨smallF.le_width n, smallF.width_pos n⟩
    have hwf : ∀ g ∈ Gmain (n, v), g.WellFormed (Wmain (n, v)) := by
      simp only [Gmain, Wmain, hv, decide_true, ↓reduceIte]
      exact smallF.wellFormed n
    have hacc := hsmallF φ hv
    refine ⟨hWge.1, hWge.2, hwf, hG_len, ?_, ?_⟩
    · intro hφ
      have h1 : acceptProb (Wmain (n, v)) (Gmain (n, v)) (encCNF φ) = 1 := by
        simp only [Wmain, Gmain, hv, decide_true, ↓reduceIte]
        exact hacc.1 hφ
      linarith
    · intro hφ
      have h0 : acceptProb (Wmain (n, v)) (Gmain (n, v)) (encCNF φ) = 0 := by
        simp only [Wmain, Gmain, hv, decide_true, ↓reduceIte]
        exact hacc.2 hφ
      linarith
  · have hv_ge : V₀ ≤ v := Nat.le_of_not_lt hv
    have heq := padBfs_eq_expBfs (δ₀ := δ₀) (n := n) (B := B_fn v) (E_K := E_K_fn v)
      (M := M_fn v) (le_max_left _ _) (le_max_right _ _)
    have hW_eq :
        Wmain (n, v) = expBfsWidth δ₀ n (allEnumBitsLe (B_fn v)).length (2 ^ E_K_fn v) := by
      simp only [Wmain, hv, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact heq.1
    have hG_eq :
        Gmain (n, v) = expBfsGates δ₀ n (allEnumBitsLe (B_fn v)).length (2 ^ E_K_fn v) := by
      simp only [Gmain, hv, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact heq.2
    rw [hW_eq, hG_eq]
    refine ⟨(expBfsWidth_ge δ₀ n _ _).1, (expBfsWidth_ge δ₀ n _ _).2,
      expBfsGates_wf δ₀ n _ _, by rw [← hG_eq]; exact hG_len, ?_, ?_⟩
    · intro hφ
      refine expBfs_accept (t := varExpTime γ) hδ0 hδ1 φ rfl ?_ ?_ hφ
      · intro b
        have hvt := varExpTime_padCNFTo_assignPrefix_le hγ.le φ b (satPadLen n)
        refine hvt.trans (Nat.pow_le_pow_right two_pos ?_)
        have hc1 : Nat.ceil γ ≤ (p_γ + Q - 1) / Q := by
          refine Nat.ceil_le.mpr ?_
          have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
          have hce : (p_γ : ℝ) ≤ (((p_γ + Q - 1) / Q : ℕ) : ℝ) * Q := by
            have hlt : p_γ + Q - 1 < Q * ((p_γ + Q - 1) / Q + 1) :=
              Nat.lt_mul_div_succ (p_γ + Q - 1) hQ1
            have hle_nat : p_γ ≤ ((p_γ + Q - 1) / Q) * Q := by
              have hmul : ((p_γ + Q - 1) / Q) * Q + Q = Q * ((p_γ + Q - 1) / Q + 1) := by ring
              omega
            exact_mod_cast hle_nat
          exact hγ_le.trans ((div_le_iff₀ hQpos).mpr hce)
        have hc2 : Nat.ceil (γ * (φ.numVars : ℝ)) ≤ (p_γ * v + Q - 1) / Q := by
          refine Nat.ceil_le.mpr ?_
          have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
          have hlt : p_γ * v + Q - 1 < Q * ((p_γ * v + Q - 1) / Q + 1) :=
            Nat.lt_mul_div_succ (p_γ * v + Q - 1) hQ1
          have hle_nat : p_γ * v ≤ ((p_γ * v + Q - 1) / Q) * Q := by
            have hmul : ((p_γ * v + Q - 1) / Q) * Q + Q = Q * ((p_γ * v + Q - 1) / Q + 1) := by
              ring
            omega
          have hce : (p_γ * v : ℝ) ≤ (((p_γ * v + Q - 1) / Q : ℕ) : ℝ) * Q := by
            exact_mod_cast hle_nat
          have hgv : γ * (φ.numVars : ℝ) ≤ (p_γ : ℝ) / Q * v := by
            have : (φ.numVars : ℝ) = (v : ℝ) := rfl
            rw [this]
            exact mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg v)
          have hdiv : (p_γ : ℝ) / Q * v ≤ (((p_γ * v + Q - 1) / Q : ℕ) : ℝ) := by
            rw [show (p_γ : ℝ) / Q * v = ((p_γ * v : ℝ)) / Q by ring]
            exact (div_le_iff₀ hQpos).mpr hce
          exact hgv.trans hdiv
        dsimp only [E_K_fn]; omega
      · intro b _ hbsat
        let ψ := padCNFTo (assignPrefix φ b) (satPadLen n)
        have hψ_sat : ψ ∈ SAT := (mem_SAT_padCNFTo_iff ..).mpr hbsat
        have hψ_ge : V₀ ≤ ψ.numVars := hv_ge.trans (numVars_le_padCNFTo_assignPrefix φ b _)
        have hψ_le : ψ.numVars ≤ v + 1 := numVars_padCNFTo_assignPrefix_le φ b _
        have hq := hnot ψ hψ_ge hψ_sat
        have hmono : QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) δ₀ (encCNF ψ) ≤
            QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) ε₀ (encCNF ψ) :=
          QicFnTimeBoundedWithGap_mono_eps hδ0.le (min_le_left _ _) _
        have hB_ge : Nat.floor (δ * (ψ.numVars : ℝ)) ≤ B_fn v := by
          have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
          have h1 : δ * (ψ.numVars : ℝ) ≤ ((p_δ * (v + 1) : ℕ) : ℝ) / Q := by
            have hψR : (ψ.numVars : ℝ) ≤ (v : ℝ) + 1 := by exact_mod_cast hψ_le
            calc δ * (ψ.numVars : ℝ) ≤ ((p_δ : ℝ) / Q) * ((v : ℝ) + 1) :=
                  mul_le_mul hδ_le hψR (Nat.cast_nonneg _) (by positivity)
              _ = ((p_δ * (v + 1) : ℕ) : ℝ) / Q := by push_cast; ring
          have hdiv_lt : ((p_δ * (v + 1) : ℕ) : ℝ) / Q < (B_fn v : ℝ) + 1 := by
            have hlt_nat : p_δ * (v + 1) < (B_fn v + 1) * Q := by
              rw [Nat.mul_comm (B_fn v + 1) Q]
              exact Nat.lt_mul_div_succ (p_δ * (v + 1)) hQ1
            rw [div_lt_iff₀ hQpos]
            exact_mod_cast hlt_nat
          have hfl : Nat.floor (δ * (ψ.numVars : ℝ)) < B_fn v + 1 :=
            (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
          exact Nat.lt_succ_iff.mp hfl
        rw [expB_of_allEnumBitsLe]
        exact hmono.trans (hq.trans (Nat.cast_le.mpr hB_ge))
    · intro hφ
      refine expBfs_reject δ₀ (encCNF φ) rfl ?_
      rintro ⟨ψ, hψ_sat, hψ_eq⟩
      exact hφ (encCNF.injective hψ_eq ▸ hψ_sat)

/-- `StrictMono` infinite-sequence corollary of `qicWithGap_sat_linear_of_ExpQSETH`:
produces an infinite sequence `φs : ℕ → CNF ℕ` of satisfiable CNF formulas with strictly increasing
variable count `(φs k).numVars` and encoding length `(encCNF (φs k)).length`, each violating the
`δ * φ.numVars` `Qic` upper bound. -/
theorem qicWithGap_sat_linear_seq_of_ExpQSETH (hQSETH : ExpQSETH) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ D_univ : ℕ, 0 < D_univ ∧ ∀ {δ γ : ℝ}, 0 < δ → 0 < γ →
      (D_univ : ℝ) * (2 * δ + γ) < 1 / 2 →
      ∃ φs : ℕ → CNF ℕ,
        StrictMono (fun k => (φs k).numVars) ∧
        StrictMono (fun k => (encCNF (φs k)).length) ∧
        ∀ k : ℕ, φs k ∈ SAT ∧
          (Nat.floor (δ * ((φs k).numVars : ℝ)) : ℕ∞) <
            QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) ε₀ (encCNF (φs k)) := by
  obtain ⟨D_univ, hDpos, hmain⟩ := qicWithGap_sat_linear_of_ExpQSETH hQSETH hε₀
  refine ⟨D_univ, hDpos, fun {δ γ} hδ hγ hlin => ?_⟩
  have hstep : ∀ V₀ : ℕ, ∃ φ : CNF ℕ, V₀ ≤ φ.numVars ∧ φ ∈ SAT ∧
      (Nat.floor (δ * (φ.numVars : ℝ)) : ℕ∞) <
        QicFnTimeBoundedWithGap (encCNF '' SAT) (varExpTime γ) ε₀ (encCNF φ) :=
    fun V₀ => hmain hδ hγ hlin V₀
  choose F hF_V hF_sat hF_qic using hstep
  let seq : ℕ → CNF ℕ := Nat.rec (F 1) fun _ cur =>
    F (max (cur.numVars + 1) ((encCNF cur).length + 1))
  refine ⟨seq, strictMono_nat_of_lt_succ fun k => ?_, strictMono_nat_of_lt_succ fun k => ?_,
    fun k => ?_⟩
  · exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      (hF_V (max ((seq k).numVars + 1) ((encCNF (seq k)).length + 1)))
  · have hlen := length_distinctVars_le (seq (k + 1))
    rw [CNF.length_distinctVars] at hlen
    exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      ((hF_V (max ((seq k).numVars + 1) ((encCNF (seq k)).length + 1))).trans hlen)
  · cases k with
    | zero => exact ⟨hF_sat 1, hF_qic 1⟩
    | succ k =>
      exact ⟨hF_sat _, hF_qic _⟩

/-! ### Section 5: Ground Non-Vacuity Witness for Exponential-Time `Qic` -/

/-- Ground non-vacuity witness for `varExpTime` and `QicFnTimeBoundedWithGap` on `SAT`. -/
theorem expQSETH_varExpTime_ground_witness :
    ([[(0, true)]] : CNF ℕ) ∈ SAT ∧
      CNF.numVars ([[(0, true)]] : CNF ℕ) = 1 ∧
      varExpTime (1 / 4 : ℝ) (encCNF ([[(0, true)]] : CNF ℕ)) = 2 := by
  refine ⟨⟨fun _ => true, by simp [CNF.eval, Clause.eval, Literal.eval]⟩, ?_, ?_⟩
  · decide
  · rw [varExpTime_eq, cnfDecoder.decode_enc]
    have hv : CNF.numVars ([[(0, true)]] : CNF ℕ) = 1 := by decide
    have hc : Nat.ceil (1 / 4 : ℝ) = 1 :=
      (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by norm_num, by norm_num⟩
    rw [hv]
    norm_num [hc]

end Papers.arxiv_2510_01953
