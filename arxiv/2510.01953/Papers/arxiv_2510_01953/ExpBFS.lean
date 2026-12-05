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

public import Papers.arxiv_2510_01953.LogBFS
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Parameterized Quantum BFS Simulator for Exponential-Time Bounds

This module generalizes the multi-round BFS circuit of `LogBFS.lean`/`LogBFSRun.lean` to explicit
unary parameters `(n, S, K)` and string-indexed time bounds `t : List Bool → ℕ`, providing:
1. String-indexed quantum instance complexity `QicFnTimeBounded` / `QicFnTimeBoundedWithGap` and
   the CNF variable-count exponential bound `varExpTime`.
2. Fixed polynomial-time compiled circuits `expPrepFn`, `expSelFn`, `expFinalFn` over unary triples
   `((n, S), K)` and their `UniformCircuitFamily`-style `GateCode` assembly `expBfsGatesMain`.
3. Completeness (`expBfsMain_accept`) and soundness (`expBfsMain_reject`) via `roundStep_prob`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM GateCode Finset

/-! ### Section 1: String-Indexed `Qic` and CNF Variable-Count Exponential Time -/

/-- Program `P` is quantum `ε`-`L`-consistent within string-dependent step bound `t`. -/
@[expose] def QuantumLConsistentFn (L : Set (List Bool)) (t : List Bool → ℕ) (ε : ℝ)
    (P : List Bool) : Prop :=
  ∀ y : List Bool, ∃ U : QuantumCircuitDesc,
    GeneratesCircuitWithinFor P y (t y) U (max 2 y.length) ∧
    (1 / 2 + ε < U.qubitProb y 0 true ∨ 1 / 2 + ε < U.qubitProb y 0 false) ∧
    (1 / 2 + ε < U.qubitProb y 0 true → 1 / 2 + ε < U.qubitProb y 1 (charBit L y))

/-- Program `P` decides `x` with confidence `1/2 + ε` on qubit `0` within step bound `t x`. -/
@[expose] def QuantumDecidesFn (t : List Bool → ℕ) (ε : ℝ) (P x : List Bool) : Prop :=
  ∃ U : QuantumCircuitDesc,
    GeneratesCircuitWithinFor P x (t x) U (max 2 x.length) ∧
    1 / 2 + ε < U.qubitProb x 0 true

/-- String-indexed time-bounded Quantum Instance Complexity. -/
noncomputable def QicFnTimeBounded (L : Set (List Bool)) (t : List Bool → ℕ)
    (x : List Bool) : ℕ∞ :=
  ⨅ (P : List Bool) (_ : ∃ ε : ℝ, 0 < ε ∧ QuantumLConsistentFn L t ε P ∧
    QuantumDecidesFn t ε P x), (P.length : ℕ∞)

/-- Fixed-gap string-indexed Quantum Instance Complexity. -/
noncomputable def QicFnTimeBoundedWithGap (L : Set (List Bool)) (t : List Bool → ℕ) (ε₀ : ℝ)
    (x : List Bool) : ℕ∞ :=
  ⨅ (P : List Bool) (_ : QuantumLConsistentFn L t ε₀ P ∧ QuantumDecidesFn t ε₀ P x),
    (P.length : ℕ∞)

private lemma enat_eq_of_le_iff {a b : ℕ∞} (h : ∀ k : ℕ, a ≤ k ↔ b ≤ k) : a = b := by
  cases a using ENat.recTopCoe with
  | top =>
    cases b using ENat.recTopCoe with
    | top => rfl
    | coe k => exact absurd ((h k).mpr le_rfl) (by simp)
  | coe m =>
    cases b using ENat.recTopCoe with
    | top => exact absurd ((h m).mp le_rfl) (by simp)
    | coe k =>
      exact congrArg Nat.cast
        (le_antisymm (Nat.cast_le.mp ((h k).mpr le_rfl)) (Nat.cast_le.mp ((h m).mp le_rfl)))

theorem QicFnTimeBounded_le_natCast_iff {L : Set (List Bool)} {t : List Bool → ℕ} {x : List Bool}
    {k : ℕ} :
    QicFnTimeBounded L t x ≤ k ↔
      ∃ (P : List Bool) (ε : ℝ),
        P.length ≤ k ∧ 0 < ε ∧ QuantumLConsistentFn L t ε P ∧ QuantumDecidesFn t ε P x := by
  unfold QicFnTimeBounded
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  constructor
  · rintro ⟨P, hP⟩
    rw [iInf_lt_iff] at hP
    obtain ⟨⟨ε, hε, hcons, hdec⟩, hl⟩ := hP
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hl
    exact ⟨P, ε, hl, hε, hcons, hdec⟩
  · rintro ⟨P, ε, hl, hε, hcons, hdec⟩
    refine ⟨P, iInf_lt_iff.mpr ⟨⟨ε, hε, hcons, hdec⟩, ?_⟩⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]
    exact hl

theorem QicFnTimeBoundedWithGap_le_natCast_iff {L : Set (List Bool)} {t : List Bool → ℕ}
    {ε₀ : ℝ} {x : List Bool} {k : ℕ} :
    QicFnTimeBoundedWithGap L t ε₀ x ≤ k ↔
      ∃ P : List Bool, P.length ≤ k ∧ QuantumLConsistentFn L t ε₀ P ∧
        QuantumDecidesFn t ε₀ P x := by
  unfold QicFnTimeBoundedWithGap
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  constructor
  · rintro ⟨P, hP⟩; rw [iInf_lt_iff] at hP; obtain ⟨⟨hc, hd⟩, hl⟩ := hP
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hl; exact ⟨P, hl, hc,
      hd⟩
  · rintro ⟨P, hl, hc, hd⟩; refine ⟨P, iInf_lt_iff.mpr ⟨⟨hc, hd⟩, ?_⟩⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]; exact hl

theorem QicFnTimeBounded_of_length (L : Set (List Bool)) (t : ℕ → ℕ) (x : List Bool) :
    QicFnTimeBounded L (fun y => t y.length) x = QicTimeBounded L t x := by
  refine enat_eq_of_le_iff fun k => ?_
  rw [QicFnTimeBounded_le_natCast_iff, QicTimeBounded_le_natCast_iff]
  rfl

theorem QicFnTimeBoundedWithGap_of_length (L : Set (List Bool)) (t : ℕ → ℕ) (ε₀ : ℝ)
    (x : List Bool) :
    QicFnTimeBoundedWithGap L (fun y => t y.length) ε₀ x = QicTimeBoundedWithGap L t ε₀ x := by
  refine enat_eq_of_le_iff fun k => ?_
  rw [QicFnTimeBoundedWithGap_le_natCast_iff, QicTimeBoundedWithGap_le_natCast_iff]
  rfl

theorem QicFnTimeBounded_le_WithGap {L : Set (List Bool)} {t : List Bool → ℕ}
    {ε₀ : ℝ} (hε : 0 < ε₀) (x : List Bool) :
    QicFnTimeBounded L t x ≤ QicFnTimeBoundedWithGap L t ε₀ x :=
  le_iInf fun P => le_iInf fun ⟨hcons, hdec⟩ => iInf₂_le P ⟨ε₀, hε, hcons, hdec⟩

theorem QicFnTimeBoundedWithGap_mono_eps {L : Set (List Bool)} {t : List Bool → ℕ}
    {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (h : ε₁ ≤ ε₂) (x : List Bool) :
    QicFnTimeBoundedWithGap L t ε₁ x ≤ QicFnTimeBoundedWithGap L t ε₂ x := by
  refine le_iInf fun P => le_iInf fun ⟨hcons, hdec⟩ => iInf₂_le P ⟨fun y => ?_, ?_⟩
  · obtain ⟨U, hgen, h1, h2⟩ := hcons y
    refine ⟨U, hgen, h1.imp (fun ht => by linarith) (fun hf => by linarith), fun ht => ?_⟩
    rcases h1 with h1t | h1f
    · exact lt_of_le_of_lt (by linarith) (h2 h1t)
    · obtain ⟨_, _, _, hwf⟩ := hgen
      have hsum := U.qubitProb_true_add_false y hwf.1; linarith
  · obtain ⟨U, hgen, h1⟩ := hdec; exact ⟨U, hgen, by linarith⟩

/-- Exponential step bound `2 ^ ⌈γ · (cnfDecoder.decode y).numVars⌉` for CNF instances. -/
@[expose] noncomputable def varExpTime (γ : ℝ) (y : List Bool) : ℕ :=
  2 ^ Nat.ceil (γ * ((cnfDecoder.decode y).numVars : ℝ))

theorem varExpTime_padCNFTo_assignPrefix_le {γ : ℝ} (hγ : 0 ≤ γ) (φ : CNF ℕ) (b : List Bool)
    (M : ℕ) :
    varExpTime γ (encCNF (padCNFTo (assignPrefix φ b) M)) ≤
      2 ^ (Nat.ceil γ + Nat.ceil (γ * (φ.numVars : ℝ))) := by
  dsimp only [varExpTime]; rw [cnfDecoder.decode_enc]
  refine Nat.pow_le_pow_right two_pos ?_
  have hv := numVars_padCNFTo_assignPrefix_le φ b M
  have hvR : ((padCNFTo (assignPrefix φ b) M).numVars : ℝ) ≤ (φ.numVars : ℝ) + 1 := by
    exact_mod_cast hv
  have hceil : γ * ((padCNFTo (assignPrefix φ b) M).numVars : ℝ) ≤
      (Nat.ceil γ : ℝ) + (Nat.ceil (γ * (φ.numVars : ℝ)) : ℝ) := by
    have h1 := Nat.le_ceil γ; have h2 := Nat.le_ceil (γ * (φ.numVars : ℝ))
    have h3 : γ * ((padCNFTo (assignPrefix φ b) M).numVars : ℝ) ≤
        γ * (φ.numVars : ℝ) + γ := by nlinarith
    linarith
  exact Nat.ceil_le.mpr (by exact_mod_cast hceil)

/-! ### Section 2: Generalized Program Enumeration & `ExpBFSCircs` -/

theorem length_allEnumBitsLe_eq (B : ℕ) :
    (allEnumBitsLe B).length = 2 ^ (B + 1) - 1 := by
  induction B with
  | zero => decide
  | succ B ih =>
    have hsp : allEnumBitsLe (B + 1) = allEnumBitsLe B ++ Cslib.BitString.enumList (B + 1) := by
      simp [allEnumBitsLe_eq, List.range_succ, List.flatMap_append]
    have hpow : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ two_pos
    rw [hsp, List.length_append, Cslib.BitString.length_enumList, ih, Nat.pow_succ]; omega

theorem natLog2_length_allEnumBitsLe (B : ℕ) :
    Nat.log 2 (allEnumBitsLe B).length = B := by
  rw [length_allEnumBitsLe_eq]
  have h1 : 2 ^ B ≤ 2 ^ (B + 1) - 1 := by rw [Nat.pow_succ]; omega
  have h2 : 2 ^ (B + 1) - 1 < 2 ^ (B + 1) :=
    Nat.sub_lt (Nat.one_le_pow _ _ two_pos) Nat.zero_lt_one
  have hne : 2 ^ (B + 1) - 1 ≠ 0 := by have := Nat.one_le_pow B 2 two_pos; rw [Nat.pow_succ]; omega
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) hne).mpr h2))
    (Nat.le_log_of_pow_le (by omega) h1)

/-- Effective bit-length bound recovered from unary size `S`. -/
@[expose] def expB (S : ℕ) : ℕ := Nat.log 2 (max 1 S)

/-- Program enumeration for effective length bound `expB S`. -/
@[expose] def expProgs (S : ℕ) : List (List Bool) := allEnumBitsLe (expB S)

/-- Effective slot count `expS S = (expProgs S).length`. -/
@[expose] def expS (S : ℕ) : ℕ := (expProgs S).length

theorem expS_of_allEnumBitsLe (B : ℕ) :
    expS (allEnumBitsLe B).length = (allEnumBitsLe B).length := by
  have hpos : 1 ≤ (allEnumBitsLe B).length := length_allEnumBitsLe_pos B
  simp [expS, expProgs, expB, max_eq_right hpos, natLog2_length_allEnumBitsLe]

theorem expB_of_allEnumBitsLe (B : ℕ) :
    expB (allEnumBitsLe B).length = B := by
  have hpos : 1 ≤ (allEnumBitsLe B).length := length_allEnumBitsLe_pos B
  simp [expB, max_eq_right hpos, natLog2_length_allEnumBitsLe]

theorem expProgs_of_allEnumBitsLe (B : ℕ) :
    expProgs (allEnumBitsLe B).length = allEnumBitsLe B := by
  simp [expProgs, expB_of_allEnumBitsLe]

theorem expS_pos (S : ℕ) : 0 < expS S := by
  dsimp only [expS, expProgs]; exact length_allEnumBitsLe_pos _

theorem expS_le (S : ℕ) : expS S ≤ 2 * max 1 S := by
  have hne : max 1 S ≠ 0 := by omega
  have hpow : 2 ^ Nat.log 2 (max 1 S) ≤ max 1 S := Nat.pow_log_le_self 2 hne
  have hle := length_allEnumBitsLe_le (expB S)
  dsimp only [expS, expProgs, expB] at hle ⊢
  rw [Nat.pow_succ] at hle
  omega

theorem expProgs_eq (S : ℕ) : expProgs S = allEnumBitsLe (expB S) := rfl
theorem expS_eq (S : ℕ) : expS S = (expProgs S).length := rfl

private theorem computableInPolyTime_expProgs {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (hS : ComputableInPolyTime S enc encUnary) :
    ComputableInPolyTime (fun a => expProgs (S a)) enc (encList encBits) := by
  have hmax_id : ComputableInPolyTime (fun n => max 1 n) encUnary encUnary := by
    have hlt := ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.id' (encIn := encUnary)))
    exact (ComputableInPolyTime.ite' hlt .id' (.const 1)).of_enc_eq fun n => by
      by_cases h : 1 < n
      · simp [h, Nat.max_eq_right h.le]
      · simp [h, Nat.max_eq_left (Nat.le_of_not_lt h)]
  have h1 := computableInPolyTime_allEnumBitsLe (B := fun n => Nat.log 2 (max 1 n))
    (computableInPolyTime_natLog2 hmax_id
      fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) (C' := 2) fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · have hle : max 1 n ≤ 2 * (n + 1) := by omega
      have hlog : Nat.log 2 (max 1 n) ≤ Nat.log 2 (2 * (n + 1)) := Nat.log_mono_right hle
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hlog2 : Nat.log 2 (2 * (n + 1)) ≤ Nat.log 2 (4 * n) :=
        Nat.log_mono_right (by omega)
      have h4 : Nat.log 2 (4 * n) = Nat.log 2 n + 2 := by
        rw [show 4 * n = 2 * n * 2 by ring, Nat.log_mul_base (by omega) (by omega),
          show 2 * n = n * 2 by ring, Nat.log_mul_base (by omega) hn]
      omega
  exact (h1.comp hS).of_enc_eq fun _ => rfl

attribute [irreducible] expProgs

private theorem computableInPolyTime_expS {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (hS : ComputableInPolyTime S enc encUnary) :
    ComputableInPolyTime (fun a => expS (S a)) enc encUnary :=
  ((ComputableInPolyTime.length_list encBits).comp
    (computableInPolyTime_expProgs hS)).of_enc_eq fun a => congrArg encUnary (expS_eq (S a))

attribute [irreducible] expS

/-- Parameterized BFS preparation function taking `((n, S), K)` and `inBits`. -/
@[expose] noncomputable def expPrepFn (n S K : ℕ) (inBits : List Bool) : List Bool :=
  let progs := expProgs S
  let ys := bfsQueryYs n (expS S) inBits
  let M := satPadLen n
  let W := max 2 (M + K)
  ((progs.flatMap fun P =>
    ys.map fun y =>
      simQueryInp W K (parseSimCircuit P y K (max 2 M) W K).2 y)).flatten

/-- Parameterized BFS selection function taking `n, S` and `selIn`. -/
@[expose] def expSelFn (n S : ℕ) (selIn : List Bool) : List Bool :=
  let Se := expS S
  let inW := 2 * n + Se * n
  let inBits := selIn.take inW
  let x := inBits.take n
  let k := ((inBits.drop n).take n).count true
  let stateBits := (inBits.drop (2 * n)).take (Se * n)
  let cBits := (selIn.drop inW).take (Se * (2 * Se))
  let aBits := (selIn.drop (inW + Se * (2 * Se))).take (Se * (2 * Se))
  let φ := cnfDecoder.decode x
  if decide (encCNF φ = x ∧ k < φ.distinctVars.length) then
    let cands := bfsCandidates n k Se stateBits
    ((List.range Se).map (bfsSelSlot n Se cands cBits aBits)).flatten
  else
    (stateBits ++ List.replicate (Se * n) false).take (Se * n)

/-- Parameterized BFS final verification function taking `n, S` and `finIn`. -/
@[expose] def expFinFn (n S : ℕ) (finIn : List Bool) : List Bool :=
  let Se := expS S
  let x := finIn.take n
  let stateBits := finIn.drop n
  let φ := cnfDecoder.decode x
  let ok := decide (encCNF φ = x) &&
    (List.range Se).any fun p =>
      evalDistinctVars φ (((stateBits.drop (p * n)).take n).take φ.distinctVars.length)
  [ok]

private theorem computableInPolyTime_bfsCandidates_exp {α : Type} {enc : α ↪ List Bool}
    {n k S : α → ℕ} {st : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary) (hst : ComputableInPolyTime st enc encBits) :
    ComputableInPolyTime (fun a => bfsCandidates (n a) (k a) (S a) (st a))
      enc (encList encBits) := by
  refine (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hS) ?_).of_enc_eq
    fun _ => rfl
  have ha : ComputableInPolyTime (fun q : α × ℕ => q.1) (encPair enc encUnary) enc := .fst _ _
  have hs : ComputableInPolyTime (fun q : α × ℕ => q.2) (encPair enc encUnary) encUnary := .snd _ _
  have hpref : ComputableInPolyTime (fun q : α × ℕ => slotPref (n q.1) (k q.1) (st q.1) q.2)
      (encPair enc encUnary) encBits := by
    rw [show (fun q : α × ℕ => slotPref (n q.1) (k q.1) (st q.1) q.2) =
      fun q : α × ℕ => (((st q.1).drop (q.2 * n q.1)).take (n q.1)).take (k q.1) from
        funext fun _ => slotPref_eq _ _ _ _]
    exact ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (hst.comp ha) (hs.unary_mul' (hn.comp ha)))
      (hn.comp ha)) (hk.comp ha)
  exact (ComputableInPolyTime.cons encBits).comp
    ((ComputableInPolyTime.bitsAppend hpref (.const [false])).prod
      ((ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.bitsAppend hpref (.const [true])).prod (.const []))))

private theorem computableInPolyTime_bfsQueryYs_exp {α : Type} {enc : α ↪ List Bool}
    {n S : α → ℕ} {inBits : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hS : ComputableInPolyTime S enc encUnary)
    (hin : ComputableInPolyTime inBits enc encBits) :
    ComputableInPolyTime (fun a => bfsQueryYs (n a) (S a) (inBits a)) enc (encList encBits) := by
  have hx := ComputableInPolyTime.bitsTakeWithInput hin hn
  have hk := ComputableInPolyTime.bitsCountWithInput
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hin hn) hn)
    (.const true)
  have hst := ComputableInPolyTime.bitsDropWithInput hin
    ((ComputableInPolyTime.const 2).unary_mul' hn)
  have hcands := computableInPolyTime_bfsCandidates_exp hn hk hS hst
  have hφ := cnfDecoder.computableInPolyTime.comp hx
  have hM := computableInPolyTime_satPadLen.comp hn
  refine (ComputableInPolyTime.mapWithInput hcands ?_).of_enc_eq fun _ => rfl
  have ha : ComputableInPolyTime (fun q : α × List Bool => q.1) (encPair enc encBits) enc :=
    .fst _ _
  have hb : ComputableInPolyTime (fun q : α × List Bool => q.2) (encPair enc encBits) encBits :=
    .snd _ _
  exact (ComputableInPolyTime.of_eq (f := encCNF) fun _ => rfl).comp
    (computableInPolyTime_padCNFTo (computableInPolyTime_assignPrefix (hφ.comp ha) hb) (hM.comp ha))

private theorem computableInPolyTime_pickWordMax_exp :
    ComputableInPolyTime (fun p : Option (List Bool) × List Bool => pickWordMax p.1 p.2)
      (encPair (encOption encBits) encBits) (encOption encBits) := by
  have ha : ComputableInPolyTime (fun p : Option (List Bool) × List Bool => p.1)
      (encPair (encOption encBits) encBits) (encOption encBits) := .fst _ _
  have hc : ComputableInPolyTime (fun p : Option (List Bool) × List Bool => p.2)
      (encPair (encOption encBits) encBits) encBits := .snd _ _
  have hisNone : ComputableInPolyTime (fun p : Option (List Bool) × List Bool => p.1.isNone)
      (encPair (encOption encBits) encBits) encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome ha)).of_enc_eq
      fun p => by rcases p with ⟨_ | v, _⟩ <;> rfl
  have hcur := ComputableInPolyTime.optionGetDWithInput ha (.const [])
  have hlt := ComputableInPolyTime.bitsWordLt hcur hc
  have hthen := (ComputableInPolyTime.optionSome encBits).comp hc
  have helse := (ComputableInPolyTime.optionSome encBits).comp hcur
  exact (ComputableInPolyTime.ite' hisNone hthen
    (ComputableInPolyTime.ite' hlt hthen helse)).of_enc_eq fun p => by
      rcases p with ⟨_ | cur, cand⟩ <;> simp [pickWordMax_eq]

private theorem computableInPolyTime_bfsSelSlot_exp {α : Type} {enc : α ↪ List Bool}
    {n S : α → ℕ} {cands : α → List (List Bool)} {cBits aBits : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hS : ComputableInPolyTime S enc encUnary)
    (hcands : ComputableInPolyTime cands enc (encList encBits))
    (hcB : ComputableInPolyTime cBits enc encBits)
    (haB : ComputableInPolyTime aBits enc encBits) :
    ComputableInPolyTime (fun q : α × ℕ => bfsSelSlot (n q.1) (S q.1) (cands q.1)
      (cBits q.1) (aBits q.1) q.2) (encPair enc encUnary) encBits := by
  let encQ := encPair enc encUnary
  have hq1 : ComputableInPolyTime (fun q : α × ℕ => q.1) encQ enc := .fst _ _
  have hp : ComputableInPolyTime (fun q : α × ℕ => q.2) encQ encUnary := .snd _ _
  have h2S := (ComputableInPolyTime.const 2).unary_mul' (hS.comp hq1)
  have hbase := hp.unary_mul' h2S
  have hfilt : ComputableInPolyTime (fun q : α × ℕ =>
      (List.range (2 * S q.1)).filter fun j =>
        (cBits q.1).getD (q.2 * (2 * S q.1) + j) false &&
        (aBits q.1).getD (q.2 * (2 * S q.1) + j) false) encQ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp h2S) ?_
    have hr1 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => r.1) (encPair encQ encUnary) encQ :=
      .fst _ _
    have hj : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => r.2) (encPair encQ encUnary) encUnary :=
      .snd _ _
    have hidx := (hbase.comp hr1).unary_add' hj
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bitsGetDWithInput (hcB.comp (hq1.comp hr1)) hidx false).prod
        (ComputableInPolyTime.bitsGetDWithInput (haB.comp (hq1.comp hr1)) hidx false))
  have hacc : ComputableInPolyTime (fun q : α × ℕ =>
      ((List.range (2 * S q.1)).filter fun j =>
        (cBits q.1).getD (q.2 * (2 * S q.1) + j) false &&
        (aBits q.1).getD (q.2 * (2 * S q.1) + j) false).map fun j =>
          (cands q.1).getD j []) encQ (encList encBits) := by
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hr1 : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => r.1) (encPair encQ encUnary) encQ :=
      .fst _ _
    have hj : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => r.2) (encPair encQ encUnary) encUnary :=
      .snd _ _
    exact ComputableInPolyTime.listGetDWithInput (hcands.comp (hq1.comp hr1)) hj []
  obtain ⟨cL, dL, hL⟩ := hacc.polyBounded_length.exists_le
  have hfold : ComputableInPolyTime (fun q : α × ℕ =>
      (((List.range (2 * S q.1)).filter fun j =>
        (cBits q.1).getD (q.2 * (2 * S q.1) + j) false &&
        (aBits q.1).getD (q.2 * (2 * S q.1) + j) false).map fun j =>
          (cands q.1).getD j []).foldl pickWordMax none) encQ (encOption encBits) := by
    refine ComputableInPolyTime.foldl' (encL := encList encBits)
      (B := fun q => cL * ((encQ q).length + 1) ^ dL + 4) hacc (.const none)
      computableInPolyTime_pickWordMax_exp
      (Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded
        (fun q => (encQ q).length) (bound := fun m => cL * (m + 1) ^ dL + 4) (by fun_prop))
      fun q i _ => ?_
    cases hres : ((_ : List (List Bool)).take i).foldl pickWordMax none with
    | none => simp [encOption_none]
    | some b =>
      have hbmem : b ∈ (_ : List (List Bool)) :=
        List.mem_of_mem_take (foldl_pickWordMax_none_mem hres)
      have h1 : (encOption encBits (some b)).length = (encBits b).length + 1 := by
        simp [encOption_some, encBits_apply]
      have h2 : (encBits b).length ≤ (encList encBits _).length :=
        SizedListEncoding.length_elem_le _ b hbmem
      have h3 := hL q; omega
  have hisSome := ComputableInPolyTime.optionIsSome hfold
  have hnone := (ComputableInPolyTime.bitsReplicate false).comp (hn.comp hq1)
  have hsomeB := ComputableInPolyTime.optionGetDWithInput hfold (.const [])
  have hpadB := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hsomeB hnone) (hn.comp hq1)
  exact (ComputableInPolyTime.ite' hisSome hpadB hnone).of_enc_eq fun q => by
    rw [bfsSelSlot_eq]; dsimp only
    cases (((List.range (2 * S q.1)).filter _).map _).foldl pickWordMax none <;> simp

/-- Parameter triple `((n, S), K)` for exponential-search BFS circuits. -/
abbrev ExpParam := (ℕ × ℕ) × ℕ
/-- Binary string encoding of `ExpParam`. -/
abbrev encExpParam : ExpParam ↪ List Bool :=
  encPair (encPair encUnary encUnary) encUnary

private noncomputable def expPrepY (q : (ExpParam × List Bool) × List Bool)
    (y : List Bool) : List Bool :=
  let M := satPadLen q.1.1.1.1
  let K := q.1.1.2
  let W := max 2 (M + K)
  simQueryInp W K (parseSimCircuit q.2 y K (max 2 M) W K).2 y

private noncomputable def expPrepStep (p : ExpParam × List Bool) (P : List Bool) :
    List (List Bool) :=
  (bfsQueryYs p.1.1.1 (expS p.1.1.2) p.2).map (expPrepY (p, P))

private lemma expParam_n_poly :
    ComputableInPolyTime (fun p : ExpParam × List Bool => p.1.1.1)
      (encPair encExpParam encBits) encUnary :=
  (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
      (ComputableInPolyTime.fst encExpParam encBits))

private lemma expParam_S_poly :
    ComputableInPolyTime (fun p : ExpParam × List Bool => p.1.1.2)
      (encPair encExpParam encBits) encUnary :=
  (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
      (ComputableInPolyTime.fst encExpParam encBits))

private lemma expParam_K_poly :
    ComputableInPolyTime (fun p : ExpParam × List Bool => p.1.2)
      (encPair encExpParam encBits) encUnary :=
  (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
    (ComputableInPolyTime.fst encExpParam encBits)

theorem computableInPolyTime_expPrepFn :
    ComputableInPolyTime (fun p : ExpParam × List Bool => expPrepFn p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encExpParam encBits) encBits := by
  let encP := encPair encExpParam encBits
  have hprogs := computableInPolyTime_expProgs expParam_S_poly
  have hSe := computableInPolyTime_expS expParam_S_poly
  have hys := computableInPolyTime_bfsQueryYs_exp expParam_n_poly hSe
    (ComputableInPolyTime.snd encExpParam encBits)
  have hM := computableInPolyTime_satPadLen.comp expParam_n_poly
  have hW : ComputableInPolyTime (fun p : ExpParam × List Bool => max 2 (satPadLen p.1.1.1 +
      p.1.2)) encP encUnary := by
    have hsum := hM.unary_add' expParam_K_poly
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hsum)
    exact (ComputableInPolyTime.ite' hlt hsum (.const 2)).of_enc_eq fun p => by
      by_cases h : 2 < satPadLen p.1.1.1 + p.1.2
      · simp [h, Nat.max_eq_right h.le]
      · simp [h, Nat.max_eq_left (Nat.le_of_not_lt h)]
  have hM2 : ComputableInPolyTime (fun p : ExpParam × List Bool => max 2 (satPadLen p.1.1.1))
      encP encUnary := by
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hM)
    exact (ComputableInPolyTime.ite' hlt hM (.const 2)).of_enc_eq fun p => by
      by_cases h : 2 < satPadLen p.1.1.1
      · simp [h, Nat.max_eq_right h.le]
      · simp [h, Nat.max_eq_left (Nat.le_of_not_lt h)]
  have hinner : ComputableInPolyTime
      (fun q : (ExpParam × List Bool) × List Bool => expPrepStep q.1 q.2)
      (encPair encP encBits) (encList encBits) := by
    have hq1 : ComputableInPolyTime (fun q : (ExpParam × List Bool) × List Bool => q.1)
        (encPair encP encBits) encP := ComputableInPolyTime.fst encP encBits
    have hP : ComputableInPolyTime (fun q : (ExpParam × List Bool) × List Bool => q.2)
        (encPair encP encBits) encBits := ComputableInPolyTime.snd encP encBits
    have hyFn : ComputableInPolyTime
        (fun r : ((ExpParam × List Bool) × List Bool) × List Bool => expPrepY r.1 r.2)
        (encPair (encPair encP encBits) encBits) encBits := by
      have hr1 : ComputableInPolyTime (fun r : ((ExpParam × List Bool) × List Bool) × List Bool =>
          r.1) (encPair (encPair encP encBits) encBits) (encPair encP encBits) :=
        ComputableInPolyTime.fst (encPair encP encBits) encBits
      have hy : ComputableInPolyTime (fun r : ((ExpParam × List Bool) × List Bool) × List Bool =>
          r.2) (encPair (encPair encP encBits) encBits) encBits :=
        ComputableInPolyTime.snd (encPair encP encBits) encBits
      have hp' := hq1.comp hr1
      have hparse := computableInPolyTime_parseSimCircuit (hP.comp hr1) hy
        (expParam_K_poly.comp hp') (hM2.comp hp') (hW.comp hp') (expParam_K_poly.comp hp')
      convert computableInPolyTime_simQueryInp (hW.comp hp') (expParam_K_poly.comp hp') hparse.snd'
        hy
      rfl
    exact (ComputableInPolyTime.mapWithInput (hys.comp hq1) hyFn).of_enc_eq fun _ => rfl
  have hall := ComputableInPolyTime.flatMapWithInput hprogs hinner
  convert ComputableInPolyTime.bitsFlatten hall
  rfl

private def expSelStep (p : ExpParam × List Bool) (j : ℕ) : List Bool :=
  let Se := expS p.1.1.2
  let inW := 2 * p.1.1.1 + Se * p.1.1.1
  let inBits := p.2.take inW
  let k := ((inBits.drop p.1.1.1).take p.1.1.1).count true
  let stateBits := (inBits.drop (2 * p.1.1.1)).take (Se * p.1.1.1)
  let cBits := (p.2.drop inW).take (Se * (2 * Se))
  let aBits := (p.2.drop (inW + Se * (2 * Se))).take (Se * (2 * Se))
  bfsSelSlot p.1.1.1 Se (bfsCandidates p.1.1.1 k Se stateBits) cBits aBits j

theorem computableInPolyTime_expSelFn :
    ComputableInPolyTime (fun p : ExpParam × List Bool => expSelFn p.1.1.1 p.1.1.2 p.2)
      (encPair encExpParam encBits) encBits := by
  let encP := encPair encExpParam encBits
  have hn := expParam_n_poly
  have hsel : ComputableInPolyTime (fun p : ExpParam × List Bool => p.2) encP encBits :=
    ComputableInPolyTime.snd encExpParam encBits
  have hSe := computableInPolyTime_expS expParam_S_poly
  have hinW := ((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (hSe.unary_mul' hn)
  have hinBits := ComputableInPolyTime.bitsTakeWithInput hsel hinW
  have hx := ComputableInPolyTime.bitsTakeWithInput hinBits hn
  have hk := ComputableInPolyTime.bitsCountWithInput
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hinBits hn) hn)
    (.const true)
  have hst := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hinBits ((ComputableInPolyTime.const 2).unary_mul' hn))
    (hSe.unary_mul' hn)
  have hQ := hSe.unary_mul' ((ComputableInPolyTime.const 2).unary_mul' hSe)
  have hcB := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hsel hinW) hQ
  have haB := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hsel (hinW.unary_add' hQ)) hQ
  have hφ := cnfDecoder.computableInPolyTime.comp hx
  have h1 := ((ComputableInPolyTime.of_eq (f := encCNF) fun _ => rfl).comp hφ).decide_eq' hx
  have hdvlen := (ComputableInPolyTime.length_list encNat).comp
    (SAT.computableInPolyTime_distinctVars.comp hφ)
  have hcond := (ComputableInPolyTime.bool_and.comp
    (h1.prod (ComputableInPolyTime.unary_lt.comp (hk.prod hdvlen)))).of_enc_eq fun _ => rfl
  have hcands := computableInPolyTime_bfsCandidates_exp hn hk hSe hst
  have hslot : ComputableInPolyTime (fun q : (ExpParam × List Bool) × ℕ => expSelStep q.1 q.2)
      (encPair encP encUnary) encBits := by
    convert computableInPolyTime_bfsSelSlot_exp hn hSe hcands hcB haB
    rfl
  have hbranch1 := ComputableInPolyTime.bitsFlatten
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hSe) hslot)
  have hbranch2 := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hst
      ((ComputableInPolyTime.bitsReplicate false).comp (hSe.unary_mul' hn)))
    (hSe.unary_mul' hn)
  convert ComputableInPolyTime.ite' hcond hbranch1 hbranch2
  rfl

theorem computableInPolyTime_expFinFn :
    ComputableInPolyTime (fun p : ExpParam × List Bool => expFinFn p.1.1.1 p.1.1.2 p.2)
      (encPair encExpParam encBits) encBits := by
  let encP := encPair encExpParam encBits
  have hn := expParam_n_poly
  have hin : ComputableInPolyTime (fun p : ExpParam × List Bool => p.2) encP encBits :=
    ComputableInPolyTime.snd encExpParam encBits
  have hSe := computableInPolyTime_expS expParam_S_poly
  have hx := ComputableInPolyTime.bitsTakeWithInput hin hn
  have hst := ComputableInPolyTime.bitsDropWithInput hin hn
  have hφ := cnfDecoder.computableInPolyTime.comp hx
  have heq := ((ComputableInPolyTime.of_eq (f := encCNF) fun _ => rfl).comp hφ).decide_eq' hx
  have hany : ComputableInPolyTime (fun p : ExpParam × List Bool =>
      (List.range (expS p.1.1.2)).any fun q =>
        evalDistinctVars (cnfDecoder.decode (p.2.take p.1.1.1))
          ((((p.2.drop p.1.1.1).drop (q * p.1.1.1)).take p.1.1.1).take
            (cnfDecoder.decode (p.2.take p.1.1.1)).distinctVars.length)) encP encBool := by
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hSe) ?_
    have hq1 : ComputableInPolyTime (fun r : (ExpParam × List Bool) × ℕ => r.1)
        (encPair encP encUnary) encP := ComputableInPolyTime.fst encP encUnary
    have hq2 : ComputableInPolyTime (fun r : (ExpParam × List Bool) × ℕ => r.2)
        (encPair encP encUnary) encUnary := ComputableInPolyTime.snd encP encUnary
    have hφ' := hφ.comp hq1
    have hdvlen := (ComputableInPolyTime.length_list encNat).comp
      (SAT.computableInPolyTime_distinctVars.comp hφ')
    have hb := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (hst.comp hq1)
          (hq2.unary_mul' (hn.comp hq1))) (hn.comp hq1)) hdvlen
    exact computableInPolyTime_evalDistinctVars.comp (hφ'.prod hb)
  have hok := ComputableInPolyTime.bool_and.comp (heq.prod hany)
  refine (ComputableInPolyTime.ite hok (.const (encOut := encBits) [true])
    (.const (encOut := encBits) [false])).of_enc_eq fun p => ?_
  simp only [expFinFn, encBits_apply, Function.comp_def, List.drop_drop]
  generalize (decide (encCNF (cnfDecoder.decode (p.2.take p.1.1.1)) = p.2.take p.1.1.1) &&
    (List.range (expS p.1.1.2)).any fun q =>
      evalDistinctVars (cnfDecoder.decode (p.2.take p.1.1.1))
        ((List.take p.1.1.1 (p.2.drop (p.1.1.1 + q * p.1.1.1))).take
          (cnfDecoder.decode (p.2.take p.1.1.1)).distinctVars.length)) = b
  cases b <;> simp

/-! ### Section 3: Compiled Generalized BFS Circuit Assembly (`expBfsWidth`, `expBfsGates`) -/

section ExpBFSAssembly

/-- Total bit length of the BFS candidate state vector. -/
abbrev eStateLen (n S : ℕ) : ℕ := expS S * n
/-- Number of candidate queries evaluated per BFS round. -/
abbrev eQ (S : ℕ) : ℕ := expS S * (2 * expS S)
/-- Work register width for simulated BFS queries. -/
abbrev eW (n K : ℕ) : ℕ := max 2 (satPadLen n + K)
/-- Scratch-cleared query input width for simulated circuits. -/
abbrev eBase (n K : ℕ) : ℕ := scBase (eW n K) K
/-- Repetition count for majority-amplified query evaluation at bias `δ₀`. -/
noncomputable abbrev eR (n S : ℕ) (δ₀ : ℝ) : ℕ :=
  Nat.ceil (1 / (2 * δ₀ ^ 2)) * (Nat.log 2 (eQ S * (n + 1)) + 7)
/-- Amplified query register width. -/
noncomputable abbrev eW0 (n S K : ℕ) (δ₀ : ℝ) : ℕ :=
  simQueryWidth (eW n K) K (eR n S δ₀)
/-- Input bit width to the round preparation Boolean circuit. -/
abbrev eInW (n S : ℕ) : ℕ := 2 * n + eStateLen n S
/-- Input bit width to the round selection Boolean circuit. -/
abbrev eSelInW (n S : ℕ) : ℕ := eInW n S + 2 * eQ S

theorem eQ_pos (S : ℕ) : 0 < eQ S :=
  Nat.mul_pos (expS_pos S) (by have := expS_pos S; omega)

theorem eBase_pos (n K : ℕ) : 0 < eBase n K := by
  have := simWidth_pos (eW n K) K; simp only [eBase, scBase_eq, eW]; omega

theorem eBase_le_w0 (n S K : ℕ) (δ₀ : ℝ) : eBase n K ≤ eW0 n S K δ₀ := by
  have h1 := Nat.le_mul_of_pos_left (simWidth (eW n K) K) (show 0 < 2 * eR n S δ₀ + 1 by omega)
  simp only [eW0, simQueryWidth_eq, Amplify.width, Amplify.base] at *
  exact (scBase_le_simWidth _ _).trans (by omega)

theorem eW0_pos (n S K : ℕ) (δ₀ : ℝ) : 0 < eW0 n S K δ₀ :=
  lt_of_lt_of_le (eBase_pos n K) (eBase_le_w0 n S K δ₀)

/-- Uniform Boolean circuit family triple `(prepCirc, selCirc, finCirc)` for generalized BFS. -/
structure ExpBFSCircs where
  /-- Uniform Boolean circuit preparing batch query inputs for a round. -/
  prepCirc : (a : ExpParam) →
    Circuits.Circuit signature (eInW a.1.1 a.1.2) (eQ a.1.2 * eBase a.1.1 a.2)
  hprepCode : ComputableInPolyTime (fun a => (prepCirc a).code) encExpParam encCode
  hprepEval : ∀ a (x : Fin (eInW a.1.1 a.1.2) → Bool) (j : Fin (eQ a.1.2 * eBase a.1.1 a.2)),
    (prepCirc a).eval interpretation x j =
      (expPrepFn a.1.1 a.1.2 a.2 (List.ofFn x)).getD j.1 false
  /-- Uniform Boolean circuit selecting surviving variable extensions after queries. -/
  selCirc : (a : ExpParam) →
    Circuits.Circuit signature (eSelInW a.1.1 a.1.2) (eStateLen a.1.1 a.1.2)
  hselCode : ComputableInPolyTime (fun a => (selCirc a).code) encExpParam encCode
  hselEval : ∀ a (x : Fin (eSelInW a.1.1 a.1.2) → Bool) (j : Fin (eStateLen a.1.1 a.1.2)),
    (selCirc a).eval interpretation x j = (expSelFn a.1.1 a.1.2 (List.ofFn x)).getD j.1 false
  /-- Uniform Boolean circuit checking whether a full satisfying assignment was found. -/
  finCirc : (a : ExpParam) → Circuits.Circuit signature (a.1.1 + eStateLen a.1.1 a.1.2) 1
  hfinCode : ComputableInPolyTime (fun a => (finCirc a).code) encExpParam encCode
  hfinEval : ∀ a (x : Fin (a.1.1 + eStateLen a.1.1 a.1.2) → Bool) (j : Fin 1),
    (finCirc a).eval interpretation x j = (expFinFn a.1.1 a.1.2 (List.ofFn x)).getD j.1 false

private abbrev expN : ExpParam → ℕ := fun a => a.1.1
private abbrev expSParam : ExpParam → ℕ := fun a => a.1.2
private abbrev expK : ExpParam → ℕ := fun a => a.2

private lemma poly_expN : ComputableInPolyTime expN encExpParam encUnary :=
  (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
private lemma poly_expSParam : ComputableInPolyTime expSParam encExpParam encUnary :=
  (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
private lemma poly_expK : ComputableInPolyTime expK encExpParam encUnary :=
  ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary

private lemma poly_eS :
    ComputableInPolyTime (fun a : ExpParam => expS a.1.2) encExpParam encUnary :=
  computableInPolyTime_expS poly_expSParam
private lemma poly_eStateLen :
    ComputableInPolyTime (fun a : ExpParam => eStateLen a.1.1 a.1.2) encExpParam encUnary :=
  poly_eS.unary_mul' poly_expN
private lemma poly_eQ : ComputableInPolyTime (fun a : ExpParam => eQ a.1.2) encExpParam encUnary :=
  poly_eS.unary_mul' ((ComputableInPolyTime.const 2).unary_mul' poly_eS)
private lemma poly_eW :
    ComputableInPolyTime (fun a : ExpParam => eW a.1.1 a.2) encExpParam encUnary := by
  have hM := computableInPolyTime_satPadLen.comp poly_expN
  have hsum := hM.unary_add' poly_expK
  have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hsum)
  exact (ComputableInPolyTime.ite' hlt hsum (.const 2)).of_enc_eq fun a => by
    by_cases h : 2 < satPadLen a.1.1 + a.2
    · simp [eW, h, Nat.max_eq_right h.le]
    · simp [eW, h, Nat.max_eq_left (Nat.le_of_not_lt h)]
private lemma poly_eBase :
    ComputableInPolyTime (fun a : ExpParam => eBase a.1.1 a.2) encExpParam encUnary :=
  (poly_eW.unary_add' (poly_expK.unary_mul'
    (((ComputableInPolyTime.const 3).unary_mul' poly_eW).unary_add' (.const 4)))).of_enc_eq
    fun _ => rfl
private lemma poly_eR (δ₀ : ℝ) :
    ComputableInPolyTime (fun a : ExpParam => eR a.1.1 a.1.2 δ₀) encExpParam encUnary := by
  have hn1 := poly_expN.unary_add' (.const 1)
  have hlog := computableInPolyTime_natLog2 (poly_eQ.unary_mul' hn1)
    (fun a => Nat.mul_pos (eQ_pos _) (Nat.succ_pos _))
  exact (ComputableInPolyTime.const _).unary_mul' (hlog.unary_add' (.const 7))
private lemma poly_eW0 (δ₀ : ℝ) :
    ComputableInPolyTime (fun a : ExpParam => eW0 a.1.1 a.1.2 a.2 δ₀) encExpParam encUnary :=
  computableInPolyTime_simQueryWidth poly_eW poly_expK (poly_eR δ₀)
private lemma poly_eInW :
    ComputableInPolyTime (fun a : ExpParam => eInW a.1.1 a.1.2) encExpParam encUnary :=
  ((ComputableInPolyTime.const 2).unary_mul' poly_expN).unary_add' poly_eStateLen
private lemma poly_eSelInW :
    ComputableInPolyTime (fun a : ExpParam => eSelInW a.1.1 a.1.2) encExpParam encUnary :=
  poly_eInW.unary_add' ((ComputableInPolyTime.const 2).unary_mul' poly_eQ)

/-- Uniform circuit family triple compiled from `expPrepFn`, `expSelFn`, and `expFinFn`. -/
noncomputable def mkExpBFSCircs : ExpBFSCircs := by
  classical
  have hp := CircuitValue.exists_uniformCircuitFamily poly_eInW (poly_eQ.unary_mul' poly_eBase)
    computableInPolyTime_expPrepFn
  have hs := CircuitValue.exists_uniformCircuitFamily poly_eSelInW poly_eStateLen
    computableInPolyTime_expSelFn
  have hf := CircuitValue.exists_uniformCircuitFamily (poly_expN.unary_add' poly_eStateLen)
    (.const 1) computableInPolyTime_expFinFn
  exact
    { prepCirc := Classical.choose hp, hprepCode := (Classical.choose_spec hp).1
      hprepEval := fun a x j => by simpa using (Classical.choose_spec hp).2 a x j
      selCirc := Classical.choose hs, hselCode := (Classical.choose_spec hs).1
      hselEval := fun a x j => by simpa using (Classical.choose_spec hs).2 a x j
      finCirc := Classical.choose hf, hfinCode := (Classical.choose_spec hf).1
      hfinEval := fun a x j => by simpa using (Classical.choose_spec hf).2 a x j }

/-- Reversible workspace size for the round preparation circuit. -/
@[expose] noncomputable def eZPrep (a : ExpParam) : ℕ :=
  eInW a.1.1 a.1.2 + (mkExpBFSCircs.prepCirc a).code.1.length
/-- Reversible workspace size for the round selection circuit. -/
@[expose] noncomputable def eZSel (a : ExpParam) : ℕ :=
  eSelInW a.1.1 a.1.2 + (mkExpBFSCircs.selCirc a).code.1.length
/-- Reversible workspace size for the final SAT-checking circuit. -/
@[expose] noncomputable def eZFin (a : ExpParam) : ℕ :=
  (a.1.1 + eStateLen a.1.1 a.1.2) + (mkExpBFSCircs.finCirc a).code.1.length

private lemma poly_eZPrep : ComputableInPolyTime eZPrep encExpParam encUnary :=
  poly_eInW.unary_add'
    ((ComputableInPolyTime.length_list encGate).comp mkExpBFSCircs.hprepCode.fst')
private lemma poly_eZSel : ComputableInPolyTime eZSel encExpParam encUnary :=
  poly_eSelInW.unary_add'
    ((ComputableInPolyTime.length_list encGate).comp mkExpBFSCircs.hselCode.fst')
private lemma poly_eZFin : ComputableInPolyTime eZFin encExpParam encUnary :=
  (poly_expN.unary_add' poly_eStateLen).unary_add'
    ((ComputableInPolyTime.length_list encGate).comp mkExpBFSCircs.hfinCode.fst')

/-- Register frame stride per generalized BFS round. -/
@[expose] noncomputable def eRoundFrame (δ₀ : ℝ) (a : ExpParam) : ℕ :=
  eStateLen a.1.1 a.1.2 + eZPrep a + 1 + eQ a.1.2 * eBase a.1.1 a.2 +
    2 * eQ a.1.2 * eW0 a.1.1 a.1.2 a.2 δ₀ + eZSel a + 1
/-- Wire offset of the candidate state at the start of round `k`. -/
@[expose] noncomputable def eInOff (δ₀ : ℝ) (a : ExpParam) (k : ℕ) : ℕ :=
  a.1.1 + k * eRoundFrame δ₀ a
/-- Wire offset of the round-`k` reversible preparation workspace. -/
@[expose] noncomputable def eRBase (δ₀ : ℝ) (a : ExpParam) (k : ℕ) : ℕ :=
  eInOff δ₀ a k + eStateLen a.1.1 a.1.2
/-- Wire offset of the round-`k` prepared query buffer. -/
@[expose] noncomputable def eOutBuf (δ₀ : ℝ) (a : ExpParam) (k : ℕ) : ℕ :=
  eRBase δ₀ a k + eZPrep a + 1
/-- Wire offset of the round-`k` first-round query outcomes (`cBits`). -/
@[expose] noncomputable def eO1 (δ₀ : ℝ) (a : ExpParam) (k : ℕ) : ℕ :=
  eOutBuf δ₀ a k + eQ a.1.2 * eBase a.1.1 a.2
/-- Wire offset of the round-`k` second-round query outcomes (`aBits`). -/
@[expose] noncomputable def eO2 (δ₀ : ℝ) (a : ExpParam) (k : ℕ) : ℕ :=
  eO1 δ₀ a k + eQ a.1.2 * eW0 a.1.1 a.1.2 a.2 δ₀
/-- Wire offset of the round-`k` selection circuit block. -/
@[expose] noncomputable def eSelectIn (δ₀ : ℝ) (a : ExpParam) (k : ℕ) : ℕ :=
  eO2 δ₀ a k + eQ a.1.2 * eW0 a.1.1 a.1.2 a.2 δ₀
/-- Wire offset of the surviving candidate state after round `k`. -/
@[expose] noncomputable def eOutOff (δ₀ : ℝ) (a : ExpParam) (k : ℕ) : ℕ :=
  eSelectIn δ₀ a k + eZSel a + 1
theorem eOutOff_eq (δ₀ : ℝ) (a : ExpParam) (k : ℕ) :
    eOutOff δ₀ a k = eInOff δ₀ a (k + 1) := by
  simp only [eOutOff, eSelectIn, eO2, eO1, eOutBuf, eRBase, eInOff, eRoundFrame]; ring
/-- Wire offset of the final SAT verification stage. -/
@[expose] noncomputable def eFinOff (δ₀ : ℝ) (a : ExpParam) : ℕ :=
  eInOff δ₀ a a.1.1 + eStateLen a.1.1 a.1.2
/-- Output result wire index of the parameterized quantum BFS circuit. -/
@[expose] noncomputable def eResBit (δ₀ : ℝ) (a : ExpParam) : ℕ :=
  eFinOff δ₀ a + eZFin a + 1
/-- Circuit register width of the parameterized quantum BFS circuit on `a = ((n, S), K)`. -/
@[expose] noncomputable def expBfsWidth (δ₀ : ℝ) (n S K : ℕ) : ℕ :=
  eResBit δ₀ ((n, S), K) + 1
/-- Gate sequence implementing round `k` of generalized BFS. -/
@[expose] noncomputable def eRoundAt (δ₀ : ℝ) (a : ExpParam) (k : ℕ) : List GateCode :=
  roundStepCodes a.1.1 (eStateLen a.1.1 a.1.2) (eInOff δ₀ a k) (eRBase δ₀ a k) k
    (eInW a.1.1 a.1.2) (eZPrep a) (eOutBuf δ₀ a k) (eO1 δ₀ a k) (eO2 δ₀ a k)
    (eW0 a.1.1 a.1.2 a.2 δ₀) (eBase a.1.1 a.2) (eQ a.1.2) (eW a.1.1 a.2) a.2 (eR a.1.1 a.1.2 δ₀)
    (eSelectIn δ₀ a k) (eSelInW a.1.1 a.1.2) (eZSel a) (eOutOff δ₀ a k)
    (mkExpBFSCircs.prepCirc a).code (mkExpBFSCircs.selCirc a).code
/-- Gate sequence implementing the first `k` rounds of generalized BFS. -/
@[expose] noncomputable def eRoundsUpTo (δ₀ : ℝ) (a : ExpParam) (k : ℕ) : List GateCode :=
  (List.range k).flatMap (eRoundAt δ₀ a)
/-- Finalization gate sequence verifying SAT assignment and swapping result to qubit `0`. -/
@[expose] noncomputable def eFinStage (δ₀ : ℝ) (a : ExpParam) : List GateCode :=
  copyRangeCodes 0 (eFinOff δ₀ a) a.1.1 ++
    copyRangeCodes (eInOff δ₀ a a.1.1) (eFinOff δ₀ a + a.1.1) (eStateLen a.1.1 a.1.2) ++
    (Reversible.codes (a.1.1 + eStateLen a.1.1 a.1.2) (eZFin a)
      (mkExpBFSCircs.finCirc a).code.1).map (shift (eFinOff δ₀ a)) ++
    [(false, eResBit δ₀ a,
      [eFinOff δ₀ a +
        Reversible.outQubit (eZFin a) ((mkExpBFSCircs.finCirc a).code.2.getD 0 0)])] ++
    swapCodes (eResBit δ₀ a)
/-- Gate list of the parameterized quantum BFS circuit on `(n, S, K)` with constant gap `δ₀`. -/
@[expose] noncomputable def expBfsGates (δ₀ : ℝ) (n S K : ℕ) : List GateCode :=
  eRoundsUpTo δ₀ ((n, S), K) n ++ eFinStage δ₀ ((n, S), K)

private lemma poly_eRoundFrame (δ₀ : ℝ) :
    ComputableInPolyTime (eRoundFrame δ₀) encExpParam encUnary :=
  ((poly_eStateLen.unary_add' poly_eZPrep |>.unary_add' (.const 1)).unary_add'
    (poly_eQ.unary_mul' poly_eBase)).unary_add'
    (((ComputableInPolyTime.const 2).unary_mul' poly_eQ).unary_mul' (poly_eW0 δ₀))
    |>.unary_add' poly_eZSel |>.unary_add' (.const 1)
private lemma poly_eFinOff (δ₀ : ℝ) : ComputableInPolyTime (eFinOff δ₀) encExpParam encUnary :=
  (poly_expN.unary_add' (poly_expN.unary_mul' (poly_eRoundFrame δ₀))).unary_add' poly_eStateLen
private lemma poly_eResBit (δ₀ : ℝ) : ComputableInPolyTime (eResBit δ₀) encExpParam encUnary :=
  ((poly_eFinOff δ₀).unary_add' poly_eZFin).unary_add' (.const 1)

theorem computableInPolyTime_expBfsWidth (δ₀ : ℝ) :
    ComputableInPolyTime (fun a : ExpParam => expBfsWidth δ₀ a.1.1 a.1.2 a.2)
      encExpParam encUnary :=
  ((poly_eResBit δ₀).unary_add' (.const 1)).of_enc_eq fun a => by
    rcases a with ⟨⟨n, S⟩, K⟩; rfl

private lemma mapShift_poly_exp {α : Type} {enc : α ↪ List Bool}
    {gates : α → List GateCode} {off : α → ℕ}
    (hg : ComputableInPolyTime gates enc (encList encGateCode))
    (ho : ComputableInPolyTime off enc encUnary) :
    ComputableInPolyTime (fun a => (gates a).map (shift (off a))) enc (encList encGateCode) := by
  refine (ComputableInPolyTime.mapWithInput hg ?_).of_enc_eq fun _ => rfl
  have hq := ho.comp (ComputableInPolyTime.fst enc encGateCode)
  have gc := ComputableInPolyTime.snd enc encGateCode
  exact ((gc.fst').prod (((gc.snd'.fst').unary_add' hq).prod
    (ComputableInPolyTime.mapWithInput gc.snd'.snd'
      ((ComputableInPolyTime.snd _ _).unary_add'
        (hq.comp (ComputableInPolyTime.fst _ _)))))).of_enc_eq fun _ => rfl

private lemma poly_eRoundAt (δ₀ : ℝ) :
    ComputableInPolyTime (fun p : ExpParam × ℕ => eRoundAt δ₀ p.1 p.2)
      (encPair encExpParam encUnary) (encList encGateCode) := by
  let encNN := encPair encExpParam encUnary
  have ha : ComputableInPolyTime (fun p : ExpParam × ℕ => p.1) encNN encExpParam :=
    ComputableInPolyTime.fst encExpParam encUnary
  have hk : ComputableInPolyTime (fun p : ExpParam × ℕ => p.2) encNN encUnary :=
    ComputableInPolyTime.snd encExpParam encUnary
  have hn := poly_expN.comp ha
  have hS_p := poly_eStateLen.comp ha; have hQ_p := poly_eQ.comp ha
  have hb_p := poly_eBase.comp ha; have hw0_p := (poly_eW0 δ₀).comp ha
  have hZp_p := poly_eZPrep.comp ha; have hZs_p := poly_eZSel.comp ha
  have hinW_p := poly_eInW.comp ha
  have hinOff_p := hn.unary_add' (hk.unary_mul' ((poly_eRoundFrame δ₀).comp ha))
  have hrBase_p := hinOff_p.unary_add' hS_p
  have houtBuf_p := (hrBase_p.unary_add' hZp_p).unary_add' (.const 1)
  have ho1_p := houtBuf_p.unary_add' (hQ_p.unary_mul' hb_p)
  have ho2_p := ho1_p.unary_add' (hQ_p.unary_mul' hw0_p)
  have hselIn_p := ho2_p.unary_add' (hQ_p.unary_mul' hw0_p)
  have houtOff_p := (hselIn_p.unary_add' hZs_p).unary_add' (.const 1)
  have hp_shift := mapShift_poly_exp (Reversible.computableInPolyTime_codes hinW_p hZp_p
    (mkExpBFSCircs.hprepCode.fst'.comp ha)) hrBase_p
  have hs_shift := mapShift_poly_exp (Reversible.computableInPolyTime_codes
    (poly_eSelInW.comp ha) hZs_p (mkExpBFSCircs.hselCode.fst'.comp ha)) hselIn_p
  have hconf := computableInPolyTime_parCopiesCodes ho1_p hw0_p hQ_p
    (computableInPolyTime_simConfCodes (poly_eW.comp ha)
      (poly_expK.comp ha) ((poly_eR δ₀).comp ha))
  have hans := computableInPolyTime_parCopiesCodes ho2_p hw0_p hQ_p
    (computableInPolyTime_simAnsCodes (poly_eW.comp ha)
      (poly_expK.comp ha) ((poly_eR δ₀).comp ha))
  have hpre := ((((computableInPolyTime_copyRangeCodes (.const 0) hrBase_p hn |>.listAppend'
    (computableInPolyTime_unaryPrefixCodes (hrBase_p.unary_add' hn) hk)).listAppend'
    (computableInPolyTime_copyRangeCodes hinOff_p
      (hrBase_p.unary_add' ((ComputableInPolyTime.const 2).unary_mul' hn)) hS_p)).listAppend'
    hp_shift).listAppend' (computableInPolyTime_revBufOutCodes hrBase_p hZp_p houtBuf_p
      (hQ_p.unary_mul' hb_p) (mkExpBFSCircs.hprepCode.snd'.comp ha))).listAppend'
    (computableInPolyTime_copyBlocksCodes houtBuf_p ho1_p hw0_p hb_p hQ_p)
  have hpost := (((computableInPolyTime_copyRangeCodes hrBase_p hselIn_p hinW_p |>.listAppend'
    (computableInPolyTime_gatherStrideCodes ho1_p hw0_p (hselIn_p.unary_add' hinW_p)
      hQ_p)).listAppend'
    (computableInPolyTime_gatherStrideCodes ho2_p hw0_p
      ((hselIn_p.unary_add' hinW_p).unary_add' hQ_p) hQ_p)).listAppend' hs_shift).listAppend'
    (computableInPolyTime_revBufOutCodes hselIn_p hZs_p houtOff_p hS_p
      (mkExpBFSCircs.hselCode.snd'.comp ha))
  refine ((((hpre.listAppend' hconf).listAppend'
    (computableInPolyTime_copyBlocksCodes houtBuf_p ho2_p hw0_p hb_p hQ_p)).listAppend'
      hans).listAppend' hpost).of_enc_eq fun _ => congrArg (encList encGateCode) ?_
  simp only [eRoundAt, roundStepCodes_eq, roundPreCodes_eq, roundPostCodes_eq, Function.comp_apply,
    eInOff, eRBase, eOutBuf, eO1, eO2, eSelectIn, eOutOff, List.append_assoc]

theorem computableInPolyTime_expBfsGates (δ₀ : ℝ) :
    ComputableInPolyTime (fun a : ExpParam => expBfsGates δ₀ a.1.1 a.1.2 a.2)
      encExpParam (encList encGateCode) := by
  have hn := poly_expN
  have hrounds := ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
    (poly_eRoundAt δ₀)
  have hfinOff := poly_eFinOff δ₀; have hZfin := poly_eZFin; have hresBit := poly_eResBit δ₀
  have hf1 := computableInPolyTime_copyRangeCodes (.const 0) hfinOff hn
  have hf2 := computableInPolyTime_copyRangeCodes
    (hn.unary_add' (hn.unary_mul' (poly_eRoundFrame δ₀))) (hfinOff.unary_add' hn) poly_eStateLen
  have hf3 := mapShift_poly_exp (Reversible.computableInPolyTime_codes
    (hn.unary_add' poly_eStateLen) hZfin mkExpBFSCircs.hfinCode.fst') hfinOff
  have houtQ := hfinOff.unary_add' ((ComputableInPolyTime.binary_min_unary' hZfin
    (ComputableInPolyTime.listGetDWithInput mkExpBFSCircs.hfinCode.snd' (.const 0) 0)).of_enc_eq
      fun _ => rfl)
  have hg0 : ComputableInPolyTime (fun a : ExpParam => [((false, eResBit δ₀ a,
      [eFinOff δ₀ a + Reversible.outQubit (eZFin a)
        ((mkExpBFSCircs.finCirc a).code.2.getD 0 0)]) : GateCode)])
      encExpParam (encList encGateCode) :=
    (ComputableInPolyTime.cons encGateCode).comp
      (((ComputableInPolyTime.const false).prod (hresBit.prod
        ((ComputableInPolyTime.cons encUnary).comp (houtQ.prod (.const []))))).prod (.const []))
  have hfinStage : ComputableInPolyTime (fun a : ExpParam => eFinStage δ₀ a)
      encExpParam (encList encGateCode) := by
    refine ((((hf1.listAppend' hf2).listAppend' hf3).listAppend' hg0).listAppend'
      (computableInPolyTime_swapCodes hresBit)).of_enc_eq fun a =>
        congrArg (encList encGateCode) ?_
    simp only [eFinStage, eInOff, List.append_assoc]
  exact (hrounds.listAppend' hfinStage).of_enc_eq fun a => by
    rcases a with ⟨⟨n, S⟩, K⟩; rfl

theorem expBfsWidth_ge (δ₀ : ℝ) (n S K : ℕ) :
    n ≤ expBfsWidth δ₀ n S K ∧ 0 < expBfsWidth δ₀ n S K := by
  dsimp only [expBfsWidth, eResBit, eFinOff, eInOff]; omega

theorem eRound_wf (δ₀ : ℝ) (a : ExpParam) (k : ℕ) (hk : k < a.1.1) :
    ∀ g ∈ eRoundAt δ₀ a k, g.WellFormed (expBfsWidth δ₀ a.1.1 a.1.2 a.2) ∧
      eRBase δ₀ a k ≤ g.target ∧ g.target < eOutOff δ₀ a k + eStateLen a.1.1 a.1.2 := by
  rcases a with ⟨⟨n, S⟩, K⟩
  intro g hg
  have h1 : eOutOff δ₀ ((n, S), K) k + eStateLen n S ≤ expBfsWidth δ₀ n S K := by
    rw [eOutOff_eq]
    have hle1 : eInOff δ₀ ((n, S), K) (k + 1) ≤ eInOff δ₀ ((n, S), K) n := by
      dsimp only [eInOff]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    dsimp only [expBfsWidth, eResBit, eFinOff]; omega
  exact ⟨wellFormed_roundStepCodes hk.le (eBase_le_w0 n S K δ₀)
      (eW0_pos n S K δ₀) rfl le_rfl (by dsimp [eInOff]; omega) rfl rfl le_rfl le_rfl
      le_rfl le_rfl rfl rfl le_rfl h1 g hg,
    target_ge_roundStepCodes le_rfl le_rfl le_rfl le_rfl le_rfl g hg,
    target_lt_roundStepCodes hk.le (eBase_le_w0 n S K δ₀)
      (eW0_pos n S K δ₀) rfl le_rfl (by dsimp [eInOff]; omega) rfl rfl le_rfl le_rfl
      le_rfl le_rfl rfl rfl le_rfl h1 g hg⟩

theorem eFinStage_cl (δ₀ : ℝ) (a : ExpParam) :
    IsClassical (expBfsWidth δ₀ a.1.1 a.1.2 a.2) (eFinStage δ₀ a) := by
  rcases a with ⟨⟨n, S⟩, K⟩
  set N := expBfsWidth δ₀ n S K
  have c1 : IsClassical N (copyRangeCodes 0 (eFinOff δ₀ ((n, S), K)) n) :=
    isClassical_copyRangeCodes (Or.inl (by dsimp [eFinOff, eInOff]; omega))
      (by dsimp [N, expBfsWidth, eResBit, eFinOff, eInOff]; omega)
      (by dsimp [N, expBfsWidth, eResBit, eZFin]; omega)
  have c2 : IsClassical N (copyRangeCodes (eInOff δ₀ ((n, S), K) n)
      (eFinOff δ₀ ((n, S), K) + n) (eStateLen n S)) :=
    isClassical_copyRangeCodes (Or.inl (by dsimp [eFinOff]; omega))
      (by dsimp [N, expBfsWidth, eResBit, eFinOff]; omega)
      (by dsimp [N, expBfsWidth, eResBit, eZFin]; omega)
  have c3 : IsClassical N ((Reversible.codes (n + eStateLen n S) (eZFin ((n, S), K))
      (mkExpBFSCircs.finCirc ((n, S), K)).code.1).map (shift (eFinOff δ₀ ((n, S), K)))) :=
    isClassical_revShiftCodes le_rfl (by dsimp [N, expBfsWidth, eResBit]; omega)
  have c4 : IsClassical N
      [(false, eResBit δ₀ ((n, S), K), [eFinOff δ₀ ((n, S), K) +
        Reversible.outQubit (eZFin ((n, S), K))
          ((mkExpBFSCircs.finCirc ((n, S), K)).code.2.getD 0 0)])] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    have hoq : Reversible.outQubit (eZFin ((n, S), K))
        ((mkExpBFSCircs.finCirc ((n, S), K)).code.2.getD 0 0) ≤ eZFin ((n, S), K) :=
      Nat.min_le_left _ _
    refine ⟨rfl, by simp, ?_, fun q hq => ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true]; dsimp only [eResBit]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> (dsimp only [N, expBfsWidth, eResBit] at *; omega)
  have c5 : IsClassical N (swapCodes (eResBit δ₀ ((n, S), K))) :=
    isClassical_swapCodes (by dsimp [eResBit, eFinOff, eInOff]; omega)
      (by dsimp [N, expBfsWidth]; omega)
  exact IsClassical.append.mpr
    ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨c1, c2⟩, c3⟩, c4⟩, c5⟩

theorem expBfsGates_wf (δ₀ : ℝ) (n S K : ℕ) :
    ∀ g ∈ expBfsGates δ₀ n S K, g.WellFormed (expBfsWidth δ₀ n S K) := by
  intro g hg
  rcases List.mem_append.mp hg with hg_r | hg_f
  · obtain ⟨k, hk, hgk⟩ := List.mem_flatMap.mp hg_r
    exact (eRound_wf δ₀ ((n, S), K) k (List.mem_range.mp hk) g hgk).1
  · exact (eFinStage_cl δ₀ ((n, S), K) g hg_f).2


end ExpBFSAssembly

/-- Equation lemma for `varExpTime`. -/
theorem varExpTime_eq (γ : ℝ) (y : List Bool) :
    varExpTime γ y = 2 ^ Nat.ceil (γ * ((cnfDecoder.decode y).numVars : ℝ)) := rfl

/-- Equation lemma for `expPrepFn`. -/
theorem expPrepFn_eq (n S K : ℕ) (inBits : List Bool) :
    expPrepFn n S K inBits =
      let progs := expProgs S
      let ys := bfsQueryYs n (expS S) inBits
      let M := satPadLen n
      let W := max 2 (M + K)
      ((progs.flatMap fun P =>
        ys.map fun y =>
          simQueryInp W K (parseSimCircuit P y K (max 2 M) W K).2 y)).flatten := rfl

/-- Equation lemma for `expSelFn`. -/
theorem expSelFn_eq (n S : ℕ) (selIn : List Bool) :
    expSelFn n S selIn =
      let Se := expS S
      let inW := 2 * n + Se * n
      let inBits := selIn.take inW
      let x := inBits.take n
      let k := ((inBits.drop n).take n).count true
      let stateBits := (inBits.drop (2 * n)).take (Se * n)
      let cBits := (selIn.drop inW).take (Se * (2 * Se))
      let aBits := (selIn.drop (inW + Se * (2 * Se))).take (Se * (2 * Se))
      let φ := cnfDecoder.decode x
      if decide (encCNF φ = x ∧ k < φ.distinctVars.length) then
        let cands := bfsCandidates n k Se stateBits
        ((List.range Se).map (bfsSelSlot n Se cands cBits aBits)).flatten
      else
        (stateBits ++ List.replicate (Se * n) false).take (Se * n) := rfl

/-- Equation lemma for `expFinFn`. -/
theorem expFinFn_eq (n S : ℕ) (finIn : List Bool) :
    expFinFn n S finIn =
      let Se := expS S
      let x := finIn.take n
      let stateBits := finIn.drop n
      let φ := cnfDecoder.decode x
      let ok := decide (encCNF φ = x) &&
        (List.range Se).any fun p =>
          evalDistinctVars φ (((stateBits.drop (p * n)).take n).take φ.distinctVars.length)
      [ok] := rfl

/-- Equation lemma for `eStateLen`. -/
theorem eStateLen_eq (n S : ℕ) : eStateLen n S = expS S * n := rfl

/-- Equation lemma for `eQ`. -/
theorem eQ_eq (S : ℕ) : eQ S = expS S * (2 * expS S) := rfl

/-- Equation lemma for `eR`. -/
theorem eR_eq (n S : ℕ) (δ₀ : ℝ) :
    eR n S δ₀ = Nat.ceil (1 / (2 * δ₀ ^ 2)) * (Nat.log 2 (eQ S * (n + 1)) + 7) := rfl

/-- Equation lemma for `eInW`. -/
theorem eInW_eq (n S : ℕ) : eInW n S = 2 * n + eStateLen n S := rfl

/-- Equation lemma for `eZFin`. -/
theorem eZFin_eq (a : ExpParam) :
    eZFin a = (a.1.1 + eStateLen a.1.1 a.1.2) + (mkExpBFSCircs.finCirc a).code.1.length := rfl

/-- Equation lemma for `eInOff`. -/
theorem eInOff_eq (δ₀ : ℝ) (a : ExpParam) (k : ℕ) :
    eInOff δ₀ a k = a.1.1 + k * eRoundFrame δ₀ a := rfl

/-- Equation lemma for `eRBase`. -/
theorem eRBase_eq (δ₀ : ℝ) (a : ExpParam) (k : ℕ) :
    eRBase δ₀ a k = eInOff δ₀ a k + eStateLen a.1.1 a.1.2 := rfl

/-- Equation lemma for `eFinOff`. -/
theorem eFinOff_eq (δ₀ : ℝ) (a : ExpParam) :
    eFinOff δ₀ a = eInOff δ₀ a a.1.1 + eStateLen a.1.1 a.1.2 := rfl

/-- Equation lemma for `eResBit`. -/
theorem eResBit_eq (δ₀ : ℝ) (a : ExpParam) :
    eResBit δ₀ a = eFinOff δ₀ a + eZFin a + 1 := rfl

/-- Equation lemma for `expBfsWidth`. -/
theorem expBfsWidth_eq (δ₀ : ℝ) (n S K : ℕ) :
    expBfsWidth δ₀ n S K = eResBit δ₀ ((n, S), K) + 1 := rfl

/-- Equation lemma for `eRoundsUpTo`. -/
theorem eRoundsUpTo_eq (δ₀ : ℝ) (a : ExpParam) (k : ℕ) :
    eRoundsUpTo δ₀ a k = (List.range k).flatMap (eRoundAt δ₀ a) := rfl

/-- Equation lemma for `eFinStage`. -/
theorem eFinStage_eq (δ₀ : ℝ) (a : ExpParam) :
    eFinStage δ₀ a =
      copyRangeCodes 0 (eFinOff δ₀ a) a.1.1 ++
        copyRangeCodes (eInOff δ₀ a a.1.1) (eFinOff δ₀ a + a.1.1) (eStateLen a.1.1 a.1.2) ++
        (Reversible.codes (a.1.1 + eStateLen a.1.1 a.1.2) (eZFin a)
          (mkExpBFSCircs.finCirc a).code.1).map (shift (eFinOff δ₀ a)) ++
        [(false, eResBit δ₀ a,
          [eFinOff δ₀ a +
            Reversible.outQubit (eZFin a) ((mkExpBFSCircs.finCirc a).code.2.getD 0 0)])] ++
        swapCodes (eResBit δ₀ a) := rfl

end Papers.arxiv_2510_01953
