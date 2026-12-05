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

public import Papers.arxiv_2510_09218.LayerCodeProps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# CSS Syndrome Decoders, Linear Confinement, and Algorithm 1 (Concatenated Matching Decoder)

This module defines the general binary CSS syndrome decoder interface (`CSSXDecoder`,
`CSSPauliDecoder`), proves that linear confinement plus decoder distance implies a linear decoder
energy barrier (`arXiv:2510.09218`, L368), constructs the exact surface-code layer matchers
(`mwpmBlue`, `mwpmGrey`, `mwpmGreyFlip`, `mwpmRed`), and formalizes the 4-stage Concatenated
Matching Decoder (`arXiv:2510.09218`, Algorithm 1) together with its exact Stage-3 valid-syndrome
invariant (Remark 2) and logical-success equivalence with the input decoder `QTCD`.

## Main definitions

* `Papers.arxiv_2510_09218.CSSXDecoder`, `Papers.arxiv_2510_09218.CSSPauliDecoder`: syndrome
  decoders for binary CSS codes, with `Decodes`, `HasDistance`, and `HasEnergyBarrier`.
* `Papers.arxiv_2510_09218.HasLinearXConfinement`: linear confinement of a CSS code.
* `Papers.arxiv_2510_09218.mwpmBlue`, `Papers.arxiv_2510_09218.mwpmGrey`,
  `Papers.arxiv_2510_09218.mwpmGreyFlip`, `Papers.arxiv_2510_09218.mwpmRed`: exact
  minimum-weight surface-code layer matchers ($\mathbf{MWPM}$ and $\mathbf{MWPM}^-$).
* `Papers.arxiv_2510_09218.cmdXDecoder`: the 4-stage Concatenated Matching Decoder (Algorithm 1)
  for $X$-type errors on `layerCode C coords`.

## Main results

* `confinement_implies_xDecoderEnergyBarrier`: linear confinement + decoder distance implies a
  linear decoder energy barrier (`arXiv:2510.09218`, L368).
* `cmdXDecoder_stage3_valid_syndrome`: Stage 3 red-layer parities always form a valid input code
  syndrome (`arXiv:2510.09218`, Remark 2).
* `cmdXDecoder_decodes_iff`: Algorithm 1 succeeds on a Layer Code error iff `QTCD` succeeds on the
  induced effective input error.
-/

public section

namespace Papers.arxiv_2510_09218

open Finset Matrix InformationTheory.Coding

private lemma zmod2_add_self₃ (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Triangle inequality for Hamming weight on binary vectors. -/
theorem hammingNorm_add_le_add {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingNorm (u + v) ≤ hammingNorm u + hammingNorm v := by
  classical
  have hsub : (Finset.univ.filter fun i : ι ↦ (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i : ι ↦ u i ≠ 0) ∪ (Finset.univ.filter fun i : ι ↦ v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, add_zero])
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-! ### 1. General CSS Syndrome Decoders, Distance, Energy Barrier, and Linear Confinement -/

section GeneralDecoder

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q] [DecidableEq Q]

/-- $Z$-check syndrome `C.hZ *ᵥ eX` triggered by an $X$-type error `eX`. -/
@[expose] def xSyndrome (C : CSSCode rowX rowZ Q) (eX : Q → ZMod 2) : rowZ → ZMod 2 :=
  C.hZ *ᵥ eX

/-- $X$-check syndrome `C.hX *ᵥ eZ` triggered by a $Z$-type error `eZ`. -/
@[expose] def zSyndrome (C : CSSCode rowX rowZ Q) (eZ : Q → ZMod 2) : rowX → ZMod 2 :=
  C.hX *ᵥ eZ

/-- Full CSS Pauli syndrome `(C.hZ *ᵥ P.xVec, C.hX *ᵥ P.zVec)` of a Pauli operator `P`. -/
@[expose] def pauliSyndrome (C : CSSCode rowX rowZ Q) (P : PauliOp Q) :
    (rowZ → ZMod 2) × (rowX → ZMod 2) :=
  (C.hZ *ᵥ P.xVec, C.hX *ᵥ P.zVec)

/-- $Z$-check component of `pauliSyndrome C P`. -/
@[simp] theorem pauliSyndrome_fst (C : CSSCode rowX rowZ Q) (P : PauliOp Q) :
    (pauliSyndrome C P).1 = C.hZ *ᵥ P.xVec := rfl

/-- $X$-check component of `pauliSyndrome C P`. -/
@[simp] theorem pauliSyndrome_snd (C : CSSCode rowX rowZ Q) (P : PauliOp Q) :
    (pauliSyndrome C P).2 = C.hX *ᵥ P.zVec := rfl

/-- Energy penalty of an $X$-type error: number of violated $Z$-checks. -/
@[expose] def xEnergyPenalty (C : CSSCode rowX rowZ Q) (eX : Q → ZMod 2) : ℕ :=
  hammingNorm (C.hZ *ᵥ eX)

/-- Characterization of `xEnergyPenalty C eX` as the Hamming weight of `C.hZ *ᵥ eX`. -/
theorem xEnergyPenalty_eq (C : CSSCode rowX rowZ Q) (eX : Q → ZMod 2) :
    xEnergyPenalty C eX = hammingNorm (C.hZ *ᵥ eX) := rfl

/-- Energy penalty of a Pauli operator `P`: total number of violated $X$- and $Z$-checks. -/
@[expose] def pauliEnergyPenalty (C : CSSCode rowX rowZ Q) (P : PauliOp Q) : ℕ :=
  hammingNorm (C.hZ *ᵥ P.xVec) + hammingNorm (C.hX *ᵥ P.zVec)

/-- Characterization of `pauliEnergyPenalty C P` in terms of $Z$- and $X$-syndrome weights. -/
theorem pauliEnergyPenalty_eq (C : CSSCode rowX rowZ Q) (P : PauliOp Q) :
    pauliEnergyPenalty C P = hammingNorm (C.hZ *ᵥ P.xVec) + hammingNorm (C.hX *ᵥ P.zVec) := rfl

/-- Partial sum of the first `j` binary $X$-error steps. -/
@[expose] def xPartialSum (steps : List (Q → ZMod 2)) (j : ℕ) : Q → ZMod 2 :=
  (steps.take j).sum

omit [Fintype Q] [DecidableEq Q] in
/-- Zero-step partial sum is `0`. -/
@[simp] theorem xPartialSum_zero (steps : List (Q → ZMod 2)) : xPartialSum steps 0 = 0 := rfl

omit [Fintype Q] [DecidableEq Q] in
/-- Full-length partial sum equals `steps.sum`. -/
@[simp] theorem xPartialSum_length (steps : List (Q → ZMod 2)) :
    xPartialSum steps steps.length = steps.sum := by
  simp [xPartialSum]

omit [Fintype Q] [DecidableEq Q] in
/-- Characterization of `xPartialSum steps j` as `(steps.take j).sum`. -/
theorem xPartialSum_eq_take_sum (steps : List (Q → ZMod 2)) (j : ℕ) :
    xPartialSum steps j = (steps.take j).sum := rfl

/-- Partial product of the first `j` Pauli error steps. -/
@[expose] def pauliPartialProd (steps : List (PauliOp Q)) (j : ℕ) : PauliOp Q :=
  (steps.take j).prod

omit [DecidableEq Q] in
/-- Zero-step Pauli partial product is `1`. -/
@[simp] theorem pauliPartialProd_zero (steps : List (PauliOp Q)) :
    pauliPartialProd steps 0 = 1 := rfl

omit [DecidableEq Q] in
/-- Full-length Pauli partial product equals `steps.prod`. -/
@[simp] theorem pauliPartialProd_length (steps : List (PauliOp Q)) :
    pauliPartialProd steps steps.length = steps.prod := by
  simp [pauliPartialProd]

omit [DecidableEq Q] in
/-- Characterization of `pauliPartialProd steps j` as `(steps.take j).prod`. -/
theorem pauliPartialProd_eq_take_prod (steps : List (PauliOp Q)) (j : ℕ) :
    pauliPartialProd steps j = (steps.take j).prod := rfl

/-- A syndrome decoder for $X$-type errors on a binary CSS code `C`: maps every valid
$Z$-syndrome to an $X$-correction returning the state to the code space, with `decode 0 = 0`. -/
structure CSSXDecoder (C : CSSCode rowX rowZ Q) where
  /-- Decoding map from $Z$-syndromes to $X$-correction vectors. -/
  decode : (rowZ → ZMod 2) → (Q → ZMod 2)
  /-- The trivial syndrome requires no correction. -/
  decode_zero : decode 0 = 0
  /-- On any valid syndrome `C.hZ *ᵥ e`, the correction matches the syndrome of `e`. -/
  syndrome_decode : ∀ e : Q → ZMod 2, C.hZ *ᵥ decode (C.hZ *ᵥ e) = C.hZ *ᵥ e

/-- `dec` successfully decodes an $X$-type error `e` iff `e + dec.decode (C.hZ *ᵥ e)` is an
$X$-stabilizer of `C`. -/
@[expose] def CSSXDecoder.Decodes {C : CSSCode rowX rowZ Q} (dec : CSSXDecoder C)
    (e : Q → ZMod 2) : Prop :=
  e + dec.decode (C.hZ *ᵥ e) ∈ C.hX.generatedBy

/-- Characterization of `CSSXDecoder.Decodes`. -/
theorem CSSXDecoder.decodes_iff {C : CSSCode rowX rowZ Q} (dec : CSSXDecoder C)
    (e : Q → ZMod 2) : dec.Decodes e ↔ e + dec.decode (C.hZ *ᵥ e) ∈ C.hX.generatedBy := Iff.rfl

/-- `dec` achieves $X$-decoder distance `d`: it decodes every $X$-error of weight `< d`. -/
@[expose] def CSSXDecoder.HasDistance {C : CSSCode rowX rowZ Q} (dec : CSSXDecoder C)
    (d : ℕ) : Prop :=
  ∀ e : Q → ZMod 2, hammingNorm e < d → dec.Decodes e

/-- Characterization of `CSSXDecoder.HasDistance`. -/
theorem CSSXDecoder.hasDistance_iff {C : CSSCode rowX rowZ Q} (dec : CSSXDecoder C) (d : ℕ) :
    dec.HasDistance d ↔ ∀ e : Q → ZMod 2, hammingNorm e < d → dec.Decodes e := Iff.rfl

/-- `dec` achieves $X$-decoder energy barrier `m` for `s₀`-local error sequences: every sequence
of steps of Hamming weight `≤ s₀` whose partial sums all have energy penalty `< m` is decoded. -/
@[expose] def CSSXDecoder.HasEnergyBarrier {C : CSSCode rowX rowZ Q} (dec : CSSXDecoder C)
    (s₀ m : ℕ) : Prop :=
  ∀ steps : List (Q → ZMod 2),
    (∀ p ∈ steps, hammingNorm p ≤ s₀) →
    (∀ j ≤ steps.length, xEnergyPenalty C (xPartialSum steps j) < m) →
    dec.Decodes steps.sum

/-- `C` exhibits `(γ, d₀)`-linear $X$-confinement: every $X$-error within Hamming distance `d₀`
of `C.hX.generatedBy` admits a stabilizer-equivalent representative of weight at most
`xEnergyPenalty C e / γ`. -/
@[expose] def HasLinearXConfinement (C : CSSCode rowX rowZ Q) (γ : ℝ) (d₀ : ℕ) : Prop :=
  ∀ e : Q → ZMod 2,
    (∃ s ∈ C.hX.generatedBy, hammingNorm (e + s) ≤ d₀) →
    ∃ s ∈ C.hX.generatedBy, γ * (hammingNorm (e + s) : ℝ) ≤ (xEnergyPenalty C e : ℝ)

/-- Characterization of `HasLinearXConfinement`. -/
theorem hasLinearXConfinement_iff (C : CSSCode rowX rowZ Q) (γ : ℝ) (d₀ : ℕ) :
    HasLinearXConfinement C γ d₀ ↔
      ∀ e : Q → ZMod 2,
        (∃ s ∈ C.hX.generatedBy, hammingNorm (e + s) ≤ d₀) →
        ∃ s ∈ C.hX.generatedBy, γ * (hammingNorm (e + s) : ℝ) ≤ (xEnergyPenalty C e : ℝ) :=
  Iff.rfl

/-- A full CSS Pauli syndrome decoder combining an $X$-decoder on `C` and a $Z$-decoder on
`C.swapXZ`. -/
structure CSSPauliDecoder (C : CSSCode rowX rowZ Q) where
  /-- Decoder for $X$-type errors from $Z$-syndromes. -/
  xDec : CSSXDecoder C
  /-- Decoder for $Z$-type errors from $X$-syndromes. -/
  zDec : CSSXDecoder C.swapXZ

/-- Hermitian Pauli correction operator returned by `dec` on syndrome `s = (sZ, sX)`. -/
@[expose] def CSSPauliDecoder.decode {C : CSSCode rowX rowZ Q} (dec : CSSPauliDecoder C)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) : PauliOp Q :=
  PauliOp.ofLocalFactors 0 (fun q ↦ (dec.xDec.decode s.1 q, dec.zDec.decode s.2 q))

/-- $X$-vector of `dec.decode s`. -/
@[simp] theorem CSSPauliDecoder.decode_xVec {C : CSSCode rowX rowZ Q} (dec : CSSPauliDecoder C)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    (dec.decode s).xVec = dec.xDec.decode s.1 := by
  funext q; simp [CSSPauliDecoder.decode, PauliOp.ofLocalFactors_def]

/-- $Z$-vector of `dec.decode s`. -/
@[simp] theorem CSSPauliDecoder.decode_zVec {C : CSSCode rowX rowZ Q} (dec : CSSPauliDecoder C)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    (dec.decode s).zVec = dec.zDec.decode s.2 := by
  funext q; simp [CSSPauliDecoder.decode, PauliOp.ofLocalFactors_def]

/-- `dec` successfully decodes a Pauli error `P` iff `xDec` decodes `P.xVec` and `zDec` decodes
`P.zVec`. -/
@[expose] def CSSPauliDecoder.Decodes {C : CSSCode rowX rowZ Q} (dec : CSSPauliDecoder C)
    (P : PauliOp Q) : Prop :=
  dec.xDec.Decodes P.xVec ∧ dec.zDec.Decodes P.zVec

/-- `dec` achieves Pauli decoder distance `d`: it decodes every Pauli error of weight `< d`. -/
@[expose] def CSSPauliDecoder.HasDistance {C : CSSCode rowX rowZ Q} (dec : CSSPauliDecoder C)
    (d : ℕ) : Prop :=
  ∀ P : PauliOp Q, P.weight < d → dec.Decodes P

/-- `dec` achieves Pauli decoder energy barrier `m` for `s₀`-local Pauli error sequences. -/
@[expose] def CSSPauliDecoder.HasEnergyBarrier {C : CSSCode rowX rowZ Q} (dec : CSSPauliDecoder C)
    (s₀ m : ℕ) : Prop :=
  ∀ steps : List (PauliOp Q),
    (∀ P ∈ steps, P.weight ≤ s₀) →
    (∀ j ≤ steps.length, pauliEnergyPenalty C (pauliPartialProd steps j) < m) →
    dec.Decodes steps.prod

/-- Decoding success of `CSSXDecoder` is invariant under adding an $X$-stabilizer. -/
theorem CSSXDecoder.decodes_add_stabilizer {C : CSSCode rowX rowZ Q} (dec : CSSXDecoder C)
    {e s : Q → ZMod 2} (hs : s ∈ C.hX.generatedBy) :
    dec.Decodes (e + s) ↔ dec.Decodes e := by
  have horth : C.hZ * C.hXᵀ = 0 := by simpa using C.swapXZ.orth
  have hsZ : C.hZ *ᵥ s = 0 :=
    Matrix.mem_checkedBy_iff.mp ((Matrix.generatedBy_le_checkedBy_iff.mpr horth) hs)
  have hsyn : C.hZ *ᵥ (e + s) = C.hZ *ᵥ e := by
    rw [Matrix.mulVec_add, hsZ, add_zero]
  simp only [CSSXDecoder.Decodes, hsyn]
  have hre : e + s + dec.decode (C.hZ *ᵥ e) = (e + dec.decode (C.hZ *ᵥ e)) + s := by
    funext q; simp only [Pi.add_apply]; ring
  rw [hre]
  exact ⟨fun h ↦ by
      have h2 := C.hX.generatedBy.add_mem h hs
      have hsimp : e + dec.decode (C.hZ *ᵥ e) + s + s = e + dec.decode (C.hZ *ᵥ e) := by
        funext q; simp only [Pi.add_apply, add_assoc, zmod2_add_self₃, add_zero]
      rwa [hsimp] at h2,
    fun h ↦ C.hX.generatedBy.add_mem h hs⟩

/-- A distance-`d` $X$-decoder decodes any $X$-error within distance `< d` of an $X$-stabilizer. -/
theorem CSSXDecoder.decodes_of_reducedWeight_lt {C : CSSCode rowX rowZ Q} {dec : CSSXDecoder C}
    {d : ℕ} (hdist : dec.HasDistance d) {e : Q → ZMod 2}
    (hred : ∃ s ∈ C.hX.generatedBy, hammingNorm (e + s) < d) : dec.Decodes e := by
  obtain ⟨s, hs, hlt⟩ := hred
  exact (dec.decodes_add_stabilizer hs).mp (hdist (e + s) hlt)

omit [Fintype Q] [DecidableEq Q] in
/-- Step identity for `xPartialSum`. -/
theorem xPartialSum_succ {steps : List (Q → ZMod 2)} {k : ℕ} (hk : k < steps.length) :
    xPartialSum steps (k + 1) = xPartialSum steps k + steps[k] := by
  rw [xPartialSum, List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  rfl

/-- **Linear confinement implies decoder energy barrier** (`arXiv:2510.09218`, L368):
if `C` has `(γ, d₀)`-linear $X$-confinement with `0 < γ`, and `dec` has distance `d_dec`, then
`dec` achieves `s₀`-local energy barrier `m` whenever `(m : ℝ) ≤ γ * d_dec` and
`(m : ℝ) + γ * s₀ ≤ γ * d₀`. -/
theorem confinement_implies_xDecoderEnergyBarrier {C : CSSCode rowX rowZ Q} {dec : CSSXDecoder C}
    {γ : ℝ} {d₀ d_dec s₀ m : ℕ} (hγ : 0 < γ)
    (hconf : HasLinearXConfinement C γ d₀) (hdist : dec.HasDistance d_dec)
    (hm_dec : (m : ℝ) ≤ γ * (d_dec : ℝ))
    (hm_conf : (m : ℝ) + γ * (s₀ : ℝ) ≤ γ * (d₀ : ℝ)) :
    dec.HasEnergyBarrier s₀ m := by
  intro steps hloc hpen
  have hinv : ∀ j ≤ steps.length,
      ∃ s ∈ C.hX.generatedBy, γ * (hammingNorm (xPartialSum steps j + s) : ℝ) < (m : ℝ) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨0, C.hX.generatedBy.zero_mem, ?_⟩
      have h0 : xPartialSum steps 0 = 0 := by simp [xPartialSum]
      rw [h0, add_zero, hammingNorm_zero, Nat.cast_zero, mul_zero]
      have hmpos : 0 < m := by
        have h0' := hpen 0 (Nat.zero_le _)
        omega
      exact Nat.cast_pos.mpr hmpos
    | succ k ih =>
      obtain ⟨sk, hsk_mem, hsk_lt⟩ := ih (Nat.le_of_succ_le hj)
      have hk_lt : k < steps.length := hj
      have hsum_step : xPartialSum steps (k + 1) = xPartialSum steps k + steps[k] :=
        xPartialSum_succ hk_lt
      have hwt_step : hammingNorm steps[k] ≤ s₀ := hloc steps[k] (List.getElem_mem hk_lt)
      have hnear : hammingNorm (xPartialSum steps (k + 1) + sk) ≤ d₀ := by
        have hre : xPartialSum steps (k + 1) + sk = (xPartialSum steps k + sk) + steps[k] := by
          rw [hsum_step]; funext q; simp only [Pi.add_apply]; ring
        have htri : hammingNorm (xPartialSum steps (k + 1) + sk) ≤
            hammingNorm (xPartialSum steps k + sk) + s₀ := by
          rw [hre]
          exact le_trans (hammingNorm_add_le_add _ _) (Nat.add_le_add_left hwt_step _)
        have hreal : γ * (hammingNorm (xPartialSum steps (k + 1) + sk) : ℝ) ≤ γ * (d₀ : ℝ) := by
          have h1 : (hammingNorm (xPartialSum steps (k + 1) + sk) : ℝ) ≤
              (hammingNorm (xPartialSum steps k + sk) : ℝ) + (s₀ : ℝ) := by exact_mod_cast htri
          nlinarith
        have hleR : (hammingNorm (xPartialSum steps (k + 1) + sk) : ℝ) ≤ (d₀ : ℝ) :=
          le_of_mul_le_mul_left hreal hγ
        exact_mod_cast hleR
      obtain ⟨s', hs'_mem, hs'_le⟩ := hconf (xPartialSum steps (k + 1)) ⟨sk, hsk_mem, hnear⟩
      have hpen_lt : (xEnergyPenalty C (xPartialSum steps (k + 1)) : ℝ) < (m : ℝ) := by
        exact_mod_cast hpen (k + 1) hj
      exact ⟨s', hs'_mem, lt_of_le_of_lt hs'_le hpen_lt⟩
  obtain ⟨s, hs_mem, hs_lt⟩ := hinv steps.length le_rfl
  have hsum_eq : xPartialSum steps steps.length = steps.sum := by simp [xPartialSum]
  rw [hsum_eq] at hs_lt
  have hwt_lt : hammingNorm (steps.sum + s) < d_dec := by
    have hltR : (hammingNorm (steps.sum + s) : ℝ) < (d_dec : ℝ) := by
      have : γ * (hammingNorm (steps.sum + s) : ℝ) < γ * (d_dec : ℝ) := lt_of_lt_of_le hs_lt hm_dec
      exact lt_of_mul_lt_mul_left this (le_of_lt hγ)
    exact_mod_cast hltR
  exact dec.decodes_of_reducedWeight_lt hdist ⟨s, hs_mem, hwt_lt⟩

/-- `CSSPauliDecoder.decode s` is Hermitian-involutive: `decode s * decode s = 1`. -/
theorem CSSPauliDecoder.decode_mul_self {C : CSSCode rowX rowZ Q} (dec : CSSPauliDecoder C)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    dec.decode s * dec.decode s = 1 :=
  PauliOp.ofLocalFactors_zero_mul_self _

/-- `CSSPauliDecoder.decode` sends the trivial syndrome `(0, 0)` to `1`. -/
theorem CSSPauliDecoder.decode_zero {C : CSSCode rowX rowZ Q} (dec : CSSPauliDecoder C) :
    dec.decode (0, 0) = 1 := by
  ext
  · simp [CSSPauliDecoder.decode, PauliOp.ofLocalFactors_def, dec.xDec.decode_zero,
      dec.zDec.decode_zero, PauliOp.phase_one]
  · simp [CSSPauliDecoder.decode, PauliOp.ofLocalFactors_def, dec.xDec.decode_zero,
      PauliOp.xVec_one]
  · simp [CSSPauliDecoder.decode, PauliOp.ofLocalFactors_def, dec.zDec.decode_zero,
      PauliOp.zVec_one]

/-- `CSSPauliDecoder.decode` preserves syndromes on any valid Pauli syndrome. -/
theorem CSSPauliDecoder.syndrome_decode {C : CSSCode rowX rowZ Q} (dec : CSSPauliDecoder C)
    (P : PauliOp Q) :
    pauliSyndrome C (dec.decode (pauliSyndrome C P)) = pauliSyndrome C P := by
  ext i
  · simp only [pauliSyndrome, CSSPauliDecoder.decode, PauliOp.ofLocalFactors_def]
    exact congrFun (dec.xDec.syndrome_decode P.xVec) i
  · simp only [pauliSyndrome, CSSPauliDecoder.decode, PauliOp.ofLocalFactors_def]
    have hz := congrFun (dec.zDec.syndrome_decode P.zVec) i
    simpa [CSSCode.hZ_swapXZ] using hz

/-- `CSSPauliDecoder.Decodes` is equivalent to `P * dec.decode (pauliSyndrome C P)` lying in the
stabilizer group of `C.toStabilizerCode` up to a global Pauli phase `α : ZMod 4`. -/
theorem CSSPauliDecoder.decodes_iff_exists_phase_mem_stabilizer {C : CSSCode rowX rowZ Q}
    (dec : CSSPauliDecoder C) (P : PauliOp Q) :
    dec.Decodes P ↔
      ∃ α : ZMod 4, PauliOp.mk α 0 0 * (P * dec.decode (pauliSyndrome C P)) ∈
        C.toStabilizerCode.stabilizer := by
  have hx : (dec.decode (pauliSyndrome C P)).xVec = dec.xDec.decode (C.hZ *ᵥ P.xVec) := by simp
  have hz : (dec.decode (pauliSyndrome C P)).zVec = dec.zDec.decode (C.hX *ᵥ P.zVec) := by simp
  constructor
  · rintro ⟨hX, hZ⟩
    refine ⟨-(P * dec.decode (pauliSyndrome C P)).phase, ?_⟩
    rw [CSSCode.mem_stabilizer_toStabilizerCode_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [PauliOp.phase_mul]; ring
    · rw [PauliOp.xVec_mul, PauliOp.xVec_mul, hx, zero_add]
      exact hX
    · rw [PauliOp.zVec_mul, PauliOp.zVec_mul, hz, zero_add]
      simpa [CSSXDecoder.Decodes, CSSCode.hX_swapXZ, CSSCode.hZ_swapXZ] using hZ
  · rintro ⟨α, hmem⟩
    rw [CSSCode.mem_stabilizer_toStabilizerCode_iff] at hmem
    refine ⟨?_, ?_⟩
    · rw [CSSXDecoder.Decodes]
      simpa [PauliOp.xVec_mul, hx] using hmem.2.1
    · rw [CSSXDecoder.Decodes, CSSCode.hX_swapXZ, CSSCode.hZ_swapXZ]
      simpa [PauliOp.zVec_mul, hz] using hmem.2.2

/-- CSS decoupling for decoder distance: `xDec.HasDistance d` and `zDec.HasDistance d` imply
`CSSPauliDecoder.HasDistance d`. -/
theorem CSSPauliDecoder.hasDistance_of_xz {C : CSSCode rowX rowZ Q} {dec : CSSPauliDecoder C}
    {d : ℕ} (hX : dec.xDec.HasDistance d) (hZ : dec.zDec.HasDistance d) :
    dec.HasDistance d := by
  intro P hP
  have hleX : hammingNorm P.xVec ≤ P.weight := by
    rw [PauliOp.weight_def, PauliOp.support_def, hammingNorm]
    exact Finset.card_le_card fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact Or.inl hq
  have hleZ : hammingNorm P.zVec ≤ P.weight := by
    rw [PauliOp.weight_def, PauliOp.support_def, hammingNorm]
    exact Finset.card_le_card fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact Or.inr hq
  exact ⟨hX P.xVec (lt_of_le_of_lt hleX hP), hZ P.zVec (lt_of_le_of_lt hleZ hP)⟩

private lemma list_prod_xVec {ι : Type*} [Fintype ι] (l : List (PauliOp ι)) :
    l.prod.xVec = (l.map PauliOp.xVec).sum := by
  induction l with
  | nil => simp [PauliOp.xVec_one]
  | cons a t ih => simp [PauliOp.xVec_mul, ih]

private lemma list_prod_zVec {ι : Type*} [Fintype ι] (l : List (PauliOp ι)) :
    l.prod.zVec = (l.map PauliOp.zVec).sum := by
  induction l with
  | nil => simp [PauliOp.zVec_one]
  | cons a t ih => simp [PauliOp.zVec_mul, ih]

/-- CSS decoupling for decoder energy barrier: `xDec.HasEnergyBarrier s₀ m` and
`zDec.HasEnergyBarrier s₀ m` imply `CSSPauliDecoder.HasEnergyBarrier s₀ m`. -/
theorem CSSPauliDecoder.hasEnergyBarrier_of_xz {C : CSSCode rowX rowZ Q} {dec : CSSPauliDecoder C}
    {s₀ m : ℕ} (hX : dec.xDec.HasEnergyBarrier s₀ m) (hZ : dec.zDec.HasEnergyBarrier s₀ m) :
    dec.HasEnergyBarrier s₀ m := by
  intro steps hloc hpen
  have hleX : ∀ P : PauliOp Q, hammingNorm P.xVec ≤ P.weight := fun P ↦ by
    rw [PauliOp.weight_def, PauliOp.support_def, hammingNorm]
    exact Finset.card_le_card fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact Or.inl hq
  have hleZ : ∀ P : PauliOp Q, hammingNorm P.zVec ≤ P.weight := fun P ↦ by
    rw [PauliOp.weight_def, PauliOp.support_def, hammingNorm]
    exact Finset.card_le_card fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact Or.inr hq
  constructor
  · rw [list_prod_xVec]
    refine hX (steps.map PauliOp.xVec) ?_ ?_
    · intro p hp
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
      exact le_trans (hleX P) (hloc P hP)
    · intro j hj
      rw [List.length_map] at hj
      have hx : xPartialSum (steps.map PauliOp.xVec) j = (pauliPartialProd steps j).xVec := by
        simp [xPartialSum, pauliPartialProd, list_prod_xVec, List.map_take]
      rw [hx]
      have hp := hpen j hj
      simp only [xEnergyPenalty, pauliEnergyPenalty] at hp ⊢
      omega
  · rw [list_prod_zVec]
    refine hZ (steps.map PauliOp.zVec) ?_ ?_
    · intro p hp
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
      exact le_trans (hleZ P) (hloc P hP)
    · intro j hj
      rw [List.length_map] at hj
      have hz : xPartialSum (steps.map PauliOp.zVec) j = (pauliPartialProd steps j).zVec := by
        simp [xPartialSum, pauliPartialProd, list_prod_zVec, List.map_take]
      rw [hz]
      have hp := hpen j hj
      simp only [xEnergyPenalty, CSSCode.hZ_swapXZ, pauliEnergyPenalty] at hp ⊢
      omega

end GeneralDecoder

/-! ### 2. Exact Minimum-Weight Surface-Code Layer Matchers (`MWPM` and `MWPM⁻`) -/

section SurfaceMatchers

/-- Canonical minimum-Hamming-weight preimage under a binary parity-check matrix `H`, returning
`0` on `s = 0` or on syndromes outside the range of `H`. -/
noncomputable def minWeightPreimage {A B : Type*} [Fintype A] [DecidableEq A]
    (H : Matrix B A (ZMod 2)) (s : B → ZMod 2) : A → ZMod 2 := by
  classical
  by_cases hs : s = 0
  · exact 0
  · by_cases hex : ∃ e : A → ZMod 2, H *ᵥ e = s
    · have hne : (Finset.univ.filter fun e : A → ZMod 2 ↦ H *ᵥ e = s).Nonempty := by
        obtain ⟨e, he⟩ := hex
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
      exact Classical.choose (Finset.exists_min_image _ hammingNorm hne)
    · exact 0

/-- `minWeightPreimage H 0 = 0`. -/
@[simp] theorem minWeightPreimage_zero {A B : Type*} [Fintype A] [DecidableEq A]
    (H : Matrix B A (ZMod 2)) : minWeightPreimage H 0 = 0 := by
  simp [minWeightPreimage]

/-- On any syndrome `s` in the range of `H`, `H *ᵥ minWeightPreimage H s = s`. -/
theorem mulVec_minWeightPreimage {A B : Type*} [Fintype A] [DecidableEq A]
    (H : Matrix B A (ZMod 2)) {s : B → ZMod 2} (hex : ∃ e : A → ZMod 2, H *ᵥ e = s) :
    H *ᵥ minWeightPreimage H s = s := by
  classical
  by_cases hs : s = 0
  · subst hs; simp
  · simp only [minWeightPreimage, hs, ↓reduceDIte, hex]
    have hne : (Finset.univ.filter fun e : A → ZMod 2 ↦ H *ᵥ e = s).Nonempty := by
      obtain ⟨e, he⟩ := hex
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
    exact (Finset.mem_filter.mp
      (Classical.choose_spec (Finset.exists_min_image _ hammingNorm hne)).1).2

/-- Optimality of `minWeightPreimage`: its Hamming weight is at most that of any preimage `e`. -/
theorem hammingNorm_minWeightPreimage_le {A B : Type*} [Fintype A] [DecidableEq A]
    (H : Matrix B A (ZMod 2)) {e : A → ZMod 2} :
    hammingNorm (minWeightPreimage H (H *ᵥ e)) ≤ hammingNorm e := by
  classical
  by_cases hs : H *ᵥ e = 0
  · rw [hs, minWeightPreimage_zero, hammingNorm_zero]; exact Nat.zero_le _
  · have hex : ∃ e' : A → ZMod 2, H *ᵥ e' = H *ᵥ e := ⟨e, rfl⟩
    simp only [minWeightPreimage, hs, ↓reduceDIte, hex]
    have hne : (Finset.univ.filter fun e' : A → ZMod 2 ↦ H *ᵥ e' = H *ᵥ e).Nonempty :=
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
    exact (Classical.choose_spec (Finset.exists_min_image _ hammingNorm hne)).2 e
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)

/-- Exact minimum-weight $X$-correction matcher $\mathbf{MWPM}$ on a blue surface-code layer. -/
noncomputable def mwpmBlue (Lx Ly : ℕ) (s : BlueZCheck Lx Ly → ZMod 2) :
    BlueQubit Lx Ly → ZMod 2 :=
  minWeightPreimage (blueLayerCode Lx Ly).hZ s

/-- Exact minimum-weight $X$-correction matcher $\mathbf{MWPM}$ on a grey surface-code layer. -/
noncomputable def mwpmGrey (Lx Lz : ℕ) (s : GreyZCheck Lx Lz → ZMod 2) :
    GreyQubit Lx Lz → ZMod 2 :=
  minWeightPreimage (greyLayerCode Lx Lz).hZ s

@[simp] theorem mwpmBlue_zero (Lx Ly : ℕ) : mwpmBlue Lx Ly 0 = 0 :=
  minWeightPreimage_zero _

theorem mulVec_mwpmBlue (Lx Ly : ℕ) (s : BlueZCheck Lx Ly → ZMod 2) :
    (blueLayerCode Lx Ly).hZ *ᵥ mwpmBlue Lx Ly s = s :=
  mulVec_minWeightPreimage _ (blueLayerCode_hZ_surjective Lx Ly s)

theorem hammingNorm_mwpmBlue_le (Lx Ly : ℕ) (e : BlueQubit Lx Ly → ZMod 2) :
    hammingNorm (mwpmBlue Lx Ly ((blueLayerCode Lx Ly).hZ *ᵥ e)) ≤ hammingNorm e :=
  hammingNorm_minWeightPreimage_le _

@[simp] theorem mwpmGrey_zero (Lx Lz : ℕ) : mwpmGrey Lx Lz 0 = 0 :=
  minWeightPreimage_zero _

theorem mulVec_mwpmGrey (Lx Lz : ℕ) (s : GreyZCheck Lx Lz → ZMod 2) :
    (greyLayerCode Lx Lz).hZ *ᵥ mwpmGrey Lx Lz s = s :=
  mulVec_minWeightPreimage _ (greyLayerCode_hZ_surjective Lx Lz s)

theorem hammingNorm_mwpmGrey_le (Lx Lz : ℕ) (e : GreyQubit Lx Lz → ZMod 2) :
    hammingNorm (mwpmGrey Lx Lz ((greyLayerCode Lx Lz).hZ *ᵥ e)) ≤ hammingNorm e :=
  hammingNorm_minWeightPreimage_le _

private lemma mwpmGreyFlip_nonempty (Lx Lz : ℕ) (s : GreyZCheck Lx Lz → ZMod 2) :
    (Finset.univ.filter fun e : GreyQubit Lx Lz → ZMod 2 ↦
      (greyLayerCode Lx Lz).hZ *ᵥ e = s ∧
        greyLogicalXParity (e + mwpmGrey Lx Lz s) = 1).Nonempty := by
  refine ⟨mwpmGrey Lx Lz s + greyLogicalXRep Lx Lz,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · rw [Matrix.mulVec_add, mulVec_mwpmGrey, greyLayerCode_hZ_mulVec_logicalXRep, add_zero]
  · have hadd : mwpmGrey Lx Lz s + greyLogicalXRep Lx Lz + mwpmGrey Lx Lz s =
        greyLogicalXRep Lx Lz := by
      funext q; simp only [Pi.add_apply]
      calc
        mwpmGrey Lx Lz s q + greyLogicalXRep Lx Lz q + mwpmGrey Lx Lz s q
          = (mwpmGrey Lx Lz s q + mwpmGrey Lx Lz s q) + greyLogicalXRep Lx Lz q := by ring
        _ = greyLogicalXRep Lx Lz q := by rw [zmod2_add_self₃, zero_add]
    rw [hadd, greyLogicalXParity_logicalXRep]

/-- Minimum-weight $X$-correction matcher $\mathbf{MWPM}^-$ in the opposite logical $X$-sector on
a grey surface-code layer (Algorithm 1, `arXiv:2510.09218` L260 & L346). -/
noncomputable def mwpmGreyFlip (Lx Lz : ℕ) (s : GreyZCheck Lx Lz → ZMod 2) :
    GreyQubit Lx Lz → ZMod 2 :=
  Classical.choose (Finset.exists_min_image _ hammingNorm (mwpmGreyFlip_nonempty Lx Lz s))

/-- Exact minimum-weight $X$-correction matcher $\mathbf{MWPM}$ on a red surface-code layer. -/
noncomputable def mwpmRed (Ly Lz : ℕ) (s : RedZCheck Ly Lz → ZMod 2) :
    RedQubit Ly Lz → ZMod 2 :=
  minWeightPreimage (redLayerCode Ly Lz).hZ s

theorem mulVec_mwpmGreyFlip (Lx Lz : ℕ) (s : GreyZCheck Lx Lz → ZMod 2) :
    (greyLayerCode Lx Lz).hZ *ᵥ mwpmGreyFlip Lx Lz s = s :=
  (Finset.mem_filter.mp
    (Classical.choose_spec
      (Finset.exists_min_image _ hammingNorm (mwpmGreyFlip_nonempty Lx Lz s))).1).2.1

theorem greyLogicalXParity_mwpmGreyFlip_add (Lx Lz : ℕ) (s : GreyZCheck Lx Lz → ZMod 2) :
    greyLogicalXParity (mwpmGreyFlip Lx Lz s + mwpmGrey Lx Lz s) = 1 :=
  (Finset.mem_filter.mp
    (Classical.choose_spec
      (Finset.exists_min_image _ hammingNorm (mwpmGreyFlip_nonempty Lx Lz s))).1).2.2

@[simp] theorem mwpmRed_zero (Ly Lz : ℕ) : mwpmRed Ly Lz 0 = 0 :=
  minWeightPreimage_zero _

theorem mulVec_mwpmRed {Ly Lz : ℕ} {s : RedZCheck Ly Lz → ZMod 2}
    (heven : ∑ p : RedZCheck Ly Lz, s p = 0) :
    (redLayerCode Ly Lz).hZ *ᵥ mwpmRed Ly Lz s = s :=
  mulVec_minWeightPreimage _ ((redLayerCode_hZ_mem_range_iff Ly Lz s).mpr heven)

end SurfaceMatchers

/-! ### 3. Algorithm 1: The 4-Stage Concatenated Matching Decoder -/

section Algorithm1

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]
  {Lx Ly Lz : ℕ}

/-- Stage 1 of Algorithm 1: parallel MWPM on all blue layers. -/
@[expose] noncomputable def cmdStage1Blue (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    rowX × BlueQubit Lx Ly → ZMod 2 :=
  fun p ↦ mwpmBlue Lx Ly (fun c ↦ bluePart ξ₀ (p.1, c)) p.2

omit [Fintype rowX] [Fintype rowZ] [Fintype Q] [DecidableEq rowX] [DecidableEq rowZ]
  [DecidableEq Q] in
/-- Componentwise evaluation of `cmdStage1Blue`. -/
theorem cmdStage1Blue_apply (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2)
    (a : rowX) (q : BlueQubit Lx Ly) :
    cmdStage1Blue ξ₀ (a, q) = mwpmBlue Lx Ly (fun c ↦ bluePart ξ₀ (a, c)) q := rfl

/-- Syndrome after Stage 1: `ξ₁ = ξ₀ + H_Z^{LC} *ᵥ (rB, 0, 0)`. -/
@[expose] noncomputable def cmdSyndrome1 (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2 :=
  ξ₀ + (layerCode C coords).hZ *ᵥ mkThree (cmdStage1Blue ξ₀) 0 0

/-- Formula for `cmdSyndrome1`. -/
theorem cmdSyndrome1_eq (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    cmdSyndrome1 C coords ξ₀ =
      ξ₀ + (layerCode C coords).hZ *ᵥ mkThree (cmdStage1Blue ξ₀) 0 0 := rfl

/-- Stage 2 of Algorithm 1: parallel MWPM on all grey layers using `ξ₁`. -/
@[expose] noncomputable def cmdStage2Grey (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    Q × GreyQubit Lx Lz → ZMod 2 :=
  fun p ↦ mwpmGrey Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (p.1, c)) p.2

/-- Componentwise evaluation of `cmdStage2Grey`. -/
theorem cmdStage2Grey_apply (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) (q : Q) (j : GreyQubit Lx Lz) :
    cmdStage2Grey C coords ξ₀ (q, j) =
      mwpmGrey Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) j := rfl

/-- Syndrome after Stage 2: `ξ₂ = ξ₁ + H_Z^{LC} *ᵥ (0, rG, 0)`. -/
@[expose] noncomputable def cmdSyndrome2 (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2 :=
  cmdSyndrome1 C coords ξ₀ + (layerCode C coords).hZ *ᵥ mkThree 0 (cmdStage2Grey C coords ξ₀) 0

/-- Formula for `cmdSyndrome2`. -/
theorem cmdSyndrome2_eq (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    cmdSyndrome2 C coords ξ₀ =
      cmdSyndrome1 C coords ξ₀ +
        (layerCode C coords).hZ *ᵥ mkThree 0 (cmdStage2Grey C coords ξ₀) 0 := rfl

/-- Stage 3a of Algorithm 1: red-layer $m$-syndrome parity vector `σ : rowZ → ZMod 2`. -/
@[expose] noncomputable def cmdStage3Parity (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) : rowZ → ZMod 2 :=
  fun b ↦ ∑ p : RedZCheck Ly Lz, redPart (cmdSyndrome2 C coords ξ₀) (b, p)

/-- Componentwise evaluation of `cmdStage3Parity`. -/
theorem cmdStage3Parity_apply (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) (b : rowZ) :
    cmdStage3Parity C coords ξ₀ b =
      ∑ p : RedZCheck Ly Lz, redPart (cmdSyndrome2 C coords ξ₀) (b, p) := rfl

/-- Stage 3b of Algorithm 1: grey logical-sector flip `MWPM + MWPM⁻` on the support of
`qtcd.decode σ`. -/
@[expose] noncomputable def cmdStage3Flip (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSXDecoder C)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    Q × GreyQubit Lx Lz → ZMod 2 :=
  fun p ↦
    if qtcd.decode (cmdStage3Parity C coords ξ₀) p.1 ≠ 0 then
      mwpmGrey Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (p.1, c)) p.2 +
        mwpmGreyFlip Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (p.1, c)) p.2
    else 0

/-- Syndrome after Stage 3: `ξ₃ = ξ₂ + H_Z^{LC} *ᵥ (0, rFlip, 0)`. -/
@[expose] noncomputable def cmdSyndrome3 (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSXDecoder C)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2 :=
  cmdSyndrome2 C coords ξ₀ +
    (layerCode C coords).hZ *ᵥ mkThree 0 (cmdStage3Flip C coords qtcd ξ₀) 0

/-- Stage 4 of Algorithm 1: parallel MWPM on all red layers using `ξ₃`. -/
@[expose] noncomputable def cmdStage4Red (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSXDecoder C)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    rowZ × RedQubit Ly Lz → ZMod 2 :=
  fun p ↦ mwpmRed Ly Lz (fun c ↦ redPart (cmdSyndrome3 C coords qtcd ξ₀) (p.1, c)) p.2

/-- Total $X$-correction operator `R` returned by Algorithm 1 (`arXiv:2510.09218`, Fig. 3). -/
@[expose] noncomputable def cmdXDecodeFn (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSXDecoder C)
    (ξ₀ : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2 :=
  mkThree (cmdStage1Blue ξ₀)
    (cmdStage2Grey C coords ξ₀ + cmdStage3Flip C coords qtcd ξ₀)
    (cmdStage4Red C coords qtcd ξ₀)

private def blueSection (Lx Ly : ℕ) (eB : BlueQubit Lx Ly → ZMod 2) :
    BlueXCheck Lx Ly → ZMod 2 :=
  fun p ↦
    (∑ x ∈ Finset.univ.filter fun x : Fin Lx ↦ x.1 < p.1.1, eB (.inr (x, 0))) +
      (∑ y ∈ Finset.univ.filter fun y : Fin Ly ↦ y.1 < p.2.1, eB (.inl (p.1, y)))

private lemma blueSection_spec (Lx Ly : ℕ) (eB : BlueQubit Lx Ly → ZMod 2)
    (hB : (blueLayerCode Lx Ly).hZ *ᵥ eB = 0) :
    blueSection Lx Ly eB ᵥ* (blueLayerCode Lx Ly).hX = eB := by
  have he_mem := (blueLayerCode_ker_hZ_iff Lx Ly eB).mp hB
  obtain ⟨u', hu'⟩ := Matrix.mem_generatedBy_iff.mp he_mem
  have hsec : ∀ p : BlueXCheck Lx Ly, blueSection Lx Ly eB p = u' p + u' (0, 0) := by
    intro ⟨⟨kx, hkx⟩, ⟨ky, hky⟩⟩
    have hrow :
        (∑ x ∈ Finset.univ.filter fun x : Fin Lx ↦ x.1 < kx, eB (.inr (x, 0))) =
          u' (⟨kx, hkx⟩, 0) + u' (0, 0) := by
      induction kx with
      | zero =>
        have hlt0 : ∀ x : Fin Lx, ¬ x.1 < 0 := fun _ ↦ Nat.not_lt_zero _
        simp only [hlt0, Finset.filter_false, Finset.sum_empty]
        exact (zmod2_add_self₃ _).symm
      | succ k ih =>
        let xk : Fin Lx := ⟨k, by omega⟩
        have hsplit : (Finset.univ.filter fun x : Fin Lx ↦ x.1 < k + 1) =
            insert xk (Finset.univ.filter fun x : Fin Lx ↦ x.1 < k) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, xk]
          omega
        have hnot : xk ∉ Finset.univ.filter fun x : Fin Lx ↦ x.1 < k := by simp [xk]
        rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
        have hstep := congrFun hu' (.inr (xk, 0))
        rw [blueLayerCode_vecMul_hX_inr] at hstep
        rw [← hstep]
        have hcast : xk.castSucc = ⟨k, by omega⟩ := rfl
        have hsucc : xk.succ = ⟨k + 1, hkx⟩ := rfl
        rw [hcast, hsucc]
        calc
          u' (⟨k, by omega⟩, 0) + u' (⟨k + 1, hkx⟩, 0) + (u' (⟨k, by omega⟩, 0) + u' (0, 0))
            = (u' (⟨k, by omega⟩, 0) + u' (⟨k, by omega⟩, 0)) +
                (u' (⟨k + 1, hkx⟩, 0) + u' (0, 0)) := by ring
          _ = u' (⟨k + 1, hkx⟩, 0) + u' (0, 0) := by rw [zmod2_add_self₃, zero_add]
    have hcol :
        (∑ y ∈ Finset.univ.filter fun y : Fin Ly ↦ y.1 < ky, eB (.inl (⟨kx, hkx⟩, y))) =
          u' (⟨kx, hkx⟩, ⟨ky, hky⟩) + u' (⟨kx, hkx⟩, 0) := by
      induction ky with
      | zero =>
        have hlt0 : ∀ y : Fin Ly, ¬ y.1 < 0 := fun _ ↦ Nat.not_lt_zero _
        simp only [hlt0, Finset.filter_false, Finset.sum_empty]
        exact (zmod2_add_self₃ _).symm
      | succ k ih =>
        let yk : Fin Ly := ⟨k, by omega⟩
        have hsplit : (Finset.univ.filter fun y : Fin Ly ↦ y.1 < k + 1) =
            insert yk (Finset.univ.filter fun y : Fin Ly ↦ y.1 < k) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, yk]
          omega
        have hnot : yk ∉ Finset.univ.filter fun y : Fin Ly ↦ y.1 < k := by simp [yk]
        rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
        have hstep := congrFun hu' (.inl (⟨kx, hkx⟩, yk))
        rw [blueLayerCode_vecMul_hX_inl] at hstep
        rw [← hstep]
        have hcast : yk.castSucc = ⟨k, by omega⟩ := rfl
        have hsucc : yk.succ = ⟨k + 1, hky⟩ := rfl
        rw [hcast, hsucc]
        calc
          u' (⟨kx, hkx⟩, ⟨k, by omega⟩) + u' (⟨kx, hkx⟩, ⟨k + 1, hky⟩) +
              (u' (⟨kx, hkx⟩, ⟨k, by omega⟩) + u' (⟨kx, hkx⟩, 0))
            = (u' (⟨kx, hkx⟩, ⟨k, by omega⟩) + u' (⟨kx, hkx⟩, ⟨k, by omega⟩)) +
                (u' (⟨kx, hkx⟩, ⟨k + 1, hky⟩) + u' (⟨kx, hkx⟩, 0)) := by ring
          _ = u' (⟨kx, hkx⟩, ⟨k + 1, hky⟩) + u' (⟨kx, hkx⟩, 0) := by
              rw [zmod2_add_self₃, zero_add]
    simp only [blueSection]
    rw [hrow, hcol]
    calc
      u' (⟨kx, hkx⟩, 0) + u' (0, 0) + (u' (⟨kx, hkx⟩, ⟨ky, hky⟩) + u' (⟨kx, hkx⟩, 0))
        = (u' (⟨kx, hkx⟩, 0) + u' (⟨kx, hkx⟩, 0)) +
            (u' (⟨kx, hkx⟩, ⟨ky, hky⟩) + u' (0, 0)) := by ring
      _ = u' (⟨kx, hkx⟩, ⟨ky, hky⟩) + u' (0, 0) := by rw [zmod2_add_self₃, zero_add]
  have hdiff : blueSection Lx Ly eB = u' + fun _ ↦ u' (0, 0) := funext hsec
  rw [hdiff, Matrix.add_vecMul]
  have hconst := (blueLayerCode_vecMul_hX_eq_zero_iff Lx Ly (fun _ ↦ u' (0, 0))).mpr (fun _ _ ↦ rfl)
  rw [hconst, add_zero, hu']

/-- Canonical blue-layer $X$-stabilizer preimage `uB` cleaning `bluePart e + rB` on each blue
layer independently (depends on `e` only on the same blue layer `a`). -/
noncomputable def cmdBlueClean (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) :
    rowX × BlueXCheck Lx Ly → ZMod 2 :=
  fun p ↦ blueSection Lx Ly
    (fun j ↦ bluePart e (p.1, j) + cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) (p.1, j)) p.2

/-- `cmdBlueClean` is a valid blue-layer $X$-stabilizer preimage of `bluePart e + rB` on every
blue layer `a`. -/
theorem cmdBlueClean_vecMul_hX (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) (a : rowX) :
    (fun i ↦ cmdBlueClean C coords e (a, i)) ᵥ* (blueLayerCode Lx Ly).hX =
      (fun j ↦ bluePart e (a, j) + cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) (a, j)) := by
  have hfun : (fun i ↦ cmdBlueClean C coords e (a, i)) =
      blueSection Lx Ly
        (fun j ↦ bluePart e (a, j) + cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) (a, j)) := rfl
  rw [hfun]
  refine blueSection_spec Lx Ly _ ?_
  change (blueLayerCode Lx Ly).hZ *ᵥ
    ((fun j ↦ bluePart e (a, j)) +
      (fun j ↦ cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) (a, j))) = 0
  rw [Matrix.mulVec_add]
  have h1 : (blueLayerCode Lx Ly).hZ *ᵥ
      (fun j ↦ cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) (a, j)) =
      (blueLayerCode Lx Ly).hZ *ᵥ (fun j ↦ bluePart e (a, j)) := by
    have hmw := mulVec_mwpmBlue Lx Ly (fun c ↦ bluePart ((layerCode C coords).hZ *ᵥ e) (a, c))
    have hsyn : (fun c ↦ bluePart ((layerCode C coords).hZ *ᵥ e) (a, c)) =
        (blueLayerCode Lx Ly).hZ *ᵥ (fun j ↦ bluePart e (a, j)) :=
      funext fun c ↦ layerHZ_mulVec_blue C coords e a c
    change (blueLayerCode Lx Ly).hZ *ᵥ
      mwpmBlue Lx Ly (fun c ↦ bluePart ((layerCode C coords).hZ *ᵥ e) (a, c)) = _
    rw [hmw, hsyn]
  rw [h1]
  ext c; exact zmod2_add_self₃ _

/-- `cmdBlueClean` on a single blue layer `a` depends only on `bluePart e` on that layer. -/
theorem cmdBlueClean_eq_of_bluePart_eq (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    {e₁ e₂ : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2} {a : rowX}
    (hbe : ∀ j, bluePart e₁ (a, j) = bluePart e₂ (a, j)) :
    ∀ p, cmdBlueClean C coords e₁ (a, p) = cmdBlueClean C coords e₂ (a, p) := by
  intro p
  have hsyn : (fun c ↦ bluePart ((layerCode C coords).hZ *ᵥ e₁) (a, c)) =
      (fun c ↦ bluePart ((layerCode C coords).hZ *ᵥ e₂) (a, c)) := by
    funext c; rw [bluePart_apply, bluePart_apply, layerHZ_mulVec_blue, layerHZ_mulVec_blue]
    congr 1; funext j; exact hbe j
  have hvec : (fun j ↦ bluePart e₁ (a, j) + cmdStage1Blue ((layerCode C coords).hZ *ᵥ e₁) (a, j)) =
      (fun j ↦ bluePart e₂ (a, j) + cmdStage1Blue ((layerCode C coords).hZ *ᵥ e₂) (a, j)) := by
    funext j; simp only [hbe j, cmdStage1Blue, hsyn]
  simp only [cmdBlueClean, hvec]

/-- `cmdBlueClean` vanishes on the zero error. -/
theorem cmdBlueClean_zero (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    cmdBlueClean C coords 0 = 0 := by
  funext ⟨a, p⟩
  have hzero : (fun j ↦ bluePart (0 : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) (a, j) +
      cmdStage1Blue ((layerCode C coords).hZ *ᵥ 0) (a, j)) = 0 := by
    funext j
    have hb0 : (fun c ↦ bluePart (0 : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) (a, c)) = 0 := rfl
    simp [cmdStage1Blue, hb0]; rfl
  change blueSection Lx Ly _ p = 0
  rw [hzero]
  simp [blueSection]

/-- Effective $X$-error on the input CSS code induced by Stages 1–2 of Algorithm 1 on `e`
for any blue cleaning preimage `uB`. -/
@[expose] noncomputable def cmdEffectiveInputErrorOf (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2)
    (uB : rowX × BlueXCheck Lx Ly → ZMod 2) : Q → ZMod 2 :=
  let rG := cmdStage2Grey C coords ((layerCode C coords).hZ *ᵥ e)
  fun q ↦ greyLogicalXParity fun j ↦
    greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) + rG (q, j)

/-- Componentwise evaluation of `cmdEffectiveInputErrorOf`. -/
theorem cmdEffectiveInputErrorOf_apply (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2)
    (uB : rowX × BlueXCheck Lx Ly → ZMod 2) (q : Q) :
    cmdEffectiveInputErrorOf C coords e uB q =
      greyLogicalXParity fun j ↦
        greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) +
          cmdStage2Grey C coords ((layerCode C coords).hZ *ᵥ e) (q, j) := rfl

/-- Canonical effective $X$-error on the input CSS code induced by Stages 1–2 of Algorithm 1. -/
@[expose] noncomputable def cmdEffectiveInputError (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) : Q → ZMod 2 :=
  cmdEffectiveInputErrorOf C coords e (cmdBlueClean C coords e)

/-- Characterization of `cmdEffectiveInputError` via `cmdEffectiveInputErrorOf`. -/
theorem cmdEffectiveInputError_eq (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) :
    cmdEffectiveInputError C coords e =
      cmdEffectiveInputErrorOf C coords e (cmdBlueClean C coords e) := rfl

private lemma layerCode_hZ_mulVec_vecMul_hX (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (u : LayerXCheck rowX Q rowZ Lx Ly Lz → ZMod 2) :
    (layerCode C coords).hZ *ᵥ (u ᵥ* (layerCode C coords).hX) = 0 := by
  have horth : (layerCode C coords).hZ * (layerCode C coords).hXᵀ = 0 := by
    simpa using (layerCode C coords).swapXZ.orth
  exact Matrix.mem_checkedBy_iff.mp
    ((Matrix.generatedBy_le_checkedBy_iff.mpr horth) (Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩))

/-- Stage 1–3 exact algebraic invariant: for any blue cleaning preimage `uB` of `bluePart e + rB`,
the cleaned grey error after Stage 2 lies in `ker (greyLayerCode.hZ)` on every grey layer `q`, and
Stage 3's red-layer parity vector `σ` equals `C.hZ *ᵥ cmdEffectiveInputErrorOf C coords e uB`. -/
theorem cmdStage3Parity_eq_input_syndrome_of (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2)
    {uB : rowX × BlueXCheck Lx Ly → ZMod 2}
    (huB : ∀ a, (fun i ↦ uB (a, i)) ᵥ* (blueLayerCode Lx Ly).hX =
      fun j ↦ bluePart e (a, j) + cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) (a, j)) :
    (∀ q : Q, (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦
      greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) +
        cmdStage2Grey C coords ((layerCode C coords).hZ *ᵥ e) (q, j)) = 0) ∧
    cmdStage3Parity C coords ((layerCode C coords).hZ *ᵥ e) =
      C.hZ *ᵥ cmdEffectiveInputErrorOf C coords e uB := by
  let ξ₀ := (layerCode C coords).hZ *ᵥ e
  let rB := cmdStage1Blue ξ₀
  let rG := cmdStage2Grey C coords ξ₀
  let eClean1 := e + mkThree rB 0 0 + mkThree uB 0 0 ᵥ* (layerCode C coords).hX
  have heClean1_B : bluePart eClean1 = 0 := by
    funext ⟨a, j⟩
    change (bluePart e (a, j) + rB (a, j)) +
      (mkThree uB 0 0 ᵥ* (layerCode C coords).hX) (.blue (a, j)) = 0
    rw [layerHX_vecMul_blue]
    have hbu : (fun i ↦ bluePart (mkThree uB (0 : Q × GreyXCheck Lx Lz → ZMod 2)
        (0 : rowZ × RedXCheck Ly Lz → ZMod 2)) (a, i)) = fun i ↦ uB (a, i) := rfl
    rw [hbu, huB a]
    exact zmod2_add_self₃ _
  have heClean1_G : ∀ q j, greyPart eClean1 (q, j) =
      greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) := by
    intro q j
    change greyPart e (q, j) + 0 + (mkThree uB 0 0 ᵥ* (layerCode C coords).hX) (.grey (q, j)) = _
    rw [add_zero, layerHX_vecMul_grey]
    have hgu : (fun i ↦ greyPart (mkThree uB (0 : Q × GreyXCheck Lx Lz → ZMod 2)
        (0 : rowZ × RedXCheck Ly Lz → ZMod 2)) (q, i)) = 0 := rfl
    rw [hgu, Matrix.zero_vecMul, Pi.zero_apply, add_zero]; rfl
  have hξ1_eq : cmdSyndrome1 C coords ξ₀ = (layerCode C coords).hZ *ᵥ eClean1 := by
    simp only [cmdSyndrome1, eClean1, ξ₀, rB, Matrix.mulVec_add,
      layerCode_hZ_mulVec_vecMul_hX, add_zero]
  have hGker : ∀ q : Q, (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦
      greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) + rG (q, j)) = 0 := by
    intro q
    have hsynG : (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) =
        (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ greyPart eClean1 (q, j)) := by
      funext c
      rw [hξ1_eq, greyPart_apply, layerHZ_mulVec_grey, heClean1_B, Matrix.mulVec_zero,
        Pi.zero_apply, zero_add]
    have hmw : (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ rG (q, j)) =
        (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ greyPart eClean1 (q, j)) := by
      simpa [rG, cmdStage2Grey, hsynG] using
        mulVec_mwpmGrey Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c))
    have hfun : (fun j ↦ greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) + rG (q, j)) =
        (fun j ↦ greyPart eClean1 (q, j)) + (fun j ↦ rG (q, j)) :=
      funext fun j ↦ by simp [heClean1_G]
    rw [hfun, Matrix.mulVec_add, hmw]
    ext c; exact zmod2_add_self₃ _
  refine ⟨hGker, ?_⟩
  let eClean2 := eClean1 + mkThree 0 rG 0
  have heClean2_B : bluePart eClean2 = 0 := by
    funext p; change bluePart eClean1 p + 0 = 0; rw [heClean1_B]; simp
  have heClean2_G : ∀ q j, greyPart eClean2 (q, j) =
      greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) + rG (q, j) := fun q j ↦ by
    change greyPart eClean1 (q, j) + rG (q, j) = _; rw [heClean1_G]
  have hξ2_eq : cmdSyndrome2 C coords ξ₀ = (layerCode C coords).hZ *ᵥ eClean2 := by
    simp only [cmdSyndrome2, eClean2, hξ1_eq, rG, Matrix.mulVec_add]
  ext b
  change ∑ p : RedZCheck Ly Lz, redPart (cmdSyndrome2 C coords ξ₀) (b, p) = _
  rw [hξ2_eq]
  simp_rw [redPart_apply, layerHZ_mulVec_red, heClean2_B, Matrix.mulVec_zero, Pi.zero_apply,
    zero_add]
  rw [Finset.sum_add_distrib, redLayerCode_sum_hZ_mulVec, add_zero]
  have hGker2 : ∀ q : Q, (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ greyPart eClean2 (q, j)) = 0 := by
    intro q
    have hfun : (fun j ↦ greyPart eClean2 (q, j)) =
        fun j ↦ greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) + rG (q, j) :=
      funext (heClean2_G q)
    rw [hfun]; exact hGker q
  rw [sum_layerBRG_mulVec_of_ker_hZ C coords hGker2 b]
  congr 1; funext q; congr 1; funext j; exact heClean2_G q j

/-- **Remark 2 (Valid input syndrome / meta-check preservation)** (`arXiv:2510.09218`, L345):
at Stage 3 of Algorithm 1, the red-layer parity vector `σ` is always a valid syndrome of the input
CSS code `C`, equal to `C.hZ *ᵥ cmdEffectiveInputError C coords e`. -/
theorem cmdXDecoder_stage3_valid_syndrome (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) :
    cmdStage3Parity C coords ((layerCode C coords).hZ *ᵥ e) =
      C.hZ *ᵥ cmdEffectiveInputError C coords e :=
  (cmdStage3Parity_eq_input_syndrome_of C coords e (cmdBlueClean_vecMul_hX C coords e)).2

omit [Fintype rowX] [Fintype rowZ] [Fintype Q] [DecidableEq rowX] [DecidableEq rowZ]
  [DecidableEq Q] in
/-- Stage 1 vanishes on the zero syndrome. -/
theorem cmdStage1Blue_zero :
    cmdStage1Blue (rowX := rowX) (Q := Q) (rowZ := rowZ)
      (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 = 0 := by
  funext p
  have h0 : (fun c ↦ bluePart (0 : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) (p.1, c)) = 0 := rfl
  simp [cmdStage1Blue, h0]

/-- Syndrome after Stage 1 vanishes on the zero syndrome. -/
theorem cmdSyndrome1_zero (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    cmdSyndrome1 C coords 0 = 0 := by
  have hmk : mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2)
      (0 : Q × GreyQubit Lx Lz → ZMod 2) (0 : rowZ × RedQubit Ly Lz → ZMod 2) = 0 := by
    funext x; rcases x with _ | _ | _ <;> rfl
  simp [cmdSyndrome1, cmdStage1Blue_zero, hmk]

/-- Stage 2 vanishes on the zero syndrome. -/
theorem cmdStage2Grey_zero (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    cmdStage2Grey C coords 0 = 0 := by
  funext p
  have h0 : (fun c ↦ greyPart (0 : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) (p.1, c)) = 0 := rfl
  simp [cmdStage2Grey, cmdSyndrome1_zero, h0]

/-- **Algorithm 1 (`alg:CMD`) as a verified `CSSXDecoder`** on `layerCode C coords`:
satisfies `decode 0 = 0` and guarantees that the returned $X$-correction `R` returns the Layer
Code to the code space (`Ensure` of Algorithm 1, `arXiv:2510.09218` L263). -/
noncomputable def cmdXDecoder (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSXDecoder C) :
    CSSXDecoder (layerCode C coords) where
  decode := cmdXDecodeFn C coords qtcd
  decode_zero := by
    have hmk0 : mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2)
        (0 : Q × GreyQubit Lx Lz → ZMod 2) (0 : rowZ × RedQubit Ly Lz → ZMod 2) = 0 := by
      funext x; rcases x with _ | _ | _ <;> rfl
    have hs2 : cmdSyndrome2 C coords 0 = 0 := by
      simp [cmdSyndrome2, cmdSyndrome1_zero, cmdStage2Grey_zero, hmk0]
    have hp : cmdStage3Parity C coords 0 = 0 := by
      funext b; simp only [cmdStage3Parity, hs2]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
    have h3 : cmdStage3Flip C coords qtcd 0 = 0 := by
      funext p; simp [cmdStage3Flip, hp, qtcd.decode_zero]
    have hs3 : cmdSyndrome3 C coords qtcd 0 = 0 := by
      simp [cmdSyndrome3, hs2, h3, hmk0]
    have h4 : cmdStage4Red C coords qtcd 0 = 0 := by
      funext p
      have h0 :
          (fun c ↦ redPart (0 : LayerZCheck rowX Q rowZ Lx Ly Lz → ZMod 2) (p.1, c)) = 0 := rfl
      simp [cmdStage4Red, hs3, h0]
    funext x; rcases x with p | p | p
    · change cmdStage1Blue (rowX := rowX) (Q := Q) (rowZ := rowZ)
        (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 p = 0
      rw [cmdStage1Blue_zero]; rfl
    · change (cmdStage2Grey C coords 0 + cmdStage3Flip C coords qtcd 0) p = 0
      rw [cmdStage2Grey_zero, h3, add_zero]; rfl
    · change cmdStage4Red C coords qtcd 0 p = 0
      rw [h4]; rfl
  syndrome_decode := by
    intro e
    let ξ₀ := (layerCode C coords).hZ *ᵥ e
    let rB := cmdStage1Blue ξ₀
    let rG := cmdStage2Grey C coords ξ₀
    let rF := cmdStage3Flip C coords qtcd ξ₀
    let rR := cmdStage4Red C coords qtcd ξ₀
    have hmk_split : cmdXDecodeFn C coords qtcd ξ₀ =
        mkThree rB 0 0 + mkThree 0 rG 0 + mkThree 0 rF 0 + mkThree 0 0 rR := by
      funext x
      rcases x with p | p | p <;> simp [cmdXDecodeFn, mkThree_blue, mkThree_grey, mkThree_red,
        rB, rG, rF, rR]
    have hξ3_eq : ξ₀ + (layerCode C coords).hZ *ᵥ
        (mkThree rB 0 0 + mkThree 0 rG 0 + mkThree 0 rF 0) =
        cmdSyndrome3 C coords qtcd ξ₀ := by
      simp only [cmdSyndrome3, cmdSyndrome2, cmdSyndrome1, rB, rG, rF, Matrix.mulVec_add, add_assoc]
    have hξ1_B : bluePart (cmdSyndrome1 C coords ξ₀) = 0 := by
      funext ⟨a, c⟩
      change ξ₀ (.blue (a, c)) + ((layerCode C coords).hZ *ᵥ mkThree rB 0 0) (.blue (a, c)) = 0
      rw [layerHZ_mulVec_blue]
      have hmw := mulVec_mwpmBlue Lx Ly (fun c' ↦ bluePart ξ₀ (a, c'))
      have hfun : (fun q ↦ bluePart (mkThree rB (0 : Q × GreyQubit Lx Lz → ZMod 2)
          (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (a, q)) =
          mwpmBlue Lx Ly (fun c' ↦ bluePart ξ₀ (a, c')) := rfl
      rw [hfun, hmw]; exact zmod2_add_self₃ _
    have hξ2_B : bluePart (cmdSyndrome2 C coords ξ₀) = 0 := by
      funext ⟨a, c⟩
      change bluePart (cmdSyndrome1 C coords ξ₀) (a, c) +
        ((layerCode C coords).hZ *ᵥ mkThree 0 rG 0) (.blue (a, c)) = 0
      rw [hξ1_B, Pi.zero_apply, zero_add, layerHZ_mulVec_blue]
      have h0 : (fun q ↦ bluePart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2) rG
          (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (a, q)) = 0 := rfl
      rw [h0, Matrix.mulVec_zero, Pi.zero_apply]
    have hξ2_G : greyPart (cmdSyndrome2 C coords ξ₀) = 0 := by
      funext ⟨q, c⟩
      change cmdSyndrome1 C coords ξ₀ (.grey (q, c)) +
        ((layerCode C coords).hZ *ᵥ mkThree 0 rG 0) (.grey (q, c)) = 0
      rw [layerHZ_mulVec_grey]
      have hB0 : bluePart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2) rG
          (0 : rowZ × RedQubit Ly Lz → ZMod 2)) = 0 := rfl
      rw [hB0, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
      have hmw := mulVec_mwpmGrey Lx Lz (fun c' ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c'))
      have hfun : (fun j ↦ greyPart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2) rG
          (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (q, j)) =
          mwpmGrey Lx Lz (fun c' ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c')) := rfl
      rw [hfun, hmw]; exact zmod2_add_self₃ _
    have hrF_ker : ∀ q : Q, (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ rF (q, j)) = 0 := by
      intro q
      by_cases hc : qtcd.decode (cmdStage3Parity C coords ξ₀) q ≠ 0
      · have hfun : (fun j ↦ rF (q, j)) =
            mwpmGrey Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) +
              mwpmGreyFlip Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) := by
          funext j; simp [rF, cmdStage3Flip, hc]
        rw [hfun, Matrix.mulVec_add, mulVec_mwpmGrey, mulVec_mwpmGreyFlip]
        ext c; exact zmod2_add_self₃ _
      · have hfun : (fun j ↦ rF (q, j)) = 0 := by
          funext j; simp [rF, cmdStage3Flip, hc]
        rw [hfun, Matrix.mulVec_zero]
    have hrF_par : ∀ q : Q, greyLogicalXParity (fun j ↦ rF (q, j)) =
        qtcd.decode (cmdStage3Parity C coords ξ₀) q := by
      intro q
      by_cases hc : qtcd.decode (cmdStage3Parity C coords ξ₀) q ≠ 0
      · have hfun : (fun j ↦ rF (q, j)) =
            mwpmGreyFlip Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) +
              mwpmGrey Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) := by
          funext j; simp [rF, cmdStage3Flip, hc, add_comm]
        rw [hfun, greyLogicalXParity_mwpmGreyFlip_add]
        rcases zmod2_eq_zero_or_one (qtcd.decode (cmdStage3Parity C coords ξ₀) q) with h0 | h1
        · exact (hc h0).elim
        · exact h1.symm
      · push Not at hc
        have hfun : (fun j ↦ rF (q, j)) = 0 := by funext j; simp [rF, cmdStage3Flip, hc]
        rw [hfun, greyLogicalXParity_eq, hc]
        exact Finset.sum_eq_zero fun _ _ ↦ rfl
    have hξ3_B : bluePart (cmdSyndrome3 C coords qtcd ξ₀) = 0 := by
      funext ⟨a, c⟩
      change bluePart (cmdSyndrome2 C coords ξ₀) (a, c) +
        ((layerCode C coords).hZ *ᵥ mkThree 0 rF 0) (.blue (a, c)) = 0
      rw [hξ2_B, Pi.zero_apply, zero_add, layerHZ_mulVec_blue]
      have h0 : (fun j ↦ bluePart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2) rF
          (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (a, j)) = 0 := rfl
      rw [h0, Matrix.mulVec_zero, Pi.zero_apply]
    have hξ3_G : greyPart (cmdSyndrome3 C coords qtcd ξ₀) = 0 := by
      funext ⟨q, c⟩
      change greyPart (cmdSyndrome2 C coords ξ₀) (q, c) +
        ((layerCode C coords).hZ *ᵥ mkThree 0 rF 0) (.grey (q, c)) = 0
      rw [hξ2_G, Pi.zero_apply, zero_add, layerHZ_mulVec_grey]
      have hB0 : bluePart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2) rF
          (0 : rowZ × RedQubit Ly Lz → ZMod 2)) = 0 := rfl
      rw [hB0, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
      exact congrFun (hrF_ker q) c
    have hξ3_even : ∀ b : rowZ, ∑ p : RedZCheck Ly Lz,
        redPart (cmdSyndrome3 C coords qtcd ξ₀) (b, p) = 0 := by
      intro b
      simp only [cmdSyndrome3, redPart_apply, Pi.add_apply, Finset.sum_add_distrib]
      have h1 : ∑ p : RedZCheck Ly Lz, cmdSyndrome2 C coords ξ₀ (.red (b, p)) =
          cmdStage3Parity C coords ξ₀ b := rfl
      have h2 : ∑ p : RedZCheck Ly Lz,
          ((layerCode C coords).hZ *ᵥ mkThree 0 rF 0) (.red (b, p)) =
          (C.hZ *ᵥ qtcd.decode (cmdStage3Parity C coords ξ₀)) b := by
        have hterm : ∀ p : RedZCheck Ly Lz,
            ((layerCode C coords).hZ *ᵥ mkThree 0 rF 0) (.red (b, p)) =
              (layerBRG C coords *ᵥ rF) (b, p) := by
          intro p
          rw [layerHZ_mulVec_red]
          have hB0 : bluePart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2) rF
              (0 : rowZ × RedQubit Ly Lz → ZMod 2)) = 0 := rfl
          have hR0 : (fun j ↦ redPart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2) rF
              (0 : rowZ × RedQubit Ly Lz → ZMod 2)) (b, j)) = 0 := rfl
          rw [hB0, hR0, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply,
            zero_add, add_zero]; rfl
        simp_rw [hterm]
        rw [sum_layerBRG_mulVec_of_ker_hZ C coords hrF_ker b]
        have hfun : (fun q ↦ greyLogicalXParity (fun j ↦ rF (q, j))) =
            qtcd.decode (cmdStage3Parity C coords ξ₀) := funext hrF_par
        rw [hfun]
      rw [h1, h2, cmdXDecoder_stage3_valid_syndrome C coords e, qtcd.syndrome_decode,
        zmod2_add_self₃]
    have htotal : ξ₀ + (layerCode C coords).hZ *ᵥ cmdXDecodeFn C coords qtcd ξ₀ = 0 := by
      rw [hmk_split, Matrix.mulVec_add, ← add_assoc, hξ3_eq]
      ext idx
      rcases idx with ⟨a, c⟩ | ⟨q, c⟩ | ⟨b, c⟩
      · change bluePart (cmdSyndrome3 C coords qtcd ξ₀) (a, c) +
          ((layerCode C coords).hZ *ᵥ mkThree 0 0 rR) (.blue (a, c)) = 0
        rw [hξ3_B, Pi.zero_apply, zero_add, layerHZ_mulVec_blue]
        have h0 : (fun j ↦ bluePart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2)
            (0 : Q × GreyQubit Lx Lz → ZMod 2) rR) (a, j)) = 0 := rfl
        rw [h0, Matrix.mulVec_zero, Pi.zero_apply]
      · change greyPart (cmdSyndrome3 C coords qtcd ξ₀) (q, c) +
          ((layerCode C coords).hZ *ᵥ mkThree 0 0 rR) (.grey (q, c)) = 0
        rw [hξ3_G, Pi.zero_apply, zero_add, layerHZ_mulVec_grey]
        have hB0 : bluePart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2)
            (0 : Q × GreyQubit Lx Lz → ZMod 2) rR) = 0 := rfl
        have hG0 : (fun j ↦ greyPart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2)
            (0 : Q × GreyQubit Lx Lz → ZMod 2) rR) (q, j)) = 0 := rfl
        rw [hB0, hG0, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply,
          add_zero]
      · change cmdSyndrome3 C coords qtcd ξ₀ (.red (b, c)) +
          ((layerCode C coords).hZ *ᵥ mkThree 0 0 rR) (.red (b, c)) = 0
        rw [layerHZ_mulVec_red]
        have hB0 : bluePart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2)
            (0 : Q × GreyQubit Lx Lz → ZMod 2) rR) = 0 := rfl
        have hG0 : greyPart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2)
            (0 : Q × GreyQubit Lx Lz → ZMod 2) rR) = 0 := rfl
        rw [hB0, hG0, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply,
          zero_add, zero_add]
        have hmw := mulVec_mwpmRed (hξ3_even b)
        have hfun : (fun j ↦ redPart (mkThree (0 : rowX × BlueQubit Lx Ly → ZMod 2)
            (0 : Q × GreyQubit Lx Lz → ZMod 2) rR) (b, j)) =
            mwpmRed Ly Lz (fun c' ↦ redPart (cmdSyndrome3 C coords qtcd ξ₀) (b, c')) := rfl
        rw [hfun, hmw]; exact zmod2_add_self₃ _
    ext idx
    have hi := congrFun htotal idx
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    have hadd := congrArg (ξ₀ idx + ·) hi
    rw [← add_assoc, zmod2_add_self₃, zero_add, add_zero] at hadd
    exact hadd

/-- Exact logical-success equivalence for any blue cleaning preimage `uB`:
`cmdXDecoder` decodes `e` iff `qtcd` decodes `cmdEffectiveInputErrorOf C coords e uB`. -/
theorem cmdXDecoder_decodes_iff_of (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSXDecoder C)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2)
    {uB : rowX × BlueXCheck Lx Ly → ZMod 2}
    (huB : ∀ a, (fun i ↦ uB (a, i)) ᵥ* (blueLayerCode Lx Ly).hX =
      fun j ↦ bluePart e (a, j) + cmdStage1Blue ((layerCode C coords).hZ *ᵥ e) (a, j)) :
    (cmdXDecoder C coords qtcd).Decodes e ↔
      qtcd.Decodes (cmdEffectiveInputErrorOf C coords e uB) := by
  let ξ₀ := (layerCode C coords).hZ *ᵥ e
  let R := cmdXDecodeFn C coords qtcd ξ₀
  let eTot := e + R + mkThree uB 0 0 ᵥ* (layerCode C coords).hX
  have hstab : mkThree uB 0 0 ᵥ* (layerCode C coords).hX ∈ (layerCode C coords).hX.generatedBy :=
    Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
  have hmem_iff : e + R ∈ (layerCode C coords).hX.generatedBy ↔
      eTot ∈ (layerCode C coords).hX.generatedBy := by
    constructor
    · intro h; exact (layerCode C coords).hX.generatedBy.add_mem h hstab
    · intro h
      have h2 := (layerCode C coords).hX.generatedBy.add_mem h hstab
      have hre : eTot + mkThree uB 0 0 ᵥ* (layerCode C coords).hX = e + R := by
        funext x; simp only [eTot, Pi.add_apply, add_assoc, zmod2_add_self₃, add_zero]
      rwa [hre] at h2
  have heTot_Z : (layerCode C coords).hZ *ᵥ eTot = 0 := by
    simp only [eTot, Matrix.mulVec_add, layerCode_hZ_mulVec_vecMul_hX, add_zero]
    have hs := (cmdXDecoder C coords qtcd).syndrome_decode e
    change (layerCode C coords).hZ *ᵥ R = (layerCode C coords).hZ *ᵥ e at hs
    rw [hs]; ext idx; exact zmod2_add_self₃ _
  have heTot_B : bluePart eTot = 0 := by
    funext ⟨a, j⟩
    change (bluePart e (a, j) + cmdStage1Blue ξ₀ (a, j)) +
      (mkThree uB 0 0 ᵥ* (layerCode C coords).hX) (.blue (a, j)) = 0
    rw [layerHX_vecMul_blue]
    have hbu : (fun i ↦ bluePart (mkThree uB (0 : Q × GreyXCheck Lx Lz → ZMod 2)
        (0 : rowZ × RedXCheck Ly Lz → ZMod 2)) (a, i)) = fun i ↦ uB (a, i) := rfl
    rw [hbu, huB a]; exact zmod2_add_self₃ _
  have hpar_eq : (fun q ↦ greyLogicalXParity (fun j ↦ greyPart eTot (q, j))) =
      cmdEffectiveInputErrorOf C coords e uB +
        qtcd.decode (C.hZ *ᵥ cmdEffectiveInputErrorOf C coords e uB) := by
    have hσ := (cmdStage3Parity_eq_input_syndrome_of C coords e huB).2
    funext q
    have hG_split : (fun j ↦ greyPart eTot (q, j)) =
        (fun j ↦ greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) +
          cmdStage2Grey C coords ξ₀ (q, j)) +
        (fun j ↦ cmdStage3Flip C coords qtcd ξ₀ (q, j)) := by
      funext j
      change greyPart e (q, j) + (cmdStage2Grey C coords ξ₀ (q, j) +
        cmdStage3Flip C coords qtcd ξ₀ (q, j)) +
        (mkThree uB 0 0 ᵥ* (layerCode C coords).hX) (.grey (q, j)) = _
      rw [layerHX_vecMul_grey]
      have hgu : (fun i ↦ greyPart (mkThree uB (0 : Q × GreyXCheck Lx Lz → ZMod 2)
          (0 : rowZ × RedXCheck Ly Lz → ZMod 2)) (q, i)) = 0 := rfl
      rw [hgu, Matrix.zero_vecMul, Pi.zero_apply, add_zero]
      change greyPart e (q, j) + (cmdStage2Grey C coords ξ₀ (q, j) +
        cmdStage3Flip C coords qtcd ξ₀ (q, j)) + (uB ᵥ* layerABG C coords) (q, j) =
        (greyPart e (q, j) + (uB ᵥ* layerABG C coords) (q, j) +
          cmdStage2Grey C coords ξ₀ (q, j)) + cmdStage3Flip C coords qtcd ξ₀ (q, j)
      ring
    rw [hG_split, greyLogicalXParity_add]
    have hflip : greyLogicalXParity (fun j ↦ cmdStage3Flip C coords qtcd ξ₀ (q, j)) =
        qtcd.decode (cmdStage3Parity C coords ξ₀) q := by
      by_cases hc : qtcd.decode (cmdStage3Parity C coords ξ₀) q ≠ 0
      · have hfun : (fun j ↦ cmdStage3Flip C coords qtcd ξ₀ (q, j)) =
            mwpmGreyFlip Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) +
              mwpmGrey Lx Lz (fun c ↦ greyPart (cmdSyndrome1 C coords ξ₀) (q, c)) := by
          funext j; simp [cmdStage3Flip, hc, add_comm]
        rw [hfun, greyLogicalXParity_mwpmGreyFlip_add]
        rcases zmod2_eq_zero_or_one (qtcd.decode (cmdStage3Parity C coords ξ₀) q) with h0 | h1
        · exact (hc h0).elim
        · exact h1.symm
      · push Not at hc
        have hfun : (fun j ↦ cmdStage3Flip C coords qtcd ξ₀ (q, j)) = 0 := by
          funext j; simp [cmdStage3Flip, hc]
        rw [hfun, greyLogicalXParity_eq, hc]
        exact Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [hflip, hσ]; rfl
  change e + R ∈ (layerCode C coords).hX.generatedBy ↔ _
  rw [hmem_iff, layerCode_mem_generatedBy_hX_of_blue_zero C coords heTot_Z heTot_B, hpar_eq]
  rfl

/-- Exact logical-success equivalence for the canonical effective input error:
`cmdXDecoder` decodes `e` iff `qtcd` decodes `cmdEffectiveInputError C coords e`. -/
theorem cmdXDecoder_decodes_iff (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (qtcd : CSSXDecoder C)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) :
    (cmdXDecoder C coords qtcd).Decodes e ↔
      qtcd.Decodes (cmdEffectiveInputError C coords e) :=
  cmdXDecoder_decodes_iff_of C coords qtcd e (cmdBlueClean_vecMul_hX C coords e)

end Algorithm1

end Papers.arxiv_2510_09218
