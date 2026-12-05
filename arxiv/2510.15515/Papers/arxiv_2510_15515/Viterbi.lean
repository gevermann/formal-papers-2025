module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meir Ariel, "High Memory Masked
   Convolutional Codes for PQC", arXiv:2510.15515, https://arxiv.org/abs/2510.15515. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2510_15515.Defs
import Mathlib.Tactic.FinCases

/-!
# Trellis Encoding, Verified Viterbi Decoding, and Decryption Correctness

This module formalizes the trellis structure, a computable Add-Compare-Select (ACS) Viterbi
decoder with a proof of maximum-likelihood optimality, full Section 3–4 encryption/decryption
correctness (Equations (15)–(31)), CRC soundness, and the formal verification note on Equation (23)
for Meir Ariel, *High-Memory Masked Convolutional Codes for Post-Quantum Cryptography*
(`arXiv:2510.15515`):

- Shift-register trellis encoding (`TrellisState`, `trellisNextState`, `trellisBranchOut`,
  `trellisStateAfter`), zero-state termination after `p` trailing zeros (line 337), and bit-exact
  equivalence with `convGenMatrix K n p genP`.
- Computable `2^p`-state ACS Viterbi dynamic programming (`viterbiDP`, `viterbiDecode`) and its
  optimality theorem: `viterbiDecode` outputs a message achieving `TauCeti.hammingDistInf` and a
  coset leader (`TauCeti.LinearCode.IsCosetLeader`).
- CRC divisibility, exact recovery, and burst-error detection (Section 3 Step 2, Section 4 Step 6).
- Permutation inversion (`R * R^T = 1`), error-weight invariance (Equations (18)–(20)),
  unmasking decomposition and `|LS(L)| ≤ 2^l` (Equations (21)–(22)), exact quotient-noise
  decomposition under polynomial division (Equations (24)–(28)), and end-to-end noiseless and
  bounded-error decryption correctness (Equations (29)–(31)).
- Formalization note on Equation (23): `maskSpan (maskSetEq11 L)` has cardinality `8` (not `16`)
  and excludes odd-weight periodic patterns such as `(1000...)`, together with a repaired spanning
  set of cardinality `16`.
-/

namespace Papers.arxiv_2510_15515

public section

open Polynomial Matrix

/-! ## Shift-Register Trellis and Matrix Equivalence -/

/-- State of a memory-`p` shift-register convolutional encoder: the `p` most recent input bits
`(u_{t-1}, ..., u_{t-p})`. -/
abbrev TrellisState (p : ℕ) := Fin p → ZMod 2

/-- The cardinality of the memory-`p` trellis state space is `2 ^ p` (Section 2, line 75). -/
theorem card_trellisState (p : ℕ) : Fintype.card (TrellisState p) = 2 ^ p := by
  simp [TrellisState]

/-- Shift-register state transition on input bit `b : ZMod 2`. -/
@[expose]
def trellisNextState {p : ℕ} (s : TrellisState p) (b : ZMod 2) : TrellisState p :=
  fun i ↦ if i.val = 0 then b else s ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Evaluation of `trellisNextState` at coordinate `i`. -/
theorem trellisNextState_apply {p : ℕ} (s : TrellisState p) (b : ZMod 2) (i : Fin p) :
    trellisNextState s b i =
      if i.val = 0 then b else s ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  rfl

/-- Branch output `n`-tuple produced from state `s` and input bit `b` using generator coefficient
table `coeffs : Fin n → Fin (p + 1) → ZMod 2` (`coeffs j k = (p_j).coeff k`). -/
@[expose]
def trellisBranchOut {n p : ℕ} (coeffs : Fin n → Fin (p + 1) → ZMod 2)
    (s : TrellisState p) (b : ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦ b * coeffs j ⟨0, Nat.succ_pos p⟩ +
    ∑ i : Fin p, s i * coeffs j ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Evaluation of `trellisBranchOut` on channel `j`. -/
theorem trellisBranchOut_apply {n p : ℕ} (coeffs : Fin n → Fin (p + 1) → ZMod 2)
    (s : TrellisState p) (b : ZMod 2) (j : Fin n) :
    trellisBranchOut coeffs s b j =
      b * coeffs j ⟨0, Nat.succ_pos p⟩ +
        ∑ i : Fin p, s i * coeffs j ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
  rfl

/-- Extract the coefficient table `Fin n → Fin (p + 1) → ZMod 2` from a polynomial generator
matrix `genP : Fin n → Polynomial (ZMod 2)`. -/
def polyGenCoeffs {n : ℕ} (p : ℕ) (genP : Fin n → Polynomial (ZMod 2)) :
    Fin n → Fin (p + 1) → ZMod 2 :=
  fun j k ↦ (genP j).coeff k.val

/-- Evaluation of `polyGenCoeffs`. -/
@[simp]
theorem polyGenCoeffs_apply {n : ℕ} (p : ℕ) (genP : Fin n → Polynomial (ZMod 2))
    (j : Fin n) (k : Fin (p + 1)) :
    polyGenCoeffs p genP j k = (genP j).coeff k.val := by
  rfl

/-- Zero-padded input stream of a length-`K` message `m`, appending trailing zeros for trellis
termination (Section 2, line 124; Section 4 Step 6, line 337). -/
def paddedInput {K : ℕ} (m : Fin K → ZMod 2) (t : ℕ) : ZMod 2 :=
  if h : t < K then m ⟨t, h⟩ else 0

@[simp]
theorem paddedInput_of_lt {K : ℕ} (m : Fin K → ZMod 2) {t : ℕ} (ht : t < K) :
    paddedInput m t = m ⟨t, ht⟩ := by
  simp [paddedInput, ht]

@[simp]
theorem paddedInput_of_ge {K : ℕ} (m : Fin K → ZMod 2) {t : ℕ} (ht : K ≤ t) :
    paddedInput m t = 0 := by
  simp [paddedInput, Nat.not_lt.mpr ht]

/-- Trellis state reached after consuming `t` input bits from the all-zero initial state. -/
def trellisStateAfter {p : ℕ} (inputs : ℕ → ZMod 2) : ℕ → TrellisState p
  | 0 => 0
  | t + 1 => trellisNextState (trellisStateAfter inputs t) (inputs t)

@[simp]
theorem trellisStateAfter_zero {p : ℕ} (inputs : ℕ → ZMod 2) :
    trellisStateAfter (p := p) inputs 0 = 0 := by
  rfl

@[simp]
theorem trellisStateAfter_succ {p : ℕ} (inputs : ℕ → ZMod 2) (t : ℕ) :
    trellisStateAfter (p := p) inputs (t + 1) =
      trellisNextState (trellisStateAfter inputs t) (inputs t) := by
  rfl

/-- Closed-form shift-register content after `t` steps: position `i` holds `inputs (t - 1 - i)`
when `i < t`, and `0` otherwise. -/
theorem trellisStateAfter_apply {p : ℕ} (inputs : ℕ → ZMod 2) (t : ℕ) (i : Fin p) :
    trellisStateAfter inputs t i = if i.val < t then inputs (t - 1 - i.val) else 0 := by
  induction t generalizing i with
  | zero =>
    simp [trellisStateAfter]
  | succ t ih =>
    rw [trellisStateAfter_succ, trellisNextState_apply]
    by_cases hi : i.val = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      rw [ih ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩]
      have hiff : i.val - 1 < t ↔ i.val < t + 1 := by omega
      by_cases hlt : i.val < t + 1
      · simp only [hiff.mpr hlt, hlt, ↓reduceIte]
        congr 1
        omega
      · simp [hiff.not.mpr hlt, hlt]

/-- Appending `p` trailing zeros drives the trellis back to the single all-zero termination state
at time `K + p` (Section 2, line 124; Section 4 Step 6, line 337). -/
theorem trellisStateAfter_paddedInput_end {K p : ℕ} (m : Fin K → ZMod 2) :
    trellisStateAfter (p := p) (paddedInput m) (K + p) = 0 := by
  ext i
  rw [trellisStateAfter_apply]
  have hi : i.val < K + p := by omega
  simp only [hi, ↓reduceIte, Pi.zero_apply]
  exact paddedInput_of_ge m (by omega)

/-- Bit-exact equivalence between trellis branch outputs and the scalar generator matrix
`convGenMatrix K n p genP` (Section 2, Equations (4)–(5)). -/
theorem trellisBranchOut_eq_vecMul_convGenMatrix {K n p : ℕ}
    {genP : Fin n → Polynomial (ZMod 2)}
    (m : Fin K → ZMod 2) (t : Fin (K + p)) (j : Fin n) :
    trellisBranchOut (polyGenCoeffs p genP)
        (trellisStateAfter (paddedInput m) t.val) (paddedInput m t.val) j =
      (m ᵥ* convGenMatrix K n p genP) (interleaveIdxEquiv n (K + p) (t, j)) := by
  classical
  rw [trellisBranchOut_apply]
  simp only [polyGenCoeffs_apply, trellisStateAfter_apply, vecMul, dotProduct,
    convGenMatrix_apply_equiv]
  have hsum_succ :
      paddedInput m t.val * (genP j).coeff 0 +
        ∑ i : Fin p, (if i.val < t.val then paddedInput m (t.val - 1 - i.val) else 0) *
          (genP j).coeff (i.val + 1) =
      ∑ k : Fin (p + 1),
        (if k.val ≤ t.val then paddedInput m (t.val - k.val) else 0) * (genP j).coeff k.val := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : i.val < t.val ↔ i.val + 1 ≤ t.val := by omega
    by_cases hi : i.val < t.val
    · simp only [hi, hiff.mp hi, ↓reduceIte]
      have hsub : t.val - 1 - i.val = t.val - (i.val + 1) := by omega
      rw [hsub]
    · simp [hi, hiff.not.mp hi]
  rw [hsum_succ]
  have hL :
      ∑ k : Fin (p + 1),
        (if k.val ≤ t.val then paddedInput m (t.val - k.val) else 0) * (genP j).coeff k.val =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (p + 1) ↦ k.val ≤ t.val ∧ t.val - k.val < K),
        paddedInput m (t.val - k.val) * (genP j).coeff k.val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : k.val ≤ t.val
    · by_cases h2 : t.val - k.val < K
      · simp [h1, h2]
      · simp [h1, h2, paddedInput_of_ge m (Nat.le_of_not_lt h2)]
    · simp [h1]
  have hR :
      ∑ r : Fin K,
        m r * (if r.val ≤ t.val ∧ t.val ≤ r.val + p then (genP j).coeff (t.val - r.val) else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ r.val ≤ t.val ∧ t.val ≤ r.val + p),
        m r * (genP j).coeff (t.val - r.val) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  rw [hL, hR]
  refine Finset.sum_bij
    (fun k hk ↦ ⟨t.val - k.val, (Finset.mem_filter.mp hk).2.2⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have hk1 : k.val ≤ t.val := (Finset.mem_filter.mp hk).2.1
    have hklt : k.val < p + 1 := k.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁.val ≤ t.val := (Finset.mem_filter.mp hk₁).2.1
    have h2 : k₂.val ≤ t.val := (Finset.mem_filter.mp hk₂).2.1
    have hval : t.val - k₁.val = t.val - k₂.val := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro r hr
    have hr1 : r.val ≤ t.val := (Finset.mem_filter.mp hr).2.1
    have hr2 : t.val ≤ r.val + p := (Finset.mem_filter.mp hr).2.2
    have hlt : t.val - r.val < p + 1 := by omega
    refine ⟨⟨t.val - r.val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : t.val - (t.val - r.val) = r.val := by omega
      exact ⟨by omega, hsub.symm ▸ r.isLt⟩
    · apply Fin.ext
      change t.val - (t.val - r.val) = r.val
      omega
  · intro k hk
    have hk1 : k.val ≤ t.val := (Finset.mem_filter.mp hk).2.1
    have hk2 : t.val - k.val < K := (Finset.mem_filter.mp hk).2.2
    rw [paddedInput_of_lt m hk2]
    congr 2
    change k.val = t.val - (t.val - k.val)
    omega

/-- Total Hamming distance between a received vector `y` and `m ᵥ* G_P` equals the sum of
per-segment trellis branch Hamming distances over `t = 0, ..., K + p - 1`. -/
theorem hammingDist_vecMul_convGenMatrix_eq_sum_trellis {K n p : ℕ}
    (genP : Fin n → Polynomial (ZMod 2))
    (y : Fin (n * (K + p)) → ZMod 2) (m : Fin K → ZMod 2) :
    hammingDist y (m ᵥ* convGenMatrix K n p genP) =
      ∑ t : Fin (K + p),
        hammingDist (fun j : Fin n ↦ y (interleaveIdxEquiv n (K + p) (t, j)))
          (trellisBranchOut (polyGenCoeffs p genP)
            (trellisStateAfter (paddedInput m) t.val) (paddedInput m t.val)) := by
  have hcode :
      m ᵥ* convGenMatrix K n p genP =
        interleave (fun j t ↦ trellisBranchOut (polyGenCoeffs p genP)
          (trellisStateAfter (paddedInput m) t.val) (paddedInput m t.val) j) := by
    rw [← interleave_deinterleave (m ᵥ* convGenMatrix K n p genP)]
    congr 1
    ext j t
    rw [deinterleave_apply]
    exact (trellisBranchOut_eq_vecMul_convGenMatrix m t j).symm
  conv_lhs => rw [← interleave_deinterleave y, hcode, hammingDist_interleave]
  simp only [hammingDist, deinterleave_apply]
  have hswap :
      ∀ (P : Fin n → Fin (K + p) → Prop) [∀ j t, Decidable (P j t)],
        ∑ j : Fin n, (Finset.univ.filter fun t : Fin (K + p) ↦ P j t).card =
        ∑ t : Fin (K + p), (Finset.univ.filter fun j : Fin n ↦ P j t).card := by
    intro P _
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  exact hswap (fun j t ↦ y (interleaveIdxEquiv n (K + p) (t, j)) ≠
    trellisBranchOut (polyGenCoeffs p genP)
      (trellisStateAfter (paddedInput m) t.val) (paddedInput m t.val) j)

/-! ## Computable Add-Compare-Select (ACS) Viterbi Decoder -/

/-- Compare two optional `(distance, prefixBits)` survivors, keeping the smaller distance. -/
@[expose]
def viterbiPickBetter (a b : Option (ℕ × List (ZMod 2))) : Option (ℕ × List (ZMod 2)) :=
  match a, b with
  | none, x => x
  | x, none => x
  | some (da, pa), some (db, pb) => if da ≤ db then some (da, pa) else some (db, pb)

private theorem viterbiPickBetter_fst_le_left {a b : Option (ℕ × List (ZMod 2))}
    {da : ℕ} {pa : List (ZMod 2)} (ha : a = some (da, pa)) :
    ∃ d p, viterbiPickBetter a b = some (d, p) ∧ d ≤ da := by
  subst ha
  cases b with
  | none => exact ⟨da, pa, rfl, le_rfl⟩
  | some bp =>
    rcases bp with ⟨db, pb⟩
    simp only [viterbiPickBetter]
    split_ifs with h
    · exact ⟨da, pa, rfl, le_rfl⟩
    · exact ⟨db, pb, rfl, Nat.le_of_not_le h⟩

private theorem viterbiPickBetter_fst_le_right {a b : Option (ℕ × List (ZMod 2))}
    {db : ℕ} {pb : List (ZMod 2)} (hb : b = some (db, pb)) :
    ∃ d p, viterbiPickBetter a b = some (d, p) ∧ d ≤ db := by
  subst hb
  cases a with
  | none => exact ⟨db, pb, rfl, le_rfl⟩
  | some ap =>
    rcases ap with ⟨da, pa⟩
    simp only [viterbiPickBetter]
    split_ifs with h
    · exact ⟨da, pa, rfl, h⟩
    · exact ⟨db, pb, rfl, le_rfl⟩

private theorem viterbiPickBetter_mem {a b : Option (ℕ × List (ZMod 2))} {x : ℕ × List (ZMod 2)}
    (h : viterbiPickBetter a b = some x) : a = some x ∨ b = some x := by
  cases a with
  | none => exact Or.inr h
  | some ap =>
    cases b with
    | none => exact Or.inl h
    | some bp =>
      simp only [viterbiPickBetter] at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h

/-- Fold `viterbiPickBetter` over a list of candidate survivors. -/
@[expose]
def viterbiFoldBest : List (Option (ℕ × List (ZMod 2))) → Option (ℕ × List (ZMod 2))
  | [] => none
  | x :: xs => viterbiPickBetter x (viterbiFoldBest xs)

private theorem viterbiFoldBest_mem {l : List (Option (ℕ × List (ZMod 2)))}
    {x : ℕ × List (ZMod 2)} (h : viterbiFoldBest l = some x) :
    some x ∈ l := by
  induction l with
  | nil => simp [viterbiFoldBest] at h
  | cons a xs ih =>
    simp only [viterbiFoldBest] at h
    rcases viterbiPickBetter_mem h with h1 | h2
    · exact List.mem_cons.mpr (Or.inl h1.symm)
    · exact List.mem_cons.mpr (Or.inr (ih h2))

private theorem viterbiFoldBest_le {l : List (Option (ℕ × List (ZMod 2)))}
    {d0 : ℕ} {p0 : List (ZMod 2)} (hmem : some (d0, p0) ∈ l) :
    ∃ d p, viterbiFoldBest l = some (d, p) ∧ d ≤ d0 := by
  induction l with
  | nil => simp at hmem
  | cons a xs ih =>
    simp only [viterbiFoldBest]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact viterbiPickBetter_fst_le_left rfl
    · rcases ih htail with ⟨d1, p1, h1, hle1⟩
      rcases viterbiPickBetter_fst_le_right h1 with ⟨d2, p2, h2, hle2⟩
      exact ⟨d2, p2, h2, hle2.trans hle1⟩

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

/-- Computable enumeration of all `2 ^ p` states of `TrellisState p`. -/
@[expose]
def allTrellisStates : (p : ℕ) → List (TrellisState p)
  | 0 => [fun i ↦ Fin.elim0 i]
  | p + 1 =>
    (allTrellisStates p).flatMap fun s ↦
      [Fin.cons (0 : ZMod 2) s, Fin.cons (1 : ZMod 2) s]

private theorem mem_allTrellisStates {p : ℕ} (s : TrellisState p) :
    s ∈ allTrellisStates p := by
  induction p with
  | zero =>
    simp only [allTrellisStates, List.mem_singleton]
    ext i
    exact Fin.elim0 i
  | succ p ih =>
    simp only [allTrellisStates, List.mem_flatMap]
    refine ⟨Fin.tail s, ih (Fin.tail s), ?_⟩
    rcases zmod2_eq_zero_or_one (s 0) with h0 | h0
    · apply List.mem_cons.mpr
      left
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [h0]
      · simp [Fin.tail]
    · apply List.mem_cons.mpr
      right
      apply List.mem_cons.mpr
      left
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [h0]
      · simp [Fin.tail]

/-- One Add-Compare-Select (ACS) step of the Viterbi dynamic program across all `2 ^ p` states. -/
@[expose]
def viterbiStep {n p : ℕ} (coeffs : Fin n → Fin (p + 1) → ZMod 2)
    (recordBit : Bool) (obs : Fin n → ZMod 2)
    (dp : TrellisState p → Option (ℕ × List (ZMod 2))) :
    TrellisState p → Option (ℕ × List (ZMod 2)) :=
  fun s' ↦
    let cands : List (Option (ℕ × List (ZMod 2))) :=
      (allTrellisStates p).flatMap fun s ↦
        let c0 : Option (ℕ × List (ZMod 2)) :=
          if trellisNextState s 0 = s' then
            match dp s with
            | none => none
            | some (d, bits) =>
              some (d + hammingDist obs (trellisBranchOut coeffs s 0),
                if recordBit then bits ++ [0] else bits)
          else none
        let c1 : Option (ℕ × List (ZMod 2)) :=
          if recordBit && decide (trellisNextState s 1 = s') then
            match dp s with
            | none => none
            | some (d, bits) =>
              some (d + hammingDist obs (trellisBranchOut coeffs s 1), bits ++ [1])
          else none
        [c0, c1]
    viterbiFoldBest cands

/-- Initial Viterbi DP table at time `t = 0`: distance `0` at the all-zero state and unreachable
elsewhere. -/
@[expose]
def viterbiInit (p : ℕ) : TrellisState p → Option (ℕ × List (ZMod 2)) :=
  fun s ↦ if s = 0 then some (0, []) else none

/-- Run the Viterbi DP for `t` segments (`0 ≤ t ≤ K + p`) on received vector `y`. -/
@[expose]
def viterbiDP {K n p : ℕ} (coeffs : Fin n → Fin (p + 1) → ZMod 2)
    (y : Fin (n * (K + p)) → ZMod 2) :
    (t : ℕ) → t ≤ K + p → TrellisState p → Option (ℕ × List (ZMod 2))
  | 0, _ => viterbiInit p
  | t + 1, ht =>
    let obs : Fin n → ZMod 2 := fun j ↦
      y (interleaveIdxEquiv n (K + p) (⟨t, Nat.lt_of_succ_le ht⟩, j))
    viterbiStep coeffs (decide (t < K)) obs (viterbiDP coeffs y t (Nat.le_of_succ_le ht))

/-- Convert a list of bits to a length-`K` vector (padding with `0` if shorter). -/
@[expose]
def listToVec (K : ℕ) (bits : List (ZMod 2)) : Fin K → ZMod 2 :=
  fun i ↦ bits.getD i.val 0

/-- Computable Viterbi decoder returning `(minDistance, decodedMessage)` at the terminated zero
state (Section 4 Step 5). -/
@[expose]
def viterbiDecode {K n p : ℕ} (coeffs : Fin n → Fin (p + 1) → ZMod 2)
    (y : Fin (n * (K + p)) → ZMod 2) : ℕ × (Fin K → ZMod 2) :=
  match viterbiDP coeffs y (K + p) le_rfl 0 with
  | none => (0, 0)
  | some (d, bits) => (d, listToVec K bits)

private def prefixInput (bits : List (ZMod 2)) (i : ℕ) : ZMod 2 :=
  bits.getD i 0

private theorem prefixInput_append_of_lt {bits : List (ZMod 2)} {b : ZMod 2} {i : ℕ}
    (hi : i < bits.length) :
    prefixInput (bits ++ [b]) i = prefixInput bits i := by
  simp [prefixInput, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem prefixInput_append_length (bits : List (ZMod 2)) (b : ZMod 2) :
    prefixInput (bits ++ [b]) bits.length = b := by
  simp [prefixInput, List.getD_eq_getElem?_getD]

private theorem trellisStateAfter_congr {p : ℕ} {f g : ℕ → ZMod 2} {t : ℕ}
    (h : ∀ i < t, f i = g i) :
    trellisStateAfter (p := p) f t = trellisStateAfter g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [trellisStateAfter_succ]
    rw [ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self t)]

private theorem viterbiDP_sound {K n p : ℕ} (coeffs : Fin n → Fin (p + 1) → ZMod 2)
    (y : Fin (n * (K + p)) → ZMod 2) :
    ∀ (t : ℕ) (ht : t ≤ K + p) (s : TrellisState p) (d : ℕ) (bits : List (ZMod 2)),
      viterbiDP coeffs y t ht s = some (d, bits) →
      bits.length = min t K ∧
      trellisStateAfter (p := p) (prefixInput bits) t = s ∧
      d = ∑ k : Fin t,
        hammingDist
          (fun j : Fin n ↦ y (interleaveIdxEquiv n (K + p) (⟨k.val, by omega⟩, j)))
          (trellisBranchOut coeffs (trellisStateAfter (prefixInput bits) k.val)
            (prefixInput bits k.val)) := by
  intro t
  induction t with
  | zero =>
    intro ht s d bits hdp
    simp only [viterbiDP, viterbiInit] at hdp
    split_ifs at hdp with hs
    · cases hdp
      subst hs
      simp
  | succ t ih =>
    intro ht s' d bits hdp
    simp only [viterbiDP, viterbiStep] at hdp
    have hmem := viterbiFoldBest_mem hdp
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨s, _, hs_mem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
    rcases hs_mem with hc0 | hc1
    · by_cases hnext : trellisNextState s 0 = s'
      · simp only [hnext, ↓reduceIte] at hc0
        cases hprev : viterbiDP coeffs y t (Nat.le_of_succ_le ht) s with
        | none => simp [hprev] at hc0
        | some val =>
          rcases val with ⟨d0, bits0⟩
          simp only [hprev, Option.some.injEq, Prod.mk.injEq] at hc0
          rcases hc0 with ⟨hd, hbits⟩
          rcases ih (Nat.le_of_succ_le ht) s d0 bits0 hprev with ⟨hlen, hst, hd0⟩
          by_cases htK : t < K
          · have hbits' : bits = bits0 ++ [0] := by simpa [htK] using hbits
            subst hbits'
            have hlen0 : bits0.length = t := by omega
            have hagree : ∀ i < t, prefixInput (bits0 ++ [0]) i = prefixInput bits0 i :=
              fun i hi ↦ prefixInput_append_of_lt (by omega)
            have hst_prev : trellisStateAfter (p := p) (prefixInput (bits0 ++ [0])) t = s := by
              rw [trellisStateAfter_congr hagree, hst]
            have hbit_t : prefixInput (bits0 ++ [0]) t = 0 := by
              simpa [hlen0] using prefixInput_append_length bits0 0
            refine ⟨by simp [hlen0]; omega, ?_, ?_⟩
            · rw [trellisStateAfter_succ, hst_prev, hbit_t, hnext]
            · rw [hd, hd0, Fin.sum_univ_castSucc]
              congr 1
              · refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hst_k : trellisStateAfter (p := p) (prefixInput (bits0 ++ [0])) k.val =
                    trellisStateAfter (prefixInput bits0) k.val :=
                  trellisStateAfter_congr fun i hi ↦ hagree i (Nat.lt_trans hi k.isLt)
                simp only [Fin.val_castSucc, hst_k, hagree k.val k.isLt]
              · simp [hst_prev, hbit_t]
          · have hbits' : bits = bits0 := by simpa [htK] using hbits
            subst hbits'
            have hlen0 : bits.length = K := by omega
            have hbit_t : prefixInput bits t = 0 := by
              simp [prefixInput, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (show bits.length ≤ t by omega)]
            refine ⟨by omega, ?_, ?_⟩
            · rw [trellisStateAfter_succ, hst, hbit_t, hnext]
            · rw [hd, hd0, Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last, hst, hbit_t]
      · simp [hnext] at hc0
    · by_cases hcond : (decide (t < K) && decide (trellisNextState s 1 = s')) = true
      · simp only [hcond, ↓reduceIte] at hc1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨htK, hnext⟩
        cases hprev : viterbiDP coeffs y t (Nat.le_of_succ_le ht) s with
        | none => simp [hprev] at hc1
        | some val =>
          rcases val with ⟨d0, bits0⟩
          simp only [hprev, Option.some.injEq, Prod.mk.injEq] at hc1
          rcases hc1 with ⟨hd, hbits⟩
          subst hbits
          rcases ih (Nat.le_of_succ_le ht) s d0 bits0 hprev with ⟨hlen, hst, hd0⟩
          have hlen0 : bits0.length = t := by omega
          have hagree : ∀ i < t, prefixInput (bits0 ++ [1]) i = prefixInput bits0 i :=
            fun i hi ↦ prefixInput_append_of_lt (by omega)
          have hst_prev : trellisStateAfter (p := p) (prefixInput (bits0 ++ [1])) t = s := by
            rw [trellisStateAfter_congr hagree, hst]
          have hbit_t : prefixInput (bits0 ++ [1]) t = 1 := by
            simpa [hlen0] using prefixInput_append_length bits0 1
          refine ⟨by simp [hlen0]; omega, ?_, ?_⟩
          · rw [trellisStateAfter_succ, hst_prev, hbit_t, hnext]
          · rw [hd, hd0, Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hst_k : trellisStateAfter (p := p) (prefixInput (bits0 ++ [1])) k.val =
                  trellisStateAfter (prefixInput bits0) k.val :=
                trellisStateAfter_congr fun i hi ↦ hagree i (Nat.lt_trans hi k.isLt)
              simp only [Fin.val_castSucc, hst_k, hagree k.val k.isLt]
            · simp [hst_prev, hbit_t]
      · simp [hcond] at hc1

private theorem viterbiDP_le_any {K n p : ℕ} (coeffs : Fin n → Fin (p + 1) → ZMod 2)
    (y : Fin (n * (K + p)) → ZMod 2) (m : Fin K → ZMod 2) :
    ∀ (t : ℕ) (ht : t ≤ K + p),
      ∃ d bits,
        viterbiDP coeffs y t ht (trellisStateAfter (paddedInput m) t) = some (d, bits) ∧
        d ≤ ∑ k : Fin t,
          hammingDist
            (fun j : Fin n ↦ y (interleaveIdxEquiv n (K + p) (⟨k.val, by omega⟩, j)))
            (trellisBranchOut coeffs (trellisStateAfter (paddedInput m) k.val)
              (paddedInput m k.val)) := by
  intro t
  induction t with
  | zero =>
    intro ht
    exact ⟨0, [], by simp [viterbiDP, viterbiInit], le_rfl⟩
  | succ t ih =>
    intro ht
    rcases ih (Nat.le_of_succ_le ht) with ⟨d0, bits0, hprev, hle0⟩
    set s := trellisStateAfter (p := p) (paddedInput m) t
    set b := paddedInput m t
    set s' := trellisNextState s b
    set obs : Fin n → ZMod 2 := fun j ↦
      y (interleaveIdxEquiv n (K + p) (⟨t, Nat.lt_of_succ_le ht⟩, j))
    have hcand : ∃ bits1,
        some (d0 + hammingDist obs (trellisBranchOut coeffs s b), bits1) ∈
          (allTrellisStates p).flatMap fun st ↦
            [ if trellisNextState st 0 = s' then
                match viterbiDP coeffs y t (Nat.le_of_succ_le ht) st with
                | none => none
                | some (d, bits) =>
                  some (d + hammingDist obs (trellisBranchOut coeffs st 0),
                    if decide (t < K) then bits ++ [0] else bits)
              else none,
              if decide (t < K) && decide (trellisNextState st 1 = s') then
                match viterbiDP coeffs y t (Nat.le_of_succ_le ht) st with
                | none => none
                | some (d, bits) =>
                  some (d + hammingDist obs (trellisBranchOut coeffs st 1), bits ++ [1])
              else none ] := by
      rcases zmod2_eq_zero_or_one b with hb0 | hb1
      · refine ⟨if decide (t < K) then bits0 ++ [0] else bits0, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨s, mem_allTrellisStates s, ?_⟩
        apply List.mem_cons.mpr
        left
        simp [s', hb0, hprev]
      · have htK : t < K := by
          by_contra hge
          have h0 : b = 0 := paddedInput_of_ge m (Nat.le_of_not_lt hge)
          rw [h0] at hb1
          exact absurd hb1 (by decide)
        refine ⟨bits0 ++ [1], ?_⟩
        rw [List.mem_flatMap]
        refine ⟨s, mem_allTrellisStates s, ?_⟩
        apply List.mem_cons.mpr
        right
        apply List.mem_cons.mpr
        left
        simp [s', hb1, htK, hprev]
    rcases hcand with ⟨bits1, hmem⟩
    rcases viterbiFoldBest_le hmem with ⟨d, bits, hfold, hle⟩
    refine ⟨d, bits, ?_, ?_⟩
    · simpa [viterbiDP, viterbiStep, trellisStateAfter_succ, s, b, s', obs] using hfold
    · rw [Fin.sum_univ_castSucc]
      exact hle.trans (Nat.add_le_add_right hle0 _)

/-- **Viterbi Optimality Theorem** (Section 4 Step 5; Section 6, line 413):
for any rate-`1/n` memory-`p` convolutional code `genP` and any received vector
`y : Fin (n * (K + p)) → ZMod 2`, the computable ACS decoder `viterbiDecode` outputs `(d, u)`
such that:
1. `hammingDist y (u ᵥ* G_P) = d`,
2. `d` equals the exact minimum Hamming distance `TauCeti.hammingDistInf y G_P.generatedBy`, and
3. the residual error `y - u ᵥ* G_P` is a coset leader (`TauCeti.LinearCode.IsCosetLeader`). -/
theorem viterbiDecode_optimal {K n p : ℕ} (genP : Fin n → Polynomial (ZMod 2))
    (y : Fin (n * (K + p)) → ZMod 2) :
    let res := viterbiDecode (polyGenCoeffs p genP) y
    hammingDist y (res.2 ᵥ* convGenMatrix K n p genP) = res.1 ∧
    res.1 = TauCeti.hammingDistInf y ((convGenMatrix K n p genP).generatedBy : Set _) ∧
    TauCeti.LinearCode.IsCosetLeader (convGenMatrix K n p genP).generatedBy
      (y - res.2 ᵥ* convGenMatrix K n p genP) := by
  set coeffs := polyGenCoeffs p genP
  set G := convGenMatrix K n p genP
  rcases viterbiDP_le_any coeffs y (0 : Fin K → ZMod 2) (K + p) le_rfl with
    ⟨d, bits, hdp0, _⟩
  rw [trellisStateAfter_paddedInput_end] at hdp0
  rcases viterbiDP_sound coeffs y (K + p) le_rfl 0 d bits hdp0 with ⟨hlen, _, hd_sum⟩
  have hlenK : bits.length = K := by omega
  have hpad : ∀ i, paddedInput (listToVec K bits) i = prefixInput bits i := by
    intro i
    by_cases hi : i < K
    · simp [paddedInput_of_lt _ hi, listToVec, prefixInput]
    · rw [paddedInput_of_ge _ (Nat.le_of_not_lt hi)]
      simp [prefixInput, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show bits.length ≤ i by omega)]
  have hdist_eq : hammingDist y (listToVec K bits ᵥ* G) = d := by
    rw [hammingDist_vecMul_convGenMatrix_eq_sum_trellis, hd_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hst : trellisStateAfter (p := p) (paddedInput (listToVec K bits)) k.val =
        trellisStateAfter (prefixInput bits) k.val :=
      trellisStateAfter_congr fun i _ ↦ hpad i
    rw [hst, hpad k.val]
  have hmin : ∀ m : Fin K → ZMod 2, d ≤ hammingDist y (m ᵥ* G) := by
    intro m
    rcases viterbiDP_le_any coeffs y m (K + p) le_rfl with ⟨d', bits', hdp', hle'⟩
    rw [trellisStateAfter_paddedInput_end, hdp0] at hdp'
    cases hdp'
    rw [hammingDist_vecMul_convGenMatrix_eq_sum_trellis]
    exact hle'
  have hinf : d = TauCeti.hammingDistInf y (G.generatedBy : Set _) := by
    apply le_antisymm
    · have hne : (G.generatedBy : Set (Fin (n * (K + p)) → ZMod 2)).Nonempty :=
        ⟨0, SetLike.mem_coe.mpr (Submodule.zero_mem _)⟩
      rcases TauCeti.exists_mem_hammingDist_eq_hammingDistInf y hne with ⟨c, hc, hdistc⟩
      rw [SetLike.mem_coe, Matrix.mem_generatedBy_iff] at hc
      rcases hc with ⟨m, rfl⟩
      rw [← hdistc]
      exact hmin m
    · rw [← hdist_eq]
      exact TauCeti.hammingDistInf_le (Matrix.mem_generatedBy_iff.mpr ⟨listToVec K bits, rfl⟩)
  have hcoset : TauCeti.LinearCode.IsCosetLeader G.generatedBy (y - listToVec K bits ᵥ* G) := by
    rw [TauCeti.LinearCode.isCosetLeader_iff]
    intro c hc
    rw [Matrix.mem_generatedBy_iff] at hc
    rcases hc with ⟨m, rfl⟩
    have h1 : hammingNorm (y - listToVec K bits ᵥ* G) = d := by
      have : hammingDist y (listToVec K bits ᵥ* G) = hammingNorm (y - listToVec K bits ᵥ* G) := by
        rw [hammingDist_eq_hammingNorm]
        congr 1
        ext i
        simp only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
        rw [zmod2_neg_eq (y i), zmod2_neg_eq ((listToVec K bits ᵥ* G) i)]
      rw [← this, hdist_eq]
    have h2 : hammingNorm (y - listToVec K bits ᵥ* G + m ᵥ* G) =
        hammingDist y ((listToVec K bits - m) ᵥ* G) := by
      rw [hammingDist_eq_hammingNorm, Matrix.sub_vecMul]
      congr 1
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
      rw [zmod2_neg_eq (y i), zmod2_neg_eq ((listToVec K bits ᵥ* G) i),
        zmod2_neg_eq ((m ᵥ* G) i), add_assoc]
    rw [h1, h2]
    exact hmin (listToVec K bits - m)
  simp only [viterbiDecode, coeffs, hdp0]
  exact ⟨hdist_eq, hinf, hcoset⟩

/-! ## CRC Soundness and Recovery (Section 3 Step 2, Section 4 Step 6) -/

private theorem poly_mod_eq_modByMonic (a : Polynomial (ZMod 2)) {q : Polynomial (ZMod 2)}
    (hq : q ≠ 0) : a % q = a %ₘ q := by
  have hm := monic_of_ne_zero_zmod2 hq
  rw [Polynomial.mod_def, hm.leadingCoeff, inv_one, map_one, mul_one]

private theorem poly_mod_mod (a q : Polynomial (ZMod 2)) : (a % q) % q = a % q := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hm := monic_of_ne_zero_zmod2 hq
    rw [poly_mod_eq_modByMonic _ hq, poly_mod_eq_modByMonic _ hq]
    exact Polynomial.modByMonic_eq_self_iff hm |>.mpr (Polynomial.degree_modByMonic_lt a hm)

private theorem poly_add_mod (a b q : Polynomial (ZMod 2)) :
    (a + b) % q = (a % q + b % q) % q := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hm := monic_of_ne_zero_zmod2 hq
    rw [poly_mod_eq_modByMonic _ hq, poly_mod_eq_modByMonic _ hq,
      poly_mod_eq_modByMonic _ hq, poly_mod_eq_modByMonic _ hq]
    rw [Polynomial.add_modByMonic, Polynomial.add_modByMonic,
      Polynomial.modByMonic_eq_self_iff hm |>.mpr (Polynomial.degree_modByMonic_lt a hm),
      Polynomial.modByMonic_eq_self_iff hm |>.mpr (Polynomial.degree_modByMonic_lt b hm)]

/-- Over `ZMod 2`, `crcAppendPoly r rPoly mPoly` is divisible by `rPoly`. -/
theorem crcAppendPoly_mod_eq_zero (r : ℕ) (rPoly mPoly : Polynomial (ZMod 2)) :
    crcAppendPoly r rPoly mPoly % rPoly = 0 := by
  rw [crcAppendPoly_eq, poly_add_mod, poly_mod_mod]
  have hadd : (X ^ r * mPoly) % rPoly + (X ^ r * mPoly) % rPoly = 0 := by
    ext k
    rw [coeff_add, coeff_zero, zmod2_add_self]
  rw [hadd, EuclideanDomain.zero_mod]

/-- Degree bound for `crcAppendPoly`: if `deg(rPoly) = r` (`rPoly ≠ 0`), `r ≤ K`, and
`mPoly.coeff k = 0` for `k ≥ K - r`, then `(crcAppendPoly r rPoly mPoly).coeff k = 0` for
`k ≥ K`. -/
theorem coeff_crcAppendPoly_eq_zero_of_ge {K r : ℕ} {rPoly mPoly : Polynomial (ZMod 2)}
    (hr_ne : rPoly ≠ 0) (hr_deg : rPoly.natDegree = r)
    (hm : ∀ k, K - r ≤ k → mPoly.coeff k = 0)
    (hK : r ≤ K) {k : ℕ} (hk : K ≤ k) :
    (crcAppendPoly r rPoly mPoly).coeff k = 0 := by
  rw [crcAppendPoly_eq, coeff_add, coeff_X_pow_mul']
  have hshift : (if r ≤ k then mPoly.coeff (k - r) else 0) = 0 := by
    split_ifs with h
    · exact hm (k - r) (by omega)
    · rfl
  have hrem : ((X ^ r * mPoly) % rPoly).coeff k = 0 := by
    by_cases hrem0 : (X ^ r * mPoly) % rPoly = 0
    · simp [hrem0]
    · apply coeff_eq_zero_of_natDegree_lt
      have hlt : ((X ^ r * mPoly) % rPoly).natDegree < rPoly.natDegree :=
        natDegree_mod_lt _ (by
          intro hdeg0
          have hconst : rPoly = 1 :=
            eq_one_of_monic_natDegree_zero (monic_of_ne_zero_zmod2 hr_ne) hdeg0
          rw [hconst, EuclideanDomain.mod_one] at hrem0
          exact hrem0 rfl)
      omega
  rw [hshift, hrem, add_zero]

/-- **CRC Divisibility Theorem** (Section 3 Step 2 & Section 4 Step 6, Equation (31)):
every CRC-encoded message `crcEncodeVec rPoly m` passes `crcCheck rPoly`. -/
theorem crcCheck_crcEncodeVec {K r : ℕ} {rPoly : Polynomial (ZMod 2)}
    (hr_ne : rPoly ≠ 0) (hr_deg : rPoly.natDegree = r) (hK : r ≤ K)
    (m : Fin (K - r) → ZMod 2) :
    crcCheck rPoly (crcEncodeVec rPoly m) := by
  rw [crcCheck_iff, crcEncodeVec_eq]
  have hzero : ∀ k, K ≤ k → (crcAppendPoly r rPoly (vecToPoly m)).coeff k = 0 :=
    fun k hk ↦ coeff_crcAppendPoly_eq_zero_of_ge hr_ne hr_deg
      (fun j hj ↦ coeff_vecToPoly_of_ge m hj) hK hk
  rw [vecToPoly_polyToVec hzero]
  exact crcAppendPoly_mod_eq_zero r rPoly (vecToPoly m)

/-- **CRC Exact Plaintext Recovery Theorem** (Section 4 Step 6): discarding the `r` low-order CRC
bits from `crcEncodeVec rPoly m` recovers `m` identically. -/
theorem crcStripVec_crcEncodeVec {K r : ℕ} {rPoly : Polynomial (ZMod 2)}
    (hr_ne : rPoly ≠ 0) (hr_deg : rPoly.natDegree = r)
    (m : Fin (K - r) → ZMod 2) :
    crcStripVec (crcEncodeVec rPoly m) = m := by
  ext i
  rw [crcStripVec_apply, crcEncodeVec_eq, polyToVec_apply, crcAppendPoly_eq, coeff_add,
    coeff_X_pow_mul']
  have hge : r ≤ i.val + r := Nat.le_add_left r i.val
  have hrem : ((X ^ r * vecToPoly m) % rPoly).coeff (i.val + r) = 0 := by
    by_cases hrem0 : (X ^ r * vecToPoly m) % rPoly = 0
    · simp [hrem0]
    · apply coeff_eq_zero_of_natDegree_lt
      have hlt : ((X ^ r * vecToPoly m) % rPoly).natDegree < rPoly.natDegree :=
        natDegree_mod_lt _ (by
          intro hdeg0
          have hconst : rPoly = 1 :=
            eq_one_of_monic_natDegree_zero (monic_of_ne_zero_zmod2 hr_ne) hdeg0
          rw [hconst, EuclideanDomain.mod_one] at hrem0
          exact hrem0 rfl)
      omega
  simp [hge, hrem, coeff_vecToPoly_of_lt m i.isLt]

/-- **CRC Error-Detection Theorem** (Section 2, line 154; Section 3, line 205):
an additive decoding error `δ` on a valid CRC word `m_r` escapes CRC detection if and only if
`rPoly ∣ vecToPoly δ`. -/
theorem crcCheck_add_iff {K : ℕ} {rPoly : Polynomial (ZMod 2)} {m_r : Fin K → ZMod 2}
    (hm : crcCheck rPoly m_r) (δ : Fin K → ZMod 2) :
    crcCheck rPoly (m_r + δ) ↔ rPoly ∣ vecToPoly δ := by
  rw [crcCheck_iff] at hm ⊢
  rw [vecToPoly_add, poly_add_mod, hm, zero_add, poly_mod_mod, EuclideanDomain.mod_eq_zero]

/-- Any nonzero error `δ` whose polynomial degree is strictly below `rPoly.natDegree` is
guaranteed to be detected by the CRC check. -/
theorem not_crcCheck_add_of_natDegree_lt {K : ℕ} {rPoly : Polynomial (ZMod 2)}
    {m_r δ : Fin K → ZMod 2} (hm : crcCheck rPoly m_r) (hδ : δ ≠ 0)
    (hdeg : (vecToPoly δ).natDegree < rPoly.natDegree) :
    ¬ crcCheck rPoly (m_r + δ) := by
  rw [crcCheck_add_iff hm]
  intro hdvd
  have hne : vecToPoly δ ≠ 0 := by
    intro h0
    exact hδ (vecToPoly_injective K (by simpa using h0))
  have hle : rPoly.natDegree ≤ (vecToPoly δ).natDegree := natDegree_le_of_dvd hdvd hne
  omega

/-! ## Section 4 Decryption Steps 1–6 (Equations (18)–(31)) -/

/-- Right-inverse identity `R * R^T = 1` for the permutation matrix `R` (Section 4 Step 1,
line 219). -/
theorem MCCPrivateKey.permMatrix_mul_transpose {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    sk.permMatrix * sk.permMatrixᵀ = 1 := by
  rw [MCCPrivateKey.permMatrix_eq, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

/-- Left-inverse identity `R^T * R = 1` for the permutation matrix `R`. -/
theorem MCCPrivateKey.transpose_mul_permMatrix {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    sk.permMatrixᵀ * sk.permMatrix = 1 := by
  rw [MCCPrivateKey.permMatrix_eq, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

/-- Equation (19): `e R^T = c_e R^T - c R^T`. -/
theorem invPermute_error_eq_sub {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (e : ℝ) (rPoly : Polynomial (ZMod 2))
    (m_r : Fin K → ZMod 2) (err : Fin (n * (K + (p + q))) → ZMod 2) :
    err ᵥ* sk.permMatrixᵀ =
      invPermute sk (encryptCiphertext (sk.toPublicKey e rPoly) m_r err) -
        invPermute sk (encryptCodeword (sk.toPublicKey e rPoly) m_r) := by
  rw [invPermute_eq, invPermute_eq, encryptCiphertext_eq, Matrix.add_vecMul, add_sub_cancel_left]

/-- Equation (20): applying `R^T` preserves the Hamming weight of the error vector:
`wt(e R^T) = wt(e)`. -/
theorem hammingNorm_invPermute_error {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (err : Fin (n * (K + (p + q))) → ZMod 2) :
    hammingNorm (err ᵥ* sk.permMatrixᵀ) = hammingNorm err := by
  rw [MCCPrivateKey.permMatrix_eq, Matrix.transpose_permMatrix, Matrix.vecMul_permMatrix]
  classical
  simp only [hammingNorm, Function.comp_apply]
  refine Finset.card_bij (fun i _ ↦ (sk.perm⁻¹).symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro a _ b _ hab
    exact (sk.perm⁻¹).symm.injective hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨sk.perm⁻¹ j, ?_, Equiv.symm_apply_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact hj

/-- Exact Step 1–2 algebraic decomposition of the inverse-permuted ciphertext `c_tilde = c_e R^T`:
`c_tilde = (m_r S) G_PQ + (m_r S) G_tilde + e R^T`, with `(m_r S) G_tilde ∈ LS(L)`. -/
theorem invPermute_encryptCiphertext {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (e : ℝ) (rPoly : Polynomial (ZMod 2))
    (m_r : Fin K → ZMod 2) (err : Fin (n * (K + (p + q))) → ZMod 2) :
    invPermute sk (encryptCiphertext (sk.toPublicKey e rPoly) m_r err) =
      (m_r ᵥ* sk.S) ᵥ* sk.highMemGenMatrix + (m_r ᵥ* sk.S) ᵥ* sk.mask +
        err ᵥ* sk.permMatrixᵀ := by
  rw [invPermute_eq, encryptCiphertext_eq, encryptCodeword_eq, MCCPrivateKey.toPublicKey_genMatrix,
    MCCPrivateKey.publicGenMatrix_eq, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc,
    sk.permMatrix_mul_transpose, Matrix.mul_one, ← Matrix.vecMul_vecMul, Matrix.vecMul_add]

/-- Equation (21) (noiseless specialization `e = 0`): `c_tilde = m_r S G_PQ + l` for some
`l ∈ LS(L)`. -/
theorem invPermute_encryptCodeword_eq_add_mask {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (e : ℝ) (rPoly : Polynomial (ZMod 2)) (m_r : Fin K → ZMod 2) :
    ∃ l ∈ maskSpan sk.maskSet,
      invPermute sk (encryptCodeword (sk.toPublicKey e rPoly) m_r) =
        (m_r ᵥ* sk.S) ᵥ* sk.highMemGenMatrix + l := by
  refine ⟨(m_r ᵥ* sk.S) ᵥ* sk.mask, vecMul_mask_mem_maskSpan sk (m_r ᵥ* sk.S), ?_⟩
  have h := invPermute_encryptCiphertext sk e rPoly m_r 0
  simpa [encryptCiphertext_eq] using h

/-- Equation (22): the true unmasked vector `(m_r S) G_PQ + e R^T` always belongs to the
recipient's candidate set `unmaskCandidates sk c_tilde`. -/
theorem true_unmasked_mem_unmaskCandidates {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (e : ℝ) (rPoly : Polynomial (ZMod 2))
    (m_r : Fin K → ZMod 2) (err : Fin (n * (K + (p + q))) → ZMod 2) :
    (m_r ᵥ* sk.S) ᵥ* sk.highMemGenMatrix + err ᵥ* sk.permMatrixᵀ ∈
      unmaskCandidates sk (invPermute sk (encryptCiphertext (sk.toPublicKey e rPoly) m_r err)) := by
  rw [mem_unmaskCandidates_iff]
  refine ⟨(m_r ᵥ* sk.S) ᵥ* sk.mask, vecMul_mask_mem_maskSpan sk (m_r ᵥ* sk.S), ?_⟩
  rw [invPermute_encryptCiphertext]
  abel

/-- Size bound on the mask span (Section 4 Step 2, line 240):
if `L` has `l` vectors, then `|LS(L)| ≤ 2 ^ l`. -/
theorem card_maskSpan_le {N : ℕ} (L : Finset (Fin N → ZMod 2)) :
    Nat.card (maskSpan L) ≤ 2 ^ L.card := by
  classical
  have hfin : Module.finrank (ZMod 2) (maskSpan L) ≤ L.card := by
    rw [maskSpan_eq_span]
    have h1 := finrank_span_le_card (R := ZMod 2) (L : Set (Fin N → ZMod 2))
    simpa [Fintype.card_coe] using h1
  have hcard : Nat.card (maskSpan L) = 2 ^ Module.finrank (ZMod 2) (maskSpan L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [hcard]
  exact Nat.pow_le_pow_right (by norm_num) hfin

/-- Key Euclidean division linearity lemma over `Polynomial (ZMod 2)`:
for any `a, q, e` with `q ≠ 0`, `(a * q + e) / q = a + e / q` and `(a * q + e) % q = e % q`. -/
theorem poly_mul_add_div_eq {a q e : Polynomial (ZMod 2)} (hq : q ≠ 0) :
    (a * q + e) / q = a + e / q ∧ (a * q + e) % q = e % q := by
  have hmod : (a * q + e) % q = e % q := by
    have hmul : (a * q) % q = 0 := EuclideanDomain.mod_eq_zero.mpr (dvd_mul_left q a)
    rw [poly_add_mod, hmul, zero_add, poly_mod_mod]
  have hdiv : (a * q + e) / q = a + e / q := by
    have h1 : q * ((a * q + e) / q) + (a * q + e) % q = a * q + e :=
      EuclideanDomain.div_add_mod (a * q + e) q
    have h2 : q * (a + e / q) + e % q = a * q + e := by
      rw [mul_add, mul_comm q a, add_assoc, EuclideanDomain.div_add_mod e q]
    rw [hmod] at h1
    have h3 : q * ((a * q + e) / q) = q * (a + e / q) := add_right_cancel (h1.trans h2.symm)
    exact mul_left_cancel₀ hq h3
  exact ⟨hdiv, hmod⟩

/-- **Exact Quotient-Noise Decomposition Theorem (Polynomial Level, Equations (24)–(26))**:
for the true unmasked vector `u* = (m_r S) G_PQ + e R^T`, channel-`j` polynomial division by
`q_j(x) ≠ 0` yields `((m_r S)(x) * p_j(x)) + (e_tilde_j(x) / q_j(x))`. -/
theorem quotientPoly_true_unmasked {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (m_r : Fin K → ZMod 2) (err : Fin (n * (K + (p + q))) → ZMod 2)
    (j : Fin n) (hq : sk.genQ j ≠ 0) :
    quotientPoly sk ((m_r ᵥ* sk.S) ᵥ* sk.highMemGenMatrix + err ᵥ* sk.permMatrixᵀ) j =
      vecToPoly (m_r ᵥ* sk.S) * sk.genP j +
        vecToPoly (deinterleave (err ᵥ* sk.permMatrixᵀ) j) / sk.genQ j := by
  rw [quotientPoly_eq, deinterleave_add, vecToPoly_add, MCCPrivateKey.highMemGenMatrix_eq]
  rw [deinterleave_vecMul_convGenMatrix (natDegree_highMemPolyGen_le sk.hgenP_deg sk.hgenQ_deg)]
  rw [highMemPolyGen_apply]
  have hzero : ∀ k, K + (p + q) ≤ k →
      (vecToPoly (m_r ᵥ* sk.S) * (sk.genP j * sk.genQ j)).coeff k = 0 := by
    intro k hk
    by_cases hprod : vecToPoly (m_r ᵥ* sk.S) * (sk.genP j * sk.genQ j) = 0
    · simp [hprod]
    · have hKpos : 0 < K := by
        by_contra hK0
        have hKeq : K = 0 := Nat.eq_zero_of_not_pos hK0
        subst hKeq
        have hv : m_r ᵥ* sk.S = 0 := Subsingleton.elim _ _
        rw [hv, vecToPoly_zero, zero_mul] at hprod
        exact hprod rfl
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : (vecToPoly (m_r ᵥ* sk.S)).natDegree < K := natDegree_vecToPoly_lt hKpos _
      have h2 : (sk.genP j * sk.genQ j).natDegree ≤ p + q := by
        rw [← highMemPolyGen_apply]
        exact natDegree_highMemPolyGen_le sk.hgenP_deg sk.hgenQ_deg j
      exact lt_of_le_of_lt natDegree_mul_le (by omega)
  rw [vecToPoly_polyToVec hzero, ← mul_assoc]
  exact (poly_mul_add_div_eq hq).1

/-- Post-division quotient error vector `e_quot` of length `n(K + p)` obtained from `e R^T` by
dividing each deinterleaved channel by `q_j(x)` and re-interleaving. -/
noncomputable def postDivErrorVec {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (err : Fin (n * (K + (p + q))) → ZMod 2) : Fin (n * (K + p)) → ZMod 2 :=
  interleave fun j ↦
    polyToVec (K + p) (vecToPoly (deinterleave (err ᵥ* sk.permMatrixᵀ) j) / sk.genQ j)

/-- Channel-`j` deinterleaved slice of `postDivErrorVec sk err`. -/
@[simp]
theorem deinterleave_postDivErrorVec {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (err : Fin (n * (K + (p + q))) → ZMod 2) (j : Fin n) :
    deinterleave (postDivErrorVec sk err) j =
      polyToVec (K + p) (vecToPoly (deinterleave (err ᵥ* sk.permMatrixᵀ) j) / sk.genQ j) := by
  rw [postDivErrorVec, deinterleave_interleave]

/-- Hamming weight of `postDivErrorVec sk err` equals the sum of channel quotient weights. -/
theorem hammingNorm_postDivErrorVec {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (err : Fin (n * (K + (p + q))) → ZMod 2) :
    hammingNorm (postDivErrorVec sk err) =
      ∑ j : Fin n, hammingNorm (polyToVec (K + p)
        (vecToPoly (deinterleave (err ᵥ* sk.permMatrixᵀ) j) / sk.genQ j)) := by
  rw [postDivErrorVec, hammingNorm_interleave]

/-- **Exact Quotient-Noise Decomposition Theorem (Vector Level, Equations (24)–(28))**:
for the true unmasked vector `u*`, re-interleaving the length-`(K + p)` quotients yields
`d* = (m_r S) G_P + e_quot`. -/
theorem interleavedQuotient_true_unmasked {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (m_r : Fin K → ZMod 2) (err : Fin (n * (K + (p + q))) → ZMod 2)
    (hq_ne : ∀ j, sk.genQ j ≠ 0) :
    interleavedQuotient sk ((m_r ᵥ* sk.S) ᵥ* sk.highMemGenMatrix + err ᵥ* sk.permMatrixᵀ) =
      (m_r ᵥ* sk.S) ᵥ* sk.baseGenMatrix + postDivErrorVec sk err := by
  rw [interleavedQuotient_eq, postDivErrorVec, MCCPrivateKey.baseGenMatrix_eq,
    vecMul_convGenMatrix_eq_interleave sk.hgenP_deg, ← interleave_add]
  congr 1
  ext j b
  simp only [Pi.add_apply, quotientPoly_true_unmasked sk m_r err j (hq_ne j), polyToVec_add]

/-- When `err = 0`, the post-division error vector vanishes identically. -/
@[simp]
theorem postDivErrorVec_zero {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    postDivErrorVec sk 0 = 0 := by
  have h : (fun j : Fin n ↦ polyToVec (K + p)
      (vecToPoly (deinterleave ((0 : Fin (n * (K + (p + q))) → ZMod 2) ᵥ* sk.permMatrixᵀ) j) /
        sk.genQ j)) = 0 := by
    ext j b
    simp [Matrix.zero_vecMul]
  rw [postDivErrorVec, h, interleave_zero]

/-- Injectivity of `convGenMatrix K n mem ps` whenever at least one generator polynomial `ps j`
is nonzero (Section 2, line 142; Section 5, line 356). -/
theorem vecMul_convGenMatrix_injective {K n mem : ℕ}
    {ps : Fin n → Polynomial (ZMod 2)} (hdeg : ∀ j, (ps j).natDegree ≤ mem)
    (hne : ∃ j : Fin n, ps j ≠ 0) :
    Function.Injective (fun m : Fin K → ZMod 2 ↦ m ᵥ* convGenMatrix K n mem ps) := by
  intro m₁ m₂ h
  rcases hne with ⟨j, hj⟩
  have hde := congrArg (fun v ↦ deinterleave v j) h
  rw [deinterleave_vecMul_convGenMatrix hdeg, deinterleave_vecMul_convGenMatrix hdeg] at hde
  have hzero : ∀ m : Fin K → ZMod 2, ∀ k, K + mem ≤ k → (vecToPoly m * ps j).coeff k = 0 := by
    intro m k hk
    by_cases hp0 : vecToPoly m * ps j = 0
    · simp [hp0]
    · have hKpos : 0 < K := by
        by_contra h0
        have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
        subst hK0
        have hm0 : m = 0 := Subsingleton.elim _ _
        rw [hm0, vecToPoly_zero, zero_mul] at hp0
        exact hp0 rfl
      apply coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt natDegree_mul_le
        (by have := natDegree_vecToPoly_lt hKpos m; have := hdeg j; omega)
  have hpoly : vecToPoly m₁ * ps j = vecToPoly m₂ * ps j := by
    rw [← vecToPoly_polyToVec (hzero m₁), ← vecToPoly_polyToVec (hzero m₂), hde]
  exact vecToPoly_injective K (mul_right_cancel₀ hj hpoly)

/-- Equation (30): multiplying `u = m_r S` on the right by `S⁻¹` recovers `m_r`. -/
theorem recover_with_inv_S {K : ℕ} {S : Matrix (Fin K) (Fin K) (ZMod 2)}
    (hS : IsUnit S) (m_r : Fin K → ZMod 2) :
    (m_r ᵥ* S) ᵥ* S⁻¹ = m_r := by
  have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (Matrix.isUnit_iff_isUnit_det S |>.mp hS)
  rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]

/-- **End-to-End Bounded-Error Exact Decryption Theorem** (Sections 3–4, Equations (15)–(31)):
Given a valid MCC key with `G_P ≠ 0`, nonzero `q_j`, base code minimum distance `≥ 2 * t + 1`,
and a degree-`r` CRC polynomial `rPoly`, if the post-division quotient error satisfies
`hammingNorm (postDivErrorVec sk err) ≤ t`, then:
1. the true candidate `d*` belongs to `candidateQuotients sk c_tilde`,
2. the computable Viterbi decoder `viterbiDecode` on `d*` recovers the **exact** scrambled
   CRC-encoded message `m_r S` with distance `hammingNorm (postDivErrorVec sk err)`,
3. multiplying by `S⁻¹` recovers `m_r` (Equation (30)),
4. `m_r` passes `crcCheck rPoly` (Equation (31)), and
5. stripping the `r` CRC bits recovers the original plaintext `m`. -/
theorem decrypt_correct_of_bounded_error {n K p q r t : ℕ}
    (sk : MCCPrivateKey n K p q) (e : ℝ) (rPoly : Polynomial (ZMod 2))
    (hr_ne : rPoly ≠ 0) (hr_deg : rPoly.natDegree = r) (hK : r ≤ K)
    (hP_ne : ∃ j : Fin n, sk.genP j ≠ 0)
    (hQ_ne : ∀ j : Fin n, sk.genQ j ≠ 0)
    (hdist : 2 * t + 1 ≤
      Set.hammingMinDist (sk.baseCode : Set (Fin (n * (K + p)) → ZMod 2)))
    (m : Fin (K - r) → ZMod 2)
    (err : Fin (n * (K + (p + q))) → ZMod 2)
    (herr : hammingNorm (postDivErrorVec sk err) ≤ t) :
    let pk := sk.toPublicKey e rPoly
    let m_r := crcEncodeVec rPoly m
    let c_tilde := invPermute sk (encryptCiphertext pk m_r err)
    let d_true := (m_r ᵥ* sk.S) ᵥ* sk.baseGenMatrix + postDivErrorVec sk err
    d_true ∈ candidateQuotients sk c_tilde ∧
    (viterbiDecode (polyGenCoeffs p sk.genP) d_true).1 = hammingNorm (postDivErrorVec sk err) ∧
    (viterbiDecode (polyGenCoeffs p sk.genP) d_true).2 = m_r ᵥ* sk.S ∧
    (viterbiDecode (polyGenCoeffs p sk.genP) d_true).2 ᵥ* sk.S⁻¹ = m_r ∧
    crcCheck rPoly ((viterbiDecode (polyGenCoeffs p sk.genP) d_true).2 ᵥ* sk.S⁻¹) ∧
    crcStripVec ((viterbiDecode (polyGenCoeffs p sk.genP) d_true).2 ᵥ* sk.S⁻¹) = m := by
  intro pk m_r c_tilde d_true
  have hmem : d_true ∈ candidateQuotients sk c_tilde := by
    rw [mem_candidateQuotients_iff]
    refine ⟨(m_r ᵥ* sk.S) ᵥ* sk.highMemGenMatrix + err ᵥ* sk.permMatrixᵀ,
      true_unmasked_mem_unmaskCandidates sk e rPoly m_r err,
      interleavedQuotient_true_unmasked sk m_r err hQ_ne⟩
  have hopt := viterbiDecode_optimal sk.genP d_true
  set res := viterbiDecode (polyGenCoeffs p sk.genP) d_true
  have hdist_true : hammingDist d_true ((m_r ᵥ* sk.S) ᵥ* sk.baseGenMatrix) =
      hammingNorm (postDivErrorVec sk err) := by
    rw [hammingDist_eq_hammingNorm]
    have hsub : -d_true + (m_r ᵥ* sk.S) ᵥ* sk.baseGenMatrix = postDivErrorVec sk err := by
      ext i
      simp only [d_true, Pi.add_apply, Pi.neg_apply, zmod2_neg_eq]
      rw [add_comm ((m_r ᵥ* sk.S ᵥ* sk.baseGenMatrix) i), add_assoc, zmod2_add_self, add_zero]
    rw [hsub]
  have hball_true : d_true ∈ TauCeti.hammingBall ((m_r ᵥ* sk.S) ᵥ* sk.baseGenMatrix) t := by
    rw [TauCeti.mem_hammingBall, hammingDist_comm, hdist_true]
    exact herr
  have hres_le : res.1 ≤ hammingNorm (postDivErrorVec sk err) := by
    rw [hopt.2.1, ← hdist_true, MCCPrivateKey.baseGenMatrix_eq]
    exact TauCeti.hammingDistInf_le (Matrix.mem_generatedBy_iff.mpr ⟨m_r ᵥ* sk.S, rfl⟩)
  have hball_res : d_true ∈ TauCeti.hammingBall (res.2 ᵥ* sk.baseGenMatrix) t := by
    rw [TauCeti.mem_hammingBall, hammingDist_comm, MCCPrivateKey.baseGenMatrix_eq, hopt.1]
    exact hres_le.trans herr
  have hcw_eq : res.2 ᵥ* sk.baseGenMatrix = (m_r ᵥ* sk.S) ᵥ* sk.baseGenMatrix :=
    TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hdist
      (by
        rw [SetLike.mem_coe, MCCPrivateKey.baseCode_eq, Matrix.mem_generatedBy_iff]
        exact ⟨res.2, rfl⟩)
      (by
        rw [SetLike.mem_coe, MCCPrivateKey.baseCode_eq, Matrix.mem_generatedBy_iff]
        exact ⟨m_r ᵥ* sk.S, rfl⟩)
      hball_res hball_true
  have hcw_eq' : res.2 ᵥ* convGenMatrix K n p sk.genP =
      (m_r ᵥ* sk.S) ᵥ* convGenMatrix K n p sk.genP := by
    simpa [MCCPrivateKey.baseGenMatrix_eq] using hcw_eq
  have hmsg_eq : res.2 = m_r ᵥ* sk.S :=
    vecMul_convGenMatrix_injective sk.hgenP_deg hP_ne hcw_eq'
  have hd1 : res.1 = hammingNorm (postDivErrorVec sk err) := by
    rw [← hopt.1, ← MCCPrivateKey.baseGenMatrix_eq, hcw_eq, hdist_true]
  have hrec : res.2 ᵥ* sk.S⁻¹ = m_r := by
    rw [hmsg_eq]
    exact recover_with_inv_S sk.hS m_r
  refine ⟨hmem, hd1, hmsg_eq, hrec, ?_, ?_⟩
  · rw [hrec]
    exact crcCheck_crcEncodeVec hr_ne hr_deg hK m
  · rw [hrec]
    exact crcStripVec_crcEncodeVec hr_ne hr_deg m

/-- **Noiseless Exact Decryption Theorem** (`err = 0`, Sections 3–4):
when no channel errors occur (`err = 0`), decryption succeeds with distance `0` without needing
any minimum-distance bound on `G_P`. -/
theorem decrypt_correct_noiseless {n K p q r : ℕ}
    (sk : MCCPrivateKey n K p q) (e : ℝ) (rPoly : Polynomial (ZMod 2))
    (hr_ne : rPoly ≠ 0) (hr_deg : rPoly.natDegree = r) (hK : r ≤ K)
    (hP_ne : ∃ j : Fin n, sk.genP j ≠ 0)
    (hQ_ne : ∀ j : Fin n, sk.genQ j ≠ 0)
    (m : Fin (K - r) → ZMod 2) :
    let pk := sk.toPublicKey e rPoly
    let m_r := crcEncodeVec rPoly m
    let c_tilde := invPermute sk (encryptCodeword pk m_r)
    let d_true := (m_r ᵥ* sk.S) ᵥ* sk.baseGenMatrix
    d_true ∈ candidateQuotients sk c_tilde ∧
    (viterbiDecode (polyGenCoeffs p sk.genP) d_true).1 = 0 ∧
    (viterbiDecode (polyGenCoeffs p sk.genP) d_true).2 ᵥ* sk.S⁻¹ = m_r ∧
    crcCheck rPoly ((viterbiDecode (polyGenCoeffs p sk.genP) d_true).2 ᵥ* sk.S⁻¹) ∧
    crcStripVec ((viterbiDecode (polyGenCoeffs p sk.genP) d_true).2 ᵥ* sk.S⁻¹) = m := by
  intro pk m_r c_tilde d_true
  have hmem : d_true ∈ candidateQuotients sk c_tilde := by
    have h0 := true_unmasked_mem_unmaskCandidates sk e rPoly m_r 0
    have hq0 := interleavedQuotient_true_unmasked sk m_r 0 hQ_ne
    rw [postDivErrorVec_zero, add_zero] at hq0
    rw [mem_candidateQuotients_iff]
    refine ⟨(m_r ᵥ* sk.S) ᵥ* sk.highMemGenMatrix + 0 ᵥ* sk.permMatrixᵀ, ?_, hq0⟩
    simpa [encryptCiphertext_eq] using h0
  have hopt := viterbiDecode_optimal sk.genP d_true
  set res := viterbiDecode (polyGenCoeffs p sk.genP) d_true
  have hd0 : res.1 = 0 := by
    rw [hopt.2.1]
    exact TauCeti.hammingDistInf_eq_zero_of_mem
      (Matrix.mem_generatedBy_iff.mpr ⟨m_r ᵥ* sk.S, by rw [← MCCPrivateKey.baseGenMatrix_eq]⟩)
  have hcw_eq : res.2 ᵥ* convGenMatrix K n p sk.genP =
      (m_r ᵥ* sk.S) ᵥ* convGenMatrix K n p sk.genP := by
    have hdist0 : hammingDist d_true (res.2 ᵥ* convGenMatrix K n p sk.genP) = 0 := by
      rw [hopt.1, hd0]
    have h1 := (hammingDist_eq_zero.mp hdist0).symm
    simpa [d_true, MCCPrivateKey.baseGenMatrix_eq] using h1
  have hmsg_eq : res.2 = m_r ᵥ* sk.S :=
    vecMul_convGenMatrix_injective sk.hgenP_deg hP_ne hcw_eq
  have hrec : res.2 ᵥ* sk.S⁻¹ = m_r := by
    rw [hmsg_eq]
    exact recover_with_inv_S sk.hS m_r
  refine ⟨hmem, hd0, hrec, ?_, ?_⟩
  · rw [hrec]
    exact crcCheck_crcEncodeVec hr_ne hr_deg hK m
  · rw [hrec]
    exact crcStripVec_crcEncodeVec hr_ne hr_deg m

/-- **Parallel Viterbi Candidate Separation Theorem** (Section 4 Step 5, Equation (29)):
if the true quotient candidate `d_true` lies within distance `t` of `C_P` while every other
candidate `d' ∈ D \ {d_true}` has distance strictly greater than `t` from `C_P`, then `d_true`
achieves the strict global minimum distance across all parallel Viterbi decoders. -/
theorem parallel_viterbi_strict_minimum {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (c_tilde : Fin (n * (K + (p + q))) → ZMod 2)
    (d_true : Fin (n * (K + p)) → ZMod 2) (t : ℕ)
    (htrue : TauCeti.hammingDistInf d_true
      (sk.baseCode : Set (Fin (n * (K + p)) → ZMod 2)) ≤ t)
    (hsep : ∀ d' ∈ candidateQuotients sk c_tilde, d' ≠ d_true →
      t < TauCeti.hammingDistInf d'
        (sk.baseCode : Set (Fin (n * (K + p)) → ZMod 2))) :
    ∀ d' ∈ candidateQuotients sk c_tilde, d' ≠ d_true →
      (viterbiDecode (polyGenCoeffs p sk.genP) d_true).1 <
        (viterbiDecode (polyGenCoeffs p sk.genP) d').1 := by
  intro d' hd' hne
  have h1 := (viterbiDecode_optimal sk.genP d_true).2.1
  have h2 := (viterbiDecode_optimal sk.genP d').2.1
  rw [h1, h2]
  rw [MCCPrivateKey.baseCode_eq, MCCPrivateKey.baseGenMatrix_eq] at htrue hsep
  exact lt_of_le_of_lt htrue (hsep d' hd' hne)

/-! ## Formalization Note: Linear Span of Equation (11) vs. Equation (23) -/

/-- Parity-check linear functional on `Fin (4 * L) → ZMod 2` summing the four bits of block `0`
(when `0 < L`). -/
private def block0Parity {L : ℕ} (hL : 0 < L) : (Fin (4 * L) → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v :=
    v (interleaveIdxEquiv 4 L (⟨0, hL⟩, 0)) + v (interleaveIdxEquiv 4 L (⟨0, hL⟩, 1)) +
    v (interleaveIdxEquiv 4 L (⟨0, hL⟩, 2)) + v (interleaveIdxEquiv 4 L (⟨0, hL⟩, 3))
  map_add' u v := by
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Every vector in `maskSpan (maskSetEq11 L)` has even parity on block `0`. -/
theorem block0_parity_eq_zero_of_mem_maskSpan_eq11 {L : ℕ} (hL : 0 < L)
    {v : Fin (4 * L) → ZMod 2} (hv : v ∈ maskSpan (maskSetEq11 L)) :
    v (interleaveIdxEquiv 4 L (⟨0, hL⟩, 0)) + v (interleaveIdxEquiv 4 L (⟨0, hL⟩, 1)) +
    v (interleaveIdxEquiv 4 L (⟨0, hL⟩, 2)) + v (interleaveIdxEquiv 4 L (⟨0, hL⟩, 3)) = 0 := by
  change block0Parity hL v = 0
  rw [maskSpan_eq_span] at hv
  have hle : Submodule.span (ZMod 2) (maskSetEq11 L : Set _) ≤ LinearMap.ker (block0Parity hL) := by
    rw [Submodule.span_le]
    intro w hw
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rw [Finset.mem_coe, mem_maskSetEq11_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [block0Parity, LinearMap.coe_mk, AddHom.coe_mk, periodicMask_apply_equiv]
        decide
  exact hle hv

/-- **Formalization Note on Equation (23)** (`paper.md:252-258`):
for `L ≥ 1`, the odd-weight periodic vector `(1000...1000)` does **not** belong to
`maskSpan (maskSetEq11 L)`, contrary to Equation (23). -/
theorem periodicMask_1000_notMem_maskSpan_eq11 {L : ℕ} (hL : 0 < L) :
    periodicMask 4 L ![1, 0, 0, 0] ∉ maskSpan (maskSetEq11 L) := by
  intro hmem
  have h0 := block0_parity_eq_zero_of_mem_maskSpan_eq11 hL hmem
  simp [periodicMask_apply_equiv] at h0

/-- **Formalization Note on Equation (23)** (`paper.md:252-258`):
for `L ≥ 1`, the linear span `LS(L)` of the six weight-2 periodic patterns of Equation (11)
has cardinality **8** (dimension 3), not **16**. -/
theorem card_maskSpan_eq11 {L : ℕ} (hL : 0 < L) :
    Nat.card (maskSpan (maskSetEq11 L)) = 8 := by
  classical
  let f : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin (4 * L) → ZMod 2) :=
    { toFun := periodicMask 4 L
      map_add' := periodicMask_add 4 L
      map_smul' := fun c u ↦ periodicMask_smul 4 L c u }
  let parMap : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u ↦ u 0 + u 1 + u 2 + u 3
      map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let evenSub : Submodule (ZMod 2) (Fin 4 → ZMod 2) := LinearMap.ker parMap
  have hspan_eq : maskSpan (maskSetEq11 L) = evenSub.map f := by
    apply le_antisymm
    · rw [maskSpan_eq_span, Submodule.span_le]
      intro w hw
      rw [Finset.mem_coe, mem_maskSetEq11_iff] at hw
      rw [SetLike.mem_coe, Submodule.mem_map]
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨![1, 1, 0, 0], by change (1 : ZMod 2) + 1 + 0 + 0 = 0; decide, rfl⟩
      · exact ⟨![1, 0, 1, 0], by change (1 : ZMod 2) + 0 + 1 + 0 = 0; decide, rfl⟩
      · exact ⟨![1, 0, 0, 1], by change (1 : ZMod 2) + 0 + 0 + 1 = 0; decide, rfl⟩
      · exact ⟨![0, 1, 1, 0], by change (0 : ZMod 2) + 1 + 1 + 0 = 0; decide, rfl⟩
      · exact ⟨![0, 1, 0, 1], by change (0 : ZMod 2) + 1 + 0 + 1 = 0; decide, rfl⟩
      · exact ⟨![0, 0, 1, 1], by change (0 : ZMod 2) + 0 + 1 + 1 = 0; decide, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hpar : u 0 + u 1 + u 2 + u 3 = 0 := hu
      have hu3 : u 3 = u 0 + u 1 + u 2 := by
        have h := congrArg (fun x ↦ x + (u 0 + u 1 + u 2)) hpar
        rw [zero_add] at h
        have hself : u 0 + u 1 + u 2 + (u 0 + u 1 + u 2) = 0 := zmod2_add_self _
        calc u 3 = (u 0 + u 1 + u 2 + (u 0 + u 1 + u 2)) + u 3 := by rw [hself, zero_add]
          _ = u 0 + u 1 + u 2 + u 3 + (u 0 + u 1 + u 2) := by abel
          _ = u 0 + u 1 + u 2 := h
      have hdecomp : u = u 0 • (![1, 0, 0, 1] : Fin 4 → ZMod 2) +
          u 1 • (![0, 1, 0, 1] : Fin 4 → ZMod 2) +
          u 2 • (![0, 0, 1, 1] : Fin 4 → ZMod 2) := by
        ext i
        fin_cases i <;> simp [hu3]
      rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (mem_maskSpan_of_mem (mem_maskSetEq11_iff.mpr
          (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Submodule.smul_mem _ _ (mem_maskSpan_of_mem (mem_maskSetEq11_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Submodule.smul_mem _ _ (mem_maskSpan_of_mem (mem_maskSetEq11_iff.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  rw [hspan_eq]
  have hinj : Function.Injective f := periodicMask_injective hL
  have hbij : Function.Bijective
      (fun x : evenSub ↦ (⟨f x.1, Submodule.mem_map_of_mem x.2⟩ : evenSub.map f)) := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (hinj (congrArg Subtype.val hxy))
    · rintro ⟨w, hw⟩
      rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  have hcard_map : Nat.card (evenSub.map f) = Nat.card evenSub :=
    Nat.card_congr (Equiv.ofBijective _ hbij).symm
  rw [hcard_map, Nat.card_eq_fintype_card]
  have hcard_even :
      Fintype.card evenSub =
        (Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦ u 0 + u 1 + u 2 + u 3 = 0).card := by
    refine Fintype.card_of_subtype
      (Finset.univ.filter fun u : Fin 4 → ZMod 2 ↦ u 0 + u 1 + u 2 + u 3 = 0) ?_
    intro u
    simp [evenSub, parMap]
  rw [hcard_even]
  decide

/-- Repaired spanning set for Equation (23): adjoining one odd-weight periodic vector
`(1000...1000)` to `maskSetEq11 L` spans all `16` periodic 4-bit masks. -/
theorem card_maskSpan_eq11_repaired {L : ℕ} (hL : 0 < L) :
    Nat.card (maskSpan (insert (periodicMask 4 L ![1, 0, 0, 0]) (maskSetEq11 L))) = 16 := by
  let f : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin (4 * L) → ZMod 2) :=
    { toFun := periodicMask 4 L
      map_add' := periodicMask_add 4 L
      map_smul' := fun c u ↦ periodicMask_smul 4 L c u }
  let S := insert (periodicMask 4 L ![1, 0, 0, 0]) (maskSetEq11 L)
  have hspan_eq : maskSpan S = LinearMap.range f := by
    apply le_antisymm
    · rw [maskSpan_eq_span, Submodule.span_le]
      intro w hw
      rw [Finset.mem_coe, Finset.mem_insert, mem_maskSetEq11_iff] at hw
      rw [SetLike.mem_coe, LinearMap.mem_range]
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨![1, 0, 0, 0], rfl⟩
      · exact ⟨![1, 1, 0, 0], rfl⟩
      · exact ⟨![1, 0, 1, 0], rfl⟩
      · exact ⟨![1, 0, 0, 1], rfl⟩
      · exact ⟨![0, 1, 1, 0], rfl⟩
      · exact ⟨![0, 1, 0, 1], rfl⟩
      · exact ⟨![0, 0, 1, 1], rfl⟩
    · rintro _ ⟨u, rfl⟩
      have h1000 : f ![1, 0, 0, 0] ∈ maskSpan S :=
        mem_maskSpan_of_mem (Finset.mem_insert_self _ _)
      have h0100 : f ![0, 1, 0, 0] ∈ maskSpan S := by
        have h : (![0, 1, 0, 0] : Fin 4 → ZMod 2) = ![1, 0, 0, 0] + ![1, 1, 0, 0] := by
          ext i; fin_cases i <;> decide
        rw [h, map_add]
        exact Submodule.add_mem _ h1000 (mem_maskSpan_of_mem
          (Finset.mem_insert_of_mem (mem_maskSetEq11_iff.mpr (Or.inl rfl))))
      have h0010 : f ![0, 0, 1, 0] ∈ maskSpan S := by
        have h : (![0, 0, 1, 0] : Fin 4 → ZMod 2) = ![1, 0, 0, 0] + ![1, 0, 1, 0] := by
          ext i; fin_cases i <;> decide
        rw [h, map_add]
        exact Submodule.add_mem _ h1000 (mem_maskSpan_of_mem
          (Finset.mem_insert_of_mem (mem_maskSetEq11_iff.mpr (Or.inr (Or.inl rfl)))))
      have h0001 : f ![0, 0, 0, 1] ∈ maskSpan S := by
        have h : (![0, 0, 0, 1] : Fin 4 → ZMod 2) = ![1, 0, 0, 0] + ![1, 0, 0, 1] := by
          ext i; fin_cases i <;> decide
        rw [h, map_add]
        exact Submodule.add_mem _ h1000 (mem_maskSpan_of_mem
          (Finset.mem_insert_of_mem (mem_maskSetEq11_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))))
      have hdecomp : u = u 0 • (![1, 0, 0, 0] : Fin 4 → ZMod 2) +
          u 1 • (![0, 1, 0, 0] : Fin 4 → ZMod 2) +
          u 2 • (![0, 0, 1, 0] : Fin 4 → ZMod 2) +
          u 3 • (![0, 0, 0, 1] : Fin 4 → ZMod 2) := by
        ext i; fin_cases i <;> simp
      rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ h1000) (Submodule.smul_mem _ _ h0100))
        (Submodule.smul_mem _ _ h0010)) (Submodule.smul_mem _ _ h0001)
  change Nat.card (maskSpan S) = 16
  rw [hspan_eq]
  have hinj : Function.Injective f := periodicMask_injective hL
  have hcard : Nat.card (LinearMap.range f) = Nat.card (Fin 4 → ZMod 2) :=
    Nat.card_congr (LinearEquiv.ofInjective f hinj).toEquiv.symm
  rw [hcard]
  simp

end

end Papers.arxiv_2510_15515
