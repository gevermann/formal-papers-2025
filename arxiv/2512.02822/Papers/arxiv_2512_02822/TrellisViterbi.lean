module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meir Ariel, "Decryption Through Polynomial
   Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for Post-Quantum Cryptography",
   arXiv:2512.02822, https://arxiv.org/abs/2512.02822, DOI:
   https://doi.org/10.5121/ijcis.2025.15401. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02822.Defs
public import Papers.arxiv_2512_02822.EncryptionDecryption
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convolutional Trellis Diagram, Viterbi Dynamic Programming, and ACS Complexity

This module formalizes the directed-graph trellis representation, exact maximum-likelihood
Viterbi decoding, and Add-Compare-Select (ACS) complexity analysis of Meir Ariel,
*"Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for
Post-Quantum Cryptography"* (`arXiv:2512.02822`, Section 2, Section 5 Step 5, and Section 9):

- Shift-register trellis states `TrellisState p := Fin p → ZMod 2` of cardinality `2^p`
  (Section 2);
- Next-state transition `trellisNextState`, branch emission `trellisBranchOutput`, zero-tail
  termination back to state `0` after `p` appended zeros (`trellisStateAfter_zeroPad`,
  Section 2 and Section 5 Step 6);
- Exact equivalence between terminated trellis encoding and scalar matrix multiplication by
  `convGeneratorMatrix K p pPolys` (`trellisEncode_eq_vecMul_convGeneratorMatrix`, Section 2);
- Forward Viterbi dynamic programming (`viterbiDP`, `viterbiDecode`) with inductive proof of exact
  maximum-likelihood optimality (`viterbiDecode_exact_ml_optimality`, Section 5 Step 5,
  Equation (26));
- End-to-end parallel Viterbi recovery theorem (`parallel_viterbi_recovers_plaintext`, Section 5
  Steps 5–6);
- Parallel ACS complexity per bit `2^{l + p}` and linear scaling `K * 2^{l + p}` in plaintext
  length (Section 9).
-/

public section

namespace Papers.arxiv_2512_02822

open Matrix Polynomial

/-! ### Shift-Register Trellis Model (Section 2 & Section 5 Step 6) -/

/-- State space of a memory-`p` binary convolutional encoder trellis: `p`-bit shift registers
`Fin p → ZMod 2` (Section 2, `2^p` states). -/
abbrev TrellisState (p : ℕ) : Type := Fin p → ZMod 2

/-- The trellis has exactly `2^p` states (Section 2). -/
theorem card_trellisState (p : ℕ) : Fintype.card (TrellisState p) = 2 ^ p := by
  simp [TrellisState, ZMod.card]

/-- Single-step shift-register state transition feeding input bit `b` into state `s`.
Register slot `0` receives `b`, and slot `j + 1` receives the previous slot `j`. -/
def trellisNextState {p : ℕ} (s : TrellisState p) (b : ZMod 2) : TrellisState p :=
  fun j ↦ if h : j.val = 0 then b else s ⟨j.val - 1, by omega⟩

/-- The `n`-bit branch output emitted by a rate-`1/n` memory-`p` encoder with generator polynomials
`pPolys` from state `s` upon input bit `b`. -/
noncomputable def trellisBranchOutput {n p : ℕ} (pPolys : Fin n → (ZMod 2)[X])
    (s : TrellisState p) (b : ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ (pPolys i).coeff 0 * b + ∑ j : Fin p, (pPolys i).coeff (j.val + 1) * s j

/-- Trellis state reached from initial zero state `0` after feeding a prefix `u : Fin t → ZMod 2`.
Recursively folds `trellisNextState` over `0, ..., t - 1`. -/
def trellisStateAfter (p : ℕ) : ∀ {t : ℕ}, (Fin t → ZMod 2) → TrellisState p
  | 0, _ => 0
  | _ + 1, u => trellisNextState (trellisStateAfter p (Fin.init u)) (u (Fin.last _))

/-- Explicit closed-form formula for the shift-register contents after feeding prefix `u`:
register slot `j` holds `u (t - 1 - j)` if `j < t`, and `0` otherwise. -/
theorem trellisStateAfter_apply (p : ℕ) : ∀ {t : ℕ} (u : Fin t → ZMod 2) (j : Fin p),
    trellisStateAfter p u j =
      if h : j.val < t then u ⟨t - 1 - j.val, by omega⟩ else 0
  | 0, u, j => by
    simp [trellisStateAfter]
  | t + 1, u, j => by
    simp only [trellisStateAfter, trellisNextState]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte]
      congr 1
    · simp only [hj, ↓reduceDIte]
      rw [trellisStateAfter_apply p (Fin.init u) ⟨j.val - 1, by omega⟩]
      by_cases hlt : j.val - 1 < t
      · have hlt' : j.val < t + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte, Fin.init, Fin.castSucc]
        congr 1
        ext
        simp only [Fin.val_castAdd]
        omega
      · have hlt' : ¬ j.val < t + 1 := by omega
        simp only [hlt, hlt', ↓reduceDIte]

/-- Append `p` trailing zero bits to a length-`K` message `m` to form a length-`(K + p)` trellis
input sequence (Section 2 and Section 5 Step 6). -/
def zeroPad (K p : ℕ) (m : Fin K → ZMod 2) : Fin (K + p) → ZMod 2 :=
  fun r ↦ if h : r.val < K then m ⟨r.val, h⟩ else 0

/-- Discard the `p` trailing zero bits from a length-`(K + p)` trellis input sequence
(Section 5 Step 6). -/
def dropTail (K p : ℕ) (u : Fin (K + p) → ZMod 2) : Fin K → ZMod 2 :=
  fun r ↦ u ⟨r.val, by omega⟩

/-- Discarding the tail of `zeroPad K p m` recovers `m`. -/
@[simp]
theorem dropTail_zeroPad (K p : ℕ) (m : Fin K → ZMod 2) :
    dropTail K p (zeroPad K p m) = m := by
  ext r
  simp [dropTail, zeroPad, r.isLt]

/-- A length-`(K + p)` sequence with `p` trailing zeros equals `zeroPad K p (dropTail K p u)`. -/
theorem zeroPad_dropTail {K p : ℕ} {u : Fin (K + p) → ZMod 2}
    (htail : ∀ r : Fin (K + p), K ≤ r.val → u r = 0) :
    zeroPad K p (dropTail K p u) = u := by
  ext r
  simp only [zeroPad, dropTail]
  split_ifs with h
  · rfl
  · exact (htail r (Nat.le_of_not_lt h)).symm

/-- **Trellis Termination Theorem (Section 2 & Section 5 Step 6)**:
Appending `p` trailing zeros drives the memory-`p` trellis back to the zero state `0`. -/
theorem trellisStateAfter_zeroPad (K p : ℕ) (m : Fin K → ZMod 2) :
    trellisStateAfter p (zeroPad K p m) = 0 := by
  ext j
  rw [trellisStateAfter_apply]
  have hlt : j.val < K + p := by omega
  have hge : ¬ K + p - 1 - j.val < K := by omega
  simp [hlt, zeroPad, hge]

/-- Prefix of a sequence `u : Fin L → ZMod 2` of length `t ≤ L`. -/
def takePrefix {L : ℕ} (u : Fin L → ZMod 2) {t : ℕ} (ht : t ≤ L) : Fin t → ZMod 2 :=
  fun r ↦ u ⟨r.val, by omega⟩

/-- The `t`-th `n`-bit segment emitted by the trellis for input sequence `u : Fin (K + p) → ZMod 2`.
-/
noncomputable def trellisSegmentOutput {n K p : ℕ} (pPolys : Fin n → (ZMod 2)[X])
    (u : Fin (K + p) → ZMod 2) (t : Fin (K + p)) : Fin n → ZMod 2 :=
  trellisBranchOutput pPolys (trellisStateAfter p (takePrefix u (le_of_lt t.isLt))) (u t)

/-- Full length-`n(K + p)` interleaved codeword emitted by the terminated memory-`p` trellis on
message `m : Fin K → ZMod 2` padded with `p` trailing zeros (Section 2). -/
noncomputable def trellisEncode {n K p : ℕ} (pPolys : Fin n → (ZMod 2)[X])
    (m : Fin K → ZMod 2) : Fin (n * (K + p)) → ZMod 2 :=
  interleave (fun i t ↦ trellisSegmentOutput pPolys (zeroPad K p m) t i)

/-- **Trellis-Matrix Equivalence Theorem (Section 2, Equations (4)–(5))**:
For any rate-`1/n` memory-`p` convolutional code `G_P(x)` (`∀ i, natDegree (pPolys i) ≤ p`),
encoding a message `m ∈ 𝔽₂^K` via the zero-terminated shift-register trellis produces the exact
same length-`n(K + p)` codeword as `m ᵥ* convGeneratorMatrix K p pPolys`. -/
theorem trellisEncode_eq_vecMul_convGeneratorMatrix {n K p : ℕ} {pPolys : Fin n → (ZMod 2)[X]}
    (hpDeg : ∀ i, (pPolys i).natDegree ≤ p) (m : Fin K → ZMod 2) :
    trellisEncode pPolys m = m ᵥ* convGeneratorMatrix K p pPolys := by
  rw [vecMul_convGeneratorMatrix hpDeg]
  unfold trellisEncode
  congr 1
  ext i t
  rw [polyToVec_apply, Polynomial.coeff_mul, trellisSegmentOutput, trellisBranchOutput]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (vecToPoly m).coeff a * (pPolys i).coeff b)]
  -- Match the convolution sum `∑_{d=0}^p (pPolys i).coeff d * u (t - d)`
  have hconv :
      (pPolys i).coeff 0 * zeroPad K p m t +
        ∑ j : Fin p,
          (pPolys i).coeff (j.val + 1) *
            trellisStateAfter p (takePrefix (zeroPad K p m) (le_of_lt t.isLt)) j =
      ∑ d ∈ Finset.range (p + 1),
        (if d ≤ t.val then (vecToPoly m).coeff (t.val - d) * (pPolys i).coeff d else 0) := by
    rw [Finset.sum_range_succ']
    have h0 : (pPolys i).coeff 0 * zeroPad K p m t =
        (if 0 ≤ t.val then (vecToPoly m).coeff (t.val - 0) * (pPolys i).coeff 0 else 0) := by
      simp only [Nat.zero_le, ite_true, Nat.sub_zero, coeff_vecToPoly, zeroPad]
      rw [mul_comm]
    rw [h0, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [trellisStateAfter_apply]
    by_cases hlt : j.val < t.val
    · have hle : j.val + 1 ≤ t.val := by omega
      simp only [hlt, hle, ↓reduceDIte, ↓reduceIte, takePrefix, zeroPad, coeff_vecToPoly]
      have hidx : t.val - 1 - j.val = t.val - (j.val + 1) := by omega
      rw [mul_comm]
      congr 1
      simp [hidx]
    · have hle : ¬ j.val + 1 ≤ t.val := by omega
      simp [hlt, hle]
  rw [hconv]
  -- Compare `∑_{d=0}^p` with `∑_{a=0}^t` via `d = t - a`
  have hswap :
      ∑ a ∈ Finset.range (t.val + 1), (vecToPoly m).coeff a * (pPolys i).coeff (t.val - a) =
      ∑ d ∈ Finset.range (t.val + 1), (vecToPoly m).coeff (t.val - d) * (pPolys i).coeff d := by
    refine Finset.sum_bij (fun a _ ↦ t.val - a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_range] at ha ⊢
      omega
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      omega
    · intro d hd
      rw [Finset.mem_range] at hd
      refine ⟨t.val - d, Finset.mem_range.mpr (by omega), by omega⟩
    · intro a ha
      rw [Finset.mem_range] at ha
      have hsub : t.val - (t.val - a) = a := by omega
      rw [hsub]
  rw [hswap]
  -- Both sums vanish for `d > p` (by `hpDeg`) and for `d > t.val`
  have hle_eq :
      ∑ d ∈ Finset.range (p + 1),
          (if d ≤ t.val then (vecToPoly m).coeff (t.val - d) * (pPolys i).coeff d else 0) =
      ∑ d ∈ Finset.range (max p t.val + 1),
          (if d ≤ t.val then (vecToPoly m).coeff (t.val - d) * (pPolys i).coeff d else 0) := by
    apply Finset.sum_subset
    · intro d hd
      rw [Finset.mem_range] at hd ⊢
      omega
    · intro d _ hdnot
      rw [Finset.mem_range] at hdnot
      have hgt : (pPolys i).natDegree < d := lt_of_le_of_lt (hpDeg i) (by omega)
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hle_eq2 :
      ∑ d ∈ Finset.range (t.val + 1), (vecToPoly m).coeff (t.val - d) * (pPolys i).coeff d =
      ∑ d ∈ Finset.range (max p t.val + 1),
          (if d ≤ t.val then (vecToPoly m).coeff (t.val - d) * (pPolys i).coeff d else 0) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (max p t.val + 1)).filter (fun d ↦ d ≤ t.val) =
        Finset.range (t.val + 1) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
  rw [hle_eq, hle_eq2]

/-! ### Forward Viterbi Dynamic Programming & Exact ML Optimality (Section 5, Step 5, Eq. (26)) -/

/-- Extract the `t`-th `n`-bit received segment from an interleaved length-`n(K + p)` vector `y`. -/
def receivedSegment {n K p : ℕ} (y : Fin (n * (K + p)) → ZMod 2) (t : Fin (K + p)) :
    Fin n → ZMod 2 :=
  fun i ↦ deinterleave y i t

/-- Predicate stating that a length-`t` input prefix `u` respects the zero-tail constraint after
position `K`. -/
def IsZeroTailPrefix (K : ℕ) {t : ℕ} (u : Fin t → ZMod 2) : Prop :=
  ∀ r : Fin t, K ≤ r.val → u r = 0

/-- Accumulated Hamming distance over segments `0, ..., t - 1` between received vector `y` and
the trellis output along prefix `u : Fin t → ZMod 2`. -/
noncomputable def prefixBranchDist {n K p : ℕ} (pPolys : Fin n → (ZMod 2)[X])
    (y : Fin (n * (K + p)) → ZMod 2) :
    ∀ {t : ℕ}, t ≤ K + p → (Fin t → ZMod 2) → ℕ
  | 0, _, _ => 0
  | t + 1, ht, u =>
    prefixBranchDist pPolys y (Nat.le_of_succ_le ht) (Fin.init u) +
      hammingDist (receivedSegment y ⟨t, ht⟩)
        (trellisBranchOutput pPolys (trellisStateAfter p (Fin.init u)) (u (Fin.last t)))

/-- At full length `t = K + p`, `prefixBranchDist` equals the exact Hamming distance between `y`
and the interleaved trellis codeword. -/
theorem prefixBranchDist_full_eq_hammingDist {n K p : ℕ} {pPolys : Fin n → (ZMod 2)[X]}
    (hpDeg : ∀ i, (pPolys i).natDegree ≤ p)
    (y : Fin (n * (K + p)) → ZMod 2) (m : Fin K → ZMod 2) :
    prefixBranchDist pPolys y (le_refl (K + p)) (zeroPad K p m) =
      hammingDist y (m ᵥ* convGeneratorMatrix K p pPolys) := by
  have hsum : ∀ (t : ℕ) (ht : t ≤ K + p),
      prefixBranchDist pPolys y ht (takePrefix (zeroPad K p m) ht) =
        ∑ r : Fin t,
          hammingDist (receivedSegment y ⟨r.val, by omega⟩)
            (trellisSegmentOutput pPolys (zeroPad K p m) ⟨r.val, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp [prefixBranchDist]
    | succ t ih =>
      intro ht
      rw [prefixBranchDist, Fin.sum_univ_castSucc]
      have hinit : Fin.init (takePrefix (zeroPad K p m) ht) =
          takePrefix (zeroPad K p m) (Nat.le_of_succ_le ht) := by
        ext r
        rfl
      rw [hinit, ih (Nat.le_of_succ_le ht)]
      congr 1
  have hfull := hsum (K + p) (le_refl (K + p))
  have htake : takePrefix (zeroPad K p m) (le_refl (K + p)) = zeroPad K p m := by
    ext r
    rfl
  rw [htake] at hfull
  rw [hfull, ← trellisEncode_eq_vecMul_convGeneratorMatrix hpDeg]
  conv_lhs =>
    arg 2
    ext r
    rw [show (⟨r.val, _⟩ : Fin (K + p)) = r from rfl]
  have hy : y = interleave (deinterleave y) := (interleave_deinterleave y).symm
  conv_rhs => rw [hy]
  unfold trellisEncode
  rw [hammingDist_interleave]
  have hcomm :
      ∑ r : Fin (K + p),
          hammingDist (receivedSegment y r)
            (trellisSegmentOutput pPolys (zeroPad K p m) r) =
      ∑ i : Fin n,
          hammingDist (deinterleave y i)
            (fun t ↦ trellisSegmentOutput pPolys (zeroPad K p m) t i) := by
    classical
    have h1 : ∀ r : Fin (K + p),
        hammingDist (receivedSegment y r)
          (trellisSegmentOutput pPolys (zeroPad K p m) r) =
        ∑ i : Fin n,
          if deinterleave y i r ≠
            trellisSegmentOutput pPolys (zeroPad K p m) r i then 1 else 0 := by
      intro r
      unfold hammingDist receivedSegment
      rw [Finset.card_filter]
    have h2 : ∀ i : Fin n,
        hammingDist (deinterleave y i)
          (fun t ↦ trellisSegmentOutput pPolys (zeroPad K p m) t i) =
        ∑ r : Fin (K + p),
          if deinterleave y i r ≠
            trellisSegmentOutput pPolys (zeroPad K p m) r i then 1 else 0 := by
      intro i
      unfold hammingDist
      rw [Finset.card_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  exact hcomm

/-- ACS (Add-Compare-Select) candidate combiner keeping the option with smaller accumulated metric.
-/
def acsMin {α : Type*} : Option (ℕ × α) → Option (ℕ × α) → Option (ℕ × α)
  | none, y => y
  | x, none => x
  | some (cx, px), some (cy, py) => if cx ≤ cy then some (cx, px) else some (cy, py)

/-- Helper: fold `acsMin` over a list of candidate options. -/
def acsListMin {α : Type*} : List (Option (ℕ × α)) → Option (ℕ × α)
  | [] => none
  | x :: xs => acsMin x (acsListMin xs)

private theorem acsMin_none_iff {α : Type*} (a b : Option (ℕ × α)) :
    acsMin a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [acsMin]
  split_ifs <;> simp

private theorem acsMin_mem {α : Type*} {a b : Option (ℕ × α)} {c : ℕ} {x : α}
    (h : acsMin a b = some (c, x)) :
    a = some (c, x) ∨ b = some (c, x) := by
  cases a with
  | none => right; simpa [acsMin] using h
  | some p =>
    cases b with
    | none => left; simpa [acsMin] using h
    | some q =>
      simp only [acsMin] at h
      split_ifs at h
      · left; exact h
      · right; exact h

private theorem acsMin_le_left {α : Type*} {a b : Option (ℕ × α)} {c ca : ℕ} {x xa : α}
    (h : acsMin a b = some (c, x)) (ha : a = some (ca, xa)) : c ≤ ca := by
  subst ha
  cases b with
  | none =>
    simp only [acsMin, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | some q =>
    simp only [acsMin] at h
    split_ifs at h with hle
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega

private theorem acsMin_le_right {α : Type*} {a b : Option (ℕ × α)} {c cb : ℕ} {x xb : α}
    (h : acsMin a b = some (c, x)) (hb : b = some (cb, xb)) : c ≤ cb := by
  subst hb
  cases a with
  | none =>
    simp only [acsMin, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | some p =>
    simp only [acsMin] at h
    split_ifs at h with hle
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega

private theorem acsListMin_none_iff {α : Type*} (l : List (Option (ℕ × α))) :
    acsListMin l = none ↔ ∀ x ∈ l, x = none := by
  induction l with
  | nil => simp [acsListMin]
  | cons a xs ih =>
    simp [acsListMin, acsMin_none_iff, ih]

private theorem acsListMin_mem {α : Type*} {l : List (Option (ℕ × α))} {c : ℕ} {x : α}
    (h : acsListMin l = some (c, x)) :
    some (c, x) ∈ l := by
  induction l with
  | nil => simp [acsListMin] at h
  | cons a xs ih =>
    simp only [acsListMin] at h
    rcases acsMin_mem h with rfl | htail
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih htail)

private theorem acsListMin_le {α : Type*} {l : List (Option (ℕ × α))} {c c' : ℕ} {x x' : α}
    (h : acsListMin l = some (c, x)) (hmem : some (c', x') ∈ l) : c ≤ c' := by
  induction l generalizing c x with
  | nil => cases hmem
  | cons a xs ih =>
    simp only [acsListMin] at h
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact acsMin_le_left h rfl
    · cases hxs : acsListMin xs with
      | none =>
        have hnone := (acsListMin_none_iff xs).mp hxs _ htail
        cases hnone
      | some q =>
        have h1 : c ≤ q.1 := acsMin_le_right h hxs
        have h2 : q.1 ≤ c' := ih hxs htail
        exact le_trans h1 h2

/-- Forward Viterbi dynamic programming table at trellis depth `t ≤ K + p`
(Section 5, Step 5, Equation (26)). For each state `s : TrellisState p`, returns `some (cost, u)`
for an optimal zero-tailed prefix `u : Fin t → ZMod 2` ending at `s`, or `none` if `s` is
unreachable at step `t`. -/
noncomputable def viterbiDP {n K p : ℕ} (pPolys : Fin n → (ZMod 2)[X])
    (y : Fin (n * (K + p)) → ZMod 2) :
    ∀ (t : ℕ), t ≤ K + p → TrellisState p → Option (ℕ × (Fin t → ZMod 2))
  | 0, _, s =>
    if s = 0 then some (0, Fin.elim0) else none
  | t + 1, ht, s' =>
    let prev := viterbiDP pPolys y t (Nat.le_of_succ_le ht)
    let cands : List (Option (ℕ × (Fin (t + 1) → ZMod 2))) :=
      (Finset.univ : Finset (TrellisState p × ZMod 2)).toList.map fun (s, b) ↦
        if trellisNextState s b = s' ∧ (K ≤ t → b = 0) then
          match prev s with
          | none => none
          | some (c, pref) =>
            some (c + hammingDist (receivedSegment y ⟨t, ht⟩) (trellisBranchOutput pPolys s b),
              Fin.snoc pref b)
        else
          none
    acsListMin cands

/-- Inductive optimality invariant of the forward Viterbi DP table at every trellis depth
`t ≤ K + p` and every state `s : TrellisState p`. -/
theorem viterbiDP_spec {n K p : ℕ} (pPolys : Fin n → (ZMod 2)[X])
    (y : Fin (n * (K + p)) → ZMod 2) :
    ∀ (t : ℕ) (ht : t ≤ K + p) (s : TrellisState p),
      (∀ c u, viterbiDP pPolys y t ht s = some (c, u) →
        IsZeroTailPrefix K u ∧
          trellisStateAfter p u = s ∧
          prefixBranchDist pPolys y ht u = c ∧
          ∀ v : Fin t → ZMod 2, IsZeroTailPrefix K v → trellisStateAfter p v = s →
            c ≤ prefixBranchDist pPolys y ht v) ∧
      (viterbiDP pPolys y t ht s = none →
        ∀ v : Fin t → ZMod 2, IsZeroTailPrefix K v → trellisStateAfter p v ≠ s)
  | 0, ht, s => by
    constructor
    · intro c u h
      simp only [viterbiDP] at h
      split_ifs at h with hs0
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨fun r _ ↦ Fin.elim0 r, ?_, rfl, fun _ _ _ ↦ Nat.zero_le _⟩
        simp [trellisStateAfter, hs0]
    · intro h v _ hst
      simp only [viterbiDP] at h
      split_ifs at h with hs0
      exact hs0 (by simpa [trellisStateAfter] using hst.symm)
  | t + 1, ht, s' => by
    have ih := viterbiDP_spec pPolys y t (Nat.le_of_succ_le ht)
    set prev := viterbiDP pPolys y t (Nat.le_of_succ_le ht)
    let candFn : TrellisState p × ZMod 2 → Option (ℕ × (Fin (t + 1) → ZMod 2)) :=
      fun sb ↦
        if trellisNextState sb.1 sb.2 = s' ∧ (K ≤ t → sb.2 = 0) then
          match prev sb.1 with
          | none => none
          | some (c, pref) =>
            some (c + hammingDist (receivedSegment y ⟨t, ht⟩)
                (trellisBranchOutput pPolys sb.1 sb.2),
              Fin.snoc pref sb.2)
        else
          none
    have hdp : viterbiDP pPolys y (t + 1) ht s' =
        acsListMin ((Finset.univ : Finset (TrellisState p × ZMod 2)).toList.map candFn) := rfl
    constructor
    · intro c u hu
      rw [hdp] at hu
      have hmem := acsListMin_mem hu
      rw [List.mem_map] at hmem
      rcases hmem with ⟨⟨s, b⟩, _, hsb⟩
      dsimp only [candFn] at hsb
      split_ifs at hsb with hcond
      · cases hprev : prev s with
        | none => simp [hprev] at hsb
        | some cp =>
          rcases cp with ⟨c0, pref⟩
          simp only [hprev, Option.some.injEq, Prod.mk.injEq] at hsb
          rcases hsb with ⟨hcEq, huEq⟩
          have hprevSpec := (ih s).1 c0 pref hprev
          rcases hprevSpec with ⟨hztPrev, hstPrev, hdistPrev, hoptPrev⟩
          have hinit : Fin.init u = pref := by
            rw [← huEq]
            exact Fin.init_snoc (α := fun _ ↦ ZMod 2) b pref
          have hlast : u (Fin.last t) = b := by
            rw [← huEq]
            exact Fin.snoc_last (α := fun _ ↦ ZMod 2) b pref
          have hztU : IsZeroTailPrefix K u := by
            intro r hr
            rw [← huEq]
            by_cases hrl : r.val < t
            · have hr' : r = (⟨r.val, hrl⟩ : Fin t).castSucc := by ext; rfl
              rw [hr', Fin.snoc_castSucc]
              exact hztPrev ⟨r.val, hrl⟩ hr
            · have hr' : r = Fin.last t := by ext; simp [Fin.last]; omega
              rw [hr', Fin.snoc_last]
              exact hcond.2 (by omega)
          have hstU : trellisStateAfter p u = s' := by
            simp only [trellisStateAfter, hinit, hlast, hstPrev, hcond.1]
          have hdistU : prefixBranchDist pPolys y ht u = c := by
            simp only [prefixBranchDist, hinit, hlast, hstPrev, hdistPrev, hcEq]
          refine ⟨hztU, hstU, hdistU, ?_⟩
          intro v hztV hstV
          set sv := trellisStateAfter p (Fin.init v)
          set bv := v (Fin.last t)
          have hztInit : IsZeroTailPrefix K (Fin.init v) := by
            intro r hr
            exact hztV r.castSucc hr
          have hbv : K ≤ t → bv = 0 := fun hKt ↦ hztV (Fin.last t) hKt
          have hnext : trellisNextState sv bv = s' := by
            simpa [trellisStateAfter, sv, bv] using hstV
          cases hprevV : prev sv with
          | none =>
            exact absurd rfl ((ih sv).2 hprevV (Fin.init v) hztInit)
          | some cpV =>
            rcases cpV with ⟨cV, prefV⟩
            have hcVle : cV ≤ prefixBranchDist pPolys y (Nat.le_of_succ_le ht) (Fin.init v) :=
              ((ih sv).1 cV prefV hprevV).2.2.2 (Fin.init v) hztInit rfl
            have hcandV :
                some (cV + hammingDist (receivedSegment y ⟨t, ht⟩)
                    (trellisBranchOutput pPolys sv bv), Fin.snoc prefV bv) ∈
                  (Finset.univ : Finset (TrellisState p × ZMod 2)).toList.map candFn := by
              rw [List.mem_map]
              refine ⟨(sv, bv), Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
              dsimp only [candFn]
              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnext, hbv⟩), hprevV]
            have hle := acsListMin_le hu hcandV
            rw [prefixBranchDist]
            exact le_trans hle (Nat.add_le_add_right hcVle _)
    · intro hnone v hztV hstV
      rw [hdp] at hnone
      set sv := trellisStateAfter p (Fin.init v)
      set bv := v (Fin.last t)
      have hztInit : IsZeroTailPrefix K (Fin.init v) := fun r hr ↦ hztV r.castSucc hr
      have hbv : K ≤ t → bv = 0 := fun hKt ↦ hztV (Fin.last t) hKt
      have hnext : trellisNextState sv bv = s' := by
        simpa [trellisStateAfter, sv, bv] using hstV
      cases hprevV : prev sv with
      | none =>
        exact (ih sv).2 hprevV (Fin.init v) hztInit rfl
      | some cpV =>
        rcases cpV with ⟨cV, prefV⟩
        have hmem :
            candFn (sv, bv) ∈
              (Finset.univ : Finset (TrellisState p × ZMod 2)).toList.map candFn :=
          List.mem_map.mpr ⟨(sv, bv), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        have hEqNone := (acsListMin_none_iff _).mp hnone _ hmem
        dsimp only [candFn] at hEqNone
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnext, hbv⟩), hprevV] at hEqNone
        cases hEqNone

/-- Terminated Viterbi decoder output `(d_opt, u_hat)`: runs `viterbiDP` to depth `K + p` and
zero state `0`, then strips the `p` zero-tail bits to recover the ML message `u_hat ∈ 𝔽₂^K`
(Section 5, Steps 5–6, Equation (26)). -/
noncomputable def viterbiDecode {n K p : ℕ} (pPolys : Fin n → (ZMod 2)[X])
    (y : Fin (n * (K + p)) → ZMod 2) : ℕ × (Fin K → ZMod 2) :=
  match viterbiDP pPolys y (K + p) (le_refl (K + p)) 0 with
  | some (c, u) => (c, dropTail K p u)
  | none => (0, 0)

/-- **Exact Maximum-Likelihood Optimality of Viterbi Decoding (Section 5, Step 5, Equation (26))**:
For every received length-`n(K + p)` vector `y`, `viterbiDecode pPolys y = (d_opt, u_hat)` always
succeeds and returns a message `u_hat ∈ 𝔽₂^K` whose codeword `u_hat ᵥ* G_P` attains the exact
minimum Hamming distance `TauCeti.hammingDistInf y (G_P.generatedBy)` over all codewords of `G_P`.
-/
theorem viterbiDecode_exact_ml_optimality {n K p : ℕ} {pPolys : Fin n → (ZMod 2)[X]}
    (hpDeg : ∀ i, (pPolys i).natDegree ≤ p) (y : Fin (n * (K + p)) → ZMod 2) :
    let res := viterbiDecode pPolys y
    let C := (convGeneratorMatrix K p pPolys).generatedBy
    hammingDist y (res.2 ᵥ* convGeneratorMatrix K p pPolys) = res.1 ∧
      res.1 = TauCeti.hammingDistInf y (C : Set (Fin (n * (K + p)) → ZMod 2)) ∧
      ∀ c ∈ C, res.1 ≤ hammingDist y c := by
  intro res C
  have hspec := viterbiDP_spec pPolys y (K + p) (le_refl (K + p)) 0
  cases hdp : viterbiDP pPolys y (K + p) (le_refl (K + p)) 0 with
  | none =>
    have hzero : IsZeroTailPrefix K (zeroPad K p 0) := by
      intro r hr
      simp [zeroPad, Nat.not_lt.mpr hr]
    exact absurd (trellisStateAfter_zeroPad K p 0) (hspec.2 hdp (zeroPad K p 0) hzero)
  | some cu =>
    rcases cu with ⟨cOpt, uOpt⟩
    have hres : res = (cOpt, dropTail K p uOpt) := by
      simp [res, viterbiDecode, hdp]
    rcases hspec.1 cOpt uOpt hdp with ⟨hzt, _, hdist, hmin⟩
    have huPad : zeroPad K p (dropTail K p uOpt) = uOpt := zeroPad_dropTail hzt
    have hdistEq : hammingDist y (dropTail K p uOpt ᵥ* convGeneratorMatrix K p pPolys) = cOpt := by
      rw [← prefixBranchDist_full_eq_hammingDist hpDeg y (dropTail K p uOpt), huPad, hdist]
    have hall : ∀ c ∈ C, cOpt ≤ hammingDist y c := by
      intro c hc
      rcases Matrix.mem_generatedBy_iff.mp hc with ⟨m, rfl⟩
      rw [← prefixBranchDist_full_eq_hammingDist hpDeg y m]
      have hztM : IsZeroTailPrefix K (zeroPad K p m) := by
        intro r hr
        simp [zeroPad, Nat.not_lt.mpr hr]
      exact hmin (zeroPad K p m) hztM (trellisStateAfter_zeroPad K p m)
    have hinf : cOpt = TauCeti.hammingDistInf y (C : Set (Fin (n * (K + p)) → ZMod 2)) := by
      apply le_antisymm
      · have hne : (C : Set (Fin (n * (K + p)) → ZMod 2)).Nonempty :=
          ⟨0, Submodule.zero_mem C⟩
        rcases TauCeti.exists_mem_hammingDist_eq_hammingDistInf y hne with ⟨c, hc, hceq⟩
        rw [← hceq]
        exact hall c hc
      · rw [← hdistEq]
        exact TauCeti.hammingDistInf_le (Matrix.mem_generatedBy_iff.mpr ⟨dropTail K p uOpt, rfl⟩)
    rw [hres]
    exact ⟨hdistEq, hinf, hall⟩

/-- **End-to-End Parallel Viterbi Decryption Correctness (Section 5, Steps 5–6, Eqs. (26)–(28))**:
Running `viterbiDecode key.pPolys` in parallel on every candidate `d_v` (`v ∈ key.maskSpan`) under
the bounded-distance and polynomial-ambiguity separation hypotheses of
`noisy_bounded_distance_recovery` guarantees that the true candidate `d_{l*}` achieves the unique
minimum Viterbi metric across all `v ∈ LS(ℒ)`, and its decoded message `u_hat` satisfies
`u_hat ᵥ* S⁻¹ = m_r`, passes CRC validation, and recovers the exact plaintext `m`. -/
theorem parallel_viterbi_recovers_plaintext {n K p q l rDeg t : ℕ}
    (key : MCCKey n K p q l) (hpNz : ∃ i, key.pPolys i ≠ 0)
    (hdmin : 2 * t + 1 ≤ (key.baseCode : Set (Fin (n * (K + p)) → ZMod 2)).hammingMinDist)
    {crcPoly : (ZMod 2)[X]} (hK : rDeg ≤ K) (hdeg : crcPoly.natDegree = rDeg) (hcr : crcPoly ≠ 0)
    (m : Fin (K - rDeg) → ZMod 2) (e : Fin (n * (K + (p + q))) → ZMod 2)
    (herr : hammingNorm (quotientErrorVec key e) ≤ t)
    (hsep : ∀ v ∈ key.maskSpan,
      v ≠ trueMask key (crcEncode (K := K) (rDeg := rDeg) crcPoly m) →
      hammingNorm (quotientErrorVec key e) <
        TauCeti.hammingDistInf
          (interleavedQuotient key (encryptPlaintext (rDeg := rDeg) key crcPoly m e) v)
          (key.baseCode : Set (Fin (n * (K + p)) → ZMod 2))) :
    let mr := crcEncode (K := K) (rDeg := rDeg) crcPoly m
    let ce := encryptPlaintext (rDeg := rDeg) key crcPoly m e
    let bestTrue := viterbiDecode key.pPolys (interleavedQuotient key ce (trueMask key mr))
    bestTrue.1 = hammingNorm (quotientErrorVec key e) ∧
      (∀ v ∈ key.maskSpan, v ≠ trueMask key mr →
        bestTrue.1 < (viterbiDecode key.pPolys (interleavedQuotient key ce v)).1) ∧
      recoverMaskedMessage key bestTrue.2 = mr ∧
      crcValid crcPoly (recoverMaskedMessage key bestTrue.2) ∧
      crcStrip (rDeg := rDeg) (recoverMaskedMessage key bestTrue.2) = m := by
  intro mr ce bestTrue
  have hcodeEq : (convGeneratorMatrix K p key.pPolys).generatedBy = key.baseCode := by
    ext x
    simp [Matrix.mem_generatedBy_iff, key.mem_baseCode_iff, key.baseGenMatrix_eq]
  have hrec := noisy_bounded_distance_recovery key hpNz hdmin hK hdeg hcr m e herr hsep
  rcases hrec with ⟨_, hinfTrue, huniqRec⟩
  have hvitTrue := viterbiDecode_exact_ml_optimality key.hpDeg
    (interleavedQuotient key ce (trueMask key mr))
  have hcostTrue : bestTrue.1 = hammingNorm (quotientErrorVec key e) := by
    have h1 : bestTrue.1 =
        TauCeti.hammingDistInf (interleavedQuotient key ce (trueMask key mr))
          (key.baseCode : Set _) := by
      simpa [bestTrue, hcodeEq] using hvitTrue.2.1
    rw [h1]
    exact hinfTrue
  have hstrict : ∀ v ∈ key.maskSpan, v ≠ trueMask key mr →
      bestTrue.1 < (viterbiDecode key.pPolys (interleavedQuotient key ce v)).1 := by
    intro v hv hne
    have hvitV := viterbiDecode_exact_ml_optimality key.hpDeg (interleavedQuotient key ce v)
    rw [hcostTrue, hvitV.2.1, hcodeEq]
    exact hsep v hv hne
  have hdistLe : hammingDist (interleavedQuotient key ce (trueMask key mr))
      (bestTrue.2 ᵥ* key.baseGenMatrix) ≤ hammingNorm (quotientErrorVec key e) := by
    rw [key.baseGenMatrix_eq, hvitTrue.1, hcostTrue]
  have hfinal := huniqRec (trueMask key mr) (trueMask_mem_maskSpan key mr) bestTrue.2 hdistLe
  exact ⟨hcostTrue, hstrict, hfinal.2.1, hfinal.2.2.1, hfinal.2.2.2⟩

/-! ### Parallel Viterbi Add-Compare-Select (ACS) Complexity (Section 9) -/

/-- Number of ACS modules utilized per plaintext bit across `2^l` parallel memory-`p` Viterbi
decoders (Section 9, line 798). -/
def parallelViterbiACSPerBit (l p : ℕ) : ℕ :=
  2 ^ l * Fintype.card (TrellisState p)

/-- Total ACS operations to decode a length-`K` plaintext across `2^l` parallel memory-`p` Viterbi
decoders (Section 9, line 798). -/
def parallelViterbiTotalACS (K l p : ℕ) : ℕ :=
  K * parallelViterbiACSPerBit l p

/-- Exact per-bit ACS complexity formula `2^l * 2^p = 2^{l + p}` (Section 9, line 798). -/
theorem parallelViterbiACSPerBit_eq (l p : ℕ) :
    parallelViterbiACSPerBit l p = 2 ^ (l + p) := by
  unfold parallelViterbiACSPerBit
  rw [card_trellisState, ← pow_add]

/-- Total ACS complexity scales linearly with plaintext length `K`: `K * 2^{l + p}`
(Section 9, line 798). -/
theorem parallelViterbiTotalACS_eq (K l p : ℕ) :
    parallelViterbiTotalACS K l p = K * 2 ^ (l + p) := by
  unfold parallelViterbiTotalACS
  rw [parallelViterbiACSPerBit_eq]

/-- Concrete Section 9 complexity check: for `l = 5` and memory `p = 10`, the parallel Viterbi
decoder uses `2^{5 + 10} = 2^{15} = 32768` ACS operations per plaintext bit (Section 9, line 798).
-/
theorem parallelViterbiACSPerBit_section9_example :
    parallelViterbiACSPerBit 5 10 = 2 ^ 15 := by
  rw [parallelViterbiACSPerBit_eq]

end Papers.arxiv_2512_02822
