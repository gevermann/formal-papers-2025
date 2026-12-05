module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Leaves
public import Papers.arxiv_2507_13222.CertCircuit
public import Papers.arxiv_2507_13222.ErrorCorrectingCodePolyTime
public import Papers.arxiv_2507_13222.LearningDefs
public import Papers.arxiv_2507_13222.LinearSearch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hard Concept Class `C_{L,V}`, Decision Trees, Circuits, and Sample-Complexity Upper Bounds

Formalizes `concept-class.tex` of `arXiv:2507.13222`:

* **Definition `def:concept-class`**: `idxBits`, `certDim`, `certConcept` (`Cert_z`),
  `IsUsefulExample`, and `certConceptClass` (`C_{L,V}`), along with `isSparse_certConcept`.
* **Proposition `prop:cert_dt`**: `certDecisionTree` (`Cslib.DecisionTree`) with
  `nodeCount ≤ n + 2 * E.rateConst * ℓ n`, plus the polynomial-time explicit De Morgan circuit
  `certCircuitCode` of size `O(n + E.rateConst * ℓ n)` (`eval_certCircuitCode`,
  `computableInPolyTime_certCircuitCode`), parameterized so it also represents `UnifCert_z`.
* **Claim `claim:vc-dimension`**: `vcDim_certConceptClass` (`vcDim (C_{L,V} n) = 1`) and
  `claim_vc_dimension_learner` (`O(1 / ε)`-sample, `O(t(n) * 2^{O(p(n))})`-time learner).
* **Claim `claim:large-samples-upper-bound`** and **Corollary `cor:large-samples-upper-bound`**:
  sparse-class learner with sample complexity `⌈(k n * log 2 + log (1 / δ)) / ε⌉₊` and linear
  `MultiTapeTM` runtime `O((dim n + 1) * (k n + 1) / ε)`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.MachineLearning Cslib.MachineLearning.PACLearning Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM MeasureTheory Finset
open scoped ENNReal NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Definition of `Cert_z` and `C_{L,V}` (`def:concept-class`) -/

/-- Number of index bits needed to address all `E.rateConst * ℓ n` codeword positions:
`Nat.size (E.rateConst * ℓ n)` satisfies `E.rateConst * ℓ n < 2 ^ idxBits E ℓ n ≤ 2 * (E.rateConst
* ℓ n) + 1`. -/
@[expose] def idxBits (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.size (E.rateConst * ℓ n)

theorem idxBits_eq_size (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ) :
    idxBits E ℓ n = Nat.size (E.rateConst * ℓ n) := rfl

theorem lt_two_pow_idxBits (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ) :
    E.rateConst * ℓ n < 2 ^ idxBits E ℓ n :=
  Nat.lt_size_self (E.rateConst * ℓ n)

theorem two_pow_idxBits_le (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ) :
    2 ^ idxBits E ℓ n ≤ 2 * (E.rateConst * ℓ n) + 1 := by
  unfold idxBits
  rcases Nat.eq_zero_or_pos (E.rateConst * ℓ n) with h0 | hpos
  · simp [h0]
  · have hsz : 0 < Nat.size (E.rateConst * ℓ n) := Nat.size_pos.mpr hpos
    have hlo : 2 ^ (Nat.size (E.rateConst * ℓ n) - 1) ≤ E.rateConst * ℓ n :=
      Nat.lt_size.mp (by omega)
    have hpow : 2 ^ Nat.size (E.rateConst * ℓ n) = 2 * 2 ^ (Nat.size (E.rateConst * ℓ n) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hsz]
    omega

theorem idxBits_eq_length_encNat (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ) :
    idxBits E ℓ n = (encNat (E.rateConst * ℓ n)).length := by
  rw [idxBits, encNat_apply, Nat.size_eq_bits_len]

/-- Ambient input dimension `n + idxBits E ℓ n` of `C_{L,V}` (`def:concept-class`). -/
@[expose] def certDim (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + idxBits E ℓ n

theorem certDim_eq_add (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ) :
    certDim E ℓ n = n + idxBits E ℓ n := rfl

/-- The first `n` bits of an input vector `x : Fin d → Bool`. -/
@[expose] def prefixBits (n : ℕ) {d : ℕ} (x : Fin d → Bool) : List Bool :=
  (List.ofFn x).take n

theorem prefixBits_eq_take (n : ℕ) {d : ℕ} (x : Fin d → Bool) :
    prefixBits n x = (List.ofFn x).take n := rfl

/-- The suffix index decoded from the bits of `x` after position `n`, in big-endian order. -/
@[expose] def suffixIdx (n : ℕ) {d : ℕ} (x : Fin d → Bool) : ℕ :=
  BitString.binaryValue ((List.ofFn x).drop n)

theorem suffixIdx_eq_drop (n : ℕ) {d : ℕ} (x : Fin d → Bool) :
    suffixIdx n x = BitString.binaryValue ((List.ofFn x).drop n) := rfl

/-- Construct the canonical input `(z, i) ∈ {0, 1}^{certDim E ℓ n}` for `z : Fin n → Bool` and
`i : ℕ`. -/
@[expose] def mkCertInput (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (z : Fin n → Bool) (i : ℕ) : Fin (certDim E ℓ n) → Bool :=
  BitString.ofList (certDim E ℓ n) (List.ofFn z ++ BitString.binaryWord (idxBits E ℓ n) i)

theorem ofFn_mkCertInput (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (z : Fin n → Bool) {i : ℕ} (hi : i < 2 ^ idxBits E ℓ n) :
    List.ofFn (mkCertInput E ℓ n z i) = List.ofFn z ++ BitString.binaryWord (idxBits E ℓ n) i := by
  rw [mkCertInput, BitString.ofFn_ofList_eq_take]
  have hlen : (List.ofFn z ++ BitString.binaryWord (idxBits E ℓ n) i).length = certDim E ℓ n := by
    rw [List.length_append, List.length_ofFn, BitString.length_binaryWord hi, certDim]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem prefixBits_mkCertInput (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (z : Fin n → Bool) {i : ℕ} (hi : i < 2 ^ idxBits E ℓ n) :
    prefixBits n (mkCertInput E ℓ n z i) = List.ofFn z := by
  rw [prefixBits, ofFn_mkCertInput E ℓ n z hi, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

theorem suffixIdx_mkCertInput (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (z : Fin n → Bool) {i : ℕ} (hi : i < 2 ^ idxBits E ℓ n) :
    suffixIdx n (mkCertInput E ℓ n z i) = i := by
  rw [suffixIdx, ofFn_mkCertInput E ℓ n z hi, List.drop_append_of_le_length (by simp),
    List.drop_of_length_le (by simp), List.nil_append, BitString.binaryValue_binaryWord]

theorem mkCertInput_prefix_suffix (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (x : Fin (certDim E ℓ n) → Bool) :
    mkCertInput E ℓ n (fun j : Fin n => x ⟨j.val, by unfold certDim; omega⟩) (suffixIdx n x) =
      x := by
  have hlt : suffixIdx n x < 2 ^ idxBits E ℓ n := by
    have hdrop_len : ((List.ofFn x).drop n).length = idxBits E ℓ n := by
      rw [List.length_drop, List.length_ofFn, certDim]; omega
    rw [suffixIdx, ← hdrop_len]
    exact BitString.binaryValue_lt_two_pow _
  have hof : List.ofFn (mkCertInput E ℓ n
      (fun j : Fin n => x ⟨j.val, by unfold certDim; omega⟩) (suffixIdx n x)) = List.ofFn x := by
    rw [ofFn_mkCertInput E ℓ n _ hlt]
    have h1 : List.ofFn (fun j : Fin n => x ⟨j.val, by unfold certDim; omega⟩) =
        (List.ofFn x).take n := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_take, List.length_ofFn, certDim]; omega
      · intro j hj1 hj2; simp
    have h2 : BitString.binaryWord (idxBits E ℓ n) (suffixIdx n x) = (List.ofFn x).drop n := by
      have hdrop_len : ((List.ofFn x).drop n).length = idxBits E ℓ n := by
        rw [List.length_drop, List.length_ofFn, certDim]; omega
      rw [← hdrop_len]
      exact binaryWord_binaryValue_eq _
    rw [h1, h2, List.take_append_drop]
  funext j
  have := congrArg (fun l => l[j.val]?) hof
  simpa using this

/-- **Concept `Cert_z`** (`def:concept-class`, `concept-class.tex:11-18`): constant `false` if `z`
has no accepting `ℓ n`-bit witness under `V`; otherwise maps `(z, i)` to `E.enc(w*)_i` where `w*`
is the lexicographically first witness for `z`, and all other inputs to `false`. -/
@[expose] def certConcept (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ)
    (n : ℕ) (z : Fin n → Bool) (x : Fin (certDim E ℓ n) → Bool) : Bool :=
  match lexFirstWitness V ℓ (List.ofFn z) with
  | none => false
  | some w =>
    if prefixBits n x == List.ofFn z then
      (E.enc w).getD (suffixIdx n x) false
    else false

theorem certConcept_eq_match (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) (n : ℕ) (z : Fin n → Bool) (x : Fin (certDim E ℓ n) → Bool) :
    certConcept E V ℓ n z x =
      match lexFirstWitness V ℓ (List.ofFn z) with
      | none => false
      | some w =>
        if prefixBits n x == List.ofFn z then (E.enc w).getD (suffixIdx n x) false else false :=
  rfl

theorem certConcept_of_some {E : EfficientBinaryECC} {V : List Bool × List Bool → Bool}
    {ℓ : ℕ → ℕ} {n : ℕ} {z : Fin n → Bool} {w : List Bool}
    (h : lexFirstWitness V ℓ (List.ofFn z) = some w) (x : Fin (certDim E ℓ n) → Bool) :
    certConcept E V ℓ n z x =
      if prefixBits n x == List.ofFn z then (E.enc w).getD (suffixIdx n x) false else false := by
  simp only [certConcept, h]

/-- Useful examples for `Cert_z`: inputs of the form `(z, i)` with `i < E.rateConst * ℓ n`. -/
@[expose] def IsUsefulExample (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (z : Fin n → Bool) (x : Fin (certDim E ℓ n) → Bool) : Prop :=
  prefixBits n x = List.ofFn z ∧ suffixIdx n x < E.rateConst * ℓ n

/-- **Concept class `C_{L,V}`** (`def:concept-class`, `concept-class.tex:18`): the set of all
`Cert_z` for `z ∈ {0, 1}^n`. -/
@[expose] def certConceptClass (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) : ConceptFamily (certDim E ℓ) :=
  fun n => Set.range (certConcept E V ℓ n)

theorem certConcept_mkCertInput_of_some (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) {n : ℕ} {z : Fin n → Bool} {w : List Bool}
    (hw : lexFirstWitness V ℓ (List.ofFn z) = some w) {i : ℕ} (hi : i < 2 ^ idxBits E ℓ n) :
    certConcept E V ℓ n z (mkCertInput E ℓ n z i) = (E.enc w).getD i false := by
  simp only [certConcept, hw, prefixBits_mkCertInput E ℓ n z hi, beq_self_eq_true, ↓reduceIte,
    suffixIdx_mkCertInput E ℓ n z hi]

theorem isSparse_certConcept (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) (n : ℕ) (z : Fin n → Bool) :
    IsSparse (E.rateConst * ℓ n) (certConcept E V ℓ n z) := by
  rw [isSparse_iff]
  cases h : lexFirstWitness V ℓ (List.ofFn z) with
  | none =>
    simp [certConcept, h]
  | some w =>
    have hw_len : w.length = ℓ n := by
      have := (lexFirstWitness_eq_some_iff.mp h).1
      simpa using this
    have henc_len : (E.enc w).length = E.rateConst * ℓ n := by
      rw [E.enc_length, hw_len]
    let img : Finset (Fin (certDim E ℓ n) → Bool) :=
      (Finset.range (E.rateConst * ℓ n)).image (mkCertInput E ℓ n z)
    have hsub : (Finset.univ.filter fun x => certConcept E V ℓ n z x = true) ⊆ img := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, certConcept, h] at hx
      split_ifs at hx with hpref
      have hpref_eq : prefixBits n x = List.ofFn z := beq_iff_eq.mp hpref
      have hlt : suffixIdx n x < E.rateConst * ℓ n := by
        by_contra hge
        have hdef : (E.enc w).getD (suffixIdx n x) false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hdef] at hx; exact Bool.false_ne_true hx
      refine Finset.mem_image.mpr ⟨suffixIdx n x, Finset.mem_range.mpr hlt, ?_⟩
      have hz_eq : (fun j : Fin n => x ⟨j.val, by unfold certDim; omega⟩) = z := by
        funext j
        have := congrArg (fun l => l[j.val]?) hpref_eq
        simp only [prefixBits, List.getElem?_take_of_lt j.isLt, List.getElem?_ofFn,
          show j.val < certDim E ℓ n by unfold certDim; omega, j.isLt, ↓reduceDIte,
          Option.some.injEq] at this
        exact this
      rw [← hz_eq]
      exact mkCertInput_prefix_suffix E ℓ n x
    calc (Finset.univ.filter fun x => certConcept E V ℓ n z x = true).card
        ≤ img.card := Finset.card_le_card hsub
      _ ≤ (Finset.range (E.rateConst * ℓ n)).card := Finset.card_image_le
      _ = E.rateConst * ℓ n := Finset.card_range _

theorem isClassSparse_certConceptClass (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) : IsClassSparse (certConceptClass E V ℓ) (fun n => E.rateConst * ℓ n) := by
  rintro n f ⟨z, rfl⟩
  exact isSparse_certConcept E V ℓ n z

/-! ### 2. Decision-tree and De Morgan circuit representations (`prop:cert_dt`) -/

/-- Explicit decision tree for `Cert_z` (`prop:cert_dt`). -/
@[expose] def certDecisionTree (E : EfficientBinaryECC) (ℓ : ℕ → ℕ) (n : ℕ)
    (z : List Bool) (wOpt : Option (List Bool)) : DecisionTree (Fin (certDim E ℓ n)) Bool :=
  match wOpt with
  | none => .leaf false
  | some w =>
    prefixMatchDT z (suffixLookupDT n (idxBits E ℓ n) 0 (E.enc w)) n (Nat.le_add_right ..)

/-- **Proposition `prop:cert_dt`** (`concept-class.tex:91-102`): every `Cert_z ∈ C_{L,V}` is
computed by a decision tree of internal node count at most `n + 2 * E.rateConst * ℓ n` (hence
total size `O(p(n))`). -/
theorem prop_cert_dt (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ)
    (n : ℕ) (z : Fin n → Bool) :
    (certDecisionTree E ℓ n (List.ofFn z) (lexFirstWitness V ℓ (List.ofFn z))).Computes
        (certConcept E V ℓ n z) ∧
      (certDecisionTree E ℓ n (List.ofFn z) (lexFirstWitness V ℓ (List.ofFn z))).nodeCount ≤
        n + 2 * E.rateConst * ℓ n := by
  constructor
  · intro x
    unfold certDecisionTree certConcept
    cases h : lexFirstWitness V ℓ (List.ofFn z) with
    | none => rfl
    | some w =>
      let x' : Fin (n + idxBits E ℓ n) → Bool := x
      change (prefixMatchDT (d := n + idxBits E ℓ n) (List.ofFn z)
        (suffixLookupDT n (idxBits E ℓ n) 0 (E.enc w)) n (Nat.le_add_right ..)).eval x' =
        if prefixBits n x == List.ofFn z then (E.enc w).getD (suffixIdx n x) false else false
      rw [eval_prefixMatchDT, eval_suffixLookupDT, Nat.zero_mul, Nat.zero_add]
      have heq : (∀ j : Fin n, x' ⟨j.val, by omega⟩ =
            (List.ofFn z).getD j.val false) ↔ prefixBits n x = List.ofFn z := by
        constructor
        · intro hall
          apply List.ext_getElem
          · simp only [prefixBits, List.length_take, List.length_ofFn]
            change min n (n + idxBits E ℓ n) = n
            omega
          · intro j hj1 hj2
            simp only [List.length_ofFn] at hj2
            have := hall ⟨j, hj2⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj2]),
              Option.getD_some, List.getElem_ofFn] at this
            simp only [prefixBits, List.getElem_take, List.getElem_ofFn]
            exact this
        · intro hpref j
          have := congrArg (fun l => l[j.val]?) hpref
          simp only [prefixBits, List.getElem?_take_of_lt j.isLt, List.getElem?_ofFn,
            show j.val < certDim E ℓ n by unfold certDim; omega, j.isLt, ↓reduceDIte,
            Option.some.injEq] at this
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.isLt]),
            Option.getD_some, List.getElem_ofFn]
          exact this
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (beq_iff_eq.mpr (heq.mp h1)) h2
      · exact absurd (heq.mpr (beq_iff_eq.mp h3)) h1
      · rfl
  · unfold certDecisionTree
    cases lexFirstWitness V ℓ (List.ofFn z) with
    | none => simp
    | some w =>
      change (prefixMatchDT (d := n + idxBits E ℓ n) (List.ofFn z)
        (suffixLookupDT n (idxBits E ℓ n) 0 (E.enc w)) n (Nat.le_add_right ..)).nodeCount ≤
        n + 2 * E.rateConst * ℓ n
      rw [nodeCount_prefixMatchDT, nodeCount_suffixLookupDT]
      have hpow := two_pow_idxBits_le E ℓ n
      rw [← Nat.mul_assoc] at hpow
      omega

/-! ### 3. Space-bounded-by-time helper for `ComputableInO` -/

/-- Any `ComputableInO f encIn encOut T S` machine visits at most `O(T)` work-tape cells and writes
an output of length at most `O(T)`, so it also satisfies `ComputableInO f encIn encOut T T`. -/
theorem computableInO_space_le_time {α β : Type*} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {T S : α → ℕ}
    (h : ComputableInO f encIn encOut T S) :
    ComputableInO f encIn encOut T T := by
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩ := h
  refine ⟨(k + 1) * (c + 1) + 1, ⟨k, State, hfin, tm, fun a => ?_⟩, fun a => ?_⟩
  · have ha := htm a
    obtain ⟨p, hhead, hhalt, hout, ht, -⟩ :=
      MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mp ha
    have hspace : p.space ≤ ((k + 1) * (c + 1) + 1) * (T a + 1) := by
      have h1 : p.space ≤ k * (p.length + 1) := by
        calc p.space = ∑ i : Fin k, (Finset.univ.image fun n : Fin (p.length + 1) =>
                (p n).workTapePos i).card := rfl
          _ ≤ ∑ _i : Fin k, (Finset.univ : Finset (Fin (p.length + 1))).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = k * (p.length + 1) := by simp
      have h2 : k * (p.length + 1) ≤ k * (c * (T a + 1) + 1) :=
        Nat.mul_le_mul_left k (Nat.add_le_add_right ht 1)
      nlinarith
    exact MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mpr
      ⟨p, hhead, hhalt, hout, ht.trans (by nlinarith), hspace⟩
  · have hlen := (htm a).length_output_le
    nlinarith

/-! ### 4. VC dimension and `O(1/ε)`-sample learner (`claim:vc-dimension`) -/

/-- **Claim `claim:vc-dimension`, Part 1** (`concept-class.tex:65-72`): whenever `n ≥ 1`, `ℓ n ≥ 1`,
and at least one `z ∈ {0, 1}^n` has an accepting witness under `V`, we have
`vcDim (C_{L,V} n) = 1`. -/
theorem vcDim_certConceptClass (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (hℓ : 0 < ℓ n)
    (hmem : ∃ z : Fin n → Bool, (lexFirstWitness V ℓ (List.ofFn z)).isSome) :
    PACLearning.vcDim (certConceptClass E V ℓ n) = 1 := by
  have hle1 : ∀ W : Finset (Fin (certDim E ℓ n) → Bool),
      SetShatters (certConceptClass E V ℓ n) ↑W → W.card ≤ 1 := by
    intro W hW
    by_contra hgt
    have h2 : 1 < W.card := by omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp h2
    -- Subset `{x₁, x₂}` must be realized by some `Cert_z`
    obtain ⟨c₁₁, ⟨z₁₁, rfl⟩, hc₁₁⟩ := hW {x₁, x₂} (fun x hx => by
      rcases hx with rfl | rfl <;> simp [hx₁, hx₂])
    have hx1_t : certConcept E V ℓ n z₁₁ x₁ = true := by
      have : x₁ ∈ certConcept E V ℓ n z₁₁ ⁻¹' {true} ∩ (W : Set _) := by rw [hc₁₁]; simp
      exact this.1
    have hx2_t : certConcept E V ℓ n z₁₁ x₂ = true := by
      have : x₂ ∈ certConcept E V ℓ n z₁₁ ⁻¹' {true} ∩ (W : Set _) := by rw [hc₁₁]; simp
      exact this.1
    have hp1 : prefixBits n x₁ = List.ofFn z₁₁ := by
      unfold certConcept at hx1_t
      cases hw : lexFirstWitness V ℓ (List.ofFn z₁₁) with
      | none => simp [hw] at hx1_t
      | some w =>
        simp only [hw] at hx1_t
        split_ifs at hx1_t with hp
        exact beq_iff_eq.mp hp
    -- Subset `{x₁}` must also be realized by some `Cert_{z₁₀}`
    obtain ⟨c₁₀, ⟨z₁₀, rfl⟩, hc₁₀⟩ := hW {x₁} (fun x hx => by rcases hx with rfl; exact hx₁)
    have hx1_t' : certConcept E V ℓ n z₁₀ x₁ = true := by
      have : x₁ ∈ certConcept E V ℓ n z₁₀ ⁻¹' {true} ∩ (W : Set _) := by rw [hc₁₀]; simp
      exact this.1
    have hx2_f' : certConcept E V ℓ n z₁₀ x₂ = false := by
      by_contra hnt
      have ht := Bool.eq_true_of_not_eq_false hnt
      have : x₂ ∈ certConcept E V ℓ n z₁₀ ⁻¹' {true} ∩ (W : Set _) := ⟨ht, hx₂⟩
      rw [hc₁₀] at this
      exact hne this.symm
    have hp1' : prefixBits n x₁ = List.ofFn z₁₀ := by
      unfold certConcept at hx1_t'
      cases hw : lexFirstWitness V ℓ (List.ofFn z₁₀) with
      | none => simp [hw] at hx1_t'
      | some w =>
        simp only [hw] at hx1_t'
        split_ifs at hx1_t' with hp
        exact beq_iff_eq.mp hp
    have hz_eq : z₁₀ = z₁₁ := List.ofFn_injective (hp1'.symm.trans hp1)
    subst hz_eq
    exact Bool.false_ne_true (hx2_f'.symm.trans hx2_t)
  have hge1 : 1 ≤ PACLearning.vcDim (certConceptClass E V ℓ n) := by
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hz
    have hw_len : w.length = ℓ n := by
      simpa using (lexFirstWitness_eq_some_iff.mp hw).1
    obtain ⟨i, hi, hbit⟩ := List.mem_iff_getElem.mp (E.exists_true_enc w (by omega))
    have hi_lt : i < 2 ^ idxBits E ℓ n := by
      rw [E.enc_length, hw_len] at hi
      exact hi.trans (lt_two_pow_idxBits E ℓ n)
    set x₀ := mkCertInput E ℓ n z i
    -- Flip bit 0 of `z` to obtain `z' ≠ z`, so `Cert_{z'}(x₀) = false`
    let z' : Fin n → Bool := fun j => if j.val = 0 then !(z j) else z j
    have hz_ne : List.ofFn z ≠ List.ofFn z' := by
      intro heq
      have h0 := congrArg (fun l => l[0]?) heq
      simp only [List.getElem?_ofFn, show 0 < n by omega, ↓reduceDIte, Option.some.injEq, z',
        ↓reduceIte] at h0
      cases z ⟨0, by omega⟩ <;> simp at h0
    have hshat : SetShatters (certConceptClass E V ℓ n) ({x₀} : Finset _) := by
      intro W' hW'
      simp only [Finset.coe_singleton, Set.subset_singleton_iff_eq] at hW'
      rcases hW' with rfl | rfl
      · refine ⟨certConcept E V ℓ n z', ⟨z', rfl⟩, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_singleton,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro htrue rfl
        unfold certConcept at htrue
        cases hw' : lexFirstWitness V ℓ (List.ofFn z') with
        | none => simp [hw'] at htrue
        | some w' =>
          dsimp only [x₀] at htrue
          simp only [hw', prefixBits_mkCertInput E ℓ n z hi_lt] at htrue
          rw [beq_false_of_ne hz_ne] at htrue
          exact Bool.false_ne_true htrue
      · refine ⟨certConcept E V ℓ n z, ⟨z, rfl⟩, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_singleton,
          and_iff_right_iff_imp]
        rintro rfl
        rw [certConcept_mkCertInput_of_some E V ℓ hw hi_lt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some, hbit]
    have hbdd : HasFiniteVCDim (certConceptClass E V ℓ n) :=
      hasFiniteVCDim_iff.mpr ⟨1, hle1⟩
    exact le_csSup hbdd ⟨{x₀}, Finset.card_singleton x₀, hshat⟩
  have hle_sup : PACLearning.vcDim (certConceptClass E V ℓ n) ≤ 1 := by
    refine csSup_le ⟨0, ?_⟩ ?_
    · have h0 : SetShatters (certConceptClass E V ℓ n) (∅ : Set (Fin (certDim E ℓ n) → Bool)) := by
        intro W' hW'
        have : W' = ∅ := Set.subset_empty_iff.mp hW'
        subst this
        exact ⟨certConcept E V ℓ n (fun _ => false), ⟨fun _ => false, rfl⟩, by simp⟩
      exact ⟨∅, rfl, by simpa using h0⟩
    · rintro m ⟨W, rfl, hW⟩
      exact hle1 W hW
  omega

private def vcHypDec : Decoder (encOption (encPair encBits encBits)) :=
  .option (.pair .bits .bits)

private def vcFindPos (S : List (List Bool × Bool)) : Option (List Bool) :=
  (S.find? fun e => e.2).map Prod.fst

private def vcEvalFn (inp : (ℕ × List Bool) × List Bool) : Bool :=
  let n := inp.1.1
  match vcHypDec.decode inp.1.2 with
  | none => false
  | some zcw =>
    if inp.2.take n == zcw.1 then
      zcw.2.getD (BitString.binaryValue (inp.2.drop n)) false
    else false

private theorem computableInDegree_vcFindPos :
    ComputableInDegree vcFindPos encSample (encOption encBits) 2 1 := by
  have htest : ComputableInDegree (fun q : Bool × (List Bool × Bool) => q.2.2)
      (encPair encBool encExample) encBool 1 1 :=
    ((ComputableInDegree.snd encBits encBool).comp
      (ComputableInDegree.snd encBool encExample)).mono
  have hf := ComputableInDegree.findWith htest
    (ComputableInDegree.const (encIn := encSample) false)
    (ComputableInDegree.of_eq (f := id) (encIn := encSample) (encMid := encSample) fun _ => rfl)
  have hmap : ComputableInDegree (Option.map (Prod.fst : List Bool × Bool → List Bool))
      (encOption encExample) (encOption encBits) 1 1 := by
    have hsomeF := ComputableInDegree.isSome encExample
    have hget := (ComputableInDegree.fst encBits encBool).comp
      (ComputableInDegree.optionGetD encExample ([], false))
    have hsome := (ComputableInDegree.optionSome (enc₁ := encBits) (enc := encOption encBits)).comp
      hget
    have hsubT : ComputableInDegree Subtype.val
        ((Function.Embedding.subtype (fun o : Option (List Bool × Bool) => o.isSome = true)).trans
          (encOption encExample)) (encOption encExample) 1 1 :=
      ComputableInDegree.of_eq fun _ => rfl
    have hsubF : ComputableInDegree Subtype.val
        ((Function.Embedding.subtype (fun o : Option (List Bool × Bool) => o.isSome = false)).trans
          (encOption encExample)) (encOption encExample) 1 1 :=
      ComputableInDegree.of_eq fun _ => rfl
    exact ((hsomeF.ite (hsome.comp hsubT)
      ((ComputableInDegree.const (encIn := encOption encExample)
        (encMid := encOption encBits) none).comp hsubF)).of_enc_eq fun o => by
      cases o <;> rfl).mono
  exact (hmap.comp hf).mono

private theorem computableInPolyTime_vcEvalFn :
    ComputableInPolyTime vcEvalFn encEvalIn encBool := by
  let E := encEvalIn
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) E encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have hh : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) E encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) E encBits :=
    ComputableInPolyTime.snd _ _
  have hdec := vcHypDec.computableInPolyTime.comp hh
  have hisSome : ComputableInPolyTime (fun p => (vcHypDec.decode p.1.2).isSome) E encBool :=
    (ComputableInDegree.isSome (encPair encBits encBits)).computableInPolyTime.comp hdec
  have hzcw := (ComputableInDegree.optionGetD (encPair encBits encBits) ([], []))
    |>.computableInPolyTime.comp hdec
  have hz' := (ComputableInPolyTime.fst encBits encBits).comp hzcw
  have hcw' := (ComputableInPolyTime.snd encBits encBits).comp hzcw
  have hpref := ComputableInPolyTime.bitsTakeWithInput hx hn
  have hdrop := ComputableInPolyTime.bitsDropWithInput hx hn
  have hidx := ComputableInPolyTime.bitsBoundedBinaryValue.comp
    (((ComputableInPolyTime.encoding_length encBits).comp hcw').prod hdrop)
  have hget := ComputableInPolyTime.bitsGetDWithInput hcw' hidx false
  have hmatch := ComputableInPolyTime.beq hpref hz'
  refine (ComputableInPolyTime.ite hisSome
    (ComputableInPolyTime.ite hmatch hget (ComputableInPolyTime.const false))
    (ComputableInPolyTime.const false)).of_enc_eq fun p => ?_
  congr 1
  simp only [vcEvalFn, Function.comp_apply]
  cases h : vcHypDec.decode p.1.2 with
  | none => simp
  | some zcw =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, encBits_apply]
    split_ifs with hp
    · rw [BitString.boundedBinaryValue_eq]
      by_cases hlt : BitString.binaryValue (p.2.drop p.1.1) < zcw.2.length
      · rw [Nat.min_eq_right hlt.le]
      · have hmin : min zcw.2.length (BitString.binaryValue (p.2.drop p.1.1)) = zcw.2.length :=
          Nat.min_eq_left (by omega)
        rw [hmin, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    · rfl

private def vcLearnFn (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ)
    (inp : (ℕ × List (List Bool × Bool)) × List Bool) : List Bool :=
  match vcFindPos inp.1.2 with
  | none => encOption (encPair encBits encBits) none
  | some x =>
    let z := x.take inp.1.1
    match lexFirstWitness V ℓ z with
    | none => encOption (encPair encBits encBits) none
    | some w => encOption (encPair encBits encBits) (some (z, E.enc w))

private def vcLearner (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool) (ℓ : ℕ → ℕ)
    (m0 : ℕ) : CompPACLearner (certDim E ℓ) where
  samples := fun _ => m0
  coins := fun _ => 0
  learn := vcLearnFn E V ℓ
  evalHyp := vcEvalFn

private theorem vcLearner_learnsPAC (E : EfficientBinaryECC) (V : List Bool × List Bool → Bool)
    (ℓ : ℕ → ℕ) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    (vcLearner E V ℓ ⌈Real.log δ⁻¹ / ε⌉₊).LearnsPAC (certConceptClass E V ℓ) ε δ := by
  classical
  set m0 : ℕ := ⌈Real.log δ⁻¹ / ε⌉₊
  set alg := vcLearner E V ℓ m0
  rintro n D f ⟨z, rfl⟩
  have hdet : alg.failProb n D (certConcept E V ℓ n z) ε =
      (PMF.pi (fun _ : Fin m0 => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D (certConcept E V ℓ n z)
          (alg.hyp n (certConcept E V ℓ n z) xs default)} := by
    rw [alg.failProb_eq_sum]
    change ∑ r : Fin 0 → Bool, ((2 : ℝ≥0∞) ^ 0)⁻¹ *
        (PMF.pi (fun _ : Fin m0 => D)).toOuterMeasure
          {xs | ENNReal.ofReal ε < conceptError D (certConcept E V ℓ n z)
            (alg.hyp n (certConcept E V ℓ n z) xs r)} = _
    simp only [pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
    rfl
  rw [hdet]
  have hpos_exact : ∀ (xs : Fin m0 → Fin (certDim E ℓ n) → Bool),
      (∃ i : Fin m0, certConcept E V ℓ n z (xs i) = true) →
      alg.hyp n (certConcept E V ℓ n z) xs default = certConcept E V ℓ n z := by
    rintro xs ⟨i0, hi0⟩
    have hfp_some : (vcFindPos (alg.sampleList n (certConcept E V ℓ n z) xs)).isSome := by
      rw [vcFindPos, Option.isSome_map, Option.isSome_iff_ne_none, ne_eq, List.find?_eq_none]
      push Not
      refine ⟨(List.ofFn (xs i0), true), ?_, rfl⟩
      exact (CompPACLearner.mem_sampleList_iff alg n (certConcept E V ℓ n z) xs _).mpr
        ⟨i0, by simp [hi0]⟩
    obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp hfp_some
    simp only [vcFindPos, Option.map_eq_some_iff] at hx0
    obtain ⟨⟨x0', b0⟩, hfind, rfl⟩ := hx0
    have hmem_S := List.mem_of_find?_eq_some hfind
    have hb0 : b0 = true := List.find?_some hfind
    subst hb0
    obtain ⟨j0, hj0⟩ := (CompPACLearner.mem_sampleList_iff alg n (certConcept E V ℓ n z) xs _).mp
      hmem_S
    have hx0'_eq : x0' = List.ofFn (xs j0) := congrArg Prod.fst hj0.symm
    have htrue_j0 : certConcept E V ℓ n z (xs j0) = true := congrArg Prod.snd hj0
    have hz_take : x0'.take n = List.ofFn z := by
      rw [hx0'_eq]
      unfold certConcept at htrue_j0
      cases hw : lexFirstWitness V ℓ (List.ofFn z) with
      | none => simp [hw] at htrue_j0
      | some w =>
        simp only [hw] at htrue_j0
        split_ifs at htrue_j0 with hp
        exact beq_iff_eq.mp hp
    have hw_some : (lexFirstWitness V ℓ (List.ofFn z)).isSome := by
      unfold certConcept at htrue_j0
      cases hw : lexFirstWitness V ℓ (List.ofFn z) with
      | none => simp [hw] at htrue_j0
      | some w => simp
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hw_some
    funext x
    have hfp_eq : vcFindPos (alg.sampleList n (certConcept E V ℓ n z) xs) = some x0' := by
      simp [vcFindPos, hfind]
    change vcEvalFn ((n, vcLearnFn E V ℓ ((n, alg.sampleList n (certConcept E V ℓ n z) xs),
      List.ofFn (default : Fin 0 → Bool))), List.ofFn x) = certConcept E V ℓ n z x
    simp only [vcLearnFn, hfp_eq, hz_take, hw, vcEvalFn, vcHypDec.decode_enc, certConcept]
    rfl
  by_cases hsmall : conceptError D (certConcept E V ℓ n z) (fun _ => false) ≤ ENNReal.ofReal ε
  · have hempty : {xs : Fin m0 → Fin (certDim E ℓ n) → Bool |
        ENNReal.ofReal ε < conceptError D (certConcept E V ℓ n z)
          (alg.hyp n (certConcept E V ℓ n z) xs default)} = ∅ := by
      ext xs
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      by_cases hex : ∃ i : Fin m0, certConcept E V ℓ n z (xs i) = true
      · rw [hpos_exact xs hex, conceptError_self]; exact zero_le
      · have hfp_none : vcFindPos (alg.sampleList n (certConcept E V ℓ n z) xs) = none := by
          simp only [vcFindPos, Option.map_eq_none_iff, List.find?_eq_none]
          intro e he
          obtain ⟨i, rfl⟩ :=
            (CompPACLearner.mem_sampleList_iff alg n (certConcept E V ℓ n z) xs _).mp he
          by_contra ht
          exact hex ⟨i, Bool.eq_true_of_not_eq_false (by simpa using ht)⟩
        have hconst : alg.hyp n (certConcept E V ℓ n z) xs default = fun _ => false := by
          funext x
          change vcEvalFn ((n, vcLearnFn E V ℓ ((n, alg.sampleList n (certConcept E V ℓ n z) xs),
            List.ofFn (default : Fin 0 → Bool))), List.ofFn x) = false
          simp only [vcLearnFn, hfp_none, vcEvalFn, vcHypDec.decode_enc]
        rw [hconst]; exact hsmall
    rw [hempty]; simp
  · have hgt : ENNReal.ofReal ε < conceptError D (certConcept E V ℓ n z) (fun _ => false) :=
      lt_of_not_ge hsmall
    have hsub : {xs : Fin m0 → Fin (certDim E ℓ n) → Bool |
        ENNReal.ofReal ε < conceptError D (certConcept E V ℓ n z)
          (alg.hyp n (certConcept E V ℓ n z) xs default)} ⊆
        {xs : Fin m0 → Fin (certDim E ℓ n) → Bool |
          ∀ i : Fin m0, certConcept E V ℓ n z (xs i) = false} := by
      intro xs hxs i
      by_contra hnf
      rw [Set.mem_ofPred_eq, hpos_exact xs ⟨i, Bool.eq_true_of_not_eq_false hnf⟩,
        conceptError_self] at hxs
      exact not_lt_of_ge zero_le hxs
    refine (OuterMeasure.mono _ hsub).trans ?_
    change (PMF.pi (fun _ : Fin m0 => D)).toOuterMeasure
        {xs | ∀ i : Fin m0, certConcept E V ℓ n z (xs i) = false} ≤ ENNReal.ofReal δ
    set Df : Measure ((Fin (certDim E ℓ n) → Bool) × Bool) :=
      (D.map fun x => (x, certConcept E V ℓ n z x)).toMeasure
    have : IsProbabilityMeasure Df := PMF.toMeasure.isProbabilityMeasure _
    have hpi : Measure.pi (fun _ : Fin m0 => Df) =
        ((PMF.pi (fun _ : Fin m0 => D)).map
          (fun xs i => (xs i, certConcept E V ℓ n z (xs i)))).toMeasure := by
      rw [← PMF.toMeasure_pi (fun _ : Fin m0 => D.map fun x => (x, certConcept E V ℓ n z x))]
      exact congrArg PMF.toMeasure
        (PMF.pi_map (fun _ : Fin m0 => D) (fun _ x => (x, certConcept E V ℓ n z x)))
    have heq_m :
        (PMF.pi (fun _ : Fin m0 => D)).toOuterMeasure
          {xs | ∀ i : Fin m0, certConcept E V ℓ n z (xs i) = false} =
        Measure.pi (fun _ : Fin m0 => Df)
          {S : LabeledSample (Fin (certDim E ℓ n) → Bool) Bool m0 |
            ∀ i, (fun _ => false) (S i).1 = (S i).2} := by
      rw [hpi, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
        PMF.toOuterMeasure_map_apply]
      congr 1; ext xs
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, eq_comm]
    rw [heq_m, measure_pi_forall_apply_eq_eq_pow Df
      (h := (fun _ : Fin (certDim E ℓ n) → Bool => false)) (Set.to_countable _).measurableSet m0]
    rw [conceptError_eq_pacError] at hgt
    have hpow_le : (1 - PACLearning.error Df (fun _ => false)) ^ m0 ≤
        (1 - ENNReal.ofReal ε) ^ m0 := by gcongr
    refine hpow_le.trans ?_
    have hm_ineq : Real.log (1 : ℕ) + Real.log δ⁻¹ ≤ ε * (m0 : ℝ) := by
      simp only [Nat.cast_one, Real.log_one, zero_add]
      rw [mul_comm, ← div_le_iff₀ hε0]
      exact Nat.le_ceil _
    simpa only [Nat.cast_one, one_mul] using
      natCast_mul_one_sub_ofReal_pow_le hε0.le hδ0 hm_ineq

private theorem computableInO_vcLearnFn {ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    (E : EfficientBinaryECC) {Tℓ : List Bool → ℕ} {Tv : List Bool × List Bool → ℕ}
    {T_ver : List Bool × ℕ → ℕ} {de ee : ℕ}
    (hℓ_inO : ComputableInO (fun a : List Bool => ℓ (encBits a).length) encBits encUnary Tℓ Tℓ)
    (hV_inO : ComputableInO V (encPair encBits encBits) encBool Tv Tv)
    (henc_deg : ComputableInDegree E.enc encBits encBits de ee)
    (hT_ver_le : ∀ q w, w.length = q.2 → Tv (q.1, w) ≤ T_ver q) :
    let L_in (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ := (encLearnIn inp).length
    let zOf (inp : (ℕ × List (List Bool × Bool)) × List Bool) : List Bool :=
      ((vcFindPos inp.1.2).getD []).take inp.1.1
    let T_learn (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ :=
      if (vcFindPos inp.1.2).isNone then (L_in inp + 1) ^ 2
      else (L_in inp + 1) ^ 2 + Tℓ (zOf inp) +
        (2 ^ ℓ (zOf inp).length + 1) *
          ((zOf inp).length + (ℓ (zOf inp).length + 2) ^ 2 +
            T_ver (zOf inp, ℓ (zOf inp).length)) +
        (ℓ (zOf inp).length + 1) ^ de
    ComputableInO (vcLearnFn E V ℓ) encLearnIn encBits T_learn T_learn := by
  intro L_in zOf T_learn
  have hfindW := computableInO_findFirstWitness (C := List Bool) (encC := encBits) hV_inO
    (T := T_ver) (S := T_ver) hT_ver_le hT_ver_le
  let T_search (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ :=
    (L_in inp + 1) ^ 2 + Tℓ (zOf inp) +
      (2 ^ ℓ (zOf inp).length + 1) *
        ((zOf inp).length + (ℓ (zOf inp).length + 2) ^ 2 + T_ver (zOf inp, ℓ (zOf inp).length))
  have hn_inO : ComputableInO (fun inp : (ℕ × List (List Bool × Bool)) × List Bool => inp.1.1)
      encLearnIn encUnary L_in L_in :=
    (ComputableInO.fst encUnary encSample).comp_linear (ComputableInO.fst _ _)
  have hS_inO : ComputableInO (fun inp : (ℕ × List (List Bool × Bool)) × List Bool => inp.1.2)
      encLearnIn encSample L_in L_in :=
    (ComputableInO.snd encUnary encSample).comp_linear (ComputableInO.fst _ _)
  have hpos_inO : ComputableInO (fun inp => vcFindPos inp.1.2) encLearnIn (encOption encBits)
      (fun inp => (L_in inp + 1) ^ 2) (fun inp => (L_in inp + 1) ^ 2) := by
    refine (computableInDegree_vcFindPos.inO.comp hS_inO).mono 2 (fun inp => ?_) (fun inp => ?_)
    · have hle : (encSample inp.1.2).length ≤ L_in inp := by
        simp only [L_in, length_encLearnIn]; omega
      nlinarith
    · have hle : (encSample inp.1.2).length ≤ L_in inp := by
        simp only [L_in, length_encLearnIn]; omega
      nlinarith
  have hpos_none := ComputableInO.optionIsNone hpos_inO
  have hz_inO : ComputableInO zOf encLearnIn encBits
      (fun inp => (L_in inp + 1) ^ 2) (fun inp => (L_in inp + 1) ^ 2) := by
    have hraw := ComputableInDegree.bitsTake.inO_one.comp_linear
      (((ComputableInDegree.optionGetD encBits []).inO_one.comp_linear hpos_inO).prod hn_inO)
    exact hraw.mono 2 (fun inp => by nlinarith) (fun inp => by nlinarith)
  have hq_inO : ComputableInO (fun inp => ℓ (zOf inp).length) encLearnIn encUnary
      (fun inp => (L_in inp + 1) ^ 2 + Tℓ (zOf inp))
      (fun inp => (L_in inp + 1) ^ 2 + Tℓ (zOf inp)) :=
    (hℓ_inO.comp hz_inO).of_enc_eq fun _ => rfl
  have hwOpt_inO : ComputableInO (fun inp => lexFirstWitness V ℓ (zOf inp))
      encLearnIn (encOption encBits) T_search T_search := by
    have hraw := computableInO_space_le_time (hfindW.comp (hz_inO.prod hq_inO))
    refine (hraw.mono 4 (fun inp => ?_) (fun inp => ?_)).of_enc_eq fun _ => rfl
    · simp only [encBits_apply, T_search]; omega
    · simp only [encBits_apply, T_search]; omega
  have hw_none := ComputableInO.optionIsNone hwOpt_inO
  have hw_get := (ComputableInDegree.optionGetD encBits []).inO_one.comp_linear hwOpt_inO
  have hcw_inO : ComputableInO (fun inp => E.enc ((lexFirstWitness V ℓ (zOf inp)).getD []))
      encLearnIn encBits
      (fun inp => T_search inp + (ℓ (zOf inp).length + 1) ^ de)
      (fun inp => T_search inp + (ℓ (zOf inp).length + 1) ^ de) := by
    have hraw := computableInO_space_le_time (henc_deg.inO.comp hw_get)
    have hle_w : ∀ inp,
        (encBits ((lexFirstWitness V ℓ (zOf inp)).getD [])).length ≤ ℓ (zOf inp).length := by
      intro inp
      simp only [encBits_apply]
      cases hw : lexFirstWitness V ℓ (zOf inp) with
      | none => simp
      | some w => exact (lexFirstWitness_eq_some_iff.mp hw).1.le
    refine hraw.mono 2 (fun inp => ?_) (fun inp => ?_)
    · have hp := Nat.pow_le_pow_left (Nat.add_le_add_right (hle_w inp) 1) de
      simp only [Function.comp_apply]; omega
    · have hp := Nat.pow_le_pow_left (Nat.add_le_add_right (hle_w inp) 1) de
      simp only [Function.comp_apply]; omega
  have hsome_res : ComputableInO
      (fun inp => some (zOf inp, E.enc ((lexFirstWitness V ℓ (zOf inp)).getD [])))
      encLearnIn (encOption (encPair encBits encBits))
      (fun inp => T_search inp + (ℓ (zOf inp).length + 1) ^ de)
      (fun inp => T_search inp + (ℓ (zOf inp).length + 1) ^ de) := by
    have hraw := computableInO_space_le_time
      (ComputableInO.some'.comp_linear (hz_inO.prod hcw_inO))
    exact hraw.mono 4 (fun inp => by dsimp only [T_search]; omega)
      (fun inp => by dsimp only [T_search]; omega)
  have hnone_res := ComputableInO.const (encIn := encLearnIn)
    (encMid := encOption (encPair encBits encBits)) (none : Option (List Bool × List Bool))
  have hinner : ComputableInO
      (fun inp => if (lexFirstWitness V ℓ (zOf inp)).isNone then none
        else some (zOf inp, E.enc ((lexFirstWitness V ℓ (zOf inp)).getD [])))
      encLearnIn (encOption (encPair encBits encBits))
      (fun inp => T_search inp + (ℓ (zOf inp).length + 1) ^ de)
      (fun inp => T_search inp + (ℓ (zOf inp).length + 1) ^ de) := by
    have hraw := computableInO_space_le_time (hw_none.ite hnone_res hsome_res)
    refine hraw.mono 4 (fun inp => ?_) (fun inp => ?_)
    · have hL : (encLearnIn inp).length ≤ ((encLearnIn inp).length + 1) ^ 2 := by nlinarith
      dsimp only [T_search, L_in]; split_ifs <;> omega
    · have hL : (encLearnIn inp).length ≤ ((encLearnIn inp).length + 1) ^ 2 := by nlinarith
      dsimp only [T_search, L_in]; split_ifs <;> omega
  have houter := computableInO_space_le_time (hpos_none.ite hnone_res hinner)
  refine (houter.mono 4 (fun inp => ?_) (fun inp => ?_)).of_enc_eq fun inp => ?_
  · have hL : (encLearnIn inp).length ≤ ((encLearnIn inp).length + 1) ^ 2 := by nlinarith
    dsimp only [T_learn, T_search, L_in]; split_ifs <;> omega
  · have hL : (encLearnIn inp).length ≤ ((encLearnIn inp).length + 1) ^ 2 := by nlinarith
    dsimp only [T_learn, T_search, L_in]; split_ifs <;> omega
  · simp only [vcLearnFn, encBits_apply]
    cases hfp : vcFindPos inp.1.2 with
    | none => simp
    | some x =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, zOf, hfp, Option.getD_some]
      cases hw : lexFirstWitness V ℓ (x.take inp.1.1) with
      | none => simp
      | some w => simp

/-- **Claim `claim:vc-dimension`, Part 2** (`concept-class.tex:65-78`): for every `ε ∈ (0, 1]` and
`δ ∈ (0, 1)`, `C_{L,V}` is PAC-learnable to error `ε` and confidence `1 - δ` using
`⌈Real.log (1 / δ) / ε⌉₊` samples (`O(1 / ε)`, independent of `n`) in time
`O((t(n) + 1) * 2 ^ (c * p(n) + c))` (`O(t(n)) * 2^{O(p(n))}`). -/
theorem claim_vc_dimension_learner {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L)
    (hp_ge : ∀ n, n ≤ p n) (hpt : ∀ n, p n ≤ t n)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    ∃ (alg : CompPACLearner (certDim E ℓ)) (c : ℕ),
      (∀ n, alg.samples n = ⌈Real.log δ⁻¹ / ε⌉₊) ∧
      alg.RunsInTime (fun n => (t n + 1) * 2 ^ (c * p n + c)) ∧
      alg.LearnsPAC (certConceptClass E V ℓ) ε δ := by
  classical
  obtain ⟨Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ_inO_raw, hV_inO_raw, hℓ_le, htime, -⟩ := hV
  have hℓ_inO : ComputableInO (fun a : List Bool => ℓ (encBits a).length) encBits encUnary Tℓ Tℓ :=
    computableInO_space_le_time hℓ_inO_raw
  have hV_inO : ComputableInO V (encPair encBits encBits) encBool Tv Tv :=
    computableInO_space_le_time hV_inO_raw
  obtain ⟨de, ee, henc_deg⟩ := E.enc_poly.exists_degree
  obtain ⟨dEv, _, hev_deg⟩ := computableInPolyTime_vcEvalFn.exists_degree
  let m0 : ℕ := ⌈Real.log δ⁻¹ / ε⌉₊
  let alg : CompPACLearner (certDim E ℓ) := vcLearner E V ℓ m0
  let T_ver : List Bool × ℕ → ℕ := fun q =>
    if q.2 = ℓ q.1.length then ct * t q.1.length + ct
    else Finset.univ.sup fun w : BitString q.2 => Tv (q.1, List.ofFn w)
  have hT_ver_le : ∀ q w, w.length = q.2 → Tv (q.1, w) ≤ T_ver q := fun q w hw => by
    dsimp only [T_ver]
    split_ifs with hq
    · have h1 := htime q.1 w (hw.trans hq)
      simp only [encBits_apply] at h1; omega
    · have hw' : w = List.ofFn (fun i : Fin q.2 => w[i.val]'(by omega)) :=
        List.ext_getElem (by simp [hw]) fun i _ _ => by simp
      conv_lhs => rw [hw']
      exact Finset.le_sup (f := fun u : BitString q.2 => Tv (q.1, List.ofFn u))
        (Finset.mem_univ _)
  let L_in (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ := (encLearnIn inp).length
  let zOf (inp : (ℕ × List (List Bool × Bool)) × List Bool) : List Bool :=
    ((vcFindPos inp.1.2).getD []).take inp.1.1
  let T_learn (inp : (ℕ × List (List Bool × Bool)) × List Bool) : ℕ :=
    if (vcFindPos inp.1.2).isNone then (L_in inp + 1) ^ 2
    else (L_in inp + 1) ^ 2 + Tℓ (zOf inp) +
      (2 ^ ℓ (zOf inp).length + 1) *
        ((zOf inp).length + (ℓ (zOf inp).length + 2) ^ 2 + T_ver (zOf inp, ℓ (zOf inp).length)) +
      (ℓ (zOf inp).length + 1) ^ de
  have hlearn_inO : ComputableInO alg.learn encLearnIn encBits T_learn T_learn :=
    computableInO_vcLearnFn E hℓ_inO hV_inO henc_deg hT_ver_le
  -- Assemble explicit exponential runtime constant `c`
  let c : ℕ := cp + de + 3 * dEv + 6
  have hpoly_le_exp : ∀ (a k : ℕ), (a + 1) ^ k ≤ 2 ^ (k * a + k) := fun a k => by
    have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.le_of_lt (Nat.lt_two_pow_self.trans_le' (by omega))
    calc (a + 1) ^ k ≤ (2 ^ (a + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ ((a + 1) * k) := (pow_mul 2 (a + 1) k).symm
      _ = 2 ^ (k * a + k) := by ring_nf
  have hRuns : alg.RunsInTime (fun n => (t n + 1) * 2 ^ (c * p n + c)) := by
    have hcoins_inO : ComputableInO alg.coins encUnary encUnary (fun n => (encUnary n).length)
        (fun n => (encUnary n).length) :=
      ComputableInO.const (encIn := encUnary) (encMid := encUnary) 0
    obtain ⟨M, hM_def⟩ :
        ∃ M, M = 64 * ((m0 + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1)) + 64 := ⟨_, rfl⟩
    obtain ⟨K, hK_def⟩ : ∃ K, K = 64 * M ^ (de + dEv + 3) + 64 := ⟨_, rfl⟩
    have hM1 : 1 ≤ M := by omega
    have hK_ge_Mpow : ∀ r ≤ de + dEv + 3, 64 * M ^ r ≤ K := fun r hr => by
      have hp : M ^ r ≤ M ^ (de + dEv + 3) := Nat.pow_le_pow_right hM1 hr
      omega
    have hpow_mon : ∀ {a b : ℕ}, a ≤ c → b ≤ c → ∀ n, 2 ^ (a * p n + b) ≤ 2 ^ (c * p n + c) := by
      intro a b ha hb n
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    set P4 := (m0 + 1) * (E.rateConst + 1) * (cp + 1) * (ct + 1)
    have hP4_M : 64 * P4 + 64 = M := hM_def.symm
    have hm0_M : m0 + 1 ≤ M := by
      have h1 : m0 + 1 ≤ P4 := by
        have hpos : 0 < (E.rateConst + 1) * ((cp + 1) * (ct + 1)) := by positivity
        simpa only [P4, Nat.mul_assoc] using Nat.le_mul_of_pos_right (m0 + 1) hpos
      omega
    have hcp_M : cp + 1 ≤ M := by
      have h1 : cp + 1 ≤ P4 := by
        have hpos : 0 < (m0 + 1) * (E.rateConst + 1) * (ct + 1) := by positivity
        calc cp + 1 ≤ (cp + 1) * ((m0 + 1) * (E.rateConst + 1) * (ct + 1)) :=
              Nat.le_mul_of_pos_right _ hpos
          _ = P4 := by dsimp only [P4]; ring
      omega
    have hct_M : ct + 1 ≤ M := by
      have h1 : ct + 1 ≤ P4 := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have hEcp_M : 4 * ((E.rateConst + 1) * (cp + 1)) ≤ M := by
      have h1 : (E.rateConst + 1) * (cp + 1) ≤ P4 := by
        calc (E.rateConst + 1) * (cp + 1)
            ≤ ((E.rateConst + 1) * (cp + 1)) * ((m0 + 1) * (ct + 1)) :=
              Nat.le_mul_of_pos_right _ (by positivity)
          _ = P4 := by dsimp only [P4]; ring
      omega
    have hmEcp_M : 32 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) + 64 ≤ M := by
      have h1 : (m0 + 1) * (E.rateConst + 1) * (cp + 1) ≤ P4 :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h2 : 32 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) =
          32 * ((m0 + 1) * (E.rateConst + 1) * (cp + 1)) := by ring
      omega
    have hMK : M ≤ K := by
      have := hK_ge_Mpow 1 (by omega); simp only [pow_one] at this; omega
    have hdim_bound : ∀ n, certDim E ℓ n ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := fun n => by
      have hsz : idxBits E ℓ n ≤ E.rateConst * ℓ n := Nat.size_le.mpr Nat.lt_two_pow_self
      have hmul : E.rateConst * ℓ n ≤ E.rateConst * (cp * p n + cp) :=
        Nat.mul_le_mul_left _ (hℓ_le n)
      have hpn : n ≤ p n := hp_ge n
      have hexp : (E.rateConst + 1) * (cp + 1) * (p n + 1) =
          E.rateConst * cp * p n + E.rateConst * cp + E.rateConst * p n + E.rateConst +
            cp * p n + cp + p n + 1 := by ring
      unfold certDim; nlinarith
    have hlen_hyp_fn : ∀ n S r, (∀ e ∈ S, e.1.length = certDim E ℓ n) →
        (alg.learn ((n, S), r)).length ≤ M * (p n + 1) := by
      intro n S r hdimS
      simp only [alg, vcLearner, vcLearnFn]
      cases hfp : vcFindPos S with
      | none => simp only [encOption_none, List.length_nil]; exact Nat.zero_le _
      | some x0 =>
        dsimp only
        have hmem_S : ∃ b, (x0, b) ∈ S := by
          simp only [vcFindPos, Option.map_eq_some_iff] at hfp
          obtain ⟨⟨x', b⟩, hfind, rfl⟩ := hfp
          exact ⟨b, List.mem_of_find?_eq_some hfind⟩
        obtain ⟨b0, hb0⟩ := hmem_S
        have hx0_len : x0.length = certDim E ℓ n := hdimS (x0, b0) hb0
        have hz_len : (x0.take n).length = n := by
          rw [List.length_take, hx0_len]; unfold certDim; omega
        cases hw : lexFirstWitness V ℓ (x0.take n) with
        | none => simp only [encOption_none, List.length_nil]; exact Nat.zero_le _
        | some w =>
          have hw_len : w.length = ℓ n := by
            have := (lexFirstWitness_eq_some_iff.mp hw).1; rwa [hz_len] at this
          simp only [encOption_some, length_encPair, encBits_apply, List.length_cons,
            hz_len, E.enc_length, hw_len]
          have hℓn := hℓ_le n
          have hpn := hp_ge n
          have h1 : E.rateConst * ℓ n ≤ E.rateConst * (cp * p n + cp) :=
            Nat.mul_le_mul_left _ hℓn
          have hexp : (E.rateConst + 1) * (cp + 1) * (p n + 1) =
              E.rateConst * cp * p n + E.rateConst * cp + E.rateConst * p n + E.rateConst +
                cp * p n + cp + p n + 1 := by ring
          have h2 : 2 * n + 1 + E.rateConst * ℓ n + 1 ≤
              4 * ((E.rateConst + 1) * (cp + 1) * (p n + 1)) := by
            nlinarith
          have h4 : 4 * ((E.rateConst + 1) * (cp + 1)) * (p n + 1) ≤ M * (p n + 1) :=
            Nat.mul_le_mul_right _ hEcp_M
          nlinarith
    refine ⟨K, _, _, _, _, _, _, hcoins_inO, hlearn_inO, hev_deg.inO, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      have h1 : 1 ≤ (t n + 1) * 2 ^ (c * p n + c) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
      have hmK : m0 ≤ K := by omega
      exact hmK.trans ((Nat.le_mul_of_pos_right K h1).trans (Nat.le_add_right ..))
    · intro n; exact Nat.zero_le _
    · intro n
      simp only [encUnary_apply, List.length_replicate]
      have h1 : n ≤ (t n + 1) * 2 ^ (c * p n + c) :=
        ((hp_ge n).trans (hpt n)).trans
          ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
      have hK1 : 1 ≤ K := by omega
      have h2 := Nat.mul_le_mul hK1 h1
      omega
    · intro n S r hS hdimS hr
      have hℓn : ℓ n ≤ cp * p n + cp := hℓ_le n
      have hS_len : (encSample S).length ≤ m0 * (4 * certDim E ℓ n + 5) := by
        refine (length_encList_le encExample S (b := 2 * certDim E ℓ n + 2)
          (fun e he => ?_)).trans ?_
        · have := hdimS e he
          rw [length_encExample]
          omega
        · have h45 : 2 * (2 * certDim E ℓ n + 2) + 1 = 4 * certDim E ℓ n + 5 := by omega
          rw [h45]
          exact Nat.mul_le_mul_right _ hS.le
      have hIn_le : L_in ((n, S), r) + 1 ≤ M * (p n + 1) := by
        have hL : L_in ((n, S), r) ≤ 4 * n + 2 * m0 * (4 * certDim E ℓ n + 5) + 4 := by
          simp only [L_in, length_encLearnIn, hr, alg, vcLearner]
          have : 2 * m0 * (4 * certDim E ℓ n + 5) = 2 * (m0 * (4 * certDim E ℓ n + 5)) := by ring
          omega
        have hd := hdim_bound n
        have h1 : 4 * certDim E ℓ n + 5 ≤ 9 * ((E.rateConst + 1) * (cp + 1) * (p n + 1)) := by
          have : 1 ≤ (E.rateConst + 1) * (cp + 1) * (p n + 1) := Nat.succ_le_of_lt (by positivity)
          nlinarith
        have h2 : 2 * m0 * (4 * certDim E ℓ n + 5) ≤
            18 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) * (p n + 1) := by
          have := Nat.mul_le_mul_left (2 * m0) h1
          have h3 : 2 * m0 * (9 * ((E.rateConst + 1) * (cp + 1) * (p n + 1))) ≤
              18 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) * (p n + 1) := by
            have h4 : 2 * m0 * 9 ≤ 18 * (m0 + 1) := by omega
            calc 2 * m0 * (9 * ((E.rateConst + 1) * (cp + 1) * (p n + 1)))
                = (2 * m0 * 9) * ((E.rateConst + 1) * (cp + 1) * (p n + 1)) := by ring
              _ ≤ 18 * (m0 + 1) * ((E.rateConst + 1) * (cp + 1) * (p n + 1)) :=
                  Nat.mul_le_mul_right _ h4
              _ = 18 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) * (p n + 1) := by ring
          exact this.trans h3
        have hpn := hp_ge n
        have h4 : 4 * n + 5 ≤ 5 * (p n + 1) := by omega
        have h5 : 18 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) + 5 ≤ M := by
          have h18 : 18 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) ≤
              32 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) := by
            calc 18 * (m0 + 1) * (E.rateConst + 1) * (cp + 1)
                = 18 * ((m0 + 1) * (E.rateConst + 1) * (cp + 1)) := by ring
              _ ≤ 32 * ((m0 + 1) * (E.rateConst + 1) * (cp + 1)) :=
                  Nat.mul_le_mul_right _ (by decide)
              _ = 32 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) := by ring
          have hM64 : 32 * (m0 + 1) * (E.rateConst + 1) * (cp + 1) + 5 ≤ M := by omega
          omega
        have h6 := Nat.mul_le_mul_right (p n + 1) h5
        rw [Nat.add_mul] at h6
        omega
      have hIn_sq : (L_in ((n, S), r) + 1) ^ 2 ≤ M ^ 2 * ((t n + 1) * 2 ^ (c * p n + c)) := by
        calc (L_in ((n, S), r) + 1) ^ 2
            ≤ (M * (p n + 1)) ^ 2 := Nat.pow_le_pow_left hIn_le 2
          _ = M ^ 2 * (p n + 1) ^ 2 := by ring
          _ ≤ M ^ 2 * 2 ^ (2 * p n + 2) := Nat.mul_le_mul_left _ (hpoly_le_exp (p n) 2)
          _ ≤ M ^ 2 * 2 ^ (c * p n + c) :=
              Nat.mul_le_mul_left _
                (hpow_mon (by dsimp only [c]; omega) (by dsimp only [c]; omega) n)
          _ ≤ M ^ 2 * ((t n + 1) * 2 ^ (c * p n + c)) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hTl_le : T_learn ((n, S), r) ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) + K := by
        dsimp only [T_learn]
        cases hfp : vcFindPos S with
        | none =>
          simp only [Option.isNone_none, ↓reduceIte]
          have hM2K : M ^ 2 ≤ K := by have := hK_ge_Mpow 2 (by omega); omega
          exact hIn_sq.trans ((Nat.mul_le_mul_right _ hM2K).trans (Nat.le_add_right ..))
        | some x0 =>
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          have hmem_S : ∃ b, (x0, b) ∈ S := by
            simp only [vcFindPos, Option.map_eq_some_iff] at hfp
            obtain ⟨⟨x', b⟩, hfind, rfl⟩ := hfp
            exact ⟨b, List.mem_of_find?_eq_some hfind⟩
          obtain ⟨b0, hb0⟩ := hmem_S
          have hx0_len : x0.length = certDim E ℓ n := hdimS (x0, b0) hb0
          have hz_len : (zOf ((n, S), r)).length = n := by
            simp only [zOf, hfp, Option.getD_some, List.length_take, hx0_len]
            unfold certDim; omega
          have hTℓ : Tℓ (zOf ((n, S), r)) ≤ M * (t n + 1) := by
            have h0 := htime (zOf ((n, S), r)) (List.replicate (ℓ n) false)
              (by simp only [encBits_apply, List.length_replicate, hz_len])
            simp only [encBits_apply, hz_len] at h0
            have h1 : ct * t n + ct ≤ (ct + 1) * (t n + 1) := by
              have : (ct + 1) * (t n + 1) = ct * t n + ct + t n + 1 := by ring
              omega
            have h2 := Nat.mul_le_mul_right (t n + 1) hct_M
            exact (by omega : Tℓ (zOf ((n, S), r)) ≤ (ct + 1) * (t n + 1)).trans h2
          have hTv : T_ver (zOf ((n, S), r), ℓ n) = ct * t n + ct := by
            simp [T_ver, hz_len]
          have hℓ_bound : ℓ n + 2 ≤ 2 * (cp + 1) * (p n + 1) := by
            have : 2 * (cp + 1) * (p n + 1) = 2 * (cp * p n) + 2 * cp + 2 * p n + 2 := by ring
            omega
          have h2p : 2 ^ ℓ n + 1 ≤ 2 ^ (cp * p n + (cp + 1)) := by
            have h1 : 2 ^ ℓ n + 1 ≤ 2 ^ (ℓ n + 1) := by
              rw [pow_succ']; have := @Nat.one_le_two_pow (ℓ n); omega
            exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
          have hsearch_le :
              (2 ^ ℓ n + 1) * (n + (ℓ n + 2) ^ 2 + T_ver (zOf ((n, S), r), ℓ n)) ≤
              8 * M ^ 2 * ((t n + 1) * 2 ^ (c * p n + c)) := by
            rw [hTv]
            have hsqM : (ℓ n + 2) ^ 2 ≤ 4 * M ^ 2 * (p n + 1) ^ 2 := by
              calc (ℓ n + 2) ^ 2 ≤ (2 * (cp + 1) * (p n + 1)) ^ 2 := Nat.pow_le_pow_left hℓ_bound 2
                _ = 4 * (cp + 1) ^ 2 * (p n + 1) ^ 2 := by ring
                _ ≤ 4 * M ^ 2 * (p n + 1) ^ 2 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hcp_M 2))
            have hinner : n + (ℓ n + 2) ^ 2 + (ct * t n + ct) ≤
                8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 := by
              have hn_le : n ≤ t n := (hp_ge n).trans (hpt n)
              have h1 : 1 ≤ (p n + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
              have h3 : n + (ct * t n + ct) ≤ 2 * M * (t n + 1) := by
                have ha : ct * t n + ct ≤ (ct + 1) * (t n + 1) := by
                  have : (ct + 1) * (t n + 1) = ct * t n + ct + t n + 1 := by ring
                  omega
                have hb := Nat.mul_le_mul_right (t n + 1) hct_M
                have hc : t n + 1 ≤ M * (t n + 1) := Nat.le_mul_of_pos_left _ hM1
                have h2M : 2 * M * (t n + 1) = 2 * (M * (t n + 1)) := by ring
                omega
              have h4 : 2 * M * (t n + 1) ≤ 2 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 := by
                have hMsq : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hM1
                have h5 : 2 * M * (t n + 1) ≤ 2 * M ^ 2 * (t n + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hMsq)
                exact h5.trans (Nat.le_mul_of_pos_right _ h1)
              have h5 : 4 * M ^ 2 * (p n + 1) ^ 2 ≤ 4 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 := by
                have h6 : 4 * M ^ 2 ≤ 4 * M ^ 2 * (t n + 1) :=
                  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
                exact Nat.mul_le_mul_right _ h6
              have h6 : 2 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 +
                  4 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 ≤
                  8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 := by
                have heq : 2 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 +
                    4 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 =
                    6 * (M ^ 2 * (t n + 1) * (p n + 1) ^ 2) := by ring
                have heq8 : 8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2 =
                    8 * (M ^ 2 * (t n + 1) * (p n + 1) ^ 2) := by ring
                omega
              omega
            calc (2 ^ ℓ n + 1) * (n + (ℓ n + 2) ^ 2 + (ct * t n + ct))
                ≤ 2 ^ (cp * p n + (cp + 1)) * (8 * M ^ 2 * (t n + 1) * (p n + 1) ^ 2) :=
                  Nat.mul_le_mul h2p hinner
              _ ≤ 2 ^ (cp * p n + (cp + 1)) * (8 * M ^ 2 * (t n + 1) * 2 ^ (2 * p n + 2)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpoly_le_exp (p n) 2))
              _ = 8 * M ^ 2 * ((t n + 1) * 2 ^ ((cp + 2) * p n + (cp + 3))) := by
                  rw [show (cp + 2) * p n + (cp + 3) =
                    (cp * p n + (cp + 1)) + (2 * p n + 2) by ring, pow_add]
                  ring
              _ ≤ 8 * M ^ 2 * ((t n + 1) * 2 ^ (c * p n + c)) := by
                  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
                  exact hpow_mon (by dsimp only [c]; omega) (by dsimp only [c]; omega) n
          have henc_le : (ℓ n + 1) ^ de ≤ M ^ de * ((t n + 1) * 2 ^ (c * p n + c)) := by
            have h1 : ℓ n + 1 ≤ M * (p n + 1) := by
              have h2 : ℓ n + 1 ≤ (cp + 1) * (p n + 1) := by
                have : (cp + 1) * (p n + 1) = cp * p n + cp + p n + 1 := by ring
                omega
              exact h2.trans (Nat.mul_le_mul_right _ hcp_M)
            calc (ℓ n + 1) ^ de
                ≤ (M * (p n + 1)) ^ de := Nat.pow_le_pow_left h1 de
              _ = M ^ de * (p n + 1) ^ de := mul_pow M (p n + 1) de
              _ ≤ M ^ de * 2 ^ (de * p n + de) := Nat.mul_le_mul_left _ (hpoly_le_exp (p n) de)
              _ ≤ M ^ de * 2 ^ (c * p n + c) :=
                  Nat.mul_le_mul_left _
                    (hpow_mon (by dsimp only [c]; omega) (by dsimp only [c]; omega) n)
              _ ≤ M ^ de * ((t n + 1) * 2 ^ (c * p n + c)) :=
                  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          have hTℓ_exp : Tℓ (zOf ((n, S), r)) ≤ M * ((t n + 1) * 2 ^ (c * p n + c)) :=
            hTℓ.trans (Nat.mul_le_mul_left M (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
          have hcoeff : M ^ 2 + M + 8 * M ^ 2 + M ^ de ≤ K := by
            have h1 : M ≤ M ^ (de + dEv + 3) := by
              simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ de + dEv + 3)
            have h2 : M ^ 2 ≤ M ^ (de + dEv + 3) := Nat.pow_le_pow_right hM1 (by omega)
            have h3 : M ^ de ≤ M ^ (de + dEv + 3) := Nat.pow_le_pow_right hM1 (by omega)
            omega
          rw [hz_len]
          calc (L_in ((n, S), r) + 1) ^ 2 + Tℓ (zOf ((n, S), r)) +
                (2 ^ ℓ n + 1) * (n + (ℓ n + 2) ^ 2 + T_ver (zOf ((n, S), r), ℓ n)) +
                (ℓ n + 1) ^ de
              ≤ M ^ 2 * ((t n + 1) * 2 ^ (c * p n + c)) + M * ((t n + 1) * 2 ^ (c * p n + c)) +
                  8 * M ^ 2 * ((t n + 1) * 2 ^ (c * p n + c)) +
                  M ^ de * ((t n + 1) * 2 ^ (c * p n + c)) := by omega
            _ = (M ^ 2 + M + 8 * M ^ 2 + M ^ de) * ((t n + 1) * 2 ^ (c * p n + c)) := by ring
            _ ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) := Nat.mul_le_mul_right _ hcoeff
            _ ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) + K := Nat.le_add_right ..
      have hlen_hyp := hlen_hyp_fn n S r hdimS
      have hlen_K : (alg.learn ((n, S), r)).length ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) + K := by
        have hp_le : p n + 1 ≤ (t n + 1) * 2 ^ (c * p n + c) :=
          (Nat.add_le_add_right (hpt n) 1).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        exact hlen_hyp.trans ((Nat.mul_le_mul hMK hp_le).trans (Nat.le_add_right ..))
      exact ⟨hTl_le, hTl_le, hlen_K⟩
    · intro n S r x hS hdimS hr hx
      have hlen_hyp := hlen_hyp_fn n S r hdimS
      have hd := hdim_bound n
      have hdim_M : certDim E ℓ n ≤ M * (p n + 1) :=
        hd.trans (Nat.mul_le_mul_right _ (by omega))
      have hev_in_le : (encEvalIn ((n, alg.learn ((n, S), r)), x)).length + 1 ≤
          4 * M * (p n + 1) := by
        simp only [length_encEvalIn, hx]
        have hpn := hp_ge n
        have h4M : 4 ≤ M := by omega
        have h4n : 4 * n + 4 ≤ M * (p n + 1) := by
          have ha : 4 * n + 4 = 4 * (n + 1) := by ring
          rw [ha]
          exact Nat.mul_le_mul h4M (Nat.add_le_add_right hpn 1)
        have h4mul : 4 * M * (p n + 1) = 4 * (M * (p n + 1)) := by ring
        omega
      have hpow_ev : ((encEvalIn ((n, alg.learn ((n, S), r)), x)).length + 1) ^ dEv ≤
          K * (((t n + 1) * 2 ^ (c * p n + c) + 1) *
            (Nat.log 2 ((t n + 1) * 2 ^ (c * p n + c) + 1) + 1)) + K := by
        have h4d : 4 ^ dEv ≤ 2 ^ (2 * dEv) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        have hMd_le : M ^ dEv ≤ K := by have := hK_ge_Mpow dEv (by omega); omega
        have hexp_le : (p n + 1) ^ dEv * 2 ^ (2 * dEv) ≤ 2 ^ (c * p n + c) := by
          calc (p n + 1) ^ dEv * 2 ^ (2 * dEv)
              ≤ 2 ^ (dEv * p n + dEv) * 2 ^ (2 * dEv) :=
                Nat.mul_le_mul_right _ (hpoly_le_exp (p n) dEv)
            _ = 2 ^ (dEv * p n + (3 * dEv)) := by rw [← pow_add]; congr 1; ring
            _ ≤ 2 ^ (c * p n + c) :=
                Nat.pow_le_pow_right (by decide)
                  (Nat.add_le_add (Nat.mul_le_mul_right _ (by dsimp only [c]; omega))
                    (by dsimp only [c]; omega))
        have hbound : ((encEvalIn ((n, alg.learn ((n, S), r)), x)).length + 1) ^ dEv ≤
            K * ((t n + 1) * 2 ^ (c * p n + c)) := by
          calc ((encEvalIn ((n, alg.learn ((n, S), r)), x)).length + 1) ^ dEv
              ≤ (4 * M * (p n + 1)) ^ dEv := Nat.pow_le_pow_left hev_in_le dEv
            _ = M ^ dEv * ((p n + 1) ^ dEv * 4 ^ dEv) := by rw [mul_pow, mul_pow]; ring
            _ ≤ K * ((p n + 1) ^ dEv * 2 ^ (2 * dEv)) :=
                Nat.mul_le_mul hMd_le (Nat.mul_le_mul_left _ h4d)
            _ ≤ K * 2 ^ (c * p n + c) := Nat.mul_le_mul_left K hexp_le
            _ ≤ K * ((t n + 1) * 2 ^ (c * p n + c)) :=
                Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        have hmono : (t n + 1) * 2 ^ (c * p n + c) ≤
            ((t n + 1) * 2 ^ (c * p n + c) + 1) *
              (Nat.log 2 ((t n + 1) * 2 ^ (c * p n + c) + 1) + 1) :=
          (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        exact hbound.trans ((Nat.mul_le_mul_left K hmono).trans (Nat.le_add_right ..))
      exact ⟨hpow_ev, hpow_ev⟩
  exact ⟨alg, c, fun _ => rfl, hRuns, vcLearner_learnsPAC E V ℓ hε0 hδ0⟩

/-! ### 5. Sparse-class large-sample upper bound (`claim:large-samples-upper-bound`) -/

/-- **Claim `claim:large-samples-upper-bound`** (`concept-class.tex:141-163`): if every concept
in `C n` is `k n`-sparse, then for every `ε ∈ (0, 1]` and `δ ∈ (0, 1)` there is a deterministic
`CompPACLearner` that learns `C` to error `ε` and confidence `1 - δ` using
`m(n) = ⌈(k n * Real.log 2 + Real.log δ⁻¹) / ε⌉₊` samples (`O(k(n) / ε)`) and running in
`MultiTapeTM` time `O((dim n + 1) * (m(n) + 1))` (`O((dim n + 1) * (k n + 1) / ε)`). -/
theorem claim_large_samples_upper_bound {dim k : ℕ → ℕ} {C : ConceptFamily dim}
    (hsparse : IsClassSparse C k) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    ∃ alg : CompPACLearner dim,
      (∀ n, alg.samples n = ⌈(k n * Real.log 2 + Real.log δ⁻¹) / ε⌉₊) ∧
      alg.RunsInTime (fun n => n + (dim n + 1) * (alg.samples n + 1)) ∧
      alg.LearnsPAC C ε δ := by
  classical
  let mFn (n : ℕ) : ℕ := ⌈(k n * Real.log 2 + Real.log δ⁻¹) / ε⌉₊
  let alg : CompPACLearner dim :=
    { samples := mFn
      coins := fun _ => 0
      learn := fun inp => encSample inp.1.2
      evalHyp := fun inp => decide (encExample (inp.2, true) ∈ frames inp.1.2) }
  have hRuns : alg.RunsInTime (fun n => n + (dim n + 1) * (alg.samples n + 1)) := by
    have hcoins_inO : ComputableInO alg.coins encUnary encUnary (fun n => (encUnary n).length)
        (fun n => (encUnary n).length) :=
      ComputableInO.const (encIn := encUnary) (encMid := encUnary) 0
    have hlearn_inO : ComputableInO alg.learn encLearnIn encBits
        (fun inp => (encLearnIn inp).length) (fun inp => (encLearnIn inp).length) :=
      (ComputableInO.of_eq (f := encSample) (encIn := encSample) (encMid := encBits)
        fun _ => rfl).comp_linear
        ((ComputableInO.snd encUnary encSample).comp_linear (ComputableInO.fst _ _))
    have hmem_lin : ComputableInO (fun p : List Bool × List (List Bool) => decide (p.1 ∈ p.2))
        (encPair encBits (encList encBits)) encBool
        (fun p => (encPair encBits (encList encBits) p).length)
        (fun p => (encPair encBits (encList encBits) p).length) := by
      refine ((computableInO_memList encBits).mono 2
        (fun _ => by omega)
        (fun p => by simp only [length_encPair]; omega)).of_enc_eq fun p => ?_
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
    have heval_inO : ComputableInO alg.evalHyp encEvalIn encBool
        (fun inp => (encEvalIn inp).length) (fun inp => (encEvalIn inp).length) := by
      have hx := ComputableInO.snd (encPair encUnary encBits) encBits
      have hex : ComputableInO (fun inp : (ℕ × List Bool) × List Bool => encExample (inp.2, true))
          encEvalIn encBits (fun inp => (encEvalIn inp).length)
          (fun inp => (encEvalIn inp).length) := by
        have h1 := (ComputableInO.of_eq (f := encExample) (encIn := encExample) (encMid := encBits)
          fun _ => rfl).comp_linear (hx.prod (ComputableInO.const true))
        exact h1.mono 2
          (fun inp => by simp only [length_encEvalIn]; omega)
          (fun inp => by simp only [length_encEvalIn]; omega)
      have hh := (ComputableInO.snd encUnary encBits).comp_linear
        (ComputableInO.fst (encPair encUnary encBits) encBits)
      have hfr := computableInDegree_frames.inO_one.comp_linear hh
      exact (hmem_lin.comp_linear (hex.prod hfr)).mono 2
        (fun inp => by simp only [length_encEvalIn]; omega)
        (fun inp => by simp only [length_encEvalIn]; omega)
    refine ⟨16, _, _, _, _, _, _, hcoins_inO, hlearn_inO, heval_inO, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      dsimp only
      have : alg.samples n ≤ (dim n + 1) * (alg.samples n + 1) := by nlinarith
      omega
    · intro _; exact Nat.zero_le _
    · intro n; simp only [encUnary_apply, List.length_replicate]; exact ⟨by omega, by omega⟩
    · intro n S r hS hdimS hr
      have hS_len : (encSample S).length ≤ alg.samples n * (4 * dim n + 5) := by
        refine (length_encList_le encExample S (b := 2 * dim n + 2) (fun e he => ?_)).trans ?_
        · have := hdimS e he
          rw [length_encExample]
          omega
        · have h45 : 2 * (2 * dim n + 2) + 1 = 4 * dim n + 5 := by omega
          rw [h45]
          exact Nat.mul_le_mul_right _ hS.le
      have hIn : (encLearnIn ((n, S), r)).length ≤
          16 * (n + (dim n + 1) * (alg.samples n + 1)) + 16 := by
        simp only [length_encLearnIn, hr, alg]
        have : alg.samples n * (4 * dim n + 5) ≤ 5 * ((dim n + 1) * (alg.samples n + 1)) := by
          nlinarith
        nlinarith
      have hOut : (alg.learn ((n, S), r)).length ≤
          16 * (n + (dim n + 1) * (alg.samples n + 1)) + 16 := by
        simp only [alg]; nlinarith
      exact ⟨hIn, hIn, hOut⟩
    · intro n S r x hS hdimS hr hx
      have hS_len : (encSample S).length ≤ alg.samples n * (4 * dim n + 5) := by
        refine (length_encList_le encExample S (b := 2 * dim n + 2) (fun e he => ?_)).trans ?_
        · have := hdimS e he
          rw [length_encExample]
          omega
        · have h45 : 2 * (2 * dim n + 2) + 1 = 4 * dim n + 5 := by omega
          rw [h45]
          exact Nat.mul_le_mul_right _ hS.le
      have hEv : (encEvalIn ((n, alg.learn ((n, S), r)), x)).length ≤
          16 * (n + (dim n + 1) * (alg.samples n + 1)) + 16 := by
        simp only [length_encEvalIn, hx, alg]
        have : alg.samples n * (4 * dim n + 5) ≤ 5 * ((dim n + 1) * (alg.samples n + 1)) := by
          nlinarith
        have hdim_le : dim n ≤ (dim n + 1) * (alg.samples n + 1) := by nlinarith
        nlinarith
      have hmono : n + (dim n + 1) * (alg.samples n + 1) ≤
          (n + (dim n + 1) * (alg.samples n + 1) + 1) *
            (Nat.log 2 (n + (dim n + 1) * (alg.samples n + 1) + 1) + 1) :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have hEv' : (encEvalIn ((n, alg.learn ((n, S), r)), x)).length ≤
          16 * ((n + (dim n + 1) * (alg.samples n + 1) + 1) *
            (Nat.log 2 (n + (dim n + 1) * (alg.samples n + 1) + 1) + 1)) + 16 :=
        hEv.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hmono) 16)
      exact ⟨hEv', hEv'⟩
  -- Statistical bound via `FiniteClass.measure_pi_exists_consistent_lt_error_le_card_mul_pow`
  refine ⟨alg, fun _ => rfl, hRuns, fun n D f hf => ?_⟩
  have hsp : IsSparse (k n) f := hsparse n f hf
  have hdet : alg.failProb n D f ε =
      (PMF.pi (fun _ : Fin (mFn n) => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D f (alg.hyp n f xs default)} := by
    rw [alg.failProb_eq_sum]
    change ∑ r : Fin 0 → Bool, ((2 : ℝ≥0∞) ^ 0)⁻¹ *
        (PMF.pi (fun _ : Fin (mFn n) => D)).toOuterMeasure
          {xs | ENNReal.ofReal ε < conceptError D f (alg.hyp n f xs r)} = _
    simp only [pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
    rfl
  rw [hdet]
  set P : Finset (Fin (dim n) → Bool) := Finset.univ.filter fun x => f x = true
  have hP_card : P.card ≤ k n := hsp
  set H : Finset ((Fin (dim n) → Bool) → Bool) :=
    P.powerset.image fun A x => decide (x ∈ A)
  have hH_card : H.card ≤ 2 ^ k n := by
    calc H.card ≤ P.powerset.card := Finset.card_image_le
      _ = 2 ^ P.card := Finset.card_powerset P
      _ ≤ 2 ^ k n := Nat.pow_le_pow_right (by decide) hP_card
  set Df : Measure ((Fin (dim n) → Bool) × Bool) := (D.map fun x => (x, f x)).toMeasure
  have : IsProbabilityMeasure Df := PMF.toMeasure.isProbabilityMeasure _
  have hpi : Measure.pi (fun _ : Fin (mFn n) => Df) =
      ((PMF.pi (fun _ : Fin (mFn n) => D)).map (fun xs i => (xs i, f (xs i)))).toMeasure := by
    rw [← PMF.toMeasure_pi (fun _ : Fin (mFn n) => D.map fun x => (x, f x))]
    exact congrArg PMF.toMeasure (PMF.pi_map (fun _ : Fin (mFn n) => D) (fun _ x => (x, f x)))
  have hhyp_spec : ∀ xs : Fin (mFn n) → Fin (dim n) → Bool,
      alg.hyp n f xs default ∈ H ∧
        ∀ i : Fin (mFn n), alg.hyp n f xs default (xs i) = f (xs i) := by
    intro xs
    have hhyp_eq : ∀ x, alg.hyp n f xs default x =
        decide (∃ i : Fin (mFn n), xs i = x ∧ f (xs i) = true) := by
      intro x
      simp only [CompPACLearner.hyp_eq_eval, alg, frames_encSample, List.mem_map,
        encExample.injective.eq_iff, exists_eq_right, CompPACLearner.mem_sampleList_iff,
        Prod.mk.injEq]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi1, hi2⟩; exact ⟨i, List.ofFn_injective hi1, hi2⟩
      · rintro ⟨i, rfl, hi2⟩; exact ⟨i, rfl, hi2⟩
    let A : Finset (Fin (dim n) → Bool) := P.filter fun x => ∃ i : Fin (mFn n), xs i = x
    have hA_sub : A ⊆ P := Finset.filter_subset ..
    have hfunc : alg.hyp n f xs default = fun x => decide (x ∈ A) := by
      funext x
      rw [hhyp_eq x]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, A, P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl, hi⟩; exact ⟨hi, i, rfl⟩
      · rintro ⟨hfx, i, rfl⟩; exact ⟨i, rfl, hfx⟩
    refine ⟨Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr hA_sub, hfunc.symm⟩, fun i => ?_⟩
    rw [hhyp_eq (xs i)]
    cases hfi : f (xs i)
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      rintro j hj hfj; rw [hj, hfi] at hfj; exact Bool.false_ne_true hfj
    · simp only [decide_eq_true_eq]; exact ⟨i, rfl, hfi⟩
  have hle_m :
      (PMF.pi (fun _ : Fin (mFn n) => D)).toOuterMeasure
        {xs | ENNReal.ofReal ε < conceptError D f (alg.hyp n f xs default)} ≤
      Measure.pi (fun _ : Fin (mFn n) => Df)
        {S : LabeledSample (Fin (dim n) → Bool) Bool (mFn n) |
          ∃ h ∈ H, ENNReal.ofReal ε < PACLearning.error Df h ∧ ∀ i, h (S i).1 = (S i).2} := by
    rw [hpi, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
      PMF.toOuterMeasure_map_apply]
    refine OuterMeasure.mono _ fun xs hxs => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hxs ⊢
    rw [conceptError_eq_pacError] at hxs
    exact ⟨alg.hyp n f xs default, (hhyp_spec xs).1, hxs, (hhyp_spec xs).2⟩
  refine hle_m.trans ((measure_pi_exists_consistent_lt_error_le_card_mul_pow
    (fun _ _ => (Set.to_countable _).measurableSet) Df (ENNReal.ofReal ε)).trans ?_)
  have hlog_card : Real.log H.card ≤ k n * Real.log 2 := by
    rcases Nat.eq_zero_or_pos H.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · calc Real.log (H.card : ℝ) ≤ Real.log ((2 ^ k n : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hH_card)
        _ = k n * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hm_ineq : Real.log H.card + Real.log δ⁻¹ ≤ ε * (mFn n : ℝ) := by
    have hceil : (k n * Real.log 2 + Real.log δ⁻¹) / ε ≤ (mFn n : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hε0] at hceil
    linarith
  exact natCast_mul_one_sub_ofReal_pow_le hε0.le hδ0 hm_ineq

/-- **Corollary `cor:large-samples-upper-bound`** (`concept-class.tex:167-170`): `C_{L,V}` is
learnable to any error `ε ∈ (0, 1]` and confidence `1 - δ` using `O(p(n) / ε)` samples and
`MultiTapeTM` runtime `O((certDim E ℓ n + 1) * (p(n) + 1) / ε)`. -/
theorem cor_large_samples_upper_bound {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    ∃ (alg : CompPACLearner (certDim E ℓ)) (c : ℕ),
      (∀ n, alg.samples n ≤ c * ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + c) ∧
      alg.RunsInTime (fun n =>
        (certDim E ℓ n + 1) * (⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + 1)) ∧
      alg.LearnsPAC (certConceptClass E V ℓ) ε δ := by
  obtain ⟨-, -, -, -, -, cp, -, -, hℓ_le, -, -⟩ := hV
  obtain ⟨alg, hsamp, hRuns, hLearns⟩ :=
    claim_large_samples_upper_bound (isClassSparse_certConceptClass E V ℓ) hε0 hδ0
  set K0 : ℕ := E.rateConst * (cp + 1) + 1
  set K : ℕ := K0 + ⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊
  have hK0_le : K0 ≤ K := Nat.le_add_right ..
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsamp_le : ∀ n, alg.samples n ≤
      K * ⌈((p n + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + K := by
    intro n
    rw [hsamp n]
    have hℓ_cast : ((E.rateConst * ℓ n : ℕ) : ℝ) ≤ (K0 : ℝ) * ((p n : ℝ) + 1) := by
      have hnat : E.rateConst * ℓ n ≤ K0 * (p n + 1) := by
        have := hℓ_le n; dsimp only [K0]; nlinarith
      exact_mod_cast hnat
    have hK0_1 : (1 : ℝ) ≤ K0 := by
      dsimp only [K0]; exact_mod_cast (by omega : 1 ≤ E.rateConst * (cp + 1) + 1)
    have hnum : ((E.rateConst * ℓ n : ℕ) : ℝ) * Real.log 2 + Real.log δ⁻¹ ≤
        (K0 : ℝ) * (((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) + (K0 : ℝ) * |Real.log δ⁻¹| := by
      have habs : Real.log δ⁻¹ ≤ (K0 : ℝ) * Real.log δ⁻¹ + (K0 : ℝ) * |Real.log δ⁻¹| := by
        rcases le_or_gt 0 (Real.log δ⁻¹) with hpos | hneg
        · rw [abs_of_nonneg hpos]; nlinarith
        · rw [abs_of_neg hneg]; nlinarith
      nlinarith
    have hdiv : (((E.rateConst * ℓ n : ℕ) : ℝ) * Real.log 2 + Real.log δ⁻¹) / ε ≤
        (K0 : ℝ) * ((((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε) +
          (K0 : ℝ) * (|Real.log δ⁻¹| / ε) := by
      have hsum : (K0 : ℝ) * ((((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε) +
          (K0 : ℝ) * (|Real.log δ⁻¹| / ε) =
          ((K0 : ℝ) * (((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) +
            (K0 : ℝ) * |Real.log δ⁻¹|) / ε := by ring
      rw [hsum]; exact div_le_div_of_nonneg_right hnum hε0.le
    have hceil1 : ((((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε) ≤
        (⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hceil2 : (K0 : ℝ) * (|Real.log δ⁻¹| / ε) ≤
        (⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (((E.rateConst * ℓ n : ℕ) : ℝ) * Real.log 2 + Real.log δ⁻¹) / ε ≤
        ((K0 * ⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ +
          ⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊ : ℕ) : ℝ) := by
      push_cast at hdiv ⊢
      have := mul_le_mul_of_nonneg_left hceil1 (Nat.cast_nonneg K0)
      linarith
    have hnat := Nat.ceil_le.mpr hle
    have hK_le : K0 * ⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ +
        ⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊ ≤
        K * ⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ + K := by
      have h1 := Nat.mul_le_mul_right ⌈(((p n : ℝ) + 1) * Real.log 2 + Real.log δ⁻¹) / ε⌉₊ hK0_le
      have h2 : ⌈(K0 : ℝ) * (|Real.log δ⁻¹| / ε)⌉₊ ≤ K := Nat.le_add_left ..
      omega
    exact hnat.trans hK_le
  refine ⟨alg, K, hsamp_le, hRuns.mono (2 * K + 2) fun n => ?_, hLearns⟩
  have hn_le : n ≤ certDim E ℓ n := Nat.le_add_right ..
  have hs := hsamp_le n
  nlinarith

end Papers.arxiv_2507_13222
