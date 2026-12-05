module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2506_21175.Defs
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision Problems, Encodings, and NP Membership for Wiggle Minimization

Formal definitions of the decision variants of `Min-Σ|Prefixsum|`, `p-WiggleMin`, and
`Weighted-p-WiggleMin` (both unary-encoded for strong NP-completeness and binary-encoded for weak
NP-completeness), together with polynomial-time verifiers proving membership in `NP` and reusable
polynomial-time encoding combinators.

## Main definitions

* `Papers.arxiv_2506_21175.MinAbsPrefixSumInstance`,
  `Papers.arxiv_2506_21175.encMinAbsPrefixSumUnary`,
  `Papers.arxiv_2506_21175.encMinAbsPrefixSumBin`,
  `Papers.arxiv_2506_21175.MinAbsPrefixSumDecision`.
* `Papers.arxiv_2506_21175.WiggleMinInstance`,
  `Papers.arxiv_2506_21175.encWiggleMinUnary`,
  `Papers.arxiv_2506_21175.encWiggleMinBin`,
  `Papers.arxiv_2506_21175.matrixOfNatRows`,
  `Papers.arxiv_2506_21175.PWiggleMinDecision`,
  `Papers.arxiv_2506_21175.PWiggleMinConstTimeDecision`,
  `Papers.arxiv_2506_21175.WeightedPWiggleMinDecision`,
  `Papers.arxiv_2506_21175.WeightedPWiggleMinConstTimeDecision`.

## Main results

* `Papers.arxiv_2506_21175.minAbsPrefixSum_mem_NP_bin` and
  `Papers.arxiv_2506_21175.minAbsPrefixSum_mem_NP_unary`.
* `Papers.arxiv_2506_21175.pWiggleMin_mem_NP_unary`,
  `Papers.arxiv_2506_21175.pWiggleMinConstTime_mem_NP_unary`,
  `Papers.arxiv_2506_21175.weightedPWiggleMin_mem_NP_unary`, and
  `Papers.arxiv_2506_21175.weightedPWiggleMinConstTime_mem_NP_unary`.
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reusable polynomial-time encoding combinators -/

private lemma dpPair {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma dpAnd {γ : Type} {encIn : γ ↪ List Bool} {p q : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) (hq : ComputableInPolyTime q encIn encBool) :
    ComputableInPolyTime (fun x => p x && q x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp (dpPair hp hq)

private lemma dpListUnaryToBin {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime f encIn (encList encNat) := by
  have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hf
  have hfun : ((List.map fun n : ℕ => n) ∘ f) = f := by funext x; simp
  rwa [hfun] at h

/-- Converting an integer from unary (`encIntUnary`) to binary (`encIntBin`) is polynomial-time. -/
theorem computableInPolyTime_intUnary_to_intBin :
    ComputableInPolyTime (fun z : ℤ => z) encIntUnary encIntBin := by
  have hbits : ComputableInPolyTime (fun z : ℤ => encIntUnary z) encIntUnary encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hlen : ComputableInPolyTime (fun z : ℤ => (encIntUnary z).length) encIntUnary encUnary :=
    ComputableInPolyTime.encoding_length encIntUnary
  have hisNeg : ComputableInPolyTime (fun z : ℤ => (encIntUnary z).getD 0 false)
      encIntUnary encBool :=
    ComputableInPolyTime.bitsGetDWithInput hbits (ComputableInPolyTime.const 0) false
  have hmag_un : ComputableInPolyTime
      (fun z : ℤ =>
        if (encIntUnary z).getD 0 false then (encIntUnary z).length
        else (encIntUnary z).length - 1)
      encIntUnary encUnary :=
    ComputableInPolyTime.ite' hisNeg hlen
      (ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1))
  have hmag_bin : ComputableInPolyTime
      (fun z : ℤ =>
        if (encIntUnary z).getD 0 false then (encIntUnary z).length
        else (encIntUnary z).length - 1)
      encIntUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmag_un
  have hsm := ComputableInPolyTime.intBin_signMagnitude' hisNeg hmag_bin
  have hfun :
      (fun z : ℤ =>
        if (encIntUnary z).getD 0 false then
          -((if (encIntUnary z).getD 0 false then (encIntUnary z).length
             else (encIntUnary z).length - 1 : ℕ) : ℤ)
        else
          ((if (encIntUnary z).getD 0 false then (encIntUnary z).length
            else (encIntUnary z).length - 1 : ℕ) : ℤ)) =
      (fun z : ℤ => z) := by
    funext z
    cases z with
    | ofNat n =>
      simp only [encIntUnary_ofNat, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_replicate, Nat.add_sub_cancel]
      rfl
    | negSucc n =>
      simp only [encIntUnary_negSucc, List.getD_cons_zero, ↓reduceIte,
        List.length_cons, List.length_replicate]
      omega
  rwa [hfun] at hsm

/-- Computing `(pos a : ℤ) - (neg a : ℤ)` into unary `encIntUnary` from unary `pos` and `neg` is
polynomial-time. -/
theorem computableInPolyTime_natSub_to_intUnary {α : Type} {encIn : α ↪ List Bool}
    {pos neg : α → ℕ}
    (hpos : ComputableInPolyTime pos encIn encUnary)
    (hneg : ComputableInPolyTime neg encIn encUnary) :
    ComputableInPolyTime (fun a => (pos a : ℤ) - (neg a : ℤ)) encIn encIntUnary := by
  have hisNeg : ComputableInPolyTime (fun a => decide (pos a < neg a)) encIn encBool := by
    have hbeq := ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_add' hpos (ComputableInPolyTime.const 1)) hneg)
      (ComputableInPolyTime.const 0)
    have hfun : (fun a => decide (pos a < neg a)) = (fun a => (pos a + 1 - neg a) == 0) := by
      funext a; by_cases h : pos a < neg a
      · simp [h]
      · simp [h]; omega
    rwa [hfun]
  have htail : ComputableInPolyTime
      (fun a => if decide (pos a < neg a) then neg a - pos a - 1 else pos a - neg a)
      encIn encUnary :=
    ComputableInPolyTime.ite' hisNeg
      (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_sub' hneg hpos)
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_sub' hpos hneg)
  have hhead : ComputableInPolyTime (fun a => [decide (pos a < neg a)]) encIn encBits :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      (fun b : Bool => [b])).comp hisNeg
  have hrep : ComputableInPolyTime
      (fun a => List.replicate
        (if decide (pos a < neg a) then neg a - pos a - 1 else pos a - neg a) true)
      encIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits)
      (f := fun n => List.replicate n true) (fun n => by simp [encUnary_apply])).comp htail
  have hbits := ComputableInPolyTime.bitsAppend hhead hrep
  have henc_eq : ∀ a,
      encIntUnary ((pos a : ℤ) - (neg a : ℤ)) =
        [decide (pos a < neg a)] ++
          List.replicate
            (if decide (pos a < neg a) then neg a - pos a - 1 else pos a - neg a) true := by
    intro a
    by_cases h : pos a < neg a
    · have hsub : (pos a : ℤ) - (neg a : ℤ) = Int.negSucc (neg a - pos a - 1) := by omega
      rw [hsub, encIntUnary_negSucc]
      simp [h]
    · have hsub : (pos a : ℤ) - (neg a : ℤ) = ((pos a - neg a : ℕ) : ℤ) := by omega
      rw [hsub, ← Int.ofNat_eq_natCast, encIntUnary_ofNat]
      simp [h]
  have hcast : ComputableInPolyTime (fun a => encIntUnary ((pos a : ℤ) - (neg a : ℤ)))
      encIn encBits := by
    have hfun : (fun a => encIntUnary ((pos a : ℤ) - (neg a : ℤ))) =
        (fun a => [decide (pos a < neg a)] ++
          List.replicate
            (if decide (pos a < neg a) then neg a - pos a - 1 else pos a - neg a) true) :=
      funext henc_eq
    rwa [hfun]
  exact hcast

/-- Summing a unary-encoded list of natural numbers into unary `encUnary` is polynomial-time. -/
theorem computableInPolyTime_list_unary_sum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hbin : ComputableInPolyTime List.sum (encList encUnary) encNat :=
    ComputableInPolyTime.binary_sum.comp (dpListUnaryToBin ComputableInPolyTime.id')
  have hbd : ComputableInPolyTime (fun l : List ℕ => (encList encUnary l).length)
      (encList encUnary) encUnary :=
    ComputableInPolyTime.encoding_length (encList encUnary)
  refine ComputableInPolyTime.binary_to_unary_bounded hbin hbd fun l => ?_
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    omega

/-! ### `Min-Σ|Prefixsum|` decision problem (unary and binary) -/

/-- Discrete integer instance `(elements, bound)` of `Min-Σ|Prefixsum|` (`main.tex:319-325`). -/
@[ext]
structure MinAbsPrefixSumInstance where
  /-- Multiset `S` of integers, given as a list. -/
  elements : List ℤ
  /-- Nonnegative integer threshold `k`. -/
  bound : ℕ

/-- Unary encoding of `MinAbsPrefixSumInstance` (for strong NP-completeness, Theorem 3.7). -/
def encMinAbsPrefixSumUnary : MinAbsPrefixSumInstance ↪ List Bool :=
  ⟨fun inst => encPair (encList encIntUnary) encUnary (inst.elements, inst.bound),
    fun a b h => by
      have hp := (encPair (encList encIntUnary) encUnary).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩; rfl⟩

/-- Unfolding equation for `encMinAbsPrefixSumUnary`. -/
theorem encMinAbsPrefixSumUnary_apply (inst : MinAbsPrefixSumInstance) :
    encMinAbsPrefixSumUnary inst =
      encPair (encList encIntUnary) encUnary (inst.elements, inst.bound) := by
  rfl

/-- Binary encoding of `MinAbsPrefixSumInstance` (for weak NP-completeness, Theorem 3.10). -/
def encMinAbsPrefixSumBin : MinAbsPrefixSumInstance ↪ List Bool :=
  ⟨fun inst => encPair (encList encIntBin) encNat (inst.elements, inst.bound),
    fun a b h => by
      have hp := (encPair (encList encIntBin) encNat).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩; rfl⟩

/-- Unfolding equation for `encMinAbsPrefixSumBin`. -/
theorem encMinAbsPrefixSumBin_apply (inst : MinAbsPrefixSumInstance) :
    encMinAbsPrefixSumBin inst =
      encPair (encList encIntBin) encNat (inst.elements, inst.bound) := by
  rfl

/-- Decision variant of `Min-Σ|Prefixsum|`: there exists a permutation `π` of `Fin elements.length`
with `minPrefixSumCost S π ≤ bound` (`main.tex:467, 513`). -/
def MinAbsPrefixSumDecision : Set MinAbsPrefixSumInstance :=
  {inst | ∃ π : Equiv.Perm (Fin inst.elements.length),
    minPrefixSumCost (fun i : Fin inst.elements.length => (inst.elements[i.val] : ℝ)) π ≤
      (inst.bound : ℝ)}

/-- Membership characterization for `MinAbsPrefixSumDecision`. -/
theorem mem_minAbsPrefixSumDecision_iff {inst : MinAbsPrefixSumInstance} :
    inst ∈ MinAbsPrefixSumDecision ↔
      ∃ π : Equiv.Perm (Fin inst.elements.length),
        minPrefixSumCost (fun i : Fin inst.elements.length => (inst.elements[i.val] : ℝ)) π ≤
          (inst.bound : ℝ) := by rfl

private def minAbsPrefixSumCostNat (elems : List ℤ) (p : List ℕ) : ℕ :=
  let reordered := p.map fun idx => elems.getD (min elems.length idx) 0
  ((List.range p.length).map fun i => ((reordered.take (i + 1)).sum).natAbs).sum

private def minAbsPrefixSumCheck (inst : MinAbsPrefixSumInstance) (p : List ℕ) : Bool :=
  decide (minAbsPrefixSumCostNat inst.elements p ≤ inst.bound)

private lemma list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-- A duplicate-free list containing the same elements as `List.range n` has length `n`. -/
theorem length_of_nodup_mem_range {n : ℕ} {p : List ℕ}
    (hnd : p.Nodup) (hmem : ∀ v, v ∈ p ↔ v ∈ List.range n) : p.length = n := by
  have h1 : p.toFinset = (List.range n).toFinset := by ext v; simp [hmem]
  have h2 := congrArg Finset.card h1
  rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range,
    List.length_range] at h2
  exact h2

/-- Convert a duplicate-free enumeration `p` of `List.range n` into a permutation of `Fin n`. -/
noncomputable def permOfList {n : ℕ} (p : List ℕ) (hnd : p.Nodup)
    (hmem : ∀ v, v ∈ p ↔ v ∈ List.range n) : Equiv.Perm (Fin n) :=
  have hlen : p.length = n := length_of_nodup_mem_range hnd hmem
  let f : Fin n → Fin n := fun i =>
    ⟨p[i.val]'(by omega), List.mem_range.mp ((hmem _).mp (List.getElem_mem _))⟩
  have hf : Function.Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val hij))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)

/-- Value of `permOfList` at index `i`. -/
theorem permOfList_val {n : ℕ} (p : List ℕ) (hnd : p.Nodup)
    (hmem : ∀ v, v ∈ p ↔ v ∈ List.range n) (i : Fin n) :
    (permOfList p hnd hmem i).val = p[i.val]'(by
      have := length_of_nodup_mem_range hnd hmem; omega) := by rfl

/-- Existential quantification over `Equiv.Perm (Fin n)` is equivalent to quantification over
duplicate-free enumerations of `List.range n`. -/
theorem perm_iff_enumerates_range {n : ℕ} {P : Equiv.Perm (Fin n) → Prop} :
    (∃ π : Equiv.Perm (Fin n), P π) ↔
    ∃ p : List ℕ, ∃ (hnd : p.Nodup) (hmem : ∀ v, v ∈ p ↔ v ∈ List.range n),
      P (permOfList p hnd hmem) := by
  constructor
  · rintro ⟨π, hP⟩
    let p : List ℕ := List.ofFn fun i : Fin n => (π i).val
    have hnd : p.Nodup := by
      rw [List.nodup_ofFn]; intro i j h; exact π.injective (Fin.ext h)
    have hmem : ∀ v, v ∈ p ↔ v ∈ List.range n := by
      intro v; simp only [p, List.mem_ofFn, List.mem_range]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (π i).isLt, fun hv => ⟨π.symm ⟨v, hv⟩, by simp⟩⟩
    refine ⟨p, hnd, hmem, ?_⟩
    convert hP using 1
    ext i
    simp [permOfList_val, p]
  · rintro ⟨_, _, _, hP⟩
    exact ⟨_, hP⟩

private lemma minAbsPrefixSumCostNat_eq {elems : List ℤ} {p : List ℕ}
    (hnd : p.Nodup) (hmem : ∀ v, v ∈ p ↔ v ∈ List.range elems.length) :
    (minAbsPrefixSumCostNat elems p : ℝ) =
      minPrefixSumCost (fun i : Fin elems.length => (elems[i.val] : ℝ))
        (permOfList p hnd hmem) := by
  have hlen : p.length = elems.length := length_of_nodup_mem_range hnd hmem
  let π := permOfList p hnd hmem
  unfold minAbsPrefixSumCostNat
  rw [minPrefixSumCost_eq_sum]
  dsimp only
  set reordered := p.map fun idx => elems.getD (min elems.length idx) 0
  have hreord_len : reordered.length = elems.length := by simp [reordered, hlen]
  have hreord_get : ∀ j : Fin elems.length, reordered[j.val]'(by omega) = elems[(π j).val] := by
    intro j
    have hpj : p[j.val]'(by omega) < elems.length :=
      List.mem_range.mp ((hmem _).mp (List.getElem_mem _))
    simp only [reordered, List.getElem_map, Nat.min_eq_right hpj.le, List.getD, hpj,
      List.getElem?_eq_getElem, Option.getD_some]
    rfl
  rw [hlen, list_sum_map_range]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prefixSum_eq_sum]
  have htake_sum : (((reordered.take (i.val + 1)).sum : ℤ) : ℝ) =
      ∑ k : Fin elems.length with k.val < i.val + 1, (elems[(π k).val] : ℝ) := by
    have htake_eq : reordered.take (i.val + 1) =
        (List.range (i.val + 1)).map fun k =>
          if hk : k < elems.length then elems[(π ⟨k, hk⟩).val] else 0 := by
      apply List.ext_getElem (by simp [hreord_len])
      intro k hk _
      have hk_lt : k < i.val + 1 := by simp at hk; omega
      have hk_n : k < elems.length := by omega
      simp only [List.getElem_take, List.getElem_map, List.getElem_range, hk_n, ↓reduceDIte]
      exact hreord_get ⟨k, hk_n⟩
    rw [htake_eq, list_sum_map_range]
    push_cast
    refine Finset.sum_bij (fun (k : Fin (i.val + 1)) _ => (⟨k.val, by omega⟩ : Fin elems.length))
      ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk
      have hklt : k.val < i.val + 1 := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.val, hklt⟩, Finset.mem_univ _, rfl⟩
    · intro k _
      have hkn : k.val < elems.length := by omega
      simp [hkn]
  rw [← htake_sum]
  have hnatAbs : (((reordered.take (i.val + 1)).sum.natAbs : ℕ) : ℝ) =
      |(((reordered.take (i.val + 1)).sum : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  exact hnatAbs

private lemma computableInPolyTime_minAbsPrefixSumCostNat :
    ComputableInPolyTime (fun q : List ℤ × List ℕ => minAbsPrefixSumCostNat q.1 q.2)
      (encPair (encList encIntBin) (encList encNat)) encNat := by
  let encQ := encPair (encList encIntBin) (encList encNat)
  have helems : ComputableInPolyTime (fun q : List ℤ × List ℕ => q.1) encQ (encList encIntBin) :=
    ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime (fun q : List ℤ × List ℕ => q.2) encQ (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have helen : ComputableInPolyTime (fun q : List ℤ × List ℕ => q.1.length) encQ encUnary :=
    (ComputableInPolyTime.length_list encIntBin).comp helems
  have hplen : ComputableInPolyTime (fun q : List ℤ × List ℕ => q.2.length) encQ encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hp
  have hreord : ComputableInPolyTime
      (fun q : List ℤ × List ℕ => q.2.map fun idx => q.1.getD (min q.1.length idx) 0)
      encQ (encList encIntBin) := by
    refine ComputableInPolyTime.mapWithInput hp ?_
    have hidx : ComputableInPolyTime
        (fun r : (List ℤ × List ℕ) × ℕ => min r.1.1.length r.2)
        (encPair encQ encNat) encUnary :=
      ComputableInPolyTime.binary_min_unary'
        (helen.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.listGetDWithInput
      (helems.comp (ComputableInPolyTime.fst _ _)) hidx 0
  have hterms : ComputableInPolyTime
      (fun q : List ℤ × List ℕ =>
        (List.range q.2.length).map fun i =>
          (((q.2.map fun idx => q.1.getD (min q.1.length idx) 0).take (i + 1)).sum).natAbs)
      encQ (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hplen) ?_
    have htake : ComputableInPolyTime
        (fun r : (List ℤ × List ℕ) × ℕ =>
          (r.1.2.map fun idx => r.1.1.getD (min r.1.1.length idx) 0).take (r.2 + 1))
        (encPair encQ encUnary) (encList encIntBin) :=
      ComputableInPolyTime.listTakeWithInput
        (hreord.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.intBin_sum.comp htake)
  unfold minAbsPrefixSumCostNat
  exact ComputableInPolyTime.binary_sum.comp hterms

private lemma dpBinLe {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) encIn encBool := by
  have hlt := ComputableInPolyTime.binary_lt' hg hf
  have hnot := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
    (fun b : Bool => !b)).comp hlt
  convert hnot using 1
  funext x
  by_cases h : f x ≤ g x
  · simp [h]
  · simp [h]; omega

private lemma minAbsPrefixSum_eq_set :
    MinAbsPrefixSumDecision =
      {a : MinAbsPrefixSumInstance | ∃ p, p.Nodup ∧ (∀ v, v ∈ p ↔
        v ∈ List.range a.elements.length) ∧
        minAbsPrefixSumCheck a p = true} := by
  ext a
  simp only [Set.mem_ofPred_eq, MinAbsPrefixSumDecision, minAbsPrefixSumCheck, decide_eq_true_eq]
  constructor
  · intro hπ
    obtain ⟨p, hnd, hmem, hle⟩ := perm_iff_enumerates_range.mp hπ
    refine ⟨p, hnd, hmem, ?_⟩
    rw [← minAbsPrefixSumCostNat_eq hnd hmem] at hle
    exact_mod_cast hle
  · rintro ⟨p, hnd, hmem, hle⟩
    refine perm_iff_enumerates_range.mpr ⟨p, hnd, hmem, ?_⟩
    rw [← minAbsPrefixSumCostNat_eq hnd hmem]
    exact_mod_cast hle

private lemma minAbsPrefixSum_len_bin (a : MinAbsPrefixSumInstance) :
    (List.range a.elements.length).length ≤ (encMinAbsPrefixSumBin a).length := by
  rw [List.length_range]
  exact (length_le_length_encList encIntBin a.elements).trans
    (length_le_encPair_left _ _ (a.elements, a.bound))

private lemma minAbsPrefixSum_len_unary (a : MinAbsPrefixSumInstance) :
    (List.range a.elements.length).length ≤ (encMinAbsPrefixSumUnary a).length := by
  rw [List.length_range]
  exact (length_le_length_encList encIntUnary a.elements).trans
    (length_le_encPair_left _ _ (a.elements, a.bound))

private lemma computableInPolyTime_minAbsPrefixSum_V_bin :
    ComputableInPolyTime
      (fun a : MinAbsPrefixSumInstance => List.range a.elements.length)
      encMinAbsPrefixSumBin (encList encNat) := by
  have hunpack : ComputableInPolyTime
      (fun a : MinAbsPrefixSumInstance => (a.elements, a.bound))
      encMinAbsPrefixSumBin (encPair (encList encIntBin) encNat) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have helems : ComputableInPolyTime (fun a : MinAbsPrefixSumInstance => a.elements)
      encMinAbsPrefixSumBin (encList encIntBin) :=
    (ComputableInPolyTime.fst (encList encIntBin) encNat).comp hunpack
  exact dpListUnaryToBin (ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encIntBin).comp helems))

private lemma computableInPolyTime_check_of_cost {α : Type} {encIn : α ↪ List Bool}
    (elems : α → List ℤ) (bd : α → ℕ) (cost : List ℤ → List ℕ → ℕ)
    (helems : ComputableInPolyTime elems encIn (encList encIntBin))
    (hbd : ComputableInPolyTime bd encIn encNat)
    (hcost : ComputableInPolyTime (fun q : List ℤ × List ℕ => cost q.1 q.2)
      (encPair (encList encIntBin) (encList encNat)) encNat) :
    ComputableInPolyTime
      (fun q : α × List ℕ => decide (cost (elems q.1) q.2 ≤ bd q.1))
      (encPair encIn (encList encNat)) encBool :=
  dpBinLe
    (hcost.comp (dpPair (helems.comp (ComputableInPolyTime.fst encIn (encList encNat)))
      (ComputableInPolyTime.snd encIn (encList encNat))))
    (hbd.comp (ComputableInPolyTime.fst encIn (encList encNat)))

private lemma computableInPolyTime_minAbsPrefixSum_check_bin :
    ComputableInPolyTime
      (fun q : MinAbsPrefixSumInstance × List ℕ => minAbsPrefixSumCheck q.1 q.2)
      (encPair encMinAbsPrefixSumBin (encList encNat)) encBool := by
  have hunpack : ComputableInPolyTime
      (fun a : MinAbsPrefixSumInstance => (a.elements, a.bound))
      encMinAbsPrefixSumBin (encPair (encList encIntBin) encNat) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have helems : ComputableInPolyTime (fun a : MinAbsPrefixSumInstance => a.elements)
      encMinAbsPrefixSumBin (encList encIntBin) :=
    (ComputableInPolyTime.fst (encList encIntBin) encNat).comp hunpack
  have hbd : ComputableInPolyTime (fun a : MinAbsPrefixSumInstance => a.bound)
      encMinAbsPrefixSumBin encNat :=
    (ComputableInPolyTime.snd (encList encIntBin) encNat).comp hunpack
  exact computableInPolyTime_check_of_cost
    (fun a : MinAbsPrefixSumInstance => a.elements)
    (fun a : MinAbsPrefixSumInstance => a.bound)
    minAbsPrefixSumCostNat helems hbd computableInPolyTime_minAbsPrefixSumCostNat

/-- Binary-encoded `Min-Σ|Prefixsum|` belongs to `NP`. -/
theorem minAbsPrefixSum_mem_NP_bin : MinAbsPrefixSumDecision ∈ NP encMinAbsPrefixSumBin := by
  rw [minAbsPrefixSum_eq_set]
  exact ⟨Polynomial.X ^ 2,
    Graph.verifyOrdering (fun a : MinAbsPrefixSumInstance => List.range a.elements.length)
      minAbsPrefixSumCheck,
    Graph.computableInPolyTime_verifyOrdering
      computableInPolyTime_minAbsPrefixSum_V_bin
      computableInPolyTime_minAbsPrefixSum_check_bin,
    Graph.isVerifier_verifyOrdering minAbsPrefixSum_len_bin fun _ _ => Iff.rfl⟩

private lemma computableInPolyTime_minAbsPrefixSum_V_unary :
    ComputableInPolyTime
      (fun a : MinAbsPrefixSumInstance => List.range a.elements.length)
      encMinAbsPrefixSumUnary (encList encNat) := by
  have hunpack : ComputableInPolyTime
      (fun a : MinAbsPrefixSumInstance => (a.elements, a.bound))
      encMinAbsPrefixSumUnary (encPair (encList encIntUnary) encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have helems_un : ComputableInPolyTime (fun a : MinAbsPrefixSumInstance => a.elements)
      encMinAbsPrefixSumUnary (encList encIntUnary) :=
    (ComputableInPolyTime.fst (encList encIntUnary) encUnary).comp hunpack
  exact dpListUnaryToBin (ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encIntUnary).comp helems_un))

private lemma computableInPolyTime_minAbsPrefixSum_check_unary :
    ComputableInPolyTime
      (fun q : MinAbsPrefixSumInstance × List ℕ => minAbsPrefixSumCheck q.1 q.2)
      (encPair encMinAbsPrefixSumUnary (encList encNat)) encBool := by
  have hunpack : ComputableInPolyTime
      (fun a : MinAbsPrefixSumInstance => (a.elements, a.bound))
      encMinAbsPrefixSumUnary (encPair (encList encIntUnary) encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have helems_un : ComputableInPolyTime (fun a : MinAbsPrefixSumInstance => a.elements)
      encMinAbsPrefixSumUnary (encList encIntUnary) :=
    (ComputableInPolyTime.fst (encList encIntUnary) encUnary).comp hunpack
  have helems_bin : ComputableInPolyTime (fun a : MinAbsPrefixSumInstance => a.elements)
      encMinAbsPrefixSumUnary (encList encIntBin) := by
    have h := (ComputableInPolyTime.map computableInPolyTime_intUnary_to_intBin).comp helems_un
    convert h using 1
    funext a; simp
  have hbd_bin : ComputableInPolyTime (fun a : MinAbsPrefixSumInstance => a.bound)
      encMinAbsPrefixSumUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd (encList encIntUnary) encUnary).comp hunpack)
  exact computableInPolyTime_check_of_cost
    (fun a : MinAbsPrefixSumInstance => a.elements)
    (fun a : MinAbsPrefixSumInstance => a.bound)
    minAbsPrefixSumCostNat helems_bin hbd_bin computableInPolyTime_minAbsPrefixSumCostNat

/-- Unary-encoded `Min-Σ|Prefixsum|` belongs to `NP`. -/
theorem minAbsPrefixSum_mem_NP_unary : MinAbsPrefixSumDecision ∈ NP encMinAbsPrefixSumUnary := by
  rw [minAbsPrefixSum_eq_set]
  exact ⟨Polynomial.X ^ 2,
    Graph.verifyOrdering (fun a : MinAbsPrefixSumInstance => List.range a.elements.length)
      minAbsPrefixSumCheck,
    Graph.computableInPolyTime_verifyOrdering
      computableInPolyTime_minAbsPrefixSum_V_unary
      computableInPolyTime_minAbsPrefixSum_check_unary,
    Graph.isVerifier_verifyOrdering minAbsPrefixSum_len_unary fun _ _ => Iff.rfl⟩

/-! ### `p-WiggleMin` and `Weighted-p-WiggleMin` decision problems (unary and binary) -/

/-- Discrete nonnegative-integer instance `(series, numTimePoints, bound)` of `p-WiggleMin` or
`Weighted-p-WiggleMin` (`main.tex:294-314`). -/
@[ext]
structure WiggleMinInstance where
  /-- Time series rows `f_i(0), ..., f_i(ℓ - 1)`. -/
  series : List (List ℕ)
  /-- Number of time points `ℓ`. -/
  numTimePoints : ℕ
  /-- Decision threshold `k`. -/
  bound : ℕ

/-- Unary encoding of `WiggleMinInstance` (for strong NP-completeness, Corollary 3.8 & Thm 4.2). -/
def encWiggleMinUnary : WiggleMinInstance ↪ List Bool :=
  ⟨fun inst =>
      encPair (encPair (encList (encList encUnary)) encUnary) encUnary
        ((inst.series, inst.numTimePoints), inst.bound),
    fun a b h => by
      have hp := (encPair (encPair (encList (encList encUnary)) encUnary) encUnary).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩

/-- Unfolding equation for `encWiggleMinUnary`. -/
theorem encWiggleMinUnary_apply (inst : WiggleMinInstance) :
    encWiggleMinUnary inst =
      encPair (encPair (encList (encList encUnary)) encUnary) encUnary
        ((inst.series, inst.numTimePoints), inst.bound) := by
  rfl

/-- Binary encoding of `WiggleMinInstance`. -/
def encWiggleMinBin : WiggleMinInstance ↪ List Bool :=
  ⟨fun inst =>
      encPair (encPair (encList (encList encNat)) encNat) encNat
        ((inst.series, inst.numTimePoints), inst.bound),
    fun a b h => by
      have hp := (encPair (encPair (encList (encList encNat)) encNat) encNat).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩

/-- Unfolding equation for `encWiggleMinBin`. -/
theorem encWiggleMinBin_apply (inst : WiggleMinInstance) :
    encWiggleMinBin inst =
      encPair (encPair (encList (encList encNat)) encNat) encNat
        ((inst.series, inst.numTimePoints), inst.bound) := by
  rfl

/-- Interpret a list of nonnegative integer rows as a real time-series family
`Fin n → Fin ℓ → ℝ`. -/
def matrixOfNatRows (rows : List (List ℕ)) (ℓ : ℕ) : Fin rows.length → Fin ℓ → ℝ :=
  fun i j => ((rows[i.val].getD j.val 0 : ℕ) : ℝ)

/-- Entrywise unfolding equation for `matrixOfNatRows`. -/
theorem matrixOfNatRows_apply (rows : List (List ℕ)) (ℓ : ℕ)
    (i : Fin rows.length) (j : Fin ℓ) :
    matrixOfNatRows rows ℓ i j = ((rows[i.val].getD j.val 0 : ℕ) : ℝ) := by
  rfl

/-- Every `matrixOfNatRows` is a valid nonnegative time-series family. -/
theorem isTimeSeriesFamily_matrixOfNatRows (rows : List (List ℕ)) (ℓ : ℕ) :
    IsTimeSeriesFamily (matrixOfNatRows rows ℓ) := by
  rw [isTimeSeriesFamily_iff]
  intro i j
  exact Nat.cast_nonneg _

/-- Decision variant of `p-WiggleMin`: valid `ℓ`-time-point instance (`ℓ ≥ 1`) admitting a
permutation `π` with `pWiggleCost p F π ≤ bound` (`main.tex:504, 828`). -/
def PWiggleMinDecision (p : ℕ) : Set WiggleMinInstance :=
  {inst | 1 ≤ inst.numTimePoints ∧
    (∀ row ∈ inst.series, row.length = inst.numTimePoints) ∧
    ∃ π : Equiv.Perm (Fin inst.series.length),
      pWiggleCost p (matrixOfNatRows inst.series inst.numTimePoints) π ≤ (inst.bound : ℝ)}

/-- Membership characterization for `PWiggleMinDecision`. -/
theorem mem_pWiggleMinDecision_iff {p : ℕ} {inst : WiggleMinInstance} :
    inst ∈ PWiggleMinDecision p ↔
      1 ≤ inst.numTimePoints ∧
      (∀ row ∈ inst.series, row.length = inst.numTimePoints) ∧
      ∃ π : Equiv.Perm (Fin inst.series.length),
        pWiggleCost p (matrixOfNatRows inst.series inst.numTimePoints) π ≤
          (inst.bound : ℝ) := by rfl

/-- Constant-time-point decision variant of `p-WiggleMin` with fixed `ℓ` (`main.tex:504`). -/
def PWiggleMinConstTimeDecision (p ℓ : ℕ) : Set WiggleMinInstance :=
  {inst | inst.numTimePoints = ℓ ∧ inst ∈ PWiggleMinDecision p}

/-- Membership characterization for `PWiggleMinConstTimeDecision`. -/
theorem mem_pWiggleMinConstTimeDecision_iff {p ℓ : ℕ} {inst : WiggleMinInstance} :
    inst ∈ PWiggleMinConstTimeDecision p ℓ ↔
      inst.numTimePoints = ℓ ∧ inst ∈ PWiggleMinDecision p := by rfl

/-- Decision variant of `Weighted-p-WiggleMin`: valid `ℓ`-time-point instance (`ℓ ≥ 1`) admitting
a permutation `π` with `weightedPWiggleCost p F π ≤ bound` (`main.tex:504, 828`). -/
def WeightedPWiggleMinDecision (p : ℕ) : Set WiggleMinInstance :=
  {inst | 1 ≤ inst.numTimePoints ∧
    (∀ row ∈ inst.series, row.length = inst.numTimePoints) ∧
    ∃ π : Equiv.Perm (Fin inst.series.length),
      weightedPWiggleCost p (matrixOfNatRows inst.series inst.numTimePoints) π ≤ (inst.bound : ℝ)}

/-- Membership characterization for `WeightedPWiggleMinDecision`. -/
theorem mem_weightedPWiggleMinDecision_iff {p : ℕ} {inst : WiggleMinInstance} :
    inst ∈ WeightedPWiggleMinDecision p ↔
      1 ≤ inst.numTimePoints ∧
      (∀ row ∈ inst.series, row.length = inst.numTimePoints) ∧
      ∃ π : Equiv.Perm (Fin inst.series.length),
        weightedPWiggleCost p (matrixOfNatRows inst.series inst.numTimePoints) π ≤
          (inst.bound : ℝ) := by rfl

/-- Constant-time-point decision variant of `Weighted-p-WiggleMin` with fixed `ℓ`
(`main.tex:504`). -/
def WeightedPWiggleMinConstTimeDecision (p ℓ : ℕ) : Set WiggleMinInstance :=
  {inst | inst.numTimePoints = ℓ ∧ inst ∈ WeightedPWiggleMinDecision p}

/-- Membership characterization for `WeightedPWiggleMinConstTimeDecision`. -/
theorem mem_weightedPWiggleMinConstTimeDecision_iff {p ℓ : ℕ} {inst : WiggleMinInstance} :
    inst ∈ WeightedPWiggleMinConstTimeDecision p ℓ ↔
      inst.numTimePoints = ℓ ∧ inst ∈ WeightedPWiggleMinDecision p := by rfl

/-- Discrete signed wiggle of the `i`-th upper border between time points `t` and `t + 1` for a
reordered list of nonnegative integer time series `rowsP`. -/
def wiggleIntAt (rowsP : List (List ℕ)) (i t : ℕ) : ℤ :=
  ((rowsP.take (i + 1)).map fun row =>
    ((row.getD (t + 1) 0 : ℕ) : ℤ) - ((row.getD t 0 : ℕ) : ℤ)).sum

/-- Discrete natural-valued `p`-wiggle cost of an index ordering `pIdx` on integer time series
`rows`. -/
def pWiggleCostNat (p : ℕ) (rows : List (List ℕ)) (pIdx : List ℕ) : ℕ :=
  let rowsP := pIdx.map fun idx => rows.getD (min rows.length idx) []
  let ℓ := (rows.headD []).length
  ((List.range pIdx.length).map fun i =>
    ((List.range (ℓ - 1)).map fun t => (wiggleIntAt rowsP i t).natAbs ^ p).sum).sum

/-- Four times the discrete border weight `4 * borderWeight` at border `i` and interval `t`. -/
def fourBorderWeightNat (rowsP : List (List ℕ)) (i t : ℕ) : ℕ :=
  let r0 := rowsP.getD i []
  if i + 1 < rowsP.length then
    let r1 := rowsP.getD (i + 1) []
    r0.getD t 0 + r0.getD (t + 1) 0 + r1.getD t 0 + r1.getD (t + 1) 0
  else
    r0.getD t 0 + r0.getD (t + 1) 0

/-- Discrete natural-valued objective `4 * weightedPWiggleCost` of an index ordering `pIdx` on
integer time series `rows`. -/
def fourWeightedPWiggleCostNat (p : ℕ) (rows : List (List ℕ)) (pIdx : List ℕ) : ℕ :=
  let rowsP := pIdx.map fun idx => rows.getD (min rows.length idx) []
  let ℓ := (rows.headD []).length
  ((List.range pIdx.length).map fun i =>
    ((List.range (ℓ - 1)).map fun t =>
      fourBorderWeightNat rowsP i t * (wiggleIntAt rowsP i t).natAbs ^ p).sum).sum

private def pWiggleMinCheck (p : ℕ) (inst : WiggleMinInstance) (pIdx : List ℕ) : Bool :=
  decide (1 ≤ inst.numTimePoints) &&
  (inst.series.all fun row => row.length == inst.numTimePoints) &&
  decide (pWiggleCostNat p inst.series pIdx ≤ inst.bound)

private def weightedPWiggleMinCheck (p : ℕ) (inst : WiggleMinInstance) (pIdx : List ℕ) : Bool :=
  decide (1 ≤ inst.numTimePoints) &&
  (inst.series.all fun row => row.length == inst.numTimePoints) &&
  decide (fourWeightedPWiggleCostNat p inst.series pIdx ≤ 4 * inst.bound)

private lemma wiggleIntAt_eq {rows : List (List ℕ)} {ℓ : ℕ} {pIdx : List ℕ}
    (hnd : pIdx.Nodup) (hmem : ∀ v, v ∈ pIdx ↔ v ∈ List.range rows.length)
    (i : Fin rows.length) (t : Fin (ℓ - 1)) :
    let rowsP := pIdx.map fun idx => rows.getD (min rows.length idx) []
    (wiggleIntAt rowsP i.val t.val : ℝ) =
      wiggle (matrixOfNatRows rows ℓ) (permOfList pIdx hnd hmem) (i.val + 1) t := by
  have hlen : pIdx.length = rows.length := length_of_nodup_mem_range hnd hmem
  let π := permOfList pIdx hnd hmem
  intro rowsP
  have hrowsP_len : rowsP.length = rows.length := by simp [rowsP, hlen]
  have hrowsP_get : ∀ k : Fin rows.length, rowsP[k.val]'(by omega) = rows[(π k).val] := by
    intro k
    have hpk : pIdx[k.val]'(by omega) < rows.length :=
      List.mem_range.mp ((hmem _).mp (List.getElem_mem _))
    simp only [rowsP, List.getElem_map, Nat.min_eq_right hpk.le, List.getD, hpk,
      List.getElem?_eq_getElem, Option.getD_some]
    rfl
  unfold wiggleIntAt
  rw [wiggle_eq_sum]
  have htake : rowsP.take (i.val + 1) =
      (List.range (i.val + 1)).map fun k =>
        if hk : k < rows.length then rows[(π ⟨k, hk⟩).val] else [] := by
    apply List.ext_getElem (by simp [hrowsP_len])
    intro k hk _
    have hk_n : k < rows.length := by simp at hk; omega
    simp only [List.getElem_take, List.getElem_map, List.getElem_range, hk_n, ↓reduceDIte]
    exact hrowsP_get ⟨k, hk_n⟩
  rw [htake, List.map_map, list_sum_map_range]
  push_cast
  refine Finset.sum_bij (fun (k : Fin (i.val + 1)) _ => (⟨k.val, by omega⟩ : Fin rows.length))
    ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
  · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk
    have hklt : k.val < i.val + 1 := (Finset.mem_filter.mp hk).2
    exact ⟨⟨k.val, hklt⟩, Finset.mem_univ _, rfl⟩
  · intro k _
    have hkn : k.val < rows.length := by omega
    simp only [Function.comp_def, hkn, ↓reduceDIte, matrixOfNatRows]
    push_cast; rfl

/-- Exact agreement between `pWiggleCostNat` and `pWiggleCost` on uniform-length integer time
series. -/
theorem pWiggleCostNat_eq {p ℓ : ℕ} {rows : List (List ℕ)} {pIdx : List ℕ}
    (hrows : ∀ row ∈ rows, row.length = ℓ)
    (hnd : pIdx.Nodup) (hmem : ∀ v, v ∈ pIdx ↔ v ∈ List.range rows.length) :
    (pWiggleCostNat p rows pIdx : ℝ) =
      pWiggleCost p (matrixOfNatRows rows ℓ) (permOfList pIdx hnd hmem) := by
  have hlen : pIdx.length = rows.length := length_of_nodup_mem_range hnd hmem
  unfold pWiggleCostNat
  rw [pWiggleCost_eq_sum]
  dsimp only
  cases rows with
  | nil =>
    have hp0 : pIdx.length = 0 := hlen
    simp [hp0]
  | cons r0 rs =>
    have hℓ : (List.headD (r0 :: rs) []).length = ℓ := hrows r0 (List.mem_cons_self ..)
    rw [hℓ, hlen, list_sum_map_range]
    simp_rw [list_sum_map_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    have hw := wiggleIntAt_eq (rows := r0 :: rs) (ℓ := ℓ) hnd hmem i t
    rw [← hw]
    set rowsP := pIdx.map fun idx => (r0 :: rs).getD (min (r0 :: rs).length idx) []
    have hnatAbs : (((wiggleIntAt rowsP i.val t.val).natAbs : ℕ) : ℝ) =
        |((wiggleIntAt rowsP i.val t.val : ℤ) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hnatAbs]

/-- Exact agreement between `fourWeightedPWiggleCostNat` and `4 * weightedPWiggleCost` on
uniform-length integer time series. -/
theorem fourWeightedPWiggleCostNat_eq {p ℓ : ℕ} {rows : List (List ℕ)} {pIdx : List ℕ}
    (hrows : ∀ row ∈ rows, row.length = ℓ)
    (hnd : pIdx.Nodup) (hmem : ∀ v, v ∈ pIdx ↔ v ∈ List.range rows.length) :
    (fourWeightedPWiggleCostNat p rows pIdx : ℝ) =
      4 * weightedPWiggleCost p (matrixOfNatRows rows ℓ) (permOfList pIdx hnd hmem) := by
  have hlen : pIdx.length = rows.length := length_of_nodup_mem_range hnd hmem
  unfold fourWeightedPWiggleCostNat
  rw [weightedPWiggleCost_eq_sum, Finset.mul_sum]
  dsimp only
  cases rows with
  | nil =>
    have hp0 : pIdx.length = 0 := hlen
    simp [hp0]
  | cons r0 rs =>
    set rows' := r0 :: rs
    set rowsP := pIdx.map fun idx => rows'.getD (min rows'.length idx) []
    have hrowsP_len : rowsP.length = rows'.length := by simp [rowsP, hlen]
    have hrowsP_get : ∀ k : Fin rows'.length,
        rowsP.getD k.val [] = rows'[(permOfList pIdx hnd hmem k).val] := by
      intro k
      have hpk : pIdx[k.val]'(by omega) < rows'.length :=
        List.mem_range.mp ((hmem _).mp (List.getElem_mem _))
      have hk' : k.val < rowsP.length := by omega
      rw [List.getD_eq_getElem _ _ hk']
      simp only [rowsP, List.getElem_map, Nat.min_eq_right hpk.le, List.getD, hpk,
        List.getElem?_eq_getElem, Option.getD_some, permOfList_val]
    have hℓ : (rows'.headD []).length = ℓ := hrows r0 (List.mem_cons_self ..)
    rw [hℓ, hlen, list_sum_map_range]
    simp_rw [list_sum_map_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hw := wiggleIntAt_eq (rows := rows') (ℓ := ℓ) hnd hmem i t
    have hbw : (fourBorderWeightNat rowsP i.val t.val : ℝ) =
        4 * borderWeight (matrixOfNatRows rows' ℓ) (permOfList pIdx hnd hmem) i t := by
      rw [borderWeight_eq]
      unfold fourBorderWeightNat
      rw [hrowsP_len]
      by_cases hi : i.val + 1 < rows'.length
      · simp only [hi, ↓reduceIte, ↓reduceDIte, hrowsP_get i, hrowsP_get ⟨i.val + 1, hi⟩,
          matrixOfNatRows]
        push_cast; ring
      · simp only [hi, ↓reduceIte, ↓reduceDIte, hrowsP_get i, matrixOfNatRows]
        push_cast; ring
    rw [hbw, ← hw]
    have hnatAbs : (((wiggleIntAt rowsP i.val t.val).natAbs : ℕ) : ℝ) =
        |((wiggleIntAt rowsP i.val t.val : ℤ) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hnatAbs]
    ring

private lemma computableInPolyTime_wiggleIntAt :
    ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => wiggleIntAt q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encIntBin := by
  let encQ := encPair (encPair (encList (encList encNat)) encUnary) encUnary
  have hrows : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.1)
      encQ (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ht : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have htake := ComputableInPolyTime.listTakeWithInput hrows
    (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1))
  have hdiffs : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × ℕ =>
        (q.1.1.take (q.1.2 + 1)).map fun row =>
          ((row.getD (q.2 + 1) 0 : ℕ) : ℤ) - ((row.getD q.2 0 : ℕ) : ℤ))
      encQ (encList encIntBin) := by
    refine ComputableInPolyTime.mapWithInput htake ?_
    have hrow : ComputableInPolyTime
        (fun r : ((List (List ℕ) × ℕ) × ℕ) × List ℕ => r.2)
        (encPair encQ (encList encNat)) (encList encNat) := ComputableInPolyTime.snd _ _
    have ht' := ht.comp (ComputableInPolyTime.fst encQ (encList encNat))
    have hv1 := ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.listGetDWithInput hrow
        (ComputableInPolyTime.unary_add' ht' (ComputableInPolyTime.const 1)) 0)
    have hv0 := ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.listGetDWithInput hrow ht' 0)
    exact ComputableInPolyTime.intBin_sub' hv1 hv0
  unfold wiggleIntAt
  exact ComputableInPolyTime.intBin_sum.comp hdiffs

private lemma computableInPolyTime_fourBorderWeightNat :
    ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => fourBorderWeightNat q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encNat := by
  let encQ := encPair (encPair (encList (encList encNat)) encUnary) encUnary
  have hrows : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.1)
      encQ (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ht : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hr0 := ComputableInPolyTime.listGetDWithInput hrows hi []
  have hr1 := ComputableInPolyTime.listGetDWithInput hrows
    (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)) []
  have ht1 := ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)
  have h00 := ComputableInPolyTime.listGetDWithInput hr0 ht 0
  have h01 := ComputableInPolyTime.listGetDWithInput hr0 ht1 0
  have h10 := ComputableInPolyTime.listGetDWithInput hr1 ht 0
  have h11 := ComputableInPolyTime.listGetDWithInput hr1 ht1 0
  have hcond : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × ℕ => decide (q.1.2 + 1 < q.1.1.length)) encQ encBool := by
    have hsub := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 2))
      ((ComputableInPolyTime.length_list (encList encNat)).comp hrows)
    have hbeq := ComputableInPolyTime.unary_beq hsub (ComputableInPolyTime.const 0)
    have hfun : (fun q : (List (List ℕ) × ℕ) × ℕ => decide (q.1.2 + 1 < q.1.1.length)) =
        (fun q => (q.1.2 + 2 - q.1.1.length) == 0) := by
      funext q; by_cases h : q.1.2 + 1 < q.1.1.length
      · simp [h]; omega
      · simp [h]; omega
    rwa [hfun]
  have hsum0 := ComputableInPolyTime.binary_add' h00 h01
  have hsumAll := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' hsum0 h10) h11
  have hite := ComputableInPolyTime.ite' hcond hsumAll hsum0
  convert hite using 1
  funext q
  simp [fourBorderWeightNat]

/-- Evaluating `pWiggleCostNat p rows pIdx` in binary takes polynomial time for each fixed `p`. -/
theorem computableInPolyTime_pWiggleCostNat (p : ℕ) :
    ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => pWiggleCostNat p q.1 q.2)
      (encPair (encList (encList encNat)) (encList encNat)) encNat := by
  let encQ := encPair (encList (encList encNat)) (encList encNat)
  have hrows : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => q.1)
      encQ (encList (encList encNat)) := ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => q.2) encQ (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hrlen := (ComputableInPolyTime.length_list (encList encNat)).comp hrows
  have hplen := (ComputableInPolyTime.length_list encNat).comp hp
  have hrowsP : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ => q.2.map fun idx => q.1.getD (min q.1.length idx) [])
      encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput hp ?_
    exact ComputableInPolyTime.listGetDWithInput (hrows.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.binary_min_unary'
        (hrlen.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)) []
  have hℓ : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => (q.1.headD []).length)
      encQ encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.headD (encA := encList encNat) []).comp hrows)
  have houter : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ =>
        (List.range q.2.length).map fun i =>
          ((List.range ((q.1.headD []).length - 1)).map fun t =>
            (wiggleIntAt (q.2.map fun idx => q.1.getD (min q.1.length idx) []) i t).natAbs ^ p).sum)
      encQ (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hplen) ?_
    have hrngT : ComputableInPolyTime
        (fun r : (List (List ℕ) × List ℕ) × ℕ => List.range ((r.1.1.headD []).length - 1))
        (encPair encQ encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub' (hℓ.comp (ComputableInPolyTime.fst encQ encUnary))
          (ComputableInPolyTime.const 1))
    refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hrngT ?_)
    have hbase := ComputableInPolyTime.intBin_natAbs.comp
      (computableInPolyTime_wiggleIntAt.comp
        (dpPair
          (dpPair
            (hrowsP.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _)))
    exact ComputableInPolyTime.binary_pow' hbase (ComputableInPolyTime.const p)
  unfold pWiggleCostNat
  exact ComputableInPolyTime.binary_sum.comp houter

/-- Evaluating `fourWeightedPWiggleCostNat p rows pIdx` in binary takes polynomial time for each
fixed `p`. -/
theorem computableInPolyTime_fourWeightedPWiggleCostNat (p : ℕ) :
    ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => fourWeightedPWiggleCostNat p q.1 q.2)
      (encPair (encList (encList encNat)) (encList encNat)) encNat := by
  let encQ := encPair (encList (encList encNat)) (encList encNat)
  have hrows : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => q.1)
      encQ (encList (encList encNat)) := ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => q.2) encQ (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hrlen := (ComputableInPolyTime.length_list (encList encNat)).comp hrows
  have hplen := (ComputableInPolyTime.length_list encNat).comp hp
  have hrowsP : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ => q.2.map fun idx => q.1.getD (min q.1.length idx) [])
      encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput hp ?_
    exact ComputableInPolyTime.listGetDWithInput (hrows.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.binary_min_unary'
        (hrlen.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)) []
  have hℓ : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => (q.1.headD []).length)
      encQ encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.headD (encA := encList encNat) []).comp hrows)
  have houter : ComputableInPolyTime
      (fun q : List (List ℕ) × List ℕ =>
        (List.range q.2.length).map fun i =>
          ((List.range ((q.1.headD []).length - 1)).map fun t =>
            fourBorderWeightNat (q.2.map fun idx => q.1.getD (min q.1.length idx) []) i t *
            (wiggleIntAt (q.2.map fun idx => q.1.getD (min q.1.length idx) []) i t).natAbs ^ p).sum)
      encQ (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hplen) ?_
    have hrngT : ComputableInPolyTime
        (fun r : (List (List ℕ) × List ℕ) × ℕ => List.range ((r.1.1.headD []).length - 1))
        (encPair encQ encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub' (hℓ.comp (ComputableInPolyTime.fst encQ encUnary))
          (ComputableInPolyTime.const 1))
    refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hrngT ?_)
    let encQ1 := encPair encQ encUnary
    have harg : ComputableInPolyTime
        (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
          ((r.1.1.2.map fun idx => r.1.1.1.getD (min r.1.1.1.length idx) [], r.1.2), r.2))
        (encPair encQ1 encUnary)
        (encPair (encPair (encList (encList encNat)) encUnary) encUnary) :=
      dpPair
        (dpPair
          (hrowsP.comp ((ComputableInPolyTime.fst encQ encUnary).comp
            (ComputableInPolyTime.fst encQ1 encUnary)))
          ((ComputableInPolyTime.snd encQ encUnary).comp
            (ComputableInPolyTime.fst encQ1 encUnary)))
        (ComputableInPolyTime.snd encQ1 encUnary)
    have hbw := computableInPolyTime_fourBorderWeightNat.comp harg
    have hpow := ComputableInPolyTime.binary_pow'
      (ComputableInPolyTime.intBin_natAbs.comp (computableInPolyTime_wiggleIntAt.comp harg))
      (ComputableInPolyTime.const p)
    exact ComputableInPolyTime.binary_mul.comp (dpPair hbw hpow)
  unfold fourWeightedPWiggleCostNat
  exact ComputableInPolyTime.binary_sum.comp houter

private lemma wiggle_length_series_le_encUnary (a : WiggleMinInstance) :
    a.series.length ≤ (encWiggleMinUnary a).length :=
  (length_le_length_encList (encList encUnary) a.series).trans
    ((length_le_encPair_left _ _ (a.series, a.numTimePoints)).trans
      (length_le_encPair_left _ _ ((a.series, a.numTimePoints), a.bound)))

private lemma computableInPolyTime_wiggle_unpack :
    ComputableInPolyTime
      (fun a : WiggleMinInstance => ((a.series, a.numTimePoints), a.bound))
      encWiggleMinUnary (encPair (encPair (encList (encList encUnary)) encUnary) encUnary) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private lemma computableInPolyTime_wiggle_series_unary :
    ComputableInPolyTime (fun a : WiggleMinInstance => a.series)
      encWiggleMinUnary (encList (encList encUnary)) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
    computableInPolyTime_wiggle_unpack

private lemma computableInPolyTime_wiggle_numTimePoints_unary :
    ComputableInPolyTime (fun a : WiggleMinInstance => a.numTimePoints)
      encWiggleMinUnary encUnary :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
    computableInPolyTime_wiggle_unpack

private lemma computableInPolyTime_wiggle_bound_bin :
    ComputableInPolyTime (fun a : WiggleMinInstance => a.bound)
      encWiggleMinUnary encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_wiggle_unpack)

private lemma computableInPolyTime_wiggle_rowsBin_of_unary :
    ComputableInPolyTime (fun a : WiggleMinInstance => a.series)
      encWiggleMinUnary (encList (encList encNat)) := by
  have hrow_conv : ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encNat) :=
    dpListUnaryToBin ComputableInPolyTime.id'
  have h := (ComputableInPolyTime.map hrow_conv).comp computableInPolyTime_wiggle_series_unary
  convert h using 1
  funext a; simp

/-- Unary-encoded `p-WiggleMin` belongs to `NP` for every `p : ℕ`. -/
theorem pWiggleMin_mem_NP_unary (p : ℕ) : PWiggleMinDecision p ∈ NP encWiggleMinUnary := by
  have hset : PWiggleMinDecision p =
      {a : WiggleMinInstance | ∃ pIdx, pIdx.Nodup ∧ (∀ v, v ∈ pIdx ↔
        v ∈ List.range a.series.length) ∧
        pWiggleMinCheck p a pIdx = true} := by
    ext a
    simp only [Set.mem_ofPred_eq, PWiggleMinDecision, pWiggleMinCheck, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h1, hrows, hπ⟩
      obtain ⟨pIdx, hnd, hmem, hle⟩ := perm_iff_enumerates_range.mp hπ
      refine ⟨pIdx, hnd, hmem, ⟨h1, hrows⟩, ?_⟩
      rw [← pWiggleCostNat_eq (p := p) hrows hnd hmem] at hle
      exact_mod_cast hle
    · rintro ⟨pIdx, hnd, hmem, ⟨h1, hrows⟩, hle⟩
      refine ⟨h1, hrows, perm_iff_enumerates_range.mpr ⟨pIdx, hnd, hmem, ?_⟩⟩
      rw [← pWiggleCostNat_eq (p := p) hrows hnd hmem]
      exact_mod_cast hle
  rw [hset]
  refine ⟨Polynomial.X ^ 2,
    Graph.verifyOrdering (fun a : WiggleMinInstance => List.range a.series.length)
      (pWiggleMinCheck p), ?_,
    Graph.isVerifier_verifyOrdering (fun a => by
      rw [List.length_range]; exact wiggle_length_series_le_encUnary a) fun _ _ => Iff.rfl⟩
  have hser_un := computableInPolyTime_wiggle_series_unary
  have hℓ_un := computableInPolyTime_wiggle_numTimePoints_unary
  have hbd_bin := computableInPolyTime_wiggle_bound_bin
  have hV : ComputableInPolyTime (fun a : WiggleMinInstance => List.range a.series.length)
      encWiggleMinUnary (encList encNat) :=
    dpListUnaryToBin (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list (encList encUnary)).comp hser_un))
  refine Graph.computableInPolyTime_verifyOrdering hV ?_
  let encQ := encPair encWiggleMinUnary (encList encNat)
  have hge1 : ComputableInPolyTime
      (fun q : WiggleMinInstance × List ℕ => decide (1 ≤ q.1.numTimePoints)) encQ encBool := by
    have hne := ComputableInPolyTime.bne
      (hℓ_un.comp (ComputableInPolyTime.fst encWiggleMinUnary (encList encNat)))
      (ComputableInPolyTime.const 0)
    have hfun : (fun q : WiggleMinInstance × List ℕ => decide (1 ≤ q.1.numTimePoints)) =
        (fun q => q.1.numTimePoints != 0) := by
      funext q; cases q.1.numTimePoints <;> simp
    rwa [hfun]
  have hall : ComputableInPolyTime
      (fun q : WiggleMinInstance × List ℕ =>
        q.1.series.all fun row => row.length == q.1.numTimePoints) encQ encBool :=
    ComputableInPolyTime.allWithInput (hser_un.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.length_list encUnary).comp (ComputableInPolyTime.snd _ _))
        (hℓ_un.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have hcost := dpBinLe
    ((computableInPolyTime_pWiggleCostNat p).comp
      (dpPair (computableInPolyTime_wiggle_rowsBin_of_unary.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)))
    (hbd_bin.comp (ComputableInPolyTime.fst _ _))
  unfold pWiggleMinCheck
  exact dpAnd (dpAnd hge1 hall) hcost

/-- Unary-encoded `Weighted-p-WiggleMin` belongs to `NP` for every `p : ℕ`. -/
theorem weightedPWiggleMin_mem_NP_unary (p : ℕ) :
    WeightedPWiggleMinDecision p ∈ NP encWiggleMinUnary := by
  have hset : WeightedPWiggleMinDecision p =
      {a : WiggleMinInstance | ∃ pIdx, pIdx.Nodup ∧ (∀ v, v ∈ pIdx ↔
        v ∈ List.range a.series.length) ∧
        weightedPWiggleMinCheck p a pIdx = true} := by
    ext a
    simp only [Set.mem_ofPred_eq, WeightedPWiggleMinDecision, weightedPWiggleMinCheck,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h1, hrows, hπ⟩
      obtain ⟨pIdx, hnd, hmem, hle⟩ := perm_iff_enumerates_range.mp hπ
      refine ⟨pIdx, hnd, hmem, ⟨h1, hrows⟩, ?_⟩
      have heq := fourWeightedPWiggleCostNat_eq (p := p) hrows hnd hmem
      have h4 : (fourWeightedPWiggleCostNat p a.series pIdx : ℝ) ≤ ((4 * a.bound : ℕ) : ℝ) := by
        rw [heq]; push_cast; linarith
      exact_mod_cast h4
    · rintro ⟨pIdx, hnd, hmem, ⟨h1, hrows⟩, hle⟩
      refine ⟨h1, hrows, perm_iff_enumerates_range.mpr ⟨pIdx, hnd, hmem, ?_⟩⟩
      have heq := fourWeightedPWiggleCostNat_eq (p := p) hrows hnd hmem
      have h4 : (fourWeightedPWiggleCostNat p a.series pIdx : ℝ) ≤ ((4 * a.bound : ℕ) : ℝ) := by
        exact_mod_cast hle
      rw [heq] at h4
      push_cast at h4
      linarith
  rw [hset]
  refine ⟨Polynomial.X ^ 2,
    Graph.verifyOrdering (fun a : WiggleMinInstance => List.range a.series.length)
      (weightedPWiggleMinCheck p), ?_,
    Graph.isVerifier_verifyOrdering (fun a => by
      rw [List.length_range]; exact wiggle_length_series_le_encUnary a) fun _ _ => Iff.rfl⟩
  have hser_un := computableInPolyTime_wiggle_series_unary
  have hℓ_un := computableInPolyTime_wiggle_numTimePoints_unary
  have hbd_bin := computableInPolyTime_wiggle_bound_bin
  have hV : ComputableInPolyTime (fun a : WiggleMinInstance => List.range a.series.length)
      encWiggleMinUnary (encList encNat) :=
    dpListUnaryToBin (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list (encList encUnary)).comp hser_un))
  refine Graph.computableInPolyTime_verifyOrdering hV ?_
  let encQ := encPair encWiggleMinUnary (encList encNat)
  have hge1 : ComputableInPolyTime
      (fun q : WiggleMinInstance × List ℕ => decide (1 ≤ q.1.numTimePoints)) encQ encBool := by
    have hne := ComputableInPolyTime.bne
      (hℓ_un.comp (ComputableInPolyTime.fst encWiggleMinUnary (encList encNat)))
      (ComputableInPolyTime.const 0)
    have hfun : (fun q : WiggleMinInstance × List ℕ => decide (1 ≤ q.1.numTimePoints)) =
        (fun q => q.1.numTimePoints != 0) := by
      funext q; cases q.1.numTimePoints <;> simp
    rwa [hfun]
  have hall : ComputableInPolyTime
      (fun q : WiggleMinInstance × List ℕ =>
        q.1.series.all fun row => row.length == q.1.numTimePoints) encQ encBool :=
    ComputableInPolyTime.allWithInput (hser_un.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.length_list encUnary).comp (ComputableInPolyTime.snd _ _))
        (hℓ_un.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have h4bd : ComputableInPolyTime (fun q : WiggleMinInstance × List ℕ => 4 * q.1.bound)
      encQ encNat :=
    ComputableInPolyTime.binary_mul.comp
      (dpPair (ComputableInPolyTime.const 4) (hbd_bin.comp (ComputableInPolyTime.fst _ _)))
  have hcost := dpBinLe
    ((computableInPolyTime_fourWeightedPWiggleCostNat p).comp
      (dpPair (computableInPolyTime_wiggle_rowsBin_of_unary.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)))
    h4bd
  unfold weightedPWiggleMinCheck
  exact dpAnd (dpAnd hge1 hall) hcost

/-- Unary-encoded constant-time-point `p-WiggleMin` belongs to `NP`. -/
theorem pWiggleMinConstTime_mem_NP_unary (p ℓ : ℕ) :
    PWiggleMinConstTimeDecision p ℓ ∈ NP encWiggleMinUnary := by
  obtain ⟨poly, V, hV_pt, hV_ver⟩ := pWiggleMin_mem_NP_unary p
  have hℓ_un := computableInPolyTime_wiggle_numTimePoints_unary
  have hc : ComputableInPolyTime (fun a : WiggleMinInstance => a.numTimePoints == ℓ)
      encWiggleMinUnary encBool :=
    ComputableInPolyTime.unary_beq hℓ_un (ComputableInPolyTime.const ℓ)
  refine ⟨poly, fun x => (x.1.numTimePoints == ℓ) && V x,
    dpAnd (hc.comp (ComputableInPolyTime.fst _ _)) hV_pt, ?_⟩
  have hset : PWiggleMinConstTimeDecision p ℓ =
      {a : WiggleMinInstance | (a.numTimePoints == ℓ) = true ∧ a ∈ PWiggleMinDecision p} := by
    ext a; simp [PWiggleMinConstTimeDecision]
  rw [hset]
  exact hV_ver.guard

/-- Unary-encoded constant-time-point `Weighted-p-WiggleMin` belongs to `NP`. -/
theorem weightedPWiggleMinConstTime_mem_NP_unary (p ℓ : ℕ) :
    WeightedPWiggleMinConstTimeDecision p ℓ ∈ NP encWiggleMinUnary := by
  obtain ⟨poly, V, hV_pt, hV_ver⟩ := weightedPWiggleMin_mem_NP_unary p
  have hℓ_un := computableInPolyTime_wiggle_numTimePoints_unary
  have hc : ComputableInPolyTime (fun a : WiggleMinInstance => a.numTimePoints == ℓ)
      encWiggleMinUnary encBool :=
    ComputableInPolyTime.unary_beq hℓ_un (ComputableInPolyTime.const ℓ)
  refine ⟨poly, fun x => (x.1.numTimePoints == ℓ) && V x,
    dpAnd (hc.comp (ComputableInPolyTime.fst _ _)) hV_pt, ?_⟩
  have hset : WeightedPWiggleMinConstTimeDecision p ℓ =
      {a : WiggleMinInstance |
        (a.numTimePoints == ℓ) = true ∧ a ∈ WeightedPWiggleMinDecision p} := by
    ext a; simp [WeightedPWiggleMinConstTimeDecision]
  rw [hset]
  exact hV_ver.guard

end Papers.arxiv_2506_21175
