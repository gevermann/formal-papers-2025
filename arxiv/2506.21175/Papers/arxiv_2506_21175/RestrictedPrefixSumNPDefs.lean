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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2506_21175.OneInTwoPartition
public import Papers.arxiv_2506_21175.OneNegPrefixSumHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Reduction Definitions, Polynomial-Time Bound, and Forward Direction

Defines `oneInTwoPartitionToOneNeg` (`main.tex:654-685`), proves it is polynomial-time computable in
binary (`computableInPolyTime_oneInTwoPartitionToOneNeg`), establishes the structural properties of
valid reduced instances (`validOneInTwoForRed_props`), and proves the forward direction plus the
empty and invalid cases. The backward direction and **Theorem 3.10** live in
`RestrictedPrefixSumNP.lean`.

## Main definitions

* `Papers.arxiv_2506_21175.oneInTwoPartitionToOneNeg`: polynomial-time reduction from
  `OneInTwoPartition` to binary `MinAbsPrefixSumOneNegDecision`.

## Main results

* `Papers.arxiv_2506_21175.computableInPolyTime_oneInTwoPartitionToOneNeg`.
* `Papers.arxiv_2506_21175.validOneInTwoForRed_props`.
* `Papers.arxiv_2506_21175.oneInTwoPartitionToOneNeg_valid_forward`.
* `Papers.arxiv_2506_21175.oneInTwoPartitionToOneNeg_invalid_iff`.
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private lemma npPair {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma npAnd {γ : Type} {encIn : γ ↪ List Bool} {p q : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) (hq : ComputableInPolyTime q encIn encBool) :
    ComputableInPolyTime (fun x => p x && q x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp (npPair hp hq)

private lemma npBinBeq {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => f x == g x) encIn encBool := by
  have hle1 := ComputableInPolyTime.binary_le' hf hg
  have hle2 := ComputableInPolyTime.binary_le' hg hf
  have hand := npAnd hle1 hle2
  have hfun : (fun x => decide (f x ≤ g x) && decide (g x ≤ f x)) =
      (fun x => f x == g x) := by
    funext x
    by_cases h : f x = g x
    · simp [h]
    · have hlt : f x < g x ∨ g x < f x := by omega
      rcases hlt with h1 | h1
      · have h2 : ¬ g x ≤ f x := by omega
        simp [h, h2]
      · have h2 : ¬ f x ≤ g x := by omega
        simp [h, h2]
  rwa [hfun] at hand

private lemma list_sum_eq_fin_sum_nat (l : List ℕ) :
    l.sum = ∑ i : Fin l.length, l[i.val] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, ih]
    change a + ∑ i : Fin t.length, t[i.val] = ∑ i : Fin (t.length + 1), (a :: t)[i.val]
    rw [Fin.sum_univ_succ]
    rfl

/-! ### Reduction `1-in-2 Partition ≤_p Min-Σ|Prefixsum|` (one negative element) -/

/-- Total sum of all entries across all pairs in `X`. -/
def sumPairs (X : OneInTwoPartitionInstance) : ℕ :=
  (X.map fun p => p.1 + p.2).sum

/-- Flattened list of all `2m` entries of `X`. -/
def flatPairs (X : OneInTwoPartitionInstance) : List ℕ :=
  X.flatMap fun p => [p.1, p.2]

/-- Unfolding equation for `flatPairs`. -/
theorem flatPairs_eq (X : OneInTwoPartitionInstance) :
    flatPairs X = X.flatMap fun p => [p.1, p.2] := by
  rfl

/-- Validity guard for the `1-in-2 Partition` reduction (`m ≥ 2`, positive, distinct, even sum,
`< M`). -/
def validOneInTwoForRed (X : OneInTwoPartitionInstance) : Bool :=
  let sumAll := sumPairs X
  let M := sumAll >>> 1
  let flat := flatPairs X
  decide (2 ≤ X.length) &&
    (X.all fun p => decide (0 < p.1) && decide (0 < p.2)) &&
    (flat.all fun v => flat.countP (fun u => u == v) == 1) &&
    ((sumAll &&& 1) == 0) &&
    (X.all fun p => decide (p.1 < M) && decide (p.2 < M))

/-- First positive block `S₁` of the Theorem 3.10 reduction (`main.tex:656`). -/
def redS1 (X : OneInTwoPartitionInstance) : List ℤ :=
  let m := X.length
  let M := sumPairs X >>> 1
  (List.range m).map fun i =>
    let p := X.getD i (0, 0)
    ((m * (p.1 + (i + 1) * M) : ℕ) : ℤ)

/-- Second positive block `S₂` of the Theorem 3.10 reduction (`main.tex:657`). -/
def redS2 (X : OneInTwoPartitionInstance) : List ℤ :=
  let m := X.length
  let M := sumPairs X >>> 1
  (List.range m).map fun i =>
    let p := X.getD i (0, 0)
    ((m * (p.2 + (i + 1) * M) : ℕ) : ℤ)

/-- Third positive block `S₃` of the Theorem 3.10 reduction (`main.tex:658`). -/
def redS3 (X : OneInTwoPartitionInstance) : List ℤ :=
  let m := X.length
  let M := sumPairs X >>> 1
  (List.range m).map fun i => (((i + 1) * m * M + 1 : ℕ) : ℤ)

/-- Target sum `M₁` of half of `S₁ ∪ S₂` (`main.tex:662`). -/
def redM1 (X : OneInTwoPartitionInstance) : ℕ :=
  let m := X.length
  let M := sumPairs X >>> 1
  let tri := (m * (m + 1)) >>> 1
  m * M + m * M * tri

/-- Sum `M₂` of `S₃` (`main.tex:663`). -/
def redM2 (X : OneInTwoPartitionInstance) : ℕ :=
  let m := X.length
  let M := sumPairs X >>> 1
  let tri := (m * (m + 1)) >>> 1
  m + m * M * tri

/-- Cost threshold `B` of the Theorem 3.10 reduction (`main.tex:684`). -/
def redBound (X : OneInTwoPartitionInstance) : ℕ :=
  let m := X.length
  let M := sumPairs X >>> 1
  ((List.range m).map fun i =>
    let p := X.getD i (0, 0)
    (m - i) * (m * (p.1 + (i + 1) * M) + m * (p.2 + (i + 1) * M) + ((i + 1) * m * M + 1))).sum

/-- Polynomial-time reduction from `OneInTwoPartition` to binary
`MinAbsPrefixSumOneNegDecision` (`main.tex:654-685`). -/
def oneInTwoPartitionToOneNeg (X : OneInTwoPartitionInstance) : MinAbsPrefixSumInstance :=
  if X.length == 0 then ⟨[-1, 1], 1⟩
  else if validOneInTwoForRed X then
    ⟨redS1 X ++ redS2 X ++ redS3 X ++ [-((redM1 X + redM2 X : ℕ) : ℤ)], redBound X⟩
  else ⟨[-2, 1, 1], 0⟩

private lemma computableInPolyTime_sumPairs :
    ComputableInPolyTime sumPairs encOneInTwoPartition encNat := by
  have hX : ComputableInPolyTime (fun X : OneInTwoPartitionInstance => X)
      encOneInTwoPartition (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.of_eq fun X => (encOneInTwoPartition_apply X).symm
  have hmap : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => X.map fun p => p.1 + p.2)
      encOneInTwoPartition (encList encNat) :=
    ComputableInPolyTime.mapWithInput hX
      (ComputableInPolyTime.binary_add'
        ((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd encOneInTwoPartition (encPair encNat encNat)))
        ((ComputableInPolyTime.snd encNat encNat).comp
          (ComputableInPolyTime.snd encOneInTwoPartition (encPair encNat encNat))))
  exact ComputableInPolyTime.binary_sum.comp hmap

private lemma computableInPolyTime_flatPairs :
    ComputableInPolyTime flatPairs encOneInTwoPartition (encList encNat) := by
  have hX : ComputableInPolyTime (fun X : OneInTwoPartitionInstance => X)
      encOneInTwoPartition (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.of_eq fun X => (encOneInTwoPartition_apply X).symm
  have hp1 := (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.snd encOneInTwoPartition (encPair encNat encNat))
  have hp2 := (ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.snd encOneInTwoPartition (encPair encNat encNat))
  have hnil : ComputableInPolyTime
      (fun _ : OneInTwoPartitionInstance × (ℕ × ℕ) => ([] : List ℕ))
      (encPair encOneInTwoPartition (encPair encNat encNat)) (encList encNat) :=
    ComputableInPolyTime.const []
  have hpairList : ComputableInPolyTime
      (fun q : OneInTwoPartitionInstance × (ℕ × ℕ) => [q.2.1, q.2.2])
      (encPair encOneInTwoPartition (encPair encNat encNat)) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (npPair hp1 ((ComputableInPolyTime.cons encNat).comp (npPair hp2 hnil)))
  exact ComputableInPolyTime.flatMapWithInput hX hpairList

private lemma computableInPolyTime_validOneInTwoForRed :
    ComputableInPolyTime validOneInTwoForRed encOneInTwoPartition encBool := by
  have hX : ComputableInPolyTime (fun X : OneInTwoPartitionInstance => X)
      encOneInTwoPartition (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.of_eq fun X => (encOneInTwoPartition_apply X).symm
  have hm_u : ComputableInPolyTime (fun X : OneInTwoPartitionInstance => X.length)
      encOneInTwoPartition encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hX
  have hm2 : ComputableInPolyTime (fun X : OneInTwoPartitionInstance => decide (2 ≤ X.length))
      encOneInTwoPartition encBool :=
    ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_to_binary.comp hm_u)
  have hsum := computableInPolyTime_sumPairs
  have hM : ComputableInPolyTime (fun X : OneInTwoPartitionInstance => sumPairs X >>> 1)
      encOneInTwoPartition encNat :=
    ComputableInPolyTime.binary_shiftRight' hsum (ComputableInPolyTime.const 1)
  have hallPos : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => X.all fun p => decide (0 < p.1) && decide (0 < p.2))
      encOneInTwoPartition encBool :=
    ComputableInPolyTime.allWithInput hX
      (npAnd
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
          ((ComputableInPolyTime.fst encNat encNat).comp
            (ComputableInPolyTime.snd encOneInTwoPartition (encPair encNat encNat))))
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
          ((ComputableInPolyTime.snd encNat encNat).comp
            (ComputableInPolyTime.snd encOneInTwoPartition (encPair encNat encNat)))))
  have hflat := computableInPolyTime_flatPairs
  have hcnt_inner : ComputableInPolyTime
      (fun q : OneInTwoPartitionInstance × ℕ =>
        (flatPairs q.1).countP (fun u => u == q.2) == 1)
      (encPair encOneInTwoPartition encNat) encBool :=
    ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.countPWithInput
        (hflat.comp (ComputableInPolyTime.fst encOneInTwoPartition encNat))
        (npBinBeq
          (ComputableInPolyTime.snd (encPair encOneInTwoPartition encNat) encNat)
          ((ComputableInPolyTime.snd encOneInTwoPartition encNat).comp
            (ComputableInPolyTime.fst (encPair encOneInTwoPartition encNat) encNat))))
      (ComputableInPolyTime.const 1)
  have hnd : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance =>
        (flatPairs X).all fun v => (flatPairs X).countP (fun u => u == v) == 1)
      encOneInTwoPartition encBool :=
    ComputableInPolyTime.allWithInput hflat hcnt_inner
  have heven : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => (sumPairs X &&& 1) == 0)
      encOneInTwoPartition encBool :=
    npBinBeq (ComputableInPolyTime.binary_and' hsum (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0)
  have hltM : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance =>
        X.all fun p => decide (p.1 < sumPairs X >>> 1) && decide (p.2 < sumPairs X >>> 1))
      encOneInTwoPartition encBool :=
    ComputableInPolyTime.allWithInput hX
      (npAnd
        (ComputableInPolyTime.binary_lt'
          ((ComputableInPolyTime.fst encNat encNat).comp
            (ComputableInPolyTime.snd encOneInTwoPartition (encPair encNat encNat)))
          (hM.comp (ComputableInPolyTime.fst encOneInTwoPartition (encPair encNat encNat))))
        (ComputableInPolyTime.binary_lt'
          ((ComputableInPolyTime.snd encNat encNat).comp
            (ComputableInPolyTime.snd encOneInTwoPartition (encPair encNat encNat)))
          (hM.comp (ComputableInPolyTime.fst encOneInTwoPartition (encPair encNat encNat)))))
  unfold validOneInTwoForRed
  exact npAnd (npAnd (npAnd (npAnd hm2 hallPos) hnd) heven) hltM

private lemma computableInPolyTime_redBase :
    ComputableInPolyTime (fun X : OneInTwoPartitionInstance => X.length)
      encOneInTwoPartition encUnary :=
  (ComputableInPolyTime.length_list (encPair encNat encNat)).comp
    (ComputableInPolyTime.of_eq fun X => (encOneInTwoPartition_apply X).symm)

private lemma computableInPolyTime_redHalf :
    ComputableInPolyTime (fun X : OneInTwoPartitionInstance => sumPairs X >>> 1)
      encOneInTwoPartition encNat :=
  ComputableInPolyTime.binary_shiftRight' computableInPolyTime_sumPairs
    (ComputableInPolyTime.const 1)

private lemma computableInPolyTime_redItem1 :
    ComputableInPolyTime
      (fun q : OneInTwoPartitionInstance × ℕ =>
        q.1.length * ((q.1.getD q.2 (0, 0)).1 + (q.2 + 1) * (sumPairs q.1 >>> 1)))
      (encPair encOneInTwoPartition encUnary) encNat := by
  have hX : ComputableInPolyTime (fun X : OneInTwoPartitionInstance => X)
      encOneInTwoPartition (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.of_eq fun X => (encOneInTwoPartition_apply X).symm
  have hXp := hX.comp (ComputableInPolyTime.fst encOneInTwoPartition encUnary)
  have hmp := (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_redBase).comp
    (ComputableInPolyTime.fst encOneInTwoPartition encUnary)
  have hMp := computableInPolyTime_redHalf.comp
    (ComputableInPolyTime.fst encOneInTwoPartition encUnary)
  have hi_u := ComputableInPolyTime.snd encOneInTwoPartition encUnary
  have hi_b := ComputableInPolyTime.unary_to_binary.comp hi_u
  have hp1 := (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.listGetDWithInput hXp hi_u (0, 0))
  exact ComputableInPolyTime.binary_mul' hmp
    (ComputableInPolyTime.binary_add' hp1
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_add' hi_b (ComputableInPolyTime.const 1)) hMp))

private lemma computableInPolyTime_redItem2 :
    ComputableInPolyTime
      (fun q : OneInTwoPartitionInstance × ℕ =>
        q.1.length * ((q.1.getD q.2 (0, 0)).2 + (q.2 + 1) * (sumPairs q.1 >>> 1)))
      (encPair encOneInTwoPartition encUnary) encNat := by
  have hX : ComputableInPolyTime (fun X : OneInTwoPartitionInstance => X)
      encOneInTwoPartition (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.of_eq fun X => (encOneInTwoPartition_apply X).symm
  have hXp := hX.comp (ComputableInPolyTime.fst encOneInTwoPartition encUnary)
  have hmp := (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_redBase).comp
    (ComputableInPolyTime.fst encOneInTwoPartition encUnary)
  have hMp := computableInPolyTime_redHalf.comp
    (ComputableInPolyTime.fst encOneInTwoPartition encUnary)
  have hi_u := ComputableInPolyTime.snd encOneInTwoPartition encUnary
  have hi_b := ComputableInPolyTime.unary_to_binary.comp hi_u
  have hp2 := (ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.listGetDWithInput hXp hi_u (0, 0))
  exact ComputableInPolyTime.binary_mul' hmp
    (ComputableInPolyTime.binary_add' hp2
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_add' hi_b (ComputableInPolyTime.const 1)) hMp))

private lemma computableInPolyTime_redItem3 :
    ComputableInPolyTime
      (fun q : OneInTwoPartitionInstance × ℕ =>
        (q.2 + 1) * q.1.length * (sumPairs q.1 >>> 1) + 1)
      (encPair encOneInTwoPartition encUnary) encNat := by
  have hmp := (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_redBase).comp
    (ComputableInPolyTime.fst encOneInTwoPartition encUnary)
  have hMp := computableInPolyTime_redHalf.comp
    (ComputableInPolyTime.fst encOneInTwoPartition encUnary)
  have hi_b := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.snd encOneInTwoPartition encUnary)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_add' hi_b (ComputableInPolyTime.const 1)) hmp) hMp)
    (ComputableInPolyTime.const 1)

private lemma computableInPolyTime_redS1 :
    ComputableInPolyTime redS1 encOneInTwoPartition (encList encIntBin) :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_redBase)
    (ComputableInPolyTime.intBin_natCast.comp computableInPolyTime_redItem1)

private lemma computableInPolyTime_redS2 :
    ComputableInPolyTime redS2 encOneInTwoPartition (encList encIntBin) :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_redBase)
    (ComputableInPolyTime.intBin_natCast.comp computableInPolyTime_redItem2)

private lemma computableInPolyTime_redS3 :
    ComputableInPolyTime redS3 encOneInTwoPartition (encList encIntBin) :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_redBase)
    (ComputableInPolyTime.intBin_natCast.comp computableInPolyTime_redItem3)

private lemma computableInPolyTime_redM1 :
    ComputableInPolyTime redM1 encOneInTwoPartition encNat := by
  have hm_b := ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_redBase
  have htri : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => (X.length * (X.length + 1)) >>> 1)
      encOneInTwoPartition encNat :=
    ComputableInPolyTime.binary_shiftRight'
      (ComputableInPolyTime.binary_mul' hm_b
        (ComputableInPolyTime.binary_add' hm_b (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 1)
  have hmM := ComputableInPolyTime.binary_mul' hm_b computableInPolyTime_redHalf
  exact ComputableInPolyTime.binary_add' hmM (ComputableInPolyTime.binary_mul' hmM htri)

private lemma computableInPolyTime_redM2 :
    ComputableInPolyTime redM2 encOneInTwoPartition encNat := by
  have hm_b := ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_redBase
  have htri : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => (X.length * (X.length + 1)) >>> 1)
      encOneInTwoPartition encNat :=
    ComputableInPolyTime.binary_shiftRight'
      (ComputableInPolyTime.binary_mul' hm_b
        (ComputableInPolyTime.binary_add' hm_b (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 1)
  have hmM := ComputableInPolyTime.binary_mul' hm_b computableInPolyTime_redHalf
  exact ComputableInPolyTime.binary_add' hm_b (ComputableInPolyTime.binary_mul' hmM htri)

private lemma computableInPolyTime_redBound :
    ComputableInPolyTime redBound encOneInTwoPartition encNat := by
  have hmp := (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_redBase).comp
    (ComputableInPolyTime.fst encOneInTwoPartition encUnary)
  have hi_b := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.snd encOneInTwoPartition encUnary)
  exact ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp computableInPolyTime_redBase)
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_sub' hmp hi_b)
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' computableInPolyTime_redItem1
            computableInPolyTime_redItem2)
          computableInPolyTime_redItem3)))

private lemma npCongr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : f = g) :
    ComputableInPolyTime g encIn encOut :=
  h ▸ hf

private lemma computableInPolyTime_redBody :
    ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance =>
        (⟨redS1 X ++ redS2 X ++ redS3 X ++ [-((redM1 X + redM2 X : ℕ) : ℤ)],
          redBound X⟩ : MinAbsPrefixSumInstance))
      encOneInTwoPartition encMinAbsPrefixSumBin := by
  have hsumM : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => redM1 X + redM2 X)
      encOneInTwoPartition encNat :=
    ComputableInPolyTime.binary_add' computableInPolyTime_redM1 computableInPolyTime_redM2
  have hnegVal : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => -((redM1 X + redM2 X : ℕ) : ℤ))
      encOneInTwoPartition encIntBin :=
    npCongr (ComputableInPolyTime.intBin_neg.comp
      (npCongr (ComputableInPolyTime.intBin_natCast.comp hsumM) rfl)) rfl
  have hneg : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => [-((redM1 X + redM2 X : ℕ) : ℤ)])
      encOneInTwoPartition (encList encIntBin) :=
    npCongr ((ComputableInPolyTime.cons encIntBin).comp
      (npPair hnegVal (ComputableInPolyTime.const ([] : List ℤ)))) rfl
  have h12 : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => redS1 X ++ redS2 X)
      encOneInTwoPartition (encList encIntBin) :=
    npCongr ((ComputableInPolyTime.listAppend encIntBin).comp
      (npPair computableInPolyTime_redS1 computableInPolyTime_redS2)) rfl
  have h123 : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => redS1 X ++ redS2 X ++ redS3 X)
      encOneInTwoPartition (encList encIntBin) :=
    npCongr ((ComputableInPolyTime.listAppend encIntBin).comp
      (npPair h12 computableInPolyTime_redS3)) rfl
  have helems : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance =>
        redS1 X ++ redS2 X ++ redS3 X ++ [-((redM1 X + redM2 X : ℕ) : ℤ)])
      encOneInTwoPartition (encList encIntBin) :=
    npCongr ((ComputableInPolyTime.listAppend encIntBin).comp (npPair h123 hneg)) rfl
  have hmk : ComputableInPolyTime
      (fun p : List ℤ × ℕ => (⟨p.1, p.2⟩ : MinAbsPrefixSumInstance))
      (encPair (encList encIntBin) encNat) encMinAbsPrefixSumBin :=
    ComputableInPolyTime.of_eq fun p => encMinAbsPrefixSumBin_apply ⟨p.1, p.2⟩
  exact npCongr (hmk.comp (npPair helems computableInPolyTime_redBound)) rfl

/-- Polynomial-time computability of `oneInTwoPartitionToOneNeg` in binary. -/
theorem computableInPolyTime_oneInTwoPartitionToOneNeg :
    ComputableInPolyTime oneInTwoPartitionToOneNeg encOneInTwoPartition encMinAbsPrefixSumBin := by
  have hlen0 : ComputableInPolyTime
      (fun X : OneInTwoPartitionInstance => X.length == 0)
      encOneInTwoPartition encBool :=
    ComputableInPolyTime.unary_beq computableInPolyTime_redBase (ComputableInPolyTime.const 0)
  unfold oneInTwoPartitionToOneNeg
  exact ComputableInPolyTime.ite' hlen0
    (ComputableInPolyTime.const (⟨[-1, 1], 1⟩ : MinAbsPrefixSumInstance))
    (ComputableInPolyTime.ite' computableInPolyTime_validOneInTwoForRed
      computableInPolyTime_redBody
      (ComputableInPolyTime.const (⟨[-2, 1, 1], 0⟩ : MinAbsPrefixSumInstance)))

private lemma redS_length (X : OneInTwoPartitionInstance) :
    (redS1 X ++ redS2 X ++ redS3 X ++ [-((redM1 X + redM2 X : ℕ) : ℤ)]).length =
      3 * X.length + 1 := by
  simp only [redS1, redS2, redS3, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  omega

/-- Unfolding equation for `oneInTwoPartitionToOneNeg` on valid non-empty instances. -/
theorem oneInTwoPartitionToOneNeg_valid_eq {X : OneInTwoPartitionInstance}
    (hX0 : X.length ≠ 0) (hval : validOneInTwoForRed X = true) :
    oneInTwoPartitionToOneNeg X =
      ⟨redS1 X ++ redS2 X ++ redS3 X ++ [-((redM1 X + redM2 X : ℕ) : ℤ)], redBound X⟩ := by
  have hb : (X.length == 0) = false := beq_eq_false_iff_ne.mpr hX0
  unfold oneInTwoPartitionToOneNeg
  simp [hb, hval]

private lemma sum_block3_last {m : ℕ} (hm : 0 < m) {S : List ℤ} (hSlen : S.length = 3 * m + 1)
    {a b c : Fin m → ℕ} {M1 M2 : ℕ}
    (ha : ∀ i : Fin m, S[i.val]'(by omega) = (a i : ℤ))
    (hb : ∀ i : Fin m, S[m + i.val]'(by omega) = (b i : ℤ))
    (hc : ∀ i : Fin m, S[2 * m + i.val]'(by omega) = (c i : ℤ))
    (hneg : S[3 * m]'(by omega) = -((M1 + M2 : ℕ) : ℤ))
    (hab : (∑ i : Fin m, a i) + (∑ i : Fin m, b i) = 2 * M1)
    (hc_sum : ∑ i : Fin m, c i = M2) :
    ∑ j : Fin S.length, (S[j.val] : ℝ) = (M1 : ℝ) := by
  let eS : Fin (3 * m + 1) ≃ Fin S.length := finCongr hSlen.symm
  rw [← Fintype.sum_equiv eS (fun j => (S[(eS j).val] : ℝ)) _ (fun _ => rfl)]
  rw [Fin.sum_univ_castSucc]
  have hlast : (S[(eS (Fin.last (3 * m))).val] : ℝ) = -((M1 + M2 : ℕ) : ℝ) := by
    simp only [eS, finCongr_apply, Fin.val_cast, Fin.val_last]
    rw [hneg]; push_cast; ring
  rw [hlast]
  have hpos_sum : ∑ j : Fin (3 * m), (S[(eS j.castSucc).val] : ℝ) = ((2 * M1 + M2 : ℕ) : ℝ) := by
    let e3 : Fin 3 × Fin m ≃ Fin (3 * m) :=
      { toFun := fun p => ⟨p.1.val * m + p.2.val, by
          have := p.1.isLt; have := p.2.isLt; nlinarith⟩
        invFun := fun j =>
          (⟨j.val / m, Nat.div_lt_of_lt_mul (by have := j.isLt; linarith)⟩,
            ⟨j.val % m, Nat.mod_lt _ hm⟩)
        left_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
          apply Prod.ext <;> ext <;> dsimp
          · rw [Nat.mul_comm x m, Nat.mul_add_div hm, Nat.div_eq_of_lt hy, add_zero]
          · rw [Nat.mul_comm x m, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
        right_inv := fun j => by ext; dsimp; exact Nat.div_add_mod' j.val m }
    rw [← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fintype.sum_prod_type, Fin.sum_univ_three]
    have h1 : ∑ i : Fin m, (S[(eS (e3 (0, i)).castSucc).val] : ℝ) =
      ((∑ i : Fin m, a i : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [eS, e3, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Fin.val_castSucc,
        Fin.val_zero, zero_mul, zero_add]
      exact_mod_cast ha i
    have h2 : ∑ i : Fin m, (S[(eS (e3 (1, i)).castSucc).val] : ℝ) =
      ((∑ i : Fin m, b i : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [eS, e3, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Fin.val_castSucc,
        Fin.val_one, one_mul]
      exact_mod_cast hb i
    have h3 : ∑ i : Fin m, (S[(eS (e3 (2, i)).castSucc).val] : ℝ) =
      ((∑ i : Fin m, c i : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [eS, e3, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Fin.val_castSucc,
        Fin.val_two]
      exact_mod_cast hc i
    rw [h1, h2, h3]
    have hnat : (∑ i : Fin m, a i) + (∑ i : Fin m, b i) + (∑ i : Fin m, c i) = 2 * M1 + M2 := by
      omega
    exact_mod_cast hnat
  rw [hpos_sum]; push_cast; ring

/-- Structural properties of a valid `1-in-2 Partition` instance and its reduced
`Min-Σ|Prefixsum|` instance (`main.tex:666-685`). -/
theorem validOneInTwoForRed_props {X : OneInTwoPartitionInstance}
    (hval : validOneInTwoForRed X = true) :
    let m := X.length
    let M := sumPairs X / 2
    let M1 := redM1 X
    let M2 := redM2 X
    let S := redS1 X ++ redS2 X ++ redS3 X ++ [-((M1 + M2 : ℕ) : ℤ)]
    let B := redBound X
    2 ≤ m ∧
    (∀ p ∈ X, 0 < p.1 ∧ 0 < p.2) ∧
    (flatPairs X).Nodup ∧
    2 * M = sumPairs X ∧
    2 ≤ M ∧
    (∀ p ∈ X, p.1 < M ∧ p.2 < M) ∧
    M1 = m * M + m * M * (m * (m + 1) / 2) ∧
    M2 = m + m * M * (m * (m + 1) / 2) ∧
    M1 ≠ M2 ∧
    S.length = 3 * m + 1 ∧
    (∀ i : Fin m, S[i.val]'(by have : S.length = 3 * m + 1 := redS_length X; omega) =
      ((m * (X[i.val].1 + (i.val + 1) * M) : ℕ) : ℤ)) ∧
    (∀ i : Fin m, S[m + i.val]'(by have : S.length = 3 * m + 1 := redS_length X; omega) =
      ((m * (X[i.val].2 + (i.val + 1) * M) : ℕ) : ℤ)) ∧
    (∀ i : Fin m, S[2 * m + i.val]'(by have : S.length = 3 * m + 1 := redS_length X; omega) =
      (((i.val + 1) * m * M + 1 : ℕ) : ℤ)) ∧
    (S[3 * m]'(by have : S.length = 3 * m + 1 := redS_length X; omega) = -((M1 + M2 : ℕ) : ℤ)) ∧
    (∀ j : Fin S.length, j.val < 3 * m → 0 < (S[j.val] : ℝ)) ∧
    (S.countP (fun z => decide (z < 0)) = 1) ∧
    (∑ i : Fin m, ((i.val + 1) * m * M + 1) = M2) ∧
    (∑ j : Fin S.length, (S[j.val] : ℝ) = (M1 : ℝ)) ∧
    ((B : ℝ) =
      ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) *
        (((m * (X[i.val].1 + (i.val + 1) * M) : ℕ) : ℝ) +
         ((m * (X[i.val].2 + (i.val + 1) * M) : ℕ) : ℝ) +
         (((i.val + 1) * m * M + 1 : ℕ) : ℝ))) ∧
    (sumPairs X = ∑ i : Fin m, (X[i.val].1 + X[i.val].2)) := by
  intro m M M1 M2 S B
  have hval' := hval
  simp only [validOneInTwoForRed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hval'
  obtain ⟨⟨⟨⟨hm2, hallPos⟩, hnd_cnt⟩, heven⟩, hltM⟩ := hval'
  set sumAll := sumPairs X
  have hM_eq : sumPairs X >>> 1 = M := by
    dsimp only [M]; simpa using Nat.shiftRight_eq_div_pow (sumPairs X) 1
  have hsum_even : 2 ∣ sumAll := by
    have hmod : sumAll % 2 = 0 := by
      have : sumAll &&& 1 = sumAll % 2 := Nat.and_one_is_mod sumAll
      omega
    exact Nat.dvd_of_mod_eq_zero hmod
  have h2M : 2 * M = sumAll := by dsimp only [M, sumAll]; omega
  have hnd : (flatPairs X).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro v
    by_cases hv : v ∈ flatPairs X
    · have h1 := hnd_cnt v hv
      rw [← List.count_eq_countP] at h1; omega
    · rw [List.count_eq_zero.mpr hv]; omega
  have hM_ge2 : 2 ≤ M := by
    have h0lt : 0 < m := by omega
    have h1lt : 1 < m := by omega
    have hp0 := hallPos X[0] (List.getElem_mem h0lt)
    have hp1 := hallPos X[1] (List.getElem_mem h1lt)
    have hsum_ge : X[0].1 + X[0].2 + (X[1].1 + X[1].2) ≤ sumAll := by
      have hpair : sumAll = ∑ i : Fin m, (X[i.val].1 + X[i.val].2) := by
        unfold sumAll sumPairs
        rw [list_sum_eq_fin_sum_nat]
        refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => ?_
        simp
      rw [hpair]
      have hsub : ({⟨0, h0lt⟩, ⟨1, h1lt⟩} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hne01 : (⟨0, h0lt⟩ : Fin m) ≠ ⟨1, h1lt⟩ := by simp [Fin.ext_iff]
      calc
        X[0].1 + X[0].2 + (X[1].1 + X[1].2)
            = ∑ i ∈ ({⟨0, h0lt⟩, ⟨1, h1lt⟩} : Finset (Fin m)), (X[i.val].1 + X[i.val].2) := by
          rw [Finset.sum_pair hne01]
        _ ≤ ∑ i : Fin m, (X[i.val].1 + X[i.val].2) :=
          Finset.sum_le_sum_of_subset hsub
    omega
  set tri := m * (m + 1) / 2
  have htri_eq : (X.length * (X.length + 1)) >>> 1 = tri := by
    dsimp only [tri, m]; simpa using Nat.shiftRight_eq_div_pow (X.length * (X.length + 1)) 1
  have hM1_eq : M1 = m * M + m * M * tri := by
    dsimp only [M1, redM1]; rw [hM_eq, htri_eq]
  have hM2_eq : M2 = m + m * M * tri := by
    dsimp only [M2, redM2]; rw [hM_eq, htri_eq]
  have hM1_ne_M2 : M1 ≠ M2 := by
    have : m < m * M := by nlinarith
    omega
  have hSlen : S.length = 3 * m + 1 := redS_length X
  have hS_get_S1 : ∀ i : Fin m, S[i.val]'(by omega) =
      ((m * (X[i.val].1 + (i.val + 1) * M) : ℕ) : ℤ) := by
    intro i
    have h1 : i.val < (redS1 X).length := by
      simp only [redS1, List.length_map, List.length_range]; exact i.isLt
    have h2 : i.val < (redS1 X ++ redS2 X).length := by simp [redS1, redS2]; omega
    have h3 : i.val < (redS1 X ++ redS2 X ++ redS3 X).length := by
      simp [redS1, redS2, redS3]; omega
    simp only [S]
    rw [List.getElem_append_left h3, List.getElem_append_left h2, List.getElem_append_left h1]
    simp only [redS1, List.getElem_map, List.getElem_range, hM_eq,
      List.getD_eq_getElem _ _ i.isLt]
    rfl
  have hS_get_S2 : ∀ i : Fin m, S[m + i.val]'(by omega) =
      ((m * (X[i.val].2 + (i.val + 1) * M) : ℕ) : ℤ) := by
    intro i
    have h1 : (redS1 X).length = m := by simp [redS1, m]
    have h2 : m + i.val < (redS1 X ++ redS2 X).length := by simp [redS1, redS2]; omega
    have h3 : m + i.val < (redS1 X ++ redS2 X ++ redS3 X).length := by
      simp [redS1, redS2, redS3]; omega
    simp only [S]
    rw [List.getElem_append_left h3, List.getElem_append_left h2,
      List.getElem_append_right (by omega)]
    simp only [h1, Nat.add_sub_cancel_left, redS2, List.getElem_map, List.getElem_range,
      hM_eq, List.getD_eq_getElem _ _ i.isLt]
    rfl
  have hS_get_S3 : ∀ i : Fin m, S[2 * m + i.val]'(by omega) =
      (((i.val + 1) * m * M + 1 : ℕ) : ℤ) := by
    intro i
    have h12 : (redS1 X ++ redS2 X).length = 2 * m := by simp [redS1, redS2]; omega
    have h3 : 2 * m + i.val < (redS1 X ++ redS2 X ++ redS3 X).length := by
      simp [redS1, redS2, redS3]; omega
    simp only [S]
    rw [List.getElem_append_left h3, List.getElem_append_right (by omega)]
    simp only [h12, Nat.add_sub_cancel_left, redS3, List.getElem_map, List.getElem_range, hM_eq]
    rfl
  have hS_get_neg : S[3 * m]'(by omega) = -((M1 + M2 : ℕ) : ℤ) := by
    have h123 : (redS1 X ++ redS2 X ++ redS3 X).length = 3 * m := by
      simp [redS1, redS2, redS3]; omega
    simp only [S]
    rw [List.getElem_append_right (by omega)]
    simp only [h123, Nat.sub_self, List.getElem_cons_zero]
  have hS_pos_lt : ∀ j : Fin S.length, j.val < 3 * m → 0 < (S[j.val] : ℝ) := by
    intro j hj
    by_cases h1 : j.val < m
    · rw [hS_get_S1 ⟨j.val, h1⟩]
      have hp := (hallPos X[j.val] (List.getElem_mem h1)).1
      have : 0 < m * (X[j.val].1 + (j.val + 1) * M) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    · by_cases h2 : j.val < 2 * m
      · have heq : m + (j.val - m) = j.val := by omega
        have hget := hS_get_S2 ⟨j.val - m, by omega⟩
        simp only [heq] at hget; rw [hget]
        have hp := (hallPos X[j.val - m] (List.getElem_mem (by omega))).2
        have : 0 < m * (X[j.val - m].2 + (j.val - m + 1) * M) :=
          Nat.mul_pos (by omega) (by omega)
        exact_mod_cast this
      · have heq : 2 * m + (j.val - 2 * m) = j.val := by omega
        have hget := hS_get_S3 ⟨j.val - 2 * m, by omega⟩
        simp only [heq] at hget; rw [hget]
        have : 0 < (j.val - 2 * m + 1) * m * M + 1 := by omega
        exact_mod_cast this
  have hcnt_neg : S.countP (fun z => decide (z < 0)) = 1 := by
    have hM12_pos : 0 < M1 + M2 := by omega
    have h0_1 : (redS1 X).countP (fun z => decide (z < 0)) = 0 := by
      rw [List.countP_eq_zero]; intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      simp only [decide_eq_true_eq, not_lt]; exact Int.natCast_nonneg _
    have h0_2 : (redS2 X).countP (fun z => decide (z < 0)) = 0 := by
      rw [List.countP_eq_zero]; intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      simp only [decide_eq_true_eq, not_lt]; exact Int.natCast_nonneg _
    have h0_3 : (redS3 X).countP (fun z => decide (z < 0)) = 0 := by
      rw [List.countP_eq_zero]; intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      simp only [decide_eq_true_eq, not_lt]; exact Int.natCast_nonneg _
    simp only [S, List.countP_append, h0_1, h0_2, h0_3, List.countP_cons, List.countP_nil]
    have hlt : -((M1 + M2 : ℕ) : ℤ) < 0 := by omega
    simp only [hlt, decide_true, ↓reduceIte, add_zero, zero_add]
  have hsum_S1_S2 :
      (∑ i : Fin m, (m * (X[i.val].1 + (i.val + 1) * M))) +
      (∑ i : Fin m, (m * (X[i.val].2 + (i.val + 1) * M))) = 2 * M1 := by
    rw [← Finset.sum_add_distrib]
    have hpair : ∑ i : Fin m, (X[i.val].1 + X[i.val].2) = 2 * M := by
      rw [h2M]; unfold sumAll sumPairs
      rw [list_sum_eq_fin_sum_nat]
      refine (Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp).symm
    have hrew :
        ∑ i : Fin m, (m * (X[i.val].1 + (i.val + 1) * M) +
          m * (X[i.val].2 + (i.val + 1) * M)) =
        m * (∑ i : Fin m, (X[i.val].1 + X[i.val].2)) +
          2 * m * M * (∑ i : Fin m, (i.val + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, hpair, sum_range_succ, hM1_eq]; ring
  have hsum_S3 : ∑ i : Fin m, ((i.val + 1) * m * M + 1) = M2 := by
    have hrew : ∑ i : Fin m, ((i.val + 1) * m * M + 1) =
        m * M * (∑ i : Fin m, (i.val + 1)) + m := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, sum_range_succ, hM2_eq]; ring
  have hsum_all_S : ∑ j : Fin S.length, (S[j.val] : ℝ) = (M1 : ℝ) :=
    sum_block3_last (by omega) hSlen hS_get_S1 hS_get_S2 hS_get_S3 hS_get_neg hsum_S1_S2 hsum_S3
  have hB_eq : (B : ℝ) =
      ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) *
        (((m * (X[i.val].1 + (i.val + 1) * M) : ℕ) : ℝ) +
         ((m * (X[i.val].2 + (i.val + 1) * M) : ℕ) : ℝ) +
         (((i.val + 1) * m * M + 1 : ℕ) : ℝ)) := by
    dsimp only [B]; unfold redBound
    rw [list_sum_eq_fin_sum_nat]
    push_cast
    refine Fintype.sum_equiv (finCongr (by simp [m])) _ _ fun i => ?_
    simp only [List.getElem_map, List.getElem_range, finCongr_apply, Fin.val_cast, hM_eq,
      List.getD_eq_getElem _ _ (by simpa using i.isLt)]
    push_cast; ring
  have hsumPairs_fin : sumPairs X = ∑ i : Fin m, (X[i.val].1 + X[i.val].2) := by
    unfold sumPairs
    rw [list_sum_eq_fin_sum_nat]
    exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by simp
  have hltM' : ∀ p ∈ X, p.1 < M ∧ p.2 < M := by
    intro p hp; have := hltM p hp; rwa [hM_eq] at this
  exact ⟨hm2, hallPos, hnd, h2M, hM_ge2, hltM', hM1_eq, hM2_eq, hM1_ne_M2, hSlen,
    hS_get_S1, hS_get_S2, hS_get_S3, hS_get_neg, hS_pos_lt, hcnt_neg, hsum_S3, hsum_all_S,
    hB_eq, hsumPairs_fin⟩

private def redForwardToFun {m : ℕ} (c : Fin m → Bool) (j : Fin (3 * m + 1)) : Fin (3 * m + 1) :=
  if h1 : j.val < m then ⟨2 * m + j.val, by omega⟩
  else if h2 : j.val = m then ⟨3 * m, by omega⟩
  else if h3 : j.val ≤ 2 * m then
    if c ⟨2 * m - j.val, by omega⟩ then ⟨2 * m - j.val, by omega⟩
    else ⟨m + (2 * m - j.val), by omega⟩
  else
    if c ⟨j.val - (2 * m + 1), by omega⟩ then ⟨m + (j.val - (2 * m + 1)), by omega⟩
    else ⟨j.val - (2 * m + 1), by omega⟩

private def redForwardInvFun {m : ℕ} (c : Fin m → Bool) (u : Fin (3 * m + 1)) : Fin (3 * m + 1) :=
  if h1 : u.val < m then
    if c ⟨u.val, h1⟩ then ⟨2 * m - u.val, by omega⟩ else ⟨2 * m + 1 + u.val, by omega⟩
  else if h2 : u.val < 2 * m then
    if c ⟨u.val - m, by omega⟩ then ⟨2 * m + 1 + (u.val - m), by omega⟩
    else ⟨2 * m - (u.val - m), by omega⟩
  else if h3 : u.val < 3 * m then ⟨u.val - 2 * m, by omega⟩
  else ⟨m, by omega⟩

private lemma redForwardInv_to {m : ℕ} (c : Fin m → Bool) (j : Fin (3 * m + 1)) :
    redForwardInvFun c (redForwardToFun c j) = j := by
  ext
  unfold redForwardToFun
  split_ifs with h1 h2 h3 hci hci
  · unfold redForwardInvFun; dsimp only; split_ifs <;> dsimp only <;> omega
  · unfold redForwardInvFun; dsimp only; split_ifs <;> dsimp only <;> omega
  · unfold redForwardInvFun; dsimp only; split_ifs <;> dsimp only <;> omega
  · unfold redForwardInvFun; dsimp only; split_ifs <;> dsimp only <;> try omega
    have heq : (⟨m + (2 * m - j.val) - m, by omega⟩ : Fin m) = ⟨2 * m - j.val, by omega⟩ := by
      ext; simp
    simp_all
  · unfold redForwardInvFun; dsimp only; split_ifs <;> dsimp only <;> try omega
    have heq : (⟨m + (j.val - (2 * m + 1)) - m, by omega⟩ : Fin m) =
        ⟨j.val - (2 * m + 1), by omega⟩ := by ext; simp
    simp_all
  · unfold redForwardInvFun; dsimp only; split_ifs <;> dsimp only <;> omega

private lemma redForwardTo_inv {m : ℕ} (c : Fin m → Bool) (u : Fin (3 * m + 1)) :
    redForwardToFun c (redForwardInvFun c u) = u := by
  ext
  unfold redForwardInvFun
  split_ifs with h1 hci h2 hci h3
  · unfold redForwardToFun; dsimp only; split_ifs <;> dsimp only <;> try omega
    have heq : (⟨2 * m - (2 * m - u.val), by omega⟩ : Fin m) = ⟨u.val, by omega⟩ := by
      ext; dsimp; omega
    simp_all
  · unfold redForwardToFun; dsimp only; split_ifs <;> dsimp only <;> try omega
    have heq : (⟨2 * m + 1 + u.val - (2 * m + 1), by omega⟩ : Fin m) = ⟨u.val, by omega⟩ := by
      ext; dsimp; omega
    simp_all
  · unfold redForwardToFun; dsimp only; split_ifs <;> dsimp only <;> try omega
    have heq : (⟨2 * m + 1 + (u.val - m) - (2 * m + 1), by omega⟩ : Fin m) =
        ⟨u.val - m, by omega⟩ := by ext; dsimp; omega
    simp_all
  · unfold redForwardToFun; dsimp only; split_ifs <;> dsimp only <;> try omega
    have heq : (⟨2 * m - (2 * m - (u.val - m)), by omega⟩ : Fin m) =
        ⟨u.val - m, by omega⟩ := by ext; dsimp; omega
    simp_all
  · unfold redForwardToFun; dsimp only; split_ifs <;> dsimp only <;> omega
  · unfold redForwardToFun; dsimp only; split_ifs <;> dsimp only <;> omega

private def redForwardPerm {m : ℕ} (c : Fin m → Bool) : Equiv.Perm (Fin (3 * m + 1)) where
  toFun := redForwardToFun c
  invFun := redForwardInvFun c
  left_inv := redForwardInv_to c
  right_inv := redForwardTo_inv c

private lemma redForwardPerm_lt {m : ℕ} (c : Fin m → Bool) (i : Fin m) :
    (redForwardPerm c ⟨i.val, by omega⟩).val = 2 * m + i.val := by
  simp [redForwardPerm, redForwardToFun, i.isLt]

private lemma redForwardPerm_m {m : ℕ} (c : Fin m → Bool) :
    (redForwardPerm c ⟨m, by omega⟩).val = 3 * m := by
  simp [redForwardPerm, redForwardToFun]

private lemma redForwardPerm_mid {m : ℕ} (c : Fin m → Bool) (i : Fin m) :
    (redForwardPerm c ⟨2 * m - i.val, by omega⟩).val =
      if c i then i.val else m + i.val := by
  have ha : ¬ 2 * m - i.val < m := by omega
  have hb : 2 * m - i.val ≠ m := by omega
  have hc' : 2 * m - i.val ≤ 2 * m := by omega
  have hsub : (⟨2 * m - (2 * m - i.val), by omega⟩ : Fin m) = i := by ext; dsimp; omega
  simp only [redForwardPerm, Equiv.coe_fn_mk, redForwardToFun, ha, hb, hc', ↓reduceDIte, hsub]
  cases c i <;> simp <;> omega

private lemma redForwardPerm_tail {m : ℕ} (c : Fin m → Bool) (i : Fin m) :
    (redForwardPerm c ⟨2 * m + 1 + i.val, by omega⟩).val =
      if c i then m + i.val else i.val := by
  have ha : ¬ 2 * m + 1 + i.val < m := by omega
  have hb : 2 * m + 1 + i.val ≠ m := by omega
  have hc' : ¬ 2 * m + 1 + i.val ≤ 2 * m := by omega
  have hsub : (⟨2 * m + 1 + i.val - (2 * m + 1), by omega⟩ : Fin m) = i := by
    ext; dsimp; omega
  simp only [redForwardPerm, Equiv.coe_fn_mk, redForwardToFun, ha, hb, hc', ↓reduceDIte, hsub]
  cases c i <;> simp

/-- Forward direction of Theorem 3.10 on valid non-empty instances (`main.tex:692-702`). -/
theorem oneInTwoPartitionToOneNeg_valid_forward {X : OneInTwoPartitionInstance}
    (hX0 : X.length ≠ 0) (hval : validOneInTwoForRed X = true) (hX : X ∈ OneInTwoPartition) :
    oneInTwoPartitionToOneNeg X ∈ MinAbsPrefixSumOneNegDecision := by
  rw [oneInTwoPartitionToOneNeg_valid_eq hX0 hval, mem_minAbsPrefixSumOneNegDecision_iff,
    mem_minAbsPrefixSumDecision_iff]
  rw [mem_oneInTwoPartition_iff] at hX
  obtain ⟨hm2, hallPos, hnd, h2M, hM_ge2, hltM, hM1_eq, hM2_eq, hM1_ne_M2, hSlen,
    hS_get_S1, hS_get_S2, hS_get_S3, hS_get_neg, hS_pos_lt, hcnt_neg, hsum_S3, hsum_all_S,
    hB_eq, hsumPairs_fin⟩ := validOneInTwoForRed_props hval
  set m := X.length
  set M := sumPairs X / 2
  set tri := m * (m + 1) / 2
  set M1 := redM1 X
  set M2 := redM2 X
  set S := redS1 X ++ redS2 X ++ redS3 X ++ [-((M1 + M2 : ℕ) : ℤ)]
  set B := redBound X
  rcases hX with ⟨-, -, c, hc⟩
  refine ⟨?_, hcnt_neg⟩
  have hsum_chosen : ∑ i : Fin m, (if c i then X[i.val].1 else X[i.val].2) = M := by
    have htot :
        (∑ i : Fin m, if c i then X[i.val].1 else X[i.val].2) +
        (∑ i : Fin m, if c i then X[i.val].2 else X[i.val].1) = 2 * M := by
      rw [← Finset.sum_add_distrib, h2M, hsumPairs_fin]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> omega
    have h2f : 2 * (∑ i : Fin m, if c i then X[i.val].1 else X[i.val].2) = 2 * M := by
      rw [two_mul, ← htot]
      congr 1
    omega
  let π : Equiv.Perm (Fin S.length) :=
    (finCongr hSlen).trans ((redForwardPerm c).trans (finCongr hSlen.symm))
  refine ⟨π, ?_⟩
  -- Verify the prefix sums of `π`: `P_1..P_m > 0`, `P_{m+1}..P_{2m} < 0`, `P_{2m+1} = 0`,
  -- `P_{2m+2}..P_{3m+1} > 0`, giving exact cost `= B`!
  let f : Fin S.length → ℝ := fun i => (S[i.val] : ℝ)
  have hf_lt_m : ∀ i : Fin m, f (π ⟨i.val, by omega⟩) =
      (((i.val + 1) * m * M + 1 : ℕ) : ℝ) := by
    intro i
    have hπi : (π ⟨i.val, by omega⟩).val = 2 * m + i.val := by
      simpa [π] using redForwardPerm_lt c i
    dsimp only [f]; simp only [hπi]; rw [hS_get_S3 i]; push_cast; rfl
  have hf_eq_m : f (π ⟨m, by omega⟩) = -((M1 + M2 : ℕ) : ℝ) := by
    have hπm : (π ⟨m, by omega⟩).val = 3 * m := by
      simpa [π] using redForwardPerm_m c
    dsimp only [f]; simp only [hπm]; rw [hS_get_neg]; push_cast; rfl
  have hf_mid : ∀ i : Fin m, f (π ⟨2 * m - i.val, by omega⟩) =
      ((m * ((if c i then X[i.val].1 else X[i.val].2) + (i.val + 1) * M) : ℕ) : ℝ) := by
    intro i
    have hπi : (π ⟨2 * m - i.val, by omega⟩).val = if c i then i.val else m + i.val := by
      simpa [π] using redForwardPerm_mid c i
    cases hci : c i with
    | true =>
      rw [hci] at hπi; simp only [↓reduceIte] at hπi
      dsimp only [f]; simp only [hπi, ↓reduceIte]; rw [hS_get_S1 i]; push_cast; rfl
    | false =>
      rw [hci] at hπi; simp only [Bool.false_eq_true, ↓reduceIte] at hπi
      dsimp only [f]; simp only [hπi, Bool.false_eq_true, ↓reduceIte]
      rw [hS_get_S2 i]; push_cast; rfl
  have hf_tail : ∀ i : Fin m, f (π ⟨2 * m + 1 + i.val, by omega⟩) =
      ((m * ((if c i then X[i.val].2 else X[i.val].1) + (i.val + 1) * M) : ℕ) : ℝ) := by
    intro i
    have hπi : (π ⟨2 * m + 1 + i.val, by omega⟩).val = if c i then m + i.val else i.val := by
      simpa [π] using redForwardPerm_tail c i
    cases hci : c i with
    | true =>
      rw [hci] at hπi; simp only [↓reduceIte] at hπi
      dsimp only [f]; simp only [hπi, ↓reduceIte]; rw [hS_get_S2 i]; push_cast; rfl
    | false =>
      rw [hci] at hπi; simp only [Bool.false_eq_true, ↓reduceIte] at hπi
      dsimp only [f]; simp only [hπi, Bool.false_eq_true, ↓reduceIte]
      rw [hS_get_S1 i]; push_cast; rfl
  have hP_m : prefixSum f π m = (M2 : ℝ) := by
    rw [prefixSum_eq_sum]
    have h1 : ∑ j : Fin S.length with j.val < m, f (π j) =
        ∑ i : Fin m, (((i.val + 1) * m * M + 1 : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun (j : Fin S.length) hj => (⟨j.val,
        (Finset.mem_filter.mp hj).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩,
          by ext; rfl⟩)
        (fun j hj => hf_lt_m ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    rw [h1]; exact_mod_cast hsum_S3
  have hsum_mid_M1 :
      ∑ i : Fin m, f (π ⟨2 * m - i.val, by omega⟩) = (M1 : ℝ) := by
    have hnat : ∑ i : Fin m, m * ((if c i then X[i.val].1 else X[i.val].2) + (i.val + 1) * M) =
        M1 := by
      rw [hM1_eq]
      calc
        ∑ i : Fin m, m * ((if c i then X[i.val].1 else X[i.val].2) + (i.val + 1) * M)
            = m * (∑ i : Fin m, if c i then X[i.val].1 else X[i.val].2) +
                m * M * (∑ i : Fin m, (i.val + 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        _ = m * M + m * M * tri := by rw [hsum_chosen, sum_range_succ]
    have hrew : ∑ i : Fin m, f (π ⟨2 * m - i.val, by omega⟩) =
        ((∑ i : Fin m, m * ((if c i then X[i.val].1 else X[i.val].2) + (i.val +
          1) * M) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => hf_mid i
    rw [hrew, hnat]
  have hP_2m1 : prefixSum f π (2 * m + 1) = 0 := by
    have hsplit : prefixSum f π (2 * m + 1) =
        prefixSum f π m + f (π ⟨m, by omega⟩) +
          ∑ j : Fin S.length with m < j.val ∧ j.val < 2 * m + 1, f (π j) := by
      rw [prefixSum_eq_sum, prefixSum_eq_sum]
      have h1 : (Finset.univ.filter fun j : Fin S.length => j.val < 2 * m + 1) =
          (Finset.univ.filter fun j : Fin S.length => j.val < m) ∪
          (insert (⟨m, by omega⟩ : Fin S.length)
            (Finset.univ.filter fun j : Fin S.length => m < j.val ∧ j.val < 2 * m + 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
          Finset.mem_univ, true_and, Fin.ext_iff]; omega
      have hd : Disjoint (Finset.univ.filter fun j : Fin S.length => j.val < m)
          (insert (⟨m, by omega⟩ : Fin S.length)
            (Finset.univ.filter fun j : Fin S.length => m < j.val ∧ j.val < 2 * m + 1)) := by
        rw [Finset.disjoint_left]; intro j h1' h2'
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
          Fin.ext_iff] at h1' h2'; omega
      have hnm : (⟨m, by omega⟩ : Fin S.length) ∉
          Finset.univ.filter fun j : Fin S.length => m < j.val ∧ j.val < 2 * m + 1 := by simp
      rw [h1, Finset.sum_union hd, Finset.sum_insert hnm]; ring
    have hmid_eq : ∑ j : Fin S.length with m < j.val ∧ j.val < 2 * m + 1, f (π j) =
        ∑ i : Fin m, f (π ⟨2 * m - i.val, by omega⟩) := by
      refine Finset.sum_bij
        (fun (j : Fin S.length) hj => (⟨2 * m - j.val, by
          have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv : 2 * m - a.val = 2 * m - b.val := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨2 * m - i.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by ext; dsimp; omega⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          have heq : (⟨2 * m - (2 * m - j.val), by omega⟩ : Fin S.length) = j := by
            ext; dsimp; omega
          rw [heq])
    rw [hsplit, hP_m, hf_eq_m, hmid_eq, hsum_mid_M1]
    push_cast; ring
  -- Compute `minPrefixSumCost f π` directly over the 3 blocks (`0..m-1`, `m..2m-1`, `2m..3m`)!
  have hcost_eq_B : minPrefixSumCost f π = (B : ℝ) := by
    rw [minPrefixSumCost_eq_sum]
    -- Note `|P_{2m+1}| = 0`, so split `Fin (3m+1)` into `r < m`, `m ≤ r < 2m`, `r = 2m`, `2m < r`.
    have hP_r1 : ∀ r : Fin m,
        |prefixSum f π (r.val + 1)| = ∑ i : Fin m with i.val ≤ r.val, f (π ⟨i.val, by omega⟩) := by
      intro r
      rw [prefixSum_eq_sum]
      have hEq : ∑ j : Fin S.length with j.val < r.val + 1, f (π j) =
          ∑ i : Fin m with i.val ≤ r.val, f (π ⟨i.val, by omega⟩) :=
        Finset.sum_bij (fun (j : Fin S.length) hj => (⟨j.val, by
          have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin m))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩,
            by ext; rfl⟩)
          (fun _ _ => rfl)
      rw [hEq, abs_of_nonneg]
      exact Finset.sum_nonneg fun i _ => by rw [hf_lt_m i]; positivity
    have hP_r2 : ∀ r : Fin m,
        |prefixSum f π (m + 1 + r.val)| =
          ∑ i : Fin m with i.val < m - r.val, f (π ⟨2 * m - i.val, by omega⟩) := by
      intro r
      have hadd : prefixSum f π (2 * m + 1) =
          prefixSum f π (m + 1 + r.val) +
            ∑ j : Fin S.length with m + 1 + r.val ≤ j.val ∧ j.val < 2 * m + 1, f (π j) := by
        rw [prefixSum_eq_sum, prefixSum_eq_sum]
        have hd : Disjoint (Finset.univ.filter fun j : Fin S.length => j.val < m + 1 + r.val)
            (Finset.univ.filter fun j : Fin S.length => m + 1 + r.val ≤ j.val ∧
              j.val < 2 * m + 1) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [← Finset.sum_union hd]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
      have hrem : ∑ j : Fin S.length with m + 1 + r.val ≤ j.val ∧ j.val < 2 * m + 1, f (π j) =
          ∑ i : Fin m with i.val < m - r.val, f (π ⟨2 * m - i.val, by omega⟩) := by
        refine Finset.sum_bij (fun (j : Fin S.length) hj => (⟨2 * m - j.val, by
          have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin m))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv : 2 * m - a.val = 2 * m - b.val := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun i hi => ⟨⟨2 * m - i.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩,
            by ext; dsimp; omega⟩)
          (fun j hj => by
            have hj' := (Finset.mem_filter.mp hj).2
            have heq : (⟨2 * m - (2 * m - j.val), by omega⟩ : Fin S.length) = j := by
              ext; dsimp; omega
            rw [heq])
      have hneg_eq : prefixSum f π (m + 1 + r.val) =
          -(∑ i : Fin m with i.val < m - r.val, f (π ⟨2 * m - i.val, by omega⟩)) := by
        rw [hP_2m1, hrem] at hadd; linarith
      rw [hneg_eq, abs_neg, abs_of_nonneg]
      exact Finset.sum_nonneg fun i _ => by rw [hf_mid i]; positivity
    have hP_r3 : ∀ r : Fin m,
        |prefixSum f π (2 * m + 2 + r.val)| =
          ∑ i : Fin m with i.val ≤ r.val, f (π ⟨2 * m + 1 + i.val, by omega⟩) := by
      intro r
      have hadd : prefixSum f π (2 * m + 2 + r.val) =
          prefixSum f π (2 * m + 1) +
            ∑ j : Fin S.length with 2 * m + 1 ≤ j.val ∧ j.val < 2 * m + 2 + r.val, f (π j) := by
        rw [prefixSum_eq_sum, prefixSum_eq_sum]
        have hd : Disjoint (Finset.univ.filter fun j : Fin S.length => j.val < 2 * m + 1)
            (Finset.univ.filter fun j : Fin S.length =>
              2 * m + 1 ≤ j.val ∧ j.val < 2 * m + 2 + r.val) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [← Finset.sum_union hd]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
      have htail : ∑ j : Fin S.length with 2 * m + 1 ≤ j.val ∧ j.val < 2 * m + 2 + r.val, f (π j) =
          ∑ i : Fin m with i.val ≤ r.val, f (π ⟨2 * m + 1 + i.val, by omega⟩) := by
        refine Finset.sum_bij (fun (j : Fin S.length) hj => (⟨j.val - (2 * m + 1), by
          have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin m))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv : a.val - (2 * m + 1) = b.val - (2 * m + 1) := by
              simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun i hi => ⟨⟨2 * m + 1 + i.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩,
            by ext; dsimp; omega⟩)
          (fun j hj => by
            have hj' := (Finset.mem_filter.mp hj).2
            have heq : (⟨2 * m + 1 + (j.val - (2 * m + 1)), by omega⟩ : Fin S.length) = j := by
              ext; dsimp; omega
            rw [heq])
      rw [hP_2m1, zero_add, htail] at hadd
      rw [hadd, abs_of_nonneg]
      exact Finset.sum_nonneg fun i _ => by rw [hf_tail i]; positivity
    -- Partition `Fin S.length` (`3m + 1`) into `{2m}` plus three `Fin m` blocks!
    let eSplit : Fin m ⊕ Fin m ⊕ Fin m ≃ {r : Fin S.length // r.val ≠ 2 * m} :=
      { toFun := fun x =>
          match x with
          | Sum.inl r => ⟨⟨r.val, by omega⟩, by dsimp; omega⟩
          | Sum.inr (Sum.inl r) => ⟨⟨m + r.val, by omega⟩, by dsimp; omega⟩
          | Sum.inr (Sum.inr r) => ⟨⟨2 * m + 1 + r.val, by omega⟩, by dsimp; omega⟩
        invFun := fun r =>
          if h1 : r.val.val < m then Sum.inl ⟨r.val.val, h1⟩
          else if h2 : r.val.val < 2 * m then Sum.inr (Sum.inl ⟨r.val.val - m, by omega⟩)
          else Sum.inr (Sum.inr ⟨r.val.val - (2 * m + 1), by
            have := r.property; have := r.val.isLt; omega⟩)
        left_inv := fun x => by
          rcases x with r | (r | r) <;> dsimp only
          · simp [r.isLt]
          · have h1 : ¬ m + r.val < m := by omega
            have h2 : m + r.val < 2 * m := by omega
            simp [h1, h2]
          · have h1 : ¬ 2 * m + 1 + r.val < m := by omega
            have h2 : ¬ 2 * m + 1 + r.val < 2 * m := by omega
            simp [h1, h2]
        right_inv := fun r => by
          apply Subtype.ext; ext; dsimp only
          have hne := r.property
          split_ifs with h1 h2 <;> dsimp <;> omega }
    have hdrop2m :
        ∑ r : Fin S.length, |prefixSum f π (r.val + 1)| =
        ∑ r : {r : Fin S.length // r.val ≠ 2 * m}, |prefixSum f π (r.val.val + 1)| := by
      have hsub : ∑ r ∈ Finset.univ.filter (fun r : Fin S.length => r.val ≠ 2 * m),
          |prefixSum f π (r.val + 1)| =
          ∑ r : {r : Fin S.length // r.val ≠ 2 * m}, |prefixSum f π (r.val.val + 1)| :=
        Finset.sum_subtype _ (p := fun r : Fin S.length => r.val ≠ 2 * m) (fun _ => by simp)
          (fun r => |prefixSum f π (r.val + 1)|)
      rw [← hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Fin S.length => r.val ≠ 2 * m)]
      have hsing : (Finset.univ.filter fun r : Fin S.length => ¬ r.val ≠ 2 * m) =
          {⟨2 * m, by omega⟩} := by ext r; simp [Fin.ext_iff]
      rw [hsing, Finset.sum_singleton]; simp [hP_2m1]
    rw [hdrop2m, ← Fintype.sum_equiv eSplit _ _ (fun _ => rfl),
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hsum_tri1 : ∀ (g : Fin m → ℝ),
        (∑ r : Fin m, ∑ i : Fin m with i.val ≤ r.val, g i) =
        ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) * g i := by
      intro g
      have h1 : (∑ r : Fin m, ∑ i : Fin m with i.val ≤ r.val, g i) =
          ∑ r : Fin m, ∑ i : Fin m, if i.val ≤ r.val then g i else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact_mod_cast (Finset.card_bij (fun (r : Fin m) hr => (⟨r.val - i.val, by
        have := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (m - i.val)))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv : a.val - i.val = b.val - i.val := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun r _ => ⟨⟨i.val + r.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.val ≤ i.val + r.val by omega⟩,
          by ext; dsimp; omega⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hsum_tri2 : ∀ (g : Fin m → ℝ),
        (∑ r : Fin m, ∑ i : Fin m with i.val < m - r.val, g i) =
        ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) * g i := by
      intro g
      have h1 : (∑ r : Fin m, ∑ i : Fin m with i.val < m - r.val, g i) =
          ∑ r : Fin m, ∑ i : Fin m, if i.val < m - r.val then g i else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact_mod_cast (Finset.card_bij (fun (r : Fin m) hr => (⟨r.val, by
        have := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (m - i.val)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val (n := m - i.val)) h))
        (fun r _ => ⟨⟨r.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by ext; rfl⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hb1 : ∑ r : Fin m, |prefixSum f π ((eSplit (Sum.inl r)).val.val + 1)| =
        ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) * f (π ⟨i.val, by omega⟩) := by
      rw [← hsum_tri1]; exact Finset.sum_congr rfl fun r _ => hP_r1 r
    have hb2 : ∑ r : Fin m, |prefixSum f π ((eSplit (Sum.inr (Sum.inl r))).val.val + 1)| =
        ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) * f (π ⟨2 * m - i.val, by omega⟩) := by
      rw [← hsum_tri2]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (eSplit (Sum.inr (Sum.inl r))).val.val + 1 = m + 1 + r.val := by
        dsimp [eSplit]; omega
      rw [heq]; exact hP_r2 r
    have hb3 : ∑ r : Fin m, |prefixSum f π ((eSplit (Sum.inr (Sum.inr r))).val.val + 1)| =
        ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) * f (π ⟨2 * m + 1 + i.val, by omega⟩) := by
      rw [← hsum_tri1]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (eSplit (Sum.inr (Sum.inr r))).val.val + 1 = 2 * m + 2 + r.val := by
        dsimp [eSplit]; omega
      rw [heq]; exact hP_r3 r
    rw [hb1, hb2, hb3, hB_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf_lt_m i, hf_mid i, hf_tail i]
    cases hci : c i <;> simp <;> ring
  exact hcost_eq_B.le

/-- Correctness of `oneInTwoPartitionToOneNeg` on empty and invalid instances. -/
theorem oneInTwoPartitionToOneNeg_invalid_or_empty_iff {X : OneInTwoPartitionInstance}
    (h : X.length = 0 ∨ validOneInTwoForRed X = false) :
    oneInTwoPartitionToOneNeg X ∈ MinAbsPrefixSumOneNegDecision ↔ X ∈ OneInTwoPartition := by
  by_cases hX0 : X.length = 0
  · have hXnil : X = [] := List.eq_nil_of_length_eq_zero hX0
    subst hXnil
    simp only [oneInTwoPartitionToOneNeg, List.length_nil, beq_self_eq_true, ↓reduceIte,
      mem_minAbsPrefixSumOneNegDecision_iff, mem_minAbsPrefixSumDecision_iff,
      mem_oneInTwoPartition_iff]
    constructor
    · intro _; exact ⟨by simp, by simp, fun i => i.elim0, by simp⟩
    · intro _
      refine ⟨⟨Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩, ?_⟩, by decide⟩
      rw [minPrefixSumCost_eq_sum]
      simp [Fin.sum_univ_two, prefixSum_eq_sum, Finset.sum_filter]
  · have hval : validOneInTwoForRed X = false := by
      rcases h with h0 | hv
      · exact absurd h0 hX0
      · exact hv
    have hb : (X.length == 0) = false := beq_eq_false_iff_ne.mpr hX0
    simp only [oneInTwoPartitionToOneNeg, hb, Bool.false_eq_true, ↓reduceIte]
    simp only [hval, Bool.false_eq_true, ↓reduceIte, mem_minAbsPrefixSumOneNegDecision_iff,
      mem_minAbsPrefixSumDecision_iff, mem_oneInTwoPartition_iff]
    constructor
    · rintro ⟨⟨π, hπ⟩, -⟩
      exfalso
      have hpos : 0 < minPrefixSumCost (fun i : Fin ([-2, 1, 1] : List ℤ).length =>
          (([-2, 1, 1] : List ℤ)[i.val] : ℝ)) π := by
        rw [minPrefixSumCost_eq_sum]
        have hfirst : 0 < |prefixSum (fun i : Fin ([-2, 1, 1] : List ℤ).length =>
            (([-2, 1, 1] : List ℤ)[i.val] : ℝ)) π 1| := by
          rw [prefixSum_eq_sum]
          have hsing : (Finset.univ.filter fun j : Fin ([-2, 1, 1] : List ℤ).length => j.val < 1) =
              {⟨0, by decide⟩} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rw [hsing, Finset.sum_singleton]
          rcases h0 : π ⟨0, by decide⟩ with ⟨idx, hidx⟩
          have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by simp at hidx; omega
          rcases this with rfl | rfl | rfl <;> norm_num
        have hle := Finset.single_le_sum (f := fun i : Fin ([-2, 1, 1] : List ℤ).length =>
            |prefixSum (fun j : Fin ([-2, 1, 1] : List ℤ).length =>
              (([-2, 1, 1] : List ℤ)[j.val] : ℝ)) π (i.val + 1)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨0, by decide⟩ : Fin _))
        linarith
      have hπ' : minPrefixSumCost (fun i : Fin ([-2, 1, 1] : List ℤ).length =>
          (([-2, 1, 1] : List ℤ)[i.val] : ℝ)) π ≤ 0 := by simpa using hπ
      linarith
    · rintro ⟨hallPos, hnd, c, hc⟩
      exfalso
      have hvalid : validOneInTwoForRed X = true := by
        simp only [validOneInTwoForRed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          beq_iff_eq]
        have hm2 : 2 ≤ X.length := by
          by_contra hlt
          have hlen1 : X.length = 1 := by omega
          have hne : (X[0]'(by omega)).1 ≠ (X[0]'(by omega)).2 := by
            have hflat : List.flatMap (fun p => [p.1, p.2]) X =
                [(X[0]'(by omega)).1, (X[0]'(by omega)).2] := by
              rcases List.length_eq_one_iff.mp hlen1 with ⟨p, rfl⟩
              simp
            rw [hflat] at hnd
            simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
            exact hnd.1
          have hsum_eq := hc
          have hfin1 : ∀ f : Fin X.length → ℕ, ∑ i : Fin X.length, f i = f ⟨0, by omega⟩ := by
            intro f
            have huniv : (Finset.univ : Finset (Fin X.length)) = {⟨0, by omega⟩} := by
              ext i; simp [Fin.ext_iff]; omega
            rw [huniv, Finset.sum_singleton]
          rw [hfin1, hfin1] at hsum_eq
          cases h0 : c ⟨0, by omega⟩ <;> simp [h0] at hsum_eq <;> exact hne (by omega)
        have hsum_both :
            (∑ i : Fin X.length, if c i then X[i.val].1 else X[i.val].2) +
            (∑ i : Fin X.length, if c i then X[i.val].2 else X[i.val].1) = sumPairs X := by
          rw [← Finset.sum_add_distrib]
          unfold sumPairs
          rw [list_sum_eq_fin_sum_nat]
          refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun r => ?_
          simp only [finCongr_apply, Fin.val_cast, List.getElem_map]
          split_ifs <;> omega
        have hhalf : ∑ i : Fin X.length, (if c i then X[i.val].1 else X[i.val].2) =
            sumPairs X >>> 1 := by
          have hsr : sumPairs X >>> 1 = sumPairs X / 2 := by
            simpa using Nat.shiftRight_eq_div_pow (sumPairs X) 1
          omega
        refine ⟨⟨⟨⟨hm2, hallPos⟩, fun v hv => ?_⟩, ?_⟩, fun p hp => ?_⟩
        · rw [← List.count_eq_countP]
          exact List.count_eq_one_of_mem hnd hv
        · rw [Nat.and_one_is_mod]; omega
        · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
          let i0 : Fin X.length := ⟨idx, hidx⟩
          have hother : ∃ j : Fin X.length, j ≠ i0 := by
            by_cases h0 : idx = 0
            · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
              have hv := congrArg Fin.val h; dsimp [i0] at hv; omega
            · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
              have hv := congrArg Fin.val h; dsimp [i0] at hv; omega
          obtain ⟨j0, hj0⟩ := hother
          have hj_pos := hallPos X[j0.val] (List.getElem_mem j0.isLt)
          have hlt1 : X[i0.val].1 < sumPairs X >>> 1 := by
            cases hci : c i0 with
            | true =>
              have hle : X[i0.val].1 + (if c j0 then X[j0.val].1 else X[j0.val].2) ≤
                  ∑ i : Fin X.length, if c i then X[i.val].1 else X[i.val].2 := by
                have hsub : ({i0, j0} : Finset (Fin X.length)) ⊆ Finset.univ := Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset (f := fun i : Fin X.length =>
                  if c i then X[i.val].1 else X[i.val].2) hsub
                rw [Finset.sum_pair hj0.symm, hci] at this; simpa using this
              have hj_gt : 0 < if c j0 then X[j0.val].1 else X[j0.val].2 := by
                split_ifs <;> omega
              omega
            | false =>
              have hle : X[i0.val].1 + (if c j0 then X[j0.val].2 else X[j0.val].1) ≤
                  ∑ i : Fin X.length, if c i then X[i.val].2 else X[i.val].1 := by
                have hsub : ({i0, j0} : Finset (Fin X.length)) ⊆ Finset.univ := Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset (f := fun i : Fin X.length =>
                  if c i then X[i.val].2 else X[i.val].1) hsub
                rw [Finset.sum_pair hj0.symm, hci] at this; simpa using this
              have hj_gt : 0 < if c j0 then X[j0.val].2 else X[j0.val].1 := by
                split_ifs <;> omega
              omega
          have hlt2 : X[i0.val].2 < sumPairs X >>> 1 := by
            cases hci : c i0 with
            | false =>
              have hle : X[i0.val].2 + (if c j0 then X[j0.val].1 else X[j0.val].2) ≤
                  ∑ i : Fin X.length, if c i then X[i.val].1 else X[i.val].2 := by
                have hsub : ({i0, j0} : Finset (Fin X.length)) ⊆ Finset.univ := Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset (f := fun i : Fin X.length =>
                  if c i then X[i.val].1 else X[i.val].2) hsub
                rw [Finset.sum_pair hj0.symm, hci] at this; simpa using this
              have hj_gt : 0 < if c j0 then X[j0.val].1 else X[j0.val].2 := by
                split_ifs <;> omega
              omega
            | true =>
              have hle : X[i0.val].2 + (if c j0 then X[j0.val].2 else X[j0.val].1) ≤
                  ∑ i : Fin X.length, if c i then X[i.val].2 else X[i.val].1 := by
                have hsub : ({i0, j0} : Finset (Fin X.length)) ⊆ Finset.univ := Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset (f := fun i : Fin X.length =>
                  if c i then X[i.val].2 else X[i.val].1) hsub
                rw [Finset.sum_pair hj0.symm, hci] at this; simpa using this
              have hj_gt : 0 < if c j0 then X[j0.val].2 else X[j0.val].1 := by
                split_ifs <;> omega
              omega
          exact ⟨hlt1, hlt2⟩
      rw [hvalid] at hval; simp at hval


end Papers.arxiv_2506_21175
