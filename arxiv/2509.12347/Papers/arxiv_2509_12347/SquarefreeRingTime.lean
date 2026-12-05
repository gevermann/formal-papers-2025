module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import Papers.arxiv_2509_12347.SquarefreeRing
public import Papers.arxiv_2509_12347.SquarefreeRingStream

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape `O*(2^p)` Time Certification for Fast Subset Convolution (`prop:convolution`)

This module certifies the multi-tape Turing machine time and space complexity (`ComputableInO`)
of ranked fast subset convolution (`sqMul`) over the squarefree ring `F[Y] / ⟨(y²)_{y ∈ Y}⟩` on
`p` variables, proving **Proposition 2.3** (`prop:convolution`, `main.tex:507-510`) with zero
quadratic `4^p` overhead.

## Main results
- `computableInO_sqMul`: `O((|a| + |b| + 2^p) · (p + |encNat q| + listMax a + listMax b + 1)^d)`
  time and space complexity for `sqMul`.
- `prop_convolution`: **Proposition 2.3** (`main.tex:507-510`), addition and multiplication in
  `SquarefreeRing (Fin p) (ZMod q)` in `O(2^p · (p + |encNat q| + 1)^d)` time and space.
-/

public section

namespace Papers.arxiv_2509_12347

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Row-level polytime operations and iterated Yates passes for `sqMul` -/

private lemma polyTime_rankRow :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ × ℕ => rankRow p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encUnary) (encPair encNat encNat)) (encList encNat) := by
  let encIn := encPair (encPair encNat encUnary) (encPair encNat encNat)
  have heq : (fun p : (ℕ × ℕ) × ℕ × ℕ => rankRow p.1.1 p.1.2 p.2.1 p.2.2) =
      fun p => (List.range (p.1.2 + 1)).map fun r => if r == p.2.2 then p.2.1 % p.1.1 else 0 :=
    funext fun _ => rankRow_eq_map _ _ _ _
  rw [heq]
  refine mapWithInput (range.comp (unary_succ.comp ((snd encNat encUnary).comp (fst _ _)))) ?_
  have hr_bin : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ × ℕ) × ℕ => q.2)
      (encPair encIn encUnary) encNat := unary_to_binary.comp (snd encIn encUnary)
  have hc_bin : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ × ℕ) × ℕ => q.1.2.2)
      (encPair encIn encUnary) encNat :=
    (snd encNat encNat).comp ((snd _ _).comp (fst encIn encUnary))
  have hval : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ × ℕ) × ℕ => q.1.2.1)
      (encPair encIn encUnary) encNat :=
    (fst encNat encNat).comp ((snd _ _).comp (fst encIn encUnary))
  have hq : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ × ℕ) × ℕ => q.1.1.1)
      (encPair encIn encUnary) encNat :=
    (fst encNat encUnary).comp ((fst _ _).comp (fst encIn encUnary))
  have hcond : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ × ℕ) × ℕ => q.2 == q.1.2.2)
      (encPair encIn encUnary) encBool :=
    (ComputableInDegree.eq encNat).computableInPolyTime.comp (hr_bin.prod hc_bin)
  exact ComputableInPolyTime.ite hcond (binary_mod' hval hq) (const 0)

private lemma polyTime_rowAddMod :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => rowAddMod p.1 p.2.1 p.2.2)
      (encPair encNat (encPair (encList encNat) (encList encNat))) (encList encNat) := by
  let encIn := encPair encNat (encPair (encList encNat) (encList encNat))
  have heq : (fun p : ℕ × List ℕ × List ℕ => rowAddMod p.1 p.2.1 p.2.2) =
      fun p => (p.2.1.zip p.2.2).map fun xy => (xy.1 + xy.2) % p.1 := by
    funext ⟨q, a, b⟩; simp [rowAddMod_eq_zipWith, list_zipWith_eq_map_zip]
  rw [heq]
  have hzip : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => p.2.1.zip p.2.2)
      encIn (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp (snd encNat _)
  refine mapWithInput hzip ?_
  have hq : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ × ℕ => q.1.1)
      (encPair encIn (encPair encNat encNat)) encNat := (fst encNat _).comp (fst _ _)
  have hx : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ × ℕ => q.2.1)
      (encPair encIn (encPair encNat encNat)) encNat := (fst encNat encNat).comp (snd _ _)
  have hy : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ × ℕ => q.2.2)
      (encPair encIn (encPair encNat encNat)) encNat := (snd encNat encNat).comp (snd _ _)
  exact binary_mod' (binary_add' hx hy) hq

private lemma polyTime_rowSubMod :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => rowSubMod p.1 p.2.1 p.2.2)
      (encPair encNat (encPair (encList encNat) (encList encNat))) (encList encNat) := by
  let encIn := encPair encNat (encPair (encList encNat) (encList encNat))
  have heq : (fun p : ℕ × List ℕ × List ℕ => rowSubMod p.1 p.2.1 p.2.2) =
      fun p => (p.2.1.zip p.2.2).map fun xy => (xy.2 + p.1 - xy.1 % p.1) % p.1 := by
    funext ⟨q, a, b⟩; simp [rowSubMod_eq_zipWith, list_zipWith_eq_map_zip]
  rw [heq]
  have hzip : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => p.2.1.zip p.2.2)
      encIn (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp (snd encNat _)
  refine mapWithInput hzip ?_
  have hq : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ × ℕ => q.1.1)
      (encPair encIn (encPair encNat encNat)) encNat := (fst encNat _).comp (fst _ _)
  have hx : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ × ℕ => q.2.1)
      (encPair encIn (encPair encNat encNat)) encNat := (fst encNat encNat).comp (snd _ _)
  have hy : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ × ℕ => q.2.2)
      (encPair encIn (encPair encNat encNat)) encNat := (snd encNat encNat).comp (snd _ _)
  exact binary_mod' (binary_sub' (binary_add' hy hq) (binary_mod' hx hq)) hq

private lemma polyTime_rowConvMod :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => rowConvMod p.1 p.2.1 p.2.2)
      (encPair encNat (encPair (encList encNat) (encList encNat))) (encList encNat) := by
  let encIn := encPair encNat (encPair (encList encNat) (encList encNat))
  have heq : (fun p : ℕ × List ℕ × List ℕ => rowConvMod p.1 p.2.1 p.2.2) =
      fun p => (List.range p.2.1.length).map fun r =>
        (((List.range (r + 1)).map fun j => p.2.1.getD j 0 * p.2.2.getD (r - j) 0).sum) % p.1 :=
    funext fun _ => rowConvMod_eq_map _ _ _
  rw [heq]
  have hlen : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => p.2.1.length) encIn encUnary :=
    (length_list encNat).comp ((fst (encList encNat) (encList encNat)).comp (snd encNat _))
  refine mapWithInput (range.comp hlen) ?_
  let encR := encPair encIn encUnary
  have hq : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ℕ => q.1.1) encR encNat :=
    (fst encNat _).comp (fst encIn encUnary)
  have hterms : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ℕ =>
        (List.range (q.2 + 1)).map fun j => q.1.2.1.getD j 0 * q.1.2.2.getD (q.2 - j) 0)
      encR (encList encNat) := by
    refine mapWithInput (range.comp (unary_succ.comp (snd encIn encUnary))) ?_
    have hrA : ComputableInPolyTime (fun s : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ => s.1.1.2.1)
        (encPair encR encUnary) (encList encNat) :=
      (fst (encList encNat) (encList encNat)).comp ((snd encNat _).comp ((fst _ _).comp (fst _ _)))
    have hrB : ComputableInPolyTime (fun s : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ => s.1.1.2.2)
        (encPair encR encUnary) (encList encNat) :=
      (snd (encList encNat) (encList encNat)).comp ((snd encNat _).comp ((fst _ _).comp (fst _ _)))
    have hr : ComputableInPolyTime (fun s : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ => s.1.2)
        (encPair encR encUnary) encUnary := (snd encIn encUnary).comp (fst encR encUnary)
    have hj : ComputableInPolyTime (fun s : ((ℕ × List ℕ × List ℕ) × ℕ) × ℕ => s.2)
        (encPair encR encUnary) encUnary := snd encR encUnary
    have hA := listGetDWithInput hrA hj 0
    have hB := listGetDWithInput hrB (unary_sub' hr hj) 0
    exact binary_mul.comp (hA.prod hB)
  exact binary_mod' (binary_sum.comp hterms) hq

private lemma polyTime_rankExtract :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ => p.2.1.getD (p.2.2.headD 0) 0 % p.1)
      (encPair encNat (encPair (encList encNat) (encList encNat))) encNat := by
  let encIn := encPair encNat (encPair (encList encNat) (encList encNat))
  have hq : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => p.1) encIn encNat :=
    fst encNat _
  have hrow : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => p.2.1)
      encIn (encList encNat) :=
    (fst (encList encNat) (encList encNat)).comp (snd encNat _)
  have hcRow : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => p.2.2)
      encIn (encList encNat) :=
    (snd (encList encNat) (encList encNat)).comp (snd encNat _)
  have hhead : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => p.2.2.headD 0)
      encIn encNat := by
    have heq : (fun p : ℕ × List ℕ × List ℕ => p.2.2.headD 0) = fun p => p.2.2.getD 0 0 := by
      funext ⟨_, _, l⟩; cases l <;> rfl
    rw [heq]
    exact listGetDWithInput hcRow (const (encOut := encUnary) 0) 0
  have hget : ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ => p.2.1.getD (p.2.2.headD 0) 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary 0 hrow hhead
  exact binary_mod' hget hq

private def rowPassM (x : (ℕ × ℕ) × List (List ℕ)) : ℕ :=
  x.1.2 + (encNat x.1.1).length + listMax (fun r => (encList encNat r).length) x.2 + 1

private lemma computableInO_iterate_rowPass (f : ℕ → List ℕ → List ℕ → List ℕ)
    (hf : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => f p.1 p.2.1 p.2.2)
      (encPair encNat (encPair (encList encNat) (encList encNat))) (encList encNat))
    (hlen_f : ∀ q r₁ r₂, (f q r₁ r₂).length ≤ max r₁.length r₂.length)
    (hbits_f : ∀ q r₁ r₂ x, x ∈ f q r₁ r₂ →
      (encNat x).length ≤ max (max (listMax (fun n => (encNat n).length) r₁)
        (listMax (fun n => (encNat n).length) r₂)) (encNat q).length + 1) :
    ∃ d, ComputableInO (fun x : (ℕ × ℕ) × List (List ℕ) => (passStep (f x.1.1))^[x.1.2] x.2)
      (encPair (encPair encNat encUnary) (encList (encList encNat))) (encList (encList encNat))
      (fun x => (x.2.length + 1) * (rowPassM x) ^ d)
      (fun x => (x.2.length + 1) * (rowPassM x) ^ d) := by
  let encR := encList encNat
  obtain ⟨de, hev⟩ := computableInO_evens_or_odds encR true
  obtain ⟨dp, hpo⟩ := computableInO_passOddsList encNat encR encR hf
  let step : ℕ × List (List ℕ) → ℕ × List (List ℕ) := fun s => (s.1, passStep (f s.1) s.2)
  have hstep_raw :
      ComputableInO step (encPair encNat (encList encR)) (encPair encNat (encList encR))
      (fun s => (encPair encNat (encList encR) s).length +
        ((s.2.length + 1) * (listMax (fun r => (encR r).length) s.2 + 1) ^ de +
         (s.2.length + 1) *
           ((encNat s.1).length + listMax (fun r => (encR r).length) s.2 + 1) ^ dp))
      (fun s => (encPair encNat (encList encR) s).length +
        ((s.2.length + 1) * (listMax (fun r => (encR r).length) s.2 + 1) ^ de +
         (s.2.length + 1) *
           ((encNat s.1).length + listMax (fun r => (encR r).length) s.2 + 1) ^ dp)) := by
    have hpass := ComputableInO.listAppend'
      (hev.comp (ComputableInO.snd encNat (encList encR))) hpo
    have hcomb := (ComputableInO.fst encNat (encList encR)).prod hpass
    exact hcomb.mono 4 (fun _ => by omega) (fun _ => by omega)
  let ds := max de dp + 1
  have hstep : ComputableInO step (encPair encNat (encList encR)) (encPair encNat (encList encR))
      (fun s => (s.2.length + 1) *
        ((encNat s.1).length + listMax (fun r => (encR r).length) s.2 + 1) ^ ds)
      (fun s => (s.2.length + 1) *
        ((encNat s.1).length + listMax (fun r => (encR r).length) s.2 + 1) ^ ds) := by
    refine hstep_raw.weaken ?_ ?_
    all_goals
      refine ⟨8, fun s => ?_⟩
      dsimp only
      set M := (encNat s.1).length + listMax (fun r => (encR r).length) s.2 + 1
      have hM1 : 1 ≤ M := Nat.succ_pos _
      have hL : (encList encR s.2).length ≤ 2 * ((s.2.length + 1) * M) :=
        (length_encList_le_listMax encR s.2).trans
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (s.2.length + 1) (by omega)))
      have hpair : (encPair encNat (encList encR) s).length ≤
          2 * M + 2 * ((s.2.length + 1) * M) + 2 := by
        rw [length_encPair]
        have : (encNat s.1).length ≤ M := by omega
        linarith
      have hMD : M ≤ M ^ ds := Nat.le_self_pow (by omega) M
      have hde : (listMax (fun r => (encR r).length) s.2 + 1) ^ de ≤ M ^ ds :=
        (Nat.pow_le_pow_left (by omega) de).trans (Nat.pow_le_pow_right hM1 (by omega))
      have hdp : M ^ dp ≤ M ^ ds := Nat.pow_le_pow_right hM1 (by omega)
      have h1 : (s.2.length + 1) * M ≤ (s.2.length + 1) * M ^ ds := Nat.mul_le_mul_left _ hMD
      have h2 : M ≤ (s.2.length + 1) * M ^ ds :=
        hMD.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have h3 : 1 ≤ (s.2.length + 1) * M ^ ds :=
        Nat.mul_le_mul (Nat.succ_pos _) (Nat.one_le_pow _ _ hM1)
      have h4 := Nat.mul_le_mul_left (s.2.length + 1) hde
      have h5 := Nat.mul_le_mul_left (s.2.length + 1) hdp
      linarith
  have hinv : ∀ (q : ℕ) (L₀ : List (List ℕ)) (k : ℕ),
      (step^[k] (q, L₀)).1 = q ∧
      (step^[k] (q, L₀)).2.length ≤ L₀.length ∧
      (∀ r ∈ (step^[k] (q, L₀)).2, r.length ≤ listMax List.length L₀) ∧
      (∀ r ∈ (step^[k] (q, L₀)).2, ∀ x ∈ r,
        (encNat x).length ≤
          max (listMax (fun r => listMax (fun n => (encNat n).length) r) L₀) (encNat q).length +
            k) := by
    intro q L₀ k
    induction k with
    | zero =>
      refine ⟨rfl, le_rfl, fun r hr => le_listMax (f := List.length) hr, fun r hr x hx => ?_⟩
      exact ((le_listMax (f := fun n => (encNat n).length) hx).trans
        (le_listMax (f := fun r => listMax (fun n => (encNat n).length) r) hr)).trans
        (le_max_left _ _)
    | succ k ih =>
      obtain ⟨hq, hlen, hrlen, hbits⟩ := ih
      rw [Function.iterate_succ_apply']; dsimp only [step]; rw [hq]
      refine ⟨rfl, (length_passStep_le _ _).trans hlen, fun r hr => ?_, fun r hr x hx => ?_⟩
      · rcases mem_passStep_imp hr with h | ⟨r₁, hr₁, r₂, hr₂, rfl⟩
        · exact hrlen r h
        · exact (hlen_f q r₁ r₂).trans (max_le (hrlen r₁ hr₁) (hrlen r₂ hr₂))
      · rcases mem_passStep_imp hr with h | ⟨r₁, hr₁, r₂, hr₂, rfl⟩
        · exact (hbits r h x hx).trans (Nat.le_succ _)
        · have hb := hbits_f q r₁ r₂ x hx
          have h1 := listMax_le (hbits r₁ hr₁)
          have h2 := listMax_le (hbits r₂ hr₂)
          omega
  have hrow_len_le : ∀ r : List ℕ, r.length ≤ (encR r).length := fun r =>
    SizedListEncoding.length_le (encA := encNat) (encL := encR) r
  have hrow_bits_le : ∀ r : List ℕ, listMax (fun n => (encNat n).length) r ≤ (encR r).length :=
    fun r => listMax_le fun x hx => SizedListEncoding.length_elem_le (encA := encNat) r x hx
  obtain ⟨Tu, Su, hTu, hSu, huO⟩ := unary_to_binary.exists_computableInO
  obtain ⟨cu, du, hcdu⟩ := (hTu.add hSu).exists_le
  let encIn := encPair (encPair encNat encUnary) (encList encR)
  have hn := huO.comp ((ComputableInO.snd encNat encUnary).comp
    (ComputableInO.fst (encPair encNat encUnary) (encList encR)))
  have hinit := ((ComputableInO.fst encNat encUnary).comp
    (ComputableInO.fst (encPair encNat encUnary) (encList encR))).prod
    (ComputableInO.snd (encPair encNat encUnary) (encList encR))
  let R : (ℕ × ℕ) × List (List ℕ) → ℕ := fun x => (x.2.length + 1) * (6 * rowPassM x ^ 2) ^ ds
  let B : (ℕ × ℕ) × List (List ℕ) → ℕ := fun x => 4 * ((x.2.length + 1) * (6 * rowPassM x ^ 2)) + 8
  have hbound : ∀ (x : (ℕ × ℕ) × List (List ℕ)) (k : ℕ), k ≤ x.1.2 →
      listMax (fun r => (encR r).length) (step^[k] (x.1.1, x.2)).2 ≤ 5 * rowPassM x ^ 2 := by
    intro x k hk
    obtain ⟨_, _, hrlen, hbits⟩ := hinv x.1.1 x.2 k
    refine listMax_le fun r hr => ?_
    have hM_ge_l : listMax (fun r => (encR r).length) x.2 ≤ rowPassM x := by
      dsimp only [rowPassM, encR]; omega
    have hM_ge_q : (encNat x.1.1).length ≤ rowPassM x := by dsimp only [rowPassM]; omega
    have hM_ge_p : x.1.2 + 1 ≤ rowPassM x := by dsimp only [rowPassM]; omega
    have hrl : r.length ≤ rowPassM x :=
      (hrlen r hr).trans ((listMax_le fun r' hr' =>
        (hrow_len_le r').trans (le_listMax (f := fun r => (encR r).length) hr')).trans hM_ge_l)
    have hrb : ∀ a ∈ r, (encNat a).length ≤ 2 * rowPassM x := fun a ha => by
      have h1 := hbits r hr a ha
      have h2 : listMax (fun r' => listMax (fun n => (encNat n).length) r') x.2 ≤ rowPassM x :=
        (listMax_le fun r' hr' =>
          (hrow_bits_le r').trans (le_listMax (f := fun r => (encR r).length) hr')).trans hM_ge_l
      dsimp only [rowPassM, encR] at *; omega
    have henc := length_encList_le encNat r hrb
    have hM1 : 1 ≤ rowPassM x := Nat.succ_pos _
    nlinarith
  have hiter_raw := ComputableInO.iterate (γ := (ℕ × ℕ) × List (List ℕ)) (β := ℕ × List (List ℕ))
    (n := fun x => x.1.2) (init := fun x => (x.1.1, x.2)) (step := step)
    (R := R) (Q := R) (B := B) hn hinit hstep
    (fun x k hk => by
      obtain ⟨hq, hlen, _, _⟩ := hinv x.1.1 x.2 k
      have hb := hbound x k hk
      dsimp only [R]; rw [hq]
      have hM1 : 1 ≤ rowPassM x := Nat.succ_pos _
      have hMsq : rowPassM x ≤ rowPassM x ^ 2 := by nlinarith
      have hqle : (encNat x.1.1).length + 1 ≤ rowPassM x := by dsimp only [rowPassM]; omega
      exact Nat.mul_le_mul (Nat.add_le_add_right hlen 1) (Nat.pow_le_pow_left (by omega) ds))
    (fun x k hk => by
      obtain ⟨hq, hlen, _, _⟩ := hinv x.1.1 x.2 k
      have hb := hbound x k hk
      dsimp only [R]; rw [hq]
      have hM1 : 1 ≤ rowPassM x := Nat.succ_pos _
      have hMsq : rowPassM x ≤ rowPassM x ^ 2 := by nlinarith
      have hqle : (encNat x.1.1).length + 1 ≤ rowPassM x := by dsimp only [rowPassM]; omega
      exact Nat.mul_le_mul (Nat.add_le_add_right hlen 1) (Nat.pow_le_pow_left (by omega) ds))
    (fun x k hk => by
      obtain ⟨hq, hlen, _, _⟩ := hinv x.1.1 x.2 k
      have hb := hbound x k hk
      have hM1 : 1 ≤ rowPassM x := Nat.succ_pos _
      have hMsq : rowPassM x ≤ rowPassM x ^ 2 := by nlinarith
      have hqle : (encNat x.1.1).length ≤ rowPassM x := by dsimp only [rowPassM]; omega
      have hL : (encList encR (step^[k] (x.1.1, x.2)).2).length ≤
          2 * ((x.2.length + 1) * (6 * rowPassM x ^ 2)) :=
        (length_encList_le_listMax encR _).trans
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega)))
      have hq_big : (encNat x.1.1).length ≤ (x.2.length + 1) * (6 * rowPassM x ^ 2) :=
        hqle.trans (hMsq.trans (by
          have := Nat.le_mul_of_pos_left (rowPassM x ^ 2) (show 0 < 6 by decide)
          exact this.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
      rw [length_encPair, hq]; dsimp only [B]; linarith)
  have hiter := (ComputableInO.snd encNat (encList encR)).comp hiter_raw
  have hstep_snd : ∀ (q p : ℕ) (L : List (List ℕ)),
      (step^[p] (q, L)).2 = (passStep (f q))^[p] L := by
    intro q p L
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      dsimp only [step]; rw [(hinv q L p).1]
  have heq_out := hiter.of_enc_eq
    (g := fun x : (ℕ × ℕ) × List (List ℕ) => (passStep (f x.1.1))^[x.1.2] x.2)
    (fun x => congrArg (encList encR) (hstep_snd x.1.1 x.1.2 x.2).symm)
  let D := max (2 * ds) du + 3
  refine ⟨D, heq_out.weaken ?_ ?_⟩
  all_goals
    refine ⟨6 ^ ds * (cu + 160), fun x => ?_⟩
    dsimp only [Function.comp_def]
    set M := rowPassM x
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ x.2.length + 1 := Nat.succ_pos _
    have hpow : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have h6ds : 1 ≤ 6 ^ ds := Nat.one_le_pow ds 6 (by decide)
    have hR : R x ≤ 6 ^ ds * ((x.2.length + 1) * M ^ (2 * ds)) := by
      dsimp only [R]; rw [Nat.mul_pow, ← Nat.pow_mul]; ring_nf; exact le_rfl
    have hB : B x ≤ 32 * ((x.2.length + 1) * M ^ 2) := by
      dsimp only [B]; have h1 : 1 ≤ (x.2.length + 1) * M ^ 2 :=
        Nat.mul_le_mul hL1 (Nat.one_le_pow 2 M hM1)
      have hmul : 4 * ((x.2.length + 1) * (6 * M ^ 2)) = 24 * ((x.2.length + 1) * M ^ 2) := by ring
      linarith
    have hL_le : (encList encR x.2).length ≤ 2 * ((x.2.length + 1) * M) :=
      (length_encList_le_listMax encR x.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (x.2.length + 1)
          (by change listMax (fun r => (encList encNat r).length) x.2 + 1 ≤ rowPassM x
              dsimp only [rowPassM]; omega)))
    have hpair1 : (encPair encNat encUnary x.1).length ≤ 2 * M + 2 := by
      rw [length_encPair, encUnary_apply, List.length_replicate]
      dsimp only [M, rowPassM]; omega
    have hpair : (encPair (encPair encNat encUnary) (encList encR) x).length ≤
        4 * M + 2 * ((x.2.length + 1) * M) + 6 := by
      rw [length_encPair]; linarith
    have hTu_le : Tu x.1.2 ≤ cu * M ^ du := by
      have h1 : Tu x.1.2 ≤ cu * (x.1.2 + 1) ^ du := by
        simpa [encUnary_apply] using (Nat.le_add_right (Tu x.1.2) (Su x.1.2)).trans (hcdu x.1.2)
      exact h1.trans (Nat.mul_le_mul_left cu
        (Nat.pow_le_pow_left (by dsimp only [M, rowPassM]; omega) du))
    have hSu_le : Su x.1.2 ≤ cu * M ^ du := by
      have h1 : Su x.1.2 ≤ cu * (x.1.2 + 1) ^ du := by
        simpa [encUnary_apply] using (Nat.le_add_left (Su x.1.2) (Tu x.1.2)).trans (hcdu x.1.2)
      exact h1.trans (Nat.mul_le_mul_left cu
        (Nat.pow_le_pow_left (by dsimp only [M, rowPassM]; omega) du))
    have hnat : (encNat x.1.2).length ≤ x.1.2 := length_encNat_le_self x.1.2
    have hsq : ((encNat x.1.2).length + 1) ^ 2 ≤ M ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [M, rowPassM]; omega) 2
    have hfin : (encPair encNat (encList encR) (step^[x.1.2] (x.1.1, x.2))).length ≤ B x := by
      obtain ⟨hq, hlen, _, _⟩ := hinv x.1.1 x.2 x.1.2
      have hb : listMax (fun r => (encR r).length) (step^[x.1.2] (x.1.1, x.2)).2 ≤ 5 * M ^ 2 :=
        hbound x x.1.2 le_rfl
      have hMsq : M ≤ M ^ 2 := by nlinarith
      have hqle : (encNat x.1.1).length ≤ M := by dsimp only [M, rowPassM]; omega
      have hL : (encList encR (step^[x.1.2] (x.1.1, x.2)).2).length ≤
          2 * ((x.2.length + 1) * (6 * M ^ 2)) :=
        (length_encList_le_listMax encR _).trans
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega)))
      have hq_big : (encNat x.1.1).length ≤ (x.2.length + 1) * (6 * M ^ 2) :=
        hqle.trans (hMsq.trans (by
          have := Nat.le_mul_of_pos_left (M ^ 2) (show 0 < 6 by decide)
          exact this.trans (Nat.le_mul_of_pos_left _ hL1)))
      rw [length_encPair, hq]; dsimp only [B]; linarith
    have hprod : (x.1.2 + 1) * (R x + B x + ((encNat x.1.2).length + 1) ^ 2) ≤
        34 * 6 ^ ds * ((x.2.length + 1) * M ^ D) := by
      have h1 : R x + B x + ((encNat x.1.2).length + 1) ^ 2 ≤
          34 * 6 ^ ds * ((x.2.length + 1) * M ^ max (2 * ds) 2) := by
        have hm1 := Nat.pow_le_pow_right hM1 (le_max_left (2 * ds) 2)
        have hm2 := Nat.pow_le_pow_right hM1 (le_max_right (2 * ds) 2)
        have hR1 : R x ≤ 6 ^ ds * ((x.2.length + 1) * M ^ max (2 * ds) 2) :=
          hR.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm1))
        have hB1 : B x ≤ 32 * 6 ^ ds * ((x.2.length + 1) * M ^ max (2 * ds) 2) :=
          hB.trans (by
            have h2 := Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left (x.2.length + 1) hm2)
            exact h2.trans (by
              calc 32 * ((x.2.length + 1) * M ^ max (2 * ds) 2)
                  ≤ 6 ^ ds * (32 * ((x.2.length + 1) * M ^ max (2 * ds) 2)) :=
                    Nat.le_mul_of_pos_left _ h6ds
                _ = 32 * 6 ^ ds * ((x.2.length + 1) * M ^ max (2 * ds) 2) := by ring))
        have hS1 : ((encNat x.1.2).length + 1) ^ 2 ≤
            6 ^ ds * ((x.2.length + 1) * M ^ max (2 * ds) 2) :=
          (hsq.trans (hm2.trans (Nat.le_mul_of_pos_left _ hL1))).trans
            (Nat.le_mul_of_pos_left _ h6ds)
        linarith
      calc _ ≤ M * (34 * 6 ^ ds * ((x.2.length + 1) * M ^ max (2 * ds) 2)) :=
            Nat.mul_le_mul (by dsimp only [M, rowPassM]; omega) h1
        _ = 34 * 6 ^ ds * ((x.2.length + 1) * M ^ (max (2 * ds) 2 + 1)) := by
            rw [Nat.pow_succ]; ring
        _ ≤ 34 * 6 ^ ds * ((x.2.length + 1) * M ^ D) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpow (max (2 * ds) 2 + 1) (by omega)))
    have hMD : M ≤ M ^ D := by simpa only [pow_one] using hpow 1 (by omega)
    have hM2 : M ^ 2 ≤ M ^ D := hpow 2 (by omega)
    have hMdu : M ^ du ≤ (x.2.length + 1) * M ^ D :=
      (hpow du (by omega)).trans (Nat.le_mul_of_pos_left _ hL1)
    have hR_le : R x ≤ 6 ^ ds * ((x.2.length + 1) * M ^ D) :=
      hR.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpow (2 * ds) (by omega))))
    have hB_le : B x ≤ 32 * 6 ^ ds * ((x.2.length + 1) * M ^ D) := by
      have h1 : B x ≤ 32 * ((x.2.length + 1) * M ^ D) :=
        hB.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM2))
      exact h1.trans (by
        calc 32 * ((x.2.length + 1) * M ^ D)
            ≤ 6 ^ ds * (32 * ((x.2.length + 1) * M ^ D)) := Nat.le_mul_of_pos_left _ h6ds
          _ = 32 * 6 ^ ds * ((x.2.length + 1) * M ^ D) := by ring)
    have hLM : (x.2.length + 1) * M ≤ 6 ^ ds * ((x.2.length + 1) * M ^ D) :=
      (Nat.mul_le_mul_left _ hMD).trans (Nat.le_mul_of_pos_left _ h6ds)
    have hM_le : M ≤ 6 ^ ds * ((x.2.length + 1) * M ^ D) :=
      (hMD.trans (Nat.le_mul_of_pos_left _ hL1)).trans (Nat.le_mul_of_pos_left _ h6ds)
    have h1D : 1 ≤ 6 ^ ds * ((x.2.length + 1) * M ^ D) :=
      (Nat.mul_le_mul hL1 (Nat.one_le_pow D M hM1)).trans (Nat.le_mul_of_pos_left _ h6ds)
    have hTu' : Tu x.1.2 ≤ 6 ^ ds * cu * ((x.2.length + 1) * M ^ D) := by
      calc Tu x.1.2 ≤ cu * M ^ du := hTu_le
        _ ≤ cu * ((x.2.length + 1) * M ^ D) := Nat.mul_le_mul_left cu hMdu
        _ ≤ 6 ^ ds * (cu * ((x.2.length + 1) * M ^ D)) := Nat.le_mul_of_pos_left _ h6ds
        _ = 6 ^ ds * cu * ((x.2.length + 1) * M ^ D) := by ring
    have hSu' : Su x.1.2 ≤ 6 ^ ds * cu * ((x.2.length + 1) * M ^ D) := by
      calc Su x.1.2 ≤ cu * M ^ du := hSu_le
        _ ≤ cu * ((x.2.length + 1) * M ^ D) := Nat.mul_le_mul_left cu hMdu
        _ ≤ 6 ^ ds * (cu * ((x.2.length + 1) * M ^ D)) := Nat.le_mul_of_pos_left _ h6ds
        _ = 6 ^ ds * cu * ((x.2.length + 1) * M ^ D) := by ring
    have hnat_le : (encNat x.1.2).length ≤ M := hnat.trans (by dsimp only [M, rowPassM]; omega)
    have hrhs : 6 ^ ds * cu * ((x.2.length + 1) * M ^ D) +
        160 * (6 ^ ds * ((x.2.length + 1) * M ^ D)) ≤
        6 ^ ds * (cu + 160) * ((x.2.length + 1) * M ^ D + 1) := by
      have heq : 6 ^ ds * cu * ((x.2.length + 1) * M ^ D) +
          160 * (6 ^ ds * ((x.2.length + 1) * M ^ D)) =
          6 ^ ds * (cu + 160) * ((x.2.length + 1) * M ^ D) := by ring
      rw [heq]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    refine le_trans ?_ hrhs
    have hfin' : (encPair encNat (encList encR) (step^[x.1.2] (x.1.1, x.2))).length ≤
        32 * (6 ^ ds * ((x.2.length + 1) * M ^ D)) :=
      hfin.trans (by simpa only [mul_assoc] using hB_le)
    have hB_le' : B x ≤ 32 * (6 ^ ds * ((x.2.length + 1) * M ^ D)) := by
      simpa only [mul_assoc] using hB_le
    have hprod' : (x.1.2 + 1) * (R x + B x + ((encNat x.1.2).length + 1) ^ 2) ≤
        34 * (6 ^ ds * ((x.2.length + 1) * M ^ D)) := by simpa only [mul_assoc] using hprod
    linarith

/-! ### Named stage definitions and `O*(2^p)` certification for `sqMul` -/

private lemma length_encRow_le_of_bounds {r : List ℕ} {W B : ℕ}
    (hW : r.length ≤ W) (hB : ∀ x ∈ r, (encNat x).length ≤ B) :
    (encList encNat r).length ≤ W * (2 * B + 1) :=
  (length_encList_le encNat r hB).trans (Nat.mul_le_mul_right _ hW)

private abbrev SqIn := (ℕ × ℕ) × (List ℕ × List ℕ)

private def sqL (x : SqIn) : ℕ := x.2.1.length + x.2.2.length + 2 ^ x.1.2

private def sqM (x : SqIn) : ℕ :=
  x.1.2 + (encNat x.1.1).length + listMax (fun n => (encNat n).length) x.2.1 +
    listMax (fun n => (encNat n).length) x.2.2 + 1

private def sqA0 (x : SqIn) : List (List ℕ) :=
  zipTab (rankRow x.1.1 x.1.2) x.1.2 x.2.1 (popcountTable x.1.2)

private def sqB0 (x : SqIn) : List (List ℕ) :=
  zipTab (rankRow x.1.1 x.1.2) x.1.2 x.2.2 (popcountTable x.1.2)

private def sqA1 (x : SqIn) : List (List ℕ) := (passStep (rowAddMod x.1.1))^[x.1.2] (sqA0 x)
private def sqB1 (x : SqIn) : List (List ℕ) := (passStep (rowAddMod x.1.1))^[x.1.2] (sqB0 x)
private def sqC0 (x : SqIn) : List (List ℕ) := zipTab (rowConvMod x.1.1) x.1.2 (sqA1 x) (sqB1 x)
private def sqC1 (x : SqIn) : List (List ℕ) := (passStep (rowSubMod x.1.1))^[x.1.2] (sqC0 x)
private def sqPcRows (x : SqIn) : List (List ℕ) := (popcountTable x.1.2).map fun c => [c]

private lemma sqL_pos (x : SqIn) : 1 ≤ sqL x := by
  have := Nat.one_le_two_pow (n := x.1.2); dsimp only [sqL]; omega

private lemma sqM_pos (x : SqIn) : 0 < sqM x := Nat.succ_pos _

private lemma sqM_le_sq (x : SqIn) : sqM x ≤ sqM x ^ 2 := by
  have := sqM_pos x; nlinarith

private lemma sq_encIn_le (x : SqIn) :
    (encPair (encPair encNat encUnary) (encPair (encList encNat) (encList encNat)) x).length ≤
      24 * (sqL x * sqM x) := by
  have hL1 := sqL_pos x; have hM1 : 1 ≤ sqM x := sqM_pos x
  have hLa : (encList encNat x.2.1).length ≤ 4 * (sqL x * sqM x) :=
    (length_encList_le_listMax encNat x.2.1).trans (by
      have ha : x.2.1.length + 1 ≤ 2 * sqL x := by
        have := Nat.one_le_two_pow (n := x.1.2); dsimp only [sqL]; omega
      have hb : listMax (fun n => (encNat n).length) x.2.1 + 1 ≤ sqM x := by
        dsimp only [sqM]; omega
      calc 2 * ((x.2.1.length + 1) * (listMax (fun n => (encNat n).length) x.2.1 + 1))
          ≤ 2 * ((2 * sqL x) * sqM x) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha hb)
        _ = 4 * (sqL x * sqM x) := by ring)
  have hLb : (encList encNat x.2.2).length ≤ 4 * (sqL x * sqM x) :=
    (length_encList_le_listMax encNat x.2.2).trans (by
      have ha : x.2.2.length + 1 ≤ 2 * sqL x := by
        have := Nat.one_le_two_pow (n := x.1.2); dsimp only [sqL]; omega
      have hb : listMax (fun n => (encNat n).length) x.2.2 + 1 ≤ sqM x := by
        dsimp only [sqM]; omega
      calc 2 * ((x.2.2.length + 1) * (listMax (fun n => (encNat n).length) x.2.2 + 1))
          ≤ 2 * ((2 * sqL x) * sqM x) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha hb)
        _ = 4 * (sqL x * sqM x) := by ring)
  have hLM : 1 ≤ sqL x * sqM x := Nat.mul_le_mul hL1 hM1
  have hM_le : sqM x ≤ sqL x * sqM x := Nat.le_mul_of_pos_left _ hL1
  have hqp : (encNat x.1.1).length + x.1.2 ≤ sqM x := by dsimp only [sqM]; omega
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  linarith

private lemma sqMul_stage_bounds (x : SqIn) :
    (popcountTable x.1.2).length = 2 ^ x.1.2 ∧
    listMax (fun n => (encNat n).length) (popcountTable x.1.2) ≤ sqM x ∧
    (sqA0 x).length ≤ sqL x ∧ (sqB0 x).length ≤ sqL x ∧
    listMax (fun r => (encList encNat r).length) (sqA0 x) ≤ 3 * sqM x ^ 2 ∧
    listMax (fun r => (encList encNat r).length) (sqB0 x) ≤ 3 * sqM x ^ 2 ∧
    (sqA1 x).length ≤ sqL x ∧ (sqB1 x).length ≤ sqL x ∧
    listMax (fun r => (encList encNat r).length) (sqA1 x) ≤ 5 * sqM x ^ 2 ∧
    listMax (fun r => (encList encNat r).length) (sqB1 x) ≤ 5 * sqM x ^ 2 ∧
    (sqC0 x).length ≤ sqL x ∧
    listMax (fun r => (encList encNat r).length) (sqC0 x) ≤ 15 * sqM x ^ 2 ∧
    (sqC1 x).length ≤ sqL x ∧
    listMax (fun r => (encList encNat r).length) (sqC1 x) ≤ 17 * sqM x ^ 2 ∧
    (sqPcRows x).length = 2 ^ x.1.2 ∧
    listMax (fun r => (encList encNat r).length) (sqPcRows x) ≤ 3 * sqM x := by
  have hM1 : 1 ≤ sqM x := sqM_pos x
  have hpM : x.1.2 + 1 ≤ sqM x := by dsimp only [sqM]; omega
  have hqM : (encNat x.1.1).length ≤ sqM x := by dsimp only [sqM]; omega
  have haM : listMax (fun n => (encNat n).length) x.2.1 ≤ sqM x := by dsimp only [sqM]; omega
  have hbM : listMax (fun n => (encNat n).length) x.2.2 ≤ sqM x := by dsimp only [sqM]; omega
  have hpc_len : (popcountTable x.1.2).length = 2 ^ x.1.2 := by
    rw [popcountTable_eq_tabulateLSB, length_tabulateLSB]
  have hpc_mem : ∀ c ∈ popcountTable x.1.2, c ≤ x.1.2 := by
    intro c hc
    have h1 : ∀ k : ℕ, ∀ y ∈ popcountStep^[k] [0], y ≤ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro y hy
        rw [Function.iterate_succ_apply', popcountStep_eq_append] at hy
        rcases List.mem_append.mp hy with h | h
        · exact (ih y h).trans (Nat.le_succ _)
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h; exact Nat.succ_le_succ (ih z hz)
    exact h1 x.1.2 c hc
  have hpc_max : listMax (fun n => (encNat n).length) (popcountTable x.1.2) ≤ sqM x :=
    listMax_le fun c hc => (length_encNat_le_self c).trans ((hpc_mem c hc).trans (by omega))
  have hrank : ∀ (xs : List ℕ), listMax (fun n => (encNat n).length) xs ≤ sqM x →
      (zipTab (rankRow x.1.1 x.1.2) x.1.2 xs (popcountTable x.1.2)).length ≤ xs.length + 2 ^ x.1.2 ∧
      (∀ r ∈ zipTab (rankRow x.1.1 x.1.2) x.1.2 xs (popcountTable x.1.2),
        r.length = x.1.2 + 1 ∧ ∀ y ∈ r, (encNat y).length ≤ sqM x) := by
    intro xs hxs
    refine ⟨by rw [length_zipTab, hpc_len]; omega, fun r hr => ?_⟩
    obtain ⟨u, hu, v, _, rfl⟩ := mem_zipTab_imp hr
    refine ⟨by simp [rankRow_eq_map], fun y hy => ?_⟩
    rw [rankRow_eq_map] at hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    split_ifs
    · refine (length_encNat_mod_le u x.1.1).trans ?_
      rcases List.mem_append.mp hu with h | h
      · exact (le_listMax (f := fun n => (encNat n).length) h).trans hxs
      · exact (le_listMax (f := fun n => (encNat n).length) h).trans hpc_max
    · simp [encNat_apply]
  obtain ⟨hA0_l, hA0_r⟩ := hrank x.2.1 haM
  obtain ⟨hB0_l, hB0_r⟩ := hrank x.2.2 hbM
  have hA0_L : (sqA0 x).length ≤ sqL x := by dsimp only [sqA0, sqL] at *; omega
  have hB0_L : (sqB0 x).length ≤ sqL x := by dsimp only [sqB0, sqL] at *; omega
  have hA0_m : listMax (fun r => (encList encNat r).length) (sqA0 x) ≤ 3 * sqM x ^ 2 :=
    listMax_le fun r hr =>
      (length_encRow_le_of_bounds (hA0_r r hr).1.le (hA0_r r hr).2).trans (by nlinarith)
  have hB0_m : listMax (fun r => (encList encNat r).length) (sqB0 x) ≤ 3 * sqM x ^ 2 :=
    listMax_le fun r hr =>
      (length_encRow_le_of_bounds (hB0_r r hr).1.le (hB0_r r hr).2).trans (by nlinarith)
  have hzeta : ∀ (A₀ : List (List ℕ)),
      (∀ r ∈ A₀, r.length = x.1.2 + 1 ∧ ∀ y ∈ r, (encNat y).length ≤ sqM x) →
      ∀ k ≤ x.1.2, ((passStep (rowAddMod x.1.1))^[k] A₀).length ≤ A₀.length ∧
        (∀ r ∈ (passStep (rowAddMod x.1.1))^[k] A₀,
          r.length ≤ x.1.2 + 1 ∧ ∀ y ∈ r, (encNat y).length ≤ sqM x + k) := by
    intro A₀ hA₀ k hk
    induction k with
    | zero => exact ⟨le_rfl, fun r hr => ⟨(hA₀ r hr).1.le, (hA₀ r hr).2⟩⟩
    | succ k ih =>
      obtain ⟨hl, hr⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨(length_passStep_le _ _).trans hl, fun r hr' => ?_⟩
      rcases mem_passStep_imp hr' with h | ⟨r₁, hr₁, r₂, hr₂, rfl⟩
      · exact ⟨(hr r h).1, fun y hy => ((hr r h).2 y hy).trans (Nat.le_succ _)⟩
      · refine ⟨by rw [rowAddMod_eq_zipWith, List.length_zipWith]
                   exact (min_le_left _ _).trans (hr r₁ hr₁).1,
          fun y hy => ?_⟩
        rw [rowAddMod_eq_zipWith, list_zipWith_eq_map_zip] at hy
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hy
        have hu := (hr r₁ hr₁).2 u (List.of_mem_zip huv).1
        have hv := (hr r₂ hr₂).2 v (List.of_mem_zip huv).2
        have := (length_encNat_mod_le (u + v) x.1.1).trans (length_encNat_add_le u v)
        dsimp only; omega
  obtain ⟨hA1_l, hA1_r⟩ := hzeta (sqA0 x) hA0_r x.1.2 le_rfl
  obtain ⟨hB1_l, hB1_r⟩ := hzeta (sqB0 x) hB0_r x.1.2 le_rfl
  have hA1_m : listMax (fun r => (encList encNat r).length) (sqA1 x) ≤ 5 * sqM x ^ 2 :=
    listMax_le fun r hr =>
      (length_encRow_le_of_bounds (B := 2 * sqM x) (hA1_r r hr).1
        (fun y hy => ((hA1_r r hr).2 y hy).trans (by omega))).trans (by nlinarith)
  have hB1_m : listMax (fun r => (encList encNat r).length) (sqB1 x) ≤ 5 * sqM x ^ 2 :=
    listMax_le fun r hr =>
      (length_encRow_le_of_bounds (B := 2 * sqM x) (hB1_r r hr).1
        (fun y hy => ((hB1_r r hr).2 y hy).trans (by omega))).trans (by nlinarith)
  have hC0_l : (sqC0 x).length ≤ sqL x := by
    rw [sqC0, length_zipTab]
    have h1 : (sqA1 x).length ≤ sqL x := hA1_l.trans hA0_L
    have h2 : (sqB1 x).length ≤ sqL x := hB1_l.trans hB0_L
    omega
  have hC0_r : ∀ r ∈ sqC0 x, r.length ≤ x.1.2 + 1 ∧ ∀ y ∈ r, (encNat y).length ≤ 6 * sqM x := by
    intro r hr
    obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := mem_zipTab_imp hr
    have hr₁_b : r₁.length ≤ x.1.2 + 1 ∧ ∀ y ∈ r₁, (encNat y).length ≤ 2 * sqM x := by
      rcases List.mem_append.mp hr₁ with h | h
      · exact ⟨(hA1_r r₁ h).1, fun y hy => ((hA1_r r₁ h).2 y hy).trans (by omega)⟩
      · exact ⟨(hB1_r r₁ h).1, fun y hy => ((hB1_r r₁ h).2 y hy).trans (by omega)⟩
    have hr₂_b : r₂.length ≤ x.1.2 + 1 ∧ ∀ y ∈ r₂, (encNat y).length ≤ 2 * sqM x := by
      rcases List.mem_append.mp hr₂ with h | h
      · exact ⟨(hA1_r r₂ h).1, fun y hy => ((hA1_r r₂ h).2 y hy).trans (by omega)⟩
      · exact ⟨(hB1_r r₂ h).1, fun y hy => ((hB1_r r₂ h).2 y hy).trans (by omega)⟩
    refine ⟨by simpa [rowConvMod_eq_map] using hr₁_b.1, fun y hy => ?_⟩
    rw [rowConvMod_eq_map] at hy
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hy
    have hidx_lt : idx < r₁.length := List.mem_range.mp hidx
    refine (length_encNat_mod_le _ x.1.1).trans ?_
    have hsum := length_encNat_sum_le
      ((List.range (idx + 1)).map fun j => r₁.getD j 0 * r₂.getD (idx - j) 0) (B := 4 * sqM x)
      (fun t ht => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
        have h1 : (encNat (r₁.getD j 0)).length ≤ 2 * sqM x := by
          rw [List.getD_eq_getElem?_getD]
          cases hg : r₁[j]? with
          | none => simp [encNat_apply]
          | some v => exact hr₁_b.2 v (List.mem_of_getElem? hg)
        have h2 : (encNat (r₂.getD (idx - j) 0)).length ≤ 2 * sqM x := by
          rw [List.getD_eq_getElem?_getD]
          cases hg : r₂[idx - j]? with
          | none => simp [encNat_apply]
          | some v => exact hr₂_b.2 v (List.mem_of_getElem? hg)
        exact (length_encNat_mul_le _ _).trans (by omega))
    simp only [List.length_map, List.length_range] at hsum; omega
  have hC0_m : listMax (fun r => (encList encNat r).length) (sqC0 x) ≤ 15 * sqM x ^ 2 :=
    listMax_le fun r hr =>
      (length_encRow_le_of_bounds (hC0_r r hr).1 (hC0_r r hr).2).trans (by nlinarith)
  have hmob : ∀ k ≤ x.1.2, ((passStep (rowSubMod x.1.1))^[k] (sqC0 x)).length ≤ sqL x ∧
      (∀ r ∈ (passStep (rowSubMod x.1.1))^[k] (sqC0 x),
        r.length ≤ x.1.2 + 1 ∧ ∀ y ∈ r, (encNat y).length ≤ 6 * sqM x + k) := by
    intro k hk
    induction k with
    | zero => exact ⟨hC0_l, fun r hr => ⟨(hC0_r r hr).1, (hC0_r r hr).2⟩⟩
    | succ k ih =>
      obtain ⟨hl, hr⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨(length_passStep_le _ _).trans hl, fun r hr' => ?_⟩
      rcases mem_passStep_imp hr' with h | ⟨r₁, hr₁, r₂, hr₂, rfl⟩
      · exact ⟨(hr r h).1, fun y hy => ((hr r h).2 y hy).trans (Nat.le_succ _)⟩
      · refine ⟨by rw [rowSubMod_eq_zipWith, List.length_zipWith]
                   exact (min_le_left _ _).trans (hr r₁ hr₁).1,
          fun y hy => ?_⟩
        rw [rowSubMod_eq_zipWith, list_zipWith_eq_map_zip] at hy
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hy
        have hv := (hr r₂ hr₂).2 v (List.of_mem_zip huv).2
        have h1 : (encNat ((v + x.1.1 - u % x.1.1) % x.1.1)).length ≤
            (encNat (v + x.1.1)).length :=
          (length_encNat_mod_le _ _).trans (length_encNat_mono (Nat.sub_le _ _))
        have h2 := h1.trans (length_encNat_add_le v x.1.1)
        dsimp only; omega
  obtain ⟨hC1_l, hC1_r⟩ := hmob x.1.2 le_rfl
  have hC1_m : listMax (fun r => (encList encNat r).length) (sqC1 x) ≤ 17 * sqM x ^ 2 :=
    listMax_le fun r hr =>
      (length_encRow_le_of_bounds (B := 7 * sqM x) (hC1_r r hr).1
        (fun y hy => ((hC1_r r hr).2 y hy).trans (by omega))).trans (by nlinarith)
  have hpcR_m : listMax (fun r => (encList encNat r).length) (sqPcRows x) ≤ 3 * sqM x :=
    listMax_le fun r hr => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      have hcb : (encNat c).length ≤ sqM x :=
        (le_listMax (f := fun n => (encNat n).length) hc).trans hpc_max
      have hlen := length_encList_le encNat [c] (b := sqM x) (by simpa using hcb)
      simp only [List.length_singleton] at hlen; omega
  exact ⟨hpc_len, hpc_max, hA0_L, hB0_L, hA0_m, hB0_m,
    hA1_l.trans hA0_L, hB1_l.trans hB0_L, hA1_m, hB1_m,
    hC0_l, hC0_m, hC1_l, hC1_m, by simp [sqPcRows, hpc_len], hpcR_m⟩

private lemma sq_pow_le {x : SqIn} {c e D : ℕ} (he : 2 * e ≤ D) :
    (c * sqM x ^ 2) ^ e ≤ c ^ e * sqM x ^ D := by
  rw [Nat.mul_pow, ← Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (sqM_pos x) he)

private lemma sq_lin_pow_le {x : SqIn} {c e D : ℕ} (he : e ≤ D) :
    (c * sqM x) ^ e ≤ c ^ e * sqM x ^ D := by
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (sqM_pos x) he)

private lemma sq_stage_weaken {α : Type} {encOut : α ↪ List Bool}
    {f : SqIn → α} {T S : SqIn → ℕ}
    (hf : ComputableInO f
      (encPair (encPair encNat encUnary) (encPair (encList encNat) (encList encNat)))
      encOut T S)
    (d C : ℕ) (hT : ∀ x, T x ≤ C * (sqL x * sqM x ^ d))
    (hS : ∀ x, S x ≤ C * (sqL x * sqM x ^ d)) :
    ComputableInO f
      (encPair (encPair encNat encUnary) (encPair (encList encNat) (encList encNat)))
      encOut (fun x => sqL x * sqM x ^ d) (fun x => sqL x * sqM x ^ d) :=
  hf.mono C (fun x => (hT x).trans (Nat.mul_le_mul_left C (Nat.le_succ _)))
    (fun x => (hS x).trans (Nat.mul_le_mul_left C (Nat.le_succ _)))

/-- **`sqMul` runs in `O((|a| + |b| + 2^p) · (p + |encNat q| + listMax a + listMax b + 1)^d)`
time and space** on a multi-tape Turing machine with zero `4^p` blowup. -/
theorem computableInO_sqMul :
    ∃ d, ComputableInO (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) => sqMul x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encNat encUnary) (encPair (encList encNat) (encList encNat)))
      (encList encNat)
      (fun x => (x.2.1.length + x.2.2.length + 2 ^ x.1.2) *
        (x.1.2 + (encNat x.1.1).length + listMax (fun n => (encNat n).length) x.2.1 +
          listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d)
      (fun x => (x.2.1.length + x.2.2.length + 2 ^ x.1.2) *
        (x.1.2 + (encNat x.1.1).length + listMax (fun n => (encNat n).length) x.2.1 +
          listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d) := by
  let encIn := encPair (encPair encNat encUnary) (encPair (encList encNat) (encList encNat))
  let encR := encList encNat
  obtain ⟨dpc, hpc⟩ := computableInO_popcountTable
  obtain ⟨drk, hrk⟩ := computableInO_zipTab (encPair encNat encUnary) encNat encR polyTime_rankRow
  obtain ⟨dz, hz⟩ := computableInO_iterate_rowPass rowAddMod polyTime_rowAddMod
    (fun _ r₁ r₂ => by
      rw [rowAddMod_eq_zipWith, List.length_zipWith]
      exact (min_le_left r₁.length r₂.length).trans (le_max_left _ _))
    (fun q r₁ r₂ x hx => by
      rw [rowAddMod_eq_zipWith, list_zipWith_eq_map_zip] at hx
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hx
      dsimp only
      have ha := le_listMax (f := fun n => (encNat n).length) (List.of_mem_zip hab).1
      have hb := le_listMax (f := fun n => (encNat n).length) (List.of_mem_zip hab).2
      have h1 := (length_encNat_mod_le (a + b) q).trans (length_encNat_add_le a b)
      omega)
  obtain ⟨dc, hc⟩ := computableInO_zipTab encNat encR encR polyTime_rowConvMod
  obtain ⟨dm, hm⟩ := computableInO_iterate_rowPass rowSubMod polyTime_rowSubMod
    (fun _ r₁ r₂ => by
      rw [rowSubMod_eq_zipWith, List.length_zipWith]
      exact (min_le_left r₁.length r₂.length).trans (le_max_left _ _))
    (fun q r₁ r₂ x hx => by
      rw [rowSubMod_eq_zipWith, list_zipWith_eq_map_zip] at hx
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hx
      dsimp only
      have hb := le_listMax (f := fun n => (encNat n).length) (List.of_mem_zip hab).2
      have h1 : (encNat ((b + q - a % q) % q)).length ≤ (encNat (b + q)).length :=
        (length_encNat_mod_le _ _).trans (length_encNat_mono (Nat.sub_le _ _))
      have h2 := h1.trans (length_encNat_add_le b q)
      omega)
  obtain ⟨de, he⟩ := computableInO_zipTab encNat encR encNat polyTime_rankExtract
  have hsing_poly :
      ComputableInPolyTime (fun p : Unit × ℕ => [p.2]) (encPair encUnit encNat) encR :=
    (snd encUnit encNat).cons' (const (encOut := encR) [])
  obtain ⟨dsg, hsg⟩ := computableInO_mapList encUnit encNat encR hsing_poly
  let dmax := max (max dpc drk) (max (max dz dc) (max dm (max de dsg)))
  let D := 2 * dmax + 2
  have hLM_le : ∀ x : SqIn, sqL x * sqM x ≤ sqL x * sqM x ^ D := fun x =>
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have h1D : ∀ x : SqIn, 1 ≤ sqL x * sqM x ^ D := fun x =>
    Nat.mul_le_mul (sqL_pos x) (Nat.one_le_pow D _ (sqM_pos x))
  have hqp_len : ∀ x : SqIn, (encPair encNat encUnary x.1).length ≤ 4 * (sqL x * sqM x ^ D) := by
    intro x
    have h1 : (encPair encNat encUnary x.1).length ≤ 2 * sqM x + 2 := by
      rw [length_encPair, encUnary_apply, List.length_replicate]; dsimp only [sqM]; omega
    have hM := (Nat.le_mul_of_pos_left (sqM x) (sqL_pos x)).trans (hLM_le x)
    have := h1D x; omega
  have hab_len : ∀ x : SqIn,
      (encPair (encList encNat) (encList encNat) x.2).length ≤ 24 * (sqL x * sqM x ^ D) := fun x =>
    ((length_le_encPair_right (encPair encNat encUnary) _ x).trans (sq_encIn_le x)).trans
      (Nat.mul_le_mul_left 24 (hLM_le x))
  -- Base projections
  have hqp : ComputableInO (fun x : SqIn => x.1) encIn (encPair encNat encUnary)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) :=
    sq_stage_weaken (ComputableInO.fst (encPair encNat encUnary) _) D 24
      (fun x => (sq_encIn_le x).trans (Nat.mul_le_mul_left 24 (hLM_le x)))
      (fun x => (sq_encIn_le x).trans (Nat.mul_le_mul_left 24 (hLM_le x)))
  have hq : ComputableInO (fun x : SqIn => x.1.1) encIn encNat
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) :=
    sq_stage_weaken ((ComputableInO.fst encNat encUnary).comp hqp) D 5
      (fun x => by have := hqp_len x; omega) (fun x => by have := hqp_len x; omega)
  have hp : ComputableInO (fun x : SqIn => x.1.2) encIn encUnary
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) :=
    sq_stage_weaken ((ComputableInO.snd encNat encUnary).comp hqp) D 5
      (fun x => by have := hqp_len x; omega) (fun x => by have := hqp_len x; omega)
  have hab : ComputableInO (fun x : SqIn => x.2) encIn (encPair (encList encNat) (encList encNat))
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) :=
    sq_stage_weaken (ComputableInO.snd (encPair encNat encUnary) _) D 24
      (fun x => (sq_encIn_le x).trans (Nat.mul_le_mul_left 24 (hLM_le x)))
      (fun x => (sq_encIn_le x).trans (Nat.mul_le_mul_left 24 (hLM_le x)))
  have ha : ComputableInO (fun x : SqIn => x.2.1) encIn (encList encNat)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) :=
    sq_stage_weaken ((ComputableInO.fst (encList encNat) (encList encNat)).comp hab) D 25
      (fun x => by have := hab_len x; omega) (fun x => by have := hab_len x; omega)
  have hb : ComputableInO (fun x : SqIn => x.2.2) encIn (encList encNat)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) :=
    sq_stage_weaken ((ComputableInO.snd (encList encNat) (encList encNat)).comp hab) D 25
      (fun x => by have := hab_len x; omega) (fun x => by have := hab_len x; omega)
  -- Stage 1: `popcountTable`
  have hpc_in : ComputableInO (fun x : SqIn => popcountTable x.1.2) encIn (encList encNat)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) := by
    have hbd : ∀ x : SqIn, 2 ^ x.1.2 * (x.1.2 + 1) ^ dpc ≤ sqL x * sqM x ^ D := fun x =>
      Nat.mul_le_mul (by dsimp only [sqL]; omega)
        ((Nat.pow_le_pow_left (by dsimp only [sqM]; omega) dpc).trans
          (Nat.pow_le_pow_right (sqM_pos x) (by omega)))
    exact sq_stage_weaken (hpc.comp hp) D 2 (fun x => by have := hbd x; omega)
      (fun x => by have := hbd x; omega)
  -- Stage 2: `sqA0`, `sqB0`
  have hA0 : ComputableInO sqA0 encIn (encList encR)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) := by
    have hbd : ∀ x : SqIn, (x.2.1.length + (popcountTable x.1.2).length + 1) *
        (x.1.2 + (encPair encNat encUnary x.1).length +
          listMax (fun n => (encNat n).length) x.2.1 +
          listMax (fun n => (encNat n).length) (popcountTable x.1.2) + 1) ^ drk ≤
        2 * 8 ^ drk * (sqL x * sqM x ^ D) := fun x => by
      obtain ⟨hpc_l, hpc_m, _⟩ := sqMul_stage_bounds x
      have hqp_l : (encPair encNat encUnary x.1).length ≤ 2 * sqM x + 2 := by
        rw [length_encPair, encUnary_apply, List.length_replicate]; dsimp only [sqM]; omega
      have hbase : x.1.2 + (encPair encNat encUnary x.1).length +
          listMax (fun n => (encNat n).length) x.2.1 +
          listMax (fun n => (encNat n).length) (popcountTable x.1.2) + 1 ≤ 8 * sqM x := by
        dsimp only [sqM] at *; omega
      have hl : x.2.1.length + (popcountTable x.1.2).length + 1 ≤ 2 * sqL x := by
        have := sqL_pos x; dsimp only [sqL] at *; omega
      calc _ ≤ (2 * sqL x) * (8 ^ drk * sqM x ^ D) :=
            Nat.mul_le_mul hl ((Nat.pow_le_pow_left hbase drk).trans (sq_lin_pow_le (by omega)))
        _ = 2 * 8 ^ drk * (sqL x * sqM x ^ D) := by ring
    exact sq_stage_weaken (hrk.comp ((hqp.prod hp).prod (ha.prod hpc_in))) D (2 * 8 ^ drk + 4)
      (fun x => by have h := hbd x; dsimp only; linarith)
      (fun x => by have h := hbd x; dsimp only; linarith)
  have hB0 : ComputableInO sqB0 encIn (encList encR)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) := by
    have hbd : ∀ x : SqIn, (x.2.2.length + (popcountTable x.1.2).length + 1) *
        (x.1.2 + (encPair encNat encUnary x.1).length +
          listMax (fun n => (encNat n).length) x.2.2 +
          listMax (fun n => (encNat n).length) (popcountTable x.1.2) + 1) ^ drk ≤
        2 * 8 ^ drk * (sqL x * sqM x ^ D) := fun x => by
      obtain ⟨hpc_l, hpc_m, _⟩ := sqMul_stage_bounds x
      have hqp_l : (encPair encNat encUnary x.1).length ≤ 2 * sqM x + 2 := by
        rw [length_encPair, encUnary_apply, List.length_replicate]; dsimp only [sqM]; omega
      have hbase : x.1.2 + (encPair encNat encUnary x.1).length +
          listMax (fun n => (encNat n).length) x.2.2 +
          listMax (fun n => (encNat n).length) (popcountTable x.1.2) + 1 ≤ 8 * sqM x := by
        dsimp only [sqM] at *; omega
      have hl : x.2.2.length + (popcountTable x.1.2).length + 1 ≤ 2 * sqL x := by
        have := sqL_pos x; dsimp only [sqL] at *; omega
      calc _ ≤ (2 * sqL x) * (8 ^ drk * sqM x ^ D) :=
            Nat.mul_le_mul hl ((Nat.pow_le_pow_left hbase drk).trans (sq_lin_pow_le (by omega)))
        _ = 2 * 8 ^ drk * (sqL x * sqM x ^ D) := by ring
    exact sq_stage_weaken (hrk.comp ((hqp.prod hp).prod (hb.prod hpc_in))) D (2 * 8 ^ drk + 4)
      (fun x => by have h := hbd x; dsimp only; linarith)
      (fun x => by have h := hbd x; dsimp only; linarith)
  -- Stage 3: `sqA1`, `sqB1`
  have hA1 : ComputableInO sqA1 encIn (encList encR)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) := by
    have hbd : ∀ x : SqIn, ((sqA0 x).length + 1) * (rowPassM (x.1, sqA0 x)) ^ dz ≤
        2 * 5 ^ dz * (sqL x * sqM x ^ D) := fun x => by
      obtain ⟨_, _, hA0_l, _, hA0_m, _⟩ := sqMul_stage_bounds x
      have hMsq := sqM_le_sq x
      have hbase : rowPassM (x.1, sqA0 x) ≤ 5 * sqM x ^ 2 := by
        dsimp only [rowPassM, sqM] at *; omega
      have hl : (sqA0 x).length + 1 ≤ 2 * sqL x := by have := sqL_pos x; omega
      calc _ ≤ (2 * sqL x) * (5 ^ dz * sqM x ^ D) :=
            Nat.mul_le_mul hl ((Nat.pow_le_pow_left hbase dz).trans (sq_pow_le (by omega)))
        _ = 2 * 5 ^ dz * (sqL x * sqM x ^ D) := by ring
    exact sq_stage_weaken (hz.comp (hqp.prod hA0)) D (2 * 5 ^ dz + 2)
      (fun x => by have h := hbd x; dsimp only; linarith)
      (fun x => by have h := hbd x; dsimp only; linarith)
  have hB1 : ComputableInO sqB1 encIn (encList encR)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) := by
    have hbd : ∀ x : SqIn, ((sqB0 x).length + 1) * (rowPassM (x.1, sqB0 x)) ^ dz ≤
        2 * 5 ^ dz * (sqL x * sqM x ^ D) := fun x => by
      obtain ⟨_, _, _, hB0_l, _, hB0_m, _⟩ := sqMul_stage_bounds x
      have hMsq := sqM_le_sq x
      have hbase : rowPassM (x.1, sqB0 x) ≤ 5 * sqM x ^ 2 := by
        dsimp only [rowPassM, sqM] at *; omega
      have hl : (sqB0 x).length + 1 ≤ 2 * sqL x := by have := sqL_pos x; omega
      calc _ ≤ (2 * sqL x) * (5 ^ dz * sqM x ^ D) :=
            Nat.mul_le_mul hl ((Nat.pow_le_pow_left hbase dz).trans (sq_pow_le (by omega)))
        _ = 2 * 5 ^ dz * (sqL x * sqM x ^ D) := by ring
    exact sq_stage_weaken (hz.comp (hqp.prod hB0)) D (2 * 5 ^ dz + 2)
      (fun x => by have h := hbd x; dsimp only; linarith)
      (fun x => by have h := hbd x; dsimp only; linarith)
  -- Stage 4: `sqC0`
  have hC0 : ComputableInO sqC0 encIn (encList encR)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) := by
    have hbd : ∀ x : SqIn, ((sqA1 x).length + (sqB1 x).length + 1) *
        (x.1.2 + (encNat x.1.1).length + listMax (fun r => (encR r).length) (sqA1 x) +
          listMax (fun r => (encR r).length) (sqB1 x) + 1) ^ dc ≤
        3 * 12 ^ dc * (sqL x * sqM x ^ D) := fun x => by
      obtain ⟨_, _, _, _, _, _, hA1_l, hB1_l, hA1_m, hB1_m, _⟩ := sqMul_stage_bounds x
      have hMsq := sqM_le_sq x
      have hbase : x.1.2 + (encNat x.1.1).length + listMax (fun r => (encR r).length) (sqA1 x) +
          listMax (fun r => (encR r).length) (sqB1 x) + 1 ≤ 12 * sqM x ^ 2 := by
        dsimp only [encR, sqM] at *; omega
      have hl : (sqA1 x).length + (sqB1 x).length + 1 ≤ 3 * sqL x := by
        have := sqL_pos x; omega
      calc _ ≤ (3 * sqL x) * (12 ^ dc * sqM x ^ D) :=
            Nat.mul_le_mul hl ((Nat.pow_le_pow_left hbase dc).trans (sq_pow_le (by omega)))
        _ = 3 * 12 ^ dc * (sqL x * sqM x ^ D) := by ring
    exact sq_stage_weaken (hc.comp ((hq.prod hp).prod (hA1.prod hB1))) D (3 * 12 ^ dc + 4)
      (fun x => by have h := hbd x; dsimp only; linarith)
      (fun x => by have h := hbd x; dsimp only; linarith)
  -- Stage 5: `sqC1`
  have hC1 : ComputableInO sqC1 encIn (encList encR)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) := by
    have hbd : ∀ x : SqIn, ((sqC0 x).length + 1) * (rowPassM (x.1, sqC0 x)) ^ dm ≤
        2 * 17 ^ dm * (sqL x * sqM x ^ D) := fun x => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hC0_l, hC0_m, _⟩ := sqMul_stage_bounds x
      have hMsq := sqM_le_sq x
      have hbase : rowPassM (x.1, sqC0 x) ≤ 17 * sqM x ^ 2 := by
        dsimp only [rowPassM, sqM] at *; omega
      have hl : (sqC0 x).length + 1 ≤ 2 * sqL x := by have := sqL_pos x; omega
      calc _ ≤ (2 * sqL x) * (17 ^ dm * sqM x ^ D) :=
            Nat.mul_le_mul hl ((Nat.pow_le_pow_left hbase dm).trans (sq_pow_le (by omega)))
        _ = 2 * 17 ^ dm * (sqL x * sqM x ^ D) := by ring
    exact sq_stage_weaken (hm.comp (hqp.prod hC0)) D (2 * 17 ^ dm + 2)
      (fun x => by have h := hbd x; dsimp only; linarith)
      (fun x => by have h := hbd x; dsimp only; linarith)
  -- Stage 6: `sqPcRows`
  have hpcRows : ComputableInO sqPcRows encIn (encList encR)
      (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) := by
    have hbd : ∀ x : SqIn, ((popcountTable x.1.2).length + 1) *
        ((encUnit ()).length + listMax (fun n => (encNat n).length) (popcountTable x.1.2) + 1) ^
          dsg ≤ 2 * 2 ^ dsg * (sqL x * sqM x ^ D) := fun x => by
      obtain ⟨hpc_l, hpc_m, _⟩ := sqMul_stage_bounds x
      have hbase : (encUnit ()).length +
          listMax (fun n => (encNat n).length) (popcountTable x.1.2) + 1 ≤ 2 * sqM x := by
        simp only [encUnit_apply, List.length_nil]; dsimp only [sqM] at *; omega
      have hl : (popcountTable x.1.2).length + 1 ≤ 2 * sqL x := by
        have := sqL_pos x; dsimp only [sqL] at *; omega
      calc _ ≤ (2 * sqL x) * (2 ^ dsg * sqM x ^ D) :=
            Nat.mul_le_mul hl ((Nat.pow_le_pow_left hbase dsg).trans (sq_lin_pow_le (by omega)))
        _ = 2 * 2 ^ dsg * (sqL x * sqM x ^ D) := by ring
    exact sq_stage_weaken
      (hsg.comp ((ComputableInO.const (encIn := encIn) (encMid := encUnit) ()).prod hpc_in))
      D (2 * 2 ^ dsg + 26)
      (fun x => by
        have h := hbd x; have hin := (sq_encIn_le x).trans (Nat.mul_le_mul_left 24 (hLM_le x))
        dsimp only [encIn] at *; linarith)
      (fun x => by
        have h := hbd x; have hin := (sq_encIn_le x).trans (Nat.mul_le_mul_left 24 (hLM_le x))
        dsimp only [encIn] at *; linarith)
  -- Stage 7: diagonal extraction `sqMul`
  have hfull : ComputableInO (fun x : SqIn => sqMul x.1.1 x.1.2 x.2.1 x.2.2)
      encIn (encList encNat) (fun x => sqL x * sqM x ^ D) (fun x => sqL x * sqM x ^ D) := by
    have hbd : ∀ x : SqIn, ((sqC1 x).length + (sqPcRows x).length + 1) *
        (x.1.2 + (encNat x.1.1).length + listMax (fun r => (encR r).length) (sqC1 x) +
          listMax (fun r => (encR r).length) (sqPcRows x) + 1) ^ de ≤
        3 * 22 ^ de * (sqL x * sqM x ^ D) := fun x => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hC1_l, hC1_m, hpcR_l, hpcR_m⟩ :=
        sqMul_stage_bounds x
      have hMsq := sqM_le_sq x
      have hbase : x.1.2 + (encNat x.1.1).length + listMax (fun r => (encR r).length) (sqC1 x) +
          listMax (fun r => (encR r).length) (sqPcRows x) + 1 ≤ 22 * sqM x ^ 2 := by
        dsimp only [encR, sqM] at *; omega
      have hl : (sqC1 x).length + (sqPcRows x).length + 1 ≤ 3 * sqL x := by
        have := sqL_pos x; dsimp only [sqL] at *; omega
      calc _ ≤ (3 * sqL x) * (22 ^ de * sqM x ^ D) :=
            Nat.mul_le_mul hl ((Nat.pow_le_pow_left hbase de).trans (sq_pow_le (by omega)))
        _ = 3 * 22 ^ de * (sqL x * sqM x ^ D) := by ring
    exact sq_stage_weaken (he.comp ((hq.prod hp).prod (hC1.prod hpcRows))) D (3 * 22 ^ de + 4)
      (fun x => by have h := hbd x; dsimp only; linarith)
      (fun x => by have h := hbd x; dsimp only; linarith)
  exact ⟨D, hfull⟩

/-- **Proposition 2.3 (`prop:convolution`, `main.tex:507-510`, Fast Subset Convolution)**:
addition and multiplication over the squarefree ring `SquarefreeRing (Fin p) (ZMod q)` on `p`
variables (represented via LSB-indexed `2^p` tables `toTable q p ∘ squarefreeRingEquiv _ _`) are
computable on multi-tape Turing machines in `O(2^p · (p + |encNat q| + 1)^d)` time and space. -/
theorem prop_convolution :
    ∃ (d : ℕ) (addTable mulTable : (ℕ × ℕ) × (List ℕ × List ℕ) → List ℕ),
      ComputableInO addTable
        (encPair (encPair encNat encUnary) (encPair (encList encNat) (encList encNat)))
        (encList encNat)
        (fun x => (x.2.1.length + x.2.2.length + 2 ^ x.1.2) *
          (x.1.2 + (encNat x.1.1).length + listMax (fun n => (encNat n).length) x.2.1 +
            listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d)
        (fun x => (x.2.1.length + x.2.2.length + 2 ^ x.1.2) *
          (x.1.2 + (encNat x.1.1).length + listMax (fun n => (encNat n).length) x.2.1 +
            listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d) ∧
      ComputableInO mulTable
        (encPair (encPair encNat encUnary) (encPair (encList encNat) (encList encNat)))
        (encList encNat)
        (fun x => (x.2.1.length + x.2.2.length + 2 ^ x.1.2) *
          (x.1.2 + (encNat x.1.1).length + listMax (fun n => (encNat n).length) x.2.1 +
            listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d)
        (fun x => (x.2.1.length + x.2.2.length + 2 ^ x.1.2) *
          (x.1.2 + (encNat x.1.1).length + listMax (fun n => (encNat n).length) x.2.1 +
            listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d) ∧
      ∀ (q p : ℕ) [NeZero q] (α β : SquarefreeRing (Fin p) (ZMod q)),
        let a := toTable q p (squarefreeRingEquiv (Fin p) (ZMod q) α)
        let b := toTable q p (squarefreeRingEquiv (Fin p) (ZMod q) β)
        addTable ((q, p), (a, b)) = toTable q p (squarefreeRingEquiv (Fin p) (ZMod q) (α + β)) ∧
        mulTable ((q, p), (a, b)) = toTable q p (squarefreeRingEquiv (Fin p) (ZMod q) (α * β)) ∧
        (a.length + b.length + 2 ^ p) *
            (p + (encNat q).length + listMax (fun n => (encNat n).length) a +
              listMax (fun n => (encNat n).length) b + 1) ^ d ≤
          3 * 2 ^ p * (p + 3 * (encNat q).length + 1) ^ d := by
  obtain ⟨da, ha⟩ := computableInO_sqAdd
  obtain ⟨dm, hm⟩ := computableInO_sqMul
  let d := max da dm
  refine ⟨d, fun x => sqAdd x.1.1 x.1.2 x.2.1 x.2.2, fun x => sqMul x.1.1 x.1.2 x.2.1 x.2.2,
    ha.mono 1 (fun x => ?_) (fun x => ?_),
    hm.mono 1 (fun x => ?_) (fun x => ?_), fun q p _ α β => ?_⟩
  · have h1 : x.2.1.length + x.2.2.length + 1 ≤ x.2.1.length + x.2.2.length + 2 ^ x.1.2 := by
      have := Nat.one_le_two_pow (n := x.1.2); omega
    have h2 : (sqM x) ^ da ≤ (sqM x) ^ d := Nat.pow_le_pow_right (sqM_pos x) (le_max_left da dm)
    exact (Nat.mul_le_mul h1 h2).trans (by simp [sqM])
  · have h1 : x.2.1.length + x.2.2.length + 1 ≤ x.2.1.length + x.2.2.length + 2 ^ x.1.2 := by
      have := Nat.one_le_two_pow (n := x.1.2); omega
    have h2 : (sqM x) ^ da ≤ (sqM x) ^ d := Nat.pow_le_pow_right (sqM_pos x) (le_max_left da dm)
    exact (Nat.mul_le_mul h1 h2).trans (by simp [sqM])
  · have h2 : (sqM x) ^ dm ≤ (sqM x) ^ d := Nat.pow_le_pow_right (sqM_pos x) (le_max_right da dm)
    exact (Nat.mul_le_mul_left _ h2).trans (by simp [sqM])
  · have h2 : (sqM x) ^ dm ≤ (sqM x) ^ d := Nat.pow_le_pow_right (sqM_pos x) (le_max_right da dm)
    exact (Nat.mul_le_mul_left _ h2).trans (by simp [sqM])
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add, sqAdd_eq_toTable]
    · rw [map_mul, sqMul_eq_toTable]
    · have hlen_t : ∀ u : SubsetConvRing (Fin p) (ZMod q), (toTable q p u).length = 2 ^ p :=
        fun _ => length_tabulateLSB p _
      have hmax_t : ∀ u : SubsetConvRing (Fin p) (ZMod q),
          listMax (fun n => (encNat n).length) (toTable q p u) ≤ (encNat q).length := by
        intro u
        refine listMax_le fun y hy => ?_
        rw [toTable_eq_tabulateLSB] at hy
        obtain ⟨bs, _, rfl⟩ := mem_tabulateLSB_imp hy
        exact length_encNat_mono (ZMod.val_lt _).le
      rw [hlen_t, hlen_t]
      have hma := hmax_t (squarefreeRingEquiv (Fin p) (ZMod q) α)
      have hmb := hmax_t (squarefreeRingEquiv (Fin p) (ZMod q) β)
      have h1 : 2 ^ p + 2 ^ p + 2 ^ p = 3 * 2 ^ p := by ring
      rw [h1]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)

end Papers.arxiv_2509_12347
