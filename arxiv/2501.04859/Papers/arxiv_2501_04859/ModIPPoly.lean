/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.ModIP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for Bulk `mod-IP(a)` Phase I–II–III (`ModIP.lean`)

This module establishes `Turing.MultiTapeTM.ComputableInPolyTime` for basic list/arithmetic
combinators (`listMax`, `dotNat`, `listSetAt`, `listAddAt`) and for the bulk `O(md)` Phase I–II–III
`mod-IP(a)`-to-Multiway-Partitioning procedure (`rawPhase1Matrix`, `rawPhase1Bundles`,
`rawPhase2OneType`, `rawPhase2Matrix`, `rawPhase3Matrix`, `rawModIPMatrixToPartition`,
`main.tex:283-372`, `630-635`).

## Main definitions

* `Papers.arxiv_2501_04859.ModIPArgs`, `Papers.arxiv_2501_04859.encModIPArgs`: argument bundle
  and multi-tape TM encoding for bulk Phase I–II–III routines.
* `Papers.arxiv_2501_04859.Phase2OneArgs`, `Papers.arxiv_2501_04859.encPhase2OneArgs`:
  argument bundle and encoding for a single Phase II bundle-placement pass.

## Main results

* `Papers.arxiv_2501_04859.computableInPolyTime_listMax`
* `Papers.arxiv_2501_04859.computableInPolyTime_dotNat`
* `Papers.arxiv_2501_04859.computableInPolyTime_listSetAt`
* `Papers.arxiv_2501_04859.computableInPolyTime_listAddAt`
* `Papers.arxiv_2501_04859.computableInPolyTime_rawModIPMatrixToPartition`
-/

public section

namespace Papers.arxiv_2501_04859

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. General Encoding-Length and Combinator Helpers -/

/-- Binary encoding length of a natural number equals `Nat.size`. -/
private theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  simp [encNat_apply, Nat.size_eq_bits_len]

/-- Exact bit-length recurrence for `encList` on `cons`. -/
theorem length_encList_cons {α : Type*} (enc : α ↪ List Bool) (a : α) (rest : List α) :
    (encList enc (a :: rest)).length = 2 * (enc a).length + 1 + (encList enc rest).length := by
  simp only [encList_cons, List.length_append]
  have hf : (Turing.MultiTapeTM.frame (enc a)).length = 2 * (enc a).length + 1 := by
    simp only [Turing.MultiTapeTM.frame, List.length_append, List.length_flatMap,
      List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  omega

/-- The encoding length of any list member is bounded by the encoding length of the list. -/
theorem length_le_encList_of_mem {α : Type*} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rw [length_encList_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Encoding length of `l₁ ++ l₂` equals the sum of encoding lengths. -/
theorem length_encList_append {α : Type*} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
    rw [List.cons_append, length_encList_cons, length_encList_cons, ih]
    omega

/-- Bit-size bound for addition: `(a + b).size ≤ max a.size b.size + 1`. -/
theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ a.size := Nat.size_le.mp le_rfl
  have hb : b < 2 ^ b.size := Nat.size_le.mp le_rfl
  have h1 : 2 ^ a.size ≤ 2 ^ max a.size b.size :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ max a.size b.size :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hpow : 2 ^ (max a.size b.size + 1) = 2 ^ max a.size b.size + 2 ^ max a.size b.size := by
    rw [pow_succ]; omega
  omega

/-- Bit-size bound for multiplication: `(a * b).size ≤ a.size + b.size`. -/
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  have ha : a < 2 ^ a.size := Nat.size_le.mp le_rfl
  have hb : b < 2 ^ b.size := Nat.size_le.mp le_rfl
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

/-- Evaluation of a `Polynomial ℕ` is monotone on `ℕ`. -/
theorem natPoly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial n c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- Fixed power of a `PolyBounded` function is `PolyBounded`. -/
theorem polyBounded_pow {α : Type*} {sz g : α → ℕ} (hg : PolyBounded sz g) :
    ∀ n : ℕ, PolyBounded sz (fun x => g x ^ n)
  | 0 => by simpa using (PolyBounded.const (size := sz) 1)
  | n + 1 => by
    have ih := polyBounded_pow hg n
    have hmul := ih.mul hg
    simpa [pow_succ] using hmul

/-- Composing a `Polynomial ℕ` with a `PolyBounded` function yields a `PolyBounded` function. -/
theorem polyBounded_eval_poly {α : Type*} {sz g : α → ℕ} (P : Polynomial ℕ)
    (hg : PolyBounded sz g) : PolyBounded sz (fun x => P.eval (g x)) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa only [Polynomial.eval_add] using ihp.add ihq
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using
      (PolyBounded.const (size := sz) c).mul (polyBounded_pow hg n)

/-- Binary `≤` comparison is polynomial-time. -/
theorem poly_binary_le' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) enc encBool := by
  have hF : ComputableInPolyTime (fun _ : α => false) enc encBool := const false
  have hT : ComputableInPolyTime (fun _ : α => true) enc encBool := const true
  have h := (binary_lt' hg hf).ite' hF hT
  exact h.of_enc_eq fun x => congrArg encBool (by
    by_cases hlt : g x < f x
    · have hnot : ¬ f x ≤ g x := by omega
      simp [hlt, hnot]
    · have hle : f x ≤ g x := by omega
      simp [hlt, hle])

/-- Binary `==` comparison on `ℕ` is polynomial-time. -/
theorem poly_binary_beq' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => f x == g x) enc encBool := by
  have hF : ComputableInPolyTime (fun _ : α => false) enc encBool := const false
  have hT : ComputableInPolyTime (fun _ : α => true) enc encBool := const true
  have h := (binary_lt' hf hg).ite' hF ((binary_lt' hg hf).ite' hF hT)
  exact h.of_enc_eq fun x => congrArg encBool (by
    by_cases h1 : f x < g x
    · have hne : f x ≠ g x := by omega
      simp [h1, hne]
    · by_cases h2 : g x < f x
      · have hne : f x ≠ g x := by omega
        simp [h1, h2, hne]
      · have heq : f x = g x := by omega
        simp [heq])

/-- Binary `min` on `ℕ` is polynomial-time. -/
theorem poly_binary_min' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => min (f x) (g x)) enc encNat := by
  have h := (binary_lt' hf hg).ite' hf hg
  exact h.of_enc_eq fun x => congrArg encNat (by
    by_cases hlt : f x < g x
    · simp [hlt, Nat.min_eq_left hlt.le]
    · simp [hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt)])

/-- Binary `max` on `ℕ` is polynomial-time. -/
theorem poly_binary_max' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => max (f x) (g x)) enc encNat := by
  have h := (binary_lt' hf hg).ite' hg hf
  exact h.of_enc_eq fun x => congrArg encNat (by
    by_cases hlt : f x < g x
    · simp [hlt, Nat.max_eq_right hlt.le]
    · simp [hlt, Nat.max_eq_left (Nat.le_of_not_lt hlt)])

/-- Boolean conjunction `&&` is polynomial-time. -/
theorem poly_bool_and' {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool := by
  have hF : ComputableInPolyTime (fun _ : α => false) enc encBool := const false
  have h := hf.ite' hg hF
  exact h.of_enc_eq fun x => congrArg encBool (by cases f x <;> simp)

/-- `List.getD` with a computed fallback value is polynomial-time when the index is unary. -/
theorem poly_listGetDFallback {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ} {fb : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hfb : ComputableInPolyTime fb encIn encA) (dummy : α) :
    ComputableInPolyTime (fun x => (list x).getD (idx x) (fb x)) encIn encA := by
  have hlt : ComputableInPolyTime (fun x => decide (idx x < (list x).length)) encIn encBool :=
    binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp ((length_list encA).comp hlist))
  have hget := listGetDWithInput hlist hidx dummy
  have hite := hlt.ite' hget hfb
  exact hite.of_enc_eq fun x => congrArg encA (by
    by_cases h : idx x < (list x).length
    · simp only [h, decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h, Option.getD_some]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none])

/-- Maximum element `l.foldl max 0` of a binary list of natural numbers is polynomial-time. -/
theorem computableInPolyTime_listMax :
    ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encNat encNat) encNat :=
    poly_binary_max' (fst encNat encNat) (snd encNat encNat)
  exact (foldl_spec (encIn := encList encNat) (encA := encNat) (encB := encNat)
    (encL := encList encNat) id' (const 0) hstep
    (fun l _ st => st = 0 ∨ st ∈ l)
    (fun _ => Or.inl rfl)
    (fun l _ st val hpref hinv => by
      by_cases hlt : st < val
      · rw [Nat.max_eq_right hlt.le]; exact Or.inr (hpref.subset (by simp))
      · rw [Nat.max_eq_left (Nat.le_of_not_lt hlt)]; exact hinv)
    (size := fun l => (encList encNat l).length) .self
    (fun l _ st _ hinv => by
      rcases hinv with rfl | hmem
      · simp [encNat_apply]
      · exact length_le_encList_of_mem encNat hmem)).1

/-- `dotNat` is polynomial-time on binary lists of natural numbers. -/
theorem computableInPolyTime_dotNat :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => dotNat p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encNat := by
  have hzip := zip encNat encNat
  have hmul : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × (ℕ × ℕ) => q.2.1 * q.2.2)
      (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat)) encNat :=
    binary_mul.comp (snd _ _)
  have hmap := mapWithInput (f := fun _ (q : ℕ × ℕ) => q.1 * q.2) hzip hmul
  exact (binary_sum.comp hmap).of_enc_eq fun ⟨ps, row⟩ =>
    congrArg encNat (dotNat_eq_zip_map ps row)

/-- `listSetAt` is polynomial-time with binary list/value and unary index. -/
theorem computableInPolyTime_listSetAt :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => listSetAt p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) encNat) (encList encNat) := by
  let encIn := encPair (encPair (encList encNat) encUnary) encNat
  let encInU := encPair encIn encUnary
  have hrow : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) encIn (encList encNat) :=
    (fst (encList encNat) encUnary).comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd (encList encNat) encUnary).comp (fst _ _)
  have hval : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) encIn encNat :=
    snd _ _
  have hrange : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => List.range p.1.1.length)
      encIn (encList encUnary) :=
    range.comp ((length_list encNat).comp hrow)
  have hbody : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ =>
        if q.2 == q.1.1.2 then q.1.2 else q.1.1.1.getD q.2 0)
      encInU encNat :=
    ((unary_beq (snd encIn encUnary) (hk.comp (fst encIn encUnary))).ite'
      (hval.comp (fst encIn encUnary))
      (listGetDWithInput (hrow.comp (fst encIn encUnary)) (snd encIn encUnary) 0)).of_enc_eq
      fun _ => rfl
  have hmap := mapWithInput
    (f := fun (p : (List ℕ × ℕ) × ℕ) j => if j == p.1.2 then p.2 else p.1.1.getD j 0)
    hrange hbody
  exact hmap.of_enc_eq fun ⟨⟨row, k⟩, val⟩ =>
    congrArg (encList encNat) (listSetAt_eq_map_range row k val)

/-- `listAddAt` is polynomial-time with binary list/delta and unary index. -/
theorem computableInPolyTime_listAddAt :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => listAddAt p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) encNat) (encList encNat) := by
  let encIn := encPair (encPair (encList encNat) encUnary) encNat
  have hrow : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) encIn (encList encNat) :=
    (fst (encList encNat) encUnary).comp (fst _ _)
  have hk : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd (encList encNat) encUnary).comp (fst _ _)
  have hval := binary_add' (listGetDWithInput hrow hk 0)
    (snd (encPair (encList encNat) encUnary) encNat)
  exact (computableInPolyTime_listSetAt.comp ((fst _ _).prod hval)).of_enc_eq fun _ => rfl

private theorem length_encList_listAddAt_le (row : List ℕ) (k δ : ℕ) :
    (encList encNat (listAddAt row k δ)).length ≤
      (encList encNat row).length + 2 * (encNat δ).length + 2 := by
  induction row generalizing k with
  | nil => simp [listAddAt_nil]
  | cons a rest ih =>
    cases k with
    | zero =>
      rw [listAddAt_cons_zero, length_encList_cons, length_encList_cons, length_encNat_eq_size,
        length_encNat_eq_size, length_encNat_eq_size]
      have hsz := size_add_le a δ
      have hmax : max a.size δ.size ≤ a.size + δ.size := by omega
      omega
    | succ k' =>
      rw [listAddAt_cons_succ, length_encList_cons, length_encList_cons]
      have hrec := ih k'
      omega

/-! ### 2. Polynomial-Time Certificates for Bulk Phase I–II–III (`ModIP.lean`) -/

/-- Argument bundle `((ps, Ts), (pMax, ka), mat)` for bulk Phase I–II–III routines. -/
abbrev ModIPArgs : Type := (List ℕ × List ℕ) × (ℕ × ℕ) × List (List ℕ)

/-- Canonical multi-tape TM encoding of `ModIPArgs` (with pivot index `ka` in unary). -/
abbrev encModIPArgs : ModIPArgs ↪ List Bool :=
  encPair (encPair (encList encNat) (encList encNat))
    (encPair (encPair encNat encUnary) encHMSchedule)

/-- Argument bundle `(((ps, Ts), (pMax, a)), ((k, qty), mat))` for `rawPhase2OneType`. -/
abbrev Phase2OneArgs : Type :=
  ((List ℕ × List ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × List (List ℕ))

/-- Canonical multi-tape TM encoding of `Phase2OneArgs` (with type index `k` in unary). -/
abbrev encPhase2OneArgs : Phase2OneArgs ↪ List Bool :=
  encPair (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))
    (encPair (encPair encUnary encNat) encHMSchedule)

private theorem poly_modIP_projs :
    ComputableInPolyTime (fun x : ModIPArgs => x.1.1) encModIPArgs (encList encNat) ∧
    ComputableInPolyTime (fun x : ModIPArgs => x.1.2) encModIPArgs (encList encNat) ∧
    ComputableInPolyTime (fun x : ModIPArgs => x.2.1.1) encModIPArgs encNat ∧
    ComputableInPolyTime (fun x : ModIPArgs => x.2.1.2) encModIPArgs encUnary ∧
    ComputableInPolyTime (fun x : ModIPArgs => x.2.2) encModIPArgs encHMSchedule :=
  ⟨(fst _ _).comp (fst _ _), (snd _ _).comp (fst _ _),
   (fst _ _).comp ((fst _ _).comp (snd _ _)), (snd _ _).comp ((fst _ _).comp (snd _ _)),
   (snd _ _).comp (snd _ _)⟩

/-- `rawPhase1Matrix` is polynomial-time on `ModIPArgs`. -/
theorem computableInPolyTime_rawPhase1Matrix :
    ComputableInPolyTime (fun x : ModIPArgs => rawPhase1Matrix x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      encModIPArgs encHMSchedule := by
  let encIU := encPair encModIPArgs encUnary
  let encIUU := encPair encIU encUnary
  obtain ⟨hps, hTs, hpMax, hka, hmat⟩ := poly_modIP_projs
  have hthresh : ComputableInPolyTime (fun x : ModIPArgs => x.2.1.1 ^ 4) encModIPArgs encNat :=
    binary_pow' hpMax (const 4)
  have ha : ComputableInPolyTime (fun x : ModIPArgs => x.1.1.getD x.2.1.2 1) encModIPArgs encNat :=
    listGetDWithInput hps hka 1
  have hrowIU : ComputableInPolyTime (fun q : ModIPArgs × ℕ => q.1.2.2.getD q.2 [])
      encIU (encList encNat) :=
    listGetDWithInput (hmat.comp (fst encModIPArgs encUnary)) (snd encModIPArgs encUnary) []
  have hTiIU : ComputableInPolyTime (fun q : ModIPArgs × ℕ => q.1.1.2.getD q.2 0) encIU encNat :=
    listGetDWithInput (hTs.comp (fst encModIPArgs encUnary)) (snd encModIPArgs encUnary) 0
  have hcond : ComputableInPolyTime
      (fun q : ModIPArgs × ℕ => decide (q.1.1.2.getD q.2 0 < q.1.2.1.1 ^ 4)) encIU encBool :=
    binary_lt' hTiIU (hthresh.comp (fst encModIPArgs encUnary))
  have hinnerBody : ComputableInPolyTime
      (fun r : (ModIPArgs × ℕ) × ℕ =>
        if r.2 == r.1.1.2.1.2 then 0
        else (r.1.1.2.2.getD r.1.2 []).getD r.2 0 % r.1.1.1.1.getD r.1.1.2.1.2 1)
      encIUU encNat :=
    (unary_beq (snd encIU encUnary)
      (hka.comp ((fst encModIPArgs encUnary).comp (fst encIU encUnary)))).ite'
      (const 0)
      (binary_mod'
        (listGetDWithInput (hrowIU.comp (fst encIU encUnary)) (snd encIU encUnary) 0)
        (ha.comp ((fst encModIPArgs encUnary).comp (fst encIU encUnary))))
  have hbigRow := mapWithInput
    (f := fun (q : ModIPArgs × ℕ) k =>
      if k == q.1.2.1.2 then 0 else (q.1.2.2.getD q.2 []).getD k 0 % q.1.1.1.getD q.1.2.1.2 1)
    (range.comp ((length_list encNat).comp (hps.comp (fst encModIPArgs encUnary))))
    hinnerBody
  have houterBody := hcond.ite' hrowIU hbigRow
  have hres := mapWithInput
    (f := fun (x : ModIPArgs) i =>
      if decide (x.1.2.getD i 0 < x.2.1.1 ^ 4) then x.2.2.getD i []
      else (List.range x.1.1.length).map fun k =>
        if k == x.2.1.2 then 0 else (x.2.2.getD i []).getD k 0 % x.1.1.getD x.2.1.2 1)
    (range.comp ((length_list encNat).comp hTs))
    houterBody
  exact hres.of_enc_eq fun x => congrArg encHMSchedule (by
    rw [rawPhase1Matrix_eq_map]
    refine List.map_congr_left fun i _ => ?_
    simp)

/-- `rawPhase1Bundles` is polynomial-time on `ModIPArgs`. -/
theorem computableInPolyTime_rawPhase1Bundles :
    ComputableInPolyTime (fun x : ModIPArgs => rawPhase1Bundles x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      encModIPArgs (encList encNat) := by
  let encIU := encPair encModIPArgs encUnary
  let encIUU := encPair encIU encUnary
  obtain ⟨hps, hTs, hpMax, hka, hmat⟩ := poly_modIP_projs
  have hthresh : ComputableInPolyTime (fun x : ModIPArgs => x.2.1.1 ^ 4) encModIPArgs encNat :=
    binary_pow' hpMax (const 4)
  have ha : ComputableInPolyTime (fun x : ModIPArgs => x.1.1.getD x.2.1.2 1) encModIPArgs encNat :=
    listGetDWithInput hps hka 1
  have hterm : ComputableInPolyTime
      (fun r : (ModIPArgs × ℕ) × ℕ =>
        if decide (r.1.1.1.2.getD r.2 0 < r.1.1.2.1.1 ^ 4) then 0
        else (r.1.1.2.2.getD r.2 []).getD r.1.2 0 / r.1.1.1.1.getD r.1.1.2.1.2 1)
      encIUU encNat := by
    have hX : ComputableInPolyTime (fun r : (ModIPArgs × ℕ) × ℕ => r.1.1) encIUU encModIPArgs :=
      (fst encModIPArgs encUnary).comp (fst encIU encUnary)
    have hk : ComputableInPolyTime (fun r : (ModIPArgs × ℕ) × ℕ => r.1.2) encIUU encUnary :=
      (snd encModIPArgs encUnary).comp (fst encIU encUnary)
    have hi : ComputableInPolyTime (fun r : (ModIPArgs × ℕ) × ℕ => r.2) encIUU encUnary :=
      snd encIU encUnary
    have hcond := binary_lt' (listGetDWithInput (hTs.comp hX) hi 0) (hthresh.comp hX)
    have hentry := listGetDWithInput (listGetDWithInput (hmat.comp hX) hi []) hk 0
    exact hcond.ite' (const 0) (binary_div' hentry (ha.comp hX))
  have hsum : ComputableInPolyTime
      (fun q : ModIPArgs × ℕ =>
        ((List.range q.1.1.2.length).map fun i =>
          if decide (q.1.1.2.getD i 0 < q.1.2.1.1 ^ 4) then 0
          else (q.1.2.2.getD i []).getD q.2 0 / q.1.1.1.getD q.1.2.1.2 1).sum)
      encIU encNat :=
    binary_sum.comp (mapWithInput
      (f := fun (q : ModIPArgs × ℕ) i =>
        if decide (q.1.1.2.getD i 0 < q.1.2.1.1 ^ 4) then 0
        else (q.1.2.2.getD i []).getD q.2 0 / q.1.1.1.getD q.1.2.1.2 1)
      (range.comp ((length_list encNat).comp (hTs.comp (fst encModIPArgs encUnary))))
      hterm)
  have hbody := (unary_beq (snd encModIPArgs encUnary)
    (hka.comp (fst encModIPArgs encUnary))).ite' (const 0) hsum
  have hres := mapWithInput
    (f := fun (x : ModIPArgs) k =>
      if k == x.2.1.2 then 0
      else ((List.range x.1.2.length).map fun i =>
        if decide (x.1.2.getD i 0 < x.2.1.1 ^ 4) then 0
        else (x.2.2.getD i []).getD k 0 / x.1.1.getD x.2.1.2 1).sum)
    (range.comp ((length_list encNat).comp hps))
    hbody
  exact hres.of_enc_eq fun x => congrArg (encList encNat) (by
    rw [rawPhase1Bundles_eq_map]
    refine List.map_congr_left fun k _ => ?_
    by_cases hk : k == x.2.1.2
    · simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp)

private def phase2OneStep (x : Phase2OneArgs) (st : ℕ × List (List ℕ)) (i : ℕ) :
    ℕ × List (List ℕ) :=
  let ps := x.1.1.1
  let Ts := x.1.1.2
  let thresh := x.1.2.1 ^ 4
  let a := x.1.2.2
  let k := x.2.1.1
  let mat := x.2.2
  let bsz := a * ps.getD k 1
  let row := mat.getD i []
  let Ti := Ts.getD i 0
  if decide (Ti < thresh) then (st.1, st.2 ++ [row])
  else
    let load := dotNat ps row
    let take := min st.1 ((Ti - load) / bsz)
    (st.1 - take, st.2 ++ [listAddAt row k (a * take)])

private theorem length_encHMSchedule_rawPhase2OneType_le
    (ps Ts : List ℕ) (pMax a k qty : ℕ) (mat : List (List ℕ)) :
    (encHMSchedule (rawPhase2OneType ps Ts pMax a k qty mat)).length ≤
      (encHMSchedule mat).length +
        Ts.length * (4 * (encNat a).length + 4 * (encNat qty).length + 5) := by
  let step : (ℕ × List (List ℕ)) → ℕ → (ℕ × List (List ℕ)) := fun st i =>
    let row := mat.getD i []
    let Ti := Ts.getD i 0
    if Ti < pMax ^ 4 then (st.1, st.2 ++ [row])
    else
      let load := dotNat ps row
      let take := min st.1 ((Ti - load) / (a * ps.getD k 1))
      (st.1 - take, st.2 ++ [listAddAt row k (a * take)])
  have hinv : ∀ r,
      let st := (List.range r).foldl step (qty, [])
      st.1 ≤ qty ∧
      (encList (encList encNat) st.2).length ≤
        (encList (encList encNat) (mat.take r)).length +
          r * (4 * (encNat a).length + 4 * (encNat qty).length + 5) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨hrem, hlen⟩ := ih
      have hfold : (List.range (r + 1)).foldl step (qty, []) =
          step ((List.range r).foldl step (qty, [])) r := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      set st := (List.range r).foldl step (qty, [])
      have htake_row :
          (encList (encList encNat) [mat.getD r []]).length ≤
            (encList (encList encNat) (mat.take (r + 1))).length -
              (encList (encList encNat) (mat.take r)).length + 1 := by
        by_cases hr : r < mat.length
        · have htake_s : mat.take (r + 1) = mat.take r ++ [mat[r]] :=
            List.take_succ_eq_append_getElem hr
          have hget : mat.getD r [] = mat[r] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
          rw [hget, htake_s, length_encList_append]
          omega
        · have hget : mat.getD r [] = [] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr)]
          rw [hget, length_encList_cons]
          simp
      have htake_mono : (encList (encList encNat) (mat.take r)).length ≤
          (encList (encList encNat) (mat.take (r + 1))).length := by
        by_cases hr : r < mat.length
        · rw [List.take_succ_eq_append_getElem hr, length_encList_append]
          omega
        · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      dsimp only [step]
      by_cases hTi : Ts.getD r 0 < pMax ^ 4
      · simp only [hTi, ↓reduceIte]
        refine ⟨hrem, ?_⟩
        rw [length_encList_append]
        have : (r + 1) * (4 * (encNat a).length + 4 * (encNat qty).length + 5) =
            r * (4 * (encNat a).length + 4 * (encNat qty).length + 5) +
              (4 * (encNat a).length + 4 * (encNat qty).length + 5) := by ring
        omega
      · simp only [hTi, ↓reduceIte]
        set take := min st.1 ((Ts.getD r 0 - dotNat ps (mat.getD r [])) / (a * ps.getD k 1))
        have htake_le : take ≤ qty := (Nat.min_le_left _ _).trans hrem
        have hmul_sz : (encNat (a * take)).length ≤ (encNat a).length + (encNat qty).length := by
          rw [length_encNat_eq_size, length_encNat_eq_size, length_encNat_eq_size]
          exact (Nat.size_le_size (Nat.mul_le_mul_left a htake_le)).trans (size_mul_le a qty)
        have hadd_len := length_encList_listAddAt_le (mat.getD r []) k (a * take)
        have hsing : (encList (encList encNat) [listAddAt (mat.getD r []) k (a * take)]).length ≤
            (encList (encList encNat) [mat.getD r []]).length +
              4 * (encNat a).length + 4 * (encNat qty).length + 4 := by
          rw [length_encList_cons, length_encList_cons]
          simp only [encList_nil, List.length_nil]
          omega
        refine ⟨(Nat.sub_le _ _).trans hrem, ?_⟩
        rw [length_encList_append]
        have : (r + 1) * (4 * (encNat a).length + 4 * (encNat qty).length + 5) =
            r * (4 * (encNat a).length + 4 * (encNat qty).length + 5) +
              (4 * (encNat a).length + 4 * (encNat qty).length + 5) := by ring
        omega
  have hfinal := (hinv Ts.length).2
  have htake_le_all :
      (encList (encList encNat) (mat.take Ts.length)).length ≤
        (encList (encList encNat) mat).length := by
    have hsp : mat = mat.take Ts.length ++ mat.drop Ts.length := (List.take_append_drop _ _).symm
    conv_rhs => rw [hsp]
    rw [length_encList_append]
    omega
  rw [rawPhase2OneType_eq_foldl, length_encHMSchedule, length_encHMSchedule]
  exact hfinal.trans (Nat.add_le_add_right htake_le_all _)

/-- `rawPhase2OneType` is polynomial-time on `Phase2OneArgs`. -/
theorem computableInPolyTime_rawPhase2OneType :
    ComputableInPolyTime
      (fun x : Phase2OneArgs =>
        rawPhase2OneType x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2)
      encPhase2OneArgs encHMSchedule := by
  let encSt := encPair encNat encHMSchedule
  let encStepIn := encPair (encPair encPhase2OneArgs encSt) encUnary
  have hps : ComputableInPolyTime (fun x : Phase2OneArgs => x.1.1.1)
      encPhase2OneArgs (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hTs : ComputableInPolyTime (fun x : Phase2OneArgs => x.1.1.2)
      encPhase2OneArgs (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hpMax : ComputableInPolyTime (fun x : Phase2OneArgs => x.1.2.1)
      encPhase2OneArgs encNat :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have ha : ComputableInPolyTime (fun x : Phase2OneArgs => x.1.2.2)
      encPhase2OneArgs encNat :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hk : ComputableInPolyTime (fun x : Phase2OneArgs => x.2.1.1)
      encPhase2OneArgs encUnary :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hqty : ComputableInPolyTime (fun x : Phase2OneArgs => x.2.1.2)
      encPhase2OneArgs encNat :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hmat : ComputableInPolyTime (fun x : Phase2OneArgs => x.2.2)
      encPhase2OneArgs encHMSchedule :=
    (snd _ _).comp (snd _ _)
  have hstep : ComputableInPolyTime
      (fun q : (Phase2OneArgs × (ℕ × List (List ℕ))) × ℕ => phase2OneStep q.1.1 q.1.2 q.2)
      encStepIn encSt := by
    have hX : ComputableInPolyTime (fun q : (Phase2OneArgs × (ℕ × List (List ℕ))) × ℕ => q.1.1)
        encStepIn encPhase2OneArgs :=
      (fst encPhase2OneArgs encSt).comp (fst _ _)
    have hrem : ComputableInPolyTime
        (fun q : (Phase2OneArgs × (ℕ × List (List ℕ))) × ℕ => q.1.2.1) encStepIn encNat :=
      (fst encNat encHMSchedule).comp ((snd encPhase2OneArgs encSt).comp (fst _ _))
    have hacc : ComputableInPolyTime
        (fun q : (Phase2OneArgs × (ℕ × List (List ℕ))) × ℕ => q.1.2.2) encStepIn encHMSchedule :=
      (snd encNat encHMSchedule).comp ((snd encPhase2OneArgs encSt).comp (fst _ _))
    have hi : ComputableInPolyTime (fun q : (Phase2OneArgs × (ℕ × List (List ℕ))) × ℕ => q.2)
        encStepIn encUnary :=
      snd _ _
    have hps' := hps.comp hX
    have hTs' := hTs.comp hX
    have hpMax' := hpMax.comp hX
    have ha' := ha.comp hX
    have hk' := hk.comp hX
    have hmat' := hmat.comp hX
    have hthresh := binary_pow' hpMax' (const 4)
    have hbsz := binary_mul.comp (ha'.prod (listGetDWithInput hps' hk' 1))
    have hrow := listGetDWithInput hmat' hi []
    have hTi := listGetDWithInput hTs' hi 0
    have hcond := binary_lt' hTi hthresh
    have hnilMat : ComputableInPolyTime
        (fun _ : (Phase2OneArgs × (ℕ × List (List ℕ))) × ℕ => ([] : List (List ℕ)))
        encStepIn encHMSchedule := const []
    have hsingRow := (cons (encList encNat)).comp (hrow.prod hnilMat)
    have hbranchT := hrem.prod ((listAppend (encList encNat)).comp (hacc.prod hsingRow))
    have hload := computableInPolyTime_dotNat.comp (hps'.prod hrow)
    have htake := poly_binary_min' hrem (binary_div' (binary_sub' hTi hload) hbsz)
    have hnewRow := computableInPolyTime_listAddAt.comp
      ((hrow.prod hk').prod (binary_mul.comp (ha'.prod htake)))
    have hsingNew := (cons (encList encNat)).comp (hnewRow.prod hnilMat)
    have hbranchF := (binary_sub' hrem htake).prod
      ((listAppend (encList encNat)).comp (hacc.prod hsingNew))
    exact (hcond.ite' hbranchT hbranchF).of_enc_eq fun q => congrArg encSt (by
      unfold phase2OneStep; rfl)
  have hnilInit : ComputableInPolyTime (fun _ : Phase2OneArgs => ([] : List (List ℕ)))
      encPhase2OneArgs encHMSchedule := const []
  have hinit : ComputableInPolyTime (fun x : Phase2OneArgs => (x.2.1.2, ([] : List (List ℕ))))
      encPhase2OneArgs encSt := hqty.prod hnilInit
  have hlist : ComputableInPolyTime (fun x : Phase2OneArgs => List.range x.1.1.2.length)
      encPhase2OneArgs (encList encUnary) :=
    range.comp ((length_list encNat).comp hTs)
  have hL : PolyBounded (fun x : Phase2OneArgs => (encPhase2OneArgs x).length)
      (fun x => (encPhase2OneArgs x).length) := .self
  have hsize : PolyBounded (fun x : Phase2OneArgs => (encPhase2OneArgs x).length)
      (fun x =>
        2 * (encPhase2OneArgs x).length + 1 +
          (encPhase2OneArgs x).length * (10 * (encPhase2OneArgs x).length + 5)) :=
    (((PolyBounded.const 2).mul hL).add (.const 1)).add
      (hL.mul (((PolyBounded.const 10).mul hL).add (.const 5)))
  have hfold := (foldlWith_spec (encIn := encPhase2OneArgs) (encP := encPhase2OneArgs)
    (encA := encUnary) (encB := encSt) (encL := encList encUnary)
    (step := phase2OneStep)
    id' hlist hinit hstep
    (fun x consumed st =>
      st.1 ≤ x.2.1.2 ∧
      (encList (encList encNat) st.2).length ≤
        consumed.length * (10 * (encPhase2OneArgs x).length + 5))
    (fun _ => ⟨le_rfl, by simp⟩)
    (fun x consumed st i _ ⟨hrem, hacc⟩ => by
      set L := (encPhase2OneArgs x).length
      have ha_le : (encNat x.1.2.2).length ≤ L := by
        have h1 := length_le_encPair_right encNat encNat x.1.2
        have h2 := length_le_encPair_right (encPair (encList encNat) (encList encNat))
          (encPair encNat encNat) x.1
        have h3 := length_le_encPair_left
          (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))
          (encPair (encPair encUnary encNat) encHMSchedule) x
        exact h1.trans (h2.trans h3)
      have hqty_le : (encNat x.2.1.2).length ≤ L := by
        have h1 := length_le_encPair_right encUnary encNat x.2.1
        have h2 := length_le_encPair_left (encPair encUnary encNat) encHMSchedule x.2
        have h3 := length_le_encPair_right
          (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))
          (encPair (encPair encUnary encNat) encHMSchedule) x
        exact h1.trans (h2.trans h3)
      have hmat_le : (encList (encList encNat) x.2.2).length ≤ L :=
        (length_le_encPair_right (encPair encUnary encNat) encHMSchedule x.2).trans
          (length_le_encPair_right
            (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))
            (encPair (encPair encUnary encNat) encHMSchedule) x)
      have hrow_le : (encList encNat (x.2.2.getD i [])).length ≤ L := by
        by_cases hi : i < x.2.2.length
        · have hget : x.2.2.getD i [] = x.2.2[i] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rw [hget]
          exact (length_le_encList_of_mem (encList encNat) (List.getElem_mem hi)).trans hmat_le
        · have hget : x.2.2.getD i [] = [] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          rw [hget]; simp
      dsimp only [phase2OneStep]
      by_cases hTi : x.1.1.2.getD i 0 < x.1.2.1 ^ 4
      · simp only [hTi, decide_true, ↓reduceIte]
        refine ⟨hrem, ?_⟩
        rw [length_encList_append, List.length_append, List.length_singleton]
        have hsing : (encList (encList encNat) [x.2.2.getD i []]).length ≤ 2 * L + 1 := by
          rw [length_encList_cons]; simp only [encList_nil, List.length_nil]; omega
        have hmul : (consumed.length + 1) * (10 * L + 5) =
            consumed.length * (10 * L + 5) + (10 * L + 5) := by ring
        omega
      · simp only [hTi, decide_false, Bool.false_eq_true, ↓reduceIte]
        set take := min st.1
          ((x.1.1.2.getD i 0 - dotNat x.1.1.1 (x.2.2.getD i [])) /
            (x.1.2.2 * x.1.1.1.getD x.2.1.1 1))
        have htake_le : take ≤ x.2.1.2 := (Nat.min_le_left _ _).trans hrem
        have hmul_sz : (encNat (x.1.2.2 * take)).length ≤ 2 * L := by
          rw [length_encNat_eq_size]
          have h1 : (x.1.2.2 * take).size ≤ (x.1.2.2 * x.2.1.2).size :=
            Nat.size_le_size (Nat.mul_le_mul_left _ htake_le)
          have h2 := size_mul_le x.1.2.2 x.2.1.2
          rw [length_encNat_eq_size] at ha_le hqty_le
          omega
        have hadd := length_encList_listAddAt_le (x.2.2.getD i []) x.2.1.1 (x.1.2.2 * take)
        refine ⟨(Nat.sub_le _ _).trans hrem, ?_⟩
        rw [length_encList_append, List.length_append, List.length_singleton]
        have hsing :
            (encList (encList encNat)
              [listAddAt (x.2.2.getD i []) x.2.1.1 (x.1.2.2 * take)]).length ≤ 10 * L + 5 := by
          rw [length_encList_cons]; simp only [encList_nil, List.length_nil]; omega
        have hmul : (consumed.length + 1) * (10 * L + 5) =
            consumed.length * (10 * L + 5) + (10 * L + 5) := by ring
        omega)
    hsize
    (fun x consumed st hpref ⟨hrem, hacc⟩ => by
      set L := (encPhase2OneArgs x).length
      have hqty_le : (encNat x.2.1.2).length ≤ L := by
        have h1 := length_le_encPair_right encUnary encNat x.2.1
        have h2 := length_le_encPair_left (encPair encUnary encNat) encHMSchedule x.2
        have h3 := length_le_encPair_right
          (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))
          (encPair (encPair encUnary encNat) encHMSchedule) x
        exact h1.trans (h2.trans h3)
      have hrem_le : (encNat st.1).length ≤ L := by
        rw [length_encNat_eq_size] at hqty_le ⊢
        exact (Nat.size_le_size hrem).trans hqty_le
      have hTs_le : x.1.1.2.length ≤ L := by
        have h1 : x.1.1.2.length ≤ (encList encNat x.1.1.2).length :=
          SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) x.1.1.2
        have h2 := length_le_encPair_right (encList encNat) (encList encNat) x.1.1
        have h3 := length_le_encPair_left (encPair (encList encNat) (encList encNat))
          (encPair encNat encNat) x.1
        have h4 := length_le_encPair_left
          (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))
          (encPair (encPair encUnary encNat) encHMSchedule) x
        exact h1.trans (h2.trans (h3.trans h4))
      have hcons_le : consumed.length ≤ L := by
        have h1 := hpref.length_le
        simp only [List.length_range] at h1
        exact h1.trans hTs_le
      rw [length_encPair, length_encHMSchedule]
      have hmul := Nat.mul_le_mul_right (10 * L + 5) hcons_le
      omega)).1
  exact ((snd encNat encHMSchedule).comp hfold).of_enc_eq fun x => congrArg encHMSchedule (by
    rw [rawPhase2OneType_eq_foldl]
    dsimp only [Function.comp_def]
    congr 1
    have hstep_eq :
        (fun (st : ℕ × List (List ℕ)) (i : ℕ) =>
          let row := x.2.2.getD i []
          let Ti := x.1.1.2.getD i 0
          if Ti < x.1.2.1 ^ 4 then (st.1, st.2 ++ [row])
          else
            let load := dotNat x.1.1.1 row
            let take := min st.1 ((Ti - load) / (x.1.2.2 * x.1.1.1.getD x.2.1.1 1))
            (st.1 - take, st.2 ++ [listAddAt row x.2.1.1 (x.1.2.2 * take)])) =
        phase2OneStep x := by
      funext st i
      unfold phase2OneStep
      by_cases h : x.1.1.2.getD i 0 < x.1.2.1 ^ 4 <;> simp
    rw [hstep_eq])

/-- `rawPhase2Matrix` is polynomial-time on `(ModIPArgs, bundles)`. -/
theorem computableInPolyTime_rawPhase2Matrix :
    ComputableInPolyTime
      (fun p : ModIPArgs × List ℕ =>
        rawPhase2Matrix p.1.1.1 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2)
      (encPair encModIPArgs (encList encNat)) encHMSchedule := by
  let encIn := encPair encModIPArgs (encList encNat)
  let encStepIn := encPair (encPair encIn encHMSchedule) encUnary
  have hps : ComputableInPolyTime (fun p : ModIPArgs × List ℕ => p.1.1.1) encIn (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hTs : ComputableInPolyTime (fun p : ModIPArgs × List ℕ => p.1.1.2) encIn (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hpMax : ComputableInPolyTime (fun p : ModIPArgs × List ℕ => p.1.2.1.1) encIn encNat :=
    (fst _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hka : ComputableInPolyTime (fun p : ModIPArgs × List ℕ => p.1.2.1.2) encIn encUnary :=
    (snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hmat : ComputableInPolyTime (fun p : ModIPArgs × List ℕ => p.1.2.2) encIn encHMSchedule :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hbun : ComputableInPolyTime (fun p : ModIPArgs × List ℕ => p.2) encIn (encList encNat) :=
    snd _ _
  have ha := listGetDWithInput hps hka 1
  let phase2Step : (ModIPArgs × List ℕ) → List (List ℕ) → ℕ → List (List ℕ) :=
    fun p cur k =>
      if k == p.1.2.1.2 then cur
      else rawPhase2OneType p.1.1.1 p.1.1.2 p.1.2.1.1
        (p.1.1.1.getD p.1.2.1.2 1) k (p.2.getD k 0) cur
  have hstep : ComputableInPolyTime
      (fun q : ((ModIPArgs × List ℕ) × List (List ℕ)) × ℕ => phase2Step q.1.1 q.1.2 q.2)
      encStepIn encHMSchedule := by
    have hP : ComputableInPolyTime
        (fun q : ((ModIPArgs × List ℕ) × List (List ℕ)) × ℕ => q.1.1) encStepIn encIn :=
      (fst encIn encHMSchedule).comp (fst _ _)
    have hcur : ComputableInPolyTime
        (fun q : ((ModIPArgs × List ℕ) × List (List ℕ)) × ℕ => q.1.2) encStepIn encHMSchedule :=
      (snd encIn encHMSchedule).comp (fst _ _)
    have hk : ComputableInPolyTime
        (fun q : ((ModIPArgs × List ℕ) × List (List ℕ)) × ℕ => q.2) encStepIn encUnary :=
      snd _ _
    have hargs : ComputableInPolyTime
        (fun q : ((ModIPArgs × List ℕ) × List (List ℕ)) × ℕ =>
          (((q.1.1.1.1.1, q.1.1.1.1.2), (q.1.1.1.2.1.1, q.1.1.1.1.1.getD q.1.1.1.2.1.2 1)),
            ((q.2, q.1.1.2.getD q.2 0), q.1.2)))
        encStepIn encPhase2OneArgs :=
      (((hps.comp hP).prod (hTs.comp hP)).prod ((hpMax.comp hP).prod (ha.comp hP))).prod
        ((hk.prod (listGetDWithInput (hbun.comp hP) hk 0)).prod hcur)
    exact ((unary_beq hk (hka.comp hP)).ite' hcur
      (computableInPolyTime_rawPhase2OneType.comp hargs)).of_enc_eq fun _ => rfl
  have hL : PolyBounded (fun p : ModIPArgs × List ℕ => (encIn p).length)
      (fun p => (encIn p).length) := .self
  have hgrowth_pb : PolyBounded (fun p : ModIPArgs × List ℕ => (encIn p).length)
      (fun p => (encIn p).length * (8 * (encIn p).length + 9)) :=
    hL.mul (((PolyBounded.const 8).mul hL).add (.const 9))
  have hres := foldlWithInput_of_bounded_growth (encIn := encIn) (encA := encUnary)
    (encB := encHMSchedule) (encL := encList encUnary) (step := phase2Step)
    hmat
    ⟨range.comp ((length_list encNat).comp hps), hstep, inferInstance, inferInstance⟩
    ⟨hgrowth_pb, fun p cur k _ => by
      set L := (encIn p).length
      dsimp only [phase2Step]
      by_cases hk : k == p.1.2.1.2
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hlen := length_encHMSchedule_rawPhase2OneType_le p.1.1.1 p.1.1.2 p.1.2.1.1
          (p.1.1.1.getD p.1.2.1.2 1) k (p.2.getD k 0) cur
        have hTs_le : p.1.1.2.length ≤ L := by
          have h1 : p.1.1.2.length ≤ (encList encNat p.1.1.2).length :=
            SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.1.1.2
          have h2 := length_le_encPair_right (encList encNat) (encList encNat) p.1.1
          have h3 := length_le_encPair_left (encPair (encList encNat) (encList encNat))
            (encPair (encPair encNat encUnary) encHMSchedule) p.1
          have h4 := length_le_encPair_left encModIPArgs (encList encNat) p
          exact h1.trans (h2.trans (h3.trans h4))
        have ha_le : (encNat (p.1.1.1.getD p.1.2.1.2 1)).length ≤ L + 1 := by
          by_cases hka_lt : p.1.2.1.2 < p.1.1.1.length
          · have hget : p.1.1.1.getD p.1.2.1.2 1 = p.1.1.1[p.1.2.1.2] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka_lt]
            rw [hget]
            have h1 := length_le_encList_of_mem encNat (List.getElem_mem hka_lt)
            have h2 := length_le_encPair_left (encList encNat) (encList encNat) p.1.1
            have h3 := length_le_encPair_left (encPair (encList encNat) (encList encNat))
              (encPair (encPair encNat encUnary) encHMSchedule) p.1
            have h4 := length_le_encPair_left encModIPArgs (encList encNat) p
            exact (h1.trans (h2.trans (h3.trans h4))).trans (Nat.le_succ _)
          · have hget : p.1.1.1.getD p.1.2.1.2 1 = 1 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hka_lt)]
            rw [hget, length_encNat_eq_size]
            simp
        have hqty_le : (encNat (p.2.getD k 0)).length ≤ L := by
          by_cases hk_lt : k < p.2.length
          · have hget : p.2.getD k 0 = p.2[k] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
            rw [hget]
            exact (length_le_encList_of_mem encNat (List.getElem_mem hk_lt)).trans
              (length_le_encPair_right encModIPArgs (encList encNat) p)
          · have hget : p.2.getD k 0 = 0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk_lt)]
            rw [hget]; simp [encNat_apply]
        have hmul : p.1.1.2.length * (4 * (encNat (p.1.1.1.getD p.1.2.1.2 1)).length +
              4 * (encNat (p.2.getD k 0)).length + 5) ≤ L * (8 * L + 9) :=
          Nat.mul_le_mul hTs_le (by omega)
        exact hlen.trans (Nat.add_le_add_left hmul _)⟩
  exact hres.of_enc_eq fun _ => rfl

/-- `rawPhase3Matrix` is polynomial-time on `ModIPArgs`. -/
theorem computableInPolyTime_rawPhase3Matrix :
    ComputableInPolyTime (fun x : ModIPArgs => rawPhase3Matrix x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      encModIPArgs encHMSchedule := by
  obtain ⟨hps, hTs, hpMax, hka, hmat⟩ := poly_modIP_projs
  have hthresh := binary_pow' hpMax (const 4)
  have ha := listGetDWithInput hps hka 1
  have hX := fst encModIPArgs encUnary
  have hi := snd encModIPArgs encUnary
  have hrow := listGetDWithInput (hmat.comp hX) hi []
  have hTi := listGetDWithInput (hTs.comp hX) hi 0
  have hcond := binary_lt' hTi (hthresh.comp hX)
  have hval := binary_div' (binary_sub' hTi (computableInPolyTime_dotNat.comp
    ((hps.comp hX).prod hrow))) (ha.comp hX)
  have hset := computableInPolyTime_listSetAt.comp ((hrow.prod (hka.comp hX)).prod hval)
  have hres := mapWithInput
    (f := fun (x : ModIPArgs) i =>
      if decide (x.1.2.getD i 0 < x.2.1.1 ^ 4) then x.2.2.getD i []
      else listSetAt (x.2.2.getD i []) x.2.1.2
        ((x.1.2.getD i 0 - dotNat x.1.1 (x.2.2.getD i [])) / x.1.1.getD x.2.1.2 1))
    (range.comp ((length_list encNat).comp hTs))
    (hcond.ite' hrow hset)
  exact hres.of_enc_eq fun x => congrArg encHMSchedule (by
    rw [rawPhase3Matrix_eq_map]
    refine List.map_congr_left fun i _ => ?_
    simp)

/-- **Bulk `mod-IP(a)`-to-Partition (`main.tex:283-372`, `630-635`)** is polynomial-time. -/
theorem computableInPolyTime_rawModIPMatrixToPartition :
    ComputableInPolyTime
      (fun x : ModIPArgs => rawModIPMatrixToPartition x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      encModIPArgs encHMSchedule := by
  have h12 : ComputableInPolyTime (fun x : ModIPArgs => x.1) encModIPArgs
      (encPair (encList encNat) (encList encNat)) := fst _ _
  have hpk : ComputableInPolyTime (fun x : ModIPArgs => x.2.1) encModIPArgs
      (encPair encNat encUnary) := (fst _ _).comp (snd _ _)
  have hm1 := computableInPolyTime_rawPhase1Matrix
  have hbun := computableInPolyTime_rawPhase1Bundles
  have hm2 := computableInPolyTime_rawPhase2Matrix.comp
    ((h12.prod (hpk.prod hm1)).prod hbun)
  exact (computableInPolyTime_rawPhase3Matrix.comp (h12.prod (hpk.prod hm2))).of_enc_eq
    fun _ => rfl

end Papers.arxiv_2501_04859
