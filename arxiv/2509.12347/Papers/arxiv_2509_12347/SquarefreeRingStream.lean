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

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polymorphic Streaming `ComputableInO` Combinators for `2^p` Subset Tables

This module provides reusable `O(|L| · poly(itemSize))` streaming multi-tape Turing machine
combinators (`evens`, `odds`, `unshuffle`, `unshuffle^[p]`, `passOddsList`, `List.map`, `zipTab`)
together with `O*(2^p)` complexity certifications for `popcountTable`, `sqZero`, `sqOne`, `sqNeg`,
and `sqAdd`.

## Main results
- `computableInO_evens_or_odds`, `computableInO_unshuffle`, `computableInO_iterate_unshuffle`,
  `computableInO_passOddsList`, `computableInO_mapList`, `computableInO_zipTab`: polymorphic
  streaming combinators avoiding `O(|L|^2)` list-indexing blowup.
- `computableInO_popcountTable`, `computableInO_sqZero`, `computableInO_sqOne`,
  `computableInO_sqNeg`, `computableInO_sqAdd`: `O*(2^p)` bounds for basic squarefree-ring ops.
-/

public section

namespace Papers.arxiv_2509_12347

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Helper lemmas for `ComputableInO`, encoding lengths, and bit-lengths -/

lemma computableInO_of_bigO {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {t s T S : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) (hT : t ≼ T) (hS : s ≼ S)
    (hl : (fun a => (encOut (f a)).length) ≼ S) : ComputableInO f encIn encOut T S := by
  obtain ⟨k₁, h₁⟩ := hT
  obtain ⟨k₂, h₂⟩ := hS
  obtain ⟨k₃, h₃⟩ := hl
  exact .of_bounds h (k₁ + k₂ + k₃)
    (fun a => (h₁ a).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun a => (h₂ a).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun a => (h₃ a).trans (Nat.mul_le_mul_right _ (by omega)))

lemma length_encList_le_listMax {α : Type} (enc : α ↪ List Bool) (L : List α) :
    (encList enc L).length ≤ 2 * ((L.length + 1) * (listMax (fun a => (enc a).length) L + 1)) := by
  have h := length_encList_le enc L (b := listMax (fun a => (enc a).length) L)
    (fun a ha => le_listMax (f := fun a => (enc a).length) ha)
  nlinarith

lemma length_encNat_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

lemma length_encNat_mod_le (a q : ℕ) : (encNat (a % q)).length ≤ (encNat a).length :=
  length_encNat_mono (Nat.mod_le a q)

lemma length_encNat_add_le (a b : ℕ) :
    (encNat (a + b)).length ≤ max (encNat a).length (encNat b).length + 1 := by
  refine length_encNat_le_of_lt_two_pow ?_
  have ha : a < 2 ^ (encNat a).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self a
  have hb : b < 2 ^ (encNat b).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self b
  have ha' : a < 2 ^ max (encNat a).length (encNat b).length :=
    ha.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb' : b < 2 ^ max (encNat a).length (encNat b).length :=
    hb.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [Nat.pow_succ, Nat.mul_two]
  omega

lemma length_encNat_sum_le (l : List ℕ) {B : ℕ} (hB : ∀ x ∈ l, (encNat x).length ≤ B) :
    (encNat l.sum).length ≤ B + l.length := by
  induction l with
  | nil => simp [encNat_apply]
  | cons a t ih =>
    have ha : (encNat a).length ≤ B := hB a List.mem_cons_self
    have ht : (encNat t.sum).length ≤ B + t.length :=
      ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons, List.length_cons]
    have hadd := length_encNat_add_le a t.sum
    omega

lemma length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_self n

lemma listMax_append {α : Type*} (f : α → ℕ) (l₁ l₂ : List α) :
    listMax f (l₁ ++ l₂) = max (listMax f l₁) (listMax f l₂) := by
  refine le_antisymm ?_ ?_
  · refine listMax_le fun a ha => ?_
    rcases List.mem_append.mp ha with h | h
    · exact (le_listMax (f := f) h).trans (le_max_left _ _)
    · exact (le_listMax (f := f) h).trans (le_max_right _ _)
  · exact max_le
      (listMax_le fun a ha => le_listMax (f := f) (List.mem_append_left l₂ ha))
      (listMax_le fun a ha => le_listMax (f := f) (List.mem_append_right l₁ ha))

lemma list_zipWith_eq_map_zip {α β γ : Type*} (f : α → β → γ) (l₁ : List α) (l₂ : List β) :
    List.zipWith f l₁ l₂ = (l₁.zip l₂).map fun p => f p.1 p.2 := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b t₂ => simp [ih]

private lemma length_encList_evens_add_odds {α : Type*} (enc : α ↪ List Bool) (L : List α) :
    (encList enc (evens L)).length + (encList enc (odds L)).length = (encList enc L).length := by
  match L with
  | [] => simp [evens_nil, odds_nil]
  | [a] => simp [evens_singleton, odds_singleton]
  | a :: b :: rest =>
    have ih := length_encList_evens_add_odds enc rest
    simp only [evens_cons_cons, odds_cons_cons, encList_cons, List.length_append] at ih ⊢
    omega

lemma length_encList_unshuffle {α : Type*} (enc : α ↪ List Bool) (L : List α) :
    (encList enc (unshuffle L)).length = (encList enc L).length := by
  rw [unshuffle_eq_append, encList_append, List.length_append, length_encList_evens_add_odds]

/-! ### Reusable polymorphic streaming combinators (`ComputableInO`) -/

private lemma evens_odds_streamEmit {α : Type*} (enc : α ↪ List Bool) (L : List α) :
    ∀ b : Bool,
      encList enc (if b then evens L else odds L) =
        streamEmit (fun p : Bool × α => !p.1)
          (fun p => encList enc (if p.1 then [p.2] else [])) b L := by
  match L with
  | [] => intro b; cases b <;> simp [evens_nil, odds_nil, streamEmit]
  | [a] => intro b; cases b <;>
      simp [evens_singleton, odds_singleton, streamEmit, encList_cons, encList_nil]
  | a :: b' :: rest =>
    intro b
    have ih := evens_odds_streamEmit enc rest b
    cases b <;>
      simpa [evens_cons_cons, odds_cons_cons, streamEmit, encList_cons, encList_nil] using ih

/-- Polymorphic single-pass streaming `evens` or `odds`. -/
theorem computableInO_evens_or_odds {α : Type} (enc : α ↪ List Bool) (b : Bool) :
    ∃ d, ComputableInO (fun L : List α => if b then evens L else odds L)
      (encList enc) (encList enc)
      (fun L => (L.length + 1) * (listMax (fun a => (enc a).length) L + 1) ^ d)
      (fun L => (L.length + 1) * (listMax (fun a => (enc a).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun p : Bool × α => !p.1) (encPair encBool enc) encBool :=
    (ComputableInDegree.of_finite Bool.not).computableInPolyTime.comp (fst encBool enc)
  have hemit : ComputableInPolyTime (fun p : Bool × α => if p.1 then [p.2] else [])
      (encPair encBool enc) (encList enc) :=
    ComputableInPolyTime.ite (fst encBool enc)
      ((snd encBool enc).cons' (const (encOut := encList enc) []))
      (const (encOut := encList enc) [])
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := enc) (encS := encBool) (encB := enc) (encIn := encPair encBool (encList enc))
    (init := Prod.fst) (elems := Prod.snd) (fun _ => rfl) hnext hemit
    (g := fun p : Bool × List α => if p.1 then evens p.2 else odds p.2)
    (fun p => evens_odds_streamEmit enc p.2 p.1)
    (lMax := fun p => listMax (fun a => (enc a).length) p.2 + 1)
    (fun _ _ _ => by simp [encBool_apply])
    (fun p j hj => (le_listMax (f := fun a => (enc a).length) (List.getElem_mem hj)).trans
      (Nat.le_succ _))
  let D := max d 1
  have hT : (fun p : Bool × List α =>
      c * ((encPair encBool (encList enc) p).length +
        (p.2.length + 1) * (listMax (fun a => (enc a).length) p.2 + 1 + 1) ^ d + 1)) ≼
      fun p => (p.2.length + 1) * (listMax (fun a => (enc a).length) p.2 + 1) ^ D := by
    refine ⟨c * (2 ^ D + 8), fun p => ?_⟩
    dsimp only
    set M := listMax (fun a => (enc a).length) p.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hMD : M ≤ M ^ D := Nat.le_self_pow (by omega) M
    have h1D : 1 ≤ (p.2.length + 1) * M ^ D :=
      Nat.mul_le_mul (Nat.succ_pos _) (Nat.one_le_pow _ _ hM1)
    have hL : (encList enc p.2).length ≤ 2 * ((p.2.length + 1) * M) :=
      length_encList_le_listMax enc p.2
    have hpair : (encPair encBool (encList enc) p).length ≤ 2 * ((p.2.length + 1) * M) + 5 := by
      rw [length_encPair]
      have hb1 : (encBool p.1).length = 1 := by simp [encBool_apply]
      linarith
    have hpow : (M + 1) ^ d ≤ 2 ^ D * M ^ D := by
      calc (M + 1) ^ d ≤ (2 * M) ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 2 ^ d * M ^ d := Nat.mul_pow 2 M d
        _ ≤ 2 ^ D * M ^ D :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (le_max_left d 1))
            (Nat.pow_le_pow_right hM1 (le_max_left d 1))
    have hmul : (p.2.length + 1) * (M + 1) ^ d ≤ 2 ^ D * ((p.2.length + 1) * M ^ D) := by
      calc (p.2.length + 1) * (M + 1) ^ d
          ≤ (p.2.length + 1) * (2 ^ D * M ^ D) := Nat.mul_le_mul_left _ hpow
        _ = 2 ^ D * ((p.2.length + 1) * M ^ D) := by ring
    have h2M : (p.2.length + 1) * M ≤ (p.2.length + 1) * M ^ D := Nat.mul_le_mul_left _ hMD
    have hsum : (encPair encBool (encList enc) p).length + (p.2.length + 1) * (M + 1) ^ d + 1 ≤
        (2 ^ D + 8) * ((p.2.length + 1) * M ^ D + 1) := by
      have h1 : (encPair encBool (encList enc) p).length + (p.2.length + 1) * (M + 1) ^ d + 1 ≤
          2 ^ D * ((p.2.length + 1) * M ^ D) + 8 * ((p.2.length + 1) * M ^ D) := by linarith
      rw [← Nat.add_mul] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    calc c * ((encPair encBool (encList enc) p).length + (p.2.length + 1) * (M + 1) ^ d + 1)
        ≤ c * ((2 ^ D + 8) * ((p.2.length + 1) * M ^ D + 1)) := Nat.mul_le_mul_left c hsum
      _ = c * (2 ^ D + 8) * ((p.2.length + 1) * M ^ D + 1) := by ring
  have hS : (fun p : Bool × List α =>
      c * ((listMax (fun a => (enc a).length) p.2 + 1 + 1) ^ d + 1)) ≼
      fun p => (p.2.length + 1) * (listMax (fun a => (enc a).length) p.2 + 1) ^ D :=
    (BigOLe.of_le fun p => Nat.mul_le_mul_left c (by
      have := Nat.le_mul_of_pos_left ((listMax (fun a => (enc a).length) p.2 + 1 + 1) ^ d)
        (Nat.succ_pos p.2.length)
      linarith)).trans hT
  have hpair := computableInO_of_bigO h hT hS ((BigOLe.of_le h.length_le).trans hT)
  have hwrap : ComputableInO (fun L : List α => (b, L))
      (encList enc) (encPair encBool (encList enc))
      (fun L => (encList enc L).length) (fun L => (encList enc L).length) := by
    have hp := (ComputableInO.const (encIn := encList enc) (encMid := encBool) b).prod
      (ComputableInO.id' (encMid := encList enc))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  refine ⟨D, (hpair.comp hwrap).weaken ?_ ?_⟩
  all_goals
    refine ⟨4, fun L => ?_⟩
    have hL := length_encList_le_listMax enc L
    have hMD : listMax (fun a => (enc a).length) L + 1 ≤
        (listMax (fun a => (enc a).length) L + 1) ^ D := Nat.le_self_pow (by omega) _
    have h2 : (L.length + 1) * (listMax (fun a => (enc a).length) L + 1) ≤
        (L.length + 1) * (listMax (fun a => (enc a).length) L + 1) ^ D :=
      Nat.mul_le_mul_left _ hMD
    dsimp only [Function.comp_def]
    nlinarith

/-- Polymorphic single-pass streaming `unshuffle` (`evens L ++ odds L`). -/
theorem computableInO_unshuffle {α : Type} (enc : α ↪ List Bool) :
    ∃ d, ComputableInO (unshuffle (α := α)) (encList enc) (encList enc)
      (fun L => (L.length + 1) * (listMax (fun a => (enc a).length) L + 1) ^ d)
      (fun L => (L.length + 1) * (listMax (fun a => (enc a).length) L + 1) ^ d) := by
  obtain ⟨d₁, hev⟩ := computableInO_evens_or_odds enc true
  obtain ⟨d₂, hod⟩ := computableInO_evens_or_odds enc false
  let d := max d₁ d₂
  have hcomb := ComputableInO.listAppend' hev hod
  refine ⟨d, hcomb.mono 2 (fun L => ?_) (fun L => ?_)⟩
  all_goals
    set M := listMax (fun a => (enc a).length) L + 1
    have h1 : (L.length + 1) * M ^ d₁ ≤ (L.length + 1) * M ^ d :=
      Nat.mul_le_mul_left (L.length + 1) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d₁ d₂))
    have h2 : (L.length + 1) * M ^ d₂ ≤ (L.length + 1) * M ^ d :=
      Nat.mul_le_mul_left (L.length + 1)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d₁ d₂))
    omega

/-- Iterated streaming `unshuffle^[p] L`. -/
theorem computableInO_iterate_unshuffle {α : Type} (enc : α ↪ List Bool) :
    ∃ d, ComputableInO (fun x : ℕ × List α => unshuffle^[x.1] x.2)
      (encPair encUnary (encList enc)) (encList enc)
      (fun x => (x.2.length + 1) * (x.1 + listMax (fun a => (enc a).length) x.2 + 1) ^ d)
      (fun x => (x.2.length + 1) * (x.1 + listMax (fun a => (enc a).length) x.2 + 1) ^ d) := by
  obtain ⟨d, hun⟩ := computableInO_unshuffle enc
  obtain ⟨Tu, Su, hTu, hSu, huO⟩ := unary_to_binary.exists_computableInO
  obtain ⟨cu, du, hcd⟩ := (hTu.add hSu).exists_le
  have hn_fast := huO.comp (ComputableInO.fst encUnary (encList enc))
  have hinit := ComputableInO.snd encUnary (encList enc)
  have hinv : ∀ (L : List α) (k : ℕ),
      (unshuffle^[k] L).length = L.length ∧
      listMax (fun a => (enc a).length) (unshuffle^[k] L) ≤
        listMax (fun a => (enc a).length) L ∧
      (encList enc (unshuffle^[k] L)).length = (encList enc L).length := by
    intro L k
    induction k with
    | zero => exact ⟨rfl, le_rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(length_unshuffle _).trans ih.1,
        (listMax_le fun a ha => le_listMax (f := fun a => (enc a).length)
          (mem_unshuffle_imp ha)).trans ih.2.1,
        (length_encList_unshuffle enc _).trans ih.2.2⟩
  let R : ℕ × List α → ℕ := fun x =>
    (x.2.length + 1) * (listMax (fun a => (enc a).length) x.2 + 1) ^ d
  let B : ℕ × List α → ℕ := fun x => (encList enc x.2).length
  have hiter := ComputableInO.iterate (γ := ℕ × List α) (β := List α)
    (n := Prod.fst) (init := Prod.snd) (step := unshuffle)
    (R := R) (Q := R) (B := B) hn_fast hinit hun
    (fun x k _ => by
      obtain ⟨hl, hm, _⟩ := hinv x.2 k
      dsimp only [R]; rw [hl]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
    (fun x k _ => by
      obtain ⟨hl, hm, _⟩ := hinv x.2 k
      dsimp only [R]; rw [hl]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
    (fun x k _ => (hinv x.2 k).2.2.le)
  let D := max d du + 3
  refine ⟨D, hiter.weaken ?_ ?_⟩
  all_goals
    refine ⟨cu + 32, fun x => ?_⟩
    dsimp only [Function.comp_def, B]
    set M := x.1 + listMax (fun a => (enc a).length) x.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hpow_le : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have hL_le : (encList enc x.2).length ≤ 2 * ((x.2.length + 1) * M) :=
      (length_encList_le_listMax enc x.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (x.2.length + 1) (by omega)))
    have hpair : (encPair encUnary (encList enc) x).length ≤
        2 * x.1 + 2 * ((x.2.length + 1) * M) + 4 := by
      rw [length_encPair, encUnary_apply, List.length_replicate]
      linarith
    have hTu_le : Tu x.1 ≤ cu * M ^ du := by
      have h1 : Tu x.1 ≤ cu * (x.1 + 1) ^ du := by
        simpa [encUnary_apply] using (Nat.le_add_right (Tu x.1) (Su x.1)).trans (hcd x.1)
      exact h1.trans (Nat.mul_le_mul_left cu (Nat.pow_le_pow_left (by omega) du))
    have hSu_le : Su x.1 ≤ cu * M ^ du := by
      have h1 : Su x.1 ≤ cu * (x.1 + 1) ^ du := by
        simpa [encUnary_apply] using (Nat.le_add_left (Su x.1) (Tu x.1)).trans (hcd x.1)
      exact h1.trans (Nat.mul_le_mul_left cu (Nat.pow_le_pow_left (by omega) du))
    have hR_le : R x ≤ (x.2.length + 1) * M ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    have hnat : (encNat x.1).length ≤ x.1 := length_encNat_le_self x.1
    have hsq : ((encNat x.1).length + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1le : 1 ≤ (x.2.length + 1) * M ^ D :=
      Nat.mul_le_mul (Nat.succ_pos _) (Nat.one_le_pow _ _ hM1)
    have hMdu : M ^ du ≤ (x.2.length + 1) * M ^ D :=
      (hpow_le du (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hMD : M ≤ M ^ D := by simpa only [pow_one] using hpow_le 1 (by omega)
    have hM1D : (x.2.length + 1) * M ≤ (x.2.length + 1) * M ^ D := Nat.mul_le_mul_left _ hMD
    have hMdD : (x.2.length + 1) * M ^ d ≤ (x.2.length + 1) * M ^ D :=
      Nat.mul_le_mul_left _ (hpow_le d (by omega))
    have hprod : (x.1 + 1) * (R x + (encList enc x.2).length + ((encNat x.1).length + 1) ^ 2) ≤
        4 * ((x.2.length + 1) * M ^ D) := by
      have hstep : R x + (encList enc x.2).length + ((encNat x.1).length + 1) ^ 2 ≤
          4 * ((x.2.length + 1) * M ^ (max d 2)) := by
        have hm1 : M ≤ M ^ (max d 2) := by
          simpa only [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ max d 2 by omega)
        have hm2 : M ^ 2 ≤ M ^ (max d 2) := Nat.pow_le_pow_right hM1 (le_max_right d 2)
        have hmd : M ^ d ≤ M ^ (max d 2) := Nat.pow_le_pow_right hM1 (le_max_left d 2)
        have h1 : R x ≤ (x.2.length + 1) * M ^ (max d 2) :=
          hR_le.trans (Nat.mul_le_mul_left _ hmd)
        have h2 : (encList enc x.2).length ≤ 2 * ((x.2.length + 1) * M ^ (max d 2)) := by
          have := Nat.mul_le_mul_left (x.2.length + 1) hm1
          linarith
        have h3 : ((encNat x.1).length + 1) ^ 2 ≤ (x.2.length + 1) * M ^ (max d 2) :=
          hsq.trans (hm2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
        linarith
      calc (x.1 + 1) * (R x + (encList enc x.2).length + ((encNat x.1).length + 1) ^ 2)
          ≤ M * (4 * ((x.2.length + 1) * M ^ (max d 2))) :=
            Nat.mul_le_mul (by omega) hstep
        _ = 4 * ((x.2.length + 1) * M ^ (max d 2 + 1)) := by rw [Nat.pow_succ]; ring
        _ ≤ 4 * ((x.2.length + 1) * M ^ D) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (hpow_le (max d 2 + 1) (by omega)))
    have hM_le : M ≤ (x.2.length + 1) * M ^ D :=
      hMD.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hTu_D : Tu x.1 ≤ cu * ((x.2.length + 1) * M ^ D) :=
      hTu_le.trans (Nat.mul_le_mul_left cu hMdu)
    have hSu_D : Su x.1 ≤ cu * ((x.2.length + 1) * M ^ D) :=
      hSu_le.trans (Nat.mul_le_mul_left cu hMdu)
    have hx1 : x.1 ≤ M := by omega
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [Nat.add_mul cu 32]
    linarith

private def pairStreamFrom {P α β : Type*} (f : P × α × α → β) :
    Option α → P → List α → List β
  | none, _, [] => []
  | none, par, a :: rest => pairStreamFrom f (some a) par rest
  | some _, _, [] => []
  | some a, par, b :: rest => f (par, a, b) :: pairStreamFrom f none par rest

private lemma pairStreamFrom_none_eq {P α β : Type*} (f : P × α × α → β)
    (par : P) (L : List α) :
    pairStreamFrom f none par L = passOddsList (fun a b => f (par, a, b)) L := by
  match L with
  | [] => simp [pairStreamFrom, passOddsList_nil]
  | [_] => simp [pairStreamFrom, passOddsList_singleton]
  | a :: b :: rest =>
    simp [pairStreamFrom, passOddsList_cons_cons, pairStreamFrom_none_eq f par rest]

private lemma pairStreamFrom_streamEmit {P α β : Type*}
    (encB : β ↪ List Bool) (f : P × α × α → β) (o : Option α) (par : P) (L : List α) :
    encList encB (pairStreamFrom f o par L) =
      streamEmit
        (fun q : (P × Option α) × α => (q.1.1, q.1.2.elim (some q.2) fun _ => none))
        (fun q => encList encB (q.1.2.elim [] fun a => [f (q.1.1, a, q.2)]))
        (par, o) L := by
  induction L generalizing o with
  | nil => cases o <;> simp [pairStreamFrom, streamEmit]
  | cons x rest ih =>
    cases o with
    | none => simpa [pairStreamFrom, streamEmit] using ih (some x)
    | some a =>
      simp only [pairStreamFrom, streamEmit, Option.elim_some, encList_cons, encList_nil,
        List.append_nil, ih none]

private lemma streamState_pairStream_mem {P α : Type*} (L : List α) (j : ℕ)
    (par : P) (o : Option α) :
    let step : (P × Option α) × α → P × Option α :=
      fun q => (q.1.1, q.1.2.elim (some q.2) fun _ => none)
    (streamState (par, o) step L j).1 = par ∧
    ((streamState (par, o) step L j).2 = none ∨
     (streamState (par, o) step L j).2 = o ∨
     ∃ a ∈ L, (streamState (par, o) step L j).2 = some a) := by
  have htake : ∀ xs : List α, xs ⊆ L → ∀ s : Option α,
      let f : P × Option α → α → P × Option α :=
        fun st a => (st.1, st.2.elim (some a) fun _ => none)
      (xs.foldl f (par, s)).1 = par ∧
      ((xs.foldl f (par, s)).2 = none ∨ (xs.foldl f (par, s)).2 = s ∨
        ∃ a ∈ L, (xs.foldl f (par, s)).2 = some a) := by
    intro xs hsub s
    induction xs generalizing s with
    | nil => exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    | cons a xs ih =>
      simp only [List.foldl_cons]
      have ha : a ∈ L := hsub List.mem_cons_self
      have hsub' : xs ⊆ L := fun z hz => hsub (List.mem_cons_of_mem _ hz)
      cases s with
      | none =>
        obtain ⟨h1, h2⟩ := ih hsub' (some a)
        exact ⟨h1, h2.imp_right fun h => h.elim (fun h => Or.inr ⟨a, ha, h⟩) Or.inr⟩
      | some _ =>
        obtain ⟨h1, h2⟩ := ih hsub' none
        exact ⟨h1, h2.elim Or.inl fun h => h.elim Or.inl (Or.inr ∘ Or.inr)⟩
  exact htake (L.take j) (List.take_subset j L) o

/-- Polymorphic single-pass streaming `passOddsList` with parameter `par : P`. -/
theorem computableInO_passOddsList {P α β : Type} (encP : P ↪ List Bool)
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    {f : P × α × α → β}
    (hf : ComputableInPolyTime f (encPair encP (encPair encA encA)) encB) :
    ∃ d, ComputableInO (fun q : P × List α => passOddsList (fun a b => f (q.1, a, b)) q.2)
      (encPair encP (encList encA)) (encList encB)
      (fun q => (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  let encS := encPair encP (encOption encA)
  have hnext : ComputableInPolyTime
      (fun q : (P × Option α) × α => (q.1.1, q.1.2.elim (some q.2) fun _ => none))
      (encPair encS encA) encS := by
    refine ((fst encP (encOption encA)).comp (fst encS encA)).prod ?_
    exact optionElimWithInput ((snd encP (encOption encA)).comp (fst encS encA))
      ((optionSome encA).comp (snd encS encA))
      (const (encIn := encPair (encPair encS encA) encA) (encOut := encOption encA) none)
  have hemit : ComputableInPolyTime
      (fun q : (P × Option α) × α => q.1.2.elim ([] : List β) fun a => [f (q.1.1, a, q.2)])
      (encPair encS encA) (encList encB) := by
    refine optionElimWithInput ((snd encP (encOption encA)).comp (fst encS encA))
      (const (encIn := encPair encS encA) (encOut := encList encB) []) ?_
    have hpar : ComputableInPolyTime (fun q : ((P × Option α) × α) × α => q.1.1.1)
        (encPair (encPair encS encA) encA) encP :=
      (fst encP (encOption encA)).comp ((fst encS encA).comp (fst _ _))
    have ha : ComputableInPolyTime (fun q : ((P × Option α) × α) × α => q.2)
        (encPair (encPair encS encA) encA) encA := snd _ _
    have hb : ComputableInPolyTime (fun q : ((P × Option α) × α) × α => q.1.2)
        (encPair (encPair encS encA) encA) encA := (snd encS encA).comp (fst _ _)
    exact (hf.comp (hpar.prod (ha.prod hb))).cons' (const (encOut := encList encB) [])
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encA) (encS := encS) (encB := encB) (encIn := encPair encS (encList encA))
    (init := Prod.fst) (elems := Prod.snd) (fun _ => rfl) hnext hemit
    (g := fun q : (P × Option α) × List α => pairStreamFrom f q.1.2 q.1.1 q.2)
    (fun q => pairStreamFrom_streamEmit encB f q.1.2 q.1.1 q.2)
    (lMax := fun q => 2 * (encP q.1.1).length + 2 * (encOption encA q.1.2).length +
      listMax (fun a => (encA a).length) q.2 + 4)
    (fun q j _ => by
      obtain ⟨h1, h2⟩ := streamState_pairStream_mem q.2 j q.1.1 q.1.2
      rw [length_encPair, h1]
      rcases h2 with h2 | h2 | ⟨a, ha, h2⟩
      · rw [h2]; simp; omega
      · rw [h2]; omega
      · rw [h2, encOption_some, List.length_cons]
        have := le_listMax (f := fun a => (encA a).length) ha
        omega)
    (fun q j hj => (le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      (by omega))
  let D := max d 1
  have hT : (fun q : (P × Option α) × List α =>
      c * ((encPair encS (encList encA) q).length +
        (q.2.length + 1) * (2 * (encP q.1.1).length + 2 * (encOption encA q.1.2).length +
          listMax (fun a => (encA a).length) q.2 + 4 + 1) ^ d + 1)) ≼
      fun q => (q.2.length + 1) * ((encP q.1.1).length + (encOption encA q.1.2).length +
        listMax (fun a => (encA a).length) q.2 + 1) ^ D := by
    refine ⟨c * (5 ^ D + 12), fun q => ?_⟩
    dsimp only
    set M := (encP q.1.1).length + (encOption encA q.1.2).length +
      listMax (fun a => (encA a).length) q.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hMD : M ≤ M ^ D := Nat.le_self_pow (by omega) M
    have h1D : 1 ≤ (q.2.length + 1) * M ^ D :=
      Nat.mul_le_mul (Nat.succ_pos _) (Nat.one_le_pow _ _ hM1)
    have hL : (encList encA q.2).length ≤ 2 * ((q.2.length + 1) * M) :=
      (length_encList_le_listMax encA q.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (q.2.length + 1) (by omega)))
    have hpair : (encPair encS (encList encA) q).length ≤
        4 * M + 2 * ((q.2.length + 1) * M) + 4 := by
      simp only [encS, length_encPair]
      have h1 : (encP q.1.1).length + (encOption encA q.1.2).length ≤ M := by omega
      linarith
    have hpow : (2 * (encP q.1.1).length + 2 * (encOption encA q.1.2).length +
        listMax (fun a => (encA a).length) q.2 + 4 + 1) ^ d ≤ 5 ^ D * M ^ D := by
      calc _ ≤ (5 * M) ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 5 ^ d * M ^ d := Nat.mul_pow 5 M d
        _ ≤ 5 ^ D * M ^ D :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (le_max_left d 1))
            (Nat.pow_le_pow_right hM1 (le_max_left d 1))
    have hmul : (q.2.length + 1) * (2 * (encP q.1.1).length + 2 * (encOption encA q.1.2).length +
        listMax (fun a => (encA a).length) q.2 + 4 + 1) ^ d ≤
        5 ^ D * ((q.2.length + 1) * M ^ D) := by
      calc _ ≤ (q.2.length + 1) * (5 ^ D * M ^ D) := Nat.mul_le_mul_left _ hpow
        _ = 5 ^ D * ((q.2.length + 1) * M ^ D) := by ring
    have h2M : (q.2.length + 1) * M ≤ (q.2.length + 1) * M ^ D := Nat.mul_le_mul_left _ hMD
    have hM_le : M ≤ (q.2.length + 1) * M ^ D :=
      hMD.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hsum : (encPair encS (encList encA) q).length +
        (q.2.length + 1) * (2 * (encP q.1.1).length + 2 * (encOption encA q.1.2).length +
          listMax (fun a => (encA a).length) q.2 + 4 + 1) ^ d + 1 ≤
        (5 ^ D + 12) * ((q.2.length + 1) * M ^ D + 1) := by
      have h1 : (encPair encS (encList encA) q).length +
          (q.2.length + 1) * (2 * (encP q.1.1).length + 2 * (encOption encA q.1.2).length +
            listMax (fun a => (encA a).length) q.2 + 4 + 1) ^ d + 1 ≤
          5 ^ D * ((q.2.length + 1) * M ^ D) + 12 * ((q.2.length + 1) * M ^ D) := by linarith
      rw [← Nat.add_mul] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    calc c * _ ≤ c * ((5 ^ D + 12) * ((q.2.length + 1) * M ^ D + 1)) := Nat.mul_le_mul_left c hsum
      _ = c * (5 ^ D + 12) * ((q.2.length + 1) * M ^ D + 1) := by ring
  have hS : (fun q : (P × Option α) × List α =>
      c * ((2 * (encP q.1.1).length + 2 * (encOption encA q.1.2).length +
        listMax (fun a => (encA a).length) q.2 + 4 + 1) ^ d + 1)) ≼
      fun q => (q.2.length + 1) * ((encP q.1.1).length + (encOption encA q.1.2).length +
        listMax (fun a => (encA a).length) q.2 + 1) ^ D :=
    (BigOLe.of_le fun q => Nat.mul_le_mul_left c (by
      have := Nat.le_mul_of_pos_left
        ((2 * (encP q.1.1).length + 2 * (encOption encA q.1.2).length +
          listMax (fun a => (encA a).length) q.2 + 4 + 1) ^ d)
        (Nat.succ_pos q.2.length)
      linarith)).trans hT
  have haux := computableInO_of_bigO h hT hS ((BigOLe.of_le h.length_le).trans hT)
  have hwrap : ComputableInO (fun q : P × List α => ((q.1, (none : Option α)), q.2))
      (encPair encP (encList encA)) (encPair encS (encList encA))
      (fun q => (encPair encP (encList encA) q).length)
      (fun q => (encPair encP (encList encA) q).length) := by
    have hp := ((ComputableInO.fst encP (encList encA)).prod
      (ComputableInO.const (encIn := encPair encP (encList encA))
        (encMid := encOption encA) (none : Option α))).prod
      (ComputableInO.snd encP (encList encA))
    refine hp.mono 3 (fun q => ?_) (fun q => ?_)
    all_goals simp only [length_encPair]; omega
  have hcomp := (haux.comp hwrap).of_enc_eq (g := fun q : P × List α =>
    passOddsList (fun a b => f (q.1, a, b)) q.2) (fun q =>
      congrArg (encList encB) (pairStreamFrom_none_eq f q.1 q.2).symm)
  refine ⟨D, hcomp.weaken ?_ ?_⟩
  all_goals
    refine ⟨8, fun q => ?_⟩
    simp only [encOption_none, List.length_nil, add_zero]
    set M := (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hMD : M ≤ M ^ D := Nat.le_self_pow (by omega) M
    have hL : (encList encA q.2).length ≤ 2 * ((q.2.length + 1) * M) :=
      (length_encList_le_listMax encA q.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (q.2.length + 1) (by omega)))
    have hpair : (encPair encP (encList encA) q).length ≤
        2 * M + 2 * ((q.2.length + 1) * M) + 2 := by
      rw [length_encPair]
      have h1 : (encP q.1).length ≤ M := by omega
      linarith
    have h2M : (q.2.length + 1) * M ≤ (q.2.length + 1) * M ^ D := Nat.mul_le_mul_left _ hMD
    have hM_le : M ≤ (q.2.length + 1) * M ^ D :=
      hMD.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h1D : 1 ≤ (q.2.length + 1) * M ^ D :=
      Nat.mul_le_mul (Nat.succ_pos _) (Nat.one_le_pow _ _ hM1)
    linarith

/-- Polymorphic single-pass streaming `List.map` with parameter `par : P`. -/
theorem computableInO_mapList {P α β : Type} (encP : P ↪ List Bool)
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    {f : P × α → β} (hf : ComputableInPolyTime f (encPair encP encA) encB) :
    ∃ d, ComputableInO (fun q : P × List α => q.2.map fun a => f (q.1, a))
      (encPair encP (encList encA)) (encList encB)
      (fun q => (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : P × α => q.1) (encPair encP encA) encP :=
    fst encP encA
  have hemit : ComputableInPolyTime (fun q : P × α => [f q]) (encPair encP encA) (encList encB) :=
    hf.cons' (const (encOut := encList encB) [])
  have hstream : ∀ (par : P) (L : List α),
      encList encB (L.map fun a => f (par, a)) =
        streamEmit (fun q : P × α => q.1) (fun q => encList encB [f q]) par L := by
    intro par L
    induction L with
    | nil => rfl
    | cons a rest ih => simp [streamEmit, encList_cons, encList_nil, ih]
  have hst : ∀ (par : P) (L : List α) (j : ℕ),
      streamState par (fun q : P × α => q.1) L j = par := by
    intro par L j
    have : ∀ xs : List α, xs.foldl (fun st (_ : α) => st) par = par := by
      intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih
    exact this (L.take j)
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encA) (encS := encP) (encB := encB) (encIn := encPair encP (encList encA))
    (init := Prod.fst) (elems := Prod.snd) (fun _ => rfl) hnext hemit
    (g := fun q : P × List α => q.2.map fun a => f (q.1, a))
    (fun q => hstream q.1 q.2)
    (lMax := fun q => (encP q.1).length + listMax (fun a => (encA a).length) q.2)
    (fun q j _ => by rw [hst]; omega)
    (fun q j hj => (le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      (by omega))
  let D := max d 1
  have hT : (fun q : P × List α =>
      c * ((encPair encP (encList encA) q).length +
        (q.2.length + 1) * ((encP q.1).length +
          listMax (fun a => (encA a).length) q.2 + 1) ^ d + 1)) ≼
      fun q => (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ D := by
    refine ⟨c * 8, fun q => ?_⟩
    dsimp only
    set M := (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hMD : M ≤ M ^ D := Nat.le_self_pow (by omega) M
    have hMdD : M ^ d ≤ M ^ D := Nat.pow_le_pow_right hM1 (le_max_left d 1)
    have hL : (encList encA q.2).length ≤ 2 * ((q.2.length + 1) * M) :=
      (length_encList_le_listMax encA q.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (q.2.length + 1) (by omega)))
    have hpair : (encPair encP (encList encA) q).length ≤
        2 * M + 2 * ((q.2.length + 1) * M) + 2 := by
      rw [length_encPair]
      have h1 : (encP q.1).length ≤ M := by omega
      linarith
    have h1 : (q.2.length + 1) * M ^ d ≤ (q.2.length + 1) * M ^ D := Nat.mul_le_mul_left _ hMdD
    have h2 : (q.2.length + 1) * M ≤ (q.2.length + 1) * M ^ D := Nat.mul_le_mul_left _ hMD
    have h3 : M ≤ (q.2.length + 1) * M ^ D := hMD.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h4 : 1 ≤ (q.2.length + 1) * M ^ D :=
      Nat.mul_le_mul (Nat.succ_pos _) (Nat.one_le_pow _ _ hM1)
    have hsum : (encPair encP (encList encA) q).length + (q.2.length + 1) * M ^ d + 1 ≤
        8 * ((q.2.length + 1) * M ^ D + 1) := by linarith
    calc c * _ ≤ c * (8 * ((q.2.length + 1) * M ^ D + 1)) := Nat.mul_le_mul_left c hsum
      _ = c * 8 * ((q.2.length + 1) * M ^ D + 1) := by ring
  have hS : (fun q : P × List α =>
      c * (((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d + 1)) ≼
      fun q => (q.2.length + 1) *
        ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ D :=
    (BigOLe.of_le fun q => Nat.mul_le_mul_left c (by
      have := Nat.le_mul_of_pos_left
        (((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
        (Nat.succ_pos q.2.length)
      linarith)).trans hT
  exact ⟨D, computableInO_of_bigO h hT hS ((BigOLe.of_le h.length_le).trans hT)⟩

/-- Polymorphic streaming `zipTab f` (`passOddsList (f par) (unshuffle^[p] (a ++ b))`). -/
theorem computableInO_zipTab {P α β : Type} (encP : P ↪ List Bool)
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    {f : P × α × α → β}
    (hf : ComputableInPolyTime f (encPair encP (encPair encA encA)) encB) :
    ∃ d, ComputableInO
      (fun x : (P × ℕ) × (List α × List α) => zipTab (fun a b => f (x.1.1, a, b)) x.1.2 x.2.1 x.2.2)
      (encPair (encPair encP encUnary) (encPair (encList encA) (encList encA))) (encList encB)
      (fun x => (x.2.1.length + x.2.2.length + 1) *
        (x.1.2 + (encP x.1.1).length + listMax (fun a => (encA a).length) x.2.1 +
          listMax (fun a => (encA a).length) x.2.2 + 1) ^ d)
      (fun x => (x.2.1.length + x.2.2.length + 1) *
        (x.1.2 + (encP x.1.1).length + listMax (fun a => (encA a).length) x.2.1 +
          listMax (fun a => (encA a).length) x.2.2 + 1) ^ d) := by
  obtain ⟨du, hun⟩ := computableInO_iterate_unshuffle encA
  obtain ⟨dp, hpo⟩ := computableInO_passOddsList encP encA encB hf
  let encL := encPair (encList encA) (encList encA)
  let encIn := encPair (encPair encP encUnary) encL
  have hpar := (ComputableInO.fst encP encUnary).comp
    (ComputableInO.fst (encPair encP encUnary) encL)
  have hp := (ComputableInO.snd encP encUnary).comp
    (ComputableInO.fst (encPair encP encUnary) encL)
  have ha := (ComputableInO.fst (encList encA) (encList encA)).comp
    (ComputableInO.snd (encPair encP encUnary) encL)
  have hb := (ComputableInO.snd (encList encA) (encList encA)).comp
    (ComputableInO.snd (encPair encP encUnary) encL)
  have happ := ComputableInO.listAppend' ha hb
  have hshuf := hun.comp (hp.prod happ)
  have hfull := hpo.comp (hpar.prod hshuf)
  let D := max du dp + 1
  refine ⟨D, hfull.weaken ?_ ?_⟩
  all_goals
    refine ⟨128, fun x => ?_⟩
    have hlen_shuf : (unshuffle^[x.1.2] (x.2.1 ++ x.2.2)).length = x.2.1.length + x.2.2.length := by
      rw [length_iterate_unshuffle, List.length_append]
    simp only [Function.comp_def, List.length_append, hlen_shuf]
    set L := x.2.1.length + x.2.2.length + 1
    set M := x.1.2 + (encP x.1.1).length + listMax (fun a => (encA a).length) x.2.1 +
      listMax (fun a => (encA a).length) x.2.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hMD : M ≤ M ^ D := Nat.le_self_pow (by omega) M
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have h1D : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow _ _ hM1)
    have hLa : (encList encA x.2.1).length ≤ 2 * (L * M) :=
      (length_encList_le_listMax encA x.2.1).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega)))
    have hLb : (encList encA x.2.2).length ≤ 2 * (L * M) :=
      (length_encList_le_listMax encA x.2.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega)))
    have hpair1 : (encPair encP encUnary x.1).length ≤ 2 * M + 2 := by
      rw [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hpair2 : (encPair (encList encA) (encList encA) x.2).length ≤ 6 * (L * M) + 1 := by
      rw [length_encPair]; linarith
    have hin : (encPair (encPair encP encUnary) encL x).length ≤ 4 * M + 6 * (L * M) + 6 := by
      rw [length_encPair]; dsimp only [encL]; linarith
    have hmax_app : listMax (fun a => (encA a).length) (x.2.1 ++ x.2.2) ≤
        listMax (fun a => (encA a).length) x.2.1 + listMax (fun a => (encA a).length) x.2.2 := by
      rw [listMax_append]; omega
    have hmax_shuf : listMax (fun a => (encA a).length) (unshuffle^[x.1.2] (x.2.1 ++ x.2.2)) ≤
        listMax (fun a => (encA a).length) x.2.1 + listMax (fun a => (encA a).length) x.2.2 :=
      (listMax_le fun a ha => le_listMax (f := fun a => (encA a).length)
        (mem_iterate_unshuffle_imp ha)).trans hmax_app
    have hdu : (x.1.2 + listMax (fun a => (encA a).length) (x.2.1 ++ x.2.2) + 1) ^ du ≤ M ^ D :=
      (Nat.pow_le_pow_left (by omega) du).trans (Nat.pow_le_pow_right hM1 (by omega))
    have hdp : ((encP x.1.1).length +
        listMax (fun a => (encA a).length) (unshuffle^[x.1.2] (x.2.1 ++ x.2.2)) + 1) ^ dp ≤
        M ^ D :=
      (Nat.pow_le_pow_left (by omega) dp).trans (Nat.pow_le_pow_right hM1 (by omega))
    have hLM : L * M ≤ L * M ^ D := Nat.mul_le_mul_left L hMD
    have hM_le : M ≤ L * M ^ D := hMD.trans (Nat.le_mul_of_pos_left _ hL1)
    have h1 : L * (x.1.2 + listMax (fun a => (encA a).length) (x.2.1 ++ x.2.2) + 1) ^ du ≤
        L * M ^ D := Nat.mul_le_mul_left L hdu
    have h2 : L * ((encP x.1.1).length +
        listMax (fun a => (encA a).length) (unshuffle^[x.1.2] (x.2.1 ++ x.2.2)) + 1) ^ dp ≤
        L * M ^ D := Nat.mul_le_mul_left L hdp
    linarith

/-! ### Streaming complexity of `popcountTable`, `sqZero`, `sqOne`, `sqNeg`, `sqAdd` -/

/-- `popcountTable p` is computable in `O(2^p · (p + 1)^d)` time and space. -/
theorem computableInO_popcountTable :
    ∃ d, ComputableInO popcountTable encUnary (encList encNat)
      (fun p => 2 ^ p * (p + 1) ^ d) (fun p => 2 ^ p * (p + 1) ^ d) := by
  have hinc : ComputableInPolyTime (fun q : Unit × ℕ => q.2 + 1) (encPair encUnit encNat) encNat :=
    binary_add' (snd encUnit encNat) (const 1)
  obtain ⟨dm, hmap⟩ := computableInO_mapList encUnit encNat encNat hinc
  have hwrap : ComputableInO (fun L : List ℕ => ((), L))
      (encList encNat) (encPair encUnit (encList encNat))
      (fun L => (encList encNat L).length) (fun L => (encList encNat L).length) := by
    have hp := (ComputableInO.const (encIn := encList encNat) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encNat))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  have hstep_raw := ComputableInO.listAppend'
    (ComputableInO.id' (encMid := encList encNat)) (hmap.comp hwrap)
  let ds := max dm 1
  have hstep : ComputableInO popcountStep (encList encNat) (encList encNat)
      (fun L => (L.length + 1) * (listMax (fun n => (encNat n).length) L + 1) ^ ds)
      (fun L => (L.length + 1) * (listMax (fun n => (encNat n).length) L + 1) ^ ds) := by
    refine hstep_raw.weaken ?_ ?_
    all_goals
      refine ⟨8, fun L => ?_⟩
      simp only [encUnit_apply, List.length_nil, zero_add]
      set M := listMax (fun n => (encNat n).length) L + 1
      have hM1 : 1 ≤ M := Nat.succ_pos _
      have hL : (encList encNat L).length ≤ 2 * ((L.length + 1) * M) :=
        length_encList_le_listMax encNat L
      have h1 : (L.length + 1) * M ≤ (L.length + 1) * M ^ ds :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) M)
      have h2 : (L.length + 1) * M ^ dm ≤ (L.length + 1) * M ^ ds :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_left dm 1))
      linarith
  obtain ⟨Tu, Su, hTu, hSu, huO⟩ := unary_to_binary.exists_computableInO
  obtain ⟨cu, du, hcd⟩ := (hTu.add hSu).exists_le
  have hinv : ∀ k : ℕ, (popcountStep^[k] [0]).length = 2 ^ k ∧
      ∀ x ∈ popcountStep^[k] [0], x ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', popcountStep_eq_append]
      refine ⟨by rw [List.length_append, List.length_map, ih.1, Nat.pow_succ, Nat.mul_two],
        fun x hx => ?_⟩
      rcases List.mem_append.mp hx with h | h
      · exact (ih.2 x h).trans (Nat.le_succ k)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact Nat.succ_le_succ (ih.2 y hy)
  let R : ℕ → ℕ := fun p => (2 ^ p + 1) * (p + 1) ^ ds
  let B : ℕ → ℕ := fun p => 2 ^ p * (2 * p + 1)
  have hiter := ComputableInO.iterate (γ := ℕ) (β := List ℕ)
    (n := id) (init := fun _ => [0]) (step := popcountStep) (R := R) (Q := R) (B := B)
    huO (ComputableInO.const [0]) hstep
    (fun p k hk => by
      obtain ⟨hlen, hmem⟩ := hinv k
      have hmax : listMax (fun n => (encNat n).length) (popcountStep^[k] [0]) ≤ p :=
        listMax_le fun x hx => (length_encNat_le_self x).trans ((hmem x hx).trans hk)
      dsimp only [R]; rw [hlen]
      exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hk) 1)
        (Nat.pow_le_pow_left (by omega) ds))
    (fun p k hk => by
      obtain ⟨hlen, hmem⟩ := hinv k
      have hmax : listMax (fun n => (encNat n).length) (popcountStep^[k] [0]) ≤ p :=
        listMax_le fun x hx => (length_encNat_le_self x).trans ((hmem x hx).trans hk)
      dsimp only [R]; rw [hlen]
      exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hk) 1)
        (Nat.pow_le_pow_left (by omega) ds))
    (fun p k hk => by
      obtain ⟨hlen, hmem⟩ := hinv k
      have h := length_encList_le encNat (popcountStep^[k] [0]) (b := p)
        (fun x hx => (length_encNat_le_self x).trans ((hmem x hx).trans hk))
      rw [hlen] at h
      exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)))
  let D := max ds du + 3
  refine ⟨D, hiter.weaken ?_ ?_⟩
  all_goals
    refine ⟨cu + 16, fun p => ?_⟩
    have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hTu_le : Tu p ≤ cu * (p + 1) ^ du := by
      simpa [encUnary_apply] using (Nat.le_add_right (Tu p) (Su p)).trans (hcd p)
    have hSu_le : Su p ≤ cu * (p + 1) ^ du := by
      simpa [encUnary_apply] using (Nat.le_add_left (Su p) (Tu p)).trans (hcd p)
    have hpow_le : ∀ e ≤ D, (p + 1) ^ e ≤ (p + 1) ^ D := fun e he =>
      Nat.pow_le_pow_right (Nat.succ_pos _) he
    have hnat : (encNat p).length ≤ p := length_encNat_le_self p
    have hR : R p ≤ 2 * (2 ^ p * (p + 1) ^ ds) := by
      dsimp only [R]; nlinarith [Nat.one_le_pow ds (p + 1) (Nat.succ_pos _)]
    have hB : B p ≤ 2 * (2 ^ p * (p + 1)) := by dsimp only [B]; nlinarith
    have hsq : ((encNat p).length + 1) ^ 2 ≤ 2 ^ p * (p + 1) ^ 2 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.le_mul_of_pos_left _ h2p)
    have hprod : (p + 1) * (R p + B p + ((encNat p).length + 1) ^ 2) ≤
        5 * (2 ^ p * (p + 1) ^ D) := by
      have hds2 : R p + B p + ((encNat p).length + 1) ^ 2 ≤
          5 * (2 ^ p * (p + 1) ^ max ds 2) := by
        have h1 : (p + 1) ^ ds ≤ (p + 1) ^ max ds 2 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ds 2)
        have h2 : p + 1 ≤ (p + 1) ^ max ds 2 := by
          simpa only [pow_one] using
            Nat.pow_le_pow_right (Nat.succ_pos _) (show 1 ≤ max ds 2 by omega)
        have h3 : (p + 1) ^ 2 ≤ (p + 1) ^ max ds 2 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ds 2)
        have hm1 := Nat.mul_le_mul_left (2 ^ p) h1
        have hm2 := Nat.mul_le_mul_left (2 ^ p) h2
        have hm3 := Nat.mul_le_mul_left (2 ^ p) h3
        linarith
      calc (p + 1) * (R p + B p + ((encNat p).length + 1) ^ 2)
          ≤ (p + 1) * (5 * (2 ^ p * (p + 1) ^ max ds 2)) := Nat.mul_le_mul_left _ hds2
        _ = 5 * (2 ^ p * (p + 1) ^ (max ds 2 + 1)) := by rw [Nat.pow_succ]; ring
        _ ≤ 5 * (2 ^ p * (p + 1) ^ D) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ (hpow_le (max ds 2 + 1) (by omega)))
    have hdu : (p + 1) ^ du ≤ 2 ^ p * (p + 1) ^ D :=
      (hpow_le du (by omega)).trans (Nat.le_mul_of_pos_left _ h2p)
    have hp1_pow : p + 1 ≤ (p + 1) ^ D := by simpa only [pow_one] using hpow_le 1 (by omega)
    have hp1 : p + 1 ≤ 2 ^ p * (p + 1) ^ D := hp1_pow.trans (Nat.le_mul_of_pos_left _ h2p)
    have hR' : R p ≤ 2 * (2 ^ p * (p + 1) ^ D) :=
      hR.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hpow_le ds (by omega))))
    have hB' : B p ≤ 2 * (2 ^ p * (p + 1) ^ D) :=
      hB.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hp1_pow))
    simp only [id_eq, encUnary_apply, List.length_replicate] at *
    nlinarith

/-- `sqZero p` is computable in `O(2^p · (p + 1)^d)` time and space. -/
theorem computableInO_sqZero :
    ∃ d, ComputableInO sqZero encUnary (encList encNat)
      (fun p => 2 ^ p * (p + 1) ^ d) (fun p => 2 ^ p * (p + 1) ^ d) := by
  have hstep : ComputableInO (fun L : List ℕ => L ++ L) (encList encNat) (encList encNat)
      (fun L => (encList encNat L).length) (fun L => (encList encNat L).length) :=
    (ComputableInO.listAppend' (ComputableInO.id' (encMid := encList encNat))
      (ComputableInO.id' (encMid := encList encNat))).mono 2
      (fun _ => by omega) (fun _ => by omega)
  obtain ⟨Tu, Su, hTu, hSu, huO⟩ := unary_to_binary.exists_computableInO
  obtain ⟨cu, du, hcd⟩ := (hTu.add hSu).exists_le
  have hlen : ∀ k : ℕ, (encList encNat ((fun L : List ℕ => L ++ L)^[k] [0])).length = 2 ^ k := by
    intro k
    induction k with
    | zero => simp [encList_cons, encList_nil, encNat_apply, Turing.MultiTapeTM.frame]
    | succ k ih => rw [Function.iterate_succ_apply', encList_append, List.length_append, ih,
        Nat.pow_succ, Nat.mul_two]
  have hiter := ComputableInO.iterate (γ := ℕ) (β := List ℕ)
    (n := id) (init := fun _ => [0]) (step := fun L : List ℕ => L ++ L)
    (R := fun p => 2 ^ p) (Q := fun p => 2 ^ p) (B := fun p => 2 ^ p)
    huO (ComputableInO.const [0]) hstep
    (fun p k hk => by rw [hlen]; exact Nat.pow_le_pow_right (by decide) hk)
    (fun p k hk => by rw [hlen]; exact Nat.pow_le_pow_right (by decide) hk)
    (fun p k hk => by rw [hlen]; exact Nat.pow_le_pow_right (by decide) hk)
  let D := du + 3
  refine ⟨D, hiter.weaken ?_ ?_⟩
  all_goals
    refine ⟨cu + 16, fun p => ?_⟩
    have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hTu_le : Tu p ≤ cu * (p + 1) ^ du := by
      simpa [encUnary_apply] using (Nat.le_add_right (Tu p) (Su p)).trans (hcd p)
    have hSu_le : Su p ≤ cu * (p + 1) ^ du := by
      simpa [encUnary_apply] using (Nat.le_add_left (Su p) (Tu p)).trans (hcd p)
    have hpow : ∀ e ≤ D, (p + 1) ^ e ≤ (p + 1) ^ D := fun e he =>
      Nat.pow_le_pow_right (Nat.succ_pos _) he
    have hnat : (encNat p).length ≤ p := length_encNat_le_self p
    have hsq : ((encNat p).length + 1) ^ 2 ≤ (p + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hprod : (p + 1) * (2 ^ p + 2 ^ p + ((encNat p).length + 1) ^ 2) ≤
        3 * (2 ^ p * (p + 1) ^ D) := by
      have h1 : 2 ^ p + 2 ^ p + ((encNat p).length + 1) ^ 2 ≤ 3 * (2 ^ p * (p + 1) ^ 2) := by
        have := Nat.one_le_pow 2 (p + 1) (Nat.succ_pos _)
        nlinarith
      calc (p + 1) * (2 ^ p + 2 ^ p + ((encNat p).length + 1) ^ 2)
          ≤ (p + 1) * (3 * (2 ^ p * (p + 1) ^ 2)) := Nat.mul_le_mul_left _ h1
        _ = 3 * (2 ^ p * (p + 1) ^ 3) := by ring
        _ ≤ 3 * (2 ^ p * (p + 1) ^ D) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (hpow 3 (by omega)))
    have hdu : (p + 1) ^ du ≤ 2 ^ p * (p + 1) ^ D :=
      (hpow du (by omega)).trans (Nat.le_mul_of_pos_left _ h2p)
    have h1 : 2 ^ p ≤ 2 ^ p * (p + 1) ^ D :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ (Nat.succ_pos _))
    have hp1_pow : p + 1 ≤ (p + 1) ^ D := by simpa only [pow_one] using hpow 1 (by omega)
    have hp1 : p + 1 ≤ 2 ^ p * (p + 1) ^ D := hp1_pow.trans (Nat.le_mul_of_pos_left _ h2p)
    simp only [id_eq, encUnary_apply, List.length_replicate] at *
    nlinarith

/-- `sqOne q p` is computable in `O(2^p · (p + |encNat q| + 1)^d)` time and space. -/
theorem computableInO_sqOne :
    ∃ d, ComputableInO (fun x : ℕ × ℕ => sqOne x.1 x.2)
      (encPair encNat encUnary) (encList encNat)
      (fun x => 2 ^ x.2 * (x.2 + (encNat x.1).length + 1) ^ d)
      (fun x => 2 ^ x.2 * (x.2 + (encNat x.1).length + 1) ^ d) := by
  let encSt := encPair (encList encNat) (encList encNat)
  have hstep : ComputableInO (fun s : List ℕ × List ℕ => (s.1 ++ s.2, s.2 ++ s.2))
      encSt encSt (fun s => (encSt s).length) (fun s => (encSt s).length) := by
    have h1 := ComputableInO.listAppend' (ComputableInO.fst (encList encNat) (encList encNat))
      (ComputableInO.snd (encList encNat) (encList encNat))
    have h2 := ComputableInO.listAppend' (ComputableInO.snd (encList encNat) (encList encNat))
      (ComputableInO.snd (encList encNat) (encList encNat))
    exact (h1.prod h2).mono 4 (fun s => by dsimp only [encSt]; omega)
      (fun s => by dsimp only [encSt]; omega)
  have hinit_poly : ComputableInPolyTime (fun x : ℕ × ℕ => ([1 % x.1], ([0] : List ℕ)))
      (encPair encNat encUnary) encSt :=
    ((binary_mod' (const 1) (fst encNat encUnary)).cons'
      (const (encOut := encList encNat) [])).prod (const [0])
  obtain ⟨Ti, Si, hTi, hSi, hinit⟩ := hinit_poly.exists_computableInO
  obtain ⟨ci, di, hcdi⟩ := (hTi.add hSi).exists_le
  obtain ⟨Tu, Su, hTu, hSu, huO⟩ := unary_to_binary.exists_computableInO
  obtain ⟨cu, du, hcdu⟩ := (hTu.add hSu).exists_le
  have hn := huO.comp (ComputableInO.snd encNat encUnary)
  have hlen : ∀ (q k : ℕ),
      (encSt ((fun s : List ℕ × List ℕ => (s.1 ++ s.2, s.2 ++ s.2))^[k] ([1 % q], [0]))).length ≤
        8 * 2 ^ k + 12 := by
    intro q k
    have h1 : ∀ j : ℕ,
        (encList encNat
          (((fun s : List ℕ × List ℕ => (s.1 ++ s.2, s.2 ++ s.2))^[j] ([1 % q], [0])).1)).length ≤
          2 * 2 ^ j + 2 ∧
        (encList encNat
          (((fun s : List ℕ × List ℕ => (s.1 ++ s.2, s.2 ++ s.2))^[j] ([1 % q], [0])).2)).length =
          2 ^ j := by
      intro j
      induction j with
      | zero =>
        refine ⟨?_, by simp [encList_cons, encList_nil, encNat_apply, Turing.MultiTapeTM.frame]⟩
        dsimp only [Function.iterate_zero_apply]
        have hmod : 1 % q ≤ 1 := Nat.mod_le 1 q
        have hlt : (encNat (1 % q)).length ≤ 1 :=
          (length_encNat_mono hmod).trans (by simp [encNat_apply])
        have hle := length_encList_le encNat [1 % q] (b := 1) (by simpa using hlt)
        simp only [List.length_singleton] at hle
        omega
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨?_, ?_⟩
        · simp only [encList_append, List.length_append, Nat.pow_succ, Nat.mul_two]
          omega
        · simp only [encList_append, List.length_append, ih.2, Nat.pow_succ, Nat.mul_two]
    obtain ⟨ha, hb⟩ := h1 k
    simp only [encSt, length_encPair]
    omega
  have hiter := (ComputableInO.fst (encList encNat) (encList encNat)).comp
    (ComputableInO.iterate (γ := ℕ × ℕ) (β := List ℕ × List ℕ)
      (n := Prod.snd) (init := fun x => ([1 % x.1], [0]))
      (step := fun s => (s.1 ++ s.2, s.2 ++ s.2))
      (R := fun x => 8 * 2 ^ x.2 + 12) (Q := fun x => 8 * 2 ^ x.2 + 12)
      (B := fun x => 8 * 2 ^ x.2 + 12)
      hn hinit hstep
      (fun x k hk => (hlen x.1 k).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hk)) 12))
      (fun x k hk => (hlen x.1 k).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hk)) 12))
      (fun x k hk => (hlen x.1 k).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hk)) 12)))
  let D := max di du + 3
  refine ⟨D, hiter.weaken ?_ ?_⟩
  all_goals
    refine ⟨3 ^ D * (ci + cu + 64), fun x => ?_⟩
    dsimp only [Function.comp_def]
    set M := x.2 + (encNat x.1).length + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have h2p : 1 ≤ 2 ^ x.2 := Nat.one_le_two_pow
    have hpow : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have hpair : (encPair encNat encUnary x).length + 1 ≤ 3 * M := by
      rw [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hTi_le : Ti x ≤ ci * (3 ^ D * M ^ D) := by
      have h1 : Ti x ≤ ci * ((encPair encNat encUnary x).length + 1) ^ di :=
        (Nat.le_add_right (Ti x) (Si x)).trans (hcdi x)
      refine h1.trans (Nat.mul_le_mul_left ci ?_)
      calc ((encPair encNat encUnary x).length + 1) ^ di
          ≤ (3 * M) ^ di := Nat.pow_le_pow_left hpair di
        _ = 3 ^ di * M ^ di := Nat.mul_pow 3 M di
        _ ≤ 3 ^ D * M ^ D :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (hpow di (by omega))
    have hSi_le : Si x ≤ ci * (3 ^ D * M ^ D) := by
      have h1 : Si x ≤ ci * ((encPair encNat encUnary x).length + 1) ^ di :=
        (Nat.le_add_left (Si x) (Ti x)).trans (hcdi x)
      refine h1.trans (Nat.mul_le_mul_left ci ?_)
      calc ((encPair encNat encUnary x).length + 1) ^ di
          ≤ (3 * M) ^ di := Nat.pow_le_pow_left hpair di
        _ = 3 ^ di * M ^ di := Nat.mul_pow 3 M di
        _ ≤ 3 ^ D * M ^ D :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (hpow di (by omega))
    have hTu_le : Tu x.2 ≤ cu * M ^ D := by
      have h1 : Tu x.2 ≤ cu * (x.2 + 1) ^ du := by
        simpa [encUnary_apply] using (Nat.le_add_right (Tu x.2) (Su x.2)).trans (hcdu x.2)
      exact h1.trans (Nat.mul_le_mul_left cu
        ((Nat.pow_le_pow_left (by omega) du).trans (hpow du (by omega))))
    have hSu_le : Su x.2 ≤ cu * M ^ D := by
      have h1 : Su x.2 ≤ cu * (x.2 + 1) ^ du := by
        simpa [encUnary_apply] using (Nat.le_add_left (Su x.2) (Tu x.2)).trans (hcdu x.2)
      exact h1.trans (Nat.mul_le_mul_left cu
        ((Nat.pow_le_pow_left (by omega) du).trans (hpow du (by omega))))
    have hnat : (encNat x.2).length ≤ x.2 := length_encNat_le_self x.2
    have hsq : ((encNat x.2).length + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hprod : (x.2 + 1) * ((8 * 2 ^ x.2 + 12) + (8 * 2 ^ x.2 + 12) +
        ((encNat x.2).length + 1) ^ 2) ≤ 41 * (2 ^ x.2 * M ^ D) := by
      have h1 : (8 * 2 ^ x.2 + 12) + (8 * 2 ^ x.2 + 12) + ((encNat x.2).length + 1) ^ 2 ≤
          41 * (2 ^ x.2 * M ^ 2) := by
        have := Nat.one_le_pow 2 M hM1; nlinarith
      calc _ ≤ M * (41 * (2 ^ x.2 * M ^ 2)) := Nat.mul_le_mul (by omega) h1
        _ = 41 * (2 ^ x.2 * M ^ 3) := by ring
        _ ≤ 41 * (2 ^ x.2 * M ^ D) :=
            Nat.mul_le_mul_left 41 (Nat.mul_le_mul_left _ (hpow 3 (by omega)))
    have hst : (encPair (encList encNat) (encList encNat)
        ((fun s : List ℕ × List ℕ => (s.1 ++ s.2, s.2 ++ s.2))^[x.2] ([1 % x.1], [0]))).length ≤
        20 * (2 ^ x.2 * M ^ D) := by
      have := hlen x.1 x.2
      have hMD1 := Nat.one_le_pow D M hM1
      dsimp only [encSt] at this
      nlinarith
    have h3D : 1 ≤ 3 ^ D := Nat.one_le_pow D 3 (by decide)
    have hMD1 : 1 ≤ M ^ D := Nat.one_le_pow D M hM1
    have hM_pow : M ≤ M ^ D := by simpa only [pow_one] using hpow 1 (by omega)
    have hM_le : M ≤ 2 ^ x.2 * M ^ D := hM_pow.trans (Nat.le_mul_of_pos_left _ h2p)
    have hMD_le : M ^ D ≤ 2 ^ x.2 * M ^ D := Nat.le_mul_of_pos_left _ h2p
    have h2MD : 2 ^ x.2 ≤ 2 ^ x.2 * M ^ D := Nat.le_mul_of_pos_right _ hMD1
    have h1MD : 1 ≤ 2 ^ x.2 * M ^ D := Nat.mul_le_mul h2p hMD1
    have hTi' : Ti x ≤ 3 ^ D * ci * (2 ^ x.2 * M ^ D) := by
      calc Ti x ≤ ci * (3 ^ D * M ^ D) := hTi_le
        _ ≤ ci * (3 ^ D * (2 ^ x.2 * M ^ D)) :=
          Nat.mul_le_mul_left ci (Nat.mul_le_mul_left _ hMD_le)
        _ = 3 ^ D * ci * (2 ^ x.2 * M ^ D) := by ring
    have hSi' : Si x ≤ 3 ^ D * ci * (2 ^ x.2 * M ^ D) := by
      calc Si x ≤ ci * (3 ^ D * M ^ D) := hSi_le
        _ ≤ ci * (3 ^ D * (2 ^ x.2 * M ^ D)) :=
          Nat.mul_le_mul_left ci (Nat.mul_le_mul_left _ hMD_le)
        _ = 3 ^ D * ci * (2 ^ x.2 * M ^ D) := by ring
    have hTu' : Tu x.2 ≤ 3 ^ D * cu * (2 ^ x.2 * M ^ D) := by
      calc Tu x.2 ≤ cu * M ^ D := hTu_le
        _ ≤ cu * (2 ^ x.2 * M ^ D) := Nat.mul_le_mul_left cu hMD_le
        _ ≤ 3 ^ D * (cu * (2 ^ x.2 * M ^ D)) := Nat.le_mul_of_pos_left _ h3D
        _ = 3 ^ D * cu * (2 ^ x.2 * M ^ D) := by ring
    have hSu' : Su x.2 ≤ 3 ^ D * cu * (2 ^ x.2 * M ^ D) := by
      calc Su x.2 ≤ cu * M ^ D := hSu_le
        _ ≤ cu * (2 ^ x.2 * M ^ D) := Nat.mul_le_mul_left cu hMD_le
        _ ≤ 3 ^ D * (cu * (2 ^ x.2 * M ^ D)) := Nat.le_mul_of_pos_left _ h3D
        _ = 3 ^ D * cu * (2 ^ x.2 * M ^ D) := by ring
    have hrhs : (3 ^ D * ci + 3 ^ D * cu + 64) * (2 ^ x.2 * M ^ D) ≤
        3 ^ D * (ci + cu + 64) * (2 ^ x.2 * M ^ D + 1) := by
      have hcoef : 3 ^ D * ci + 3 ^ D * cu + 64 ≤ 3 ^ D * (ci + cu + 64) := by nlinarith
      exact Nat.mul_le_mul hcoef (Nat.le_succ _)
    refine le_trans ?_ hrhs
    nlinarith

/-- `sqNeg q a` is computable in `O((|a| + 1) · (|encNat q| + listMax a + 1)^d)` time and space.
-/
theorem computableInO_sqNeg :
    ∃ d, ComputableInO (fun x : ℕ × List ℕ => sqNeg x.1 x.2)
      (encPair encNat (encList encNat)) (encList encNat)
      (fun x => (x.2.length + 1) *
        ((encNat x.1).length + listMax (fun n => (encNat n).length) x.2 + 1) ^ d)
      (fun x => (x.2.length + 1) *
        ((encNat x.1).length + listMax (fun n => (encNat n).length) x.2 + 1) ^ d) := by
  have hneg : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 - p.2 % p.1) % p.1)
      (encPair encNat encNat) encNat :=
    binary_mod' (binary_sub' (fst encNat encNat)
      (binary_mod' (snd encNat encNat) (fst encNat encNat))) (fst encNat encNat)
  exact computableInO_mapList encNat encNat encNat hneg

/-- `sqAdd q p a b` is computable in
`O((|a| + |b| + 1) · (p + |encNat q| + listMax a + listMax b + 1)^d)` time and space. -/
theorem computableInO_sqAdd :
    ∃ d, ComputableInO (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) => sqAdd x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encNat encUnary) (encPair (encList encNat) (encList encNat)))
      (encList encNat)
      (fun x => (x.2.1.length + x.2.2.length + 1) *
        (x.1.2 + (encNat x.1.1).length + listMax (fun n => (encNat n).length) x.2.1 +
          listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d)
      (fun x => (x.2.1.length + x.2.2.length + 1) *
        (x.1.2 + (encNat x.1.1).length + listMax (fun n => (encNat n).length) x.2.1 +
          listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d) := by
  have hadd : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (p.2.1 + p.2.2) % p.1)
      (encPair encNat (encPair encNat encNat)) encNat :=
    binary_mod' (binary_add' ((fst encNat encNat).comp (snd encNat _))
      ((snd encNat encNat).comp (snd encNat _))) (fst encNat _)
  exact computableInO_zipTab encNat encNat encNat hadd

end Papers.arxiv_2509_12347
