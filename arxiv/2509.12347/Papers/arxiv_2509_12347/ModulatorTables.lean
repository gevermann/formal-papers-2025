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

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2509_12347.ModulatorBitStream
public import Papers.arxiv_2509_12347.PfaffianCircuit
public import Papers.arxiv_2509_12347.SquarefreeRingTime

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming Subset-Table Primitives for the Modulator Algorithm

This module provides the `O*(2^p)` subset-table primitives and flat-array Pfaffian arithmetic
circuit evaluator used by the randomized `K₃`-free modulator algorithm (`ModulatorAlgorithm.lean`),
avoiding any `4^p` blowup by keeping all `2^p` tables in a single flat `List ℕ` indexed by
`sliceList`:

* `length_encNat_two_pow`, `polyTime_two_pow`: `p ↦ 2 ^ p` from `encUnary` to `encNat` in
  polynomial time.
* `maskTable`, `maskTable_eq_tabulateLSB`, `computableInO_maskTable`: `2^p` indicator table for
  subsets `C ⊆ mask` in `O(2^p · poly(p))`.
* `isCliqueTable`, `isCliqueTable_eq_tabulateLSB`, `computableInO_isCliqueTable`: `2^p` indicator
  table for subsets `C ⊆ S` forming cliques in `G` in `O(2^p · poly(|G|, |S|))`.
* `intModNat`, `arithOpKind`, `arithOpConstMod`, `sqScalar`, `sqScalar_eq_toTable`,
  `computableInO_sqScalar`: integer scalar tables in `SubsetConvRing (Fin p) (ZMod q)`.
* `evalPfaffianTables`, `evalPfaffianTables_eq_toTable`, `computableInO_evalPfaffianTables`:
  evaluating `pfaffianCircuit ℤ N` over `SubsetConvRing (Fin p) (ZMod q)` on a flat `N × N` array
  of `2^p` tables in `O((|flatMat| + 2^p) · poly(N, p, log q, maxBits))`.
* `lastEntry`, `lastEntry_toTable`, `computableInO_lastEntry`: reading the `Finset.univ` entry
  (index `2^p - 1`) of a `2^p` table.
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Complexity Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Binary Powers of Two and List/ZipTab Length Helpers -/

lemma encNat_two_pow (p : ℕ) : encNat (2 ^ p) = List.replicate p false ++ [true] := by
  induction p with
  | zero => simp [encNat_apply]
  | succ p ih =>
    rw [encNat_apply] at ih ⊢
    rw [pow_succ', show 2 * 2 ^ p = Nat.bit false (2 ^ p) by simp [Nat.bit_val],
      Nat.bits_append_bit _ _ (fun h => by simp at h), ih,
      List.replicate_succ, List.cons_append]

lemma length_encNat_two_pow (p : ℕ) : (encNat (2 ^ p)).length = p + 1 := by
  rw [encNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]

theorem polyTime_two_pow : ComputableInPolyTime (fun p : ℕ => 2 ^ p) encUnary encNat := by
  have hbits : ComputableInPolyTime (fun p : ℕ => List.replicate p false ++ [true])
      encUnary encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsReplicate false) (const (encOut := encBits) [true])
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := hbits
  refine ⟨t, s, ht, hs, k, S, hfin, tm, fun p => ?_⟩
  rw [encNat_two_pow]
  simpa [encBits_apply] using htm p

lemma mem_zipTab_exists {α β : Type*} {f : α → α → β} {p : ℕ} {a b : List α} {z : β}
    (hz : z ∈ zipTab f p a b) : ∃ x y, z = f x y := by
  obtain ⟨x, _, y, _, rfl⟩ := mem_zipTab_imp hz
  exact ⟨x, y, rfl⟩

lemma length_encList_drop_le {α : Type} (enc : α ↪ List Bool) (l : List α) (k : ℕ) :
    (encList enc (l.drop k)).length ≤ (encList enc l).length := by
  have h : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  conv_rhs => rw [h]
  rw [encList_append, List.length_append]
  omega

lemma length_encList_tail_le {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l.tail).length ≤ (encList enc l).length := by
  cases l with
  | nil => simp
  | cons a t => simp [encList_cons]

lemma length_enc_headD_le {α : Type} (enc : α ↪ List Bool) (d : α) (l : List α) :
    (enc (l.headD d)).length ≤ (encList enc l).length + (enc d).length := by
  cases l with
  | nil => simp
  | cons a t =>
    simp only [List.headD_cons, encList_cons, List.length_append, Turing.MultiTapeTM.length_frame]
    omega

private lemma length_encList_bool (l : List Bool) :
    (encList encBool l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [encList_cons, List.length_append, Turing.MultiTapeTM.length_frame,
      encBool_apply, List.length_cons, List.length_nil, ih]
    omega

private lemma length_encList_nat_le_three_mul (l : List ℕ) (h : ∀ x ∈ l, x ≤ 1) :
    (encList encNat l).length ≤ 3 * l.length := by
  have hlen : ∀ x ∈ l, (encNat x).length ≤ 1 := fun x hx =>
    (length_encNat_mono (h x hx)).trans (by simp [encNat_apply])
  have hle := length_encList_le encNat l (b := 1) hlen
  omega

lemma length_encNat_mul_le (a b : ℕ) :
    (encNat (a * b)).length ≤ (encNat a).length + (encNat b).length := by
  rw [encNat_apply, encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len,
    Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  have ha : a < 2 ^ a.size := Nat.lt_size_self a
  have hb : b < 2 ^ b.size := Nat.lt_size_self b
  rw [pow_add]
  exact Nat.mul_lt_mul'' ha hb

/-! ### 2. Subset-Mask Table (`maskTable`) -/

/-- One doubling step for building the LSB-indexed subset-mask indicator table. -/
@[expose] def maskStep (st : List Bool × (List ℕ × List ℕ)) : List Bool × (List ℕ × List ℕ) :=
  if st.1.isEmpty then ([], st.2)
  else (st.1.tail, (st.2.1 ++ if st.1.headD false then st.2.1 else st.2.2, st.2.2 ++ st.2.2))

/-- LSB-indexed `2^|mask|` indicator table for subsets `C ⊆ {i | mask[i] = true}`. -/
@[expose] def maskTable (mask : List Bool) : List ℕ :=
  (maskStep^[mask.length] (mask, ([1], [0]))).2.1

private lemma tabulateLSB_zero_const (m : ℕ) :
    tabulateLSB m (fun _ => (0 : ℕ)) = List.replicate (2 ^ m) 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← tabulateLSB_append_eq, ih, pow_succ, Nat.mul_two, List.replicate_add]

lemma maskTable_eq_tabulateLSB (mask : List Bool) :
    maskTable mask = tabulateLSB mask.length fun bs =>
      if ∀ i : Fin mask.length, i ∈ setOfBits mask.length bs → mask[i.val] = true
      then 1 else 0 := by
  have hinv : ∀ k ≤ mask.length,
      maskStep^[k] (mask, ([1], [0])) =
        (mask.drop k,
          (tabulateLSB k fun bs =>
              if ∀ i : Fin k, i ∈ setOfBits k bs → mask.getD i.val false = true then 1 else 0,
            List.replicate (2 ^ k) 0)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [tabulateLSB_zero]
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hne : mask.drop k ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      have hdrop : mask.drop k = mask[k] :: mask.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      simp only [maskStep, hdrop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.tail_cons, List.headD_cons]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · rw [← tabulateLSB_append_eq]
        have hleft :
            tabulateLSB k (fun bs =>
                if ∀ i : Fin k, i ∈ setOfBits k bs → mask.getD i.val false = true then 1 else 0) =
              tabulateLSB k (fun bs =>
                if ∀ i : Fin (k + 1), i ∈ setOfBits (k + 1) (bs ++ [false]) →
                    mask.getD i.val false = true
                then 1 else 0) := by
          refine tabulateLSB_congr fun bs hbs => ?_
          congr 1; apply propext; constructor
          · intro h i hi
            rw [mem_setOfBits_iff] at hi
            have hik : i.val < k := by
              by_contra hge
              have hieq : i.val = k := by omega
              simp [hieq, List.getD_eq_getElem?_getD, hbs] at hi
            have hbi : bs.getD i.val false = true := by
              simpa [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i.val < bs.length)] using hi
            exact h ⟨i.val, hik⟩ (mem_setOfBits_iff.mpr hbi)
          · intro h i hi
            rw [mem_setOfBits_iff] at hi
            have hbi : (bs ++ [false]).getD i.val false = true := by
              simpa [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i.val < bs.length)] using hi
            exact h ⟨i.val, by omega⟩ (mem_setOfBits_iff.mpr hbi)
        have hright :
            (if mask[k] = true then
                tabulateLSB k (fun bs =>
                  if ∀ i : Fin k, i ∈ setOfBits k bs → mask.getD i.val false = true then 1 else 0)
              else List.replicate (2 ^ k) 0) =
              tabulateLSB k (fun bs =>
                if ∀ i : Fin (k + 1), i ∈ setOfBits (k + 1) (bs ++ [true]) →
                    mask.getD i.val false = true
                then 1 else 0) := by
          cases hmk : mask[k]
          · simp only [Bool.false_eq_true, ↓reduceIte, ← tabulateLSB_zero_const]
            refine tabulateLSB_congr fun bs hbs => ?_
            have hnot : ¬ ∀ i : Fin (k + 1), i ∈ setOfBits (k + 1) (bs ++ [true]) →
                mask.getD i.val false = true := by
              intro hall
              have hmem : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈
                  setOfBits (k + 1) (bs ++ [true]) := by
                rw [mem_setOfBits_iff]; simp [List.getD_eq_getElem?_getD, hbs]
              have hktrue := hall ⟨k, Nat.lt_succ_self k⟩ hmem
              simp [List.getD_eq_getElem?_getD, show k < mask.length by omega, hmk] at hktrue
            exact (ite_eq_right hnot).symm
          · simp only [↓reduceIte]
            refine tabulateLSB_congr fun bs hbs => ?_
            congr 1; apply propext; constructor
            · intro h i hi
              rw [mem_setOfBits_iff] at hi
              by_cases hik : i.val < k
              · have hbi : bs.getD i.val false = true := by
                  simpa [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by omega : i.val < bs.length)] using hi
                exact h ⟨i.val, hik⟩ (mem_setOfBits_iff.mpr hbi)
              · have hieq : i.val = k := by omega
                simp [hieq, List.getD_eq_getElem?_getD, show k < mask.length by omega, hmk]
            · intro h i hi
              rw [mem_setOfBits_iff] at hi
              have hbi : (bs ++ [true]).getD i.val false = true := by
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : i.val < bs.length)] using hi
              exact h ⟨i.val, by omega⟩ (mem_setOfBits_iff.mpr hbi)
        exact congrArg₂ (· ++ ·) hleft hright
      · rw [pow_succ, Nat.mul_two, List.replicate_add]
  rw [maskTable, hinv mask.length le_rfl]
  refine tabulateLSB_congr fun bs _ => ?_
  congr 1; apply propext; constructor <;> intro h i hi
  · simpa [List.getD_eq_getElem?_getD, i.isLt] using h i hi
  · simpa [List.getD_eq_getElem?_getD, i.isLt] using h i hi

lemma length_maskTable (mask : List Bool) : (maskTable mask).length = 2 ^ mask.length := by
  rw [maskTable_eq_tabulateLSB, length_tabulateLSB]

lemma mem_maskTable_le_one {mask : List Bool} {x : ℕ} (hx : x ∈ maskTable mask) : x ≤ 1 := by
  rw [maskTable_eq_tabulateLSB] at hx
  obtain ⟨bs, _, rfl⟩ := mem_tabulateLSB_imp hx
  split_ifs <;> decide

theorem computableInO_maskTable :
    ∃ d, ComputableInO maskTable (encList encBool) (encList encNat)
      (fun mask => 2 ^ mask.length * (mask.length + 1) ^ d)
      (fun mask => 2 ^ mask.length * (mask.length + 1) ^ d) := by
  let encL := encList encBool
  let encT := encList encNat
  let encSt := encPair encL (encPair encT encT)
  obtain ⟨de, _, hde⟩ := (ComputableInPolyTime.listIsEmpty' encBool).exists_degree
  obtain ⟨dh, _, hdh⟩ := (ComputableInPolyTime.headD (encA := encBool) (encL := encL)
    false).exists_degree
  obtain ⟨dt, _, hdt⟩ := (ComputableInPolyTime.listTail encBool).exists_degree
  let ds := max (max de dh) dt + 1
  have hfst : ComputableInO (Prod.fst : List Bool × (List ℕ × List ℕ) → List Bool) encSt encL
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ComputableInO.fst encL (encPair encT encT)
  have hsnd : ComputableInO (Prod.snd : List Bool × (List ℕ × List ℕ) → List ℕ × List ℕ)
      encSt (encPair encT encT) (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ComputableInO.snd encL (encPair encT encT)
  have htab : ComputableInO (fun st : List Bool × (List ℕ × List ℕ) => st.2.1) encSt encT
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ((ComputableInO.fst encT encT).comp hsnd).mono 4
      (fun st => by dsimp only [encSt]; rw [length_encPair]; omega)
      (fun st => by dsimp only [encSt]; rw [length_encPair]; omega)
  have hzer : ComputableInO (fun st : List Bool × (List ℕ × List ℕ) => st.2.2) encSt encT
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ((ComputableInO.snd encT encT).comp hsnd).mono 4
      (fun st => by dsimp only [encSt]; rw [length_encPair]; omega)
      (fun st => by dsimp only [encSt]; rw [length_encPair]; omega)
  have hstep : ComputableInO maskStep encSt encSt
      (fun st => (encSt st).length + ((encL st.1).length + 1) ^ ds)
      (fun st => (encSt st).length + ((encL st.1).length + 1) ^ ds) := by
    have hempty := hde.inO.comp hfst
    have hhead := hdh.inO.comp hfst
    have htail := hdt.inO.comp hfst
    have hbranch := hhead.ite htab hzer
    have hnew1 := ComputableInO.listAppend' htab hbranch
    have hnew2 := ComputableInO.listAppend' hzer hzer
    have helse := htail.prod (hnew1.prod hnew2)
    have hthen := (ComputableInO.const (encIn := encSt) (encMid := encL) []).prod hsnd
    have hfull := hempty.ite hthen helse
    refine hfull.mono 32 (fun st => ?_) (fun st => ?_)
    all_goals
      dsimp only [Function.comp_def, encL]
      have h1 : ((encList encBool st.1).length + 1) ^ de ≤
          ((encList encBool st.1).length + 1) ^ ds :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have h2 : ((encList encBool st.1).length + 1) ^ dh ≤
          ((encList encBool st.1).length + 1) ^ ds :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have h3 : ((encList encBool st.1).length + 1) ^ dt ≤
          ((encList encBool st.1).length + 1) ^ ds :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      split_ifs <;> omega
  have hlen_poly : ComputableInPolyTime (List.length (α := Bool)) encL encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length (enc := encBool))
  obtain ⟨dn, _, hdn⟩ := hlen_poly.exists_degree
  have hinit : ComputableInO (fun mask : List Bool => (mask, ([1], [0]))) encL encSt
      (fun mask => (encL mask).length + 1) (fun mask => (encL mask).length + 1) :=
    ((ComputableInO.id' (encMid := encL)).prod
      (ComputableInO.const (encIn := encL) (encMid := encPair encT encT) ([1], [0]))).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hst_len : ∀ (mask : List Bool) (k : ℕ), k ≤ mask.length →
      (encSt (maskStep^[k] (mask, ([1], [0])))).length ≤
        16 * 2 ^ mask.length + 12 * mask.length + 8 := by
    intro mask k hk
    have hinv : ∀ j ≤ mask.length,
        (encL (maskStep^[j] (mask, ([1], [0]))).1).length ≤ 3 * mask.length ∧
        (encT (maskStep^[j] (mask, ([1], [0]))).2.1).length ≤ 3 * 2 ^ j ∧
        (encT (maskStep^[j] (mask, ([1], [0]))).2.2).length ≤ 3 * 2 ^ j := by
      intro j
      induction j with
      | zero =>
        intro _
        dsimp only [Function.iterate_zero_apply]
        refine ⟨(length_encList_bool mask).le, ?_, ?_⟩
        · exact (length_encList_nat_le_three_mul [1] (by simp)).trans (by simp)
        · exact (length_encList_nat_le_three_mul [0] (by simp)).trans (by simp)
      | succ j ih =>
        intro hj
        obtain ⟨h1, h2, h3⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        set s := maskStep^[j] (mask, ([1], [0]))
        dsimp only [maskStep]
        by_cases hem : s.1.isEmpty = true
        · rw [ite_eq_left hem]
          refine ⟨by simp [encL], h2.trans ?_, h3.trans ?_⟩
          · exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
          · exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
        · rw [ite_eq_right hem]; dsimp only [encL, encT] at h1 h2 h3 ⊢
          refine ⟨(length_encList_tail_le encBool s.1).trans h1, ?_, ?_⟩
          · rw [encList_append, List.length_append, pow_succ, Nat.mul_two]
            split_ifs <;> omega
          · rw [encList_append, List.length_append, pow_succ, Nat.mul_two]; omega
    obtain ⟨h1, h2, h3⟩ := hinv k hk
    have h2k : 2 ^ k ≤ 2 ^ mask.length := Nat.pow_le_pow_right (by decide) hk
    dsimp only [encSt]
    rw [length_encPair, length_encPair]
    omega
  have hfst_len : ∀ (mask : List Bool) (k : ℕ), k ≤ mask.length →
      (encL (maskStep^[k] (mask, ([1], [0]))).1).length ≤ 3 * mask.length := by
    intro mask k
    induction k with
    | zero => intro _; dsimp only [Function.iterate_zero_apply]; rw [length_encList_bool]
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply']
      set s := maskStep^[k] (mask, ([1], [0]))
      dsimp only [maskStep]
      by_cases hem : s.1.isEmpty = true
      · rw [ite_eq_left hem]; simp [encL]
      · rw [ite_eq_right hem]; exact (length_encList_tail_le encBool _).trans (ih (by omega))
  let R : List Bool → ℕ := fun mask =>
    16 * 2 ^ mask.length + 12 * mask.length + 8 + (3 * mask.length + 1) ^ ds
  have hiter := ComputableInO.iterate (γ := List Bool) (β := List Bool × (List ℕ × List ℕ))
    (n := List.length) (init := fun mask => (mask, ([1], [0]))) (step := maskStep)
    (R := R) (Q := R) (B := R) hdn.inO hinit hstep
    (fun mask k hk =>
      Nat.add_le_add (hst_len mask k hk)
        (Nat.pow_le_pow_left (by have := hfst_len mask k hk; omega) ds))
    (fun mask k hk =>
      Nat.add_le_add (hst_len mask k hk)
        (Nat.pow_le_pow_left (by have := hfst_len mask k hk; omega) ds))
    (fun mask k hk => (hst_len mask k hk).trans (Nat.le_add_right _ _))
  have hproj :=
    ((ComputableInO.fst encT encT).comp (ComputableInO.snd encL (encPair encT encT))).comp hiter
  let D := max (max ds dn) 2 + 2
  refine ⟨D, hproj.mono (256 * 3 ^ D + 256) (fun mask => ?_) (fun mask => ?_)⟩
  all_goals
    dsimp only [Function.comp_def, R]
    set m := mask.length
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hL : (encL mask).length = 3 * m := length_encList_bool mask
    have hR_le : 16 * 2 ^ m + 12 * m + 8 + (3 * m + 1) ^ ds ≤
        37 * 3 ^ ds * (2 ^ m * (m + 1) ^ ds) := by
      have h3 : (3 * m + 1) ^ ds ≤ 3 ^ ds * (m + 1) ^ ds :=
        (Nat.pow_le_pow_left (by omega) ds).trans_eq (Nat.mul_pow 3 (m + 1) ds)
      have h31 : 1 ≤ 3 ^ ds := Nat.one_le_pow ds 3 (by decide)
      have hmp1 : 1 ≤ (m + 1) ^ ds := Nat.one_le_pow ds _ hm1
      have hm_le : m ≤ (m + 1) ^ ds := (Nat.le_succ m).trans (Nat.le_self_pow (by omega) _)
      have h2m_mul : 2 ^ m ≤ 2 ^ m * (m + 1) ^ ds := Nat.le_mul_of_pos_right _ hmp1
      have hm_mul : m ≤ 2 ^ m * (m + 1) ^ ds := hm_le.trans (Nat.le_mul_of_pos_left _ h2m)
      have h1_mul : 1 ≤ 2 ^ m * (m + 1) ^ ds := Nat.mul_le_mul h2m hmp1
      have h3_mul : (3 * m + 1) ^ ds ≤ 3 ^ ds * (2 ^ m * (m + 1) ^ ds) := by
        calc (3 * m + 1) ^ ds ≤ 3 ^ ds * (m + 1) ^ ds := h3
          _ ≤ 3 ^ ds * (2 ^ m * (m + 1) ^ ds) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2m)
      have h2m3 : 2 ^ m * (m + 1) ^ ds ≤ 3 ^ ds * (2 ^ m * (m + 1) ^ ds) :=
        Nat.le_mul_of_pos_left _ h31
      nlinarith
    have hnat : (encNat m).length ≤ m := length_encNat_le_self m
    have hpow_le : ∀ e ≤ D, (m + 1) ^ e ≤ (m + 1) ^ D := fun e he => Nat.pow_le_pow_right hm1 he
    have h3D : 3 ^ ds ≤ 3 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    have h3Dn : 3 ^ dn ≤ 3 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    have h3D1 : 1 ≤ 3 ^ D := Nat.one_le_pow D 3 (by decide)
    have hdn_le : ((encL mask).length + 1) ^ dn ≤ 3 ^ D * (2 ^ m * (m + 1) ^ D) := by
      rw [hL]
      calc (3 * m + 1) ^ dn ≤ (3 * (m + 1)) ^ dn := Nat.pow_le_pow_left (by omega) dn
        _ = 3 ^ dn * (m + 1) ^ dn := Nat.mul_pow 3 (m + 1) dn
        _ ≤ 3 ^ D * (m + 1) ^ D := Nat.mul_le_mul h3Dn (hpow_le dn (by omega))
        _ ≤ 3 ^ D * (2 ^ m * (m + 1) ^ D) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2m)
    have hR_big : (m + 1) * (16 * 2 ^ m + 12 * m + 8 + (3 * m + 1) ^ ds) ≤
        37 * 3 ^ D * (2 ^ m * (m + 1) ^ D) := by
      calc _ ≤ (m + 1) * (37 * 3 ^ ds * (2 ^ m * (m + 1) ^ ds)) := Nat.mul_le_mul_left _ hR_le
        _ = 37 * 3 ^ ds * (2 ^ m * (m + 1) ^ (ds + 1)) := by rw [pow_succ]; ring
        _ ≤ 37 * 3 ^ D * (2 ^ m * (m + 1) ^ D) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 37 h3D)
            (Nat.mul_le_mul_left _ (hpow_le (ds + 1) (by omega)))
    have hsq_big : (m + 1) * ((encNat m).length + 1) ^ 2 ≤ 2 ^ m * (m + 1) ^ D := by
      calc _ ≤ (m + 1) * (m + 1) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = (m + 1) ^ 3 := by ring
        _ ≤ (m + 1) ^ D := hpow_le 3 (by omega)
        _ ≤ 2 ^ m * (m + 1) ^ D := Nat.le_mul_of_pos_left _ h2m
    have hst_end : (encPair encL (encPair encT encT) (maskStep^[m] (mask, ([1], [0])))).length ≤
        37 * 3 ^ D * (2 ^ m * (m + 1) ^ D) := by
      have h1 := (hst_len mask m le_rfl).trans (Nat.le_add_right _ ((3 * m + 1) ^ ds))
      exact (h1.trans (Nat.le_mul_of_pos_left _ hm1)).trans hR_big
    have hpair_end : (encPair encT encT (maskStep^[m] (mask, ([1], [0]))).2).length ≤
        37 * 3 ^ D * (2 ^ m * (m + 1) ^ D) := by
      have hsub : (encPair encT encT (maskStep^[m] (mask, ([1], [0]))).2).length ≤
          (encPair encL (encPair encT encT) (maskStep^[m] (mask, ([1], [0])))).length := by
        exact (Nat.le_add_left _ _).trans_eq
          (length_encPair (enc₁ := encL) (enc₂ := encPair encT encT) _).symm
      exact hsub.trans hst_end
    have hR_one : 16 * 2 ^ m + 12 * m + 8 + (3 * m + 1) ^ ds ≤
        37 * 3 ^ D * (2 ^ m * (m + 1) ^ D) :=
      (Nat.le_mul_of_pos_left _ hm1).trans hR_big
    have hm_big : (encL mask).length + 1 ≤ 3 * (2 ^ m * (m + 1) ^ D) := by
      rw [hL]
      have : m + 1 ≤ 2 ^ m * (m + 1) ^ D :=
        (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ h2m)
      omega
    have hnat_big : (encNat m).length ≤ 2 ^ m * (m + 1) ^ D :=
      hnat.trans ((Nat.le_succ m).trans
        ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ h2m)))
    have h1_big : 1 ≤ 2 ^ m * (m + 1) ^ D := Nat.mul_le_mul h2m (Nat.one_le_pow D _ hm1)
    have hmul_sum : (m + 1) * ((16 * 2 ^ m + 12 * m + 8 + (3 * m + 1) ^ ds) +
        (16 * 2 ^ m + 12 * m + 8 + (3 * m + 1) ^ ds) + ((encNat m).length + 1) ^ 2) =
        2 * ((m + 1) * (16 * 2 ^ m + 12 * m + 8 + (3 * m + 1) ^ ds)) +
          (m + 1) * ((encNat m).length + 1) ^ 2 := by ring
    have hbase_big : 2 ^ m * (m + 1) ^ D ≤ 3 ^ D * (2 ^ m * (m + 1) ^ D) :=
      Nat.le_mul_of_pos_left _ h3D1
    have hrhs_exp : (256 * 3 ^ D + 256) * (2 ^ m * (m + 1) ^ D + 1) =
        256 * (3 ^ D * (2 ^ m * (m + 1) ^ D)) + 256 * 3 ^ D +
          256 * (2 ^ m * (m + 1) ^ D) + 256 := by ring
    rw [hrhs_exp]
    have h37 : 37 * 3 ^ D * (2 ^ m * (m + 1) ^ D) = 37 * (3 ^ D * (2 ^ m * (m + 1) ^ D)) := by ring
    rw [h37] at hR_big hst_end hpair_end hR_one
    linarith

/-! ### 3. Clique Indicator Table (`isCliqueTable`) -/

/-- State type for building `isCliqueTable G S`: `((G, (pref, rem)), tab)`. -/
private abbrev CliqueSt := (Graph × (List ℕ × List ℕ)) × List ℕ

/-- One doubling step for the LSB-indexed clique indicator table on `S`. -/
@[expose] def isCliqueStep (st : (Graph × (List ℕ × List ℕ)) × List ℕ) :
    (Graph × (List ℕ × List ℕ)) × List ℕ :=
  if st.1.2.2.isEmpty then st
  else
    let G := st.1.1
    let pref := st.1.2.1
    let v := st.1.2.2.headD 0
    let nbrMask := pref.map fun u => G.adjBool v u
    let half := zipTab (fun a b => a * b) pref.length st.2 (maskTable nbrMask)
    ((G, (pref ++ [v], st.1.2.2.tail)), st.2 ++ half)

/-- LSB-indexed `2^|S|` indicator table for subsets of `S` forming cliques in `G`. -/
@[expose] def isCliqueTable (G : Graph) (S : List ℕ) : List ℕ :=
  (isCliqueStep^[S.length] ((G, ([], S)), [1])).2

private lemma maskTable_eq_tabulateLSB_of_len (mask : List Bool) {k : ℕ} (hk : mask.length = k) :
    maskTable mask = tabulateLSB k fun bs =>
      if ∀ i : Fin k, i ∈ setOfBits k bs → mask.getD i.val false = true then 1 else 0 := by
  subst hk
  rw [maskTable_eq_tabulateLSB]
  refine tabulateLSB_congr fun bs _ => ?_
  congr 1; apply propext; constructor <;> intro h i hi
  · simpa [List.getD_eq_getElem?_getD, i.isLt] using h i hi
  · simpa [List.getD_eq_getElem?_getD, i.isLt] using h i hi

lemma isCliqueTable_eq_tabulateLSB (G : Graph) (S : List ℕ) :
    isCliqueTable G S = tabulateLSB S.length fun bs =>
      if ∀ i j : Fin S.length, i ∈ setOfBits S.length bs →
          j ∈ setOfBits S.length bs → i ≠ j → G.adjBool S[i.val] S[j.val] = true
      then 1 else 0 := by
  have hinv : ∀ k ≤ S.length,
      isCliqueStep^[k] ((G, ([], S)), [1]) =
        ((G, (S.take k, S.drop k)),
          tabulateLSB k fun bs =>
            if ∀ i j : Fin k, i ∈ setOfBits k bs → j ∈ setOfBits k bs → i ≠ j →
                G.adjBool (S.getD i.val 0) (S.getD j.val 0) = true
            then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [tabulateLSB_zero]
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hdrop : S.drop k = S[k] :: S.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      have htlen : (S.take k).length = k := List.length_take_of_le (by omega)
      simp only [isCliqueStep, hdrop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, htlen]
      have htake_succ : S.take k ++ [S[k]] = S.take (k + 1) :=
        (List.take_succ_eq_append_getElem (by omega)).symm
      refine Prod.ext (Prod.ext rfl (Prod.ext htake_succ rfl)) ?_
      rw [maskTable_eq_tabulateLSB_of_len _ (by rw [List.length_map, htlen]), zipTab_tabulateLSB,
        ← tabulateLSB_append_eq]
      refine congrArg₂ (· ++ ·) (tabulateLSB_congr fun bs hbs => ?_)
        (tabulateLSB_congr fun bs hbs => ?_)
      · congr 1; apply propext; constructor
        · intro h i j hi hj hne
          rw [mem_setOfBits_iff] at hi hj
          have hik : i.val < k := by
            by_contra hge; have hieq : i.val = k := by omega
            simp [hieq, List.getD_eq_getElem?_getD, hbs] at hi
          have hjk : j.val < k := by
            by_contra hge; have hjeq : j.val = k := by omega
            simp [hjeq, List.getD_eq_getElem?_getD, hbs] at hj
          have hbi : bs.getD i.val false = true := by
            simpa [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : i.val < bs.length)] using hi
          have hbj : bs.getD j.val false = true := by
            simpa [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : j.val < bs.length)] using hj
          exact h ⟨i.val, hik⟩ ⟨j.val, hjk⟩ (mem_setOfBits_iff.mpr hbi) (mem_setOfBits_iff.mpr hbj)
            (fun heq => hne (Fin.ext (Fin.mk.inj heq)))
        · intro h i j hi hj hne
          rw [mem_setOfBits_iff] at hi hj
          have hbi : (bs ++ [false]).getD i.val false = true := by
            simpa [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : i.val < bs.length)] using hi
          have hbj : (bs ++ [false]).getD j.val false = true := by
            simpa [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : j.val < bs.length)] using hj
          exact h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            (mem_setOfBits_iff.mpr hbi) (mem_setOfBits_iff.mpr hbj)
            (fun heq => hne (Fin.ext (Fin.mk.inj heq)))
      · have hiff :
            ((∀ i j : Fin k, i ∈ setOfBits k bs → j ∈ setOfBits k bs → i ≠ j →
                G.adjBool (S.getD i.val 0) (S.getD j.val 0) = true) ∧
              ∀ i : Fin k, i ∈ setOfBits k bs →
                ((S.take k).map fun u => G.adjBool S[k] u).getD i.val false = true) ↔
            (∀ i j : Fin (k + 1), i ∈ setOfBits (k + 1) (bs ++ [true]) →
                j ∈ setOfBits (k + 1) (bs ++ [true]) → i ≠ j →
                G.adjBool (S.getD i.val 0) (S.getD j.val 0) = true) := by
          constructor
          · rintro ⟨hcl, hnbr⟩ i j hi hj hne
            rw [mem_setOfBits_iff] at hi hj
            by_cases hik : i.val < k <;> by_cases hjk : j.val < k
            · have hbi : bs.getD i.val false = true := by
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : i.val < bs.length)] using hi
              have hbj : bs.getD j.val false = true := by
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : j.val < bs.length)] using hj
              exact hcl ⟨i.val, hik⟩ ⟨j.val, hjk⟩
                (mem_setOfBits_iff.mpr hbi) (mem_setOfBits_iff.mpr hbj)
                (fun heq => hne (Fin.ext (Fin.mk.inj heq)))
            · have hjeq : j.val = k := by omega
              have hbi : bs.getD i.val false = true := by
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : i.val < bs.length)] using hi
              have ha := hnbr ⟨i.val, hik⟩ (mem_setOfBits_iff.mpr hbi)
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by rw [htlen]; exact hik : i.val < (S.take k).length),
                Option.map_some, Option.getD_some, List.getElem_take,
                Graph.adjBool_eq_true_iff] at ha
              rw [Graph.adjBool_eq_true_iff, hjeq, List.getD_eq_getElem?_getD,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < S.length),
                List.getElem?_eq_getElem (by omega : k < S.length), Option.getD_some,
                Option.getD_some]
              exact ha.symm
            · have hieq : i.val = k := by omega
              have hbj : bs.getD j.val false = true := by
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : j.val < bs.length)] using hj
              have ha := hnbr ⟨j.val, hjk⟩ (mem_setOfBits_iff.mpr hbj)
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by rw [htlen]; exact hjk : j.val < (S.take k).length),
                Option.map_some, Option.getD_some, List.getElem_take] at ha
              rw [hieq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : k < S.length),
                List.getElem?_eq_getElem (by omega : j.val < S.length), Option.getD_some,
                Option.getD_some]
              exact ha
            · exact absurd (Fin.ext (by omega)) hne
          · intro hall
            refine ⟨fun i j hi hj hne => ?_, fun i hi => ?_⟩
            · rw [mem_setOfBits_iff] at hi hj
              have hbi : (bs ++ [true]).getD i.val false = true := by
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : i.val < bs.length)] using hi
              have hbj : (bs ++ [true]).getD j.val false = true := by
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : j.val < bs.length)] using hj
              exact hall ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
                (mem_setOfBits_iff.mpr hbi) (mem_setOfBits_iff.mpr hbj)
                (fun heq => hne (Fin.ext (Fin.mk.inj heq)))
            · rw [mem_setOfBits_iff] at hi
              have hbi : (bs ++ [true]).getD i.val false = true := by
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : i.val < bs.length)] using hi
              have hbk : (bs ++ [true]).getD k false = true := by
                simp [List.getD_eq_getElem?_getD, hbs]
              have ha := hall ⟨k, Nat.lt_succ_self k⟩ ⟨i.val, by omega⟩
                (mem_setOfBits_iff.mpr hbk) (mem_setOfBits_iff.mpr hbi)
                (fun heq => by have := Fin.mk.inj heq; omega)
              have hiS : i.val < S.length := by have := i.isLt; omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem (by rw [htlen]; exact i.isLt : i.val < (S.take k).length),
                Option.map_some, Option.getD_some, List.getElem_take]
              simpa [List.getD_eq_getElem?_getD, show k < S.length by omega, hiS] using ha
        by_cases h1 : ∀ i j : Fin k, i ∈ setOfBits k bs → j ∈ setOfBits k bs → i ≠ j →
            G.adjBool (S.getD i.val 0) (S.getD j.val 0) = true
        · by_cases h2 : ∀ i : Fin k, i ∈ setOfBits k bs →
              ((S.take k).map fun u => G.adjBool S[k] u).getD i.val false = true
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h).2)]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h).1), zero_mul]
  rw [isCliqueTable, hinv S.length le_rfl]
  refine tabulateLSB_congr fun bs _ => ?_
  congr 1; apply propext; constructor <;> intro h i j hi hj hne
  · simpa [List.getD_eq_getElem?_getD, i.isLt, j.isLt] using h i j hi hj hne
  · simpa [List.getD_eq_getElem?_getD, i.isLt, j.isLt] using h i j hi hj hne

lemma length_isCliqueTable (G : Graph) (S : List ℕ) :
    (isCliqueTable G S).length = 2 ^ S.length := by
  rw [isCliqueTable_eq_tabulateLSB, length_tabulateLSB]

lemma mem_isCliqueTable_le_one {G : Graph} {S : List ℕ} {x : ℕ}
    (hx : x ∈ isCliqueTable G S) : x ≤ 1 := by
  rw [isCliqueTable_eq_tabulateLSB] at hx
  obtain ⟨bs, _, rfl⟩ := mem_tabulateLSB_imp hx
  split_ifs <;> decide

theorem computableInO_isCliqueTable :
    ∃ d, ComputableInO (fun p : Graph × List ℕ => isCliqueTable p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat)
      (fun p => 2 ^ p.2.length *
        ((encGraph p.1).length + (encList encNat p.2).length + 1) ^ d)
      (fun p => 2 ^ p.2.length *
        ((encGraph p.1).length + (encList encNat p.2).length + 1) ^ d) := by
  let encCtrl := encPair encGraph (encPair (encList encNat) (encList encNat))
  let encT := encList encNat
  let encSt := encPair encCtrl encT
  have hEmpty_p : ComputableInPolyTime (fun c : Graph × (List ℕ × List ℕ) => c.2.2.isEmpty)
      encCtrl encBool := by fun_prop
  have hNextCtrl_p : ComputableInPolyTime
      (fun c : Graph × (List ℕ × List ℕ) => (c.1, (c.2.1 ++ [c.2.2.headD 0], c.2.2.tail)))
      encCtrl encCtrl := by
    have hG : ComputableInPolyTime (fun c : Graph × (List ℕ × List ℕ) => c.1) encCtrl encGraph :=
      fst _ _
    have hpref : ComputableInPolyTime (fun c : Graph × (List ℕ × List ℕ) => c.2.1)
        encCtrl (encList encNat) := (fst _ _).comp (snd _ _)
    have hrem : ComputableInPolyTime (fun c : Graph × (List ℕ × List ℕ) => c.2.2)
        encCtrl (encList encNat) := (snd _ _).comp (snd _ _)
    have hv : ComputableInPolyTime (fun c : Graph × (List ℕ × List ℕ) => c.2.2.headD 0)
        encCtrl encNat := (ComputableInPolyTime.headD (encA := encNat) 0).comp hrem
    have htail : ComputableInPolyTime (fun c : Graph × (List ℕ × List ℕ) => c.2.2.tail)
        encCtrl (encList encNat) := (ComputableInPolyTime.listTail encNat).comp hrem
    have happ : ComputableInPolyTime
        (fun c : Graph × (List ℕ × List ℕ) => c.2.1 ++ [c.2.2.headD 0])
        encCtrl (encList encNat) :=
      (ComputableInPolyTime.listAppend encNat).comp
        (hpref.pair (hv.cons' (const (encOut := encList encNat) [])))
    have hpr : ComputableInPolyTime
        (fun c : Graph × (List ℕ × List ℕ) => (c.2.1 ++ [c.2.2.headD 0], c.2.2.tail))
        encCtrl (encPair (encList encNat) (encList encNat)) := happ.pair htail
    exact hG.pair hpr
  have hMask_p : ComputableInPolyTime
      (fun c : Graph × (List ℕ × List ℕ) => c.2.1.map fun u => c.1.adjBool (c.2.2.headD 0) u)
      encCtrl (encList encBool) := by
    have hpref : ComputableInPolyTime (fun c : Graph × (List ℕ × List ℕ) => c.2.1)
        encCtrl (encList encNat) := (fst _ _).comp (snd _ _)
    have htest : ComputableInPolyTime
        (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.1.adjBool (p.1.2.2.headD 0) p.2)
        (encPair encCtrl encNat) encBool := by
      have hG : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.1)
          (encPair encCtrl encNat) encGraph := (fst _ _).comp (fst _ _)
      have hv : ComputableInPolyTime (fun p : (Graph × (List ℕ × List ℕ)) × ℕ => p.1.2.2.headD 0)
          (encPair encCtrl encNat) encNat :=
        (ComputableInPolyTime.headD (encA := encNat) 0).comp
          ((snd _ _).comp ((snd _ _).comp (fst _ _)))
      exact Graph.computableInPolyTime_adjBool_comp hG hv (snd _ _)
    exact ComputableInPolyTime.mapWithInput hpref htest
  have hPrefLen_p : ComputableInPolyTime (fun c : Graph × (List ℕ × List ℕ) => c.2.1.length)
      encCtrl encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp ((fst _ _).comp (snd _ _))
  obtain ⟨dE, _, hE⟩ := hEmpty_p.exists_degree
  obtain ⟨dN, _, hN⟩ := hNextCtrl_p.exists_degree
  obtain ⟨dM, _, hM⟩ := hMask_p.exists_degree
  obtain ⟨dL, _, hL⟩ := hPrefLen_p.exists_degree
  obtain ⟨dm, hmask⟩ := computableInO_maskTable
  obtain ⟨dz, hzip⟩ := computableInO_zipTab encUnit encNat encNat
    (ComputableInPolyTime.binary_mul.comp (snd encUnit (encPair encNat encNat)))
  let ds := max (max (max dE dN) (max dM dL)) (max dm dz) + 2
  have hctrl : ComputableInO (Prod.fst : CliqueSt → Graph × (List ℕ × List ℕ)) encSt encCtrl
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ComputableInO.fst encCtrl encT
  have htab : ComputableInO (Prod.snd : CliqueSt → List ℕ) encSt encT
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    ComputableInO.snd encCtrl encT
  have hstep : ComputableInO isCliqueStep encSt encSt
      (fun st => (st.2.length + 2 ^ st.1.2.1.length + 1) *
        ((encCtrl st.1).length + listMax (fun n => (encNat n).length) st.2 + 1) ^ ds)
      (fun st => (st.2.length + 2 ^ st.1.2.1.length + 1) *
        ((encCtrl st.1).length + listMax (fun n => (encNat n).length) st.2 + 1) ^ ds) := by
    have hE_o := hE.inO.comp hctrl
    have hN_o := hN.inO.comp hctrl
    have hM_o := hM.inO.comp hctrl
    have hL_o := hL.inO.comp hctrl
    have hMT_o := hmask.comp hM_o
    have hUnit := ComputableInO.const (encIn := encSt) (encMid := encUnit) ()
    have hhalf := hzip.comp ((hUnit.prod hL_o).prod (htab.prod hMT_o))
    have hnewTab := ComputableInO.listAppend' htab hhalf
    have helse := hN_o.prod hnewTab
    have hfull := hE_o.ite (ComputableInO.id' (encMid := encSt)) helse
    refine hfull.mono (64 * 2 ^ dz + 64) (fun st => ?_) (fun st => ?_)
    all_goals
      dsimp only [Function.comp_def]
      set C := (encCtrl st.1).length + listMax (fun n => (encNat n).length) st.2 + 1
      set L := st.2.length + 2 ^ st.1.2.1.length + 1
      have hC1 : 1 ≤ C := Nat.succ_pos _
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hpowC : ∀ e ≤ ds, C ^ e ≤ C ^ ds := fun e he => Nat.pow_le_pow_right hC1 he
      have h2k : 1 ≤ 2 ^ st.1.2.1.length := Nat.one_le_two_pow
      have hpref_le : st.1.2.1.length ≤ (encCtrl st.1).length := by
        have h1 := length_le_length_encList encNat st.1.2.1
        dsimp only [encCtrl]; rw [length_encPair, length_encPair]; omega
      have hst2_enc : (encT st.2).length ≤ 2 * ((st.2.length + 1) * C) :=
        (length_encList_le_listMax encNat st.2).trans
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by dsimp only [C]; omega)))
      have hctrl_le_C : (encCtrl st.1).length ≤ C := by dsimp only [C]; omega
      have hst_enc : (encSt st).length ≤ 2 * C + 2 * ((st.2.length + 1) * C) + 1 := by
        dsimp only [encSt]; rw [length_encPair]; omega
      have hLC : (st.2.length + 1) * C ≤ L * C ^ ds :=
        Nat.mul_le_mul (by dsimp only [L]; omega) (Nat.le_self_pow (by omega) _)
      have hC_big : C ≤ L * C ^ ds :=
        (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ hL1)
      have h1_big : 1 ≤ L * C ^ ds := Nat.mul_le_mul hL1 (Nat.one_le_pow ds _ hC1)
      have hst_big : (encSt st).length ≤ 5 * (L * C ^ ds) := by linarith
      have hCe : ∀ e ≤ ds, ((encCtrl st.1).length + 1) ^ e ≤ L * C ^ ds := fun e he =>
        ((Nat.pow_le_pow_left (by dsimp only [C]; omega) e).trans (hpowC e he)).trans
          (Nat.le_mul_of_pos_left _ hL1)
      set msk := st.1.2.1.map fun u => st.1.1.adjBool (st.1.2.2.headD 0) u
      have hmt_max : listMax (fun n => (encNat n).length) (maskTable msk) ≤ 1 :=
        listMax_le fun x hx =>
          (length_encNat_mono (mem_maskTable_le_one hx)).trans (by simp [encNat_apply])
      have hmt_len : (maskTable msk).length = 2 ^ st.1.2.1.length := by
        rw [length_maskTable, List.length_map]
      have hmask_big : 2 ^ msk.length * (msk.length + 1) ^ dm ≤ L * C ^ ds := by
        rw [List.length_map]
        exact Nat.mul_le_mul (by dsimp only [L]; omega)
          ((Nat.pow_le_pow_left (by omega) dm).trans (hpowC dm (by omega)))
      have hzip_big : (st.2.length + (maskTable msk).length + 1) *
          (st.1.2.1.length + (encUnit ()).length + listMax (fun n => (encNat n).length) st.2 +
            listMax (fun n => (encNat n).length) (maskTable msk) + 1) ^ dz ≤
          2 ^ dz * (L * C ^ ds) := by
        rw [hmt_len]
        have hbase : st.1.2.1.length + (encUnit ()).length +
            listMax (fun n => (encNat n).length) st.2 +
            listMax (fun n => (encNat n).length) (maskTable msk) + 1 ≤ 2 * C := by
          simp only [encUnit_apply, List.length_nil]; dsimp only [C]; omega
        have hp : _ ^ dz ≤ 2 ^ dz * C ^ ds :=
          (Nat.pow_le_pow_left hbase dz).trans
            ((Nat.mul_pow 2 C dz).symm ▸ Nat.mul_le_mul_left _ (hpowC dz (by omega)))
        calc _ ≤ L * (2 ^ dz * C ^ ds) := Nat.mul_le_mul (by dsimp only [L]; omega) hp
          _ = 2 ^ dz * (L * C ^ ds) := by ring
      have h2dz : 1 ≤ 2 ^ dz := Nat.one_le_two_pow
      have hmul_2dz : L * C ^ ds ≤ 2 ^ dz * (L * C ^ ds) := Nat.le_mul_of_pos_left _ h2dz
      have hE1 := hCe dE (by omega)
      have hN1 := hCe dN (by omega)
      have hM1 := hCe dM (by omega)
      have hL1' := hCe dL (by omega)
      have hrhs : (64 * 2 ^ dz + 64) * (L * C ^ ds + 1) =
          64 * (2 ^ dz * (L * C ^ ds)) + 64 * 2 ^ dz + 64 * (L * C ^ ds) + 64 := by ring
      rw [hrhs]
      split_ifs <;> linarith
  have hinit_p : ComputableInPolyTime
      (fun p : Graph × List ℕ => ((p.1, ([], p.2)), ([1] : List ℕ)))
      (encPair encGraph (encList encNat)) encSt := by
    have h2 : ComputableInPolyTime (fun p : Graph × List ℕ => (([] : List ℕ), p.2))
        (encPair encGraph (encList encNat)) (encPair (encList encNat) (encList encNat)) :=
      (const (encOut := encList encNat) ([] : List ℕ)).pair (snd _ _)
    have h1 : ComputableInPolyTime (fun p : Graph × List ℕ => (p.1, ([], p.2)))
        (encPair encGraph (encList encNat)) encCtrl :=
      (fst _ _).pair h2
    exact h1.pair (const (encOut := encList encNat) [1])
  have hlen_p : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.length)
      (encPair encGraph (encList encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp (snd _ _))
  obtain ⟨di, _, hdi⟩ := hinit_p.exists_degree
  obtain ⟨dl, _, hdl⟩ := hlen_p.exists_degree
  have hinv : ∀ (p : Graph × List ℕ) (k : ℕ), k ≤ p.2.length →
      let st := isCliqueStep^[k] ((p.1, ([], p.2)), [1])
      st.1.2.1.length = k ∧ st.2.length = 2 ^ k ∧ (∀ x ∈ st.2, x ≤ 1) ∧
        (encCtrl st.1).length ≤ 8 * ((encGraph p.1).length + (encList encNat p.2).length + 1) := by
    intro p k
    induction k with
    | zero =>
      intro _
      refine ⟨rfl, rfl, by simp, ?_⟩
      dsimp only [Function.iterate_zero_apply, encCtrl]
      rw [length_encPair, length_encPair, encList_nil, List.length_nil]
      dsimp only; omega
    | succ k ih =>
      intro hk
      obtain ⟨hl1, hl2, hmem, hctrl_le⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set st := isCliqueStep^[k] ((p.1, ([], p.2)), [1])
      have hst_rem : st.1.2.1 = p.2.take k ∧ st.1.2.2 = p.2.drop k ∧ st.1.1 = p.1 := by
        have hgen : ∀ j ≤ p.2.length,
            (isCliqueStep^[j] ((p.1, ([], p.2)), [1])).1 = (p.1, (p.2.take j, p.2.drop j)) := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ihj =>
            intro hj
            rw [Function.iterate_succ_apply', isCliqueStep]
            have hprev := ihj (by omega)
            have hdrop : p.2.drop j = p.2[j] :: p.2.drop (j + 1) :=
              List.drop_eq_getElem_cons (by omega)
            simp only [hprev, hdrop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, List.tail_cons]
            rw [List.take_succ_eq_append_getElem (by omega)]
        have := hgen k (by omega)
        exact ⟨congrArg (fun c => c.2.1) this, congrArg (fun c => c.2.2) this,
          congrArg Prod.fst this⟩
      have hdrop : p.2.drop k = p.2[k] :: p.2.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      have hstep_eq : isCliqueStep st =
          ((p.1, (p.2.take (k + 1), p.2.drop (k + 1))),
            st.2 ++ zipTab (fun a b => a * b) k st.2
              (maskTable ((p.2.take k).map fun u => p.1.adjBool p.2[k] u))) := by
        simp only [isCliqueStep, hst_rem.1, hst_rem.2.1, hst_rem.2.2, hdrop, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
          List.length_take_of_le (show k ≤ p.2.length by omega)]
        rw [List.take_succ_eq_append_getElem (by omega)]
      rw [hstep_eq]
      refine ⟨List.length_take_of_le hk, ?_, ?_, ?_⟩
      · rw [List.length_append, length_zipTab, length_maskTable, List.length_map,
          List.length_take_of_le (by omega), hl2, pow_succ, Nat.mul_two]
        omega
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hmem x hx
        · obtain ⟨u, hu, v, hv, rfl⟩ := mem_zipTab_imp hx
          have hall : ∀ z ∈ st.2 ++ maskTable ((p.2.take k).map fun u => p.1.adjBool p.2[k] u),
              z ≤ 1 := fun z hz => (List.mem_append.mp hz).elim (hmem z) mem_maskTable_le_one
          have hu1 := hall u hu
          have hv1 := hall v hv
          nlinarith
      · have htake_le :
            (encList encNat (p.2.take (k + 1))).length ≤ (encList encNat p.2).length := by
          have h : p.2 = p.2.take (k + 1) ++ p.2.drop (k + 1) := (List.take_append_drop _ _).symm
          conv_rhs => rw [h]
          rw [encList_append, List.length_append]; omega
        have hdrop_le := length_encList_drop_le encNat p.2 (k + 1)
        dsimp only [encCtrl]; rw [length_encPair, length_encPair]; dsimp only; omega
  let R : Graph × List ℕ → ℕ := fun p =>
    (2 * 2 ^ p.2.length + 1) *
      (8 * ((encGraph p.1).length + (encList encNat p.2).length + 1) + 2) ^ ds
  let B : Graph × List ℕ → ℕ := fun p =>
    3 * 2 ^ p.2.length + 16 * ((encGraph p.1).length + (encList encNat p.2).length + 1) + 4
  have hiter := ComputableInO.iterate (γ := Graph × List ℕ) (β := CliqueSt)
    (n := fun p => p.2.length) (init := fun p => ((p.1, ([], p.2)), [1])) (step := isCliqueStep)
    (R := R) (Q := R) (B := B) hdl.inO hdi.inO hstep
    (fun p k hk => by
      obtain ⟨hl1, hl2, hmem, hctrl_le⟩ := hinv p k hk
      have h2k : 2 ^ k ≤ 2 ^ p.2.length := Nat.pow_le_pow_right (by decide) hk
      have hmax1 : listMax (fun n => (encNat n).length)
          (isCliqueStep^[k] ((p.1, ([], p.2)), [1])).2 ≤ 1 :=
        listMax_le fun x hx =>
          (length_encNat_mono (hmem x hx)).trans (by simp [encNat_apply])
      rw [hl1, hl2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) ds))
    (fun p k hk => by
      obtain ⟨hl1, hl2, hmem, hctrl_le⟩ := hinv p k hk
      have h2k : 2 ^ k ≤ 2 ^ p.2.length := Nat.pow_le_pow_right (by decide) hk
      have hmax1 : listMax (fun n => (encNat n).length)
          (isCliqueStep^[k] ((p.1, ([], p.2)), [1])).2 ≤ 1 :=
        listMax_le fun x hx =>
          (length_encNat_mono (hmem x hx)).trans (by simp [encNat_apply])
      rw [hl1, hl2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) ds))
    (fun p k hk => by
      obtain ⟨_, hl2, hmem, hctrl_le⟩ := hinv p k hk
      have h2k : 2 ^ k ≤ 2 ^ p.2.length := Nat.pow_le_pow_right (by decide) hk
      have htab_le := length_encList_nat_le_three_mul _ hmem
      dsimp only [encSt, encT, B]; rw [length_encPair]; omega)
  have hproj := (ComputableInO.snd encCtrl encT).comp hiter
  let D := max (max ds (max di dl)) 2 + 2
  refine ⟨D, hproj.mono (128 * 10 ^ ds + 128 * 3 ^ D + 128) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    dsimp only [Function.comp_def, R, B]
    set M := (encGraph p.1).length + (encList encNat p.2).length + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have h2p : 1 ≤ 2 ^ p.2.length := Nat.one_le_two_pow
    have hplen : p.2.length ≤ M :=
      (length_le_length_encList encNat p.2).trans (by dsimp only [M]; omega)
    have hin : (encPair encGraph (encList encNat) p).length + 1 ≤ 3 * M := by
      rw [length_encPair]; dsimp only [M]; omega
    have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have h1MD : 1 ≤ 2 ^ p.2.length * M ^ D := Nat.mul_le_mul h2p (Nat.one_le_pow D _ hM1)
    have h10ds : 1 ≤ 10 ^ ds := Nat.one_le_pow ds 10 (by decide)
    have h3D : 1 ≤ 3 ^ D := Nat.one_le_pow D 3 (by decide)
    have hpow_in : ∀ e ≤ D, ((encPair encGraph (encList encNat) p).length + 1) ^ e ≤
        3 ^ D * (2 ^ p.2.length * M ^ D) := fun e he => by
      calc _ ≤ (3 * M) ^ e := Nat.pow_le_pow_left hin e
        _ = 3 ^ e * M ^ e := Nat.mul_pow 3 M e
        _ ≤ 3 ^ D * M ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowM e he)
        _ ≤ 3 ^ D * (2 ^ p.2.length * M ^ D) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2p)
    have hR_le : (2 * 2 ^ p.2.length + 1) * (8 * M + 2) ^ ds ≤
        3 * 10 ^ ds * (2 ^ p.2.length * M ^ ds) := by
      have hp : (8 * M + 2) ^ ds ≤ 10 ^ ds * M ^ ds :=
        (Nat.pow_le_pow_left (by omega) ds).trans_eq (Nat.mul_pow 10 M ds)
      calc _ ≤ (3 * 2 ^ p.2.length) * (10 ^ ds * M ^ ds) := Nat.mul_le_mul (by omega) hp
        _ = 3 * 10 ^ ds * (2 ^ p.2.length * M ^ ds) := by ring
    have hR_prod : (p.2.length + 1) * ((2 * 2 ^ p.2.length + 1) * (8 * M + 2) ^ ds) ≤
        6 * 10 ^ ds * (2 ^ p.2.length * M ^ D) := by
      calc _ ≤ (2 * M) * (3 * 10 ^ ds * (2 ^ p.2.length * M ^ ds)) :=
            Nat.mul_le_mul (by omega) hR_le
        _ = 6 * 10 ^ ds * (2 ^ p.2.length * M ^ (ds + 1)) := by rw [pow_succ]; ring
        _ ≤ 6 * 10 ^ ds * (2 ^ p.2.length * M ^ D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpowM (ds + 1) (by omega)))
    have hB_le : 3 * 2 ^ p.2.length + 16 * M + 4 ≤ 23 * (2 ^ p.2.length * M ^ 1) := by
      rw [pow_one]
      have : 2 ^ p.2.length ≤ 2 ^ p.2.length * M := Nat.le_mul_of_pos_right _ hM1
      have : M ≤ 2 ^ p.2.length * M := Nat.le_mul_of_pos_left _ h2p
      have : 1 ≤ 2 ^ p.2.length * M := Nat.mul_le_mul h2p hM1
      linarith
    have hB_prod : (p.2.length + 1) * (3 * 2 ^ p.2.length + 16 * M + 4) ≤
        46 * (2 ^ p.2.length * M ^ D) := by
      calc _ ≤ (2 * M) * (23 * (2 ^ p.2.length * M ^ 1)) := Nat.mul_le_mul (by omega) hB_le
        _ = 46 * (2 ^ p.2.length * M ^ 2) := by ring
        _ ≤ 46 * (2 ^ p.2.length * M ^ D) :=
          Nat.mul_le_mul_left 46 (Nat.mul_le_mul_left _ (hpowM 2 (by omega)))
    have hnat : (encNat p.2.length).length ≤ p.2.length := length_encNat_le_self _
    have hsq_prod : (p.2.length + 1) * ((encNat p.2.length).length + 1) ^ 2 ≤
        8 * (2 ^ p.2.length * M ^ D) := by
      calc _ ≤ (2 * M) * (2 * M) ^ 2 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
        _ = 8 * M ^ 3 := by ring
        _ ≤ 8 * M ^ D := Nat.mul_le_mul_left 8 (hpowM 3 (by omega))
        _ ≤ 8 * (2 ^ p.2.length * M ^ D) :=
          Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ h2p)
    have hst_end : (encSt (isCliqueStep^[p.2.length] ((p.1, ([], p.2)), [1]))).length ≤
        23 * (2 ^ p.2.length * M ^ D) := by
      obtain ⟨_, hl2, hmem, hctrl_le⟩ := hinv p p.2.length le_rfl
      have htab_le := length_encList_nat_le_three_mul _ hmem
      have h1 : (encSt (isCliqueStep^[p.2.length] ((p.1, ([], p.2)), [1]))).length ≤
          3 * 2 ^ p.2.length + 16 * M + 4 := by
        dsimp only [encSt, encT]; rw [length_encPair]; omega
      exact h1.trans (hB_le.trans (Nat.mul_le_mul_left 23
        (Nat.mul_le_mul_left _ (hpowM 1 (by omega)))))
    have hR_one : (2 * 2 ^ p.2.length + 1) * (8 * M + 2) ^ ds ≤
        6 * 10 ^ ds * (2 ^ p.2.length * M ^ D) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hR_prod
    have hB_one : 3 * 2 ^ p.2.length + 16 * M + 4 ≤ 46 * (2 ^ p.2.length * M ^ D) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB_prod
    have hdi_le := hpow_in di (by omega)
    have hdl_le := hpow_in dl (by omega)
    have hmul_sum : (p.2.length + 1) * (((2 * 2 ^ p.2.length + 1) * (8 * M + 2) ^ ds) +
        (3 * 2 ^ p.2.length + 16 * M + 4) + ((encNat p.2.length).length + 1) ^ 2) =
        (p.2.length + 1) * ((2 * 2 ^ p.2.length + 1) * (8 * M + 2) ^ ds) +
          (p.2.length + 1) * (3 * 2 ^ p.2.length + 16 * M + 4) +
          (p.2.length + 1) * ((encNat p.2.length).length + 1) ^ 2 := by ring
    have hnat_big : (encNat p.2.length).length ≤ 2 ^ p.2.length * M ^ D :=
      hnat.trans (hplen.trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ h2p)))
    have h6 : 6 * 10 ^ ds * (2 ^ p.2.length * M ^ D) =
        6 * (10 ^ ds * (2 ^ p.2.length * M ^ D)) := by ring
    rw [h6] at hR_prod hR_one
    have hrhs_exp : (128 * 10 ^ ds + 128 * 3 ^ D + 128) * (2 ^ p.2.length * M ^ D + 1) =
        128 * (10 ^ ds * (2 ^ p.2.length * M ^ D)) + 128 * 10 ^ ds +
        128 * (3 ^ D * (2 ^ p.2.length * M ^ D)) + 128 * 3 ^ D +
        128 * (2 ^ p.2.length * M ^ D) + 128 := by ring
    rw [hrhs_exp]
    dsimp only [encSt, encT] at hst_end ⊢
    first
    | (rw [hmul_sum]
       have htot := Nat.add_le_add
         (Nat.add_le_add (Nat.add_le_add hdl_le hdi_le)
           (Nat.add_le_add (Nat.add_le_add hR_prod hB_prod) hsq_prod))
         hst_end
       exact htot.trans (by omega))
    | (have htot := Nat.add_le_add
         (Nat.add_le_add
           (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hdl_le hdi_le) hR_one) hB_one)
           hnat_big)
         hst_end
       exact htot.trans (by omega))

/-! ### 4. Integer Scalar Tables and `ArithOp ℤ` Decoding -/

/-- Representative of `z : ℤ` in `{0, ..., q - 1}` (matching `(z : ZMod q).val` when `q ≠ 0`). -/
@[expose] def intModNat (q : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then (q - z.natAbs % q) % q else z.natAbs % q

lemma intModNat_eq_zmod_val (q : ℕ) [NeZero q] (z : ℤ) :
    intModNat q z = (z : ZMod q).val := by
  have hq : 0 < q := NeZero.pos q
  have hcast : ((intModNat q z : ℕ) : ZMod q) = (z : ZMod q) := by
    unfold intModNat
    split_ifs with hlt
    · have hmod : z.natAbs % q < q := Nat.mod_lt _ hq
      have hz : (z : ZMod q) = -(z.natAbs : ZMod q) := by
        have h : z = -(z.natAbs : ℤ) := by omega
        conv_lhs => rw [h]
        simp
      rw [ZMod.natCast_mod, Nat.cast_sub hmod.le, ZMod.natCast_self, zero_sub,
        ZMod.natCast_mod, hz]
    · have hz : (z : ZMod q) = (z.natAbs : ZMod q) := by
        have h : z = (z.natAbs : ℤ) := by omega
        conv_lhs => rw [h]
        simp
      rw [ZMod.natCast_mod, hz]
  have hltq : intModNat q z < q := by
    unfold intModNat; split_ifs <;> exact Nat.mod_lt _ hq
  rw [← hcast, ZMod.val_natCast_of_lt hltq]

/-- Tag of an integer arithmetic gate: `0` for `add`, `1` for `mul`, `2` for `const`. -/
@[expose] def arithOpKind : ArithOp ℤ → ℕ
  | .add => 0
  | .mul => 1
  | .const _ => 2

/-- Constant value modulo `q` carried by a gate (`0` for `add`/`mul`). -/
@[expose] def arithOpConstMod (q : ℕ) : ArithOp ℤ → ℕ
  | .const z => intModNat q z
  | _ => 0

private lemma polyTime_arithOpBits :
    ComputableInPolyTime encArithOpInt encArithOpInt encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

private lemma encArithOpInt_const (z : ℤ) :
    encArithOpInt (.const z) = true :: decide (z < 0) :: z.natAbs.bits := by
  change encSum encBool encIntBin (.inr z) = _
  rw [encSum_inr, encIntBin_apply]

theorem polyTime_arithOpKind : ComputableInPolyTime arithOpKind encArithOpInt encUnary := by
  have hb0 : ComputableInPolyTime (fun op : ArithOp ℤ => (encArithOpInt op).getD 0 false)
      encArithOpInt encBool :=
    ComputableInPolyTime.bitsGetDWithInput polyTime_arithOpBits (const (encOut := encUnary) 0) false
  have hb1 : ComputableInPolyTime (fun op : ArithOp ℤ => (encArithOpInt op).getD 1 false)
      encArithOpInt encBool :=
    ComputableInPolyTime.bitsGetDWithInput polyTime_arithOpBits (const (encOut := encUnary) 1) false
  have hite : ComputableInPolyTime
      (fun op : ArithOp ℤ =>
        if (encArithOpInt op).getD 0 false then 2
        else if (encArithOpInt op).getD 1 false then 1 else 0)
      encArithOpInt encUnary :=
    ComputableInPolyTime.ite hb0 (const 2) (ComputableInPolyTime.ite hb1 (const 1) (const 0))
  convert hite using 1
  funext op
  cases op with
  | add => rfl
  | mul => rfl
  | const z => simp [arithOpKind, encArithOpInt_const]

theorem polyTime_arithOpConstMod :
    ComputableInPolyTime (fun p : ℕ × ArithOp ℤ => arithOpConstMod p.1 p.2)
      (encPair encNat encArithOpInt) encNat := by
  let encIn := encPair encNat encArithOpInt
  have hq : ComputableInPolyTime (Prod.fst : ℕ × ArithOp ℤ → ℕ) encIn encNat := fst _ _
  have hop : ComputableInPolyTime (fun p : ℕ × ArithOp ℤ => encArithOpInt p.2) encIn encBits :=
    polyTime_arithOpBits.comp (snd _ _)
  have hb0 : ComputableInPolyTime (fun p : ℕ × ArithOp ℤ => (encArithOpInt p.2).getD 0 false)
      encIn encBool :=
    ComputableInPolyTime.bitsGetDWithInput hop (const (encOut := encUnary) 0) false
  have hb1 : ComputableInPolyTime (fun p : ℕ × ArithOp ℤ => (encArithOpInt p.2).getD 1 false)
      encIn encBool :=
    ComputableInPolyTime.bitsGetDWithInput hop (const (encOut := encUnary) 1) false
  have hdrop : ComputableInPolyTime (fun p : ℕ × ArithOp ℤ => (encArithOpInt p.2).drop 2)
      encIn encBits :=
    ComputableInPolyTime.bitsDropWithInput hop (const (encOut := encUnary) 2)
  let mag : ℕ × ArithOp ℤ → ℕ := fun p => match p.2 with | .const z => z.natAbs | _ => 0
  have hmag : ComputableInPolyTime mag encIn encNat := by
    obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := hdrop
    refine ⟨t, s, ht, hs, k, S, hfin, tm, fun p => ?_⟩
    have heq : encNat (mag p) = (encArithOpInt p.2).drop 2 := by
      rcases p with ⟨q, op⟩
      cases op with
      | add => rfl
      | mul => rfl
      | const z => simp [mag, encArithOpInt_const, encNat_apply]
    simpa [encBits_apply, heq] using htm p
  have hmod : ComputableInPolyTime (fun p : ℕ × ArithOp ℤ => mag p % p.1) encIn encNat :=
    ComputableInPolyTime.binary_mod' hmag hq
  have hneg : ComputableInPolyTime (fun p : ℕ × ArithOp ℤ => (p.1 - mag p % p.1) % p.1)
      encIn encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_sub' hq hmod) hq
  have hite : ComputableInPolyTime
      (fun p : ℕ × ArithOp ℤ =>
        if (encArithOpInt p.2).getD 0 false then
          if (encArithOpInt p.2).getD 1 false then (p.1 - mag p % p.1) % p.1 else mag p % p.1
        else 0) encIn encNat :=
    ComputableInPolyTime.ite hb0 (ComputableInPolyTime.ite hb1 hneg hmod) (const 0)
  convert hite using 1
  funext ⟨q, op⟩
  cases op with
  | add => rfl
  | mul => rfl
  | const z =>
    simp [arithOpConstMod, intModNat, mag, encArithOpInt_const]

/-- LSB-indexed `2^p` table of the scalar `c % q` in `SubsetConvRing (Fin p) (ZMod q)`. -/
@[expose] def sqScalar (q p c : ℕ) : List ℕ :=
  (sqOne q p).map fun x => (x * c) % q

lemma length_sqOne (q p : ℕ) : (sqOne q p).length = 2 ^ p := by
  have h : ∀ k : ℕ,
      (((fun s : List ℕ × List ℕ => (s.1 ++ s.2, s.2 ++ s.2))^[k] ([1 % q], [0])).1.length =
          2 ^ k) ∧
      (((fun s : List ℕ × List ℕ => (s.1 ++ s.2, s.2 ++ s.2))^[k] ([1 % q], [0])).2.length =
          2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp [List.length_append, ih.1, ih.2, pow_succ, Nat.mul_two]
  exact (h p).1

lemma length_sqScalar (q p c : ℕ) : (sqScalar q p c).length = 2 ^ p := by
  rw [sqScalar, List.length_map, length_sqOne]

lemma sqScalar_eq_toTable (q p : ℕ) [NeZero q] (z : ℤ) :
    sqScalar q p (intModNat q z) =
      toTable q p (algebraMap ℤ (SubsetConvRing (Fin p) (ZMod q)) z) := by
  rw [sqScalar, sqOne_eq_toTable, toTable_eq_tabulateLSB, map_tabulateLSB,
    toTable_eq_tabulateLSB]
  refine tabulateLSB_congr fun bs _ => ?_
  have hz : ∀ (k : ℤ) (S : Finset (Fin p)),
      ((algebraMap ℤ (SubsetConvRing (Fin p) (ZMod q)) k).toFun S) =
        if S = ∅ then (k : ZMod q) else 0 := by
    intro k S
    change ((k : SubsetConvRing (Fin p) (ZMod q)).toFun S) = _
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, SubsetConvRing.add_toFun, ih, SubsetConvRing.one_toFun]
      split_ifs <;> simp
    | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, SubsetConvRing.sub_toFun, ih, SubsetConvRing.one_toFun]
      split_ifs <;> simp
  rw [hz, SubsetConvRing.one_toFun, intModNat_eq_zmod_val]
  split_ifs with hS
  · have hcast : ((((1 : ZMod q).val * (z : ZMod q).val) % q : ℕ) : ZMod q) = (z : ZMod q) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, one_mul]
    have hlt : ((1 : ZMod q).val * (z : ZMod q).val) % q < q := Nat.mod_lt _ (NeZero.pos q)
    exact (ZMod.val_natCast_of_lt hlt).symm.trans (congrArg ZMod.val hcast)
  · simp

theorem computableInO_sqScalar :
    ∃ d, ComputableInO (fun x : (ℕ × ℕ) × ℕ => sqScalar x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encUnary) encNat) (encList encNat)
      (fun x => 2 ^ x.1.2 * (x.1.2 + (encNat x.1.1).length + (encNat x.2).length + 1) ^ d)
      (fun x => 2 ^ x.1.2 * (x.1.2 + (encNat x.1.1).length + (encNat x.2).length + 1) ^ d) := by
  let encIn := encPair (encPair encNat encUnary) encNat
  obtain ⟨d1, h1⟩ := computableInO_sqOne
  obtain ⟨dm, hm⟩ := computableInO_mapList (encPair encNat encNat) encNat encNat
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' (snd _ _) ((snd encNat encNat).comp (fst _ _)))
      ((fst encNat encNat).comp (fst _ _)))
  have hqc : ComputableInO (fun x : (ℕ × ℕ) × ℕ => (x.1.1, x.2)) encIn (encPair encNat encNat)
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    (((ComputableInO.fst encNat encUnary).comp
        (ComputableInO.fst (encPair encNat encUnary) encNat)).prod
      (ComputableInO.snd (encPair encNat encUnary) encNat)).mono 4
      (fun x => by dsimp only [encIn]; rw [length_encPair]; omega)
      (fun x => by dsimp only [encIn]; rw [length_encPair]; omega)
  have hone : ComputableInO (fun x : (ℕ × ℕ) × ℕ => sqOne x.1.1 x.1.2) encIn (encList encNat)
      (fun x => (encIn x).length + 2 ^ x.1.2 * (x.1.2 + (encNat x.1.1).length + 1) ^ d1)
      (fun x => (encIn x).length + 2 ^ x.1.2 * (x.1.2 + (encNat x.1.1).length + 1) ^ d1) :=
    (h1.comp (ComputableInO.fst (encPair encNat encUnary) encNat)).mono 2
      (fun _ => by dsimp only [encIn]; omega) (fun _ => by dsimp only [encIn]; omega)
  have hcomp := hm.comp (hqc.prod hone)
  let D := max d1 dm + 2
  refine ⟨D, (hcomp.mono (16 * 5 ^ dm + 16) (fun x => ?_) (fun x => ?_)).of_enc_eq fun _ => rfl⟩
  all_goals
    dsimp only [Function.comp_def, encIn]
    set M := x.1.2 + (encNat x.1.1).length + (encNat x.2).length + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have h2p : 1 ≤ 2 ^ x.1.2 := Nat.one_le_two_pow
    have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have hin : (encPair (encPair encNat encUnary) encNat x).length ≤ 4 * M + 3 := by
      rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate]
      dsimp only [M]; omega
    have h1len : (sqOne x.1.1 x.1.2).length = 2 ^ x.1.2 := length_sqOne _ _
    have h1max : listMax (fun n => (encNat n).length) (sqOne x.1.1 x.1.2) ≤ 1 := by
      refine listMax_le fun y hy => ?_
      have hmem : ∀ k : ℕ, ∀ z ∈ ((fun s : List ℕ × List ℕ =>
          (s.1 ++ s.2, s.2 ++ s.2))^[k] ([1 % x.1.1], [0])).1, z ≤ 1 := by
        have hboth : ∀ k : ℕ,
            (∀ z ∈ ((fun s : List ℕ × List ℕ => (s.1 ++ s.2, s.2 ++ s.2))^[k] ([1 % x.1.1], [0])).1,
              z ≤ 1) ∧
            (∀ z ∈ ((fun s : List ℕ × List ℕ => (s.1 ++ s.2, s.2 ++ s.2))^[k] ([1 % x.1.1], [0])).2,
              z ≤ 1) := by
          intro k
          induction k with
          | zero =>
            refine ⟨fun z hz => ?_, by simp⟩
            simp only [Function.iterate_zero_apply, List.mem_singleton] at hz
            subst hz; exact Nat.mod_le 1 _
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact ⟨fun z hz => (List.mem_append.mp hz).elim (ih.1 z) (ih.2 z),
              fun z hz => (List.mem_append.mp hz).elim (ih.2 z) (ih.2 z)⟩
        exact fun k => (hboth k).1
      exact (length_encNat_mono (hmem x.1.2 y hy)).trans (by simp [encNat_apply])
    have hqc_len : (encPair encNat encNat (x.1.1, x.2)).length ≤ 2 * M + 1 := by
      rw [length_encPair]; dsimp only [M]; omega
    have hbase : (encPair encNat encNat (x.1.1, x.2)).length +
        listMax (fun n => (encNat n).length) (sqOne x.1.1 x.1.2) + 1 ≤ 5 * M := by omega
    have hm_big : ((sqOne x.1.1 x.1.2).length + 1) *
        ((encPair encNat encNat (x.1.1, x.2)).length +
          listMax (fun n => (encNat n).length) (sqOne x.1.1 x.1.2) + 1) ^ dm ≤
        2 * 5 ^ dm * (2 ^ x.1.2 * M ^ D) := by
      rw [h1len]
      have hp : _ ^ dm ≤ 5 ^ dm * M ^ D :=
        (Nat.pow_le_pow_left hbase dm).trans
          ((Nat.mul_pow 5 M dm).symm ▸ Nat.mul_le_mul_left _ (hpowM dm (by omega)))
      calc _ ≤ (2 * 2 ^ x.1.2) * (5 ^ dm * M ^ D) := Nat.mul_le_mul (by omega) hp
        _ = 2 * 5 ^ dm * (2 ^ x.1.2 * M ^ D) := by ring
    have hd1_big : 2 ^ x.1.2 * (x.1.2 + (encNat x.1.1).length + 1) ^ d1 ≤ 2 ^ x.1.2 * M ^ D :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [M]; omega) d1).trans
        (hpowM d1 (by omega)))
    have hM_big : M ≤ 2 ^ x.1.2 * M ^ D :=
      (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ h2p)
    have h1_big : 1 ≤ 2 ^ x.1.2 * M ^ D := Nat.mul_le_mul h2p (Nat.one_le_pow D _ hM1)
    have h5dm : 1 ≤ 5 ^ dm := Nat.one_le_pow dm 5 (by decide)
    nlinarith

/-! ### Semantic API lemmas for `ArithOp ℤ` tags and scalar reduction -/

lemma intModNat_lt {q : ℕ} (hq : 0 < q) (z : ℤ) : intModNat q z < q := by
  unfold intModNat; split_ifs <;> exact Nat.mod_lt _ hq

lemma arithOpKind_add : arithOpKind .add = 0 := rfl

lemma arithOpKind_mul : arithOpKind .mul = 1 := rfl

lemma arithOpKind_const (z : ℤ) : arithOpKind (.const z) = 2 := rfl

lemma arithOpConstMod_add (q : ℕ) : arithOpConstMod q .add = 0 := rfl

lemma arithOpConstMod_mul (q : ℕ) : arithOpConstMod q .mul = 0 := rfl

lemma arithOpConstMod_const (q : ℕ) (z : ℤ) : arithOpConstMod q (.const z) = intModNat q z := rfl

lemma length_encNat_arithOpConstMod_le (q : ℕ) (op : ArithOp ℤ) :
    (encNat (arithOpConstMod q op)).length ≤ (encNat q).length + (encArithOpInt op).length := by
  cases op with
  | add => simp [arithOpConstMod, encNat_apply]
  | mul => simp [arithOpConstMod, encNat_apply]
  | const z =>
    simp only [arithOpConstMod, intModNat]
    have hmag : (encNat z.natAbs).length ≤ (encArithOpInt (.const z)).length := by
      rw [encArithOpInt_const]; simp only [encNat_apply, List.length_cons]; omega
    split_ifs
    · have hlt : (q - z.natAbs % q) % q ≤ q := (Nat.mod_le _ _).trans (Nat.sub_le _ _)
      exact (length_encNat_mono hlt).trans (Nat.le_add_right _ _)
    · exact ((length_encNat_mod_le _ _).trans hmag).trans (Nat.le_add_left _ _)

end Papers.arxiv_2509_12347
