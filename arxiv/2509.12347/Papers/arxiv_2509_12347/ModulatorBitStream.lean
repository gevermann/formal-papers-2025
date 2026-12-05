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

public import Papers.arxiv_2509_12347.PolynomialIdentity
public import Papers.arxiv_2509_12347.SquarefreeRingStream

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime Selection, Sampling Bit-Width, Bit-Stream Parsing, and Flat-Array Slicing

This module supplies the low-level multi-tape Turing machine streaming primitives needed for the
`O*(2^p)` randomized modulator algorithm:

* `findPrime` and `bitWidth`: polynomial-time trial-division prime selection in `[m, 2m]`
  (certified via `exists_prime_le_two_mul`) and unary bit-width `Nat.size m` (`m < 2 ^ bitWidth m`).
* `bitsValBE`, `bitsValEquiv`, `bitsChunkEquiv`, and `bitsToNatsMod`: linear-time streaming
  parser splitting a length-`(K * w)` raw bitstring into `K` near-uniform residues modulo `q`
  in `O((|seed| + 1) · (|encNat q| + w + 1)^d)` time and space.
* `sliceList`: linear-time streaming extractor `(L.drop start).take len` on flat `List ℕ` arrays
  in `O((|L| + 1) · poly(log |L|, maxItemLen))` time and space, avoiding `O(|L|^2)` indexing.
-/

public section

namespace Papers.arxiv_2509_12347

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Polynomial-Time Prime Selection and Bit-Width -/

/-- Executable trial-division primality test. -/
@[expose] def isPrimeNat (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range q).all fun d => decide (d < 2) || decide (q % d ≠ 0)

lemma isPrimeNat_eq_true_iff {q : ℕ} : isPrimeNat q = true ↔ Nat.Prime q := by
  simp only [isPrimeNat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨hq2, hdiv⟩
    refine ⟨hq2, fun m hm hmd => ?_⟩
    by_contra hm1
    have hge2 : ¬ m < 2 := by
      have hm0 : m ≠ 0 := by rintro rfl; simp at hmd; omega
      omega
    exact (hdiv m hm).resolve_left hge2 (Nat.mod_eq_zero_of_dvd hmd)
  · rintro ⟨hq2, hprime⟩
    refine ⟨hq2, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right; intro hmod
      have hd1 := hprime d hd (Nat.dvd_of_mod_eq_zero hmod)
      omega

/-- Smallest prime in `[m, 2m]` (defaulting to `2` when `m < 2`). -/
@[expose] def findPrime (m : ℕ) : ℕ :=
  (((List.range (m + 1)).map fun i => m + i).filter isPrimeNat).headD 2

lemma findPrime_spec {m : ℕ} (hm : 2 ≤ m) :
    Nat.Prime (findPrime m) ∧ m ≤ findPrime m ∧ findPrime m ≤ 2 * m := by
  obtain ⟨q, hqp, hmq, hq2m⟩ := exists_prime_le_two_mul hm
  let L := ((List.range (m + 1)).map fun i => m + i).filter isPrimeNat
  have hqmem : q ∈ L := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q - m, List.mem_range.mpr (by omega), by omega⟩,
      isPrimeNat_eq_true_iff.mpr hqp⟩
  cases hL : L with
  | nil => rw [hL] at hqmem; simp at hqmem
  | cons a t =>
    have ha : a ∈ L := hL ▸ List.mem_cons_self
    obtain ⟨hmem, hpr⟩ := List.mem_filter.mp ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hi
    change (L.headD 2).Prime ∧ m ≤ L.headD 2 ∧ L.headD 2 ≤ 2 * m
    rw [hL, List.headD_cons]
    exact ⟨isPrimeNat_eq_true_iff.mp hpr, by omega, by omega⟩

theorem polyTime_isPrimeNat : ComputableInPolyTime isPrimeNat encUnary encBool := by
  unfold isPrimeNat
  have h1 : ComputableInPolyTime (fun q : ℕ => decide (2 ≤ q)) encUnary encBool :=
    ComputableInPolyTime.unary_le.comp
      ((const (encOut := encUnary) 2).pair
        (by fun_prop : ComputableInPolyTime id encUnary encUnary))
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (p.2 < 2) || decide (p.1 % p.2 ≠ 0))
      (encPair encUnary encUnary) encBool := by
    have ha : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2))
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.unary_lt.comp
        ((snd encUnary encUnary).pair (const (encOut := encUnary) 2))
    have hb : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 % p.2 ≠ 0))
        (encPair encUnary encUnary) encBool := by
      have heq : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2 == 0)
          (encPair encUnary encUnary) encBool :=
        ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_mod' (fst _ _) (snd _ _))
          (const 0)
      have hnot := ComputableInPolyTime.bool_not.comp heq
      convert hnot using 1
      funext p; by_cases h : p.1 % p.2 = 0 <;> simp [h]
    exact ComputableInPolyTime.bool_or.comp (ha.pair hb)
  have hall : ComputableInPolyTime
      (fun q : ℕ => (List.range q).all fun d => decide (d < 2) || decide (q % d ≠ 0))
      encUnary encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) hinner
  exact ComputableInPolyTime.bool_and.comp (h1.pair hall)

theorem polyTime_findPrime_unary : ComputableInPolyTime findPrime encUnary encUnary := by
  unfold findPrime
  have hmap : ComputableInPolyTime (fun m : ℕ => (List.range (m + 1)).map fun i => m + i)
      encUnary (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) (by fun_prop)
  have hfilt : ComputableInPolyTime
      (fun m : ℕ => ((List.range (m + 1)).map fun i => m + i).filter isPrimeNat)
      encUnary (encList encUnary) :=
    (ComputableInPolyTime.filter polyTime_isPrimeNat).comp hmap
  exact (ComputableInPolyTime.headD (encL := encList encUnary) 2).comp hfilt

theorem polyTime_findPrime : ComputableInPolyTime findPrime encUnary encNat :=
  ComputableInPolyTime.unary_to_binary.comp polyTime_findPrime_unary

/-- Unary sampling bit-width `Nat.size m` satisfying `m < 2 ^ bitWidth m` and `bitWidth m ≤ m`. -/
@[expose] def bitWidth (m : ℕ) : ℕ :=
  m.size

lemma bitWidth_spec (m : ℕ) : m ≤ 2 ^ bitWidth m ∧ bitWidth m ≤ m := by
  refine ⟨(Nat.lt_size_self m).le, ?_⟩
  simpa [bitWidth, encNat_apply, Nat.size_eq_bits_len] using length_encNat_le_self m

lemma bitWidth_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ bitWidth m :=
  Nat.size_pos.mpr hm

theorem polyTime_bitWidth : ComputableInPolyTime bitWidth encUnary encUnary := by
  have hlen : ComputableInPolyTime (fun n : ℕ => n.size) encNat encUnary := by
    have hts : ComputableInTimeAndSpace (fun n : ℕ => n.size) encNat encUnary
        (fun n => 4 * (encNat n).length + 8) (fun _ => 0) := by
      obtain ⟨k, State, hfin, tm, htm⟩ := ComputableInTimeAndSpace.length_bits
      refine ⟨k, State, hfin, tm, fun n => ?_⟩
      simpa [encNat_apply, encBits_apply, Nat.size_eq_bits_len] using htm (encNat n)
    exact hts.computableInPolyTime (t := fun l => 4 * l + 8)
      ⟨2, Filter.eventually_atTop.mpr ⟨8, fun l hl => by nlinarith⟩⟩
  exact hlen.comp ComputableInPolyTime.unary_to_binary

/-! ### 2. Single-Pass Bit-Stream Emitter and Big-Endian Block Bijection -/

/-- Pure list-valued streaming emitter corresponding to `Turing.MultiTapeTM.streamEmit`. -/
@[expose] def streamEmitList {α σ β : Type*} (next : σ × α → σ) (emit : σ × α → List β) :
    σ → List α → List β
  | _, [] => []
  | s, a :: l => emit (s, a) ++ streamEmitList next emit (next (s, a)) l

private lemma encList_streamEmitList {α σ β : Type*} (encB : β ↪ List Bool)
    (next : σ × α → σ) (emit : σ × α → List β) (s : σ) (l : List α) :
    encList encB (streamEmitList next emit s l) =
      streamEmit next (fun p => encList encB (emit p)) s l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [streamEmitList, encList_append, streamEmit, ih]

lemma streamEmitList_append {α σ β : Type*} (next : σ × α → σ) (emit : σ × α → List β)
    (s : σ) (l₁ l₂ : List α) :
    streamEmitList next emit s (l₁ ++ l₂) =
      streamEmitList next emit s l₁ ++
        streamEmitList next emit (l₁.foldl (fun st a => next (st, a)) s) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [streamEmitList]
  | cons a l₁ ih =>
    simp only [List.cons_append, streamEmitList, List.foldl_cons, ih, List.append_assoc]

/-- Single-pass streaming emitter over raw bitstrings paired with a framed initial state
`(init x, bits x)` on `encPair encS encBits`. -/
private theorem computableInTimeAndSpace_streamFold_pair_bits {σ β γ : Type}
    {encS : σ ↪ List Bool} {encB : β ↪ List Bool} {encIn : γ ↪ List Bool}
    (init : γ → σ) (bits : γ → List Bool)
    (hL : ∀ x, encIn x = encPair encS encBits (init x, bits x))
    {next : σ × Bool → σ} {emit : σ × Bool → List β} {g : γ → List β}
    (hnext : ComputableInPolyTime next (encPair encS encBool) encS)
    (hemit : ComputableInPolyTime emit (encPair encS encBool) (encList encB))
    (hg : ∀ x, encList encB (g x) =
      streamEmit next (fun p => encList encB (emit p)) (init x) (bits x))
    {lMax : γ → ℕ}
    (hS : ∀ x j, j ≤ (bits x).length →
      (encS (streamState (init x) next (bits x) j)).length ≤ lMax x)
    (h1 : ∀ x, 1 ≤ lMax x) :
    ∃ c d, ComputableInTimeAndSpace g encIn (encList encB)
      (fun x => c * ((encIn x).length + ((bits x).length + 1) * (lMax x + 1) ^ d + 1))
      (fun x => c * ((lMax x + 1) ^ d + 1)) := by
  obtain ⟨cn, dn, _, _, _, tmn, htn⟩ := Internal.NormalForm.polyTime hnext
  obtain ⟨ce, de, _, _, _, tme, hte⟩ := Internal.NormalForm.polyTime hemit
  obtain ⟨cf, hf⟩ := computableInTimeAndSpace_of_const (encIn := encS) (encOut := encUnit) ()
  let d := max dn de + 1
  let K := 3 ^ d * (cn + ce + 1) + 4
  let reader : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩
  have hstep_pow : ∀ x j (hj : j < (bits x).length),
      cn * ((encPair encS encBool (streamState (init x) next (bits x) j, (bits x)[j])).length +
          1) ^ dn ≤ cn * (3 ^ d * (lMax x + 1) ^ d) ∧
        ce * ((encPair encS encBool (streamState (init x) next (bits x) j, (bits x)[j])).length +
            1) ^ de ≤ ce * (3 ^ d * (lMax x + 1) ^ d) := by
    intro x j hj
    have hs0 := hS x j hj.le
    have hlen_p : (encPair encS encBool
        (streamState (init x) next (bits x) j, (bits x)[j])).length + 1 ≤ 3 * (lMax x + 1) := by
      have := h1 x
      simp only [length_encPair, encBool_apply, List.length_singleton]; omega
    have hpow_le : ∀ {e : ℕ}, e ≤ d →
        ((encPair encS encBool
          (streamState (init x) next (bits x) j, (bits x)[j])).length + 1) ^ e ≤
          3 ^ d * (lMax x + 1) ^ d := by
      intro e he
      exact (Nat.pow_le_pow_left hlen_p e).trans
        ((Nat.pow_le_pow_right (by omega) he).trans_eq (Nat.mul_pow _ _ _))
    exact ⟨Nat.mul_le_mul_left _ (hpow_le (by omega)),
      Nat.mul_le_mul_left _ (hpow_le (by omega))⟩
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := g) (encOut := encList encB) (encF := encUnit)
    reader (fun b => [b]) (fun _ => List.cons_ne_nil _ _)
    (fun a rest => by simp [reader, InputReader.read])
    init bits
    (fun x => by rw [hL x, encPair_apply]; simp [encBits_apply])
    ⟨_, _, inferInstance, tmn, htn⟩ ⟨_, _, inferInstance, tme, hte⟩
    hf.computableTidilyInTimeAndSpace
    (fun x => by simp [hg x, encUnit_apply])
    (roundCost := fun x _ => K * (lMax x + 1) ^ d)
    (sMax := fun x => K * (lMax x + 1) ^ d)
    (lMax := lMax)
    (fun x j hj => by
      obtain ⟨h1', h2'⟩ := hstep_pow x j hj
      have hl1 : lMax x + 1 ≤ (lMax x + 1) ^ d := Nat.le_self_pow (by omega) _
      have h3mul : 3 * (lMax x + 1) ^ d ≤ 3 ^ d * (lMax x + 1) ^ d :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 3)
      have hsj := hS x j hj.le
      have hsj1 := hS x (j + 1) hj
      have ha : (encBool (bits x)[j]).length ≤ lMax x := by
        have := h1 x; simp [encBool_apply]; omega
      have hK_eq : K * (lMax x + 1) ^ d =
          cn * (3 ^ d * (lMax x + 1) ^ d) + ce * (3 ^ d * (lMax x + 1) ^ d) +
            3 ^ d * (lMax x + 1) ^ d + 4 * (lMax x + 1) ^ d := by
        dsimp only [K]; ring
      linarith)
    (fun x j hj => by
      obtain ⟨h1', h2'⟩ := hstep_pow x j hj
      calc _ ≤ cn * (3 ^ d * (lMax x + 1) ^ d) + ce * (3 ^ d * (lMax x + 1) ^ d) :=
            Nat.add_le_add h1' h2'
        _ = (3 ^ d * (cn + ce)) * (lMax x + 1) ^ d := by ring
        _ ≤ K * (lMax x + 1) ^ d := Nat.mul_le_mul_right _
            ((Nat.mul_le_mul_left (3 ^ d) (Nat.le_succ (cn + ce))).trans (Nat.le_add_right _ 4)))
    hS (fun x j _ => by have := h1 x; simp [encBool_apply]; omega)
  have hl (x : γ) : lMax x ≤ (lMax x + 1) ^ d :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  refine ⟨c * (2 * cf + K + 4), d, hc.computableInTimeAndSpace.mono (fun x => ?_) (fun x => ?_)⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hl := hl x
    set A := (encIn x).length
    set B := ((bits x).length + 1) * (lMax x + 1) ^ d
    have hKl : (bits x).length * (K * (lMax x + 1) ^ d) ≤ K * B := by
      calc (bits x).length * (K * (lMax x + 1) ^ d)
          = K * ((bits x).length * (lMax x + 1) ^ d) := by ring
        _ ≤ K * B := Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hB_ge : lMax x ≤ B := hl.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hc_le : 2 * cf + 2 + A + (bits x).length * (K * (lMax x + 1) ^ d) + lMax x + 1 ≤
        (2 * cf + K + 4) * (A + B + 1) := by
      have h1' : (bits x).length * (K * (lMax x + 1) ^ d) + lMax x ≤ (K + 1) * B := by linarith
      nlinarith
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (by linarith)
  · have hl := hl x
    rw [Nat.mul_assoc]; refine Nat.mul_le_mul_left c ?_
    have hge1 : 1 ≤ (lMax x + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    have heq : (2 * cf + K + 4) * ((lMax x + 1) ^ d + 1) =
        2 * cf * ((lMax x + 1) ^ d + 1) + K * (lMax x + 1) ^ d + K +
          4 * (lMax x + 1) ^ d + 4 := by ring
    rw [heq]; omega

/-- Big-endian unsigned integer value of a bit list. -/
@[expose] def bitsValBE (l : List Bool) : ℕ :=
  l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

lemma bitsValBE_lt_two_pow (l : List Bool) : bitsValBE l < 2 ^ l.length := by
  have hgen : ∀ (l : List Bool) (a : ℕ),
      l.foldl (fun acc b => 2 * acc + if b then 1 else 0) a < (a + 1) * 2 ^ l.length := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons b t ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons, pow_succ']
      refine (ih _).trans_le ?_
      cases b <;> simp <;> ring_nf <;> omega
  simpa [bitsValBE] using hgen l 0

lemma bitsValBE_append (l₁ l₂ : List Bool) :
    bitsValBE (l₁ ++ l₂) = bitsValBE l₁ * 2 ^ l₂.length + bitsValBE l₂ := by
  have hgen : ∀ (l : List Bool) (a : ℕ),
      l.foldl (fun acc b => 2 * acc + if b then 1 else 0) a = a * 2 ^ l.length + bitsValBE l := by
    intro l
    induction l with
    | nil => intro a; simp [bitsValBE]
    | cons b t ih =>
      intro a
      simp only [bitsValBE, List.foldl_cons, List.length_cons, pow_succ']
      rw [ih (2 * a + if b then 1 else 0), ih (2 * 0 + if b then 1 else 0)]
      ring
  rw [bitsValBE, List.foldl_append, hgen]; rfl

/-- Bijection between length-`w` bit lists and `Fin (2 ^ w)` via `bitsValBE`. -/
def bitsValEquiv (w : ℕ) : {l : List Bool // l.length = w} ≃ Fin (2 ^ w) where
  toFun l := ⟨bitsValBE l.1, by simpa only [l.2] using bitsValBE_lt_two_pow l.1⟩
  invFun n :=
    ⟨(List.range w).map fun i => (n.val / 2 ^ (w - 1 - i)) % 2 == 1, by simp⟩
  left_inv := by
    rintro ⟨l, hl⟩
    apply Subtype.ext
    induction w generalizing l with
    | zero => cases l <;> simp at hl ⊢
    | succ w ih =>
      cases l with
      | nil => simp at hl
      | cons b t =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        have hval : bitsValBE (b :: t) = (if b then 1 else 0) * 2 ^ w + bitsValBE t := by
          have h1 := bitsValBE_append [b] t
          rw [hl] at h1
          have hb : bitsValBE [b] = if b then 1 else 0 := by cases b <;> rfl
          simpa [hb] using h1
        have ht_lt : bitsValBE t < 2 ^ w := by rw [← hl]; exact bitsValBE_lt_two_pow t
        refine List.ext_getElem (by simp [hl]) fun i hi₁ hi₂ => ?_
        simp only [List.getElem_map, List.getElem_range]
        cases i with
        | zero =>
          simp only [Nat.sub_zero, Nat.add_sub_cancel, List.getElem_cons_zero, hval]
          have hdiv : ((if b then 1 else 0) * 2 ^ w + bitsValBE t) / 2 ^ w =
              if b then 1 else 0 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
              Nat.div_eq_of_lt ht_lt, zero_add]
          rw [hdiv]; cases b <;> decide
        | succ i =>
          simp only [List.length_cons] at hi₂
          have hiw : i < w := by omega
          simp only [List.getElem_cons_succ, show w + 1 - 1 - (i + 1) = w - 1 - i by omega, hval]
          have hmod : (((if b then 1 else 0) * 2 ^ w + bitsValBE t) / 2 ^ (w - 1 - i)) % 2 =
              (bitsValBE t / 2 ^ (w - 1 - i)) % 2 := by
            have hpow : 2 ^ w = 2 * 2 ^ (w - 1 - i) * 2 ^ i := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            have hdiv : ((if b then 1 else 0) * 2 ^ w + bitsValBE t) / 2 ^ (w - 1 - i) =
                2 * ((if b then 1 else 0) * 2 ^ i) + bitsValBE t / 2 ^ (w - 1 - i) := by
              rw [hpow, show (if b then 1 else 0) * (2 * 2 ^ (w - 1 - i) * 2 ^ i) =
                  (2 * ((if b then 1 else 0) * 2 ^ i)) * 2 ^ (w - 1 - i) by ring,
                Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_comm]
            rw [hdiv, Nat.mul_add_mod]
          rw [hmod]
          have hih := congrArg (fun L : List Bool => L[i]?) (ih t hl)
          simp only [List.getElem?_map, List.getElem?_range hiw] at hih
          rw [List.getElem?_eq_getElem (by omega : i < t.length)] at hih
          exact Option.some.inj hih
  right_inv := by
    intro n
    apply Fin.ext
    dsimp only
    have hrec : ∀ (k m : ℕ), m < 2 ^ k →
        bitsValBE ((List.range k).map fun i => (m / 2 ^ (k - 1 - i)) % 2 == 1) = m := by
      intro k
      induction k with
      | zero => intro m hm; simp at hm; simp [bitsValBE, hm]
      | succ k ih =>
        intro m hm
        rw [List.range_succ, List.map_append, List.map_singleton, bitsValBE_append]
        have hprefix :
            ((List.range k).map fun i => (m / 2 ^ (k + 1 - 1 - i)) % 2 == 1) =
              (List.range k).map fun i => ((m / 2) / 2 ^ (k - 1 - i)) % 2 == 1 := by
          refine List.map_congr_left fun i hi => ?_
          rw [List.mem_range] at hi
          rw [Nat.div_div_eq_div_mul, ← pow_succ', show k - 1 - i + 1 = k + 1 - 1 - i by omega]
        rw [hprefix, ih (m / 2) (by rw [pow_succ'] at hm; omega)]
        simp only [List.length_singleton, pow_one, show k + 1 - 1 - k = 0 by omega, pow_zero,
          Nat.div_one, bitsValBE, List.foldl_cons, List.foldl_nil, mul_zero, zero_add]
        have hbit : (if (m % 2 == 1) = true then 1 else 0) = m % 2 := by
          rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
        rw [hbit]; omega
    exact hrec w n.val n.isLt

/-- Bijection splitting a length-`(K * w)` bitstring into `K` blocks of `w` bits as
`Fin (2 ^ w)`. -/
def bitsChunkEquiv (K w : ℕ) : {l : List Bool // l.length = K * w} ≃ (Fin K → Fin (2 ^ w)) where
  toFun l j :=
    bitsValEquiv w ⟨(l.1.drop (j.val * w)).take w, by
      rw [List.length_take, List.length_drop, l.2]
      have : (j.val + 1) * w ≤ K * w := Nat.mul_le_mul_right w j.isLt
      rw [Nat.succ_mul] at this; omega⟩
  invFun f :=
    ⟨((List.range K).flatMap fun j =>
      if h : j < K then ((bitsValEquiv w).symm (f ⟨j, h⟩)).1 else []), by
      have hlen : ∀ j < K,
          (if h : j < K then ((bitsValEquiv w).symm (f ⟨j, h⟩)).1 else []).length = w := by
        intro j hj; simp [hj, ((bitsValEquiv w).symm _).2]
      have hsum : ∀ m ≤ K,
          ((List.range m).flatMap fun j =>
            if h : j < K then ((bitsValEquiv w).symm (f ⟨j, h⟩)).1 else []).length = m * w := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            ih (by omega), hlen m (by omega), Nat.succ_mul]
      exact hsum K le_rfl⟩
  left_inv := by
    rintro ⟨l, hl⟩
    apply Subtype.ext
    have hsplit : ∀ m ≤ K, ∀ t : List Bool, t.length = m * w →
        ((List.range m).flatMap fun j => (t.drop (j * w)).take w) = t := by
      intro m
      induction m with
      | zero => intro _ t ht; cases t <;> simp at ht ⊢
      | succ m ih =>
        intro hm t ht
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.zero_mul,
          List.drop_zero]
        have hdrop : (t.drop w).length = m * w := by
          rw [List.length_drop, ht, Nat.succ_mul]; omega
        have hcong :
            ((List.range m).flatMap fun j => (t.drop ((j + 1) * w)).take w) =
              ((List.range m).flatMap fun j => ((t.drop w).drop (j * w)).take w) := by
          congr 1; ext j
          rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
        rw [hcong, ih (by omega) (t.drop w) hdrop, List.take_append_drop]
    have hsimp :
        ((List.range K).flatMap fun j =>
          if h : j < K then ((bitsValEquiv w).symm (bitsValEquiv w ⟨(l.drop (j * w)).take w, by
            rw [List.length_take, List.length_drop, hl]
            have : (j + 1) * w ≤ K * w := Nat.mul_le_mul_right w h
            rw [Nat.succ_mul] at this; omega⟩)).1 else []) =
        (List.range K).flatMap fun j => (l.drop (j * w)).take w := by
      refine List.flatMap_congr fun j hj => ?_
      rw [List.mem_range] at hj
      simp [hj]
    exact hsimp.trans (hsplit K le_rfl l hl)
  right_inv := by
    intro f
    ext j
    have hpre_len : ∀ m ≤ K,
        ((List.range m).flatMap fun i =>
          if h : i < K then ((bitsValEquiv w).symm (f ⟨i, h⟩)).1 else []).length = m * w := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have hmK : m < K := by omega
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ihm (by omega), dite_eq_left hmK, ((bitsValEquiv w).symm _).2, Nat.succ_mul]
    have htake : ∀ (m : ℕ) (hm : m ≤ K) (j : ℕ) (hj : j < m),
        (((List.range m).flatMap fun i =>
            if h : i < K then ((bitsValEquiv w).symm (f ⟨i, h⟩)).1 else []).drop (j * w)).take w =
          ((bitsValEquiv w).symm (f ⟨j, by omega⟩)).1 := by
      intro m
      induction m with
      | zero => intro _ j hj; omega
      | succ m ih =>
        intro hm j hj
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hpl := hpre_len m (by omega)
        by_cases hjm : j < m
        · have hle : (j + 1) * w ≤ m * w := Nat.mul_le_mul_right w hjm
          rw [Nat.succ_mul] at hle
          rw [List.drop_append,
            List.take_append_of_le_length (by rw [List.length_drop, hpl]; omega)]
          exact ih (by omega) j hjm
        · have hmK : m < K := by omega
          have hjeq : j = m := by omega
          subst hjeq
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hpl]), List.nil_append,
            hpl, Nat.sub_self, List.drop_zero, dite_eq_left hmK,
            List.take_of_length_le (((bitsValEquiv w).symm _).2.le)]
    have hblk := htake K le_rfl j.val j.isLt
    change (bitsValEquiv w ⟨_, _⟩).val = (f j).val
    have hsub : (⟨(((List.range K).flatMap fun i =>
          if h : i < K then ((bitsValEquiv w).symm (f ⟨i, h⟩)).1 else []).drop (j.val * w)).take w,
        by
          rw [List.length_take, List.length_drop, hpre_len K le_rfl]
          have : (j.val + 1) * w ≤ K * w := Nat.mul_le_mul_right w j.isLt
          rw [Nat.succ_mul] at this; omega⟩ : {l : List Bool // l.length = w}) =
        (bitsValEquiv w).symm (f j) := Subtype.ext hblk
    simp [hsub]

/-! ### 3. Streaming Modular Bit-Stream Parser (`bitsToNatsMod`) -/

/-- Streaming step for parsing `w`-bit blocks from `seed` modulo `q`. -/
@[expose] def bitsToNatsModStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((q, w), (i, acc)) := p.1
  let acc' := 2 * acc + if p.2 then 1 else 0
  if i + 1 == w then ((q, w), (0, 0)) else ((q, w), (i + 1, acc'))

/-- Streaming emitter for parsing `w`-bit blocks from `seed` modulo `q`. -/
@[expose] def bitsToNatsModEmit (p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool) : List ℕ :=
  let ((q, w), (i, acc)) := p.1
  let acc' := 2 * acc + if p.2 then 1 else 0
  if i + 1 == w then [acc' % q] else []

/-- Parse `seed : List Bool` into `w`-bit big-endian integers reduced modulo `q`. -/
@[expose] def bitsToNatsMod (q w : ℕ) (seed : List Bool) : List ℕ :=
  streamEmitList bitsToNatsModStep bitsToNatsModEmit ((q, w), (0, 0)) seed

lemma bitsToNatsMod_eq_ofFn {q K w : ℕ} (hw : 1 ≤ w) (seed : List Bool)
    (hseed : seed.length = K * w) :
    bitsToNatsMod q w seed =
      List.ofFn fun j : Fin K => (bitsChunkEquiv K w ⟨seed, hseed⟩ j).val % q := by
  have hblk : ∀ (b : List Bool) (a i : ℕ), i + b.length = w → 0 < b.length →
      streamEmitList bitsToNatsModStep bitsToNatsModEmit ((q, w), (i, a)) b =
        [(b.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) a) % q] ∧
      b.foldl (fun st bit => bitsToNatsModStep (st, bit)) ((q, w), (i, a)) = ((q, w), (0, 0)) := by
    intro b
    induction b with
    | nil => intro _ _ _ h; simp at h
    | cons bit rest ih =>
      intro a i hlen _
      cases rest with
      | nil =>
        have hi : i + 1 = w := by simpa using hlen
        simp [streamEmitList, bitsToNatsModStep, bitsToNatsModEmit, hi]
      | cons bit' rest' =>
        have hne : i + 1 ≠ w := by simp at hlen; omega
        have hbeq : (i + 1 == w) = false := beq_false_of_ne hne
        obtain ⟨hem, hst⟩ := ih (2 * a + if bit then 1 else 0) (i + 1)
          (by simp at hlen ⊢; omega) (by simp)
        refine ⟨?_, ?_⟩
        · simp only [streamEmitList, bitsToNatsModStep, bitsToNatsModEmit, hbeq,
            Bool.false_eq_true, ↓reduceIte, List.nil_append, List.foldl_cons]
          exact hem
        · simp only [List.foldl_cons, bitsToNatsModStep, hbeq, Bool.false_eq_true, ↓reduceIte]
          exact hst
  induction K generalizing seed with
  | zero =>
    cases seed <;> simp at hseed ⊢
    rfl
  | succ K ih =>
    have htake_len : (seed.take w).length = w := by
      rw [List.length_take, hseed, Nat.succ_mul]; omega
    have hdrop_len : (seed.drop w).length = K * w := by
      rw [List.length_drop, hseed, Nat.succ_mul]; omega
    have hsplit : seed = seed.take w ++ seed.drop w := (List.take_append_drop w seed).symm
    rw [bitsToNatsMod]
    conv_lhs => rw [hsplit]
    rw [streamEmitList_append]
    obtain ⟨hem, hst⟩ := hblk (seed.take w) 0 0 (by omega) (by omega)
    rw [hem, hst, List.singleton_append]
    have hih := ih (seed.drop w) hdrop_len
    rw [bitsToNatsMod] at hih
    rw [hih, List.ofFn_succ]
    congr 1
    · simp [bitsChunkEquiv, bitsValEquiv, bitsValBE]
    · congr 1; funext j
      simp only [bitsChunkEquiv, bitsValEquiv, Equiv.coe_fn_mk, Fin.val_succ]
      congr 2
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop]

private lemma length_encNat_two_mul_add_bit_le (acc : ℕ) (b : Bool) :
    (encNat (2 * acc + if b then 1 else 0)).length ≤ (encNat acc).length + 1 := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  have hlt : acc < 2 ^ acc.size := Nat.lt_size_self acc
  apply Nat.size_le.mpr
  rw [pow_succ']; cases b <;> simp <;> omega

lemma computableInO_bitsToNatsMod :
    ∃ d, ComputableInO (fun x : (ℕ × ℕ) × List Bool => bitsToNatsMod x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encUnary) encBits) (encList encNat)
      (fun x => (x.2.length + 1) * ((encNat x.1.1).length + x.1.2 + 1) ^ d)
      (fun x => (x.2.length + 1) * ((encNat x.1.1).length + x.1.2 + 1) ^ d) := by
  let encS := encPair (encPair encNat encUnary) (encPair encUnary encNat)
  let encSB := encPair encS encBool
  have hqp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => p.1.1)
      encSB (encPair encNat encUnary) :=
    (fst (encPair encNat encUnary) (encPair encUnary encNat)).comp (fst encS encBool)
  have hq : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => p.1.1.1) encSB encNat :=
    (fst encNat encUnary).comp hqp
  have hw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => p.1.1.2) encSB encUnary :=
    (snd encNat encUnary).comp hqp
  have hiacc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => p.1.2)
      encSB (encPair encUnary encNat) :=
    (snd (encPair encNat encUnary) (encPair encUnary encNat)).comp (fst encS encBool)
  have hi : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => p.1.2.1) encSB encUnary :=
    (fst encUnary encNat).comp hiacc
  have hacc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => p.1.2.2) encSB encNat :=
    (snd encUnary encNat).comp hiacc
  have hb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
      if p.2 then 1 else 0) encSB encNat :=
    ComputableInPolyTime.ite (snd encS encBool) (const 1) (const 0)
  have hacc' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
      2 * p.1.2.2 + if p.2 then 1 else 0) encSB encNat :=
    ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp ((const (encOut := encNat) 2).pair hacc)).pair hb)
  have hi1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => p.1.2.1 + 1)
      encSB encUnary :=
    ComputableInPolyTime.unary_add.comp (hi.pair (const (encOut := encUnary) 1))
  have hcond : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => p.1.2.1 + 1 == p.1.1.2) encSB encBool :=
    ComputableInPolyTime.unary_beq hi1 hw
  have hnext : ComputableInPolyTime bitsToNatsModStep encSB encS := by
    unfold bitsToNatsModStep
    have hstep2 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => (p.1.2.1 + 1, 2 * p.1.2.2 + if p.2 then 1 else 0))
        encSB (encPair encUnary encNat) := hi1.pair hacc'
    exact ComputableInPolyTime.ite hcond
      (hqp.pair (const (encOut := encPair encUnary encNat) (0, 0)))
      (hqp.pair hstep2)
  have hemit : ComputableInPolyTime bitsToNatsModEmit encSB (encList encNat) := by
    unfold bitsToNatsModEmit
    have hmod : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
        (2 * p.1.2.2 + if p.2 then 1 else 0) % p.1.1.1) encSB encNat :=
      ComputableInPolyTime.binary_mod.comp (hacc'.pair hq)
    exact ComputableInPolyTime.ite hcond
      (hmod.cons' (const (encOut := encList encNat) [])) (const [])
  let encP := encPair encS encBits
  let encIn0 := encPair (encPair encNat encUnary) encBits
  let lift : (ℕ × ℕ) × List Bool → ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool :=
    fun x => ((x.1, (0, 0)), x.2)
  have hlift : ComputableInO lift encIn0 encP
      (fun x => (encIn0 x).length) (fun x => (encIn0 x).length) := by
    have h0 : ComputableInO (fun x : (ℕ × ℕ) × List Bool => (x.1, (0, 0))) encIn0 encS
        (fun x => (encIn0 x).length) (fun x => (encIn0 x).length) :=
      ((ComputableInO.fst (encPair encNat encUnary) encBits).prod
        (ComputableInO.const (encIn := encIn0) (encMid := encPair encUnary encNat) (0, 0))).mono 4
          (fun _ => by dsimp only [encIn0]; omega) (fun _ => by dsimp only [encIn0]; omega)
    exact (h0.prod (ComputableInO.snd (encPair encNat encUnary) encBits)).mono 4
      (fun _ => by dsimp only [encIn0]; omega) (fun _ => by dsimp only [encIn0]; omega)
  have hst_len : ∀ (x : ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) (j : ℕ), j ≤ x.2.length →
      (encS (streamState x.1 bitsToNatsModStep x.2 j)).length ≤
        6 * ((encNat x.1.1.1).length + x.1.1.2 + x.2.length + (encS x.1).length + 1) := by
    intro x j hj
    have hinv : ∀ k ≤ x.2.length,
        let st := streamState x.1 bitsToNatsModStep x.2 k
        st.1 = x.1.1 ∧ st.2.1 ≤ x.1.2.1 + k ∧
          (encNat st.2.2).length ≤ (encNat x.1.2.2).length + k := by
      intro k
      induction k with
      | zero => intro _; simp [streamState]
      | succ k ih =>
        intro hk
        obtain ⟨h1, h2, h3⟩ := ih (by omega)
        rw [streamState_succ _ _ _ (by omega)]
        set st := streamState x.1 bitsToNatsModStep x.2 k
        change (bitsToNatsModStep (st, x.2[k])).1 = x.1.1 ∧
          (bitsToNatsModStep (st, x.2[k])).2.1 ≤ x.1.2.1 + (k + 1) ∧
          (encNat (bitsToNatsModStep (st, x.2[k])).2.2).length ≤ (encNat x.1.2.2).length + (k + 1)
        rcases st with ⟨⟨q', w'⟩, ⟨i, acc⟩⟩
        dsimp only at h1 h2 h3
        rw [h1]
        dsimp only [bitsToNatsModStep]
        have hmul := length_encNat_two_mul_add_bit_le acc x.2[k]
        by_cases hc : (i + 1 == x.1.1.2) = true
        · rw [ite_eq_left hc]
          exact ⟨rfl, Nat.zero_le _, by simp [encNat_apply]⟩
        · rw [ite_eq_right hc]; dsimp only
          exact ⟨rfl, by omega, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hinv j hj
    have hx1 : (encNat x.1.2.2).length + x.1.2.1 ≤ (encS x.1).length := by
      dsimp only [encS]
      rw [length_encPair, length_encPair, length_encPair, encUnary_apply, List.length_replicate,
        encUnary_apply, List.length_replicate]
      omega
    dsimp only [encS] at hx1 ⊢
    rw [length_encPair, h1, length_encPair, length_encPair, encUnary_apply, List.length_replicate,
      encUnary_apply, List.length_replicate]
    omega
  let lMax : ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool → ℕ := fun x =>
    6 * ((encNat x.1.1.1).length + x.1.1.2 +
      (if x.1.2 == (0, 0) && decide (1 ≤ x.1.1.2) then 0 else x.2.length + (encS x.1).length) + 1)
  obtain ⟨c, d, hts⟩ := computableInTimeAndSpace_streamFold_pair_bits
    (encS := encS) (encB := encNat) (encIn := encP) Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun x =>
      if x.1.2 == (0, 0) && decide (1 ≤ x.1.1.2) then bitsToNatsMod x.1.1.1 x.1.1.2 x.2
      else streamEmitList bitsToNatsModStep bitsToNatsModEmit x.1 x.2)
    (fun x => by
      split_ifs with h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hx : x.1 = (x.1.1, (0, 0)) := Prod.ext rfl h.1
        rw [bitsToNatsMod, ← hx, encList_streamEmitList]
      · exact encList_streamEmitList encNat _ _ _ _)
    (lMax := lMax)
    (fun x j hj => by
      dsimp only [lMax]
      split_ifs with h
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        have hx : x.1 = ((x.1.1.1, x.1.1.2), (0, 0)) := Prod.ext rfl h.1
        rw [hx]
        have hinv : ∀ k ≤ x.2.length,
            let st := streamState ((x.1.1.1, x.1.1.2), (0, 0)) bitsToNatsModStep x.2 k
            st.1 = (x.1.1.1, x.1.1.2) ∧ st.2.1 < x.1.1.2 ∧ st.2.2 < 2 ^ st.2.1 := by
          intro k
          induction k with
          | zero => intro _; exact ⟨rfl, h.2, by simp⟩
          | succ k ih =>
            intro hk
            obtain ⟨h1, h2, h3⟩ := ih (by omega)
            rw [streamState_succ _ _ _ (by omega)]
            set st := streamState ((x.1.1.1, x.1.1.2), (0, 0)) bitsToNatsModStep x.2 k
            change (bitsToNatsModStep (st, x.2[k])).1 = (x.1.1.1, x.1.1.2) ∧
              (bitsToNatsModStep (st, x.2[k])).2.1 < x.1.1.2 ∧
              (bitsToNatsModStep (st, x.2[k])).2.2 < 2 ^ (bitsToNatsModStep (st, x.2[k])).2.1
            rcases st with ⟨⟨q', w'⟩, ⟨i, acc⟩⟩
            dsimp only at h1 h2 h3
            simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
            dsimp only [bitsToNatsModStep]
            by_cases hc : (i + 1 == x.1.1.2) = true
            · rw [ite_eq_left hc]; exact ⟨rfl, h.2, by simp⟩
            · rw [ite_eq_right hc]; dsimp only
              have hne : i + 1 ≠ x.1.1.2 := by simpa using hc
              refine ⟨rfl, by omega, ?_⟩
              rw [pow_succ']; cases x.2[k] <;> simp <;> omega
        obtain ⟨h1, h2, h3⟩ := hinv j hj
        have hacc_len : (encNat (streamState ((x.1.1.1, x.1.1.2), (0, 0))
            bitsToNatsModStep x.2 j).2.2).length ≤ x.1.1.2 := by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact (Nat.size_le.mpr h3).trans (by omega)
        dsimp only [encS]
        rw [length_encPair, h1, length_encPair, length_encPair, encUnary_apply,
          List.length_replicate, encUnary_apply, List.length_replicate]
        dsimp only; omega
      · exact (hst_len x j hj).trans (by dsimp only [encS]; omega))
    (fun x => by dsimp only [lMax]; omega)
  have hw0 : ∀ q seed, bitsToNatsMod q 0 seed = [] := by
    intro q seed
    have hgen : ∀ (l : List Bool) (i a : ℕ),
        streamEmitList bitsToNatsModStep bitsToNatsModEmit ((q, 0), (i, a)) l = [] := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons b t ih =>
        intro i a
        simp [streamEmitList, bitsToNatsModStep, bitsToNatsModEmit, ih]
    exact hgen seed 0 0
  let d1 := max d 1
  have hts_o : ComputableInO
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool =>
        if x.1.2 == (0, 0) && decide (1 ≤ x.1.1.2) then bitsToNatsMod x.1.1.1 x.1.1.2 x.2
        else streamEmitList bitsToNatsModStep bitsToNatsModEmit x.1 x.2)
      encP (encList encNat)
      (fun x => (encP x).length + (x.2.length + 1) * (lMax x + 1) ^ d1 + 1)
      (fun x => (x.2.length + 1) * (lMax x + 1) ^ d1 + 1) := by
    refine computableInO_of_bigO hts
      ⟨c, fun x => by
        dsimp only
        have hp : (lMax x + 1) ^ d ≤ (lMax x + 1) ^ d1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
        have hmul := Nat.mul_le_mul_left (x.2.length + 1) hp
        nlinarith⟩
      ⟨c, fun x => by
        dsimp only
        have h1 : 1 ≤ x.2.length + 1 := Nat.succ_pos _
        have hp : (lMax x + 1) ^ d ≤ (lMax x + 1) ^ d1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
        nlinarith [Nat.le_mul_of_pos_left ((lMax x + 1) ^ d1) h1]⟩
      ⟨4, fun x => ?_⟩
    have hout_len : ∀ (st : (ℕ × ℕ) × (ℕ × ℕ)) (l : List Bool),
        (streamEmitList bitsToNatsModStep bitsToNatsModEmit st l).length ≤ l.length ∧
        ∀ a ∈ streamEmitList bitsToNatsModStep bitsToNatsModEmit st l,
          (encNat a).length ≤ (encNat st.1.1).length + (encNat st.2.2).length + 1 + l.length := by
      intro st l
      induction l generalizing st with
      | nil => simp [streamEmitList]
      | cons b t ih =>
        obtain ⟨hl, hm⟩ := ih (bitsToNatsModStep (st, b))
        have hq_eq : (bitsToNatsModStep (st, b)).1.1 = st.1.1 := by
          dsimp only [bitsToNatsModStep]; split_ifs <;> rfl
        have hacc_next : (encNat (bitsToNatsModStep (st, b)).2.2).length ≤
            (encNat st.2.2).length + 1 := by
          dsimp only [bitsToNatsModStep]
          by_cases hc : (st.2.1 + 1 == st.1.2) = true
          · rw [ite_eq_left hc]; simp [encNat_apply]
          · rw [ite_eq_right hc]; dsimp only
            exact length_encNat_two_mul_add_bit_le st.2.2 b
        refine ⟨?_, ?_⟩
        · rw [streamEmitList, List.length_append]
          have he : (bitsToNatsModEmit (st, b)).length ≤ 1 := by
            dsimp only [bitsToNatsModEmit]; split_ifs <;> simp
          simp only [List.length_cons]; omega
        · intro a ha
          rw [streamEmitList, List.mem_append] at ha
          rcases ha with ha | ha
          · dsimp only [bitsToNatsModEmit] at ha
            by_cases hc : (st.2.1 + 1 == st.1.2) = true
            · rw [ite_eq_left hc, List.mem_singleton] at ha; subst ha
              exact ((length_encNat_mod_le _ st.1.1).trans
                (length_encNat_two_mul_add_bit_le st.2.2 b)).trans
                (by simp only [List.length_cons]; omega)
            · rw [ite_eq_right hc] at ha; simp at ha
          · exact (hm a ha).trans (by rw [hq_eq]; simp only [List.length_cons]; omega)
    have hout_w : ∀ (q w : ℕ) (l : List Bool), 1 ≤ w →
        ∀ a ∈ bitsToNatsMod q w l, (encNat a).length ≤ w := by
      intro q w l hw a ha
      have hgen : ∀ (l : List Bool) (i acc : ℕ), i < w → acc < 2 ^ i →
          ∀ a ∈ streamEmitList bitsToNatsModStep bitsToNatsModEmit ((q, w), (i, acc)) l,
            (encNat a).length ≤ w := by
        intro l
        induction l with
        | nil => intro _ _ _ _ _ h; simp [streamEmitList] at h
        | cons b t ih =>
          intro i acc hi hacc a ha
          rw [streamEmitList, List.mem_append] at ha
          rcases ha with ha | ha
          · dsimp only [bitsToNatsModEmit] at ha
            by_cases hc : (i + 1 == w) = true
            · rw [ite_eq_left hc, List.mem_singleton] at ha; subst ha
              have hiw : i + 1 = w := by simpa using hc
              have hlt : 2 * acc + (if b then 1 else 0) < 2 ^ w := by
                rw [← hiw, pow_succ']; cases b <;> simp <;> omega
              exact (length_encNat_mod_le _ _).trans (by
                rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hlt)
            · rw [ite_eq_right hc] at ha; simp at ha
          · dsimp only [bitsToNatsModStep] at ha
            by_cases hc : (i + 1 == w) = true
            · rw [ite_eq_left hc] at ha; exact ih 0 0 hw (by simp) a ha
            · rw [ite_eq_right hc] at ha
              have hne : i + 1 ≠ w := by simpa using hc
              exact ih (i + 1) (2 * acc + if b then 1 else 0) (by omega)
                (by rw [pow_succ']; cases b <;> simp <;> omega) a ha
      exact hgen l 0 0 hw (by simp) a ha
    have hpow_lMax : lMax x + 1 ≤ (lMax x + 1) ^ d1 := Nat.le_self_pow (by omega) _
    dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hlen : (bitsToNatsMod x.1.1.1 x.1.1.2 x.2).length ≤ x.2.length :=
        (hout_len ((x.1.1.1, x.1.1.2), (0, 0)) x.2).1
      have hle := length_encList_le encNat (bitsToNatsMod x.1.1.1 x.1.1.2 x.2) (b := x.1.1.2)
        (hout_w _ _ _ h.2)
      have h1 : 2 * x.1.1.2 + 1 ≤ (lMax x + 1) ^ d1 :=
        le_trans (by dsimp only [lMax]; omega) hpow_lMax
      have h2 := Nat.mul_le_mul (hlen.trans (Nat.le_add_right _ 1)) h1
      omega
    · obtain ⟨hlen, hmem⟩ := hout_len x.1 x.2
      have hacc_le : (encNat x.1.2.2).length ≤ (encS x.1).length := by
        dsimp only [encS]; rw [length_encPair, length_encPair, length_encPair]; omega
      have hle := length_encList_le encNat _
        (b := (encNat x.1.1.1).length + (encS x.1).length + 1 + x.2.length)
        (fun a ha => (hmem a ha).trans (by omega))
      have h1 : 2 * ((encNat x.1.1.1).length + (encS x.1).length + 1 + x.2.length) + 1 ≤
          (lMax x + 1) ^ d1 :=
        le_trans (by dsimp only [lMax]; simp only [h, Bool.false_eq_true, ↓reduceIte]; omega)
          hpow_lMax
      have h2 := Nat.mul_le_mul (hlen.trans (Nat.le_add_right _ 1)) h1
      omega
  have hle_poly : ComputableInPolyTime (fun w : ℕ => decide (1 ≤ w)) encUnary encBool :=
    ComputableInPolyTime.unary_le.comp
      ((const (encOut := encUnary) 1).pair
        (by fun_prop : ComputableInPolyTime id encUnary encUnary))
  obtain ⟨dc, _, hdc⟩ := hle_poly.exists_degree
  have hcond_o : ComputableInO (fun x : (ℕ × ℕ) × List Bool => decide (1 ≤ x.1.2))
      encIn0 encBool
      (fun x => (encIn0 x).length + (x.1.2 + 1) ^ dc)
      (fun x => (encIn0 x).length + (x.1.2 + 1) ^ dc) := by
    have hw_o : ComputableInO (fun x : (ℕ × ℕ) × List Bool => x.1.2) encIn0 encUnary
        (fun x => (encIn0 x).length) (fun x => (encIn0 x).length) :=
      ((ComputableInO.snd encNat encUnary).comp
        (ComputableInO.fst (encPair encNat encUnary) encBits)).mono 4
        (fun x => by
          dsimp only [encIn0]; rw [length_encPair]; omega)
        (fun x => by
          dsimp only [encIn0]; rw [length_encPair]; omega)
    refine (hdc.inO.comp hw_o).mono 4 (fun x => ?_) (fun x => ?_)
    all_goals
      simp only [encUnary_apply, List.length_replicate]; omega
  have hmain := hcond_o.ite (hts_o.comp hlift) (ComputableInO.const (encIn := encIn0)
    (encMid := encList encNat) [])
  let D := max d1 dc + 2
  refine ⟨D, (hmain.mono (32 * 7 ^ d1 + 64) (fun x => ?_) (fun x => ?_)).of_enc_eq fun x => ?_⟩
  · dsimp only [Function.comp_def, lift, encIn0, encP]
    set M := (encNat x.1.1).length + x.1.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ x.2.length + 1 := Nat.succ_pos _
    have h1MD : 1 ≤ (x.2.length + 1) * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
    have hMD : M ≤ M ^ D := Nat.le_self_pow (by omega) _
    have hM_big : M ≤ (x.2.length + 1) * M ^ D := hMD.trans (Nat.le_mul_of_pos_left _ hL1)
    have hL_big : x.2.length ≤ (x.2.length + 1) * M ^ D :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ hM1))
    have hin_le : (encPair (encPair encNat encUnary) encBits x).length ≤
        4 * M + x.2.length + 6 := by
      rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      dsimp only [M]; omega
    have h0 : (encNat 0).length = 0 := rfl
    have hP_le : (encPair encS encBits ((x.1, (0, 0)), x.2)).length ≤ 8 * M + x.2.length + 18 := by
      dsimp only [encS]
      rw [length_encPair, length_encPair, length_encPair, length_encPair, encUnary_apply,
        List.length_replicate, encUnary_apply, List.length_replicate, encBits_apply]
      dsimp only; rw [h0]; dsimp only [M]; omega
    have hdc_le : (x.1.2 + 1) ^ dc ≤ (x.2.length + 1) * M ^ D :=
      ((Nat.pow_le_pow_left (by dsimp only [M]; omega) dc).trans
        (Nat.pow_le_pow_right hM1 (by omega))).trans (Nat.le_mul_of_pos_left _ hL1)
    have h7ge : (x.2.length + 1) * M ^ D ≤ 7 ^ d1 * ((x.2.length + 1) * M ^ D) :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow d1 7 (by decide))
    split_ifs with hw
    · have hlMax_le : lMax ((x.1, (0, 0)), x.2) + 1 ≤ 7 * M := by
        dsimp only [lMax, M]
        simp only [beq_self_eq_true, hw, Bool.and_self, ↓reduceIte]; omega
      have hpow : (lMax ((x.1, (0, 0)), x.2) + 1) ^ d1 ≤ 7 ^ d1 * M ^ D :=
        (Nat.pow_le_pow_left hlMax_le d1).trans
          ((Nat.mul_pow 7 M d1).symm ▸
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
      have hd_big : (x.2.length + 1) * (lMax ((x.1, (0, 0)), x.2) + 1) ^ d1 ≤
          7 ^ d1 * ((x.2.length + 1) * M ^ D) := by
        calc _ ≤ (x.2.length + 1) * (7 ^ d1 * M ^ D) := Nat.mul_le_mul_left _ hpow
          _ = 7 ^ d1 * ((x.2.length + 1) * M ^ D) := by ring
      nlinarith
    · nlinarith
  · dsimp only [Function.comp_def, lift, encIn0, encP]
    set M := (encNat x.1.1).length + x.1.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ x.2.length + 1 := Nat.succ_pos _
    have h1MD : 1 ≤ (x.2.length + 1) * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
    have hMD : M ≤ M ^ D := Nat.le_self_pow (by omega) _
    have hM_big : M ≤ (x.2.length + 1) * M ^ D := hMD.trans (Nat.le_mul_of_pos_left _ hL1)
    have hL_big : x.2.length ≤ (x.2.length + 1) * M ^ D :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow D _ hM1))
    have hin_le : (encPair (encPair encNat encUnary) encBits x).length ≤
        4 * M + x.2.length + 6 := by
      rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      dsimp only [M]; omega
    have hdc_le : (x.1.2 + 1) ^ dc ≤ (x.2.length + 1) * M ^ D :=
      ((Nat.pow_le_pow_left (by dsimp only [M]; omega) dc).trans
        (Nat.pow_le_pow_right hM1 (by omega))).trans (Nat.le_mul_of_pos_left _ hL1)
    have h7ge : (x.2.length + 1) * M ^ D ≤ 7 ^ d1 * ((x.2.length + 1) * M ^ D) :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow d1 7 (by decide))
    split_ifs with hw
    · have hlMax_le : lMax ((x.1, (0, 0)), x.2) + 1 ≤ 7 * M := by
        dsimp only [lMax, M]
        simp only [beq_self_eq_true, hw, Bool.and_self, ↓reduceIte]; omega
      have hpow : (lMax ((x.1, (0, 0)), x.2) + 1) ^ d1 ≤ 7 ^ d1 * M ^ D :=
        (Nat.pow_le_pow_left hlMax_le d1).trans
          ((Nat.mul_pow 7 M d1).symm ▸
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
      have hd_big : (x.2.length + 1) * (lMax ((x.1, (0, 0)), x.2) + 1) ^ d1 ≤
          7 ^ d1 * ((x.2.length + 1) * M ^ D) := by
        calc _ ≤ (x.2.length + 1) * (7 ^ d1 * M ^ D) := Nat.mul_le_mul_left _ hpow
          _ = 7 ^ d1 * ((x.2.length + 1) * M ^ D) := by ring
      nlinarith
    · nlinarith
  · by_cases hw : 1 ≤ x.1.2
    · simp [lift, hw]
    · have hw0' : x.1.2 = 0 := by omega
      simp [hw0', hw0]

/-! ### 4. Streaming Flat-Array Slicing (`sliceList`) -/

/-- Streaming flat-array slice `(L.drop start).take len` via `streamEmitList`. -/
@[expose] def sliceList (start len : ℕ) (L : List ℕ) : List ℕ :=
  streamEmitList
    (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.1, p.1.2 + 1))
    (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
      if decide (p.1.1.1 ≤ p.1.2) && decide (p.1.2 < p.1.1.2) then [p.2] else [])
    ((start, start + len), 0) L

lemma sliceList_eq (start len : ℕ) (L : List ℕ) :
    sliceList start len L = (L.drop start).take len := by
  have hgen : ∀ (L : List ℕ) (a b i : ℕ),
      streamEmitList
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.1, p.1.2 + 1))
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
          if decide (p.1.1.1 ≤ p.1.2) && decide (p.1.2 < p.1.1.2) then [p.2] else [])
        ((a, b), i) L = (L.drop (a - i)).take (b - max a i) := by
    intro L
    induction L with
    | nil => intro a b i; simp [streamEmitList]
    | cons x t ih =>
      intro a b i
      rw [streamEmitList, ih]
      by_cases h1 : a ≤ i
      · have ha0 : a - i = 0 := Nat.sub_eq_zero_of_le h1
        have ha1 : a - (i + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [ha0, ha1, List.drop_zero, List.drop_zero, max_eq_right h1,
          max_eq_right (by omega : a ≤ i + 1)]
        by_cases h2 : i < b
        · simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, List.singleton_append]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b - i ≠ 0 by omega)
          rw [hk, List.take_succ_cons, show b - (i + 1) = k by omega]
        · simp only [h1, h2, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, List.nil_append, Nat.sub_eq_zero_of_le (by omega : b ≤ i),
            Nat.sub_eq_zero_of_le (by omega : b ≤ i + 1), List.take_zero]
      · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.nil_append]
        rw [show a - i = (a - (i + 1)) + 1 by omega, List.drop_succ_cons,
          max_eq_left (by omega : i ≤ a), max_eq_left (by omega : i + 1 ≤ a)]
  simpa [sliceList] using hgen L start (start + len) 0

lemma computableInO_sliceList :
    ∃ d, ComputableInO (fun x : (ℕ × ℕ) × List ℕ => sliceList x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encNat) (encList encNat)) (encList encNat)
      (fun x => (x.2.length + 1) *
        ((encNat x.1.1).length + (encNat x.1.2).length + (encNat x.2.length).length +
          listMax (fun n => (encNat n).length) x.2 + 1) ^ d)
      (fun x => (x.2.length + 1) *
        ((encNat x.1.1).length + (encNat x.1.2).length + (encNat x.2.length).length +
          listMax (fun n => (encNat n).length) x.2 + 1) ^ d) := by
  let encS := encPair (encPair encNat encNat) encNat
  let next : ((ℕ × ℕ) × ℕ) × ℕ → (ℕ × ℕ) × ℕ := fun p => (p.1.1, p.1.2 + 1)
  let emit : ((ℕ × ℕ) × ℕ) × ℕ → List ℕ := fun p =>
    if decide (p.1.1.1 ≤ p.1.2) && decide (p.1.2 < p.1.1.2) then [p.2] else []
  have hnext : ComputableInPolyTime next (encPair encS encNat) encS := by
    unfold next
    exact ((fst (encPair encNat encNat) encNat).comp (fst encS encNat)).pair
      (ComputableInPolyTime.binary_add.comp
        (((snd (encPair encNat encNat) encNat).comp (fst encS encNat)).pair
          (const (encOut := encNat) 1)))
  have hemit : ComputableInPolyTime emit (encPair encS encNat) (encList encNat) := by
    unfold emit
    have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1)
        (encPair encS encNat) encNat :=
      (fst encNat encNat).comp ((fst (encPair encNat encNat) encNat).comp (fst encS encNat))
    have hb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2)
        (encPair encS encNat) encNat :=
      (snd encNat encNat).comp ((fst (encPair encNat encNat) encNat).comp (fst encS encNat))
    have hi : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2)
        (encPair encS encNat) encNat :=
      (snd (encPair encNat encNat) encNat).comp (fst encS encNat)
    have hc1 := ComputableInPolyTime.binary_le.comp (ha.pair hi)
    have hc2 := ComputableInPolyTime.binary_lt.comp (hi.pair hb)
    exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_and.comp (hc1.pair hc2))
      ((snd encS encNat).cons' (const (encOut := encList encNat) [])) (const [])
  let encP := encPair encS (encList encNat)
  let lMax : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x =>
    4 * ((encNat x.1.1.1).length + (encNat x.1.1.2).length + (encNat x.1.2).length +
      (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1)
  obtain ⟨c, d, hts⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encNat) (encS := encS) (encB := encNat) (encIn := encP)
    Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun x => streamEmitList next emit x.1 x.2)
    (fun x => encList_streamEmitList encNat next emit x.1 x.2)
    (lMax := lMax)
    (fun x j hj => by
      have hst : ∀ k, streamState x.1 next x.2 k = (x.1.1, x.1.2 + min k x.2.length) := by
        intro k
        induction k with
        | zero => simp [streamState]
        | succ k ih =>
          by_cases hk : k < x.2.length
          · rw [streamState_succ _ _ _ hk, ih, min_eq_left hk.le, min_eq_left hk]; rfl
          · rw [streamState, List.take_of_length_le (by omega),
              show min (k + 1) x.2.length = x.2.length by omega]
            have h0 := ih
            rw [streamState, List.take_of_length_le (by omega),
              min_eq_right (by omega : x.2.length ≤ k)] at h0
            exact h0
      rw [hst j, min_eq_left hj]
      have hadd := length_encNat_add_le x.1.2 j
      have hj_le := length_encNat_mono hj
      dsimp only [encS, lMax]
      rw [length_encPair, length_encPair]
      dsimp only
      omega)
    (fun x j hj => by
      have hm := le_listMax (f := fun n => (encNat n).length) (List.getElem_mem hj)
      dsimp only [lMax]; omega)
  let encIn := encPair (encPair encNat encNat) (encList encNat)
  let prep : (ℕ × ℕ) × List ℕ → ((ℕ × ℕ) × ℕ) × List ℕ :=
    fun x => (((x.1.1, x.1.1 + x.1.2), 0), x.2)
  have hprep_st : ComputableInPolyTime (fun p : ℕ × ℕ => ((p.1, p.1 + p.2), 0))
      (encPair encNat encNat) encS := by
    have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, p.1 + p.2))
        (encPair encNat encNat) (encPair encNat encNat) :=
      (fst encNat encNat).pair
        (ComputableInPolyTime.binary_add.comp ((fst encNat encNat).pair (snd encNat encNat)))
    exact hp1.pair (const (encOut := encNat) 0)
  obtain ⟨dp, _, hdp⟩ := hprep_st.exists_degree
  have hprep : ComputableInO prep encIn encP
      (fun x => (encIn x).length + ((encNat x.1.1).length + (encNat x.1.2).length + 1) ^ dp)
      (fun x => (encIn x).length + ((encNat x.1.1).length + (encNat x.1.2).length + 1) ^ dp) := by
    have h1 := hdp.inO.comp (ComputableInO.fst (encPair encNat encNat) (encList encNat))
    have h2 := h1.prod (ComputableInO.snd (encPair encNat encNat) (encList encNat))
    refine h2.mono (4 * 3 ^ dp + 8) (fun x => ?_) (fun x => ?_)
    all_goals
      dsimp only [Function.comp_def, encIn]
      have hp : (encPair encNat encNat x.1).length + 1 ≤
          3 * ((encNat x.1.1).length + (encNat x.1.2).length + 1) := by
        rw [length_encPair]; omega
      have hpow : ((encPair encNat encNat x.1).length + 1) ^ dp ≤
          3 ^ dp * ((encNat x.1.1).length + (encNat x.1.2).length + 1) ^ dp :=
        (Nat.pow_le_pow_left hp dp).trans_eq (Nat.mul_pow _ _ _)
      have h3p : 1 ≤ 3 ^ dp := Nat.one_le_pow dp 3 (by decide)
      set A := (encPair (encPair encNat encNat) (encList encNat) x).length
      set B := ((encNat x.1.1).length + (encNat x.1.2).length + 1) ^ dp
      have hlin : (4 * 3 ^ dp + 8) * (A + B + 1) =
          4 * 3 ^ dp * A + 4 * 3 ^ dp * B + 4 * 3 ^ dp + 8 * A + 8 * B + 8 := by ring
      rw [hlin]
      have hB : 3 ^ dp * B ≤ 4 * 3 ^ dp * B := by
        calc 3 ^ dp * B = 1 * (3 ^ dp * B) := (Nat.one_mul _).symm
          _ ≤ 4 * (3 ^ dp * B) := Nat.mul_le_mul_right _ (by decide)
          _ = 4 * 3 ^ dp * B := by ring
      omega
  let d1 := max d 1
  have hts_o : ComputableInO (fun x : ((ℕ × ℕ) × ℕ) × List ℕ => streamEmitList next emit x.1 x.2)
      encP (encList encNat)
      (fun x => (encP x).length + (x.2.length + 1) * (lMax x + 1) ^ d1 + 1)
      (fun x => (x.2.length + 1) * (lMax x + 1) ^ d1 + 1) := by
    refine computableInO_of_bigO hts
      ⟨c, fun x => by
        dsimp only
        have hp : (lMax x + 1) ^ d ≤ (lMax x + 1) ^ d1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
        have hmul := Nat.mul_le_mul_left (x.2.length + 1) hp
        nlinarith⟩
      ⟨c, fun x => by
        dsimp only
        have h1 : 1 ≤ x.2.length + 1 := Nat.succ_pos _
        have hp : (lMax x + 1) ^ d ≤ (lMax x + 1) ^ d1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
        nlinarith [Nat.le_mul_of_pos_left ((lMax x + 1) ^ d1) h1]⟩
      ⟨4, fun x => ?_⟩
    have hsub : (streamEmitList next emit x.1 x.2).length ≤ x.2.length ∧
        ∀ a ∈ streamEmitList next emit x.1 x.2, a ∈ x.2 := by
      have hgen : ∀ (l : List ℕ) (st : (ℕ × ℕ) × ℕ),
          (streamEmitList next emit st l).length ≤ l.length ∧
          ∀ a ∈ streamEmitList next emit st l, a ∈ l := by
        intro l
        induction l with
        | nil => intro _; simp [streamEmitList]
        | cons b t ih =>
          intro st
          obtain ⟨hl, hm⟩ := ih (next (st, b))
          refine ⟨?_, ?_⟩
          · rw [streamEmitList, List.length_append]
            have : (emit (st, b)).length ≤ 1 := by dsimp only [emit]; split_ifs <;> simp
            simp only [List.length_cons]; omega
          · intro a ha
            rw [streamEmitList, List.mem_append] at ha
            rcases ha with ha | ha
            · dsimp only [emit] at ha; split_ifs at ha <;> simp_all
            · exact List.mem_cons_of_mem b (hm a ha)
      exact hgen x.2 x.1
    have hle := length_encList_le encNat (streamEmitList next emit x.1 x.2)
      (b := listMax (fun n => (encNat n).length) x.2)
      (fun a ha => le_listMax (f := fun n => (encNat n).length) (hsub.2 a ha))
    have hpow : lMax x + 1 ≤ (lMax x + 1) ^ d1 := Nat.le_self_pow (by omega) _
    have h1 : 2 * listMax (fun n => (encNat n).length) x.2 + 1 ≤ (lMax x + 1) ^ d1 :=
      le_trans (by dsimp only [lMax]; omega) hpow
    have h2 := Nat.mul_le_mul (hsub.1.trans (Nat.le_add_right _ 1)) h1
    dsimp only; omega
  let D := max d1 dp + 2
  refine ⟨D, (hts_o.comp hprep).mono (32 * 12 ^ d1 + 64) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    dsimp only [Function.comp_def, prep, encIn, encP]
    set M := (encNat x.1.1).length + (encNat x.1.2).length + (encNat x.2.length).length +
      listMax (fun n => (encNat n).length) x.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ x.2.length + 1 := Nat.succ_pos _
    have h0 : (encNat 0).length = 0 := rfl
    have hadd_len : (encNat (x.1.1 + x.1.2)).length ≤ M :=
      (length_encNat_add_le x.1.1 x.1.2).trans (by dsimp only [M]; omega)
    have hL_enc : (encList encNat x.2).length ≤ 2 * ((x.2.length + 1) * M) :=
      (length_encList_le_listMax encNat x.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega)))
    have hin_len : (encPair (encPair encNat encNat) (encList encNat) x).length ≤
        4 * M + 2 * ((x.2.length + 1) * M) + 6 := by
      rw [length_encPair, length_encPair]; dsimp only [M] at *; omega
    have hst_enc : (encS ((x.1.1, x.1.1 + x.1.2), 0)).length ≤ 6 * M + 6 := by
      dsimp only [encS]; rw [length_encPair, length_encPair]
      dsimp only; rw [h0]; dsimp only [M] at *; omega
    have hP_enc : (encPair encS (encList encNat) (((x.1.1, x.1.1 + x.1.2), 0), x.2)).length ≤
        12 * M + 2 * ((x.2.length + 1) * M) + 14 := by
      rw [length_encPair]; linarith
    have hlMax_le : lMax (((x.1.1, x.1.1 + x.1.2), 0), x.2) + 1 ≤ 12 * M := by
      dsimp only [lMax]
      rw [h0]; dsimp only [M] at *; omega
    have hpow_d : (lMax (((x.1.1, x.1.1 + x.1.2), 0), x.2) + 1) ^ d1 ≤ 12 ^ d1 * M ^ D :=
      (Nat.pow_le_pow_left hlMax_le d1).trans
        ((Nat.mul_pow 12 M d1).symm ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega)))
    have hpow_dp : ((encNat x.1.1).length + (encNat x.1.2).length + 1) ^ dp ≤ M ^ D :=
      (Nat.pow_le_pow_left (by dsimp only [M]; omega) dp).trans
        (Nat.pow_le_pow_right hM1 (by omega))
    have hMD : M ≤ M ^ D := Nat.le_self_pow (by omega) M
    have h1MD : 1 ≤ (x.2.length + 1) * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D M hM1)
    have hM_big : M ≤ (x.2.length + 1) * M ^ D := hMD.trans (Nat.le_mul_of_pos_left _ hL1)
    have hLM_big : (x.2.length + 1) * M ≤ (x.2.length + 1) * M ^ D := Nat.mul_le_mul_left _ hMD
    have hdp_big : ((encNat x.1.1).length + (encNat x.1.2).length + 1) ^ dp ≤
        (x.2.length + 1) * M ^ D := hpow_dp.trans (Nat.le_mul_of_pos_left _ hL1)
    have hd_big : (x.2.length + 1) * (lMax (((x.1.1, x.1.1 + x.1.2), 0), x.2) + 1) ^ d1 ≤
        12 ^ d1 * ((x.2.length + 1) * M ^ D) := by
      calc _ ≤ (x.2.length + 1) * (12 ^ d1 * M ^ D) := Nat.mul_le_mul_left _ hpow_d
        _ = 12 ^ d1 * ((x.2.length + 1) * M ^ D) := by ring
    have h12_ge : (x.2.length + 1) * M ^ D ≤ 12 ^ d1 * ((x.2.length + 1) * M ^ D) :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow d1 12 (by decide))
    nlinarith

lemma length_bitsToNatsMod_le (q w : ℕ) (seed : List Bool) :
    (bitsToNatsMod q w seed).length ≤ seed.length := by
  have hgen : ∀ (st : (ℕ × ℕ) × (ℕ × ℕ)) (l : List Bool),
      (streamEmitList bitsToNatsModStep bitsToNatsModEmit st l).length ≤ l.length := by
    intro st l
    induction l generalizing st with
    | nil => simp [streamEmitList]
    | cons b t ih =>
      rw [streamEmitList, List.length_append, List.length_cons]
      have he : (bitsToNatsModEmit (st, b)).length ≤ 1 := by
        dsimp only [bitsToNatsModEmit]; split_ifs <;> simp
      have := ih (bitsToNatsModStep (st, b)); omega
  exact hgen ((q, w), (0, 0)) seed

lemma mem_bitsToNatsMod_lt {q : ℕ} (hq : 0 < q) (w : ℕ) (seed : List Bool) :
    ∀ y ∈ bitsToNatsMod q w seed, y < q := by
  have hgen : ∀ (i a : ℕ) (l : List Bool),
      ∀ y ∈ streamEmitList bitsToNatsModStep bitsToNatsModEmit ((q, w), (i, a)) l, y < q := by
    intro i a l
    induction l generalizing i a with
    | nil => intro _ hy; simp [streamEmitList] at hy
    | cons b t ih =>
      intro y hy
      rw [streamEmitList, List.mem_append] at hy
      rcases hy with hy | hy
      · dsimp only [bitsToNatsModEmit] at hy
        by_cases hw : (i + 1 == w) = true
        · rw [ite_eq_left hw, List.mem_singleton] at hy; subst hy; exact Nat.mod_lt _ hq
        · rw [ite_eq_right hw] at hy; simp at hy
      · dsimp only [bitsToNatsModStep] at hy
        by_cases hw : (i + 1 == w) = true
        · rw [ite_eq_left hw] at hy; exact ih 0 0 y hy
        · rw [ite_eq_right hw] at hy; exact ih (i + 1) (2 * a + if b then 1 else 0) y hy
  exact hgen 0 0 seed

end Papers.arxiv_2509_12347
