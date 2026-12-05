module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zsolt Pocze, "The Information Content and Entropy of Finite Patterns from a Combinatorial
Perspective", arXiv:2501.10824 (v1), https://arxiv.org/abs/2501.10824. Original paper
copyright (c) 2025 Zsolt Pocze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Computability.KolmogorovComplexity.Incompleteness
public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import PaperLib.Computability.KolmogorovComplexity.Kraft
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
public import PaperLib.Computability.KolmogorovComplexity.UpperBound
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Fixed-Width Pattern Encodings, Decision Interpreters, and Kolmogorov Complexity

Fixed-width binary pattern encodings, binary decision-sequence interpreters (Definition 1, Eq. 1),
plain and prefix-free pattern Kolmogorov complexities (Definition 2, Eq. 2), uncomputability of
pattern Kolmogorov complexity, and normalized Kolmogorov pattern information (Definition 4, Eq. 7)
for Zsolt Pocze, *"The Information Content and Entropy of Finite Patterns from a Combinatorial
Perspective"* (`arXiv:2501.10824v1`).

## Main declarations

- **Fixed-width binary coding**: `encodeNatFixed`, `symbolBitWidth`, `encodeFinList`,
  `decodeFinStep`, `decodeFinList`, `encodePattern`, `decodePattern`, `length_encodePattern`,
  `decodePattern_encodePattern`, `encodePattern_injective`, `primrec_encodePattern`,
  `primrec_decodePattern`, `exists_computable_map_encodePattern`,
  `exists_computable_map_encodePattern_of_fin`, `patternBlockCode`,
  `isPrefixFreeCode_patternBlockCode`.
- **Pattern Kolmogorov complexity & uncomputability**: `plainPatternComplexity`,
  `prefixPatternComplexity`, `plainPatternComplexity_le_prefixPatternComplexity`,
  `plainPatternComplexity_le_length`, `prefixPatternComplexity_le_length_add_two_log`,
  `prefixPatternComplexity_map_le`, `prefixPatternComplexity_map_le_of_fin`,
  `not_computable_plainPatternComplexity_bool`, `not_computable_prefixPatternComplexity_bool`.
- **Decision-sequence interpreters & normalized Kolmogorov information**: `PatternInterpreter`,
  `IsPrefixFreeInterpreter`, `IsComputableInterpreter`, `IsUniversalInterpreter`,
  `univPatternInterpreter`, `isUniversalInterpreter_univPatternInterpreter`, `decisionInfo`,
  `decisionInfo_univPatternInterpreter`, `normalizedKolmogorovInfo`,
  `normalizedKolmogorovInfo_replicate`, `normalizedKolmogorovInfo_nil`.

## Source correspondence

- **Section 1 (Introduction, Definitions 1–2, Eqs. 1–2, uncomputability)**: `PatternInterpreter`,
  `IsUniversalInterpreter`, `decisionInfo`, `encodePattern`, `decodePattern`,
  `plainPatternComplexity`, `prefixPatternComplexity`,
  `not_computable_plainPatternComplexity_bool`, `not_computable_prefixPatternComplexity_bool`.
- **Section 5.2 (Definition 4, Eq. 7)**: `normalizedKolmogorovInfo`,
  `normalizedKolmogorovInfo_replicate`, `normalizedKolmogorovInfo_nil`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Filter Topology

namespace Papers.arxiv_2501_10824

open Computability InformationTheory

section FixedWidthEncoding

/-- Fixed-width `w`-bit little-endian binary encoding of a natural number `n`. -/
def encodeNatFixed : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, n => decide (n % 2 = 1) :: encodeNatFixed w (n / 2)

lemma encodeNatFixed_def (w n : ℕ) :
    encodeNatFixed w n = match w with
      | 0 => []
      | w' + 1 => decide (n % 2 = 1) :: encodeNatFixed w' (n / 2) := by
  cases w <;> rfl

@[simp, grind =] lemma encodeNatFixed_zero (n : ℕ) : encodeNatFixed 0 n = [] := rfl

@[simp, grind =] lemma encodeNatFixed_succ (w n : ℕ) :
    encodeNatFixed (w + 1) n = decide (n % 2 = 1) :: encodeNatFixed w (n / 2) := rfl

@[simp, grind =] lemma length_encodeNatFixed (w n : ℕ) : (encodeNatFixed w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [ih]

@[simp, grind =] lemma ofBits_encodeNatFixed (w n : ℕ) :
    ofBits (encodeNatFixed w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [encodeNatFixed_succ, ofBits_cons, ih (n / 2)]
    have h1 : n = 2 * 2 ^ w * ((n / 2) / 2 ^ w) + (2 * ((n / 2) % 2 ^ w) + n % 2) := by
      conv_lhs => rw [← Nat.div_add_mod n 2, ← Nat.div_add_mod (n / 2) (2 ^ w)]
      ring
    have hr_le : n % 2 ≤ 1 := by have := Nat.mod_lt n (by norm_num : 0 < 2); omega
    have hlt : 2 * ((n / 2) % 2 ^ w) + n % 2 < 2 * 2 ^ w := by
      have := Nat.mod_lt (n / 2) (Nat.two_pow_pos w); omega
    have hmod : n % 2 ^ (w + 1) = 2 * ((n / 2) % 2 ^ w) + n % 2 := by
      conv_lhs => rw [Nat.pow_succ', h1]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one n with hr | hr <;> simp [hr, Nat.bit]

/-- Encoding `ofBits bs` at width `w = bs.length` recovers `bs`. -/
lemma encodeNatFixed_ofBits {w : ℕ} {bs : List Bool} (hlen : bs.length = w) :
    encodeNatFixed w (ofBits bs) = bs := by
  induction w generalizing bs with
  | zero => cases bs with | nil => rfl | cons _ _ => simp at hlen
  | succ w ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [ofBits_cons, encodeNatFixed_succ]
      cases b
      · have hm : Nat.bit false (ofBits bs') % 2 = 0 := by simp [Nat.bit]
        have hd : Nat.bit false (ofBits bs') / 2 = ofBits bs' := by simp [Nat.bit]
        rw [hm, hd, ih hlen]; rfl
      · have hm : Nat.bit true (ofBits bs') % 2 = 1 := by simp [Nat.bit]
        have hd : Nat.bit true (ofBits bs') / 2 = ofBits bs' := by
          simp only [Nat.bit, Bool.cond_true]; omega
        rw [hm, hd, ih hlen]; rfl

private lemma encodeNatFixed_eq_range_map (w n : ℕ) :
    encodeNatFixed w n = (List.range w).map (fun i ↦ decide ((n / 2 ^ i) % 2 = 1)) := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [pow_zero, Nat.div_one, Function.comp_def, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    rw [← ih (n / 2), encodeNatFixed_succ]

/-- The two-argument fixed-width encoder `encodeNatFixed` is primitive recursive. -/
lemma primrec₂_encodeNatFixed : Primrec₂ encodeNatFixed := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hbit : Primrec₂ (fun (wn : ℕ × ℕ) (i : ℕ) ↦ decide ((wn.2 / 2 ^ i) % 2 = 1)) :=
    (Primrec.beq.comp (Primrec.nat_mod.comp
      (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
        (hpow.comp (Primrec.const 2) Primrec.snd))
      (Primrec.const 2)) (Primrec.const 1)).to₂
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hbit).of_eq
    fun ⟨w, n⟩ ↦ (encodeNatFixed_eq_range_map w n).symm

/-- Fixed bit width `max 1 ⌈log₂ |α|⌉` used to encode symbols of a finite alphabet `α`. -/
def symbolBitWidth (α : Type*) [Fintype α] : ℕ := max 1 (Nat.clog 2 (Fintype.card α))

lemma symbolBitWidth_def (α : Type*) [Fintype α] :
    symbolBitWidth α = max 1 (Nat.clog 2 (Fintype.card α)) := rfl

lemma one_le_symbolBitWidth (α : Type*) [Fintype α] : 1 ≤ symbolBitWidth α := le_max_left 1 _

lemma symbolBitWidth_pos (α : Type*) [Fintype α] : 0 < symbolBitWidth α :=
  one_le_symbolBitWidth α

/-- Every element `x : α` has canonical `Fin (Fintype.card α)` index strictly below
`2 ^ symbolBitWidth α`. -/
lemma lt_two_pow_symbolBitWidth {α : Type*} [Fintype α] (x : α) :
    (Fintype.equivFin α x).val < 2 ^ symbolBitWidth α :=
  lt_of_lt_of_le (Fintype.equivFin α x).isLt
    ((Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (le_max_right 1 _))

/-- Fixed-width binary encoding of a list of bounded indices `List (Fin k)`. -/
def encodeFinList (k : ℕ) (xs : List (Fin k)) : List Bool :=
  (xs.map fun x ↦ encodeNatFixed (max 1 (Nat.clog 2 k)) x.val).flatten

/-- Single fixed-width block decoding step for `decodeFinList`. -/
def decodeFinStep (k w : ℕ) (bs : List Bool)
    (st : ℕ × Option (List (Fin k))) : ℕ × Option (List (Fin k)) :=
  (st.1 + w,
    st.2.bind fun acc ↦
      if bs.length < st.1 + w then none
      else
        let v := ofBits ((bs.drop st.1).take w)
        if h : v < k then some (acc ++ [⟨v, h⟩]) else none)

/-- Inverse decoder for `encodeFinList k`. -/
def decodeFinList (k : ℕ) (bs : List Bool) : Option (List (Fin k)) :=
  let w := max 1 (Nat.clog 2 k)
  if bs.length % w = 0 then (Nat.iterate (decodeFinStep k w bs) (bs.length / w) (0, some [])).2
  else none

private lemma length_encodeFinList (k : ℕ) (xs : List (Fin k)) :
    (encodeFinList k xs).length = xs.length * max 1 (Nat.clog 2 k) := by
  induction xs with
  | nil => simp [encodeFinList]
  | cons x xs ih =>
    simp only [encodeFinList, List.map_cons, List.flatten_cons, List.length_append,
      length_encodeNatFixed, List.length_cons] at ih ⊢
    rw [ih]; ring

private lemma fst_iterate_decodeFinStep (k w m : ℕ) (bs : List Bool)
    (acc : Option (List (Fin k))) :
    (Nat.iterate (decodeFinStep k w bs) m (0, acc)).1 = m * w := by
  induction m generalizing acc with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', decodeFinStep, ih]; ring

private lemma length_flatten_encodeNatFixed {k : ℕ} (w : ℕ) (acc : List (Fin k)) :
    (acc.map fun x ↦ encodeNatFixed w x.val).flatten.length = acc.length * w := by
  induction acc with
  | nil => simp
  | cons z zs ih => simp [ih, Nat.add_mul, add_comm]

private lemma iterate_decodeFinStep_eq_some_iff {k w : ℕ} (hk : k ≤ 2 ^ w) :
    ∀ (m : ℕ) (bs : List Bool) (xs : List (Fin k)),
      (Nat.iterate (decodeFinStep k w bs) m (0, some [])).2 = some xs ↔
        xs.length = m ∧ bs.take (m * w) = (xs.map fun x ↦ encodeNatFixed w x.val).flatten
  | 0, bs, xs => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq, Nat.zero_mul,
      List.take_zero, List.length_eq_zero_iff]
    cases xs <;> simp
  | m + 1, bs, xs => by
    have hstep : (Nat.iterate (decodeFinStep k w bs) (m + 1) (0, some [])).2 =
        (Nat.iterate (decodeFinStep k w bs) m (0, some [])).2.bind fun acc ↦
          if bs.length < m * w + w then none
          else
            let v := ofBits ((bs.drop (m * w)).take w)
            if h : v < k then some (acc ++ [⟨v, h⟩]) else none := by
      simp only [Function.iterate_succ_apply', decodeFinStep, fst_iterate_decodeFinStep]
    rw [hstep]
    constructor
    · intro h
      rcases Option.bind_eq_some_iff.mp h with ⟨acc, hacc, hrest⟩
      by_cases hlt : bs.length < m * w + w
      · simp [hlt] at hrest
      · rw [ite_eq_right hlt] at hrest
        by_cases hv : ofBits ((bs.drop (m * w)).take w) < k
        · rw [dite_eq_left hv, Option.some.injEq] at hrest
          subst hrest
          obtain ⟨hlen_acc, htake_acc⟩ := (iterate_decodeFinStep_eq_some_iff hk m bs acc).mp hacc
          have hlen_dt : ((bs.drop (m * w)).take w).length = w := by
            rw [List.length_take, List.length_drop]; omega
          refine ⟨by simp [hlen_acc], ?_⟩
          rw [Nat.add_mul, Nat.one_mul, List.take_add, htake_acc]
          simp [encodeNatFixed_ofBits hlen_dt]
        · simp [hv] at hrest
    · rintro ⟨hlen_xs, htake_xs⟩
      obtain ⟨acc, y, rfl⟩ := List.eq_nil_or_concat xs |>.resolve_left
        (by intro h; simp [h] at hlen_xs)
      rw [List.concat_eq_append] at hlen_xs htake_xs ⊢
      have hlen_acc : acc.length = m := by simpa using hlen_xs
      rw [List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton] at htake_xs
      have hlen_flat : (acc.map fun x ↦ encodeNatFixed w x.val).flatten.length = m * w := by
        rw [length_flatten_encodeNatFixed, hlen_acc]
      have hlen_take : (bs.take ((m + 1) * w)).length = m * w + w := by
        rw [htake_xs, List.length_append, hlen_flat, length_encodeNatFixed]
      have hle_bs : m * w + w ≤ bs.length := by
        simp only [List.length_take] at hlen_take
        rw [Nat.add_mul, Nat.one_mul] at hlen_take; omega
      have htake_m : bs.take (m * w) = (acc.map fun x ↦ encodeNatFixed w x.val).flatten := by
        have h1 : (bs.take ((m + 1) * w)).take (m * w) = bs.take (m * w) := by
          rw [List.take_take, min_eq_left (by rw [Nat.add_mul, Nat.one_mul]; omega)]
        rw [← h1, htake_xs, List.take_left' hlen_flat]
      have hdt : (bs.drop (m * w)).take w = encodeNatFixed w y.val := by
        have h1 : (bs.take ((m + 1) * w)).drop (m * w) = (bs.drop (m * w)).take w := by
          rw [List.drop_take, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
        rw [← h1, htake_xs, List.drop_left' hlen_flat]
      have hv_eq : ofBits ((bs.drop (m * w)).take w) = y.val := by
        rw [hdt, ofBits_encodeNatFixed, Nat.mod_eq_of_lt (lt_of_lt_of_le y.isLt hk)]
      rw [(iterate_decodeFinStep_eq_some_iff hk m bs acc).mpr ⟨hlen_acc, htake_m⟩]
      simp [show ¬ bs.length < m * w + w by omega, hv_eq, y.isLt]

private lemma decodeFinList_eq_some_iff {k : ℕ} (hk : k ≤ 2 ^ max 1 (Nat.clog 2 k))
    {bs : List Bool} {xs : List (Fin k)} :
    decodeFinList k bs = some xs ↔ bs = encodeFinList k xs := by
  set w := max 1 (Nat.clog 2 k)
  have hw_pos : 0 < w := le_max_left 1 _
  rw [decodeFinList]
  constructor
  · intro h
    split_ifs at h with hmod
    have hdiv : (bs.length / w) * w = bs.length := by
      have hdm := Nat.div_add_mod bs.length w
      rw [hmod, add_zero, mul_comm] at hdm
      exact hdm
    obtain ⟨_, htake⟩ := (iterate_decodeFinStep_eq_some_iff hk (bs.length / w) bs xs).mp h
    rwa [hdiv, List.take_length] at htake
  · rintro rfl
    have hlen : (encodeFinList k xs).length = xs.length * w := length_encodeFinList k xs
    have hmod : (encodeFinList k xs).length % w = 0 := by rw [hlen, Nat.mul_mod_left]
    have hdiv : (encodeFinList k xs).length / w = xs.length := by
      rw [hlen, Nat.mul_div_cancel _ hw_pos]
    rw [ite_eq_left hmod, hdiv]
    refine (iterate_decodeFinStep_eq_some_iff hk xs.length (encodeFinList k xs) xs).mpr ⟨rfl, ?_⟩
    rw [← hlen, List.take_length]
    rfl

private lemma primrec_encodeFinList (k : ℕ) : Primrec (encodeFinList k) := by
  have hsym : Primrec (fun x : Fin k ↦ encodeNatFixed (max 1 (Nat.clog 2 k)) x.val) :=
    primrec₂_encodeNatFixed.comp (Primrec.const (max 1 (Nat.clog 2 k)))
      (Primrec.dom_finite Fin.val)
  exact Primrec.list_flatten.comp (Primrec.list_map Primrec.id (hsym.comp Primrec.snd).to₂)

private lemma primrec_decodeFinList (k : ℕ) : Primrec (decodeFinList k) := by
  set w := max 1 (Nat.clog 2 k)
  have hblk : Primrec (fun q : (List Bool × (ℕ × Option (List (Fin k)))) × List (Fin k) ↦
      (List.finRange k)[ofBits ((q.1.1.drop q.1.2.1).take w)]?) :=
    (Primrec.list_getElem?₁ (List.finRange k)).comp
      (primrec_ofBits.comp (Primrec.list_take.comp (Primrec.const w)
        (Primrec.list_drop.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.fst))))
  have hblk_eq : ∀ (bs : List Bool) (pos : ℕ),
      (List.finRange k)[ofBits ((bs.drop pos).take w)]? =
        let v := ofBits ((bs.drop pos).take w)
        if h : v < k then some ⟨v, h⟩ else none := by
    intro bs pos
    set v := ofBits ((bs.drop pos).take w)
    by_cases hv : v < k
    · have hv' : v < (List.finRange k).length := by simpa using hv
      rw [List.getElem?_eq_getElem hv', List.getElem_finRange, dite_eq_left hv]; rfl
    · have hv' : (List.finRange k).length ≤ v := by simpa using not_lt.mp hv
      rw [List.getElem?_eq_none hv', dite_eq_right hv]
  have hpos_next : Primrec (fun p : List Bool × (ℕ × Option (List (Fin k))) ↦ p.2.1 + w) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const w)
  have hlt : PrimrecPred (fun q : (List Bool × (ℕ × Option (List (Fin k)))) × List (Fin k) ↦
      q.1.1.length < q.1.2.1 + w) :=
    Primrec.nat_lt.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (hpos_next.comp Primrec.fst)
  have happ : Primrec (fun q : (List Bool × (ℕ × Option (List (Fin k)))) × List (Fin k) ↦
      ((List.finRange k)[ofBits ((q.1.1.drop q.1.2.1).take w)]?).map (fun x ↦ q.2 ++ [x])) :=
    Primrec.option_map hblk (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂
  have hbind : Primrec (fun p : List Bool × (ℕ × Option (List (Fin k))) ↦
      p.2.2.bind fun acc ↦
        if p.1.length < p.2.1 + w then none
        else
          let v := ofBits ((p.1.drop p.2.1).take w)
          if h : v < k then some (acc ++ [⟨v, h⟩]) else none) := by
    refine (Primrec.option_bind (Primrec.snd.comp Primrec.snd)
      (Primrec.ite hlt (Primrec.const none) happ).to₂).of_eq fun p ↦ ?_
    dsimp only
    congr 1
    funext acc
    by_cases h1 : p.1.length < p.2.1 + w
    · simp [h1]
    · rw [ite_eq_right h1]
      by_cases hv : ofBits ((p.1.drop p.2.1).take w) < k
      · rw [dite_eq_left hv, hblk_eq, dite_eq_left hv]; simp [h1]
      · rw [dite_eq_right hv, hblk_eq, dite_eq_right hv]; simp [h1]
  have hstep : Primrec₂ (fun (bs : List Bool) (st : ℕ × Option (List (Fin k))) ↦
      decodeFinStep k w bs st) := (hpos_next.pair hbind).to₂
  have hiter : Primrec (fun bs : List Bool ↦
      (Nat.iterate (decodeFinStep k w bs) (bs.length / w) (0, some [])).2) :=
    Primrec.snd.comp (Primrec.nat_iterate
      (Primrec.nat_div.comp Primrec.list_length (Primrec.const w))
      (Primrec.const (0, some [])) hstep)
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const w)) (Primrec.const 0))
    hiter (Primrec.const none)

/-- Fixed-width binary encoding of a finite pattern `A : List α` over a finite alphabet `α`,
concatenating `symbolBitWidth α`-bit representations of `(Fintype.equivFin α x).val`. -/
noncomputable def encodePattern (α : Type*) [Fintype α] (A : List α) : List Bool :=
  (A.map fun x ↦ encodeNatFixed (symbolBitWidth α) (Fintype.equivFin α x).val).flatten

lemma encodePattern_def (α : Type*) [Fintype α] (A : List α) :
    encodePattern α A =
      (A.map fun x ↦ encodeNatFixed (symbolBitWidth α) (Fintype.equivFin α x).val).flatten :=
  rfl

private lemma encodePattern_eq_encodeFinList (α : Type*) [Fintype α] (A : List α) :
    encodePattern α A = encodeFinList (Fintype.card α) (A.map (Fintype.equivFin α)) := by
  simp [encodePattern, encodeFinList, symbolBitWidth, List.map_map, Function.comp_def]

@[simp, grind =] lemma encodePattern_nil (α : Type*) [Fintype α] :
    encodePattern α [] = [] := rfl

@[simp, grind =] lemma encodePattern_cons (α : Type*) [Fintype α] (x : α) (A : List α) :
    encodePattern α (x :: A) =
      encodeNatFixed (symbolBitWidth α) (Fintype.equivFin α x).val ++ encodePattern α A := rfl

/-- The bit length of `encodePattern α A` equals `A.length * symbolBitWidth α`. -/
@[simp, grind =] theorem length_encodePattern (α : Type*) [Fintype α] (A : List α) :
    (encodePattern α A).length = A.length * symbolBitWidth α := by
  rw [encodePattern_eq_encodeFinList, length_encodeFinList, List.length_map, symbolBitWidth]

/-- Primitive-recursive inverse decoder for `encodePattern α`. -/
noncomputable def decodePattern (α : Type*) [Fintype α] (bs : List Bool) : Option (List α) :=
  (decodeFinList (Fintype.card α) bs).map (List.map (Fintype.equivFin α).symm)

lemma decodePattern_def (α : Type*) [Fintype α] (bs : List Bool) :
    decodePattern α bs =
      (decodeFinList (Fintype.card α) bs).map (List.map (Fintype.equivFin α).symm) := rfl

/-- `decodePattern α bs = some A` if and only if `bs = encodePattern α A`. -/
theorem decodePattern_eq_some_iff (α : Type*) [Fintype α] {bs : List Bool} {A : List α} :
    decodePattern α bs = some A ↔ bs = encodePattern α A := by
  have hk : Fintype.card α ≤ 2 ^ max 1 (Nat.clog 2 (Fintype.card α)) :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (le_max_right 1 _)
  rw [decodePattern_def, encodePattern_eq_encodeFinList, Option.map_eq_some_iff]
  refine ⟨?_, fun h ↦ ⟨A.map (Fintype.equivFin α),
    (decodeFinList_eq_some_iff hk).mpr h, by simp⟩⟩
  rintro ⟨xs, hxs, rfl⟩
  rw [(decodeFinList_eq_some_iff hk).mp hxs]
  simp

/-- `decodePattern α` is a left inverse to `encodePattern α`. -/
@[simp, grind =] theorem decodePattern_encodePattern (α : Type*) [Fintype α] (A : List α) :
    decodePattern α (encodePattern α A) = some A :=
  (decodePattern_eq_some_iff α).mpr rfl

/-- `encodePattern α` is injective on `List α`. -/
theorem encodePattern_injective (α : Type*) [Fintype α] :
    Function.Injective (encodePattern α) :=
  fun _ _ h ↦ by simpa using congr_arg (decodePattern α) h

@[simp, grind =] theorem encodePattern_inj (α : Type*) [Fintype α] {A B : List α} :
    encodePattern α A = encodePattern α B ↔ A = B :=
  (encodePattern_injective α).eq_iff

/-- `encodePattern α` is primitive recursive whenever `α` is `Primcodable`. -/
theorem primrec_encodePattern (α : Type*) [Fintype α] [Primcodable α] :
    Primrec (encodePattern α) :=
  ((primrec_encodeFinList (Fintype.card α)).comp
    (Primrec.list_map Primrec.id
      ((Primrec.dom_finite (Fintype.equivFin α)).comp Primrec.snd).to₂)).of_eq
    fun A ↦ (encodePattern_eq_encodeFinList α A).symm

/-- `decodePattern α` is primitive recursive whenever `α` is `Primcodable`. -/
theorem primrec_decodePattern (α : Type*) [Fintype α] [Primcodable α] :
    Primrec (decodePattern α) := by
  have hmap : Primrec (fun xs : List (Fin (Fintype.card α)) ↦
      xs.map (Fintype.equivFin α).symm) :=
    Primrec.list_map Primrec.id
      ((Primrec.dom_finite (Fintype.equivFin α).symm).comp Primrec.snd).to₂
  exact (Primrec.option_map (primrec_decodeFinList (Fintype.card α))
    (hmap.comp Primrec.snd).to₂).of_eq fun _ ↦ by dsimp; rfl

/-- Every computable map `f : List α → List α` is tracked on `encodePattern α` by a computable
binary word map `g : List Bool → List Bool`. -/
theorem exists_computable_map_encodePattern {α : Type*} [Fintype α] [Primcodable α]
    {f : List α → List α} (hf : Computable f) :
    ∃ g : List Bool → List Bool, Computable g ∧
      ∀ A : List α, g (encodePattern α A) = encodePattern α (f A) := by
  refine ⟨fun bs ↦ ((decodePattern α bs).map (encodePattern α ∘ f)).getD [], ?_, fun A ↦ by simp⟩
  exact Primrec.option_getD_default.to_comp.comp
    (Computable.option_map (primrec_decodePattern α).to_comp
      ((primrec_encodePattern α).to_comp.comp (hf.comp Computable.snd)))

/-- Index-transported bridge lemma: for any `f : List α → List α` whose transport to
`List (Fin (Fintype.card α))` is computable, there exists a computable `g : List Bool → List Bool`
tracking `f` on `encodePattern α`. -/
theorem exists_computable_map_encodePattern_of_fin {α : Type*} [Fintype α]
    {f : List α → List α}
    (hf : Computable (fun xs : List (Fin (Fintype.card α)) ↦
      (f (xs.map (Fintype.equivFin α).symm)).map (Fintype.equivFin α))) :
    ∃ g : List Bool → List Bool, Computable g ∧
      ∀ A : List α, g (encodePattern α A) = encodePattern α (f A) := by
  have hk : Fintype.card α ≤ 2 ^ max 1 (Nat.clog 2 (Fintype.card α)) :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (le_max_right 1 _)
  let g : List Bool → List Bool := fun bs ↦
    ((decodeFinList (Fintype.card α) bs).map fun xs ↦
      encodeFinList (Fintype.card α)
        ((f (xs.map (Fintype.equivFin α).symm)).map (Fintype.equivFin α))).getD []
  refine ⟨g, ?_, fun A ↦ ?_⟩
  · exact Primrec.option_getD_default.to_comp.comp
      (Computable.option_map (primrec_decodeFinList (Fintype.card α)).to_comp
        ((primrec_encodeFinList (Fintype.card α)).to_comp.comp (hf.comp Computable.snd)))
  · dsimp only [g]
    have hdec : decodeFinList (Fintype.card α) (encodeFinList (Fintype.card α)
        (A.map (Fintype.equivFin α))) = some (A.map (Fintype.equivFin α)) :=
      (decodeFinList_eq_some_iff hk).mpr rfl
    rw [encodePattern_eq_encodeFinList, hdec]
    simp [encodePattern_eq_encodeFinList]

/-- Fixed-length block code `Fin n → α` induced by `encodePattern α`. -/
noncomputable def patternBlockCode (α : Type*) [Fintype α] (n : ℕ) (f : Fin n → α) : List Bool :=
  encodePattern α (List.ofFn f)

/-- For every length `n`, `patternBlockCode α n` is an injective prefix-free source code. -/
theorem isPrefixFreeCode_patternBlockCode (α : Type*) [Fintype α] (n : ℕ) :
    InformationTheory.IsPrefixFreeCode (patternBlockCode α n) := by
  refine ⟨fun f₁ f₂ h ↦ List.ofFn_injective ((encodePattern_injective α) h),
    InformationTheory.IsPrefixFree.of_length_eq (n * symbolBitWidth α) ?_⟩
  rintro _ ⟨f, rfl⟩
  simp [patternBlockCode]

/-- Unconditional plain Kolmogorov complexity $C(\mathrm{encode}(A))$ of a finite pattern `A`. -/
noncomputable def plainPatternComplexity (α : Type*) [Fintype α] (A : List α) : ℕ :=
  plainComplexity (encodePattern α A)

lemma plainPatternComplexity_def (α : Type*) [Fintype α] (A : List α) :
    plainPatternComplexity α A = plainComplexity (encodePattern α A) := rfl

/-- Unconditional prefix-free Kolmogorov complexity $K(\mathrm{encode}(A))$ of a finite pattern
`A`. -/
noncomputable def prefixPatternComplexity (α : Type*) [Fintype α] (A : List α) : ℕ :=
  prefixComplexity (encodePattern α A)

lemma prefixPatternComplexity_def (α : Type*) [Fintype α] (A : List α) :
    prefixPatternComplexity α A = prefixComplexity (encodePattern α A) := rfl

/-- Plain pattern complexity is bounded above by prefix-free pattern complexity up to a uniform
additive constant. -/
theorem plainPatternComplexity_le_prefixPatternComplexity (α : Type*) [Fintype α] :
    ∃ c : ℕ, ∀ A : List α,
      plainPatternComplexity α A ≤ prefixPatternComplexity α A + c := by
  obtain ⟨c, hc⟩ := plainComplexity_le_prefixComplexity
  exact ⟨c, fun A ↦ hc (encodePattern α A)⟩

/-- Plain pattern complexity of `A` is bounded above by `A.length * symbolBitWidth α + c`. -/
theorem plainPatternComplexity_le_length (α : Type*) [Fintype α] :
    ∃ c : ℕ, ∀ A : List α,
      plainPatternComplexity α A ≤ A.length * symbolBitWidth α + c := by
  obtain ⟨c, hc⟩ := plainComplexity_le_length
  exact ⟨c, fun A ↦ by simpa [plainPatternComplexity] using hc (encodePattern α A)⟩

/-- Prefix-free pattern complexity of `A` satisfies
`K(encode A) ≤ |A| * symbolBitWidth α + 2 * log₂(|A| * symbolBitWidth α) + c`. -/
theorem prefixPatternComplexity_le_length_add_two_log (α : Type*) [Fintype α] :
    ∃ c : ℕ, ∀ A : List α,
      prefixPatternComplexity α A ≤
        A.length * symbolBitWidth α + 2 * Nat.log2 (A.length * symbolBitWidth α) + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_length_add_two_log
  exact ⟨c, fun A ↦ by simpa [prefixPatternComplexity] using hc (encodePattern α A)⟩

/-- Post-composing with a computable map `f : List α → List α` increases prefix-free pattern
complexity by at most a uniform additive constant. -/
theorem prefixPatternComplexity_map_le {α : Type*} [Fintype α] [Primcodable α]
    {f : List α → List α} (hf : Computable f) :
    ∃ c : ℕ, ∀ A : List α,
      prefixPatternComplexity α (f A) ≤ prefixPatternComplexity α A + c := by
  obtain ⟨g, hg_comp, hg_eq⟩ := exists_computable_map_encodePattern hf
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hg_comp
  exact ⟨c, fun A ↦ by
    rw [prefixPatternComplexity_def, prefixPatternComplexity_def, ← hg_eq A]
    exact hc (encodePattern α A)⟩

/-- Index-transported post-composition bound on prefix-free pattern complexity without requiring
`[Primcodable α]`. -/
theorem prefixPatternComplexity_map_le_of_fin {α : Type*} [Fintype α]
    {f : List α → List α}
    (hf : Computable (fun xs : List (Fin (Fintype.card α)) ↦
      (f (xs.map (Fintype.equivFin α).symm)).map (Fintype.equivFin α))) :
    ∃ c : ℕ, ∀ A : List α,
      prefixPatternComplexity α (f A) ≤ prefixPatternComplexity α A + c := by
  obtain ⟨g, hg_comp, hg_eq⟩ := exists_computable_map_encodePattern_of_fin hf
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hg_comp
  exact ⟨c, fun A ↦ by
    rw [prefixPatternComplexity_def, prefixPatternComplexity_def, ← hg_eq A]
    exact hc (encodePattern α A)⟩

/-- For the binary alphabet `Bool`, `symbolBitWidth Bool = 1`. -/
@[simp, grind =] theorem symbolBitWidth_bool : symbolBitWidth Bool = 1 := by
  rw [symbolBitWidth_def, Fintype.card_bool]
  decide

/-- Fixed-width pattern encoding `encodePattern Bool` is surjective onto `List Bool`. -/
theorem surjective_encodePattern_bool : Function.Surjective (encodePattern Bool) := by
  have hbit : ∀ b : Bool, ∃ x : Bool,
      encodeNatFixed (symbolBitWidth Bool) (Fintype.equivFin Bool x).val = [b] := by
    intro b
    refine ⟨(Fintype.equivFin Bool).symm ⟨if b then 1 else 0, by cases b <;> decide⟩, ?_⟩
    rw [symbolBitWidth_bool, Equiv.apply_symm_apply, encodeNatFixed_succ, encodeNatFixed_zero]
    cases b <;> rfl
  intro bs
  induction bs with
  | nil => exact ⟨[], encodePattern_nil Bool⟩
  | cons b bs ih =>
    rcases hbit b with ⟨x, hx⟩
    rcases ih with ⟨A, rfl⟩
    refine ⟨x :: A, ?_⟩
    rw [encodePattern_cons, hx, List.singleton_append]

private lemma decodePattern_bool_getD_encodePattern (bs : List Bool) :
    encodePattern Bool ((decodePattern Bool bs).getD []) = bs := by
  obtain ⟨A, rfl⟩ := surjective_encodePattern_bool bs
  simp

/-- Plain Kolmogorov complexity of binary patterns is not computable (Section 1, Chaitin's
uncomputability remark). -/
theorem not_computable_plainPatternComplexity_bool :
    ¬ Computable (plainPatternComplexity Bool) := by
  intro hcomp
  have hplain : Computable plainComplexity := by
    have hfun : plainComplexity =
        fun bs : List Bool ↦ plainPatternComplexity Bool ((decodePattern Bool bs).getD []) := by
      ext bs
      rw [plainPatternComplexity_def, decodePattern_bool_getD_encodePattern]
    rw [hfun]
    exact hcomp.comp (Primrec.option_getD_default.to_comp.comp (primrec_decodePattern Bool).to_comp)
  exact not_computable_plainComplexity_of_chaitin hplain

/-- Prefix-free Kolmogorov complexity of binary patterns is not computable (Section 1, Chaitin's
uncomputability remark). -/
theorem not_computable_prefixPatternComplexity_bool :
    ¬ Computable (prefixPatternComplexity Bool) := by
  intro hcomp
  have hpref : Computable prefixComplexity := by
    have hfun : prefixComplexity =
        fun bs : List Bool ↦ prefixPatternComplexity Bool ((decodePattern Bool bs).getD []) := by
      ext bs
      rw [prefixPatternComplexity_def, decodePattern_bool_getD_encodePattern]
    rw [hfun]
    exact hcomp.comp (Primrec.option_getD_default.to_comp.comp (primrec_decodePattern Bool).to_comp)
  exact not_computable_prefixComplexity_of_chaitin hpref

end FixedWidthEncoding

section DecisionInterpretersAndKolmogorov

/-- A binary decision-sequence interpreter over alphabet `α`, mapping binary decision sequences
`List Bool` partially to finite patterns `List α`. -/
@[ext]
structure PatternInterpreter (α : Type*) where
  /-- Partial decoding map from binary decision sequences to finite patterns. -/
  decode : List Bool →. List α

instance (α : Type*) : CoeFun (PatternInterpreter α) (fun _ ↦ List Bool →. List α) :=
  ⟨PatternInterpreter.decode⟩

/-- A pattern interpreter `D` is prefix-free if its halting domain `{p | (D.decode p).Dom}` is
prefix-free. -/
def IsPrefixFreeInterpreter {α : Type*} (D : PatternInterpreter α) : Prop :=
  IsPrefixFree {p : List Bool | (D.decode p).Dom}

lemma isPrefixFreeInterpreter_def {α : Type*} (D : PatternInterpreter α) :
    IsPrefixFreeInterpreter D = IsPrefixFree {p : List Bool | (D.decode p).Dom} := rfl

@[simp, grind =] lemma isPrefixFreeInterpreter_iff {α : Type*} {D : PatternInterpreter α} :
    IsPrefixFreeInterpreter D ↔ IsPrefixFree {p : List Bool | (D.decode p).Dom} := Iff.rfl

/-- A pattern interpreter `D` over finite alphabet `α` is computable if composing `D.decode`
with `encodePattern α` yields a partial recursive function `List Bool →. List Bool`. -/
def IsComputableInterpreter (α : Type*) [Fintype α] (D : PatternInterpreter α) : Prop :=
  Partrec (fun p : List Bool ↦ (D.decode p).map (encodePattern α))

lemma isComputableInterpreter_def (α : Type*) [Fintype α] (D : PatternInterpreter α) :
    IsComputableInterpreter α D =
      Partrec (fun p : List Bool ↦ (D.decode p).map (encodePattern α)) := rfl

@[simp, grind =] lemma isComputableInterpreter_iff (α : Type*) [Fintype α]
    {D : PatternInterpreter α} :
    IsComputableInterpreter α D ↔
      Partrec (fun p : List Bool ↦ (D.decode p).map (encodePattern α)) := Iff.rfl

/-- A computable prefix-free pattern interpreter `D` is universal if it simulates every
computable prefix-free pattern interpreter `D'` up to a fixed prefix `π : List Bool`. -/
def IsUniversalInterpreter (α : Type*) [Fintype α] (D : PatternInterpreter α) : Prop :=
  IsComputableInterpreter α D ∧ IsPrefixFreeInterpreter D ∧
    ∀ D' : PatternInterpreter α,
      IsComputableInterpreter α D' → IsPrefixFreeInterpreter D' →
        ∃ π : List Bool, ∀ p : List Bool, D.decode (π ++ p) = D'.decode p

lemma isUniversalInterpreter_def (α : Type*) [Fintype α] (D : PatternInterpreter α) :
    IsUniversalInterpreter α D =
      (IsComputableInterpreter α D ∧ IsPrefixFreeInterpreter D ∧
        ∀ D' : PatternInterpreter α,
          IsComputableInterpreter α D' → IsPrefixFreeInterpreter D' →
            ∃ π : List Bool, ∀ p : List Bool, D.decode (π ++ p) = D'.decode p) := rfl

@[simp, grind =] lemma isUniversalInterpreter_iff (α : Type*) [Fintype α]
    {D : PatternInterpreter α} :
    IsUniversalInterpreter α D ↔
      IsComputableInterpreter α D ∧ IsPrefixFreeInterpreter D ∧
        ∀ D' : PatternInterpreter α,
          IsComputableInterpreter α D' → IsPrefixFreeInterpreter D' →
            ∃ π : List Bool, ∀ p : List Bool, D.decode (π ++ p) = D'.decode p := Iff.rfl

/-- Canonical universal pattern interpreter over finite alphabet `α`, decoding programs via
`Computability.univPrefixMachine` followed by `decodePattern α`. -/
noncomputable def univPatternInterpreter (α : Type*) [Fintype α] : PatternInterpreter α where
  decode p := (univPrefixMachine p []).bind fun w ↦ Part.ofOption (decodePattern α w)

lemma univPatternInterpreter_def (α : Type*) [Fintype α] (p : List Bool) :
    (univPatternInterpreter α).decode p =
      (univPrefixMachine p []).bind fun w ↦ Part.ofOption (decodePattern α w) := rfl

@[simp, grind =] theorem mem_univPatternInterpreter_iff (α : Type*) [Fintype α]
    {p : List Bool} {A : List α} :
    A ∈ (univPatternInterpreter α).decode p ↔
      encodePattern α A ∈ univPrefixMachine p [] := by
  simp [univPatternInterpreter_def, decodePattern_eq_some_iff]

/-- `univPatternInterpreter α` is a universal pattern interpreter. -/
theorem isUniversalInterpreter_univPatternInterpreter (α : Type*) [Fintype α] :
    IsUniversalInterpreter α (univPatternInterpreter α) := by
  have hcomp_dec_enc :
      Computable (fun w : List Bool ↦ (decodePattern α w).map (encodePattern α)) := by
    have hfun : (fun w : List Bool ↦ (decodePattern α w).map (encodePattern α)) =
        fun w : List Bool ↦
          (decodeFinList (Fintype.card α) w).map (encodeFinList (Fintype.card α)) := by
      ext w; rw [decodePattern_def]
      rcases decodeFinList (Fintype.card α) w with _ | xs
      · rfl
      · simp [encodePattern_eq_encodeFinList]
    rw [hfun]
    exact Computable.option_map (primrec_decodeFinList (Fintype.card α)).to_comp
      ((primrec_encodeFinList (Fintype.card α)).to_comp.comp Computable.snd)
  have hU_comp : Partrec (fun p : List Bool ↦ univPrefixMachine p []) :=
    Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
      Computable.id (Computable.const [])
  refine ⟨?_, ?_, ?_⟩
  · rw [isComputableInterpreter_iff]
    have hmap : (fun p : List Bool ↦ ((univPatternInterpreter α).decode p).map (encodePattern α)) =
        fun p : List Bool ↦
          (univPrefixMachine p []).bind fun w ↦
            Part.ofOption ((decodePattern α w).map (encodePattern α)) := by
      ext p x
      simp only [univPatternInterpreter_def, Part.mem_map_iff, Part.mem_bind_iff,
        Part.mem_ofOption, Option.mem_def, Option.map_eq_some_iff]
      aesop
    rw [hmap]
    exact Partrec.bind hU_comp (hcomp_dec_enc.ofOption.comp Computable.snd).to₂
  · rw [isPrefixFreeInterpreter_iff]
    refine isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom [] |>.anti fun p hp ↦ ?_
    simp only [univPatternInterpreter_def, Set.mem_ofPred_eq, Part.bind_dom] at hp
    exact hp.1
  · intro D' hD'_comp hD'_pf
    let M : List Bool → List Bool →. List Bool := fun p _ ↦ (D'.decode p).map (encodePattern α)
    have hM_plain : IsPlainMachine M :=
      isPlainMachine_iff.mpr ((isComputableInterpreter_iff α).mp hD'_comp |>.comp Computable.fst)
    have hM_pf : IsPrefixFreeMachine M :=
      isPrefixFreeMachine_iff.mpr ⟨hM_plain, fun _ ↦ by
        simpa [M] using (isPrefixFreeInterpreter_iff.mp hD'_pf)⟩
    obtain ⟨π, hπ⟩ := universal_univPrefixMachine hM_pf
    refine ⟨π, fun p ↦ ?_⟩
    ext A
    simp only [mem_univPatternInterpreter_iff]
    rw [hπ p []]; simp [M]

/-- Minimum binary decision-sequence length `decisionInfo D A` required by interpreter `D` to
reproduce pattern `A` (returning `0` when `A` is not in the range of `D`). -/
noncomputable def decisionInfo {α : Type*} (D : PatternInterpreter α) (A : List α) : ℕ := by
  classical exact
    (if h : ∃ p : List Bool, A ∈ D.decode p then
      Nat.find (p := fun n ↦ ∃ p : List Bool, p.length = n ∧ A ∈ D.decode p)
        (let ⟨p, hp⟩ := h; ⟨p.length, p, rfl, hp⟩)
    else 0)

lemma decisionInfo_def {α : Type*} (D : PatternInterpreter α) (A : List α) :
    decisionInfo D A =
      by classical exact
        (if h : ∃ p : List Bool, A ∈ D.decode p then
          Nat.find (p := fun n ↦ ∃ p : List Bool, p.length = n ∧ A ∈ D.decode p)
            (let ⟨p, hp⟩ := h; ⟨p.length, p, rfl, hp⟩)
        else 0) := rfl

lemma exists_prog_decisionInfo {α : Type*} {D : PatternInterpreter α} {A : List α}
    (h : ∃ p : List Bool, A ∈ D.decode p) :
    ∃ p : List Bool, p.length = decisionInfo D A ∧ A ∈ D.decode p := by
  classical
  have hspec := Nat.find_spec (p := fun n ↦ ∃ p : List Bool, p.length = n ∧ A ∈ D.decode p)
    (let ⟨p, hp⟩ := h; ⟨p.length, p, rfl, hp⟩)
  simpa [decisionInfo_def, h] using hspec

lemma decisionInfo_le {α : Type*} {D : PatternInterpreter α} {A : List α} {p : List Bool}
    (hp : A ∈ D.decode p) : decisionInfo D A ≤ p.length := by
  classical
  have hex : ∃ q : List Bool, A ∈ D.decode q := ⟨p, hp⟩
  have hmin := Nat.find_min' (p := fun n ↦ ∃ q : List Bool, q.length = n ∧ A ∈ D.decode q)
    (let ⟨q, hq⟩ := hex; ⟨q.length, q, rfl, hq⟩) ⟨p, rfl, hp⟩
  simpa [decisionInfo_def, hex] using hmin

lemma decisionInfo_le_iff {α : Type*} {D : PatternInterpreter α} {A : List α}
    (h : ∃ p : List Bool, A ∈ D.decode p) {n : ℕ} :
    decisionInfo D A ≤ n ↔ ∃ p : List Bool, p.length ≤ n ∧ A ∈ D.decode p := by
  refine ⟨fun hle ↦ ?_, fun ⟨p, hp, hmem⟩ ↦ (decisionInfo_le hmem).trans hp⟩
  obtain ⟨p, hlen, hmem⟩ := exists_prog_decisionInfo h
  exact ⟨p, hlen.le.trans hle, hmem⟩

/-- Every universal pattern interpreter over `α` reproduces every finite pattern `A : List α`. -/
theorem IsUniversalInterpreter.exists_prog {α : Type*} [Fintype α]
    {D : PatternInterpreter α} (hD : IsUniversalInterpreter α D) (A : List α) :
    ∃ p : List Bool, A ∈ D.decode p := by
  let DA : PatternInterpreter α := ⟨fun p ↦ Part.ofOption (if p = [] then some A else none)⟩
  have hDA_comp : IsComputableInterpreter α DA := by
    have hprim : Primrec (fun p : List Bool ↦
        if p = [] then some (encodePattern α A) else none) :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
        (Primrec.const (some (encodePattern α A))) (Primrec.const none)
    exact (isComputableInterpreter_iff α).mpr
      (hprim.to_comp.ofOption.of_eq fun p ↦ by by_cases hp : p = [] <;> simp [DA, hp])
  have hDA_pf : IsPrefixFreeInterpreter DA := by
    refine isPrefixFreeInterpreter_iff.mpr ((isPrefixFree_singleton []).anti fun p hp ↦ ?_)
    simp only [DA, Set.mem_ofPred_eq, Part.ofOption_dom] at hp
    split_ifs at hp with hnil
    · exact Set.mem_singleton_iff.mpr hnil
    · simp at hp
  obtain ⟨π, hπ⟩ := hD.2.2 DA hDA_comp hDA_pf
  exact ⟨π ++ [], by rw [hπ []]; simp [DA]⟩

/-- Invariance theorem for universal pattern interpreters: `D` simulates any computable
prefix-free interpreter `D'` up to a uniform additive constant. -/
theorem IsUniversalInterpreter.decisionInfo_le_of_isPrefixFree {α : Type*} [Fintype α]
    {D : PatternInterpreter α} (hD : IsUniversalInterpreter α D)
    {D' : PatternInterpreter α} (hcomp : IsComputableInterpreter α D')
    (hpf : IsPrefixFreeInterpreter D') :
    ∃ c : ℕ, ∀ (p : List Bool) (A : List α), A ∈ D'.decode p →
      decisionInfo D A ≤ p.length + c := by
  obtain ⟨π, hπ⟩ := hD.2.2 D' hcomp hpf
  refine ⟨π.length, fun p A hA ↦ ?_⟩
  rw [← hπ p] at hA
  have hle := decisionInfo_le hA
  rw [List.length_append] at hle; omega

/-- On `univPatternInterpreter α`, `decisionInfo` agrees identically with
`prefixPatternComplexity α`. -/
theorem decisionInfo_univPatternInterpreter (α : Type*) [Fintype α] (A : List α) :
    decisionInfo (univPatternInterpreter α) A = prefixPatternComplexity α A := by
  have hex := (isUniversalInterpreter_univPatternInterpreter α).exists_prog A
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hlen, hp⟩ := exists_prog_prefixComplexity (encodePattern α A)
    exact (decisionInfo_le ((mem_univPatternInterpreter_iff α).mpr hp)).trans hlen.le
  · obtain ⟨p, hlen, hp⟩ := exists_prog_decisionInfo hex
    exact (prefixComplexity_le ((mem_univPatternInterpreter_iff α).mp hp)).trans hlen.le

/-- Normalized Kolmogorov information $I_K(A) = K(A) - K_{\min}(A) + I_{\min}(A)$ relative to
a reference symbol `a₀ : α` (Definition 4, Eq. 7). -/
noncomputable def normalizedKolmogorovInfo (α : Type*) [Fintype α] (a₀ : α) (A : List α) : ℝ :=
  (prefixPatternComplexity α A : ℝ) -
    (prefixPatternComplexity α (List.replicate A.length a₀) : ℝ) +
    Real.logb 2 (A.length + 1 : ℝ)

lemma normalizedKolmogorovInfo_def (α : Type*) [Fintype α] (a₀ : α) (A : List α) :
    normalizedKolmogorovInfo α a₀ A =
      (prefixPatternComplexity α A : ℝ) -
        (prefixPatternComplexity α (List.replicate A.length a₀) : ℝ) +
        Real.logb 2 (A.length + 1 : ℝ) := rfl

@[simp] theorem normalizedKolmogorovInfo_replicate (α : Type*) [Fintype α] (a₀ : α) (n : ℕ) :
    normalizedKolmogorovInfo α a₀ (List.replicate n a₀) = Real.logb 2 (n + 1 : ℝ) := by
  simp [normalizedKolmogorovInfo_def]

@[simp] theorem normalizedKolmogorovInfo_nil (α : Type*) [Fintype α] (a₀ : α) :
    normalizedKolmogorovInfo α a₀ [] = 0 := by
  simpa using normalizedKolmogorovInfo_replicate α a₀ 0

end DecisionInterpretersAndKolmogorov

end Papers.arxiv_2501_10824

end
