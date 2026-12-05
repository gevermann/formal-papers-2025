module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import Papers.arxiv_2503_09983.ScalarNP

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.BinaryPolyTime

/-!
# NP-Completeness of Scalar Additive Knapsack and Subset-Sum Problems

This module formalizes the polynomial-time reductions and $\mathrm{NP}$-completeness results for
the scalar additive subset-sum and knapsack problems over $(\mathbb{N}, +)$ from Section 3 of
Buchinskiy, Kotov, and Treier, *On tropical knapsack-type problems* (`arXiv:2503.09983`), under
standard Lean axioms.

## Main declarations

- **Additive reductions and $\mathrm{NP}$-completeness**:
  `posPartitionToSSP`, `polyTimeManyOneReducible_posPartition_natAddSSP`,
  `polyTimeManyOneReducible_posPartition_natAddSemigroupSSP`, `natAddSSP_isNPHard`,
  `natAddSSP_isNPComplete`, `natAddSemigroupSSP_isNPHard`, `natAddSemigroupSSP_isNPComplete`,
  `natAddSSPToKP`, `polyTimeManyOneReducible_natAddSSP_natAddKP`,
  `polyTimeManyOneReducible_natAddSSP_natAddSemigroupKP`, `natAddKP_isNPHard`,
  `natAddKP_isNPComplete`, `natAddSemigroupKP_isNPHard`, and `natAddSemigroupKP_isNPComplete`.

## Source correspondence

- Section 3 (`\label{Lemma21}`–`\label{Lemma22}`, lines 425–536).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pbinAdd {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd
private lemma pbinMul {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul
private lemma pbinDiv {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binDiv
private lemma pbinMod {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binMod
private lemma pbinEq {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binEq
private lemma ofEncodeEq {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g) (heq : ∀ x, g x = eb (f x)) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun x ↦ by simpa [heq x] using M.outputsFun x }⟩
end LocalCombinators

/-! ### Section 1: Binary List Combinators and Scalar Retractions -/

private lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
  induction bs with | nil => rfl | cons _ _ ih => simp; omega

private lemma binList_pair_len_even (ds : List ℕ) : 2 ∣ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, flatMap_pair_length]
    simp only [List.length_cons, List.length_nil]; omega

private lemma encodeBinaryNatList_getD_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    let m := (encodeBinaryNat d).length
    (p < m → (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * m) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * m + 1) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (m + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (m + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 1).2
  have hp0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hp1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0, by simpa using h1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hp0,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hp1⟩

private lemma computableInPolyTime_binListLength :
    ComputableInPolyTime encodeBinaryNatList unaryUnit (fun ds ↦ ds.length) := by
  let enc := encodeBinaryNatList
  have hL0 : ComputableInPolyTime enc (id : List Bool → List Bool) enc :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hB0 : ComputableInPolyTime enc unaryUnit (fun ds ↦ (enc ds).length / 2) :=
    pdiv (computableInPolyTime_length enc) (pconst 2)
  have hcnt : ∀ ds, ((List.range ((enc ds).length / 2)).filter fun p ↦
      !((enc ds).getD (2 * p) false)).length = ds.length := by
    intro ds; induction ds with
    | nil => simp [enc]
    | cons d ds ih =>
      let m := (encodeBinaryNat d).length
      have hlen_tail : (enc (d :: ds)).length / 2 = m + 1 + (enc ds).length / 2 := by
        rw [show enc (d :: ds) = encodeBinaryNatList (d :: ds) from rfl,
          encodeBinaryNatList_cons, List.length_append, List.length_append, flatMap_pair_length]
        simp only [List.length_cons, List.length_nil]
        obtain ⟨t, ht⟩ := binList_pair_len_even ds
        rw [show enc ds = encodeBinaryNatList ds from rfl, ht]
        omega
      have hrange_add : ∀ a b : ℕ,
          List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
        intro a b; induction b with | zero => simp | succ b ihb =>
          rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ihb, List.range_succ,
            List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      let f (p : ℕ) := !((enc (d :: ds)).getD (2 * p) false)
      have h1 : ((List.range m).filter f).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp; dsimp only [f]
        have hg := ((encodeBinaryNatList_getD_cons d ds p).1 (List.mem_range.mp hp)).1
        change !(encodeBinaryNatList (d :: ds)).getD (2 * p) false = true → False
        rw [hg]; decide
      have h2 : ([m].filter f).length = 1 := by
        have hg := (encodeBinaryNatList_getD_cons d ds 0).2.1
        rw [List.filter_cons, List.filter_nil]
        have htrue : f m = true := by
          change !((encodeBinaryNatList (d :: ds)).getD (2 * m) false) = true
          rw [hg]; rfl
        simp [htrue]
      have h3 : (((List.range ((enc ds).length / 2)).map (m + 1 + ·)).filter f).length =
          ds.length := by
        rw [List.filter_map, List.length_map, ← ih]; congr 1
        exact List.filter_congr fun q _ ↦ by
          dsimp only [Function.comp_def, f]; rw [(encodeBinaryNatList_getD_cons d ds q).2.2.2.1]
      rw [hlen_tail, hrange_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append, h1, h2, h3]
      simp only [List.length_cons]; omega
  refine (hB0.count_lt (pgetD (pfst.comp hL0) (pmul (pconst 2) psnd)).not).of_eq fun ds ↦ ?_
  exact hcnt ds

private def nthBinSegBits : List Bool → ℕ → List Bool
  | true :: b :: rest, 0 => b :: nthBinSegBits rest 0
  | false :: _ :: _, 0 => []
  | false :: _ :: rest, r + 1 => nthBinSegBits rest r
  | true :: _ :: rest, r + 1 => nthBinSegBits rest (r + 1)
  | _, _ => []

private lemma nthBinSegBits_encodeBinaryNatList (ds : List ℕ) (r : ℕ) :
    nthBinSegBits (encodeBinaryNatList ds) r = encodeBinaryNat (ds.getD r 0) := by
  have hhead : ∀ (bs rest : List Bool),
      nthBinSegBits (bs.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ rest) 0 = bs ∧
      ∀ r', nthBinSegBits (bs.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ rest) (r' + 1) =
        nthBinSegBits rest r' := by
    intro bs rest; induction bs with
    | nil => simp [nthBinSegBits]
    | cons b bs ih =>
      exact ⟨by simpa [nthBinSegBits, List.append_assoc] using ih.1,
        fun r' ↦ by simpa [nthBinSegBits, List.append_assoc] using ih.2 r'⟩
  induction ds generalizing r with
  | nil => cases r <;> simp [nthBinSegBits]
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons]
    cases r with
    | zero => simpa using (hhead (encodeBinaryNat d) (encodeBinaryNatList ds)).1
    | succ r' =>
      rw [(hhead (encodeBinaryNat d) (encodeBinaryNatList ds)).2 r', ih r']; simp

private def binSegIdx (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private def extractBinSegBits (L : List Bool) (r : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if decide (binSegIdx L p = r) && L.getD (2 * p) false then [L.getD (2 * p + 1) false] else []

private lemma extractBinSegBits_eq_nthBinSegBits (L : List Bool) (r : ℕ) :
    extractBinSegBits L r = nthBinSegBits L r := by
  suffices h : ∀ n (L : List Bool), L.length = n → ∀ r, extractBinSegBits L r = nthBinSegBits L r
    from h L.length L rfl r
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro L hLn r
  rcases L with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
  · simp [extractBinSegBits, nthBinSegBits]
  · simp [extractBinSegBits, nthBinSegBits]
  · have hlen : (b₁ :: b₂ :: rest).length / 2 = 1 + rest.length / 2 := by simp; omega
    have hidx : ∀ p, binSegIdx (b₁ :: b₂ :: rest) (p + 1) =
        (if !b₁ then 1 else 0) + binSegIdx rest p := by
      intro p; rw [binSegIdx, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have hfn : ((fun q ↦ !((b₁ :: b₂ :: rest).getD (2 * q) false)) ∘ Nat.succ) =
          fun q ↦ !(rest.getD (2 * q) false) := funext fun q ↦ by
        simp [show 2 * (q + 1) = 2 * q + 2 by omega]
      rw [hfn]; cases b₁ <;> simp [binSegIdx, Nat.add_comm]
    have h0 : binSegIdx (b₁ :: b₂ :: rest) 0 = 0 := rfl
    rw [extractBinSegBits, hlen, show 1 + rest.length / 2 = (rest.length / 2) + 1 by omega,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have hrec := ih rest.length (by rw [← hLn]; simp) rest rfl
    cases b₁ with
    | true =>
      cases r with
      | zero =>
        simp only [h0, decide_true, List.getD_cons_succ, nthBinSegBits, ← hrec 0, extractBinSegBits]
        have hrhs : (if (decide (binSegIdx (true :: b₂ :: rest) 0 = 0) &&
              (true :: b₂ :: rest).getD (2 * 0) false) = true
            then [(true :: b₂ :: rest).getD (2 * 0 + 1) false] else []) = [b₂] := rfl
        change (if (decide (binSegIdx (true :: b₂ :: rest) 0 = 0) &&
              (true :: b₂ :: rest).getD (2 * 0) false) = true
            then [(true :: b₂ :: rest).getD (2 * 0 + 1) false] else []) ++ _ = _
        rw [hrhs, List.singleton_append]
        congr 1; refine List.flatMap_congr fun p _ ↦ ?_
        have heq : decide (binSegIdx (true :: b₂ :: rest) (p + 1) = 0) =
            decide (binSegIdx rest p = 0) := by rw [hidx p]; simp
        have h1 : (true :: b₂ :: rest).getD (2 * (p + 1)) false = rest.getD (2 * p) false := by
          simp [show 2 * (p + 1) = 2 * p + 2 by omega]
        have h2 : (true :: b₂ :: rest).getD (2 * (p + 1) + 1) false =
            rest.getD (2 * p + 1) false := by
          simp [show 2 * (p + 1) + 1 = 2 * p + 3 by omega]
        change (if (decide (binSegIdx (true :: b₂ :: rest) (p + 1) = 0) &&
              (true :: b₂ :: rest).getD (2 * (p + 1)) false) = true
            then [(true :: b₂ :: rest).getD (2 * (p + 1) + 1) false] else []) = _
        rw [heq, h1, h2]
      | succ r' =>
        simp only [h0, Nat.zero_ne_add_one, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, List.nil_append, nthBinSegBits, ← hrec (r' + 1), extractBinSegBits]
        refine List.flatMap_congr fun p _ ↦ ?_
        have heq : decide (binSegIdx (true :: b₂ :: rest) (p + 1) = r' + 1) =
            decide (binSegIdx rest p = r' + 1) := by rw [hidx p]; simp
        have h1 : (true :: b₂ :: rest).getD (2 * (p + 1)) false = rest.getD (2 * p) false := by
          simp [show 2 * (p + 1) = 2 * p + 2 by omega]
        have h2 : (true :: b₂ :: rest).getD (2 * (p + 1) + 1) false =
            rest.getD (2 * p + 1) false := by
          simp [show 2 * (p + 1) + 1 = 2 * p + 3 by omega]
        change (if (decide (binSegIdx (true :: b₂ :: rest) (p + 1) = r' + 1) &&
              (true :: b₂ :: rest).getD (2 * (p + 1)) false) = true
            then [(true :: b₂ :: rest).getD (2 * (p + 1) + 1) false] else []) = _
        rw [heq, h1, h2]
    | false =>
      cases r with
      | zero =>
        simp only [nthBinSegBits]
        change (if (decide (binSegIdx (false :: b₂ :: rest) 0 = 0) &&
              (false :: b₂ :: rest).getD (2 * 0) false) = true
            then [(false :: b₂ :: rest).getD (2 * 0 + 1) false] else []) ++ _ = _
        have hhead0 : (if (decide (binSegIdx (false :: b₂ :: rest) 0 = 0) &&
              (false :: b₂ :: rest).getD (2 * 0) false) = true
            then [(false :: b₂ :: rest).getD (2 * 0 + 1) false] else []) = [] := rfl
        rw [hhead0, List.nil_append, List.flatMap_eq_nil_iff]; intro p _; simp [hidx p]
      | succ r' =>
        rw [nthBinSegBits, ← hrec r', extractBinSegBits]
        refine List.flatMap_congr fun p _ ↦ ?_
        have hdeq : decide (binSegIdx (false :: b₂ :: rest) (p + 1) = r' + 1) =
            decide (binSegIdx rest p = r') := by
          rw [hidx p]; simp only [Bool.not_false, ↓reduceIte, decide_eq_decide]; omega
        have h1 : (false :: b₂ :: rest).getD (2 * (p + 1)) false = rest.getD (2 * p) false := by
          simp [show 2 * (p + 1) = 2 * p + 2 by omega]
        have h2 : (false :: b₂ :: rest).getD (2 * (p + 1) + 1) false =
            rest.getD (2 * p + 1) false := by
          simp [show 2 * (p + 1) + 1 = 2 * p + 3 by omega]
        change (if (decide (binSegIdx (false :: b₂ :: rest) (p + 1) = r' + 1) &&
              (false :: b₂ :: rest).getD (2 * (p + 1)) false) = true
            then [(false :: b₂ :: rest).getD (2 * (p + 1) + 1) false] else []) = _
        rw [hdeq, h1, h2]

private lemma computableInPolyTime_binListGetD :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun p ↦ p.1.getD p.2 0) := by
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  let encP := encodeProdList enc unaryUnit
  have hL : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ encodeBinaryNatList p.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hB : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (encodeBinaryNatList p.1).length / 2) :=
    pdiv (hL.comp (computableInPolyTime_length id)) (pconst 2)
  have hLP : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNatList q.1.1) := pfst.comp hL
  have hIdx : ComputableInPolyTime encP unaryUnit
      (fun q ↦ binSegIdx (encodeBinaryNatList q.1.1) q.2) :=
    psnd.count_lt (pgetD (pfst.comp hLP) (pmul (pconst 2) psnd)).not
  have hcond := (peq hIdx (pfst.comp psnd)).and (pgetD hLP (pmul (pconst 2) psnd))
  have hbit := ((pgetD hLP (padd (pmul (pconst 2) psnd) (pconst 1))).prodMk (pconst [])).comp
    computableInPolyTime_list_cons
  have hraw := hB.build_flatMap_bool (ComputableInPolyTime.ite hcond hbit (pconst []))
  refine ofEncodeEq (hraw.comp computableInPolyTime_binNormalize) fun ⟨ds, r⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  have hflat : ((List.range ((encodeBinaryNatList ds).length / 2)).flatMap fun p ↦
      if (decide (binSegIdx (encodeBinaryNatList ds) p = r) &&
          (encodeBinaryNatList ds).getD (2 * p) false) = true
      then [(encodeBinaryNatList ds).getD (2 * p + 1) false] else []) =
      extractBinSegBits (encodeBinaryNatList ds) r := rfl
  rw [hflat, extractBinSegBits_eq_nthBinSegBits, nthBinSegBits_encodeBinaryNatList,
    decodeBits_encodeBinaryNat]

private lemma computableInPolyTime_mkBinList {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {w : α × ℕ → ℕ} (hn : ComputableInPolyTime ea unaryUnit n)
    (hw : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat w) :
    ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (List.range (n x)).map fun i ↦ w (x, i)) := by
  have hraw : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ encodeBinaryNat (w p)) :=
    hw.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hpair := ((pconst true).prodMk (((pgetD (pfst.comp hraw) psnd).prodMk (pconst [])).comp
    computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  have hbits := papp ((hraw.comp (computableInPolyTime_length id)).build_flatMap_bool hpair)
    (pconst [false, false])
  have heq : ∀ x, encodeBinaryNatList ((List.range (n x)).map fun i ↦ w (x, i)) =
      (List.range (n x)).flatMap fun i ↦
        ((List.range (encodeBinaryNat (w (x, i))).length).flatMap fun j ↦
          [true, (encodeBinaryNat (w (x, i))).getD j false]) ++ [false, false] := by
    intro x; rw [encodeBinaryNatList_def, List.flatMap_map]
    refine List.flatMap_congr fun i _ ↦ ?_
    congr 1
    have hrange : encodeBinaryNat (w (x, i)) = (List.range (encodeBinaryNat (w (x, i))).length).map
        fun j ↦ (encodeBinaryNat (w (x, i))).getD j false :=
      List.ext_getElem (by simp) fun j h1 _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    conv_lhs => rw [hrange, List.flatMap_map]
  exact ofEncodeEq (hn.build_flatMap_bool hbits) fun x ↦ (heq x).symm

/-- Polynomial-time retraction from `encodeBinaryNatList` onto `encodeBinNatInst`. -/
private lemma computableInPolyTime_retract_binNatInst_binList :
    ComputableInPolyTime encodeBinNatInst encodeBinaryNatList
      (fun I : TropInst ℕ ↦ I.weights ++ [I.target]) :=
  (computableInPolyTime_mkBinList
    (padd computableInPolyTime_weightsLength_binNatInst (pconst 1))
    (ComputableInPolyTime.ite
      (plt psnd (pfst.comp computableInPolyTime_weightsLength_binNatInst))
      computableInPolyTime_weightGetD_binNatInst
      (pfst.comp computableInPolyTime_target_binNatInst))).of_eq fun I ↦
    List.ext_getElem (by simp) fun i h1 _ ↦ by
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hi : i < I.weights.length
      · have he : (I.weights ++ [I.target])[i]'(by simp; omega) = I.weights[i]'hi :=
          List.getElem_append_left hi
        have hcond : decide (i < I.weights.length) = true := decide_eq_true hi
        change (if decide (i < I.weights.length) = true then I.weights.getD i 0 else I.target) =
          (I.weights ++ [I.target])[i]'(by simp; omega)
        rw [he, hcond, ite_eq_left rfl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rfl
      · obtain rfl : i = I.weights.length := by omega
        have he : (I.weights ++ [I.target])[I.weights.length]'(by simp) = I.target := by simp
        have hcond : decide (I.weights.length < I.weights.length) = false :=
          decide_eq_false (Nat.lt_irrefl _)
        change (if decide (I.weights.length < I.weights.length) = true
            then I.weights.getD I.weights.length 0 else I.target) =
          (I.weights ++ [I.target])[I.weights.length]'(by simp)
        rw [he, hcond]; rfl

/-- Polynomial-time embedding from `encodeBinaryNatList` into `encodeBinNatInst`. -/
private lemma computableInPolyTime_embed_binList_binNatInst :
    ComputableInPolyTime encodeBinaryNatList encodeBinNatInst
      (fun ds : List ℕ ↦
        ⟨ds.take (ds.length - 1), ds.getD (ds.length - 1) 0⟩) :=
  (computableInPolyTime_mkBinNatInst
    (psub computableInPolyTime_binListLength (pconst 1))
    computableInPolyTime_binListGetD
    (((computableInPolyTime_id encodeBinaryNatList).prodMk
      (psub computableInPolyTime_binListLength (pconst 1))).comp
        computableInPolyTime_binListGetD)).of_eq fun ds ↦ by
    exact TropInst.ext
      (by
        refine List.ext_getElem
          (by simp only [List.length_map, List.length_range, List.length_take]; omega)
          fun i h1 h2 ↦ ?_
        simp only [List.length_map, List.length_range] at h1
        have hlt : i < ds.length := by omega
        rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some])
      rfl

private lemma retract_embed_binNatInst_binList (I : TropInst ℕ) :
    (fun ds : List ℕ ↦ ⟨ds.take (ds.length - 1), ds.getD (ds.length - 1) 0⟩)
      (I.weights ++ [I.target]) = I := by
  ext
  · simp
  · simp [List.getD_eq_getElem?_getD]

/-! ### Section 2: Additive Scalar Reductions and $\mathrm{NP}$-Completeness -/

/-- Canonical Karp reduction from `posPartitionLanguage` to `natAddSSP` and `natAddSemigroupSSP`:
maps a list `ds` satisfying `2 ≤ ds.length`, `∀ d ∈ ds, 1 ≤ d`, and `2 ∣ ds.sum` to
`⟨ds, ds.sum / 2⟩`, and rejects invalid inputs to the fixed no-instance `⟨[2], 1⟩`. -/
def posPartitionToSSP (ds : List ℕ) : TropInst ℕ :=
  if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then ⟨ds, ds.sum / 2⟩
  else ⟨[2], 1⟩

lemma posPartitionToSSP_def (ds : List ℕ) :
    posPartitionToSSP ds =
      if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then ⟨ds, ds.sum / 2⟩
      else ⟨[2], 1⟩ := rfl

private lemma list_sum_step {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {n : α → ℕ}
    {w : α × ℕ → ℕ} (hn : ComputableInPolyTime ea unaryUnit n)
    (hw : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat w)
    (hbnd : ∀ x k, k ≤ n x →
      ((List.range k).map (fun i ↦ w (x, i))).sum <
        2 ^ (Polynomial.X + Polynomial.C 1).eval (ea x).length) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ ((List.range (n x)).map (fun i ↦ w (x, i))).sum) := by
  let step : (α × ℕ) × ℕ → ℕ := fun q ↦ q.2 + w q.1
  have hinv : ∀ x k, iterNat step (fun _ ↦ 0) x k =
      ((List.range k).map fun i ↦ w (x, i)).sum := by
    intro x k; induction k with
    | zero => rw [iterNat_zero]; rfl
    | succ k ih =>
      rw [iterNat_succ, ih, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) encodeBinaryNat)
      encodeBinaryNat step := pbinAdd psnd (pfst.comp hw)
  exact (computableInPolyTime_iterNat hn (pconst 0) hstep (Polynomial.X + Polynomial.C 1)
    fun x k hk ↦ by rw [hinv x k]; exact hbnd x k hk).of_eq fun x ↦ hinv x (n x)

private lemma maskedSum_eq_zipWith_bool (ds : List ℕ) (mask : List Bool)
    (hm : mask.length = ds.length) (sd : Bool) :
    maskedSum ds mask sd =
      (List.zipWith (fun w x ↦ x * w) ds (mask.map fun b ↦ if b = sd then 1 else 0)).sum := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at hm
    | cons b bs =>
      rw [maskedSum_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
        ih bs (by simpa using hm)]
      cases b <;> cases sd <;> simp

private lemma posPartitionToSSP_spec (ds : List ℕ) :
    (posPartitionToSSP ds ∈ natAddSSP ↔ ds ∈ posPartitionLanguage) ∧
      (posPartitionToSSP ds ∈ natAddSemigroupSSP ↔ ds ∈ posPartitionLanguage) := by
  have hmem_sem : ∀ I : TropInst ℕ, 1 ≤ I.target →
      (I ∈ natAddSemigroupSSP ↔ I ∈ natAddSSP) := fun I ht ↦
    mem_natAddSemigroupSSP_iff_natAddSSP_of_pos ht
  by_cases h : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0
  · have hsum_pos : 2 ≤ ds.sum := by
      cases ds with
      | nil => simp at h
      | cons d₁ ds₁ =>
        cases ds₁ with
        | nil => simp at h
        | cons d₂ _ =>
          have h1 := h.2.1 d₁ List.mem_cons_self
          have h2 := h.2.1 d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp; omega
    have hSSP : posPartitionToSSP ds = ⟨ds, ds.sum / 2⟩ := ite_eq_left h
    suffices hiff : ⟨ds, ds.sum / 2⟩ ∈ natAddSSP ↔ ds ∈ posPartitionLanguage by
      rw [hSSP] at *; exact ⟨hiff, (hmem_sem _ (by dsimp; omega)).trans hiff⟩
    rw [mem_natAddSSP_iff, mem_posPartitionLanguage_iff, mem_partitionLanguage_iff]
    refine ⟨fun ⟨exps, hlen, h01, hsum⟩ ↦ ⟨h.1, h.2.1, exps.map (· == 1), by simp [hlen], ?_⟩,
      fun ⟨_, _, mask, hm, hmeq⟩ ↦ ⟨mask.map fun b ↦ if b then 1 else 0, by simp [hm], ?_, ?_⟩⟩
    · have h01_eq : (exps.map fun x ↦ if (x == 1) = true then 1 else 0) = exps :=
        List.ext_getElem (by simp) fun i h1 _ ↦ by
          have hi : i < exps.length := by simpa using h1
          have hx := h01 exps[i] (List.getElem_mem hi)
          rcases (by omega : exps[i] = 0 ∨ exps[i] = 1) with hz | ho
          · simp [hz]
          · simp [ho]
      have hmT : maskedSum ds (exps.map (· == 1)) true = ds.sum / 2 := by
        rw [maskedSum_eq_zipWith_bool _ _ (by simp [hlen]) true]
        have hcomp : List.map (fun b ↦ if b = true then 1 else 0) (List.map (· == 1) exps) =
            exps := by
          rw [List.map_map]; exact h01_eq
        rw [hcomp, hsum]
      have htot := maskedSum_true_add_false ds (exps.map (· == 1)) (by simp [hlen])
      omega
    · intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨b, _, rfl⟩; cases b <;> decide
    · have htot := maskedSum_true_add_false ds mask hm
      have hmT : maskedSum ds mask true = ds.sum / 2 := by omega
      simpa [maskedSum_eq_zipWith_bool _ _ hm true] using hmT
  · have hSSP : posPartitionToSSP ds = ⟨[2], 1⟩ := ite_eq_right h
    have hno : ⟨[2], 1⟩ ∉ natAddSSP := by
      rw [mem_natAddSSP_iff]; rintro ⟨exps, hlen, h01, hsum⟩
      cases exps with
      | nil => simp at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp at hlen
        | nil =>
          have hx := h01 x List.mem_cons_self
          rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp at hsum
    have hnoP : ds ∉ posPartitionLanguage := by
      intro hp
      rw [mem_posPartitionLanguage_iff, mem_partitionLanguage_iff] at hp
      apply h; refine ⟨hp.1, hp.2.1, ?_⟩
      rcases hp.2.2 with ⟨mask, hm, hmeq⟩
      have htot := maskedSum_true_add_false ds mask hm; omega
    rw [hSSP]; refine ⟨⟨fun h1 ↦ absurd h1 hno, fun h2 ↦ absurd h2 hnoP⟩,
      ⟨fun h1 ↦ absurd ((hmem_sem _ le_rfl).mp h1) hno, fun h2 ↦ absurd h2 hnoP⟩⟩

private lemma computableInPolyTime_posPartitionToSSP :
    ComputableInPolyTime encodeBinaryNatList encodeBinNatInst posPartitionToSSP := by
  let enc := encodeBinaryNatList
  have hlen : ComputableInPolyTime enc unaryUnit (fun ds ↦ ds.length) :=
    computableInPolyTime_binListLength
  have hposAll : ComputableInPolyTime enc encodeBool (fun ds ↦ decide (∀ d ∈ ds, 1 ≤ d)) := by
    have hitem : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
        (fun p : List ℕ × ℕ ↦ decide (1 ≤ p.1.getD p.2 0)) :=
      (pconst 1).prodMk computableInPolyTime_binListGetD |>.comp computableInPolyTime_binLe
    refine (hlen.forall_lt hitem).of_eq fun ds ↦ Bool.eq_iff_iff.mpr ?_
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨fun hi d hd ↦ by
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hd
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using hi i hi',
      fun hd i hi ↦ by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
          hd ds[i] (List.getElem_mem hi)⟩
  have hsum : ComputableInPolyTime enc encodeBinaryNat (fun ds ↦ ds.sum) := by
    have htake : ∀ ds : List ℕ, ∀ k, ((List.range k).map fun i ↦ ds.getD i 0).sum ≤ ds.sum := by
      intro ds k
      have hsub : ∀ (l : List ℕ) (i : ℕ), ((List.range i).map fun j ↦ l.getD j 0).sum ≤ l.sum := by
        intro l; induction l with
        | nil => intro i; simp
        | cons x xs ih =>
          intro i; cases i with
          | zero => simp
          | succ i' =>
            rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
              List.sum_cons]
            exact Nat.add_le_add_left (by simpa [Function.comp_def] using ih i') x
      exact hsub ds k
    have hds_lt : ∀ ds : List ℕ, ds.sum < 2 ^ (enc ds).length := by
      intro ds; induction ds with
      | nil => simp [enc]
      | cons d ds ih =>
        rw [show enc (d :: ds) = encodeBinaryNatList (d :: ds) from rfl,
          encodeBinaryNatList_cons, List.length_append, List.length_append, flatMap_pair_length]
        have hd := lt_two_pow_length_encodeBinaryNat d
        have hpow1 : 2 ^ (encodeBinaryNat d).length ≤ 2 ^ (2 * (encodeBinaryNat d).length) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : d + 1 ≤ 2 ^ (2 * (encodeBinaryNat d).length) := by omega
        have h2 : ds.sum + 1 ≤ 2 ^ (enc ds).length := ih
        have hmul := Nat.mul_le_mul h1 h2
        have h4 : (2 : ℕ) ^ (2 * (encodeBinaryNat d).length + [false, false].length +
            (enc ds).length) =
            2 ^ (2 * (encodeBinaryNat d).length) * (4 * 2 ^ (enc ds).length) := by
          rw [pow_add, pow_add]; simp [pow_mul]; ring
        have hexp : 1 ≤ 2 ^ (2 * (encodeBinaryNat d).length) := Nat.one_le_pow _ _ (by decide)
        have hpos2 : 1 ≤ 2 ^ (enc ds).length := Nat.one_le_pow _ _ (by decide)
        simp only [List.sum_cons]
        nlinarith
    have hbnd : ∀ ds : List ℕ, ∀ k, k ≤ ds.length →
        ((List.range k).map fun i ↦ ds.getD i 0).sum <
          2 ^ (Polynomial.X + Polynomial.C 1).eval (enc ds).length := fun ds k _ ↦ by
      have hpow : 2 ^ (enc ds).length ≤ 2 ^ ((enc ds).length + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact (htake ds k).trans_lt ((hds_lt ds).trans_le hpow)
    refine (list_sum_step hlen computableInPolyTime_binListGetD hbnd).of_eq fun ds ↦ ?_
    have hmap : (List.range ds.length).map (fun i ↦ ds.getD i 0) = ds :=
      List.ext_getElem (by simp) fun i h1 _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
    rw [hmap]
  have hvalid : ComputableInPolyTime enc encodeBool
      (fun ds ↦ decide (2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0)) :=
    ((((pconst 2).prodMk hlen).comp computableInPolyTime_le_unary).and hposAll).and
      (pbinEq (pbinMod hsum (pconst 2)) (pconst 0)) |>.of_eq fun ds ↦ by
      by_cases h1 : 2 ≤ ds.length <;> by_cases h2 : ∀ d ∈ ds, 1 ≤ d <;>
        by_cases h3 : ds.sum % 2 = 0 <;> simp [h1, h2, h3]
  have hmain : ComputableInPolyTime enc encodeBinNatInst (fun ds ↦ ⟨ds, ds.sum / 2⟩) :=
    (computableInPolyTime_mkBinNatInst hlen computableInPolyTime_binListGetD
      (pbinDiv hsum (pconst 2))).of_eq fun ds ↦ by
      exact TropInst.ext
        (by
          refine List.ext_getElem (by simp only [List.length_map, List.length_range])
            fun i h1 h2 ↦ ?_
          rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h2, Option.getD_some])
        rfl
  exact (ComputableInPolyTime.ite hvalid hmain (pconst ⟨[2], 1⟩)).of_eq fun ds ↦ by
    dsimp only [posPartitionToSSP]
    by_cases h : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right h, ite_eq_right (by rw [decide_eq_false h]; decide)]

/-- Polynomial-time many-one reduction from `posPartitionLanguage` to `natAddSSP`. -/
theorem polyTimeManyOneReducible_posPartition_natAddSSP :
    PolyTimeManyOneReducible encodeBinaryNatList encodeBinNatInst
      posPartitionLanguage natAddSSP :=
  polyTimeManyOneReducible_iff.mpr ⟨posPartitionToSSP, computableInPolyTime_posPartitionToSSP,
    fun ds ↦ (posPartitionToSSP_spec ds).1.symm⟩

/-- Polynomial-time many-one reduction from `posPartitionLanguage` to `natAddSemigroupSSP`. -/
theorem polyTimeManyOneReducible_posPartition_natAddSemigroupSSP :
    PolyTimeManyOneReducible encodeBinaryNatList encodeBinNatInst
      posPartitionLanguage natAddSemigroupSSP :=
  polyTimeManyOneReducible_iff.mpr ⟨posPartitionToSSP, computableInPolyTime_posPartitionToSSP,
    fun ds ↦ (posPartitionToSSP_spec ds).2.symm⟩

/-- `natAddSSP` is unconditionally $\mathrm{NP}$-hard under `encodeBinNatInst`. -/
theorem natAddSSP_isNPHard : IsNPHard encodeBinNatInst natAddSSP :=
  posPartitionLanguage_isNPHard.of_retract_manyOneReducible
    polyTimeManyOneReducible_posPartition_natAddSSP
    (fun I ↦ I.weights ++ [I.target])
    (fun ds ↦ ⟨ds.take (ds.length - 1), ds.getD (ds.length - 1) 0⟩)
    computableInPolyTime_retract_binNatInst_binList
    computableInPolyTime_embed_binList_binNatInst
    retract_embed_binNatInst_binList

/-- `natAddSSP` is unconditionally $\mathrm{NP}$-complete under `encodeBinNatInst`. -/
theorem natAddSSP_isNPComplete : IsNPComplete encodeBinNatInst natAddSSP :=
  isNPComplete_iff.mpr ⟨natAddSSP_inNP, natAddSSP_isNPHard⟩

/-- `natAddSemigroupSSP` is unconditionally $\mathrm{NP}$-hard under `encodeBinNatInst`. -/
theorem natAddSemigroupSSP_isNPHard : IsNPHard encodeBinNatInst natAddSemigroupSSP :=
  posPartitionLanguage_isNPHard.of_retract_manyOneReducible
    polyTimeManyOneReducible_posPartition_natAddSemigroupSSP
    (fun I ↦ I.weights ++ [I.target])
    (fun ds ↦ ⟨ds.take (ds.length - 1), ds.getD (ds.length - 1) 0⟩)
    computableInPolyTime_retract_binNatInst_binList
    computableInPolyTime_embed_binList_binNatInst
    retract_embed_binNatInst_binList

/-- `natAddSemigroupSSP` is unconditionally $\mathrm{NP}$-complete under `encodeBinNatInst`. -/
theorem natAddSemigroupSSP_isNPComplete : IsNPComplete encodeBinNatInst natAddSemigroupSSP :=
  isNPComplete_iff.mpr ⟨natAddSemigroupSSP_inNP, natAddSemigroupSSP_isNPHard⟩

/-- Base-`B` pairing reduction from `natAddSSP` to `natAddKP` and `natAddSemigroupKP`:
pairs each weight $w_k$ with a complementary slack item enforcing $x_k + y_k = 1$ in distinct
radix digits of base $B = n \sum w_i + C + n + 2$. -/
def natAddSSPToKP (I : TropInst ℕ) : TropInst ℕ :=
  if I.weights.length = 0 then ⟨[2], if I.target = 0 then 2 else 1⟩
  else
    let n := I.weights.length
    let B := n * I.weights.sum + I.target + n + 2
    let weights := (List.range (2 * n)).map fun k ↦
      if k < n then B ^ (n + 1) + B ^ (k + 1) + I.weights.getD k 0
      else B ^ (n + 1) + B ^ (k - n + 1)
    let target := n * B ^ (n + 1) + ((List.range n).map fun i ↦ B ^ (i + 1)).sum + I.target
    ⟨weights, target⟩

lemma natAddSSPToKP_def (I : TropInst ℕ) :
    natAddSSPToKP I =
      if I.weights.length = 0 then ⟨[2], if I.target = 0 then 2 else 1⟩
      else
        let n := I.weights.length
        let B := n * I.weights.sum + I.target + n + 2
        let weights := (List.range (2 * n)).map fun k ↦
          if k < n then B ^ (n + 1) + B ^ (k + 1) + I.weights.getD k 0
          else B ^ (n + 1) + B ^ (k - n + 1)
        let target := n * B ^ (n + 1) + ((List.range n).map fun i ↦ B ^ (i + 1)).sum + I.target
        ⟨weights, target⟩ := rfl

private lemma baseB_digit_sum_lt {B n : ℕ} (hB : 2 ≤ B) {d : ℕ → ℕ}
    (hd : ∀ i ≤ n, d i < B) :
    (∑ i ∈ Finset.range (n + 1), d i * B ^ i) < B ^ (n + 1) := by
  induction n with
  | zero =>
    rw [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
    exact hd 0 le_rfl
  | succ n ih =>
    have hlow := ih fun i hi ↦ hd i (by omega)
    have hd1 : d (n + 1) ≤ B - 1 := by have := hd (n + 1) le_rfl; omega
    rw [Finset.sum_range_succ, pow_succ B (n + 1)]
    calc (∑ i ∈ Finset.range (n + 1), d i * B ^ i) + d (n + 1) * B ^ (n + 1)
      _ < B ^ (n + 1) + (B - 1) * B ^ (n + 1) :=
        Nat.add_lt_add_of_lt_of_le hlow (Nat.mul_le_mul_right _ hd1)
      _ = B ^ (n + 1) * 1 + B ^ (n + 1) * (B - 1) := by ring
      _ = B ^ (n + 1) * B := by rw [← mul_add, show 1 + (B - 1) = B by omega]

private lemma baseB_digits_unique {B k : ℕ} (a b : ℕ → ℕ)
    (ha : ∀ i < k, a i < B) (hb : ∀ i < k, b i < B)
    (hsum : ∑ i ∈ Finset.range k, a i * B ^ i = ∑ i ∈ Finset.range k, b i * B ^ i) :
    ∀ i < k, a i = b i := by
  induction k generalizing a b with
  | zero => intro _ hi; omega
  | succ k ih =>
    have hB0 : 0 < B := by have := ha 0 (Nat.zero_lt_succ k); omega
    have hmul (f : ℕ → ℕ) :
        ∑ i ∈ Finset.range (k + 1), f i * B ^ i =
          B * (∑ i ∈ Finset.range k, f (i + 1) * B ^ i) + f 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    rw [hmul a, hmul b] at hsum
    have ha0 := ha 0 (Nat.zero_lt_succ k)
    have hb0 := hb 0 (Nat.zero_lt_succ k)
    have hmod : (B * (∑ i ∈ Finset.range k, a (i + 1) * B ^ i) + a 0) % B =
        (B * (∑ i ∈ Finset.range k, b (i + 1) * B ^ i) + b 0) % B := congrArg (· % B) hsum
    rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha0,
      Nat.mod_eq_of_lt hb0] at hmod
    have hrest : ∑ i ∈ Finset.range k, a (i + 1) * B ^ i =
        ∑ i ∈ Finset.range k, b (i + 1) * B ^ i := by
      have hdiv : B * (∑ i ∈ Finset.range k, a (i + 1) * B ^ i) =
          B * (∑ i ∈ Finset.range k, b (i + 1) * B ^ i) := by omega
      exact Nat.mul_left_cancel hB0 hdiv
    have htail := ih (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1))
      (fun i hi ↦ ha (i + 1) (by omega)) (fun i hi ↦ hb (i + 1) (by omega)) hrest
    intro i hi; cases i with | zero => exact hmod | succ i' => exact htail i' (by omega)

private lemma list_map_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private lemma zipWith_range2n_split (n : ℕ) (f g : ℕ → ℕ) (exps : List ℕ)
    (hlen : exps.length = 2 * n) :
    (List.zipWith (fun w x ↦ x * w)
      ((List.range (2 * n)).map fun k ↦ if k < n then f k else g (k - n)) exps).sum =
      ∑ i ∈ Finset.range n, (exps.getD i 0 * f i + exps.getD (n + i) 0 * g i) := by
  have hmap : List.zipWith (fun w x ↦ x * w)
      ((List.range (2 * n)).map fun k ↦ if k < n then f k else g (k - n)) exps =
      (List.range (2 * n)).map fun k ↦ exps.getD k 0 * (if k < n then f k else g (k - n)) := by
    refine List.ext_getElem (by simp [hlen]) fun k h1 _ ↦ ?_
    have hk : k < 2 * n := by simpa [hlen] using h1
    rw [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < exps.length), Option.getD_some]
  rw [hmap, list_map_range_sum, show 2 * n = n + n by omega, Finset.sum_range_add]
  have h1 : (∑ x ∈ Finset.range n, exps.getD x 0 * (if x < n then f x else g (x - n))) =
      ∑ x ∈ Finset.range n, exps.getD x 0 * f x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_left (Finset.mem_range.mp hx)]
  have h2 : (∑ x ∈ Finset.range n,
      exps.getD (n + x) 0 * (if n + x < n then f (n + x) else g (n + x - n))) =
      ∑ x ∈ Finset.range n, exps.getD (n + x) 0 * g x :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [ite_eq_right (by omega), show n + x - n = x by omega]
  rw [h1, h2, Finset.sum_add_distrib]

private lemma natAddSSPToKP_spec (I : TropInst ℕ) :
    (natAddSSPToKP I ∈ natAddKP ↔ I ∈ natAddSSP) ∧
      (natAddSSPToKP I ∈ natAddSemigroupKP ↔ I ∈ natAddSSP) := by
  have hmem_sem : ∀ J : TropInst ℕ, 1 ≤ J.target →
      (J ∈ natAddSemigroupKP ↔ J ∈ natAddKP) := fun J ht ↦
    mem_natAddSemigroupKP_iff_natAddKP_of_pos ht
  by_cases hn0 : I.weights.length = 0
  · have hnil : I.weights = [] := List.length_eq_zero_iff.mp hn0
    have hK : natAddSSPToKP I = ⟨[2], if I.target = 0 then 2 else 1⟩ := ite_eq_left hn0
    have ht_pos : 1 ≤ (natAddSSPToKP I).target := by rw [hK]; dsimp; split_ifs <;> omega
    suffices hiff : (natAddSSPToKP I) ∈ natAddKP ↔ I ∈ natAddSSP by
      exact ⟨hiff, (hmem_sem _ ht_pos).trans hiff⟩
    rw [hK, mem_natAddKP_iff, mem_natAddSSP_iff, hnil]
    by_cases ht0 : I.target = 0
    · simp only [ht0, ↓reduceIte]
      exact ⟨fun _ ↦ ⟨[], rfl, fun _ h ↦ by simp at h, rfl⟩,
        fun _ ↦ ⟨[1], rfl, by simp⟩⟩
    · simp only [ht0, ↓reduceIte]
      constructor
      · rintro ⟨exps, hlen, hsum⟩
        cases exps with
        | nil => simp at hlen
        | cons x xs =>
          cases xs with
          | cons _ _ => simp at hlen
          | nil =>
            dsimp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
              List.sum_nil] at hsum
            omega
      · rintro ⟨exps, hlen, _, hsum⟩; cases exps <;> simp_all
  · have hnpos : 1 ≤ I.weights.length := Nat.pos_of_ne_zero hn0
    set n := I.weights.length
    set B := n * I.weights.sum + I.target + n + 2
    have hB : 2 ≤ B := by dsimp [B]; omega
    have hK : natAddSSPToKP I =
        ⟨(List.range (2 * n)).map fun k ↦
            if k < n then B ^ (n + 1) + B ^ (k + 1) + I.weights.getD k 0
            else B ^ (n + 1) + B ^ (k - n + 1),
          n * B ^ (n + 1) + ((List.range n).map fun i ↦ B ^ (i + 1)).sum + I.target⟩ :=
      ite_eq_right hn0
    have ht_pos : 1 ≤ (natAddSSPToKP I).target := by
      rw [hK]; dsimp only
      have hBpos : 1 ≤ B ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
      have hmul : 1 ≤ n * B ^ (n + 1) := Nat.mul_pos hnpos hBpos
      omega
    suffices hiff : (natAddSSPToKP I) ∈ natAddKP ↔ I ∈ natAddSSP by
      exact ⟨hiff, (hmem_sem _ ht_pos).trans hiff⟩
    rw [hK, mem_natAddKP_iff, mem_natAddSSP_iff]
    dsimp only
    rw [List.length_map, List.length_range, list_map_range_sum]
    constructor
    · rintro ⟨exps, hlen, hsum⟩
      rw [zipWith_range2n_split n (fun k ↦ B ^ (n + 1) + B ^ (k + 1) + I.weights.getD k 0)
        (fun k ↦ B ^ (n + 1) + B ^ (k + 1)) exps hlen] at hsum
      let x (i : ℕ) := exps.getD i 0
      let y (i : ℕ) := exps.getD (n + i) 0
      have hrearr : (∑ i ∈ Finset.range n,
          (x i * (B ^ (n + 1) + B ^ (i + 1) + I.weights.getD i 0) +
           y i * (B ^ (n + 1) + B ^ (i + 1)))) =
          (∑ i ∈ Finset.range n, (x i + y i)) * B ^ (n + 1) +
            (∑ i ∈ Finset.range n, (x i + y i) * B ^ (i + 1)) +
            (∑ i ∈ Finset.range n, x i * I.weights.getD i 0) := by
        calc (∑ i ∈ Finset.range n,
              (x i * (B ^ (n + 1) + B ^ (i + 1) + I.weights.getD i 0) +
               y i * (B ^ (n + 1) + B ^ (i + 1))))
            = ∑ i ∈ Finset.range n,
                ((x i + y i) * B ^ (n + 1) + (x i + y i) * B ^ (i + 1) +
                  x i * I.weights.getD i 0) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i ∈ Finset.range n, (x i + y i) * B ^ (n + 1)) +
                (∑ i ∈ Finset.range n, (x i + y i) * B ^ (i + 1)) +
                (∑ i ∈ Finset.range n, x i * I.weights.getD i 0) := by
              simp only [Finset.sum_add_distrib]
          _ = (∑ i ∈ Finset.range n, (x i + y i)) * B ^ (n + 1) +
                (∑ i ∈ Finset.range n, (x i + y i) * B ^ (i + 1)) +
                (∑ i ∈ Finset.range n, x i * I.weights.getD i 0) := by
              rw [Finset.sum_mul]
      rw [hrearr] at hsum
      have htot_le : (∑ i ∈ Finset.range n, (x i + y i)) ≤ n := by
        by_contra hgt
        have h1 : (n + 1) * B ^ (n + 1) ≤ (∑ i ∈ Finset.range n, (x i + y i)) * B ^ (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hlow : n * B ^ (n + 1) + (∑ i ∈ Finset.range n, B ^ (i + 1)) + I.target <
            (n + 1) * B ^ (n + 1) := by
          have hsub_lt : (∑ i ∈ Finset.range n, B ^ (i + 1)) + I.target < B ^ (n + 1) := by
            have hsum_eq : (∑ i ∈ Finset.range (n + 1),
                (if i = 0 then I.target else 1) * B ^ i) =
                I.target + ∑ i ∈ Finset.range n, B ^ (i + 1) := by
              rw [Finset.sum_range_succ', ite_eq_left rfl, pow_zero, mul_one, add_comm]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp
            have hlt := baseB_digit_sum_lt (n := n) hB (d := fun i ↦ if i = 0 then I.target else 1)
              fun i _ ↦ by split_ifs <;> dsimp [B] <;> omega
            omega
          rw [add_mul, one_mul]; omega
        omega
      have hx_le : ∀ i ∈ Finset.range n, x i ≤ n := fun i hi ↦ by
        have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j + y j)) hi
        omega
      have hwsum_lt : (∑ i ∈ Finset.range n, x i * I.weights.getD i 0) < B := by
        have hle1 : (∑ i ∈ Finset.range n, x i * I.weights.getD i 0) ≤
            ∑ i ∈ Finset.range n, n * I.weights.getD i 0 :=
          Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_right _ (hx_le i hi)
        have hle2 : (∑ i ∈ Finset.range n, n * I.weights.getD i 0) = n * I.weights.sum := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← list_map_range_sum]
          have hmap : (List.range n).map (fun i ↦ I.weights.getD i 0) = I.weights :=
            List.ext_getElem (by simp [n]) fun i h1 _ ↦ by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [n] using h1)]
          rw [hmap]
        dsimp [B]; omega
      let a (j : ℕ) : ℕ :=
        if j = 0 then ∑ i ∈ Finset.range n, x i * I.weights.getD i 0
        else if j ≤ n then x (j - 1) + y (j - 1)
        else ∑ i ∈ Finset.range n, (x i + y i)
      let b (j : ℕ) : ℕ :=
        if j = 0 then I.target else if j ≤ n then 1 else n
      have hsum_a : ∑ j ∈ Finset.range (n + 2), a j * B ^ j =
          (∑ i ∈ Finset.range n, (x i + y i)) * B ^ (n + 1) +
            (∑ i ∈ Finset.range n, (x i + y i) * B ^ (i + 1)) +
            (∑ i ∈ Finset.range n, x i * I.weights.getD i 0) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ',
          show a (n + 1) = ∑ i ∈ Finset.range n, (x i + y i) by simp [a],
          show a 0 = ∑ i ∈ Finset.range n, x i * I.weights.getD i 0 by simp [a],
          pow_zero, mul_one]
        have hmid : (∑ i ∈ Finset.range n, a (i + 1) * B ^ (i + 1)) =
            ∑ i ∈ Finset.range n, (x i + y i) * B ^ (i + 1) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hin : i < n := Finset.mem_range.mp hi
            simp [a, show i + 1 ≤ n by omega]
        rw [hmid]; ring
      have hsum_b : ∑ j ∈ Finset.range (n + 2), b j * B ^ j =
          n * B ^ (n + 1) + (∑ i ∈ Finset.range n, B ^ (i + 1)) + I.target := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ',
          show b (n + 1) = n by simp [b], show b 0 = I.target by simp [b], pow_zero, mul_one]
        have hmid : (∑ i ∈ Finset.range n, b (i + 1) * B ^ (i + 1)) =
            ∑ i ∈ Finset.range n, B ^ (i + 1) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hin : i < n := Finset.mem_range.mp hi
            simp [b, show i + 1 ≤ n by omega]
        rw [hmid]; ring
      have ha_lt : ∀ j < n + 2, a j < B := fun j hj ↦ by
        dsimp [a]
        split_ifs with h0 hle
        · exact hwsum_lt
        · have hj1 : j - 1 < n := by omega
          have h1 : x (j - 1) + y (j - 1) ≤ ∑ i ∈ Finset.range n, (x i + y i) :=
            Finset.single_le_sum (f := fun i ↦ x i + y i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr hj1)
          dsimp [B]; omega
        · dsimp [B]; omega
      have hb_lt : ∀ j < n + 2, b j < B := fun j _ ↦ by
        dsimp [b]; split_ifs <;> dsimp [B] <;> omega
      have huniq := baseB_digits_unique a b ha_lt hb_lt (hsum_a.trans (hsum.trans hsum_b.symm))
      have hsum0 : (∑ i ∈ Finset.range n, x i * I.weights.getD i 0) = I.target := by
        simpa [a, b] using huniq 0 (by omega)
      have hxy1 : ∀ i < n, x i + y i = 1 := fun i hi ↦ by
        have h := huniq (i + 1) (by omega)
        simpa [a, b, show i + 1 ≠ 0 by omega, show i + 1 ≤ n by omega] using h
      refine ⟨(List.range n).map x, by simp [n], ?_, ?_⟩
      · intro z hz
        simp only [List.mem_map, List.mem_range] at hz
        rcases hz with ⟨i, hi, rfl⟩
        have := hxy1 i hi; omega
      · have hzw : (List.zipWith (fun w x ↦ x * w) I.weights ((List.range n).map x)).sum =
            ∑ i ∈ Finset.range n, x i * I.weights.getD i 0 := by
          have hmap : List.zipWith (fun w x ↦ x * w) I.weights ((List.range n).map x) =
              (List.range n).map fun i ↦ x i * I.weights.getD i 0 := by
            refine List.ext_getElem (by simp [n]) fun i h1 _ ↦ ?_
            have hi : i < n := by simpa [n] using h1
            rw [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_map,
              List.getElem_range, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hi, Option.getD_some]
          rw [hmap, list_map_range_sum]
        exact hzw.trans hsum0
    · rintro ⟨exps, hlen, h01, hsum⟩
      let exps' := exps ++ (exps.map fun x ↦ 1 - x)
      refine ⟨exps', by simp [exps', hlen, n, two_mul], ?_⟩
      rw [zipWith_range2n_split n (fun k ↦ B ^ (n + 1) + B ^ (k + 1) + I.weights.getD k 0)
        (fun k ↦ B ^ (n + 1) + B ^ (k + 1)) exps' (by simp [exps', hlen, n, two_mul])]
      have hgetL : ∀ i < n, exps'.getD i 0 = exps.getD i 0 := fun i hi ↦ by
        simp only [exps', List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      have hgetR : ∀ i < n, exps'.getD (n + i) 0 = 1 - exps.getD i 0 := fun i hi ↦ by
        simp only [exps', List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
          List.getElem?_map, List.getElem?_eq_getElem (by omega : i < exps.length),
          Option.map_some, Option.getD_some, Option.getD_some]
      have hadd1 : ∀ i < n, exps'.getD i 0 + exps'.getD (n + i) 0 = 1 := fun i hi ↦ by
        rw [hgetL i hi, hgetR i hi]
        have hi' : i < exps.length := by omega
        have hx := h01 exps[i] (List.getElem_mem hi')
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        omega
      have hzw_eq : (∑ i ∈ Finset.range n, exps'.getD i 0 * I.weights.getD i 0) =
          (List.zipWith (fun w x ↦ x * w) I.weights exps).sum := by
        have hmap : List.zipWith (fun w x ↦ x * w) I.weights exps =
            (List.range n).map fun i ↦ exps'.getD i 0 * I.weights.getD i 0 := by
          refine List.ext_getElem (by simp [n, hlen]) fun i h1 _ ↦ ?_
          have hi : i < n := by simpa [n, hlen] using h1
          rw [List.getElem_zipWith, List.getElem_map, List.getElem_range, hgetL i hi,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : i < exps.length),
            List.getElem?_eq_getElem (by omega : i < I.weights.length),
            Option.getD_some, Option.getD_some]
        rw [hmap, list_map_range_sum]
      calc (∑ i ∈ Finset.range n,
          (exps'.getD i 0 * (B ^ (n + 1) + B ^ (i + 1) + I.weights.getD i 0) +
           exps'.getD (n + i) 0 * (B ^ (n + 1) + B ^ (i + 1))))
        _ = (∑ i ∈ Finset.range n,
              ((exps'.getD i 0 + exps'.getD (n + i) 0) * (B ^ (n + 1) + B ^ (i + 1)) +
               exps'.getD i 0 * I.weights.getD i 0)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i ∈ Finset.range n, ((B ^ (n + 1) + B ^ (i + 1)) +
              exps'.getD i 0 * I.weights.getD i 0)) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [hadd1 i (Finset.mem_range.mp hi), one_mul]
        _ = n * B ^ (n + 1) + (∑ i ∈ Finset.range n, B ^ (i + 1)) +
              (∑ i ∈ Finset.range n, exps'.getD i 0 * I.weights.getD i 0) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ = n * B ^ (n + 1) + (∑ i ∈ Finset.range n, B ^ (i + 1)) + I.target := by
            rw [hzw_eq, hsum]

private lemma sum_weights_le_two_pow_size2Inst (I : TropInst ℕ) :
    I.weights.sum + I.target < 2 ^ (size2InstNat I + 1) := by
  have hsum : ∀ (ws : List ℕ), ws.sum < 2 ^ (ws.map size2Nat).sum := fun ws ↦ by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.sum_cons, List.map_cons, pow_add]
      have hw : w < 2 ^ size2Nat w := by
        by_cases hw0 : w = 0
        · subst hw0; simp
        · rw [size2Nat_of_pos (Nat.pos_of_ne_zero hw0)]
          exact Nat.lt_pow_succ_log_self (by decide) w
      have h1 : 1 ≤ 2 ^ size2Nat w := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (ws.map size2Nat).sum := Nat.one_le_pow _ _ (by decide)
      nlinarith
  have ht : I.target < 2 ^ size2Nat I.target := by
    by_cases ht0 : I.target = 0
    · rw [ht0]; simp
    · rw [size2Nat_of_pos (Nat.pos_of_ne_zero ht0)]
      exact Nat.lt_pow_succ_log_self (by decide) I.target
  have hw := hsum I.weights
  have h1 : 2 ^ (I.weights.map size2Nat).sum ≤ 2 ^ size2InstNat I :=
    Nat.pow_le_pow_right (by decide) (by rw [size2InstNat_def]; omega)
  have h2 : 2 ^ size2Nat I.target ≤ 2 ^ size2InstNat I :=
    Nat.pow_le_pow_right (by decide) (by rw [size2InstNat_def]; omega)
  rw [pow_succ']
  omega

private lemma baseB_lt_two_pow_size2Inst (I : TropInst ℕ) :
    I.weights.length * I.weights.sum + I.target + I.weights.length + 2 <
      2 ^ (3 * size2InstNat I + 4) := by
  have hlen : I.weights.length ≤ size2InstNat I := by
    rw [size2InstNat_def]; omega
  have hst := sum_weights_le_two_pow_size2Inst I
  have hn1 : I.weights.length + 2 < 2 ^ (I.weights.length + 2) := by
    clear *-
    induction I.weights.length with | zero => decide | succ n ih =>
      rw [pow_succ']; omega
  have hp1 : I.weights.length * I.weights.sum + I.target + I.weights.length + 2 ≤
      (I.weights.length + 2) * (I.weights.sum + I.target + 1) := by
    have h0 : 0 ≤ I.weights.sum := Nat.zero_le _
    nlinarith
  have hp2 : (I.weights.length + 2) * (I.weights.sum + I.target + 1) ≤
      2 ^ (size2InstNat I + 2) * 2 ^ (size2InstNat I + 1) :=
    Nat.mul_le_mul (le_of_lt (hn1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
      (by omega)
  rw [← pow_add] at hp2
  have hexp : size2InstNat I + 2 + (size2InstNat I + 1) < 3 * size2InstNat I + 4 := by omega
  exact hp1.trans_lt (hp2.trans_lt (Nat.pow_lt_pow_right (by decide) hexp))

private lemma computableInPolyTime_binNatInstWeightsSum :
    ComputableInPolyTime encodeBinNatInst encodeBinaryNat (fun I : TropInst ℕ ↦ I.weights.sum) := by
  let step : (TropInst ℕ × ℕ) × ℕ → ℕ := fun q ↦ q.2 + q.1.1.weights.getD q.1.2 0
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList encodeBinNatInst unaryUnit)
      encodeBinaryNat) encodeBinaryNat step :=
    pbinAdd psnd (pfst.comp computableInPolyTime_weightGetD_binNatInst)
  have hinv : ∀ I : TropInst ℕ, ∀ k, iterNat step (fun _ ↦ 0) I k =
      ((List.range k).map fun i ↦ I.weights.getD i 0).sum := fun I k ↦ by
    induction k with
    | zero => rw [iterNat_zero]; rfl
    | succ k ih =>
      rw [iterNat_succ, ih, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
  refine (computableInPolyTime_iterNat computableInPolyTime_weightsLength_binNatInst
    (pconst 0) hstep (Polynomial.X + Polynomial.C 1) fun I k hk ↦ ?_).of_eq fun I ↦ ?_
  · rw [hinv I k]
    have hsub : ((List.range k).map fun i ↦ I.weights.getD i 0).sum ≤ I.weights.sum := by
      have htake : (List.range k).map (fun i ↦ I.weights.getD i 0) = I.weights.take k := by
        refine List.ext_getElem (by simp [hk]) fun i h1 h2 ↦ ?_
        simp only [List.length_map, List.length_range] at h1
        rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < I.weights.length), Option.getD_some]
      rw [htake]
      have hsplit := congrArg List.sum (List.take_append_drop k I.weights)
      rw [List.sum_append] at hsplit
      omega
    have hlt := sum_weights_le_two_pow_size2Inst I
    have hL : size2InstNat I ≤ (encodeBinNatInst I).length := by rw [length_encodeBinNatInst]
    have hlt1 : ((List.range k).map fun i ↦ I.weights.getD i 0).sum <
        2 ^ (size2InstNat I + 1) := by omega
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact hlt1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [hinv I I.weights.length]
    have hmap : (List.range I.weights.length).map (fun i ↦ I.weights.getD i 0) = I.weights :=
      List.ext_getElem (by simp) fun i h1 h2 ↦ by
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h2, Option.getD_some]
    rw [hmap]

private lemma computableInPolyTime_binNatInstB :
    ComputableInPolyTime encodeBinNatInst encodeBinaryNat
      (fun I : TropInst ℕ ↦
        I.weights.length * I.weights.sum + I.target + I.weights.length + 2) := by
  have hlenBin : ComputableInPolyTime encodeBinNatInst encodeBinaryNat
      (fun I : TropInst ℕ ↦ I.weights.length) :=
    computableInPolyTime_weightsLength_binNatInst.comp computableInPolyTime_encodeBinaryNat_of_unary
  have hsum := computableInPolyTime_binNatInstWeightsSum
  have ht := computableInPolyTime_target_binNatInst
  exact pbinAdd (pbinAdd (pbinAdd (pbinMul hlenBin hsum) ht) hlenBin) (pconst 2)

private lemma computableInPolyTime_binNatPow_step (k : TropInst ℕ → ℕ)
    (hk : ComputableInPolyTime encodeBinNatInst unaryUnit k)
    (hk_le : ∀ I : TropInst ℕ, k I ≤ I.weights.length + 1) :
    ComputableInPolyTime encodeBinNatInst encodeBinaryNat
      (fun I : TropInst ℕ ↦
        (I.weights.length * I.weights.sum + I.target + I.weights.length + 2) ^ (k I)) := by
  let Bfn : TropInst ℕ → ℕ := fun I ↦
    I.weights.length * I.weights.sum + I.target + I.weights.length + 2
  let step : (TropInst ℕ × ℕ) × ℕ → ℕ := fun q ↦ q.2 * Bfn q.1.1
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList encodeBinNatInst unaryUnit)
      encodeBinaryNat) encodeBinaryNat step :=
    pbinMul psnd ((pfst.comp pfst).comp computableInPolyTime_binNatInstB)
  have hinv : ∀ I m, iterNat step (fun _ ↦ 1) I m = Bfn I ^ m := fun I m ↦ by
    induction m with
    | zero => rw [iterNat_zero]; simp
    | succ m ih => rw [iterNat_succ, ih, pow_succ]
  refine (computableInPolyTime_iterNat hk (pconst 1) hstep
    (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 16 * Polynomial.X + Polynomial.C 10)
    fun I m hm ↦ ?_).of_eq fun I ↦ hinv I (k I)
  rw [hinv I m]
  have hm_le : m ≤ I.weights.length + 1 := hm.trans (hk_le I)
  have hB : Bfn I < 2 ^ (3 * size2InstNat I + 4) := baseB_lt_two_pow_size2Inst I
  have hL : size2InstNat I ≤ (encodeBinNatInst I).length := by
    rw [length_encodeBinNatInst]
  have hB2 : Bfn I < 2 ^ (3 * (encodeBinNatInst I).length + 4) :=
    hB.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hm_len : m ≤ (encodeBinNatInst I).length + 1 := by
    have h1 : I.weights.length ≤ size2InstNat I := by rw [size2InstNat_def]; omega
    omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hp := Nat.pow_lt_pow_left hB2 hm0
    rw [← pow_mul] at hp
    have hexp : (3 * (encodeBinNatInst I).length + 4) * m ≤
        6 * (encodeBinNatInst I).length ^ 2 + 16 * (encodeBinNatInst I).length + 10 := by
      nlinarith
    exact hp.trans_le (Nat.pow_le_pow_right (by decide) hexp)

private lemma computableInPolyTime_natAddSSPToKP :
    ComputableInPolyTime encodeBinNatInst encodeBinNatInst natAddSSPToKP := by
  have hzero : ComputableInPolyTime encodeBinNatInst encodeBool
      (fun I : TropInst ℕ ↦ decide (I.weights.length = 0)) :=
    peq computableInPolyTime_weightsLength_binNatInst (pconst 0)
  let Bfn : TropInst ℕ → ℕ := fun I ↦
    I.weights.length * I.weights.sum + I.target + I.weights.length + 2
  have hBn1 : ComputableInPolyTime encodeBinNatInst encodeBinaryNat
      (fun I : TropInst ℕ ↦ Bfn I ^ (I.weights.length + 1)) :=
    computableInPolyTime_binNatPow_step (fun I ↦ I.weights.length + 1)
      (padd computableInPolyTime_weightsLength_binNatInst (pconst 1)) (fun _ ↦ le_rfl)
  let encP := encodeProdList encodeBinNatInst unaryUnit
  have hB_P : ComputableInPolyTime encP encodeBinaryNat
      (fun p : TropInst ℕ × ℕ ↦ Bfn p.1) :=
    pfst.comp computableInPolyTime_binNatInstB
  have hpow_step : ComputableInPolyTime
      (encodeProdList (encodeProdList encP unaryUnit) encodeBinaryNat) encodeBinaryNat
      (fun q : ((TropInst ℕ × ℕ) × ℕ) × ℕ ↦ q.2 * Bfn q.1.1.1) :=
    pbinMul psnd ((pfst.comp pfst).comp hB_P)
  have hpow_inv : ∀ (p : TropInst ℕ × ℕ) m,
      iterNat (fun q : ((TropInst ℕ × ℕ) × ℕ) × ℕ ↦ q.2 * Bfn q.1.1.1) (fun _ ↦ 1) p m =
        Bfn p.1 ^ m := fun p m ↦ by
    induction m with
    | zero => rw [iterNat_zero]; simp
    | succ m ih => rw [iterNat_succ, ih, pow_succ]
  have hk_pow : ComputableInPolyTime encP encodeBinaryNat
      (fun p : TropInst ℕ × ℕ ↦ Bfn p.1 ^ (min p.2 p.1.weights.length + 1)) := by
    let kFn : TropInst ℕ × ℕ → ℕ := fun p ↦ min p.2 p.1.weights.length + 1
    have hkFn : ComputableInPolyTime encP unaryUnit kFn :=
      padd (ComputableInPolyTime.ite
        (ple psnd (pfst.comp computableInPolyTime_weightsLength_binNatInst))
        psnd (pfst.comp computableInPolyTime_weightsLength_binNatInst) |>.of_eq fun p ↦ by
        by_cases h : p.2 ≤ p.1.weights.length <;> simp [h]; omega) (pconst 1)
    refine (computableInPolyTime_iterNat hkFn (pconst 1) hpow_step
      (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 16 * Polynomial.X + Polynomial.C 10)
      fun p m hm ↦ ?_).of_eq fun p ↦ hpow_inv p (kFn p)
    rw [hpow_inv p m]
    have hm_le : m ≤ p.1.weights.length + 1 := hm.trans (by dsimp [kFn]; omega)
    have hL : (encodeBinNatInst p.1).length ≤ (encP p).length := by
      simp [encP, encodeProdList_def]
    have hB2 : Bfn p.1 < 2 ^ (3 * (encodeBinNatInst p.1).length + 4) :=
      (baseB_lt_two_pow_size2Inst p.1).trans_le (Nat.pow_le_pow_right (by decide) (by
        rw [length_encodeBinNatInst]))
    have hm_len : m ≤ (encodeBinNatInst p.1).length + 1 := by
      have h1 : p.1.weights.length ≤ size2InstNat p.1 := by rw [size2InstNat_def]; omega
      have h2 : size2InstNat p.1 ≤ (encodeBinNatInst p.1).length := by
        rw [length_encodeBinNatInst]
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hp := Nat.pow_lt_pow_left hB2 hm0
      rw [← pow_mul] at hp
      have hexp : (3 * (encodeBinNatInst p.1).length + 4) * m ≤
          6 * (encP p).length ^ 2 + 16 * (encP p).length + 10 := by
        nlinarith
      exact hp.trans_le (Nat.pow_le_pow_right (by decide) hexp)
  let wGen : TropInst ℕ × ℕ → ℕ := fun p ↦
    let n := p.1.weights.length
    if p.2 < n then
      Bfn p.1 ^ (n + 1) + Bfn p.1 ^ (min p.2 n + 1) + p.1.weights.getD p.2 0
    else
      Bfn p.1 ^ (n + 1) + Bfn p.1 ^ (min (p.2 - n) n + 1)
  have hwGen : ComputableInPolyTime encP encodeBinaryNat wGen := by
    have hlt := plt psnd (pfst.comp computableInPolyTime_weightsLength_binNatInst)
    have hBn1_P : ComputableInPolyTime encP encodeBinaryNat
        (fun p : TropInst ℕ × ℕ ↦ Bfn p.1 ^ (p.1.weights.length + 1)) :=
      pfst.comp hBn1
    have hsub : ComputableInPolyTime encP unaryUnit
        (fun p : TropInst ℕ × ℕ ↦ p.2 - p.1.weights.length) :=
      psub psnd (pfst.comp computableInPolyTime_weightsLength_binNatInst)
    have hk_pow_sub : ComputableInPolyTime encP encodeBinaryNat
        (fun p : TropInst ℕ × ℕ ↦
          Bfn p.1 ^ (min (p.2 - p.1.weights.length) p.1.weights.length + 1)) :=
      ((pfst.prodMk hsub).comp hk_pow).of_eq fun _ ↦ rfl
    have h1 := pbinAdd (pbinAdd hBn1_P hk_pow) computableInPolyTime_weightGetD_binNatInst
    have h2 := pbinAdd hBn1_P hk_pow_sub
    exact (ComputableInPolyTime.ite hlt h1 h2).of_eq fun p ↦ by
      dsimp only [wGen]; by_cases h : p.2 < p.1.weights.length <;> simp [h]
  let sumStep : (TropInst ℕ × ℕ) × ℕ → ℕ :=
    fun q ↦ q.2 + Bfn q.1.1 ^ (min q.1.2 q.1.1.weights.length + 1)
  have hsumStep : ComputableInPolyTime (encodeProdList encP encodeBinaryNat)
      encodeBinaryNat sumStep :=
    pbinAdd psnd (pfst.comp hk_pow)
  have hsumInv : ∀ I m, iterNat sumStep (fun _ ↦ 0) I m =
      ((List.range m).map fun i ↦ Bfn I ^ (min i I.weights.length + 1)).sum := fun I m ↦ by
    induction m with
    | zero => rw [iterNat_zero]; rfl
    | succ m ih =>
      rw [iterNat_succ, ih, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
  have hsumPow : ComputableInPolyTime encodeBinNatInst encodeBinaryNat
      (fun I : TropInst ℕ ↦
        ((List.range I.weights.length).map fun i ↦ Bfn I ^ (i + 1)).sum) := by
    refine (computableInPolyTime_iterNat computableInPolyTime_weightsLength_binNatInst (pconst 0)
      hsumStep
      (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 16 * Polynomial.X + Polynomial.C 10)
      fun I m hm ↦ ?_).of_eq fun I ↦ ?_
    · rw [hsumInv I m]
      have hm_le : ((List.range m).map fun i ↦ Bfn I ^ (min i I.weights.length + 1)).sum ≤
          m * Bfn I ^ (I.weights.length + 1) := by
        have h1 : ∀ x ∈ (List.range m).map fun i ↦ Bfn I ^ (min i I.weights.length + 1),
            x ≤ Bfn I ^ (I.weights.length + 1) := fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          exact Nat.pow_le_pow_right (by dsimp [Bfn]; omega) (by omega)
        calc ((List.range m).map fun i ↦ Bfn I ^ (min i I.weights.length + 1)).sum
            ≤ ((List.range m).map fun i ↦ Bfn I ^ (min i I.weights.length + 1)).length *
                Bfn I ^ (I.weights.length + 1) := List.sum_le_length_nsmul _ _ h1
          _ = m * Bfn I ^ (I.weights.length + 1) := by simp
      have hIL : I.weights.length ≤ (encodeBinNatInst I).length := by
        rw [length_encodeBinNatInst, size2InstNat_def]; omega
      have hLsize : size2InstNat I ≤ (encodeBinNatInst I).length := by
        rw [length_encodeBinNatInst]
      have hm_lt : m ≤ (encodeBinNatInst I).length := hm.trans hIL
      have hB2 : Bfn I < 2 ^ (3 * (encodeBinNatInst I).length + 4) :=
        (baseB_lt_two_pow_size2Inst I).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow : Bfn I ^ (I.weights.length + 1) <
          2 ^ ((3 * (encodeBinNatInst I).length + 4) * ((encodeBinNatInst I).length + 1)) := by
        have hpow1 := Nat.pow_lt_pow_left hB2 (Nat.succ_ne_zero I.weights.length)
        rw [← pow_mul] at hpow1
        exact hpow1.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith))
      have hm_pow : m ≤ 2 ^ (encodeBinNatInst I).length :=
        hm_lt.trans (Nat.lt_two_pow_self.le)
      have htot : ((List.range m).map fun i ↦ Bfn I ^ (min i I.weights.length + 1)).sum <
          2 ^ (encodeBinNatInst I).length *
            2 ^ ((3 * (encodeBinNatInst I).length + 4) * ((encodeBinNatInst I).length + 1)) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · exact Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
            (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
        · calc ((List.range m).map fun i ↦ Bfn I ^ (min i I.weights.length + 1)).sum
              ≤ m * Bfn I ^ (I.weights.length + 1) := hm_le
            _ < m * 2 ^ ((3 * (encodeBinNatInst I).length + 4) *
                  ((encodeBinNatInst I).length + 1)) :=
                Nat.mul_lt_mul_of_pos_left hpow (Nat.pos_of_ne_zero hm0)
            _ ≤ 2 ^ (encodeBinNatInst I).length *
                  2 ^ ((3 * (encodeBinNatInst I).length + 4) *
                    ((encodeBinNatInst I).length + 1)) :=
                Nat.mul_le_mul_right _ hm_pow
      rw [← pow_add] at htot
      have hexp : (encodeBinNatInst I).length +
          (3 * (encodeBinNatInst I).length + 4) * ((encodeBinNatInst I).length + 1) ≤
          6 * (encodeBinNatInst I).length ^ 2 + 16 * (encodeBinNatInst I).length + 10 := by
        nlinarith
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]
      exact htot.trans_le (Nat.pow_le_pow_right (by decide) hexp)
    · rw [hsumInv I I.weights.length]
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      rw [min_eq_left (List.mem_range.mp hi).le]
  have htGen : ComputableInPolyTime encodeBinNatInst encodeBinaryNat
      (fun I : TropInst ℕ ↦
        I.weights.length * Bfn I ^ (I.weights.length + 1) +
          ((List.range I.weights.length).map fun i ↦ Bfn I ^ (i + 1)).sum + I.target) := by
    have hlenBin := computableInPolyTime_weightsLength_binNatInst.comp
      computableInPolyTime_encodeBinaryNat_of_unary
    exact pbinAdd (pbinAdd (pbinMul hlenBin hBn1) hsumPow) computableInPolyTime_target_binNatInst
  have hmain : ComputableInPolyTime encodeBinNatInst encodeBinNatInst
      (fun I : TropInst ℕ ↦
        ⟨(List.range (2 * I.weights.length)).map (fun k ↦ wGen (I, k)),
          I.weights.length * Bfn I ^ (I.weights.length + 1) +
            ((List.range I.weights.length).map fun i ↦ Bfn I ^ (i + 1)).sum + I.target⟩) :=
    computableInPolyTime_mkBinNatInst
      (pmul (pconst 2) computableInPolyTime_weightsLength_binNatInst) hwGen htGen
  have htz : ComputableInPolyTime encodeBinNatInst encodeBool
      (fun I : TropInst ℕ ↦ decide (I.target = 0)) :=
    pbinEq computableInPolyTime_target_binNatInst (pconst 0)
  have hzeroBranch := ComputableInPolyTime.ite htz (pconst (eb := encodeBinNatInst) ⟨[2], 2⟩)
    (pconst (eb := encodeBinNatInst) ⟨[2], 1⟩)
  exact (ComputableInPolyTime.ite hzero hzeroBranch hmain).of_eq fun I ↦ by
    dsimp only [natAddSSPToKP]
    by_cases hz : I.weights.length = 0
    · rw [ite_eq_left hz, ite_eq_left (decide_eq_true hz)]
      by_cases ht0 : I.target = 0 <;> simp [ht0]
    · rw [ite_eq_right hz, ite_eq_right (by rw [decide_eq_false hz]; decide)]
      refine TropInst.ext ?_ rfl
      refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
      rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]
      dsimp only [wGen, Bfn]
      have hk : k < 2 * I.weights.length := by simpa using h1
      by_cases hkn : k < I.weights.length
      · simp [hkn, min_eq_left hkn.le]
      · have hksub : k - I.weights.length ≤ I.weights.length := by omega
        simp [hkn, min_eq_left hksub]

/-- Polynomial-time many-one reduction from `natAddSSP` to `natAddKP`. -/
theorem polyTimeManyOneReducible_natAddSSP_natAddKP :
    PolyTimeManyOneReducible encodeBinNatInst encodeBinNatInst natAddSSP natAddKP :=
  polyTimeManyOneReducible_iff.mpr
    ⟨natAddSSPToKP, computableInPolyTime_natAddSSPToKP, fun I ↦ (natAddSSPToKP_spec I).1.symm⟩

/-- Polynomial-time many-one reduction from `natAddSSP` to `natAddSemigroupKP`. -/
theorem polyTimeManyOneReducible_natAddSSP_natAddSemigroupKP :
    PolyTimeManyOneReducible encodeBinNatInst encodeBinNatInst natAddSSP natAddSemigroupKP :=
  polyTimeManyOneReducible_iff.mpr
    ⟨natAddSSPToKP, computableInPolyTime_natAddSSPToKP, fun I ↦ (natAddSSPToKP_spec I).2.symm⟩

/-- `natAddKP` is $\mathrm{NP}$-hard under `encodeBinNatInst`. -/
theorem natAddKP_isNPHard : IsNPHard encodeBinNatInst natAddKP :=
  natAddSSP_isNPHard.of_manyOneReducible polyTimeManyOneReducible_natAddSSP_natAddKP

/-- `natAddKP` is $\mathrm{NP}$-complete under `encodeBinNatInst`. -/
theorem natAddKP_isNPComplete : IsNPComplete encodeBinNatInst natAddKP :=
  isNPComplete_iff.mpr ⟨natAddKP_inNP, natAddKP_isNPHard⟩

/-- `natAddSemigroupKP` is $\mathrm{NP}$-hard under `encodeBinNatInst`. -/
theorem natAddSemigroupKP_isNPHard : IsNPHard encodeBinNatInst natAddSemigroupKP :=
  natAddSSP_isNPHard.of_manyOneReducible polyTimeManyOneReducible_natAddSSP_natAddSemigroupKP

/-- `natAddSemigroupKP` is $\mathrm{NP}$-complete under `encodeBinNatInst`. -/
theorem natAddSemigroupKP_isNPComplete : IsNPComplete encodeBinNatInst natAddSemigroupKP :=
  isNPComplete_iff.mpr ⟨natAddSemigroupKP_inNP, natAddSemigroupKP_isNPHard⟩

end Papers.arxiv_2503_09983
