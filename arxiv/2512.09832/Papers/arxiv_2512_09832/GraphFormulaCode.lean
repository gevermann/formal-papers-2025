/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
  Title: Dichotomy results for classes of countable graphs
  Author(s): Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger
  Source: https://arxiv.org/abs/2512.09832 (arXiv:2512.09832v2)
  Copyright (c) 2026 Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger (retained under CC BY 4.0)
  Source License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
  Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode
  Warranty Disclaimer: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
  Modifications: Adapted into a Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Graph
public import TauCeti.ModelTheory.Encoding.BoundedFormula

/-!
# Primitive Recursive Parsing and Evaluation of Existential Graph Formula Codes

This module provides a primitive-recursive parser and evaluator for Gödel codes
(`FirstOrder.Language.BoundedFormula.code`) of finitary existential formulas in the language of
graphs (`FirstOrder.Language.graph`). It is used in `ExistentialTypes.lean` to prove Theorem 3.6
(`theorem:wqoimpliescec`) unconditionally under Mathlib's genuine `ComputablePred` definition.
-/

public section

open FirstOrder FirstOrder.Language Encodable Denumerable

namespace Papers.arxiv_2512_09832

/-! ### 1. Canonical encodings for `Language.graph` -/

section GraphEncoding

/-- Canonical bijection `(Σ n, Language.graph.Functions n) ≃ Empty`. -/
@[expose] def graphFunctionsEquivEmpty : (Σ n, Language.graph.Functions n) ≃ Empty where
  toFun s := s.2.elim
  invFun e := e.elim
  left_inv s := s.2.elim
  right_inv e := e.elim

/-- Canonical bijection `(Σ n, Language.graph.Relations n) ≃ Unit`. -/
@[expose] def graphRelationsEquivUnit : (Σ n, Language.graph.Relations n) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨2, Language.adj⟩
  left_inv s := by rcases s with ⟨n, r⟩; cases r; rfl
  right_inv _ := rfl

instance instEncodableSigmaGraphFunctions : Encodable (Σ n, Language.graph.Functions n) :=
  Encodable.ofEquiv Empty graphFunctionsEquivEmpty

instance instEncodableSigmaGraphRelations : Encodable (Σ n, Language.graph.Relations n) :=
  Encodable.ofEquiv Unit graphRelationsEquivUnit

/-- Every term in `Language.graph` is a variable. -/
theorem graphTerm_eq_var {α : Type*} (t : Language.graph.Term α) : ∃ x : α, t = .var x := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | func f _ => exact f.elim

/-- Code of a variable term `Term.var x` in `Language.graph.BoundedFormula (Fin k) r`. -/
@[expose] def graphVarTermCode (k r : ℕ) (x : Fin k ⊕ Fin r) : ℕ :=
  2 * Nat.pair r (encode ([2 * encode x] : List ℕ))

/-- Every term letter in `Language.graph` encodes as `graphVarTermCode`. -/
theorem encode_graphTermLetter {k r : ℕ} (x : Fin k ⊕ Fin r) :
    encode (Sum.inl (⟨r, Term.var x⟩ : Σ m, Language.graph.Term (Fin k ⊕ Fin m)) :
      (Σ m, Language.graph.Term (Fin k ⊕ Fin m)) ⊕
        ((Σ n, Language.graph.Relations n) ⊕ ℕ)) =
      graphVarTermCode k r x := by
  change 2 * Nat.pair r (encode (List.map encode ([Sum.inl x] :
    List ((Fin k ⊕ Fin r) ⊕ (Σ i, Language.graph.Functions i))))) = _
  simp [graphVarTermCode, encode_inl]

/-- The relation symbol `adj` encodes to token `1`. -/
theorem encode_graphAdjLetter {k : ℕ} :
    encode (Sum.inr (Sum.inl ⟨2, Language.adj⟩) :
      (Σ m, Language.graph.Term (Fin k ⊕ Fin m)) ⊕
        ((Σ n, Language.graph.Relations n) ⊕ ℕ)) = 1 := by
  change 2 * (2 * encode (⟨2, Language.adj⟩ : Σ n, Language.graph.Relations n)) + 1 = 1
  have h0 : encode (⟨2, Language.adj⟩ : Σ n, Language.graph.Relations n) = 0 := by
    change encode (() : Unit) = 0
    rfl
  rw [h0]

/-- Marker `Sum.inr (Sum.inr m)` encodes to `4 * m + 3`. -/
theorem encode_graphNatLetter {k : ℕ} (m : ℕ) :
    encode (Sum.inr (Sum.inr m) :
      (Σ r, Language.graph.Term (Fin k ⊕ Fin r)) ⊕
        ((Σ n, Language.graph.Relations n) ⊕ ℕ)) = 4 * m + 3 := by
  change 2 * (2 * m + 1) + 1 = 4 * m + 3
  omega

theorem listEncode_map_falsum {k r : ℕ} :
    (BoundedFormula.falsum : Language.graph.BoundedFormula (Fin k) r).listEncode.map encode =
      [4 * r + 11] := by
  simp only [BoundedFormula.listEncode, List.map_cons, List.map_nil, encode_graphNatLetter]
  have : 4 * (r + 2) + 3 = 4 * r + 11 := by omega
  rw [this]

theorem listEncode_map_equal {k r : ℕ} (x₁ x₂ : Fin k ⊕ Fin r) :
    (BoundedFormula.equal (Term.var x₁) (Term.var x₂) :
      Language.graph.BoundedFormula (Fin k) r).listEncode.map encode =
      [graphVarTermCode k r x₁, graphVarTermCode k r x₂] := by
  simp only [BoundedFormula.listEncode, List.map_cons, List.map_nil, encode_graphTermLetter]

theorem listEncode_map_rel_adj {k r : ℕ} (ts : Fin 2 → Language.graph.Term (Fin k ⊕ Fin r))
    {x₀ x₁ : Fin k ⊕ Fin r} (h₀ : ts 0 = Term.var x₀) (h₁ : ts 1 = Term.var x₁) :
    (BoundedFormula.rel Language.adj ts :
      Language.graph.BoundedFormula (Fin k) r).listEncode.map encode =
      [1, 4 * r + 3, graphVarTermCode k r x₀, graphVarTermCode k r x₁] := by
  have hfin2 : List.finRange 2 = [0, 1] := rfl
  simp only [BoundedFormula.listEncode, hfin2, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, h₀, h₁, encode_graphAdjLetter, encode_graphNatLetter,
    encode_graphTermLetter]

theorem listEncode_map_imp {k r : ℕ}
    (φ₁ φ₂ : Language.graph.BoundedFormula (Fin k) r) :
    (φ₁.imp φ₂).listEncode.map encode =
      3 :: (φ₁.listEncode.map encode ++ φ₂.listEncode.map encode) := by
  simp only [BoundedFormula.listEncode, List.cons_append, List.map_cons, List.map_append,
    encode_graphNatLetter]

/-- Decode a variable index `u : ℕ` (representing `encode (x : Fin k ⊕ Fin r)`) from a term
letter code `t`, checking that the bound-variable count equals `r` and `u` is a valid code of
some `x : Fin k ⊕ Fin r`. -/
@[expose] def decodeVarTermCode (k r t : ℕ) : Option ℕ :=
  if t % 2 ≠ 0 then none
  else
    let p := (t / 2).unpair
    if p.1 ≠ r then none
    else
      match ofNat (List ℕ) p.2 with
      | [w] =>
        if w % 2 ≠ 0 then none
        else
          let u := w / 2
          if u % 2 = 0 then
            if u / 2 < k then some u else none
          else
            if u / 2 < r then some u else none
      | _ => none

/-- Decoding an encoded `Fin k ⊕ Fin r` succeeds and returns `encode x`. -/
theorem decodeVarTermCode_graphVarTermCode {k r : ℕ} (x : Fin k ⊕ Fin r) :
    decodeVarTermCode k r (graphVarTermCode k r x) = some (encode x) := by
  unfold decodeVarTermCode graphVarTermCode
  have hmod : (2 * Nat.pair r (encode ([2 * encode x] : List ℕ))) % 2 = 0 := by omega
  have hdiv : (2 * Nat.pair r (encode ([2 * encode x] : List ℕ))) / 2 =
      Nat.pair r (encode ([2 * encode x] : List ℕ)) := by omega
  simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte, hdiv, Nat.unpair_pair, ofNat_encode]
  have hmod2 : (2 * encode x) % 2 = 0 := by omega
  have hdiv2 : (2 * encode x) / 2 = encode x := by omega
  simp only [hmod2, not_true_eq_false, ↓reduceIte, hdiv2]
  cases x with
  | inl i =>
    have hi : encode (Sum.inl i : Fin k ⊕ Fin r) = 2 * i.val := by
      simp [encode_inl]; rfl
    rw [hi]
    have hm : (2 * i.val) % 2 = 0 := by omega
    have hd : (2 * i.val) / 2 = i.val := by omega
    simp [hm, hd, i.isLt]
  | inr j =>
    have hj : encode (Sum.inr j : Fin k ⊕ Fin r) = 2 * j.val + 1 := by
      simp [encode_inr]; rfl
    rw [hj]
    have hm : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hd : (2 * j.val + 1) / 2 = j.val := by omega
    simp [hd, j.isLt]

/-- Conversely, if `decodeVarTermCode k r t = some u`, then `t` is the exact term letter code of
some `x : Fin k ⊕ Fin r` with `encode x = u`. -/
theorem decodeVarTermCode_eq_some_iff {k r t u : ℕ} :
    decodeVarTermCode k r t = some u ↔
      ∃ x : Fin k ⊕ Fin r, encode x = u ∧ t = graphVarTermCode k r x := by
  constructor
  · intro h
    unfold decodeVarTermCode at h
    by_cases h1 : t % 2 ≠ 0
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : (t / 2).unpair.1 ≠ r
      · simp [h2] at h
      · simp only [h2, ↓reduceIte] at h
        cases hlist : ofNat (List ℕ) (t / 2).unpair.2 with
        | nil => simp [hlist] at h
        | cons w ws =>
          cases ws with
          | cons _ _ => simp [hlist] at h
          | nil =>
            simp only [hlist] at h
            by_cases h3 : w % 2 ≠ 0
            · simp [h3] at h
            · simp only [h3, ↓reduceIte] at h
              by_cases h4 : (w / 2) % 2 = 0
              · simp only [h4, ↓reduceIte] at h
                by_cases h5 : (w / 2) / 2 < k
                · simp only [h5, ↓reduceIte, Option.some.injEq] at h
                  let x : Fin k ⊕ Fin r := .inl ⟨(w / 2) / 2, h5⟩
                  have hx : encode x = u := by
                    have hxe : encode x = 2 * ((w / 2) / 2) := by simp [x, encode_inl]; rfl
                    omega
                  refine ⟨x, hx, ?_⟩
                  unfold graphVarTermCode
                  have hw : 2 * encode x = w := by omega
                  have hp2 : encode ([2 * encode x] : List ℕ) = (t / 2).unpair.2 := by
                    rw [hw, ← hlist, encode_ofNat]
                  have hpair : Nat.pair r (encode ([2 * encode x] : List ℕ)) = t / 2 := by
                    rw [hp2, ← not_ne_iff.mp h2, Nat.pair_unpair]
                  rw [hpair]; omega
                · simp [h5] at h
              · simp only [h4, ↓reduceIte] at h
                by_cases h6 : (w / 2) / 2 < r
                · simp only [h6, ↓reduceIte, Option.some.injEq] at h
                  let x : Fin k ⊕ Fin r := .inr ⟨(w / 2) / 2, h6⟩
                  have hx : encode x = u := by
                    have hxe : encode x = 2 * ((w / 2) / 2) + 1 := by simp [x, encode_inr]; rfl
                    omega
                  refine ⟨x, hx, ?_⟩
                  unfold graphVarTermCode
                  have hw : 2 * encode x = w := by omega
                  have hp2 : encode ([2 * encode x] : List ℕ) = (t / 2).unpair.2 := by
                    rw [hw, ← hlist, encode_ofNat]
                  have hpair : Nat.pair r (encode ([2 * encode x] : List ℕ)) = t / 2 := by
                    rw [hp2, ← not_ne_iff.mp h2, Nat.pair_unpair]
                  rw [hpair]; omega
                · simp [h6] at h
  · rintro ⟨x, rfl, rfl⟩
    exact decodeVarTermCode_graphVarTermCode x

/-- Decoding `decodeVarTermCode` is primitive recursive. -/
theorem primrec_decodeVarTermCode (k : ℕ) :
    Primrec (fun p : ℕ × ℕ => decodeVarTermCode k p.1 p.2) := by
  have hmod2 : Primrec (fun n : ℕ => n % 2) := Primrec.nat_mod.comp .id (.const 2)
  have hdiv2 : Primrec (fun n : ℕ => n / 2) := Primrec.nat_div.comp .id (.const 2)
  have hp1 : Primrec (fun p : ℕ × ℕ => (p.2 / 2).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (hdiv2.comp .snd))
  have hlist : Primrec (fun p : ℕ × ℕ => ofNat (List ℕ) (p.2 / 2).unpair.2) :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp (hdiv2.comp .snd)))
  have hlen : Primrec (fun p : ℕ × ℕ => (ofNat (List ℕ) (p.2 / 2).unpair.2).length) :=
    Primrec.list_length.comp hlist
  have hhead : Primrec (fun p : ℕ × ℕ => (ofNat (List ℕ) (p.2 / 2).unpair.2).headD 0) := by
    have : Primrec (fun l : List ℕ => l.head?.getD 0) :=
      Primrec.option_getD.comp Primrec.list_head? (.const 0)
    exact (this.comp hlist).of_eq fun p => by cases ofNat (List ℕ) (p.2 / 2).unpair.2 <;> rfl
  have hu : Primrec (fun p : ℕ × ℕ => ((ofNat (List ℕ) (p.2 / 2).unpair.2).headD 0) / 2) :=
    hdiv2.comp hhead
  have hinner : Primrec (fun p : ℕ × ℕ =>
      let w := (ofNat (List ℕ) (p.2 / 2).unpair.2).headD 0
      let u := w / 2
      if w % 2 = 0 then
        if u % 2 = 0 then (if u / 2 < k then some u else none)
        else (if u / 2 < p.1 then some u else none)
      else none) := by
    refine Primrec.ite (Primrec.eq.comp (hmod2.comp hhead) (.const 0)) ?_ (.const none)
    refine Primrec.ite (Primrec.eq.comp (hmod2.comp hu) (.const 0)) ?_ ?_
    · exact Primrec.ite (Primrec.nat_lt.comp (hdiv2.comp hu) (.const k))
        (Primrec.option_some.comp hu) (.const none)
    · exact Primrec.ite (Primrec.nat_lt.comp (hdiv2.comp hu) .fst)
        (Primrec.option_some.comp hu) (.const none)
  have hmain : Primrec (fun p : ℕ × ℕ =>
      if p.2 % 2 = 0 then
        if (p.2 / 2).unpair.1 = p.1 then
          if (ofNat (List ℕ) (p.2 / 2).unpair.2).length = 1 then
            let w := (ofNat (List ℕ) (p.2 / 2).unpair.2).headD 0
            let u := w / 2
            if w % 2 = 0 then
              if u % 2 = 0 then (if u / 2 < k then some u else none)
              else (if u / 2 < p.1 then some u else none)
            else none
          else none
        else none
      else none) := by
    refine Primrec.ite (Primrec.eq.comp (hmod2.comp .snd) (.const 0)) ?_ (.const none)
    refine Primrec.ite (Primrec.eq.comp hp1 .fst) ?_ (.const none)
    exact Primrec.ite (Primrec.eq.comp hlen (.const 1)) hinner (.const none)
  refine hmain.of_eq fun ⟨r, t⟩ => ?_
  unfold decodeVarTermCode
  by_cases h1 : t % 2 = 0
  · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases h2 : (t / 2).unpair.1 = r
    · simp only [h2, not_true_eq_false, ↓reduceIte]
      cases hL : ofNat (List ℕ) (t / 2).unpair.2 with
      | nil => simp
      | cons w ws =>
        cases ws with
        | nil =>
          simp only [List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte, List.headD_cons]
          by_cases h3 : w % 2 = 0
          · simp only [h3, not_true_eq_false, ↓reduceIte]
            rfl
          · simp only [h3, not_false_eq_true, ↓reduceIte]
        | cons _ _ => simp
    · simp [h2]
  · simp [h1]

end GraphEncoding

/-! ### 2. Primitive-recursive stripping of leading existential quantifiers -/

section StripEx

/-- Check whether `L` is the code list of `φ.ex` at bound-variable depth `r`:
`L = [3, 7, 3] ++ inner ++ [4 * (r + 1) + 11, 4 * r + 11]`. If so, return `some inner`. -/
@[expose] def stripOneEx (r : ℕ) (L : List ℕ) : Option (List ℕ) :=
  if L.length < 5 then none
  else if L.take 3 = [3, 7, 3] ∧ L.drop (L.length - 2) = [4 * (r + 1) + 11, 4 * r + 11] then
    some ((L.drop 3).take (L.length - 5))
  else none

private theorem encode_eq_encode_map_encode {α : Type*} [Encodable α] (l : List α) :
    encode l = encode (l.map encode) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    change Nat.pair (encode a) (encode rest) + 1 =
      Nat.pair (encode a) (encode (rest.map encode)) + 1
    rw [ih]

theorem stripOneEx_ex {k r : ℕ} (φ : Language.graph.BoundedFormula (Fin k) (r + 1)) :
    stripOneEx r (φ.ex.listEncode.map encode) = some (φ.listEncode.map encode) := by
  have hcode : φ.ex.listEncode.map encode =
      [3, 7, 3] ++ (φ.listEncode.map encode) ++ [4 * (r + 1) + 11, 4 * r + 11] := by
    have h := congrArg (fun n => ofNat (List ℕ) n.unpair.2) (BoundedFormula.code_ex φ)
    simp only [BoundedFormula.unpair_code_snd] at h
    rw [encode_eq_encode_map_encode, ofNat_encode] at h
    rw [h]
    simp only [TauCeti.FormulaCode.ex_def, TauCeti.FormulaCode.not_def, TauCeti.FormulaCode.all_def,
      TauCeti.FormulaCode.imp_def, TauCeti.FormulaCode.bot_def, BoundedFormula.unpair_code_fst,
      BoundedFormula.unpair_code_snd, Nat.unpair_pair, Nat.add_sub_cancel]
    rw [encode_eq_encode_map_encode φ.listEncode, ofNat_encode, ofNat_encode, ofNat_encode,
      ofNat_encode]
    simp [List.cons_append, List.append_assoc]
  rw [hcode]
  unfold stripOneEx
  set M := φ.listEncode.map encode
  have hlen : ([3, 7, 3] ++ M ++ [4 * (r + 1) + 11, 4 * r + 11]).length = M.length + 5 := by
    simp
  rw [hlen]
  have hge : ¬ M.length + 5 < 5 := by omega
  have htake : ([3, 7, 3] ++ M ++ [4 * (r + 1) + 11, 4 * r + 11]).take 3 = [3, 7, 3] := by
    simp
  have hdrop : ([3, 7, 3] ++ M ++ [4 * (r + 1) + 11, 4 * r + 11]).drop (M.length + 5 - 2) =
      [4 * (r + 1) + 11, 4 * r + 11] := by
    have heq : M.length + 5 - 2 = ([3, 7, 3] ++ M).length := by simp
    rw [heq, List.drop_left]
  have hmid : (([3, 7, 3] ++ M ++ [4 * (r + 1) + 11, 4 * r + 11]).drop 3).take (M.length + 5 - 5) =
      M := by
    simp
  simp only [hge, ↓reduceIte, htake, hdrop, and_self, hmid]

theorem stripOneEx_eq_some_iff {r : ℕ} {L inner : List ℕ} :
    stripOneEx r L = some inner ↔
      L = [3, 7, 3] ++ inner ++ [4 * (r + 1) + 11, 4 * r + 11] := by
  constructor
  · intro h
    unfold stripOneEx at h
    split_ifs at h with h1 h2
    simp only [Option.some.injEq] at h
    rcases h2 with ⟨htake, hdrop⟩
    have hsplit1 : L = L.take 3 ++ L.drop 3 := (List.take_append_drop 3 L).symm
    have hsplit2 : L.drop 3 = (L.drop 3).take (L.length - 5) ++ (L.drop 3).drop (L.length - 5) :=
      (List.take_append_drop (L.length - 5) (L.drop 3)).symm
    have hdrop2 : (L.drop 3).drop (L.length - 5) = L.drop (L.length - 2) := by
      rw [List.drop_drop]; congr 1; omega
    calc
      L = L.take 3 ++ L.drop 3 := hsplit1
      _ = [3, 7, 3] ++ ((L.drop 3).take (L.length - 5) ++ (L.drop 3).drop (L.length - 5)) := by
        rw [htake, ← hsplit2]
      _ = [3, 7, 3] ++ (inner ++ [4 * (r + 1) + 11, 4 * r + 11]) := by
        rw [h, hdrop2, hdrop]
      _ = [3, 7, 3] ++ inner ++ [4 * (r + 1) + 11, 4 * r + 11] := by
        rw [List.append_assoc]
  · rintro rfl
    unfold stripOneEx
    have hlen : ([3, 7, 3] ++ inner ++ [4 * (r + 1) + 11, 4 * r + 11]).length =
        inner.length + 5 := by simp
    rw [hlen]
    have hge : ¬ inner.length + 5 < 5 := by omega
    have htake : ([3, 7, 3] ++ inner ++ [4 * (r + 1) + 11, 4 * r + 11]).take 3 = [3, 7, 3] := by
      simp
    have hdrop :
        ([3, 7, 3] ++ inner ++ [4 * (r + 1) + 11, 4 * r + 11]).drop (inner.length + 5 - 2) =
        [4 * (r + 1) + 11, 4 * r + 11] := by
      have heq : inner.length + 5 - 2 = ([3, 7, 3] ++ inner).length := by simp
      rw [heq, List.drop_left]
    have hmid : (([3, 7, 3] ++ inner ++ [4 * (r + 1) + 11, 4 * r + 11]).drop 3).take
        (inner.length + 5 - 5) = inner := by
      simp
    simp only [hge, ↓reduceIte, htake, hdrop, and_self, hmid]

/-- Repeatedly strip leading `ex` quantifiers from `(r, L)`. -/
@[expose] def stripExLoop : ℕ → ℕ × List ℕ → ℕ × List ℕ
  | 0, st => st
  | fuel + 1, (r, L) =>
    match stripOneEx r L with
    | some L' => stripExLoop fuel (r + 1, L')
    | none => (r, L)

/-- Strip all leading `ex` quantifiers from a formula code list `L` (starting at depth 0). -/
@[expose] def stripEx (L : List ℕ) : ℕ × List ℕ :=
  stripExLoop L.length (0, L)

theorem stripExLoop_zero (st : ℕ × List ℕ) : stripExLoop 0 st = st := rfl

theorem stripExLoop_succ (fuel r : ℕ) (L : List ℕ) :
    stripExLoop (fuel + 1) (r, L) =
      match stripOneEx r L with
      | some L' => stripExLoop fuel (r + 1, L')
      | none => (r, L) := rfl

theorem stripEx_eq (L : List ℕ) : stripEx L = stripExLoop L.length (0, L) := rfl

/-- Every quantifier-free graph formula has a nonempty code list whose first token is not `7`. -/
theorem exists_head_ne_seven_of_isQF {k r : ℕ}
    {ψ : Language.graph.BoundedFormula (Fin k) r} (h : ψ.IsQF) :
    ∃ x rest, ψ.listEncode.map encode = x :: rest ∧ x ≠ 7 := by
  induction h with
  | falsum => exact ⟨4 * r + 11, [], listEncode_map_falsum, by omega⟩
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      obtain ⟨x₁, rfl⟩ := graphTerm_eq_var t₁
      obtain ⟨x₂, rfl⟩ := graphTerm_eq_var t₂
      exact ⟨graphVarTermCode k r x₁, [graphVarTermCode k r x₂], listEncode_map_equal x₁ x₂,
        by unfold graphVarTermCode; omega⟩
    | rel R ts =>
      cases R
      obtain ⟨x₀, hx₀⟩ := graphTerm_eq_var (ts 0)
      obtain ⟨x₁, hx₁⟩ := graphTerm_eq_var (ts 1)
      exact ⟨1, [4 * r + 3, graphVarTermCode k r x₀, graphVarTermCode k r x₁],
        listEncode_map_rel_adj ts hx₀ hx₁, by omega⟩
  | @imp φ₁ φ₂ _ _ _ _ =>
    exact ⟨3, φ₁.listEncode.map encode ++ φ₂.listEncode.map encode,
      listEncode_map_imp φ₁ φ₂, by omega⟩

/-- No quantifier-free graph formula's code list begins with `[3, 7]`. -/
theorem take_two_ne_three_seven_of_isQF {k r : ℕ}
    {ψ : Language.graph.BoundedFormula (Fin k) r} (h : ψ.IsQF) :
    (ψ.listEncode.map encode).take 2 ≠ [3, 7] := by
  cases h with
  | falsum =>
    rw [listEncode_map_falsum]; intro heq; simp at heq
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      obtain ⟨x₁, rfl⟩ := graphTerm_eq_var t₁
      obtain ⟨x₂, rfl⟩ := graphTerm_eq_var t₂
      change ((BoundedFormula.equal (Term.var x₁) (Term.var x₂)).listEncode.map encode).take 2 ≠
        [3, 7]
      rw [listEncode_map_equal]
      intro heq
      have h1 : graphVarTermCode k r x₁ = 3 := by simpa using congrArg (fun l => l.headD 0) heq
      unfold graphVarTermCode at h1; omega
    | rel R ts =>
      cases R
      obtain ⟨x₀, hx₀⟩ := graphTerm_eq_var (ts 0)
      obtain ⟨x₁, hx₁⟩ := graphTerm_eq_var (ts 1)
      change ((BoundedFormula.rel Language.adj ts).listEncode.map encode).take 2 ≠ [3, 7]
      rw [listEncode_map_rel_adj ts hx₀ hx₁]; intro heq; simp at heq
  | @imp φ₁ φ₂ h₁ _ =>
    rw [listEncode_map_imp]
    obtain ⟨x, rest, hx, hne⟩ := exists_head_ne_seven_of_isQF h₁
    rw [hx]
    intro heq
    have h7 : x = 7 := by simpa using congrArg (fun l => l.getD 1 0) heq
    exact hne h7

theorem stripOneEx_none_of_isQF {k r : ℕ} {ψ : Language.graph.BoundedFormula (Fin k) r}
    (h : ψ.IsQF) : stripOneEx r (ψ.listEncode.map encode) = none := by
  cases hs : stripOneEx r (ψ.listEncode.map encode) with
  | none => rfl
  | some inner =>
    exfalso
    have heq := stripOneEx_eq_some_iff.mp hs
    have htake : (ψ.listEncode.map encode).take 2 = [3, 7] := by rw [heq]; simp
    exact take_two_ne_three_seven_of_isQF h htake

theorem stripExLoop_eq_of_isQF {k r : ℕ} {ψ : Language.graph.BoundedFormula (Fin k) r}
    (h : ψ.IsQF) : ∀ fuel, stripExLoop fuel (r, ψ.listEncode.map encode) =
      (r, ψ.listEncode.map encode)
  | 0 => rfl
  | fuel + 1 => by simp [stripExLoop, stripOneEx_none_of_isQF h]

/-- `stripEx` is primitive recursive. -/
theorem primrec_stripOneEx : Primrec (fun p : ℕ × List ℕ => stripOneEx p.1 p.2) := by
  have htake3 : Primrec (fun L : List ℕ => L.take 3) :=
    Primrec.list_take.comp (.const 3) .id
  have hdrop2 : Primrec (fun L : List ℕ => L.drop (L.length - 2)) :=
    Primrec.list_drop.comp (Primrec.nat_sub.comp Primrec.list_length (.const 2)) .id
  have hsuf : Primrec (fun r : ℕ => [4 * (r + 1) + 11, 4 * r + 11]) :=
    Primrec.list_cons.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) (Primrec.succ.comp .id)) (.const 11))
      (Primrec.list_cons.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) .id) (.const 11)) (.const []))
  have hmid : Primrec (fun L : List ℕ => (L.drop 3).take (L.length - 5)) :=
    Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (.const 5))
      (Primrec.list_drop.comp (.const 3) .id)
  refine Primrec.ite (Primrec.nat_lt.comp (Primrec.list_length.comp .snd) (.const 5))
    (.const none) ?_
  refine Primrec.ite
    (PrimrecPred.and (Primrec.eq.comp (htake3.comp .snd) (.const [3, 7, 3]))
      (Primrec.eq.comp (hdrop2.comp .snd) (hsuf.comp .fst)))
    (Primrec.option_some.comp (hmid.comp .snd)) (.const none)

theorem primrec_stripEx : Primrec stripEx := by
  let step : ℕ × List ℕ → ℕ × List ℕ := fun q =>
    match stripOneEx q.1 q.2 with
    | some L' => (q.1 + 1, L')
    | none => q
  have hloop : Primrec (fun p : ℕ × (ℕ × List ℕ) => stripExLoop p.1 p.2) := by
    have hstep : Primrec step := by
      have hg : Primrec₂ (fun (q : ℕ × List ℕ) (L' : List ℕ) => (q.1 + 1, L')) :=
        Primrec₂.pair.comp (Primrec.succ.comp (Primrec.fst.comp .fst)) .snd
      have h1 := Primrec.option_casesOn (o := fun q : ℕ × List ℕ => stripOneEx q.1 q.2)
        (f := id) (g := fun q L' => (q.1 + 1, L')) primrec_stripOneEx .id hg
      exact h1.of_eq fun q => by dsimp only [step]; cases stripOneEx q.1 q.2 <;> simp
    have hiter : ∀ fuel st, stripExLoop fuel st =
        Nat.rec (motive := fun _ => ℕ × List ℕ) st (fun _ acc => step acc) fuel := by
      intro fuel
      induction fuel with
      | zero => intro st; rfl
      | succ n ih =>
        intro ⟨r, L⟩
        have hcomm : ∀ (f : (ℕ × List ℕ) → (ℕ × List ℕ)) k x,
            Nat.rec (motive := fun _ => ℕ × List ℕ) (f x) (fun _ acc => f acc) k =
              f (Nat.rec (motive := fun _ => ℕ × List ℕ) x (fun _ acc => f acc) k) := by
          intro f k
          induction k with
          | zero => intro x; rfl
          | succ k ihk => intro x; dsimp only; rw [ihk]
        simp only [stripExLoop]
        cases h1 : stripOneEx r L with
        | none =>
          have hstep0 : step (r, L) = (r, L) := by simp [step, h1]
          have hfix : ∀ k, Nat.rec (motive := fun _ => ℕ × List ℕ) (r, L)
              (fun _ acc => step acc) k = (r, L) := by
            intro k; induction k with
            | zero => rfl
            | succ k ihk => dsimp only; rw [ihk, hstep0]
          exact (hfix (n + 1)).symm
        | some L' =>
          have hstep1 : step (r, L) = (r + 1, L') := by simp [step, h1]
          dsimp only
          rw [ih (r + 1, L'), ← hstep1, hcomm step n (r, L)]
    have hrec : Primrec (fun p : ℕ × (ℕ × List ℕ) =>
        Nat.rec (motive := fun _ => ℕ × List ℕ) p.2 (fun _ acc => step acc) p.1) := by
      have hh : Primrec₂ (fun (_ : ℕ × (ℕ × List ℕ)) (q : ℕ × (ℕ × List ℕ)) => step q.2) :=
        hstep.comp (Primrec.snd.comp .snd)
      exact Primrec.nat_rec' .fst .snd hh
    exact hrec.of_eq fun p => (hiter p.1 p.2).symm
  exact hloop.comp (Primrec₂.pair.comp Primrec.list_length (Primrec₂.pair.comp (.const 0) .id))

end StripEx

/-! ### 3. Two-stage primitive-recursive quantifier-free tokenizer and evaluator -/

section QFEval

/-- Stage 1 step: consume one atomic/falsum/imp construct from `inp` (at bound-variable depth `r`)
and push its boolean/implication token (`0 = false`, `1 = true`, `2 = imp`) onto `revOut`.
Here `adj : ℕ → ℕ → Bool` is graph adjacency on vertices and `val : ℕ → ℕ` maps `encode x`
(for `x : Fin k ⊕ Fin r`) to a vertex index. -/
@[expose] def tokenizeStep (k r : ℕ) (adj : ℕ → ℕ → Bool) (val : ℕ → ℕ)
    (st : Option (List ℕ × List ℕ)) : Option (List ℕ × List ℕ) :=
  match st with
  | none => none
  | some ([], out) => some ([], out)
  | some (tok :: rest, out) =>
    if tok = 4 * r + 11 then some (rest, 0 :: out)
    else if tok = 3 then some (rest, 2 :: out)
    else if tok = 1 then
      match rest with
      | m :: t₁ :: t₂ :: rest' =>
        if m = 4 * r + 3 then
          match decodeVarTermCode k r t₁, decodeVarTermCode k r t₂ with
          | some u₁, some u₂ =>
            some (rest', (if adj (val u₁) (val u₂) then 1 else 0) :: out)
          | _, _ => none
        else none
      | _ => none
    else
      match rest with
      | t₂ :: rest' =>
        match decodeVarTermCode k r tok, decodeVarTermCode k r t₂ with
        | some u₁, some u₂ =>
          some (rest', (if val u₁ = val u₂ then 1 else 0) :: out)
        | _, _ => none
      | [] => none

/-- Iterate `tokenizeStep` for `steps` iterations using `Nat.rec`. -/
@[expose] def tokenizeIter (k r : ℕ) (adj : ℕ → ℕ → Bool) (val : ℕ → ℕ) (steps : ℕ)
    (st : Option (List ℕ × List ℕ)) : Option (List ℕ × List ℕ) :=
  Nat.rec (motive := fun _ => Option (List ℕ × List ℕ)) st
    (fun _ acc => tokenizeStep k r adj val acc) steps

/-- Run `tokenizeStep` for `L.length` steps, returning the reversed token stream if `inp` is
completely consumed without error. -/
@[expose] def tokenizeQF (k r : ℕ) (adj : ℕ → ℕ → Bool) (val : ℕ → ℕ)
    (L : List ℕ) : Option (List ℕ) :=
  match tokenizeIter k r adj val L.length (some (L, [])) with
  | some ([], revOut) => some revOut
  | _ => none

/-- One stack step of reversed Polish evaluation (`0 = false`, `1 = true`, `2 = imp`). -/
@[expose] def polishStep (acc : Option (List Bool)) (tok : ℕ) : Option (List Bool) :=
  match acc with
  | none => none
  | some stk =>
    if tok = 0 then some (false :: stk)
    else if tok = 1 then some (true :: stk)
    else if tok = 2 then
      match stk with
      | b₁ :: b₂ :: rest => some ((!b₁ || b₂) :: rest)
      | _ => none
    else none

/-- Stage 2: evaluate a reversed Polish prefix stream (`0 = false, 1 = true, 2 = imp`) using a
boolean stack via `List.foldl`. -/
@[expose] def evalPolishRev (revToks : List ℕ) : Option Bool :=
  match revToks.foldl polishStep (some []) with
  | some [b] => some b
  | _ => none

/-- Combined quantifier-free graph formula evaluator on raw code lists `L : List ℕ`. -/
@[expose] def evalQFCodes (k r : ℕ) (adj : ℕ → ℕ → Bool) (val : ℕ → ℕ)
    (L : List ℕ) : Option Bool :=
  (tokenizeQF k r adj val L).bind evalPolishRev

/-- Helper: `tokenizeStep` only ever conses onto `out`, so it commutes with appending a fixed
tail `out₂` to the output accumulator. -/
private theorem tokenizeStep_append_out (k r : ℕ) (adj : ℕ → ℕ → Bool) (val : ℕ → ℕ)
    (st : Option (List ℕ × List ℕ)) (out₂ : List ℕ) :
    tokenizeStep k r adj val (st.map fun p => (p.1, p.2 ++ out₂)) =
      (tokenizeStep k r adj val st).map fun p => (p.1, p.2 ++ out₂) := by
  cases st with
  | none => rfl
  | some p =>
    rcases p with ⟨inp, out₁⟩
    cases inp with
    | nil => rfl
    | cons tok rest =>
      simp only [Option.map_some, tokenizeStep]
      split_ifs
      · rfl
      · rfl
      · cases rest with
        | nil => rfl
        | cons m rs1 =>
          cases rs1 with
          | nil => rfl
          | cons t1 rs2 =>
            cases rs2 with
            | nil => rfl
            | cons t2 rs3 =>
              dsimp only
              split_ifs
              · cases decodeVarTermCode k r t1 <;> cases decodeVarTermCode k r t2 <;> simp
              · rfl
      · cases rest with
        | nil => rfl
        | cons t2 rs' =>
          dsimp only
          cases decodeVarTermCode k r tok <;> cases decodeVarTermCode k r t2 <;> simp

/-- Iterating `tokenizeStep` commutes with appending a fixed tail `out₂` to the output. -/
private theorem tokenizeIter_append_out (k r : ℕ) (adj : ℕ → ℕ → Bool) (val : ℕ → ℕ) :
    ∀ (steps : ℕ) (st : Option (List ℕ × List ℕ)) (out₂ : List ℕ),
      tokenizeIter k r adj val steps (st.map fun p => (p.1, p.2 ++ out₂)) =
        (tokenizeIter k r adj val steps st).map fun p => (p.1, p.2 ++ out₂)
  | 0, _, _ => rfl
  | n + 1, st, out₂ => by
    change tokenizeStep k r adj val
        (tokenizeIter k r adj val n (st.map fun p => (p.1, p.2 ++ out₂))) =
      (tokenizeStep k r adj val (tokenizeIter k r adj val n st)).map
        fun p => (p.1, p.2 ++ out₂)
    rw [tokenizeIter_append_out k r adj val n st out₂, tokenizeStep_append_out]

private theorem tokenizeIter_add (k r : ℕ) (adj : ℕ → ℕ → Bool) (val : ℕ → ℕ)
    (m n : ℕ) (st : Option (List ℕ × List ℕ)) :
    tokenizeIter k r adj val (m + n) st =
      tokenizeIter k r adj val n (tokenizeIter k r adj val m st) := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    change tokenizeStep k r adj val (tokenizeIter k r adj val (m + n) st) =
      tokenizeStep k r adj val (tokenizeIter k r adj val n (tokenizeIter k r adj val m st))
    rw [ihn]

private theorem tokenizeIter_succ_comm (k r : ℕ) (adj : ℕ → ℕ → Bool) (val : ℕ → ℕ)
    (n : ℕ) (st : Option (List ℕ × List ℕ)) :
    tokenizeIter k r adj val n (tokenizeStep k r adj val st) =
      tokenizeIter k r adj val (n + 1) st := by
  have h := tokenizeIter_add k r adj val 1 n st
  have h1 : tokenizeIter k r adj val 1 st = tokenizeStep k r adj val st := rfl
  rw [h1, Nat.add_comm] at h
  exact h.symm

/-- Exact step-count of `tokenizeStep` on a quantifier-free graph formula. -/
private def qfAtomCount {k r : ℕ} : Language.graph.BoundedFormula (Fin k) r → ℕ
  | .falsum => 1
  | .equal _ _ => 1
  | .rel _ _ => 1
  | .imp φ₁ φ₂ => 1 + qfAtomCount φ₁ + qfAtomCount φ₂
  | .all _ => 0

private theorem qfAtomCount_le_length {k r : ℕ} {ψ : Language.graph.BoundedFormula (Fin k) r}
    (h : ψ.IsQF) : qfAtomCount ψ ≤ (ψ.listEncode.map encode).length := by
  induction h with
  | falsum => simp [qfAtomCount, BoundedFormula.listEncode]
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      change qfAtomCount (BoundedFormula.equal t₁ t₂) ≤
        ((BoundedFormula.equal t₁ t₂).listEncode.map encode).length
      simp [qfAtomCount, BoundedFormula.listEncode]
    | rel R ts =>
      cases R
      change qfAtomCount (BoundedFormula.rel Language.adj ts) ≤
        ((BoundedFormula.rel Language.adj ts).listEncode.map encode).length
      simp [qfAtomCount, BoundedFormula.listEncode]
  | imp _ _ ih1 ih2 =>
    simp only [qfAtomCount, BoundedFormula.listEncode, List.cons_append, List.map_cons,
      List.map_append, List.length_cons, List.length_append]
    omega

/-- `tokenizeStep` applied `qfAtomCount ψ` times on `ψ.listEncode.map encode ++ suffix` produces
`suffix` and prepends a reversed Polish token stream `toks` evaluating to `ψ.Realize`. -/
private theorem tokenize_of_isQF {k r : ℕ} {G : SimpleGraph ℕ}
    (adj : ℕ → ℕ → Bool) (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (a : Fin k → ℕ) (xs : Fin r → ℕ)
    (val : ℕ → ℕ) (hval : ∀ x : Fin k ⊕ Fin r, val (encode x) = Sum.elim a xs x)
    {ψ : Language.graph.BoundedFormula (Fin k) r} (h : ψ.IsQF) :
    ∃ (toks : List ℕ) (b : Bool),
      (b = true ↔ @BoundedFormula.Realize _ ℕ G.structure (Fin k) r ψ a xs) ∧
      (∀ (suffix out : List ℕ),
        tokenizeIter k r adj val (qfAtomCount ψ)
            (some (ψ.listEncode.map encode ++ suffix, out)) =
          some (suffix, toks ++ out)) ∧
      (∀ (stk : List Bool),
        toks.foldl polishStep (some stk) = some (b :: stk)) := by
  have h1step : ∀ st, tokenizeIter k r adj val 1 st = tokenizeStep k r adj val st := fun _ => rfl
  induction h with
  | falsum =>
    refine ⟨[0], false, by simp [BoundedFormula.Realize], fun suffix out => ?_, fun stk => ?_⟩
    · rw [listEncode_map_falsum]
      change tokenizeStep k r adj val (some ([4 * r + 11] ++ suffix, out)) = some (suffix, 0 :: out)
      simp [tokenizeStep]
    · simp [polishStep]
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      obtain ⟨x₁, rfl⟩ := graphTerm_eq_var t₁
      obtain ⟨x₂, rfl⟩ := graphTerm_eq_var t₂
      let b : Bool := decide (val (encode x₁) = val (encode x₂))
      refine ⟨[if b then 1 else 0], b, ?_, fun suffix out => ?_, fun stk => ?_⟩
      · simp only [b, decide_eq_true_eq, hval x₁, hval x₂]
        change Sum.elim a xs x₁ = Sum.elim a xs x₂ ↔
          @BoundedFormula.Realize _ ℕ G.structure (Fin k) r
            (BoundedFormula.equal (Term.var x₁) (Term.var x₂)) a xs
        simp [BoundedFormula.Realize]
      · have hne1 : graphVarTermCode k r x₁ ≠ 4 * r + 11 := by unfold graphVarTermCode; omega
        have hne2 : graphVarTermCode k r x₁ ≠ 3 := by unfold graphVarTermCode; omega
        have hne3 : graphVarTermCode k r x₁ ≠ 1 := by unfold graphVarTermCode; omega
        change tokenizeIter k r adj val 1
            (some ((BoundedFormula.equal (Term.var x₁) (Term.var x₂)).listEncode.map encode ++
              suffix, out)) = some (suffix, [if b then 1 else 0] ++ out)
        rw [listEncode_map_equal, h1step]
        simp only [List.cons_append, List.nil_append, tokenizeStep,
          hne1, hne2, hne3, ↓reduceIte, decodeVarTermCode_graphVarTermCode, b, decide_eq_true_eq]
      · cases b <;> simp [polishStep]
    | rel R ts =>
      cases R
      obtain ⟨x₀, hx₀⟩ := graphTerm_eq_var (ts 0)
      obtain ⟨x₁, hx₁⟩ := graphTerm_eq_var (ts 1)
      let b : Bool := adj (val (encode x₀)) (val (encode x₁))
      refine ⟨[if b then 1 else 0], b, ?_, fun suffix out => ?_, fun stk => ?_⟩
      · simp only [b, hval x₀, hval x₁, hadj]
        change G.Adj (Sum.elim a xs x₀) (Sum.elim a xs x₁) ↔
          @BoundedFormula.Realize _ ℕ G.structure (Fin k) r
            (BoundedFormula.rel Language.adj ts) a xs
        let _ : Language.graph.Structure ℕ := G.structure
        simp only [BoundedFormula.Realize]
        have hts : (fun i : Fin 2 => (ts i).realize (Sum.elim a xs)) =
            ![Sum.elim a xs x₀, Sum.elim a xs x₁] := by
          ext ⟨i, hi⟩
          match i with
          | 0 => simp [hx₀]
          | 1 => simp [hx₁]
        rw [hts]
        rfl
      · have hne1 : (1 : ℕ) ≠ 4 * r + 11 := by omega
        have hne2 : (1 : ℕ) ≠ 3 := by omega
        change tokenizeIter k r adj val 1
            (some ((BoundedFormula.rel Language.adj ts).listEncode.map encode ++ suffix, out)) =
          some (suffix, [if b then 1 else 0] ++ out)
        rw [listEncode_map_rel_adj ts hx₀ hx₁, h1step]
        simp only [List.cons_append, List.nil_append, tokenizeStep,
          hne1, hne2, ↓reduceIte, decodeVarTermCode_graphVarTermCode, b]
      · cases b <;> simp [polishStep]
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨toks₁, b₁, hb₁, hstep₁, hfold₁⟩ := ih₁
    obtain ⟨toks₂, b₂, hb₂, hstep₂, hfold₂⟩ := ih₂
    refine ⟨toks₂ ++ toks₁ ++ [2], (!b₁ || b₂), ?_, fun suffix out => ?_, fun stk => ?_⟩
    · simp only [BoundedFormula.realize_imp, ← hb₁, ← hb₂]
      cases b₁ <;> cases b₂ <;> simp
    · have hne1 : (3 : ℕ) ≠ 4 * r + 11 := by omega
      have hcount : qfAtomCount (φ₁.imp φ₂) = 1 + qfAtomCount φ₁ + qfAtomCount φ₂ := rfl
      rw [hcount, tokenizeIter_add, tokenizeIter_add]
      have hs0 : tokenizeIter k r adj val 1
            (some ((φ₁.imp φ₂).listEncode.map encode ++ suffix, out)) =
          some (φ₁.listEncode.map encode ++ (φ₂.listEncode.map encode ++ suffix), 2 :: out) := by
        rw [listEncode_map_imp, h1step]
        simp only [List.cons_append, List.append_assoc, tokenizeStep, hne1, ↓reduceIte]
      rw [hs0, hstep₁ _ (2 :: out), hstep₂ suffix (toks₁ ++ (2 :: out))]
      simp [List.append_assoc]
    · rw [List.foldl_append, List.foldl_append, hfold₂, hfold₁]
      simp [polishStep]

/-- Soundness & completeness of `evalQFCodes` on every quantifier-free graph formula. -/
theorem evalQFCodes_of_isQF {k r : ℕ} {G : SimpleGraph ℕ}
    (adj : ℕ → ℕ → Bool) (hadj : ∀ u v, adj u v = true ↔ G.Adj u v)
    (a : Fin k → ℕ) (xs : Fin r → ℕ)
    (val : ℕ → ℕ) (hval : ∀ x : Fin k ⊕ Fin r, val (encode x) = Sum.elim a xs x)
    {ψ : Language.graph.BoundedFormula (Fin k) r} (h : ψ.IsQF) :
    ∃ b : Bool,
      evalQFCodes k r adj val (ψ.listEncode.map encode) = some b ∧
      (b = true ↔ @BoundedFormula.Realize _ ℕ G.structure (Fin k) r ψ a xs) := by
  obtain ⟨toks, b, hb, hstep, hfold⟩ := tokenize_of_isQF adj hadj a xs val hval h
  have hle := qfAtomCount_le_length h
  have hfix : ∀ (d : ℕ) (out : List ℕ),
      tokenizeIter k r adj val d (some (([] : List ℕ), out)) = some ([], out) := by
    intro d out
    induction d with
    | zero => rfl
    | succ d ihd =>
      change tokenizeStep k r adj val (tokenizeIter k r adj val d (some ([], out))) = some ([], out)
      rw [ihd]; rfl
  have htok : tokenizeQF k r adj val (ψ.listEncode.map encode) = some toks := by
    unfold tokenizeQF
    have hsplit : (ψ.listEncode.map encode).length =
        qfAtomCount ψ + ((ψ.listEncode.map encode).length - qfAtomCount ψ) := by omega
    rw [hsplit, tokenizeIter_add]
    have h1 := hstep [] []
    simp only [List.append_nil] at h1
    rw [h1, hfix]
  refine ⟨b, ?_, hb⟩
  unfold evalQFCodes
  rw [htok]
  simp only [Option.bind_some, evalPolishRev, (hfold [])]

/-- Conversely, if `evalQFCodes k r adj val L = some b`, then `L` is the exact code list of some
quantifier-free graph formula `ψ : Language.graph.BoundedFormula (Fin k) r`. -/
theorem exists_isQF_of_evalQFCodes_eq_some {k r : ℕ} (adj : ℕ → ℕ → Bool) (val : ℕ → ℕ)
    {L : List ℕ} {b : Bool} (h : evalQFCodes k r adj val L = some b) :
    ∃ ψ : Language.graph.BoundedFormula (Fin k) r,
      ψ.IsQF ∧ ψ.listEncode.map encode = L := by
  unfold evalQFCodes at h
  cases htok : tokenizeQF k r adj val L with
  | none => simp [htok] at h
  | some revToks =>
    simp only [htok, Option.bind_some] at h
    unfold tokenizeQF at htok
    cases hrec : tokenizeIter k r adj val L.length (some (L, [])) with
    | none => simp [hrec] at htok
    | some p =>
      rcases p with ⟨rem, out⟩
      cases rem with
      | cons _ _ => simp [hrec] at htok
      | nil =>
        simp only [hrec, Option.some.injEq] at htok
        subst htok
        let Item := Option {ψ : Language.graph.BoundedFormula (Fin k) r // ψ.IsQF}
        let itemCodes : Item → List ℕ
          | none => [3]
          | some ⟨ψ, _⟩ => ψ.listEncode.map encode
        let itemKind : Item → ℕ
          | none => 2
          | some _ => 0
        have hiter_none : ∀ m, tokenizeIter k r adj val m none = none := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            change tokenizeStep k r adj val (tokenizeIter k r adj val m none) = none
            rw [ihm]; rfl
        have hparse : ∀ (steps : ℕ) (inp rev : List ℕ),
            tokenizeIter k r adj val steps (some (inp, [])) = some ([], rev) →
            ∃ items : List Item,
              items.flatMap itemCodes = inp ∧
              items.reverse.map itemKind = rev.map fun t => if t = 2 then 2 else 0 := by
          intro steps
          induction steps with
          | zero =>
            intro inp rev hr
            cases hr
            exact ⟨[], rfl, rfl⟩
          | succ n ih =>
            intro inp rev hr
            rw [← tokenizeIter_succ_comm] at hr
            cases inp with
            | nil =>
              simp only [tokenizeStep] at hr
              exact ih [] rev hr
            | cons tok rest =>
              have hpeel : ∀ (rest' : List ℕ) (t : ℕ),
                  tokenizeIter k r adj val n (some (rest', [t])) = some ([], rev) →
                  ∃ rev', rev = rev' ++ [t] ∧
                    tokenizeIter k r adj val n (some (rest', [])) = some ([], rev') := by
                intro rest' t h1
                have h2 := tokenizeIter_append_out k r adj val n (some (rest', [])) [t]
                simp only [Option.map_some, List.nil_append] at h2
                rw [h2] at h1
                cases h3 : tokenizeIter k r adj val n (some (rest', [])) with
                | none => simp [h3] at h1
                | some q =>
                  rcases q with ⟨q1, q2⟩
                  simp only [h3, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
                  rcases h1 with ⟨rfl, rfl⟩
                  exact ⟨q2, rfl, rfl⟩
              unfold tokenizeStep at hr
              by_cases h1 : tok = 4 * r + 11
              · simp only [h1, ↓reduceIte] at hr
                obtain ⟨rev', rfl, hsub⟩ := hpeel rest 0 hr
                obtain ⟨items, hflat, hkind⟩ := ih rest rev' hsub
                refine ⟨some ⟨.falsum, BoundedFormula.IsQF.falsum⟩ :: items, ?_, ?_⟩
                · simp only [List.flatMap_cons, itemCodes, listEncode_map_falsum, h1, hflat,
                    List.cons_append, List.nil_append]
                · simp [itemKind, hkind]
              · simp only [h1, ↓reduceIte] at hr
                by_cases h2 : tok = 3
                · simp only [h2, ↓reduceIte] at hr
                  obtain ⟨rev', rfl, hsub⟩ := hpeel rest 2 hr
                  obtain ⟨items, hflat, hkind⟩ := ih rest rev' hsub
                  refine ⟨none :: items, ?_, ?_⟩
                  · simp [itemCodes, h2, hflat]
                  · simp [itemKind, hkind]
                · simp only [h2, ↓reduceIte] at hr
                  by_cases h3 : tok = 1
                  · simp only [h3, ↓reduceIte] at hr
                    cases rest with
                    | nil => rw [hiter_none] at hr; cases hr
                    | cons m rs1 =>
                      cases rs1 with
                      | nil => rw [hiter_none] at hr; cases hr
                      | cons t1 rs2 =>
                        cases rs2 with
                        | nil => rw [hiter_none] at hr; cases hr
                        | cons t2 rs3 =>
                          by_cases hm : m = 4 * r + 3
                          · simp only [hm, ↓reduceIte] at hr
                            cases hd1 : decodeVarTermCode k r t1 with
                            | none => simp only [hd1] at hr; rw [hiter_none] at hr; cases hr
                            | some u1 =>
                              cases hd2 : decodeVarTermCode k r t2 with
                              | none => simp only [hd1, hd2] at hr; rw [hiter_none] at hr; cases hr
                              | some u2 =>
                                simp only [hd1, hd2] at hr
                                obtain ⟨x1, _, rfl⟩ := decodeVarTermCode_eq_some_iff.mp hd1
                                obtain ⟨x2, _, rfl⟩ := decodeVarTermCode_eq_some_iff.mp hd2
                                let bval := if adj (val u1) (val u2) then 1 else 0
                                obtain ⟨rev', rfl, hsub⟩ := hpeel rs3 bval hr
                                obtain ⟨items, hflat, hkind⟩ := ih rs3 rev' hsub
                                let φ : Language.graph.BoundedFormula (Fin k) r :=
                                  BoundedFormula.rel Language.adj ![Term.var x1, Term.var x2]
                                refine ⟨some ⟨φ, (BoundedFormula.IsAtomic.rel _ _).isQF⟩ :: items,
                                  ?_, ?_⟩
                                · have hφ := listEncode_map_rel_adj (k := k) (r := r)
                                    ![Term.var x1, Term.var x2] rfl rfl
                                  simp only [List.flatMap_cons, itemCodes, φ, hφ, h3, hm, hflat,
                                    List.cons_append, List.nil_append]
                                · have hne2 : bval ≠ 2 := by
                                    dsimp only [bval]; cases adj (val u1) (val u2) <;> decide
                                  simp [itemKind, hkind, hne2]
                          · simp only [hm, ↓reduceIte] at hr; rw [hiter_none] at hr; cases hr
                  · simp only [h3, ↓reduceIte] at hr
                    cases rest with
                    | nil => rw [hiter_none] at hr; cases hr
                    | cons t2 rs' =>
                      cases hd1 : decodeVarTermCode k r tok with
                      | none => simp only [hd1] at hr; rw [hiter_none] at hr; cases hr
                      | some u1 =>
                        cases hd2 : decodeVarTermCode k r t2 with
                        | none => simp only [hd1, hd2] at hr; rw [hiter_none] at hr; cases hr
                        | some u2 =>
                          simp only [hd1, hd2] at hr
                          obtain ⟨x1, _, rfl⟩ := decodeVarTermCode_eq_some_iff.mp hd1
                          obtain ⟨x2, _, rfl⟩ := decodeVarTermCode_eq_some_iff.mp hd2
                          let bval := if val u1 = val u2 then 1 else 0
                          obtain ⟨rev', rfl, hsub⟩ := hpeel rs' bval hr
                          obtain ⟨items, hflat, hkind⟩ := ih rs' rev' hsub
                          let φ : Language.graph.BoundedFormula (Fin k) r :=
                            BoundedFormula.equal (Term.var x1) (Term.var x2)
                          refine ⟨some ⟨φ, (BoundedFormula.IsAtomic.equal _ _).isQF⟩ :: items,
                            ?_, ?_⟩
                          · simp only [List.flatMap_cons, itemCodes, φ, listEncode_map_equal,
                              hflat, List.cons_append, List.nil_append]
                          · have hne2 : bval ≠ 2 := by
                              dsimp only [bval]; by_cases hEq : val u1 = val u2 <;> simp [hEq]
                            simp [itemKind, hkind, hne2]
        obtain ⟨items, hflat, hkind⟩ := hparse L.length L out hrec
        let formStep : Option (List {ψ : Language.graph.BoundedFormula (Fin k) r // ψ.IsQF}) →
            Item → Option (List {ψ : Language.graph.BoundedFormula (Fin k) r // ψ.IsQF}) :=
          fun acc it =>
            match acc with
            | none => none
            | some stk =>
              match it with
              | some p => some (p :: stk)
              | none =>
                match stk with
                | ⟨ψ₁, h₁⟩ :: ⟨ψ₂, h₂⟩ :: rest => some (⟨ψ₁.imp ψ₂, h₁.imp h₂⟩ :: rest)
                | _ => none
        have hsync : ∀ (its : List Item) (ts : List ℕ)
            (fstk : List {ψ : Language.graph.BoundedFormula (Fin k) r // ψ.IsQF})
            (bstk : List Bool),
            its.map itemKind = ts.map (fun t => if t = 2 then 2 else 0) →
            fstk.length = bstk.length →
            ∀ bfin : List Bool, ts.foldl polishStep (some bstk) = some bfin →
            ∃ ffin : List {ψ : Language.graph.BoundedFormula (Fin k) r // ψ.IsQF},
              its.foldl formStep (some fstk) = some ffin ∧
              ffin.length = bfin.length ∧
              ffin.flatMap (fun p => p.1.listEncode.map encode) =
                its.reverse.flatMap itemCodes ++
                  fstk.flatMap (fun p => p.1.listEncode.map encode) := by
          intro its
          induction its with
          | nil =>
            intro ts fstk bstk hmap hlen bfin hbf
            cases ts with
            | nil =>
              simp only [List.foldl_nil, Option.some.injEq] at hbf
              subst hbf
              exact ⟨fstk, rfl, hlen, rfl⟩
            | cons _ _ => simp at hmap
          | cons it its' ih =>
            intro ts fstk bstk hmap hlen bfin hbf
            cases ts with
            | nil => simp at hmap
            | cons t ts' =>
              simp only [List.map_cons, List.cons.injEq] at hmap
              rcases hmap with ⟨ht, hmap'⟩
              simp only [List.foldl_cons] at hbf ⊢
              cases it with
              | some p =>
                simp only [itemKind] at ht
                have htne2 : t ≠ 2 := by intro heq; simp [heq] at ht
                have hbst :
                    polishStep (some bstk) t = some ((if t = 0 then false else true) :: bstk) ∨
                    polishStep (some bstk) t = none := by
                  dsimp only [polishStep]
                  by_cases h0 : t = 0
                  · left; simp [h0]
                  · by_cases h1 : t = 1
                    · left; simp [h1]
                    · right; simp [h0, h1, htne2]
                rcases hbst with hb1 | hb1
                · rw [hb1] at hbf
                  obtain ⟨ffin, hff, hflen, hflat'⟩ :=
                    ih ts' (p :: fstk) _ hmap' (by simp [hlen]) bfin hbf
                  refine ⟨ffin, hff, hflen, ?_⟩
                  rw [hflat']
                  simp [itemCodes]
                · rw [hb1] at hbf
                  have hnone : ∀ l : List ℕ, l.foldl polishStep none = none := by
                    intro l; induction l with | nil => rfl | cons _ _ ih' => exact ih'
                  rw [hnone] at hbf; cases hbf
              | none =>
                simp only [itemKind] at ht
                have ht2 : t = 2 := by by_contra hne; simp [hne] at ht
                subst ht2
                cases bstk with
                | nil =>
                  simp only [polishStep, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff] at hbf
                  have hnone : ∀ l : List ℕ, l.foldl polishStep none = none := by
                    intro l; induction l with | nil => rfl | cons _ _ ih' => exact ih'
                  rw [hnone] at hbf; cases hbf
                | cons b₁ bs1 =>
                  cases bs1 with
                  | nil =>
                    simp only [polishStep, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff] at hbf
                    have hnone : ∀ l : List ℕ, l.foldl polishStep none = none := by
                      intro l; induction l with | nil => rfl | cons _ _ ih' => exact ih'
                    rw [hnone] at hbf; cases hbf
                  | cons b₂ bs2 =>
                    cases fstk with
                    | nil => simp at hlen
                    | cons p₁ fs1 =>
                      cases fs1 with
                      | nil => simp at hlen
                      | cons p₂ fs2 =>
                        simp only [polishStep, OfNat.ofNat_ne_zero, ↓reduceIte,
                          Nat.reduceEqDiff] at hbf
                        obtain ⟨ffin, hff, hflen, hflat'⟩ :=
                          ih ts' (⟨p₁.1.imp p₂.1, p₁.2.imp p₂.2⟩ :: fs2) ((!b₁ || b₂) :: bs2)
                            hmap' (by simp at hlen; simp; omega) bfin hbf
                        refine ⟨ffin, hff, hflen, ?_⟩
                        rw [hflat']
                        simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons,
                          List.flatMap_nil, List.append_nil, itemCodes, listEncode_map_imp,
                          List.cons_append, List.nil_append, List.append_assoc]
        have h' : (match out.foldl polishStep (some []) with | some [b] => some b | _ => none) =
            some b := h
        cases hbf : out.foldl polishStep (some []) with
        | none => rw [hbf] at h'; cases h'
        | some bfin =>
          cases bfin with
          | nil => rw [hbf] at h'; cases h'
          | cons b0 brest =>
            cases brest with
            | cons _ _ => rw [hbf] at h'; cases h'
            | nil =>
              obtain ⟨ffin, _, hflen, hflat'⟩ :=
                hsync items.reverse out [] [] hkind rfl [b0] hbf
              cases ffin with
              | nil => simp at hflen
              | cons p frest =>
                cases frest with
                | cons _ _ => simp at hflen
                | nil =>
                  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    List.reverse_reverse] at hflat'
                  exact ⟨p.1, p.2, hflat'.trans hflat⟩

/-- Primitive recursiveness of `evalPolishRev`. -/
theorem primrec_evalPolishRev : Primrec evalPolishRev := by
  have hstep : Primrec₂ polishStep := by
    have hpop : Primrec (fun stk : List Bool =>
        match stk with
        | b₁ :: b₂ :: rest => some ((!b₁ || b₂) :: rest)
        | _ => none) := by
      have h1 : Primrec (fun stk : List Bool =>
          if 2 ≤ stk.length then
            some ((!(stk.headD false) || (stk.tail.headD false)) :: stk.drop 2)
          else none) := by
        have hhd : Primrec (fun l : List Bool => l.headD false) :=
          (Primrec.option_getD.comp Primrec.list_head? (.const false)).of_eq fun l => by
            cases l <;> rfl
        have htl : Primrec (fun l : List Bool => l.tail) := Primrec.list_tail
        have hlen : Primrec (fun l : List Bool => l.length) := Primrec.list_length
        have hdrop2 : Primrec (fun l : List Bool => l.drop 2) :=
          Primrec.list_drop.comp (.const 2) .id
        have hb : Primrec (fun l : List Bool => !(l.headD false) || (l.tail.headD false)) :=
          Primrec.or.comp (Primrec.not.comp hhd) (hhd.comp htl)
        exact Primrec.ite (Primrec.nat_le.comp (.const 2) hlen)
          (Primrec.option_some.comp (Primrec.list_cons.comp hb hdrop2)) (.const none)
      exact h1.of_eq fun stk => by
        cases stk with
        | nil => rfl
        | cons b₁ rs =>
          cases rs with
          | nil => rfl
          | cons b₂ rs' => rfl
    have hinner : Primrec₂ (fun (p : Option (List Bool) × ℕ) (stk : List Bool) =>
        if p.2 = 0 then some (false :: stk)
        else if p.2 = 1 then some (true :: stk)
        else if p.2 = 2 then
          match stk with
          | b₁ :: b₂ :: rest => some ((!b₁ || b₂) :: rest)
          | _ => none
        else none) :=
      Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .fst) (.const 0))
        (Primrec.option_some.comp (Primrec.list_cons.comp (.const false) .snd))
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .fst) (.const 1))
          (Primrec.option_some.comp (Primrec.list_cons.comp (.const true) .snd))
          (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .fst) (.const 2))
            (hpop.comp .snd) (.const none)))
    have hopt := Primrec.option_casesOn .fst (.const none) hinner
    exact Primrec.of_eq hopt fun ⟨acc, tok⟩ => by cases acc <;> rfl
  have hfold : Primrec (fun revToks : List ℕ => revToks.foldl polishStep (some [])) := by
    have hfstep : Primrec₂ (fun (_ : List ℕ) (p : Option (List Bool) × ℕ) => polishStep p.1 p.2) :=
      hstep.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
    exact Primrec.list_foldl .id (.const (some [])) hfstep
  have hcheck : Primrec (fun acc : Option (List Bool) =>
      match acc with
      | some [b] => some b
      | _ => none) := by
    have hhd : Primrec (fun l : List Bool => l.headD false) :=
      (Primrec.option_getD.comp Primrec.list_head? (.const false)).of_eq fun l => by
        cases l <;> rfl
    have hg : Primrec₂ (fun (_ : Option (List Bool)) (stk : List Bool) =>
        if stk.length = 1 then some (stk.headD false) else none) :=
      Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp .snd) (.const 1))
        (Primrec.option_some.comp (hhd.comp .snd)) (.const none)
    have h1 := Primrec.option_casesOn (o := id) (f := fun _ => (none : Option Bool))
      (g := fun (_ : Option (List Bool)) (stk : List Bool) =>
        if stk.length = 1 then some (stk.headD false) else none)
      .id (.const none) hg
    exact h1.of_eq fun acc => by
      cases acc with
      | none => rfl
      | some stk =>
        cases stk with
        | nil => rfl
        | cons b rs => cases rs <;> rfl
  exact hcheck.comp hfold

/-- Primitive recursiveness of `evalQFCodes` parameterized by a primitive-recursive adjacency
predicate `adj` and assignment `val` on any `Primcodable` parameter type `α`. -/
theorem primrec_evalQFCodes {α : Type*} [Primcodable α] (k : ℕ)
    {rFn : α → ℕ} (hr : Primrec rFn)
    {adjFn : α → ℕ → ℕ → Bool} (hadj : Primrec fun p : α × ℕ × ℕ => adjFn p.1 p.2.1 p.2.2)
    {valFn : α → ℕ → ℕ} (hval : Primrec fun p : α × ℕ => valFn p.1 p.2)
    {LFn : α → List ℕ} (hL : Primrec LFn) :
    Primrec fun a : α => evalQFCodes k (rFn a) (adjFn a) (valFn a) (LFn a) := by
  have hdec := primrec_decodeVarTermCode k
  have hstep : Primrec fun p : α × Option (List ℕ × List ℕ) =>
      tokenizeStep k (rFn p.1) (adjFn p.1) (valFn p.1) p.2 := by
    have hnth : ∀ i : ℕ, Primrec (fun l : List ℕ => l.getD i 0) := fun i => by
      have : Primrec (fun l : List ℕ => (l[i]?).getD 0) :=
        Primrec.option_getD.comp (Primrec.list_getElem?.comp .id (.const i)) (.const 0)
      exact this.of_eq fun l => by simp [List.getD_eq_getElem?_getD]
    let bodyFn : (α × Option (List ℕ × List ℕ)) → (List ℕ × List ℕ) →
        Option (List ℕ × List ℕ) := fun p q =>
      let a := p.1; let r := rFn a; let inp := q.1; let out := q.2
      if inp.length = 0 then some ([], out)
      else
        let tok := inp.getD 0 0
        if tok = 4 * r + 11 then some (inp.drop 1, 0 :: out)
        else if tok = 3 then some (inp.drop 1, 2 :: out)
        else if tok = 1 then
          if 4 ≤ inp.length then
            if inp.getD 1 0 = 4 * r + 3 then
              match decodeVarTermCode k r (inp.getD 2 0),
                  decodeVarTermCode k r (inp.getD 3 0) with
              | some u₁, some u₂ =>
                some (inp.drop 4, (if adjFn a (valFn a u₁) (valFn a u₂) then 1 else 0) :: out)
              | _, _ => none
            else none
          else none
        else
          if 2 ≤ inp.length then
            match decodeVarTermCode k r tok, decodeVarTermCode k r (inp.getD 1 0) with
            | some u₁, some u₂ =>
              some (inp.drop 2, (if valFn a u₁ = valFn a u₂ then 1 else 0) :: out)
            | _, _ => none
          else none
    have hbody : Primrec₂ bodyFn := by
      let aP : Primrec (fun q : (α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ) => q.1.1) :=
        Primrec.fst.comp .fst
      let rP : Primrec (fun q : (α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
          rFn q.1.1) := hr.comp aP
      let inpP : Primrec (fun q : (α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ) => q.2.1) :=
        Primrec.fst.comp .snd
      let outP : Primrec (fun q : (α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ) => q.2.2) :=
        Primrec.snd.comp .snd
      let tok0 := (hnth 0).comp inpP
      let tok1 := (hnth 1).comp inpP
      let tok2 := (hnth 2).comp inpP
      let tok3 := (hnth 3).comp inpP
      have hrelBranch : Primrec fun q : (α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
          match decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 2 0),
              decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 3 0) with
          | some u₁, some u₂ =>
            some (q.2.1.drop 4,
              (if adjFn q.1.1 (valFn q.1.1 u₁) (valFn q.1.1 u₂) then 1 else 0) :: q.2.2)
          | _, _ => none := by
        have hd1 := hdec.comp (Primrec₂.pair.comp rP tok2)
        have hd2 := hdec.comp (Primrec₂.pair.comp rP tok3)
        have hg2 : Primrec₂ (fun (p : ((α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × ℕ)
            (u₂ : ℕ) =>
            some (p.1.2.1.drop 4,
              (if adjFn p.1.1.1 (valFn p.1.1.1 p.2) (valFn p.1.1.1 u₂) then 1 else 0) ::
                p.1.2.2)) :=
          Primrec.option_some.comp (Primrec₂.pair.comp
            (Primrec.list_drop.comp (.const 4) (inpP.comp (Primrec.fst.comp .fst)))
            (Primrec.list_cons.comp
              (Primrec.ite
                (Primrec.eq.comp
                  (hadj.comp (Primrec₂.pair.comp (aP.comp (Primrec.fst.comp .fst))
                    (Primrec₂.pair.comp
                      (hval.comp (Primrec₂.pair.comp (aP.comp (Primrec.fst.comp .fst))
                        (Primrec.snd.comp .fst)))
                      (hval.comp (Primrec₂.pair.comp (aP.comp (Primrec.fst.comp .fst)) .snd)))))
                  (.const true))
                (.const 1) (.const 0))
              (outP.comp (Primrec.fst.comp .fst))))
        have hinner2 := Primrec.option_casesOn (hd2.comp .fst) (.const none) hg2
        have hg1 : Primrec₂ (fun (q : (α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ))
            (u₁ : ℕ) =>
            match decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 3 0) with
            | some u₂ =>
              some (q.2.1.drop 4,
                (if adjFn q.1.1 (valFn q.1.1 u₁) (valFn q.1.1 u₂) then 1 else 0) :: q.2.2)
            | none => none) :=
          hinner2.of_eq fun ⟨q, u₁⟩ => by
            dsimp only
            cases decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 3 0) <;> rfl
        have houter := Primrec.option_casesOn hd1 (.const none) hg1
        exact houter.of_eq fun q => by
          dsimp only
          cases decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 2 0) with
          | none => rfl
          | some _ => cases decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 3 0) <;> rfl
      have heqBranch : Primrec fun q : (α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
          match decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 0 0),
              decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 1 0) with
          | some u₁, some u₂ =>
            some (q.2.1.drop 2,
              (if valFn q.1.1 u₁ = valFn q.1.1 u₂ then 1 else 0) :: q.2.2)
          | _, _ => none := by
        have hd1 := hdec.comp (Primrec₂.pair.comp rP tok0)
        have hd2 := hdec.comp (Primrec₂.pair.comp rP tok1)
        have hg2 : Primrec₂ (fun (p : ((α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × ℕ)
            (u₂ : ℕ) =>
            some (p.1.2.1.drop 2,
              (if valFn p.1.1.1 p.2 = valFn p.1.1.1 u₂ then 1 else 0) :: p.1.2.2)) :=
          Primrec.option_some.comp (Primrec₂.pair.comp
            (Primrec.list_drop.comp (.const 2) (inpP.comp (Primrec.fst.comp .fst)))
            (Primrec.list_cons.comp
              (Primrec.ite
                (Primrec.eq.comp
                  (hval.comp (Primrec₂.pair.comp (aP.comp (Primrec.fst.comp .fst))
                    (Primrec.snd.comp .fst)))
                  (hval.comp (Primrec₂.pair.comp (aP.comp (Primrec.fst.comp .fst)) .snd)))
                (.const 1) (.const 0))
              (outP.comp (Primrec.fst.comp .fst))))
        have hinner2 := Primrec.option_casesOn (hd2.comp .fst) (.const none) hg2
        have hg1 : Primrec₂ (fun (q : (α × Option (List ℕ × List ℕ)) × (List ℕ × List ℕ))
            (u₁ : ℕ) =>
            match decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 1 0) with
            | some u₂ =>
              some (q.2.1.drop 2,
                (if valFn q.1.1 u₁ = valFn q.1.1 u₂ then 1 else 0) :: q.2.2)
            | none => none) :=
          hinner2.of_eq fun ⟨q, u₁⟩ => by
            dsimp only
            cases decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 1 0) <;> rfl
        have houter := Primrec.option_casesOn hd1 (.const none) hg1
        exact houter.of_eq fun q => by
          dsimp only
          cases decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 0 0) with
          | none => rfl
          | some _ => cases decodeVarTermCode k (rFn q.1.1) (q.2.1.getD 1 0) <;> rfl
      refine Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp inpP) (.const 0))
        (Primrec.option_some.comp (Primrec₂.pair.comp (.const []) outP)) ?_
      refine Primrec.ite
        (Primrec.eq.comp tok0
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) rP) (.const 11)))
        (Primrec.option_some.comp (Primrec₂.pair.comp
          (Primrec.list_drop.comp (.const 1) inpP) (Primrec.list_cons.comp (.const 0) outP))) ?_
      refine Primrec.ite (Primrec.eq.comp tok0 (.const 3))
        (Primrec.option_some.comp (Primrec₂.pair.comp
          (Primrec.list_drop.comp (.const 1) inpP) (Primrec.list_cons.comp (.const 2) outP))) ?_
      refine Primrec.ite (Primrec.eq.comp tok0 (.const 1)) ?_ ?_
      · refine Primrec.ite (Primrec.nat_le.comp (.const 4) (Primrec.list_length.comp inpP)) ?_
          (.const none)
        exact Primrec.ite
          (Primrec.eq.comp tok1
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) rP) (.const 3)))
          hrelBranch (.const none)
      · exact Primrec.ite (Primrec.nat_le.comp (.const 2) (Primrec.list_length.comp inpP))
          heqBranch (.const none)
    have hopt := Primrec.option_casesOn (o := fun p : α × Option (List ℕ × List ℕ) => p.2)
      (f := fun _ => (none : Option (List ℕ × List ℕ))) (g := bodyFn) .snd (.const none) hbody
    exact hopt.of_eq fun ⟨a, st⟩ => by
      cases st with
      | none => rfl
      | some p =>
        rcases p with ⟨inp, out⟩
        cases inp with
        | nil => rfl
        | cons tok rest =>
          dsimp only [bodyFn, tokenizeStep]
          simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero]
          by_cases h1 : tok = 4 * rFn a + 11
          · simp [h1]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : tok = 3
            · simp [h2]
            · simp only [h2, ↓reduceIte]
              by_cases h3 : tok = 1
              · simp only [h3, ↓reduceIte]
                cases rest with
                | nil => simp
                | cons m rs1 =>
                  cases rs1 with
                  | nil => simp
                  | cons t1 rs2 =>
                    cases rs2 with
                    | nil => simp
                    | cons t2 rs3 =>
                      have h4 : 4 ≤ (rs3.length + 1 + 1 + 1) + 1 := by omega
                      simp only [List.length_cons, h4, ↓reduceIte, List.getD_cons_succ,
                        List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
                      rfl
              · simp only [h3, ↓reduceIte]
                cases rest with
                | nil => simp
                | cons t2 rs' =>
                  have h2l : 2 ≤ rs'.length + 1 + 1 := by omega
                  simp only [List.length_cons, h2l, ↓reduceIte, List.getD_cons_succ,
                    List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
                  rfl
  have hrec : Primrec fun a : α =>
      tokenizeIter k (rFn a) (adjFn a) (valFn a) (LFn a).length (some (LFn a, [])) := by
    have hh : Primrec₂ (fun (a : α) (q : ℕ × Option (List ℕ × List ℕ)) =>
        tokenizeStep k (rFn a) (adjFn a) (valFn a) q.2) :=
      hstep.comp (Primrec₂.pair.comp .fst (Primrec.snd.comp .snd))
    exact Primrec.nat_rec' (Primrec.list_length.comp hL)
      (Primrec.option_some.comp (Primrec₂.pair.comp hL (.const []))) hh
  have htok : Primrec fun a : α => tokenizeQF k (rFn a) (adjFn a) (valFn a) (LFn a) := by
    have hextract : Primrec fun st : Option (List ℕ × List ℕ) =>
        match st with
        | some ([], revOut) => some revOut
        | _ => none := by
      have hg : Primrec₂ (fun (_ : Option (List ℕ × List ℕ)) (p : List ℕ × List ℕ) =>
          if p.1.length = 0 then some p.2 else none) :=
        Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp .snd)) (.const 0))
          (Primrec.option_some.comp (Primrec.snd.comp .snd)) (.const none)
      have h1 := Primrec.option_casesOn .id (.const none) hg
      exact h1.of_eq fun st => by
        cases st with
        | none => rfl
        | some p => rcases p with ⟨l, r⟩; cases l <;> rfl
    exact hextract.comp hrec
  exact Primrec.option_bind htok (primrec_evalPolishRev.comp .snd)

end QFEval

end Papers.arxiv_2512_09832

