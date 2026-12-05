module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Kamiński, "Definable sets in
   Skolem arithmetic", arXiv:2510.02062 (v1), https://arxiv.org/abs/2510.02062v1. Original paper
   copyright (c) 2025 Łukasz Kamiński, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02062.CodeCombinators

import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.ModelTheory.Decidability.EffectiveProof

/-!
# Recursion-Theoretic Computability and Decidability of Skolem Arithmetic

Completes the recursion-theoretic computability of the semiskolemian formula compiler
(`\label{thm:main}`, "Furthermore, given a formula `Φ` of Skolem arithmetic, the semiskolemian
representation of the set defined by `Φ` is computable") and the recursion-theoretic decidability
of Skolem arithmetic `skolemTheory` in Łukasz Kamiński's *Definable sets in
Skolem arithmetic* (`arXiv:2510.02062v1`, `skolem.tex`, lines 190–196, 437–460).

## Main declarations

- `compileFormulaCode`, `computable_compileFormulaCode`, `relabelSumInrFormulaCode`,
  `compileOpenFormulaCode`, `computable_compileOpenFormulaCode`,
  `encodeSemiskolem_compileBoundedFormula`, `encodeSemiskolem_compileFormula`: total binary
  computable (`Computable₂`) Gödel-code compilers matching `compileBoundedFormula` and
  `compileFormula` on all encoded `mulLanguage` formulas.
- `skolem_definable_iff_semiskolemian`, `skolem_compile_correct`: packaged Theorem 2 combining
  the definability characterization with
  `Computable₂ compileFormulaCode`, `Computable₂ compileOpenFormulaCode`, and exact syntactic
  compilation.
- `decideSentenceCode`, `computable_decideSentenceCode`, `decideSentenceCode_encodeSentence`,
  `skolemTheory_isDecidable`, `skolemTheory_isRE`, `not_isUndecidable_skolemTheory`: Theorem 4
  proving `skolemTheory.IsDecidable`
  (`ComputablePred skolemTheory.consequenceCodes`).
- `existsSquareSelfSentence`, `decideSentence_existsSquareSelfSentence_true`,
  `forallExistsSquareSentence`, `decideSentence_forallExistsSquareSentence_false`,
  `exists_decidable_and_undecidable_satisfiable_mulTheory`: concrete non-vacuity and separation
  witnesses in `mulLanguage`.

## Source correspondence

Corresponds to `skolem.tex` (`arXiv:2510.02062v1`):
- Definable sets — Main Theorem (`\label{thm:main}`, lines 190–196):
  `compileFormulaCode`, `computable_compileFormulaCode`, `relabelSumInrFormulaCode`,
  `compileOpenFormulaCode`, `computable_compileOpenFormulaCode`,
  `encodeSemiskolem_compileBoundedFormula`, `encodeSemiskolem_compileFormula`,
  `skolem_definable_iff_semiskolemian`, `skolem_compile_correct`.
- Conclusion — Decidability of Skolem arithmetic (`\label{thm:dec}`, lines 437–460):
  `decideSentenceCode`, `computable_decideSentenceCode`, `decideSentenceCode_encodeSentence`,
  `skolemTheory_isDecidable`, `skolemTheory_isRE`, `not_isUndecidable_skolemTheory`,
  `exists_decidable_and_undecidable_satisfiable_mulTheory`.

## Formalization Notes

None in this module (builds on `CodeCombinators.lean` and the repaired `IsCorrectMatching` and
`projLastSkolemPresentation` combinators in `Closure.lean` and `Compiler.lean`; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2510_02062

open FirstOrder FirstOrder.Language
open scoped Papers.arxiv_2510_02062

/-! ## Section 1: Computability of the Formula Compiler (Theorem 2) -/

section ComputableCompiler

private lemma lt_allCode_sub_one (c : ℕ) : c + 1 < allCode c := by
  rw [allCode_def]
  have h := Nat.unpair_add_le (Nat.pair 4 c)
  rw [Nat.unpair_pair] at h
  omega

/-- Total Gödel-code compiler taking a scope dimension `d` and a `mulLanguage` formula code `c` to
the encoded `SemiskolemPresentation` of its semiskolemian representation. -/
noncomputable def compileFormulaCode (d c : ℕ) : List (List ℕ × ℕ) :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => []
  | 1 => compileTermEqCode body.unpair.1 body.unpair.2
  | 3 =>
    let r₁ := if _ : body.unpair.1 < c then compileFormulaCode d body.unpair.1 else []
    let r₂ := if _ : body.unpair.2 < c then compileFormulaCode d body.unpair.2 else []
    complSemiskolemCode r₁ ++ r₂
  | 4 =>
    let r := if _ : body < c then compileFormulaCode (d + 1) body else []
    complSemiskolemCode (projLastSemiskolemCode d (complSemiskolemCode r))
  | _ => []
termination_by c

private noncomputable def compileDiagAux (m d : ℕ) : List (List ℕ × ℕ) :=
  if d ≤ m then
    let c := m - d
    let body := c.unpair.2
    match c.unpair.1 with
    | 0 => []
    | 1 => compileTermEqCode body.unpair.1 body.unpair.2
    | 3 =>
      let r₁ := if _ : d + body.unpair.1 < m then compileDiagAux (d + body.unpair.1) d else []
      let r₂ := if _ : d + body.unpair.2 < m then compileDiagAux (d + body.unpair.2) d else []
      complSemiskolemCode r₁ ++ r₂
    | 4 =>
      let r := if _ : (d + 1) + body < m then compileDiagAux ((d + 1) + body) (d + 1) else []
      complSemiskolemCode (projLastSemiskolemCode d (complSemiskolemCode r))
    | _ => []
  else []
termination_by m

private lemma compileDiagAux_eq (m d : ℕ) :
    compileDiagAux m d = if d ≤ m then compileFormulaCode d (m - d) else [] := by
  induction m using Nat.strong_induction_on generalizing d with
  | ind m ih =>
    conv_lhs => rw [compileDiagAux]
    by_cases hdm : d ≤ m
    · simp only [hdm, ↓reduceIte]
      set c := m - d
      conv_rhs => rw [compileFormulaCode]
      dsimp only
      rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _
      · rfl
      · rfl
      · rfl
      · have hce : c = impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
          rw [impCode_def, Nat.pair_unpair]; exact (Nat.pair_unpair c).symm.trans (by rw [htag])
        have hlt₁ : c.unpair.2.unpair.1 < c := lt_of_lt_of_eq (lt_impCode_left _ _) hce.symm
        have hlt₂ : c.unpair.2.unpair.2 < c := lt_of_lt_of_eq (lt_impCode_right _ _) hce.symm
        have hm₁ : d + c.unpair.2.unpair.1 < m := by omega
        have hm₂ : d + c.unpair.2.unpair.2 < m := by omega
        simp only [hm₁, hm₂, hlt₁, hlt₂, ↓reduceDIte]
        rw [ih _ hm₁ d, ih _ hm₂ d]
        simp
      · have hce : c = allCode c.unpair.2 :=
          (Nat.pair_unpair c).symm.trans (by rw [htag]; rfl)
        have hlt : c.unpair.2 < c := lt_of_lt_of_eq (lt_allCode _) hce.symm
        have hlt1 : c.unpair.2 + 1 < c := lt_of_lt_of_eq (lt_allCode_sub_one _) hce.symm
        have hm' : (d + 1) + c.unpair.2 < m := by omega
        simp only [hm', hlt, ↓reduceDIte]
        rw [ih _ hm' (d + 1)]
        simp
      · rfl
    · simp [hdm]

private noncomputable def compileDiagRow (m : ℕ) : List (List (List ℕ × ℕ)) :=
  (List.range (m + 1)).map (compileDiagAux m)

private lemma compileDiagRow_getD (m k idx : ℕ) :
    ((List.range m).map compileDiagRow)[k]?.elim [] (fun row ↦ row.getD idx []) =
      if k < m then if idx ≤ k then compileDiagAux k idx else [] else [] := by
  by_cases hk : k < m
  · simp only [hk, ↓reduceIte, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.elim_some, compileDiagRow]
    by_cases hidx : idx ≤ k
    · have hlt : idx < k + 1 := Nat.lt_succ_of_le hidx
      simp [hidx, List.getD_eq_getElem?_getD, hlt]
    · simp [hidx, List.getD_eq_getElem?_getD]
  · simp [hk]

/-- `compileFormulaCode` is binary computable (`Computable₂`). -/
theorem computable_compileFormulaCode : Computable₂ compileFormulaCode := by
  let P := List (List ℕ × ℕ)
  let Row := List P
  let Hist := List Row
  have hlookup : Primrec fun x : Hist × (ℕ × ℕ) ↦
      (x.1[x.2.1]?).elim ([] : P) (fun row ↦ row.getD x.2.2 []) :=
    (Primrec.option_casesOn
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const ([] : P))
      ((Primrec.list_getD ([] : P)).comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂).of_eq
      fun ⟨hist, k, d⟩ ↦ by cases hist[k]? <;> rfl
  have hm : Primrec fun p : Hist × ℕ ↦ p.1.length := Primrec.list_length.comp Primrec.fst
  have hd : Primrec fun p : Hist × ℕ ↦ p.2 := Primrec.snd
  have hc : Primrec fun p : Hist × ℕ ↦ p.1.length - p.2 := Primrec.nat_sub.comp hm hd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hc)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heqBr : Computable fun p : Hist × ℕ ↦
      compileTermEqCode (p.1.length - p.2).unpair.2.unpair.1
        (p.1.length - p.2).unpair.2.unpair.2 :=
    computable_compileTermEqCode.comp hb1.to_comp hb2.to_comp
  have himpBr : Computable fun p : Hist × ℕ ↦
      complSemiskolemCode
        ((p.1[p.2 + (p.1.length - p.2).unpair.2.unpair.1]?).elim [] (fun r ↦ r.getD p.2 [])) ++
        (p.1[p.2 + (p.1.length - p.2).unpair.2.unpair.2]?).elim [] (fun r ↦ r.getD p.2 []) :=
    Primrec.list_append.to_comp.comp
      (computable_complSemiskolemCode.comp
        (hlookup.comp (Primrec.fst.pair ((Primrec.nat_add.comp hd hb1).pair hd))).to_comp)
      (hlookup.comp (Primrec.fst.pair ((Primrec.nat_add.comp hd hb2).pair hd))).to_comp
  have hallBr : Computable fun p : Hist × ℕ ↦
      complSemiskolemCode (projLastSemiskolemCode p.2
        (complSemiskolemCode
          ((p.1[(p.2 + 1) + (p.1.length - p.2).unpair.2]?).elim []
            (fun r ↦ r.getD (p.2 + 1) [])))) :=
    computable_complSemiskolemCode.comp
      (computable_projLastSemiskolemCode.comp hd.to_comp
        (computable_complSemiskolemCode.comp
          (hlookup.comp (Primrec.fst.pair
            ((Primrec.nat_add.comp (Primrec.succ.comp hd) hbody).pair
              (Primrec.succ.comp hd)))).to_comp))
  let cellFn : Hist × ℕ → P := fun p ↦
    let hist := p.1; let d := p.2
    if d ≤ hist.length then
      let c := hist.length - d
      if c.unpair.1 = 0 then ([] : P)
      else if c.unpair.1 = 1 then compileTermEqCode c.unpair.2.unpair.1 c.unpair.2.unpair.2
      else if c.unpair.1 = 3 then
        complSemiskolemCode
          ((hist[d + c.unpair.2.unpair.1]?).elim [] (fun r ↦ r.getD d [])) ++
          (hist[d + c.unpair.2.unpair.2]?).elim [] (fun r ↦ r.getD d [])
      else if c.unpair.1 = 4 then
        complSemiskolemCode (projLastSemiskolemCode d
          (complSemiskolemCode
            ((hist[(d + 1) + c.unpair.2]?).elim [] (fun r ↦ r.getD (d + 1) []))))
      else []
    else []
  have hcell : Computable₂ fun (hist : Hist) (d : ℕ) ↦ cellFn (hist, d) := by
    have hcell1 : Computable cellFn :=
      (Computable.cond (Primrec.nat_le.decide.comp hd hm).to_comp
        (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 0)).to_comp
          (Computable.const [])
          (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 1)).to_comp heqBr
            (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 3)).to_comp himpBr
              (Computable.cond (Primrec.eq.decide.comp htag (Primrec.const 4)).to_comp hallBr
                (Computable.const [])))))
        (Computable.const [])).of_eq fun ⟨hist, d⟩ ↦ by
        dsimp only [cellFn]
        by_cases hdm : d ≤ hist.length
        · simp only [hdm, ↓reduceIte, decide_true, Bool.cond_true]
          set c := hist.length - d
          by_cases h0 : c.unpair.1 = 0
          · simp [h0]
          · by_cases h1 : c.unpair.1 = 1
            · simp [h1]
            · by_cases h3 : c.unpair.1 = 3
              · simp [h3]
              · by_cases h4 : c.unpair.1 = 4 <;> simp [h0, h1, h3, h4]
        · simp [hdm]
    exact hcell1.to₂
  have hrowStep : Computable fun hist : Hist ↦
      some ((List.range (hist.length + 1)).map fun d ↦ cellFn (hist, d)) :=
    Computable.option_some.comp
      (Computable.list_map
        (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)).to_comp hcell)
  have hdiagRow : Computable compileDiagRow := by
    refine ((Computable.nat_strong_rec (fun (_ : Unit) (m : ℕ) ↦ compileDiagRow m)
      (hrowStep.comp Computable.snd).to₂ fun _ m ↦ ?_).comp
      (Computable.const ()) Computable.id)
    simp only [Option.some.injEq]
    rw [compileDiagRow]
    change List.map (fun d ↦ cellFn ((List.range m).map compileDiagRow, d))
        (List.range (((List.range m).map compileDiagRow).length + 1)) =
      List.map (compileDiagAux m) (List.range (m + 1))
    rw [List.length_map, List.length_range]
    refine List.map_congr_left fun d hd_mem ↦ ?_
    have hdm : d ≤ m := Nat.le_of_lt_succ (List.mem_range.mp hd_mem)
    dsimp only [cellFn]
    simp only [List.length_map, List.length_range, hdm, ↓reduceIte]
    conv_rhs => rw [compileDiagAux]
    simp only [hdm, ↓reduceIte]
    rcases h : (m - d).unpair.1 with _ | _ | _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · simp only [↓reduceIte]
      change complSemiskolemCode
            (((List.range m).map compileDiagRow)[d + (m - d).unpair.2.unpair.1]?.elim []
              (fun r ↦ r.getD d [])) ++
          (((List.range m).map compileDiagRow)[d + (m - d).unpair.2.unpair.2]?.elim []
            (fun r ↦ r.getD d [])) =
        complSemiskolemCode
            (if _ : d + (m - d).unpair.2.unpair.1 < m then
              compileDiagAux (d + (m - d).unpair.2.unpair.1) d else []) ++
          (if _ : d + (m - d).unpair.2.unpair.2 < m then
            compileDiagAux (d + (m - d).unpair.2.unpair.2) d else [])
      rw [compileDiagRow_getD, compileDiagRow_getD]
      simp only [Nat.le_add_right, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [↓reduceIte]
      change complSemiskolemCode (projLastSemiskolemCode d (complSemiskolemCode
          (((List.range m).map compileDiagRow)[(d + 1) + (m - d).unpair.2]?.elim []
            (fun r ↦ r.getD (d + 1) [])))) =
        complSemiskolemCode (projLastSemiskolemCode d (complSemiskolemCode
          (if _ : (d + 1) + (m - d).unpair.2 < m then
            compileDiagAux ((d + 1) + (m - d).unpair.2) (d + 1) else [])))
      rw [compileDiagRow_getD]
      simp only [Nat.le_add_right, ↓reduceIte]
      split_ifs <;> rfl
    · rfl
  have hmain : Computable fun p : ℕ × ℕ ↦ compileFormulaCode p.1 p.2 := by
    refine ((Primrec.list_getD ([] : P)).to_comp.comp
      (hdiagRow.comp (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd))
      Computable.fst).of_eq fun ⟨d, c⟩ ↦ ?_
    have hlt : d < d + c + 1 := by omega
    dsimp only
    simp only [compileDiagRow, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt, Option.map_some, Option.getD_some, compileDiagAux_eq,
      Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  exact hmain.to₂

/-- `compileFormulaCode` computes the exact encoded `SemiskolemPresentation` produced by
`compileBoundedFormula` on every bounded `mulLanguage` formula `φ`. -/
@[simp, grind =] theorem encodeSemiskolem_compileBoundedFormula {d : ℕ}
    (φ : mulLanguage.BoundedFormula Empty d) :
    compileFormulaCode d (encodeBoundedFormula φ) =
      encodeSemiskolem (compileBoundedFormula φ) := by
  induction φ with
  | falsum =>
    rw [encodeBoundedFormula_falsum, compileBoundedFormula_falsum, encodeSemiskolem_nil,
      compileFormulaCode, falsumCode_def]; simp
  | equal t₁ t₂ =>
    change compileFormulaCode _ (encodeBoundedFormula (t₁.bdEqual t₂)) =
      encodeSemiskolem (compileBoundedFormula (t₁.bdEqual t₂))
    rw [encodeBoundedFormula_bdEqual, compileBoundedFormula_equal, encodeSemiskolem_compileTermEq,
      compileFormulaCode, equalCode_def]; simp
  | rel R _ => exact Empty.elim R
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have hlt₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have hlt₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    rw [encodeBoundedFormula_imp, compileBoundedFormula_imp, encodeSemiskolem_append,
      encodeSemiskolem_complSemiskolemPresentation, ← ih₁, ← ih₂, compileFormulaCode]
    have htag : (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)).unpair.1 = 3 := by
      rw [impCode_def]; simp
    have hb₁ : (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)).unpair.2.unpair.1 =
        encodeBoundedFormula φ₁ := by rw [impCode_def]; simp
    have hb₂ : (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)).unpair.2.unpair.2 =
        encodeBoundedFormula φ₂ := by rw [impCode_def]; simp
    simp only [htag, hb₁, hb₂, hlt₁, hlt₂, ↓reduceDIte]
  | @all k ψ ih =>
    have hlt := lt_allCode (encodeBoundedFormula ψ)
    rw [encodeBoundedFormula_all, compileBoundedFormula_all,
      encodeSemiskolem_complSemiskolemPresentation,
      encodeSemiskolem_projLastSemiskolemPresentation,
      encodeSemiskolem_complSemiskolemPresentation, ← ih, compileFormulaCode]
    have htag : (allCode (encodeBoundedFormula ψ)).unpair.1 = 4 := by rw [allCode_def]; simp
    have hb : (allCode (encodeBoundedFormula ψ)).unpair.2 = encodeBoundedFormula ψ := by
      rw [allCode_def]; simp
    simp only [htag, hb, hlt, ↓reduceDIte]

/-- Gödel-code relabeling of a `mulLanguage` term code along `BoundedFormula.relabelAux Sum.inr` in
scope `d`: free variables `2 * i` become `2 * i + 1`, and bound variables `2 * j + 1` shift to
`2 * (d + j) + 1`. -/
def relabelSumInrTermCode (d c : ℕ) : ℕ :=
  match c.unpair.1 with
  | 0 =>
    let v := c.unpair.2
    if v % 2 = 0 then varCode (v + 1) else varCode (2 * (d + v / 2) + 1)
  | 1 =>
    let body := c.unpair.2
    let n := body.unpair.1
    let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    funcCode n f
      (Encodable.encode (l.map fun x ↦ if _ : x < c then relabelSumInrTermCode d x else 0))
  | _ => c
termination_by c

private lemma primrec₂_relabelSumInrTermCode : Primrec₂ relabelSumInrTermCode := by
  have hd : Primrec fun p : ℕ × List ℕ ↦ p.1 := Primrec.fst
  have hlen : Primrec fun p : ℕ × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hvar := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hbody (Primrec.const 2)) (Primrec.const 0))
    (primrec_varCode.comp (Primrec.succ.comp hbody))
    (primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp hd (Primrec.nat_div.comp hbody (Primrec.const 2))))))
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap := Primrec.list_map hl
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hfunc := primrec_funcCode.comp ((hn.pair hf).pair (Primrec.encode.comp hmap))
  have hstep : Primrec₂ fun (d : ℕ) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 0 then
        if hist.length.unpair.2 % 2 = 0 then varCode (hist.length.unpair.2 + 1)
        else varCode (2 * (d + hist.length.unpair.2 / 2) + 1)
      else if hist.length.unpair.1 = 1 then
        funcCode hist.length.unpair.2.unpair.1 hist.length.unpair.2.unpair.2.unpair.1
          (Encodable.encode ((Denumerable.ofNat (List ℕ)
            hist.length.unpair.2.unpair.2.unpair.2).map fun x ↦ hist.getD x 0))
      else hist.length) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvar
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfunc hlen))).to₂
  refine Primrec.nat_strong_rec relabelSumInrTermCode hstep fun d c ↦ ?_
  conv_rhs => rw [relabelSumInrTermCode]
  simp only [Option.some.injEq, List.length_map, List.length_range]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 2; refine List.map_congr_left fun x _ ↦ ?_
    by_cases hx : x < c <;> simp [hx, List.getD_eq_getElem?_getD]
  · simp

private lemma relabelSumInrTermCode_encodeTerm {d k : ℕ}
    (t : mulLanguage.Term ((Fin d) ⊕ Fin k)) :
    relabelSumInrTermCode d (encodeTerm t) =
      encodeTerm (t.relabel (BoundedFormula.relabelAux (Sum.inr : Fin d → Empty ⊕ Fin d) k)) := by
  induction t with
  | var x =>
    rw [relabelSumInrTermCode]
    rcases x with i | j
    · have henc : encodeTerm (L := mulLanguage) (α := (Fin d) ⊕ Fin k) (Term.var (Sum.inl i)) =
          Nat.pair 0 (2 * i.val) := by rw [encodeTerm_var, varCode_def]; rfl
      rw [henc, Nat.unpair_pair]
      simp only [Nat.mul_mod_right, ↓reduceIte, BoundedFormula.relabelAux, Function.comp_apply,
        Sum.map_inl, Equiv.sumAssoc_apply_inl_inr, Term.relabel, encodeTerm_var]
      rfl
    · have henc : encodeTerm (L := mulLanguage) (α := (Fin d) ⊕ Fin k) (Term.var (Sum.inr j)) =
          Nat.pair 0 (2 * j.val + 1) := by rw [encodeTerm_var, varCode_def]; rfl
      rw [henc, Nat.unpair_pair]
      have hmod : (2 * j.val + 1) % 2 = 1 := by omega
      have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
      simp only [hmod, one_ne_zero, ↓reduceIte, hdiv, BoundedFormula.relabelAux,
        Function.comp_apply, Sum.map_inr, id_eq, Equiv.sumAssoc_apply_inr,
        finSumFinEquiv_apply_right, Term.relabel, encodeTerm_var]
      rfl
  | func f ts ih =>
    rw [relabelSumInrTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, Term.relabel, encodeTerm_func]
    congr 2; rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < encodeTerm (Term.func f ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [encodeTerm_func, funcCode_def] at hlt
    simp only [Function.comp_apply, hlt, ↓reduceDIte, ih i]

/-- Gödel-code relabeling of a `mulLanguage.Formula (Fin d)` code into the corresponding
`mulLanguage.BoundedFormula Empty d` code. -/
def relabelSumInrFormulaCode (d c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (relabelSumInrTermCode d body.unpair.1) (relabelSumInrTermCode d body.unpair.2)
  | 3 => impCode
      (if _ : body.unpair.1 < c then relabelSumInrFormulaCode d body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then relabelSumInrFormulaCode d body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then relabelSumInrFormulaCode d body else 0)
  | _ => c
termination_by c

/-- `relabelSumInrFormulaCode` is binary primitive recursive. -/
theorem primrec₂_relabelSumInrFormulaCode : Primrec₂ relabelSumInrFormulaCode := by
  have hd : Primrec fun p : ℕ × List ℕ ↦ p.1 := Primrec.fst
  have hlen : Primrec fun p : ℕ × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heq := primrec₂_equalCode.comp
    (primrec₂_relabelSumInrTermCode.comp hd hb1)
    (primrec₂_relabelSumInrTermCode.comp hd hb2)
  have himp := primrec₂_impCode.comp
    ((Primrec.list_getD 0).comp Primrec.snd hb1)
    ((Primrec.list_getD 0).comp Primrec.snd hb2)
  have hall := primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd hbody)
  have hstep : Primrec₂ fun (d : ℕ) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 0 then hist.length
        else if hist.length.unpair.1 = 1 then
          equalCode (relabelSumInrTermCode d hist.length.unpair.2.unpair.1)
            (relabelSumInrTermCode d hist.length.unpair.2.unpair.2)
        else if hist.length.unpair.1 = 3 then
          impCode (hist.getD hist.length.unpair.2.unpair.1 0)
            (hist.getD hist.length.unpair.2.unpair.2 0)
        else if hist.length.unpair.1 = 4 then
          allCode (hist.getD hist.length.unpair.2 0)
        else hist.length) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hlen
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heq
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himp
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hall hlen))))).to₂
  refine Primrec.nat_strong_rec relabelSumInrFormulaCode hstep fun d c ↦ ?_
  conv_rhs => rw [relabelSumInrFormulaCode]
  simp only [Option.some.injEq, List.length_map, List.length_range]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte]
  · by_cases h1 : c.unpair.2.unpair.1 < c <;> by_cases h2 : c.unpair.2.unpair.2 < c <;>
      simp [h1, h2, List.getD_eq_getElem?_getD]
  · by_cases h1 : c.unpair.2 < c <;> simp [h1, List.getD_eq_getElem?_getD]

/-- `relabelSumInrFormulaCode` commutes with `BoundedFormula.relabel Sum.inr` and
`encodeBoundedFormula`. -/
@[simp, grind =] theorem relabelSumInrFormulaCode_encodeBoundedFormula {d k : ℕ}
    (ψ : mulLanguage.BoundedFormula (Fin d) k) :
    relabelSumInrFormulaCode d (encodeBoundedFormula ψ) =
      encodeBoundedFormula (ψ.relabel (Sum.inr : Fin d → Empty ⊕ Fin d)) := by
  induction ψ with
  | falsum =>
    rw [encodeBoundedFormula_falsum, BoundedFormula.relabel_falsum, encodeBoundedFormula_falsum,
      relabelSumInrFormulaCode, falsumCode_def]; simp
  | equal t₁ t₂ =>
    rw [encodeBoundedFormula_equal, BoundedFormula.relabel, BoundedFormula.mapTermRel,
      encodeBoundedFormula_equal, ← relabelSumInrTermCode_encodeTerm,
      ← relabelSumInrTermCode_encodeTerm, relabelSumInrFormulaCode, equalCode_def]; simp
  | rel R _ => exact Empty.elim R
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    have hlt₁ := lt_impCode_left (encodeBoundedFormula ψ₁) (encodeBoundedFormula ψ₂)
    have hlt₂ := lt_impCode_right (encodeBoundedFormula ψ₁) (encodeBoundedFormula ψ₂)
    rw [encodeBoundedFormula_imp, BoundedFormula.relabel_imp, encodeBoundedFormula_imp,
      ← ih₁, ← ih₂, relabelSumInrFormulaCode]
    have htag : (impCode (encodeBoundedFormula ψ₁) (encodeBoundedFormula ψ₂)).unpair.1 = 3 := by
      rw [impCode_def]; simp
    have hb₁ : (impCode (encodeBoundedFormula ψ₁) (encodeBoundedFormula ψ₂)).unpair.2.unpair.1 =
        encodeBoundedFormula ψ₁ := by rw [impCode_def]; simp
    have hb₂ : (impCode (encodeBoundedFormula ψ₁) (encodeBoundedFormula ψ₂)).unpair.2.unpair.2 =
        encodeBoundedFormula ψ₂ := by rw [impCode_def]; simp
    simp only [htag, hb₁, hb₂, hlt₁, hlt₂, ↓reduceDIte]
  | all ψ ih =>
    have hlt := lt_allCode (encodeBoundedFormula ψ)
    rw [encodeBoundedFormula_all, BoundedFormula.relabel_all, encodeBoundedFormula_all,
      ← ih, relabelSumInrFormulaCode]
    have htag : (allCode (encodeBoundedFormula ψ)).unpair.1 = 4 := by rw [allCode_def]; simp
    have hb : (allCode (encodeBoundedFormula ψ)).unpair.2 = encodeBoundedFormula ψ := by
      rw [allCode_def]; simp
    simp only [htag, hb, hlt, ↓reduceDIte]

/-- Total computable Gödel-code compiler for open `mulLanguage.Formula (Fin d)` formulas. -/
noncomputable def compileOpenFormulaCode (d c : ℕ) : List (List ℕ × ℕ) :=
  compileFormulaCode d (relabelSumInrFormulaCode d c)

lemma compileOpenFormulaCode_def (d c : ℕ) :
    compileOpenFormulaCode d c = compileFormulaCode d (relabelSumInrFormulaCode d c) := by rfl

/-- `compileOpenFormulaCode` is binary computable (`Computable₂`). -/
theorem computable_compileOpenFormulaCode : Computable₂ compileOpenFormulaCode :=
  (computable_compileFormulaCode.comp Computable.fst
    primrec₂_relabelSumInrFormulaCode.to_comp).to₂

/-- `compileOpenFormulaCode` computes the exact encoded `SemiskolemPresentation` produced by
`compileFormula` on every `mulLanguage` formula `φ : mulLanguage.Formula (Fin d)`. -/
@[simp, grind =] theorem encodeSemiskolem_compileFormula {d : ℕ}
    (φ : mulLanguage.Formula (Fin d)) :
    compileOpenFormulaCode d (encodeFormula φ) = encodeSemiskolem (compileFormula φ) := by
  rw [compileOpenFormulaCode_def, encodeFormula_def, relabelSumInrFormulaCode_encodeBoundedFormula,
    encodeSemiskolem_compileBoundedFormula, compileFormula_def]

/-- **Main Characterization Theorem** (`\label{thm:main}`, first statement): a subset
$S \subseteq (\mathbb{N}_+)^d$ is parameter-free definable in Skolem arithmetic (`mulLanguage` on
`ℕ+`) if and only if $S$ is semiskolemian. -/
theorem skolem_definable_iff_semiskolemian {d : ℕ} (S : Set (Fin d → ℕ+)) :
    (∅ : Set ℕ+).Definable mulLanguage S ↔ IsSemiskolemian S :=
  definable_iff_isSemiskolemian S

/-- **Main Effective Compilation Theorem** (`\label{thm:main}`, "Furthermore" clause):
`compileFormula` produces a well-formed semiskolemian presentation evaluating to the exact set
defined by `φ`, and its Gödel-code representation is computed by the binary computable function
`compileOpenFormulaCode` (and `compileFormulaCode` on `BoundedFormula Empty d`). -/
theorem skolem_compile_correct :
    Computable₂ compileFormulaCode ∧ Computable₂ compileOpenFormulaCode ∧
      ∀ (d : ℕ) (φ : mulLanguage.Formula (Fin d)),
        SemiskolemPresentation.IsWellFormed (compileFormula φ) ∧
        SemiskolemPresentation.eval (compileFormula φ) = {w : Fin d → ℕ+ | φ.Realize w} ∧
        compileOpenFormulaCode d (encodeFormula φ) = encodeSemiskolem (compileFormula φ) :=
  ⟨computable_compileFormulaCode, computable_compileOpenFormulaCode, fun _ φ ↦
    ⟨isWellFormed_compileFormula φ, eval_compileFormula φ, encodeSemiskolem_compileFormula φ⟩⟩

end ComputableCompiler

/-! ## Section 2: Decidability of Skolem Arithmetic (Theorem 4) -/

section SkolemDecidability

/-- Total Gödel-code Boolean evaluator for `mulLanguage` sentences checking whether the compiled
semiskolemian presentation contains a clause-free disjunct (`P.1 = []`). -/
noncomputable def decideSentenceCode (c : ℕ) : Bool :=
  (compileFormulaCode 0 c).any fun P ↦ P.1.isEmpty

lemma decideSentenceCode_def (c : ℕ) :
    decideSentenceCode c = (compileFormulaCode 0 c).any fun P ↦ P.1.isEmpty := by rfl

/-- `decideSentenceCode` is a total computable function on `ℕ`. -/
theorem computable_decideSentenceCode : Computable decideSentenceCode := by
  have hcomp0 : Computable (compileFormulaCode 0) :=
    computable_compileFormulaCode.comp (Computable.const 0) Computable.id
  have hisEmpty : Primrec fun P : List ℕ × ℕ ↦ P.1.isEmpty :=
    (Primrec.eq.decide.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 0)).of_eq
      fun ⟨l, _⟩ ↦ by cases l <;> rfl
  exact computable_list_any hcomp0 (hisEmpty.comp Primrec.snd).to_comp.to₂

/-- On any `mulLanguage` sentence `σ`, `decideSentenceCode (encodeSentence σ)` equals the executable
decision procedure `decideSentence σ`. -/
@[simp, grind =] theorem decideSentenceCode_encodeSentence (σ : mulLanguage.Sentence) :
    decideSentenceCode (encodeSentence σ) = decideSentence σ := by
  rw [decideSentenceCode_def, encodeSentence_def, encodeFormula_def,
    encodeSemiskolem_compileBoundedFormula, encodeSemiskolem_def, List.any_map, decideSentence_def]
  congr 1; ext P; simp [encodePresentation_def]

/-- **Decidability of Skolem Arithmetic**: `skolemTheory` (`Th(ℕ+, ·, =)`) is
recursion-theoretically decidable (`Theory.IsDecidable`). -/
theorem skolemTheory_isDecidable : skolemTheory.IsDecidable := by
  classical
  have hclosed : skolemTheory.IsDeductivelyClosed := by
    rw [skolemTheory_def]; exact Theory.completeTheory_isDeductivelyClosed ℕ+
  rw [hclosed.isDecidable_iff]
  have hsent := computablePred_isSentenceCode mulLanguage
  have hboth : Computable fun c : ℕ ↦
      decide (isSentenceCode mulLanguage c) && decideSentenceCode c :=
    Primrec.and.to_comp.comp hsent.decide computable_decideSentenceCode
  refine (Computable.computablePred
    (p := fun c : ℕ ↦ (decide (isSentenceCode mulLanguage c) && decideSentenceCode c) = true)
    (hboth.of_eq fun _ ↦ by simp)).of_eq fun c ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, isSentenceCode_iff, theoryCodes_iff]
  constructor
  · rintro ⟨⟨σ, rfl⟩, hdec⟩
    rw [decideSentenceCode_encodeSentence, decideSentence_eq_true_iff_mem_skolemTheory] at hdec
    exact ⟨σ, hdec, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, rfl⟩, by
      rwa [decideSentenceCode_encodeSentence, decideSentence_eq_true_iff_mem_skolemTheory]⟩

/-- `skolemTheory` is computably enumerable (`Theory.IsRE`). -/
theorem skolemTheory_isRE : skolemTheory.IsRE := by
  have hclosed : skolemTheory.IsDeductivelyClosed := by
    rw [skolemTheory_def]; exact Theory.completeTheory_isDeductivelyClosed ℕ+
  exact skolemTheory_isDecidable.isRE_of_isDeductivelyClosed hclosed

/-- `skolemTheory` is not undecidable. -/
theorem not_isUndecidable_skolemTheory : ¬ skolemTheory.IsUndecidable :=
  not_not.mpr skolemTheory_isDecidable

end SkolemDecidability

/-! ## Section 3: Concrete Non-Vacuity and Separation Witnesses -/

section ConcreteWitnesses

/-- Positive benchmark sentence `∃ x, x · x = x` in `mulLanguage`. -/
def existsSquareSelfSentence : mulLanguage.Sentence :=
  ∃' ((Term.func mulLanguageOp ![&0, &0] : mulLanguage.Term (Empty ⊕ Fin 1)).bdEqual (&0))

/-- Executable decision witness: `existsSquareSelfSentence` holds in `skolemTheory` (`= true`). -/
theorem decideSentence_existsSquareSelfSentence_true :
    decideSentence existsSquareSelfSentence = true := by
  rw [decideSentence_eq_true_iff]
  simp only [existsSquareSelfSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, Term.realize_func, mulLanguage_funMap_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨1, by simp [Fin.snoc]⟩

/-- Negative benchmark sentence `∀ x, ∃ y, y · y = x` (asserting every positive integer is a square)
in `mulLanguage`. -/
def forallExistsSquareSentence : mulLanguage.Sentence :=
  ∀' ∃' ((Term.func mulLanguageOp ![&1, &1] : mulLanguage.Term (Empty ⊕ Fin 2)).bdEqual (&0))

/-- Executable decision witness: `forallExistsSquareSentence` fails in `skolemTheory` (`= false`),
refuted by the prime `2 : ℕ+`. -/
theorem decideSentence_forallExistsSquareSentence_false :
    decideSentence forallExistsSquareSentence = false := by
  rw [Bool.eq_false_iff]; intro h
  rw [decideSentence_eq_true_iff] at h
  simp only [forallExistsSquareSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_func, mulLanguage_funMap_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  obtain ⟨y, hy⟩ := h (2 : ℕ+)
  have hy_nat : (y : ℕ) * (y : ℕ) = 2 := by
    simpa [Fin.snoc] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hy
  rcases le_or_gt (y : ℕ) 1 with hle | hgt
  · have : (y : ℕ) * (y : ℕ) ≤ 1 := Nat.mul_le_mul hle hle
    omega
  · have : 4 ≤ (y : ℕ) * (y : ℕ) := Nat.mul_le_mul hgt hgt
    omega

/-- Separation witness over `mulLanguage`: `mulLanguage` admits both a satisfiable complete
decidable theory (`skolemTheory`) and a satisfiable undecidable theory. -/
theorem exists_decidable_and_undecidable_satisfiable_mulTheory :
    (skolemTheory.IsSatisfiable ∧ skolemTheory.IsComplete ∧ skolemTheory.IsDecidable) ∧
      ∃ T : mulLanguage.Theory, T.IsSatisfiable ∧ T.IsUndecidable :=
  ⟨⟨isSatisfiable_skolemTheory, isComplete_skolemTheory, skolemTheory_isDecidable⟩,
    Theory.exists_isSatisfiable_isUndecidable mulLanguage⟩

end ConcreteWitnesses

end Papers.arxiv_2510_02062
