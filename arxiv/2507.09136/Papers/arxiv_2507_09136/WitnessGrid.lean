module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kudinov, M. Rybakov, "Complexity of the
   variable-free fragments of non-normal modal logics (extended version)", arXiv:2507.09136,
   https://arxiv.org/abs/2507.09136. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_09136/README.md.
-/

public import Papers.arxiv_2507_09136.PolyTimeEncodings

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic

/-!
# Token-Indexed Extended Subformula Grid and Polynomial-Time Cardinality

Token-indexed representation of `subformulaExtList φ` for Vardi's (1989) witness verification,
together with polynomial-time formula equality (`gridFormEq`) and cardinality (`extCard`) over
prefix-free bit-string encodings `encodeModalFormula φ`.

1. **Grid mapping and region lemmas**: `gridEntry`, `gridList`, `mem_gridList_iff`, region lookup
   lemmas (`gridEntry_lt`, `gridEntry_dia_neg`, `gridEntry_dia_dia_neg`, `gridEntry_top_slot`,
   `gridEntry_bot_slot`), and token-to-subformula alignment (`formulaToken_eq_*_iff`,
   `neg_child_at`, `box_child_at`, `dia_child_at`, `and_children_at`, `or_children_at`).
2. **Bit-string equality and cardinality**: `gridIsNeg`, `gridInnerIdx`, `rawEq`, `negRawEq`,
   `gridFormEq`, `gridFormEq_encodeModalFormula_iff`, `isFirstGridOcc`, `extCard`,
   `extCard_encodeModalFormula`, and their polynomial-time computability proofs
   (`computableInPolyTime_gridFormEq`, `computableInPolyTime_extCard`).

## Main declarations

- `gridEntry`, `gridList`, `mem_gridList_iff`, `gridEntry_lt`, `gridEntry_dia_neg`,
  `gridEntry_dia_dia_neg`, `gridEntry_top_slot`, `gridEntry_bot_slot`, `gridEntry_mem_gridList`.
- `formulaToken_eq_zero_iff`, `formulaToken_eq_one_iff`, `formulaToken_eq_two_iff`,
  `formulaToken_eq_three_iff`, `formulaToken_eq_four_iff`, `formulaToken_eq_five_iff`,
  `formulaToken_eq_six_iff`, `neg_child_at`, `box_child_at`, `dia_child_at`,
  `and_children_at`, `or_children_at`.
- `gridFormEq`, `gridFormEq_encodeModalFormula_iff`, `extCard`, `extCard_encodeModalFormula`,
  `computableInPolyTime_gridFormEq`, `computableInPolyTime_extCard`.

## Source correspondence

- `main-3-eng-ds-3-arXiv.tex` (citing Vardi 1989):
  bit-string subformula closure representation and cardinality used in the $\mathrm{coNP}$
  witness verifier for non-normal modal logics.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_09136

open Computability

section PolyHelpers
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end PolyHelpers

/-! ### Section 1: Extended Subformula Grid and Region Lemmas -/

/-- Entry `idx` of the surjective `3 * L + 2` extended subformula grid for `φ` (where
`L = φ.subformulaList.length`): `[0, L)` lists subformulas of `φ`, `[L, 2L)` lists `ψ.neg` for
each `.dia ψ` subformula (defaulting to `.top`), `[2L, 3L)` lists `(.dia ψ).neg` (defaulting to
`.top`), `3L` is `.top`, and `> 3L` is `.bot`. -/
def gridEntry (φ : ModalFormula ℕ) (idx : ℕ) : ModalFormula ℕ :=
  let S := φ.subformulaList
  let L := S.length
  if h : idx < L then S[idx]'h
  else if h1 : idx < 2 * L then
    match S[idx - L]'(by omega) with
    | .dia ψ => ψ.neg
    | _ => .top
  else if h2 : idx < 3 * L then
    match S[idx - 2 * L]'(by omega) with
    | .dia ψ => ψ.dia.neg
    | _ => .top
  else if idx = 3 * L then .top
  else .bot

/-- Definitional expansion of `gridEntry`. -/
lemma gridEntry_def (φ : ModalFormula ℕ) (idx : ℕ) :
    gridEntry φ idx =
      let S := φ.subformulaList; let L := S.length
      if h : idx < L then S[idx]'h
      else if h1 : idx < 2 * L then
        match S[idx - L]'(by omega) with | .dia ψ => ψ.neg | _ => .top
      else if h2 : idx < 3 * L then
        match S[idx - 2 * L]'(by omega) with | .dia ψ => ψ.dia.neg | _ => .top
      else if idx = 3 * L then .top else .bot := rfl

private lemma getElem_zero_subformulaList (ψ : ModalFormula ℕ) :
    ψ.subformulaList[0]'(length_subformulaList_pos ψ) = ψ :=
  Option.some.inj (by
    rw [← List.getElem?_eq_getElem]; cases ψ <;> rw [ModalFormula.subformulaList_def] <;> rfl)

/-- On indices `< φ.subformulaList.length`, `gridEntry φ r` equals `φ.subformulaList[r]`. -/
theorem gridEntry_lt (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length) :
    gridEntry φ r = φ.subformulaList[r]'hr := by
  rw [gridEntry_def, dite_eq_left hr]

/-- On diamond index `r`, `gridEntry φ (L + r)` equals `ψ.neg`. -/
theorem gridEntry_dia_neg (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length)
    {ψ : ModalFormula ℕ} (hψ : φ.subformulaList[r]'hr = .dia ψ) :
    gridEntry φ (φ.subformulaList.length + r) = ψ.neg := by
  rw [gridEntry_def, dite_eq_right (by omega), dite_eq_left (by omega)]
  simp [show φ.subformulaList.length + r - φ.subformulaList.length = r by omega, hψ]

/-- On diamond index `r`, `gridEntry φ (2 * L + r)` equals `ψ.dia.neg`. -/
theorem gridEntry_dia_dia_neg (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length)
    {ψ : ModalFormula ℕ} (hψ : φ.subformulaList[r]'hr = .dia ψ) :
    gridEntry φ (2 * φ.subformulaList.length + r) = ψ.dia.neg := by
  rw [gridEntry_def, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  simp [show 2 * φ.subformulaList.length + r - 2 * φ.subformulaList.length = r by omega, hψ]

/-- Slot `3 * φ.subformulaList.length` of `gridEntry φ` is `.top`. -/
theorem gridEntry_top_slot (φ : ModalFormula ℕ) :
    gridEntry φ (3 * φ.subformulaList.length) = .top := by
  have hpos := length_subformulaList_pos φ
  rw [gridEntry_def, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_left rfl]

/-- Slot `3 * φ.subformulaList.length + 1` of `gridEntry φ` is `.bot`. -/
theorem gridEntry_bot_slot (φ : ModalFormula ℕ) :
    gridEntry φ (3 * φ.subformulaList.length + 1) = .bot := by
  have hpos := length_subformulaList_pos φ
  rw [gridEntry_def, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega)]

@[simp, grind =] theorem gridEntry_zero (φ : ModalFormula ℕ) : gridEntry φ 0 = φ := by
  rw [gridEntry_lt φ (length_subformulaList_pos φ), getElem_zero_subformulaList]

/-- Surjective `3 * φ.subformulaList.length + 2`-element grid list covering `subformulaExtList φ`.
-/
def gridList (φ : ModalFormula ℕ) : List (ModalFormula ℕ) :=
  (List.range (3 * φ.subformulaList.length + 2)).map (gridEntry φ)

/-- Definitional expansion of `gridList`. -/
lemma gridList_def (φ : ModalFormula ℕ) :
    gridList φ = (List.range (3 * φ.subformulaList.length + 2)).map (gridEntry φ) := rfl

@[simp, grind =] theorem length_gridList (φ : ModalFormula ℕ) :
    (gridList φ).length = 3 * φ.subformulaList.length + 2 := by
  simp [gridList_def]

@[simp, grind =] theorem getElem_gridList (φ : ModalFormula ℕ) {idx : ℕ}
    (h : idx < (gridList φ).length) : (gridList φ)[idx]'h = gridEntry φ idx := by
  simp [gridList_def]

/-- Every index `< 3 * φ.subformulaList.length + 2` produces a member of `gridList φ`. -/
theorem gridEntry_mem_gridList (φ : ModalFormula ℕ) {idx : ℕ}
    (hidx : idx < 3 * φ.subformulaList.length + 2) : gridEntry φ idx ∈ gridList φ := by
  rw [gridList_def, List.mem_map]
  exact ⟨idx, List.mem_range.mpr hidx, rfl⟩

/-- Exact set-membership equivalence between `gridList φ` and `subformulaExtList φ`. -/
theorem mem_gridList_iff (φ α : ModalFormula ℕ) : α ∈ gridList φ ↔ α ∈ subformulaExtList φ := by
  rw [gridList_def, List.mem_map]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    rw [List.mem_range] at hidx
    rw [gridEntry_def]; dsimp only
    split_ifs with h h1 h2 h3
    · exact mem_subformulaExtList_of_mem_subformulaList (List.getElem_mem h)
    · cases hS : φ.subformulaList[idx - φ.subformulaList.length]'(by omega) with
      | dia ψ =>
        exact (mem_subformulaExtList_iff φ ψ.neg).mpr
          (Or.inr (Or.inl ⟨ψ, hS ▸ List.getElem_mem _, Or.inl rfl⟩))
      | var _ | top | bot | and _ _ | or _ _ | neg _ | box _ => exact top_mem_subformulaExtList φ
    · cases hS : φ.subformulaList[idx - 2 * φ.subformulaList.length]'(by omega) with
      | dia ψ =>
        exact (mem_subformulaExtList_iff φ ψ.dia.neg).mpr
          (Or.inr (Or.inl ⟨ψ, hS ▸ List.getElem_mem _, Or.inr rfl⟩))
      | var _ | top | bot | and _ _ | or _ _ | neg _ | box _ => exact top_mem_subformulaExtList φ
    · exact top_mem_subformulaExtList φ
    · exact bot_mem_subformulaExtList φ
  · intro hα
    rcases (mem_subformulaExtList_iff φ α).mp hα with h1 | ⟨ψ, hdia, rfl | rfl⟩ | rfl | rfl
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem h1
      exact ⟨r, List.mem_range.mpr (by omega), gridEntry_lt φ hr⟩
    · obtain ⟨r, hr, hSr⟩ := List.getElem_of_mem hdia
      exact ⟨φ.subformulaList.length + r, List.mem_range.mpr (by omega),
        gridEntry_dia_neg φ hr hSr⟩
    · obtain ⟨r, hr, hSr⟩ := List.getElem_of_mem hdia
      exact ⟨2 * φ.subformulaList.length + r, List.mem_range.mpr (by omega),
        gridEntry_dia_dia_neg φ hr hSr⟩
    · exact ⟨3 * φ.subformulaList.length, List.mem_range.mpr (by omega), gridEntry_top_slot φ⟩
    · exact ⟨3 * φ.subformulaList.length + 1, List.mem_range.mpr (by omega), gridEntry_bot_slot φ⟩

/-! ### Section 2: Token-Head and Child-Index Alignment -/

private lemma formulaTokens_head_eq (ψ : ModalFormula ℕ) :
    (formulaTokens ψ)[0]'(by rw [length_formulaTokens]; exact length_subformulaList_pos ψ) =
      match ψ with
      | .top => 0 | .bot => 1 | .neg _ => 2 | .box _ => 3
      | .dia _ => 4 | .and _ _ => 5 | .or _ _ => 6 | .var k => 7 + k :=
  Option.some.inj (by rw [← List.getElem?_eq_getElem]; cases ψ <;> rw [formulaTokens_def] <;> rfl)

private lemma formulaToken_eq_subformula_head (φ : ModalFormula ℕ) {r : ℕ}
    (hr : r < φ.subformulaList.length) :
    formulaToken (encodeModalFormula φ) r =
      (formulaTokens (φ.subformulaList[r]'hr))[0]'(by
        rw [length_formulaTokens]; exact length_subformulaList_pos _) := by
  obtain ⟨_, _, hslice⟩ := subformulaList_slice φ hr
  have h0 : 0 < (φ.subformulaList[r]'hr).subformulaList.length := length_subformulaList_pos _
  have hcon := congrArg (fun l ↦ l[0]?) hslice
  rw [List.getElem?_take_of_lt h0, List.getElem?_drop, Nat.add_zero] at hcon
  have h0_tok : 0 < (formulaTokens (φ.subformulaList[r]'hr)).length := by
    rw [length_formulaTokens]; exact h0
  rw [formulaToken_encodeModalFormula, List.getD_eq_getElem?_getD, hcon,
    List.getElem?_eq_getElem h0_tok]; rfl

/-- Token `0` characterizes `.top` at subformula index `r`. -/
theorem formulaToken_eq_zero_iff (φ : ModalFormula ℕ) {r : ℕ}
    (hr : r < φ.subformulaList.length) :
    formulaToken (encodeModalFormula φ) r = 0 ↔ φ.subformulaList[r]'hr = .top := by
  rw [formulaToken_eq_subformula_head φ hr, formulaTokens_head_eq]
  cases φ.subformulaList[r]'hr <;> simp

/-- Token `1` characterizes `.bot` at subformula index `r`. -/
theorem formulaToken_eq_one_iff (φ : ModalFormula ℕ) {r : ℕ}
    (hr : r < φ.subformulaList.length) :
    formulaToken (encodeModalFormula φ) r = 1 ↔ φ.subformulaList[r]'hr = .bot := by
  rw [formulaToken_eq_subformula_head φ hr, formulaTokens_head_eq]
  cases φ.subformulaList[r]'hr <;> simp; omega

/-- Token `2` characterizes `.neg ψ` at subformula index `r`. -/
theorem formulaToken_eq_two_iff (φ : ModalFormula ℕ) {r : ℕ}
    (hr : r < φ.subformulaList.length) :
    formulaToken (encodeModalFormula φ) r = 2 ↔ ∃ ψ, φ.subformulaList[r]'hr = .neg ψ := by
  rw [formulaToken_eq_subformula_head φ hr, formulaTokens_head_eq]
  cases φ.subformulaList[r]'hr <;> simp; omega

/-- Token `3` characterizes `.box ψ` at subformula index `r`. -/
theorem formulaToken_eq_three_iff (φ : ModalFormula ℕ) {r : ℕ}
    (hr : r < φ.subformulaList.length) :
    formulaToken (encodeModalFormula φ) r = 3 ↔ ∃ ψ, φ.subformulaList[r]'hr = .box ψ := by
  rw [formulaToken_eq_subformula_head φ hr, formulaTokens_head_eq]
  cases φ.subformulaList[r]'hr <;> simp; omega

/-- Token `4` characterizes `.dia ψ` at subformula index `r`. -/
theorem formulaToken_eq_four_iff (φ : ModalFormula ℕ) {r : ℕ}
    (hr : r < φ.subformulaList.length) :
    formulaToken (encodeModalFormula φ) r = 4 ↔ ∃ ψ, φ.subformulaList[r]'hr = .dia ψ := by
  rw [formulaToken_eq_subformula_head φ hr, formulaTokens_head_eq]
  cases φ.subformulaList[r]'hr <;> simp; omega

/-- Token `5` characterizes `.and ψ χ` at subformula index `r`. -/
theorem formulaToken_eq_five_iff (φ : ModalFormula ℕ) {r : ℕ}
    (hr : r < φ.subformulaList.length) :
    formulaToken (encodeModalFormula φ) r = 5 ↔ ∃ ψ χ, φ.subformulaList[r]'hr = .and ψ χ := by
  rw [formulaToken_eq_subformula_head φ hr, formulaTokens_head_eq]
  cases φ.subformulaList[r]'hr <;> simp; omega

/-- Token `6` characterizes `.or ψ χ` at subformula index `r`. -/
theorem formulaToken_eq_six_iff (φ : ModalFormula ℕ) {r : ℕ}
    (hr : r < φ.subformulaList.length) :
    formulaToken (encodeModalFormula φ) r = 6 ↔ ∃ ψ χ, φ.subformulaList[r]'hr = .or ψ χ := by
  rw [formulaToken_eq_subformula_head φ hr, formulaTokens_head_eq]
  cases φ.subformulaList[r]'hr <;> simp; omega

private lemma unary_child_at (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length)
    {ψ : ModalFormula ℕ}
    (hsub : (φ.subformulaList[r]'hr).subformulaList =
      (φ.subformulaList[r]'hr) :: ψ.subformulaList) :
    ∃ h1 : r + 1 < φ.subformulaList.length, φ.subformulaList[r + 1]'h1 = ψ := by
  obtain ⟨hb, hslice, _⟩ := subformulaList_slice φ hr
  have hψpos : 0 < ψ.subformulaList.length := length_subformulaList_pos ψ
  have h1 : r + 1 < φ.subformulaList.length := by rw [hsub] at hb; simp at hb; omega
  refine ⟨h1, Option.some.inj ?_⟩
  have htake := congrArg (fun l ↦ l[1]?) hslice
  have hlt1 : 1 < (φ.subformulaList[r]'hr).subformulaList.length := by rw [hsub]; simp; omega
  rw [List.getElem?_take_of_lt hlt1, List.getElem?_drop, List.getElem?_eq_getElem h1, hsub,
    List.getElem?_cons_succ, List.getElem?_eq_getElem hψpos,
    getElem_zero_subformulaList] at htake
  exact htake

/-- Subformula index `r + 1` holds the operand `ψ` when `φ.subformulaList[r] = .neg ψ`. -/
theorem neg_child_at (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length)
    {ψ : ModalFormula ℕ} (heq : φ.subformulaList[r]'hr = .neg ψ) :
    ∃ h1 : r + 1 < φ.subformulaList.length, φ.subformulaList[r + 1]'h1 = ψ :=
  unary_child_at φ hr (by rw [heq, ModalFormula.subformulaList_def])

/-- Subformula index `r + 1` holds the operand `ψ` when `φ.subformulaList[r] = .box ψ`. -/
theorem box_child_at (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length)
    {ψ : ModalFormula ℕ} (heq : φ.subformulaList[r]'hr = .box ψ) :
    ∃ h1 : r + 1 < φ.subformulaList.length, φ.subformulaList[r + 1]'h1 = ψ :=
  unary_child_at φ hr (by rw [heq, ModalFormula.subformulaList_def])

/-- Subformula index `r + 1` holds the operand `ψ` when `φ.subformulaList[r] = .dia ψ`. -/
theorem dia_child_at (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length)
    {ψ : ModalFormula ℕ} (heq : φ.subformulaList[r]'hr = .dia ψ) :
    ∃ h1 : r + 1 < φ.subformulaList.length, φ.subformulaList[r + 1]'h1 = ψ :=
  unary_child_at φ hr (by rw [heq, ModalFormula.subformulaList_def])

private lemma binary_children_at (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length)
    {ψ χ : ModalFormula ℕ}
    (hsub : (φ.subformulaList[r]'hr).subformulaList =
      (φ.subformulaList[r]'hr) :: (ψ.subformulaList ++ χ.subformulaList)) :
    ∃ (h1 : r + 1 < φ.subformulaList.length)
      (h2 : subEnd (encodeModalFormula φ) (r + 1) < φ.subformulaList.length),
      φ.subformulaList[r + 1]'h1 = ψ ∧
      φ.subformulaList[subEnd (encodeModalFormula φ) (r + 1)]'h2 = χ := by
  obtain ⟨hb, hslice, _⟩ := subformulaList_slice φ hr
  have hψpos : 0 < ψ.subformulaList.length := length_subformulaList_pos ψ
  have hχpos : 0 < χ.subformulaList.length := length_subformulaList_pos χ
  have hlen_r : (φ.subformulaList[r]'hr).subformulaList.length =
      1 + ψ.subformulaList.length + χ.subformulaList.length := by
    rw [hsub, List.length_cons, List.length_append]; omega
  have h1 : r + 1 < φ.subformulaList.length := by omega
  have htake1 := congrArg (fun l ↦ l[1]?) hslice
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    List.getElem?_eq_getElem h1, hsub, List.getElem?_cons_succ,
    List.getElem?_append_left hψpos, List.getElem?_eq_getElem hψpos,
    getElem_zero_subformulaList] at htake1
  have hget1 : φ.subformulaList[r + 1]'h1 = ψ := Option.some.inj htake1
  have hend : subEnd (encodeModalFormula φ) (r + 1) = r + 1 + ψ.subformulaList.length := by
    rw [subEnd_def, subSize_encodeModalFormula φ h1, hget1]
  have h2 : subEnd (encodeModalFormula φ) (r + 1) < φ.subformulaList.length := by omega
  have htake2 := congrArg (fun l ↦ l[ψ.subformulaList.length + 1]?) hslice
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    show r + (ψ.subformulaList.length + 1) = subEnd (encodeModalFormula φ) (r + 1) by omega,
    List.getElem?_eq_getElem h2, hsub, List.getElem?_cons_succ,
    List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_eq_getElem hχpos, getElem_zero_subformulaList] at htake2
  exact ⟨h1, h2, hget1, Option.some.inj htake2⟩

/-- Subformula indices `r + 1` and `subEnd bs (r + 1)` hold the operands of `.and ψ χ`. -/
theorem and_children_at (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length)
    {ψ χ : ModalFormula ℕ} (heq : φ.subformulaList[r]'hr = .and ψ χ) :
    ∃ (h1 : r + 1 < φ.subformulaList.length)
      (h2 : subEnd (encodeModalFormula φ) (r + 1) < φ.subformulaList.length),
      φ.subformulaList[r + 1]'h1 = ψ ∧
      φ.subformulaList[subEnd (encodeModalFormula φ) (r + 1)]'h2 = χ :=
  binary_children_at φ hr (by rw [heq, ModalFormula.subformulaList_def])

/-- Subformula indices `r + 1` and `subEnd bs (r + 1)` hold the operands of `.or ψ χ`. -/
theorem or_children_at (φ : ModalFormula ℕ) {r : ℕ} (hr : r < φ.subformulaList.length)
    {ψ χ : ModalFormula ℕ} (heq : φ.subformulaList[r]'hr = .or ψ χ) :
    ∃ (h1 : r + 1 < φ.subformulaList.length)
      (h2 : subEnd (encodeModalFormula φ) (r + 1) < φ.subformulaList.length),
      φ.subformulaList[r + 1]'h1 = ψ ∧
      φ.subformulaList[subEnd (encodeModalFormula φ) (r + 1)]'h2 = χ :=
  binary_children_at φ hr (by rw [heq, ModalFormula.subformulaList_def])

/-! ### Section 3: Bit-String Grid Equality and Cardinality `extCard` -/

/-- Whether grid index `idx` carries an outer `.neg` wrapper relative to its inner subformula. -/
def gridIsNeg (bs : List Bool) (idx : ℕ) : Bool :=
  let L := formulaNumTokens bs
  if decide (idx < L) then false
  else if decide (idx < 2 * L) then decide (formulaToken bs (idx - L) = 4)
  else if decide (idx < 3 * L) then decide (formulaToken bs (idx - 2 * L) = 4)
  else false

/-- Token-or-constant index representing the unnegated core of grid index `idx`. -/
def gridInnerIdx (bs : List Bool) (idx : ℕ) : ℕ :=
  let L := formulaNumTokens bs
  if decide (idx < L) then idx
  else if decide (idx < 2 * L) then
    if decide (formulaToken bs (idx - L) = 4) then idx - L + 1 else 3 * L
  else if decide (idx < 3 * L) then
    if decide (formulaToken bs (idx - 2 * L) = 4) then idx - 2 * L else 3 * L
  else idx

private lemma gridIsNeg_def (bs : List Bool) (idx : ℕ) :
    gridIsNeg bs idx =
      let L := formulaNumTokens bs
      if decide (idx < L) then false
      else if decide (idx < 2 * L) then decide (formulaToken bs (idx - L) = 4)
      else if decide (idx < 3 * L) then decide (formulaToken bs (idx - 2 * L) = 4)
      else false := rfl

private lemma gridInnerIdx_def (bs : List Bool) (idx : ℕ) :
    gridInnerIdx bs idx =
      let L := formulaNumTokens bs
      if decide (idx < L) then idx
      else if decide (idx < 2 * L) then
        if decide (formulaToken bs (idx - L) = 4) then idx - L + 1 else 3 * L
      else if decide (idx < 3 * L) then
        if decide (formulaToken bs (idx - 2 * L) = 4) then idx - 2 * L else 3 * L
      else idx := rfl

/-- Equality test on raw (unnegated) grid core indices `a, b ∈ [0, L) ∪ {3L, 3L + 1}`. -/
def rawEq (bs : List Bool) (a b : ℕ) : Bool :=
  let L := formulaNumTokens bs
  if decide (a < L) then
    if decide (b < L) then subEq bs a b
    else if decide (b = 3 * L) then decide (formulaToken bs a = 0)
    else decide (formulaToken bs a = 1)
  else
    if decide (b < L) then
      if decide (a = 3 * L) then decide (formulaToken bs b = 0)
      else decide (formulaToken bs b = 1)
    else decide (a = b)

/-- Equality test `(rawEntry a).neg = rawEntry b` for `a < L` and `b ∈ [0, L) ∪ {3L, 3L + 1}`. -/
def negRawEq (bs : List Bool) (a b : ℕ) : Bool :=
  let L := formulaNumTokens bs
  decide (a < L) && decide (b < L) && decide (formulaToken bs b = 2) && subEq bs a (b + 1)

/-- Bit-string equality test deciding `gridEntry φ i = gridEntry φ j` for `i, j < 3L + 2`. -/
def gridFormEq (bs : List Bool) (i j : ℕ) : Bool :=
  let n₁ := gridIsNeg bs i; let r₁ := gridInnerIdx bs i
  let n₂ := gridIsNeg bs j; let r₂ := gridInnerIdx bs j
  if n₁ == n₂ then rawEq bs r₁ r₂
  else if n₁ then negRawEq bs r₁ r₂
  else negRawEq bs r₂ r₁

private def rawEntry (φ : ModalFormula ℕ) (a : ℕ) : ModalFormula ℕ :=
  let L := φ.subformulaList.length
  if h : a < L then φ.subformulaList[a]'h else if a = 3 * L then .top else .bot

private lemma rawEntry_lt (φ : ModalFormula ℕ) {a : ℕ} (ha : a < φ.subformulaList.length) :
    rawEntry φ a = φ.subformulaList[a]'ha := dite_eq_left ha

private lemma rawEntry_top (φ : ModalFormula ℕ) :
    rawEntry φ (3 * φ.subformulaList.length) = .top := by
  have hpos := length_subformulaList_pos φ
  rw [rawEntry, dite_eq_right (by omega), ite_eq_left rfl]

private lemma rawEntry_bot (φ : ModalFormula ℕ) :
    rawEntry φ (3 * φ.subformulaList.length + 1) = .bot := by
  have hpos := length_subformulaList_pos φ
  rw [rawEntry, dite_eq_right (by omega), ite_eq_right (by omega)]

private lemma gridEntry_eq_rawEntry (φ : ModalFormula ℕ) {idx : ℕ}
    (hidx : idx < 3 * φ.subformulaList.length + 2) :
    gridEntry φ idx =
      (if gridIsNeg (encodeModalFormula φ) idx then
        (rawEntry φ (gridInnerIdx (encodeModalFormula φ) idx)).neg
      else rawEntry φ (gridInnerIdx (encodeModalFormula φ) idx)) ∧
    (gridInnerIdx (encodeModalFormula φ) idx < φ.subformulaList.length ∨
      gridInnerIdx (encodeModalFormula φ) idx = 3 * φ.subformulaList.length ∨
      gridInnerIdx (encodeModalFormula φ) idx = 3 * φ.subformulaList.length + 1) ∧
    (gridIsNeg (encodeModalFormula φ) idx = true →
      gridInnerIdx (encodeModalFormula φ) idx < φ.subformulaList.length) := by
  let bs := encodeModalFormula φ; let L := φ.subformulaList.length
  have hL : formulaNumTokens bs = L := formulaNumTokens_encodeModalFormula φ
  dsimp only [L] at *
  by_cases h0 : idx < φ.subformulaList.length
  · rw [gridEntry_lt φ h0, gridIsNeg_def, gridInnerIdx_def, hL]
    simp [h0, rawEntry_lt φ h0]
  · by_cases h1 : idx < 2 * φ.subformulaList.length
    · have hr : idx - φ.subformulaList.length < φ.subformulaList.length := by omega
      have hge : gridEntry φ idx =
          match φ.subformulaList[idx - φ.subformulaList.length]'hr with
          | .dia ψ => ψ.neg | _ => .top := by
        rw [gridEntry_def, dite_eq_right h0, dite_eq_left h1]; rfl
      by_cases ht : formulaToken bs (idx - φ.subformulaList.length) = 4
      · obtain ⟨ψ, hψ⟩ := (formulaToken_eq_four_iff φ hr).mp ht
        obtain ⟨h1', hget1⟩ := dia_child_at φ hr hψ
        have hNeg : gridIsNeg bs idx = true := by
          rw [gridIsNeg_def, hL]; simp [h0, h1, ht]
        have hIdx : gridInnerIdx bs idx = idx - φ.subformulaList.length + 1 := by
          rw [gridInnerIdx_def, hL]; simp [h0, h1, ht]
        rw [hge, hψ, hNeg, hIdx, ite_eq_left rfl, rawEntry_lt φ h1', hget1]
        exact ⟨rfl, Or.inl h1', fun _ ↦ h1'⟩
      · have hnot : ¬ ∃ ψ, φ.subformulaList[idx - φ.subformulaList.length]'hr = .dia ψ :=
          fun h ↦ ht ((formulaToken_eq_four_iff φ hr).mpr h)
        have htop : (match φ.subformulaList[idx - φ.subformulaList.length]'hr with
            | .dia ψ => ψ.neg | _ => .top) = .top := by
          cases hS : φ.subformulaList[idx - φ.subformulaList.length]'hr with
          | dia ψ => exact absurd ⟨ψ, hS⟩ hnot
          | var _ | top | bot | and _ _ | or _ _ | neg _ | box _ => rfl
        have hNeg : gridIsNeg bs idx = false := by
          rw [gridIsNeg_def, hL]; simp [h0, h1, ht]
        have hIdx : gridInnerIdx bs idx = 3 * φ.subformulaList.length := by
          rw [gridInnerIdx_def, hL]; simp [h0, h1, ht]
        rw [hge, htop, hNeg, hIdx, ite_eq_right Bool.false_ne_true, rawEntry_top φ]
        exact ⟨rfl, Or.inr (Or.inl rfl), fun hf ↦ False.elim (Bool.false_ne_true hf)⟩
    · by_cases h2 : idx < 3 * φ.subformulaList.length
      · have hr : idx - 2 * φ.subformulaList.length < φ.subformulaList.length := by omega
        have hge : gridEntry φ idx =
            match φ.subformulaList[idx - 2 * φ.subformulaList.length]'hr with
            | .dia ψ => ψ.dia.neg | _ => .top := by
          rw [gridEntry_def, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]; rfl
        by_cases ht : formulaToken bs (idx - 2 * φ.subformulaList.length) = 4
        · obtain ⟨ψ, hψ⟩ := (formulaToken_eq_four_iff φ hr).mp ht
          have hNeg : gridIsNeg bs idx = true := by
            rw [gridIsNeg_def, hL]; simp [h0, h1, h2, ht]
          have hIdx : gridInnerIdx bs idx = idx - 2 * φ.subformulaList.length := by
            rw [gridInnerIdx_def, hL]; simp [h0, h1, h2, ht]
          rw [hge, hψ, hNeg, hIdx, ite_eq_left rfl, rawEntry_lt φ hr, hψ]
          exact ⟨rfl, Or.inl hr, fun _ ↦ hr⟩
        · have hnot : ¬ ∃ ψ, φ.subformulaList[idx - 2 * φ.subformulaList.length]'hr = .dia ψ :=
            fun h ↦ ht ((formulaToken_eq_four_iff φ hr).mpr h)
          have htop : (match φ.subformulaList[idx - 2 * φ.subformulaList.length]'hr with
              | .dia ψ => ψ.dia.neg | _ => .top) = .top := by
            cases hS : φ.subformulaList[idx - 2 * φ.subformulaList.length]'hr with
            | dia ψ => exact absurd ⟨ψ, hS⟩ hnot
            | var _ | top | bot | and _ _ | or _ _ | neg _ | box _ => rfl
          have hNeg : gridIsNeg bs idx = false := by
            rw [gridIsNeg_def, hL]; simp [h0, h1, h2, ht]
          have hIdx : gridInnerIdx bs idx = 3 * φ.subformulaList.length := by
            rw [gridInnerIdx_def, hL]; simp [h0, h1, h2, ht]
          rw [hge, htop, hNeg, hIdx, ite_eq_right Bool.false_ne_true, rawEntry_top φ]
          exact ⟨rfl, Or.inr (Or.inl rfl), fun hf ↦ False.elim (Bool.false_ne_true hf)⟩
      · by_cases h3 : idx = 3 * φ.subformulaList.length
        · subst h3
          have hNeg : gridIsNeg bs (3 * φ.subformulaList.length) = false := by
            rw [gridIsNeg_def, hL]; simp [h0, h1]
          have hIdx : gridInnerIdx bs (3 * φ.subformulaList.length) =
              3 * φ.subformulaList.length := by
            rw [gridInnerIdx_def, hL]; simp [h0, h1]
          rw [gridEntry_top_slot φ, hNeg, hIdx, ite_eq_right Bool.false_ne_true, rawEntry_top φ]
          exact ⟨rfl, Or.inr (Or.inl rfl), fun hf ↦ False.elim (Bool.false_ne_true hf)⟩
        · have h4 : idx = 3 * φ.subformulaList.length + 1 := by omega
          subst h4
          have hNeg : gridIsNeg bs (3 * φ.subformulaList.length + 1) = false := by
            rw [gridIsNeg_def, hL]; simp [h0, h1]
          have hIdx : gridInnerIdx bs (3 * φ.subformulaList.length + 1) =
              3 * φ.subformulaList.length + 1 := by
            rw [gridInnerIdx_def, hL]; simp [h0, h1]
          rw [gridEntry_bot_slot φ, hNeg, hIdx, ite_eq_right Bool.false_ne_true, rawEntry_bot φ]
          exact ⟨rfl, Or.inr (Or.inr rfl), fun hf ↦ False.elim (Bool.false_ne_true hf)⟩

private lemma rawEq_iff (φ : ModalFormula ℕ) {a b : ℕ}
    (ha : a < φ.subformulaList.length ∨
      a = 3 * φ.subformulaList.length ∨ a = 3 * φ.subformulaList.length + 1)
    (hb : b < φ.subformulaList.length ∨
      b = 3 * φ.subformulaList.length ∨ b = 3 * φ.subformulaList.length + 1) :
    rawEq (encodeModalFormula φ) a b = true ↔ rawEntry φ a = rawEntry φ b := by
  have hL : formulaNumTokens (encodeModalFormula φ) = φ.subformulaList.length :=
    formulaNumTokens_encodeModalFormula φ
  have hpos := length_subformulaList_pos φ
  have hn1 : ¬ (3 * φ.subformulaList.length < φ.subformulaList.length) := by omega
  have hn2 : ¬ (3 * φ.subformulaList.length + 1 < φ.subformulaList.length) := by omega
  have hne2 : 3 * φ.subformulaList.length + 1 ≠ 3 * φ.subformulaList.length := by omega
  rcases ha with ha | rfl | rfl <;> rcases hb with hb | rfl | rfl
  · rw [rawEq, hL, rawEntry_lt φ ha, rawEntry_lt φ hb]; simp only [ha, hb, decide_true, ↓reduceIte]
    exact subEq_encodeModalFormula_iff φ ha hb
  · rw [rawEq, hL, rawEntry_lt φ ha, rawEntry_top φ]
    simp only [ha, hn1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    exact formulaToken_eq_zero_iff φ ha
  · rw [rawEq, hL, rawEntry_lt φ ha, rawEntry_bot φ]
    simp only [ha, hn2, hne2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    exact formulaToken_eq_one_iff φ ha
  · rw [rawEq, hL, rawEntry_top φ, rawEntry_lt φ hb]
    simp only [hn1, hb, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    exact ⟨fun h ↦ ((formulaToken_eq_zero_iff φ hb).mp h).symm,
      fun h ↦ (formulaToken_eq_zero_iff φ hb).mpr h.symm⟩
  · rw [rawEq, hL, rawEntry_top φ]
    simp only [hn1, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
  · rw [rawEq, hL, rawEntry_top φ, rawEntry_bot φ]
    simp [hn1, hn2]
  · rw [rawEq, hL, rawEntry_bot φ, rawEntry_lt φ hb]
    simp only [hn2, hb, hne2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    exact ⟨fun h ↦ ((formulaToken_eq_one_iff φ hb).mp h).symm,
      fun h ↦ (formulaToken_eq_one_iff φ hb).mpr h.symm⟩
  · rw [rawEq, hL, rawEntry_bot φ, rawEntry_top φ]
    simp [hn1, hn2]
  · rw [rawEq, hL, rawEntry_bot φ]
    simp only [hn2, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]

private lemma negRawEq_iff (φ : ModalFormula ℕ) {a b : ℕ}
    (ha : a < φ.subformulaList.length)
    (hb : b < φ.subformulaList.length ∨
      b = 3 * φ.subformulaList.length ∨ b = 3 * φ.subformulaList.length + 1) :
    negRawEq (encodeModalFormula φ) a b = true ↔ (rawEntry φ a).neg = rawEntry φ b := by
  have hL : formulaNumTokens (encodeModalFormula φ) = φ.subformulaList.length :=
    formulaNumTokens_encodeModalFormula φ
  rcases hb with hb | rfl | rfl
  · rw [negRawEq, hL, rawEntry_lt φ ha, rawEntry_lt φ hb]
    simp only [ha, hb, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨ht2, hsub⟩
      obtain ⟨ψ, hψ⟩ := (formulaToken_eq_two_iff φ hb).mp ht2
      obtain ⟨h1, hget1⟩ := neg_child_at φ hb hψ
      rw [hψ]; congr 1
      exact ((subEq_encodeModalFormula_iff φ ha h1).mp hsub).trans hget1
    · intro hneg
      have hψ : φ.subformulaList[b]'hb = .neg (φ.subformulaList[a]'ha) := hneg.symm
      obtain ⟨h1, hget1⟩ := neg_child_at φ hb hψ
      exact ⟨(formulaToken_eq_two_iff φ hb).mpr ⟨_, hψ⟩,
        (subEq_encodeModalFormula_iff φ ha h1).mpr hget1.symm⟩
  · rw [negRawEq, hL, rawEntry_lt φ ha, rawEntry_top φ]
    simp [show ¬ 3 * φ.subformulaList.length < φ.subformulaList.length by omega]
  · rw [negRawEq, hL, rawEntry_lt φ ha, rawEntry_bot φ]
    simp [show ¬ 3 * φ.subformulaList.length + 1 < φ.subformulaList.length by omega]

/-- On `encodeModalFormula φ`, `gridFormEq` decides `gridEntry φ i = gridEntry φ j` for
all `i, j < 3 * φ.subformulaList.length + 2`. -/
theorem gridFormEq_encodeModalFormula_iff (φ : ModalFormula ℕ) {i j : ℕ}
    (hi : i < 3 * φ.subformulaList.length + 2) (hj : j < 3 * φ.subformulaList.length + 2) :
    gridFormEq (encodeModalFormula φ) i j = true ↔ gridEntry φ i = gridEntry φ j := by
  obtain ⟨hi_eq, hi_rng, hi_neg⟩ := gridEntry_eq_rawEntry φ hi
  obtain ⟨hj_eq, hj_rng, hj_neg⟩ := gridEntry_eq_rawEntry φ hj
  rw [gridFormEq, hi_eq, hj_eq]
  cases hn1 : gridIsNeg (encodeModalFormula φ) i <;>
    cases hn2 : gridIsNeg (encodeModalFormula φ) j
  · simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    exact rawEq_iff φ hi_rng hj_rng
  · simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    exact (negRawEq_iff φ (hj_neg hn2) hi_rng).trans (by simp [eq_comm])
  · simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
    exact (negRawEq_iff φ (hi_neg hn1) hj_rng).trans (by simp)
  · simp only [beq_self_eq_true, ↓reduceIte, ModalFormula.neg.injEq]
    exact rawEq_iff φ hi_rng hj_rng

/-- Whether grid index `i` is the first occurrence of `gridEntry φ i` in `gridList φ`. -/
def isFirstGridOcc (bs : List Bool) (i : ℕ) : Bool :=
  (List.range i).all fun j ↦ !(gridFormEq bs j i)

/-- Number of distinct extended subformulas in `gridList φ`, computed on `encodeModalFormula φ`. -/
def extCard (bs : List Bool) : ℕ :=
  ((List.range (3 * formulaNumTokens bs + 2)).filter (isFirstGridOcc bs)).length

/-- Exact cardinality equality: `extCard (encodeModalFormula φ) = (subformulaExtList φ).length`. -/
theorem extCard_encodeModalFormula (φ : ModalFormula ℕ) :
    extCard (encodeModalFormula φ) = (subformulaExtList φ).length := by
  classical
  set bs := encodeModalFormula φ; set L := φ.subformulaList.length
  set idxs := (List.range (3 * L + 2)).filter (isFirstGridOcc bs)
  set dedup := idxs.map (gridEntry φ)
  have hidxs_nodup : idxs.Nodup := List.nodup_range.filter _
  have hinj : Set.InjOn (gridEntry φ) {x | x ∈ idxs} := by
    intro a ha b hb heq; by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have ha' : a < 3 * L + 2 := List.mem_range.mp (List.mem_filter.mp ha).1
      have hb' : b < 3 * L + 2 := List.mem_range.mp (List.mem_filter.mp hb).1
      have hfirst := List.all_eq_true.mp (List.mem_filter.mp hb).2 a (List.mem_range.mpr hab)
      have hfeq := (gridFormEq_encodeModalFormula_iff φ ha' hb').mpr heq
      rw [hfeq] at hfirst; cases hfirst
    · have ha' : a < 3 * L + 2 := List.mem_range.mp (List.mem_filter.mp ha).1
      have hb' : b < 3 * L + 2 := List.mem_range.mp (List.mem_filter.mp hb).1
      have hfirst := List.all_eq_true.mp (List.mem_filter.mp ha).2 b (List.mem_range.mpr hba)
      have hfeq := (gridFormEq_encodeModalFormula_iff φ hb' ha').mpr heq.symm
      rw [hfeq] at hfirst; cases hfirst
  have hdedup_nodup : dedup.Nodup := hidxs_nodup.map_on hinj
  have hmem : ∀ x : ModalFormula ℕ, x ∈ dedup ↔ x ∈ subformulaExtList φ := by
    intro x; rw [← mem_gridList_iff φ x, gridList_def, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, (List.mem_filter.mp hi).1, rfl⟩
    · rintro ⟨_, hi, rfl⟩
      have hex : ∃ i, i < 3 * L + 2 ∧ gridEntry φ i = gridEntry φ _ :=
        ⟨_, List.mem_range.mp hi, rfl⟩
      let i₀ := Nat.find hex; have hi₀ := Nat.find_spec hex
      refine ⟨i₀, List.mem_filter.mpr ⟨List.mem_range.mpr hi₀.1, ?_⟩, hi₀.2⟩
      rw [isFirstGridOcc, List.all_eq_true]
      intro j hj; rw [List.mem_range] at hj
      have hjne : gridEntry φ j ≠ gridEntry φ i₀ := fun h ↦
        Nat.find_min hex hj ⟨hj.trans hi₀.1, h.trans hi₀.2⟩
      have hfalse : gridFormEq bs j i₀ = false := Bool.eq_false_iff.mpr fun h ↦
        hjne ((gridFormEq_encodeModalFormula_iff φ (hj.trans hi₀.1) hi₀.1).mp h)
      rw [hfalse]; rfl
  have hset : dedup.toFinset = (subformulaExtList φ).toFinset := by ext x; simp [hmem x]
  have hcard := congrArg Finset.card hset
  rw [List.toFinset_card_of_nodup hdedup_nodup,
    List.toFinset_card_of_nodup (nodup_subformulaExtList φ)] at hcard
  rw [extCard, formulaNumTokens_encodeModalFormula, ← hcard, List.length_map]

private lemma poly_formulaToken {α αΓ : Type} {ea : α → List αΓ}
    {fbs : α → List Bool} {fr : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs) (hfr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ formulaToken (fbs x) (fr x)) :=
  (hfbs.prodMk hfr).comp computableInPolyTime_formulaToken

private lemma poly_subEq {α αΓ : Type} {ea : α → List αΓ}
    {fbs : α → List Bool} {fa fb : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs)
    (hfa : ComputableInPolyTime ea unaryUnit fa) (hfb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ subEq (fbs x) (fa x) (fb x)) :=
  ((hfbs.prodMk hfa).prodMk hfb).comp computableInPolyTime_subEq

private lemma computableInPolyTime_gridIsNeg :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ gridIsNeg p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbs : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hidx : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hL : ComputableInPolyTime enc unaryUnit (fun p ↦ formulaNumTokens p.1) :=
    hbs.comp computableInPolyTime_formulaNumTokens
  have h4a := peq (poly_formulaToken hbs (psub hidx hL)) (pconst 4)
  have h4b := peq (poly_formulaToken hbs (psub hidx (pmul (pconst 2) hL))) (pconst 4)
  exact ComputableInPolyTime.ite (plt hidx hL) (pconst false)
    (ComputableInPolyTime.ite (plt hidx (pmul (pconst 2) hL)) h4a
      (ComputableInPolyTime.ite (plt hidx (pmul (pconst 3) hL)) h4b (pconst false)))

private lemma computableInPolyTime_gridInnerIdx :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ gridInnerIdx p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbs : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hidx : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hL : ComputableInPolyTime enc unaryUnit (fun p ↦ formulaNumTokens p.1) :=
    hbs.comp computableInPolyTime_formulaNumTokens
  have h4a := peq (poly_formulaToken hbs (psub hidx hL)) (pconst 4)
  have h4b := peq (poly_formulaToken hbs (psub hidx (pmul (pconst 2) hL))) (pconst 4)
  have b1 := ComputableInPolyTime.ite h4a (padd (psub hidx hL) (pconst 1)) (pmul (pconst 3) hL)
  have b2 := ComputableInPolyTime.ite h4b (psub hidx (pmul (pconst 2) hL)) (pmul (pconst 3) hL)
  exact ComputableInPolyTime.ite (plt hidx hL) hidx
    (ComputableInPolyTime.ite (plt hidx (pmul (pconst 2) hL)) b1
      (ComputableInPolyTime.ite (plt hidx (pmul (pconst 3) hL)) b2 hidx))

private lemma computableInPolyTime_rawEq :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      encodeBool (fun q ↦ rawEq q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hbs : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have ha : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hb : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2) := psnd
  have hL := hbs.comp computableInPolyTime_formulaNumTokens
  have brT := ComputableInPolyTime.ite (plt hb hL) (poly_subEq hbs ha hb)
    (ComputableInPolyTime.ite (peq hb (pmul (pconst 3) hL))
      (peq (poly_formulaToken hbs ha) (pconst 0)) (peq (poly_formulaToken hbs ha) (pconst 1)))
  have brF := ComputableInPolyTime.ite (plt hb hL)
    (ComputableInPolyTime.ite (peq ha (pmul (pconst 3) hL))
      (peq (poly_formulaToken hbs hb) (pconst 0)) (peq (poly_formulaToken hbs hb) (pconst 1)))
    (peq ha hb)
  exact ComputableInPolyTime.ite (plt ha hL) brT brF

private lemma computableInPolyTime_negRawEq :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      encodeBool (fun q ↦ negRawEq q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hbs : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have ha : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hb : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2) := psnd
  have hL := hbs.comp computableInPolyTime_formulaNumTokens
  exact (((plt ha hL).and (plt hb hL)).and
    (peq (poly_formulaToken hbs hb) (pconst 2))).and (poly_subEq hbs ha (padd hb (pconst 1)))

/-- `gridFormEq bs i j` is computable in polynomial time. -/
theorem computableInPolyTime_gridFormEq :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      encodeBool (fun q ↦ gridFormEq q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hbs : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have hi : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hj : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2) := psnd
  have n1 := (hbs.prodMk hi).comp computableInPolyTime_gridIsNeg
  have r1 := (hbs.prodMk hi).comp computableInPolyTime_gridInnerIdx
  have n2 := (hbs.prodMk hj).comp computableInPolyTime_gridIsNeg
  have r2 := (hbs.prodMk hj).comp computableInPolyTime_gridInnerIdx
  exact ComputableInPolyTime.ite (n1.beq_bool n2)
    (((hbs.prodMk r1).prodMk r2).comp computableInPolyTime_rawEq)
    (ComputableInPolyTime.ite n1
      (((hbs.prodMk r1).prodMk r2).comp computableInPolyTime_negRawEq)
      (((hbs.prodMk r2).prodMk r1).comp computableInPolyTime_negRawEq))

private lemma poly_gridFormEq {α αΓ : Type} {ea : α → List αΓ}
    {fbs : α → List Bool} {fi fj : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs)
    (hfi : ComputableInPolyTime ea unaryUnit fi) (hfj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun x ↦ gridFormEq (fbs x) (fi x) (fj x)) :=
  ((hfbs.prodMk hfi).prodMk hfj).comp computableInPolyTime_gridFormEq

/-- `extCard bs` is computable in polynomial time. -/
theorem computableInPolyTime_extCard :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit extCard :=
  (padd (pmul (pconst 3) computableInPolyTime_formulaNumTokens) (pconst 2)).count_lt
    (psnd.forall_lt (poly_gridFormEq (pfst.comp pfst) psnd (pfst.comp psnd)).not)

end Papers.arxiv_2507_09136
