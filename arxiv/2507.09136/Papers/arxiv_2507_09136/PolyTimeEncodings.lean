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

public import Papers.arxiv_2507_09136.FrameReductions
public import Papers.arxiv_2507_09136.VardiSmallModel
public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.Complexity.PolynomialHierarchy

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic

/-!
# Polynomial-Time Encodings, Formula Transformations, and Fragment Retractions

Canonical prefix-free bit-string encodings, polynomial-time formula checks and substitutions,
and polynomial-time 3-SAT reduction and fragment retractions for `arXiv:2507.09136`
(`main-3-eng-ds-3-arXiv.tex`).

## Main declarations

- **Encoding & decoders**: `formulaTokens`, `encodeModalFormula`, `encodeModalFormula_injective`,
  `le_length_encodeModalFormula`, `formulaNumTokens`, `formulaToken`, `subSize`, `subEnd`, `subEq`,
  `isValidFormulaBits`, `decodeModalFormulaOrTop`.
- **Fragments & polynomial-time checks/substitutions**: `FragFormula`, `VarFreeFormula`,
  `encodeFragFormula`, `encodeVarFreeFormula`, `modalSatSet`, `fragSatSet`, `fragLogicSet`,
  `varFreeSatSet`, `varFreeLogicSet`, `computableInPolyTime_usesVarsLt`,
  `computableInPolyTime_isVarFree`, `inP_usesVarsLt`, `inP_isVarFree`,
  `computableInPolyTime_neg`, `computableInPolyTime_subst1`, `computableInPolyTime_subst2`,
  `computableInPolyTime_subst3`, `computableInPolyTime_substGrz1`.
- **3-SAT reduction & retractions**: `threeSATToFormula`, `isPropositional_threeSATToFormula`,
  `threeSATToFormula_isSatisfiableIn_logicCl_iff`, `computableInPolyTime_threeSATToFormula`,
  `polyTimeManyOneReducible_threeSAT_logicClSat`, `embedModalToThreeSAT`,
  `retractThreeSATToModal`, `retractModalToFrag`, `embedFragToThreeSAT`, `retractThreeSATToFrag`,
  `retractModalToVarFree`, `embedVarFreeToThreeSAT`, `retractThreeSATToVarFree`.

## Source correspondence

- `main-3-eng-ds-3-arXiv.tex`: polynomial-time bit-string encodings,
  substitution maps for Theorems 1–3 and the $\mathrm{Grz}$ one-variable reduction, and
  polynomial-time fragment embeddings and retractions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_09136

open Computability

/-! ### Section 1: Canonical Polish Prefix Encoding and Structural Decoders -/

/-- Decidability of `usesVarsLt k φ` by structural recursion on `φ`. -/
instance instDecidableUsesVarsLt (k : ℕ) (φ : ModalFormula ℕ) : Decidable (usesVarsLt k φ) :=
  match φ with
  | .var n => inferInstanceAs (Decidable (n < k))
  | .top | .bot => isTrue trivial
  | .and ψ χ =>
    let _ := instDecidableUsesVarsLt k ψ; let _ := instDecidableUsesVarsLt k χ
    inferInstanceAs (Decidable (usesVarsLt k ψ ∧ usesVarsLt k χ))
  | .or ψ χ =>
    let _ := instDecidableUsesVarsLt k ψ; let _ := instDecidableUsesVarsLt k χ
    inferInstanceAs (Decidable (usesVarsLt k ψ ∧ usesVarsLt k χ))
  | .neg ψ | .box ψ | .dia ψ => instDecidableUsesVarsLt k ψ

/-- Computable Boolean decision procedure for `ModalFormula.IsVarFree`. -/
def decideIsVarFree (φ : ModalFormula ℕ) : Bool := decide (usesVarsLt 0 φ)

/-- `decideIsVarFree φ = true` holds iff `φ.IsVarFree`. -/
@[simp, grind =] theorem decideIsVarFree_eq_true_iff (φ : ModalFormula ℕ) :
    decideIsVarFree φ = true ↔ φ.IsVarFree := by
  simp [decideIsVarFree, usesVarsLt_zero_iff_isVarFree]

/-- Polish prefix token stream representing `φ : ModalFormula ℕ`:
`0` for $\top$, `1` for $\bot$, `2` for $\neg$, `3` for $\Box$, `4` for $\Diamond$,
`5` for $\land$, `6` for $\lor$, and `7 + k` for variable `k`. -/
def formulaTokens : ModalFormula ℕ → List ℕ
  | .top => [0] | .bot => [1] | .neg φ => 2 :: formulaTokens φ | .box φ => 3 :: formulaTokens φ
  | .dia φ => 4 :: formulaTokens φ | .and φ ψ => 5 :: (formulaTokens φ ++ formulaTokens ψ)
  | .or φ ψ => 6 :: (formulaTokens φ ++ formulaTokens ψ) | .var k => [7 + k]

/-- Definitional expansion of `formulaTokens`. -/
lemma formulaTokens_def (φ : ModalFormula ℕ) : formulaTokens φ = match φ with
    | .top => [0] | .bot => [1] | .neg ψ => 2 :: formulaTokens ψ
    | .box ψ => 3 :: formulaTokens ψ | .dia ψ => 4 :: formulaTokens ψ
    | .and ψ χ => 5 :: (formulaTokens ψ ++ formulaTokens χ)
    | .or ψ χ => 6 :: (formulaTokens ψ ++ formulaTokens χ) | .var k => [7 + k] := by
  cases φ <;> rfl

/-- `(formulaTokens φ).length` equals `φ.subformulaList.length`. -/
@[simp, grind =] theorem length_formulaTokens (φ : ModalFormula ℕ) :
    (formulaTokens φ).length = φ.subformulaList.length := by
  induction φ with
  | var _ | top | bot => rfl
  | neg _ ih | box _ ih | dia _ ih => simp [formulaTokens, ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [formulaTokens, ih₁, ih₂]

/-- Every formula has strictly positive subformula list length. -/
theorem length_subformulaList_pos (φ : ModalFormula ℕ) : 0 < φ.subformulaList.length := by
  rw [ModalFormula.subformulaList_def]; cases φ <;> simp

/-- `formulaTokens φ` is always nonempty. -/
theorem formulaTokens_ne_nil (φ : ModalFormula ℕ) : formulaTokens φ ≠ [] := fun h ↦ by
  have hl := congrArg List.length h; rw [length_formulaTokens] at hl
  simp only [List.length_nil] at hl
  have := length_subformulaList_pos φ; omega

/-- Canonical prefix-free bit-string encoding `encodeModalFormula : ModalFormula ℕ → List Bool`. -/
def encodeModalFormula (φ : ModalFormula ℕ) : List Bool := (formulaTokens φ).flatMap encodeUnaryNat

/-- Definitional expansion of `encodeModalFormula`. -/
lemma encodeModalFormula_def (φ : ModalFormula ℕ) :
    encodeModalFormula φ = (formulaTokens φ).flatMap encodeUnaryNat := rfl

private lemma filterMap_false_encodeUnaryNat (k : ℕ) :
    (encodeUnaryNat k).filterMap (fun b ↦ if b then none else some ()) = [()] := by
  rw [encodeUnaryNat_def, List.filterMap_append]
  have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  simp [hrep]

private lemma filterMap_false_flatMap_encodeUnaryNat (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      List.replicate ts.length () := by
  induction ts with
  | nil => rfl
  | cons k ts ih =>
    rw [List.flatMap_cons, List.filterMap_append, filterMap_false_encodeUnaryNat, ih,
      List.length_cons, List.replicate_succ, List.singleton_append]

private lemma flatMap_encodeUnaryNat_injective :
    Function.Injective (fun ts : List ℕ ↦ ts.flatMap encodeUnaryNat) := by
  intro ts₁ ts₂ heq
  have hlen : ts₁.length = ts₂.length := by
    have h := congrArg (fun bs ↦ (bs.filterMap fun b ↦ if b then none else some ()).length) heq
    simpa [filterMap_false_flatMap_encodeUnaryNat] using h
  refine List.ext_getElem hlen fun r hr₁ hr₂ ↦ ?_
  have htok := congrArg (fun bs ↦ nthUnaryToken bs r) heq
  simpa [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hr₂] using htok

/-- Number of subformulas of `φ` is bounded by `(encodeModalFormula φ).length`. -/
theorem le_length_encodeModalFormula (φ : ModalFormula ℕ) :
    φ.subformulaList.length ≤ (encodeModalFormula φ).length := by
  have h := congrArg List.length (filterMap_false_flatMap_encodeUnaryNat (formulaTokens φ))
  rw [List.length_replicate, length_formulaTokens] at h
  rw [encodeModalFormula_def, ← h]; exact List.length_filterMap_le _ _

/-- Token count of `bs : List Bool`, counting `false` delimiters. -/
def formulaNumTokens (bs : List Bool) : ℕ :=
  (bs.filterMap fun b ↦ if b then none else some ()).length

/-- Definitional expansion of `formulaNumTokens`. -/
lemma formulaNumTokens_def (bs : List Bool) :
    formulaNumTokens bs = (bs.filterMap fun b ↦ if b then none else some ()).length := rfl

@[simp, grind =] theorem formulaNumTokens_encodeModalFormula (φ : ModalFormula ℕ) :
    formulaNumTokens (encodeModalFormula φ) = φ.subformulaList.length := by
  rw [formulaNumTokens_def, encodeModalFormula_def, filterMap_false_flatMap_encodeUnaryNat,
    List.length_replicate, length_formulaTokens]

/-- Extracting the `r`-th token from an encoded formula bit-string. -/
def formulaToken (bs : List Bool) (r : ℕ) : ℕ := nthUnaryToken bs r

/-- Definitional expansion of `formulaToken`. -/
lemma formulaToken_def (bs : List Bool) (r : ℕ) : formulaToken bs r = nthUnaryToken bs r := rfl

@[simp, grind =] theorem formulaToken_encodeModalFormula (φ : ModalFormula ℕ) (r : ℕ) :
    formulaToken (encodeModalFormula φ) r = (formulaTokens φ).getD r 0 := by
  rw [formulaToken_def, encodeModalFormula_def, nthUnaryToken_flatMap_encodeUnaryNat]

private def decodeTokensFuel : ℕ → List ℕ → Option (ModalFormula ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, t :: ts =>
    if t = 0 then some (.top, ts)
    else if t = 1 then some (.bot, ts)
    else if t = 2 then (decodeTokensFuel fuel ts).map fun p ↦ (.neg p.1, p.2)
    else if t = 3 then (decodeTokensFuel fuel ts).map fun p ↦ (.box p.1, p.2)
    else if t = 4 then (decodeTokensFuel fuel ts).map fun p ↦ (.dia p.1, p.2)
    else if t = 5 then (decodeTokensFuel fuel ts).bind fun p ↦
      (decodeTokensFuel fuel p.2).map fun q ↦ (.and p.1 q.1, q.2)
    else if t = 6 then (decodeTokensFuel fuel ts).bind fun p ↦
      (decodeTokensFuel fuel p.2).map fun q ↦ (.or p.1 q.1, q.2)
    else some (.var (t - 7), ts)

private lemma decodeTokensFuel_formulaTokens (φ : ModalFormula ℕ) :
    ∀ fuel rest, (formulaTokens φ).length ≤ fuel →
      decodeTokensFuel fuel (formulaTokens φ ++ rest) = some (φ, rest) := by
  induction φ with
  | top | bot =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [formulaTokens] at hf
    | succ _ => rfl
  | var k =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [formulaTokens] at hf
    | succ _ =>
      simp only [formulaTokens, List.singleton_append, decodeTokensFuel]
      simp [show 7 + k ≠ 1 by omega, show 7 + k ≠ 2 by omega, show 7 + k ≠ 3 by omega,
        show 7 + k ≠ 4 by omega, show 7 + k ≠ 5 by omega, show 7 + k ≠ 6 by omega]
  | neg _ ih | box _ ih | dia _ ih =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [formulaTokens] at hf
    | succ f =>
      simp only [formulaTokens, length_formulaTokens, List.length_cons] at hf
      simp [formulaTokens, decodeTokensFuel, ih f rest (by rw [length_formulaTokens]; omega)]
  | and _ χ ih₁ ih₂ | or _ χ ih₁ ih₂ =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [formulaTokens] at hf
    | succ f =>
      simp only [formulaTokens, length_formulaTokens, List.length_cons, List.length_append] at hf
      simp only [formulaTokens, List.cons_append, List.append_assoc, decodeTokensFuel]
      rw [ih₁ f (formulaTokens χ ++ rest) (by rw [length_formulaTokens]; omega)]
      simp [ih₂ f rest (by rw [length_formulaTokens]; omega)]

/-- Injectivity of `formulaTokens`. -/
theorem formulaTokens_injective : Function.Injective formulaTokens := fun φ₁ φ₂ heq ↦ by
  let f := max (formulaTokens φ₁).length (formulaTokens φ₂).length
  have h1 := decodeTokensFuel_formulaTokens φ₁ f [] (le_max_left _ _)
  have h2 := decodeTokensFuel_formulaTokens φ₂ f [] (le_max_right _ _)
  rw [heq] at h1; simpa using h1.symm.trans h2

/-- `encodeModalFormula` is injective on `ModalFormula ℕ`. -/
theorem encodeModalFormula_injective : Function.Injective encodeModalFormula :=
  fun _ _ h ↦ formulaTokens_injective (flatMap_encodeUnaryNat_injective h)

private lemma slice_unary_step {φ : ModalFormula ℕ} {op : ℕ}
    {wrap : ModalFormula ℕ → ModalFormula ℕ}
    (hsub : (wrap φ).subformulaList = wrap φ :: φ.subformulaList)
    (htok : formulaTokens (wrap φ) = op :: formulaTokens φ)
    (ih : ∀ {r : ℕ} (hr : r < φ.subformulaList.length),
      r + (φ.subformulaList[r]'hr).subformulaList.length ≤ φ.subformulaList.length ∧
      ((φ.subformulaList.drop r).take (φ.subformulaList[r]'hr).subformulaList.length =
        (φ.subformulaList[r]'hr).subformulaList) ∧
      (((formulaTokens φ).drop r).take (φ.subformulaList[r]'hr).subformulaList.length =
        formulaTokens (φ.subformulaList[r]'hr))) :
    ∀ {r : ℕ} (hr : r < (wrap φ).subformulaList.length),
      r + ((wrap φ).subformulaList[r]'hr).subformulaList.length ≤ (wrap φ).subformulaList.length ∧
      (((wrap φ).subformulaList.drop r).take
          ((wrap φ).subformulaList[r]'hr).subformulaList.length =
        ((wrap φ).subformulaList[r]'hr).subformulaList) ∧
      (((formulaTokens (wrap φ)).drop r).take
          ((wrap φ).subformulaList[r]'hr).subformulaList.length =
        formulaTokens ((wrap φ).subformulaList[r]'hr)) := by
  intro r hr; cases r with
  | zero =>
    have h0 : (wrap φ).subformulaList[0]'hr = wrap φ := by simp [hsub]
    rw [h0]; refine ⟨by omega, by simp [List.take_length], ?_⟩
    rw [List.drop_zero, ← length_formulaTokens (wrap φ), List.take_length]
  | succ r' =>
    have hr' : r' < φ.subformulaList.length := by rw [hsub, List.length_cons] at hr; omega
    obtain ⟨h1, h2, h3⟩ := ih hr'
    have hget : (wrap φ).subformulaList[r' + 1]'hr = φ.subformulaList[r']'hr' := by simp [hsub]
    rw [hget]; simp only [hsub, htok, List.length_cons, List.drop_succ_cons]
    exact ⟨by omega, h2, h3⟩

private lemma slice_binary_step {ψ χ : ModalFormula ℕ} {op : ℕ}
    {wrap : ModalFormula ℕ → ModalFormula ℕ → ModalFormula ℕ}
    (hsub : (wrap ψ χ).subformulaList = wrap ψ χ :: (ψ.subformulaList ++ χ.subformulaList))
    (htok : formulaTokens (wrap ψ χ) = op :: (formulaTokens ψ ++ formulaTokens χ))
    (ih₁ : ∀ {r : ℕ} (hr : r < ψ.subformulaList.length),
      r + (ψ.subformulaList[r]'hr).subformulaList.length ≤ ψ.subformulaList.length ∧
      ((ψ.subformulaList.drop r).take (ψ.subformulaList[r]'hr).subformulaList.length =
        (ψ.subformulaList[r]'hr).subformulaList) ∧
      (((formulaTokens ψ).drop r).take (ψ.subformulaList[r]'hr).subformulaList.length =
        formulaTokens (ψ.subformulaList[r]'hr)))
    (ih₂ : ∀ {r : ℕ} (hr : r < χ.subformulaList.length),
      r + (χ.subformulaList[r]'hr).subformulaList.length ≤ χ.subformulaList.length ∧
      ((χ.subformulaList.drop r).take (χ.subformulaList[r]'hr).subformulaList.length =
        (χ.subformulaList[r]'hr).subformulaList) ∧
      (((formulaTokens χ).drop r).take (χ.subformulaList[r]'hr).subformulaList.length =
        formulaTokens (χ.subformulaList[r]'hr))) :
    ∀ {r : ℕ} (hr : r < (wrap ψ χ).subformulaList.length),
      r + ((wrap ψ χ).subformulaList[r]'hr).subformulaList.length ≤
        (wrap ψ χ).subformulaList.length ∧
      (((wrap ψ χ).subformulaList.drop r).take
          ((wrap ψ χ).subformulaList[r]'hr).subformulaList.length =
        ((wrap ψ χ).subformulaList[r]'hr).subformulaList) ∧
      (((formulaTokens (wrap ψ χ)).drop r).take
          ((wrap ψ χ).subformulaList[r]'hr).subformulaList.length =
        formulaTokens ((wrap ψ χ).subformulaList[r]'hr)) := by
  intro r hr; cases r with
  | zero =>
    have h0 : (wrap ψ χ).subformulaList[0]'hr = wrap ψ χ := by simp [hsub]
    rw [h0]; refine ⟨by omega, by simp [List.take_length], ?_⟩
    rw [List.drop_zero, ← length_formulaTokens (wrap ψ χ), List.take_length]
  | succ r' =>
    have hr' : r' < ψ.subformulaList.length + χ.subformulaList.length := by
      rw [hsub, List.length_cons, List.length_append] at hr; omega
    by_cases hlt : r' < ψ.subformulaList.length
    · obtain ⟨h1, h2, h3⟩ := ih₁ hlt
      have hget : (wrap ψ χ).subformulaList[r' + 1]'hr = ψ.subformulaList[r']'hlt := by
        simp [hsub, List.getElem_append_left hlt]
      have hdrop : (wrap ψ χ).subformulaList.drop (r' + 1) =
          ψ.subformulaList.drop r' ++ χ.subformulaList := by
        simp [hsub, List.drop_append_of_le_length hlt.le]
      have hdrop_t : (formulaTokens (wrap ψ χ)).drop (r' + 1) =
          (formulaTokens ψ).drop r' ++ formulaTokens χ := by
        simp [htok, List.drop_append_of_le_length, length_formulaTokens, hlt.le]
      rw [hget]; refine ⟨by rw [hsub, List.length_cons, List.length_append]; omega, ?_, ?_⟩
      · rw [hdrop, List.take_append_of_le_length (by simp; omega)]; exact h2
      · rw [hdrop_t, List.take_append_of_le_length (by simp [length_formulaTokens]; omega)]
        exact h3
    · have hle : ψ.subformulaList.length ≤ r' := by omega
      have hr'' : r' - ψ.subformulaList.length < χ.subformulaList.length := by omega
      obtain ⟨h1, h2, h3⟩ := ih₂ hr''
      have hget : (wrap ψ χ).subformulaList[r' + 1]'hr =
          χ.subformulaList[r' - ψ.subformulaList.length]'hr'' := by
        simp [hsub, List.getElem_append_right hle]
      have hdrop : (wrap ψ χ).subformulaList.drop (r' + 1) =
          χ.subformulaList.drop (r' - ψ.subformulaList.length) := by
        rw [hsub, List.drop_succ_cons, List.drop_append, List.drop_eq_nil_of_le hle,
          List.nil_append]
      have hdrop_t : (formulaTokens (wrap ψ χ)).drop (r' + 1) =
          (formulaTokens χ).drop (r' - ψ.subformulaList.length) := by
        rw [htok, List.drop_succ_cons, List.drop_append,
          List.drop_eq_nil_of_le (by rw [length_formulaTokens]; exact hle), List.nil_append,
          length_formulaTokens]
      rw [hget]; exact ⟨by rw [hsub, List.length_cons, List.length_append]; omega,
        hdrop ▸ h2, hdrop_t ▸ h3⟩

/-- Contiguous slice alignment between `φ.subformulaList` and `formulaTokens φ`. -/
theorem subformulaList_slice (φ : ModalFormula ℕ) :
    ∀ {r : ℕ} (hr : r < φ.subformulaList.length),
      r + (φ.subformulaList[r]'hr).subformulaList.length ≤ φ.subformulaList.length ∧
      ((φ.subformulaList.drop r).take (φ.subformulaList[r]'hr).subformulaList.length =
        (φ.subformulaList[r]'hr).subformulaList) ∧
      (((formulaTokens φ).drop r).take (φ.subformulaList[r]'hr).subformulaList.length =
        formulaTokens (φ.subformulaList[r]'hr)) := by
  induction φ with
  | top | bot | var _ =>
    intro r hr; simp only [ModalFormula.subformulaList_def, List.length_singleton] at hr
    obtain rfl : r = 0 := by omega
    simp [ModalFormula.subformulaList_def, formulaTokens]
  | neg _ ih => exact slice_unary_step rfl rfl ih
  | box _ ih => exact slice_unary_step rfl rfl ih
  | dia _ ih => exact slice_unary_step rfl rfl ih
  | and _ _ ih₁ ih₂ => exact slice_binary_step rfl rfl ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact slice_binary_step rfl rfl ih₁ ih₂

/-- Predicate characterizing binary operator tokens (`5` for `and`, `6` for `or`). -/
def isBinaryTok (t : ℕ) : Bool := t == 5 || t == 6

/-- Predicate characterizing leaf tokens (`0` for `top`, `1` for `bot`, `≥ 7` for `var`). -/
def isLeafTok (t : ℕ) : Bool := t == 0 || t == 1 || decide (7 ≤ t)

@[simp] private lemma isBinaryTok_add_seven (k : ℕ) : isBinaryTok (7 + k) = false := by
  simp only [isBinaryTok, Bool.or_eq_false_iff]; constructor <;> simp <;> omega

@[simp] private lemma isLeafTok_add_seven (k : ℕ) : isLeafTok (7 + k) = true := by
  simp [isLeafTok]

private def tokPlus (ts : List ℕ) : ℕ := (ts.filter isBinaryTok).length
private def tokMinus (ts : List ℕ) : ℕ := (ts.filter isLeafTok).length

private lemma tokPlus_append (a b : List ℕ) : tokPlus (a ++ b) = tokPlus a + tokPlus b := by
  simp [tokPlus, List.filter_append]

private lemma tokMinus_append (a b : List ℕ) : tokMinus (a ++ b) = tokMinus a + tokMinus b := by
  simp [tokMinus, List.filter_append]

private lemma tokPlus_cons (t : ℕ) (ts : List ℕ) :
    tokPlus (t :: ts) = (if isBinaryTok t then 1 else 0) + tokPlus ts := by
  simp only [tokPlus, List.filter_cons]
  split_ifs with h <;> simp [Nat.add_comm]

private lemma tokMinus_cons (t : ℕ) (ts : List ℕ) :
    tokMinus (t :: ts) = (if isLeafTok t then 1 else 0) + tokMinus ts := by
  simp only [tokMinus, List.filter_cons]
  split_ifs with h <;> simp [Nat.add_comm]

private lemma tokPlus_formulaTokens (φ : ModalFormula ℕ) :
    1 + tokPlus (formulaTokens φ) = tokMinus (formulaTokens φ) := by
  induction φ with
  | top | bot => simp [formulaTokens, isBinaryTok, isLeafTok, tokPlus, tokMinus]
  | var _ => simp [formulaTokens, isBinaryTok, isLeafTok, tokPlus, tokMinus]; omega
  | neg _ ih | box _ ih | dia _ ih =>
    simpa [formulaTokens, tokPlus_cons, tokMinus_cons, isBinaryTok, isLeafTok] using ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp only [formulaTokens, tokPlus_cons, tokMinus_cons, tokPlus_append, tokMinus_append,
      isBinaryTok, isLeafTok]
    norm_num at *; omega

private lemma tokMinus_take_unary {t : ℕ} (ht : isBinaryTok t = false ∧ isLeafTok t = false)
    {ts : List ℕ}
    (ih : ∀ k, 1 ≤ k → k < ts.length → tokMinus (ts.take k) < 1 + tokPlus (ts.take k)) :
    ∀ k, 1 ≤ k → k < (t :: ts).length →
      tokMinus ((t :: ts).take k) < 1 + tokPlus ((t :: ts).take k) := by
  intro k hk hlt; cases k with
  | zero => omega
  | succ k' => cases k' with
    | zero => simp [ht.1, ht.2, tokPlus, tokMinus]
    | succ m =>
      have hm := ih (m + 1) (by omega) (by simp at hlt; omega)
      simp only [List.take_succ_cons, tokPlus_cons, tokMinus_cons, ht.1, ht.2,
        Bool.false_eq_true, ite_false] at hm ⊢
      omega

private lemma tokMinus_take_binary {t : ℕ} (hb : isBinaryTok t = true) (hl : isLeafTok t = false)
    {ts₁ ts₂ : List ℕ} (hbal : 1 + tokPlus ts₁ = tokMinus ts₁)
    (ih₁ : ∀ k, 1 ≤ k → k < ts₁.length → tokMinus (ts₁.take k) < 1 + tokPlus (ts₁.take k))
    (ih₂ : ∀ k, 1 ≤ k → k < ts₂.length → tokMinus (ts₂.take k) < 1 + tokPlus (ts₂.take k)) :
    ∀ k, 1 ≤ k → k < (t :: (ts₁ ++ ts₂)).length →
      tokMinus ((t :: (ts₁ ++ ts₂)).take k) < 1 + tokPlus ((t :: (ts₁ ++ ts₂)).take k) := by
  intro k hk hlt; cases k with
  | zero => omega
  | succ k' => cases k' with
    | zero => simp [hb, hl, tokPlus, tokMinus]
    | succ m =>
      have hnil : tokPlus [] = 0 ∧ tokMinus [] = 0 := ⟨rfl, rfl⟩
      simp only [List.take_succ_cons, tokPlus_cons, tokMinus_cons, hb, hl,
        Bool.false_eq_true, ite_true, ite_false, List.take_append, tokPlus_append, tokMinus_append]
      by_cases hm : m + 1 < ts₁.length
      · have h1 := ih₁ (m + 1) (by omega) hm
        rw [show m + 1 - ts₁.length = 0 by omega, List.take_zero, hnil.1, hnil.2]; omega
      · by_cases heq : m + 1 = ts₁.length
        · rw [show m + 1 - ts₁.length = 0 by omega, List.take_zero,
            List.take_of_length_le (by omega), hnil.1, hnil.2]
          omega
        · have h2 := ih₂ (m + 1 - ts₁.length) (by omega) (by simp at hlt; omega)
          rw [List.take_of_length_le (by omega)]; omega

private lemma tokMinus_take_lt_of_lt (φ : ModalFormula ℕ) :
    ∀ k : ℕ, 1 ≤ k → k < (formulaTokens φ).length →
      tokMinus ((formulaTokens φ).take k) < 1 + tokPlus ((formulaTokens φ).take k) := by
  induction φ with
  | top | bot | var _ => intro k hk hlt; simp [formulaTokens] at hlt; omega
  | neg _ ih => exact tokMinus_take_unary ⟨rfl, rfl⟩ ih
  | box _ ih => exact tokMinus_take_unary ⟨rfl, rfl⟩ ih
  | dia _ ih => exact tokMinus_take_unary ⟨rfl, rfl⟩ ih
  | and ψ _ ih₁ ih₂ => exact tokMinus_take_binary rfl rfl (tokPlus_formulaTokens ψ) ih₁ ih₂
  | or ψ _ ih₁ ih₂ => exact tokMinus_take_binary rfl rfl (tokPlus_formulaTokens ψ) ih₁ ih₂

private lemma exists_formula_of_tokens_invariant :
    ∀ n : ℕ, ∀ ts : List ℕ, ts.length = n → 1 ≤ ts.length →
      (∀ k, 1 ≤ k → k < ts.length → tokMinus (ts.take k) < 1 + tokPlus (ts.take k)) →
      1 + tokPlus ts = tokMinus ts →
      ∃ φ : ModalFormula ℕ, formulaTokens φ = ts := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ts hn hpos hpre hend; cases ts with
    | nil => simp at hpos
    | cons t₀ rest =>
      by_cases hleaf : isLeafTok t₀ = true
      · have hbin : isBinaryTok t₀ = false := by
          simp only [isLeafTok, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hleaf
          simp only [isBinaryTok, Bool.or_eq_false_iff]
          rcases hleaf with (rfl | rfl) | h7 <;> constructor <;> simp <;> omega
        have hnil : rest = [] := by
          by_contra hne
          have hlt := hpre 1 le_rfl (by simp [List.length_pos_of_ne_nil hne])
          simp [hleaf, hbin, tokPlus, tokMinus] at hlt
        subst hnil
        simp only [isLeafTok, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hleaf
        rcases hleaf with (rfl | rfl) | h7
        exacts [⟨.top, rfl⟩, ⟨.bot, rfl⟩, ⟨.var (t₀ - 7), by simp [formulaTokens]; omega⟩]
      · by_cases hbin : isBinaryTok t₀ = true
        · have hrest_pos : 1 ≤ rest.length := by
            by_contra h0; obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by omega)
            simp [hbin, hleaf, tokPlus, tokMinus] at hend
          have hrest_end : 2 + tokPlus rest = tokMinus rest := by
            simp only [tokPlus_cons, tokMinus_cons, hbin, hleaf,
              Bool.false_eq_true, ite_true, ite_false] at hend
            omega
          have hrest_pre : ∀ m, m < rest.length →
              tokMinus (rest.take m) < 2 + tokPlus (rest.take m) := fun m hm ↦ by
            have hlt := hpre (m + 1) (by omega) (by simp; omega)
            simp only [List.take_succ_cons, tokPlus_cons, tokMinus_cons, hbin, hleaf,
              Bool.false_eq_true, ite_true, ite_false] at hlt
            omega
          classical
          have hex : ∃ m : ℕ, m ≤ rest.length ∧
              1 + tokPlus (rest.take m) ≤ tokMinus (rest.take m) :=
            ⟨rest.length, le_rfl, by simp [List.take_of_length_le]; omega⟩
          let m₀ := Nat.find hex
          have hm₀_spec : m₀ ≤ rest.length ∧
              1 + tokPlus (rest.take m₀) ≤ tokMinus (rest.take m₀) := Nat.find_spec hex
          have hm₀_pos : 1 ≤ m₀ := by
            by_contra h0
            have hm0 : m₀ = 0 := by omega
            rw [hm0] at hm₀_spec
            simp [tokPlus, tokMinus] at hm₀_spec
          have hm₀_lt : m₀ < rest.length := by
            by_contra hge
            have hprev_lt : tokMinus (rest.take (rest.length - 1)) <
                1 + tokPlus (rest.take (rest.length - 1)) := by
              by_contra hle
              exact Nat.find_min hex (show rest.length - 1 < m₀ by omega)
                ⟨by omega, Nat.not_lt.mp hle⟩
            have hget : rest[rest.length - 1]? = some (rest[rest.length - 1]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            have hstep : rest =
                rest.take (rest.length - 1) ++ [rest[rest.length - 1]'(by omega)] := by
              have ht := List.take_add_one (l := rest) (i := rest.length - 1)
              rwa [hget, show rest.length - 1 + 1 = rest.length by omega,
                List.take_of_length_le le_rfl] at ht
            have hsing : tokMinus [rest[rest.length - 1]'(by omega)] ≤ 1 := by
              change (List.filter isLeafTok _).length ≤ 1; exact List.length_filter_le _ _
            conv_lhs at hrest_end => rw [hstep, tokPlus_append]
            conv_rhs at hrest_end => rw [hstep, tokMinus_append]
            omega
          have hm₀_eq : 1 + tokPlus (rest.take m₀) = tokMinus (rest.take m₀) := by
            have hprev_lt : tokMinus (rest.take (m₀ - 1)) <
                1 + tokPlus (rest.take (m₀ - 1)) := by
              by_contra hle
              exact Nat.find_min hex (show m₀ - 1 < m₀ by omega) ⟨by omega, Nat.not_lt.mp hle⟩
            have hget : rest[m₀ - 1]? = some (rest[m₀ - 1]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            have hm1 : m₀ - 1 + 1 = m₀ := by omega
            have hstep : rest.take m₀ =
                rest.take (m₀ - 1) ++ [rest[m₀ - 1]'(by omega)] := by
              simpa only [hm1, hget, Option.toList_some] using
                (List.take_add_one (l := rest) (i := m₀ - 1))
            have hsing : tokMinus [rest[m₀ - 1]'(by omega)] ≤ 1 := by
              change (List.filter isLeafTok _).length ≤ 1; exact List.length_filter_le _ _
            rw [hstep, tokPlus_append, tokMinus_append] at hm₀_spec ⊢; omega
          have hleft_pre : ∀ k, 1 ≤ k → k < (rest.take m₀).length →
              tokMinus ((rest.take m₀).take k) < 1 + tokPlus ((rest.take m₀).take k) := by
            intro k _ hlt
            rw [List.take_take, Nat.min_eq_left (by simp at hlt; omega)]
            by_contra hle; exact Nat.find_min hex (show k < m₀ by simp at hlt; omega)
              ⟨by simp at hlt; omega, Nat.not_lt.mp hle⟩
          obtain ⟨ψ, hψ⟩ := ih (rest.take m₀).length (by simp at hn ⊢; omega) (rest.take m₀) rfl
            (by simp; omega) hleft_pre hm₀_eq
          let right := rest.drop m₀
          have hright_len : right.length = rest.length - m₀ := List.length_drop
          have hsplit_rest : rest.take m₀ ++ right = rest := List.take_append_drop m₀ rest
          have hright_end : 1 + tokPlus right = tokMinus right := by
            have hp := congrArg tokPlus hsplit_rest; have hm := congrArg tokMinus hsplit_rest
            rw [tokPlus_append] at hp; rw [tokMinus_append] at hm; omega
          have hright_pre : ∀ k, 1 ≤ k → k < right.length →
              tokMinus (right.take k) < 1 + tokPlus (right.take k) := fun k _ hlt ↦ by
            have hcat : rest.take (m₀ + k) = rest.take m₀ ++ right.take k := by
              simpa [right] using (List.take_add (i := m₀) (j := k) (l := rest))
            have hlt' := hrest_pre (m₀ + k) (by rw [hright_len] at hlt; omega)
            rw [hcat, tokPlus_append, tokMinus_append] at hlt'; omega
          obtain ⟨χ, hχ⟩ := ih right.length (by rw [hright_len]; simp at hn ⊢; omega) right rfl
            (by rw [hright_len]; omega) hright_pre hright_end
          simp only [isBinaryTok, Bool.or_eq_true, beq_iff_eq] at hbin
          rcases hbin with rfl | rfl
          exacts [⟨.and ψ χ, by simp [formulaTokens, hψ, hχ, hsplit_rest]⟩,
            ⟨.or ψ χ, by simp [formulaTokens, hψ, hχ, hsplit_rest]⟩]
        · have ht_unary : t₀ = 2 ∨ t₀ = 3 ∨ t₀ = 4 := by
            rcases t₀ with _ | _ | _ | _ | _ | _ | _ | _ <;>
              simp_all [isLeafTok, isBinaryTok]
          have hrest_pos : 1 ≤ rest.length := by
            by_contra h0; obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by omega)
            simp [hbin, hleaf, tokPlus, tokMinus] at hend
          have hrest_end : 1 + tokPlus rest = tokMinus rest := by
            simp only [tokPlus_cons, tokMinus_cons, hbin, hleaf,
              Bool.false_eq_true, ite_false] at hend
            omega
          have hrest_pre : ∀ k, 1 ≤ k → k < rest.length →
              tokMinus (rest.take k) < 1 + tokPlus (rest.take k) := fun k _ hlt ↦ by
            have hlt' := hpre (k + 1) (by omega) (by simp; omega)
            simp only [List.take_succ_cons, tokPlus_cons, tokMinus_cons, hbin, hleaf,
              Bool.false_eq_true, ite_false] at hlt'
            omega
          obtain ⟨ψ, hψ⟩ := ih rest.length (by simp at hn; omega) rest rfl hrest_pos hrest_pre
            hrest_end
          rcases ht_unary with rfl | rfl | rfl
          exacts [⟨.neg ψ, by simp [formulaTokens, hψ]⟩, ⟨.box ψ, by simp [formulaTokens, hψ]⟩,
            ⟨.dia ψ, by simp [formulaTokens, hψ]⟩]

/-- Number of binary operator tokens (`and`/`or`) in `[r, j)` of a bit-string encoding. -/
def plusCount (bs : List Bool) (r j : ℕ) : ℕ :=
  ((List.range j).filter fun t ↦ decide (r ≤ t) && isBinaryTok (formulaToken bs t)).length

/-- Number of leaf tokens (`top`/`bot`/`var`) in `[r, j)` of a bit-string encoding. -/
def minusCount (bs : List Bool) (r j : ℕ) : ℕ :=
  ((List.range j).filter fun t ↦ decide (r ≤ t) && isLeafTok (formulaToken bs t)).length

private lemma count_filter_range_eq_filter_slice (ts : List ℕ) (P : ℕ → Bool) {r j : ℕ}
    (hrj : r ≤ j) (hj : j ≤ ts.length) :
    ((List.range j).filter fun t ↦ decide (r ≤ t) && P (ts.getD t 0)).length =
      (((ts.drop r).take (j - r)).filter P).length := by
  induction j with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | succ j ih =>
    by_cases hr : r ≤ j
    · rw [List.range_succ, List.filter_append, List.length_append, ih hr (by omega)]
      have hidx : r + (j - r) = j := by omega
      have hget : (ts.drop r)[j - r]? = some (ts[j]'(by omega)) := by
        rw [List.getElem?_drop, hidx, List.getElem?_eq_getElem (by omega)]
      have htake : (ts.drop r).take (j + 1 - r) =
          (ts.drop r).take (j - r) ++ [ts[j]'(by omega)] := by
        rw [← show j - r + 1 = j + 1 - r by omega, List.take_add_one, hget]; simp
      rw [htake, List.filter_append, List.length_append, List.filter_singleton,
        List.filter_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      by_cases hP : P (ts[j]'(by omega)) <;> simp [hr, hP]
    · obtain rfl : r = j + 1 := by omega
      have hnil : (List.range (j + 1)).filter
          (fun t ↦ decide (j + 1 ≤ t) && P (ts.getD t 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro t ht
        simp only [List.mem_range] at ht; simp [show ¬ (j + 1 ≤ t) by omega]
      rw [hnil]; simp

private lemma plusCount_flatMap (ts : List ℕ) {r j : ℕ} (hrj : r ≤ j) (hj : j ≤ ts.length) :
    plusCount (ts.flatMap encodeUnaryNat) r j = tokPlus ((ts.drop r).take (j - r)) := by
  simp only [plusCount, formulaToken, nthUnaryToken_flatMap_encodeUnaryNat, tokPlus]
  exact count_filter_range_eq_filter_slice ts isBinaryTok hrj hj

private lemma minusCount_flatMap (ts : List ℕ) {r j : ℕ} (hrj : r ≤ j) (hj : j ≤ ts.length) :
    minusCount (ts.flatMap encodeUnaryNat) r j = tokMinus ((ts.drop r).take (j - r)) := by
  simp only [minusCount, formulaToken, nthUnaryToken_flatMap_encodeUnaryNat, tokMinus]
  exact count_filter_range_eq_filter_slice ts isLeafTok hrj hj

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

/-- Subformula token length starting at index `r`, computed purely from token arity balance. -/
def subSize (bs : List Bool) (r : ℕ) : ℕ :=
  let L := formulaNumTokens bs
  1 + ((List.range L).filter fun d ↦
    decide (r + 1 + d < L) &&
      ((List.range (d + 1)).all fun k ↦
        decide (minusCount bs r (r + 1 + k) < 1 + plusCount bs r (r + 1 + k)))).length

/-- Exclusive end index `r + subSize bs r` of the subformula rooted at token `r`. -/
def subEnd (bs : List Bool) (r : ℕ) : ℕ := r + subSize bs r
/-- Definitional expansion of `subEnd`. -/
lemma subEnd_def (bs : List Bool) (r : ℕ) : subEnd bs r = r + subSize bs r := rfl

/-- On `encodeModalFormula φ`, `subSize` at `r < φ.subformulaList.length` recovers
`(φ.subformulaList[r]).subformulaList.length`. -/
theorem subSize_encodeModalFormula (φ : ModalFormula ℕ) {r : ℕ}
    (hr : r < φ.subformulaList.length) :
    subSize (encodeModalFormula φ) r = (φ.subformulaList[r]'hr).subformulaList.length := by
  obtain ⟨hbound, _, hslice⟩ := subformulaList_slice φ hr
  set ψ := φ.subformulaList[r]'hr
  set S := ψ.subformulaList.length
  have hSpos : 1 ≤ S := length_subformulaList_pos ψ
  have hbal : ∀ d : ℕ, d < φ.subformulaList.length →
      (decide (r + 1 + d < φ.subformulaList.length) &&
        ((List.range (d + 1)).all fun k ↦
          decide (minusCount (encodeModalFormula φ) r (r + 1 + k) <
            1 + plusCount (encodeModalFormula φ) r (r + 1 + k)))) = decide (d < S - 1) := by
    intro d hd; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨_, hall⟩; by_contra hge
      have hfail := hall (S - 1) (by omega)
      have hlenb : r + S ≤ (formulaTokens φ).length := by
        rw [length_formulaTokens]; exact hbound
      rw [show r + 1 + (S - 1) = r + S by omega, encodeModalFormula_def,
        minusCount_flatMap (formulaTokens φ) (by omega) hlenb,
        plusCount_flatMap (formulaTokens φ) (by omega) hlenb,
        show r + S - r = S by omega, hslice] at hfail
      have heq := tokPlus_formulaTokens ψ; omega
    · intro hdS; refine ⟨by omega, fun k hk ↦ ?_⟩
      have hlen_le : r + 1 + k ≤ (formulaTokens φ).length := by rw [length_formulaTokens]; omega
      rw [encodeModalFormula_def, minusCount_flatMap (formulaTokens φ) (by omega) hlen_le,
        plusCount_flatMap (formulaTokens φ) (by omega) hlen_le, show r + 1 + k - r = k + 1 by omega,
        show ((formulaTokens φ).drop r).take (k + 1) = (formulaTokens ψ).take (k + 1) by
          rw [← hslice, List.take_take, Nat.min_eq_left (by omega)]]
      exact tokMinus_take_lt_of_lt ψ (k + 1) (by omega) (by rw [length_formulaTokens]; omega)
  rw [subSize, formulaNumTokens_encodeModalFormula,
    List.filter_congr fun d hd ↦ hbal d (List.mem_range.mp hd)]
  have hflt : (List.range φ.subformulaList.length).filter (fun d ↦ decide (d < S - 1)) =
      List.range (S - 1) := by
    rw [← show S - 1 + (φ.subformulaList.length - (S - 1)) = φ.subformulaList.length by omega,
      list_range_add, List.filter_append]
    have h1 : (List.range (S - 1)).filter (fun d ↦ decide (d < S - 1)) = List.range (S - 1) :=
      List.filter_eq_self.mpr fun d hd ↦ by simp [List.mem_range.mp hd]
    have h2 : ((List.range (φ.subformulaList.length - (S - 1))).map (S - 1 + ·)).filter
        (fun d ↦ decide (d < S - 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      rintro d hd; rcases List.mem_map.mp hd with ⟨x, _, rfl⟩; simp
    rw [h1, h2, List.append_nil]
  rw [hflt, List.length_range]; omega

/-- Bit-string equality test `subEq bs r₁ r₂` deciding equality of subformulas at `r₁`, `r₂`. -/
def subEq (bs : List Bool) (r₁ r₂ : ℕ) : Bool :=
  let s := subSize bs r₁
  decide (s = subSize bs r₂) &&
    (List.range s).all fun d ↦ decide (formulaToken bs (r₁ + d) = formulaToken bs (r₂ + d))

/-- On `encodeModalFormula φ`, `subEq` decides equality of `φ.subformulaList[r₁]` and
`φ.subformulaList[r₂]`. -/
theorem subEq_encodeModalFormula_iff (φ : ModalFormula ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < φ.subformulaList.length) (hr₂ : r₂ < φ.subformulaList.length) :
    subEq (encodeModalFormula φ) r₁ r₂ = true ↔
      φ.subformulaList[r₁]'hr₁ = φ.subformulaList[r₂]'hr₂ := by
  let ψ₁ := φ.subformulaList[r₁]'hr₁; let ψ₂ := φ.subformulaList[r₂]'hr₂
  rw [subEq, subSize_encodeModalFormula φ hr₁, subSize_encodeModalFormula φ hr₂]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  obtain ⟨hb₁, _, hs₁⟩ := subformulaList_slice φ hr₁
  obtain ⟨hb₂, _, hs₂⟩ := subformulaList_slice φ hr₂
  have hlen₁ : (((formulaTokens φ).drop r₁).take ψ₁.subformulaList.length).length =
      ψ₁.subformulaList.length := by rw [hs₁, length_formulaTokens]
  have hlen₂ : (((formulaTokens φ).drop r₂).take ψ₂.subformulaList.length).length =
      ψ₂.subformulaList.length := by rw [hs₂, length_formulaTokens]
  constructor
  · rintro ⟨hs_eq, htok⟩
    have hft : formulaTokens ψ₁ = formulaTokens ψ₂ := by
      rw [← hs₁, ← hs₂]
      refine List.ext_getElem (by rw [hlen₁, hlen₂]; exact hs_eq) fun d hd₁ hd₂ ↦ ?_
      have hdS : d < ψ₁.subformulaList.length := hlen₁ ▸ hd₁
      have hdS₂ : d < ψ₂.subformulaList.length := hs_eq ▸ hdS
      have hbd₁ : r₁ + d < (formulaTokens φ).length := by
        rw [length_formulaTokens]; dsimp only [ψ₁] at hdS; omega
      have hbd₂ : r₂ + d < (formulaTokens φ).length := by
        rw [length_formulaTokens]; dsimp only [ψ₂] at hdS₂; omega
      have h1 : (((formulaTokens φ).drop r₁).take ψ₁.subformulaList.length)[d]'hd₁ =
          (formulaTokens φ)[r₁ + d]'hbd₁ := by simp [List.getElem_take, List.getElem_drop]
      have h2 : (((formulaTokens φ).drop r₂).take ψ₂.subformulaList.length)[d]'hd₂ =
          (formulaTokens φ)[r₂ + d]'hbd₂ := by simp [List.getElem_take, List.getElem_drop]
      have hq := htok d hdS
      rw [formulaToken_encodeModalFormula, formulaToken_encodeModalFormula,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hbd₁, List.getElem?_eq_getElem hbd₂] at hq
      rw [h1, h2]; exact hq
    exact formulaTokens_injective hft
  · intro heq
    have hψeq : ψ₁ = ψ₂ := heq
    refine ⟨by change ψ₁.subformulaList.length = ψ₂.subformulaList.length; rw [hψeq], fun d hd ↦ ?_⟩
    have hd_lt : d < ψ₂.subformulaList.length := by
      change d < ψ₁.subformulaList.length at hd; rwa [← hψeq]
    have h1 := congrArg (fun l ↦ l[d]?) hs₁
    have h2 := congrArg (fun l ↦ l[d]?) hs₂
    change (((formulaTokens φ).drop r₁).take ψ₁.subformulaList.length)[d]? =
      (formulaTokens ψ₁)[d]? at h1
    change (((formulaTokens φ).drop r₂).take ψ₂.subformulaList.length)[d]? =
      (formulaTokens ψ₂)[d]? at h2
    rw [hψeq] at h1
    rw [List.getElem?_take_of_lt hd_lt, List.getElem?_drop] at h1 h2
    rw [formulaToken_encodeModalFormula, formulaToken_encodeModalFormula,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, h2]

/-- Characterization of `usesVarsLt k φ` via `formulaTokens φ`. -/
theorem usesVarsLt_iff_forall_formulaTokens (k : ℕ) (φ : ModalFormula ℕ) :
    usesVarsLt k φ ↔ ∀ t ∈ formulaTokens φ, t < 7 + k := by
  induction φ with
  | top | var _ => simp [formulaTokens]
  | bot => simp [formulaTokens]; omega
  | neg _ ih | box _ ih | dia _ ih => simp [formulaTokens, ih]; omega
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [formulaTokens, ih₁, ih₂, or_imp, forall_and]; omega

/-- Characterization of `usesVarsLt k φ` via `formulaToken (encodeModalFormula φ)`. -/
theorem usesVarsLt_iff_all_formulaToken (k : ℕ) (φ : ModalFormula ℕ) :
    usesVarsLt k φ ↔
      (List.range (formulaNumTokens (encodeModalFormula φ))).all
        (fun r ↦ decide (formulaToken (encodeModalFormula φ) r < 7 + k)) = true := by
  rw [usesVarsLt_iff_forall_formulaTokens, formulaNumTokens_encodeModalFormula,
    ← length_formulaTokens φ]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, formulaToken_encodeModalFormula]
  constructor
  · intro h r hr; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    exact h _ (List.getElem_mem hr)
  · intro h t ht; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ht
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] using h r hr

/-- Bit-string validity predicate `isValidFormulaBits`. -/
def isValidFormulaBits (bs : List Bool) : Bool :=
  let L := formulaNumTokens bs
  !(bs.isEmpty) && !(bs.reverse.headD false) && decide (1 ≤ L) &&
    ((List.range L).all fun j ↦
      decide (j = 0) || decide (minusCount bs 0 j < 1 + plusCount bs 0 j)) &&
    decide (1 + plusCount bs 0 L = minusCount bs 0 L)

private def splitUnaryAux (acc : ℕ) : List Bool → List ℕ
  | [] => []
  | true :: bs => splitUnaryAux (acc + 1) bs
  | false :: bs => acc :: splitUnaryAux 0 bs

private lemma reverse_headD_cons (b : Bool) {bs : List Bool} (hne : bs ≠ []) :
    (b :: bs).reverse.headD false = bs.reverse.headD false := by
  have hrev : bs.reverse ≠ [] := by simpa using hne
  rcases List.exists_cons_of_ne_nil hrev with ⟨x, xs, hxx⟩
  simp [List.reverse_cons, hxx]

private lemma flatMap_splitUnaryAux_of_last_false :
    ∀ (bs : List Bool) (acc : ℕ), bs ≠ [] → bs.reverse.headD false = false →
      (splitUnaryAux acc bs).flatMap encodeUnaryNat = List.replicate acc true ++ bs ∧
      splitUnaryAux acc bs ≠ [] := by
  intro bs; induction bs with
  | nil => intro _ hne _; exact absurd rfl hne
  | cons b bs ih =>
    intro acc _ hlast; cases bs with
    | nil =>
      have hb : b = false := by simpa using hlast
      subst hb; simp [splitUnaryAux, encodeUnaryNat_def]
    | cons b₂ bs₂ =>
      have hlast' : (b₂ :: bs₂).reverse.headD false = false := by
        rwa [← reverse_headD_cons b (by simp)]
      cases b
      · obtain ⟨hf, _⟩ := ih 0 (by simp) hlast'
        simp only [splitUnaryAux, List.flatMap_cons, encodeUnaryNat_def, hf]
        refine ⟨?_, by simp⟩; simp [List.append_assoc]
      · obtain ⟨hf, hne'⟩ := ih (acc + 1) (by simp) hlast'
        refine ⟨?_, by simpa [splitUnaryAux] using hne'⟩
        simp only [splitUnaryAux, hf, List.replicate_succ', List.append_assoc,
          List.singleton_append]

private lemma reverse_headD_append_right {a b : List Bool} (hb : b ≠ []) :
    (a ++ b).reverse.headD false = b.reverse.headD false := by
  have hrev : b.reverse ≠ [] := by simpa using hb
  rcases List.exists_cons_of_ne_nil hrev with ⟨x, xs, hxx⟩; simp [List.reverse_append, hxx]

/-- `isValidFormulaBits bs = true` holds iff `bs = encodeModalFormula φ` for some `φ`. -/
theorem isValidFormulaBits_eq_true_iff (bs : List Bool) :
    isValidFormulaBits bs = true ↔ ∃ φ : ModalFormula ℕ, bs = encodeModalFormula φ := by
  constructor
  · intro h
    simp only [isValidFormulaBits, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    rcases h with ⟨⟨⟨⟨hneB, hlast⟩, _⟩, hpre⟩, hend⟩
    have hne : bs ≠ [] := by cases bs <;> simp at hneB ⊢
    obtain ⟨hbs, hts_ne⟩ := flatMap_splitUnaryAux_of_last_false bs 0 hne
      (Bool.eq_false_iff.mpr (by simpa using hlast))
    rw [List.replicate_zero, List.nil_append] at hbs
    set ts := splitUnaryAux 0 bs
    have hlen : formulaNumTokens bs = ts.length := by
      rw [← hbs, formulaNumTokens_def, filterMap_false_flatMap_encodeUnaryNat,
        List.length_replicate]
    rw [hlen] at hpre hend
    have hpre' : ∀ k, 1 ≤ k → k < ts.length →
        tokMinus (ts.take k) < 1 + tokPlus (ts.take k) := fun k hk hlt ↦ by
      rcases hpre k hlt with rfl | hlt'; · omega
      · rw [← hbs, minusCount_flatMap ts (Nat.zero_le k) hlt.le,
          plusCount_flatMap ts (Nat.zero_le k) hlt.le, List.drop_zero, Nat.sub_zero] at hlt'
        exact hlt'
    have hend' : 1 + tokPlus ts = tokMinus ts := by
      rw [← hbs, plusCount_flatMap ts (Nat.zero_le ts.length) le_rfl,
        minusCount_flatMap ts (Nat.zero_le ts.length) le_rfl,
        List.drop_zero, Nat.sub_zero, List.take_length] at hend
      exact hend
    obtain ⟨φ, hφ⟩ := exists_formula_of_tokens_invariant ts.length ts rfl
      (List.length_pos_of_ne_nil hts_ne) hpre' hend'
    exact ⟨φ, by rw [encodeModalFormula_def, hφ, hbs]⟩
  · rintro ⟨φ, rfl⟩
    simp only [isValidFormulaBits, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, formulaNumTokens_encodeModalFormula]
    have hne : (encodeModalFormula φ).isEmpty = false := by
      cases he : encodeModalFormula φ with
      | nil =>
        have hle := le_length_encodeModalFormula φ
        have hpos := length_subformulaList_pos φ
        rw [he] at hle; simp only [List.length_nil] at hle; omega
      | cons _ _ => rfl
    have hlast : (encodeModalFormula φ).reverse.headD false = false := by
      have hent : ∀ ts : List ℕ, ts ≠ [] →
          ((ts.flatMap encodeUnaryNat).reverse.headD false) = false := fun ts hts ↦ by
        induction ts with
        | nil => exact absurd rfl hts
        | cons t ts ih =>
          cases ts with
          | nil => simp [encodeUnaryNat_def, List.reverse_append]
          | cons t' ts' =>
            have hne3 : (t' :: ts').flatMap encodeUnaryNat ≠ [] := by
              rw [List.flatMap_cons]
              exact List.append_ne_nil_of_left_ne_nil (encodeUnaryNat_ne_nil t') _
            rw [List.flatMap_cons, reverse_headD_append_right hne3]
            exact ih (by simp)
      exact hent (formulaTokens φ) (formulaTokens_ne_nil φ)
    refine ⟨⟨⟨⟨hne, hlast⟩, length_subformulaList_pos φ⟩, fun j hj ↦ ?_⟩, ?_⟩
    · by_cases hj0 : j = 0
      · exact Or.inl hj0
      · right
        have hlenj : j ≤ (formulaTokens φ).length := by rw [length_formulaTokens]; exact hj.le
        rw [encodeModalFormula_def, minusCount_flatMap (formulaTokens φ) (Nat.zero_le j) hlenj,
          plusCount_flatMap (formulaTokens φ) (Nat.zero_le j) hlenj, List.drop_zero, Nat.sub_zero]
        exact tokMinus_take_lt_of_lt φ j (by omega) (by rw [length_formulaTokens]; exact hj)
    · rw [encodeModalFormula_def,
        plusCount_flatMap (formulaTokens φ) (Nat.zero_le _) (by rw [length_formulaTokens]),
        minusCount_flatMap (formulaTokens φ) (Nat.zero_le _) (by rw [length_formulaTokens]),
        List.drop_zero, Nat.sub_zero, ← length_formulaTokens φ, List.take_length]
      exact tokPlus_formulaTokens φ

/-- Canonical total decoder from bit-strings to `ModalFormula ℕ`, defaulting to `.top`. -/
noncomputable def decodeModalFormulaOrTop (bs : List Bool) : ModalFormula ℕ := by
  classical exact if h : ∃ φ : ModalFormula ℕ, bs = encodeModalFormula φ
    then Classical.choose h else .top

/-- Definitional expansion of `decodeModalFormulaOrTop`. -/
lemma decodeModalFormulaOrTop_def (bs : List Bool) : decodeModalFormulaOrTop bs =
    @dite (ModalFormula ℕ) (∃ φ : ModalFormula ℕ, bs = encodeModalFormula φ)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ .top) := rfl

/-- Exact round-trip: `decodeModalFormulaOrTop (encodeModalFormula φ) = φ`. -/
@[simp, grind =] theorem decodeModalFormulaOrTop_encodeModalFormula (φ : ModalFormula ℕ) :
    decodeModalFormulaOrTop (encodeModalFormula φ) = φ := by
  classical
  have h : ∃ ψ : ModalFormula ℕ, encodeModalFormula φ = encodeModalFormula ψ := ⟨φ, rfl⟩
  rw [decodeModalFormulaOrTop_def, dite_eq_left h]
  exact (encodeModalFormula_injective (Classical.choose_spec h)).symm

/-- Re-encoding `decodeModalFormulaOrTop bs` gives `bs` when `isValidFormulaBits bs = true`. -/
theorem encodeModalFormula_decodeModalFormulaOrTop (bs : List Bool) :
    encodeModalFormula (decodeModalFormulaOrTop bs) =
      if isValidFormulaBits bs then bs else [false] := by
  classical
  by_cases hv : isValidFormulaBits bs = true
  · have h := (isValidFormulaBits_eq_true_iff bs).mp hv
    rw [decodeModalFormulaOrTop_def, dite_eq_left h, ite_eq_left hv]
    exact (Classical.choose_spec h).symm
  · have h : ¬ ∃ φ : ModalFormula ℕ, bs = encodeModalFormula φ :=
      fun hex ↦ hv ((isValidFormulaBits_eq_true_iff bs).mpr hex)
    rw [decodeModalFormulaOrTop_def, dite_eq_right h, ite_eq_right hv]; rfl

/-! ### Section 2: Polynomial-Time Combinators, Fragment Checks, and Substitutions -/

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
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end PolyHelpers

/-- Viewing `encodeModalFormula φ` as a `List Bool` is computable in polynomial time. -/
theorem modalFormula_encode_id :
    ComputableInPolyTime encodeModalFormula (id : List Bool → List Bool) encodeModalFormula :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- `formulaNumTokens` is computable in polynomial time on bit-strings. -/
theorem computableInPolyTime_formulaNumTokens :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit formulaNumTokens :=
  (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode fun bs ↦ by
    rw [unaryUnit_def, formulaNumTokens_def]
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih, List.replicate_succ]

/-- `formulaToken` (`nthUnaryToken`) is computable in polynomial time on `(bs, r)`. -/
theorem computableInPolyTime_formulaToken :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ formulaToken p.1 p.2) := computableInPolyTime_nthUnaryToken

private lemma computableInPolyTime_isBinaryTok {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isBinaryTok (f x)) :=
  (peq hf (pconst 5)).or (peq hf (pconst 6))

private lemma computableInPolyTime_isLeafTok {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isLeafTok (f x)) :=
  ((peq hf (pconst 0)).or (peq hf (pconst 1))).or (ple (pconst 7) hf)

private lemma computableInPolyTime_plusCount :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ plusCount q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hP : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun z ↦ decide (z.1.1.2 ≤ z.2) && isBinaryTok (formulaToken z.1.1.1 z.2)) :=
    (ple ((pfst.comp pfst).comp psnd) psnd).and (computableInPolyTime_isBinaryTok
      ((((pfst.comp pfst).comp pfst).prodMk psnd).comp computableInPolyTime_formulaToken))
  exact psnd.count_lt hP

private lemma computableInPolyTime_minusCount :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ minusCount q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hP : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun z ↦ decide (z.1.1.2 ≤ z.2) && isLeafTok (formulaToken z.1.1.1 z.2)) :=
    (ple ((pfst.comp pfst).comp psnd) psnd).and (computableInPolyTime_isLeafTok
      ((((pfst.comp pfst).comp pfst).prodMk psnd).comp computableInPolyTime_formulaToken))
  exact psnd.count_lt hP

/-- `subSize bs r` is computable in polynomial time. -/
theorem computableInPolyTime_subSize :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ subSize p.1 p.2) := by
  let enc0 := encodeProdList (id : List Bool → List Bool) unaryUnit
  let enc1 := encodeProdList enc0 unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hL0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ formulaNumTokens p.1) :=
    pfst.comp computableInPolyTime_formulaNumTokens
  have hj2 : ComputableInPolyTime enc2 unaryUnit (fun z ↦ z.1.1.2 + 1 + z.2) :=
    padd (padd ((pfst.comp pfst).comp psnd) (pconst 1)) psnd
  have hmin2 := ((((pfst.comp pfst).comp pfst).prodMk
    ((pfst.comp pfst).comp psnd)).prodMk hj2).comp computableInPolyTime_minusCount
  have hpls2 := ((((pfst.comp pfst).comp pfst).prodMk
    ((pfst.comp pfst).comp psnd)).prodMk hj2).comp computableInPolyTime_plusCount
  have hall1 : ComputableInPolyTime enc1 encodeBool
      (fun q ↦ (List.range (q.2 + 1)).all fun k ↦
        decide (minusCount q.1.1 q.1.2 (q.1.2 + 1 + k) <
          1 + plusCount q.1.1 q.1.2 (q.1.2 + 1 + k))) :=
    (padd psnd (pconst 1)).forall_lt (plt hmin2 (padd (pconst 1) hpls2))
  have hlt1 := plt (padd (padd (pfst.comp psnd) (pconst 1)) psnd) (pfst.comp hL0)
  exact padd (pconst 1) (hL0.count_lt (hlt1.and hall1))

/-- `subEq bs r₁ r₂` is computable in polynomial time. -/
theorem computableInPolyTime_subEq :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      encodeBool (fun q ↦ subEq q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList (id : List Bool → List Bool) unaryUnit
  let enc := encodeProdList enc0 unaryUnit
  have hbs : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun z ↦ z.1.1.1) := (pfst (ea := enc) (eb := unaryUnit)).comp (pfst.comp pfst)
  have hs1 : ComputableInPolyTime enc unaryUnit (fun q ↦ subSize q.1.1 q.1.2) :=
    pfst.comp computableInPolyTime_subSize
  have hs2 : ComputableInPolyTime enc unaryUnit (fun q ↦ subSize q.1.1 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_subSize
  have htok1 := (hbs.prodMk (padd ((pfst.comp pfst).comp psnd) psnd)).comp
    computableInPolyTime_formulaToken
  have htok2 := (hbs.prodMk (padd (pfst.comp psnd) psnd)).comp
    computableInPolyTime_formulaToken
  exact ((peq hs1 hs2).and (hs1.forall_lt (peq htok1 htok2))).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- `isValidFormulaBits` is computable in polynomial time. -/
theorem computableInPolyTime_isValidFormulaBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isValidFormulaBits := by
  let eid := (id : List Bool → List Bool)
  have hne : ComputableInPolyTime eid encodeBool (fun bs ↦ !bs.isEmpty) :=
    (peq (computableInPolyTime_length eid) (pconst 0)).not.of_eq fun bs ↦ by cases bs <;> rfl
  have hlast : ComputableInPolyTime eid encodeBool (fun bs ↦ !(bs.reverse.headD false)) :=
    (computableInPolyTime_list_reverse.comp computableInPolyTime_list_headD).not
  have hL := computableInPolyTime_formulaNumTokens
  have hminJ := ((pfst.prodMk (pconst 0)).prodMk psnd).comp computableInPolyTime_minusCount
  have hplsJ := ((pfst.prodMk (pconst 0)).prodMk psnd).comp computableInPolyTime_plusCount
  have hpre := hL.forall_lt ((peq psnd (pconst 0)).or (plt hminJ (padd (pconst 1) hplsJ)))
  have hminL := (((computableInPolyTime_id eid).prodMk (pconst 0)).prodMk hL).comp
    computableInPolyTime_minusCount
  have hplsL := (((computableInPolyTime_id eid).prodMk (pconst 0)).prodMk hL).comp
    computableInPolyTime_plusCount
  exact (((hne.and hlast).and (ple (pconst 1) hL)).and hpre).and (peq (padd (pconst 1) hplsL) hminL)

/-- Checking `usesVarsLt k φ` is computable in polynomial time under `encodeModalFormula`. -/
theorem computableInPolyTime_usesVarsLt (k : ℕ) :
    ComputableInPolyTime encodeModalFormula encodeBool (fun φ ↦ decide (usesVarsLt k φ)) := by
  have hbits := computableInPolyTime_formulaNumTokens.forall_lt
    (plt computableInPolyTime_formulaToken (pconst (7 + k)))
  exact (modalFormula_encode_id.comp hbits).of_eq fun φ ↦
    (Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq]; exact usesVarsLt_iff_all_formulaToken k φ)).symm

/-- Checking `decideIsVarFree φ` is computable in polynomial time under `encodeModalFormula`. -/
theorem computableInPolyTime_isVarFree :
    ComputableInPolyTime encodeModalFormula encodeBool decideIsVarFree :=
  computableInPolyTime_usesVarsLt 0

/-- `{φ : ModalFormula ℕ | usesVarsLt k φ}` belongs to `InP encodeModalFormula`. -/
theorem inP_usesVarsLt (k : ℕ) : InP encodeModalFormula {φ : ModalFormula ℕ | usesVarsLt k φ} :=
  inP_iff.mpr ⟨fun φ ↦ decide (usesVarsLt k φ), fun φ ↦ by simp, computableInPolyTime_usesVarsLt k⟩

/-- `{φ : ModalFormula ℕ | φ.IsVarFree}` belongs to `InP encodeModalFormula`. -/
theorem inP_isVarFree : InP encodeModalFormula {φ : ModalFormula ℕ | φ.IsVarFree} :=
  inP_iff.mpr ⟨decideIsVarFree, fun φ ↦ by simp, computableInPolyTime_isVarFree⟩

/-- Formula negation `ModalFormula.neg` is computable in polynomial time. -/
theorem computableInPolyTime_neg :
    ComputableInPolyTime encodeModalFormula encodeModalFormula ModalFormula.neg :=
  (papp (pconst (encodeUnaryNat 2)) modalFormula_encode_id).of_encode_eq fun _ ↦ rfl

private lemma formulaTokens_subst (σ : ℕ → ModalFormula ℕ) (φ : ModalFormula ℕ) :
    formulaTokens (φ.subst σ) =
      (formulaTokens φ).flatMap fun t ↦ if t < 7 then [t] else formulaTokens (σ (t - 7)) := by
  induction φ with
  | top | bot | var _ => simp [formulaTokens]
  | neg _ ih | box _ ih | dia _ ih => simp [formulaTokens, ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [formulaTokens, ih₁, ih₂]

private lemma encodeModalFormula_subst (σ : ℕ → ModalFormula ℕ) (φ : ModalFormula ℕ) :
    encodeModalFormula (φ.subst σ) =
      (List.range (formulaNumTokens (encodeModalFormula φ))).flatMap fun r ↦
        let t := formulaToken (encodeModalFormula φ) r
        if decide (t < 7) then encodeUnaryNat t else encodeModalFormula (σ (t - 7)) := by
  rw [encodeModalFormula_def, formulaTokens_subst, List.flatMap_assoc,
    formulaNumTokens_encodeModalFormula, ← length_formulaTokens φ]
  have hL : formulaTokens φ =
      (List.range (formulaTokens φ).length).map fun r ↦ formulaToken (encodeModalFormula φ) r :=
    List.ext_getElem (by simp) fun r hr _ ↦ by
      simp [formulaToken_encodeModalFormula, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hr]
  conv_lhs => rw [hL]
  rw [List.flatMap_map]
  refine List.flatMap_congr fun r _ ↦ ?_
  dsimp only; rw [formulaToken_encodeModalFormula]; simp only [List.getD_eq_getElem?_getD]
  by_cases ht : (formulaTokens φ)[r]?.getD 0 < 7 <;> simp [ht, encodeModalFormula_def]

private theorem computableInPolyTime_subst_of_polyTime (σ : ℕ → ModalFormula ℕ)
    (hσ : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun k ↦ encodeModalFormula (σ k))) :
    ComputableInPolyTime encodeModalFormula encodeModalFormula (fun φ ↦ φ.subst σ) := by
  have hbound : ComputableInPolyTime encodeModalFormula unaryUnit
      (fun φ ↦ formulaNumTokens (encodeModalFormula φ)) :=
    modalFormula_encode_id.comp computableInPolyTime_formulaNumTokens
  have htok : ComputableInPolyTime (encodeProdList encodeModalFormula unaryUnit) unaryUnit
      (fun p ↦ formulaToken (encodeModalFormula p.1) p.2) :=
    ((pfst.comp modalFormula_encode_id).prodMk psnd).comp computableInPolyTime_formulaToken
  have hf := ComputableInPolyTime.ite (plt htok (pconst 7))
    (htok.comp computableInPolyTime_encodeUnaryNat) ((psub htok (pconst 7)).comp hσ)
  exact (hbound.build_flatMap_bool hf).of_encode_eq fun φ ↦ encodeModalFormula_subst σ φ

private lemma computableInPolyTime_iterPrefix (pref base : List Bool) (f : ℕ → List Bool)
    (hf0 : f 0 = base) (hfsucc : ∀ n, f (n + 1) = pref ++ f n) :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) f := by
  have heq : ∀ n, f n = ((List.range n).flatMap fun _ ↦ pref) ++ base := fun n ↦ by
    induction n with
    | zero => simpa using hf0
    | succ n ih =>
      rw [hfsucc, ih, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [List.append_assoc]
  exact (papp ((computableInPolyTime_id unaryUnit).build_flatMap_bool (pconst pref))
    (pconst base)).of_eq fun n ↦ (heq n).symm

/-- `φ ↦ φ.subst subst1` is computable in polynomial time under `encodeModalFormula`. -/
theorem computableInPolyTime_subst1 :
    ComputableInPolyTime encodeModalFormula encodeModalFormula (fun φ ↦ φ.subst subst1) := by
  have hd1 := computableInPolyTime_iterPrefix
    (encodeUnaryNat 5 ++ encodeUnaryNat 8 ++ encodeUnaryNat 4 ++
      encodeUnaryNat 5 ++ encodeUnaryNat 2 ++ encodeUnaryNat 8 ++ encodeUnaryNat 4)
    (encodeModalFormula (delta1 0)) (fun n ↦ encodeModalFormula (delta1 n)) rfl fun n ↦ by
      simp [encodeModalFormula_def, delta1_succ, formulaTokens, List.append_assoc]
  let p0 := encodeUnaryNat 4 ++ encodeUnaryNat 5 ++ encodeUnaryNat 7 ++ encodeUnaryNat 5
  have hs1 : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun k ↦ encodeModalFormula (subst1 k)) := by
    refine (papp (papp (pconst p0) hd1)
      (papp (pconst (encodeUnaryNat 2)) (computableInPolyTime_succ_unary.comp hd1))).of_eq
      fun k ↦ ?_
    simp [p0, encodeModalFormula_def, subst1_apply, beta1_def, alpha1_def, formulaTokens,
      List.append_assoc]
  exact computableInPolyTime_subst_of_polyTime subst1 hs1

/-- `φ ↦ φ.subst subst2` is computable in polynomial time under `encodeModalFormula`. -/
theorem computableInPolyTime_subst2 :
    ComputableInPolyTime encodeModalFormula encodeModalFormula (fun φ ↦ φ.subst subst2) := by
  have hd2 := computableInPolyTime_iterPrefix (encodeUnaryNat 4) (encodeModalFormula (delta2 0))
    (fun n ↦ encodeModalFormula (delta2 n)) rfl fun n ↦ by
      simp [encodeModalFormula_def, delta2_succ, formulaTokens]
  let p0 := encodeUnaryNat 4 ++ encodeUnaryNat 5 ++ encodeUnaryNat 7 ++ encodeUnaryNat 5
  have hs2 : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun k ↦ encodeModalFormula (subst2 k)) := by
    refine (papp (papp (pconst p0) hd2)
      (papp (pconst (encodeUnaryNat 2)) (computableInPolyTime_succ_unary.comp hd2))).of_eq
      fun k ↦ ?_
    simp [p0, encodeModalFormula_def, subst2_apply, beta2_def, alpha2_def, formulaTokens,
      List.append_assoc]
  exact computableInPolyTime_subst_of_polyTime subst2 hs2

/-- `φ ↦ φ.subst subst3` is computable in polynomial time under `encodeModalFormula`. -/
theorem computableInPolyTime_subst3 :
    ComputableInPolyTime encodeModalFormula encodeModalFormula (fun φ ↦ φ.subst subst3) := by
  have hd2 := computableInPolyTime_iterPrefix (encodeUnaryNat 4) (encodeModalFormula (delta2 0))
    (fun n ↦ encodeModalFormula (delta2 n)) rfl fun n ↦ by
      simp [encodeModalFormula_def, delta2_succ, formulaTokens]
  let p0 := encodeUnaryNat 4 ++ encodeUnaryNat 5 ++
    encodeModalFormula ((boxPlus (ModalFormula.top : ModalFormula ℕ).dia).dia) ++ encodeUnaryNat 5
  have h1 := computableInPolyTime_succ_unary.comp hd2
  have h2 := (computableInPolyTime_succ_unary.comp computableInPolyTime_succ_unary).comp hd2
  have hs3 : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun k ↦ encodeModalFormula (subst3 k)) := by
    refine (papp (papp (pconst p0) h1) (papp (pconst (encodeUnaryNat 2)) h2)).of_eq fun k ↦ ?_
    simp [p0, encodeModalFormula_def, subst3_def, beta3_def, alpha3_def, formulaTokens,
      List.append_assoc]
  exact computableInPolyTime_subst_of_polyTime subst3 hs3

/-- `φ ↦ φ.subst substGrz1` is computable in polynomial time under `encodeModalFormula`. -/
theorem computableInPolyTime_substGrz1 :
    ComputableInPolyTime encodeModalFormula encodeModalFormula (fun φ ↦ φ.subst substGrz1) := by
  let stepPref := encodeUnaryNat 5 ++ encodeModalFormula (inCGrz1.and (ModalFormula.var 0)) ++
    encodeUnaryNat 4 ++ encodeUnaryNat 5 ++
    encodeModalFormula (inCGrz1.and (ModalFormula.var 0).neg) ++ encodeUnaryNat 4
  have hdg := computableInPolyTime_iterPrefix stepPref (encodeModalFormula (deltaGrz1 0))
    (fun n ↦ encodeModalFormula (deltaGrz1 n)) rfl fun n ↦ by
      simp [stepPref, encodeModalFormula_def, deltaGrz1_succ, formulaTokens, List.append_assoc]
  let p0 := encodeUnaryNat 4 ++ encodeUnaryNat 5 ++
    encodeModalFormula etaGrz1.dia ++ encodeUnaryNat 5 ++ encodeUnaryNat 4
  let mid := encodeUnaryNat 2 ++ encodeUnaryNat 4
  have h1 := computableInPolyTime_succ_unary.comp hdg
  have h2 := (computableInPolyTime_succ_unary.comp computableInPolyTime_succ_unary).comp hdg
  have hsG : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun k ↦ encodeModalFormula (substGrz1 k)) := by
    refine (papp (papp (pconst p0) h1) (papp (pconst mid) h2)).of_eq fun k ↦ ?_
    simp [p0, mid, encodeModalFormula_def, substGrz1_def, betaGrz1_def, alphaGrz1_def,
      formulaTokens, List.append_assoc]
  exact computableInPolyTime_subst_of_polyTime substGrz1 hsG

/-! ### Section 3: 3-SAT Reduction to Classical Propositional Logic and Fragment Retractions -/

/-- Translates a `ThreeSATLiteral n` into a propositional `ModalFormula ℕ`. -/
def threeSATLitToFormula {n : ℕ} (l : ThreeSATLiteral n) : ModalFormula ℕ :=
  if l.2 then ModalFormula.var l.1.1 else (ModalFormula.var l.1.1).neg

/-- Translates a `ThreeSATClause n` into a 3-disjunct propositional `ModalFormula ℕ`. -/
def threeSATClauseToFormula {n : ℕ} (c : ThreeSATClause n) : ModalFormula ℕ :=
  (threeSATLitToFormula c.1).or
    ((threeSATLitToFormula c.2.1).or (threeSATLitToFormula c.2.2))

/-- Translates `Φ : ThreeSATInstance` into its propositional CNF `ModalFormula ℕ`. -/
def threeSATToFormula (Φ : ThreeSATInstance) : ModalFormula ℕ :=
  ModalFormula.conjList (Φ.clauses.map threeSATClauseToFormula)

/-- `threeSATToFormula Φ` is purely propositional for every `Φ : ThreeSATInstance`. -/
theorem isPropositional_threeSATToFormula (Φ : ThreeSATInstance) :
    IsPropositional (threeSATToFormula Φ) := by
  have hlit : ∀ {n : ℕ} (l : ThreeSATLiteral n), IsPropositional (threeSATLitToFormula l) :=
    fun l ↦ by by_cases hl : l.2 <;> simp [threeSATLitToFormula, hl]
  have hconj : ∀ ls : List (ModalFormula ℕ), (∀ χ ∈ ls, IsPropositional χ) →
      IsPropositional (ModalFormula.conjList ls) := fun ls hls ↦ by
    induction ls with
    | nil => simp
    | cons a as ih => exact ⟨hls a List.mem_cons_self, ih fun χ hχ ↦ hls χ (by simp [hχ])⟩
  exact hconj _ fun χ hχ ↦ by
    rcases List.mem_map.mp hχ with ⟨c, _, rfl⟩
    simp [threeSATClauseToFormula, hlit]

private lemma propEval_threeSATLitToFormula {n : ℕ} (l : ThreeSATLiteral n)
    (v : ℕ → Bool) (b : ModalFormula ℕ → Bool) :
    (threeSATLitToFormula l).propEval v b = true ↔ v l.1.1 = l.2 := by
  by_cases hl : l.2 <;> simp [threeSATLitToFormula, hl]

private lemma propEval_threeSATClauseToFormula {n : ℕ} (c : ThreeSATClause n)
    (v : ℕ → Bool) (b : ModalFormula ℕ → Bool) :
    (threeSATClauseToFormula c).propEval v b = true ↔
      v c.1.1.1 = c.1.2 ∨ v c.2.1.1.1 = c.2.1.2 ∨ v c.2.2.1.1 = c.2.2.2 := by
  simp [threeSATClauseToFormula, propEval_threeSATLitToFormula]

/-- Satisfaction equivalence: `threeSATToFormula Φ` is `logicCl`-satisfiable iff
`Φ ∈ threeSATLanguage`. -/
theorem threeSATToFormula_isSatisfiableIn_logicCl_iff (Φ : ThreeSATInstance) :
    IsSatisfiableIn logicCl (threeSATToFormula Φ) ↔ Φ ∈ threeSATLanguage := by
  rw [isSatisfiableIn_iff, mem_logicCl_iff,
    not_isTautology_iff_exists_propEval_false
      ((isPropositional_neg _).mpr (isPropositional_threeSATToFormula Φ))]
  simp only [ModalFormula.propEval_neg, Bool.not_eq_false', threeSATToFormula,
    ModalFormula.propEval_conjList, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, propEval_threeSATClauseToFormula, mem_threeSATLanguage_iff,
    ThreeSATInstance.isSatisfiable_iff, ThreeSATClause.satisfies_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨fun i ↦ v i.1, fun c hc ↦ hv c hc⟩, fun ⟨τ, hτ⟩ ↦
    ⟨fun k ↦ if hk : k < Φ.numVars then τ ⟨k, hk⟩ else false, fun c hc ↦ by
      simpa [c.1.1.2, c.2.1.1.2, c.2.2.1.2] using hτ c hc⟩⟩

/-- Dual non-tautology equivalence: `(threeSATToFormula Φ).neg ∈ logicCl` iff
`Φ ∉ threeSATLanguage`. -/
theorem threeSATToFormula_neg_mem_logicCl_iff (Φ : ThreeSATInstance) :
    (threeSATToFormula Φ).neg ∈ logicCl ↔ Φ ∉ threeSATLanguage := by
  rw [← threeSATToFormula_isSatisfiableIn_logicCl_iff Φ, isSatisfiableIn_iff, not_not]

private lemma formulaTokens_conjList (ls : List (ModalFormula ℕ)) :
    formulaTokens (ModalFormula.conjList ls) =
      (ls.flatMap fun χ ↦ 5 :: formulaTokens χ) ++ [0] := by
  induction ls with
  | nil => rfl
  | cons χ tl ih => simp [ModalFormula.conjList_cons, formulaTokens, ih, List.append_assoc]

private lemma encodeModalFormula_threeSATLitToFormula {n : ℕ} (l : ThreeSATLiteral n) :
    encodeModalFormula (threeSATLitToFormula l) =
      if l.2 then encodeUnaryNat (7 + l.1.1)
      else encodeUnaryNat 2 ++ encodeUnaryNat (7 + l.1.1) := by
  by_cases hl : l.2 <;> simp [threeSATLitToFormula, encodeModalFormula, formulaTokens, hl]

private lemma computableInPolyTime_threeSATLit {fVar : ThreeSATInstance × ℕ → ℕ}
    {fPol : ThreeSATInstance × ℕ → Bool}
    (hv : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit fVar)
    (hp : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool fPol) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ if fPol p then encodeUnaryNat (7 + fVar p)
        else encodeUnaryNat 2 ++ encodeUnaryNat (7 + fVar p)) := by
  have hvar := (padd (pconst 7) hv).comp computableInPolyTime_encodeUnaryNat
  exact ComputableInPolyTime.ite hp hvar (papp (pconst (encodeUnaryNat 2)) hvar)

private lemma list_flatMap_eq_range {α β : Type*} (l : List α) (f : α → List β)
    (g : ℕ → List β) (h : ∀ j (hj : j < l.length), f (l[j]'hj) = g j) :
    l.flatMap f = (List.range l.length).flatMap g := by
  induction l generalizing g with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    congr 1
    · exact h 0 (Nat.zero_lt_succ _)
    · exact ih (fun j ↦ g (j + 1)) fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj)

/-- `threeSATToFormula` is computable in polynomial time from `encodeThreeSAT` to
`encodeModalFormula`. -/
theorem computableInPolyTime_threeSATToFormula :
    ComputableInPolyTime encodeThreeSAT encodeModalFormula threeSATToFormula := by
  have hl1 := computableInPolyTime_threeSATLit computableInPolyTime_clauseLit1Var
    computableInPolyTime_clauseLit1Pol
  have hl2 := computableInPolyTime_threeSATLit computableInPolyTime_clauseLit2Var
    computableInPolyTime_clauseLit2Pol
  have hl3 := computableInPolyTime_threeSATLit computableInPolyTime_clauseLit3Var
    computableInPolyTime_clauseLit3Pol
  have hcl := papp (pconst (encodeUnaryNat 5 ++ encodeUnaryNat 6))
    (papp hl1 (papp (pconst (encodeUnaryNat 6)) (papp hl2 hl3)))
  refine (papp (computableInPolyTime_numClauses_threeSAT.build_flatMap_bool hcl)
    (pconst (encodeUnaryNat 0))).of_encode_eq fun Φ ↦ ?_
  rw [encodeModalFormula_def, threeSATToFormula, formulaTokens_conjList,
    List.flatMap_append, List.flatMap_assoc]
  dsimp only [Function.comp_apply]; congr 1; rw [List.flatMap_map]
  refine list_flatMap_eq_range Φ.clauses _ _ fun j hj ↦ ?_
  simp only [List.flatMap_cons, threeSATClauseToFormula, formulaTokens,
    List.flatMap_append, List.append_assoc, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj,
    clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj]
  have h1 := encodeModalFormula_threeSATLitToFormula (Φ.clauses[j]'hj).1
  have h2 := encodeModalFormula_threeSATLitToFormula (Φ.clauses[j]'hj).2.1
  have h3 := encodeModalFormula_threeSATLitToFormula (Φ.clauses[j]'hj).2.2
  rw [encodeModalFormula_def] at h1 h2 h3
  rw [h1, h2, h3]

/-- Satisfiability language `modalSatSet L := {φ | IsSatisfiableIn L φ}` of a modal logic `L`. -/
def modalSatSet (L : Set (ModalFormula ℕ)) : Set (ModalFormula ℕ) :=
  {φ : ModalFormula ℕ | IsSatisfiableIn L φ}

/-- Definitional expansion of `modalSatSet`. -/
lemma modalSatSet_def (L : Set (ModalFormula ℕ)) :
    modalSatSet L = {φ : ModalFormula ℕ | IsSatisfiableIn L φ} := rfl
/-- Membership characterization for `modalSatSet`. -/
@[simp, grind =] theorem mem_modalSatSet_iff {L : Set (ModalFormula ℕ)} {φ : ModalFormula ℕ} :
    φ ∈ modalSatSet L ↔ IsSatisfiableIn L φ := Iff.rfl

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `modalSatSet logicCl`. -/
theorem polyTimeManyOneReducible_threeSAT_logicClSat :
    PolyTimeManyOneReducible encodeThreeSAT encodeModalFormula
      threeSATLanguage (modalSatSet logicCl) :=
  polyTimeManyOneReducible_iff.mpr ⟨threeSATToFormula, computableInPolyTime_threeSATToFormula,
    fun Φ ↦ (threeSATToFormula_isSatisfiableIn_logicCl_iff Φ).symm⟩

/-- The `k`-variable fragment subtype `{φ : ModalFormula ℕ // usesVarsLt k φ}`. -/
abbrev FragFormula (k : ℕ) : Type := {φ : ModalFormula ℕ // usesVarsLt k φ}
/-- The variable-free fragment subtype `{φ : ModalFormula ℕ // φ.IsVarFree}`. -/
abbrev VarFreeFormula : Type := {φ : ModalFormula ℕ // φ.IsVarFree}
/-- Canonical bit-string encoding of `FragFormula k`. -/
def encodeFragFormula (k : ℕ) : FragFormula k → List Bool := encodeModalFormula ∘ Subtype.val
lemma encodeFragFormula_def (k : ℕ) (φ : FragFormula k) :
    encodeFragFormula k φ = encodeModalFormula φ.1 := rfl
/-- Canonical bit-string encoding of `VarFreeFormula`. -/
def encodeVarFreeFormula : VarFreeFormula → List Bool := encodeModalFormula ∘ Subtype.val
lemma encodeVarFreeFormula_def (φ : VarFreeFormula) :
    encodeVarFreeFormula φ = encodeModalFormula φ.1 := rfl
/-- Satisfiability problem on `FragFormula k`. -/
def fragSatSet (L : Set (ModalFormula ℕ)) (k : ℕ) : Set (FragFormula k) :=
  {φ : FragFormula k | IsSatisfiableIn L φ.1}
lemma fragSatSet_def (L : Set (ModalFormula ℕ)) (k : ℕ) :
    fragSatSet L k = {φ : FragFormula k | IsSatisfiableIn L φ.1} := rfl
/-- Validity problem on `FragFormula k`. -/
def fragLogicSet (L : Set (ModalFormula ℕ)) (k : ℕ) : Set (FragFormula k) :=
  {φ : FragFormula k | φ.1 ∈ L}
lemma fragLogicSet_def (L : Set (ModalFormula ℕ)) (k : ℕ) :
    fragLogicSet L k = {φ : FragFormula k | φ.1 ∈ L} := rfl
/-- Satisfiability problem on `VarFreeFormula`. -/
def varFreeSatSet (L : Set (ModalFormula ℕ)) : Set VarFreeFormula :=
  {φ : VarFreeFormula | IsSatisfiableIn L φ.1}
lemma varFreeSatSet_def (L : Set (ModalFormula ℕ)) :
    varFreeSatSet L = {φ : VarFreeFormula | IsSatisfiableIn L φ.1} := rfl
/-- Validity problem on `VarFreeFormula`. -/
def varFreeLogicSet (L : Set (ModalFormula ℕ)) : Set VarFreeFormula :=
  {φ : VarFreeFormula | φ.1 ∈ L}
lemma varFreeLogicSet_def (L : Set (ModalFormula ℕ)) :
    varFreeLogicSet L = {φ : VarFreeFormula | φ.1 ∈ L} := rfl

/-- Canonical embedding of `ModalFormula ℕ` into `ThreeSATInstance`. -/
def embedModalToThreeSAT (φ : ModalFormula ℕ) : ThreeSATInstance :=
  embedBoolListToThreeSAT (encodeModalFormula φ)
/-- Canonical retraction from `ThreeSATInstance` back to `ModalFormula ℕ`. -/
noncomputable def retractThreeSATToModal (Φ : ThreeSATInstance) : ModalFormula ℕ :=
  decodeModalFormulaOrTop (retractThreeSATToBoolList Φ)
/-- Exact left-inverse identity: `retractThreeSATToModal (embedModalToThreeSAT φ) = φ`. -/
@[simp, grind =] theorem retractThreeSATToModal_embedModalToThreeSAT (φ : ModalFormula ℕ) :
    retractThreeSATToModal (embedModalToThreeSAT φ) = φ := by
  simp [retractThreeSATToModal, embedModalToThreeSAT]
/-- `embedModalToThreeSAT` is computable in polynomial time. -/
theorem computableInPolyTime_embedModalToThreeSAT :
    ComputableInPolyTime encodeModalFormula encodeThreeSAT embedModalToThreeSAT :=
  modalFormula_encode_id.comp computableInPolyTime_embedBoolListToThreeSAT
/-- `retractThreeSATToModal` is computable in polynomial time. -/
theorem computableInPolyTime_retractThreeSATToModal :
    ComputableInPolyTime encodeThreeSAT encodeModalFormula retractThreeSATToModal := by
  have hret := computableInPolyTime_retractThreeSATToBoolList
  refine (ComputableInPolyTime.ite (hret.comp computableInPolyTime_isValidFormulaBits)
    hret (pconst [false])).of_encode_eq fun Φ ↦ ?_
  exact encodeModalFormula_decodeModalFormulaOrTop (retractThreeSATToBoolList Φ)
/-- Retraction from `ModalFormula ℕ` onto `FragFormula k`, defaulting to `.top`. -/
def retractModalToFrag (k : ℕ) (φ : ModalFormula ℕ) : FragFormula k :=
  if h : usesVarsLt k φ then ⟨φ, h⟩ else ⟨.top, usesVarsLt_top k⟩
/-- On any `y : FragFormula k`, `retractModalToFrag k y.1 = y`. -/
@[simp, grind =] theorem retractModalToFrag_val {k : ℕ} (y : FragFormula k) :
    retractModalToFrag k y.1 = y := by simp [retractModalToFrag, y.2]
/-- `retractModalToFrag k` is computable in polynomial time. -/
theorem computableInPolyTime_retractModalToFrag (k : ℕ) :
    ComputableInPolyTime encodeModalFormula (encodeFragFormula k) (retractModalToFrag k) := by
  refine (ComputableInPolyTime.ite (computableInPolyTime_usesVarsLt k)
    modalFormula_encode_id (pconst (encodeModalFormula .top))).of_encode_eq fun φ ↦ ?_
  by_cases h : usesVarsLt k φ <;> simp [encodeFragFormula, retractModalToFrag, h]
/-- Canonical embedding of `FragFormula k` into `ThreeSATInstance`. -/
def embedFragToThreeSAT (k : ℕ) (φ : FragFormula k) : ThreeSATInstance :=
  embedModalToThreeSAT φ.1
/-- Canonical retraction of `ThreeSATInstance` onto `FragFormula k`. -/
noncomputable def retractThreeSATToFrag (k : ℕ) (Φ : ThreeSATInstance) : FragFormula k :=
  retractModalToFrag k (retractThreeSATToModal Φ)
/-- Exact left-inverse identity: `retractThreeSATToFrag k (embedFragToThreeSAT k φ) = φ`. -/
@[simp, grind =] theorem retractThreeSATToFrag_embedFragToThreeSAT (k : ℕ) (φ : FragFormula k) :
    retractThreeSATToFrag k (embedFragToThreeSAT k φ) = φ := by
  simp [retractThreeSATToFrag, embedFragToThreeSAT]
/-- `embedFragToThreeSAT k` is computable in polynomial time. -/
theorem computableInPolyTime_embedFragToThreeSAT (k : ℕ) :
    ComputableInPolyTime (encodeFragFormula k) encodeThreeSAT (embedFragToThreeSAT k) :=
  ((computableInPolyTime_id (id : List Bool → List Bool)).reencode
    (eb := encodeModalFormula) (f := Subtype.val) fun _ ↦ rfl).comp
    computableInPolyTime_embedModalToThreeSAT
/-- `retractThreeSATToFrag k` is computable in polynomial time. -/
theorem computableInPolyTime_retractThreeSATToFrag (k : ℕ) :
    ComputableInPolyTime encodeThreeSAT (encodeFragFormula k) (retractThreeSATToFrag k) :=
  computableInPolyTime_retractThreeSATToModal.comp (computableInPolyTime_retractModalToFrag k)
/-- Retraction from `ModalFormula ℕ` onto `VarFreeFormula`, defaulting to `.top`. -/
def retractModalToVarFree (φ : ModalFormula ℕ) : VarFreeFormula :=
  if h : decideIsVarFree φ then ⟨φ, (decideIsVarFree_eq_true_iff φ).mp h⟩
  else ⟨.top, ModalFormula.isVarFree_top⟩
/-- On any `y : VarFreeFormula`, `retractModalToVarFree y.1 = y`. -/
@[simp, grind =] theorem retractModalToVarFree_val (y : VarFreeFormula) :
    retractModalToVarFree y.1 = y := by
  have hy : decideIsVarFree y.1 = true := (decideIsVarFree_eq_true_iff y.1).mpr y.2
  simp [retractModalToVarFree, hy]
/-- `retractModalToVarFree` is computable in polynomial time. -/
theorem computableInPolyTime_retractModalToVarFree :
    ComputableInPolyTime encodeModalFormula encodeVarFreeFormula retractModalToVarFree := by
  refine (ComputableInPolyTime.ite computableInPolyTime_isVarFree
    modalFormula_encode_id (pconst (encodeModalFormula .top))).of_encode_eq fun φ ↦ ?_
  by_cases h : decideIsVarFree φ = true <;> simp [encodeVarFreeFormula, retractModalToVarFree, h]
/-- Canonical embedding of `VarFreeFormula` into `ThreeSATInstance`. -/
def embedVarFreeToThreeSAT (φ : VarFreeFormula) : ThreeSATInstance :=
  embedModalToThreeSAT φ.1
/-- Canonical retraction of `ThreeSATInstance` onto `VarFreeFormula`. -/
noncomputable def retractThreeSATToVarFree (Φ : ThreeSATInstance) : VarFreeFormula :=
  retractModalToVarFree (retractThreeSATToModal Φ)
/-- Exact left-inverse identity: `retractThreeSATToVarFree (embedVarFreeToThreeSAT φ) = φ`. -/
@[simp, grind =] theorem retractThreeSATToVarFree_embedVarFreeToThreeSAT (φ : VarFreeFormula) :
    retractThreeSATToVarFree (embedVarFreeToThreeSAT φ) = φ := by
  simp [retractThreeSATToVarFree, embedVarFreeToThreeSAT]
/-- `embedVarFreeToThreeSAT` is computable in polynomial time. -/
theorem computableInPolyTime_embedVarFreeToThreeSAT :
    ComputableInPolyTime encodeVarFreeFormula encodeThreeSAT embedVarFreeToThreeSAT :=
  ((computableInPolyTime_id (id : List Bool → List Bool)).reencode
    (eb := encodeModalFormula) (f := Subtype.val) fun _ ↦ rfl).comp
    computableInPolyTime_embedModalToThreeSAT
/-- `retractThreeSATToVarFree` is computable in polynomial time. -/
theorem computableInPolyTime_retractThreeSATToVarFree :
    ComputableInPolyTime encodeThreeSAT encodeVarFreeFormula retractThreeSATToVarFree :=
  computableInPolyTime_retractThreeSATToModal.comp computableInPolyTime_retractModalToVarFree

end Papers.arxiv_2507_09136
