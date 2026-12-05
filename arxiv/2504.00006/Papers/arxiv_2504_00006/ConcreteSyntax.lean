module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, "Self-graphing
   equations", arXiv:2504.00006 (v1), https://arxiv.org/abs/2504.00006v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00006.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Concrete Arithmetic and Infinite-Product Syntax, Glyphs, and Evaluation

This module formalizes the concrete 47-symbol alphabet, `100 × 100` pixel glyphs, arithmetic and
infinite-product abstract syntax, rendering and recursive-descent parsing, real-valued semantics,
and first-order logical combinator gadgets from Section 5 of Samuel Allen Alexander,
*Self-graphing equations* (`arXiv:2504.00006v1`).

## Main declarations

- `ConcreteSymbol`, `concreteSymbolEquivFin47`, `card_concreteSymbol`: the 47-character alphabet
  consisting of 26 lowercase letters, 10 digits, left/right parentheses, `+`, `·`, `-`, `/`, `^`,
  `=`, `Π`, `_`, and `∞`.
- `concreteGodelEquiv`, `primrec_concreteGodelEquiv`, `primrec_concreteGodelEquiv_symm`,
  `isGodelNumbering_concreteGodelEquiv`: canonical primitive recursive Gödel numbering of
  `List ConcreteSymbol`.
- `Pixel100`, `pixelRect`, `pixelGlyphs`, `plusBitmap`, `pixelGlyphs_plus`: `1/100 × 1/100`
  pixel grid inside `[0, 1] × [0, 1]` and the `+` glyph construction.
- `ArithBinOp`, `ArithExpr`, `ArithEqn`, `renderNatDigits`, `renderExpr`, `renderEqn`,
  `parseExpr`, `parseEqn`, `parseExpr_renderExpr_append`, `parseEqn_renderEqn`: concrete AST,
  string rendering, and deterministic recursive-descent parser with round-trip correctness.
- `ArithExpr.substVar`, `primrec_renderNatDigits`, `primrec_renderExpr_substVar`: primitive
  recursiveness of decimal numeral rendering and free-variable substitution rendering.
- `evalExpr`, `xyEnv`, `concreteGraph`, `concreteGlyphedNotion`: real-valued evaluation and the
  concrete glyphed notion of equations over `ConcreteSymbol`.
- `leExpr`, `notExpr`, `exExpr`, `evalExpr_sub_eq_zero_iff`, `evalExpr_le_gadget_eq_zero_iff`,
  `evalExpr_or_gadget_eq_zero_iff`, `evalExpr_not_gadget_eq_zero_iff`,
  `evalExpr_ex_gadget_eq_zero_iff`: arithmetic/infinite-product encodings of equality, order,
  disjunction, negation, and existential quantification over `ℕ`.
- `infProdOneEqn`, `unitCircleEqn`, `noRealSolEqn`: concrete equation examples and their plane
  graphs.

## Source correspondence

- `Alexander_ACMS2024.tex` (`arXiv:2504.00006v1`, Section 5):
  - Lines 516–531: `ConcreteSymbol`, `concreteSymbolEquivFin47`, `card_concreteSymbol`.
  - Lines 532–538, 561–563: `infProdOneEqn`, `unitCircleEqn`, `noRealSolEqn`.
  - Lines 540–553: `Pixel100`, `pixelRect`, `pixelGlyphs`, `plusBitmap`, `pixelGlyphs_plus`.
  - Lines 555–564, 576–586: `concreteGraph`, `concreteGlyphedNotion`, `concreteGodelEquiv`.
  - Lines 641–689: `leExpr`, `notExpr`, `exExpr`, combinator equivalences, `renderNatDigits`,
    `ArithExpr.substVar`, and `primrec_renderExpr_substVar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00006

/-! ### The 47-Symbol Concrete Alphabet and Gödel Numbering -/

/-- The 47-symbol concrete alphabet `A` of Section 5: 26 letters `a`–`z`, 10 digits `0`–`9`,
parentheses `(`, `)`, binary operators `+`, `·`, `-`, `/`, `^`, `=`, and infinite-product symbols
`Π`, `_`, `∞`. -/
inductive ConcreteSymbol : Type
  | letter (c : Fin 26)
  | digit (d : Fin 10)
  | lparen
  | rparen
  | plus
  | times
  | minus
  | div
  | pow
  | eq
  | bigPi
  | underscore
  | infty
  deriving DecidableEq, Repr

private def concreteSymbolToFin47 : ConcreteSymbol → Fin 47
  | .letter c => ⟨c.1, by omega⟩
  | .digit d => ⟨26 + d.1, by omega⟩
  | .lparen => ⟨36, by omega⟩
  | .rparen => ⟨37, by omega⟩
  | .plus => ⟨38, by omega⟩
  | .times => ⟨39, by omega⟩
  | .minus => ⟨40, by omega⟩
  | .div => ⟨41, by omega⟩
  | .pow => ⟨42, by omega⟩
  | .eq => ⟨43, by omega⟩
  | .bigPi => ⟨44, by omega⟩
  | .underscore => ⟨45, by omega⟩
  | .infty => ⟨46, by omega⟩

private def fin47ToConcreteSymbol (i : Fin 47) : ConcreteSymbol :=
  if h26 : i.1 < 26 then .letter ⟨i.1, h26⟩
  else if h36 : i.1 < 36 then .digit ⟨i.1 - 26, by omega⟩
  else
    match i.1 with
    | 36 => .lparen
    | 37 => .rparen
    | 38 => .plus
    | 39 => .times
    | 40 => .minus
    | 41 => .div
    | 42 => .pow
    | 43 => .eq
    | 44 => .bigPi
    | 45 => .underscore
    | _ => .infty

/-- Explicit bijection between `ConcreteSymbol` and `Fin 47`. -/
def concreteSymbolEquivFin47 : ConcreteSymbol ≃ Fin 47 where
  toFun := concreteSymbolToFin47
  invFun := fin47ToConcreteSymbol
  left_inv s := by
    cases s with
    | letter c =>
        simp [concreteSymbolToFin47, fin47ToConcreteSymbol, c.isLt]
    | digit d =>
        have h1 : ¬ (26 + d.1 < 26) := by omega
        have h2 : 26 + d.1 < 36 := by omega
        simp [concreteSymbolToFin47, fin47ToConcreteSymbol, h1, h2]
    | lparen => rfl
    | rparen => rfl
    | plus => rfl
    | times => rfl
    | minus => rfl
    | div => rfl
    | pow => rfl
    | eq => rfl
    | bigPi => rfl
    | underscore => rfl
    | infty => rfl
  right_inv i := by
    rcases i with ⟨n, hn⟩
    by_cases h26 : n < 26
    · simp [concreteSymbolToFin47, fin47ToConcreteSymbol, h26]
    · by_cases h36 : n < 36
      · ext
        simp [concreteSymbolToFin47, fin47ToConcreteSymbol, h26, h36]
        omega
      · have hcases : n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨
            n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

instance instFintypeConcreteSymbol : Fintype ConcreteSymbol :=
  Fintype.ofEquiv (Fin 47) concreteSymbolEquivFin47.symm

/-- The concrete alphabet has cardinality `47`. -/
@[simp]
theorem card_concreteSymbol : Fintype.card ConcreteSymbol = 47 := by
  rw [Fintype.card_congr concreteSymbolEquivFin47, Fintype.card_fin]

instance instNonemptyConcreteSymbol : Nonempty ConcreteSymbol :=
  ⟨.lparen⟩

instance instPrimcodableConcreteSymbol : Primcodable ConcreteSymbol :=
  Primcodable.ofEquiv (Fin 47) concreteSymbolEquivFin47

instance instInfiniteListConcreteSymbol : Infinite (List ConcreteSymbol) :=
  Infinite.of_injective (fun n ↦ List.replicate n .lparen) (fun _ _ h ↦ by
    simpa using congr_arg List.length h)

private def encodeFin47List : List (Fin 47) → ℕ
  | [] => 0
  | d :: ds => 47 * encodeFin47List ds + (d.1 + 1)

private def decodeFin47List : ℕ → List (Fin 47)
  | 0 => []
  | k + 1 => ⟨k % 47, Nat.mod_lt _ (by omega)⟩ :: decodeFin47List (k / 47)

private theorem decodeFin47List_encodeFin47List :
    ∀ ds : List (Fin 47), decodeFin47List (encodeFin47List ds) = ds
  | [] => by simp [decodeFin47List, encodeFin47List]
  | d :: ds => by
      have hpos : 0 < 47 * encodeFin47List ds + (d.1 + 1) := by omega
      simp only [encodeFin47List]
      rcases hval : 47 * encodeFin47List ds + (d.1 + 1) with _ | m
      · omega
      · have hm : m = 47 * encodeFin47List ds + d.1 := by omega
        simp only [decodeFin47List, hm]
        have hmod : (47 * encodeFin47List ds + d.1) % 47 = d.1 := by omega
        have hdiv : (47 * encodeFin47List ds + d.1) / 47 = encodeFin47List ds := by omega
        simp only [hmod, Fin.eta, hdiv, decodeFin47List_encodeFin47List ds]

private theorem encodeFin47List_decodeFin47List :
    ∀ n : ℕ, encodeFin47List (decodeFin47List n) = n
  | 0 => by simp [decodeFin47List, encodeFin47List]
  | k + 1 => by
      simp only [decodeFin47List, encodeFin47List, encodeFin47List_decodeFin47List (k / 47)]
      omega

private def fin47ListEquivNat : List (Fin 47) ≃ ℕ where
  toFun := encodeFin47List
  invFun := decodeFin47List
  left_inv := decodeFin47List_encodeFin47List
  right_inv := encodeFin47List_decodeFin47List

/-- Canonical computable Gödel numbering `List ConcreteSymbol ≃ ℕ` via length-lexicographic
bijective base-47 numeration. -/
def concreteGodelEquiv : List ConcreteSymbol ≃ ℕ :=
  (Equiv.listEquivOfEquiv concreteSymbolEquivFin47).trans fin47ListEquivNat

private theorem primrec_encodeFin47List : Primrec encodeFin47List := by
  have hstep : Primrec₂ fun (_ : List (Fin 47)) (p : Fin 47 × ℕ) ↦ 47 * p.2 + (p.1.1 + 1) :=
    Primrec₂.mk <| Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 47) (Primrec.snd.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd)))
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).of_eq fun ds ↦ ?_
  induction ds with
  | nil => simp [encodeFin47List]
  | cons d tl ih =>
      simpa [encodeFin47List] using ih

private theorem primrec_decodeFin47List : Primrec decodeFin47List := by
  refine Primrec.nat_omega_rec' decodeFin47List
    (m := id)
    (l := fun k ↦ if k = 0 then [] else [(k - 1) / 47])
    (g := fun k ds ↦
      if k = 0 then some []
      else if ds.length = 1 then
        some (⟨(k - 1) % 47, Nat.mod_lt _ (by omega)⟩ :: ds.headI)
      else none)
    Primrec.id ?_ ?_ ?_ ?_
  · refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const []) ?_
    exact Primrec.list_cons.comp
      (Primrec.nat_div.comp Primrec.pred (Primrec.const 47))
      (Primrec.const [])
  · refine Primrec₂.mk ?_
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.const (some [])) ?_
    have hlen1 : PrimrecPred fun p : ℕ × List (List (Fin 47)) ↦ p.2.length = 1 :=
      Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)
    have hmod : Primrec fun p : ℕ × List (List (Fin 47)) ↦
        (⟨(p.1 - 1) % 47, Nat.mod_lt _ (by omega)⟩ : Fin 47) :=
      Primrec.fin_val_iff.1
        (Primrec.nat_mod.comp (Primrec.pred.comp Primrec.fst) (Primrec.const 47))
    have hhead : Primrec fun p : ℕ × List (List (Fin 47)) ↦ p.2.headI :=
      Primrec.list_headI.comp Primrec.snd
    exact Primrec.ite hlen1
      (Primrec.option_some.comp (Primrec.list_cons.comp hmod hhead))
      (Primrec.const none)
  · intro b b' hb'
    by_cases hb : b = 0
    · simp [hb] at hb'
    · simp only [hb, ↓reduceIte, List.mem_singleton] at hb'
      subst hb'
      exact Nat.lt_of_le_of_lt (Nat.div_le_self (b - 1) 47) (Nat.pred_lt hb)
  · intro b
    cases b with
    | zero => simp [decodeFin47List]
    | succ k => simp [decodeFin47List]

/-- The canonical Gödel numbering `concreteGodelEquiv` is primitive recursive. -/
theorem primrec_concreteGodelEquiv : Primrec concreteGodelEquiv := by
  have hto : Primrec (concreteSymbolEquivFin47 : ConcreteSymbol → Fin 47) := Primrec.dom_finite _
  have hmap : Primrec (List.map concreteSymbolEquivFin47) :=
    Primrec.list_map Primrec.id (hto.comp Primrec.snd).to₂
  exact (primrec_encodeFin47List.comp hmap).of_eq fun _ ↦ rfl

/-- The inverse of `concreteGodelEquiv` is primitive recursive. -/
theorem primrec_concreteGodelEquiv_symm : Primrec concreteGodelEquiv.symm := by
  have hfrom : Primrec (concreteSymbolEquivFin47.symm : Fin 47 → ConcreteSymbol) :=
    Primrec.dom_finite _
  have hmap : Primrec (List.map concreteSymbolEquivFin47.symm) :=
    Primrec.list_map Primrec.id (hfrom.comp Primrec.snd).to₂
  exact (hmap.comp primrec_decodeFin47List).of_eq fun _ ↦ rfl

/-- `concreteGodelEquiv` satisfies `IsGodelNumbering`. -/
theorem isGodelNumbering_concreteGodelEquiv : IsGodelNumbering concreteGodelEquiv :=
  isGodelNumbering_of_computable primrec_concreteGodelEquiv.to_comp

/-! ### `100 × 100` Pixel Glyphs in `[0, 1] × [0, 1]` -/

/-- Grid coordinates `(i, j) ∈ {0, …, 99}²` indexing a `1/100 × 1/100` pixel in `[0, 1]²`. -/
abbrev Pixel100 := Fin 100 × Fin 100

/-- The closed `1/100 × 1/100` square `[i/100, (i+1)/100] × [j/100, (j+1)/100]` in `ℝ × ℝ`. -/
noncomputable def pixelRect (p : Pixel100) : Set (ℝ × ℝ) :=
  Set.Icc ((p.1 : ℝ) / 100) (((p.1 : ℝ) + 1) / 100) ×ˢ
    Set.Icc ((p.2 : ℝ) / 100) (((p.2 : ℝ) + 1) / 100)

/-- Definitional unfolding of `pixelRect`. -/
theorem pixelRect_def (p : Pixel100) :
    pixelRect p =
      Set.Icc ((p.1 : ℝ) / 100) (((p.1 : ℝ) + 1) / 100) ×ˢ
        Set.Icc ((p.2 : ℝ) / 100) (((p.2 : ℝ) + 1) / 100) := by
  simp [pixelRect]

/-- Pointwise membership characterization of `pixelRect p`. -/
@[simp, grind =]
theorem mem_pixelRect_iff (p : Pixel100) (x y : ℝ) :
    (x, y) ∈ pixelRect p ↔
      ((p.1 : ℝ) / 100 ≤ x ∧ x ≤ ((p.1 : ℝ) + 1) / 100) ∧
        ((p.2 : ℝ) / 100 ≤ y ∧ y ≤ ((p.2 : ℝ) + 1) / 100) := by
  simp only [pixelRect, Set.mem_prod, Set.mem_Icc]

/-- The visual glyph assigned to symbol `s` by a `100 × 100` bitmap assignment. -/
noncomputable def pixelGlyphs (bitmaps : ConcreteSymbol → Finset Pixel100) (s : ConcreteSymbol) :
    Set (ℝ × ℝ) :=
  ⋃ p ∈ bitmaps s, pixelRect p

/-- Definitional unfolding of `pixelGlyphs`. -/
theorem pixelGlyphs_def (bitmaps : ConcreteSymbol → Finset Pixel100) (s : ConcreteSymbol) :
    pixelGlyphs bitmaps s = ⋃ p ∈ bitmaps s, pixelRect p := by
  simp [pixelGlyphs]

/-- Pointwise membership characterization of `pixelGlyphs bitmaps s`. -/
@[simp, grind =]
theorem mem_pixelGlyphs_iff (bitmaps : ConcreteSymbol → Finset Pixel100)
    (s : ConcreteSymbol) (x y : ℝ) :
    (x, y) ∈ pixelGlyphs bitmaps s ↔ ∃ p ∈ bitmaps s, (x, y) ∈ pixelRect p := by
  simp only [pixelGlyphs, Set.mem_iUnion, exists_prop]

/-- Every pixel glyph lies inside the unit square `[0, 1] × [0, 1]`. -/
theorem pixelGlyphs_subset_unitSquare (bitmaps : ConcreteSymbol → Finset Pixel100)
    (s : ConcreteSymbol) :
    pixelGlyphs bitmaps s ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨x, y⟩ hxy
  rw [mem_pixelGlyphs_iff] at hxy
  rcases hxy with ⟨p, _, hp⟩
  rw [mem_pixelRect_iff] at hp
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hp1 : (p.1 : ℝ) + 1 ≤ 100 := by exact_mod_cast p.1.isLt
  have hp2 : (p.2 : ℝ) + 1 ≤ 100 := by exact_mod_cast p.2.isLt
  have hp1_nonneg : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hp2_nonneg : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- A `100 × 100` bitmap assignment whose `+` glyph consists of column `50` and row `50`. -/
def plusBitmap : ConcreteSymbol → Finset Pixel100
  | .plus => Finset.univ.filter fun p : Pixel100 ↦ p.1 = ⟨50, by omega⟩ ∨ p.2 = ⟨50, by omega⟩
  | _ => ∅

private lemma exists_subinterval_hundredths :
    ∀ (m : ℕ), 0 < m → ∀ {y : ℝ}, 0 ≤ y → y ≤ (m : ℝ) / 100 →
      ∃ j : ℕ, j < m ∧ (j : ℝ) / 100 ≤ y ∧ y ≤ ((j : ℝ) + 1) / 100
  | 0, hm, _, _, _ => (Nat.not_lt_zero 0 hm).elim
  | 1, _, y, hy0, hy1 => by
      refine ⟨0, Nat.zero_lt_one, ?_, ?_⟩
      · simpa using hy0
      · simpa using hy1
  | k + 2, _, y, hy0, hy1 => by
      by_cases hle : y ≤ ((k + 1 : ℕ) : ℝ) / 100
      · obtain ⟨j, hjlt, hj1, hj2⟩ :=
          exists_subinterval_hundredths (k + 1) (Nat.succ_pos k) hy0 hle
        exact ⟨j, Nat.lt_succ_of_lt hjlt, hj1, hj2⟩
      · push Not at hle
        refine ⟨k + 1, Nat.lt_succ_self (k + 1), le_of_lt hle, ?_⟩
        have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        linarith

private lemma exists_fin100_subinterval {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ j : Fin 100, (j : ℝ) / 100 ≤ y ∧ y ≤ ((j : ℝ) + 1) / 100 := by
  have hy100 : y ≤ ((100 : ℕ) : ℝ) / 100 := by norm_num; exact hy1
  obtain ⟨j, hjlt, hj1, hj2⟩ := exists_subinterval_hundredths 100 (by omega) hy0 hy100
  exact ⟨⟨j, hjlt⟩, hj1, hj2⟩

/-- The `plusBitmap` glyph for `+` realizes
`([50/100, 51/100] × [0, 1]) ∪ ([0, 1] × [50/100, 51/100])`. -/
theorem pixelGlyphs_plus :
    pixelGlyphs plusBitmap .plus =
      (Set.Icc (50 / 100 : ℝ) (51 / 100) ×ˢ Set.Icc 0 1) ∪
        (Set.Icc 0 1 ×ˢ Set.Icc (50 / 100 : ℝ) (51 / 100)) := by
  ext ⟨x, y⟩
  simp only [mem_pixelGlyphs_iff, plusBitmap, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_pixelRect_iff, Set.mem_union, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨p, hp | hp, hx, hy⟩
    · left
      have hp1 : (p.1 : ℝ) = 50 := by simp [hp]
      have hp2_nonneg : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      have hp2_le : (p.2 : ℝ) + 1 ≤ 100 := by exact_mod_cast p.2.isLt
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
    · right
      have hp2 : (p.2 : ℝ) = 50 := by simp [hp]
      have hp1_nonneg : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp1_le : (p.1 : ℝ) + 1 ≤ 100 := by exact_mod_cast p.1.isLt
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · rintro (⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩)
    · obtain ⟨j, hj0, hj1⟩ := exists_fin100_subinterval hy0 hy1
      refine ⟨(⟨50, by omega⟩, j), Or.inl rfl, ⟨?_, ?_⟩, hj0, hj1⟩ <;> norm_num <;> linarith
    · obtain ⟨i, hi0, hi1⟩ := exists_fin100_subinterval hx0 hx1
      refine ⟨(i, ⟨50, by omega⟩), Or.inr rfl, ⟨hi0, hi1⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith

/-! ### Arithmetic & Infinite-Product AST, Rendering, Parser, and Evaluation -/

/-- Binary arithmetic operators available in the concrete equation language. -/
inductive ArithBinOp : Type
  | add
  | sub
  | mul
  | div
  | pow
  deriving DecidableEq, Repr

/-- Convert a binary arithmetic operator to its concrete symbol. -/
def ArithBinOp.toSymbol : ArithBinOp → ConcreteSymbol
  | .add => .plus
  | .sub => .minus
  | .mul => .times
  | .div => .div
  | .pow => .pow

/-- Parse a concrete symbol as a binary arithmetic operator, if applicable. -/
def ArithBinOp.ofSymbol : ConcreteSymbol → Option ArithBinOp
  | .plus => some .add
  | .minus => some .sub
  | .times => some .mul
  | .div => some .div
  | .pow => some .pow
  | _ => none

@[simp]
theorem ArithBinOp.ofSymbol_toSymbol (op : ArithBinOp) :
    ArithBinOp.ofSymbol op.toSymbol = some op := by
  cases op <;> rfl

/-- Abstract syntax trees for arithmetic expressions with infinite products `Π_(v=0)^∞(body)`. -/
inductive ArithExpr : Type
  | var (v : Fin 26)
  | natLit (n : ℕ)
  | binOp (op : ArithBinOp) (e₁ e₂ : ArithExpr)
  | infProd (v : Fin 26) (body : ArithExpr)
  deriving DecidableEq, Repr

/-- An equation `e₁ = e₂` between two arithmetic expressions. -/
abbrev ArithEqn := ArithExpr × ArithExpr

private def natDigitsAux : ℕ → List (Fin 10)
  | 0 => []
  | n + 1 => ⟨(n + 1) % 10, Nat.mod_lt _ (by omega)⟩ :: natDigitsAux ((n + 1) / 10)

/-- Render a natural number as its nonempty MSB-first list of decimal digits (e.g. `0 ↦ [0]`,
`311 ↦ [3, 1, 1]`). -/
def renderNatDigits : ℕ → List (Fin 10)
  | 0 => [⟨0, by omega⟩]
  | n + 1 => (natDigitsAux (n + 1)).reverse

private theorem natDigitsAux_ne_nil {n : ℕ} (hn : 0 < n) : natDigitsAux n ≠ [] := by
  rcases n with _ | k
  · omega
  · simp [natDigitsAux]

theorem renderNatDigits_ne_nil (n : ℕ) : renderNatDigits n ≠ [] := by
  cases n with
  | zero => simp [renderNatDigits]
  | succ k =>
      simp only [renderNatDigits, ne_eq, List.reverse_eq_nil_iff]
      exact natDigitsAux_ne_nil (Nat.succ_pos k)

private def parseDigitsAux (acc : ℕ) : List ConcreteSymbol → ℕ × List ConcreteSymbol
  | .digit d :: rest => parseDigitsAux (10 * acc + d.1) rest
  | rest => (acc, rest)

private theorem parseDigitsAux_append (ds : List (Fin 10)) (rest : List ConcreteSymbol)
    (hrest : ∀ d rest', rest ≠ .digit d :: rest') (acc : ℕ) :
    parseDigitsAux acc (ds.map .digit ++ rest) =
      (ds.foldl (fun a d ↦ 10 * a + d.1) acc, rest) := by
  induction ds generalizing acc with
  | nil =>
      cases rest with
      | nil => rfl
      | cons s tl =>
          cases s with
          | digit d => exact (hrest d tl rfl).elim
          | _ => rfl
  | cons d tl ih =>
      simp only [List.map_cons, List.cons_append, parseDigitsAux, List.foldl_cons]
      exact ih (10 * acc + d.1)

private theorem natDigitsAux_foldr :
    ∀ n : ℕ, (natDigitsAux n).foldr (fun d acc ↦ 10 * acc + d.1) 0 = n
  | 0 => by simp [natDigitsAux]
  | n + 1 => by
      have hlt : (n + 1) / 10 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      simp only [natDigitsAux, List.foldr_cons]
      rw [natDigitsAux_foldr ((n + 1) / 10)]
      omega

private theorem renderNatDigits_foldl (n : ℕ) :
    (renderNatDigits n).foldl (fun a d ↦ 10 * a + d.1) 0 = n := by
  cases n with
  | zero => simp [renderNatDigits]
  | succ k =>
      simp only [renderNatDigits, List.foldl_reverse]
      exact natDigitsAux_foldr (k + 1)

/-- Render an arithmetic expression as a string of concrete symbols. -/
def renderExpr : ArithExpr → List ConcreteSymbol
  | .var v => [.letter v]
  | .natLit n => (renderNatDigits n).map .digit
  | .binOp op e₁ e₂ =>
      [.lparen] ++ renderExpr e₁ ++ [op.toSymbol] ++ renderExpr e₂ ++ [.rparen]
  | .infProd v body =>
      [.bigPi, .underscore, .lparen, .letter v, .eq, .digit ⟨0, by omega⟩,
        .rparen, .pow, .infty, .lparen] ++ renderExpr body ++ [.rparen]

/-- Render an arithmetic equation `e₁ = e₂` as a string of concrete symbols. -/
def renderEqn (eq : ArithEqn) : List ConcreteSymbol :=
  renderExpr eq.1 ++ [.eq] ++ renderExpr eq.2

private def parseExprFuel : ℕ → List ConcreteSymbol → Option (ArithExpr × List ConcreteSymbol)
  | 0, _ => none
  | _ + 1, .letter v :: rest => some (.var v, rest)
  | _ + 1, .digit d :: rest =>
      let res := parseDigitsAux d.1 rest
      some (.natLit res.1, res.2)
  | fuel + 1, .lparen :: rest =>
      match parseExprFuel fuel rest with
      | some (e₁, sym :: rest₁) =>
          match ArithBinOp.ofSymbol sym with
          | some op =>
              match parseExprFuel fuel rest₁ with
              | some (e₂, .rparen :: rest₂) => some (.binOp op e₁ e₂, rest₂)
              | _ => none
          | none => none
      | _ => none
  | fuel + 1, .bigPi :: .underscore :: .lparen :: .letter v :: .eq :: .digit d0 ::
      .rparen :: .pow :: .infty :: .lparen :: rest =>
      if d0.1 = 0 then
        match parseExprFuel fuel rest with
        | some (body, .rparen :: rest') => some (.infProd v body, rest')
        | _ => none
      else none
  | _ + 1, _ => none

/-- Deterministic recursive-descent parser for concrete arithmetic expressions. -/
def parseExpr (σ : List ConcreteSymbol) : Option (ArithExpr × List ConcreteSymbol) :=
  parseExprFuel σ.length σ

/-- Deterministic parser for concrete arithmetic equations `e₁ = e₂`. -/
def parseEqn (σ : List ConcreteSymbol) : Option ArithEqn :=
  match parseExpr σ with
  | some (e₁, .eq :: rest) =>
      match parseExpr rest with
      | some (e₂, []) => some (e₁, e₂)
      | _ => none
  | _ => none

private theorem parseExprFuel_renderExpr_append (e : ArithExpr) (rest : List ConcreteSymbol)
    (hrest : ∀ d rest', rest ≠ .digit d :: rest') :
    ∀ fuel : ℕ, (renderExpr e ++ rest).length ≤ fuel →
      parseExprFuel fuel (renderExpr e ++ rest) = some (e, rest) := by
  induction e generalizing rest with
  | var v =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [renderExpr] at hfuel
      | succ k => rfl
  | natLit n =>
      intro fuel hfuel
      cases fuel with
      | zero =>
          have hne := renderNatDigits_ne_nil n
          rcases hdg : renderNatDigits n with _ | ⟨d₀, ds⟩
          · exact (hne hdg).elim
          · simp [renderExpr, hdg] at hfuel
      | succ k =>
          have hne := renderNatDigits_ne_nil n
          rcases hdg : renderNatDigits n with _ | ⟨d₀, ds⟩
          · exact (hne hdg).elim
          · simp only [renderExpr, hdg, List.map_cons, List.cons_append, parseExprFuel]
            rw [parseDigitsAux_append ds rest hrest d₀.1]
            have hval := renderNatDigits_foldl n
            rw [hdg, List.foldl_cons] at hval
            simpa [Nat.zero_add] using congr_arg (fun m ↦ some (ArithExpr.natLit m, rest)) hval
  | binOp op e₁ e₂ ih₁ ih₂ =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [renderExpr] at hfuel
      | succ k =>
          let rest₁ := op.toSymbol :: (renderExpr e₂ ++ (.rparen :: rest))
          let rest₂ := ConcreteSymbol.rparen :: rest
          have hrest₁ : ∀ d r', rest₁ ≠ .digit d :: r' := by
            intro d r' h
            dsimp only [rest₁] at h
            cases op <;> cases h
          have hrest₂ : ∀ d r', rest₂ ≠ .digit d :: r' := by
            intro d r' h
            dsimp only [rest₂] at h
            cases h
          have hlen₁ : (renderExpr e₁ ++ rest₁).length ≤ k := by
            simp only [renderExpr, rest₁, List.append_assoc, List.cons_append,
              List.nil_append, List.length_cons, List.length_append] at hfuel ⊢
            omega
          have hlen₂ : (renderExpr e₂ ++ rest₂).length ≤ k := by
            simp only [renderExpr, rest₂, List.append_assoc, List.cons_append,
              List.nil_append, List.length_cons, List.length_append] at hfuel ⊢
            omega
          have heq : renderExpr (.binOp op e₁ e₂) ++ rest =
              .lparen :: (renderExpr e₁ ++ rest₁) := by
            simp [renderExpr, rest₁, List.append_assoc]
          rw [heq]
          simp only [parseExprFuel, ih₁ rest₁ hrest₁ k hlen₁]
          dsimp only [rest₁]
          simp only [ArithBinOp.ofSymbol_toSymbol]
          rw [ih₂ rest₂ hrest₂ k hlen₂]
  | infProd v body ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp [renderExpr] at hfuel
      | succ k =>
          let rest' := ConcreteSymbol.rparen :: rest
          have hrest' : ∀ d r', rest' ≠ .digit d :: r' := by
            intro d r' h
            dsimp only [rest'] at h
            cases h
          have hlen : (renderExpr body ++ rest').length ≤ k := by
            simp only [renderExpr, rest', List.append_assoc, List.cons_append,
              List.nil_append, List.length_cons, List.length_append] at hfuel ⊢
            omega
          have heq : renderExpr (.infProd v body) ++ rest =
              .bigPi :: .underscore :: .lparen :: .letter v :: .eq :: .digit ⟨0, by omega⟩ ::
                .rparen :: .pow :: .infty :: .lparen :: (renderExpr body ++ rest') := by
            simp [renderExpr, rest', List.append_assoc]
          rw [heq]
          simp only [parseExprFuel, ↓reduceIte, ih rest' hrest' k hlen]
          dsimp only [rest']

/-- Rendering an expression followed by a non-digit-headed suffix `rest` parses back to
`some (e, rest)`. -/
theorem parseExpr_renderExpr_append (e : ArithExpr) (rest : List ConcreteSymbol)
    (hrest : ∀ d rest', rest ≠ .digit d :: rest') :
    parseExpr (renderExpr e ++ rest) = some (e, rest) :=
  parseExprFuel_renderExpr_append e rest hrest _ le_rfl

/-- Rendering an equation `eq` parses back to `some eq`. -/
@[simp]
theorem parseEqn_renderEqn (eq : ArithEqn) :
    parseEqn (renderEqn eq) = some eq := by
  rcases eq with ⟨e₁, e₂⟩
  have h1 : parseExpr (renderExpr e₁ ++ (.eq :: (renderExpr e₂ ++ []))) =
      some (e₁, .eq :: (renderExpr e₂ ++ [])) :=
    parseExpr_renderExpr_append e₁ _ (fun d r' h ↦ by cases h)
  have h2 : parseExpr (renderExpr e₂ ++ []) = some (e₂, []) :=
    parseExpr_renderExpr_append e₂ [] (fun d r' h ↦ by cases h)
  have heq : renderEqn (e₁, e₂) = renderExpr e₁ ++ (.eq :: (renderExpr e₂ ++ [])) := by
    simp [renderEqn]
  simp only [parseEqn, heq, h1, h2]

/-! ### Variable Substitution and Primitive Recursiveness -/

/-- Capture-avoiding substitution of `replacement` for free occurrences of variable `v` in `e`
(respecting binding in `.infProd w body` when `w = v`). -/
def ArithExpr.substVar (e : ArithExpr) (v : Fin 26) (replacement : ArithExpr) : ArithExpr :=
  match e with
  | .var w => if w = v then replacement else .var w
  | .natLit n => .natLit n
  | .binOp op e₁ e₂ => .binOp op (e₁.substVar v replacement) (e₂.substVar v replacement)
  | .infProd w body =>
      if w = v then .infProd w body else .infProd w (body.substVar v replacement)

private theorem primrec_natDigitsAux : Primrec natDigitsAux := by
  refine Primrec.nat_omega_rec' natDigitsAux
    (m := id)
    (l := fun k ↦ if k = 0 then [] else [k / 10])
    (g := fun k ds ↦
      if k = 0 then some []
      else if ds.length = 1 then
        some (⟨k % 10, Nat.mod_lt _ (by omega)⟩ :: ds.headI)
      else none)
    Primrec.id ?_ ?_ ?_ ?_
  · refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const []) ?_
    exact Primrec.list_cons.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 10))
      (Primrec.const [])
  · refine Primrec₂.mk ?_
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.const (some [])) ?_
    have hlen1 : PrimrecPred fun p : ℕ × List (List (Fin 10)) ↦ p.2.length = 1 :=
      Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)
    have hmod : Primrec fun p : ℕ × List (List (Fin 10)) ↦
        (⟨p.1 % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) :=
      Primrec.fin_val_iff.1 (Primrec.nat_mod.comp Primrec.fst (Primrec.const 10))
    have hhead : Primrec fun p : ℕ × List (List (Fin 10)) ↦ p.2.headI :=
      Primrec.list_headI.comp Primrec.snd
    exact Primrec.ite hlen1
      (Primrec.option_some.comp (Primrec.list_cons.comp hmod hhead))
      (Primrec.const none)
  · intro b b' hb'
    by_cases hb : b = 0
    · simp [hb] at hb'
    · simp only [hb, ↓reduceIte, List.mem_singleton] at hb'
      subst hb'
      exact Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by omega)
  · intro b
    cases b with
    | zero => simp [natDigitsAux]
    | succ k => simp [natDigitsAux]

/-- Decimal numeral rendering `renderNatDigits : ℕ → List (Fin 10)` is primitive recursive. -/
theorem primrec_renderNatDigits : Primrec renderNatDigits := by
  refine (Primrec.nat_casesOn₁ [⟨0, by omega⟩]
    (Primrec.list_reverse.comp (primrec_natDigitsAux.comp Primrec.succ))).of_eq fun n ↦ ?_
  cases n <;> simp [renderNatDigits]

private theorem primrec_renderExpr_substVar_aux (e : ArithExpr) (v : Fin 26) :
    Primrec fun n : ℕ ↦ renderExpr (e.substVar v (.natLit n)) := by
  induction e with
  | var w =>
      by_cases hw : w = v
      · subst hw
        have hdig : Primrec (ConcreteSymbol.digit : Fin 10 → ConcreteSymbol) :=
          Primrec.dom_finite _
        refine (Primrec.list_map primrec_renderNatDigits (hdig.comp Primrec.snd).to₂).of_eq
          fun n ↦ ?_
        simp [ArithExpr.substVar, renderExpr]
      · refine (Primrec.const [.letter w]).of_eq fun n ↦ ?_
        simp [ArithExpr.substVar, hw, renderExpr]
  | natLit m =>
      exact Primrec.const (renderExpr (.natLit m))
  | binOp op e₁ e₂ ih₁ ih₂ =>
      have happ1 := Primrec.list_append.comp (Primrec.const [.lparen]) ih₁
      have happ2 := Primrec.list_append.comp happ1 (Primrec.const [op.toSymbol])
      have happ3 := Primrec.list_append.comp happ2 ih₂
      have happ4 := Primrec.list_append.comp happ3 (Primrec.const [.rparen])
      refine happ4.of_eq fun n ↦ ?_
      simp [ArithExpr.substVar, renderExpr, List.append_assoc]
  | infProd w body ih =>
      by_cases hw : w = v
      · subst hw
        refine (Primrec.const (renderExpr (.infProd w body))).of_eq fun n ↦ ?_
        simp [ArithExpr.substVar]
      · let pfx : List ConcreteSymbol :=
          [.bigPi, .underscore, .lparen, .letter w, .eq, .digit ⟨0, by omega⟩,
            .rparen, .pow, .infty, .lparen]
        have happ1 := Primrec.list_append.comp (Primrec.const pfx) ih
        have happ2 := Primrec.list_append.comp happ1 (Primrec.const [.rparen])
        refine happ2.of_eq fun n ↦ ?_
        simp [ArithExpr.substVar, hw, renderExpr, pfx]

/-- Substituting numeral `n` for free occurrences of `v` in `e` and rendering `e[v ↦ n] = 0` is
primitive recursive in `n`. -/
theorem primrec_renderExpr_substVar (e : ArithExpr) (v : Fin 26) :
    Primrec fun n : ℕ ↦ renderEqn (e.substVar v (.natLit n), .natLit 0) := by
  have happ1 := Primrec.list_append.comp (primrec_renderExpr_substVar_aux e v) (Primrec.const [.eq])
  have happ2 := Primrec.list_append.comp happ1 (Primrec.const (renderExpr (.natLit 0)))
  refine happ2.of_eq fun n ↦ ?_
  simp [renderEqn, List.append_assoc]

/-! ### Real-Valued Evaluation, Concrete Graph Semantics, and Logical Gadgets -/

/-- Real-valued semantics of arithmetic expressions with infinite products `∏' k : ℕ`. -/
noncomputable def evalExpr (env : Fin 26 → ℝ) : ArithExpr → ℝ
  | .var v => env v
  | .natLit n => (n : ℝ)
  | .binOp .add e₁ e₂ => evalExpr env e₁ + evalExpr env e₂
  | .binOp .sub e₁ e₂ => evalExpr env e₁ - evalExpr env e₂
  | .binOp .mul e₁ e₂ => evalExpr env e₁ * evalExpr env e₂
  | .binOp .div e₁ e₂ => evalExpr env e₁ / evalExpr env e₂
  | .binOp .pow e₁ e₂ => Real.rpow (evalExpr env e₁) (evalExpr env e₂)
  | .infProd v body => ∏' k : ℕ, evalExpr (Function.update env v (k : ℝ)) body

@[simp]
theorem evalExpr_var (env : Fin 26 → ℝ) (v : Fin 26) :
    evalExpr env (.var v) = env v := by
  simp [evalExpr]

@[simp]
theorem evalExpr_natLit (env : Fin 26 → ℝ) (n : ℕ) :
    evalExpr env (.natLit n) = (n : ℝ) := by
  simp [evalExpr]

@[simp]
theorem evalExpr_add (env : Fin 26 → ℝ) (e₁ e₂ : ArithExpr) :
    evalExpr env (.binOp .add e₁ e₂) = evalExpr env e₁ + evalExpr env e₂ := by
  simp [evalExpr]

@[simp]
theorem evalExpr_sub (env : Fin 26 → ℝ) (e₁ e₂ : ArithExpr) :
    evalExpr env (.binOp .sub e₁ e₂) = evalExpr env e₁ - evalExpr env e₂ := by
  simp [evalExpr]

@[simp]
theorem evalExpr_mul (env : Fin 26 → ℝ) (e₁ e₂ : ArithExpr) :
    evalExpr env (.binOp .mul e₁ e₂) = evalExpr env e₁ * evalExpr env e₂ := by
  simp [evalExpr]

@[simp]
theorem evalExpr_div (env : Fin 26 → ℝ) (e₁ e₂ : ArithExpr) :
    evalExpr env (.binOp .div e₁ e₂) = evalExpr env e₁ / evalExpr env e₂ := by
  simp [evalExpr]

@[simp]
theorem evalExpr_pow (env : Fin 26 → ℝ) (e₁ e₂ : ArithExpr) :
    evalExpr env (.binOp .pow e₁ e₂) = Real.rpow (evalExpr env e₁) (evalExpr env e₂) := by
  simp [evalExpr]

@[simp]
theorem evalExpr_infProd (env : Fin 26 → ℝ) (v : Fin 26) (body : ArithExpr) :
    evalExpr env (.infProd v body) =
      ∏' k : ℕ, evalExpr (Function.update env v (k : ℝ)) body := by
  simp [evalExpr]

/-- Substitution lemma for `evalExpr` when substituting a numeric literal `.natLit n` for `v`. -/
theorem evalExpr_substVar_natLit (env : Fin 26 → ℝ) (e : ArithExpr) (v : Fin 26) (n : ℕ) :
    evalExpr env (e.substVar v (.natLit n)) = evalExpr (Function.update env v (n : ℝ)) e := by
  induction e generalizing env with
  | var w =>
      by_cases hw : w = v
      · subst hw
        simp [ArithExpr.substVar]
      · simp [ArithExpr.substVar, hw]
  | natLit m =>
      simp [ArithExpr.substVar]
  | binOp op e₁ e₂ ih₁ ih₂ =>
      cases op <;> simp [ArithExpr.substVar, ih₁, ih₂]
  | infProd w body ih =>
      by_cases hw : w = v
      · subst hw
        simp only [ArithExpr.substVar, ↓reduceIte, evalExpr_infProd]
        congr 1
        ext k
        rw [Function.update_idem]
      · simp only [ArithExpr.substVar, hw, ↓reduceIte, evalExpr_infProd]
        congr 1
        ext k
        rw [ih, Function.update_comm (Ne.symm hw)]

/-- Variable assignment mapping `x` (index `23`) to `x`, `y` (index `24`) to `y`, and all other
variables to `0`. -/
def xyEnv (x y : ℝ) : Fin 26 → ℝ :=
  Function.update (Function.update (fun _ ↦ 0) ⟨23, by omega⟩ x) ⟨24, by omega⟩ y

@[simp]
theorem xyEnv_x (x y : ℝ) : xyEnv x y ⟨23, by omega⟩ = x := by
  simp [xyEnv]

@[simp]
theorem xyEnv_y (x y : ℝ) : xyEnv x y ⟨24, by omega⟩ = y := by
  simp [xyEnv]

/-- Concrete graph assignment `Gr : List ConcreteSymbol → Set (ℝ × ℝ)`: valid equations map to
their solution locus in `(x, y)`-space, while malformed strings map to `{(0, 0)}`. -/
noncomputable def concreteGraph (σ : List ConcreteSymbol) : Set (ℝ × ℝ) :=
  match parseEqn σ with
  | some (e₁, e₂) => {p : ℝ × ℝ | evalExpr (xyEnv p.1 p.2) e₁ = evalExpr (xyEnv p.1 p.2) e₂}
  | none => {(0, 0)}

/-- The graph of a rendered equation `eq` is its exact solution locus under `xyEnv`. -/
@[simp]
theorem concreteGraph_renderEqn (eq : ArithEqn) :
    concreteGraph (renderEqn eq) =
      {p : ℝ × ℝ | evalExpr (xyEnv p.1 p.2) eq.1 = evalExpr (xyEnv p.1 p.2) eq.2} := by
  simp [concreteGraph]

/-- The concrete glyphed notion of equations induced by a `100 × 100` bitmap assignment. -/
noncomputable def concreteGlyphedNotion
    (bitmaps : ConcreteSymbol → Finset Pixel100) :
    GlyphedNotionOfEquations ConcreteSymbol where
  graph := concreteGraph
  glyph := pixelGlyphs bitmaps

@[simp]
theorem concreteGlyphedNotion_graph (bitmaps : ConcreteSymbol → Finset Pixel100) :
    (concreteGlyphedNotion bitmaps).graph = concreteGraph := by
  simp [concreteGlyphedNotion]

@[simp]
theorem concreteGlyphedNotion_glyph (bitmaps : ConcreteSymbol → Finset Pixel100) :
    (concreteGlyphedNotion bitmaps).glyph = pixelGlyphs bitmaps := by
  simp [concreteGlyphedNotion]

/-- Subtraction encodes equality to zero: `e₁ - e₂ = 0 ↔ e₁ = e₂`. -/
theorem evalExpr_sub_eq_zero_iff (env : Fin 26 → ℝ) (e₁ e₂ : ArithExpr) :
    evalExpr env (.binOp .sub e₁ e₂) = 0 ↔ evalExpr env e₁ = evalExpr env e₂ := by
  simp [sub_eq_zero]

/-- Encoding of `e₁ ≤ e₂` as `(e₂ - e₁) - ((e₂ - e₁)^2)^(1/2) = 0`. -/
def leExpr (e₁ e₂ : ArithExpr) : ArithExpr :=
  .binOp .sub (.binOp .sub e₂ e₁)
    (.binOp .pow (.binOp .pow (.binOp .sub e₂ e₁) (.natLit 2))
      (.binOp .div (.natLit 1) (.natLit 2)))

/-- `leExpr e₁ e₂` evaluates to `0` if and only if `evalExpr env e₁ ≤ evalExpr env e₂`. -/
theorem evalExpr_le_gadget_eq_zero_iff (env : Fin 26 → ℝ) (e₁ e₂ : ArithExpr) :
    evalExpr env (leExpr e₁ e₂) = 0 ↔ evalExpr env e₁ ≤ evalExpr env e₂ := by
  set d : ℝ := evalExpr env e₂ - evalExpr env e₁
  have hval : evalExpr env (leExpr e₁ e₂) = d - |d| := by
    simp only [leExpr, evalExpr_sub, evalExpr_pow, evalExpr_div, evalExpr_natLit,
      Nat.cast_ofNat, Nat.cast_one, Real.rpow_eq_pow, d]
    rw [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  rw [hval, sub_eq_zero, eq_comm, abs_eq_self, sub_nonneg]

/-- Multiplication encodes disjunction: `e₁ · e₂ = 0 ↔ e₁ = 0 ∨ e₂ = 0`. -/
theorem evalExpr_or_gadget_eq_zero_iff (env : Fin 26 → ℝ) (e₁ e₂ : ArithExpr) :
    evalExpr env (.binOp .mul e₁ e₂) = 0 ↔ evalExpr env e₁ = 0 ∨ evalExpr env e₂ = 0 := by
  simp [mul_eq_zero]

/-- Encoding of `¬ (e = 0)` as `0^(e^2) = 0`. -/
def notExpr (e : ArithExpr) : ArithExpr :=
  .binOp .pow (.natLit 0) (.binOp .pow e (.natLit 2))

/-- `notExpr e` evaluates to `0` if and only if `evalExpr env e ≠ 0`. -/
theorem evalExpr_not_gadget_eq_zero_iff (env : Fin 26 → ℝ) (e : ArithExpr) :
    evalExpr env (notExpr e) = 0 ↔ evalExpr env e ≠ 0 := by
  simp only [notExpr, evalExpr_pow, evalExpr_natLit, Nat.cast_zero, Nat.cast_ofNat,
    Real.rpow_eq_pow]
  rw [Real.rpow_ofNat, Real.zero_rpow_eq_iff]
  simp

/-- Encoding of `e₁ = 0 ∧ e₂ = 0` via De Morgan's law `¬ (¬ (e₁ = 0) ∨ ¬ (e₂ = 0))`. -/
def andExpr (e₁ e₂ : ArithExpr) : ArithExpr :=
  notExpr (.binOp .mul (notExpr e₁) (notExpr e₂))

/-- `andExpr e₁ e₂` evaluates to `0` if and only if `evalExpr env e₁ = 0 ∧ evalExpr env e₂ = 0`. -/
theorem evalExpr_and_gadget_eq_zero_iff (env : Fin 26 → ℝ) (e₁ e₂ : ArithExpr) :
    evalExpr env (andExpr e₁ e₂) = 0 ↔ evalExpr env e₁ = 0 ∧ evalExpr env e₂ = 0 := by
  simp only [andExpr, evalExpr_not_gadget_eq_zero_iff, evalExpr_or_gadget_eq_zero_iff,
    ne_eq, not_or, Decidable.not_not]

/-- Encoding of `∃ v : ℕ, body = 0` as `Π_(v=0)^∞ (1 - 0^(body^2)) = 0`. -/
def exExpr (v : Fin 26) (body : ArithExpr) : ArithExpr :=
  .infProd v (.binOp .sub (.natLit 1) (notExpr body))

private theorem tprod_real_eq_zero_of_exists_zero {g : ℕ → ℝ} (h0 : ∃ k : ℕ, g k = 0) :
    (∏' k : ℕ, g k) = 0 := by
  rcases h0 with ⟨k₀, hk₀⟩
  have hhas : HasProd g 0 := by
    rw [HasProd]
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨{k₀}, fun s hs ↦ ?_⟩)
    exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self k₀)) hk₀).symm
  exact hhas.tprod_eq

/-- `exExpr v body` evaluates to `0` if and only if there exists `k : ℕ` for which `body`
evaluates to `0` at `v ↦ k`. -/
theorem evalExpr_ex_gadget_eq_zero_iff (env : Fin 26 → ℝ) (v : Fin 26) (body : ArithExpr) :
    evalExpr env (exExpr v body) = 0 ↔
      ∃ k : ℕ, evalExpr (Function.update env v (k : ℝ)) body = 0 := by
  simp only [exExpr, evalExpr_infProd, evalExpr_sub, evalExpr_natLit, Nat.cast_one]
  constructor
  · intro hprod
    by_contra hnone
    push Not at hnone
    have hall : ∀ k : ℕ,
        1 - evalExpr (Function.update env v (k : ℝ)) (notExpr body) = 1 := by
      intro k
      have hnot : evalExpr (Function.update env v (k : ℝ)) (notExpr body) = 0 :=
        (evalExpr_not_gadget_eq_zero_iff _ body).2 (hnone k)
      rw [hnot, sub_zero]
    simp only [hall, tprod_one] at hprod
    exact one_ne_zero hprod
  · rintro ⟨k₀, hk₀⟩
    refine tprod_real_eq_zero_of_exists_zero ⟨k₀, ?_⟩
    have hnot : evalExpr (Function.update env v (k₀ : ℝ)) (notExpr body) = 1 := by
      simp only [notExpr, evalExpr_pow, evalExpr_natLit, Nat.cast_zero, Nat.cast_ofNat,
        hk₀, Real.rpow_eq_pow]
      rw [Real.rpow_ofNat]
      norm_num
    rw [hnot, sub_self]

/-- Encoding of `∀ v : ℕ, body = 0` via `¬ ∃ v : ℕ, ¬ (body = 0)`. -/
def forallExpr (v : Fin 26) (body : ArithExpr) : ArithExpr :=
  notExpr (exExpr v (notExpr body))

/-- `forallExpr v body` evaluates to `0` if and only if `body` evaluates to `0` for every
`k : ℕ` assigned to `v`. -/
theorem evalExpr_forall_gadget_eq_zero_iff (env : Fin 26 → ℝ) (v : Fin 26) (body : ArithExpr) :
    evalExpr env (forallExpr v body) = 0 ↔
      ∀ k : ℕ, evalExpr (Function.update env v (k : ℝ)) body = 0 := by
  simp only [forallExpr, evalExpr_not_gadget_eq_zero_iff, evalExpr_ex_gadget_eq_zero_iff,
    ne_eq, not_exists, Decidable.not_not]

/-! ### Concrete Equation Examples from Section 5 -/

/-- The concrete equation `Π_(n=0)^∞(1^n) = 1`. -/
def infProdOneEqn : ArithEqn :=
  (.infProd ⟨13, by omega⟩ (.binOp .pow (.natLit 1) (.var ⟨13, by omega⟩)), .natLit 1)

/-- The graph of `Π_(n=0)^∞(1^n) = 1` is the entire plane `ℝ × ℝ`. -/
theorem concreteGraph_infProdOneEqn :
    concreteGraph (renderEqn infProdOneEqn) = Set.univ := by
  ext ⟨x, y⟩
  simp [concreteGraph, infProdOneEqn, evalExpr, tprod_one]

/-- The concrete equation `(x^2) + (y^2) = 1`. -/
def unitCircleEqn : ArithEqn :=
  (.binOp .add (.binOp .pow (.var ⟨23, by omega⟩) (.natLit 2))
    (.binOp .pow (.var ⟨24, by omega⟩) (.natLit 2)), .natLit 1)

/-- The graph of `(x^2) + (y^2) = 1` is the unit circle `{p | p.1^2 + p.2^2 = 1}`. -/
theorem concreteGraph_unitCircleEqn :
    concreteGraph (renderEqn unitCircleEqn) = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  ext ⟨x, y⟩
  simp [concreteGraph, unitCircleEqn, evalExpr, xyEnv]

/-- The concrete equation `(x^2) = (0 - 1)`. -/
def noRealSolEqn : ArithEqn :=
  (.binOp .pow (.var ⟨23, by omega⟩) (.natLit 2), .binOp .sub (.natLit 0) (.natLit 1))

/-- The graph of `(x^2) = (0 - 1)` is the empty set. -/
theorem concreteGraph_noRealSolEqn :
    concreteGraph (renderEqn noRealSolEqn) = ∅ := by
  ext ⟨x, y⟩
  simp only [concreteGraph, parseEqn_renderEqn, noRealSolEqn, evalExpr, xyEnv_x,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, Real.rpow_eq_pow]
  rw [Real.rpow_ofNat]
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

end Papers.arxiv_2504_00006

end
