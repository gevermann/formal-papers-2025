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

public import Papers.arxiv_2504_00006.Arithmetization
public import Papers.arxiv_2504_00006.ConcreteSyntax
public import Papers.arxiv_2504_00006.MainTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-Constraint and Self-Graphing Equations in the Concrete Arithmetic Context

This module completes the formalization of Section 5 of Samuel Allen
Alexander, *Self-graphing equations* (`arXiv:2504.00006v1`), proving unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that for every `100 × 100`
pixel bitmap assignment `bitmaps : ConcreteSymbol → Finset Pixel100`, the concrete glyphed
notion of equations `concreteGlyphedNotion bitmaps` is self-constrained and therefore admits a
self-graphing equation.

## Main declarations

- `discreteHaltingPixelPred`, `primrecPred_discreteHaltingPixelPred`, `exists_halting_step_iff`:
  the `6`-ary primitive recursive predicate encoding the first halting step `a + 1` of the `n`-th
  partial computable program on input `0` producing Gödel code `b` together with pixel membership
  `(d, e) ∈ bitmaps (e⁻¹(b)[c])`.
- `betaRemExpr`, `natTermToArithExpr`, `natFormulaToArithExpr`,
  `evalExpr_natTermToArithExpr_eq_zero_iff`, `evalExpr_natFormulaToArithExpr_eq_zero_iff`:
  translation of first-order Peano arithmetic terms and formulas into `ArithExpr` over
  `ConcreteSymbol` via Gödel's `β`-function.
- `masterExpr`, `selfConstraintWitnessFn`, `primrec_selfConstraintWitnessFn`,
  `concreteGraph_selfConstraintWitness_eq`: construction of the parameterized master equation
  whose substitution at `n` graphs `glyphString (pixelGlyphs bitmaps) τ` whenever
  `partrecEnum n 0 = Part.some (concreteGodelEquiv τ)`.
- `concreteGlyphedNotion_isSelfConstrained`, `exists_selfGraphing_concrete`,
  `exists_selfGraphing_plusBitmap`: self-constraint and existence of self-graphing equations in
  the concrete context.

## Source correspondence

- `Alexander_ACMS2024.tex` (`arXiv:2504.00006v1`, Section 5):
  - Lines 587–616: `discreteHaltingPixelPred`, `exists_halting_step_iff`, and the master equation
    specification (`masterExpr`).
  - Lines 617–685: `betaRemExpr`, `natTermToArithExpr`, `natFormulaToArithExpr`, and
    `evalExpr_natFormulaToArithExpr_eq_zero_iff`.
  - Lines 686–703: `selfConstraintWitnessFn`, `primrec_selfConstraintWitnessFn`,
    `concreteGlyphedNotion_isSelfConstrained`, and `exists_selfGraphing_concrete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00006

/-! ### Discrete Halting and Pixel Membership Predicate -/

/-- The `6`-ary relation `discreteHaltingPixelPred bitmaps n a b c d e` asserting that the `n`-th
partial computable program on input `0` halts for the first time at step `a + 1` with output `b`,
and pixel `(d, e) ∈ {0, …, 99}²` belongs to `bitmaps ((concreteGodelEquiv.symm b)[c])`. -/
def discreteHaltingPixelPred
    (bitmaps : ConcreteSymbol → Finset Pixel100) (n a b c d e : ℕ) : Prop :=
  Nat.Partrec.Code.evaln (a + 1) (Nat.Partrec.Code.ofNatCode n) 0 = some b ∧
    Nat.Partrec.Code.evaln a (Nat.Partrec.Code.ofNatCode n) 0 = none ∧
    ∃ (hc : c < (concreteGodelEquiv.symm b).length) (hd : d < 100) (he : e < 100),
      (⟨d, hd⟩, ⟨e, he⟩) ∈ bitmaps ((concreteGodelEquiv.symm b)[c])

/-- Definitional unfolding of `discreteHaltingPixelPred`. -/
theorem discreteHaltingPixelPred_def
    (bitmaps : ConcreteSymbol → Finset Pixel100) (n a b c d e : ℕ) :
    discreteHaltingPixelPred bitmaps n a b c d e ↔
      Nat.Partrec.Code.evaln (a + 1) (Nat.Partrec.Code.ofNatCode n) 0 = some b ∧
        Nat.Partrec.Code.evaln a (Nat.Partrec.Code.ofNatCode n) 0 = none ∧
        ∃ (hc : c < (concreteGodelEquiv.symm b).length) (hd : d < 100) (he : e < 100),
          (⟨d, hd⟩, ⟨e, he⟩) ∈ bitmaps ((concreteGodelEquiv.symm b)[c]) :=
  Iff.rfl

private def toFin100 (k : ℕ) : Fin 100 :=
  if hk : k < 100 then ⟨k, hk⟩ else 0

private theorem primrec_toFin100 : Primrec toFin100 := by
  refine Primrec.fin_val_iff.1 ?_
  have hval : (fun k : ℕ ↦ (toFin100 k).1) = fun k : ℕ ↦ if k < 100 then k else 0 := by
    funext k
    simp only [toFin100]
    split_ifs <;> rfl
  rw [hval]
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 100))
    Primrec.id (Primrec.const 0)

private def symbolPixelPred
    (bitmaps : ConcreteSymbol → Finset Pixel100)
    (p : Option ConcreteSymbol × Fin 100 × Fin 100) : Prop :=
  match p.1 with
  | none => False
  | some s => (p.2.1, p.2.2) ∈ bitmaps s

private theorem primrecPred_symbolPixelPred
    (bitmaps : ConcreteSymbol → Finset Pixel100) :
    PrimrecPred (symbolPixelPred bitmaps) := by
  let f : Option ConcreteSymbol × Fin 100 × Fin 100 → Bool := fun p ↦
    match p.1 with
    | none => false
    | some s => decide ((p.2.1, p.2.2) ∈ bitmaps s)
  refine (Primrec.eq.comp (Primrec.dom_finite f) (Primrec.const true)).of_eq fun p ↦ ?_
  rcases p with ⟨_ | s, d, e⟩ <;> simp [f, symbolPixelPred]

private theorem pixelMembership_iff_symbolPixelPred
    (bitmaps : ConcreteSymbol → Finset Pixel100) (b c d e : ℕ) :
    (∃ (hc : c < (concreteGodelEquiv.symm b).length) (hd : d < 100) (he : e < 100),
        (⟨d, hd⟩, ⟨e, he⟩) ∈ bitmaps ((concreteGodelEquiv.symm b)[c])) ↔
      d < 100 ∧ e < 100 ∧
        symbolPixelPred bitmaps ((concreteGodelEquiv.symm b)[c]?, toFin100 d, toFin100 e) := by
  constructor
  · rintro ⟨hc, hd, he, hmem⟩
    refine ⟨hd, he, ?_⟩
    simp [symbolPixelPred, List.getElem?_eq_getElem hc, toFin100, hd, he, hmem]
  · rintro ⟨hd, he, hsym⟩
    rcases hget : (concreteGodelEquiv.symm b)[c]? with _ | s
    · simp [symbolPixelPred, hget] at hsym
    · obtain ⟨hc, hseq⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [symbolPixelPred, hget, toFin100, hd, he, ↓reduceDIte] at hsym
      exact ⟨hc, hd, he, hseq.symm ▸ hsym⟩

/-- The `6`-ary predicate `discreteHaltingPixelPred bitmaps` is primitive recursive. -/
theorem primrecPred_discreteHaltingPixelPred
    (bitmaps : ConcreteSymbol → Finset Pixel100) :
    PrimrecPred fun v : List.Vector ℕ 6 ↦
      discreteHaltingPixelPred bitmaps
        (v.get 0) (v.get 1) (v.get 2) (v.get 3) (v.get 4) (v.get 5) := by
  have hv0 : Primrec fun v : List.Vector ℕ 6 ↦ v.get 0 :=
    Primrec.vector_get.comp Primrec.id (Primrec.const 0)
  have hv1 : Primrec fun v : List.Vector ℕ 6 ↦ v.get 1 :=
    Primrec.vector_get.comp Primrec.id (Primrec.const 1)
  have hv2 : Primrec fun v : List.Vector ℕ 6 ↦ v.get 2 :=
    Primrec.vector_get.comp Primrec.id (Primrec.const 2)
  have hv3 : Primrec fun v : List.Vector ℕ 6 ↦ v.get 3 :=
    Primrec.vector_get.comp Primrec.id (Primrec.const 3)
  have hv4 : Primrec fun v : List.Vector ℕ 6 ↦ v.get 4 :=
    Primrec.vector_get.comp Primrec.id (Primrec.const 4)
  have hv5 : Primrec fun v : List.Vector ℕ 6 ↦ v.get 5 :=
    Primrec.vector_get.comp Primrec.id (Primrec.const 5)
  have hcode : Primrec fun v : List.Vector ℕ 6 ↦ Nat.Partrec.Code.ofNatCode (v.get 0) :=
    (Primrec.ofNat Nat.Partrec.Code).comp hv0
  have heval1 : Primrec fun v : List.Vector ℕ 6 ↦
      Nat.Partrec.Code.evaln (v.get 1 + 1) (Nat.Partrec.Code.ofNatCode (v.get 0)) 0 :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.succ.comp hv1).pair hcode).pair (Primrec.const 0))
  have heval0 : Primrec fun v : List.Vector ℕ 6 ↦
      Nat.Partrec.Code.evaln (v.get 1) (Nat.Partrec.Code.ofNatCode (v.get 0)) 0 :=
    Nat.Partrec.Code.primrec_evaln.comp ((hv1.pair hcode).pair (Primrec.const 0))
  have hp1 : PrimrecPred fun v : List.Vector ℕ 6 ↦
      Nat.Partrec.Code.evaln (v.get 1 + 1) (Nat.Partrec.Code.ofNatCode (v.get 0)) 0 =
        some (v.get 2) :=
    Primrec.eq.comp heval1 (Primrec.option_some.comp hv2)
  have hp2 : PrimrecPred fun v : List.Vector ℕ 6 ↦
      Nat.Partrec.Code.evaln (v.get 1) (Nat.Partrec.Code.ofNatCode (v.get 0)) 0 = none :=
    Primrec.eq.comp heval0 (Primrec.const none)
  have hd100 : PrimrecPred fun v : List.Vector ℕ 6 ↦ v.get 4 < 100 :=
    Primrec.nat_lt.comp hv4 (Primrec.const 100)
  have he100 : PrimrecPred fun v : List.Vector ℕ 6 ↦ v.get 5 < 100 :=
    Primrec.nat_lt.comp hv5 (Primrec.const 100)
  have hgetSym : Primrec fun v : List.Vector ℕ 6 ↦
      (concreteGodelEquiv.symm (v.get 2))[v.get 3]? :=
    Primrec.list_getElem?.comp (primrec_concreteGodelEquiv_symm.comp hv2) hv3
  have hsymPred : PrimrecPred fun v : List.Vector ℕ 6 ↦
      symbolPixelPred bitmaps
        ((concreteGodelEquiv.symm (v.get 2))[v.get 3]?,
          toFin100 (v.get 4), toFin100 (v.get 5)) :=
    (primrecPred_symbolPixelPred bitmaps).comp
      (hgetSym.pair ((primrec_toFin100.comp hv4).pair (primrec_toFin100.comp hv5)))
  refine (hp1.and (hp2.and (hd100.and (he100.and hsymPred)))).of_eq fun v ↦ ?_
  simp only [discreteHaltingPixelPred, pixelMembership_iff_symbolPixelPred]

/-- The `n`-th partial computable program on input `0` evaluates to `Part.some b` if and only if
there exists a first step `a + 1` at which `evaln (a + 1) (ofNatCode n) 0 = some b` while
`evaln a (ofNatCode n) 0 = none`. -/
theorem exists_halting_step_iff (n b : ℕ) :
    (∃ a : ℕ, Nat.Partrec.Code.evaln (a + 1) (Nat.Partrec.Code.ofNatCode n) 0 = some b ∧
      Nat.Partrec.Code.evaln a (Nat.Partrec.Code.ofNatCode n) 0 = none) ↔
      partrecEnum n 0 = Part.some b := by
  classical
  let c := Nat.Partrec.Code.ofNatCode n
  rw [partrecEnum_def, Part.eq_some_iff]
  change (∃ a : ℕ, Nat.Partrec.Code.evaln (a + 1) c 0 = some b ∧
    Nat.Partrec.Code.evaln a c 0 = none) ↔ b ∈ Nat.Partrec.Code.eval c 0
  constructor
  · rintro ⟨a, ha1, _⟩
    exact Nat.Partrec.Code.evaln_sound ha1
  · intro hb
    have hex : ∃ k : ℕ, b ∈ Nat.Partrec.Code.evaln k c 0 :=
      Nat.Partrec.Code.evaln_complete.mp hb
    let k₀ : ℕ := Nat.find hex
    have hk₀_mem : b ∈ Nat.Partrec.Code.evaln k₀ c 0 := Nat.find_spec hex
    have hk₀_pos : 0 < k₀ := Nat.Partrec.Code.evaln_bound hk₀_mem
    let a : ℕ := k₀ - 1
    have ha_succ : a + 1 = k₀ := Nat.succ_pred_eq_of_pos hk₀_pos
    have ha_lt : a < k₀ := Nat.sub_lt hk₀_pos Nat.zero_lt_one
    refine ⟨a, ?_, ?_⟩
    · rw [ha_succ]
      exact hk₀_mem
    · rcases hprev : Nat.Partrec.Code.evaln a c 0 with _ | b'
      · rfl
      · exfalso
        have hb'_mem : b' ∈ Nat.Partrec.Code.evaln a c 0 := hprev
        have hb'_k₀ : b' ∈ Nat.Partrec.Code.evaln k₀ c 0 :=
          Nat.Partrec.Code.evaln_mono (Nat.le_of_lt ha_lt) hb'_mem
        have hb'_eq : b' = b := Option.some.inj (hb'_k₀.symm.trans hk₀_mem)
        subst hb'_eq
        exact Nat.find_min hex ha_lt hb'_mem

/-! ### Disjoint Variables and Translation of `NatTerm` and `NatFormula` -/

/-- Free witness variable `a` (`Fin 26` index `0`). -/
def varA : Fin 26 := ⟨0, by omega⟩

/-- Free witness variable `b` (`Fin 26` index `1`). -/
def varB : Fin 26 := ⟨1, by omega⟩

/-- Free witness variable `c` (`Fin 26` index `2`). -/
def varC : Fin 26 := ⟨2, by omega⟩

/-- Free witness variable `d` (`Fin 26` index `3`). -/
def varD : Fin 26 := ⟨3, by omega⟩

/-- Free witness variable `e` (`Fin 26` index `4`). -/
def varE : Fin 26 := ⟨4, by omega⟩

/-- Free parameter variable `n` (`Fin 26` index `13`). -/
def varN : Fin 26 := ⟨13, by omega⟩

/-- Plane horizontal coordinate variable `x` (`Fin 26` index `23`). -/
def varX : Fin 26 := ⟨23, by omega⟩

/-- Plane vertical coordinate variable `y` (`Fin 26` index `24`). -/
def varY : Fin 26 := ⟨24, by omega⟩

/-- Internal term-output register variable (`Fin 26` index `10`). -/
def varOut : Fin 26 := ⟨10, by omega⟩

/-- First internal term-scratch variable (`Fin 26` index `14`). -/
def varW₁ : Fin 26 := ⟨14, by omega⟩

/-- Second internal term-scratch variable (`Fin 26` index `15`). -/
def varW₂ : Fin 26 := ⟨15, by omega⟩

/-- Internal Euclidean-quotient variable (`Fin 26` index `16`). -/
def varQ : Fin 26 := ⟨16, by omega⟩

/-- Internal Euclidean-remainder variable (`Fin 26` index `17`). -/
def varR : Fin 26 := ⟨17, by omega⟩

/-- Next-state Gödel `β`-parameter `u'` (`Fin 26` index `18`). -/
def varU' : Fin 26 := ⟨18, by omega⟩

/-- Next-state Gödel `β`-parameter `v'` (`Fin 26` index `19`). -/
def varV' : Fin 26 := ⟨19, by omega⟩

/-- Current Gödel `β`-parameter `u` (`Fin 26` index `20`). -/
def varU : Fin 26 := ⟨20, by omega⟩

/-- Current Gödel `β`-parameter `v` (`Fin 26` index `21`). -/
def varV : Fin 26 := ⟨21, by omega⟩

/-- Arithmetic expression encoding Euclidean remainder equality `u % ((i + 1) * v + 1) = z`
via `∃ q r : ℕ, u = q * ((i + 1) * v + 1) + r ∧ r + 1 ≤ (i + 1) * v + 1 ∧ r = z`. -/
def betaRemExpr (uE vE iE zE : ArithExpr) : ArithExpr :=
  exExpr varQ (exExpr varR
    (andExpr
      (andExpr
        (.binOp .sub uE
          (.binOp .add
            (.binOp .mul (.var varQ)
              (.binOp .add (.binOp .mul (.binOp .add iE (.natLit 1)) vE) (.natLit 1)))
            (.var varR)))
        (leExpr
          (.binOp .add (.var varR) (.natLit 1))
          (.binOp .add (.binOp .mul (.binOp .add iE (.natLit 1)) vE) (.natLit 1))))
      (.binOp .sub (.var varR) zE)))

private theorem evalExpr_betaRemExpr_eq_zero_iff
    (env : Fin 26 → ℝ) (uE vE iE zE : ArithExpr) {u v i z : ℕ}
    (hu : ∀ q r : ℕ,
      evalExpr (Function.update (Function.update env varQ (q : ℝ)) varR (r : ℝ)) uE = (u : ℝ))
    (hv : ∀ q r : ℕ,
      evalExpr (Function.update (Function.update env varQ (q : ℝ)) varR (r : ℝ)) vE = (v : ℝ))
    (hi : ∀ q r : ℕ,
      evalExpr (Function.update (Function.update env varQ (q : ℝ)) varR (r : ℝ)) iE = (i : ℝ))
    (hz : ∀ q r : ℕ,
      evalExpr (Function.update (Function.update env varQ (q : ℝ)) varR (r : ℝ)) zE = (z : ℝ)) :
    evalExpr env (betaRemExpr uE vE iE zE) = 0 ↔ u % ((i + 1) * v + 1) = z := by
  have hqr : varQ ≠ varR := by decide
  simp only [betaRemExpr, evalExpr_ex_gadget_eq_zero_iff, evalExpr_and_gadget_eq_zero_iff,
    evalExpr_sub_eq_zero_iff, evalExpr_le_gadget_eq_zero_iff, evalExpr_add, evalExpr_mul,
    evalExpr_var, evalExpr_natLit, Nat.cast_one]
  constructor
  · rintro ⟨q, r, ⟨hdiv, hlt⟩, hr⟩
    rw [hu q r, hv q r, hi q r] at hdiv
    rw [hv q r, hi q r] at hlt
    rw [hz q r] at hr
    simp only [Function.update_of_ne hqr, Function.update_self] at hdiv hlt hr
    have hdivN : u = q * ((i + 1) * v + 1) + r := by exact_mod_cast hdiv
    have hltN : r < (i + 1) * v + 1 := by
      have : r + 1 ≤ (i + 1) * v + 1 := by exact_mod_cast hlt
      omega
    have hrN : r = z := by exact_mod_cast hr
    subst hrN
    rw [hdivN, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hltN]
  · intro hmod
    let B := (i + 1) * v + 1
    refine ⟨u / B, z, ⟨?_, ?_⟩, ?_⟩
    · rw [hu (u / B) z, hv (u / B) z, hi (u / B) z]
      simp only [Function.update_of_ne hqr, Function.update_self]
      have hdivN : u = u / B * B + z := by
        rw [← hmod, Nat.mul_comm]
        exact (Nat.div_add_mod u B).symm
      exact_mod_cast hdivN
    · rw [hv (u / B) z, hi (u / B) z]
      simp only [Function.update_self]
      have hltN : z + 1 ≤ B := by
        rw [← hmod]
        exact Nat.succ_le_of_lt (Nat.mod_lt u (Nat.succ_pos _))
      exact_mod_cast hltN
    · rw [hz (u / B) z]
      simp only [Function.update_self]

/-- Translation of a `NatTerm` into an `ArithExpr` placing the evaluated term value in `varOut`
with respect to the `β`-sequence environment `i ↦ u % ((i + 1) * v + 1)` stored in `(varU, varV)`.
-/
def natTermToArithExpr : NatTerm → ArithExpr
  | .var i => betaRemExpr (.var varU) (.var varV) (.natLit i) (.var varOut)
  | .const n => .binOp .sub (.var varOut) (.natLit n)
  | .add t₁ t₂ =>
      exExpr varW₁ (exExpr varW₂
        (andExpr
          (andExpr
            (exExpr varOut
              (andExpr (natTermToArithExpr t₁) (.binOp .sub (.var varW₁) (.var varOut))))
            (exExpr varOut
              (andExpr (natTermToArithExpr t₂) (.binOp .sub (.var varW₂) (.var varOut)))))
          (.binOp .sub (.var varOut) (.binOp .add (.var varW₁) (.var varW₂)))))
  | .mul t₁ t₂ =>
      exExpr varW₁ (exExpr varW₂
        (andExpr
          (andExpr
            (exExpr varOut
              (andExpr (natTermToArithExpr t₁) (.binOp .sub (.var varW₁) (.var varOut))))
            (exExpr varOut
              (andExpr (natTermToArithExpr t₂) (.binOp .sub (.var varW₂) (.var varOut)))))
          (.binOp .sub (.var varOut) (.binOp .mul (.var varW₁) (.var varW₂)))))

/-- `natTermToArithExpr t` evaluates to `0` if and only if `env varOut` equals the natural number
`t.eval (fun i ↦ u % ((i + 1) * v + 1))`. -/
theorem evalExpr_natTermToArithExpr_eq_zero_iff
    (env : Fin 26 → ℝ) (t : NatTerm) {u v : ℕ}
    (hu : env varU = (u : ℝ)) (hv : env varV = (v : ℝ)) :
    evalExpr env (natTermToArithExpr t) = 0 ↔
      env varOut = ((t.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
  induction t generalizing env with
  | var i =>
      simp only [natTermToArithExpr, NatTerm.eval_var]
      constructor
      · intro hbeta
        have hqr : varQ ≠ varR := by decide
        have h1 : varU ≠ varR ∧ varU ≠ varQ := by decide
        have h2 : varV ≠ varR ∧ varV ≠ varQ := by decide
        have h3 : varOut ≠ varR ∧ varOut ≠ varQ := by decide
        simp only [betaRemExpr, evalExpr_ex_gadget_eq_zero_iff, evalExpr_and_gadget_eq_zero_iff,
          evalExpr_sub_eq_zero_iff, evalExpr_le_gadget_eq_zero_iff, evalExpr_add, evalExpr_mul,
          evalExpr_var, evalExpr_natLit, Nat.cast_one] at hbeta
        rcases hbeta with ⟨q, r, ⟨hdiv, hlt⟩, hr⟩
        simp only [Function.update_of_ne h1.1, Function.update_of_ne h1.2, hu,
          Function.update_of_ne h2.1, Function.update_of_ne h2.2, hv,
          Function.update_of_ne hqr, Function.update_self] at hdiv hlt
        simp only [Function.update_of_ne h3.1, Function.update_of_ne h3.2,
          Function.update_self] at hr
        have hdivN : u = q * ((i + 1) * v + 1) + r := by exact_mod_cast hdiv
        have hltN : r < (i + 1) * v + 1 := by
          have : r + 1 ≤ (i + 1) * v + 1 := by exact_mod_cast hlt
          omega
        have hrem : u % ((i + 1) * v + 1) = r := by
          rw [hdivN, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hltN]
        rw [hrem, hr]
      · intro hout
        have h1 : varU ≠ varR ∧ varU ≠ varQ := by decide
        have h2 : varV ≠ varR ∧ varV ≠ varQ := by decide
        have h3 : varOut ≠ varR ∧ varOut ≠ varQ := by decide
        refine (evalExpr_betaRemExpr_eq_zero_iff env (.var varU) (.var varV) (.natLit i)
          (.var varOut) (u := u) (v := v) (i := i) (z := u % ((i + 1) * v + 1))
          ?_ ?_ ?_ ?_).mpr rfl
        · intro q r
          simp only [evalExpr_var, Function.update_of_ne h1.1, Function.update_of_ne h1.2, hu]
        · intro q r
          simp only [evalExpr_var, Function.update_of_ne h2.1, Function.update_of_ne h2.2, hv]
        · intro q r
          simp
        · intro q r
          simp only [evalExpr_var, Function.update_of_ne h3.1, Function.update_of_ne h3.2, hout]
  | const n =>
      simp only [natTermToArithExpr, evalExpr_sub_eq_zero_iff, evalExpr_var, evalExpr_natLit,
        NatTerm.eval_const]
  | add t₁ t₂ ih₁ ih₂ =>
      have hw12 : varW₁ ≠ varW₂ := by decide
      have huw : varU ≠ varW₂ ∧ varU ≠ varW₁ := by decide
      have hvw : varV ≠ varW₂ ∧ varV ≠ varW₁ := by decide
      have houtw : varOut ≠ varW₂ ∧ varOut ≠ varW₁ := by decide
      have huo : varU ≠ varOut := by decide
      have hvo : varV ≠ varOut := by decide
      have hw1o : varW₁ ≠ varOut := by decide
      have hw2o : varW₂ ≠ varOut := by decide
      simp only [natTermToArithExpr, evalExpr_ex_gadget_eq_zero_iff,
        evalExpr_and_gadget_eq_zero_iff, evalExpr_sub_eq_zero_iff, evalExpr_add, evalExpr_var,
        NatTerm.eval_add, Nat.cast_add]
      constructor
      · rintro ⟨w₁, w₂, ⟨⟨z₁, hz₁, hw1z⟩, ⟨z₂, hz₂, hw2z⟩⟩, hout⟩
        let E := Function.update (Function.update env varW₁ (w₁ : ℝ)) varW₂ (w₂ : ℝ)
        have hEu : E varU = (u : ℝ) := by
          simp [E, Function.update_of_ne huw.1, Function.update_of_ne huw.2, hu]
        have hEv : E varV = (v : ℝ) := by
          simp [E, Function.update_of_ne hvw.1, Function.update_of_ne hvw.2, hv]
        have h1 : (z₁ : ℝ) = ((t₁.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          have := (ih₁ (Function.update E varOut (z₁ : ℝ))
            (by simp [Function.update_of_ne huo, hEu])
            (by simp [Function.update_of_ne hvo, hEv])).mp hz₁
          simpa using this
        have h2 : (z₂ : ℝ) = ((t₂.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          have := (ih₂ (Function.update E varOut (z₂ : ℝ))
            (by simp [Function.update_of_ne huo, hEu])
            (by simp [Function.update_of_ne hvo, hEv])).mp hz₂
          simpa using this
        simp only [Function.update_of_ne hw1o, Function.update_of_ne hw12, Function.update_self,
          Function.update_of_ne hw2o, Function.update_of_ne houtw.1,
          Function.update_of_ne houtw.2] at hw1z hw2z hout
        rw [hout, hw1z, hw2z, h1, h2]
      · intro hout
        let v₁ := t₁.eval fun i ↦ u % ((i + 1) * v + 1)
        let v₂ := t₂.eval fun i ↦ u % ((i + 1) * v + 1)
        refine ⟨v₁, v₂, ⟨⟨v₁, ?_, ?_⟩, ⟨v₂, ?_, ?_⟩⟩, ?_⟩
        · refine (ih₁ _ ?_ ?_).mpr (by simp [v₁])
          · simp [Function.update_of_ne huo, Function.update_of_ne huw.1,
              Function.update_of_ne huw.2, hu]
          · simp [Function.update_of_ne hvo, Function.update_of_ne hvw.1,
              Function.update_of_ne hvw.2, hv]
        · simp [Function.update_of_ne hw1o, Function.update_of_ne hw12]
        · refine (ih₂ _ ?_ ?_).mpr (by simp [v₂])
          · simp [Function.update_of_ne huo, Function.update_of_ne huw.1,
              Function.update_of_ne huw.2, hu]
          · simp [Function.update_of_ne hvo, Function.update_of_ne hvw.1,
              Function.update_of_ne hvw.2, hv]
        · simp [Function.update_of_ne hw2o]
        · simp [Function.update_of_ne houtw.1, Function.update_of_ne houtw.2,
            Function.update_of_ne hw12, hout, v₁, v₂]
  | mul t₁ t₂ ih₁ ih₂ =>
      have hw12 : varW₁ ≠ varW₂ := by decide
      have huw : varU ≠ varW₂ ∧ varU ≠ varW₁ := by decide
      have hvw : varV ≠ varW₂ ∧ varV ≠ varW₁ := by decide
      have houtw : varOut ≠ varW₂ ∧ varOut ≠ varW₁ := by decide
      have huo : varU ≠ varOut := by decide
      have hvo : varV ≠ varOut := by decide
      have hw1o : varW₁ ≠ varOut := by decide
      have hw2o : varW₂ ≠ varOut := by decide
      simp only [natTermToArithExpr, evalExpr_ex_gadget_eq_zero_iff,
        evalExpr_and_gadget_eq_zero_iff, evalExpr_sub_eq_zero_iff, evalExpr_mul, evalExpr_var,
        NatTerm.eval_mul, Nat.cast_mul]
      constructor
      · rintro ⟨w₁, w₂, ⟨⟨z₁, hz₁, hw1z⟩, ⟨z₂, hz₂, hw2z⟩⟩, hout⟩
        let E := Function.update (Function.update env varW₁ (w₁ : ℝ)) varW₂ (w₂ : ℝ)
        have hEu : E varU = (u : ℝ) := by
          simp [E, Function.update_of_ne huw.1, Function.update_of_ne huw.2, hu]
        have hEv : E varV = (v : ℝ) := by
          simp [E, Function.update_of_ne hvw.1, Function.update_of_ne hvw.2, hv]
        have h1 : (z₁ : ℝ) = ((t₁.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          have := (ih₁ (Function.update E varOut (z₁ : ℝ))
            (by simp [Function.update_of_ne huo, hEu])
            (by simp [Function.update_of_ne hvo, hEv])).mp hz₁
          simpa using this
        have h2 : (z₂ : ℝ) = ((t₂.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          have := (ih₂ (Function.update E varOut (z₂ : ℝ))
            (by simp [Function.update_of_ne huo, hEu])
            (by simp [Function.update_of_ne hvo, hEv])).mp hz₂
          simpa using this
        simp only [Function.update_of_ne hw1o, Function.update_of_ne hw12, Function.update_self,
          Function.update_of_ne hw2o, Function.update_of_ne houtw.1,
          Function.update_of_ne houtw.2] at hw1z hw2z hout
        rw [hout, hw1z, hw2z, h1, h2]
      · intro hout
        let v₁ := t₁.eval fun i ↦ u % ((i + 1) * v + 1)
        let v₂ := t₂.eval fun i ↦ u % ((i + 1) * v + 1)
        refine ⟨v₁, v₂, ⟨⟨v₁, ?_, ?_⟩, ⟨v₂, ?_, ?_⟩⟩, ?_⟩
        · refine (ih₁ _ ?_ ?_).mpr (by simp [v₁])
          · simp [Function.update_of_ne huo, Function.update_of_ne huw.1,
              Function.update_of_ne huw.2, hu]
          · simp [Function.update_of_ne hvo, Function.update_of_ne hvw.1,
              Function.update_of_ne hvw.2, hv]
        · simp [Function.update_of_ne hw1o, Function.update_of_ne hw12]
        · refine (ih₂ _ ?_ ?_).mpr (by simp [v₂])
          · simp [Function.update_of_ne huo, Function.update_of_ne huw.1,
              Function.update_of_ne huw.2, hu]
          · simp [Function.update_of_ne hvo, Function.update_of_ne hvw.1,
              Function.update_of_ne hvw.2, hv]
        · simp [Function.update_of_ne hw2o]
        · simp [Function.update_of_ne houtw.1, Function.update_of_ne houtw.2,
            Function.update_of_ne hw12, hout, v₁, v₂]

/-- Conjunction asserting that `(varU', varV')` agrees with `(varU, varV)` on all `β`-sequence
indices `i < bound` with `i ≠ skip`. -/
def preserveBetaUpTo (skip : ℕ) : ℕ → ArithExpr
  | 0 => .natLit 0
  | k + 1 =>
      let prev := preserveBetaUpTo skip k
      if k = skip then prev
      else
        andExpr prev
          (exExpr varOut
            (andExpr
              (betaRemExpr (.var varU) (.var varV) (.natLit k) (.var varOut))
              (betaRemExpr (.var varU') (.var varV') (.natLit k) (.var varOut))))

private theorem evalExpr_preserveBetaUpTo_eq_zero_iff
    (env : Fin 26 → ℝ) (skip bound : ℕ) {u v u' v' : ℕ}
    (hu : env varU = (u : ℝ)) (hv : env varV = (v : ℝ))
    (hu' : env varU' = (u' : ℝ)) (hv' : env varV' = (v' : ℝ)) :
    evalExpr env (preserveBetaUpTo skip bound) = 0 ↔
      ∀ i < bound, i ≠ skip → u' % ((i + 1) * v' + 1) = u % ((i + 1) * v + 1) := by
  have h1 : varU ≠ varR ∧ varU ≠ varQ ∧ varU ≠ varOut := by decide
  have h2 : varV ≠ varR ∧ varV ≠ varQ ∧ varV ≠ varOut := by decide
  have h3 : varU' ≠ varR ∧ varU' ≠ varQ ∧ varU' ≠ varOut := by decide
  have h4 : varV' ≠ varR ∧ varV' ≠ varQ ∧ varV' ≠ varOut := by decide
  have h5 : varOut ≠ varR ∧ varOut ≠ varQ := by decide
  induction bound with
  | zero =>
      simp [preserveBetaUpTo]
  | succ k ih =>
      simp only [preserveBetaUpTo]
      split_ifs with hk
      · simp only [ih]
        constructor
        · intro hall i hi hne
          have hik : i < k := by omega
          exact hall i hik hne
        · intro hall i hi hne
          exact hall i (Nat.lt_succ_of_lt hi) hne
      · simp only [evalExpr_and_gadget_eq_zero_iff, evalExpr_ex_gadget_eq_zero_iff, ih]
        have hstep : (∃ z : ℕ,
            evalExpr (Function.update env varOut (z : ℝ))
              (betaRemExpr (.var varU) (.var varV) (.natLit k) (.var varOut)) = 0 ∧
            evalExpr (Function.update env varOut (z : ℝ))
              (betaRemExpr (.var varU') (.var varV') (.natLit k) (.var varOut)) = 0) ↔
            u' % ((k + 1) * v' + 1) = u % ((k + 1) * v + 1) := by
          constructor
          · rintro ⟨z, hz1, hz2⟩
            have hb1 := (evalExpr_betaRemExpr_eq_zero_iff
              (Function.update env varOut (z : ℝ)) (.var varU) (.var varV) (.natLit k)
              (.var varOut) (u := u) (v := v) (i := k) (z := z)
              (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h1.1,
                Function.update_of_ne h1.2.1, Function.update_of_ne h1.2.2, hu])
              (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h2.1,
                Function.update_of_ne h2.2.1, Function.update_of_ne h2.2.2, hv])
              (fun _ _ ↦ by simp)
              (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h5.1,
                Function.update_of_ne h5.2, Function.update_self])).mp hz1
            have hb2 := (evalExpr_betaRemExpr_eq_zero_iff
              (Function.update env varOut (z : ℝ)) (.var varU') (.var varV') (.natLit k)
              (.var varOut) (u := u') (v := v') (i := k) (z := z)
              (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h3.1,
                Function.update_of_ne h3.2.1, Function.update_of_ne h3.2.2, hu'])
              (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h4.1,
                Function.update_of_ne h4.2.1, Function.update_of_ne h4.2.2, hv'])
              (fun _ _ ↦ by simp)
              (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h5.1,
                Function.update_of_ne h5.2, Function.update_self])).mp hz2
            exact hb2.trans hb1.symm
          · intro heq
            let z := u % ((k + 1) * v + 1)
            refine ⟨z, ?_, ?_⟩
            · refine (evalExpr_betaRemExpr_eq_zero_iff
                (Function.update env varOut (z : ℝ)) (.var varU) (.var varV) (.natLit k)
                (.var varOut) (u := u) (v := v) (i := k) (z := z)
                (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h1.1,
                  Function.update_of_ne h1.2.1, Function.update_of_ne h1.2.2, hu])
                (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h2.1,
                  Function.update_of_ne h2.2.1, Function.update_of_ne h2.2.2, hv])
                (fun _ _ ↦ by simp)
                (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h5.1,
                  Function.update_of_ne h5.2, Function.update_self])).mpr rfl
            · refine (evalExpr_betaRemExpr_eq_zero_iff
                (Function.update env varOut (z : ℝ)) (.var varU') (.var varV') (.natLit k)
                (.var varOut) (u := u') (v := v') (i := k) (z := z)
                (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h3.1,
                  Function.update_of_ne h3.2.1, Function.update_of_ne h3.2.2, hu'])
                (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h4.1,
                  Function.update_of_ne h4.2.1, Function.update_of_ne h4.2.2, hv'])
                (fun _ _ ↦ by simp)
                (fun _ _ ↦ by simp only [evalExpr_var, Function.update_of_ne h5.1,
                  Function.update_of_ne h5.2, Function.update_self])).mpr heq
        rw [hstep]
        constructor
        · rintro ⟨hall, hlast⟩ i hi hne
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
          · exact hall i hik hne
          · exact hlast
        · intro hall
          exact ⟨fun i hi hne ↦ hall i (Nat.lt_succ_of_lt hi) hne,
            hall k (Nat.lt_succ_self k) hk⟩

/-- Existential quantifier gadget on variable `idx` preserving `β`-sequence values up to
`maxV`. -/
def exStepToArithExpr (idx maxV : ℕ) (bodyExpr : ArithExpr) : ArithExpr :=
  exExpr varU' (exExpr varV'
    (andExpr
      (preserveBetaUpTo idx (maxV + 1))
      (exExpr varU (exExpr varV
        (andExpr
          (andExpr
            (.binOp .sub (.var varU) (.var varU'))
            (.binOp .sub (.var varV) (.var varV')))
          bodyExpr)))))

private theorem evalExpr_exStepToArithExpr_eq_zero_iff
    (env : Fin 26 → ℝ) (idx maxV : ℕ) (bodyExpr : ArithExpr)
    {P : (ℕ → ℕ) → Prop}
    (hP_congr : ∀ f g : ℕ → ℕ, (∀ i ≤ maxV, f i = g i) → (P f ↔ P g))
    (hbody : ∀ (env' : Fin 26 → ℝ) (u' v' : ℕ),
      env' varU = (u' : ℝ) → env' varV = (v' : ℝ) →
        (evalExpr env' bodyExpr = 0 ↔ P fun i ↦ u' % ((i + 1) * v' + 1)))
    {u v : ℕ} (hu : env varU = (u : ℝ)) (hv : env varV = (v : ℝ)) :
    evalExpr env (exStepToArithExpr idx maxV bodyExpr) = 0 ↔
      ∃ x : ℕ, P (Function.update (fun i ↦ u % ((i + 1) * v + 1)) idx x) := by
  have huv' : varU' ≠ varV' := by decide
  have huv : varU ≠ varV := by decide
  have huu' : varU ≠ varU' ∧ varU ≠ varV' := by decide
  have hvv' : varV ≠ varU' ∧ varV ≠ varV' := by decide
  simp only [exStepToArithExpr, evalExpr_ex_gadget_eq_zero_iff,
    evalExpr_and_gadget_eq_zero_iff, evalExpr_sub_eq_zero_iff, evalExpr_var]
  constructor
  · rintro ⟨u', v', hpres, u'', v'', ⟨hu''eq, hv''eq⟩, hbody0⟩
    let E₁ := Function.update (Function.update env varU' (u' : ℝ)) varV' (v' : ℝ)
    have hE₁u : E₁ varU = (u : ℝ) := by
      simp [E₁, Function.update_of_ne huu'.1, Function.update_of_ne huu'.2, hu]
    have hE₁v : E₁ varV = (v : ℝ) := by
      simp [E₁, Function.update_of_ne hvv'.1, Function.update_of_ne hvv'.2, hv]
    have hE₁u' : E₁ varU' = (u' : ℝ) := by simp [E₁, Function.update_of_ne huv']
    have hE₁v' : E₁ varV' = (v' : ℝ) := by simp [E₁]
    have hpres' := (evalExpr_preserveBetaUpTo_eq_zero_iff E₁ idx (maxV + 1)
      hE₁u hE₁v hE₁u' hE₁v').mp hpres
    let E₂ := Function.update (Function.update E₁ varU (u'' : ℝ)) varV (v'' : ℝ)
    simp only [Function.update_of_ne huv, Function.update_of_ne (Ne.symm hvv'.1),
      Function.update_of_ne (Ne.symm huu'.1), Function.update_of_ne huv',
      Function.update_self] at hu''eq
    simp only [Function.update_of_ne (Ne.symm hvv'.2),
      Function.update_of_ne (Ne.symm huu'.2), Function.update_self] at hv''eq
    have hu''N : u'' = u' := by exact_mod_cast hu''eq
    have hv''N : v'' = v' := by exact_mod_cast hv''eq
    rcases hu''N.symm with rfl
    rcases hv''N.symm with rfl
    have hE₂u : E₂ varU = (u' : ℝ) := by simp [E₂, Function.update_of_ne huv]
    have hE₂v : E₂ varV = (v' : ℝ) := by simp [E₂]
    have hP' : P fun i ↦ u' % ((i + 1) * v' + 1) := (hbody E₂ u' v' hE₂u hE₂v).mp hbody0
    let x := u' % ((idx + 1) * v' + 1)
    refine ⟨x, (hP_congr _ _ ?_).mp hP'⟩
    intro i hi
    by_cases hidx : i = idx
    · subst hidx
      simp [x]
    · simp only [Function.update_of_ne hidx]
      exact hpres' i (Nat.lt_succ_of_le hi) hidx
  · rintro ⟨x, hx⟩
    let βenv : ℕ → ℕ := fun i ↦ u % ((i + 1) * v + 1)
    let l : List ℕ := List.ofFn fun j : Fin (maxV + 1) ↦ Function.update βenv idx x j.1
    let w : ℕ := Nat.unbeta l
    let u' : ℕ := w.unpair.1
    let v' : ℕ := w.unpair.2
    have hagree : ∀ i ≤ maxV, u' % ((i + 1) * v' + 1) = Function.update βenv idx x i := by
      intro i hi
      have hilt : i < l.length := by
        simp only [l, List.length_ofFn]
        exact Nat.lt_succ_of_le hi
      have hbeta : Nat.beta (Nat.pair u' v') i = l[i] := by
        dsimp only [u', v']
        rw [Nat.pair_unpair]
        exact Nat.beta_unbeta_coe l ⟨i, hilt⟩
      simp only [Nat.beta, Nat.unpair_pair, l, List.getElem_ofFn] at hbeta
      exact hbeta
    let E₁ := Function.update (Function.update env varU' (u' : ℝ)) varV' (v' : ℝ)
    have hE₁u : E₁ varU = (u : ℝ) := by
      simp [E₁, Function.update_of_ne huu'.1, Function.update_of_ne huu'.2, hu]
    have hE₁v : E₁ varV = (v : ℝ) := by
      simp [E₁, Function.update_of_ne hvv'.1, Function.update_of_ne hvv'.2, hv]
    have hE₁u' : E₁ varU' = (u' : ℝ) := by simp [E₁, Function.update_of_ne huv']
    have hE₁v' : E₁ varV' = (v' : ℝ) := by simp [E₁]
    refine ⟨u', v', ?_, u', v', ⟨?_, ?_⟩, ?_⟩
    · refine (evalExpr_preserveBetaUpTo_eq_zero_iff E₁ idx (maxV + 1)
        hE₁u hE₁v hE₁u' hE₁v').mpr fun i hi hne ↦ ?_
      rw [hagree i (Nat.le_of_lt_succ hi), Function.update_of_ne hne]
    · simp only [Function.update_of_ne huv, Function.update_of_ne (Ne.symm hvv'.1),
        Function.update_of_ne (Ne.symm huu'.1), Function.update_of_ne huv',
        Function.update_self]
    · simp only [Function.update_of_ne (Ne.symm hvv'.2),
        Function.update_of_ne (Ne.symm huu'.2), Function.update_self]
    · let E₂ := Function.update (Function.update E₁ varU (u' : ℝ)) varV (v' : ℝ)
      have hE₂u : E₂ varU = (u' : ℝ) := by simp [E₂, Function.update_of_ne huv]
      have hE₂v : E₂ varV = (v' : ℝ) := by simp [E₂]
      exact (hbody E₂ u' v' hE₂u hE₂v).mpr ((hP_congr _ _ hagree).mpr hx)

/-- Translation of a `NatFormula` into an `ArithExpr` over `ConcreteSymbol` using Gödel's
`β`-sequence parameters `(varU, varV)`. -/
def natFormulaToArithExpr : NatFormula → ArithExpr
  | .eq t₁ t₂ =>
      exExpr varW₁ (exExpr varW₂
        (andExpr
          (andExpr
            (exExpr varOut
              (andExpr (natTermToArithExpr t₁) (.binOp .sub (.var varW₁) (.var varOut))))
            (exExpr varOut
              (andExpr (natTermToArithExpr t₂) (.binOp .sub (.var varW₂) (.var varOut)))))
          (.binOp .sub (.var varW₁) (.var varW₂))))
  | .le t₁ t₂ =>
      exExpr varW₁ (exExpr varW₂
        (andExpr
          (andExpr
            (exExpr varOut
              (andExpr (natTermToArithExpr t₁) (.binOp .sub (.var varW₁) (.var varOut))))
            (exExpr varOut
              (andExpr (natTermToArithExpr t₂) (.binOp .sub (.var varW₂) (.var varOut)))))
          (leExpr (.var varW₁) (.var varW₂))))
  | .not φ => notExpr (natFormulaToArithExpr φ)
  | .and φ ψ => andExpr (natFormulaToArithExpr φ) (natFormulaToArithExpr ψ)
  | .or φ ψ => .binOp .mul (natFormulaToArithExpr φ) (natFormulaToArithExpr ψ)
  | .ex idx φ => exStepToArithExpr idx φ.maxVar (natFormulaToArithExpr φ)
  | .all idx φ => notExpr (exStepToArithExpr idx φ.maxVar (notExpr (natFormulaToArithExpr φ)))

/-- `natFormulaToArithExpr φ` evaluates to `0` under `(varU ↦ u, varV ↦ v)` if and only if `φ`
holds in the Gödel `β`-sequence assignment `i ↦ u % ((i + 1) * v + 1)`. -/
theorem evalExpr_natFormulaToArithExpr_eq_zero_iff
    (env : Fin 26 → ℝ) (φ : NatFormula) {u v : ℕ}
    (hu : env varU = (u : ℝ)) (hv : env varV = (v : ℝ)) :
    evalExpr env (natFormulaToArithExpr φ) = 0 ↔
      φ.Holds fun i ↦ u % ((i + 1) * v + 1) := by
  induction φ generalizing env u v with
  | eq t₁ t₂ =>
      have hw12 : varW₁ ≠ varW₂ := by decide
      have huw : varU ≠ varW₂ ∧ varU ≠ varW₁ := by decide
      have hvw : varV ≠ varW₂ ∧ varV ≠ varW₁ := by decide
      have huo : varU ≠ varOut := by decide
      have hvo : varV ≠ varOut := by decide
      have hw1o : varW₁ ≠ varOut := by decide
      have hw2o : varW₂ ≠ varOut := by decide
      simp only [natFormulaToArithExpr, evalExpr_ex_gadget_eq_zero_iff,
        evalExpr_and_gadget_eq_zero_iff, evalExpr_sub_eq_zero_iff, evalExpr_var,
        NatFormula.holds_eq]
      constructor
      · rintro ⟨w₁, w₂, ⟨⟨z₁, hz₁, hw1z⟩, ⟨z₂, hz₂, hw2z⟩⟩, heq⟩
        let E := Function.update (Function.update env varW₁ (w₁ : ℝ)) varW₂ (w₂ : ℝ)
        have hEu : E varU = (u : ℝ) := by
          simp [E, Function.update_of_ne huw.1, Function.update_of_ne huw.2, hu]
        have hEv : E varV = (v : ℝ) := by
          simp [E, Function.update_of_ne hvw.1, Function.update_of_ne hvw.2, hv]
        have h1 : (z₁ : ℝ) = ((t₁.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          simpa using (evalExpr_natTermToArithExpr_eq_zero_iff (Function.update E varOut (z₁ : ℝ))
            t₁ (by simp [Function.update_of_ne huo, hEu])
            (by simp [Function.update_of_ne hvo, hEv])).mp hz₁
        have h2 : (z₂ : ℝ) = ((t₂.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          simpa using (evalExpr_natTermToArithExpr_eq_zero_iff (Function.update E varOut (z₂ : ℝ))
            t₂ (by simp [Function.update_of_ne huo, hEu])
            (by simp [Function.update_of_ne hvo, hEv])).mp hz₂
        simp only [Function.update_of_ne hw1o, Function.update_of_ne hw12, Function.update_self,
          Function.update_of_ne hw2o] at hw1z hw2z heq
        have hcast : ((t₁.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) =
            ((t₂.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          rw [← h1, ← hw1z, heq, hw2z, h2]
        exact Nat.cast_inj.mp hcast
      · intro heq
        let v₁ := t₁.eval fun i ↦ u % ((i + 1) * v + 1)
        let v₂ := t₂.eval fun i ↦ u % ((i + 1) * v + 1)
        refine ⟨v₁, v₂, ⟨⟨v₁, ?_, ?_⟩, ⟨v₂, ?_, ?_⟩⟩, ?_⟩
        · refine (evalExpr_natTermToArithExpr_eq_zero_iff _ t₁ (u := u) (v := v) ?_ ?_).mpr
            (by simp [v₁])
          · simp [Function.update_of_ne huo, Function.update_of_ne huw.1,
              Function.update_of_ne huw.2, hu]
          · simp [Function.update_of_ne hvo, Function.update_of_ne hvw.1,
              Function.update_of_ne hvw.2, hv]
        · simp [Function.update_of_ne hw1o, Function.update_of_ne hw12]
        · refine (evalExpr_natTermToArithExpr_eq_zero_iff _ t₂ (u := u) (v := v) ?_ ?_).mpr
            (by simp [v₂])
          · simp [Function.update_of_ne huo, Function.update_of_ne huw.1,
              Function.update_of_ne huw.2, hu]
          · simp [Function.update_of_ne hvo, Function.update_of_ne hvw.1,
              Function.update_of_ne hvw.2, hv]
        · simp [Function.update_of_ne hw2o]
        · simp [Function.update_of_ne hw12, v₁, v₂, heq]
  | le t₁ t₂ =>
      have hw12 : varW₁ ≠ varW₂ := by decide
      have huw : varU ≠ varW₂ ∧ varU ≠ varW₁ := by decide
      have hvw : varV ≠ varW₂ ∧ varV ≠ varW₁ := by decide
      have huo : varU ≠ varOut := by decide
      have hvo : varV ≠ varOut := by decide
      have hw1o : varW₁ ≠ varOut := by decide
      have hw2o : varW₂ ≠ varOut := by decide
      simp only [natFormulaToArithExpr, evalExpr_ex_gadget_eq_zero_iff,
        evalExpr_and_gadget_eq_zero_iff, evalExpr_sub_eq_zero_iff,
        evalExpr_le_gadget_eq_zero_iff, evalExpr_var, NatFormula.holds_le]
      constructor
      · rintro ⟨w₁, w₂, ⟨⟨z₁, hz₁, hw1z⟩, ⟨z₂, hz₂, hw2z⟩⟩, hle⟩
        let E := Function.update (Function.update env varW₁ (w₁ : ℝ)) varW₂ (w₂ : ℝ)
        have hEu : E varU = (u : ℝ) := by
          simp [E, Function.update_of_ne huw.1, Function.update_of_ne huw.2, hu]
        have hEv : E varV = (v : ℝ) := by
          simp [E, Function.update_of_ne hvw.1, Function.update_of_ne hvw.2, hv]
        have h1 : (z₁ : ℝ) = ((t₁.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          simpa using (evalExpr_natTermToArithExpr_eq_zero_iff (Function.update E varOut (z₁ : ℝ))
            t₁ (by simp [Function.update_of_ne huo, hEu])
            (by simp [Function.update_of_ne hvo, hEv])).mp hz₁
        have h2 : (z₂ : ℝ) = ((t₂.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          simpa using (evalExpr_natTermToArithExpr_eq_zero_iff (Function.update E varOut (z₂ : ℝ))
            t₂ (by simp [Function.update_of_ne huo, hEu])
            (by simp [Function.update_of_ne hvo, hEv])).mp hz₂
        simp only [Function.update_of_ne hw1o, Function.update_of_ne hw12, Function.update_self,
          Function.update_of_ne hw2o] at hw1z hw2z hle
        have hcast : ((t₁.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) ≤
            ((t₂.eval fun i ↦ u % ((i + 1) * v + 1) : ℕ) : ℝ) := by
          rw [← h1, ← hw1z, ← h2, ← hw2z]
          exact hle
        exact Nat.cast_le.mp hcast
      · intro hle
        let v₁ := t₁.eval fun i ↦ u % ((i + 1) * v + 1)
        let v₂ := t₂.eval fun i ↦ u % ((i + 1) * v + 1)
        refine ⟨v₁, v₂, ⟨⟨v₁, ?_, ?_⟩, ⟨v₂, ?_, ?_⟩⟩, ?_⟩
        · refine (evalExpr_natTermToArithExpr_eq_zero_iff _ t₁ (u := u) (v := v) ?_ ?_).mpr
            (by simp [v₁])
          · simp [Function.update_of_ne huo, Function.update_of_ne huw.1,
              Function.update_of_ne huw.2, hu]
          · simp [Function.update_of_ne hvo, Function.update_of_ne hvw.1,
              Function.update_of_ne hvw.2, hv]
        · simp [Function.update_of_ne hw1o, Function.update_of_ne hw12]
        · refine (evalExpr_natTermToArithExpr_eq_zero_iff _ t₂ (u := u) (v := v) ?_ ?_).mpr
            (by simp [v₂])
          · simp [Function.update_of_ne huo, Function.update_of_ne huw.1,
              Function.update_of_ne huw.2, hu]
          · simp [Function.update_of_ne hvo, Function.update_of_ne hvw.1,
              Function.update_of_ne hvw.2, hv]
        · simp [Function.update_of_ne hw2o]
        · simp only [Function.update_of_ne hw12, Function.update_self]
          exact Nat.cast_le.mpr hle
  | not φ ih =>
      simp only [natFormulaToArithExpr, evalExpr_not_gadget_eq_zero_iff, NatFormula.holds_not]
      exact not_congr (ih env hu hv)
  | and φ ψ ih₁ ih₂ =>
      simp only [natFormulaToArithExpr, evalExpr_and_gadget_eq_zero_iff, NatFormula.holds_and]
      exact and_congr (ih₁ env hu hv) (ih₂ env hu hv)
  | or φ ψ ih₁ ih₂ =>
      simp only [natFormulaToArithExpr, evalExpr_or_gadget_eq_zero_iff, NatFormula.holds_or]
      exact or_congr (ih₁ env hu hv) (ih₂ env hu hv)
  | ex idx φ ih =>
      simp only [natFormulaToArithExpr, NatFormula.holds_ex]
      exact evalExpr_exStepToArithExpr_eq_zero_iff env idx φ.maxVar (natFormulaToArithExpr φ)
        (fun _ _ h ↦ φ.holds_congr h) (fun env' u' v' hu' hv' ↦ ih env' hu' hv') hu hv
  | all idx φ ih =>
      simp only [natFormulaToArithExpr, evalExpr_not_gadget_eq_zero_iff, NatFormula.holds_all]
      have hex := evalExpr_exStepToArithExpr_eq_zero_iff env idx φ.maxVar
        (notExpr (natFormulaToArithExpr φ))
        (fun _ _ h ↦ not_congr (φ.holds_congr h))
        (fun env' u' v' hu' hv' ↦ by
          simp only [evalExpr_not_gadget_eq_zero_iff]
          exact not_congr (ih env' hu' hv'))
        hu hv
      rw [ne_eq, hex]
      simp

/-! ### Master Equation Construction and Concrete Self-Constraint -/

/-- A first-order Peano arithmetic formula defining the `6`-ary primitive recursive relation
`discreteHaltingPixelPred bitmaps` in variables `0, …, 5`. -/
noncomputable def discreteHaltingPixelFormula
    (bitmaps : ConcreteSymbol → Finset Pixel100) : NatFormula :=
  Classical.choose
    (exists_natFormula_of_primrecPred_vec (primrecPred_discreteHaltingPixelPred bitmaps))

/-- Specification of `discreteHaltingPixelFormula bitmaps` on `6`-tuples `(n, a, b, c, d, e)`. -/
theorem discreteHaltingPixelFormula_holds_iff
    (bitmaps : ConcreteSymbol → Finset Pixel100) (env : ℕ → ℕ) (n a b c d e : ℕ) :
    (discreteHaltingPixelFormula bitmaps).Holds
        (fun idx ↦ if h : idx < 6 then
          (n ::ᵥ a ::ᵥ b ::ᵥ c ::ᵥ d ::ᵥ e ::ᵥ List.Vector.nil).get ⟨idx, h⟩ else env idx) ↔
      discreteHaltingPixelPred bitmaps n a b c d e :=
  Classical.choose_spec
    (exists_natFormula_of_primrecPred_vec (primrecPred_discreteHaltingPixelPred bitmaps))
    env (n ::ᵥ a ::ᵥ b ::ᵥ c ::ᵥ d ::ᵥ e ::ᵥ List.Vector.nil)

/-- Wraps `body` inside `∃ u, ∃ v` binding `(varN, varA, varB, varC, varD, varE)` to indices
`0, 1, 2, 3, 4, 5` of the Gödel `β`-sequence `(u, v)`. -/
def betaBindSixVarsExpr (body : ArithExpr) : ArithExpr :=
  exExpr varU (exExpr varV
    (andExpr
      (andExpr
        (andExpr
          (betaRemExpr (.var varU) (.var varV) (.natLit 0) (.var varN))
          (betaRemExpr (.var varU) (.var varV) (.natLit 1) (.var varA)))
        (andExpr
          (betaRemExpr (.var varU) (.var varV) (.natLit 2) (.var varB))
          (betaRemExpr (.var varU) (.var varV) (.natLit 3) (.var varC))))
      (andExpr
        (andExpr
          (betaRemExpr (.var varU) (.var varV) (.natLit 4) (.var varD))
          (betaRemExpr (.var varU) (.var varV) (.natLit 5) (.var varE)))
        body)))

private theorem evalExpr_betaBindSixVarsExpr_eq_zero_iff
    (bitmaps : ConcreteSymbol → Finset Pixel100) (env : Fin 26 → ℝ) {n a b c d e : ℕ}
    (hn : env varN = (n : ℝ)) (ha : env varA = (a : ℝ)) (hb : env varB = (b : ℝ))
    (hc : env varC = (c : ℝ)) (hd : env varD = (d : ℝ)) (he : env varE = (e : ℝ)) :
    evalExpr env
        (betaBindSixVarsExpr (natFormulaToArithExpr (discreteHaltingPixelFormula bitmaps))) = 0 ↔
      discreteHaltingPixelPred bitmaps n a b c d e := by
  have huv : varU ≠ varV := by decide
  have huRQ : varU ≠ varR ∧ varU ≠ varQ := by decide
  have hvRQ : varV ≠ varR ∧ varV ≠ varQ := by decide
  have hnUV : varN ≠ varV ∧ varN ≠ varU ∧ varN ≠ varR ∧ varN ≠ varQ := by decide
  have haUV : varA ≠ varV ∧ varA ≠ varU ∧ varA ≠ varR ∧ varA ≠ varQ := by decide
  have hbUV : varB ≠ varV ∧ varB ≠ varU ∧ varB ≠ varR ∧ varB ≠ varQ := by decide
  have hcUV : varC ≠ varV ∧ varC ≠ varU ∧ varC ≠ varR ∧ varC ≠ varQ := by decide
  have hdUV : varD ≠ varV ∧ varD ≠ varU ∧ varD ≠ varR ∧ varD ≠ varQ := by decide
  have heUV : varE ≠ varV ∧ varE ≠ varU ∧ varE ≠ varR ∧ varE ≠ varQ := by decide
  simp only [betaBindSixVarsExpr, evalExpr_ex_gadget_eq_zero_iff, evalExpr_and_gadget_eq_zero_iff]
  constructor
  · rintro ⟨u, v, ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨⟨h4, h5⟩, hφ⟩⟩
    let E := Function.update (Function.update env varU (u : ℝ)) varV (v : ℝ)
    have hEu : E varU = (u : ℝ) := by simp [E, Function.update_of_ne huv]
    have hEv : E varV = (v : ℝ) := by simp [E]
    have hb0 : u % ((0 + 1) * v + 1) = n :=
      (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 0) (.var varN)
        (fun _ _ ↦ by simp [Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by simp [Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by simp [E, Function.update_of_ne hnUV.1, Function.update_of_ne hnUV.2.1,
          Function.update_of_ne hnUV.2.2.1, Function.update_of_ne hnUV.2.2.2, hn])).mp h0
    have hb1 : u % ((1 + 1) * v + 1) = a :=
      (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 1) (.var varA)
        (fun _ _ ↦ by simp [Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by simp [Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by simp [E, Function.update_of_ne haUV.1, Function.update_of_ne haUV.2.1,
          Function.update_of_ne haUV.2.2.1, Function.update_of_ne haUV.2.2.2, ha])).mp h1
    have hb2 : u % ((2 + 1) * v + 1) = b :=
      (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 2) (.var varB)
        (fun _ _ ↦ by simp [Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by simp [Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by simp [E, Function.update_of_ne hbUV.1, Function.update_of_ne hbUV.2.1,
          Function.update_of_ne hbUV.2.2.1, Function.update_of_ne hbUV.2.2.2, hb])).mp h2
    have hb3 : u % ((3 + 1) * v + 1) = c :=
      (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 3) (.var varC)
        (fun _ _ ↦ by simp [Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by simp [Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by simp [E, Function.update_of_ne hcUV.1, Function.update_of_ne hcUV.2.1,
          Function.update_of_ne hcUV.2.2.1, Function.update_of_ne hcUV.2.2.2, hc])).mp h3
    have hb4 : u % ((4 + 1) * v + 1) = d :=
      (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 4) (.var varD)
        (fun _ _ ↦ by simp [Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by simp [Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by simp [E, Function.update_of_ne hdUV.1, Function.update_of_ne hdUV.2.1,
          Function.update_of_ne hdUV.2.2.1, Function.update_of_ne hdUV.2.2.2, hd])).mp h4
    have hb5 : u % ((5 + 1) * v + 1) = e :=
      (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 5) (.var varE)
        (fun _ _ ↦ by simp [Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by simp [Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by simp [E, Function.update_of_ne heUV.1, Function.update_of_ne heUV.2.1,
          Function.update_of_ne heUV.2.2.1, Function.update_of_ne heUV.2.2.2, he])).mp h5
    have hholds := (evalExpr_natFormulaToArithExpr_eq_zero_iff E
      (discreteHaltingPixelFormula bitmaps) hEu hEv).mp hφ
    have hvec : (fun i ↦ u % ((i + 1) * v + 1)) =
        (fun idx ↦ if h : idx < 6 then
          (n ::ᵥ a ::ᵥ b ::ᵥ c ::ᵥ d ::ᵥ e ::ᵥ List.Vector.nil).get ⟨idx, h⟩
        else u % ((idx + 1) * v + 1)) := by
      funext idx
      rcases idx with _ | _ | _ | _ | _ | _ | idx'
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
      · exact hb4
      · exact hb5
      · simp
    rw [hvec] at hholds
    exact (discreteHaltingPixelFormula_holds_iff bitmaps _ n a b c d e).mp hholds
  · intro hpred
    let l : List ℕ := [n, a, b, c, d, e]
    let w : ℕ := Nat.unbeta l
    let u : ℕ := w.unpair.1
    let v : ℕ := w.unpair.2
    have hbeta : ∀ (i : ℕ) (hi : i < 6), u % ((i + 1) * v + 1) = l[i] := by
      intro i hi
      have hb := Nat.beta_unbeta_coe l ⟨i, hi⟩
      simp only [Nat.beta] at hb
      exact hb
    let E := Function.update (Function.update env varU (u : ℝ)) varV (v : ℝ)
    have hEu : E varU = (u : ℝ) := by simp [E, Function.update_of_ne huv]
    have hEv : E varV = (v : ℝ) := by simp [E]
    refine ⟨u, v, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · refine (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 0) (.var varN)
        (u := u) (v := v) (i := 0) (z := n)
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by
          simp only [evalExpr_var, E, Function.update_of_ne hnUV.1, Function.update_of_ne hnUV.2.1,
            Function.update_of_ne hnUV.2.2.1, Function.update_of_ne hnUV.2.2.2, hn])).mpr ?_
      exact hbeta 0 (by omega)
    · refine (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 1) (.var varA)
        (u := u) (v := v) (i := 1) (z := a)
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by
          simp only [evalExpr_var, E, Function.update_of_ne haUV.1, Function.update_of_ne haUV.2.1,
            Function.update_of_ne haUV.2.2.1, Function.update_of_ne haUV.2.2.2, ha])).mpr ?_
      exact hbeta 1 (by omega)
    · refine (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 2) (.var varB)
        (u := u) (v := v) (i := 2) (z := b)
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by
          simp only [evalExpr_var, E, Function.update_of_ne hbUV.1, Function.update_of_ne hbUV.2.1,
            Function.update_of_ne hbUV.2.2.1, Function.update_of_ne hbUV.2.2.2, hb])).mpr ?_
      exact hbeta 2 (by omega)
    · refine (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 3) (.var varC)
        (u := u) (v := v) (i := 3) (z := c)
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by
          simp only [evalExpr_var, E, Function.update_of_ne hcUV.1, Function.update_of_ne hcUV.2.1,
            Function.update_of_ne hcUV.2.2.1, Function.update_of_ne hcUV.2.2.2, hc])).mpr ?_
      exact hbeta 3 (by omega)
    · refine (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 4) (.var varD)
        (u := u) (v := v) (i := 4) (z := d)
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by
          simp only [evalExpr_var, E, Function.update_of_ne hdUV.1, Function.update_of_ne hdUV.2.1,
            Function.update_of_ne hdUV.2.2.1, Function.update_of_ne hdUV.2.2.2, hd])).mpr ?_
      exact hbeta 4 (by omega)
    · refine (evalExpr_betaRemExpr_eq_zero_iff E (.var varU) (.var varV) (.natLit 5) (.var varE)
        (u := u) (v := v) (i := 5) (z := e)
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne huRQ.1, Function.update_of_ne huRQ.2, hEu])
        (fun _ _ ↦ by
          simp only [evalExpr_var, Function.update_of_ne hvRQ.1, Function.update_of_ne hvRQ.2, hEv])
        (fun _ _ ↦ by simp)
        (fun _ _ ↦ by
          simp only [evalExpr_var, E, Function.update_of_ne heUV.1, Function.update_of_ne heUV.2.1,
            Function.update_of_ne heUV.2.2.1, Function.update_of_ne heUV.2.2.2, he])).mpr ?_
      exact hbeta 5 (by omega)
    · refine (evalExpr_natFormulaToArithExpr_eq_zero_iff E
        (discreteHaltingPixelFormula bitmaps) hEu hEv).mpr ?_
      have hholds := (discreteHaltingPixelFormula_holds_iff bitmaps
        (fun i ↦ u % ((i + 1) * v + 1)) n a b c d e).mpr hpred
      have hvec : (fun idx ↦ if h : idx < 6 then
          (n ::ᵥ a ::ᵥ b ::ᵥ c ::ᵥ d ::ᵥ e ::ᵥ List.Vector.nil).get ⟨idx, h⟩
        else u % ((idx + 1) * v + 1)) = fun i ↦ u % ((i + 1) * v + 1) := by
        funext idx
        rcases idx with _ | _ | _ | _ | _ | _ | idx'
        · exact (hbeta 0 (by omega)).symm
        · exact (hbeta 1 (by omega)).symm
        · exact (hbeta 2 (by omega)).symm
        · exact (hbeta 3 (by omega)).symm
        · exact (hbeta 4 (by omega)).symm
        · exact (hbeta 5 (by omega)).symm
        · simp
      rwa [hvec] at hholds

/-- Conjunction of the four shifted pixel-square inequalities
`d/100 ≤ x - c ∧ x - c ≤ (d + 1)/100 ∧ e/100 ≤ y ∧ y ≤ (e + 1)/100`. -/
def pixelBoxExpr : ArithExpr :=
  andExpr
    (andExpr
      (leExpr (.binOp .div (.var varD) (.natLit 100)) (.binOp .sub (.var varX) (.var varC)))
      (leExpr (.binOp .sub (.var varX) (.var varC))
        (.binOp .div (.binOp .add (.var varD) (.natLit 1)) (.natLit 100))))
    (andExpr
      (leExpr (.binOp .div (.var varE) (.natLit 100)) (.var varY))
      (leExpr (.var varY) (.binOp .div (.binOp .add (.var varE) (.natLit 1)) (.natLit 100))))

private theorem evalExpr_pixelBoxExpr_eq_zero_iff (env : Fin 26 → ℝ) :
    evalExpr env pixelBoxExpr = 0 ↔
      ((env varD / 100 ≤ env varX - env varC ∧
          env varX - env varC ≤ (env varD + 1) / 100) ∧
        (env varE / 100 ≤ env varY ∧ env varY ≤ (env varE + 1) / 100)) := by
  simp [pixelBoxExpr, evalExpr_and_gadget_eq_zero_iff, evalExpr_le_gadget_eq_zero_iff]

/-- The master arithmetic expression with free variables `varN`, `varX`, `varY` whose
zero-locus at `varN = n` equals `glyphString (pixelGlyphs bitmaps) τ` whenever
`partrecEnum n 0 = Part.some (concreteGodelEquiv τ)`. -/
noncomputable def masterExpr (bitmaps : ConcreteSymbol → Finset Pixel100) : ArithExpr :=
  exExpr varA (exExpr varB (exExpr varC (exExpr varD (exExpr varE
    (andExpr
      (betaBindSixVarsExpr (natFormulaToArithExpr (discreteHaltingPixelFormula bitmaps)))
      pixelBoxExpr)))))

/-- The total computable function `f : ℕ → ℕ` sending `n` to the Gödel number of the concrete
equation `(masterExpr bitmaps)[n ↦ n] = 0`. -/
noncomputable def selfConstraintWitnessFn
    (bitmaps : ConcreteSymbol → Finset Pixel100) (n : ℕ) : ℕ :=
  concreteGodelEquiv (renderEqn ((masterExpr bitmaps).substVar varN (.natLit n), .natLit 0))

/-- Definitional unfolding of `selfConstraintWitnessFn`. -/
theorem selfConstraintWitnessFn_def
    (bitmaps : ConcreteSymbol → Finset Pixel100) (n : ℕ) :
    selfConstraintWitnessFn bitmaps n =
      concreteGodelEquiv
        (renderEqn ((masterExpr bitmaps).substVar varN (.natLit n), .natLit 0)) := by
  rw [selfConstraintWitnessFn]

/-- `selfConstraintWitnessFn bitmaps` is primitive recursive. -/
theorem primrec_selfConstraintWitnessFn
    (bitmaps : ConcreteSymbol → Finset Pixel100) :
    Primrec (selfConstraintWitnessFn bitmaps) :=
  primrec_concreteGodelEquiv.comp (primrec_renderExpr_substVar (masterExpr bitmaps) varN)

/-- Whenever `partrecEnum n 0 = Part.some (concreteGodelEquiv τ)`, the concrete equation
`(masterExpr bitmaps)[n ↦ n] = 0` graphs `glyphString (pixelGlyphs bitmaps) τ`. -/
theorem concreteGraph_selfConstraintWitness_eq
    (bitmaps : ConcreteSymbol → Finset Pixel100) {n : ℕ} {τ : List ConcreteSymbol}
    (hτ : partrecEnum n 0 = Part.some (concreteGodelEquiv τ)) :
    concreteGraph (renderEqn ((masterExpr bitmaps).substVar varN (.natLit n), .natLit 0)) =
      glyphString (pixelGlyphs bitmaps) τ := by
  have hnx : varX ≠ varN := by decide
  have hny : varY ≠ varN := by decide
  have hnVars : varN ≠ varE ∧ varN ≠ varD ∧ varN ≠ varC ∧ varN ≠ varB ∧ varN ≠ varA := by decide
  have hxVars : varX ≠ varE ∧ varX ≠ varD ∧ varX ≠ varC ∧ varX ≠ varB ∧ varX ≠ varA := by decide
  have hyVars : varY ≠ varE ∧ varY ≠ varD ∧ varY ≠ varC ∧ varY ≠ varB ∧ varY ≠ varA := by decide
  have haVars : varA ≠ varE ∧ varA ≠ varD ∧ varA ≠ varC ∧ varA ≠ varB := by decide
  have hbVars : varB ≠ varE ∧ varB ≠ varD ∧ varB ≠ varC := by decide
  have hcVars : varC ≠ varE ∧ varC ≠ varD := by decide
  have hdVars : varD ≠ varE := by decide
  ext ⟨x, y⟩
  simp only [concreteGraph_renderEqn, Set.mem_ofPred_eq, evalExpr_substVar_natLit, evalExpr_natLit,
    Nat.cast_zero, masterExpr, evalExpr_ex_gadget_eq_zero_iff, evalExpr_and_gadget_eq_zero_iff,
    evalExpr_pixelBoxExpr_eq_zero_iff]
  let env₀ := Function.update (xyEnv x y) varN (n : ℝ)
  have h0n : env₀ varN = (n : ℝ) := by simp only [env₀, Function.update_self]
  have h0x : env₀ varX = x := by
    simp only [env₀, Function.update_of_ne hnx]
    exact xyEnv_x x y
  have h0y : env₀ varY = y := by
    simp only [env₀, Function.update_of_ne hny]
    exact xyEnv_y x y
  constructor
  · rintro ⟨a, b, c, d, e, hbind, hbox⟩
    let E := Function.update (Function.update (Function.update (Function.update
      (Function.update env₀ varA (a : ℝ)) varB (b : ℝ)) varC (c : ℝ)) varD (d : ℝ))
      varE (e : ℝ)
    have hEn : E varN = (n : ℝ) := by
      simp only [E, Function.update_of_ne hnVars.1, Function.update_of_ne hnVars.2.1,
        Function.update_of_ne hnVars.2.2.1, Function.update_of_ne hnVars.2.2.2.1,
        Function.update_of_ne hnVars.2.2.2.2, h0n]
    have hEa : E varA = (a : ℝ) := by
      simp only [E, Function.update_of_ne haVars.1, Function.update_of_ne haVars.2.1,
        Function.update_of_ne haVars.2.2.1, Function.update_of_ne haVars.2.2.2,
        Function.update_self]
    have hEb : E varB = (b : ℝ) := by
      simp only [E, Function.update_of_ne hbVars.1, Function.update_of_ne hbVars.2.1,
        Function.update_of_ne hbVars.2.2, Function.update_self]
    have hEc : E varC = (c : ℝ) := by
      simp only [E, Function.update_of_ne hcVars.1, Function.update_of_ne hcVars.2,
        Function.update_self]
    have hEd : E varD = (d : ℝ) := by
      simp only [E, Function.update_of_ne hdVars, Function.update_self]
    have hEe : E varE = (e : ℝ) := by simp only [E, Function.update_self]
    have hEx : E varX = x := by
      simp only [E, Function.update_of_ne hxVars.1, Function.update_of_ne hxVars.2.1,
        Function.update_of_ne hxVars.2.2.1, Function.update_of_ne hxVars.2.2.2.1,
        Function.update_of_ne hxVars.2.2.2.2, h0x]
    have hEy : E varY = y := by
      simp only [E, Function.update_of_ne hyVars.1, Function.update_of_ne hyVars.2.1,
        Function.update_of_ne hyVars.2.2.1, Function.update_of_ne hyVars.2.2.2.1,
        Function.update_of_ne hyVars.2.2.2.2, h0y]
    have hpred := (evalExpr_betaBindSixVarsExpr_eq_zero_iff bitmaps E
      hEn hEa hEb hEc hEd hEe).mp hbind
    rcases hpred with ⟨ha1, ha0, hc, hd, he, hmem⟩
    have hpartb : partrecEnum n 0 = Part.some b :=
      (exists_halting_step_iff n b).mp ⟨a, ha1, ha0⟩
    have hb_eq : b = concreteGodelEquiv τ := Part.some_inj.mp (hpartb.symm.trans hτ)
    have hbox' : E varD / 100 ≤ E varX - E varC ∧
        E varX - E varC ≤ (E varD + 1) / 100 ∧
        E varE / 100 ≤ E varY ∧ E varY ≤ (E varE + 1) / 100 := by
      exact ⟨hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2⟩
    rw [hEc, hEd, hEe, hEx, hEy] at hbox'
    subst hb_eq
    simp only [Equiv.symm_apply_apply] at hc hmem
    rw [mem_glyphString_iff]
    refine ⟨⟨c, hc⟩, ?_⟩
    rw [mem_pixelGlyphs_iff]
    refine ⟨(⟨d, hd⟩, ⟨e, he⟩), hmem, ?_⟩
    rw [mem_pixelRect_iff]
    exact ⟨⟨hbox'.1, hbox'.2.1⟩, ⟨hbox'.2.2.1, hbox'.2.2.2⟩⟩
  · intro hmem
    rw [mem_glyphString_iff] at hmem
    rcases hmem with ⟨i, hi⟩
    rw [mem_pixelGlyphs_iff] at hi
    rcases hi with ⟨p, hp_mem, hp_rect⟩
    rw [mem_pixelRect_iff] at hp_rect
    let b := concreteGodelEquiv τ
    obtain ⟨a, ha1, ha0⟩ := (exists_halting_step_iff n b).mpr hτ
    refine ⟨a, b, i.1, p.1.1, p.2.1, ?_, ?_⟩
    · let E := Function.update (Function.update (Function.update (Function.update
        (Function.update env₀ varA (a : ℝ)) varB (b : ℝ)) varC (i.1 : ℝ)) varD (p.1.1 : ℝ))
        varE (p.2.1 : ℝ)
      have hEn : E varN = (n : ℝ) := by
        simp only [E, Function.update_of_ne hnVars.1, Function.update_of_ne hnVars.2.1,
          Function.update_of_ne hnVars.2.2.1, Function.update_of_ne hnVars.2.2.2.1,
          Function.update_of_ne hnVars.2.2.2.2, h0n]
      have hEa : E varA = (a : ℝ) := by
        simp only [E, Function.update_of_ne haVars.1, Function.update_of_ne haVars.2.1,
          Function.update_of_ne haVars.2.2.1, Function.update_of_ne haVars.2.2.2,
          Function.update_self]
      have hEb : E varB = (b : ℝ) := by
        simp only [E, Function.update_of_ne hbVars.1, Function.update_of_ne hbVars.2.1,
          Function.update_of_ne hbVars.2.2, Function.update_self]
      have hEc : E varC = (i.1 : ℝ) := by
        simp only [E, Function.update_of_ne hcVars.1, Function.update_of_ne hcVars.2,
          Function.update_self]
      have hEd : E varD = (p.1.1 : ℝ) := by
        simp only [E, Function.update_of_ne hdVars, Function.update_self]
      have hEe : E varE = (p.2.1 : ℝ) := by simp only [E, Function.update_self]
      refine (evalExpr_betaBindSixVarsExpr_eq_zero_iff bitmaps E
        hEn hEa hEb hEc hEd hEe).mpr ⟨ha1, ha0, ?_⟩
      have hsym : concreteGodelEquiv.symm b = τ := concreteGodelEquiv.symm_apply_apply τ
      have hclen : i.1 < (concreteGodelEquiv.symm b).length := by
        rw [hsym]
        exact i.2
      refine ⟨hclen, p.1.2, p.2.2, ?_⟩
      simpa [hsym] using hp_mem
    · simp only [Function.update_of_ne hxVars.1, Function.update_of_ne hxVars.2.1,
        Function.update_of_ne hxVars.2.2.1, Function.update_of_ne hxVars.2.2.2.1,
        Function.update_of_ne hxVars.2.2.2.2, Function.update_of_ne hnx,
        Function.update_of_ne hyVars.1, Function.update_of_ne hyVars.2.1,
        Function.update_of_ne hyVars.2.2.1, Function.update_of_ne hyVars.2.2.2.1,
        Function.update_of_ne hyVars.2.2.2.2, Function.update_of_ne hny,
        Function.update_of_ne hcVars.1, Function.update_of_ne hcVars.2,
        Function.update_of_ne hdVars, Function.update_self]
      have hxy1 : xyEnv x y varX = x := xyEnv_x x y
      have hxy2 : xyEnv x y varY = y := xyEnv_y x y
      rw [hxy1, hxy2]
      exact hp_rect

/-- Section 5 main theorem: for every `100 × 100` pixel glyph assignment `bitmaps`, the
concrete glyphed notion of equations `concreteGlyphedNotion bitmaps` is self-constrained. -/
theorem concreteGlyphedNotion_isSelfConstrained
    (bitmaps : ConcreteSymbol → Finset Pixel100) :
    IsSelfConstrained (concreteGlyphedNotion bitmaps) := by
  rw [isSelfConstrained_iff]
  refine ⟨concreteGodelEquiv, selfConstraintWitnessFn bitmaps,
    isGodelNumbering_concreteGodelEquiv, ?_, ?_⟩
  · rw [totalComputable_def]
    exact (primrec_selfConstraintWitnessFn bitmaps).to_comp
  · intro n τ hτ
    refine ⟨renderEqn ((masterExpr bitmaps).substVar varN (.natLit n), .natLit 0), rfl, ?_⟩
    simp only [concreteGlyphedNotion_graph, concreteGlyphedNotion_glyph]
    exact concreteGraph_selfConstraintWitness_eq bitmaps hτ

/-- Section 5 corollary: for every `100 × 100` pixel glyph assignment `bitmaps`, there exists a
self-graphing equation in `concreteGlyphedNotion bitmaps`. -/
theorem exists_selfGraphing_concrete
    (bitmaps : ConcreteSymbol → Finset Pixel100) :
    ∃ σ : List ConcreteSymbol, IsSelfGraphing (concreteGlyphedNotion bitmaps) σ :=
  exists_selfGraphing_of_isSelfConstrained (concreteGlyphedNotion bitmaps)
    (concreteGlyphedNotion_isSelfConstrained bitmaps)

/-- Non-vacuity witness: `concreteGlyphedNotion plusBitmap` admits a self-graphing equation. -/
theorem exists_selfGraphing_plusBitmap :
    ∃ σ : List ConcreteSymbol, IsSelfGraphing (concreteGlyphedNotion plusBitmap) σ :=
  exists_selfGraphing_concrete plusBitmap

end Papers.arxiv_2504_00006

end
