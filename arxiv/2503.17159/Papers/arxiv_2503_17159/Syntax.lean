module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonte Deakin and Ian Shillito,
   "Bi-intuitionistic logics through the abstract algebraic logic lens", arXiv:2503.17159v1
   (DeakinShillito.tex), https://arxiv.org/abs/2503.17159.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.ModelTheory.UniversalAlgebra.Variety

/-!
# Bi-Intuitionistic Syntax, Bi-Heyting Varieties, and Generalized Hilbert Calculi

Algebraic first-order syntax (`BiIntOp`, `biIntLang`, `BiIntFormula`), bi-depth (`biDepth`),
variable sets (`varSet`), finite conjunctions (`conjList`), bi-Heyting interpretations
(`biIntStructureOfBiheyting`), the equational variety `biHeytingClass` (`biHeytingFinEquations`,
`isEquationalVariety_biHeytingClass`), and the generalized Hilbert calculi `wBIHPrv` and `sBIHPrv`
with structural rules, bi-LEM, dual residuation, and deduction theorems.

## Main declarations

- `Papers.arxiv_2503_17159.BiIntOp`, `Papers.arxiv_2503_17159.biIntLang`,
  `Papers.arxiv_2503_17159.BiIntFormula`, `Papers.arxiv_2503_17159.BiIntFormula.recOn`,
  `Papers.arxiv_2503_17159.BiIntFormula.induction`,
  `Papers.arxiv_2503_17159.BiIntFormula.biDepth`,
  `Papers.arxiv_2503_17159.BiIntFormula.varSet`,
  `Papers.arxiv_2503_17159.BiIntFormula.conjList`,
  `Papers.arxiv_2503_17159.BiIntFormula.dnIter`.
- `Papers.arxiv_2503_17159.biIntStructureOfBiheyting`,
  `Papers.arxiv_2503_17159.BiheytingEqAxiom`,
  `Papers.arxiv_2503_17159.biHeytingFinEquations`,
  `Papers.arxiv_2503_17159.biHeytingClass`,
  `Papers.arxiv_2503_17159.mem_biHeytingClass_iff`,
  `Papers.arxiv_2503_17159.biHeytingClass_eq_modelsFinEquations`,
  `Papers.arxiv_2503_17159.isEquationalVariety_biHeytingClass`,
  `Papers.arxiv_2503_17159.biHeyting_props`.
- `Papers.arxiv_2503_17159.BiIntAxiom`, `Papers.arxiv_2503_17159.wBIHPrv`,
  `Papers.arxiv_2503_17159.sBIHPrv`,
  `Papers.arxiv_2503_17159.wBIHPrv_empty_iff_sBIHPrv_empty`,
  `Papers.arxiv_2503_17159.wBIHPrv_empty_excl_imp_iff`,
  `Papers.arxiv_2503_17159.sBIHPrv_empty_excl_imp_iff`,
  `Papers.arxiv_2503_17159.sBIHPrv_excl_imp_iff`,
  `Papers.arxiv_2503_17159.wBIHPrv.deduction_iff`,
  `Papers.arxiv_2503_17159.sBIHPrv_insert_iff`,
  `Papers.arxiv_2503_17159.wBIHPrv.dnIter_imp_distrib`.

## Source correspondence

- `DeakinShillito.tex` (`arXiv:2503.17159v1`):
  - Syntax (`Subsec. 3.1`): `Papers.arxiv_2503_17159.BiIntOp`,
    `Papers.arxiv_2503_17159.biIntLang`, `Papers.arxiv_2503_17159.BiIntFormula`,
    `Papers.arxiv_2503_17159.BiIntFormula.biDepth`,
    `Papers.arxiv_2503_17159.BiIntFormula.dnIter`.
  - `\label{fig:Hilbert}`: `Papers.arxiv_2503_17159.BiIntAxiom`,
    `Papers.arxiv_2503_17159.wBIHPrv`, `Papers.arxiv_2503_17159.sBIHPrv`.
  - `\label{lem:derivations}`: `Papers.arxiv_2503_17159.wBIHPrv.biLEM`,
    `Papers.arxiv_2503_17159.sBIHPrv.biLEM`,
    `Papers.arxiv_2503_17159.wBIHPrv_empty_excl_imp_iff`,
    `Papers.arxiv_2503_17159.sBIHPrv_empty_excl_imp_iff`,
    `Papers.arxiv_2503_17159.sBIHPrv_excl_imp_iff`,
    `Papers.arxiv_2503_17159.wBIHPrv.deduction_iff`,
    `Papers.arxiv_2503_17159.sBIHPrv_insert_iff`.
  - `\label{def:boundlat}`, `\label{def:ha-biha}`:
    `Papers.arxiv_2503_17159.biIntStructureOfBiheyting`,
    `Papers.arxiv_2503_17159.biHeytingClass`,
    `Papers.arxiv_2503_17159.mem_biHeytingClass_iff`.
  - `\label{lem:bi-props}`: `Papers.arxiv_2503_17159.biHeyting_props`.

## Formalization Notes

- In `DeakinShillito.tex` (`arXiv:2503.17159v1`, line 845), the
  bi-depth definition writes `$d(p) = d(\bot) = d(\bot) = 1$`, repeating `d(\bot)` in place of
  `d(\top)`. Both `BiIntFormula.top` and `BiIntFormula.bot` are assigned bi-depth `1` in
  `Papers.arxiv_2503_17159.BiIntFormula.biDepth`.
-/

@[expose] public section

universe w

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2503_17159

/-! ### Algebraic Language and Propositional Syntax -/

/-- Function symbols of the bi-intuitionistic language, graded by arity. -/
inductive BiIntOp : ℕ → Type
  /-- Verum $\top$ (`0`-ary). -/ | top : BiIntOp 0
  /-- Falsum $\bot$ (`0`-ary). -/ | bot : BiIntOp 0
  /-- Conjunction $\land$ (`2`-ary). -/ | and : BiIntOp 2
  /-- Disjunction $\lor$ (`2`-ary). -/ | or : BiIntOp 2
  /-- Implication $\to$ (`2`-ary). -/ | imp : BiIntOp 2
  /-- Exclusion $\excl$ (`2`-ary). -/ | excl : BiIntOp 2
  deriving DecidableEq

/-- The purely algebraic first-order language `biIntLang` of bi-intuitionistic logic. -/
def biIntLang : Language.{0, 0} where
  Functions := BiIntOp
  Relations _ := PEmpty

/-- Definitional equality for `biIntLang`. -/
theorem biIntLang_def : biIntLang = ⟨BiIntOp, fun _ ↦ PEmpty⟩ := rfl
/-- `biIntLang` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicBiIntLang : biIntLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)
/-- Decidable equality on `n`-ary function symbols of `biIntLang`. -/
instance instDecidableEqBiIntLangFunctions (n : ℕ) : DecidableEq (biIntLang.Functions n) :=
  inferInstanceAs (DecidableEq (BiIntOp n))

/-- Verum symbol as `biIntLang.Functions 0`. -/
abbrev topOp : biIntLang.Functions 0 := BiIntOp.top
/-- Falsum symbol as `biIntLang.Functions 0`. -/
abbrev botOp : biIntLang.Functions 0 := BiIntOp.bot
/-- Conjunction symbol as `biIntLang.Functions 2`. -/
abbrev andOp : biIntLang.Functions 2 := BiIntOp.and
/-- Disjunction symbol as `biIntLang.Functions 2`. -/
abbrev orOp : biIntLang.Functions 2 := BiIntOp.or
/-- Implication symbol as `biIntLang.Functions 2`. -/
abbrev impOp : biIntLang.Functions 2 := BiIntOp.imp
/-- Exclusion symbol as `biIntLang.Functions 2`. -/
abbrev exclOp : biIntLang.Functions 2 := BiIntOp.excl

/-- Propositional bi-intuitionistic formulas over `ℕ`-indexed variables (`biIntLang.Term ℕ`). -/
abbrev BiIntFormula : Type := biIntLang.Term ℕ

namespace BiIntFormula

/-- Propositional variable formula `p : ℕ`. -/
def var (p : ℕ) : BiIntFormula := Term.var p
/-- Definitional equality for `BiIntFormula.var`. -/
theorem var_def (p : ℕ) : var p = Term.var p := rfl
/-- Verum constant formula $\top$. -/
def top : BiIntFormula := Term.func topOp default
/-- Definitional equality for `BiIntFormula.top`. -/
theorem top_def : top = Term.func topOp default := rfl
/-- Falsum constant formula $\bot$. -/
def bot : BiIntFormula := Term.func botOp default
/-- Definitional equality for `BiIntFormula.bot`. -/
theorem bot_def : bot = Term.func botOp default := rfl
/-- Syntactic conjunction $\varphi \land \psi$. -/
def and (φ ψ : BiIntFormula) : BiIntFormula := Functions.apply₂ andOp φ ψ
/-- Definitional equality for `BiIntFormula.and`. -/
theorem and_def (φ ψ : BiIntFormula) : and φ ψ = Functions.apply₂ andOp φ ψ := rfl
/-- Syntactic disjunction $\varphi \lor \psi$. -/
def or (φ ψ : BiIntFormula) : BiIntFormula := Functions.apply₂ orOp φ ψ
/-- Definitional equality for `BiIntFormula.or`. -/
theorem or_def (φ ψ : BiIntFormula) : or φ ψ = Functions.apply₂ orOp φ ψ := rfl
/-- Syntactic implication $\varphi \to \psi$. -/
def imp (φ ψ : BiIntFormula) : BiIntFormula := Functions.apply₂ impOp φ ψ
/-- Definitional equality for `BiIntFormula.imp`. -/
theorem imp_def (φ ψ : BiIntFormula) : imp φ ψ = Functions.apply₂ impOp φ ψ := rfl
/-- Syntactic exclusion $\varphi \excl \psi$. -/
def excl (φ ψ : BiIntFormula) : BiIntFormula := Functions.apply₂ exclOp φ ψ
/-- Definitional equality for `BiIntFormula.excl`. -/
theorem excl_def (φ ψ : BiIntFormula) : excl φ ψ = Functions.apply₂ exclOp φ ψ := rfl

/-- Structural recursor on `BiIntFormula` over `var`, `top`, `bot`, `and`, `or`, `imp`, `excl`. -/
@[elab_as_elim]
def recOn {motive : BiIntFormula → Sort*}
    (var : ∀ p, motive (var p)) (top : motive top) (bot : motive bot)
    (and : ∀ φ ψ, motive φ → motive ψ → motive (and φ ψ))
    (or : ∀ φ ψ, motive φ → motive ψ → motive (or φ ψ))
    (imp : ∀ φ ψ, motive φ → motive ψ → motive (imp φ ψ))
    (excl : ∀ φ ψ, motive φ → motive ψ → motive (excl φ ψ))
    (φ : BiIntFormula) : motive φ :=
  match φ with
  | .var p => var p
  | .func .top ts => (funext finZeroElim : default = ts) ▸ top
  | .func .bot ts => (funext finZeroElim : default = ts) ▸ bot
  | .func .and ts => (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![ts 0, ts 1] = ts) ▸
      and (ts 0) (ts 1) (recOn var top bot and or imp excl (ts 0))
        (recOn var top bot and or imp excl (ts 1))
  | .func .or ts => (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![ts 0, ts 1] = ts) ▸
      or (ts 0) (ts 1) (recOn var top bot and or imp excl (ts 0))
        (recOn var top bot and or imp excl (ts 1))
  | .func .imp ts => (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![ts 0, ts 1] = ts) ▸
      imp (ts 0) (ts 1) (recOn var top bot and or imp excl (ts 0))
        (recOn var top bot and or imp excl (ts 1))
  | .func .excl ts => (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![ts 0, ts 1] = ts) ▸
      excl (ts 0) (ts 1) (recOn var top bot and or imp excl (ts 0))
        (recOn var top bot and or imp excl (ts 1))

section RecOnSimp
variable {motive : BiIntFormula → Sort*}
  (hv : ∀ p, motive (var p)) (ht : motive top) (hb : motive bot)
  (ha : ∀ φ ψ, motive φ → motive ψ → motive (and φ ψ))
  (ho : ∀ φ ψ, motive φ → motive ψ → motive (or φ ψ))
  (hi : ∀ φ ψ, motive φ → motive ψ → motive (imp φ ψ))
  (he : ∀ φ ψ, motive φ → motive ψ → motive (excl φ ψ))
@[simp] theorem recOn_var (p : ℕ) : recOn hv ht hb ha ho hi he (var p) = hv p := rfl
@[simp] theorem recOn_top : recOn hv ht hb ha ho hi he top = ht := by dsimp [recOn, top_def]
@[simp] theorem recOn_bot : recOn hv ht hb ha ho hi he bot = hb := by dsimp [recOn, bot_def]
@[simp] theorem recOn_and (φ ψ : BiIntFormula) :
    recOn hv ht hb ha ho hi he (and φ ψ) =
      ha φ ψ (recOn hv ht hb ha ho hi he φ) (recOn hv ht hb ha ho hi he ψ) := by
  dsimp [recOn, and_def, Functions.apply₂]
@[simp] theorem recOn_or (φ ψ : BiIntFormula) :
    recOn hv ht hb ha ho hi he (or φ ψ) =
      ho φ ψ (recOn hv ht hb ha ho hi he φ) (recOn hv ht hb ha ho hi he ψ) := by
  dsimp [recOn, or_def, Functions.apply₂]
@[simp] theorem recOn_imp (φ ψ : BiIntFormula) :
    recOn hv ht hb ha ho hi he (imp φ ψ) =
      hi φ ψ (recOn hv ht hb ha ho hi he φ) (recOn hv ht hb ha ho hi he ψ) := by
  dsimp [recOn, imp_def, Functions.apply₂]
@[simp] theorem recOn_excl (φ ψ : BiIntFormula) :
    recOn hv ht hb ha ho hi he (excl φ ψ) =
      he φ ψ (recOn hv ht hb ha ho hi he φ) (recOn hv ht hb ha ho hi he ψ) := by
  dsimp [recOn, excl_def, Functions.apply₂]
end RecOnSimp

/-- Structural induction principle on `BiIntFormula` over `var`, `top`, `bot`, `and`, `or`,
`imp`, and `excl`. -/
@[elab_as_elim]
theorem induction {P : BiIntFormula → Prop}
    (var : ∀ p, P (var p)) (top : P top) (bot : P bot)
    (and : ∀ φ ψ, P φ → P ψ → P (and φ ψ)) (or : ∀ φ ψ, P φ → P ψ → P (or φ ψ))
    (imp : ∀ φ ψ, P φ → P ψ → P (imp φ ψ)) (excl : ∀ φ ψ, P φ → P ψ → P (excl φ ψ))
    (φ : BiIntFormula) : P φ := recOn var top bot and or imp excl φ

@[simp] theorem var_inj {p q : ℕ} : var p = var q ↔ p = q := by simp [var_def]
@[simp] theorem and_inj {φ₁ ψ₁ φ₂ ψ₂ : BiIntFormula} :
    and φ₁ ψ₁ = and φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h ↦ by injection h with _ _ h'; exact ⟨congrFun h' 0, congrFun h' 1⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩
@[simp] theorem or_inj {φ₁ ψ₁ φ₂ ψ₂ : BiIntFormula} :
    or φ₁ ψ₁ = or φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h ↦ by injection h with _ _ h'; exact ⟨congrFun h' 0, congrFun h' 1⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩
@[simp] theorem imp_inj {φ₁ ψ₁ φ₂ ψ₂ : BiIntFormula} :
    imp φ₁ ψ₁ = imp φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h ↦ by injection h with _ _ h'; exact ⟨congrFun h' 0, congrFun h' 1⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩
@[simp] theorem excl_inj {φ₁ ψ₁ φ₂ ψ₂ : BiIntFormula} :
    excl φ₁ ψ₁ = excl φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h ↦ by injection h with _ _ h'; exact ⟨congrFun h' 0, congrFun h' 1⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Syntactic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : BiIntFormula) : BiIntFormula := and (imp φ ψ) (imp ψ φ)
/-- Definitional equality for `BiIntFormula.biimp`. -/
theorem biimp_def (φ ψ : BiIntFormula) : biimp φ ψ = and (imp φ ψ) (imp ψ φ) := rfl
/-- Syntactic strong negation `¬φ := φ → ⊥`. -/
def neg (φ : BiIntFormula) : BiIntFormula := imp φ bot
/-- Definitional equality for `BiIntFormula.neg`. -/
theorem neg_def (φ : BiIntFormula) : neg φ = imp φ bot := rfl
/-- Syntactic weak negation (co-negation) `~φ := ⊤ ≺ φ`. -/
def wneg (φ : BiIntFormula) : BiIntFormula := excl top φ
/-- Definitional equality for `BiIntFormula.wneg`. -/
theorem wneg_def (φ : BiIntFormula) : wneg φ = excl top φ := rfl
/-- Double-negation connective `¬~φ := ¬(~φ)`. -/
def dn (φ : BiIntFormula) : BiIntFormula := neg (wneg φ)
/-- Definitional equality for `BiIntFormula.dn`. -/
theorem dn_def (φ : BiIntFormula) : dn φ = neg (wneg φ) := rfl

/-- Iterated double-negation connective `(¬~)^n φ`. -/
def dnIter : ℕ → BiIntFormula → BiIntFormula
  | 0, φ => φ | n + 1, φ => dn (dnIter n φ)
@[simp, grind =] theorem dnIter_zero (φ : BiIntFormula) : dnIter 0 φ = φ := rfl
@[simp, grind =] theorem dnIter_succ (n : ℕ) (φ : BiIntFormula) :
    dnIter (n + 1) φ = dn (dnIter n φ) := rfl

/-- Finite conjunction $\bigwedge l$ of a list of formulas (`[]` maps to $\top$). -/
def conjList : List BiIntFormula → BiIntFormula
  | [] => top | φ :: l => and φ (conjList l)
@[simp, grind =] theorem conjList_nil : conjList [] = top := rfl
@[simp, grind =] theorem conjList_cons (φ : BiIntFormula) (l : List BiIntFormula) :
    conjList (φ :: l) = and φ (conjList l) := rfl

/-- Bi-depth `d(φ)` (`1` on atoms/constants, `max` on `∧`/`∨`, `max + 1` on `→`/`≺`). -/
def biDepth : BiIntFormula → ℕ
  | .var _ | .func .top _ | .func .bot _ => 1
  | .func .and ts | .func .or ts => max (biDepth (ts 0)) (biDepth (ts 1))
  | .func .imp ts | .func .excl ts => max (biDepth (ts 0)) (biDepth (ts 1)) + 1

@[simp, grind =] theorem biDepth_var (p : ℕ) : biDepth (var p) = 1 := rfl
@[simp, grind =] theorem biDepth_top : biDepth top = 1 := rfl
@[simp, grind =] theorem biDepth_bot : biDepth bot = 1 := rfl
@[simp, grind =] theorem biDepth_and (φ ψ : BiIntFormula) :
    biDepth (and φ ψ) = max (biDepth φ) (biDepth ψ) := rfl
@[simp, grind =] theorem biDepth_or (φ ψ : BiIntFormula) :
    biDepth (or φ ψ) = max (biDepth φ) (biDepth ψ) := rfl
@[simp, grind =] theorem biDepth_imp (φ ψ : BiIntFormula) :
    biDepth (imp φ ψ) = max (biDepth φ) (biDepth ψ) + 1 := rfl
@[simp, grind =] theorem biDepth_excl (φ ψ : BiIntFormula) :
    biDepth (excl φ ψ) = max (biDepth φ) (biDepth ψ) + 1 := rfl
/-- Every formula has bi-depth at least `1`. -/
theorem one_le_biDepth (φ : BiIntFormula) : 1 ≤ biDepth φ := by
  induction φ using induction <;> simp <;> omega
@[simp, grind =] theorem biDepth_biimp (φ ψ : BiIntFormula) :
    biDepth (biimp φ ψ) = max (biDepth φ) (biDepth ψ) + 1 := by simp [biimp_def, max_comm]
@[simp, grind =] theorem biDepth_neg (φ : BiIntFormula) : biDepth (neg φ) = biDepth φ + 1 := by
  simp [neg_def, max_eq_left (one_le_biDepth φ)]
@[simp, grind =] theorem biDepth_wneg (φ : BiIntFormula) : biDepth (wneg φ) = biDepth φ + 1 := by
  simp [wneg_def, max_eq_right (one_le_biDepth φ)]
@[simp, grind =] theorem biDepth_dn (φ : BiIntFormula) : biDepth (dn φ) = biDepth φ + 2 := by
  simp [dn_def]
@[simp, grind =] theorem biDepth_dnIter (n : ℕ) (φ : BiIntFormula) :
    biDepth (dnIter n φ) = biDepth φ + 2 * n := by
  induction n with | zero => simp | succ n ih => simp [ih]; omega

/-- Set of propositional variable indices occurring in a formula. -/
def varSet : BiIntFormula → Set ℕ
  | .var p => {p} | .func .top _ | .func .bot _ => ∅
  | .func .and ts | .func .or ts | .func .imp ts | .func .excl ts =>
      varSet (ts 0) ∪ varSet (ts 1)

@[simp, grind =] theorem varSet_var (p : ℕ) : varSet (var p) = {p} := rfl
@[simp, grind =] theorem varSet_top : varSet top = ∅ := rfl
@[simp, grind =] theorem varSet_bot : varSet bot = ∅ := rfl
@[simp, grind =] theorem varSet_and (φ ψ : BiIntFormula) :
    varSet (and φ ψ) = varSet φ ∪ varSet ψ := rfl
@[simp, grind =] theorem varSet_or (φ ψ : BiIntFormula) :
    varSet (or φ ψ) = varSet φ ∪ varSet ψ := rfl
@[simp, grind =] theorem varSet_imp (φ ψ : BiIntFormula) :
    varSet (imp φ ψ) = varSet φ ∪ varSet ψ := rfl
@[simp, grind =] theorem varSet_excl (φ ψ : BiIntFormula) :
    varSet (excl φ ψ) = varSet φ ∪ varSet ψ := rfl
@[simp, grind =] theorem varSet_biimp (φ ψ : BiIntFormula) :
    varSet (biimp φ ψ) = varSet φ ∪ varSet ψ := by ext; simp [biimp_def]
@[simp, grind =] theorem varSet_neg (φ : BiIntFormula) : varSet (neg φ) = varSet φ := by
  simp [neg_def]
@[simp, grind =] theorem varSet_wneg (φ : BiIntFormula) : varSet (wneg φ) = varSet φ := by
  simp [wneg_def]
@[simp, grind =] theorem varSet_dn (φ : BiIntFormula) : varSet (dn φ) = varSet φ := by
  simp [dn_def]
@[simp, grind =] theorem varSet_dnIter (n : ℕ) (φ : BiIntFormula) :
    varSet (dnIter n φ) = varSet φ := by induction n with | zero => rfl | succ n ih => simp [ih]
@[simp, grind =] theorem varSet_conjList (l : List BiIntFormula) :
    varSet (conjList l) = ⋃ ψ ∈ l, varSet ψ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

private lemma varSet_func_eq {n : ℕ} (f : biIntLang.Functions n) (ts : Fin n → BiIntFormula) :
    varSet (Term.func f ts) = ⋃ i, varSet (ts i) := by
  cases f <;> ext p <;> simp [varSet, Fin.exists_fin_two]

/-- `varSet φ` agrees with `Term.varFinset φ` coerced to `Set ℕ`. -/
theorem varSet_eq_coe_varFinset (φ : BiIntFormula) : varSet φ = (φ.varFinset : Set ℕ) := by
  classical
  induction φ with
  | var p => simp [varSet]
  | func f ts ih => rw [varSet_func_eq]; ext p; simp [ih]

section Subst
variable (σ : ℕ → BiIntFormula)
@[simp, grind =] theorem subst_var (p : ℕ) : (var p).subst σ = σ p := rfl
@[simp, grind =] theorem subst_top : top.subst σ = top :=
  congrArg (Term.func topOp) (funext finZeroElim)
@[simp, grind =] theorem subst_bot : bot.subst σ = bot :=
  congrArg (Term.func botOp) (funext finZeroElim)
@[simp, grind =] theorem subst_and (φ ψ : BiIntFormula) :
    (and φ ψ).subst σ = and (φ.subst σ) (ψ.subst σ) :=
  congrArg (Term.func andOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))
@[simp, grind =] theorem subst_or (φ ψ : BiIntFormula) :
    (or φ ψ).subst σ = or (φ.subst σ) (ψ.subst σ) :=
  congrArg (Term.func orOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))
@[simp, grind =] theorem subst_imp (φ ψ : BiIntFormula) :
    (imp φ ψ).subst σ = imp (φ.subst σ) (ψ.subst σ) :=
  congrArg (Term.func impOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))
@[simp, grind =] theorem subst_excl (φ ψ : BiIntFormula) :
    (excl φ ψ).subst σ = excl (φ.subst σ) (ψ.subst σ) :=
  congrArg (Term.func exclOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))
@[simp, grind =] theorem subst_biimp (φ ψ : BiIntFormula) :
    (biimp φ ψ).subst σ = biimp (φ.subst σ) (ψ.subst σ) := by simp [biimp_def]
@[simp, grind =] theorem subst_neg (φ : BiIntFormula) : (neg φ).subst σ = neg (φ.subst σ) := by
  simp [neg_def]
@[simp, grind =] theorem subst_wneg (φ : BiIntFormula) : (wneg φ).subst σ = wneg (φ.subst σ) := by
  simp [wneg_def]
@[simp, grind =] theorem subst_dn (φ : BiIntFormula) : (dn φ).subst σ = dn (φ.subst σ) := by
  simp [dn_def]
@[simp, grind =] theorem subst_dnIter (n : ℕ) (φ : BiIntFormula) :
    (dnIter n φ).subst σ = dnIter n (φ.subst σ) := by
  induction n with | zero => rfl | succ n ih => simp [ih]
@[simp, grind =] theorem subst_conjList (l : List BiIntFormula) :
    (conjList l).subst σ = conjList (l.map (·.subst σ)) := by
  induction l with | nil => simp | cons φ l ih => simp [ih]
end Subst

/-- The variables of `φ.subst σ` are the union of `(σ p).varSet` for `p ∈ φ.varSet`. -/
theorem varSet_subst (σ : ℕ → BiIntFormula) (φ : BiIntFormula) :
    varSet (φ.subst σ) = ⋃ p ∈ φ.varSet, (σ p).varSet := by
  induction φ with
  | var p => simp [varSet]
  | func f ts ih =>
    simp only [Term.subst, varSet_func_eq]
    ext p; simp only [Set.mem_iUnion, ih]
    exact ⟨fun ⟨i, q, hq, hp⟩ ↦ ⟨q, ⟨i, hq⟩, hp⟩, fun ⟨q, ⟨i, hq⟩, hp⟩ ↦ ⟨i, q, hq, hp⟩⟩

/-- Two substitutions agreeing on `φ.varSet` produce equal substituted formulas. -/
theorem subst_congr {σ₁ σ₂ : ℕ → BiIntFormula} {φ : BiIntFormula}
    (h : ∀ p ∈ φ.varSet, σ₁ p = σ₂ p) : φ.subst σ₁ = φ.subst σ₂ := by
  classical
  rw [varSet_eq_coe_varFinset] at h
  induction φ with
  | var p => exact h p (by simp)
  | func f ts ih =>
    simp only [Term.subst]; congr 1; ext i
    exact ih i fun p hp ↦ h p (by simpa using ⟨i, hp⟩)

/-- Realization of `φ` in any `biIntLang`-structure depends only on `v` restricted to `φ.varSet`. -/
theorem realize_congr {α : Type*} [biIntLang.Structure α] {v₁ v₂ : ℕ → α} {φ : BiIntFormula}
    (h : ∀ p ∈ φ.varSet, v₁ p = v₂ p) : φ.realize v₁ = φ.realize v₂ := by
  classical
  rw [varSet_eq_coe_varFinset] at h
  induction φ with
  | var p => exact h p (by simp)
  | func f ts ih =>
    simp only [Term.realize_func]; congr 1; ext i
    exact ih i fun p hp ↦ h p (by simpa using ⟨i, hp⟩)

end BiIntFormula

/-! ### Bi-Heyting Algebra Structures and Equational Variety -/

/-- Canonical `biIntLang`-structure induced by a Mathlib `BiheytingAlgebra α`, interpreting
`top` as `⊤`, `bot` as `⊥`, `and` as `⊓`, `or` as `⊔`, `imp` as `⇨`, and `excl` as `\`. -/
@[instance_reducible]
def biIntStructureOfBiheyting (α : Type w) [BiheytingAlgebra α] : biIntLang.Structure α where
  funMap {n} f := match n, f with
    | _, .top => fun _ ↦ ⊤ | _, .bot => fun _ ↦ ⊥
    | _, .and => fun x ↦ x 0 ⊓ x 1 | _, .or => fun x ↦ x 0 ⊔ x 1
    | _, .imp => fun x ↦ x 0 ⇨ x 1 | _, .excl => fun x ↦ x 0 \ x 1
  RelMap {_} r := PEmpty.elim r

/-- Definitional equality for `biIntStructureOfBiheyting`. -/
theorem biIntStructureOfBiheyting_def (α : Type w) [BiheytingAlgebra α] :
    biIntStructureOfBiheyting α =
      ⟨fun {n} f ↦ match n, f with
        | _, .top => fun _ ↦ ⊤ | _, .bot => fun _ ↦ ⊥
        | _, .and => fun x ↦ x 0 ⊓ x 1 | _, .or => fun x ↦ x 0 ⊔ x 1
        | _, .imp => fun x ↦ x 0 ⇨ x 1 | _, .excl => fun x ↦ x 0 \ x 1,
       fun {_} r ↦ PEmpty.elim r⟩ := rfl

namespace BiIntFormula

section RealizeBiheyting
variable {α : Type w} [BiheytingAlgebra α]
attribute [local instance] biIntStructureOfBiheyting

@[simp, grind =] theorem realize_var (v : ℕ → α) (p : ℕ) : (var p).realize v = v p := rfl
@[simp, grind =] theorem realize_top (v : ℕ → α) : (top : BiIntFormula).realize v = ⊤ := rfl
@[simp, grind =] theorem realize_bot (v : ℕ → α) : (bot : BiIntFormula).realize v = ⊥ := rfl
@[simp, grind =] theorem realize_and (v : ℕ → α) (φ ψ : BiIntFormula) :
    (and φ ψ).realize v = φ.realize v ⊓ ψ.realize v := rfl
@[simp, grind =] theorem realize_or (v : ℕ → α) (φ ψ : BiIntFormula) :
    (or φ ψ).realize v = φ.realize v ⊔ ψ.realize v := rfl
@[simp, grind =] theorem realize_imp (v : ℕ → α) (φ ψ : BiIntFormula) :
    (imp φ ψ).realize v = φ.realize v ⇨ ψ.realize v := rfl
@[simp, grind =] theorem realize_excl (v : ℕ → α) (φ ψ : BiIntFormula) :
    (excl φ ψ).realize v = φ.realize v \ ψ.realize v := rfl
@[simp, grind =] theorem realize_biimp (v : ℕ → α) (φ ψ : BiIntFormula) :
    (biimp φ ψ).realize v = (φ.realize v ⇨ ψ.realize v) ⊓ (ψ.realize v ⇨ φ.realize v) := rfl
@[simp, grind =] theorem realize_neg (v : ℕ → α) (φ : BiIntFormula) :
    (neg φ).realize v = (φ.realize v)ᶜ := by simp [neg_def]
@[simp, grind =] theorem realize_wneg (v : ℕ → α) (φ : BiIntFormula) :
    (wneg φ).realize v = ￢(φ.realize v) := by simp [wneg_def]
@[simp, grind =] theorem realize_dn (v : ℕ → α) (φ : BiIntFormula) :
    (dn φ).realize v = (￢(φ.realize v))ᶜ := by simp [dn_def]
@[simp, grind =] theorem realize_dnIter (v : ℕ → α) (n : ℕ) (φ : BiIntFormula) :
    (dnIter n φ).realize v = (fun x : α ↦ (￢x)ᶜ)^[n] (φ.realize v) := by
  induction n generalizing φ with
  | zero => rfl | succ n ih => simp [dnIter_succ, ih, Function.iterate_succ_apply']
@[simp, grind =] theorem realize_conjList (v : ℕ → α) (l : List BiIntFormula) :
    (conjList l).realize v = l.foldr (fun ψ acc ↦ ψ.realize v ⊓ acc) ⊤ := by
  induction l with | nil => rfl | cons φ l ih => simp [ih]

/-- `a ≤ realize (conjList l)` iff `a ≤ realize ψ` for every `ψ ∈ l`. -/
theorem le_realize_conjList_iff (v : ℕ → α) (l : List BiIntFormula) (a : α) :
    a ≤ (conjList l).realize v ↔ ∀ ψ ∈ l, a ≤ ψ.realize v := by
  induction l with
  | nil => simp | cons φ l ih => rw [conjList_cons, realize_and, le_inf_iff, ih]; simp

/-- `realize (conjList l) = ⊤` iff `realize ψ = ⊤` for every `ψ ∈ l`. -/
theorem realize_conjList_eq_top_iff (v : ℕ → α) (l : List BiIntFormula) :
    (conjList l).realize v = ⊤ ↔ ∀ ψ ∈ l, ψ.realize v = ⊤ := by
  simp only [← top_le_iff, le_realize_conjList_iff]

end RealizeBiheyting

end BiIntFormula

/-- The 16 finite equational axioms axiomatizing bi-Heyting algebras: bounded lattice equations
(P1)–(P8), Monteiro–Rasiowa Heyting equations (H1)–(H4), and dual co-Heyting equations
(C1)–(C4). -/
inductive BiheytingEqAxiom : Type
  /-- (P1) `x₀ ∧ ⊤ = x₀`. -/ | p1 | /-- (P2) `x₀ ∨ ⊥ = x₀`. -/ p2
  /-- (P3) `x₀ ∧ x₁ = x₁ ∧ x₀`. -/ | p3 | /-- (P4) `x₀ ∧ (x₁ ∧ x₂) = (x₀ ∧ x₁) ∧ x₂`. -/ p4
  /-- (P5) `x₀ ∧ (x₀ ∨ x₁) = x₀`. -/ | p5 | /-- (P6) `x₀ ∨ x₁ = x₁ ∨ x₀`. -/ p6
  /-- (P7) `x₀ ∨ (x₁ ∨ x₂) = (x₀ ∨ x₁) ∨ x₂`. -/ | p7 | /-- (P8) `x₀ ∨ (x₀ ∧ x₁) = x₀`. -/ p8
  /-- (H1) `x₀ ∧ (x₀ → x₁) = x₀ ∧ x₁`. -/ | h1 | /-- (H2) `(x₀ → x₁) ∧ x₁ = x₁`. -/ h2
  /-- (H3) `x₀ → (x₁ ∧ x₂) = (x₀ → x₁) ∧ (x₀ → x₂)`. -/ | h3 | /-- (H4) `x₀ → x₀ = ⊤`. -/ h4
  /-- (C1) `x₁ ∨ (x₀ ≺ x₁) = x₀ ∨ x₁`. -/ | c1 | /-- (C2) `(x₀ ≺ x₁) ∨ x₀ = x₀`. -/ c2
  /-- (C3) `(x₀ ∨ x₁) ≺ x₂ = (x₀ ≺ x₂) ∨ (x₁ ≺ x₂)`. -/ | c3 | /-- (C4) `x₀ ≺ x₀ = ⊥`. -/ c4

/-- The finitary `biIntLang`-equation associated to each `BiheytingEqAxiom`. -/
def BiheytingEqAxiom.toFinEquation (ax : BiheytingEqAxiom) : biIntLang.FinEquation :=
  let a2 {n} := Functions.apply₂ (L := biIntLang) (α := Fin n) andOp
  let o2 {n} := Functions.apply₂ (L := biIntLang) (α := Fin n) orOp
  let i2 {n} := Functions.apply₂ (L := biIntLang) (α := Fin n) impOp
  let e2 {n} := Functions.apply₂ (L := biIntLang) (α := Fin n) exclOp
  let cT {n} : biIntLang.Term (Fin n) := Term.func topOp default
  let cB {n} : biIntLang.Term (Fin n) := Term.func botOp default
  match ax with
  | .p1 => ⟨1, a2 (Term.var 0) cT, Term.var 0⟩
  | .p2 => ⟨1, o2 (Term.var 0) cB, Term.var 0⟩
  | .p3 => ⟨2, a2 (Term.var 0) (Term.var 1), a2 (Term.var 1) (Term.var 0)⟩
  | .p4 => ⟨3, a2 (Term.var 0) (a2 (Term.var 1) (Term.var 2)),
      a2 (a2 (Term.var 0) (Term.var 1)) (Term.var 2)⟩
  | .p5 => ⟨2, a2 (Term.var 0) (o2 (Term.var 0) (Term.var 1)), Term.var 0⟩
  | .p6 => ⟨2, o2 (Term.var 0) (Term.var 1), o2 (Term.var 1) (Term.var 0)⟩
  | .p7 => ⟨3, o2 (Term.var 0) (o2 (Term.var 1) (Term.var 2)),
      o2 (o2 (Term.var 0) (Term.var 1)) (Term.var 2)⟩
  | .p8 => ⟨2, o2 (Term.var 0) (a2 (Term.var 0) (Term.var 1)), Term.var 0⟩
  | .h1 => ⟨2, a2 (Term.var 0) (i2 (Term.var 0) (Term.var 1)), a2 (Term.var 0) (Term.var 1)⟩
  | .h2 => ⟨2, a2 (i2 (Term.var 0) (Term.var 1)) (Term.var 1), Term.var 1⟩
  | .h3 => ⟨3, i2 (Term.var 0) (a2 (Term.var 1) (Term.var 2)),
      a2 (i2 (Term.var 0) (Term.var 1)) (i2 (Term.var 0) (Term.var 2))⟩
  | .h4 => ⟨1, i2 (Term.var 0) (Term.var 0), cT⟩
  | .c1 => ⟨2, o2 (Term.var 1) (e2 (Term.var 0) (Term.var 1)), o2 (Term.var 0) (Term.var 1)⟩
  | .c2 => ⟨2, o2 (e2 (Term.var 0) (Term.var 1)) (Term.var 0), Term.var 0⟩
  | .c3 => ⟨3, e2 (o2 (Term.var 0) (Term.var 1)) (Term.var 2),
      o2 (e2 (Term.var 0) (Term.var 2)) (e2 (Term.var 1) (Term.var 2))⟩
  | .c4 => ⟨1, e2 (Term.var 0) (Term.var 0), cB⟩

/-- Finite equational basis cutting out the class of bi-Heyting algebras in `biIntLang`. -/
def biHeytingFinEquations : Set biIntLang.FinEquation := Set.range BiheytingEqAxiom.toFinEquation
/-- Definitional equality for `biHeytingFinEquations`. -/
theorem biHeytingFinEquations_def :
    biHeytingFinEquations = Set.range BiheytingEqAxiom.toFinEquation := rfl

section StructureOps
private abbrev sTop {R : Type w} [biIntLang.Structure R] : R := Structure.funMap topOp default
private abbrev sBot {R : Type w} [biIntLang.Structure R] : R := Structure.funMap botOp default
private abbrev sAnd {R : Type w} [biIntLang.Structure R] (a b : R) : R :=
  Structure.funMap andOp ![a, b]
private abbrev sOr {R : Type w} [biIntLang.Structure R] (a b : R) : R :=
  Structure.funMap orOp ![a, b]
private abbrev sImp {R : Type w} [biIntLang.Structure R] (a b : R) : R :=
  Structure.funMap impOp ![a, b]
private abbrev sExcl {R : Type w} [biIntLang.Structure R] (a b : R) : R :=
  Structure.funMap exclOp ![a, b]
private abbrev sLe {R : Type w} [biIntLang.Structure R] (a b : R) : Prop := a = sAnd a b
end StructureOps

/-- The class `biHeytingClass` of bi-Heyting algebras in `CategoryTheory.Bundled.{w}
biIntLang.Structure`, defined by the bounded lattice axioms (P1)–(P8) together with the
residuation laws `(ResI)` and `(ResE)` under `a ≤ b := (a = a ∧ b)`. -/
def biHeytingClass : Set (CategoryTheory.Bundled.{w} biIntLang.Structure) :=
  {A : CategoryTheory.Bundled.{w} biIntLang.Structure |
    (∀ a : A, Structure.funMap andOp ![a, Structure.funMap topOp default] = a) ∧
    (∀ a : A, Structure.funMap orOp ![a, Structure.funMap botOp default] = a) ∧
    (∀ a b : A, Structure.funMap andOp ![a, b] = Structure.funMap andOp ![b, a]) ∧
    (∀ a b c : A, Structure.funMap andOp ![a, Structure.funMap andOp ![b, c] ] =
        Structure.funMap andOp ![Structure.funMap andOp ![a, b], c]) ∧
    (∀ a b : A, Structure.funMap andOp ![a, Structure.funMap orOp ![a, b] ] = a) ∧
    (∀ a b : A, Structure.funMap orOp ![a, b] = Structure.funMap orOp ![b, a]) ∧
    (∀ a b c : A, Structure.funMap orOp ![a, Structure.funMap orOp ![b, c] ] =
        Structure.funMap orOp ![Structure.funMap orOp ![a, b], c]) ∧
    (∀ a b : A, Structure.funMap orOp ![a, Structure.funMap andOp ![a, b] ] = a) ∧
    (∀ a b c : A,
      (let ab := Structure.funMap andOp ![a, b]; ab = Structure.funMap andOp ![ab, c]) ↔
      a = Structure.funMap andOp ![a, Structure.funMap impOp ![b, c] ]) ∧
    (∀ a b c : A,
      a = Structure.funMap andOp ![a, Structure.funMap orOp ![b, c] ] ↔
      (let ab := Structure.funMap exclOp ![a, b]; ab = Structure.funMap andOp ![ab, c]))}

/-- Definitional equality for `biHeytingClass`. -/
theorem biHeytingClass_def :
    biHeytingClass.{w} =
      {A : CategoryTheory.Bundled.{w} biIntLang.Structure |
        (∀ a : A, Structure.funMap andOp ![a, Structure.funMap topOp default] = a) ∧
        (∀ a : A, Structure.funMap orOp ![a, Structure.funMap botOp default] = a) ∧
        (∀ a b : A, Structure.funMap andOp ![a, b] = Structure.funMap andOp ![b, a]) ∧
        (∀ a b c : A, Structure.funMap andOp ![a, Structure.funMap andOp ![b, c] ] =
            Structure.funMap andOp ![Structure.funMap andOp ![a, b], c]) ∧
        (∀ a b : A, Structure.funMap andOp ![a, Structure.funMap orOp ![a, b] ] = a) ∧
        (∀ a b : A, Structure.funMap orOp ![a, b] = Structure.funMap orOp ![b, a]) ∧
        (∀ a b c : A, Structure.funMap orOp ![a, Structure.funMap orOp ![b, c] ] =
            Structure.funMap orOp ![Structure.funMap orOp ![a, b], c]) ∧
        (∀ a b : A, Structure.funMap orOp ![a, Structure.funMap andOp ![a, b] ] = a) ∧
        (∀ a b c : A,
          (let ab := Structure.funMap andOp ![a, b]; ab = Structure.funMap andOp ![ab, c]) ↔
          a = Structure.funMap andOp ![a, Structure.funMap impOp ![b, c] ]) ∧
        (∀ a b c : A,
          a = Structure.funMap andOp ![a, Structure.funMap orOp ![b, c] ] ↔
          (let ab := Structure.funMap exclOp ![a, b]; ab = Structure.funMap andOp ![ab, c]))} := rfl

private structure BoundLatAx (R : Type w) [biIntLang.Structure R] : Prop where
  p1 : ∀ a : R, sAnd a sTop = a
  p2 : ∀ a : R, sOr a sBot = a
  p3 : ∀ a b : R, sAnd a b = sAnd b a
  p4 : ∀ a b c : R, sAnd a (sAnd b c) = sAnd (sAnd a b) c
  p5 : ∀ a b : R, sAnd a (sOr a b) = a
  p6 : ∀ a b : R, sOr a b = sOr b a
  p7 : ∀ a b c : R, sOr a (sOr b c) = sOr (sOr a b) c
  p8 : ∀ a b : R, sOr a (sAnd a b) = a

@[instance_reducible]
private def latticeOfBoundLat {R : Type w} [biIntLang.Structure R] (h : BoundLatAx R) :
    Lattice R :=
  let _ : Max R := ⟨sOr⟩; let _ : Min R := ⟨sAnd⟩
  Lattice.mk' h.p6 (fun a b c ↦ (h.p7 a b c).symm) h.p3
    (fun a b c ↦ (h.p4 a b c).symm) h.p8 h.p5

private lemma latticeOfBoundLat_le_iff {R : Type w} [biIntLang.Structure R] (h : BoundLatAx R)
    (a b : R) : (latticeOfBoundLat h).le a b ↔ sLe a b :=
  ⟨fun hab ↦ by change sOr a b = b at hab; rw [sLe, ← hab, h.p5],
   fun hab ↦ by change sOr a b = b; rw [sLe] at hab; rw [hab, h.p6, h.p3, h.p8]⟩

@[instance_reducible]
private def biheytingOfAxioms {R : Type w} [biIntLang.Structure R] (h : BoundLatAx R)
    (resI : ∀ a b c : R, sLe (sAnd a b) c ↔ sLe a (sImp b c))
    (resE : ∀ a b c : R, sLe a (sOr b c) ↔ sLe (sExcl a b) c) : BiheytingAlgebra R :=
  let lat := latticeOfBoundLat h; let le_iff := latticeOfBoundLat_le_iff h
  { __ := lat, top := sTop, bot := sBot, himp := sImp, compl := fun a ↦ sImp a sBot
    sdiff := sExcl, hnot := fun a ↦ sExcl sTop a
    le_top := fun a ↦ (le_iff a sTop).mpr (h.p1 a).symm
    bot_le := fun a ↦ by change sOr sBot a = a; rw [h.p6, h.p2]
    le_himp_iff := fun a b c ↦ by simp only [le_iff]; exact (resI a b c).symm
    himp_bot := fun _ ↦ rfl
    sdiff_le_iff := fun a b c ↦ by simp only [le_iff]; exact (resE a b c).symm
    top_sdiff := fun _ ↦ rfl }

private lemma biheytingOfAxioms_eq {R : Type w} (str : biIntLang.Structure R)
    (h : @BoundLatAx R str)
    (resI : ∀ a b c : R, @sLe R str (sAnd a b) c ↔ @sLe R str a (sImp b c))
    (resE : ∀ a b c : R, @sLe R str a (sOr b c) ↔ @sLe R str (sExcl a b) c) :
    @biIntStructureOfBiheyting R (@biheytingOfAxioms R str h resI resE) = str := by
  let inst := @biheytingOfAxioms R str h resI resE
  apply Language.Structure.ext
  · funext _ f x
    cases f with
    | top => rw [← (funext finZeroElim : default = x)]; rfl
    | bot => rw [← (funext finZeroElim : default = x)]; rfl
    | and => rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]; rfl
    | or => rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]; rfl
    | imp => rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]; rfl
    | excl => rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]; rfl
  · funext _ r; exact PEmpty.elim r

private lemma resI_of_eqs {R : Type w} [biIntLang.Structure R] (h : BoundLatAx R)
    (h1 : ∀ a b : R, sAnd a (sImp a b) = sAnd a b) (h2 : ∀ a b : R, sAnd (sImp a b) b = b)
    (h3 : ∀ a b c : R, sImp a (sAnd b c) = sAnd (sImp a b) (sImp a c))
    (h4 : ∀ a : R, sImp a a = sTop) :
    ∀ a b c : R, sLe (sAnd a b) c ↔ sLe a (sImp b c) := by
  let _ := latticeOfBoundLat h; have le_iff := latticeOfBoundLat_le_iff h
  intro a b c; simp only [← le_iff]
  refine ⟨fun habc ↦ ?_, fun habc ↦ ?_⟩
  · have hmono : sImp b (sAnd a b) ≤ sImp b c := by
      have hmin : sAnd (sAnd a b) c = sAnd a b := ((le_iff _ _).mp habc).symm
      rw [le_iff, sLe, ← h3, hmin]
    have ha : a ≤ sImp b a := (le_iff _ _).mpr (by rw [sLe, h.p3]; exact (h2 b a).symm)
    exact ha.trans ((by rw [h3, h4, h.p1] : sImp b (sAnd a b) = sImp b a) ▸ hmono)
  · have hinf : sAnd a b ≤ sAnd (sImp b c) b := inf_le_inf_right b habc
    exact hinf.trans ((by rw [h.p3, h1] : sAnd (sImp b c) b = sAnd b c) ▸ inf_le_right)

private lemma resE_of_eqs {R : Type w} [biIntLang.Structure R] (h : BoundLatAx R)
    (c1 : ∀ a b : R, sOr b (sExcl a b) = sOr a b) (c2 : ∀ a b : R, sOr (sExcl a b) a = a)
    (c3 : ∀ a b c : R, sExcl (sOr a b) c = sOr (sExcl a c) (sExcl b c))
    (c4 : ∀ a : R, sExcl a a = sBot) :
    ∀ a b c : R, sLe a (sOr b c) ↔ sLe (sExcl a b) c := by
  let _ := latticeOfBoundLat h; have le_iff := latticeOfBoundLat_le_iff h
  intro a b c; simp only [← le_iff]
  refine ⟨fun habc ↦ ?_, fun habc ↦ ?_⟩
  · have hmono : sExcl a b ≤ sExcl (sOr b c) b := by
      have hmax : sOr a (sOr b c) = sOr b c := habc
      change sOr (sExcl a b) (sExcl (sOr b c) b) = sExcl (sOr b c) b; rw [← c3, hmax]
    exact ((by rw [c3, c4, h.p6, h.p2] : sExcl (sOr b c) b = sExcl c b) ▸ hmono).trans (c2 c b)
  · have hsup : sOr b (sExcl a b) ≤ sOr b c := sup_le_sup_left habc b
    rw [c1] at hsup; exact le_sup_left.trans hsup

/-- A bundled `biIntLang`-structure `A` lies in `biHeytingClass` iff `A` carries a Mathlib
`BiheytingAlgebra` instance whose induced `biIntLang.Structure` equals `A.str`. -/
theorem mem_biHeytingClass_iff {A : CategoryTheory.Bundled.{w} biIntLang.Structure} :
    A ∈ biHeytingClass.{w} ↔
      ∃ inst : BiheytingAlgebra A, @biIntStructureOfBiheyting A inst = A.str := by
  rcases A with ⟨R, str⟩
  change CategoryTheory.Bundled.mk R str ∈ biHeytingClass.{w} ↔
    ∃ inst : BiheytingAlgebra R, @biIntStructureOfBiheyting R inst = str
  rw [biHeytingClass_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p1, p2, p3, p4, p5, p6, p7, p8, resI, resE⟩ ↦ ?_, fun ⟨_, hstr⟩ ↦ ?_⟩
  · let hb : @BoundLatAx R str := ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
    exact ⟨@biheytingOfAxioms R str hb resI resE, @biheytingOfAxioms_eq R str hb resI resE⟩
  · subst hstr
    refine ⟨fun a ↦ inf_top_eq a, fun a ↦ sup_bot_eq a, fun a b ↦ inf_comm a b,
      fun a b c ↦ (inf_assoc a b c).symm, fun _ _ ↦ inf_sup_self, fun a b ↦ sup_comm a b,
      fun a b c ↦ (sup_assoc a b c).symm, fun _ _ ↦ sup_inf_self, ?_, ?_⟩
    · intro a b c; change a ⊓ b = (a ⊓ b) ⊓ c ↔ a = a ⊓ (b ⇨ c)
      rw [eq_comm, inf_eq_left, eq_comm (a := a), inf_eq_left]; exact le_himp_iff.symm
    · intro a b c; change a = a ⊓ (b ⊔ c) ↔ a \ b = (a \ b) ⊓ c
      rw [eq_comm, inf_eq_left, eq_comm (a := a \ b), inf_eq_left]; exact sdiff_le_iff.symm

section SatisfiesEqAxiom
attribute [local instance] biIntStructureOfBiheyting
private lemma satisfies_biheytingEqAxiom (R : Type w) [BiheytingAlgebra R]
    (ax : BiheytingEqAxiom) :
    SatisfiesEquation R ax.toFinEquation.2.1 ax.toFinEquation.2.2 := by
  cases ax <;> simp only [satisfiesEquation_iff, BiheytingEqAxiom.toFinEquation] <;> intro v <;>
    simp only [Term.realize_functions_apply₂, Term.realize_func, Term.realize_var]
  · exact inf_top_eq _
  · exact sup_bot_eq _
  · exact inf_comm _ _
  · exact (inf_assoc _ _ _).symm
  · exact inf_sup_self
  · exact sup_comm _ _
  · exact (sup_assoc _ _ _).symm
  · exact sup_inf_self
  · exact inf_himp_self _ _
  · exact inf_of_le_right le_himp
  · exact himp_inf_distrib _ _ _
  · exact himp_self
  · exact (sup_sdiff_self (v 1) (v 0)).trans (sup_comm _ _)
  · exact sup_sdiff_right
  · exact sup_sdiff_distrib _ _ _
  · exact @sdiff_self R _ (v 0)
end SatisfiesEqAxiom

section BiheytingVariety
private lemma finEq_eval₁ {R : Type w} [biIntLang.Structure R] {s t : biIntLang.Term (Fin 1)}
    (h : SatisfiesEquation R s t) (a : R) :
    s.realize ![a] = t.realize ![a] := h ![a]

private lemma finEq_eval₂ {R : Type w} [biIntLang.Structure R] {s t : biIntLang.Term (Fin 2)}
    (h : SatisfiesEquation R s t) (a b : R) :
    s.realize ![a, b] = t.realize ![a, b] := h ![a, b]

private lemma finEq_eval₃ {R : Type w} [biIntLang.Structure R] {s t : biIntLang.Term (Fin 3)}
    (h : SatisfiesEquation R s t) (a b c : R) :
    s.realize ![a, b, c] = t.realize ![a, b, c] := h ![a, b, c]

/-- `biHeytingClass` coincides with the equational model class of `biHeytingFinEquations`. -/
theorem biHeytingClass_eq_modelsFinEquations :
    biHeytingClass.{w} = biIntLang.modelsFinEquations biHeytingFinEquations := by
  ext A; rw [mem_biHeytingClass_iff, mem_modelsFinEquations_iff, biHeytingFinEquations_def]
  rcases A with ⟨R, str⟩
  change (∃ inst : BiheytingAlgebra R, @biIntStructureOfBiheyting R inst = str) ↔
    ∀ e ∈ Set.range BiheytingEqAxiom.toFinEquation, @SatisfiesEquation biIntLang R str _ e.2.1 e.2.2
  constructor
  · rintro ⟨_, hstr⟩ e ⟨ax, rfl⟩; subst hstr; exact satisfies_biheytingEqAxiom R ax
  · intro hA; let _ := str
    have hsat (ax : BiheytingEqAxiom) :
        SatisfiesEquation R ax.toFinEquation.2.1 ax.toFinEquation.2.2 :=
      hA ax.toFinEquation ⟨ax, rfl⟩
    have hfin0 (f : Fin 0 → R) : f = Matrix.vecEmpty := funext finZeroElim
    have hb : BoundLatAx R :=
      ⟨fun a ↦ by
        simpa [BiheytingEqAxiom.toFinEquation, sTop, hfin0] using finEq_eval₁ (hsat .p1) a,
       fun a ↦ by
        simpa [BiheytingEqAxiom.toFinEquation, sBot, hfin0] using finEq_eval₁ (hsat .p2) a,
       fun a b ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₂ (hsat .p3) a b,
       fun a b c ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₃ (hsat .p4) a b c,
       fun a b ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₂ (hsat .p5) a b,
       fun a b ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₂ (hsat .p6) a b,
       fun a b c ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₃ (hsat .p7) a b c,
       fun a b ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₂ (hsat .p8) a b⟩
    have resI := resI_of_eqs hb
      (fun a b ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₂ (hsat .h1) a b)
      (fun a b ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₂ (hsat .h2) a b)
      (fun a b c ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₃ (hsat .h3) a b c)
      (fun a ↦ by
        simpa [BiheytingEqAxiom.toFinEquation, sTop, hfin0] using finEq_eval₁ (hsat .h4) a)
    have resE := resE_of_eqs hb
      (fun a b ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₂ (hsat .c1) a b)
      (fun a b ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₂ (hsat .c2) a b)
      (fun a b c ↦ by simpa [BiheytingEqAxiom.toFinEquation] using finEq_eval₃ (hsat .c3) a b c)
      (fun a ↦ by
        simpa [BiheytingEqAxiom.toFinEquation, sBot, hfin0] using finEq_eval₁ (hsat .c4) a)
    exact ⟨biheytingOfAxioms hb resI resE, biheytingOfAxioms_eq str hb resI resE⟩
end BiheytingVariety

/-- `biHeytingClass` is an equational variety over `biIntLang`. -/
theorem isEquationalVariety_biHeytingClass : biIntLang.IsEquationalVariety biHeytingClass.{w} :=
  ⟨biHeytingFinEquations, biHeytingClass_eq_modelsFinEquations⟩

/-- Three core bi-Heyting inequalities: `￢(￢a) ≤ a`, `a ≤ b ⊔ (a \ b)`, and `a \ b ≤ a ⊓ ￢b`. -/
theorem biHeyting_props {α : Type*} [BiheytingAlgebra α] (a b : α) :
    ￢(￢a) ≤ a ∧ a ≤ b ⊔ (a \ b) ∧ a \ b ≤ a ⊓ ￢b :=
  ⟨hnot_hnot_le, le_sup_sdiff, sdiff_le_inf_hnot⟩

/-! ### Axiomatic Generalized Hilbert Calculi `wBIH` and `sBIH` -/

/-- The 14 axiom schemas `A₁`–`A₁₄` of the bi-intuitionistic generalized Hilbert calculi. -/
inductive BiIntAxiom : BiIntFormula → Prop
  /-- `A₁`: `φ → (ψ → φ)`. -/ | a1 (φ ψ : BiIntFormula) : BiIntAxiom (φ.imp (ψ.imp φ))
  /-- `A₂`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | a2 (φ ψ χ : BiIntFormula) : BiIntAxiom ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- `A₃`: `φ → (φ ∨ ψ)`. -/ | a3 (φ ψ : BiIntFormula) : BiIntAxiom (φ.imp (φ.or ψ))
  /-- `A₄`: `ψ → (φ ∨ ψ)`. -/ | a4 (φ ψ : BiIntFormula) : BiIntAxiom (ψ.imp (φ.or ψ))
  /-- `A₅`: `(φ → χ) → ((ψ → χ) → ((φ ∨ ψ) → χ))`. -/
  | a5 (φ ψ χ : BiIntFormula) : BiIntAxiom ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- `A₆`: `(φ ∧ ψ) → φ`. -/ | a6 (φ ψ : BiIntFormula) : BiIntAxiom ((φ.and ψ).imp φ)
  /-- `A₇`: `(φ ∧ ψ) → ψ`. -/ | a7 (φ ψ : BiIntFormula) : BiIntAxiom ((φ.and ψ).imp ψ)
  /-- `A₈`: `(χ → φ) → ((χ → ψ) → (χ → (φ ∧ ψ)))`. -/
  | a8 (φ ψ χ : BiIntFormula) : BiIntAxiom ((χ.imp φ).imp ((χ.imp ψ).imp (χ.imp (φ.and ψ))))
  /-- `A₉`: `⊥ → φ`. -/ | a9 (φ : BiIntFormula) : BiIntAxiom (BiIntFormula.bot.imp φ)
  /-- `A₁₀`: `φ → ⊤`. -/ | a10 (φ : BiIntFormula) : BiIntAxiom (φ.imp BiIntFormula.top)
  /-- `A₁₁`: `φ → (ψ ∨ (φ ≺ ψ))`. -/
  | a11 (φ ψ : BiIntFormula) : BiIntAxiom (φ.imp (ψ.or (φ.excl ψ)))
  /-- `A₁₂`: `(φ ≺ ψ) → ~(φ → ψ)`. -/
  | a12 (φ ψ : BiIntFormula) : BiIntAxiom ((φ.excl ψ).imp (φ.imp ψ).wneg)
  /-- `A₁₃`: `((φ ≺ ψ) ≺ χ) → (φ ≺ (ψ ∨ χ))`. -/
  | a13 (φ ψ χ : BiIntFormula) : BiIntAxiom (((φ.excl ψ).excl χ).imp (φ.excl (ψ.or χ)))
  /-- `A₁₄`: `¬(φ ≺ ψ) → (φ → ψ)`. -/
  | a14 (φ ψ : BiIntFormula) : BiIntAxiom ((φ.excl ψ).neg.imp (φ.imp ψ))

/-- `BiIntAxiom` is closed under uniform substitution. -/
theorem BiIntAxiom.subst {φ : BiIntFormula} (h : BiIntAxiom φ) (σ : ℕ → BiIntFormula) :
    BiIntAxiom (φ.subst σ) := by
  cases h <;> simp only [BiIntFormula.subst_imp, BiIntFormula.subst_or, BiIntFormula.subst_and,
    BiIntFormula.subst_bot, BiIntFormula.subst_top, BiIntFormula.subst_excl,
    BiIntFormula.subst_wneg, BiIntFormula.subst_neg] <;> first
    | exact .a1 _ _ | exact .a2 _ _ _ | exact .a3 _ _ | exact .a4 _ _ | exact .a5 _ _ _
    | exact .a6 _ _ | exact .a7 _ _ | exact .a8 _ _ _ | exact .a9 _ | exact .a10 _
    | exact .a11 _ _ | exact .a12 _ _ | exact .a13 _ _ _ | exact .a14 _ _

/-- Weak bi-intuitionistic generalized Hilbert calculus `wBIHPrv Γ φ` (`(wDN)` empty context). -/
inductive wBIHPrv : Set BiIntFormula → BiIntFormula → Prop
  /-- Axiom schema `(Ax)`. -/ | ax {Γ φ} : BiIntAxiom φ → wBIHPrv Γ φ
  /-- Hypothesis `(El)`. -/ | el {Γ φ} : φ ∈ Γ → wBIHPrv Γ φ
  /-- Modus ponens `(MP)`. -/ | mp {Γ φ ψ} : wBIHPrv Γ φ → wBIHPrv Γ (φ.imp ψ) → wBIHPrv Γ ψ
  /-- Weak double-negation `(wDN)`. -/ | wDN {Γ φ} : wBIHPrv ∅ φ → wBIHPrv Γ φ.dn

/-- Strong bi-intuitionistic generalized Hilbert calculus `sBIHPrv Γ φ` (unrestricted `(sDN)`). -/
inductive sBIHPrv : Set BiIntFormula → BiIntFormula → Prop
  /-- Axiom schema `(Ax)`. -/ | ax {Γ φ} : BiIntAxiom φ → sBIHPrv Γ φ
  /-- Hypothesis `(El)`. -/ | el {Γ φ} : φ ∈ Γ → sBIHPrv Γ φ
  /-- Modus ponens `(MP)`. -/ | mp {Γ φ ψ} : sBIHPrv Γ φ → sBIHPrv Γ (φ.imp ψ) → sBIHPrv Γ ψ
  /-- Strong double-negation `(sDN)`. -/ | sDN {Γ φ} : sBIHPrv Γ φ → sBIHPrv Γ φ.dn

namespace wBIHPrv

/-- Monotonicity (weakening) for `wBIHPrv`. -/
theorem mono {Γ Δ : Set BiIntFormula} {φ : BiIntFormula} (hsub : Γ ⊆ Δ)
    (h : wBIHPrv Γ φ) : wBIHPrv Δ φ := by
  induction h generalizing Δ with
  | ax hax => exact ax hax | el hel => exact el (hsub hel)
  | mp _ _ ih₁ ih₂ => exact mp (ih₁ hsub) (ih₂ hsub) | wDN hw => exact wDN hw
/-- Cut rule for `wBIHPrv`. -/
theorem cut {Γ Δ : Set BiIntFormula} {φ : BiIntFormula} (h : wBIHPrv Γ φ)
    (hΔ : ∀ ψ ∈ Γ, wBIHPrv Δ ψ) : wBIHPrv Δ φ := by
  induction h with
  | ax hax => exact ax hax | el hel => exact hΔ _ hel
  | mp _ _ ih₁ ih₂ => exact mp (ih₁ hΔ) (ih₂ hΔ) | wDN hw => exact wDN hw
/-- Substitution invariance (structurality) for `wBIHPrv`. -/
theorem subst {Γ : Set BiIntFormula} {φ : BiIntFormula} (h : wBIHPrv Γ φ)
    (σ : ℕ → BiIntFormula) : wBIHPrv ((·.subst σ) '' Γ) (φ.subst σ) := by
  induction h with
  | ax hax => exact ax (hax.subst σ) | el hel => exact el (Set.mem_image_of_mem _ hel)
  | mp _ _ ih₁ ih₂ => exact mp ih₁ (by simpa using ih₂)
  | wDN _ ih => rw [BiIntFormula.subst_dn]; exact wDN (by simpa using ih)
/-- Finitariness of `wBIHPrv`. -/
theorem isFinitary {Γ : Set BiIntFormula} {φ : BiIntFormula} (h : wBIHPrv Γ φ) :
    ∃ Δ : Finset BiIntFormula, (Δ : Set BiIntFormula) ⊆ Γ ∧ wBIHPrv Δ φ := by
  classical
  induction h with
  | ax hax => exact ⟨∅, by simp, ax hax⟩
  | el hel => exact ⟨{_}, by simpa using hel, el (by simp)⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, h₁, d₁⟩; rcases ih₂ with ⟨Δ₂, h₂, d₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by simp [Set.union_subset_iff, h₁, h₂],
      mp (d₁.mono (by simp)) (d₂.mono (by simp))⟩
  | wDN hw => exact ⟨∅, by simp, wDN hw⟩
/-- Identity `Γ ⊢ φ → φ` in `wBIHPrv`. -/
theorem imp_refl (Γ : Set BiIntFormula) (φ : BiIntFormula) : wBIHPrv Γ (φ.imp φ) :=
  mp (ax (.a1 φ φ)) (mp (ax (.a1 φ (φ.imp φ))) (ax (.a2 φ (φ.imp φ) φ)))
/-- Verum `Γ ⊢ ⊤` in `wBIHPrv`. -/
theorem top (Γ : Set BiIntFormula) : wBIHPrv Γ BiIntFormula.top :=
  mp (imp_refl Γ BiIntFormula.top) (ax (.a10 _))

private lemma deduction_gen {Δ : Set BiIntFormula} {ψ : BiIntFormula} (h : wBIHPrv Δ ψ) :
    ∀ {Γ : Set BiIntFormula} {φ : BiIntFormula}, Δ = insert φ Γ → wBIHPrv Γ (φ.imp ψ) := by
  induction h with
  | ax hax => intro Γ φ _; exact mp (ax hax) (ax (.a1 _ _))
  | el hel =>
    intro Γ φ hΔ; subst hΔ
    rcases hel with rfl | hΓ
    · exact imp_refl Γ _
    · exact mp (el hΓ) (ax (.a1 _ _))
  | mp _ _ ih₁ ih₂ => intro Γ φ hΔ; exact mp (ih₁ hΔ) (mp (ih₂ hΔ) (ax (.a2 φ _ _)))
  | wDN hw => intro Γ φ _; exact mp (wDN hw) (ax (.a1 _ _))

/-- Forward deduction theorem for `wBIHPrv`. -/
theorem deduction {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : wBIHPrv (insert φ Γ) ψ) : wBIHPrv Γ (φ.imp ψ) := deduction_gen h rfl
/-- Detachment for `wBIHPrv`. -/
theorem detachment {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : wBIHPrv Γ (φ.imp ψ)) : wBIHPrv (insert φ Γ) ψ :=
  mp (el (Set.mem_insert φ Γ)) (h.mono (Set.subset_insert φ Γ))
/-- Deduction-detachment theorem for `wBIHPrv`. -/
theorem deduction_iff {Γ : Set BiIntFormula} {φ ψ : BiIntFormula} :
    wBIHPrv (insert φ Γ) ψ ↔ wBIHPrv Γ (φ.imp ψ) := ⟨deduction, detachment⟩
/-- Transitivity of implication in `wBIHPrv`. -/
theorem imp_trans {Γ : Set BiIntFormula} {φ ψ χ : BiIntFormula}
    (h₁ : wBIHPrv Γ (φ.imp ψ)) (h₂ : wBIHPrv Γ (ψ.imp χ)) : wBIHPrv Γ (φ.imp χ) :=
  deduction (mp (detachment h₁) (h₂.mono (Set.subset_insert φ Γ)))
/-- Conjunction introduction in `wBIHPrv`. -/
theorem and_intro {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h₁ : wBIHPrv Γ φ) (h₂ : wBIHPrv Γ ψ) : wBIHPrv Γ (φ.and ψ) :=
  mp (top Γ) (mp (mp h₂ (ax (.a1 _ _))) (mp (mp h₁ (ax (.a1 _ _))) (ax (.a8 _ _ _))))
/-- Left conjunction elimination in `wBIHPrv`. -/
theorem and_elim_left {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : wBIHPrv Γ (φ.and ψ)) : wBIHPrv Γ φ := mp h (ax (.a6 φ ψ))
/-- Right conjunction elimination in `wBIHPrv`. -/
theorem and_elim_right {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : wBIHPrv Γ (φ.and ψ)) : wBIHPrv Γ ψ := mp h (ax (.a7 φ ψ))
/-- Left disjunction introduction in `wBIHPrv`. -/
theorem or_intro_left {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : wBIHPrv Γ φ) : wBIHPrv Γ (φ.or ψ) := mp h (ax (.a3 φ ψ))
/-- Right disjunction introduction in `wBIHPrv`. -/
theorem or_intro_right {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : wBIHPrv Γ ψ) : wBIHPrv Γ (φ.or ψ) := mp h (ax (.a4 φ ψ))
/-- Disjunction elimination in `wBIHPrv`. -/
theorem or_elim {Γ : Set BiIntFormula} {φ ψ χ : BiIntFormula}
    (h : wBIHPrv Γ (φ.or ψ)) (h₁ : wBIHPrv Γ (φ.imp χ)) (h₂ : wBIHPrv Γ (ψ.imp χ)) :
    wBIHPrv Γ χ := mp h (mp h₂ (mp h₁ (ax (.a5 φ ψ χ))))
/-- Ex falso quodlibet in `wBIHPrv`. -/
theorem efq {Γ : Set BiIntFormula} {φ : BiIntFormula} (h : wBIHPrv Γ BiIntFormula.bot) :
    wBIHPrv Γ φ := mp h (ax (.a9 φ))
/-- Contraposition in `wBIHPrv`. -/
theorem contrapos {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : wBIHPrv Γ (φ.imp ψ)) : wBIHPrv Γ (ψ.neg.imp φ.neg) :=
  deduction (deduction (mp (mp (el (Set.mem_insert _ _))
    (h.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))
    (el (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
/-- Reflexivity of bi-implication in `wBIHPrv`. -/
theorem biimp_refl (Γ : Set BiIntFormula) (φ : BiIntFormula) : wBIHPrv Γ (φ.biimp φ) :=
  and_intro (imp_refl Γ φ) (imp_refl Γ φ)
/-- Symmetry of bi-implication in `wBIHPrv`. -/
theorem biimp_symm {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : wBIHPrv Γ (φ.biimp ψ)) : wBIHPrv Γ (ψ.biimp φ) :=
  and_intro (and_elim_right h) (and_elim_left h)
/-- Transitivity of bi-implication in `wBIHPrv`. -/
theorem biimp_trans {Γ : Set BiIntFormula} {φ ψ χ : BiIntFormula}
    (h₁ : wBIHPrv Γ (φ.biimp ψ)) (h₂ : wBIHPrv Γ (ψ.biimp χ)) : wBIHPrv Γ (φ.biimp χ) :=
  and_intro (imp_trans (and_elim_left h₁) (and_elim_left h₂))
    (imp_trans (and_elim_right h₂) (and_elim_right h₁))
/-- Characterization of bi-implication in `wBIHPrv`. -/
theorem biimp_iff {Γ : Set BiIntFormula} {φ ψ : BiIntFormula} :
    wBIHPrv Γ (φ.biimp ψ) ↔ wBIHPrv Γ (φ.imp ψ) ∧ wBIHPrv Γ (ψ.imp φ) :=
  ⟨fun h ↦ ⟨and_elim_left h, and_elim_right h⟩, fun ⟨h₁, h₂⟩ ↦ and_intro h₁ h₂⟩
/-- Congruence of implication with respect to bi-implication in `wBIHPrv`. -/
theorem imp_congr {Γ : Set BiIntFormula} {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : wBIHPrv Γ (φ₁.biimp φ₂)) (hψ : wBIHPrv Γ (ψ₁.biimp ψ₂)) :
    wBIHPrv Γ ((φ₁.imp ψ₁).biimp (φ₂.imp ψ₂)) := by
  have aux {a₁ a₂ b₁ b₂ : BiIntFormula} (ha : wBIHPrv Γ (a₂.imp a₁)) (hb : wBIHPrv Γ (b₁.imp b₂)) :
      wBIHPrv Γ ((a₁.imp b₁).imp (a₂.imp b₂)) :=
    deduction (imp_trans (ha.mono (Set.subset_insert _ _))
      (imp_trans (el (Set.mem_insert _ _)) (hb.mono (Set.subset_insert _ _))))
  exact and_intro (aux (and_elim_right hφ) (and_elim_left hψ))
    (aux (and_elim_left hφ) (and_elim_right hψ))
/-- Characterization of `conjList l` derivability in `wBIHPrv`. -/
theorem conjList_iff {Γ : Set BiIntFormula} {l : List BiIntFormula} :
    wBIHPrv Γ (BiIntFormula.conjList l) ↔ ∀ ψ ∈ l, wBIHPrv Γ ψ := by
  induction l with
  | nil => simp [top]
  | cons φ l ih =>
    refine ⟨fun h ψ hψ ↦ ?_, fun h ↦ and_intro (h φ (.head _)) (ih.mpr fun ψ hm ↦ h ψ (.tail _ hm))⟩
    rcases List.mem_cons.mp hψ with rfl | hmem
    · exact and_elim_left h
    · exact (ih.mp (and_elim_right h)) ψ hmem
/-- Context equivalence between `Γ ∪ {ψ | ψ ∈ l}` and `insert (conjList l) Γ` in `wBIHPrv`. -/
theorem conjList_union_iff {Γ : Set BiIntFormula} {l : List BiIntFormula} {φ : BiIntFormula} :
    wBIHPrv (Γ ∪ {ψ | ψ ∈ l}) φ ↔ wBIHPrv (insert (BiIntFormula.conjList l) Γ) φ :=
  ⟨fun h ↦ h.cut fun _ hψ ↦ hψ.elim (fun hΓ ↦ el (Set.mem_insert_of_mem _ hΓ))
      ((conjList_iff.mp (el (Set.mem_insert _ _))) _),
   fun h ↦ h.cut fun _ hψ ↦ hψ.elim (fun heq ↦ heq ▸ conjList_iff.mpr fun _ hθ ↦ el (Or.inr hθ))
      (fun hΓ ↦ el (Or.inl hΓ))⟩
/-- Bi-intuitionistic law of excluded middle (`BiLEM`): `Γ ⊢ φ ∨ ~φ` in `wBIHPrv`. -/
theorem biLEM (Γ : Set BiIntFormula) (φ : BiIntFormula) : wBIHPrv Γ (φ.or φ.wneg) :=
  mp (top Γ) (ax (.a11 BiIntFormula.top φ))
/-- Double-negation elimination for `dn` (`¬~φ → φ`) in `wBIHPrv`. -/
theorem dn_elim (Γ : Set BiIntFormula) (φ : BiIntFormula) : wBIHPrv Γ (φ.dn.imp φ) :=
  deduction <| or_elim (biLEM (insert φ.dn Γ) φ) (imp_refl _ φ) <|
    deduction <| efq (mp (el (Set.mem_insert _ _))
      (el (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
/-- Forward half of dual residuation in `wBIHPrv`. -/
theorem imp_or_of_excl_imp {Γ : Set BiIntFormula} {φ ψ χ : BiIntFormula}
    (h : wBIHPrv Γ ((φ.excl ψ).imp χ)) : wBIHPrv Γ (φ.imp (ψ.or χ)) :=
  deduction <| or_elim (mp (el (Set.mem_insert φ Γ)) (ax (.a11 φ ψ)))
    (ax (.a3 ψ χ)) (imp_trans (h.mono (Set.subset_insert φ Γ)) (ax (.a4 ψ χ)))

end wBIHPrv

/-- Dual residuation in empty context for `wBIHPrv`: `∅ ⊢ (φ ≺ ψ) → χ ↔ ∅ ⊢ φ → (ψ ∨ χ)`. -/
theorem wBIHPrv_empty_excl_imp_iff (φ ψ χ : BiIntFormula) :
    wBIHPrv ∅ ((φ.excl ψ).imp χ) ↔ wBIHPrv ∅ (φ.imp (ψ.or χ)) := by
  refine ⟨wBIHPrv.imp_or_of_excl_imp, fun h ↦ ?_⟩
  have hdn : wBIHPrv ∅ ((φ.imp (ψ.or χ)).wneg.imp BiIntFormula.bot) := .wDN h
  have hneg := wBIHPrv.imp_trans (.ax (.a12 φ (ψ.or χ))) hdn
  exact .mp (wBIHPrv.imp_trans (.ax (.a13 φ ψ χ)) hneg) (.ax (.a14 (φ.excl ψ) χ))

namespace wBIHPrv

/-- Distribution of `dn` over implication in `wBIHPrv`: `Γ ⊢ ¬~(φ → ψ) → (¬~φ → ¬~ψ)`. -/
theorem dn_imp_distrib (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    wBIHPrv Γ ((φ.imp ψ).dn.imp (φ.dn.imp ψ.dn)) := by
  have h_empty : wBIHPrv ∅ (ψ.wneg.imp (φ.wneg.or (φ.imp ψ).wneg)) := by
    rw [BiIntFormula.wneg_def, wBIHPrv_empty_excl_imp_iff]
    refine mp ?_ (ax (.a1 _ _))
    refine or_elim (biLEM ∅ φ) (deduction ?_) (deduction (or_intro_right (or_intro_left
      (el (Set.mem_insert _ _)))))
    refine or_elim (biLEM _ (φ.imp ψ)) (deduction ?_) (deduction (or_intro_right (or_intro_right
      (el (Set.mem_insert _ _)))))
    exact or_intro_left (mp (el (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (el (Set.mem_insert _ _)))
  apply deduction; apply deduction; apply deduction
  refine or_elim (mp (el (Set.mem_insert _ _)) (h_empty.mono (Set.empty_subset _)))
    (deduction (mp (el (Set.mem_insert _ _))
      (el (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
    (deduction (mp (el (Set.mem_insert _ _))
      (el (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))))
/-- Distribution of iterated `dnIter n` over implication in `wBIHPrv`. -/
theorem dnIter_imp_distrib (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) (n : ℕ) :
    wBIHPrv Γ ((BiIntFormula.dnIter n (φ.imp ψ)).imp
      ((BiIntFormula.dnIter n φ).imp (BiIntFormula.dnIter n ψ))) := by
  induction n generalizing Γ with
  | zero => exact imp_refl Γ (φ.imp ψ)
  | succ n ih => exact imp_trans (mp (wDN (ih ∅)) (dn_imp_distrib Γ _ _)) (dn_imp_distrib Γ _ _)
/-- Monotonicity of `dnIter` in the iteration index (`k ≤ m` gives `(¬~)^m φ → (¬~)^k φ`). -/
theorem dnIter_mono_le {k m : ℕ} (hkm : k ≤ m) (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    wBIHPrv Γ ((BiIntFormula.dnIter m φ).imp (BiIntFormula.dnIter k φ)) := by
  induction m with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkm; exact imp_refl Γ φ
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact imp_refl Γ _
    · exact imp_trans (dn_elim Γ (BiIntFormula.dnIter m φ)) (ih (Nat.lt_succ_iff.mp hlt))
/-- Monotonicity of exclusion on the left in empty context for `wBIHPrv`. -/
theorem empty_excl_mono_left {φ₁ φ₂ ψ : BiIntFormula} (h : wBIHPrv ∅ (φ₁.imp φ₂)) :
    wBIHPrv ∅ ((φ₁.excl ψ).imp (φ₂.excl ψ)) :=
  (wBIHPrv_empty_excl_imp_iff ..).mpr (imp_trans h (ax (.a11 φ₂ ψ)))
/-- Anti-monotonicity of exclusion on the right in empty context for `wBIHPrv`. -/
theorem empty_excl_mono_right {φ ψ₁ ψ₂ : BiIntFormula} (h : wBIHPrv ∅ (ψ₂.imp ψ₁)) :
    wBIHPrv ∅ ((φ.excl ψ₁).imp (φ.excl ψ₂)) :=
  (wBIHPrv_empty_excl_imp_iff ..).mpr <| imp_trans (ax (.a11 φ ψ₂)) <| deduction <|
    or_elim (el (Set.mem_insert _ _))
      (imp_trans (h.mono (Set.subset_insert _ _)) (ax (.a3 ψ₁ _))) (ax (.a4 ψ₁ _))
/-- Bi-implication congruence of exclusion in empty context for `wBIHPrv`. -/
theorem empty_excl_congr {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : wBIHPrv ∅ (φ₁.biimp φ₂)) (hψ : wBIHPrv ∅ (ψ₁.biimp ψ₂)) :
    wBIHPrv ∅ ((φ₁.excl ψ₁).biimp (φ₂.excl ψ₂)) :=
  and_intro
    (imp_trans (empty_excl_mono_left (and_elim_left hφ))
      (empty_excl_mono_right (and_elim_right hψ)))
    (imp_trans (empty_excl_mono_left (and_elim_right hφ))
      (empty_excl_mono_right (and_elim_left hψ)))

end wBIHPrv

namespace sBIHPrv

/-- Monotonicity (weakening) for `sBIHPrv`. -/
theorem mono {Γ Δ : Set BiIntFormula} {φ : BiIntFormula} (hsub : Γ ⊆ Δ)
    (h : sBIHPrv Γ φ) : sBIHPrv Δ φ := by
  induction h generalizing Δ with
  | ax hax => exact ax hax | el hel => exact el (hsub hel)
  | mp _ _ ih₁ ih₂ => exact mp (ih₁ hsub) (ih₂ hsub) | sDN _ ih => exact sDN (ih hsub)
/-- Cut rule for `sBIHPrv`. -/
theorem cut {Γ Δ : Set BiIntFormula} {φ : BiIntFormula} (h : sBIHPrv Γ φ)
    (hΔ : ∀ ψ ∈ Γ, sBIHPrv Δ ψ) : sBIHPrv Δ φ := by
  induction h with
  | ax hax => exact ax hax | el hel => exact hΔ _ hel
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂ | sDN _ ih => exact sDN ih
/-- Substitution invariance (structurality) for `sBIHPrv`. -/
theorem subst {Γ : Set BiIntFormula} {φ : BiIntFormula} (h : sBIHPrv Γ φ)
    (σ : ℕ → BiIntFormula) : sBIHPrv ((·.subst σ) '' Γ) (φ.subst σ) := by
  induction h with
  | ax hax => exact ax (hax.subst σ) | el hel => exact el (Set.mem_image_of_mem _ hel)
  | mp _ _ ih₁ ih₂ => exact mp ih₁ (by simpa using ih₂)
  | sDN _ ih => rw [BiIntFormula.subst_dn]; exact sDN ih
/-- Finitariness of `sBIHPrv`. -/
theorem isFinitary {Γ : Set BiIntFormula} {φ : BiIntFormula} (h : sBIHPrv Γ φ) :
    ∃ Δ : Finset BiIntFormula, (Δ : Set BiIntFormula) ⊆ Γ ∧ sBIHPrv Δ φ := by
  classical
  induction h with
  | ax hax => exact ⟨∅, by simp, ax hax⟩
  | el hel => exact ⟨{_}, by simpa using hel, el (by simp)⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, h₁, d₁⟩; rcases ih₂ with ⟨Δ₂, h₂, d₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by simp [Set.union_subset_iff, h₁, h₂],
      mp (d₁.mono (by simp)) (d₂.mono (by simp))⟩
  | sDN _ ih => rcases ih with ⟨Δ, hΔ, d⟩; exact ⟨Δ, hΔ, sDN d⟩

end sBIHPrv

/-- Every `wBIHPrv` derivation embeds into `sBIHPrv`. -/
theorem wBIHPrv.to_sBIHPrv {Γ : Set BiIntFormula} {φ : BiIntFormula}
    (h : wBIHPrv Γ φ) : sBIHPrv Γ φ := by
  induction h with
  | ax hax => exact .ax hax | el hel => exact .el hel
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂ | wDN _ ih => exact .sDN (ih.mono (Set.empty_subset _))

private lemma sBIHPrv_empty_to_wBIHPrv {Γ : Set BiIntFormula} {φ : BiIntFormula}
    (h : sBIHPrv Γ φ) (hΓ : Γ = ∅) : wBIHPrv ∅ φ := by
  induction h with
  | ax hax => exact .ax hax | el hel => subst hΓ; exact False.elim hel
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂ | sDN _ ih => exact .wDN ih

/-- `wBIHPrv` and `sBIHPrv` share the exact same theorems (empty-context derivations). -/
theorem wBIHPrv_empty_iff_sBIHPrv_empty {φ : BiIntFormula} : wBIHPrv ∅ φ ↔ sBIHPrv ∅ φ :=
  ⟨wBIHPrv.to_sBIHPrv, fun h ↦ sBIHPrv_empty_to_wBIHPrv h rfl⟩

/-- Dual residuation in empty context for `sBIHPrv`: `∅ ⊢ (φ ≺ ψ) → χ ↔ ∅ ⊢ φ → (ψ ∨ χ)`. -/
theorem sBIHPrv_empty_excl_imp_iff (φ ψ χ : BiIntFormula) :
    sBIHPrv ∅ ((φ.excl ψ).imp χ) ↔ sBIHPrv ∅ (φ.imp (ψ.or χ)) := by
  rw [← wBIHPrv_empty_iff_sBIHPrv_empty, ← wBIHPrv_empty_iff_sBIHPrv_empty]
  exact wBIHPrv_empty_excl_imp_iff φ ψ χ

namespace sBIHPrv

private lemma of_wEmpty {Γ : Set BiIntFormula} {φ : BiIntFormula} (h : wBIHPrv ∅ φ) :
    sBIHPrv Γ φ := h.to_sBIHPrv.mono (Set.empty_subset Γ)

/-- Identity `Γ ⊢ φ → φ` in `sBIHPrv`. -/
theorem imp_refl (Γ : Set BiIntFormula) (φ : BiIntFormula) : sBIHPrv Γ (φ.imp φ) :=
  of_wEmpty (wBIHPrv.imp_refl ∅ φ)
/-- Verum `Γ ⊢ ⊤` in `sBIHPrv`. -/
theorem top (Γ : Set BiIntFormula) : sBIHPrv Γ BiIntFormula.top := of_wEmpty (wBIHPrv.top ∅)
/-- Transitivity of implication in `sBIHPrv`. -/
theorem imp_trans {Γ : Set BiIntFormula} {φ ψ χ : BiIntFormula}
    (h₁ : sBIHPrv Γ (φ.imp ψ)) (h₂ : sBIHPrv Γ (ψ.imp χ)) : sBIHPrv Γ (φ.imp χ) :=
  mp h₂ (mp h₁ (of_wEmpty <| wBIHPrv.deduction <| wBIHPrv.deduction <| wBIHPrv.imp_trans
    (wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (wBIHPrv.el (Set.mem_insert _ _))))
/-- Conjunction introduction in `sBIHPrv`. -/
theorem and_intro {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h₁ : sBIHPrv Γ φ) (h₂ : sBIHPrv Γ ψ) : sBIHPrv Γ (φ.and ψ) :=
  mp (top Γ) (mp (mp h₂ (ax (.a1 _ _))) (mp (mp h₁ (ax (.a1 _ _))) (ax (.a8 _ _ _))))
/-- Left conjunction elimination in `sBIHPrv`. -/
theorem and_elim_left {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : sBIHPrv Γ (φ.and ψ)) : sBIHPrv Γ φ := mp h (ax (.a6 φ ψ))
/-- Right conjunction elimination in `sBIHPrv`. -/
theorem and_elim_right {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : sBIHPrv Γ (φ.and ψ)) : sBIHPrv Γ ψ := mp h (ax (.a7 φ ψ))
/-- Left disjunction introduction in `sBIHPrv`. -/
theorem or_intro_left {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : sBIHPrv Γ φ) : sBIHPrv Γ (φ.or ψ) := mp h (ax (.a3 φ ψ))
/-- Right disjunction introduction in `sBIHPrv`. -/
theorem or_intro_right {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : sBIHPrv Γ ψ) : sBIHPrv Γ (φ.or ψ) := mp h (ax (.a4 φ ψ))
/-- Disjunction elimination in `sBIHPrv`. -/
theorem or_elim {Γ : Set BiIntFormula} {φ ψ χ : BiIntFormula}
    (h : sBIHPrv Γ (φ.or ψ)) (h₁ : sBIHPrv Γ (φ.imp χ)) (h₂ : sBIHPrv Γ (ψ.imp χ)) :
    sBIHPrv Γ χ := mp h (mp h₂ (mp h₁ (ax (.a5 φ ψ χ))))
/-- Ex falso quodlibet in `sBIHPrv`. -/
theorem efq {Γ : Set BiIntFormula} {φ : BiIntFormula} (h : sBIHPrv Γ BiIntFormula.bot) :
    sBIHPrv Γ φ := mp h (ax (.a9 φ))
/-- Contraposition in `sBIHPrv`. -/
theorem contrapos {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : sBIHPrv Γ (φ.imp ψ)) : sBIHPrv Γ (ψ.neg.imp φ.neg) :=
  mp h (of_wEmpty (wBIHPrv.deduction (wBIHPrv.contrapos (wBIHPrv.el (Set.mem_insert _ _)))))
/-- Reflexivity of bi-implication in `sBIHPrv`. -/
theorem biimp_refl (Γ : Set BiIntFormula) (φ : BiIntFormula) : sBIHPrv Γ (φ.biimp φ) :=
  of_wEmpty (wBIHPrv.biimp_refl ∅ φ)
/-- Symmetry of bi-implication in `sBIHPrv`. -/
theorem biimp_symm {Γ : Set BiIntFormula} {φ ψ : BiIntFormula}
    (h : sBIHPrv Γ (φ.biimp ψ)) : sBIHPrv Γ (ψ.biimp φ) :=
  and_intro (and_elim_right h) (and_elim_left h)
/-- Transitivity of bi-implication in `sBIHPrv`. -/
theorem biimp_trans {Γ : Set BiIntFormula} {φ ψ χ : BiIntFormula}
    (h₁ : sBIHPrv Γ (φ.biimp ψ)) (h₂ : sBIHPrv Γ (ψ.biimp χ)) : sBIHPrv Γ (φ.biimp χ) :=
  and_intro (imp_trans (and_elim_left h₁) (and_elim_left h₂))
    (imp_trans (and_elim_right h₂) (and_elim_right h₁))
/-- Characterization of bi-implication in `sBIHPrv`. -/
theorem biimp_iff {Γ : Set BiIntFormula} {φ ψ : BiIntFormula} :
    sBIHPrv Γ (φ.biimp ψ) ↔ sBIHPrv Γ (φ.imp ψ) ∧ sBIHPrv Γ (ψ.imp φ) :=
  ⟨fun h ↦ ⟨and_elim_left h, and_elim_right h⟩, fun ⟨h₁, h₂⟩ ↦ and_intro h₁ h₂⟩
/-- Congruence of implication with respect to bi-implication in `sBIHPrv`. -/
theorem imp_congr {Γ : Set BiIntFormula} {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : sBIHPrv Γ (φ₁.biimp φ₂)) (hψ : sBIHPrv Γ (ψ₁.biimp ψ₂)) :
    sBIHPrv Γ ((φ₁.imp ψ₁).biimp (φ₂.imp ψ₂)) :=
  mp hψ (mp hφ (of_wEmpty (wBIHPrv.deduction (wBIHPrv.deduction
    (wBIHPrv.imp_congr (wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (wBIHPrv.el (Set.mem_insert _ _)))))))
/-- Characterization of `conjList l` derivability in `sBIHPrv`. -/
theorem conjList_iff {Γ : Set BiIntFormula} {l : List BiIntFormula} :
    sBIHPrv Γ (BiIntFormula.conjList l) ↔ ∀ ψ ∈ l, sBIHPrv Γ ψ := by
  induction l with
  | nil => simp [top]
  | cons φ l ih =>
    refine ⟨fun h ψ hψ ↦ ?_, fun h ↦ and_intro (h φ (.head _)) (ih.mpr fun ψ hm ↦ h ψ (.tail _ hm))⟩
    rcases List.mem_cons.mp hψ with rfl | hmem
    · exact and_elim_left h
    · exact (ih.mp (and_elim_right h)) ψ hmem
/-- Context equivalence between `Γ ∪ {ψ | ψ ∈ l}` and `insert (conjList l) Γ` in `sBIHPrv`. -/
theorem conjList_union_iff {Γ : Set BiIntFormula} {l : List BiIntFormula} {φ : BiIntFormula} :
    sBIHPrv (Γ ∪ {ψ | ψ ∈ l}) φ ↔ sBIHPrv (insert (BiIntFormula.conjList l) Γ) φ :=
  ⟨fun h ↦ h.cut fun _ hψ ↦ hψ.elim (fun hΓ ↦ el (Set.mem_insert_of_mem _ hΓ))
      ((conjList_iff.mp (el (Set.mem_insert _ _))) _),
   fun h ↦ h.cut fun _ hψ ↦ hψ.elim (fun heq ↦ heq ▸ conjList_iff.mpr fun _ hθ ↦ el (Or.inr hθ))
      (fun hΓ ↦ el (Or.inl hΓ))⟩
/-- Bi-intuitionistic law of excluded middle (`BiLEM`): `Γ ⊢ φ ∨ ~φ` in `sBIHPrv`. -/
theorem biLEM (Γ : Set BiIntFormula) (φ : BiIntFormula) : sBIHPrv Γ (φ.or φ.wneg) :=
  of_wEmpty (wBIHPrv.biLEM ∅ φ)
/-- Repeated application of `sDN` yields `(¬~)^n φ`. -/
theorem dnIter {Γ : Set BiIntFormula} {φ : BiIntFormula} (n : ℕ)
    (h : sBIHPrv Γ φ) : sBIHPrv Γ (BiIntFormula.dnIter n φ) := by
  induction n with | zero => exact h | succ _ ih => exact sDN ih
/-- Distribution of `dn` over implication in `sBIHPrv`. -/
theorem dn_imp_distrib (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    sBIHPrv Γ ((φ.imp ψ).dn.imp (φ.dn.imp ψ.dn)) := of_wEmpty (wBIHPrv.dn_imp_distrib ∅ φ ψ)
/-- Distribution of iterated `dnIter n` over implication in `sBIHPrv`. -/
theorem dnIter_imp_distrib (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) (n : ℕ) :
    sBIHPrv Γ ((BiIntFormula.dnIter n (φ.imp ψ)).imp
      ((BiIntFormula.dnIter n φ).imp (BiIntFormula.dnIter n ψ))) :=
  of_wEmpty (wBIHPrv.dnIter_imp_distrib ∅ φ ψ n)
/-- Monotonicity of `dnIter` in the iteration index for `sBIHPrv`. -/
theorem dnIter_mono_le {k m : ℕ} (hkm : k ≤ m) (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    sBIHPrv Γ ((BiIntFormula.dnIter m φ).imp (BiIntFormula.dnIter k φ)) :=
  of_wEmpty (wBIHPrv.dnIter_mono_le hkm ∅ φ)
/-- Forward half of dual residuation in arbitrary context for `sBIHPrv`. -/
theorem imp_or_of_excl_imp {Γ : Set BiIntFormula} {φ ψ χ : BiIntFormula}
    (h : sBIHPrv Γ ((φ.excl ψ).imp χ)) : sBIHPrv Γ (φ.imp (ψ.or χ)) :=
  mp h (of_wEmpty (wBIHPrv.deduction
    (wBIHPrv.imp_or_of_excl_imp (wBIHPrv.el (Set.mem_insert _ _)))))

private lemma excl_imp_of_imp_or {Γ : Set BiIntFormula} {φ ψ χ : BiIntFormula}
    (h : sBIHPrv Γ (φ.imp (ψ.or χ))) : sBIHPrv Γ ((φ.excl ψ).imp χ) := by
  have hdn : sBIHPrv Γ ((φ.imp (ψ.or χ)).wneg.imp BiIntFormula.bot) := sDN h
  have hneg := imp_trans (ax (.a12 φ (ψ.or χ))) hdn
  exact mp (imp_trans (ax (.a13 φ ψ χ)) hneg) (ax (.a14 (φ.excl ψ) χ))

/-- Monotonicity of exclusion on the left in arbitrary context for `sBIHPrv`. -/
theorem excl_mono_left {Γ : Set BiIntFormula} {φ₁ φ₂ ψ : BiIntFormula}
    (h : sBIHPrv Γ (φ₁.imp φ₂)) : sBIHPrv Γ ((φ₁.excl ψ).imp (φ₂.excl ψ)) :=
  excl_imp_of_imp_or (imp_trans h (ax (.a11 φ₂ ψ)))
/-- Anti-monotonicity of exclusion on the right in arbitrary context for `sBIHPrv`. -/
theorem excl_mono_right {Γ : Set BiIntFormula} {φ ψ₁ ψ₂ : BiIntFormula}
    (h : sBIHPrv Γ (ψ₂.imp ψ₁)) : sBIHPrv Γ ((φ.excl ψ₁).imp (φ.excl ψ₂)) :=
  excl_imp_of_imp_or <| imp_trans (ax (.a11 φ ψ₂)) <| mp h <| of_wEmpty <|
    wBIHPrv.deduction <| wBIHPrv.deduction <| wBIHPrv.or_elim (wBIHPrv.el (Set.mem_insert _ _))
      (wBIHPrv.imp_trans (wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (wBIHPrv.ax (.a3 _ _))) (wBIHPrv.ax (.a4 _ _))
/-- Bi-implication congruence of exclusion in arbitrary context for `sBIHPrv`. -/
theorem excl_congr {Γ : Set BiIntFormula} {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : sBIHPrv Γ (φ₁.biimp φ₂)) (hψ : sBIHPrv Γ (ψ₁.biimp ψ₂)) :
    sBIHPrv Γ ((φ₁.excl ψ₁).biimp (φ₂.excl ψ₂)) :=
  and_intro (imp_trans (excl_mono_left (and_elim_left hφ)) (excl_mono_right (and_elim_right hψ)))
    (imp_trans (excl_mono_left (and_elim_right hφ)) (excl_mono_right (and_elim_left hψ)))

end sBIHPrv

/-- Dual residuation in arbitrary context for `sBIHPrv`:
`Γ ⊢ (φ ≺ ψ) → χ ↔ Γ ⊢ φ → (ψ ∨ χ)`. -/
theorem sBIHPrv_excl_imp_iff (Γ : Set BiIntFormula) (φ ψ χ : BiIntFormula) :
    sBIHPrv Γ ((φ.excl ψ).imp χ) ↔ sBIHPrv Γ (φ.imp (ψ.or χ)) :=
  ⟨sBIHPrv.imp_or_of_excl_imp, sBIHPrv.excl_imp_of_imp_or⟩

private lemma sBIHPrv_insert_gen {Δ : Set BiIntFormula} {ψ : BiIntFormula} (h : sBIHPrv Δ ψ) :
    ∀ {Γ : Set BiIntFormula} {φ : BiIntFormula}, Δ = insert φ Γ →
      ∃ n : ℕ, sBIHPrv Γ ((BiIntFormula.dnIter n φ).imp ψ) := by
  induction h with
  | ax hax => intro Γ φ _; exact ⟨0, .mp (.ax hax) (.ax (.a1 _ _))⟩
  | el hel =>
    intro Γ φ hΔ; subst hΔ
    rcases hel with rfl | hΓ
    · exact ⟨0, sBIHPrv.imp_refl Γ _⟩
    · exact ⟨0, .mp (.el hΓ) (.ax (.a1 _ _))⟩
  | mp _ _ ih₁ ih₂ =>
    intro Γ φ hΔ; rcases ih₁ hΔ with ⟨n₁, h₁⟩; rcases ih₂ hΔ with ⟨n₂, h₂⟩
    refine ⟨max n₁ n₂, ?_⟩
    have h₁' := sBIHPrv.imp_trans (sBIHPrv.dnIter_mono_le (le_max_left n₁ n₂) Γ φ) h₁
    have h₂' := sBIHPrv.imp_trans (sBIHPrv.dnIter_mono_le (le_max_right n₁ n₂) Γ φ) h₂
    exact .mp h₁' (.mp h₂' (.ax (.a2 (BiIntFormula.dnIter (max n₁ n₂) φ) _ _)))
  | sDN _ ih =>
    intro Γ φ hΔ; rcases ih hΔ with ⟨n, h⟩
    exact ⟨n + 1, .mp (.sDN h) (sBIHPrv.dn_imp_distrib Γ (BiIntFormula.dnIter n φ) _)⟩

/-- Generalized deduction-detachment theorem for `sBIHPrv`:
`Γ, φ ⊢ ψ ↔ ∃ n, Γ ⊢ (¬~)^n φ → ψ`. -/
theorem sBIHPrv_insert_iff (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    sBIHPrv (insert φ Γ) ψ ↔ ∃ n : ℕ, sBIHPrv Γ ((BiIntFormula.dnIter n φ).imp ψ) :=
  ⟨fun h ↦ sBIHPrv_insert_gen h rfl,
   fun ⟨n, h⟩ ↦ .mp (sBIHPrv.dnIter n (.el (Set.mem_insert φ Γ))) (h.mono (Set.subset_insert φ Γ))⟩

end Papers.arxiv_2503_17159
