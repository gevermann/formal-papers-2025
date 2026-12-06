module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Maria Osório,
   "Bilateral base-extension semantics", arXiv:2505.01593, https://arxiv.org/abs/2505.01593v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Fin.Basic

/-!
# Syntax, Natural Deduction Systems, and Bilateral Kripke Semantics for $\mathsf{2Int}$

Syntax, formula and set duality, subformula and atom closures, the natural deduction calculi
$\mathsf{N2Int}$ and $\mathsf{N2Int}^*$ together with their deductive equivalence, and bilateral
Kripke semantics with soundness for the bilateral dual intuitionistic logic $\mathsf{2Int}$.

## Main declarations

- `Papers.arxiv_2505_01593.Sign`, `Sign.dual`: assertoric polarity signs (`.pos` for proofs /
  assertions, `.neg` for refutations / rejections) and involutive sign duality.
- `Papers.arxiv_2505_01593.Formula`, `Formula.neg`, `Formula.coneg`, `Formula.complexity`,
  `Formula.dual`, `Formula.dual_dual`, `Formula.dualSet`, `Formula.subformulas`,
  `Formula.subformulaClosure`, `Formula.atoms`, `Formula.atomsClosure`, `Formula.instCountable`:
  bilateral propositional formulas over `At : Type u`, formula and set duality, finite
  subformula/atom extraction, and countability over countable atom sets.
- `Papers.arxiv_2505_01593.ND2IntDerives`, `Papers.arxiv_2505_01593.ND2IntStarDerives`,
  `ND2IntDerives.mono`, `ND2IntStarDerives.mono`, `ND2IntStarDerives.exists_finset_subset`,
  `nd2Int_orElimPos`, `nd2Int_botElimPos`, `nd2Int_andElimNeg`, `nd2Int_topElimNeg`,
  `nd2IntDerives_iff_nd2IntStarDerives`: the bilateral natural deduction systems $\mathsf{N2Int}$
  and $\mathsf{N2Int}^*$, weakening, finitary compactness, and deductive equivalence.
- `Papers.arxiv_2505_01593.kripkeForces`, `kripkeForces_mono`, `kripkeForces_dual`,
  `kripkeValidIn`, `kripkeValidOn`, `kripkeValid`, `kripkeEntails`, `kripkeSoundness`,
  `kripkeForcesLiteral`, `kripkeForcesLiteral_imp_or_self`, `not_kripkeValidOn_fin_two_imp_or_self`,
  `not_kripkeValid_imp_or_self`, `not_nd2IntStarDerives_imp_or_self`,
  `kripkeForcesLiteral_and_coimp_self`, `not_kripkeValidOn_fin_two_and_coimp_self`,
  `not_kripkeValid_and_coimp_self`: bilateral Kripke semantics, soundness of $\mathsf{N2Int}^*$,
  and `Fin 2` separation witnesses distinguishing Wansing's persistent implication and
  co-implication clauses from the literal unshifted text in `sn-article.tex`.

## Source correspondence

- `sn-article.tex` §1.2 ("Syntax and (model-theoretic) semantics for $\mathsf{2Int}$"):
  - §1.2.1 (Definitions 5–6, Proposition 1, `sn-article.tex:789–968`): `ND2IntDerives`,
    `ND2IntStarDerives`, `nd2Int_orElimPos`, `nd2Int_botElimPos`, `nd2Int_andElimNeg`,
    `nd2Int_topElimNeg`, `nd2IntDerives_iff_nd2IntStarDerives`.
  - §1.2.2 (Definitions 7–9, `sn-article.tex:997–1103`): `kripkeForces`, `kripkeForces_mono`,
    `kripkeValidIn`, `kripkeValidOn`, `kripkeValid`, `kripkeEntails`, `kripkeSoundness`,
    `kripkeForcesLiteral`.
- `sn-article.tex` §2.6 (Definitions 25–26, Lemma 9, `sn-article.tex:2942–3136`): `Formula.dual`,
  `Formula.dual_dual`, `Formula.dualSet`, `Formula.mem_dualSet_iff`, `Formula.dualSet_dualSet`.

## Formalization Notes

- In `sn-article.tex` (Definition 8, items 11 and 14, lines 1050 and 1062,
  `arXiv:2505.01593v1`), the clauses for $\mathcal{M}, w \vDash^+ \phi \to \psi$ and
  $\mathcal{M}, w \vDash^- \phi \mapsfrom \psi$ quantify over all $w' \geq w$ but evaluate the
  bodies at $w$ rather than $w'$. Under that literal reading (`kripkeForcesLiteral`),
  `((p → q) ∨ p)` is positively forced (`kripkeForcesLiteral_imp_or_self`) and
  `((p ↤ q) ∧ q)` is negatively forced (`kripkeForcesLiteral_and_coimp_self`) at every world
  of every preorder, contradicting Kripke adequacy on `sn-article.tex:1092`. `kripkeForces`
  uses Wansing's intended persistent clauses (`w ≤ u` evaluated at `u`), refuted on `Fin 2` by
  `not_kripkeValidOn_fin_two_imp_or_self` and `not_kripkeValidOn_fin_two_and_coimp_self`.
- In `sn-article.tex` (Definition 9, lines 1096–1103, `arXiv:2505.01593v1`), the right-hand
  sides print $\phi$ instead of $\chi$; `kripkeEntails` uses consequent $\chi$.
-/

public section

namespace Papers.arxiv_2505_01593

universe u

/-! ### Assertoric Polarity Signs -/

/-- Bilateral assertoric polarity signs: `.pos` denotes proof/assertion and `.neg` denotes
refutation/rejection. -/
inductive Sign : Type where
  /-- Positive proof / assertion polarity (`+`). -/
  | pos : Sign
  /-- Negative refutation / rejection polarity (`-`). -/
  | neg : Sign
  deriving DecidableEq, Repr

namespace Sign

/-- Dual assertoric polarity swapping `.pos` and `.neg`. -/
def dual : Sign → Sign
  | pos => neg
  | neg => pos

/-- Definitional unfolding of `Sign.dual`. -/
lemma dual_def (s : Sign) : s.dual = match s with | pos => neg | neg => pos := by
  cases s <;> rfl
/-- Dual of the positive sign `.pos` is `.neg`. -/
@[simp, grind =] lemma dual_pos : dual pos = neg := by rfl
/-- Dual of the negative sign `.neg` is `.pos`. -/
@[simp, grind =] lemma dual_neg : dual neg = pos := by rfl
/-- Sign duality is involutive. -/
@[simp, grind =] lemma dual_dual (s : Sign) : s.dual.dual = s := by cases s <;> rfl
/-- Sign duality is injective. -/
@[simp, grind =] lemma dual_inj {s t : Sign} : s.dual = t.dual ↔ s = t := by
  cases s <;> cases t <;> simp
/-- No sign equals its own dual. -/
@[simp, grind .] lemma dual_ne_self (s : Sign) : s.dual ≠ s := by cases s <;> decide

end Sign

/-! ### Bilateral Propositional Formulas, Duality, Subformula Closure, and Countability -/

/-- Bilateral bi-intuitionistic propositional formulas over atomic propositions `At : Type u`. -/
inductive Formula (At : Type u) : Type u where
  /-- Atomic proposition `p : At`. -/
  | atom (p : At) : Formula At
  /-- Syntactic falsum constant `⊥`. -/
  | bot : Formula At
  /-- Syntactic verum constant `⊤`. -/
  | top : Formula At
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula At) : Formula At
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : Formula At) : Formula At
  /-- Intuitionistic implication `φ → ψ`. -/
  | imp (φ ψ : Formula At) : Formula At
  /-- Co-implication (subtraction) `φ ↤ ψ`. -/
  | coimp (φ ψ : Formula At) : Formula At
  deriving DecidableEq

namespace Formula

section Syntax

variable {At : Type u}

/-- Syntactic intuitionistic negation `¬ φ := φ → ⊥`. -/
def neg (φ : Formula At) : Formula At := imp φ bot
/-- Definitional unfolding of `Formula.neg`. -/
@[grind =] lemma neg_def (φ : Formula At) : φ.neg = imp φ bot := by rfl
/-- Syntactic negation `Formula.neg` is injective. -/
@[simp, grind =] lemma neg_inj {φ ψ : Formula At} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩

/-- Syntactic dual co-negation `- φ := ⊤ ↤ φ`. -/
def coneg (φ : Formula At) : Formula At := coimp top φ
/-- Definitional unfolding of `Formula.coneg`. -/
@[grind =] lemma coneg_def (φ : Formula At) : φ.coneg = coimp top φ := by rfl
/-- Syntactic co-negation `Formula.coneg` is injective. -/
@[simp, grind =] lemma coneg_inj {φ ψ : Formula At} : φ.coneg = ψ.coneg ↔ φ = ψ :=
  ⟨fun h ↦ (coimp.inj h).2, congrArg coneg⟩

/-- `Formula At` is inhabited by falsum `Formula.bot`. -/
instance instInhabited : Inhabited (Formula At) := ⟨bot⟩
/-- Falsum `bot` and verum `top` are syntactically distinct formulas. -/
theorem bot_ne_top : (bot : Formula At) ≠ top := nofun
/-- Every formula type `Formula At` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial (Formula At) := ⟨⟨bot, top, bot_ne_top⟩⟩

/-- Formula complexity: number of binary logical connectives occurring in `φ`. -/
def complexity : Formula At → ℕ
  | atom _ | bot | top => 0
  | and φ ψ | or φ ψ | imp φ ψ | coimp φ ψ => φ.complexity + ψ.complexity + 1

/-- Definitional unfolding of `Formula.complexity`. -/
lemma complexity_def (φ : Formula At) :
    φ.complexity = match φ with
      | atom _ | bot | top => 0
      | and a b | or a b | imp a b | coimp a b => a.complexity + b.complexity + 1 := by
  cases φ <;> rfl
/-- Atomic formulas have complexity `0`. -/
@[simp, grind =] lemma complexity_atom (p : At) : (atom p).complexity = 0 := by rfl
/-- Falsum `bot` has complexity `0`. -/
@[simp, grind =] lemma complexity_bot : (bot : Formula At).complexity = 0 := by rfl
/-- Verum `top` has complexity `0`. -/
@[simp, grind =] lemma complexity_top : (top : Formula At).complexity = 0 := by rfl
/-- Complexity of a conjunction `φ.and ψ`. -/
@[simp, grind =] lemma complexity_and (φ ψ : Formula At) :
    (φ.and ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
/-- Complexity of a disjunction `φ.or ψ`. -/
@[simp, grind =] lemma complexity_or (φ ψ : Formula At) :
    (φ.or ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
/-- Complexity of an implication `φ.imp ψ`. -/
@[simp, grind =] lemma complexity_imp (φ ψ : Formula At) :
    (φ.imp ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
/-- Complexity of a co-implication `φ.coimp ψ`. -/
@[simp, grind =] lemma complexity_coimp (φ ψ : Formula At) :
    (φ.coimp ψ).complexity = φ.complexity + ψ.complexity + 1 := by rfl
/-- Complexity of `φ.neg` equals `φ.complexity + 1`. -/
@[simp, grind =] lemma complexity_neg (φ : Formula At) :
    φ.neg.complexity = φ.complexity + 1 := by rfl
/-- Complexity of `φ.coneg` equals `φ.complexity + 1`. -/
@[simp, grind =] lemma complexity_coneg (φ : Formula At) :
    φ.coneg.complexity = φ.complexity + 1 := by simp [coneg_def]

/-- Bilateral formula duality `φᴰ` (`Definition 25`). -/
def dual : Formula At → Formula At
  | atom p => atom p
  | bot => top
  | top => bot
  | and φ ψ => or φ.dual ψ.dual
  | or φ ψ => and φ.dual ψ.dual
  | imp φ ψ => coimp ψ.dual φ.dual
  | coimp φ ψ => imp ψ.dual φ.dual

/-- Definitional unfolding of `Formula.dual`. -/
lemma dual_def (φ : Formula At) :
    φ.dual = match φ with
      | atom p => atom p | bot => top | top => bot
      | and a b => or a.dual b.dual | or a b => and a.dual b.dual
      | imp a b => coimp b.dual a.dual | coimp a b => imp b.dual a.dual := by
  cases φ <;> rfl
/-- Dual of an atomic formula `atom p` is `atom p`. -/
@[simp, grind =] lemma dual_atom (p : At) : (atom p).dual = atom p := by rfl
/-- Dual of `bot` is `top`. -/
@[simp, grind =] lemma dual_bot : (bot : Formula At).dual = top := by rfl
/-- Dual of `top` is `bot`. -/
@[simp, grind =] lemma dual_top : (top : Formula At).dual = bot := by rfl
/-- Dual of `φ.and ψ` is `φ.dual.or ψ.dual`. -/
@[simp, grind =] lemma dual_and (φ ψ : Formula At) :
    (φ.and ψ).dual = φ.dual.or ψ.dual := by rfl
/-- Dual of `φ.or ψ` is `φ.dual.and ψ.dual`. -/
@[simp, grind =] lemma dual_or (φ ψ : Formula At) :
    (φ.or ψ).dual = φ.dual.and ψ.dual := by rfl
/-- Dual of `φ.imp ψ` is `ψ.dual.coimp φ.dual`. -/
@[simp, grind =] lemma dual_imp (φ ψ : Formula At) :
    (φ.imp ψ).dual = ψ.dual.coimp φ.dual := by rfl
/-- Dual of `φ.coimp ψ` is `ψ.dual.imp φ.dual`. -/
@[simp, grind =] lemma dual_coimp (φ ψ : Formula At) :
    (φ.coimp ψ).dual = ψ.dual.imp φ.dual := by rfl
/-- Dual of `φ.neg` is `φ.dual.coneg`. -/
@[simp, grind =] lemma dual_neg (φ : Formula At) : φ.neg.dual = φ.dual.coneg := by rfl
/-- Dual of `φ.coneg` is `φ.dual.neg`. -/
@[simp, grind =] lemma dual_coneg (φ : Formula At) : φ.coneg.dual = φ.dual.neg := by rfl

/-- Involutiveness of formula duality (`Lemma 9`): `(φᴰ)ᴰ = φ`. -/
@[simp, grind =] theorem dual_dual (φ : Formula At) : φ.dual.dual = φ := by
  induction φ with
  | atom _ | bot | top => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ | coimp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Formula duality is injective. -/
@[simp, grind =] lemma dual_inj {φ ψ : Formula At} : φ.dual = ψ.dual ↔ φ = ψ :=
  ⟨fun h ↦ by simpa using congrArg dual h, congrArg dual⟩

/-- Formula duality preserves complexity. -/
@[simp, grind =] theorem complexity_dual (φ : Formula At) :
    φ.dual.complexity = φ.complexity := by
  induction φ with
  | atom _ | bot | top => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ | coimp _ _ ih₁ ih₂ => simp [ih₁, ih₂, Nat.add_comm]

/-- Pointwise dual of a set of formulas (`Definition 26`): `Γᴰ = dual '' Γ`. -/
def dualSet (Γ : Set (Formula At)) : Set (Formula At) := dual '' Γ
/-- Definitional unfolding of `Formula.dualSet`. -/
lemma dualSet_def (Γ : Set (Formula At)) : dualSet Γ = dual '' Γ := by rfl
/-- Membership in `dualSet Γ` holds if and only if the dual formula lies in `Γ`. -/
@[simp, grind =] lemma mem_dualSet_iff {Γ : Set (Formula At)} {φ : Formula At} :
    φ ∈ dualSet Γ ↔ φ.dual ∈ Γ := by
  refine ⟨?_, fun h ↦ ⟨φ.dual, h, dual_dual φ⟩⟩
  rintro ⟨ψ, hψ, rfl⟩
  simpa using hψ
/-- Set duality is involutive. -/
@[simp, grind =] lemma dualSet_dualSet (Γ : Set (Formula At)) :
    dualSet (dualSet Γ) = Γ := by ext φ; simp
/-- Dual of the empty set is empty. -/
@[simp, grind =] lemma dualSet_empty : dualSet (∅ : Set (Formula At)) = ∅ := by simp [dualSet]
/-- Dual of a singleton `{φ}` is `{φ.dual}`. -/
@[simp, grind =] lemma dualSet_singleton (φ : Formula At) :
    dualSet ({φ} : Set (Formula At)) = {φ.dual} := by simp [dualSet]
/-- Dual of `insert φ Γ` is `insert φ.dual (dualSet Γ)`. -/
@[simp, grind =] lemma dualSet_insert (φ : Formula At) (Γ : Set (Formula At)) :
    dualSet (insert φ Γ) = insert φ.dual (dualSet Γ) := by simp [dualSet, Set.image_insert_eq]
/-- Dual of `Γ ∪ Δ` is `dualSet Γ ∪ dualSet Δ`. -/
@[simp, grind =] lemma dualSet_union (Γ Δ : Set (Formula At)) :
    dualSet (Γ ∪ Δ) = dualSet Γ ∪ dualSet Δ := by simp [dualSet, Set.image_union]
/-- Set duality preserves subset inclusion. -/
lemma dualSet_mono {Γ Δ : Set (Formula At)} (h : Γ ⊆ Δ) : dualSet Γ ⊆ dualSet Δ :=
  Set.image_mono h
/-- Set duality is injective. -/
@[simp, grind =] lemma dualSet_inj {Γ Δ : Set (Formula At)} :
    dualSet Γ = dualSet Δ ↔ Γ = Δ :=
  ⟨fun h ↦ by simpa using congrArg dualSet h, congrArg dualSet⟩

end Syntax

section SubformulasAndAtoms

variable {At : Type u} [DecidableEq At]

/-- Reflexive finite set of all subformulas of `φ`. -/
def subformulas : Formula At → Finset (Formula At)
  | atom p => {atom p}
  | bot => {bot}
  | top => {top}
  | and φ ψ => insert (and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | or φ ψ => insert (or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | imp φ ψ => insert (imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | coimp φ ψ => insert (coimp φ ψ) (φ.subformulas ∪ ψ.subformulas)

/-- Subformula finset of an atomic formula `atom p`. -/
@[simp, grind =] lemma subformulas_atom (p : At) : (atom p).subformulas = {atom p} := by rfl
/-- Subformula finset of `bot`. -/
@[simp, grind =] lemma subformulas_bot : (bot : Formula At).subformulas = {bot} := by rfl
/-- Subformula finset of `top`. -/
@[simp, grind =] lemma subformulas_top : (top : Formula At).subformulas = {top} := by rfl
/-- Subformula finset of `φ.and ψ`. -/
@[simp, grind =] lemma subformulas_and (φ ψ : Formula At) :
    (φ.and ψ).subformulas = insert (φ.and ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
/-- Subformula finset of `φ.or ψ`. -/
@[simp, grind =] lemma subformulas_or (φ ψ : Formula At) :
    (φ.or ψ).subformulas = insert (φ.or ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
/-- Subformula finset of `φ.imp ψ`. -/
@[simp, grind =] lemma subformulas_imp (φ ψ : Formula At) :
    (φ.imp ψ).subformulas = insert (φ.imp ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl
/-- Subformula finset of `φ.coimp ψ`. -/
@[simp, grind =] lemma subformulas_coimp (φ ψ : Formula At) :
    (φ.coimp ψ).subformulas = insert (φ.coimp ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

/-- Every formula belongs to its own subformula finset. -/
theorem self_mem_subformulas (φ : Formula At) : φ ∈ φ.subformulas := by cases φ <;> simp

/-- Subformula membership is transitive. -/
theorem subformulas_subset_of_mem {χ φ : Formula At} (h : χ ∈ φ.subformulas) :
    χ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | atom _ | bot | top =>
    simp only [subformulas_atom, subformulas_bot, subformulas_top, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | coimp _ _ ih₁ ih₂ =>
    simp only [subformulas_and, subformulas_or, subformulas_imp, subformulas_coimp,
      Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Left conjunct `φ` belongs to `(φ.and ψ).subformulas`. -/
theorem and_left_mem_subformulas (φ ψ : Formula At) : φ ∈ (φ.and ψ).subformulas := by
  simp [self_mem_subformulas]
/-- Right conjunct `ψ` belongs to `(φ.and ψ).subformulas`. -/
theorem and_right_mem_subformulas (φ ψ : Formula At) : ψ ∈ (φ.and ψ).subformulas := by
  simp [self_mem_subformulas]
/-- Left disjunct `φ` belongs to `(φ.or ψ).subformulas`. -/
theorem or_left_mem_subformulas (φ ψ : Formula At) : φ ∈ (φ.or ψ).subformulas := by
  simp [self_mem_subformulas]
/-- Right disjunct `ψ` belongs to `(φ.or ψ).subformulas`. -/
theorem or_right_mem_subformulas (φ ψ : Formula At) : ψ ∈ (φ.or ψ).subformulas := by
  simp [self_mem_subformulas]
/-- Antecedent `φ` belongs to `(φ.imp ψ).subformulas`. -/
theorem imp_left_mem_subformulas (φ ψ : Formula At) : φ ∈ (φ.imp ψ).subformulas := by
  simp [self_mem_subformulas]
/-- Consequent `ψ` belongs to `(φ.imp ψ).subformulas`. -/
theorem imp_right_mem_subformulas (φ ψ : Formula At) : ψ ∈ (φ.imp ψ).subformulas := by
  simp [self_mem_subformulas]
/-- Left component `φ` belongs to `(φ.coimp ψ).subformulas`. -/
theorem coimp_left_mem_subformulas (φ ψ : Formula At) : φ ∈ (φ.coimp ψ).subformulas := by
  simp [self_mem_subformulas]
/-- Right component `ψ` belongs to `(φ.coimp ψ).subformulas`. -/
theorem coimp_right_mem_subformulas (φ ψ : Formula At) : ψ ∈ (φ.coimp ψ).subformulas := by
  simp [self_mem_subformulas]

/-- Subformula closure `Γ^{Sub}` of a set of formulas `Γ`. -/
def subformulaClosure (Γ : Set (Formula At)) : Set (Formula At) :=
  ⋃ φ ∈ Γ, (φ.subformulas : Set (Formula At))
/-- Definitional unfolding of `Formula.subformulaClosure`. -/
lemma subformulaClosure_def (Γ : Set (Formula At)) :
    subformulaClosure Γ = ⋃ φ ∈ Γ, (φ.subformulas : Set (Formula At)) := by rfl
/-- Membership characterization for `Formula.subformulaClosure`. -/
@[simp, grind =] lemma mem_subformulaClosure_iff {Γ : Set (Formula At)} {χ : Formula At} :
    χ ∈ subformulaClosure Γ ↔ ∃ φ ∈ Γ, χ ∈ φ.subformulas := by
  simp [subformulaClosure]
/-- Every set of formulas is contained in its subformula closure. -/
theorem subset_subformulaClosure (Γ : Set (Formula At)) : Γ ⊆ subformulaClosure Γ :=
  fun φ hφ ↦ mem_subformulaClosure_iff.mpr ⟨φ, hφ, self_mem_subformulas φ⟩
/-- Subformula closure is monotone under set inclusion. -/
theorem subformulaClosure_mono {Γ Δ : Set (Formula At)} (h : Γ ⊆ Δ) :
    subformulaClosure Γ ⊆ subformulaClosure Δ :=
  fun _ hχ ↦
    let ⟨φ, hφ, hmem⟩ := mem_subformulaClosure_iff.mp hχ
    mem_subformulaClosure_iff.mpr ⟨φ, h hφ, hmem⟩
/-- Subformula closure is downward closed under `subformulas`. -/
theorem subformulaClosure_closed {Γ : Set (Formula At)} {χ φ : Formula At}
    (hφ : φ ∈ subformulaClosure Γ) (hχ : χ ∈ φ.subformulas) : χ ∈ subformulaClosure Γ := by
  obtain ⟨ψ, hψ, hmem⟩ := mem_subformulaClosure_iff.mp hφ
  exact mem_subformulaClosure_iff.mpr ⟨ψ, hψ, subformulas_subset_of_mem hmem hχ⟩
/-- Left conjunct of a formula in `subformulaClosure Γ` belongs to `subformulaClosure Γ`. -/
theorem and_mem_subformulaClosure_left {Γ : Set (Formula At)} {φ ψ : Formula At}
    (h : φ.and ψ ∈ subformulaClosure Γ) : φ ∈ subformulaClosure Γ :=
  subformulaClosure_closed h (and_left_mem_subformulas φ ψ)
/-- Right conjunct of a formula in `subformulaClosure Γ` belongs to `subformulaClosure Γ`. -/
theorem and_mem_subformulaClosure_right {Γ : Set (Formula At)} {φ ψ : Formula At}
    (h : φ.and ψ ∈ subformulaClosure Γ) : ψ ∈ subformulaClosure Γ :=
  subformulaClosure_closed h (and_right_mem_subformulas φ ψ)
/-- Left disjunct of a formula in `subformulaClosure Γ` belongs to `subformulaClosure Γ`. -/
theorem or_mem_subformulaClosure_left {Γ : Set (Formula At)} {φ ψ : Formula At}
    (h : φ.or ψ ∈ subformulaClosure Γ) : φ ∈ subformulaClosure Γ :=
  subformulaClosure_closed h (or_left_mem_subformulas φ ψ)
/-- Right disjunct of a formula in `subformulaClosure Γ` belongs to `subformulaClosure Γ`. -/
theorem or_mem_subformulaClosure_right {Γ : Set (Formula At)} {φ ψ : Formula At}
    (h : φ.or ψ ∈ subformulaClosure Γ) : ψ ∈ subformulaClosure Γ :=
  subformulaClosure_closed h (or_right_mem_subformulas φ ψ)
/-- Antecedent of an implication in `subformulaClosure Γ` belongs to `subformulaClosure Γ`. -/
theorem imp_mem_subformulaClosure_left {Γ : Set (Formula At)} {φ ψ : Formula At}
    (h : φ.imp ψ ∈ subformulaClosure Γ) : φ ∈ subformulaClosure Γ :=
  subformulaClosure_closed h (imp_left_mem_subformulas φ ψ)
/-- Consequent of an implication in `subformulaClosure Γ` belongs to `subformulaClosure Γ`. -/
theorem imp_mem_subformulaClosure_right {Γ : Set (Formula At)} {φ ψ : Formula At}
    (h : φ.imp ψ ∈ subformulaClosure Γ) : ψ ∈ subformulaClosure Γ :=
  subformulaClosure_closed h (imp_right_mem_subformulas φ ψ)
/-- Left component of a co-implication in `subformulaClosure Γ` belongs to
`subformulaClosure Γ`. -/
theorem coimp_mem_subformulaClosure_left {Γ : Set (Formula At)} {φ ψ : Formula At}
    (h : φ.coimp ψ ∈ subformulaClosure Γ) : φ ∈ subformulaClosure Γ :=
  subformulaClosure_closed h (coimp_left_mem_subformulas φ ψ)
/-- Right component of a co-implication in `subformulaClosure Γ` belongs to
`subformulaClosure Γ`. -/
theorem coimp_mem_subformulaClosure_right {Γ : Set (Formula At)} {φ ψ : Formula At}
    (h : φ.coimp ψ ∈ subformulaClosure Γ) : ψ ∈ subformulaClosure Γ :=
  subformulaClosure_closed h (coimp_right_mem_subformulas φ ψ)
/-- Subformula closure of a finite set of formulas is finite. -/
theorem subformulaClosure_finite {Γ : Set (Formula At)} (hΓ : Γ.Finite) :
    (subformulaClosure Γ).Finite := hΓ.biUnion fun _ _ ↦ Finset.finite_toSet _
/-- Subformula closure of a countable set of formulas is countable. -/
theorem subformulaClosure_countable {Γ : Set (Formula At)} (hΓ : Γ.Countable) :
    (subformulaClosure Γ).Countable := hΓ.biUnion fun _ _ ↦ Finset.countable_toSet _

/-- Finite set of atomic propositions occurring in `φ`. -/
def atoms : Formula At → Finset At
  | atom p => {p}
  | bot | top => ∅
  | and φ ψ | or φ ψ | imp φ ψ | coimp φ ψ => φ.atoms ∪ ψ.atoms

/-- Atoms occurring in `atom p` are `{p}`. -/
@[simp, grind =] lemma atoms_atom (p : At) : (atom p).atoms = {p} := by rfl
/-- Atoms occurring in `bot` are `∅`. -/
@[simp, grind =] lemma atoms_bot : (bot : Formula At).atoms = ∅ := by rfl
/-- Atoms occurring in `top` are `∅`. -/
@[simp, grind =] lemma atoms_top : (top : Formula At).atoms = ∅ := by rfl
/-- Atoms occurring in `φ.and ψ`. -/
@[simp, grind =] lemma atoms_and (φ ψ : Formula At) :
    (φ.and ψ).atoms = φ.atoms ∪ ψ.atoms := by rfl
/-- Atoms occurring in `φ.or ψ`. -/
@[simp, grind =] lemma atoms_or (φ ψ : Formula At) :
    (φ.or ψ).atoms = φ.atoms ∪ ψ.atoms := by rfl
/-- Atoms occurring in `φ.imp ψ`. -/
@[simp, grind =] lemma atoms_imp (φ ψ : Formula At) :
    (φ.imp ψ).atoms = φ.atoms ∪ ψ.atoms := by rfl
/-- Atoms occurring in `φ.coimp ψ`. -/
@[simp, grind =] lemma atoms_coimp (φ ψ : Formula At) :
    (φ.coimp ψ).atoms = φ.atoms ∪ ψ.atoms := by rfl
/-- Atoms occurring in `φ.neg` coincide with `φ.atoms`. -/
@[simp, grind =] lemma atoms_neg (φ : Formula At) : φ.neg.atoms = φ.atoms := by simp [neg_def]
/-- Atoms occurring in `φ.coneg` coincide with `φ.atoms`. -/
@[simp, grind =] lemma atoms_coneg (φ : Formula At) : φ.coneg.atoms = φ.atoms := by
  simp [coneg_def]
/-- Formula duality preserves occurring atoms. -/
@[simp, grind =] theorem atoms_dual (φ : Formula At) : φ.dual.atoms = φ.atoms := by
  induction φ with
  | atom _ | bot | top => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ | coimp _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.union_comm]

/-- An atom `p` occurs as an atomic subformula of `φ` if and only if `p ∈ φ.atoms`. -/
theorem atom_mem_subformulas_iff_mem_atoms {φ : Formula At} {p : At} :
    atom p ∈ φ.subformulas ↔ p ∈ φ.atoms := by
  induction φ with
  | atom q => simp
  | bot | top => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | coimp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Atoms occurring in a subformula of `φ` occur in `φ`. -/
theorem atoms_subset_of_mem_subformulas {χ φ : Formula At} (h : χ ∈ φ.subformulas) :
    χ.atoms ⊆ φ.atoms := by
  induction φ with
  | atom _ | bot | top =>
    simp only [subformulas_atom, subformulas_bot, subformulas_top, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | coimp _ _ ih₁ ih₂ =>
    simp only [subformulas_and, subformulas_or, subformulas_imp, subformulas_coimp,
      Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right

/-- Set of all atomic propositions occurring in formulas of `Γ`. -/
def atomsClosure (Γ : Set (Formula At)) : Set At :=
  ⋃ φ ∈ Γ, (φ.atoms : Set At)
/-- Definitional unfolding of `Formula.atomsClosure`. -/
lemma atomsClosure_def (Γ : Set (Formula At)) :
    atomsClosure Γ = ⋃ φ ∈ Γ, (φ.atoms : Set At) := by rfl
/-- Membership characterization for `Formula.atomsClosure`. -/
@[simp, grind =] lemma mem_atomsClosure_iff {Γ : Set (Formula At)} {p : At} :
    p ∈ atomsClosure Γ ↔ ∃ φ ∈ Γ, p ∈ φ.atoms := by simp [atomsClosure]
/-- Atom closure is monotone under set inclusion. -/
theorem atomsClosure_mono {Γ Δ : Set (Formula At)} (h : Γ ⊆ Δ) :
    atomsClosure Γ ⊆ atomsClosure Δ :=
  fun _ hp ↦
    let ⟨φ, hφ, hmem⟩ := mem_atomsClosure_iff.mp hp
    mem_atomsClosure_iff.mpr ⟨φ, h hφ, hmem⟩
/-- An atomic formula `atom p` belongs to `subformulaClosure Γ` if and only if
`p ∈ atomsClosure Γ`. -/
theorem atom_mem_subformulaClosure_iff_mem_atomsClosure {Γ : Set (Formula At)} {p : At} :
    atom p ∈ subformulaClosure Γ ↔ p ∈ atomsClosure Γ := by
  simp [atom_mem_subformulas_iff_mem_atoms]
/-- Atom closure of a finite set of formulas is finite. -/
theorem atomsClosure_finite {Γ : Set (Formula At)} (hΓ : Γ.Finite) :
    (atomsClosure Γ).Finite := hΓ.biUnion fun _ _ ↦ Finset.finite_toSet _
/-- Atom closure of a countable set of formulas is countable. -/
theorem atomsClosure_countable {Γ : Set (Formula At)} (hΓ : Γ.Countable) :
    (atomsClosure Γ).Countable := hΓ.biUnion fun _ _ ↦ Finset.countable_toSet _

end SubformulasAndAtoms

section Countability

private def formulaCode {At : Type u} (f : At → ℕ) : Formula At → ℕ
  | atom p => 7 * f p
  | bot => 1
  | top => 2
  | and φ ψ => 7 * Nat.pair (formulaCode f φ) (formulaCode f ψ) + 3
  | or φ ψ => 7 * Nat.pair (formulaCode f φ) (formulaCode f ψ) + 4
  | imp φ ψ => 7 * Nat.pair (formulaCode f φ) (formulaCode f ψ) + 5
  | coimp φ ψ => 7 * Nat.pair (formulaCode f φ) (formulaCode f ψ) + 6

private lemma pair_tag_inj {tag a b c d : ℕ}
    (h : 7 * Nat.pair a b + tag = 7 * Nat.pair c d + tag) : a = c ∧ b = d :=
  Nat.pair_eq_pair.mp (by omega)

private lemma formulaCode_injective {At : Type u} {f : At → ℕ}
    (hf : Function.Injective f) : Function.Injective (formulaCode f) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | atom p =>
    cases ψ <;> simp only [formulaCode] at h <;> try omega
    exact congrArg atom (hf (by omega))
  | bot => cases ψ <;> simp only [formulaCode] at h <;> first | rfl | omega
  | top => cases ψ <;> simp only [formulaCode] at h <;> first | rfl | omega
  | and _ _ ih₁ ih₂ =>
    cases ψ <;> simp only [formulaCode] at h <;> try omega
    rcases pair_tag_inj h with ⟨h₁, h₂⟩; rw [ih₁ h₁, ih₂ h₂]
  | or _ _ ih₁ ih₂ =>
    cases ψ <;> simp only [formulaCode] at h <;> try omega
    rcases pair_tag_inj h with ⟨h₁, h₂⟩; rw [ih₁ h₁, ih₂ h₂]
  | imp _ _ ih₁ ih₂ =>
    cases ψ <;> simp only [formulaCode] at h <;> try omega
    rcases pair_tag_inj h with ⟨h₁, h₂⟩; rw [ih₁ h₁, ih₂ h₂]
  | coimp _ _ ih₁ ih₂ =>
    cases ψ <;> simp only [formulaCode] at h <;> try omega
    rcases pair_tag_inj h with ⟨h₁, h₂⟩; rw [ih₁ h₁, ih₂ h₂]

/-- If `At` is countable, then `Formula At` is countable. -/
instance instCountable {At : Type u} [Countable At] : Countable (Formula At) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat At
  exact (formulaCode_injective hf).countable

end Countability

end Formula

/-! ### Natural Deduction Systems $\mathsf{N2Int}$ and $\mathsf{N2Int}^*$ -/

section NaturalDeduction

/-- Bilateral natural deduction system $\mathsf{N2Int}$ (`sn-article.tex` §1.2.1):
`ND2IntDerives s Γ Δ φ` expresses $\Gamma; \Delta \vdash^{s}_{\mathsf{N2Int}} \varphi$. -/
inductive ND2IntDerives {At : Type u} :
    Sign → Set (Formula At) → Set (Formula At) → Formula At → Prop where
  /-- Open proof assumption `φ ∈ Γ`. -/
  | assumePos {Γ Δ : Set (Formula At)} {φ : Formula At} : φ ∈ Γ → ND2IntDerives .pos Γ Δ φ
  /-- Open refutation assumption `φ ∈ Δ`. -/
  | assumeNeg {Γ Δ : Set (Formula At)} {φ : Formula At} : φ ∈ Δ → ND2IntDerives .neg Γ Δ φ
  /-- Rule $I \to (+)$. -/
  | impIntroPos {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos (insert φ Γ) Δ ψ → ND2IntDerives .pos Γ Δ (.imp φ ψ)
  /-- Rule $E \to (+)$. -/
  | impElimPos {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ (.imp φ ψ) → ND2IntDerives .pos Γ Δ φ → ND2IntDerives .pos Γ Δ ψ
  /-- Rule $I_1 \vee (+)$. -/
  | orIntroPosL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ φ → ND2IntDerives .pos Γ Δ (.or φ ψ)
  /-- Rule $I_2 \vee (+)$. -/
  | orIntroPosR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ ψ → ND2IntDerives .pos Γ Δ (.or φ ψ)
  /-- Rule $E \vee (+)$ with proof minor premises and proof conclusion. -/
  | orElimPos {Γ Δ : Set (Formula At)} {φ ψ χ : Formula At} :
      ND2IntDerives .pos Γ Δ (.or φ ψ) →
      ND2IntDerives .pos (insert φ Γ) Δ χ → ND2IntDerives .pos (insert ψ Γ) Δ χ →
      ND2IntDerives .pos Γ Δ χ
  /-- Rule $I \wedge (+)$. -/
  | andIntroPos {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ φ → ND2IntDerives .pos Γ Δ ψ → ND2IntDerives .pos Γ Δ (.and φ ψ)
  /-- Rule $E_1 \wedge (+)$. -/
  | andElimPosL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ (.and φ ψ) → ND2IntDerives .pos Γ Δ φ
  /-- Rule $E_2 \wedge (+)$. -/
  | andElimPosR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ (.and φ ψ) → ND2IntDerives .pos Γ Δ ψ
  /-- Rule $I \mapsfrom (+)$. -/
  | coimpIntroPos {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ φ → ND2IntDerives .neg Γ Δ ψ → ND2IntDerives .pos Γ Δ (.coimp φ ψ)
  /-- Rule $E_1 \mapsfrom (+)$. -/
  | coimpElimPosL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ (.coimp φ ψ) → ND2IntDerives .pos Γ Δ φ
  /-- Rule $E_2 \mapsfrom (+)$. -/
  | coimpElimPosR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ (.coimp φ ψ) → ND2IntDerives .neg Γ Δ ψ
  /-- Rule $\bot (+)$ with proof conclusion. -/
  | botElimPos {Γ Δ : Set (Formula At)} {φ : Formula At} :
      ND2IntDerives .pos Γ Δ .bot → ND2IntDerives .pos Γ Δ φ
  /-- Rule $\top (+)$. -/
  | topIntroPos {Γ Δ : Set (Formula At)} : ND2IntDerives .pos Γ Δ .top
  /-- Rule $I \mapsfrom (-)$. -/
  | coimpIntroNeg {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .neg Γ (insert ψ Δ) φ → ND2IntDerives .neg Γ Δ (.coimp φ ψ)
  /-- Rule $E \mapsfrom (-)$. -/
  | coimpElimNeg {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .neg Γ Δ (.coimp φ ψ) → ND2IntDerives .neg Γ Δ ψ → ND2IntDerives .neg Γ Δ φ
  /-- Rule $I_1 \wedge (-)$. -/
  | andIntroNegL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .neg Γ Δ φ → ND2IntDerives .neg Γ Δ (.and φ ψ)
  /-- Rule $I_2 \wedge (-)$. -/
  | andIntroNegR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .neg Γ Δ ψ → ND2IntDerives .neg Γ Δ (.and φ ψ)
  /-- Rule $E \wedge (-)$ with refutation minor premises and refutation conclusion. -/
  | andElimNeg {Γ Δ : Set (Formula At)} {φ ψ χ : Formula At} :
      ND2IntDerives .neg Γ Δ (.and φ ψ) →
      ND2IntDerives .neg Γ (insert φ Δ) χ → ND2IntDerives .neg Γ (insert ψ Δ) χ →
      ND2IntDerives .neg Γ Δ χ
  /-- Rule $I \vee (-)$. -/
  | orIntroNeg {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .neg Γ Δ φ → ND2IntDerives .neg Γ Δ ψ → ND2IntDerives .neg Γ Δ (.or φ ψ)
  /-- Rule $E_1 \vee (-)$. -/
  | orElimNegL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .neg Γ Δ (.or φ ψ) → ND2IntDerives .neg Γ Δ φ
  /-- Rule $E_2 \vee (-)$. -/
  | orElimNegR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .neg Γ Δ (.or φ ψ) → ND2IntDerives .neg Γ Δ ψ
  /-- Rule $I \to (-)$. -/
  | impIntroNeg {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .pos Γ Δ φ → ND2IntDerives .neg Γ Δ ψ → ND2IntDerives .neg Γ Δ (.imp φ ψ)
  /-- Rule $E_1 \to (-)$. -/
  | impElimNegL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .neg Γ Δ (.imp φ ψ) → ND2IntDerives .pos Γ Δ φ
  /-- Rule $E_2 \to (-)$. -/
  | impElimNegR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntDerives .neg Γ Δ (.imp φ ψ) → ND2IntDerives .neg Γ Δ ψ
  /-- Rule $\top (-)$ with refutation conclusion. -/
  | topElimNeg {Γ Δ : Set (Formula At)} {φ : Formula At} :
      ND2IntDerives .neg Γ Δ .top → ND2IntDerives .neg Γ Δ φ
  /-- Rule $\bot (-)$. -/
  | botIntroNeg {Γ Δ : Set (Formula At)} : ND2IntDerives .neg Γ Δ .bot

/-- Extended bilateral natural deduction system $\mathsf{N2Int}^*$ (`sn-article.tex` §1.2.1):
generalizes `orElimPos`, `botElimPos`, `andElimNeg`, and `topElimNeg` to arbitrary polarity `s`. -/
inductive ND2IntStarDerives {At : Type u} :
    Sign → Set (Formula At) → Set (Formula At) → Formula At → Prop where
  /-- Open proof assumption `φ ∈ Γ`. -/
  | assumePos {Γ Δ : Set (Formula At)} {φ : Formula At} : φ ∈ Γ → ND2IntStarDerives .pos Γ Δ φ
  /-- Open refutation assumption `φ ∈ Δ`. -/
  | assumeNeg {Γ Δ : Set (Formula At)} {φ : Formula At} : φ ∈ Δ → ND2IntStarDerives .neg Γ Δ φ
  /-- Rule $I \to (+)$. -/
  | impIntroPos {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos (insert φ Γ) Δ ψ → ND2IntStarDerives .pos Γ Δ (.imp φ ψ)
  /-- Rule $E \to (+)$. -/
  | impElimPos {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ (.imp φ ψ) → ND2IntStarDerives .pos Γ Δ φ →
      ND2IntStarDerives .pos Γ Δ ψ
  /-- Rule $I_1 \vee (+)$. -/
  | orIntroPosL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ φ → ND2IntStarDerives .pos Γ Δ (.or φ ψ)
  /-- Rule $I_2 \vee (+)$. -/
  | orIntroPosR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ ψ → ND2IntStarDerives .pos Γ Δ (.or φ ψ)
  /-- Generalized rule $E \vee (+)$ with arbitrary minor/conclusion sign `s`. -/
  | orElimPos {s : Sign} {Γ Δ : Set (Formula At)} {φ ψ χ : Formula At} :
      ND2IntStarDerives .pos Γ Δ (.or φ ψ) →
      ND2IntStarDerives s (insert φ Γ) Δ χ → ND2IntStarDerives s (insert ψ Γ) Δ χ →
      ND2IntStarDerives s Γ Δ χ
  /-- Rule $I \wedge (+)$. -/
  | andIntroPos {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ φ → ND2IntStarDerives .pos Γ Δ ψ →
      ND2IntStarDerives .pos Γ Δ (.and φ ψ)
  /-- Rule $E_1 \wedge (+)$. -/
  | andElimPosL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ (.and φ ψ) → ND2IntStarDerives .pos Γ Δ φ
  /-- Rule $E_2 \wedge (+)$. -/
  | andElimPosR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ (.and φ ψ) → ND2IntStarDerives .pos Γ Δ ψ
  /-- Rule $I \mapsfrom (+)$. -/
  | coimpIntroPos {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ φ → ND2IntStarDerives .neg Γ Δ ψ →
      ND2IntStarDerives .pos Γ Δ (.coimp φ ψ)
  /-- Rule $E_1 \mapsfrom (+)$. -/
  | coimpElimPosL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ (.coimp φ ψ) → ND2IntStarDerives .pos Γ Δ φ
  /-- Rule $E_2 \mapsfrom (+)$. -/
  | coimpElimPosR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ (.coimp φ ψ) → ND2IntStarDerives .neg Γ Δ ψ
  /-- Generalized rule $\bot (+)$ with arbitrary conclusion sign `s`. -/
  | botElimPos {s : Sign} {Γ Δ : Set (Formula At)} {φ : Formula At} :
      ND2IntStarDerives .pos Γ Δ .bot → ND2IntStarDerives s Γ Δ φ
  /-- Rule $\top (+)$. -/
  | topIntroPos {Γ Δ : Set (Formula At)} : ND2IntStarDerives .pos Γ Δ .top
  /-- Rule $I \mapsfrom (-)$. -/
  | coimpIntroNeg {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .neg Γ (insert ψ Δ) φ → ND2IntStarDerives .neg Γ Δ (.coimp φ ψ)
  /-- Rule $E \mapsfrom (-)$. -/
  | coimpElimNeg {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .neg Γ Δ (.coimp φ ψ) → ND2IntStarDerives .neg Γ Δ ψ →
      ND2IntStarDerives .neg Γ Δ φ
  /-- Rule $I_1 \wedge (-)$. -/
  | andIntroNegL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .neg Γ Δ φ → ND2IntStarDerives .neg Γ Δ (.and φ ψ)
  /-- Rule $I_2 \wedge (-)$. -/
  | andIntroNegR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .neg Γ Δ ψ → ND2IntStarDerives .neg Γ Δ (.and φ ψ)
  /-- Generalized rule $E \wedge (-)$ with arbitrary minor/conclusion sign `s`. -/
  | andElimNeg {s : Sign} {Γ Δ : Set (Formula At)} {φ ψ χ : Formula At} :
      ND2IntStarDerives .neg Γ Δ (.and φ ψ) →
      ND2IntStarDerives s Γ (insert φ Δ) χ → ND2IntStarDerives s Γ (insert ψ Δ) χ →
      ND2IntStarDerives s Γ Δ χ
  /-- Rule $I \vee (-)$. -/
  | orIntroNeg {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .neg Γ Δ φ → ND2IntStarDerives .neg Γ Δ ψ →
      ND2IntStarDerives .neg Γ Δ (.or φ ψ)
  /-- Rule $E_1 \vee (-)$. -/
  | orElimNegL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .neg Γ Δ (.or φ ψ) → ND2IntStarDerives .neg Γ Δ φ
  /-- Rule $E_2 \vee (-)$. -/
  | orElimNegR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .neg Γ Δ (.or φ ψ) → ND2IntStarDerives .neg Γ Δ ψ
  /-- Rule $I \to (-)$. -/
  | impIntroNeg {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .pos Γ Δ φ → ND2IntStarDerives .neg Γ Δ ψ →
      ND2IntStarDerives .neg Γ Δ (.imp φ ψ)
  /-- Rule $E_1 \to (-)$. -/
  | impElimNegL {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .neg Γ Δ (.imp φ ψ) → ND2IntStarDerives .pos Γ Δ φ
  /-- Rule $E_2 \to (-)$. -/
  | impElimNegR {Γ Δ : Set (Formula At)} {φ ψ : Formula At} :
      ND2IntStarDerives .neg Γ Δ (.imp φ ψ) → ND2IntStarDerives .neg Γ Δ ψ
  /-- Generalized rule $\top (-)$ with arbitrary conclusion sign `s`. -/
  | topElimNeg {s : Sign} {Γ Δ : Set (Formula At)} {φ : Formula At} :
      ND2IntStarDerives .neg Γ Δ .top → ND2IntStarDerives s Γ Δ φ
  /-- Rule $\bot (-)$. -/
  | botIntroNeg {Γ Δ : Set (Formula At)} : ND2IntStarDerives .neg Γ Δ .bot

/-- Monotonicity (weakening) for $\mathsf{N2Int}$ derivations. -/
theorem ND2IntDerives.mono {At : Type u} {s : Sign} {Γ Γ' Δ Δ' : Set (Formula At)}
    {φ : Formula At} (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (h : ND2IntDerives s Γ Δ φ) : ND2IntDerives s Γ' Δ' φ := by
  induction h generalizing Γ' Δ' with
  | assumePos hm => exact .assumePos (hΓ hm)
  | assumeNeg hm => exact .assumeNeg (hΔ hm)
  | impIntroPos _ ih => exact .impIntroPos (ih (Set.insert_subset_insert hΓ) hΔ)
  | impElimPos _ _ ih₁ ih₂ => exact .impElimPos (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | orIntroPosL _ ih => exact .orIntroPosL (ih hΓ hΔ)
  | orIntroPosR _ ih => exact .orIntroPosR (ih hΓ hΔ)
  | orElimPos _ _ _ ih₁ ih₂ ih₃ =>
    exact .orElimPos (ih₁ hΓ hΔ) (ih₂ (Set.insert_subset_insert hΓ) hΔ)
      (ih₃ (Set.insert_subset_insert hΓ) hΔ)
  | andIntroPos _ _ ih₁ ih₂ => exact .andIntroPos (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | andElimPosL _ ih => exact .andElimPosL (ih hΓ hΔ)
  | andElimPosR _ ih => exact .andElimPosR (ih hΓ hΔ)
  | coimpIntroPos _ _ ih₁ ih₂ => exact .coimpIntroPos (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | coimpElimPosL _ ih => exact .coimpElimPosL (ih hΓ hΔ)
  | coimpElimPosR _ ih => exact .coimpElimPosR (ih hΓ hΔ)
  | botElimPos _ ih => exact .botElimPos (ih hΓ hΔ)
  | topIntroPos => exact .topIntroPos
  | coimpIntroNeg _ ih => exact .coimpIntroNeg (ih hΓ (Set.insert_subset_insert hΔ))
  | coimpElimNeg _ _ ih₁ ih₂ => exact .coimpElimNeg (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | andIntroNegL _ ih => exact .andIntroNegL (ih hΓ hΔ)
  | andIntroNegR _ ih => exact .andIntroNegR (ih hΓ hΔ)
  | andElimNeg _ _ _ ih₁ ih₂ ih₃ =>
    exact .andElimNeg (ih₁ hΓ hΔ) (ih₂ hΓ (Set.insert_subset_insert hΔ))
      (ih₃ hΓ (Set.insert_subset_insert hΔ))
  | orIntroNeg _ _ ih₁ ih₂ => exact .orIntroNeg (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | orElimNegL _ ih => exact .orElimNegL (ih hΓ hΔ)
  | orElimNegR _ ih => exact .orElimNegR (ih hΓ hΔ)
  | impIntroNeg _ _ ih₁ ih₂ => exact .impIntroNeg (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | impElimNegL _ ih => exact .impElimNegL (ih hΓ hΔ)
  | impElimNegR _ ih => exact .impElimNegR (ih hΓ hΔ)
  | topElimNeg _ ih => exact .topElimNeg (ih hΓ hΔ)
  | botIntroNeg => exact .botIntroNeg

/-- Monotonicity (weakening) for $\mathsf{N2Int}^*$ derivations. -/
theorem ND2IntStarDerives.mono {At : Type u} {s : Sign} {Γ Γ' Δ Δ' : Set (Formula At)}
    {φ : Formula At} (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (h : ND2IntStarDerives s Γ Δ φ) : ND2IntStarDerives s Γ' Δ' φ := by
  induction h generalizing Γ' Δ' with
  | assumePos hm => exact .assumePos (hΓ hm)
  | assumeNeg hm => exact .assumeNeg (hΔ hm)
  | impIntroPos _ ih => exact .impIntroPos (ih (Set.insert_subset_insert hΓ) hΔ)
  | impElimPos _ _ ih₁ ih₂ => exact .impElimPos (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | orIntroPosL _ ih => exact .orIntroPosL (ih hΓ hΔ)
  | orIntroPosR _ ih => exact .orIntroPosR (ih hΓ hΔ)
  | orElimPos _ _ _ ih₁ ih₂ ih₃ =>
    exact .orElimPos (ih₁ hΓ hΔ) (ih₂ (Set.insert_subset_insert hΓ) hΔ)
      (ih₃ (Set.insert_subset_insert hΓ) hΔ)
  | andIntroPos _ _ ih₁ ih₂ => exact .andIntroPos (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | andElimPosL _ ih => exact .andElimPosL (ih hΓ hΔ)
  | andElimPosR _ ih => exact .andElimPosR (ih hΓ hΔ)
  | coimpIntroPos _ _ ih₁ ih₂ => exact .coimpIntroPos (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | coimpElimPosL _ ih => exact .coimpElimPosL (ih hΓ hΔ)
  | coimpElimPosR _ ih => exact .coimpElimPosR (ih hΓ hΔ)
  | botElimPos _ ih => exact .botElimPos (ih hΓ hΔ)
  | topIntroPos => exact .topIntroPos
  | coimpIntroNeg _ ih => exact .coimpIntroNeg (ih hΓ (Set.insert_subset_insert hΔ))
  | coimpElimNeg _ _ ih₁ ih₂ => exact .coimpElimNeg (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | andIntroNegL _ ih => exact .andIntroNegL (ih hΓ hΔ)
  | andIntroNegR _ ih => exact .andIntroNegR (ih hΓ hΔ)
  | andElimNeg _ _ _ ih₁ ih₂ ih₃ =>
    exact .andElimNeg (ih₁ hΓ hΔ) (ih₂ hΓ (Set.insert_subset_insert hΔ))
      (ih₃ hΓ (Set.insert_subset_insert hΔ))
  | orIntroNeg _ _ ih₁ ih₂ => exact .orIntroNeg (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | orElimNegL _ ih => exact .orElimNegL (ih hΓ hΔ)
  | orElimNegR _ ih => exact .orElimNegR (ih hΓ hΔ)
  | impIntroNeg _ _ ih₁ ih₂ => exact .impIntroNeg (ih₁ hΓ hΔ) (ih₂ hΓ hΔ)
  | impElimNegL _ ih => exact .impElimNegL (ih hΓ hΔ)
  | impElimNegR _ ih => exact .impElimNegR (ih hΓ hΔ)
  | topElimNeg _ ih => exact .topElimNeg (ih hΓ hΔ)
  | botIntroNeg => exact .botIntroNeg

private lemma finset_erase_subset_of_subset_insert {α : Type*} [DecidableEq α]
    {Θ : Finset α} {a : α} {Γ : Set α} (h : (Θ : Set α) ⊆ insert a Γ) :
    ((Θ.erase a : Finset α) : Set α) ⊆ Γ := by
  intro x hx
  simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hx
  exact (Set.mem_insert_iff.mp (h hx.1)).resolve_left hx.2

private lemma coe_subset_insert_erase {α : Type*} [DecidableEq α]
    (Θ : Finset α) (a : α) :
    (Θ : Set α) ⊆ insert a ((Θ.erase a : Finset α) : Set α) := by
  intro x hx
  by_cases hxa : x = a <;> simp [hx, hxa]

private lemma exists_finset_unary {At : Type u} {Γ Δ : Set (Formula At)}
    {s₁ : Sign} {φ₁ : Formula At}
    (h₁ : ∃ Θ : Finset (Formula At), ∃ Δ₀ : Finset (Formula At),
      (Θ : Set _) ⊆ Γ ∧ (Δ₀ : Set _) ⊆ Δ ∧ ND2IntStarDerives s₁ Θ Δ₀ φ₁)
    {s : Sign} {φ : Formula At}
    (mk : ∀ {Θ Δ₀ : Set (Formula At)},
      ND2IntStarDerives s₁ Θ Δ₀ φ₁ → ND2IntStarDerives s Θ Δ₀ φ) :
    ∃ Θ : Finset (Formula At), ∃ Δ₀ : Finset (Formula At),
      (Θ : Set _) ⊆ Γ ∧ (Δ₀ : Set _) ⊆ Δ ∧ ND2IntStarDerives s Θ Δ₀ φ :=
  let ⟨Θ, Δ₀, hΘ, hΔ₀, d⟩ := h₁
  ⟨Θ, Δ₀, hΘ, hΔ₀, mk d⟩

private lemma exists_finset_pair {At : Type u} {Γ Δ : Set (Formula At)}
    {s₁ s₂ : Sign} {φ₁ φ₂ : Formula At}
    (h₁ : ∃ Θ : Finset (Formula At), ∃ Δ₀ : Finset (Formula At),
      (Θ : Set _) ⊆ Γ ∧ (Δ₀ : Set _) ⊆ Δ ∧ ND2IntStarDerives s₁ Θ Δ₀ φ₁)
    (h₂ : ∃ Θ : Finset (Formula At), ∃ Δ₀ : Finset (Formula At),
      (Θ : Set _) ⊆ Γ ∧ (Δ₀ : Set _) ⊆ Δ ∧ ND2IntStarDerives s₂ Θ Δ₀ φ₂)
    {s : Sign} {φ : Formula At}
    (mk : ∀ {Θ Δ₀ : Set (Formula At)},
      ND2IntStarDerives s₁ Θ Δ₀ φ₁ → ND2IntStarDerives s₂ Θ Δ₀ φ₂ →
      ND2IntStarDerives s Θ Δ₀ φ) :
    ∃ Θ : Finset (Formula At), ∃ Δ₀ : Finset (Formula At),
      (Θ : Set _) ⊆ Γ ∧ (Δ₀ : Set _) ⊆ Δ ∧ ND2IntStarDerives s Θ Δ₀ φ := by
  classical
  obtain ⟨Θ₁, Δ₁, hΘ₁, hΔ₁, d₁⟩ := h₁
  obtain ⟨Θ₂, Δ₂, hΘ₂, hΔ₂, d₂⟩ := h₂
  refine ⟨Θ₁ ∪ Θ₂, Δ₁ ∪ Δ₂, ?_, ?_, mk (d₁.mono ?_ ?_) (d₂.mono ?_ ?_)⟩ <;>
    simp [hΘ₁, hΘ₂, hΔ₁, hΔ₂]

/-- Compactness of $\mathsf{N2Int}^*$: every derivation uses only finite subsets of `Γ` and `Δ`. -/
theorem ND2IntStarDerives.exists_finset_subset {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {φ : Formula At} (h : ND2IntStarDerives s Γ Δ φ) :
    ∃ Θ : Finset (Formula At), ∃ Δ₀ : Finset (Formula At),
      (Θ : Set (Formula At)) ⊆ Γ ∧ (Δ₀ : Set (Formula At)) ⊆ Δ ∧
        ND2IntStarDerives s Θ Δ₀ φ := by
  classical
  induction h with
  | @assumePos Γ Δ φ hmem =>
    exact ⟨{φ}, ∅, by simpa using hmem, by simp, .assumePos (by simp)⟩
  | @assumeNeg Γ Δ φ hmem =>
    exact ⟨∅, {φ}, by simp, by simpa using hmem, .assumeNeg (by simp)⟩
  | @impIntroPos Γ Δ φ ψ _ ih =>
    obtain ⟨Θ, Δ₀, hΘ, hΔ₀, d⟩ := ih
    refine ⟨Θ.erase φ, Δ₀, finset_erase_subset_of_subset_insert hΘ, hΔ₀, .impIntroPos ?_⟩
    exact d.mono (coe_subset_insert_erase Θ φ) Set.Subset.rfl
  | impElimPos _ _ ih₁ ih₂ => exact exists_finset_pair ih₁ ih₂ .impElimPos
  | orIntroPosL _ ih => exact exists_finset_unary ih .orIntroPosL
  | orIntroPosR _ ih => exact exists_finset_unary ih .orIntroPosR
  | @orElimPos s Γ Δ φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨Θ₁, Δ₁, hΘ₁, hΔ₁, d₁⟩ := ih₁
    obtain ⟨Θ₂, Δ₂, hΘ₂, hΔ₂, d₂⟩ := ih₂
    obtain ⟨Θ₃, Δ₃, hΘ₃, hΔ₃, d₃⟩ := ih₃
    have hΘ₂' := finset_erase_subset_of_subset_insert hΘ₂
    have hΘ₃' := finset_erase_subset_of_subset_insert hΘ₃
    refine ⟨Θ₁ ∪ (Θ₂.erase φ ∪ Θ₃.erase ψ), Δ₁ ∪ (Δ₂ ∪ Δ₃), ?_, ?_,
      .orElimPos (φ := φ) (ψ := ψ) ?_ ?_ ?_⟩
    · simp only [Finset.coe_union]; exact Set.union_subset hΘ₁ (Set.union_subset hΘ₂' hΘ₃')
    · simp only [Finset.coe_union]; exact Set.union_subset hΔ₁ (Set.union_subset hΔ₂ hΔ₃)
    · exact d₁.mono (by simp) (by simp)
    · exact d₂.mono ((coe_subset_insert_erase Θ₂ φ).trans (Set.insert_subset_insert (by
        simp only [Finset.coe_union]; exact Set.subset_union_left.trans Set.subset_union_right)))
        (by simp only [Finset.coe_union]; exact Set.subset_union_left.trans Set.subset_union_right)
    · exact d₃.mono ((coe_subset_insert_erase Θ₃ ψ).trans (Set.insert_subset_insert (by
        simp only [Finset.coe_union]
        exact Set.subset_union_right.trans Set.subset_union_right)))
        (by simp only [Finset.coe_union]
            exact Set.subset_union_right.trans Set.subset_union_right)
  | andIntroPos _ _ ih₁ ih₂ => exact exists_finset_pair ih₁ ih₂ .andIntroPos
  | andElimPosL _ ih => exact exists_finset_unary ih .andElimPosL
  | andElimPosR _ ih => exact exists_finset_unary ih .andElimPosR
  | coimpIntroPos _ _ ih₁ ih₂ => exact exists_finset_pair ih₁ ih₂ .coimpIntroPos
  | coimpElimPosL _ ih => exact exists_finset_unary ih .coimpElimPosL
  | coimpElimPosR _ ih => exact exists_finset_unary ih .coimpElimPosR
  | botElimPos _ ih => exact exists_finset_unary ih .botElimPos
  | topIntroPos => exact ⟨∅, ∅, by simp, by simp, .topIntroPos⟩
  | @coimpIntroNeg Γ Δ φ ψ _ ih =>
    obtain ⟨Θ, Δ₀, hΘ, hΔ₀, d⟩ := ih
    refine ⟨Θ, Δ₀.erase ψ, hΘ, finset_erase_subset_of_subset_insert hΔ₀, .coimpIntroNeg ?_⟩
    exact d.mono Set.Subset.rfl (coe_subset_insert_erase Δ₀ ψ)
  | coimpElimNeg _ _ ih₁ ih₂ => exact exists_finset_pair ih₁ ih₂ .coimpElimNeg
  | andIntroNegL _ ih => exact exists_finset_unary ih .andIntroNegL
  | andIntroNegR _ ih => exact exists_finset_unary ih .andIntroNegR
  | @andElimNeg s Γ Δ φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨Θ₁, Δ₁, hΘ₁, hΔ₁, d₁⟩ := ih₁
    obtain ⟨Θ₂, Δ₂, hΘ₂, hΔ₂, d₂⟩ := ih₂
    obtain ⟨Θ₃, Δ₃, hΘ₃, hΔ₃, d₃⟩ := ih₃
    have hΔ₂' := finset_erase_subset_of_subset_insert hΔ₂
    have hΔ₃' := finset_erase_subset_of_subset_insert hΔ₃
    refine ⟨Θ₁ ∪ (Θ₂ ∪ Θ₃), Δ₁ ∪ (Δ₂.erase φ ∪ Δ₃.erase ψ), ?_, ?_,
      .andElimNeg (φ := φ) (ψ := ψ) ?_ ?_ ?_⟩
    · simp only [Finset.coe_union]; exact Set.union_subset hΘ₁ (Set.union_subset hΘ₂ hΘ₃)
    · simp only [Finset.coe_union]; exact Set.union_subset hΔ₁ (Set.union_subset hΔ₂' hΔ₃')
    · exact d₁.mono (by simp) (by simp)
    · exact d₂.mono (by
        simp only [Finset.coe_union]; exact Set.subset_union_left.trans Set.subset_union_right)
        ((coe_subset_insert_erase Δ₂ φ).trans (Set.insert_subset_insert (by
          simp only [Finset.coe_union]
          exact Set.subset_union_left.trans Set.subset_union_right)))
    · exact d₃.mono (by
        simp only [Finset.coe_union]; exact Set.subset_union_right.trans Set.subset_union_right)
        ((coe_subset_insert_erase Δ₃ ψ).trans (Set.insert_subset_insert (by
          simp only [Finset.coe_union]
          exact Set.subset_union_right.trans Set.subset_union_right)))
  | orIntroNeg _ _ ih₁ ih₂ => exact exists_finset_pair ih₁ ih₂ .orIntroNeg
  | orElimNegL _ ih => exact exists_finset_unary ih .orElimNegL
  | orElimNegR _ ih => exact exists_finset_unary ih .orElimNegR
  | impIntroNeg _ _ ih₁ ih₂ => exact exists_finset_pair ih₁ ih₂ .impIntroNeg
  | impElimNegL _ ih => exact exists_finset_unary ih .impElimNegL
  | impElimNegR _ ih => exact exists_finset_unary ih .impElimNegR
  | topElimNeg _ ih => exact exists_finset_unary ih .topElimNeg
  | botIntroNeg => exact ⟨∅, ∅, by simp, by simp, .botIntroNeg⟩

/-- Derivability in $\mathsf{N2Int}$ of generalized disjunction elimination (Proposition 1). -/
theorem nd2Int_orElimPos {At : Type u} {s : Sign} {Γ Δ : Set (Formula At)}
    {φ ψ χ : Formula At} (h₁ : ND2IntDerives .pos Γ Δ (.or φ ψ))
    (h₂ : ND2IntDerives s (insert φ Γ) Δ χ) (h₃ : ND2IntDerives s (insert ψ Γ) Δ χ) :
    ND2IntDerives s Γ Δ χ := by
  cases s
  · exact .orElimPos h₁ h₂ h₃
  · exact .coimpElimPosR (φ := .top)
      (.orElimPos h₁ (.coimpIntroPos .topIntroPos h₂) (.coimpIntroPos .topIntroPos h₃))

/-- Derivability in $\mathsf{N2Int}$ of the generalized $\bot (+)$ rule (Proposition 1). -/
theorem nd2Int_botElimPos {At : Type u} {s : Sign} {Γ Δ : Set (Formula At)} {φ : Formula At}
    (h : ND2IntDerives .pos Γ Δ .bot) : ND2IntDerives s Γ Δ φ := by
  cases s
  · exact .botElimPos h
  · exact .coimpElimPosR (φ := .top) (.botElimPos h)

/-- Derivability in $\mathsf{N2Int}$ of generalized negated-conjunction elimination
(Proposition 1). -/
theorem nd2Int_andElimNeg {At : Type u} {s : Sign} {Γ Δ : Set (Formula At)}
    {φ ψ χ : Formula At} (h₁ : ND2IntDerives .neg Γ Δ (.and φ ψ))
    (h₂ : ND2IntDerives s Γ (insert φ Δ) χ) (h₃ : ND2IntDerives s Γ (insert ψ Δ) χ) :
    ND2IntDerives s Γ Δ χ := by
  cases s
  · exact .impElimNegL (ψ := .bot)
      (.andElimNeg h₁ (.impIntroNeg h₂ .botIntroNeg) (.impIntroNeg h₃ .botIntroNeg))
  · exact .andElimNeg h₁ h₂ h₃

/-- Derivability in $\mathsf{N2Int}$ of the generalized $\top (-)$ rule (Proposition 1). -/
theorem nd2Int_topElimNeg {At : Type u} {s : Sign} {Γ Δ : Set (Formula At)} {φ : Formula At}
    (h : ND2IntDerives .neg Γ Δ .top) : ND2IntDerives s Γ Δ φ := by
  cases s
  · exact .impElimNegL (ψ := .bot) (.topElimNeg h)
  · exact .topElimNeg h

/-- Every $\mathsf{N2Int}$ derivation embeds directly into $\mathsf{N2Int}^*$. -/
theorem ND2IntDerives.toStar {At : Type u} {s : Sign} {Γ Δ : Set (Formula At)} {φ : Formula At}
    (h : ND2IntDerives s Γ Δ φ) : ND2IntStarDerives s Γ Δ φ := by
  induction h with
  | assumePos hm => exact .assumePos hm
  | assumeNeg hm => exact .assumeNeg hm
  | impIntroPos _ ih => exact .impIntroPos ih
  | impElimPos _ _ ih₁ ih₂ => exact .impElimPos ih₁ ih₂
  | orIntroPosL _ ih => exact .orIntroPosL ih
  | orIntroPosR _ ih => exact .orIntroPosR ih
  | orElimPos _ _ _ ih₁ ih₂ ih₃ => exact .orElimPos ih₁ ih₂ ih₃
  | andIntroPos _ _ ih₁ ih₂ => exact .andIntroPos ih₁ ih₂
  | andElimPosL _ ih => exact .andElimPosL ih
  | andElimPosR _ ih => exact .andElimPosR ih
  | coimpIntroPos _ _ ih₁ ih₂ => exact .coimpIntroPos ih₁ ih₂
  | coimpElimPosL _ ih => exact .coimpElimPosL ih
  | coimpElimPosR _ ih => exact .coimpElimPosR ih
  | botElimPos _ ih => exact .botElimPos ih
  | topIntroPos => exact .topIntroPos
  | coimpIntroNeg _ ih => exact .coimpIntroNeg ih
  | coimpElimNeg _ _ ih₁ ih₂ => exact .coimpElimNeg ih₁ ih₂
  | andIntroNegL _ ih => exact .andIntroNegL ih
  | andIntroNegR _ ih => exact .andIntroNegR ih
  | andElimNeg _ _ _ ih₁ ih₂ ih₃ => exact .andElimNeg ih₁ ih₂ ih₃
  | orIntroNeg _ _ ih₁ ih₂ => exact .orIntroNeg ih₁ ih₂
  | orElimNegL _ ih => exact .orElimNegL ih
  | orElimNegR _ ih => exact .orElimNegR ih
  | impIntroNeg _ _ ih₁ ih₂ => exact .impIntroNeg ih₁ ih₂
  | impElimNegL _ ih => exact .impElimNegL ih
  | impElimNegR _ ih => exact .impElimNegR ih
  | topElimNeg _ ih => exact .topElimNeg ih
  | botIntroNeg => exact .botIntroNeg

/-- Every $\mathsf{N2Int}^*$ derivation translates back into $\mathsf{N2Int}$ via the derivable
generalized elimination rules (`nd2Int_orElimPos`, `nd2Int_botElimPos`, `nd2Int_andElimNeg`, and
`nd2Int_topElimNeg`). -/
theorem ND2IntStarDerives.toBase {At : Type u} {s : Sign} {Γ Δ : Set (Formula At)} {φ : Formula At}
    (h : ND2IntStarDerives s Γ Δ φ) : ND2IntDerives s Γ Δ φ := by
  induction h with
  | assumePos hm => exact .assumePos hm
  | assumeNeg hm => exact .assumeNeg hm
  | impIntroPos _ ih => exact .impIntroPos ih
  | impElimPos _ _ ih₁ ih₂ => exact .impElimPos ih₁ ih₂
  | orIntroPosL _ ih => exact .orIntroPosL ih
  | orIntroPosR _ ih => exact .orIntroPosR ih
  | orElimPos _ _ _ ih₁ ih₂ ih₃ => exact nd2Int_orElimPos ih₁ ih₂ ih₃
  | andIntroPos _ _ ih₁ ih₂ => exact .andIntroPos ih₁ ih₂
  | andElimPosL _ ih => exact .andElimPosL ih
  | andElimPosR _ ih => exact .andElimPosR ih
  | coimpIntroPos _ _ ih₁ ih₂ => exact .coimpIntroPos ih₁ ih₂
  | coimpElimPosL _ ih => exact .coimpElimPosL ih
  | coimpElimPosR _ ih => exact .coimpElimPosR ih
  | botElimPos _ ih => exact nd2Int_botElimPos ih
  | topIntroPos => exact .topIntroPos
  | coimpIntroNeg _ ih => exact .coimpIntroNeg ih
  | coimpElimNeg _ _ ih₁ ih₂ => exact .coimpElimNeg ih₁ ih₂
  | andIntroNegL _ ih => exact .andIntroNegL ih
  | andIntroNegR _ ih => exact .andIntroNegR ih
  | andElimNeg _ _ _ ih₁ ih₂ ih₃ => exact nd2Int_andElimNeg ih₁ ih₂ ih₃
  | orIntroNeg _ _ ih₁ ih₂ => exact .orIntroNeg ih₁ ih₂
  | orElimNegL _ ih => exact .orElimNegL ih
  | orElimNegR _ ih => exact .orElimNegR ih
  | impIntroNeg _ _ ih₁ ih₂ => exact .impIntroNeg ih₁ ih₂
  | impElimNegL _ ih => exact .impElimNegL ih
  | impElimNegR _ ih => exact .impElimNegR ih
  | topElimNeg _ ih => exact nd2Int_topElimNeg ih
  | botIntroNeg => exact .botIntroNeg

/-- Deductive equivalence of $\mathsf{N2Int}$ and $\mathsf{N2Int}^*$. -/
theorem nd2IntDerives_iff_nd2IntStarDerives {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {φ : Formula At} :
    ND2IntDerives s Γ Δ φ ↔ ND2IntStarDerives s Γ Δ φ :=
  ⟨ND2IntDerives.toStar, ND2IntStarDerives.toBase⟩

end NaturalDeduction

/-! ### Bilateral Kripke Semantics and Soundness -/

section KripkeSemantics

/-- Bilateral Kripke forcing relation $\mathcal{M}, w \vDash^s \varphi$ on a preorder `W` with
persistent positive and negative atomic valuations `Vpos Vneg : At → UpperSet W`
(Definitions 7–8, using Wansing's persistent `u ≥ w` clauses for `imp +` and `coimp -`). -/
def kripkeForces {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) : Sign → W → Formula At → Prop
  | .pos, w, .atom p => w ∈ Vpos p
  | .neg, w, .atom p => w ∈ Vneg p
  | .pos, _, .bot => False
  | .neg, _, .bot => True
  | .pos, _, .top => True
  | .neg, _, .top => False
  | .pos, w, .and φ ψ => kripkeForces Vpos Vneg .pos w φ ∧ kripkeForces Vpos Vneg .pos w ψ
  | .neg, w, .and φ ψ => kripkeForces Vpos Vneg .neg w φ ∨ kripkeForces Vpos Vneg .neg w ψ
  | .pos, w, .or φ ψ => kripkeForces Vpos Vneg .pos w φ ∨ kripkeForces Vpos Vneg .pos w ψ
  | .neg, w, .or φ ψ => kripkeForces Vpos Vneg .neg w φ ∧ kripkeForces Vpos Vneg .neg w ψ
  | .pos, w, .imp φ ψ =>
      ∀ ⦃u : W⦄, w ≤ u → kripkeForces Vpos Vneg .pos u φ → kripkeForces Vpos Vneg .pos u ψ
  | .neg, w, .imp φ ψ => kripkeForces Vpos Vneg .pos w φ ∧ kripkeForces Vpos Vneg .neg w ψ
  | .pos, w, .coimp φ ψ => kripkeForces Vpos Vneg .pos w φ ∧ kripkeForces Vpos Vneg .neg w ψ
  | .neg, w, .coimp φ ψ =>
      ∀ ⦃u : W⦄, w ≤ u → kripkeForces Vpos Vneg .neg u ψ → kripkeForces Vpos Vneg .neg u φ

section KripkeSimp

variable {At : Type u} {W : Type*} [Preorder W] (Vpos Vneg : At → UpperSet W) (w : W)

/-- Positive forcing of an atomic formula `atom p`. -/
@[simp, grind =] lemma kripkeForces_pos_atom (p : At) :
    kripkeForces Vpos Vneg .pos w (.atom p) ↔ w ∈ Vpos p := Iff.rfl
/-- Negative forcing of an atomic formula `atom p`. -/
@[simp, grind =] lemma kripkeForces_neg_atom (p : At) :
    kripkeForces Vpos Vneg .neg w (.atom p) ↔ w ∈ Vneg p := Iff.rfl
/-- Positive forcing of falsum `bot` is `False`. -/
@[simp, grind =] lemma kripkeForces_pos_bot :
    kripkeForces Vpos Vneg .pos w .bot ↔ False := Iff.rfl
/-- Negative forcing of falsum `bot` is `True`. -/
@[simp, grind =] lemma kripkeForces_neg_bot :
    kripkeForces Vpos Vneg .neg w .bot ↔ True := Iff.rfl
/-- Positive forcing of verum `top` is `True`. -/
@[simp, grind =] lemma kripkeForces_pos_top :
    kripkeForces Vpos Vneg .pos w .top ↔ True := Iff.rfl
/-- Negative forcing of verum `top` is `False`. -/
@[simp, grind =] lemma kripkeForces_neg_top :
    kripkeForces Vpos Vneg .neg w .top ↔ False := Iff.rfl
/-- Positive forcing of a conjunction `φ.and ψ`. -/
@[simp, grind =] lemma kripkeForces_pos_and (φ ψ : Formula At) :
    kripkeForces Vpos Vneg .pos w (φ.and ψ) ↔
      kripkeForces Vpos Vneg .pos w φ ∧ kripkeForces Vpos Vneg .pos w ψ := Iff.rfl
/-- Negative forcing of a conjunction `φ.and ψ`. -/
@[simp, grind =] lemma kripkeForces_neg_and (φ ψ : Formula At) :
    kripkeForces Vpos Vneg .neg w (φ.and ψ) ↔
      kripkeForces Vpos Vneg .neg w φ ∨ kripkeForces Vpos Vneg .neg w ψ := Iff.rfl
/-- Positive forcing of a disjunction `φ.or ψ`. -/
@[simp, grind =] lemma kripkeForces_pos_or (φ ψ : Formula At) :
    kripkeForces Vpos Vneg .pos w (φ.or ψ) ↔
      kripkeForces Vpos Vneg .pos w φ ∨ kripkeForces Vpos Vneg .pos w ψ := Iff.rfl
/-- Negative forcing of a disjunction `φ.or ψ`. -/
@[simp, grind =] lemma kripkeForces_neg_or (φ ψ : Formula At) :
    kripkeForces Vpos Vneg .neg w (φ.or ψ) ↔
      kripkeForces Vpos Vneg .neg w φ ∧ kripkeForces Vpos Vneg .neg w ψ := Iff.rfl
/-- Positive forcing of an implication `φ.imp ψ`. -/
@[simp, grind =] lemma kripkeForces_pos_imp (φ ψ : Formula At) :
    kripkeForces Vpos Vneg .pos w (φ.imp ψ) ↔
      ∀ ⦃u : W⦄, w ≤ u → kripkeForces Vpos Vneg .pos u φ → kripkeForces Vpos Vneg .pos u ψ :=
  Iff.rfl
/-- Negative forcing of an implication `φ.imp ψ`. -/
@[simp, grind =] lemma kripkeForces_neg_imp (φ ψ : Formula At) :
    kripkeForces Vpos Vneg .neg w (φ.imp ψ) ↔
      kripkeForces Vpos Vneg .pos w φ ∧ kripkeForces Vpos Vneg .neg w ψ := Iff.rfl
/-- Positive forcing of a co-implication `φ.coimp ψ`. -/
@[simp, grind =] lemma kripkeForces_pos_coimp (φ ψ : Formula At) :
    kripkeForces Vpos Vneg .pos w (φ.coimp ψ) ↔
      kripkeForces Vpos Vneg .pos w φ ∧ kripkeForces Vpos Vneg .neg w ψ := Iff.rfl
/-- Negative forcing of a co-implication `φ.coimp ψ`. -/
@[simp, grind =] lemma kripkeForces_neg_coimp (φ ψ : Formula At) :
    kripkeForces Vpos Vneg .neg w (φ.coimp ψ) ↔
      ∀ ⦃u : W⦄, w ≤ u → kripkeForces Vpos Vneg .neg u ψ → kripkeForces Vpos Vneg .neg u φ :=
  Iff.rfl
/-- Positive forcing of syntactic negation `φ.neg`. -/
@[simp, grind =] lemma kripkeForces_pos_neg (φ : Formula At) :
    kripkeForces Vpos Vneg .pos w φ.neg ↔
      ∀ ⦃u : W⦄, w ≤ u → ¬ kripkeForces Vpos Vneg .pos u φ := by simp [Formula.neg_def]
/-- Negative forcing of syntactic negation `φ.neg` coincides with positive forcing of `φ`. -/
@[simp, grind =] lemma kripkeForces_neg_neg (φ : Formula At) :
    kripkeForces Vpos Vneg .neg w φ.neg ↔ kripkeForces Vpos Vneg .pos w φ := by
  simp [Formula.neg_def]
/-- Positive forcing of co-negation `φ.coneg` coincides with negative forcing of `φ`. -/
@[simp, grind =] lemma kripkeForces_pos_coneg (φ : Formula At) :
    kripkeForces Vpos Vneg .pos w φ.coneg ↔ kripkeForces Vpos Vneg .neg w φ := by
  simp [Formula.coneg_def]
/-- Negative forcing of co-negation `φ.coneg`. -/
@[simp, grind =] lemma kripkeForces_neg_coneg (φ : Formula At) :
    kripkeForces Vpos Vneg .neg w φ.coneg ↔
      ∀ ⦃u : W⦄, w ≤ u → ¬ kripkeForces Vpos Vneg .neg u φ := by simp [Formula.coneg_def]

end KripkeSimp

/-- Persistence (monotonicity) of bilateral Kripke forcing along preorder steps `w ≤ u`. -/
theorem kripkeForces_mono {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) {s : Sign} {w u : W} (hwu : w ≤ u) {φ : Formula At}
    (h : kripkeForces Vpos Vneg s w φ) : kripkeForces Vpos Vneg s u φ := by
  induction φ generalizing s w u with
  | atom p =>
    cases s with | pos => exact (Vpos p).upper hwu h | neg => exact (Vneg p).upper hwu h
  | bot => cases s with | pos => exact h.elim | neg => trivial
  | top => cases s with | pos => trivial | neg => exact h.elim
  | and _ _ ih₁ ih₂ =>
    cases s with | pos => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩ | neg => exact h.imp (ih₁ hwu) (ih₂ hwu)
  | or _ _ ih₁ ih₂ =>
    cases s with | pos => exact h.imp (ih₁ hwu) (ih₂ hwu) | neg => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩
  | imp _ _ ih₁ ih₂ =>
    cases s with
    | pos => exact fun _ huv hv ↦ h (hwu.trans huv) hv
    | neg => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩
  | coimp _ _ ih₁ ih₂ =>
    cases s with
    | pos => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩
    | neg => exact fun _ huv hv ↦ h (hwu.trans huv) hv

/-- Duality symmetry of bilateral Kripke forcing under swapping `Vpos` and `Vneg`. -/
theorem kripkeForces_dual {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) (s : Sign) (w : W) (φ : Formula At) :
    kripkeForces Vneg Vpos s.dual w φ.dual ↔ kripkeForces Vpos Vneg s w φ := by
  induction φ generalizing s w with
  | atom p | bot | top => cases s <;> rfl
  | and _ _ ih₁ ih₂ =>
    cases s with
    | pos => exact and_congr (ih₁ .pos w) (ih₂ .pos w)
    | neg => exact or_congr (ih₁ .neg w) (ih₂ .neg w)
  | or _ _ ih₁ ih₂ =>
    cases s with
    | pos => exact or_congr (ih₁ .pos w) (ih₂ .pos w)
    | neg => exact and_congr (ih₁ .neg w) (ih₂ .neg w)
  | imp _ _ ih₁ ih₂ =>
    cases s with
    | pos => exact forall₂_congr fun u _ ↦ imp_congr (ih₁ .pos u) (ih₂ .pos u)
    | neg => exact (and_congr (ih₂ .neg w) (ih₁ .pos w)).trans and_comm
  | coimp _ _ ih₁ ih₂ =>
    cases s with
    | pos => exact (and_congr (ih₂ .neg w) (ih₁ .pos w)).trans and_comm
    | neg => exact forall₂_congr fun u _ ↦ imp_congr (ih₂ .neg u) (ih₁ .neg u)

/-- Model validity $\mathcal{M} \vDash^s \varphi$ (Definition 8, items 15–16). -/
def kripkeValidIn {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) (s : Sign) (φ : Formula At) : Prop :=
  ∀ w : W, kripkeForces Vpos Vneg s w φ
/-- Definitional unfolding of `kripkeValidIn`. -/
lemma kripkeValidIn_def {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) (s : Sign) (φ : Formula At) :
    kripkeValidIn Vpos Vneg s φ = ∀ w : W, kripkeForces Vpos Vneg s w φ := by rfl
/-- Characterization of `kripkeValidIn`. -/
@[simp, grind =] lemma kripkeValidIn_iff {At : Type u} {W : Type*} [Preorder W]
    {Vpos Vneg : At → UpperSet W} {s : Sign} {φ : Formula At} :
    kripkeValidIn Vpos Vneg s φ ↔ ∀ w : W, kripkeForces Vpos Vneg s w φ := Iff.rfl

/-- Frame validity on a preorder `W` across all persistent bilateral valuations. -/
def kripkeValidOn {At : Type u} (W : Type*) [Preorder W] (s : Sign) (φ : Formula At) : Prop :=
  ∀ Vpos Vneg : At → UpperSet W, kripkeValidIn Vpos Vneg s φ
/-- Definitional unfolding of `kripkeValidOn`. -/
lemma kripkeValidOn_def {At : Type u} (W : Type*) [Preorder W] (s : Sign) (φ : Formula At) :
    kripkeValidOn W s φ = ∀ Vpos Vneg : At → UpperSet W, kripkeValidIn Vpos Vneg s φ := by rfl
/-- Characterization of `kripkeValidOn`. -/
@[simp, grind =] lemma kripkeValidOn_iff {At : Type u} {W : Type*} [Preorder W]
    {s : Sign} {φ : Formula At} :
    kripkeValidOn W s φ ↔ ∀ (Vpos Vneg : At → UpperSet W) (w : W),
      kripkeForces Vpos Vneg s w φ := Iff.rfl

/-- Logical Kripke validity $\vDash^s \varphi$ across all preorders in `Type u`
(Definition 8, items 17–18). -/
def kripkeValid {At : Type u} (s : Sign) (φ : Formula At) : Prop :=
  ∀ (W : Type u) [Preorder W], kripkeValidOn W s φ
/-- Definitional unfolding of `kripkeValid`. -/
lemma kripkeValid_def {At : Type u} (s : Sign) (φ : Formula At) :
    kripkeValid s φ = ∀ (W : Type u) [Preorder W], kripkeValidOn W s φ := by rfl
/-- Characterization of `kripkeValid`. -/
@[simp, grind =] lemma kripkeValid_iff {At : Type u} {s : Sign} {φ : Formula At} :
    kripkeValid s φ ↔ ∀ (W : Type u) [Preorder W], kripkeValidOn W s φ := Iff.rfl

/-- Local bilateral Kripke entailment $\Gamma; \Delta \vDash^s \chi$ across all preorders in
`Type u`, holding when every preorder state forcing all of `Γ` positively and `Δ` negatively forces
the consequent `χ` with polarity `s`. -/
def kripkeEntails {At : Type u} (s : Sign) (Γ Δ : Set (Formula At)) (χ : Formula At) : Prop :=
  ∀ (W : Type u) [Preorder W] (Vpos Vneg : At → UpperSet W) (w : W),
    (∀ φ ∈ Γ, kripkeForces Vpos Vneg .pos w φ) →
    (∀ ψ ∈ Δ, kripkeForces Vpos Vneg .neg w ψ) →
    kripkeForces Vpos Vneg s w χ
/-- Definitional unfolding of `kripkeEntails`. -/
lemma kripkeEntails_def {At : Type u} (s : Sign) (Γ Δ : Set (Formula At)) (χ : Formula At) :
    kripkeEntails s Γ Δ χ =
      ∀ (W : Type u) [Preorder W] (Vpos Vneg : At → UpperSet W) (w : W),
        (∀ φ ∈ Γ, kripkeForces Vpos Vneg .pos w φ) →
        (∀ ψ ∈ Δ, kripkeForces Vpos Vneg .neg w ψ) →
        kripkeForces Vpos Vneg s w χ := by rfl
/-- Characterization of `kripkeEntails`. -/
@[simp, grind =] lemma kripkeEntails_iff {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} :
    kripkeEntails s Γ Δ χ ↔
      ∀ (W : Type u) [Preorder W] (Vpos Vneg : At → UpperSet W) (w : W),
        (∀ φ ∈ Γ, kripkeForces Vpos Vneg .pos w φ) →
        (∀ ψ ∈ Δ, kripkeForces Vpos Vneg .neg w ψ) →
        kripkeForces Vpos Vneg s w χ := Iff.rfl

/-- Empty-context Kripke entailment coincides with logical Kripke validity. -/
theorem kripkeValid_iff_kripkeEntails_empty {At : Type u} {s : Sign} {φ : Formula At} :
    kripkeValid s φ ↔ kripkeEntails s ∅ ∅ φ := by simp

/-- Local soundness of $\mathsf{N2Int}^*$ at any world `w` of any preorder `W : Type*`. -/
theorem kripkeForces_of_nd2IntStarDerives {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) {s : Sign} {Γ Δ : Set (Formula At)} {χ : Formula At}
    (h : ND2IntStarDerives s Γ Δ χ) {w : W}
    (hΓ : ∀ φ ∈ Γ, kripkeForces Vpos Vneg .pos w φ)
    (hΔ : ∀ ψ ∈ Δ, kripkeForces Vpos Vneg .neg w ψ) :
    kripkeForces Vpos Vneg s w χ := by
  induction h generalizing w with
  | assumePos hm => exact hΓ _ hm
  | assumeNeg hm => exact hΔ _ hm
  | @impIntroPos Γ Δ φ ψ _ ih =>
    intro u hwu huφ
    exact ih (fun θ hθ ↦ (Set.mem_insert_iff.mp hθ).elim (fun e ↦ e ▸ huφ)
      (fun hθ' ↦ kripkeForces_mono Vpos Vneg hwu (hΓ θ hθ')))
      (fun ξ hξ ↦ kripkeForces_mono Vpos Vneg hwu (hΔ ξ hξ))
  | impElimPos _ _ ih₁ ih₂ => exact ih₁ hΓ hΔ le_rfl (ih₂ hΓ hΔ)
  | orIntroPosL _ ih => exact Or.inl (ih hΓ hΔ)
  | orIntroPosR _ ih => exact Or.inr (ih hΓ hΔ)
  | orElimPos _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ hΓ hΔ with hφ | hψ
    · exact ih₂ (fun θ hθ ↦ (Set.mem_insert_iff.mp hθ).elim (fun e ↦ e ▸ hφ) (hΓ θ)) hΔ
    · exact ih₃ (fun θ hθ ↦ (Set.mem_insert_iff.mp hθ).elim (fun e ↦ e ▸ hψ) (hΓ θ)) hΔ
  | andIntroPos _ _ ih₁ ih₂ => exact ⟨ih₁ hΓ hΔ, ih₂ hΓ hΔ⟩
  | andElimPosL _ ih => exact (ih hΓ hΔ).1
  | andElimPosR _ ih => exact (ih hΓ hΔ).2
  | coimpIntroPos _ _ ih₁ ih₂ => exact ⟨ih₁ hΓ hΔ, ih₂ hΓ hΔ⟩
  | coimpElimPosL _ ih => exact (ih hΓ hΔ).1
  | coimpElimPosR _ ih => exact (ih hΓ hΔ).2
  | botElimPos _ ih => exact (ih hΓ hΔ).elim
  | topIntroPos => trivial
  | @coimpIntroNeg Γ Δ φ ψ _ ih =>
    intro u hwu huψ
    exact ih (fun θ hθ ↦ kripkeForces_mono Vpos Vneg hwu (hΓ θ hθ))
      (fun ξ hξ ↦ (Set.mem_insert_iff.mp hξ).elim (fun e ↦ e ▸ huψ)
        (fun hξ' ↦ kripkeForces_mono Vpos Vneg hwu (hΔ ξ hξ')))
  | coimpElimNeg _ _ ih₁ ih₂ => exact ih₁ hΓ hΔ le_rfl (ih₂ hΓ hΔ)
  | andIntroNegL _ ih => exact Or.inl (ih hΓ hΔ)
  | andIntroNegR _ ih => exact Or.inr (ih hΓ hΔ)
  | andElimNeg _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ hΓ hΔ with hφ | hψ
    · exact ih₂ hΓ (fun ξ hξ ↦ (Set.mem_insert_iff.mp hξ).elim (fun e ↦ e ▸ hφ) (hΔ ξ))
    · exact ih₃ hΓ (fun ξ hξ ↦ (Set.mem_insert_iff.mp hξ).elim (fun e ↦ e ▸ hψ) (hΔ ξ))
  | orIntroNeg _ _ ih₁ ih₂ => exact ⟨ih₁ hΓ hΔ, ih₂ hΓ hΔ⟩
  | orElimNegL _ ih => exact (ih hΓ hΔ).1
  | orElimNegR _ ih => exact (ih hΓ hΔ).2
  | impIntroNeg _ _ ih₁ ih₂ => exact ⟨ih₁ hΓ hΔ, ih₂ hΓ hΔ⟩
  | impElimNegL _ ih => exact (ih hΓ hΔ).1
  | impElimNegR _ ih => exact (ih hΓ hΔ).2
  | topElimNeg _ ih => exact (ih hΓ hΔ).elim
  | botIntroNeg => trivial

/-- Soundness of $\mathsf{N2Int}^*$ with respect to bilateral Kripke entailment. -/
theorem kripkeSoundness {At : Type u} {s : Sign} {Γ Δ : Set (Formula At)} {φ : Formula At}
    (h : ND2IntStarDerives s Γ Δ φ) : kripkeEntails s Γ Δ φ :=
  fun _ _ Vpos Vneg _ hΓ hΔ ↦ kripkeForces_of_nd2IntStarDerives Vpos Vneg h hΓ hΔ

/-- Soundness of $\mathsf{N2Int}$ with respect to bilateral Kripke entailment. -/
theorem nd2IntDerives_kripkeSoundness {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {φ : Formula At} (h : ND2IntDerives s Γ Δ φ) :
    kripkeEntails s Γ Δ φ := kripkeSoundness h.toStar

/-- Literal transcription of the bilateral Kripke clauses in `sn-article.tex` (Definition 8,
lines 1050 and 1062), where the `imp +` and `coimp -` clauses evaluate at `w` rather than `u`. -/
def kripkeForcesLiteral {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) : Sign → W → Formula At → Prop
  | .pos, w, .atom p => w ∈ Vpos p
  | .neg, w, .atom p => w ∈ Vneg p
  | .pos, _, .bot => False
  | .neg, _, .bot => True
  | .pos, _, .top => True
  | .neg, _, .top => False
  | .pos, w, .and φ ψ =>
      kripkeForcesLiteral Vpos Vneg .pos w φ ∧ kripkeForcesLiteral Vpos Vneg .pos w ψ
  | .neg, w, .and φ ψ =>
      kripkeForcesLiteral Vpos Vneg .neg w φ ∨ kripkeForcesLiteral Vpos Vneg .neg w ψ
  | .pos, w, .or φ ψ =>
      kripkeForcesLiteral Vpos Vneg .pos w φ ∨ kripkeForcesLiteral Vpos Vneg .pos w ψ
  | .neg, w, .or φ ψ =>
      kripkeForcesLiteral Vpos Vneg .neg w φ ∧ kripkeForcesLiteral Vpos Vneg .neg w ψ
  | .pos, w, .imp φ ψ =>
      ∀ ⦃u : W⦄, w ≤ u →
        (¬ kripkeForcesLiteral Vpos Vneg .pos w φ ∨ kripkeForcesLiteral Vpos Vneg .pos w ψ)
  | .neg, w, .imp φ ψ =>
      kripkeForcesLiteral Vpos Vneg .pos w φ ∧ kripkeForcesLiteral Vpos Vneg .neg w ψ
  | .pos, w, .coimp φ ψ =>
      kripkeForcesLiteral Vpos Vneg .pos w φ ∧ kripkeForcesLiteral Vpos Vneg .neg w ψ
  | .neg, w, .coimp φ ψ =>
      ∀ ⦃u : W⦄, w ≤ u →
        (¬ kripkeForcesLiteral Vpos Vneg .neg w ψ ∨ kripkeForcesLiteral Vpos Vneg .neg w φ)

/-- Positive atomic unfolding for `kripkeForcesLiteral`. -/
@[simp, grind =] lemma kripkeForcesLiteral_pos_atom {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) (w : W) (p : At) :
    kripkeForcesLiteral Vpos Vneg .pos w (.atom p) ↔ w ∈ Vpos p := Iff.rfl
/-- Positive disjunction unfolding for `kripkeForcesLiteral`. -/
@[simp, grind =] lemma kripkeForcesLiteral_pos_or {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) (w : W) (φ ψ : Formula At) :
    kripkeForcesLiteral Vpos Vneg .pos w (φ.or ψ) ↔
      kripkeForcesLiteral Vpos Vneg .pos w φ ∨ kripkeForcesLiteral Vpos Vneg .pos w ψ := Iff.rfl
/-- Positive implication unfolding for `kripkeForcesLiteral`. -/
@[simp, grind =] lemma kripkeForcesLiteral_pos_imp {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) (w : W) (φ ψ : Formula At) :
    kripkeForcesLiteral Vpos Vneg .pos w (φ.imp ψ) ↔
      ∀ ⦃u : W⦄, w ≤ u →
        (¬ kripkeForcesLiteral Vpos Vneg .pos w φ ∨ kripkeForcesLiteral Vpos Vneg .pos w ψ) :=
  Iff.rfl

/-- Under `kripkeForcesLiteral`, `(p → q) ∨ p` holds at every world of every preorder. -/
theorem kripkeForcesLiteral_imp_or_self {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) (w : W) (p q : At) :
    kripkeForcesLiteral Vpos Vneg .pos w (((Formula.atom p).imp (.atom q)).or (.atom p)) := by
  classical
  by_cases hp : w ∈ Vpos p
  · exact Or.inr hp
  · exact Or.inl fun _ _ ↦ Or.inl hp

/-- On `Fin 2`, persistent Kripke semantics refutes `(p → q) ∨ p` whenever `p ≠ q`. -/
theorem not_kripkeValidOn_fin_two_imp_or_self {At : Type u} {p q : At} (hpq : p ≠ q) :
    ¬ kripkeValidOn (Fin 2) .pos (((Formula.atom p).imp (.atom q)).or (.atom p)) := by
  intro hvalid
  let Vpos : At → UpperSet (Fin 2) := fun a ↦
    ⟨{w : Fin 2 | a = p ∧ (1 : Fin 2) ≤ w}, fun _ _ hwu ⟨hap, hw⟩ ↦ ⟨hap, hw.trans hwu⟩⟩
  let Vneg : At → UpperSet (Fin 2) := fun _ ↦ ⟨∅, fun _ _ _ h ↦ h⟩
  have h0 := hvalid Vpos Vneg 0
  simp only [kripkeForces_pos_or, kripkeForces_pos_imp, kripkeForces_pos_atom] at h0
  rcases h0 with himp | hp0
  · exact hpq (himp (Fin.zero_le (1 : Fin 2)) ⟨rfl, le_rfl⟩).1.symm
  · exact Nat.not_succ_le_zero 0 hp0.2

/-- Under persistent Kripke semantics, `(p → q) ∨ p` is not valid when `p ≠ q`. -/
theorem not_kripkeValid_imp_or_self {At : Type u} {p q : At} (hpq : p ≠ q) :
    ¬ kripkeValid .pos (((Formula.atom p).imp (.atom q)).or (.atom p)) := by
  intro hvalid
  let instPre : Preorder (ULift.{u} (Fin 2)) :=
    { le := fun x y ↦ x.down ≤ y.down, lt := fun x y ↦ x.down < y.down
      le_refl := fun _ ↦ le_rfl, le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
      lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge }
  let Vpos : At → UpperSet (ULift.{u} (Fin 2)) := fun a ↦
    ⟨{w | a = p ∧ (1 : Fin 2) ≤ w.down}, fun _ _ hwu ⟨hap, hw⟩ ↦ ⟨hap, hw.trans hwu⟩⟩
  let Vneg : At → UpperSet (ULift.{u} (Fin 2)) := fun _ ↦ ⟨∅, fun _ _ _ h ↦ h⟩
  have h0 := @hvalid (ULift.{u} (Fin 2)) instPre Vpos Vneg (ULift.up 0)
  simp only [kripkeForces_pos_or, kripkeForces_pos_imp, kripkeForces_pos_atom] at h0
  rcases h0 with himp | hp0
  · exact hpq (himp (Fin.zero_le (1 : Fin 2)) ⟨rfl, le_rfl⟩).1.symm
  · exact Nat.not_succ_le_zero 0 hp0.2

/-- `(p → q) ∨ p` is not derivable in $\mathsf{N2Int}^*$ when `p ≠ q`. -/
theorem not_nd2IntStarDerives_imp_or_self {At : Type u} {p q : At} (hpq : p ≠ q) :
    ¬ ND2IntStarDerives .pos ∅ ∅ (((Formula.atom p).imp (.atom q)).or (.atom p)) :=
  fun h ↦ not_kripkeValid_imp_or_self hpq
    (kripkeValid_iff_kripkeEntails_empty.mpr (kripkeSoundness h))

/-- `(p → q) ∨ p` is not derivable in $\mathsf{N2Int}$ when `p ≠ q`. -/
theorem not_nd2IntDerives_imp_or_self {At : Type u} {p q : At} (hpq : p ≠ q) :
    ¬ ND2IntDerives .pos ∅ ∅ (((Formula.atom p).imp (.atom q)).or (.atom p)) :=
  fun h ↦ not_nd2IntStarDerives_imp_or_self hpq h.toStar

/-- Under `kripkeForcesLiteral`, `(p ↤ q) ∧ q` is negatively forced at every world. -/
theorem kripkeForcesLiteral_and_coimp_self {At : Type u} {W : Type*} [Preorder W]
    (Vpos Vneg : At → UpperSet W) (w : W) (p q : At) :
    kripkeForcesLiteral Vpos Vneg .neg w (((Formula.atom p).coimp (.atom q)).and (.atom q)) := by
  classical
  by_cases hq : w ∈ Vneg q
  · exact Or.inr hq
  · exact Or.inl fun _ _ ↦ Or.inl hq

/-- On `Fin 2`, persistent Kripke semantics refutes negative validity of `(p ↤ q) ∧ q`. -/
theorem not_kripkeValidOn_fin_two_and_coimp_self {At : Type u} {p q : At} (hpq : p ≠ q) :
    ¬ kripkeValidOn (Fin 2) .neg (((Formula.atom p).coimp (.atom q)).and (.atom q)) := by
  intro hvalid
  refine not_kripkeValidOn_fin_two_imp_or_self hpq.symm fun Vpos Vneg w ↦ ?_
  exact (kripkeForces_dual Vneg Vpos .neg w
    (((Formula.atom p).coimp (.atom q)).and (.atom q))).mpr (hvalid Vneg Vpos w)

/-- Under persistent Kripke semantics, `(p ↤ q) ∧ q` is not negatively valid when `p ≠ q`. -/
theorem not_kripkeValid_and_coimp_self {At : Type u} {p q : At} (hpq : p ≠ q) :
    ¬ kripkeValid .neg (((Formula.atom p).coimp (.atom q)).and (.atom q)) := by
  intro hvalid
  refine not_kripkeValid_imp_or_self hpq.symm fun W _ Vpos Vneg w ↦ ?_
  exact (kripkeForces_dual Vneg Vpos .neg w
    (((Formula.atom p).coimp (.atom q)).and (.atom q))).mpr (@hvalid W _ Vneg Vpos w)

/-- `(p ↤ q) ∧ q` is not refutable in $\mathsf{N2Int}^*$ when `p ≠ q`. -/
theorem not_nd2IntStarDerives_and_coimp_self {At : Type u} {p q : At} (hpq : p ≠ q) :
    ¬ ND2IntStarDerives .neg ∅ ∅ (((Formula.atom p).coimp (.atom q)).and (.atom q)) :=
  fun h ↦ not_kripkeValid_and_coimp_self hpq
    (kripkeValid_iff_kripkeEntails_empty.mpr (kripkeSoundness h))

/-- `(p ↤ q) ∧ q` is not refutable in $\mathsf{N2Int}$ when `p ≠ q`. -/
theorem not_nd2IntDerives_and_coimp_self {At : Type u} {p q : At} (hpq : p ≠ q) :
    ¬ ND2IntDerives .neg ∅ ∅ (((Formula.atom p).coimp (.atom q)).and (.atom q)) :=
  fun h ↦ not_nd2IntStarDerives_and_coimp_self hpq h.toStar

end KripkeSemantics

end Papers.arxiv_2505_01593
