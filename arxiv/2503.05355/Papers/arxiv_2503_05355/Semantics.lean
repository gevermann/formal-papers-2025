module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexader V. Gheorghiu, Tao Gu, "On the
   Logical Content of Knowledge Bases", arXiv:2503.05355, https://arxiv.org/abs/2503.05355.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Papers.arxiv_2503_05355.AtomicSystem

/-!
# Logical Content and Base-Extension Semantics

This module formalizes Sections 3 and 4 (through Figure 1) of
*On the Logical Content of Knowledge Bases* (`arXiv:2503.05355`,
`main.tex`, lines 257–395, plus the conjunction collapse of
lines 440–443).

## Main definitions

- `Formula`: propositional language with all intrinsic ($\to, \land, \lor, \bot$) and extrinsic
  ($\multimap, \otimes, \oplus, 0$) connectives of Figure 1 (`main.tex:374-395`).
- `ofPropExtrinsic`, `ofPropHybridZero`, `ofPropHybridBot`, `ofPropIntrinsic`: canonical
  embeddings of `Cslib.Logic.PL.Proposition` into the extrinsic, hybrid, and intrinsic fragments.
- `ruleToForm` ($\llbracket - \rrbracket$) and `formToRule` / `formToRules`
  ($\llparenthesis - \rrparenthesis$): the injection from atomic rules and finite rule lists to
  formulae and its computable left-inverse (`main.tex:364-372`).
- `Supports` ($\Vdash_{\mathscr{B}}$), `Consequence` ($\Delta \Vdash_{\mathscr{B}} \phi$),
  `Valid`, and `ValidConsequence`: full Base-extension Semantics (Figure 1, `main.tex:374-395`).

## Main results

- `formToRule_ruleToForm`, `ruleToForm_injective`, and `formToRules_rulesToForm`: left-inverse
  and injectivity of $\llbracket - \rrbracket$ (`main.tex:364-372`).
- `supports_andE_iff_schema` and `supports_orE_iff_schema`: equivalence between the general
  intrinsic-to-extrinsic schema (`main.tex:272-276`) and the unpacked clauses for $\otimes$ and
  $\oplus$ (`main.tex:289-294`, `main.tex:307-312`).
- `lottery_elim`, `supports_orE_of_orI`, `exists_orE_not_orI_basis1`, and
  `exists_orE_not_orI_basis2`: $n$-ary extrinsic disjunction elimination (`main.tex:317-324`) and
  strict separation of $\lor$ and $\oplus$.
- `not_supports_impI_botI`, `supports_impI_botE_iff`, `intrinsic_disjunctive_syllogism`, and
  `extrinsic_disjunctive_syllogism`: properties of the four negations (`main.tex:340-358`).
- `supports_of_atomic_closure` and `supports_andE_iff_andI`: atomic closure and collapse of
  extrinsic conjunction $\otimes$ into intrinsic conjunction $\land$ across every basis
  (`main.tex:441-443`).
-/

public section

universe u

namespace Papers.arxiv_2503_05355

open Cslib.Logic.PL

/-- Combined formula language of Figure 1 (`main.tex:374-395`) containing both intrinsic
($\to, \land, \lor, \bot$) and extrinsic ($\multimap, \otimes, \oplus, 0$) connectives. -/
inductive Formula (Atom : Type u) : Type u where
  /-- Atomic proposition `P`. -/
  | atom (p : Atom)
  /-- Intrinsic implication `φ → ψ`. -/
  | impI (φ ψ : Formula Atom)
  /-- Extrinsic implication `φ ⊸ ψ`. -/
  | impE (φ ψ : Formula Atom)
  /-- Intrinsic conjunction `φ ∧ ψ`. -/
  | andI (φ ψ : Formula Atom)
  /-- Extrinsic conjunction `φ ⊗ ψ`. -/
  | andE (φ ψ : Formula Atom)
  /-- Intrinsic absurdity `⊥` (never supported). -/
  | botI
  /-- Extrinsic absurdity `0` (supports every atom). -/
  | botE
  /-- Intrinsic disjunction `φ ∨ ψ`. -/
  | orI (φ ψ : Formula Atom)
  /-- Extrinsic disjunction `φ ⊕ ψ`. -/
  | orE (φ ψ : Formula Atom)
  deriving DecidableEq

namespace Formula

variable {Atom : Type u}

/-- A formula belongs to the extrinsic fragment (`atom`, `⊸`, `⊗`, `⊕`, `0`). -/
inductive IsExtrinsic : Formula Atom → Prop where
  | atom (p : Atom) : IsExtrinsic (.atom p)
  | impE {φ ψ} : IsExtrinsic φ → IsExtrinsic ψ → IsExtrinsic (.impE φ ψ)
  | andE {φ ψ} : IsExtrinsic φ → IsExtrinsic ψ → IsExtrinsic (.andE φ ψ)
  | botE : IsExtrinsic .botE
  | orE {φ ψ} : IsExtrinsic φ → IsExtrinsic ψ → IsExtrinsic (.orE φ ψ)

/-- A formula belongs to the intrinsic fragment (`atom`, `→`, `∧`, `∨`, `⊥`). -/
inductive IsIntrinsic : Formula Atom → Prop where
  | atom (p : Atom) : IsIntrinsic (.atom p)
  | impI {φ ψ} : IsIntrinsic φ → IsIntrinsic ψ → IsIntrinsic (.impI φ ψ)
  | andI {φ ψ} : IsIntrinsic φ → IsIntrinsic ψ → IsIntrinsic (.andI φ ψ)
  | botI : IsIntrinsic .botI
  | orI {φ ψ} : IsIntrinsic φ → IsIntrinsic ψ → IsIntrinsic (.orI φ ψ)

/-- A formula belongs to the hybrid fragment with extrinsic absurdity (`atom`, `⊸`, `∧`, `∨`, `0`).
-/
inductive IsHybridZero : Formula Atom → Prop where
  | atom (p : Atom) : IsHybridZero (.atom p)
  | impE {φ ψ} : IsHybridZero φ → IsHybridZero ψ → IsHybridZero (.impE φ ψ)
  | andI {φ ψ} : IsHybridZero φ → IsHybridZero ψ → IsHybridZero (.andI φ ψ)
  | botE : IsHybridZero .botE
  | orI {φ ψ} : IsHybridZero φ → IsHybridZero ψ → IsHybridZero (.orI φ ψ)

/-- A formula belongs to the hybrid fragment with intrinsic absurdity (`atom`, `⊸`, `∧`, `∨`, `⊥`),
as literally listed at `main.tex:446`. -/
inductive IsHybridBot : Formula Atom → Prop where
  | atom (p : Atom) : IsHybridBot (.atom p)
  | impE {φ ψ} : IsHybridBot φ → IsHybridBot ψ → IsHybridBot (.impE φ ψ)
  | andI {φ ψ} : IsHybridBot φ → IsHybridBot ψ → IsHybridBot (.andI φ ψ)
  | botI : IsHybridBot .botI
  | orI {φ ψ} : IsHybridBot φ → IsHybridBot ψ → IsHybridBot (.orI φ ψ)

/-- Right-associated intrinsic conjunction of a non-empty list of formulae. -/
def conjINonempty (φ : Formula Atom) : List (Formula Atom) → Formula Atom
  | [] => φ
  | ψ :: rest => .andI φ (conjINonempty ψ rest)

@[simp]
theorem conjINonempty_nil (φ : Formula Atom) : conjINonempty φ [] = φ := by
  simp [conjINonempty]

@[simp]
theorem conjINonempty_cons (φ ψ : Formula Atom) (rest : List (Formula Atom)) :
    conjINonempty φ (ψ :: rest) = .andI φ (conjINonempty ψ rest) := by
  simp [conjINonempty]

/-- Right-associated extrinsic disjunction of a non-empty list of formulae (used for the
`n`-ticket lottery example of `main.tex:317-324`). -/
def disjENonempty (φ : Formula Atom) : List (Formula Atom) → Formula Atom
  | [] => φ
  | ψ :: rest => .orE φ (disjENonempty ψ rest)

@[simp]
theorem disjENonempty_nil (φ : Formula Atom) : disjENonempty φ [] = φ := by
  simp [disjENonempty]

@[simp]
theorem disjENonempty_cons (φ ψ : Formula Atom) (rest : List (Formula Atom)) :
    disjENonempty φ (ψ :: rest) = .orE φ (disjENonempty ψ rest) := by
  simp [disjENonempty]

end Formula

/-! ### Canonical Embeddings from `Cslib.Logic.PL.Proposition` -/

/-- Embed a `Cslib.Logic.PL.Proposition` into the extrinsic fragment (`⊸`, `⊗`, `⊕`, `0`). -/
def ofPropExtrinsic {Atom : Type u} : Proposition Atom → Formula Atom
  | .atom p => .atom p
  | .falsum => .botE
  | .and φ ψ => .andE (ofPropExtrinsic φ) (ofPropExtrinsic ψ)
  | .or φ ψ => .orE (ofPropExtrinsic φ) (ofPropExtrinsic ψ)
  | .imp φ ψ => .impE (ofPropExtrinsic φ) (ofPropExtrinsic ψ)

@[simp]
theorem ofPropExtrinsic_atom {Atom : Type u} (p : Atom) :
    ofPropExtrinsic (Proposition.atom p) = Formula.atom p := by
  simp [ofPropExtrinsic]

@[simp]
theorem ofPropExtrinsic_falsum {Atom : Type u} :
    ofPropExtrinsic (Proposition.falsum (Atom := Atom)) = Formula.botE := by
  simp [ofPropExtrinsic]

@[simp]
theorem ofPropExtrinsic_and {Atom : Type u} (φ ψ : Proposition Atom) :
    ofPropExtrinsic (Proposition.and φ ψ) = Formula.andE (ofPropExtrinsic φ) (ofPropExtrinsic ψ) :=
  by simp [ofPropExtrinsic]

@[simp]
theorem ofPropExtrinsic_or {Atom : Type u} (φ ψ : Proposition Atom) :
    ofPropExtrinsic (Proposition.or φ ψ) = Formula.orE (ofPropExtrinsic φ) (ofPropExtrinsic ψ) := by
  simp [ofPropExtrinsic]

@[simp]
theorem ofPropExtrinsic_imp {Atom : Type u} (φ ψ : Proposition Atom) :
    ofPropExtrinsic (Proposition.imp φ ψ) = Formula.impE (ofPropExtrinsic φ) (ofPropExtrinsic ψ) :=
  by simp [ofPropExtrinsic]

/-- Every formula in the range of `ofPropExtrinsic` is extrinsic. -/
theorem isExtrinsic_ofPropExtrinsic {Atom : Type u} (φ : Proposition Atom) :
    (ofPropExtrinsic φ).IsExtrinsic := by
  induction φ with
  | atom p => exact .atom p
  | falsum => exact .botE
  | and _ _ ih1 ih2 => exact .andE ih1 ih2
  | or _ _ ih1 ih2 => exact .orE ih1 ih2
  | imp _ _ ih1 ih2 => exact .impE ih1 ih2

/-- Embed a `Cslib.Logic.PL.Proposition` into the hybrid fragment (`⊸`, `∧`, `∨`, `0`). -/
def ofPropHybridZero {Atom : Type u} : Proposition Atom → Formula Atom
  | .atom p => .atom p
  | .falsum => .botE
  | .and φ ψ => .andI (ofPropHybridZero φ) (ofPropHybridZero ψ)
  | .or φ ψ => .orI (ofPropHybridZero φ) (ofPropHybridZero ψ)
  | .imp φ ψ => .impE (ofPropHybridZero φ) (ofPropHybridZero ψ)

@[simp]
theorem ofPropHybridZero_atom {Atom : Type u} (p : Atom) :
    ofPropHybridZero (Proposition.atom p) = Formula.atom p := by
  simp [ofPropHybridZero]

@[simp]
theorem ofPropHybridZero_falsum {Atom : Type u} :
    ofPropHybridZero (Proposition.falsum (Atom := Atom)) = Formula.botE := by
  simp [ofPropHybridZero]

@[simp]
theorem ofPropHybridZero_and {Atom : Type u} (φ ψ : Proposition Atom) :
    ofPropHybridZero (Proposition.and φ ψ) =
      Formula.andI (ofPropHybridZero φ) (ofPropHybridZero ψ) := by
  simp [ofPropHybridZero]

@[simp]
theorem ofPropHybridZero_or {Atom : Type u} (φ ψ : Proposition Atom) :
    ofPropHybridZero (Proposition.or φ ψ) =
      Formula.orI (ofPropHybridZero φ) (ofPropHybridZero ψ) := by
  simp [ofPropHybridZero]

@[simp]
theorem ofPropHybridZero_imp {Atom : Type u} (φ ψ : Proposition Atom) :
    ofPropHybridZero (Proposition.imp φ ψ) =
      Formula.impE (ofPropHybridZero φ) (ofPropHybridZero ψ) := by
  simp [ofPropHybridZero]

/-- Every formula in the range of `ofPropHybridZero` belongs to `IsHybridZero`. -/
theorem isHybridZero_ofPropHybridZero {Atom : Type u} (φ : Proposition Atom) :
    (ofPropHybridZero φ).IsHybridZero := by
  induction φ with
  | atom p => exact .atom p
  | falsum => exact .botE
  | and _ _ ih1 ih2 => exact .andI ih1 ih2
  | or _ _ ih1 ih2 => exact .orI ih1 ih2
  | imp _ _ ih1 ih2 => exact .impE ih1 ih2

/-- Embed a `Cslib.Logic.PL.Proposition` into the literal hybrid fragment (`⊸`, `∧`, `∨`, `⊥`) of
`main.tex:446`. -/
def ofPropHybridBot {Atom : Type u} : Proposition Atom → Formula Atom
  | .atom p => .atom p
  | .falsum => .botI
  | .and φ ψ => .andI (ofPropHybridBot φ) (ofPropHybridBot ψ)
  | .or φ ψ => .orI (ofPropHybridBot φ) (ofPropHybridBot ψ)
  | .imp φ ψ => .impE (ofPropHybridBot φ) (ofPropHybridBot ψ)

@[simp]
theorem ofPropHybridBot_atom {Atom : Type u} (p : Atom) :
    ofPropHybridBot (Proposition.atom p) = Formula.atom p := by
  simp [ofPropHybridBot]

@[simp]
theorem ofPropHybridBot_falsum {Atom : Type u} :
    ofPropHybridBot (Proposition.falsum (Atom := Atom)) = Formula.botI := by
  simp [ofPropHybridBot]

@[simp]
theorem ofPropHybridBot_and {Atom : Type u} (φ ψ : Proposition Atom) :
    ofPropHybridBot (Proposition.and φ ψ) =
      Formula.andI (ofPropHybridBot φ) (ofPropHybridBot ψ) := by
  simp [ofPropHybridBot]

@[simp]
theorem ofPropHybridBot_or {Atom : Type u} (φ ψ : Proposition Atom) :
    ofPropHybridBot (Proposition.or φ ψ) =
      Formula.orI (ofPropHybridBot φ) (ofPropHybridBot ψ) := by
  simp [ofPropHybridBot]

@[simp]
theorem ofPropHybridBot_imp {Atom : Type u} (φ ψ : Proposition Atom) :
    ofPropHybridBot (Proposition.imp φ ψ) =
      Formula.impE (ofPropHybridBot φ) (ofPropHybridBot ψ) := by
  simp [ofPropHybridBot]

/-- Every formula in the range of `ofPropHybridBot` belongs to `IsHybridBot`. -/
theorem isHybridBot_ofPropHybridBot {Atom : Type u} (φ : Proposition Atom) :
    (ofPropHybridBot φ).IsHybridBot := by
  induction φ with
  | atom p => exact .atom p
  | falsum => exact .botI
  | and _ _ ih1 ih2 => exact .andI ih1 ih2
  | or _ _ ih1 ih2 => exact .orI ih1 ih2
  | imp _ _ ih1 ih2 => exact .impE ih1 ih2

/-- Embed a `Cslib.Logic.PL.Proposition` into the intrinsic fragment (`→`, `∧`, `∨`, `⊥`). -/
def ofPropIntrinsic {Atom : Type u} : Proposition Atom → Formula Atom
  | .atom p => .atom p
  | .falsum => .botI
  | .and φ ψ => .andI (ofPropIntrinsic φ) (ofPropIntrinsic ψ)
  | .or φ ψ => .orI (ofPropIntrinsic φ) (ofPropIntrinsic ψ)
  | .imp φ ψ => .impI (ofPropIntrinsic φ) (ofPropIntrinsic ψ)

/-! ### Translation $\llbracket - \rrbracket$ and Left-Inverse $\llparenthesis - \rrparenthesis$
(`main.tex:364-372`) -/

section RuleFormulaTranslation

variable {Atom : Type u}

private def conjIList (default : Formula Atom) : List (Formula Atom) → Formula Atom
  | [] => default
  | φ :: rest => Formula.conjINonempty φ rest

private theorem conjIList_cons (d φ : Formula Atom) (rest : List (Formula Atom)) :
    conjIList d (φ :: rest) = Formula.conjINonempty φ rest := rfl

private def ruleToFormAux (r : AtomicRule Atom) : Formula Atom :=
  match hr : r with
  | .mk [] c => .atom c
  | .mk (pr :: prs) c =>
    let premF (q : {q // q ∈ (pr :: prs)}) : Formula Atom :=
      match hq : q.1 with
      | ([], p) => .atom p
      | (s :: ss, p) =>
        let rsF : List (Formula Atom) := (s :: ss).attach.map fun (t : {t // t ∈ (s :: ss)}) ↦
          have : t.1.level < (AtomicRule.mk (pr :: prs) c).level := by
            have hlt := AtomicRule.level_lt_of_mem_premise (r := AtomicRule.mk (pr :: prs) c)
              (p := q.1) (by simp only [AtomicRule.premises_mk]; exact q.2)
              (by rw [hq]; exact t.2)
            omega
          ruleToFormAux t.1
        .impI (conjIList (.atom p) rsF) (.atom p)
    .impI (conjIList (.atom c) ((pr :: prs).attach.map premF)) (.atom c)
termination_by r.level

/-- The injection $\llbracket - \rrbracket$ mapping an atomic rule to an intrinsic formula
(`main.tex:364-371`). -/
def ruleToForm (r : AtomicRule Atom) : Formula Atom := ruleToFormAux r

/-- Translation of a single premise `(Σ, P)` of an atomic rule to an intrinsic formula:
`P` when `Σ = []` and `⟦Σ⟧ → P` otherwise (`main.tex:368-369`). -/
def premiseToForm : List (AtomicRule Atom) × Atom → Formula Atom
  | ([], p) => .atom p
  | (s :: ss, p) => .impI (Formula.conjINonempty (ruleToForm s) (ss.map ruleToForm)) (.atom p)

@[simp]
theorem premiseToForm_nil (p : Atom) : premiseToForm ([], p) = .atom p := by
  simp [premiseToForm]

@[simp]
theorem premiseToForm_cons (s : AtomicRule Atom) (ss : List (AtomicRule Atom)) (p : Atom) :
    premiseToForm (s :: ss, p) =
      .impI (Formula.conjINonempty (ruleToForm s) (ss.map ruleToForm)) (.atom p) := by
  simp [premiseToForm]

/-- The injection $\llbracket - \rrbracket$ mapping a non-empty list of atomic rules to the
intrinsic conjunction of their rule formulae (`main.tex:364-372`). -/
def rulesToForm : List (AtomicRule Atom) → Option (Formula Atom)
  | [] => none
  | r :: rs => some (Formula.conjINonempty (ruleToForm r) (rs.map ruleToForm))

@[simp]
theorem rulesToForm_nil : rulesToForm ([] : List (AtomicRule Atom)) = none := by
  simp [rulesToForm]

@[simp]
theorem rulesToForm_cons (r : AtomicRule Atom) (rs : List (AtomicRule Atom)) :
    rulesToForm (r :: rs) = some (Formula.conjINonempty (ruleToForm r) (rs.map ruleToForm)) := by
  simp [rulesToForm]

/-- Equation for `ruleToForm` on a rule with no premises (`main.tex:367`). -/
theorem ruleToForm_mk_nil (c : Atom) : ruleToForm (.mk [] c) = .atom c := by
  unfold ruleToForm
  rw [ruleToFormAux.eq_def]

@[simp]
theorem ruleToForm_zeroth (c : Atom) :
    ruleToForm (AtomicRule.zeroth c) = .atom c := by
  rw [AtomicRule.zeroth_eq_mk, ruleToForm_mk_nil]

/-- Equation for `ruleToForm` on a rule with non-empty premise list (`main.tex:369`). -/
theorem ruleToForm_mk_cons (pr : List (AtomicRule Atom) × Atom)
    (prs : List (List (AtomicRule Atom) × Atom)) (c : Atom) :
    ruleToForm (.mk (pr :: prs) c) =
      .impI (Formula.conjINonempty (premiseToForm pr) (prs.map premiseToForm)) (.atom c) := by
  unfold ruleToForm
  rw [ruleToFormAux.eq_def]
  dsimp only
  have hmap :
      ((pr :: prs).attach.map fun q ↦
        match hq : q.1 with
        | ([], p) => Formula.atom p
        | (s :: ss, p) =>
          Formula.impI
            (conjIList (Formula.atom p)
              ((s :: ss).attach.map fun t ↦ ruleToFormAux t.1))
            (Formula.atom p)) = (pr :: prs).map premiseToForm := by
    have hpt : ∀ (q : {q // q ∈ (pr :: prs)}),
        (match hq : q.1 with
          | ([], p) => Formula.atom p
          | (s :: ss, p) =>
            Formula.impI
              (conjIList (Formula.atom p)
                ((s :: ss).attach.map fun t ↦ ruleToFormAux t.1))
              (Formula.atom p)) = premiseToForm q.1 := by
      rintro ⟨⟨ds, p⟩, hq⟩
      cases ds with
      | nil => rfl
      | cons s ss =>
        simp only [premiseToForm, ruleToForm]
        have hlist :
            (s :: ss).attach.map (fun t ↦ ruleToFormAux t.1) =
              ruleToFormAux s :: ss.map ruleToFormAux := by
          rw [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_cons]
        rw [hlist, conjIList_cons]
        rfl
    calc
      _ = (pr :: prs).attach.map (fun q ↦ premiseToForm q.1) := by
        apply List.map_congr_left
        intro q _
        exact hpt q
      _ = (pr :: prs).map premiseToForm := by
        rw [List.map_attach_eq_pmap, List.pmap_eq_map]
  rw [hmap, List.map_cons, conjIList_cons]

/-- Formula equation for a first-level rule (`main.tex:368`):
$\llbracket (P_1, \dots, P_n / C) \rrbracket = (P_1 \land \dots \land P_n) \to C$. -/
theorem ruleToForm_first_cons (p : Atom) (ps : List Atom) (c : Atom) :
    ruleToForm (AtomicRule.first (p :: ps) c) =
      .impI (Formula.conjINonempty (.atom p) (ps.map Formula.atom)) (.atom c) := by
  rw [AtomicRule.first_eq_mk, List.map_cons, ruleToForm_mk_cons]
  simp only [premiseToForm, List.map_map]
  rfl

private def isNotAndI : Formula Atom → Prop
  | .andI _ _ => False
  | _ => True

private theorem ruleToForm_isNotAndI (r : AtomicRule Atom) : isNotAndI (ruleToForm r) := by
  rcases r with ⟨ps, c⟩
  cases ps with
  | nil => rw [ruleToForm_mk_nil]; trivial
  | cons pr prs => rw [ruleToForm_mk_cons]; trivial

private theorem premiseToForm_isNotAndI (pr : List (AtomicRule Atom) × Atom) :
    isNotAndI (premiseToForm pr) := by
  rcases pr with ⟨ds, p⟩
  cases ds <;> simp [premiseToForm, isNotAndI]

mutual
  private def formToRuleRec : Formula Atom → Option (AtomicRule Atom)
    | .atom c => some (.mk [] c)
    | .impI lhs (.atom c) => (formToPremisesRec lhs).map (AtomicRule.mk · c)
    | _ => none
  termination_by φ => (sizeOf φ, 0)

  private def formToPremisesRec : Formula Atom → Option (List (List (AtomicRule Atom) × Atom))
    | .andI φ ψ =>
      match formToPremiseRec φ, formToPremisesRec ψ with
      | some p, some ps => some (p :: ps)
      | _, _ => none
    | φ => (formToPremiseRec φ).map ([·])
  termination_by φ => (sizeOf φ, 1)

  private def formToPremiseRec : Formula Atom → Option (List (AtomicRule Atom) × Atom)
    | .atom p => some ([], p)
    | .impI lhs (.atom p) => (formToRulesRec lhs).map (·, p)
    | _ => none
  termination_by φ => (sizeOf φ, 0)

  private def formToRulesRec : Formula Atom → Option (List (AtomicRule Atom))
    | .andI φ ψ =>
      match formToRuleRec φ, formToRulesRec ψ with
      | some r, some rs => some (r :: rs)
      | _, _ => none
    | φ => (formToRuleRec φ).map ([·])
  termination_by φ => (sizeOf φ, 1)
end

/-- Left-inverse $\llparenthesis - \rrparenthesis$ decoding a single rule formula back to its
unique atomic rule (`main.tex:364-372`). -/
def formToRule (φ : Formula Atom) : Option (AtomicRule Atom) := formToRuleRec φ

/-- Left-inverse $\llparenthesis - \rrparenthesis$ decoding a finite conjunction of rule formulae
back to its list of atomic rules (`main.tex:364-372`). -/
def formToRules (φ : Formula Atom) : Option (List (AtomicRule Atom)) := formToRulesRec φ

@[simp]
theorem formToRule_atom (c : Atom) : formToRule (.atom c) = some (.mk [] c) := by
  simp [formToRule, formToRuleRec]

@[simp]
theorem formToRules_atom (c : Atom) : formToRules (.atom c) = some [AtomicRule.zeroth c] := by
  simp [formToRules, formToRulesRec, formToRuleRec, AtomicRule.zeroth_eq_mk]

private theorem formToRulesRec_conjINonempty_of_eq
    (r : AtomicRule Atom) (rs : List (AtomicRule Atom))
    (hr : formToRuleRec (ruleToForm r) = some r)
    (hrs : ∀ s ∈ rs, formToRuleRec (ruleToForm s) = some s) :
    formToRulesRec (Formula.conjINonempty (ruleToForm r) (rs.map ruleToForm)) = some (r :: rs) := by
  induction rs generalizing r with
  | nil =>
    simp only [List.map_nil, Formula.conjINonempty_nil]
    have hnot := ruleToForm_isNotAndI r
    cases h : ruleToForm r with
    | andI => simp [h, isNotAndI] at hnot
    | _ => simp only [formToRulesRec]; rw [← h, hr]; rfl
  | cons r' rs ih =>
    simp only [List.map_cons, Formula.conjINonempty_cons, formToRulesRec]
    rw [hr, ih r' (hrs r' (List.mem_cons_self ..))
      (fun s hs ↦ hrs s (List.mem_cons_of_mem _ hs))]

private theorem formToPremisesRec_conjINonempty_of_eq
    (pr : List (AtomicRule Atom) × Atom) (prs : List (List (AtomicRule Atom) × Atom))
    (hpr : formToPremiseRec (premiseToForm pr) = some pr)
    (hprs : ∀ q ∈ prs, formToPremiseRec (premiseToForm q) = some q) :
    formToPremisesRec (Formula.conjINonempty (premiseToForm pr) (prs.map premiseToForm)) =
      some (pr :: prs) := by
  induction prs generalizing pr with
  | nil =>
    simp only [List.map_nil, Formula.conjINonempty_nil]
    have hnot := premiseToForm_isNotAndI pr
    cases h : premiseToForm pr with
    | andI => simp [h, isNotAndI] at hnot
    | _ => simp only [formToPremisesRec]; rw [← h, hpr]; rfl
  | cons pr' prs ih =>
    simp only [List.map_cons, Formula.conjINonempty_cons, formToPremisesRec]
    rw [hpr, ih pr' (hprs pr' (List.mem_cons_self ..))
      (fun q hq ↦ hprs q (List.mem_cons_of_mem _ hq))]

/-- Left-inverse theorem: $\llparenthesis \llbracket r \rrbracket \rrparenthesis = r$ for every
atomic rule `r` (`main.tex:364-372`). -/
theorem formToRule_ruleToForm (r : AtomicRule Atom) :
    formToRule (ruleToForm r) = some r := by
  induction r using AtomicRule.recOnSubrule with
  | step ps c ih =>
    cases ps with
    | nil =>
      rw [ruleToForm_mk_nil, formToRule_atom]
    | cons pr prs =>
      rw [ruleToForm_mk_cons]
      change formToRuleRec
          (.impI (Formula.conjINonempty (premiseToForm pr) (prs.map premiseToForm)) (.atom c)) =
        some (.mk (pr :: prs) c)
      have hprem : ∀ q ∈ pr :: prs, formToPremiseRec (premiseToForm q) = some q := by
        intro q hq
        rcases q with ⟨ds, p⟩
        cases ds with
        | nil => simp [premiseToForm, formToPremiseRec]
        | cons s ss =>
          simp only [premiseToForm, formToPremiseRec]
          rw [formToRulesRec_conjINonempty_of_eq s ss
            (ih (s :: ss, p) hq s (List.mem_cons_self ..))
            (fun t ht ↦ ih (s :: ss, p) hq t (List.mem_cons_of_mem _ ht))]
          rfl
      simp only [formToRuleRec]
      rw [formToPremisesRec_conjINonempty_of_eq pr prs
        (hprem pr (List.mem_cons_self ..))
        (fun q hq ↦ hprem q (List.mem_cons_of_mem _ hq))]
      rfl

/-- $\llbracket - \rrbracket$ is injective on atomic rules (`main.tex:364`). -/
theorem ruleToForm_injective : Function.Injective (ruleToForm (Atom := Atom)) := by
  intro r₁ r₂ h
  have := congrArg formToRule h
  simpa [formToRule_ruleToForm] using this

/-- Left-inverse theorem on non-empty finite lists of atomic rules (`main.tex:364-372`). -/
theorem formToRules_rulesToForm {rs : List (AtomicRule Atom)} (hne : rs ≠ []) :
    (rulesToForm rs).bind formToRules = some rs := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons r rs =>
    simp only [rulesToForm, Option.bind_some, formToRules]
    exact formToRulesRec_conjINonempty_of_eq r rs (formToRule_ruleToForm r)
      (fun s _ ↦ formToRule_ruleToForm s)

end RuleFormulaTranslation

/-! ### Base-Extension Semantics (Figure 1, `main.tex:374-395`) -/

/-- Support judgment $\Vdash_{\mathscr{B}} \phi$ relative to a basis $\mathfrak{B}$
(Figure 1, `main.tex:374-395`). -/
def Supports {Atom : Type u} (𝔖 : Basis Atom) : AtomicSystem Atom → Formula Atom → Prop
  | B, .atom p => Derives B ∅ p
  | B, .impI φ ψ =>
      ∃ rs : List (AtomicRule Atom),
        formToRules φ = some rs ∧
        B ∪ {r | r ∈ rs} ∈ 𝔖 ∧
        Supports 𝔖 (B ∪ {r | r ∈ rs}) ψ
  | B, .impE φ ψ =>
      ∀ C, BaseExtends 𝔖 B C → Supports 𝔖 C φ → Supports 𝔖 C ψ
  | B, .andI φ ψ => Supports 𝔖 B φ ∧ Supports 𝔖 B ψ
  | B, .andE φ ψ =>
      ∀ C, BaseExtends 𝔖 B C → ∀ p : Atom,
        (∀ D, BaseExtends 𝔖 C D → Supports 𝔖 D φ → Supports 𝔖 D ψ → Derives D ∅ p) →
        Derives C ∅ p
  | _, .botI => False
  | B, .botE => ∀ p : Atom, Derives B ∅ p
  | B, .orI φ ψ => Supports 𝔖 B φ ∨ Supports 𝔖 B ψ
  | B, .orE φ ψ =>
      ∀ C, BaseExtends 𝔖 B C → ∀ p : Atom,
        (∀ D, BaseExtends 𝔖 C D → Supports 𝔖 D φ → Derives D ∅ p) →
        (∀ D, BaseExtends 𝔖 C D → Supports 𝔖 D ψ → Derives D ∅ p) →
        Derives C ∅ p

/-- Extrinsic consequence $\Delta \Vdash_{\mathscr{B}} \phi$ relative to a basis $\mathfrak{B}$
(clause `(Inf)` of Figure 1, `main.tex:267,389`). -/
def Consequence {Atom : Type u} (𝔖 : Basis Atom) (B : AtomicSystem Atom)
    (Δ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ C, BaseExtends 𝔖 B C → (∀ ψ ∈ Δ, Supports 𝔖 C ψ) → Supports 𝔖 C φ

/-- Global validity $\Vdash_{\mathfrak{B}} \phi$ across all bases in $\mathfrak{B}$. -/
def Valid {Atom : Type u} (𝔖 : Basis Atom) (φ : Formula Atom) : Prop :=
  ∀ B ∈ 𝔖, Supports 𝔖 B φ

/-- Global consequence $\Delta \Vdash_{\mathfrak{B}} \phi$ across all bases in $\mathfrak{B}$. -/
def ValidConsequence {Atom : Type u} (𝔖 : Basis Atom) (Δ : Set (Formula Atom))
    (φ : Formula Atom) : Prop :=
  ∀ B ∈ 𝔖, Consequence 𝔖 B Δ φ

section SemanticsAPI

variable {Atom : Type u} {𝔖 : Basis Atom} {B : AtomicSystem Atom}

/-- Clause `(At)` of Figure 1 (`main.tex:379`). -/
theorem supports_atom_iff (p : Atom) :
    Supports 𝔖 B (.atom p) ↔ Derives B ∅ p := by
  simp [Supports]

/-- Clause `(→)` of Figure 1 (`main.tex:380`) when `φ` decodes to `rs` with `B ∪ rs ∈ 𝔖`. -/
theorem supports_impI_iff {φ ψ : Formula Atom} {rs : List (AtomicRule Atom)}
    (hφ : formToRules φ = some rs) (hmem : B ∪ {r | r ∈ rs} ∈ 𝔖) :
    Supports 𝔖 B (.impI φ ψ) ↔ Supports 𝔖 (B ∪ {r | r ∈ rs}) ψ := by
  simp [Supports, hφ, hmem]

/-- Clause `(⊸)` of Figure 1 (`main.tex:381`). -/
theorem supports_impE_iff (φ ψ : Formula Atom) :
    Supports 𝔖 B (.impE φ ψ) ↔ Consequence 𝔖 B {φ} ψ := by
  simp [Supports, Consequence]

/-- Clause `(∧)` of Figure 1 (`main.tex:382`). -/
theorem supports_andI_iff (φ ψ : Formula Atom) :
    Supports 𝔖 B (.andI φ ψ) ↔ Supports 𝔖 B φ ∧ Supports 𝔖 B ψ := by
  simp [Supports]

/-- Clause `(⊗)` of Figure 1 (`main.tex:383`). -/
theorem supports_andE_iff (φ ψ : Formula Atom) :
    Supports 𝔖 B (.andE φ ψ) ↔
      ∀ C, BaseExtends 𝔖 B C → ∀ p : Atom,
        Consequence 𝔖 C {φ, ψ} (.atom p) → Supports 𝔖 C (.atom p) := by
  simp only [Supports, Consequence, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  exact ⟨fun h C hBC p hC ↦ h C hBC p fun D hCD h1 h2 ↦ hC D hCD ⟨h1, h2⟩,
    fun h C hBC p hC ↦ h C hBC p fun D hCD ⟨h1, h2⟩ ↦ hC D hCD h1 h2⟩

/-- Clause `(⊥)` of Figure 1 (`main.tex:384`). -/
@[simp]
theorem not_supports_botI : ¬ Supports 𝔖 B .botI := by
  simp [Supports]

/-- Clause `(0)` of Figure 1 (`main.tex:385`). -/
theorem supports_botE_iff :
    Supports 𝔖 B .botE ↔ ∀ p : Atom, Supports 𝔖 B (.atom p) := by
  simp [Supports]

/-- Clause `(∨)` of Figure 1 (`main.tex:386`). -/
theorem supports_orI_iff (φ ψ : Formula Atom) :
    Supports 𝔖 B (.orI φ ψ) ↔ Supports 𝔖 B φ ∨ Supports 𝔖 B ψ := by
  simp [Supports]

/-- Clause `(⊕)` of Figure 1 (`main.tex:387`). -/
theorem supports_orE_iff (φ ψ : Formula Atom) :
    Supports 𝔖 B (.orE φ ψ) ↔
      ∀ C, BaseExtends 𝔖 B C → ∀ p : Atom,
        Consequence 𝔖 C {φ} (.atom p) →
        Consequence 𝔖 C {ψ} (.atom p) →
        Supports 𝔖 C (.atom p) := by
  simp [Supports, Consequence]

/-- Clause `(Inf)` of Figure 1 (`main.tex:389`). -/
theorem consequence_iff (Δ : Set (Formula Atom)) (φ : Formula Atom) :
    Consequence 𝔖 B Δ φ ↔
      ∀ C, BaseExtends 𝔖 B C → (∀ ψ ∈ Δ, Supports 𝔖 C ψ) → Supports 𝔖 C φ := Iff.rfl

/-- Singleton-antecedent form of extrinsic consequence `φ ⊩_B ψ`. -/
theorem consequence_singleton_iff (φ ψ : Formula Atom) :
    Consequence 𝔖 B {φ} ψ ↔
      ∀ C, BaseExtends 𝔖 B C → Supports 𝔖 C φ → Supports 𝔖 C ψ := by
  simp [Consequence]

/-- Characterization of global validity `Valid 𝔖 φ`. -/
theorem valid_iff (φ : Formula Atom) :
    Valid 𝔖 φ ↔ ∀ B ∈ 𝔖, Supports 𝔖 B φ := Iff.rfl

/-- Characterization of global consequence `ValidConsequence 𝔖 Δ φ`. -/
theorem validConsequence_iff (Δ : Set (Formula Atom)) (φ : Formula Atom) :
    ValidConsequence 𝔖 Δ φ ↔ ∀ B ∈ 𝔖, Consequence 𝔖 B Δ φ := Iff.rfl

/-- Global validity agrees with empty-antecedent global consequence. -/
theorem valid_iff_validConsequence_empty (φ : Formula Atom) :
    Valid 𝔖 φ ↔ ValidConsequence 𝔖 ∅ φ := by
  rw [valid_iff, validConsequence_iff]
  constructor
  · intro h B _ C hBC _
    exact h C hBC.right_mem
  · intro h B hB
    exact h B hB B (BaseExtends.refl hB) (by simp)

/-- Unpacking equivalence for extrinsic conjunction (`main.tex:289-294`):
`φ ⊗ ψ` defined via the general schema (`φ ∧ ψ ⊩_C P → ⊩_C P`) agrees with Figure 1's clause
(`{φ, ψ} ⊩_C P → ⊩_C P`). -/
theorem supports_andE_iff_schema (φ ψ : Formula Atom) :
    Supports 𝔖 B (.andE φ ψ) ↔
      ∀ C, BaseExtends 𝔖 B C → ∀ p : Atom,
        Consequence 𝔖 C {.andI φ ψ} (.atom p) → Supports 𝔖 C (.atom p) := by
  rw [supports_andE_iff]
  simp only [Consequence, supports_andI_iff, Set.mem_singleton_iff, forall_eq,
    Set.mem_insert_iff, forall_eq_or_imp]

/-- Unpacking equivalence for extrinsic disjunction (`main.tex:307-312`):
`φ ⊕ ψ` defined via the general schema (`φ ∨ ψ ⊩_C P → ⊩_C P`) agrees with Figure 1's clause
(`(φ ⊩_C P ∧ ψ ⊩_C P) → ⊩_C P`). -/
theorem supports_orE_iff_schema (φ ψ : Formula Atom) :
    Supports 𝔖 B (.orE φ ψ) ↔
      ∀ C, BaseExtends 𝔖 B C → ∀ p : Atom,
        Consequence 𝔖 C {.orI φ ψ} (.atom p) → Supports 𝔖 C (.atom p) := by
  rw [supports_orE_iff]
  simp only [Consequence, supports_orI_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h C hBC p hdisj
    exact h C hBC p
      (fun D hCD hφ ↦ hdisj D hCD (Or.inl hφ))
      (fun D hCD hψ ↦ hdisj D hCD (Or.inr hψ))
  · intro h C hBC p hφ hψ
    refine h C hBC p fun D hCD hdisj ↦ ?_
    exact hdisj.elim (hφ D hCD) (hψ D hCD)

/-! ### Section 3: Lottery Elimination, Persistence, Separation, and Four Negations -/

/-- General `n`-ary lottery elimination (`main.tex:317-324`): from knowledge of an extrinsic
disjunction `T₁ ⊕ ⋯ ⊕ Tₙ` and `Tᵢ ⊩_B P` for every ticket `i`, the base `B` supports `P`. -/
theorem lottery_elim (hB : B ∈ 𝔖) (t : Formula Atom) (ts : List (Formula Atom)) (p : Atom)
    (hor : Supports 𝔖 B (Formula.disjENonempty t ts))
    (hent : ∀ u ∈ t :: ts, Consequence 𝔖 B {u} (.atom p)) :
    Supports 𝔖 B (.atom p) := by
  induction ts generalizing B t with
  | nil =>
    simp only [Formula.disjENonempty_nil] at hor
    exact hent t (List.mem_cons_self ..) B (BaseExtends.refl hB) (by simpa using hor)
  | cons t' ts ih =>
    simp only [Formula.disjENonempty_cons] at hor
    rw [supports_orE_iff] at hor
    refine hor B (BaseExtends.refl hB) p (hent t (List.mem_cons_self ..)) ?_
    intro C hBC hrest
    exact ih hBC.right_mem t' (hrest _ (Set.mem_singleton _)) fun u hu D hCD huD ↦
      hent u (List.mem_cons_of_mem t hu) D (hBC.trans hCD) huD

/-- Predicate asserting that a formula contains no intrinsic implication `→`. -/
inductive NoImpI {Atom : Type u} : Formula Atom → Prop where
  | atom (p : Atom) : NoImpI (.atom p)
  | impE {φ ψ} : NoImpI φ → NoImpI ψ → NoImpI (.impE φ ψ)
  | andI {φ ψ} : NoImpI φ → NoImpI ψ → NoImpI (.andI φ ψ)
  | andE {φ ψ} : NoImpI φ → NoImpI ψ → NoImpI (.andE φ ψ)
  | botI : NoImpI .botI
  | botE : NoImpI .botE
  | orI {φ ψ} : NoImpI φ → NoImpI ψ → NoImpI (.orI φ ψ)
  | orE {φ ψ} : NoImpI φ → NoImpI ψ → NoImpI (.orE φ ψ)

/-- Every extrinsic formula is `impI`-free. -/
theorem Formula.IsExtrinsic.noImpI {Atom : Type u} {φ : Formula Atom}
    (h : φ.IsExtrinsic) : NoImpI φ := by
  induction h with
  | atom p => exact .atom p
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | andE _ _ ih1 ih2 => exact .andE ih1 ih2
  | botE => exact .botE
  | orE _ _ ih1 ih2 => exact .orE ih1 ih2

/-- Every `IsHybridZero` formula is `impI`-free. -/
theorem Formula.IsHybridZero.noImpI {Atom : Type u} {φ : Formula Atom}
    (h : φ.IsHybridZero) : NoImpI φ := by
  induction h with
  | atom p => exact .atom p
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | andI _ _ ih1 ih2 => exact .andI ih1 ih2
  | botE => exact .botE
  | orI _ _ ih1 ih2 => exact .orI ih1 ih2

/-- Every `IsHybridBot` formula is `impI`-free. -/
theorem Formula.IsHybridBot.noImpI {Atom : Type u} {φ : Formula Atom}
    (h : φ.IsHybridBot) : NoImpI φ := by
  induction h with
  | atom p => exact .atom p
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | andI _ _ ih1 ih2 => exact .andI ih1 ih2
  | botI => exact .botI
  | orI _ _ ih1 ih2 => exact .orI ih1 ih2

/-- Monotonicity (persistence) of support along base-extensions for every `impI`-free formula over
an arbitrary basis `𝔖`. -/
theorem supports_mono_of_noImpI {φ : Formula Atom} (hφ : NoImpI φ)
    {C : AtomicSystem Atom} (hBC : BaseExtends 𝔖 B C) (h : Supports 𝔖 B φ) :
    Supports 𝔖 C φ := by
  induction hφ generalizing B C with
  | atom p =>
    rw [supports_atom_iff] at h ⊢
    exact Derives.mono_system hBC.subset h
  | impE _ _ _ _ =>
    rw [supports_impE_iff] at h ⊢
    intro D hCD hD
    exact h D (hBC.trans hCD) hD
  | andI _ _ ih1 ih2 =>
    rw [supports_andI_iff] at h ⊢
    exact ⟨ih1 hBC h.1, ih2 hBC h.2⟩
  | andE _ _ _ _ =>
    rw [supports_andE_iff] at h ⊢
    intro D hCD p hp
    exact h D (hBC.trans hCD) p hp
  | botI =>
    exact (not_supports_botI h).elim
  | botE =>
    rw [supports_botE_iff] at h ⊢
    intro p
    rw [supports_atom_iff]
    exact Derives.mono_system hBC.subset ((supports_atom_iff p).mp (h p))
  | orI _ _ ih1 ih2 =>
    rw [supports_orI_iff] at h ⊢
    exact h.elim (fun h1 ↦ Or.inl (ih1 hBC h1)) (fun h2 ↦ Or.inr (ih2 hBC h2))
  | orE _ _ _ _ =>
    rw [supports_orE_iff] at h ⊢
    intro D hCD p h1 h2
    exact h D (hBC.trans hCD) p h1 h2

/-- Monotonicity (persistence) of support for arbitrary Figure 1 formulae (including intrinsic
implication `→`) whenever the basis `𝔖` preserves membership under union with rule sets. -/
theorem supports_mono_of_union_closed
    (hclosed : ∀ {X Y S : AtomicSystem Atom},
      BaseExtends 𝔖 X Y → X ∪ S ∈ 𝔖 → Y ∪ S ∈ 𝔖)
    {φ : Formula Atom} {C : AtomicSystem Atom}
    (hBC : BaseExtends 𝔖 B C) (h : Supports 𝔖 B φ) :
    Supports 𝔖 C φ := by
  induction φ generalizing B C with
  | atom p =>
    rw [supports_atom_iff] at h ⊢
    exact Derives.mono_system hBC.subset h
  | impI φ ψ _ ihψ =>
    rcases h with ⟨rs, hrs, hmem, hψ⟩
    have hmemC : C ∪ {r | r ∈ rs} ∈ 𝔖 := hclosed hBC hmem
    refine ⟨rs, hrs, hmemC, ihψ ⟨hmem, hmemC, Set.union_subset_union_left _ hBC.subset⟩ hψ⟩
  | impE _ _ _ _ =>
    rw [supports_impE_iff] at h ⊢
    intro D hCD hD
    exact h D (hBC.trans hCD) hD
  | andI _ _ ih1 ih2 =>
    rw [supports_andI_iff] at h ⊢
    exact ⟨ih1 hBC h.1, ih2 hBC h.2⟩
  | andE _ _ _ _ =>
    rw [supports_andE_iff] at h ⊢
    intro D hCD p hp
    exact h D (hBC.trans hCD) p hp
  | botI =>
    exact (not_supports_botI h).elim
  | botE =>
    rw [supports_botE_iff] at h ⊢
    intro p
    rw [supports_atom_iff]
    exact Derives.mono_system hBC.subset ((supports_atom_iff p).mp (h p))
  | orI _ _ ih1 ih2 =>
    rw [supports_orI_iff] at h ⊢
    exact h.elim (fun h1 ↦ Or.inl (ih1 hBC h1)) (fun h2 ↦ Or.inr (ih2 hBC h2))
  | orE _ _ _ _ =>
    rw [supports_orE_iff] at h ⊢
    intro D hCD p h1 h2
    exact h D (hBC.trans hCD) p h1 h2

/-- Monotonicity of full Figure 1 support over `basis1`. -/
theorem supports_mono_basis1 {φ : Formula Atom} {C : AtomicSystem Atom}
    (hBC : BaseExtends (basis1 Atom) B C) (h : Supports (basis1 Atom) B φ) :
    Supports (basis1 Atom) C φ :=
  supports_mono_of_union_closed (fun hXY hXS ↦
    mem_basis1_iff.mpr fun r hr ↦
      hr.elim (fun hY ↦ mem_basis1_iff.mp hXY.right_mem r hY)
        (fun hS ↦ mem_basis1_iff.mp hXS r (Or.inr hS))) hBC h

/-- Monotonicity of full Figure 1 support over `basis2`. -/
theorem supports_mono_basis2 {φ : Formula Atom} {C : AtomicSystem Atom}
    (hBC : BaseExtends (basis2 Atom) B C) (h : Supports (basis2 Atom) B φ) :
    Supports (basis2 Atom) C φ :=
  supports_mono_of_union_closed (fun hXY hXS ↦
    mem_basis2_iff.mpr fun r hr ↦
      hr.elim (fun hY ↦ mem_basis2_iff.mp hXY.right_mem r hY)
        (fun hS ↦ mem_basis2_iff.mp hXS r (Or.inr hS))) hBC h

/-- Monotonicity of full Figure 1 support over `basisOmega`. -/
theorem supports_mono_basisOmega {φ : Formula Atom} {C : AtomicSystem Atom}
    (hBC : BaseExtends (basisOmega Atom) B C) (h : Supports (basisOmega Atom) B φ) :
    Supports (basisOmega Atom) C φ :=
  supports_mono_of_union_closed (fun _ _ ↦ mem_basisOmega _) hBC h

/-- Intrinsic disjunction implies extrinsic disjunction for all `impI`-free formulae over any
basis `𝔖`. -/
theorem supports_orE_of_orI {φ ψ : Formula Atom} (hφ : NoImpI φ) (hψ : NoImpI ψ)
    (h : Supports 𝔖 B (.orI φ ψ)) : Supports 𝔖 B (.orE φ ψ) := by
  rw [supports_orI_iff] at h
  rw [supports_orE_iff]
  intro C hBC p hφp hψp
  rcases h with h1 | h2
  · exact hφp C (BaseExtends.refl hBC.right_mem) (by
      intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
      exact supports_mono_of_noImpI hφ hBC h1)
  · exact hψp C (BaseExtends.refl hBC.right_mem) (by
      intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
      exact supports_mono_of_noImpI hψ hBC h2)

/-- Strict separation of intrinsic disjunction `∨` and extrinsic disjunction `⊕` over `basis1`:
for any three atoms `a, b, c` with `a ≠ b` and `b ≠ c`, the base `{a ⇒ c} ∈ basis1` supports
`(a ⊸ b) ⊕ c` without supporting `(a ⊸ b) ∨ c`. -/
theorem exists_orE_not_orI_basis1 {a b c : Atom} (hab : a ≠ b) (hbc : b ≠ c) :
    ∃ B ∈ basis1 Atom,
      Supports (basis1 Atom) B (.orE (.impE (.atom a) (.atom b)) (.atom c)) ∧
      ¬ Supports (basis1 Atom) B (.orI (.impE (.atom a) (.atom b)) (.atom c)) := by
  let B : AtomicSystem Atom := {AtomicRule.first [a] c}
  have hB : B ∈ basis1 Atom := mem_basis1_iff.mpr fun r hr ↦ by
    rw [Set.mem_singleton_iff] at hr; subst hr
    exact AtomicRule.hasLevel_first [a] c
  refine ⟨B, hB, ?_, ?_⟩
  · rw [supports_orE_iff]
    intro C hBC p habp hcp
    rw [supports_atom_iff]
    by_contra hnotp
    let D : AtomicSystem Atom := insert (AtomicRule.first [a] b) C
    have hD1 : D ∈ basis1 Atom := mem_basis1_iff.mpr fun r hr ↦ by
      rcases hr with rfl | hrC
      · exact AtomicRule.hasLevel_first [a] b
      · exact mem_basis1_iff.mp hBC.right_mem r hrC
    have hCD : BaseExtends (basis1 Atom) C D := ⟨hBC.right_mem, hD1, Set.subset_insert _ _⟩
    have hDab : Supports (basis1 Atom) D (.impE (.atom a) (.atom b)) := by
      rw [supports_impE_iff]
      intro E hDE haE
      rw [supports_atom_iff]
      have hstep : Derives E ∅ (AtomicRule.first [a] b).conclusion := by
        refine Derives.step (AtomicRule.first [a] b)
          (Or.inl (hDE.subset (Set.mem_insert _ _))) ?_
        intro q hq
        simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
          List.mem_singleton] at hq
        subst hq
        simpa using (supports_atom_iff a).mp (haE (.atom a) (Set.mem_singleton _))
      rwa [AtomicRule.conclusion_first] at hstep
    have hDp : Derives D ∅ p :=
      (supports_atom_iff p).mp (habp D hCD (by simpa using hDab))
    have hCa : Derives C ∅ a := by
      by_contra hnota
      have hDp_in_C : Derives C ∅ p := by
        refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp hD1)
          (S := {q | Derives C ∅ q}) ?_ hDp
        intro r hr hprems
        rcases hr with rfl | hrC
        · have haC : Derives C ∅ a := hprems ([], a) (by simp)
          exact absurd haC hnota
        · refine Derives.step r (Or.inl hrC) fun q hq ↦ ?_
          have hq1 : q.1 = [] :=
            (AtomicRule.hasLevel_one_iff r).mp (mem_basis1_iff.mp hBC.right_mem r hrC) q hq
          simpa [hq1] using hprems q hq
      exact hnotp hDp_in_C
    have hCc : Derives C ∅ c := by
      have hstep : Derives C ∅ (AtomicRule.first [a] c).conclusion := by
        refine Derives.step (AtomicRule.first [a] c)
          (Or.inl (hBC.subset (Set.mem_singleton _))) ?_
        intro q hq
        simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
          List.mem_singleton] at hq
        subst hq
        simpa using hCa
      rwa [AtomicRule.conclusion_first] at hstep
    have hCp : Derives C ∅ p :=
      (supports_atom_iff p).mp (hcp C (BaseExtends.refl hBC.right_mem)
        (by simpa [supports_atom_iff] using hCc))
    exact hnotp hCp
  · rw [supports_orI_iff]
    rintro (hab_supp | hc_supp)
    · rw [supports_impE_iff] at hab_supp
      let C : AtomicSystem Atom := insert (AtomicRule.zeroth a) B
      have hC1 : C ∈ basis1 Atom := insert_zeroth_mem_basis1 hB a
      have hCb : Derives C ∅ b :=
        (supports_atom_iff b).mp (hab_supp C ⟨hB, hC1, Set.subset_insert _ _⟩
          (by
            intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
            exact (supports_atom_iff a).mpr (Derives.of_zeroth (Set.mem_insert _ _))))
      have hbin : b ∈ ({a, c} : Set Atom) := by
        refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp hC1) (S := {a, c}) ?_ hCb
        intro r hr _
        rcases hr with rfl | hrB
        · rw [AtomicRule.conclusion_zeroth]; exact Or.inl rfl
        · rw [Set.mem_singleton_iff] at hrB; subst hrB
          rw [AtomicRule.conclusion_first]; exact Or.inr rfl
      rcases hbin with rfl | rfl
      · exact hab rfl
      · exact hbc rfl
    · have hBc : Derives B ∅ c := (supports_atom_iff c).mp hc_supp
      have hcin : c ∈ (∅ : Set Atom) := by
        refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp hB) (S := ∅) ?_ hBc
        intro r hr hprems
        rw [Set.mem_singleton_iff] at hr; subst hr
        exact hprems ([], a) (by simp)
      cases hcin

/-- Strict separation of intrinsic disjunction `∨` and extrinsic disjunction `⊕` over `basis2`
(the two-ticket lottery base): for any two distinct atoms `a ≠ b`, there is a second-level base
supporting `a ⊕ b` without supporting `a ∨ b`. -/
theorem exists_orE_not_orI_basis2 {a b : Atom} (hab : a ≠ b) :
    ∃ B ∈ basis2 Atom,
      Supports (basis2 Atom) B (.orE (.atom a) (.atom b)) ∧
      ¬ Supports (basis2 Atom) B (.orI (.atom a) (.atom b)) := by
  let B : AtomicSystem Atom :=
    Set.range fun p : Atom ↦
      AtomicRule.mk [([AtomicRule.zeroth a], p), ([AtomicRule.zeroth b], p)] p
  have hB : B ∈ basis2 Atom := mem_basis2_iff.mpr fun r hr ↦ by
    rcases hr with ⟨p, rfl⟩
    rw [AtomicRule.hasLevel_add_two_iff 0]
    intro q hq s hs
    simp only [AtomicRule.premises_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
    · simp only [List.mem_singleton] at hs; subst hs; exact AtomicRule.hasLevel_zeroth 0 _
  refine ⟨B, hB, ?_, ?_⟩
  · rw [supports_orE_iff]
    intro C hBC p hap hbp
    rw [supports_atom_iff]
    let r : AtomicRule Atom :=
      AtomicRule.mk [([AtomicRule.zeroth a], p), ([AtomicRule.zeroth b], p)] p
    have hstep : Derives C ∅ r.conclusion := by
      refine Derives.step r (Or.inl (hBC.subset ⟨p, rfl⟩)) ?_
      intro q hq
      simp only [r, AtomicRule.premises_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have hCa : Derives (insert (AtomicRule.zeroth a) C) ∅ p :=
          (supports_atom_iff p).mp (hap (insert (AtomicRule.zeroth a) C)
            ⟨hBC.right_mem, insert_zeroth_mem_basis2 hBC.right_mem a, Set.subset_insert _ _⟩
            (by
              intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
              exact (supports_atom_iff a).mpr (Derives.of_zeroth (Set.mem_insert _ _))))
        rw [Derives.derives_iff_union]
        refine Derives.mono_system ?_ hCa
        intro s hs
        rcases hs with rfl | hsC
        · exact Or.inr (by simp)
        · exact Or.inl hsC
      · have hCb : Derives (insert (AtomicRule.zeroth b) C) ∅ p :=
          (supports_atom_iff p).mp (hbp (insert (AtomicRule.zeroth b) C)
            ⟨hBC.right_mem, insert_zeroth_mem_basis2 hBC.right_mem b, Set.subset_insert _ _⟩
            (by
              intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst hχ
              exact (supports_atom_iff b).mpr (Derives.of_zeroth (Set.mem_insert _ _))))
        rw [Derives.derives_iff_union]
        refine Derives.mono_system ?_ hCb
        intro s hs
        rcases hs with rfl | hsC
        · exact Or.inr (by simp)
        · exact Or.inl hsC
    rwa [AtomicRule.conclusion_mk] at hstep
  · have hclosed : ∀ {Γ : Set (AtomicRule Atom)} {c : Atom},
        Derives B Γ c → Γ ⊆ {AtomicRule.zeroth a, AtomicRule.zeroth b} →
        AtomicRule.zeroth c ∈ Γ := by
      intro Γ c hd
      induction hd with
      | @step Γ' r hr _ ih =>
        intro hsub
        rcases hr with ⟨p, rfl⟩ | hrΓ
        · rw [AtomicRule.conclusion_mk]
          have h1 := ih ([AtomicRule.zeroth a], p) (by simp) (by
            intro s hs
            rcases hs with hsΓ | hsA
            · exact hsub hsΓ
            · simp only [Set.mem_ofPred_eq, List.mem_singleton] at hsA
              subst hsA; exact Or.inl rfl)
          have h2 := ih ([AtomicRule.zeroth b], p) (by simp) (by
            intro s hs
            rcases hs with hsΓ | hsB
            · exact hsub hsΓ
            · simp only [Set.mem_ofPred_eq, List.mem_singleton] at hsB
              subst hsB; exact Or.inr rfl)
          simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_singleton] at h1 h2
          rcases h1 with h1 | h1
          · exact h1
          · rcases h2 with h2 | h2
            · exact h2
            · exact absurd (AtomicRule.zeroth_injective (h1.symm.trans h2)) hab
        · have hmem := hsub hrΓ
          rcases hmem with rfl | rfl
          · rwa [AtomicRule.conclusion_zeroth]
          · rwa [AtomicRule.conclusion_zeroth]
    rw [supports_orI_iff]
    rintro (ha | hb)
    · exact absurd (hclosed ((supports_atom_iff a).mp ha) (Set.empty_subset _)) (by simp)
    · exact absurd (hclosed ((supports_atom_iff b).mp hb) (Set.empty_subset _)) (by simp)

/-! ### Four Negations (`main.tex:340-358`) -/

/-- First negation `φ → ⊥` is vacuous: it never obtains (`main.tex:344`). -/
theorem not_supports_impI_botI (φ : Formula Atom) :
    ¬ Supports 𝔖 B (.impI φ .botI) := by
  rintro ⟨_, _, _, hbot⟩
  exact not_supports_botI hbot

/-- Second negation `φ → 0` expresses that adding `⦇φ⦈` to `B` makes every atom derivable
(`main.tex:346`). -/
theorem supports_impI_botE_iff {φ : Formula Atom} {rs : List (AtomicRule Atom)}
    (hφ : formToRules φ = some rs) (hmem : B ∪ {r | r ∈ rs} ∈ 𝔖) :
    Supports 𝔖 B (.impI φ .botE) ↔ ∀ p : Atom, Derives (B ∪ {r | r ∈ rs}) ∅ p := by
  rw [supports_impI_iff hφ hmem, supports_botE_iff]
  simp only [supports_atom_iff]

/-- Third negation `φ ⊸ ⊥` implies that `φ` is not supported by the current knowledge base `B`
(`main.tex:348`). -/
theorem not_supports_of_impE_botI (hB : B ∈ 𝔖) {φ : Formula Atom}
    (h : Supports 𝔖 B (.impE φ .botI)) : ¬ Supports 𝔖 B φ := by
  intro hφ
  rw [supports_impE_iff] at h
  exact not_supports_botI (h B (BaseExtends.refl hB) (by simpa using hφ))

/-- Intrinsic disjunctive syllogism for `φ ⊸ ⊥` and `∨` (`main.tex:348-351`):
if `⊩_B φ ∨ ψ` and `⊩_B φ ⊸ ⊥`, then `⊩_B ψ`. -/
theorem intrinsic_disjunctive_syllogism (hB : B ∈ 𝔖) {φ ψ : Formula Atom}
    (hor : Supports 𝔖 B (.orI φ ψ)) (hneg : Supports 𝔖 B (.impE φ .botI)) :
    Supports 𝔖 B ψ := by
  rw [supports_orI_iff] at hor
  exact hor.elim (fun hφ ↦ (not_supports_of_impE_botI hB hneg hφ).elim) id

/-- Extrinsic disjunctive syllogism for `φ ⊸ 0` and `⊕` (`main.tex:353-356`):
if `⊩_B φ ⊕ ψ` and `⊩_B φ ⊸ 0`, then for every extension `C ⊇_𝔖 B` and every atom `p`,
`ψ ⊩_C p` implies `⊩_C p`. -/
theorem extrinsic_disjunctive_syllogism {φ ψ : Formula Atom}
    (hor : Supports 𝔖 B (.orE φ ψ)) (hneg : Supports 𝔖 B (.impE φ .botE)) :
    ∀ C, BaseExtends 𝔖 B C → ∀ p : Atom,
      Consequence 𝔖 C {ψ} (.atom p) → Supports 𝔖 C (.atom p) := by
  rw [supports_orE_iff] at hor
  rw [supports_impE_iff] at hneg
  intro C hBC p hψp
  refine hor C hBC p (fun D hCD hφD ↦ ?_) hψp
  have hbot : Supports 𝔖 D .botE := hneg D (hBC.trans hCD) hφD
  exact (supports_botE_iff.mp hbot) p

/-! ### Atomic Closure and Collapse of Extrinsic Conjunction (`main.tex:441-443`) -/

/-- Atomic closure (`AtClosed`): an extrinsic formula `φ` is supported by `B ∈ 𝔖` whenever every
atom entailed by `φ` across extensions `C ⊇_𝔖 B` is already supported by `C`. -/
theorem supports_of_atomic_closure (hB : B ∈ 𝔖) {φ : Formula Atom} (hφ : φ.IsExtrinsic)
    (h : ∀ C, BaseExtends 𝔖 B C → ∀ p : Atom,
      Consequence 𝔖 C {φ} (.atom p) → Supports 𝔖 C (.atom p)) :
    Supports 𝔖 B φ := by
  induction hφ generalizing B with
  | atom p =>
    exact h B (BaseExtends.refl hB) p fun D _ hD ↦ hD (.atom p) (Set.mem_singleton _)
  | botE =>
    rw [supports_botE_iff]
    intro p
    refine h B (BaseExtends.refl hB) p fun D _ hD ↦ ?_
    exact (supports_botE_iff.mp (hD .botE (Set.mem_singleton _))) p
  | andE _ _ _ _ =>
    rw [supports_andE_iff]
    intro C hBC p hCp
    refine h C hBC p fun D hCD hD ↦ ?_
    have hDandE : Supports 𝔖 D _ := hD _ (Set.mem_singleton _)
    rw [supports_andE_iff] at hDandE
    refine hDandE D (BaseExtends.refl hCD.right_mem) p fun E hDE hE ↦ ?_
    exact hCp E (hCD.trans hDE) hE
  | orE _ _ _ _ =>
    rw [supports_orE_iff]
    intro C hBC p h1 h2
    refine h C hBC p fun D hCD hD ↦ ?_
    have hDorE : Supports 𝔖 D _ := hD _ (Set.mem_singleton _)
    rw [supports_orE_iff] at hDorE
    exact hDorE D (BaseExtends.refl hCD.right_mem) p
      (fun E hDE hE ↦ h1 E (hCD.trans hDE) hE)
      (fun E hDE hE ↦ h2 E (hCD.trans hDE) hE)
  | impE hφ1 _ _ ih2 =>
    rw [supports_impE_iff]
    intro C hBC hC1
    have h1 : Supports 𝔖 C _ := hC1 _ (Set.mem_singleton _)
    refine ih2 hBC.right_mem fun D hCD p hDp ↦ ?_
    refine h D (hBC.trans hCD) p fun E hDE hE ↦ ?_
    have hEimp : Supports 𝔖 E _ := hE _ (Set.mem_singleton _)
    rw [supports_impE_iff] at hEimp
    have h1E : Supports 𝔖 E _ := supports_mono_of_noImpI hφ1.noImpI (hCD.trans hDE) h1
    have h2E : Supports 𝔖 E _ := hEimp E (BaseExtends.refl hDE.right_mem) (by simpa using h1E)
    exact hDp E hDE (by simpa using h2E)

/-- Stronger corollary of extrinsic disjunctive syllogism when `ψ` is extrinsic
(`main.tex:353-357`): `⊩_B φ ⊕ ψ` and `⊩_B φ ⊸ 0` directly yield `⊩_B ψ`. -/
theorem extrinsic_disjunctive_syllogism_of_isExtrinsic (hB : B ∈ 𝔖) {φ ψ : Formula Atom}
    (hψ : ψ.IsExtrinsic) (hor : Supports 𝔖 B (.orE φ ψ))
    (hneg : Supports 𝔖 B (.impE φ .botE)) :
    Supports 𝔖 B ψ :=
  supports_of_atomic_closure hB hψ (extrinsic_disjunctive_syllogism hor hneg)

/-- Collapse of extrinsic conjunction `⊗` into intrinsic conjunction `∧` (`main.tex:441-443`):
for all extrinsic formulae `φ, ψ` and every base `B ∈ 𝔖` of any basis `𝔖`,
`⊩_B φ ⊗ ψ` iff `⊩_B φ` and `⊩_B ψ`. -/
theorem supports_andE_iff_andI (hB : B ∈ 𝔖) {φ ψ : Formula Atom}
    (hφ : φ.IsExtrinsic) (hψ : ψ.IsExtrinsic) :
    Supports 𝔖 B (.andE φ ψ) ↔ Supports 𝔖 B φ ∧ Supports 𝔖 B ψ := by
  constructor
  · intro hand
    rw [supports_andE_iff] at hand
    refine ⟨supports_of_atomic_closure hB hφ fun C hBC p hCp ↦ ?_,
      supports_of_atomic_closure hB hψ fun C hBC p hCp ↦ ?_⟩
    · refine hand C hBC p fun D hCD hD ↦ hCp D hCD ?_
      intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst χ
      exact hD φ (Set.mem_insert _ _)
    · refine hand C hBC p fun D hCD hD ↦ hCp D hCD ?_
      intro χ hχ; rw [Set.mem_singleton_iff] at hχ; subst χ
      exact hD ψ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rintro ⟨h1, h2⟩
    rw [supports_andE_iff]
    intro C hBC p hCp
    refine hCp C (BaseExtends.refl hBC.right_mem) ?_
    intro χ hχ
    rcases hχ with rfl | hχ
    · exact supports_mono_of_noImpI hφ.noImpI hBC h1
    · rw [Set.mem_singleton_iff] at hχ; subst hχ
      exact supports_mono_of_noImpI hψ.noImpI hBC h2

end SemanticsAPI

end Papers.arxiv_2503_05355
