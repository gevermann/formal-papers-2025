module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14749.FOLID
public import Papers.arxiv_2510_14749.TreeUnfolding
import TauCeti.ModelTheory.Term.Substitution

/-!
# Infinitary and Cyclic Proof Systems `LKID^ω` and `CLKID^ω`

This module formalizes Sections 2.2–2.3 (`main.tex:323-470`) of Kenji Saotome and Koji Nakazawa,
*Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`):

* The 20 inference rules of `LKID^ω` and `CLKID^ω` (`CLKIDRuleKind`, `CLKIDRule`, `ValidCLKIDRule`,
  `main.tex:328-398`), using the standard sound forms of `(¬R)` and `(→R)` (noting the printed typos
  in `main.tex:338, 355-356` in `README.md`).
* The antecedent inductive-predicate trace relation (`CLKIDTraceStep`, `main.tex:413-419`), where
  left unfolding `(UL)` marks progressing points (`prog = true`) and all other rules preserve
  corresponding antecedent inductive atoms (`prog = false`).
* Instantiation of the abstract cyclic-proof interface
  (`clkidSystem : CyclicSystem S.funcLang Var`).
* **Theorem 1** (`lkid_omega_sound`, `main.tex:443-445`): every sequent occurring in a proof of
  `LKID^ω` is valid in every standard model.
* Soundness of `CLKID^ω` (`clkid_sound`, `main.tex:463`): derived directly from `unfoldProof`
  (Lemma 2) and Theorem 1.

## Main definitions

* `CLKIDRuleKind`, `CLKIDRule`: rule tags and parameterized rule instances of `CLKID^ω` / `LKID^ω`.
* `swapSubst`, `ulCaseAnt`: simultaneous swap substitution for `(=L)` and case-distinction
  antecedents for `(UL)`.
* `ValidCLKIDRule`, `CLKIDTraceStep`, `clkidSystem`: the `CLKID^ω` / `LKID^ω` cyclic-proof system.

## Main results

* `lkid_omega_sound`: **Theorem 1** (Soundness of `LKID^ω`, `main.tex:443-445`).
* `clkid_sound`: Soundness of `CLKID^ω` (`main.tex:463`).
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder (Language)
open FirstOrder.Language (Term)

universe u v w z m

/-! ### Inference Rules of `CLKID^ω` and `LKID^ω` (`main.tex:328-398`) -/

/-- Rule names (tags) of the 20 inference rules of `CLKID^ω` and `LKID^ω` (`main.tex:328-398`). -/
inductive CLKIDRuleKind where
  | ax
  | wk
  | cut
  | subst
  | notL
  | notR
  | orL
  | orR
  | andL
  | andR
  | impL
  | impR
  | allL
  | allR
  | exL
  | exR
  | eqL
  | eqR
  | ul
  | ur
  deriving DecidableEq

/-- Parameterized inference rule instances of `CLKID^ω` and `LKID^ω` (`main.tex:328-398`). -/
inductive CLKIDRule (S : FOLIDSignature.{u, v, w}) (Var : Type z) where
  | ax
  | wk
  | cut (φ : Formula S Var)
  | subst (θ : Subst S.funcLang Var)
  | notL (Γ Δ : Finset (Formula S Var)) (φ : Formula S Var)
  | notR (Γ Δ : Finset (Formula S Var)) (φ : Formula S Var)
  | orL (Γ Δ : Finset (Formula S Var)) (φ ψ : Formula S Var)
  | orR (Γ Δ : Finset (Formula S Var)) (φ ψ : Formula S Var)
  | andL (Γ Δ : Finset (Formula S Var)) (φ ψ : Formula S Var)
  | andR (Γ Δ : Finset (Formula S Var)) (φ ψ : Formula S Var)
  | impL (Γ Δ : Finset (Formula S Var)) (φ ψ : Formula S Var)
  | impR (Γ Δ : Finset (Formula S Var)) (φ ψ : Formula S Var)
  | allL (Γ Δ : Finset (Formula S Var)) (φ : BoundedFormula S Var 1) (t : S.funcLang.Term Var)
  | allR (Γ Δ : Finset (Formula S Var)) (φ : BoundedFormula S Var 1) (y : Var)
  | exL (Γ Δ : Finset (Formula S Var)) (φ : BoundedFormula S Var 1) (y : Var)
  | exR (Γ Δ : Finset (Formula S Var)) (φ : BoundedFormula S Var 1) (t : S.funcLang.Term Var)
  | eqL (Γ Δ : Finset (Formula S Var)) (x y : Var) (t u : S.funcLang.Term Var)
  | eqR (t : S.funcLang.Term Var)
  | ul (Γ Δ : Finset (Formula S Var)) (P : S.IndPred)
      (u : Fin (S.indArity P) → S.funcLang.Term Var)
      (prods : List (Production S))
      (ys : (i : Fin prods.length) → Fin (prods[i.val]).numVars → Var)
  | ur (Γ Δ : Finset (Formula S Var)) (ρ : Production S)
      (us : Fin ρ.numVars → S.funcLang.Term Var)

namespace CLKIDRule

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Extract the rule name tag of a `CLKIDRule`. -/
@[expose]
def kind : CLKIDRule S Var → CLKIDRuleKind
  | .ax => .ax
  | .wk => .wk
  | .cut _ => .cut
  | .subst _ => .subst
  | .notL .. => .notL
  | .notR .. => .notR
  | .orL .. => .orL
  | .orR .. => .orR
  | .andL .. => .andL
  | .andR .. => .andR
  | .impL .. => .impL
  | .impR .. => .impR
  | .allL .. => .allL
  | .allR .. => .allR
  | .exL .. => .exL
  | .exR .. => .exR
  | .eqL .. => .eqL
  | .eqR _ => .eqR
  | .ul .. => .ul
  | .ur .. => .ur

/-- Substitution extractor: `some θ` iff the rule is `(Subst)` with `θ`. -/
@[expose]
def asSubst : CLKIDRule S Var → Option (Subst S.funcLang Var)
  | .subst θ => some θ
  | _ => none

@[simp]
theorem asSubst_subst (θ : Subst S.funcLang Var) :
    asSubst (CLKIDRule.subst (S := S) θ) = some θ := rfl

@[simp]
theorem kind_subst (θ : Subst S.funcLang Var) :
    kind (CLKIDRule.subst (S := S) θ) = .subst := rfl

end CLKIDRule

/-! ### Simultaneous Swap Substitution for `(=L)` and Case Distinctions for `(UL)` -/

section Helpers

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Simultaneous two-variable substitution `[x ↦ t, y ↦ u]` (when `x ≠ y`) used by Brotherston's
equality-left rule `(=L)` (`main.tex:365-366`). -/
def swapSubst [DecidableEq Var] (x y : Var) (t u : S.funcLang.Term Var) : Subst S.funcLang Var :=
  (Subst.single x t).update y u

theorem swapSubst_apply_x [DecidableEq Var] {x y : Var} (hxy : x ≠ y)
    (t u : S.funcLang.Term Var) : swapSubst x y t u x = t := by
  unfold swapSubst
  rw [Subst.update_of_ne _ hxy, Subst.update_self]

theorem swapSubst_apply_y [DecidableEq Var] (x y : Var) (t u : S.funcLang.Term Var) :
    swapSubst x y t u y = u := by
  unfold swapSubst
  exact Subst.update_self _ _ _

theorem swapSubst_apply_other [DecidableEq Var] {x y z : Var} (hzx : z ≠ x) (hzy : z ≠ y)
    (t u : S.funcLang.Term Var) : swapSubst x y t u z = .var z := by
  unfold swapSubst
  rw [Subst.update_of_ne _ hzy, Subst.update_of_ne _ hzx, Subst.id_apply]

/-- Antecedent of a case distinction of `(UL)` for production `ρ`, head arguments `u`, and fresh
variables `ys` (`main.tex:375-380`). -/
@[expose]
noncomputable def ulCaseAnt (Γ : Finset (Formula S Var)) (ρ : Production S)
    (u : Fin (S.indArity ρ.headPred) → S.funcLang.Term Var)
    (ys : Fin ρ.numVars → Var) : Finset (Formula S Var) := by
  classical
  exact Γ ∪ (ρ.ulEqFormulas u ys).toFinset ∪
    (ρ.instOrdPrems (fun k => .var (ys k))).toFinset ∪
    (ρ.instIndPrems (fun k => .var (ys k))).toFinset

theorem mem_ulCaseAnt_iff (Γ : Finset (Formula S Var)) (ρ : Production S)
    (u : Fin (S.indArity ρ.headPred) → S.funcLang.Term Var)
    (ys : Fin ρ.numVars → Var) (φ : Formula S Var) :
    φ ∈ ulCaseAnt Γ ρ u ys ↔
      φ ∈ Γ ∨ φ ∈ ρ.ulEqFormulas u ys ∨
      φ ∈ ρ.instOrdPrems (fun k => .var (ys k)) ∨
      φ ∈ ρ.instIndPrems (fun k => .var (ys k)) := by
  classical
  unfold ulCaseAnt
  simp only [Finset.mem_union, List.mem_toFinset, or_assoc]

/-- Helper for reading the `i`-th right-unfolding premise formula of a production `ρ`. -/
def urPremFormula (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (i : Fin (ρ.ordPrems.length + ρ.indPrems.length)) : Formula S Var :=
  (ρ.instOrdPrems us ++ ρ.instIndPrems us)[i.val]'(by
    rw [List.length_append, Production.instOrdPrems_length, Production.instIndPrems_length]
    exact i.isLt)

theorem urPremFormula_of_lt (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (i : Fin (ρ.ordPrems.length + ρ.indPrems.length)) (hi : i.val < ρ.ordPrems.length) :
    urPremFormula ρ us i =
      Formula.ofOrdAtom
        ⟨(ρ.ordPrems[i.val]).pred, fun j => ((ρ.ordPrems[i.val]).args j).subst us⟩ := by
  unfold urPremFormula
  rw [List.getElem_append_left (by simpa using hi)]
  exact Production.instOrdPrems_getElem ρ us i.val hi

theorem urPremFormula_of_le (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (i : Fin (ρ.ordPrems.length + ρ.indPrems.length)) (hi : ρ.ordPrems.length ≤ i.val) :
    urPremFormula ρ us i =
      Formula.ofIndAtom
        ⟨(ρ.indPrems[i.val - ρ.ordPrems.length]'(by omega)).pred,
          fun j => ((ρ.indPrems[i.val - ρ.ordPrems.length]'(by omega)).args j).subst us⟩ := by
  unfold urPremFormula
  rw [List.getElem_append_right (by simpa using hi)]
  simpa [Production.instOrdPrems_length] using
    Production.instIndPrems_getElem ρ us (i.val - ρ.ordPrems.length) (by omega)

theorem urPremFormula_subst (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (θ : Subst S.funcLang Var) (i : Fin (ρ.ordPrems.length + ρ.indPrems.length)) :
    (urPremFormula ρ us i).subst θ = urPremFormula ρ (fun k => (us k).subst θ) i := by
  unfold urPremFormula
  have hmap : ((ρ.instOrdPrems us ++ ρ.instIndPrems us).map fun φ => φ.subst θ) =
      ρ.instOrdPrems (fun k => (us k).subst θ) ++ ρ.instIndPrems (fun k => (us k).subst θ) := by
    rw [List.map_append, Production.instOrdPrems_subst, Production.instIndPrems_subst]
  have hi : i.val < (ρ.instOrdPrems us ++ ρ.instIndPrems us).length := by
    rw [List.length_append, Production.instOrdPrems_length, Production.instIndPrems_length]
    exact i.isLt
  have hget : ((ρ.instOrdPrems us ++ ρ.instIndPrems us).map fun φ => φ.subst θ)[i.val]'(by
      simp) = ((ρ.instOrdPrems us ++ ρ.instIndPrems us)[i.val]'hi).subst θ :=
    List.getElem_map ..
  rw [← hget]
  congr 1

end Helpers

/-! ### Rule Validity and Trace Steps (`main.tex:328-419`) -/

section RulesAndTraces

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z} [DecidableEq Var]

/-- Validity of a `CLKID^ω` / `LKID^ω` inference rule instance (`main.tex:328-398`). -/
@[expose]
def ValidCLKIDRule (Φ : IndDefSet S) (r : CLKIDRule S Var) (concl : Sequent S Var) {n : ℕ}
    (prems : Fin n → Sequent S Var) : Prop := by
  classical
  exact match r with
  | .ax =>
      n = 0 ∧ ∃ φ, φ ∈ concl.ant ∧ φ ∈ concl.suc
  | .wk =>
      ∃ h : n = 1,
        (prems ⟨0, by omega⟩).ant ⊆ concl.ant ∧ (prems ⟨0, by omega⟩).suc ⊆ concl.suc
  | .cut φ =>
      ∃ h : n = 2,
        prems ⟨0, by omega⟩ = ⟨concl.ant, insert φ concl.suc⟩ ∧
        prems ⟨1, by omega⟩ = ⟨insert φ concl.ant, concl.suc⟩
  | .subst θ =>
      ∃ h : n = 1, concl = (prems ⟨0, by omega⟩).subst θ
  | .notL Γ Δ φ =>
      ∃ h : n = 1,
        concl = ⟨insert (.not φ) Γ, Δ⟩ ∧ prems ⟨0, by omega⟩ = ⟨Γ, insert φ Δ⟩
  | .notR Γ Δ φ =>
      ∃ h : n = 1,
        concl = ⟨Γ, insert (.not φ) Δ⟩ ∧ prems ⟨0, by omega⟩ = ⟨insert φ Γ, Δ⟩
  | .orL Γ Δ φ ψ =>
      ∃ h : n = 2,
        concl = ⟨insert (.or φ ψ) Γ, Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨insert φ Γ, Δ⟩ ∧
        prems ⟨1, by omega⟩ = ⟨insert ψ Γ, Δ⟩
  | .orR Γ Δ φ ψ =>
      ∃ h : n = 1,
        concl = ⟨Γ, insert (.or φ ψ) Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨Γ, insert φ (insert ψ Δ)⟩
  | .andL Γ Δ φ ψ =>
      ∃ h : n = 1,
        concl = ⟨insert (.and φ ψ) Γ, Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨insert φ (insert ψ Γ), Δ⟩
  | .andR Γ Δ φ ψ =>
      ∃ h : n = 2,
        concl = ⟨Γ, insert (.and φ ψ) Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨Γ, insert φ Δ⟩ ∧
        prems ⟨1, by omega⟩ = ⟨Γ, insert ψ Δ⟩
  | .impL Γ Δ φ ψ =>
      ∃ h : n = 2,
        concl = ⟨insert (.imp φ ψ) Γ, Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨Γ, insert φ Δ⟩ ∧
        prems ⟨1, by omega⟩ = ⟨insert ψ Γ, Δ⟩
  | .impR Γ Δ φ ψ =>
      ∃ h : n = 1,
        concl = ⟨Γ, insert (.imp φ ψ) Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨insert φ Γ, insert ψ Δ⟩
  | .allL Γ Δ φ t =>
      ∃ h : n = 1,
        concl = ⟨insert (.all φ) Γ, Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨insert (φ.instantiate t) Γ, Δ⟩
  | .allR Γ Δ φ y =>
      ∃ h : n = 1,
        concl = ⟨Γ, insert (.all φ) Δ⟩ ∧
        y ∉ concl.fv ∧
        prems ⟨0, by omega⟩ = ⟨Γ, insert (φ.instantiate (.var y)) Δ⟩
  | .exL Γ Δ φ y =>
      ∃ h : n = 1,
        concl = ⟨insert (.ex φ) Γ, Δ⟩ ∧
        y ∉ concl.fv ∧
        prems ⟨0, by omega⟩ = ⟨insert (φ.instantiate (.var y)) Γ, Δ⟩
  | .exR Γ Δ φ t =>
      ∃ h : n = 1,
        concl = ⟨Γ, insert (.ex φ) Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨Γ, insert (φ.instantiate t) Δ⟩
  | .eqL Γ Δ x y t u =>
      ∃ h : n = 1,
        x ≠ y ∧
        concl = ⟨insert (Formula.eqTerm t u) (Γ.image (·.subst (swapSubst x y t u))),
          Δ.image (·.subst (swapSubst x y t u))⟩ ∧
        prems ⟨0, by omega⟩ =
          ⟨Γ.image (·.subst (swapSubst x y u t)), Δ.image (·.subst (swapSubst x y u t))⟩
  | .eqR t =>
      n = 0 ∧ Formula.eqTerm t t ∈ concl.suc
  | .ul Γ Δ P u prods ys =>
      ∃ h : n = prods.length,
        concl = ⟨insert (Formula.ofIndAtom ⟨P, u⟩) Γ, Δ⟩ ∧
        prods.Nodup ∧
        (∀ ρ, ρ ∈ prods ↔ ρ ∈ Φ ∧ ρ.headPred = P) ∧
        ∀ (i : Fin prods.length),
          ∃ (hP : (prods[i.val]).headPred = P),
            Function.Injective (ys i) ∧
            (∀ k, ys i k ∉ concl.fv) ∧
            prems ⟨i.val, by omega⟩ =
              ⟨ulCaseAnt Γ (prods[i.val]) (fun j => u (hP ▸ j)) (ys i), Δ⟩
  | .ur Γ Δ ρ us =>
      ∃ h : n = ρ.ordPrems.length + ρ.indPrems.length,
        ρ ∈ Φ ∧
        concl = ⟨Γ, insert (Formula.ofIndAtom ⟨ρ.headPred, ρ.instHeadArgs us⟩) Δ⟩ ∧
        ∀ (i : Fin (ρ.ordPrems.length + ρ.indPrems.length)),
          prems ⟨i.val, by omega⟩ = ⟨Γ, insert (urPremFormula ρ us i) Δ⟩

/-- Single-step trace relation `(a, b, prog)` for `CLKID^ω` / `LKID^ω` (Definition of Traces,
`main.tex:413-419`):
* `prog = true` iff the rule is `(UL)`, `a` is the unfolded inductive atom, and `b` is one of the
  inductive atoms generated by the unfolding in premise `i` (case (i)).
* `prog = false` iff `b` is the inductive atom in premise `i` corresponding to `a` in the
  conclusion (case (ii)). -/
@[expose]
def CLKIDTraceStep (r : CLKIDRule S Var) (concl : Sequent S Var) {n : ℕ}
    (prems : Fin n → Sequent S Var) (i : Fin n) (a b : IndAtom S Var) (prog : Bool) : Prop := by
  classical
  exact match r with
  | .subst θ =>
      prog = false ∧ b ∈ (prems i).antIndAtoms ∧ a = b.subst θ ∧ a ∈ concl.antIndAtoms
  | .eqL Γ _ x y t u =>
      prog = false ∧
      ∃ a₀ : IndAtom S Var,
        Formula.ofIndAtom a₀ ∈ Γ ∧
        a = a₀.subst (swapSubst x y t u) ∧
        b = a₀.subst (swapSubst x y u t) ∧
        a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms
  | .ul Γ _ P u prods ys =>
      (prog = false ∧ a = b ∧ Formula.ofIndAtom a ∈ Γ ∧
        a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms) ∨
      (prog = true ∧ a = ⟨P, u⟩ ∧ a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms ∧
        ∃ (hi : i.val < prods.length),
          b ∈ (prods[i.val]).instIndPremsAtoms (fun k => .var (ys ⟨i.val, hi⟩ k)))
  | _ =>
      prog = false ∧ a = b ∧ a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms

theorem clkidTraceStep_mem {r : CLKIDRule S Var} {concl : Sequent S Var} {n : ℕ}
    {prems : Fin n → Sequent S Var} {i : Fin n} {a b : IndAtom S Var} {prog : Bool}
    (h : CLKIDTraceStep r concl prems i a b prog) :
    a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms := by
  cases r with
  | subst θ => exact ⟨h.2.2.2, h.2.1⟩
  | eqL Γ Δ x y t u =>
    rcases h.2 with ⟨_, _, _, _, ha, hb⟩
    exact ⟨ha, hb⟩
  | ul Γ Δ P u prods ys =>
    rcases h with ⟨_, _, _, ha, hb⟩ | ⟨_, _, ha, hb, _⟩
    · exact ⟨ha, hb⟩
    · exact ⟨ha, hb⟩
  | _ => exact ⟨h.2.2.1, h.2.2.2⟩

/-- The `CLKID^ω` / `LKID^ω` cyclic-proof system for an inductive definition set `Φ`
(`main.tex:323-470`). -/
@[expose]
noncomputable def clkidSystem (Φ : IndDefSet S) : CyclicSystem S.funcLang Var where
  Seq := Sequent S Var
  Rule := CLKIDRule S Var
  RuleKind := CLKIDRuleKind
  IndAtom := IndAtom S Var
  ruleKind := CLKIDRule.kind
  asSubst := CLKIDRule.asSubst
  mkSubst := CLKIDRule.subst
  asSubst_mkSubst _ := rfl
  fv := Sequent.fv
  substSeq := Sequent.subst
  substSeq_id := Sequent.subst_id
  substSeq_comp := Sequent.subst_comp
  substSeq_congr e θ₁ θ₂ h := Sequent.subst_congr e h
  antAtoms := Sequent.antIndAtoms
  substAtom := IndAtom.subst
  substAtom_id := IndAtom.subst_id
  substAtom_comp := IndAtom.subst_comp
  substAtom_congr {e a} θ₁ θ₂ ha h := by
    apply IndAtom.subst_congr
    intro x hx
    apply h
    rw [Sequent.mem_fv_iff]
    exact Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
      by rwa [BoundedFormula.ofIndAtom_fv]⟩
  substAtom_mem {e a} θ ha := Sequent.subst_antIndAtoms_mem ha θ
  ValidRule := ValidCLKIDRule Φ
  validRule_subst_iff {r θ} hr {e n prems} := by
    cases r with
    | subst θ' =>
      simp only [CLKIDRule.asSubst, Option.some.injEq] at hr
      subst hr
      rfl
    | _ => simp [CLKIDRule.asSubst] at hr
  TraceStep := CLKIDTraceStep
  traceStep_mem := clkidTraceStep_mem
  traceStep_subst_iff {r θ} hr {e n prems i a b prog} hval := by
    cases r with
    | subst θ' =>
      simp only [CLKIDRule.asSubst, Option.some.injEq] at hr
      subst hr
      rcases hval with ⟨rfl, rfl⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      simp only [CLKIDTraceStep]
      constructor
      · rintro ⟨hp, hb, rfl, _⟩; exact ⟨hp, hb, rfl⟩
      · rintro ⟨hp, hb, rfl⟩
        exact ⟨hp, hb, rfl, Sequent.subst_antIndAtoms_mem hb θ'⟩
    | _ => simp [CLKIDRule.asSubst] at hr

@[simp]
theorem clkidSystem_asSubst (Φ : IndDefSet S) (r : CLKIDRule S Var) :
    (clkidSystem (Var := Var) Φ).asSubst r = r.asSubst := rfl

@[simp]
theorem clkidSystem_ruleKind (Φ : IndDefSet S) (r : CLKIDRule S Var) :
    (clkidSystem (Var := Var) Φ).ruleKind r = r.kind := rfl

@[simp]
theorem clkidSystem_validRule (Φ : IndDefSet S) (r : CLKIDRule S Var) (e : Sequent S Var)
    {n : ℕ} (prems : Fin n → Sequent S Var) :
    (clkidSystem (Var := Var) Φ).ValidRule r e prems = ValidCLKIDRule Φ r e prems := rfl

end RulesAndTraces

/-! ### Theorem 1: Soundness of `LKID^ω` and `CLKID^ω` (`main.tex:443-445, 463`) -/

section Soundness

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- A valuation `v` in a standard model `M` falsifies a sequent `e = (Γ ⊢ Δ)` when every
antecedent formula holds and every succedent formula fails. -/
private def Falsifies (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (v : Var → M.Carrier) (e : Sequent S Var) : Prop :=
  (∀ φ ∈ e.ant, φ.Realize Φ M v) ∧ (∀ ψ ∈ e.suc, ¬ ψ.Realize Φ M v)

/-- Minimal finite stage witnessing an inductive atom `a` under `v` in `M` (`0` if false). -/
private noncomputable def atomStage (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (v : Var → M.Carrier) (a : IndAtom S Var) : ℕ := by
  classical
  exact if h : ∃ k, M.IndPredStage Φ k a.pred (fun i => M.evalTerm v (a.args i)) then
    Nat.find h
  else 0

private theorem atomStage_spec {Φ : IndDefSet S} {M : StdModel.{u, v, w, m} S}
    {v : Var → M.Carrier} {a : IndAtom S Var}
    (h : M.IndPredInterp Φ a.pred (fun i => M.evalTerm v (a.args i))) :
    M.IndPredStage Φ (atomStage Φ M v a) a.pred (fun i => M.evalTerm v (a.args i)) ∧
    0 < atomStage Φ M v a := by
  classical
  have hex : ∃ k, M.IndPredStage Φ k a.pred (fun i => M.evalTerm v (a.args i)) :=
    (M.indPredInterp_iff_exists_stage Φ _ _).mp h
  simp only [atomStage, hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex
  refine ⟨hspec, ?_⟩
  cases h0 : Nat.find hex with
  | zero => rw [h0] at hspec; exact False.elim (M.indPredStage_zero Φ _ _ hspec)
  | succ k => omega

private theorem atomStage_le_of_stage {Φ : IndDefSet S} {M : StdModel.{u, v, w, m} S}
    {v : Var → M.Carrier} {a : IndAtom S Var} {k : ℕ}
    (hk : M.IndPredStage Φ k a.pred (fun i => M.evalTerm v (a.args i))) :
    atomStage Φ M v a ≤ k := by
  classical
  have hex : ∃ k', M.IndPredStage Φ k' a.pred (fun i => M.evalTerm v (a.args i)) := ⟨k, hk⟩
  simp only [atomStage, hex, ↓reduceDIte]
  exact Nat.find_min' hex hk

private theorem atomStage_eq_of_args_eq {Φ : IndDefSet S} {M : StdModel.{u, v, w, m} S}
    {v₁ v₂ : Var → M.Carrier} {a b : IndAtom S Var} (hP : a.pred = b.pred)
    (hargs : ∀ i : Fin (S.indArity a.pred),
      M.evalTerm v₁ (a.args i) = M.evalTerm v₂ (b.args (hP ▸ i))) :
    atomStage Φ M v₁ a = atomStage Φ M v₂ b := by
  cases a with
  | mk p₁ args₁ =>
    cases b with
    | mk p₂ args₂ =>
      dsimp at hP
      subst hP
      have hfun : (fun i => M.evalTerm v₁ (args₁ i)) = (fun i => M.evalTerm v₂ (args₂ i)) :=
        funext hargs
      unfold atomStage
      dsimp only
      generalize (fun i => M.evalTerm v₁ (args₁ i)) = f₁ at hfun ⊢
      subst hfun
      rfl

private theorem atomStage_congr [DecidableEq Var] {Φ : IndDefSet S} {M : StdModel.{u, v, w, m} S}
    {v₁ v₂ : Var → M.Carrier} {a : IndAtom S Var}
    (h : ∀ x ∈ a.fv, v₁ x = v₂ x) : atomStage Φ M v₁ a = atomStage Φ M v₂ a := by
  apply atomStage_eq_of_args_eq rfl
  intro i
  apply M.evalTerm_congr
  intro x hx
  exact h x ((IndAtom.mem_fv_iff a x).mpr ⟨i, hx⟩)

private theorem realize_congr_of_seq [DecidableEq Var] {Φ : IndDefSet S}
    {M : StdModel.{u, v, w, m} S}
    {v₁ v₂ : Var → M.Carrier} {e : Sequent S Var} {φ : Formula S Var}
    (hφ : φ ∈ e.ant ∨ φ ∈ e.suc) (hv : ∀ x ∈ e.fv, v₁ x = v₂ x) :
    φ.Realize Φ M v₁ ↔ φ.Realize Φ M v₂ := by
  apply Formula.realize_congr
  intro x hx
  apply hv
  rw [Sequent.mem_fv_iff]
  rcases hφ with h | h
  · exact Or.inl ⟨φ, h, hx⟩
  · exact Or.inr ⟨φ, h, hx⟩

private theorem evalTerm_headArgs_transport {M : StdModel.{u, v, w, m} S} {v : Var → M.Carrier}
    {P : S.IndPred} {u : Fin (S.indArity P) → S.funcLang.Term Var}
    {ρ ρ' : Production S} {vals : Fin ρ.numVars → M.Carrier}
    (hEq : ρ' = ρ) (hρP : ρ.headPred = P) (hP' : ρ'.headPred = P)
    (hhead : ∀ i : Fin (S.indArity P), M.evalTerm vals (ρ.headArgs (hρP ▸ i)) = M.evalTerm v (u i))
    (j : Fin (S.indArity ρ'.headPred)) :
    M.evalTerm (fun m => vals (hEq.symm ▸ m)) (ρ'.headArgs j) = M.evalTerm v (u (hP' ▸ j)) := by
  subst hEq
  cases hρP
  exact hhead j

private theorem falsifies_step [DecidableEq Var] {Φ : IndDefSet S} {M : StdModel.{u, v, w, m} S}
    {r : CLKIDRule S Var} {concl : Sequent S Var} {n : ℕ} {prems : Fin n → Sequent S Var}
    (hval : ValidCLKIDRule Φ r concl prems)
    {v : Var → M.Carrier} (hf : Falsifies Φ M v concl) :
    ∃ (i : Fin n) (v' : Var → M.Carrier),
      Falsifies Φ M v' (prems i) ∧
      (∀ a b prog, CLKIDTraceStep r concl prems i a b prog →
        (prog = false → atomStage Φ M v' b ≤ atomStage Φ M v a) ∧
        (prog = true → atomStage Φ M v' b < atomStage Φ M v a)) := by
  classical
  -- Helper for non-progressing, valuation-preserving rules with `a = b`.
  have trivial_trace : ∀ (i : Fin n) (v' : Var → M.Carrier),
      Falsifies Φ M v' (prems i) →
      (∀ a ∈ concl.antIndAtoms, atomStage Φ M v' a = atomStage Φ M v a) →
      (∀ a b prog, prog = false ∧ a = b ∧ a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms →
        (prog = false → atomStage Φ M v' b ≤ atomStage Φ M v a) ∧
        (prog = true → atomStage Φ M v' b < atomStage Φ M v a)) := by
    intro i v' _ hst a b prog ⟨hp, rfl, ha, _⟩
    refine ⟨fun _ => le_of_eq (hst a ha), fun ht => by rw [hp] at ht; cases ht⟩
  cases r with
  | ax =>
    rcases hval with ⟨_, φ, hφa, hφs⟩
    exact False.elim (hf.2 φ hφs (hf.1 φ hφa))
  | wk =>
    rcases hval with ⟨rfl, hant, hsuc⟩
    refine ⟨⟨0, by omega⟩, v, ⟨fun φ hφ => hf.1 φ (hant hφ), fun ψ hψ => hf.2 ψ (hsuc hψ)⟩, ?_⟩
    exact trivial_trace _ _ ⟨fun φ hφ => hf.1 φ (hant hφ), fun ψ hψ => hf.2 ψ (hsuc hψ)⟩
      (fun _ _ => rfl)
  | cut φ =>
    rcases hval with ⟨rfl, hp0, hp1⟩
    by_cases hφ : φ.Realize Φ M v
    · have hf1 : Falsifies Φ M v (prems ⟨1, by omega⟩) := by
        rw [hp1]
        refine ⟨fun χ hχ => ?_, hf.2⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact hφ
        · exact hf.1 χ hχ'
      exact ⟨⟨1, by omega⟩, v, hf1, trivial_trace _ _ hf1 (fun _ _ => rfl)⟩
    · have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
        rw [hp0]
        refine ⟨hf.1, fun χ hχ => ?_⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact hφ
        · exact hf.2 χ hχ'
      exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | subst θ =>
    rcases hval with ⟨rfl, rfl⟩
    let v' : Var → M.Carrier := fun x => M.evalTerm v (θ x)
    have hf0 : Falsifies Φ M v' (prems ⟨0, by omega⟩) := by
      refine ⟨fun φ hφ => ?_, fun ψ hψ => ?_⟩
      · have h := hf.1 (φ.subst θ) (by rw [Sequent.subst_ant]; exact Finset.mem_image_of_mem _ hφ)
        exact (Formula.realize_subst Φ M v φ θ).mp h
      · intro h
        exact hf.2 (ψ.subst θ) (by rw [Sequent.subst_suc]; exact Finset.mem_image_of_mem _ hψ)
          ((Formula.realize_subst Φ M v ψ θ).mpr h)
    refine ⟨⟨0, by omega⟩, v', hf0, ?_⟩
    rintro a b prog ⟨hp, _, ha_eq, _⟩
    subst ha_eq
    refine ⟨fun _ => ?_, fun ht => by rw [hp] at ht; cases ht⟩
    apply le_of_eq
    apply atomStage_eq_of_args_eq (a := b) (b := b.subst θ) rfl
    intro j
    exact (M.evalTerm_subst v θ (b.args j)).symm
  | notL Γ Δ φ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    have hnot : ¬ φ.Realize Φ M v :=
      (Formula.realize_not Φ M v φ).mp (hf.1 (.not φ) (Finset.mem_insert_self _ _))
    have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨fun χ hχ => hf.1 χ (Finset.mem_insert_of_mem hχ), fun χ hχ => ?_⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact hnot
      · exact hf.2 χ hχ'
    exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | notR Γ Δ φ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    have hnn : ¬ ¬ φ.Realize Φ M v :=
      fun h => hf.2 (.not φ) (Finset.mem_insert_self _ _) ((Formula.realize_not Φ M v φ).mpr h)
    have hφ : φ.Realize Φ M v := Classical.not_not.mp hnn
    have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨fun χ hχ => ?_, fun χ hχ => hf.2 χ (Finset.mem_insert_of_mem hχ)⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact hφ
      · exact hf.1 χ hχ'
    exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | orL Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0, hp1⟩
    have hor : φ.Realize Φ M v ∨ ψ.Realize Φ M v :=
      (Formula.realize_or Φ M v φ ψ).mp (hf.1 (.or φ ψ) (Finset.mem_insert_self _ _))
    rcases hor with hφ | hψ
    · have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
        rw [hp0]
        refine ⟨fun χ hχ => ?_, hf.2⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact hφ
        · exact hf.1 χ (Finset.mem_insert_of_mem hχ')
      exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
    · have hf1 : Falsifies Φ M v (prems ⟨1, by omega⟩) := by
        rw [hp1]
        refine ⟨fun χ hχ => ?_, hf.2⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact hψ
        · exact hf.1 χ (Finset.mem_insert_of_mem hχ')
      exact ⟨⟨1, by omega⟩, v, hf1, trivial_trace _ _ hf1 (fun _ _ => rfl)⟩
  | orR Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    have hnor : ¬ (φ.Realize Φ M v ∨ ψ.Realize Φ M v) :=
      fun h => hf.2 (.or φ ψ) (Finset.mem_insert_self _ _) ((Formula.realize_or Φ M v φ ψ).mpr h)
    have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨hf.1, fun χ hχ => ?_⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact fun h => hnor (Or.inl h)
      · rcases Finset.mem_insert.mp hχ' with rfl | hχ''
        · exact fun h => hnor (Or.inr h)
        · exact hf.2 χ (Finset.mem_insert_of_mem hχ'')
    exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | andL Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    have hand : φ.Realize Φ M v ∧ ψ.Realize Φ M v :=
      (Formula.realize_and Φ M v φ ψ).mp (hf.1 (.and φ ψ) (Finset.mem_insert_self _ _))
    have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨fun χ hχ => ?_, hf.2⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact hand.1
      · rcases Finset.mem_insert.mp hχ' with rfl | hχ''
        · exact hand.2
        · exact hf.1 χ (Finset.mem_insert_of_mem hχ'')
    exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | andR Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0, hp1⟩
    have hnand : ¬ (φ.Realize Φ M v ∧ ψ.Realize Φ M v) :=
      fun h => hf.2 (.and φ ψ) (Finset.mem_insert_self _ _) ((Formula.realize_and Φ M v φ ψ).mpr h)
    by_cases hφ : φ.Realize Φ M v
    · have hψ : ¬ ψ.Realize Φ M v := fun h => hnand ⟨hφ, h⟩
      have hf1 : Falsifies Φ M v (prems ⟨1, by omega⟩) := by
        rw [hp1]
        refine ⟨hf.1, fun χ hχ => ?_⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact hψ
        · exact hf.2 χ (Finset.mem_insert_of_mem hχ')
      exact ⟨⟨1, by omega⟩, v, hf1, trivial_trace _ _ hf1 (fun _ _ => rfl)⟩
    · have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
        rw [hp0]
        refine ⟨hf.1, fun χ hχ => ?_⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact hφ
        · exact hf.2 χ (Finset.mem_insert_of_mem hχ')
      exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | impL Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0, hp1⟩
    have himp : φ.Realize Φ M v → ψ.Realize Φ M v :=
      (Formula.realize_imp Φ M v φ ψ).mp (hf.1 (.imp φ ψ) (Finset.mem_insert_self _ _))
    by_cases hφ : φ.Realize Φ M v
    · have hf1 : Falsifies Φ M v (prems ⟨1, by omega⟩) := by
        rw [hp1]
        refine ⟨fun χ hχ => ?_, hf.2⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact himp hφ
        · exact hf.1 χ (Finset.mem_insert_of_mem hχ')
      exact ⟨⟨1, by omega⟩, v, hf1, trivial_trace _ _ hf1 (fun _ _ => rfl)⟩
    · have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
        rw [hp0]
        refine ⟨fun χ hχ => hf.1 χ (Finset.mem_insert_of_mem hχ), fun χ hχ => ?_⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact hφ
        · exact hf.2 χ hχ'
      exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | impR Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    have hnimp : ¬ (φ.Realize Φ M v → ψ.Realize Φ M v) :=
      fun h => hf.2 (.imp φ ψ) (Finset.mem_insert_self _ _) ((Formula.realize_imp Φ M v φ ψ).mpr h)
    have hφ : φ.Realize Φ M v := Classical.byContradiction fun h => hnimp fun h' => absurd h' h
    have hψ : ¬ ψ.Realize Φ M v := fun h => hnimp fun _ => h
    have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨fun χ hχ => ?_, fun χ hχ => ?_⟩
      · rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact hφ
        · exact hf.1 χ hχ'
      · rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · exact hψ
        · exact hf.2 χ (Finset.mem_insert_of_mem hχ')
    exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | allL Γ Δ φ t =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    have hall : ∀ d : M.Carrier, φ.Realize Φ M v (Fin.cons d Fin.elim0) :=
      (Formula.realize_all_iff Φ M v φ).mp (hf.1 (.all φ) (Finset.mem_insert_self _ _))
    have hinst : Formula.Realize Φ M v (φ.instantiate t) :=
      (Formula.realize_instantiate Φ M v φ t).mpr (hall (M.evalTerm v t))
    have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨fun χ hχ => ?_, hf.2⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact hinst
      · exact hf.1 χ (Finset.mem_insert_of_mem hχ')
    exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | allR Γ Δ φ y =>
    rcases hval with ⟨rfl, rfl, hy, hp0⟩
    have hnall : ¬ ∀ d : M.Carrier, φ.Realize Φ M v (Fin.cons d Fin.elim0) :=
      fun h => hf.2 (.all φ) (Finset.mem_insert_self _ _) ((Formula.realize_all_iff Φ M v φ).mpr h)
    push Not at hnall
    rcases hnall with ⟨d, hd⟩
    let v' : Var → M.Carrier := Function.update v y d
    have hv' : ∀ x ∈ (⟨Γ, insert (.all φ) Δ⟩ : Sequent S Var).fv, v' x = v x := by
      intro x hx
      have hne : x ≠ y := fun h => hy (h ▸ hx)
      exact Function.update_of_ne hne d v
    have hinst : ¬ Formula.Realize Φ M v' (φ.instantiate (.var y)) := by
      rw [Formula.realize_instantiate]
      have hvaly : M.evalTerm v' (.var y) = d := by simp [v']
      rw [hvaly]
      have hφcongr : φ.Realize Φ M v' (Fin.cons d Fin.elim0) ↔
          φ.Realize Φ M v (Fin.cons d Fin.elim0) := by
        apply BoundedFormula.realize_congr
        intro x hx
        exact hv' x ((Sequent.mem_fv_iff _ _).mpr
          (Or.inr ⟨.all φ, Finset.mem_insert_self _ _, hx⟩))
      exact fun h => hd (hφcongr.mp h)
    have hf0 : Falsifies Φ M v' (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨fun χ hχ =>
        (realize_congr_of_seq (e := ⟨Γ, insert (.all φ) Δ⟩) (Or.inl hχ) hv').mpr (hf.1 χ hχ),
        fun χ hχ => ?_⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact hinst
      · exact fun h => hf.2 χ (Finset.mem_insert_of_mem hχ')
          ((realize_congr_of_seq (e := ⟨Γ, insert (.all φ) Δ⟩)
            (Or.inr (Finset.mem_insert_of_mem hχ')) hv').mp h)
    refine ⟨⟨0, by omega⟩, v', hf0, trivial_trace _ _ hf0 ?_⟩
    intro a ha
    apply atomStage_congr
    intro x hx
    exact hv' x ((Sequent.mem_fv_iff _ _).mpr
      (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
        by rwa [BoundedFormula.ofIndAtom_fv]⟩))
  | exL Γ Δ φ y =>
    rcases hval with ⟨rfl, rfl, hy, hp0⟩
    have hex : ∃ d : M.Carrier, φ.Realize Φ M v (Fin.cons d Fin.elim0) :=
      (Formula.realize_ex_iff Φ M v φ).mp (hf.1 (.ex φ) (Finset.mem_insert_self _ _))
    rcases hex with ⟨d, hd⟩
    let v' : Var → M.Carrier := Function.update v y d
    have hv' : ∀ x ∈ (⟨insert (.ex φ) Γ, Δ⟩ : Sequent S Var).fv, v' x = v x := by
      intro x hx
      have hne : x ≠ y := fun h => hy (h ▸ hx)
      exact Function.update_of_ne hne d v
    have hinst : Formula.Realize Φ M v' (φ.instantiate (.var y)) := by
      rw [Formula.realize_instantiate]
      have hvaly : M.evalTerm v' (.var y) = d := by simp [v']
      rw [hvaly]
      have hφcongr : φ.Realize Φ M v' (Fin.cons d Fin.elim0) ↔
          φ.Realize Φ M v (Fin.cons d Fin.elim0) := by
        apply BoundedFormula.realize_congr
        intro x hx
        exact hv' x ((Sequent.mem_fv_iff _ _).mpr
          (Or.inl ⟨.ex φ, Finset.mem_insert_self _ _, hx⟩))
      exact hφcongr.mpr hd
    have hf0 : Falsifies Φ M v' (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨fun χ hχ => ?_, fun χ hχ => fun h =>
        hf.2 χ hχ ((realize_congr_of_seq (e := ⟨insert (.ex φ) Γ, Δ⟩) (Or.inr hχ) hv').mp h)⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact hinst
      · exact (realize_congr_of_seq (e := ⟨insert (.ex φ) Γ, Δ⟩)
          (Or.inl (Finset.mem_insert_of_mem hχ')) hv').mpr
          (hf.1 χ (Finset.mem_insert_of_mem hχ'))
    refine ⟨⟨0, by omega⟩, v', hf0, trivial_trace _ _ hf0 ?_⟩
    intro a ha
    apply atomStage_congr
    intro x hx
    exact hv' x ((Sequent.mem_fv_iff _ _).mpr
      (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
        by rwa [BoundedFormula.ofIndAtom_fv]⟩))
  | exR Γ Δ φ t =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    have hnex : ¬ ∃ d : M.Carrier, φ.Realize Φ M v (Fin.cons d Fin.elim0) :=
      fun h => hf.2 (.ex φ) (Finset.mem_insert_self _ _) ((Formula.realize_ex_iff Φ M v φ).mpr h)
    have hinst : ¬ Formula.Realize Φ M v (φ.instantiate t) := by
      intro h
      exact hnex ⟨M.evalTerm v t, (Formula.realize_instantiate Φ M v φ t).mp h⟩
    have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨hf.1, fun χ hχ => ?_⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact hinst
      · exact hf.2 χ (Finset.mem_insert_of_mem hχ')
    exact ⟨⟨0, by omega⟩, v, hf0, trivial_trace _ _ hf0 (fun _ _ => rfl)⟩
  | eqL Γ Δ x y t u =>
    rcases hval with ⟨rfl, hxy, rfl, hp0⟩
    have htu : M.evalTerm v t = M.evalTerm v u :=
      (Formula.realize_eqTerm Φ M v t u).mp
        (hf.1 (Formula.eqTerm t u) (Finset.mem_insert_self _ _))
    have hswap : ∀ z : Var,
        M.evalTerm v (swapSubst x y t u z) = M.evalTerm v (swapSubst x y u t z) := by
      intro z
      by_cases hzy : z = y
      · subst hzy; rw [swapSubst_apply_y, swapSubst_apply_y]; exact htu.symm
      · by_cases hzx : z = x
        · subst hzx; rw [swapSubst_apply_x hxy, swapSubst_apply_x hxy]; exact htu
        · rw [swapSubst_apply_other hzx hzy, swapSubst_apply_other hzx hzy]
    have hreal : ∀ χ : Formula S Var,
        Formula.Realize Φ M v (χ.subst (swapSubst x y u t)) ↔
          Formula.Realize Φ M v (χ.subst (swapSubst x y t u)) := by
      intro χ
      rw [Formula.realize_subst, Formula.realize_subst]
      have hfun : (fun z => M.evalTerm v (swapSubst x y u t z)) =
          fun z => M.evalTerm v (swapSubst x y t u z) :=
        funext fun z => (hswap z).symm
      rw [hfun]
    have hf0 : Falsifies Φ M v (prems ⟨0, by omega⟩) := by
      rw [hp0]
      refine ⟨fun χ hχ => ?_, fun χ hχ => ?_⟩
      · rcases Finset.mem_image.mp hχ with ⟨χ₀, hχ₀, rfl⟩
        exact (hreal χ₀).mpr (hf.1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hχ₀)))
      · rcases Finset.mem_image.mp hχ with ⟨χ₀, hχ₀, rfl⟩
        intro h
        exact hf.2 _ (Finset.mem_image_of_mem _ hχ₀) ((hreal χ₀).mp h)
    refine ⟨⟨0, by omega⟩, v, hf0, ?_⟩
    rintro a b prog ⟨hp, a₀, _, ha_eq, hb_eq, _, _⟩
    subst ha_eq; subst hb_eq
    refine ⟨fun _ => ?_, fun ht => by rw [hp] at ht; cases ht⟩
    apply le_of_eq
    rw [IndAtom.subst_mk, IndAtom.subst_mk]
    refine atomStage_eq_of_args_eq rfl fun j => ?_
    rw [M.evalTerm_subst, M.evalTerm_subst]
    congr 1; exact funext fun z => (hswap z).symm
  | eqR t =>
    rcases hval with ⟨_, heq⟩
    exact False.elim (hf.2 (Formula.eqTerm t t) heq ((Formula.realize_eqTerm Φ M v t t).mpr rfl))
  | ul Γ Δ P u prods ys =>
    rcases hval with ⟨rfl, rfl, _, hprods, hcases⟩
    have hPu : M.IndPredInterp Φ P (fun j => M.evalTerm v (u j)) :=
      (Formula.realize_ofIndAtom Φ M v ⟨P, u⟩).mp
        (hf.1 (Formula.ofIndAtom ⟨P, u⟩) (Finset.mem_insert_self _ _))
    have ⟨hst, hpos⟩ := atomStage_spec (Φ := Φ) (M := M) (v := v) (a := ⟨P, u⟩) hPu
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hk, M.indPredStage_succ_iff, M.prodStep_iff] at hst
    rcases hst with ⟨ρ, hρΦ, hρP, vals, hhead, hord, hind⟩
    have hρmem : ρ ∈ prods := (hprods ρ).mpr ⟨hρΦ, hρP⟩
    rcases List.mem_iff_getElem.mp hρmem with ⟨idx, hidx, hget⟩
    let iFin : Fin prods.length := ⟨idx, hidx⟩
    rcases hcases iFin with ⟨hPi, hinj, hfresh, hprem⟩
    -- Build `v'` agreeing with `v` outside `range (ys iFin)` and mapping `ys iFin j ↦ vals j`.
    let v' : Var → M.Carrier := fun x =>
      if h : ∃ j : Fin (prods[iFin.val]).numVars, ys iFin j = x then
        vals (hget.symm ▸ Classical.choose h)
      else v x
    have hv'_ys : ∀ j : Fin (prods[iFin.val]).numVars,
        v' (ys iFin j) = vals (hget.symm ▸ j) := by
      intro j
      have hex : ∃ j' : Fin (prods[iFin.val]).numVars, ys iFin j' = ys iFin j := ⟨j, rfl⟩
      simp only [v', hex, ↓reduceDIte]
      have hcho : Classical.choose hex = j := hinj (Classical.choose_spec hex)
      rw [hcho]
    have hv'_concl : ∀ x ∈ (⟨insert (Formula.ofIndAtom ⟨P, u⟩) Γ, Δ⟩ : Sequent S Var).fv,
        v' x = v x := by
      intro x hx
      have hnex : ¬ ∃ j : Fin (prods[iFin.val]).numVars, ys iFin j = x := by
        rintro ⟨j, rfl⟩
        exact hfresh j hx
      simp only [v', hnex, ↓reduceDIte]
    have hv'_eval : ∀ (t : S.funcLang.Term (Fin (prods[iFin.val]).numVars)),
        M.evalTerm v' (t.subst fun j => .var (ys iFin j)) =
          M.evalTerm (fun j => vals (hget.symm ▸ j)) t := by
      intro t
      rw [M.evalTerm_subst]
      congr 1; funext j; simp [hv'_ys]
    have hfi : Falsifies Φ M v' (prems iFin) := by
      rw [hprem]
      refine ⟨fun χ hχ => ?_, fun ψ hψ => fun h =>
        hf.2 ψ hψ ((realize_congr_of_seq
          (e := ⟨insert (Formula.ofIndAtom ⟨P, u⟩) Γ, Δ⟩) (Or.inr hψ) hv'_concl).mp h)⟩
      unfold ulCaseAnt at hχ
      simp only [Finset.mem_union, List.mem_toFinset] at hχ
      rcases hχ with ((hΓ | heqs) | hords) | hinds
      · exact (realize_congr_of_seq
          (e := ⟨insert (Formula.ofIndAtom ⟨P, u⟩) Γ, Δ⟩)
          (Or.inl (Finset.mem_insert_of_mem hΓ)) hv'_concl).mpr
          (hf.1 χ (Finset.mem_insert_of_mem hΓ))
      · rcases (Production.mem_ulEqFormulas_iff ..).mp heqs with ⟨j, rfl⟩
        rw [Formula.realize_eqTerm]
        have hu_eq : M.evalTerm v' (u (hPi ▸ j)) = M.evalTerm v (u (hPi ▸ j)) := by
          apply M.evalTerm_congr
          intro x hx
          apply hv'_concl
          rw [Sequent.mem_fv_iff]
          refine Or.inl ⟨Formula.ofIndAtom ⟨P, u⟩, Finset.mem_insert_self _ _, ?_⟩
          rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
          dsimp only
          exact ⟨hPi ▸ j, hx⟩
        rw [hu_eq, Production.instHeadArgs_apply, hv'_eval]
        exact (evalTerm_headArgs_transport hget hρP hPi hhead j).symm
      · rcases (Production.mem_instOrdPrems_iff ..).mp hords with ⟨q, hq, rfl⟩
        rw [Formula.realize_ofOrdAtom]
        have hord' : ∀ (ρ' : Production S) (hEq : ρ' = ρ) (q' : OrdAtom S (Fin ρ'.numVars)),
            q' ∈ ρ'.ordPrems →
            M.ordInterp q'.pred (fun j =>
              M.evalTerm (fun m => vals (hEq.symm ▸ m)) (q'.args j)) := by
          rintro _ rfl q' hq'
          exact hord q' hq'
        have hfun : (fun j => M.evalTerm v' ((q.args j).subst fun m => .var (ys iFin m))) =
            fun j => M.evalTerm (fun m => vals (hget.symm ▸ m)) (q.args j) :=
          funext fun j => hv'_eval (q.args j)
        rw [hfun]
        exact hord' (prods[iFin.val]) hget q hq
      · rcases (Production.mem_instIndPrems_iff ..).mp hinds with ⟨a, ha, rfl⟩
        rcases (Production.mem_instIndPremsAtoms_iff ..).mp ha with ⟨p, hp, rfl⟩
        rw [Formula.realize_ofIndAtom]
        have hind' : ∀ (ρ' : Production S) (hEq : ρ' = ρ) (p' : IndAtom S (Fin ρ'.numVars)),
            p' ∈ ρ'.indPrems →
            M.IndPredStage Φ k p'.pred (fun j =>
              M.evalTerm (fun m => vals (hEq.symm ▸ m)) (p'.args j)) := by
          rintro _ rfl p' hp'
          exact hind p' hp'
        have hfun : (fun j => M.evalTerm v' ((p.args j).subst fun m => .var (ys iFin m))) =
            fun j => M.evalTerm (fun m => vals (hget.symm ▸ m)) (p.args j) :=
          funext fun j => hv'_eval (p.args j)
        rw [hfun]
        exact (M.indPredInterp_iff_exists_stage Φ _ _).mpr ⟨k, hind' (prods[iFin.val]) hget p hp⟩
    refine ⟨iFin, v', hfi, ?_⟩
    intro a b prog htr
    rcases htr with ⟨hp, rfl, haΓ, _, _⟩ | ⟨hp, ha_eq, _, _, hi', hb⟩
    · refine ⟨fun _ => le_of_eq ?_, fun ht => by rw [hp] at ht; cases ht⟩
      apply atomStage_congr
      intro x hx
      exact hv'_concl x ((Sequent.mem_fv_iff _ _).mpr
        (Or.inl ⟨Formula.ofIndAtom a, Finset.mem_insert_of_mem haΓ,
          by rwa [BoundedFormula.ofIndAtom_fv]⟩))
    · subst ha_eq
      refine ⟨fun hf' => (by rw [hp] at hf'; cases hf'), fun _ => ?_⟩
      rcases (Production.mem_instIndPremsAtoms_iff ..).mp hb with ⟨p, hp', rfl⟩
      have hind' : ∀ (ρ' : Production S) (hEq : ρ' = ρ) (p' : IndAtom S (Fin ρ'.numVars)),
          p' ∈ ρ'.indPrems →
          M.IndPredStage Φ k p'.pred (fun j =>
            M.evalTerm (fun m => vals (hEq.symm ▸ m)) (p'.args j)) := by
        rintro _ rfl p' hp''
        exact hind p' hp''
      have hstage_b : M.IndPredStage Φ k p.pred
          (fun j => M.evalTerm v' ((p.args j).subst fun m => .var (ys iFin m))) := by
        have hfun : (fun j => M.evalTerm v' ((p.args j).subst fun m => .var (ys iFin m))) =
            fun j => M.evalTerm (fun m => vals (hget.symm ▸ m)) (p.args j) :=
          funext fun j => hv'_eval (p.args j)
        rw [hfun]
        exact hind' (prods[iFin.val]) hget p hp'
      have hle : atomStage Φ M v'
          ⟨p.pred, fun j => (p.args j).subst fun m => .var (ys ⟨iFin.val, hi'⟩ m)⟩ ≤ k :=
        atomStage_le_of_stage hstage_b
      omega
  | ur Γ Δ ρ us =>
    rcases hval with ⟨rfl, hρΦ, rfl, hprems⟩
    have hnP : ¬ M.IndPredInterp Φ ρ.headPred (fun j => M.evalTerm v (ρ.instHeadArgs us j)) :=
      fun h => hf.2 (Formula.ofIndAtom ⟨ρ.headPred, ρ.instHeadArgs us⟩)
        (Finset.mem_insert_self _ _) ((Formula.realize_ofIndAtom Φ M v _).mpr h)
    have hfail : ∃ i : Fin (ρ.ordPrems.length + ρ.indPrems.length),
        ¬ (urPremFormula ρ us i).Realize Φ M v := by
      by_contra hall
      push Not at hall
      apply hnP
      rw [StdModel.indPredInterp_iff_step, M.prodStep_iff]
      refine ⟨ρ, hρΦ, rfl, fun k => M.evalTerm v (us k), ?_, ?_, ?_⟩
      · intro j
        rw [Production.instHeadArgs_apply]
        exact (M.evalTerm_subst v us (ρ.headArgs j)).symm
      · intro q hq
        rcases List.mem_iff_getElem.mp hq with ⟨idx, hidx, hqeq⟩
        have hlt : idx < ρ.ordPrems.length + ρ.indPrems.length := by omega
        have hreal := hall ⟨idx, hlt⟩
        have hform : urPremFormula ρ us ⟨idx, hlt⟩ =
            Formula.ofOrdAtom ⟨q.pred, fun j => (q.args j).subst us⟩ := by
          unfold urPremFormula
          have hordlen : idx < (ρ.instOrdPrems us).length := by
            rw [Production.instOrdPrems_length]; exact hidx
          rw [List.getElem_append_left hordlen, Production.instOrdPrems_getElem _ _ idx hidx]
          cases hqeq
          rfl
        rw [hform, Formula.realize_ofOrdAtom] at hreal
        have hfun : (fun j => M.evalTerm (fun k => M.evalTerm v (us k)) (q.args j)) =
            fun j => M.evalTerm v ((q.args j).subst us) :=
          funext fun j => (M.evalTerm_subst v us (q.args j)).symm
        rwa [hfun]
      · intro p hp
        rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, hpeq⟩
        have hlt : ρ.ordPrems.length + idx < ρ.ordPrems.length + ρ.indPrems.length := by omega
        have hreal := hall ⟨ρ.ordPrems.length + idx, hlt⟩
        have hform : urPremFormula ρ us ⟨ρ.ordPrems.length + idx, hlt⟩ =
            Formula.ofIndAtom ⟨p.pred, fun j => (p.args j).subst us⟩ := by
          unfold urPremFormula
          have hordlen : (ρ.instOrdPrems us).length = ρ.ordPrems.length :=
            Production.instOrdPrems_length ρ us
          have hge : (ρ.instOrdPrems us).length ≤ ρ.ordPrems.length + idx := by omega
          rw [List.getElem_append_right hge]
          have hsub : ρ.ordPrems.length + idx - (ρ.instOrdPrems us).length = idx := by omega
          simp only [hsub, Production.instIndPrems_getElem _ _ idx hidx]
          cases hpeq
          rfl
        rw [hform, Formula.realize_ofIndAtom] at hreal
        have hfun : (fun j => M.evalTerm (fun k => M.evalTerm v (us k)) (p.args j)) =
            fun j => M.evalTerm v ((p.args j).subst us) :=
          funext fun j => (M.evalTerm_subst v us (p.args j)).symm
        rwa [hfun]
    rcases hfail with ⟨i, hi⟩
    have hfi : Falsifies Φ M v (prems i) := by
      rw [hprems i]
      refine ⟨hf.1, fun χ hχ => ?_⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact hi
      · exact hf.2 χ (Finset.mem_insert_of_mem hχ')
    exact ⟨i, v, hfi, trivial_trace _ _ hfi (fun _ _ => rfl)⟩

/-- No infinite sequence of natural numbers can be non-increasing and strictly decreasing
infinitely often. -/
private theorem not_inf_strict_descent (f : ℕ → ℕ)
    (hmono : ∀ k, f (k + 1) ≤ f k)
    (hinf : ∀ N, ∃ k ≥ N, f (k + 1) < f k) : False := by
  have hle : ∀ a b, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | step _ ih => exact le_trans (hmono _) ih
  have hdrop : ∀ n, ∃ k, f k + n ≤ f 0 := by
    intro n
    induction n with
    | zero => exact ⟨0, le_refl _⟩
    | succ n ih =>
      rcases ih with ⟨k, hk⟩
      rcases hinf k with ⟨k', hk'ge, hk'lt⟩
      have h1 : f k' ≤ f k := hle k k' hk'ge
      exact ⟨k' + 1, by omega⟩
  rcases hdrop (f 0 + 1) with ⟨k, hk⟩
  omega

/-- **Theorem 1** (Soundness of `LKID^ω`, `main.tex:443-445`):
If `P` is a proof of `LKID^ω`, then every sequent occurring at a valid node of `P` is valid in
every standard model. -/
theorem lkid_omega_sound [DecidableEq Var] (Φ : IndDefSet S)
    (P : InfProof (clkidSystem (Var := Var) Φ))
    (p : List ℕ) (hp : P.pre.valid p) :
    Sequent.Valid.{u, v, w, z, m} Φ (P.pre.seq p hp) := by
  let e0 : Sequent S Var := P.pre.seq p hp
  change Sequent.Valid.{u, v, w, z, m} Φ e0
  rw [Sequent.valid_iff]
  intro M v hant
  by_contra hnsuc
  push Not at hnsuc
  have hf0 : Falsifies Φ M v (P.pre.seq p hp) := ⟨hant, hnsuc⟩
  -- Build an infinite falsifying path together with valuations and rank-descent invariants.
  let State := { st : List ℕ × (Var → M.Carrier) //
    ∃ h : P.pre.valid st.1, Falsifies Φ M st.2 (P.pre.seq st.1 h) }
  have hstep : ∀ st : State,
      ∃ (d : ℕ) (hd : d < P.pre.arity st.1.1 st.2.choose) (v' : Var → M.Carrier),
        Falsifies Φ M v' (P.pre.seq (st.1.1 ++ [d])
          ((P.pre.valid_child st.1.1 st.2.choose d).2 hd)) ∧
        (∀ a b prog,
          CLKIDTraceStep (P.pre.rule st.1.1 st.2.choose) (P.pre.seq st.1.1 st.2.choose)
            (P.pre.prems st.1.1 st.2.choose) ⟨d, hd⟩ a b prog →
          (prog = false → atomStage Φ M v' b ≤ atomStage Φ M st.1.2 a) ∧
          (prog = true → atomStage Φ M v' b < atomStage Φ M st.1.2 a)) := by
    intro st
    have hrv : ValidCLKIDRule Φ (P.pre.rule st.1.1 st.2.choose) (P.pre.seq st.1.1 st.2.choose)
        (fun i => P.pre.seq (st.1.1 ++ [i.val])
          ((P.pre.valid_child st.1.1 st.2.choose i.val).2 i.isLt)) :=
      (clkidSystem_validRule (Var := Var) Φ _ _ _) ▸ P.pre.rule_valid st.1.1 st.2.choose
    rcases falsifies_step hrv st.2.choose_spec with ⟨i, v', hfi, htr⟩
    have hprems_eq : P.pre.prems st.1.1 st.2.choose =
        fun j : Fin (P.pre.arity st.1.1 st.2.choose) =>
          P.pre.seq (st.1.1 ++ [j.val]) ((P.pre.valid_child st.1.1 st.2.choose j.val).2 j.isLt) :=
      funext fun j => InfPreProof.prems_apply P.pre st.1.1 st.2.choose j
    refine ⟨i.val, i.isLt, v', hfi, ?_⟩
    rw [hprems_eq]
    exact htr
  let nextDir (st : State) : ℕ := Classical.choose (hstep st)
  have nextDir_lt (st : State) : nextDir st < P.pre.arity st.1.1 st.2.choose :=
    Classical.choose (Classical.choose_spec (hstep st))
  let nextVal (st : State) : Var → M.Carrier :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep st)))
  have nextSpec (st : State) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep st)))
  let nextState (st : State) : State :=
    ⟨(st.1.1 ++ [nextDir st], nextVal st),
      ⟨(P.pre.valid_child st.1.1 st.2.choose (nextDir st)).2 (nextDir_lt st),
        (nextSpec st).1⟩⟩
  let seqState : ℕ → State :=
    Nat.rec ⟨(p, v), ⟨hp, hf0⟩⟩ (fun _ st => nextState st)
  let π : P.pre.InfPath :=
    { node := fun k => (seqState k).1.1
      valid := fun k => (seqState k).2.choose
      dir := fun k => nextDir (seqState k)
      dir_lt := fun k => nextDir_lt (seqState k)
      step := fun _ => rfl }
  rcases (InfPreProof.hasInfProgressingTrace_iff _ _).mp
      ((InfPreProof.globalTraceCondition_iff _).mp P.gtc π) with ⟨j, C, prog, htrace, hinf⟩
  let rk : ℕ → ℕ := fun k => atomStage Φ M (seqState (j + k)).1.2 (C k)
  have hmono : ∀ k, rk (k + 1) ≤ rk k := by
    intro k
    have htr := (nextSpec (seqState (j + k))).2 (C k) (C (k + 1)) (prog k) (htrace k)
    cases hp : prog k with
    | false => exact htr.1 hp
    | true => exact le_of_lt (htr.2 hp)
  have hstrict : ∀ N, ∃ k ≥ N, rk (k + 1) < rk k := by
    intro N
    rcases hinf N with ⟨k, hkN, hpk⟩
    have htr := (nextSpec (seqState (j + k))).2 (C k) (C (k + 1)) (prog k) (htrace k)
    exact ⟨k, hkN, htr.2 hpk⟩
  exact not_inf_strict_descent rk hmono hstrict

/-- Soundness of `CLKID^ω` (`main.tex:463`): the conclusion of any cyclic proof in `CLKID^ω` is
valid in every standard model (derived via Lemma 2 / `unfoldProof` and Theorem 1). -/
theorem clkid_sound [DecidableEq Var] (Φ : IndDefSet S)
    (P : CyclicProof (clkidSystem (Var := Var) Φ)) :
    Sequent.Valid.{u, v, w, z, m} Φ P.pre.conclusion := by
  rcases unfold_cyclic_to_inf P with ⟨Pω, _, hconcl, _⟩
  rw [← hconcl, InfPreProof.conclusion_eq]
  exact lkid_omega_sound.{u, v, w, z, m} Φ Pω [] Pω.pre.valid_root

end Soundness

end Papers.arxiv_2510_14749
