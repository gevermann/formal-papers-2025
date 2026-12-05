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

public import Papers.arxiv_2510_14749.CompositeElim
public import Papers.arxiv_2510_14749.OtherSystems
public import Papers.arxiv_2510_14749.CSL

/-!
# Worked Examples, Non-Vacuity Witnesses, and Formalization-Note Counterexamples

This module formalizes Examples 1–3 from Kenji Saotome and Koji Nakazawa,
*Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`), provides
concrete non-vacuity witnesses for the main theorems across `CLKID^ω`, `CLKID_- + (fresh L)`, and
`CSL^ω`, and provides compiling soundness counterexamples for the two typographical rule prints
noted in `Papers/arxiv_2510_14749/README.md` (`## Formalization Notes`):

* **Example 1 (`main.tex:305-314`)**: Inductive definitions `neoPhi` for natural (`N`), even (`E`),
  and odd (`O`) numbers (`N(0)`, `N(sx) ← N(x)`, `E(0)`, `E(sx) ← O(x)`, `O(sx) ← E(x)`).
* **Example 3 (`ex: proof NEO cycle`, Fig. 1, `main.tex:136-163, 465-470`)**: Concrete cut-free
  `CLKID^ω` cyclic proof `neo_exists_cyclicProof` of `N(x) ⊢ E(x) ∨ O(x)` using atomic `(Subst)`.
* **Example 2 (`ex: proof NEO inf`, Fig. 2, `main.tex:427-433`)**: Infinitary `LKID^ω` unfolding
  `neo_exists_infProof`, witnessing Lemma 2 and Theorem 1 (`neoTarget_valid`).
* **Theorems 2–4 & `CLKID_- + (fresh L)` witnesses**: `neo_provable_without_subst_cutFree`
  (`main.tex:226-230`) and `neo_provable_clkidFresh_without_subst`.
* **Theorem 5 (`CSL^ω`) witness**: Concrete cyclic proof `ls_exists_cyclicProof` of
  `ls(x, y) ⊢ ls(x, y)` using `(UL)`, `(UR)`, `(Frame)`, `(Axiom)`, and `(Subst)`, yielding
  `ls_provable_without_subst_cutFree`.
* **Formalization-note counterexamples**: `printed_notR_unsound` (`main.tex:338`) and
  `printed_impR_unsound` (`main.tex:355-356`).
-/

namespace Papers.arxiv_2510_14749

open FirstOrder (Language)
open FirstOrder.Language (Term)

public section

/-! ### Examples 1–3: Natural, Even, and Odd Numbers (`N`, `E`, `O`) -/

section NEOExample

/-- Signature for Examples 1–3 (`main.tex:305-314`): constant `0`, unary successor `s`, and three
unary inductive predicates `N`, `E`, `O` (reusing `RemarkPred`). -/
@[expose]
def neoSig : FOLIDSignature.{0, 0, 0} where
  Func
    | 0 => Unit
    | 1 => Unit
    | _ => PEmpty
  OrdPred := PEmpty
  ordArity := PEmpty.elim
  IndPred := RemarkPred
  indArity _ := 1

/-- Constant `0` in `neoSig`. -/
@[expose]
def neoZero {α : Type*} : neoSig.funcLang.Term α := .func (l := 0) () Fin.elim0

/-- Successor `s(t)` in `neoSig`. -/
@[expose]
def neoSucc {α : Type*} (t : neoSig.funcLang.Term α) : neoSig.funcLang.Term α :=
  .func (l := 1) () ![t]

/-- Inductive atom `P(t)` in `neoSig`. -/
@[expose]
def neoAtom (P : RemarkPred) (t : neoSig.funcLang.Term ℕ) : IndAtom neoSig ℕ :=
  ⟨P, fun _ => t⟩

/-- Formula `P(t)` in `neoSig`. -/
@[expose]
def neoForm (P : RemarkPred) (t : neoSig.funcLang.Term ℕ) : Formula neoSig ℕ :=
  Formula.ofIndAtom (neoAtom P t)

/-- Production `N(0) ←` (Example 1, `main.tex:308`). -/
@[expose]
def prodN0 : Production neoSig where
  numVars := 0
  headPred := .N
  headArgs := fun _ => neoZero
  ordPrems := []
  indPrems := []

/-- Production `N(s(x)) ← N(x)` (Example 1, `main.tex:309`). -/
@[expose]
def prodNs : Production neoSig where
  numVars := 1
  headPred := .N
  headArgs := fun _ => neoSucc (.var 0)
  ordPrems := []
  indPrems := [⟨.N, fun _ => .var 0⟩]

/-- Production `E(0) ←` (Example 1, `main.tex:310`). -/
@[expose]
def prodE0 : Production neoSig where
  numVars := 0
  headPred := .E
  headArgs := fun _ => neoZero
  ordPrems := []
  indPrems := []

/-- Production `E(s(x)) ← O(x)` (Example 1, `main.tex:311`). -/
@[expose]
def prodEs : Production neoSig where
  numVars := 1
  headPred := .E
  headArgs := fun _ => neoSucc (.var 0)
  ordPrems := []
  indPrems := [⟨.O, fun _ => .var 0⟩]

/-- Production `O(s(x)) ← E(x)` (Example 1, `main.tex:312`). -/
@[expose]
def prodOs : Production neoSig where
  numVars := 1
  headPred := .O
  headArgs := fun _ => neoSucc (.var 0)
  ordPrems := []
  indPrems := [⟨.E, fun _ => .var 0⟩]

/-- **Example 1 (`main.tex:305-314`)**: Inductive definition set for `N`, `E`, `O`. -/
@[expose]
noncomputable def neoPhi : IndDefSet neoSig := by
  classical exact {prodN0, prodNs, prodE0, prodEs, prodOs}

/-- Target sequent `N(x) ⊢ E(x) ∨ O(x)` of Examples 2–3 and Figure 1 (`main.tex:141`). -/
@[expose]
noncomputable def neoTarget : Sequent neoSig ℕ := by
  classical exact ⟨{neoForm .N (.var 0)}, {.or (neoForm .E (.var 0)) (neoForm .O (.var 0))}⟩

private theorem neoZero_subst {α β : Type*} (σ : α → neoSig.funcLang.Term β) :
    (neoZero : neoSig.funcLang.Term α).subst σ = neoZero := by
  unfold neoZero
  simp only [Term.subst]
  congr 1; funext i; exact Fin.elim0 i

private theorem neoSucc_subst {α β : Type*} (t : neoSig.funcLang.Term α)
    (σ : α → neoSig.funcLang.Term β) :
    (neoSucc t).subst σ = neoSucc (t.subst σ) := by
  unfold neoSucc
  simp only [Term.subst]
  congr 1; funext i
  have hi : i = (0 : Fin 1) := Fin.ext (by have := i.isLt; omega)
  rw [hi]; rfl

private theorem neoAtom_subst (P : RemarkPred) (t : neoSig.funcLang.Term ℕ)
    (θ : Subst neoSig.funcLang ℕ) :
    (neoAtom P t).subst θ = neoAtom P (t.subst θ) := by
  rfl

private theorem neoForm_subst (P : RemarkPred) (t : neoSig.funcLang.Term ℕ)
    (θ : Subst neoSig.funcLang ℕ) :
    (neoForm P t).subst θ = neoForm P (t.subst θ) := by
  unfold neoForm
  rw [BoundedFormula.ofIndAtom_subst, neoAtom_subst]

private theorem neoProd_ne : prodN0 ≠ prodNs := by
  intro h; have := congrArg Production.numVars h; simp [prodN0, prodNs] at this

private theorem neoPhi_N_iff (ρ : Production neoSig) :
    ρ ∈ [prodN0, prodNs] ↔ ρ ∈ neoPhi ∧ ρ.headPred = .N := by
  classical
  simp only [List.mem_cons, List.not_mem_nil, or_false, neoPhi, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), rfl⟩
  · rintro ⟨rfl | rfl | rfl | rfl | rfl, hP⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases hP
    · cases hP
    · cases hP

/-- **Example 3 (`ex: proof NEO cycle`, Fig. 1, `main.tex:136-163, 465-470`)**:
There exists a concrete cut-free `CLKID^ω` cyclic proof of `N(x) ⊢ E(x) ∨ O(x)` using only the
atomic substitution `[y/x]`. -/
theorem neo_exists_cyclicProof :
    ∃ P : CyclicProof (clkidSystem (Var := ℕ) neoPhi),
      P.pre.conclusion = neoTarget ∧
      P.pre.AllSubstAtomic ∧
      CLKIDRuleKind.cut ∉ P.pre.usedRules := by
  classical
  let x : ℕ := 0
  let y : ℕ := 1
  let z : ℕ := 2
  let elimN0 : Fin prodN0.numVars → ℕ := fun k => Fin.elim0 k
  let elimE0 : Fin prodE0.numVars → neoSig.funcLang.Term ℕ := fun k => Fin.elim0 k
  let s_root : Sequent neoSig ℕ := neoTarget
  let s0 : Sequent neoSig ℕ := ⟨{neoForm .N (.var x)}, {neoForm .E (.var x), neoForm .O (.var x)}⟩
  let s00 : Sequent neoSig ℕ :=
    ⟨ulCaseAnt ∅ prodN0 (fun _ => .var x) elimN0, {neoForm .E (.var x), neoForm .O (.var x)}⟩
  let s000 : Sequent neoSig ℕ := ⟨∅, {neoForm .E neoZero, neoForm .O neoZero}⟩
  let s01 : Sequent neoSig ℕ :=
    ⟨ulCaseAnt ∅ prodNs (fun _ => .var x) (fun _ => y), {neoForm .E (.var x), neoForm .O (.var x)}⟩
  let s010 : Sequent neoSig ℕ :=
    ⟨{neoForm .N (.var y)}, {neoForm .E (neoSucc (.var y)), neoForm .O (neoSucc (.var y))}⟩
  let s0100 : Sequent neoSig ℕ :=
    ⟨{neoForm .N (.var y)}, {neoForm .O (.var y), neoForm .O (neoSucc (.var y))}⟩
  let s01000 : Sequent neoSig ℕ :=
    ⟨{neoForm .N (.var y)}, {neoForm .E (.var y), neoForm .O (.var y)}⟩
  let ysUL : (i : Fin ([prodN0, prodNs] : List (Production neoSig)).length) →
      Fin ([prodN0, prodNs][i.val]).numVars → ℕ := fun i =>
    match i with
    | ⟨0, _⟩ => elimN0
    | ⟨1, _⟩ => fun _ => y
  have hfv_neo : ∀ (P : RemarkPred) (t : neoSig.funcLang.Term ℕ),
      (neoForm P t).fv = t.varFinset := by
    intro P t; ext v
    rw [neoForm, BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
    constructor
    · rintro ⟨i, hi⟩
      have hi0 : i = (0 : Fin 1) :=
        Fin.ext (show i.val = 0 by have hlt : i.val < 1 := i.isLt; omega)
      rw [hi0] at hi; exact hi
    · intro hv; exact ⟨(0 : Fin 1), hv⟩
  have hs0_fv : s0.fv = {x} := by
    ext v; rw [Sequent.mem_fv_iff]; dsimp only [s0]; simp [hfv_neo, Term.varFinset]
  have hul0_ant : ulCaseAnt ∅ prodN0 (fun _ => .var x) elimN0 =
      {Formula.eqTerm (.var x) neoZero} := by
    ext φ
    rw [mem_ulCaseAnt_iff, Production.mem_ulEqFormulas_iff, Production.mem_instOrdPrems_iff,
      Production.mem_instIndPrems_iff]
    simp only [Finset.notMem_empty, false_or, Finset.mem_singleton]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)
      · rw [Production.instHeadArgs_apply]; simp [prodN0, neoZero_subst]
      · exact False.elim (List.not_mem_nil h)
      · rw [Production.mem_instIndPremsAtoms_iff] at h
        rcases h with ⟨_, hp, _⟩
        exact False.elim (List.not_mem_nil hp)
    · rintro rfl
      left; refine ⟨⟨0, by simp [neoSig]⟩, ?_⟩
      rw [Production.instHeadArgs_apply]; simp [prodN0, neoZero_subst]
  have hprodNs_ind : neoAtom .N (.var y) ∈ prodNs.instIndPremsAtoms (fun _ => .var y) := by
    rw [Production.mem_instIndPremsAtoms_iff]
    exact ⟨⟨.N, fun _ => .var ⟨0, by simp [prodNs]⟩⟩, List.mem_singleton_self _, rfl⟩
  have hul1_ant : ulCaseAnt ∅ prodNs (fun _ => .var x) (fun _ => y) =
      insert (Formula.eqTerm (.var x) (neoSucc (.var y))) {neoForm .N (.var y)} := by
    ext φ
    rw [mem_ulCaseAnt_iff, Production.mem_ulEqFormulas_iff, Production.mem_instOrdPrems_iff,
      Production.mem_instIndPrems_iff]
    simp only [Finset.notMem_empty, false_or, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨_, h, _⟩ | ⟨a, ha, rfl⟩)
      · left
        rw [Production.instHeadArgs_apply]
        simp only [prodNs, neoSucc_subst, Term.subst]
      · exact False.elim (List.not_mem_nil h)
      · right
        rw [Production.mem_instIndPremsAtoms_iff] at ha
        rcases ha with ⟨p, hp, rfl⟩
        have hp' : p = ⟨.N, fun _ => .var ⟨0, by simp [prodNs]⟩⟩ := List.mem_singleton.mp hp
        subst hp'
        rfl
    · rintro (rfl | rfl)
      · left; refine ⟨⟨0, by simp [neoSig]⟩, ?_⟩
        rw [Production.instHeadArgs_apply]
        simp only [prodNs, neoSucc_subst, Term.subst]
      · right; right; exact ⟨neoAtom .N (.var y), hprodNs_ind, rfl⟩
  let pre : CyclicPreProof (clkidSystem (Var := ℕ) neoPhi) :=
    { nodes := {[], [0], [0, 0], [0, 0, 0], [0, 1], [0, 1, 0], [0, 1, 0, 0],
        [0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0]}
      root_mem := by simp
      parent_mem := fun p i hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with h | h | h | h | h | h | h | h | h
        · cases p <;> simp at h
        · have : p = [] := by cases p with | nil => rfl | cons _ t => cases t <;> simp at h
          simp [this]
        · have : p = [0] := by
            cases p with
            | nil => simp at h
            | cons a t =>
              cases t with
              | nil => simp at h; simp [h.1]
              | cons _ t' => cases t' <;> simp at h
          simp [this]
        · have : p = [0, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h; simp [h.1, h.2.1]
                | cons _ t'' => cases t'' <;> simp at h
          simp [this]
        · have : p = [0] := by
            cases p with
            | nil => simp at h
            | cons a t =>
              cases t with
              | nil => simp at h; simp [h.1]
              | cons _ t' => cases t' <;> simp at h
          simp [this]
        · have : p = [0, 1] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h; simp [h.1, h.2.1]
                | cons _ t'' => cases t'' <;> simp at h
          simp [this]
        · have : p = [0, 1, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h
                | cons c t'' => cases t'' with
                  | nil => simp at h; simp [h.1, h.2.1, h.2.2.1]
                  | cons _ t''' => cases t''' <;> simp at h
          simp [this]
        · have : p = [0, 1, 0, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h
                | cons c t'' => cases t'' with
                  | nil => simp at h
                  | cons d t''' => cases t''' with
                    | nil => simp at h; simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
                    | cons _ t4 => cases t4 <;> simp at h
          simp [this]
        · have : p = [0, 1, 0, 0, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h
                | cons c t'' => cases t'' with
                  | nil => simp at h
                  | cons d t''' => cases t''' with
                    | nil => simp at h
                    | cons e t4 => cases t4 with
                      | nil => simp at h; simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]
                      | cons _ t5 => cases t5 <;> simp at h
          simp [this]
      seq := fun p =>
        match p with
        | [] => s_root
        | [0] => s0
        | [0, 0] => s00
        | [0, 0, 0] => s000
        | [0, 1] => s01
        | [0, 1, 0] => s010
        | [0, 1, 0, 0] => s0100
        | [0, 1, 0, 0, 0] => s01000
        | _ => s0
      companion := fun p => if p = [0, 1, 0, 0, 0, 0] then some [0] else none
      rule := fun p =>
        match p with
        | [] => .orR {neoForm .N (.var x)} ∅ (neoForm .E (.var x)) (neoForm .O (.var x))
        | [0] => .ul ∅ {neoForm .E (.var x), neoForm .O (.var x)} .N (fun _ => .var x)
            [prodN0, prodNs] ysUL
        | [0, 0] => .eqL ∅ {neoForm .E (.var x), neoForm .O (.var x)} x y (.var x) neoZero
        | [0, 0, 0] => .ur ∅ {neoForm .O neoZero} prodE0 elimE0
        | [0, 1] => .eqL {neoForm .N (.var y)} {neoForm .E (.var x), neoForm .O (.var x)}
            x z (.var x) (neoSucc (.var y))
        | [0, 1, 0] => .ur {neoForm .N (.var y)} {neoForm .O (neoSucc (.var y))}
            prodEs (fun _ => .var y)
        | [0, 1, 0, 0] => .ur {neoForm .N (.var y)} {neoForm .O (.var y)}
            prodOs (fun _ => .var y)
        | _ => .subst (Subst.single x (.var y))
      arity := fun p =>
        match p with
        | [] => 1
        | [0] => 2
        | [0, 0] => 1
        | [0, 0, 0] => 0
        | [0, 1] => 1
        | [0, 1, 0] => 1
        | [0, 1, 0, 0] => 1
        | [0, 1, 0, 0, 0] => 1
        | _ => 0
      child_mem := fun p hp i => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp [List.cons_append]; omega
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
      companion_spec := fun p hp c hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp only [↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact ⟨by simp, by simp, by simp, rfl⟩
      rule_valid := fun p hp hcomp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨rfl, rfl, ?_⟩
          change s0 = _
          ext φ <;> simp [s0]
        · refine ⟨rfl, ?_, by simp [neoProd_ne], neoPhi_N_iff, fun i => ?_⟩
          · change s0 = _; ext φ <;> simp [s0, neoForm, neoAtom]
          · match i with
            | ⟨0, _⟩ =>
              refine ⟨rfl, fun a => Fin.elim0 a, fun k => Fin.elim0 k, rfl⟩
            | ⟨1, _⟩ =>
              refine ⟨rfl, fun a b _ => Fin.ext (by
                  have ha := a.isLt; have hb := b.isLt; simp [prodNs] at ha hb; omega),
                fun _ hx => by
                  change y ∈ s0.fv at hx; rw [hs0_fv, Finset.mem_singleton] at hx
                  simp [x, y] at hx,
                rfl⟩
        · refine ⟨rfl, by decide, ?_, ?_⟩
          · change s00 = _
            ext φ
            · simp [s00, hul0_ant]
            · simp only [s00, Finset.image_insert, Finset.image_singleton, neoForm_subst,
                Term.subst, swapSubst_apply_x (by decide : x ≠ y)]
          · change s000 = _
            ext φ
            · simp [s000]
            · simp only [s000, Finset.image_insert, Finset.image_singleton, neoForm_subst,
                Term.subst, swapSubst_apply_x (by decide : x ≠ y)]
        · refine ⟨rfl, by simp [neoPhi], ?_, fun i => Fin.elim0 i⟩
          change s000 = _
          have hhead : prodE0.instHeadArgs elimE0 = (fun _ => neoZero) := by
            funext j; rw [Production.instHeadArgs_apply]; dsimp only [prodE0]
            exact neoZero_subst elimE0
          rw [hhead]; ext φ <;> simp [s000, neoForm, neoAtom, prodE0]
        · refine ⟨rfl, by decide, ?_, ?_⟩
          · change s01 = _
            ext φ
            · simp only [s01, hul1_ant, Finset.image_singleton, neoForm_subst, Term.subst,
                swapSubst_apply_other (by decide : y ≠ x) (by decide : y ≠ z)]
            · simp only [s01, Finset.image_insert, Finset.image_singleton, neoForm_subst,
                Term.subst, swapSubst_apply_x (by decide : x ≠ z)]
          · change s010 = _
            ext φ
            · simp only [s010, Finset.image_singleton, neoForm_subst, Term.subst,
                swapSubst_apply_other (by decide : y ≠ x) (by decide : y ≠ z)]
            · simp only [s010, Finset.image_insert, Finset.image_singleton, neoForm_subst,
                Term.subst, swapSubst_apply_x (by decide : x ≠ z)]
        · refine ⟨rfl, by simp [neoPhi], ?_, fun i => ?_⟩
          · change s010 = _
            have hhead : prodEs.instHeadArgs (fun _ => .var y) = (fun _ => neoSucc (.var y)) := by
              funext j; rw [Production.instHeadArgs_apply]; simp [prodEs, neoSucc_subst, Term.subst]
            rw [hhead]; ext φ <;> simp [s010, neoForm, neoAtom, prodEs]
          · have hi : i = ⟨0, by simp [prodEs]⟩ :=
              Fin.ext (by change i.val = 0; have hlt := i.isLt; simp [prodEs] at hlt; omega)
            subst hi
            change s0100 = _
            have hur : urPremFormula prodEs (fun _ => .var y) ⟨0, by simp [prodEs]⟩ =
                neoForm .O (.var y) := by
              rw [urPremFormula_of_le _ _ _ (by simp [prodEs])]
              rfl
            rw [hur]
        · refine ⟨rfl, by simp [neoPhi], ?_, fun i => ?_⟩
          · change s0100 = _
            have hhead : prodOs.instHeadArgs (fun _ => .var y) = (fun _ => neoSucc (.var y)) := by
              funext j; rw [Production.instHeadArgs_apply]; simp [prodOs, neoSucc_subst, Term.subst]
            rw [hhead]; ext φ <;> simp [s0100, neoForm, neoAtom, prodOs, or_comm]
          · have hi : i = ⟨0, by simp [prodOs]⟩ :=
              Fin.ext (by change i.val = 0; have hlt := i.isLt; simp [prodOs] at hlt; omega)
            subst hi
            change s01000 = _
            have hur : urPremFormula prodOs (fun _ => .var y) ⟨0, by simp [prodOs]⟩ =
                neoForm .E (.var y) := by
              rw [urPremFormula_of_le _ _ _ (by simp [prodOs])]
              rfl
            rw [hur]
        · refine ⟨rfl, ?_⟩
          change s01000 = s0.subst (Subst.single x (.var y))
          ext φ
          · simp [s01000, s0, Sequent.subst_ant, neoForm_subst]
          · simp [s01000, s0, Sequent.subst_suc, neoForm_subst]
        · simp at hcomp }
  have htrace : pre.GlobalTraceCondition := by
    rw [CyclicPreProof.globalTraceCondition_iff]
    intro π
    have hno_000 : ∀ k, π.node k ≠ [0, 0, 0] := by
      intro k hk
      have hstep := (CyclicPreProof.cyclicStep_iff pre _ _).mp (π.step k)
      rw [hk] at hstep
      rcases hstep with hb | ⟨_, ⟨i, _⟩⟩
      · simp [pre] at hb
      · have hlt : i.val < 0 := i.isLt; omega
    have hno_00 : ∀ k, π.node k ≠ [0, 0] := by
      intro k hk
      have hstep := (CyclicPreProof.cyclicStep_iff pre _ _).mp (π.step k)
      rw [hk] at hstep
      rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hb
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        exact hno_000 (k + 1) (by simpa [hi0] using hi)
    have hstep_det : ∀ k,
        (π.node k = [] → π.node (k + 1) = [0]) ∧
        (π.node k = [0] → π.node (k + 1) = [0, 1]) ∧
        (π.node k = [0, 1] → π.node (k + 1) = [0, 1, 0]) ∧
        (π.node k = [0, 1, 0] → π.node (k + 1) = [0, 1, 0, 0]) ∧
        (π.node k = [0, 1, 0, 0] → π.node (k + 1) = [0, 1, 0, 0, 0]) ∧
        (π.node k = [0, 1, 0, 0, 0] → π.node (k + 1) = [0, 1, 0, 0, 0, 0]) ∧
        (π.node k = [0, 1, 0, 0, 0, 0] → π.node (k + 1) = [0]) := by
      intro k
      have hstep := (CyclicPreProof.cyclicStep_iff pre _ _).mp (π.step k)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
          simpa [hi0] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hlt : i.val < 2 := i.isLt
          by_cases hi0 : i.val = 0
          · exact absurd (by simpa [hi0] using hi) (hno_00 (k + 1))
          · have hi1 : i.val = 1 := by omega
            simpa [hi1] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
          simpa [hi0] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
          simpa [hi0] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
          simpa [hi0] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
          simpa [hi0] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨hb, _⟩
        · simpa [pre] using hb.symm
        · simp [pre] at hb
    have ha_root : neoAtom .N (.var x) ∈ s_root.antIndAtoms :=
      (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
    have ha0 : neoAtom .N (.var x) ∈ s0.antIndAtoms :=
      (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
    have ha01 : neoAtom .N (.var y) ∈ s01.antIndAtoms :=
      (Sequent.mem_antIndAtoms_iff _ _).mpr (by dsimp only [s01]; rw [hul1_ant]; simp [neoForm])
    have ha010 : neoAtom .N (.var y) ∈ s010.antIndAtoms :=
      (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
    have ha0100 : neoAtom .N (.var y) ∈ s0100.antIndAtoms :=
      (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
    have ha01000 : neoAtom .N (.var y) ∈ s01000.antIndAtoms :=
      (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
    let C : ℕ → (clkidSystem neoPhi).IndAtom := fun k =>
      match π.node k with
      | [] | [0] | [0, 1, 0, 0, 0, 0] => neoAtom .N (.var x)
      | _ => neoAtom .N (.var y)
    let prog : ℕ → Bool := fun k => decide (π.node k = [0])
    rw [CyclicPreProof.hasInfProgressingTrace_iff]
    refine ⟨0, C, prog, ?_, ?_⟩
    · intro k
      simp only [Nat.zero_add]
      have hmem := π.mem k
      simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [CyclicPreProof.cyclicStepTrace_iff]
      rcases hmem with hk | hk | hk | hk | hk | hk | hk | hk | hk
      · have hk1 := (hstep_det k).1 hk
        right
        refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        exact ⟨rfl, rfl, ha_root, ha0⟩
      · have hk1 := (hstep_det k).2.1 hk
        right
        refine ⟨by simp [pre, hk], ⟨1, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        exact Or.inr ⟨rfl, rfl, ha0, ha01, ⟨by simp, hprodNs_ind⟩⟩
      · exact absurd hk (hno_00 k)
      · exact absurd hk (hno_000 k)
      · have hk1 := (hstep_det k).2.2.1 hk
        right
        refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        refine ⟨rfl, neoAtom .N (.var y), Finset.mem_singleton_self _, ?_, ?_, ha01, ha010⟩
        · change neoAtom .N (.var y) = (neoAtom .N (.var y)).subst _
          rw [neoAtom_subst]; simp only [Term.subst,
            swapSubst_apply_other (by decide : y ≠ x) (by decide : y ≠ z)]
        · change neoAtom .N (.var y) = (neoAtom .N (.var y)).subst _
          rw [neoAtom_subst]; simp only [Term.subst,
            swapSubst_apply_other (by decide : y ≠ x) (by decide : y ≠ z)]
      · have hk1 := (hstep_det k).2.2.2.1 hk
        right
        refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        exact ⟨rfl, rfl, ha010, ha0100⟩
      · have hk1 := (hstep_det k).2.2.2.2.1 hk
        right
        refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        exact ⟨rfl, rfl, ha0100, ha01000⟩
      · have hk1 := (hstep_det k).2.2.2.2.2.1 hk
        right
        refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        refine ⟨rfl, ha0, ?_, ha01000⟩
        change neoAtom .N (.var y) = (neoAtom .N (.var x)).subst (Subst.single x (.var y))
        rw [neoAtom_subst]; simp [Term.subst]
      · have hk1 := (hstep_det k).2.2.2.2.2.2 hk
        left
        simp only [C, prog, hk, hk1, pre]
        exact ⟨rfl, rfl, ha0, rfl⟩
    · intro N
      have hmem := π.mem N
      simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h
      · exact ⟨N + 1, by omega, by simp [prog, (hstep_det N).1 h]⟩
      · exact ⟨N, le_refl _, by simp [prog, h]⟩
      · exact absurd h (hno_00 N)
      · exact absurd h (hno_000 N)
      · have h1 := (hstep_det N).2.2.1 h
        have h2 := (hstep_det (N + 1)).2.2.2.1 h1
        have h3 := (hstep_det (N + 2)).2.2.2.2.1 h2
        have h4 := (hstep_det (N + 3)).2.2.2.2.2.1 h3
        have h5 := (hstep_det (N + 4)).2.2.2.2.2.2 h4
        exact ⟨N + 5, by omega, by simp [prog, h5]⟩
      · have h2 := (hstep_det N).2.2.2.1 h
        have h3 := (hstep_det (N + 1)).2.2.2.2.1 h2
        have h4 := (hstep_det (N + 2)).2.2.2.2.2.1 h3
        have h5 := (hstep_det (N + 3)).2.2.2.2.2.2 h4
        exact ⟨N + 4, by omega, by simp [prog, h5]⟩
      · have h3 := (hstep_det N).2.2.2.2.1 h
        have h4 := (hstep_det (N + 1)).2.2.2.2.2.1 h3
        have h5 := (hstep_det (N + 2)).2.2.2.2.2.2 h4
        exact ⟨N + 3, by omega, by simp [prog, h5]⟩
      · have h4 := (hstep_det N).2.2.2.2.2.1 h
        have h5 := (hstep_det (N + 1)).2.2.2.2.2.2 h4
        exact ⟨N + 2, by omega, by simp [prog, h5]⟩
      · have h5 := (hstep_det N).2.2.2.2.2.2 h
        exact ⟨N + 1, by omega, by simp [prog, h5]⟩
  refine ⟨⟨pre, htrace⟩, ?_, ?_, ?_⟩
  · rw [CyclicPreProof.conclusion_eq]
  · rw [CyclicPreProof.allSubstAtomic_iff]
    intro θ hθ
    rcases (CyclicPreProof.mem_prsubst_iff _ _).mp hθ with ⟨p, hp, hnone, hrule⟩
    simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h : none = some θ := hrule; cases h
    · have h : none = some θ := hrule; cases h
    · have h : none = some θ := hrule; cases h
    · have h : none = some θ := hrule; cases h
    · have h : none = some θ := hrule; cases h
    · have h : none = some θ := hrule; cases h
    · have h : none = some θ := hrule; cases h
    · injection hrule with hrule
      subst hrule
      exact Subst.isAtomic_update Subst.isAtomic_id x (termIsAtomic_var y)
    · simp [pre] at hnone
  · intro h
    rcases (CyclicPreProof.mem_usedRules_iff _ _).mp h with ⟨p, hp, hnone, hkind⟩
    simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hkind
    · cases hkind
    · cases hkind
    · cases hkind
    · cases hkind
    · cases hkind
    · cases hkind
    · cases hkind
    · simp [pre] at hnone

/-- **Example 2 (`ex: proof NEO inf`, Fig. 2, `main.tex:427-433`)**:
Infinitary `LKID^ω` proof of `N(x) ⊢ E(x) ∨ O(x)` obtained by unfolding Example 3 via Lemma 2. -/
theorem neo_exists_infProof :
    ∃ P : InfProof (clkidSystem (Var := ℕ) neoPhi), P.pre.conclusion = neoTarget := by
  rcases neo_exists_cyclicProof with ⟨P, hconcl, _, _⟩
  rcases unfold_cyclic_to_inf P with ⟨Pω, _, hconcl', _⟩
  exact ⟨Pω, hconcl'.trans hconcl⟩

/-- Semantic soundness witness (Theorem 1 applied to Example 3): `N(x) ⊢ E(x) ∨ O(x)` is valid
in every standard model of `neoPhi`. -/
theorem neoTarget_valid : Sequent.Valid.{0, 0, 0, 0, 0} neoPhi neoTarget := by
  rcases neo_exists_cyclicProof with ⟨P, hconcl, _, _⟩
  rw [← hconcl]
  exact clkid_sound neoPhi P

/-- Non-vacuity witness for Theorems 2–4 (`main.tex:226-230`): there exists a `(Subst)`-free,
cut-free `CLKID^ω` cyclic proof of `N(x) ⊢ E(x) ∨ O(x)`. -/
theorem neo_provable_without_subst_cutFree :
    ∃ Q : CyclicProof (clkidSystem (Var := ℕ) neoPhi),
      Q.pre.conclusion = neoTarget ∧
      Q.pre.IsSubstFree ∧
      CLKIDRuleKind.cut ∉ Q.pre.usedRules := by
  rcases neo_exists_cyclicProof with ⟨P, hconcl, hAt, hcut⟩
  rcases atomic_subst_admissible_clkid_cutFree neoPhi P hAt hcut with
    ⟨Q, hconcl', hfree, hcut', _⟩
  exact ⟨Q, hconcl'.trans hconcl, hfree, hcut'⟩

/-- Non-vacuity witness for Section 4 (`subst_admissible_clkid_freshL`): there exists a
`(Subst)`-free, cut-free `CLKID^ω + (fresh L)` cyclic proof of `N(x) ⊢ E(x) ∨ O(x)`. -/
theorem neo_provable_clkidFresh_without_subst :
    ∃ Q : CyclicProof (clkidFreshSystem (Var := ℕ) neoPhi),
      Q.pre.conclusion = neoTarget ∧
      Q.pre.IsSubstFree ∧
      CLKIDFreshRuleKind.base .cut ∉ Q.pre.usedRules := by
  rcases neo_exists_cyclicProof with ⟨P, hconcl, _, hcut⟩
  let preF : CyclicPreProof (clkidFreshSystem (Var := ℕ) neoPhi) :=
    { nodes := P.pre.nodes
      root_mem := P.pre.root_mem
      parent_mem := P.pre.parent_mem
      seq := P.pre.seq
      companion := P.pre.companion
      rule := fun p => .base (P.pre.rule p)
      arity := P.pre.arity
      child_mem := P.pre.child_mem
      companion_spec := P.pre.companion_spec
      rule_valid := fun p hp hc => P.pre.rule_valid p hp hc }
  have htraceF : preF.GlobalTraceCondition := by
    rw [CyclicPreProof.globalTraceCondition_iff]
    intro π
    let π0 : P.pre.CyclicPath :=
      { node := π.node
        mem := π.mem
        step := fun k =>
          (CyclicPreProof.cyclicStep_iff P.pre _ _).mpr
            ((CyclicPreProof.cyclicStep_iff preF _ _).mp (π.step k)) }
    rcases (CyclicPreProof.hasInfProgressingTrace_iff P.pre π0).mp
        ((CyclicPreProof.globalTraceCondition_iff P.pre).mp P.gtc π0) with
      ⟨k₀, C, prog, hsteps, hinf⟩
    rw [CyclicPreProof.hasInfProgressingTrace_iff]
    let C' : ℕ → (clkidFreshSystem (Var := ℕ) neoPhi).IndAtom := C
    refine ⟨k₀, C', prog, fun t => ?_, hinf⟩
    rw [CyclicPreProof.cyclicStepTrace_iff]
    rcases (CyclicPreProof.cyclicStepTrace_iff P.pre ..).mp (hsteps t) with h | ⟨hc, i, hi, hts⟩
    · exact Or.inl h
    · have hprems : preF.prems (π.node (k₀ + t)) = P.pre.prems (π0.node (k₀ + t)) :=
        funext fun j => by rw [CyclicPreProof.prems_apply, CyclicPreProof.prems_apply]
      exact Or.inr ⟨hc, i, hi, hprems.symm ▸ hts⟩
  have hcutF : CLKIDFreshRuleKind.base .cut ∉ preF.usedRules := by
    intro h
    rcases (CyclicPreProof.mem_usedRules_iff preF _).mp h with ⟨p, hp, hc, hk⟩
    have hk0 : (clkidSystem (Var := ℕ) neoPhi).ruleKind (P.pre.rule p) = .cut :=
      CLKIDFreshRuleKind.base.inj hk
    exact hcut ((CyclicPreProof.mem_usedRules_iff P.pre _).mpr ⟨p, hp, hc, hk0⟩)
  have hconclF : preF.conclusion = P.pre.conclusion := by
    rw [CyclicPreProof.conclusion_eq, CyclicPreProof.conclusion_eq]
  rcases subst_admissible_clkid_freshL neoPhi ⟨preF, htraceF⟩ hcutF with
    ⟨Q, hconcl', hfree, hcut'⟩
  exact ⟨Q, hconcl'.trans (hconclF.trans hconcl), hfree, hcut'⟩

end NEOExample

/-! ### Non-Vacuity Witness for Theorem 5 (`CSL^ω`, List Segment `ls(x, y) ⊢ ls(x, y)`) -/

section CSLExample

/-- Signature for the list-segment `CSL^ω` witness: a single binary inductive predicate `ls`. -/
@[expose]
def lsSig : SLSignature.{0} where
  IndPred := Unit
  indArity _ := 2

/-- Inductive atom `ls(t, u)` in `lsSig`. -/
@[expose]
def lsAtom (t u : slFuncLang.Term ℕ) : SLIndAtom lsSig ℕ := ⟨(), ![t, u]⟩

/-- Single-atom symbolic heap `(∅ : ls(t, u))` in `lsSig`. -/
@[expose]
noncomputable def lsHeap (t u : slFuncLang.Term ℕ) : SymbolicHeap lsSig ℕ :=
  ⟨∅, {.ind (lsAtom t u)}⟩

/-- Base production `ls(x, y) ⇐ (x = y : emp)`. -/
@[expose]
noncomputable def lsBase : SLProduction lsSig where
  headPred := ()
  numExist := 0
  body := by
    classical exact ⟨{.eq (.var (.inl ⟨0, by decide⟩)) (.var (.inl ⟨1, by decide⟩))}, 0⟩

/-- Recursive production `ls(x, y) ⇐ ∃ z. (∅ : x ↦ z * ls(z, y))`. -/
@[expose]
noncomputable def lsStep : SLProduction lsSig where
  headPred := ()
  numExist := 1
  body := ⟨∅, {.pto (.var (.inl ⟨0, by decide⟩)) [.var (.inr 0)],
    .ind ⟨(), ![.var (.inr 0), .var (.inl ⟨1, by decide⟩)]⟩}⟩

/-- Inductive definition set `{lsBase, lsStep}` for acyclic list segments. -/
@[expose]
noncomputable def lsPhi : SLIndDefSet lsSig := by
  classical exact {lsBase, lsStep}

/-- Target `CSL^ω` sequent `ls(x, y) ⊢ ls(x, y)`. -/
@[expose]
noncomputable def lsTarget : SLSequent lsSig ℕ := by
  classical exact ⟨lsHeap (.var 0) (.var 1), {lsHeap (.var 0) (.var 1)}⟩

private theorem lsProd_ne : lsBase ≠ lsStep := by
  intro h; have := congrArg SLProduction.numExist h; simp [lsBase, lsStep] at this

private theorem lsPhi_iff (ρ : SLProduction lsSig) :
    ρ ∈ [lsBase, lsStep] ↔ ρ ∈ lsPhi ∧ ρ.headPred = () := by
  classical
  simp only [List.mem_cons, List.not_mem_nil, or_false, lsPhi, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

/-- Concrete cut-free `CSL^ω` cyclic proof of `ls(x, y) ⊢ ls(x, y)` using `(UL)`, `(UR)`,
`(Frame)`, `(Axiom)`, and `(Subst [z/x])`, witnessing non-vacuity of Theorem 5. -/
theorem ls_exists_cyclicProof :
    ∃ P : CyclicProof (cslSystem (Var := ℕ) lsPhi),
      P.pre.conclusion = lsTarget ∧
      CSLRuleKind.cut ∉ P.pre.usedRules := by
  classical
  let x : ℕ := 0
  let y : ℕ := 1
  let z : ℕ := 2
  let empH : SymbolicHeap lsSig ℕ := ⟨∅, 0⟩
  let eqXY : SymbolicHeap lsSig ℕ := ⟨{.eq (.var x) (.var y)}, 0⟩
  let ptoXZ : SymbolicHeap lsSig ℕ := ⟨∅, {.pto (.var x) [.var z]}⟩
  let stepH : SymbolicHeap lsSig ℕ :=
    ⟨∅, {.pto (.var x) [.var z], .ind (lsAtom (.var z) (.var y))}⟩
  let sRoot : SLSequent lsSig ℕ := lsTarget
  let s0 : SLSequent lsSig ℕ := ⟨eqXY, {lsHeap (.var x) (.var y)}⟩
  let s00 : SLSequent lsSig ℕ := ⟨eqXY, {eqXY}⟩
  let s1 : SLSequent lsSig ℕ := ⟨stepH, {lsHeap (.var x) (.var y)}⟩
  let s10 : SLSequent lsSig ℕ := ⟨stepH, {stepH}⟩
  let s100 : SLSequent lsSig ℕ := ⟨lsHeap (.var z) (.var y), {lsHeap (.var z) (.var y)}⟩
  let P_ls : lsSig.IndPred := ()
  let i0 : Fin (lsSig.indArity P_ls) := ⟨0, by decide⟩
  let i1 : Fin (lsSig.indArity P_ls) := ⟨1, by decide⟩
  have hbase_inst : lsBase.instBody ![.var x, .var y] Fin.elim0 = eqXY := by
    refine SymbolicHeap.ext ?_ ?_
    · ext p
      refine (SLProduction.mem_instBody_pure_iff lsBase ![.var x, .var y] Fin.elim0 p).trans ?_
      dsimp only [lsBase, eqXY]
      rw [Finset.mem_singleton]
      constructor
      · rintro ⟨q, hq, rfl⟩; rw [Finset.mem_singleton.mp hq]; rfl
      · rintro rfl; exact ⟨_, Finset.mem_singleton_self _, rfl⟩
    · exact (SLProduction.instBody_spatial lsBase ![.var x, .var y] Fin.elim0).trans rfl
  have hstep_inst : lsStep.instBody ![.var x, .var y] (fun _ => .var z) = stepH := by
    refine SymbolicHeap.ext ?_ ?_
    · ext p
      refine (SLProduction.mem_instBody_pure_iff lsStep ![.var x, .var y] (fun _ => .var z) p).trans
        ?_
      exact ⟨fun ⟨q, hq, _⟩ => False.elim (Finset.notMem_empty q hq),
        fun hp => False.elim (Finset.notMem_empty p hp)⟩
    · refine (SLProduction.instBody_spatial lsStep ![.var x, .var y] (fun _ => .var z)).trans ?_
      unfold lsStep stepH lsAtom
      change Multiset.map _ (SpatialAtom.pto _ _ ::ₘ SpatialAtom.ind _ ::ₘ 0) =
        SpatialAtom.pto _ _ ::ₘ SpatialAtom.ind _ ::ₘ 0
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero]
      refine congrArg₂ Multiset.cons rfl (congrArg (· ::ₘ 0) ?_)
      dsimp only
      refine congrArg SpatialAtom.ind (congrArg (@SLIndAtom.mk lsSig ℕ P_ls) ?_)
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  have hsep_emp : ∀ H : SymbolicHeap lsSig ℕ, H.sepConj empH = H := fun H => by
    refine SymbolicHeap.ext ?_ ?_
    · simp [SymbolicHeap.sepConj_pure, empH]
    · simp [SymbolicHeap.sepConj_spatial, empH]
  have hsep_step : (lsHeap (.var z) (.var y)).sepConj ptoXZ = stepH := by
    refine SymbolicHeap.ext (by simp [SymbolicHeap.sepConj_pure, lsHeap, ptoXZ, stepH]) ?_
    simp only [SymbolicHeap.sepConj_spatial, lsHeap, ptoXZ, stepH, Multiset.singleton_add]
    exact Multiset.cons_swap ..
  have hsRoot_fv : sRoot.fv = {x, y} := by
    ext v
    simp only [sRoot, lsTarget, SLSequent.mem_fv_iff, Finset.mem_singleton, exists_eq_left, or_self,
      SymbolicHeap.mem_fv_iff, lsHeap, Finset.notMem_empty, false_and, exists_false, false_or,
      Multiset.mem_singleton, exists_eq_left, SpatialAtom.fv_ind, SLIndAtom.mem_fv_iff, lsAtom,
      Finset.mem_insert]
    constructor
    · rintro ⟨i, hi⟩
      match i with
      | ⟨0, _⟩ =>
        left
        change v ∈ (Term.var x : slFuncLang.Term ℕ).varFinset at hi
        simpa [Term.varFinset] using hi
      | ⟨1, _⟩ =>
        right
        change v ∈ (Term.var y : slFuncLang.Term ℕ).varFinset at hi
        simpa [Term.varFinset] using hi
    · rintro (rfl | rfl)
      · exact ⟨i0, by change x ∈ (Term.var x : slFuncLang.Term ℕ).varFinset; simp [Term.varFinset]⟩
      · exact ⟨i1, by change y ∈ (Term.var y : slFuncLang.Term ℕ).varFinset; simp [Term.varFinset]⟩
  let ysUL : (i : Fin ([lsBase, lsStep] : List (SLProduction lsSig)).length) →
      Fin ([lsBase, lsStep][i.val]).numExist → ℕ := fun i =>
    match i with
    | ⟨0, _⟩ => Fin.elim0
    | ⟨1, _⟩ => fun _ => z
  let pre : CyclicPreProof (cslSystem (Var := ℕ) lsPhi) :=
    { nodes := {[], [0], [0, 0], [1], [1, 0], [1, 0, 0], [1, 0, 0, 0]}
      root_mem := by simp
      parent_mem := fun p i hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with h | h | h | h | h | h | h
        · cases p <;> simp at h
        · have : p = [] := by cases p with | nil => rfl | cons _ t => cases t <;> simp at h
          simp [this]
        · have : p = [0] := by
            cases p with
            | nil => simp at h
            | cons a t =>
              cases t with
              | nil => simp at h; simp [h.1]
              | cons _ t' => cases t' <;> simp at h
          simp [this]
        · have : p = [] := by cases p with | nil => rfl | cons _ t => cases t <;> simp at h
          simp [this]
        · have : p = [1] := by
            cases p with
            | nil => simp at h
            | cons a t =>
              cases t with
              | nil => simp at h; simp [h.1]
              | cons _ t' => cases t' <;> simp at h
          simp [this]
        · have : p = [1, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h; simp [h.1, h.2.1]
                | cons _ t'' => cases t'' <;> simp at h
          simp [this]
        · have : p = [1, 0, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h
                | cons c t'' => cases t'' with
                  | nil => simp at h; simp [h.1, h.2.1, h.2.2.1]
                  | cons _ t''' => cases t''' <;> simp at h
          simp [this]
      seq := fun p =>
        match p with
        | [] => sRoot
        | [0] => s0
        | [0, 0] => s00
        | [1] => s1
        | [1, 0] => s10
        | [1, 0, 0] => s100
        | _ => sRoot
      companion := fun p => if p = [1, 0, 0, 0] then some [] else none
      rule := fun p =>
        match p with
        | [] => .ul empH {lsHeap (.var x) (.var y)} () ![.var x, .var y] [lsBase, lsStep] ysUL
        | [0] => .ur eqXY ∅ empH lsBase ![.var x, .var y] Fin.elim0
        | [0, 0] => .ax
        | [1] => .ur stepH ∅ empH lsStep ![.var x, .var y] (fun _ => .var z)
        | [1, 0] => .frame (lsHeap (.var z) (.var y)) {lsHeap (.var z) (.var y)} ptoXZ
        | _ => .subst (Subst.single x (.var z))
      arity := fun p =>
        match p with
        | [] => 2
        | [0] => 1
        | [0, 0] => 0
        | [1] => 1
        | [1, 0] => 1
        | [1, 0, 0] => 1
        | _ => 0
      child_mem := fun p hp i => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp; omega
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
        · simp [List.cons_append]
      companion_spec := fun p hp c hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp only [↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact ⟨by simp, by simp, by simp, rfl⟩
      rule_valid := fun p hp hcomp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_, by simp [lsProd_ne], lsPhi_iff, fun i => ?_⟩
          · change sRoot = _
            refine SLSequent.ext ?_ (by simp [sRoot, lsTarget, x, y])
            refine SymbolicHeap.ext rfl rfl
          · match i with
            | ⟨0, _⟩ =>
              refine ⟨rfl, fun a => Fin.elim0 a, fun k => Fin.elim0 k, ?_⟩
              change s0 = _
              refine SLSequent.ext ?_ rfl
              change eqXY = (lsBase.instBody ![.var x, .var y] Fin.elim0).sepConj empH
              rw [hbase_inst, hsep_emp]
            | ⟨1, _⟩ =>
              refine ⟨rfl, fun a b _ => Fin.ext (by
                  have ha := a.isLt; have hb := b.isLt; simp [lsStep] at ha hb; omega),
                fun _ hx => by
                  change z ∈ sRoot.fv at hx; rw [hsRoot_fv] at hx; simp [x, y, z] at hx, ?_⟩
              change s1 = _
              refine SLSequent.ext ?_ rfl
              change stepH = (lsStep.instBody ![.var x, .var y] (fun _ => .var z)).sepConj empH
              rw [hstep_inst, hsep_emp]
        · refine ⟨rfl, by simp [lsPhi], ?_, ?_⟩
          · change s0 = _; refine SLSequent.ext rfl (by simp [s0, lsHeap, empH, lsAtom, lsBase])
          · change s00 = _
            rw [hbase_inst, hsep_emp]
            exact SLSequent.ext rfl (by simp [s00])
        · exact ⟨rfl, Finset.mem_singleton_self _⟩
        · refine ⟨rfl, by simp [lsPhi], ?_, ?_⟩
          · change s1 = _; refine SLSequent.ext rfl (by simp [s1, lsHeap, empH, lsAtom, lsStep])
          · change s10 = _
            rw [hstep_inst, hsep_emp]
            exact SLSequent.ext rfl (by simp [s10])
        · refine ⟨rfl, ?_, rfl⟩
          change s10 = _
          refine SLSequent.ext hsep_step.symm ?_
          simp [s10, hsep_step]
        · refine ⟨rfl, ?_⟩
          change s100 = sRoot.subst (Subst.single x (.var z))
          have hheap : (lsHeap (.var x) (.var y)).subst (Subst.single x (.var z)) =
              lsHeap (.var z) (.var y) := by
            refine SymbolicHeap.ext (by simp [SymbolicHeap.subst_pure, lsHeap]) ?_
            simp only [SymbolicHeap.subst_spatial, lsHeap, Multiset.map_singleton,
              SpatialAtom.subst_ind, lsAtom]
            congr 2
            refine (SLIndAtom.subst_mk (S := lsSig) (P := ()) ![.var x, .var y] _).trans ?_
            congr 1; funext j
            match j with
            | ⟨0, _⟩ =>
              change (Term.var 0 : slFuncLang.Term ℕ).subst (Subst.single x (.var z)) = .var z
              simp [x]
            | ⟨1, _⟩ =>
              change (Term.var 1 : slFuncLang.Term ℕ).subst (Subst.single x (.var z)) = .var 1
              simp [x]
          refine SLSequent.ext ?_ ?_
          · rw [SLSequent.subst_lhs]
            exact hheap.symm
          · rw [SLSequent.subst_rhs]
            simp [s100, sRoot, lsTarget, x, y, hheap]
        · simp at hcomp }
  have htrace : pre.GlobalTraceCondition := by
    rw [CyclicPreProof.globalTraceCondition_iff]
    intro π
    have hno_00 : ∀ k, π.node k ≠ [0, 0] := by
      intro k hk
      have hstep := (CyclicPreProof.cyclicStep_iff pre _ _).mp (π.step k)
      rw [hk] at hstep
      rcases hstep with hb | ⟨_, ⟨i, _⟩⟩
      · simp [pre] at hb
      · have hlt : i.val < 0 := i.isLt; omega
    have hno_0 : ∀ k, π.node k ≠ [0] := by
      intro k hk
      have hstep := (CyclicPreProof.cyclicStep_iff pre _ _).mp (π.step k)
      rw [hk] at hstep
      rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hb
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        exact hno_00 (k + 1) (by simpa [hi0] using hi)
    have hstep_det : ∀ k,
        (π.node k = [] → π.node (k + 1) = [1]) ∧
        (π.node k = [1] → π.node (k + 1) = [1, 0]) ∧
        (π.node k = [1, 0] → π.node (k + 1) = [1, 0, 0]) ∧
        (π.node k = [1, 0, 0] → π.node (k + 1) = [1, 0, 0, 0]) ∧
        (π.node k = [1, 0, 0, 0] → π.node (k + 1) = []) := by
      intro k
      have hstep := (CyclicPreProof.cyclicStep_iff pre _ _).mp (π.step k)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hlt : i.val < 2 := i.isLt
          by_cases hi0 : i.val = 0
          · exact absurd (by simpa [hi0] using hi) (hno_0 (k + 1))
          · have hi1 : i.val = 1 := by omega
            simpa [hi1] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
          simpa [hi0] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
          simpa [hi0] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
        · simp [pre] at hb
        · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
          simpa [hi0] using hi
      · intro h; rw [h] at hstep; rcases hstep with hb | ⟨hb, _⟩
        · simpa [pre] using hb.symm
        · simp [pre] at hb
    have ha_root : lsAtom (.var x) (.var y) ∈ sRoot.lhs.indAtoms :=
      (SymbolicHeap.mem_indAtoms_iff _ _).mpr (by simp [sRoot, lsTarget, lsHeap, x, y])
    have ha_step : lsAtom (.var z) (.var y) ∈ stepH.indAtoms :=
      (SymbolicHeap.mem_indAtoms_iff _ _).mpr (by simp [stepH])
    have ha_100 : lsAtom (.var z) (.var y) ∈ s100.lhs.indAtoms :=
      (SymbolicHeap.mem_indAtoms_iff _ _).mpr (by simp [s100, lsHeap])
    let C : ℕ → (cslSystem lsPhi).IndAtom := fun k =>
      match π.node k with
      | [] | [1, 0, 0, 0] => lsAtom (.var x) (.var y)
      | _ => lsAtom (.var z) (.var y)
    let prog : ℕ → Bool := fun k => decide (π.node k = [])
    rw [CyclicPreProof.hasInfProgressingTrace_iff]
    refine ⟨0, C, prog, ?_, ?_⟩
    · intro k
      simp only [Nat.zero_add]
      have hmem := π.mem k
      simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [CyclicPreProof.cyclicStepTrace_iff]
      rcases hmem with hk | hk | hk | hk | hk | hk | hk
      · have hk1 := (hstep_det k).1 hk
        right
        refine ⟨by simp [pre, hk], ⟨1, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        right
        refine ⟨rfl, rfl, ha_root, ha_step, by simp, rfl, ?_⟩
        change lsAtom (.var z) (.var y) ∈
          (lsStep.instBody ![.var x, .var y] (fun _ => .var z)).indAtoms
        rw [hstep_inst]; exact ha_step
      · exact absurd hk (hno_0 k)
      · exact absurd hk (hno_00 k)
      · have hk1 := (hstep_det k).2.1 hk
        right
        refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        exact ⟨rfl, rfl, ha_step, ha_step⟩
      · have hk1 := (hstep_det k).2.2.1 hk
        right
        refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        exact ⟨rfl, rfl, ha_step, ha_100⟩
      · have hk1 := (hstep_det k).2.2.2.1 hk
        right
        refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
        rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
        simp only [C, prog, hk, hk1, pre]
        refine ⟨rfl, ha_root, ?_, ha_100⟩
        change lsAtom (.var z) (.var y) =
          (lsAtom (.var x) (.var y)).subst (Subst.single x (.var z))
        symm
        refine (SLIndAtom.subst_mk (S := lsSig) (P := ()) ![.var x, .var y] _).trans ?_
        congr 1; funext j
        match j with
        | ⟨0, _⟩ =>
          change (Term.var 0 : slFuncLang.Term ℕ).subst (Subst.single x (.var z)) = .var z
          simp [x]
        | ⟨1, _⟩ =>
          change (Term.var 1 : slFuncLang.Term ℕ).subst (Subst.single x (.var z)) = .var 1
          simp [x]
      · have hk1 := (hstep_det k).2.2.2.2 hk
        left
        simp only [C, prog, hk, hk1, pre]
        exact ⟨rfl, rfl, ha_root, rfl⟩
    · intro N
      have hmem := π.mem N
      simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h
      · exact ⟨N, le_refl _, by simp [prog, h]⟩
      · exact absurd h (hno_0 N)
      · exact absurd h (hno_00 N)
      · have h1 := (hstep_det N).2.1 h
        have h2 := (hstep_det (N + 1)).2.2.1 h1
        have h3 := (hstep_det (N + 2)).2.2.2.1 h2
        have h4 := (hstep_det (N + 3)).2.2.2.2 h3
        exact ⟨N + 4, by omega, by simp [prog, h4]⟩
      · have h2 := (hstep_det N).2.2.1 h
        have h3 := (hstep_det (N + 1)).2.2.2.1 h2
        have h4 := (hstep_det (N + 2)).2.2.2.2 h3
        exact ⟨N + 3, by omega, by simp [prog, h4]⟩
      · have h3 := (hstep_det N).2.2.2.1 h
        have h4 := (hstep_det (N + 1)).2.2.2.2 h3
        exact ⟨N + 2, by omega, by simp [prog, h4]⟩
      · have h4 := (hstep_det N).2.2.2.2 h
        exact ⟨N + 1, by omega, by simp [prog, h4]⟩
  refine ⟨⟨pre, htrace⟩, ?_, ?_⟩
  · rw [CyclicPreProof.conclusion_eq]
  · intro h
    rcases (CyclicPreProof.mem_usedRules_iff _ _).mp h with ⟨p, hp, hnone, hkind⟩
    simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hkind
    · cases hkind
    · cases hkind
    · cases hkind
    · cases hkind
    · cases hkind
    · simp [pre] at hnone

/-- Non-vacuity witness for Theorem 5 (`subst_admissible_csl_cutFree`): there exists a
`(Subst)`-free, cut-free `CSL^ω` cyclic proof of `ls(x, y) ⊢ ls(x, y)`. -/
theorem ls_provable_without_subst_cutFree :
    ∃ Q : CyclicProof (cslSystem (Var := ℕ) lsPhi),
      Q.pre.conclusion = lsTarget ∧
      Q.pre.IsSubstFree ∧
      CSLRuleKind.cut ∉ Q.pre.usedRules := by
  rcases ls_exists_cyclicProof with ⟨P, hconcl, hcut⟩
  rcases subst_admissible_csl_cutFree lsPhi P hcut with ⟨Q, hconcl', hfree, hcut', _⟩
  exact ⟨Q, hconcl'.trans hconcl, hfree, hcut'⟩

end CSLExample

/-! ### Formalization-Note Soundness Counterexamples (`main.tex:338, 355-356`) -/

section FormalizationNoteWitnesses

/-- Empty `FOL_ID` signature (no function, ordinary predicate, or inductive predicate symbols),
used for the pure-equality soundness counterexamples. -/
@[expose]
def emptySig : FOLIDSignature.{0, 0, 0} where
  Func _ := PEmpty
  OrdPred := PEmpty
  ordArity := PEmpty.elim
  IndPred := PEmpty
  indArity := PEmpty.elim

private def unitModel : StdModel.{0, 0, 0, 0} emptySig where
  Carrier := Unit
  nonempty := ⟨()⟩
  funcInterp f _ := PEmpty.elim f
  ordInterp q _ := PEmpty.elim q

/-- Counterexample witness for `main.tex:338` (`¬R` printed as `Γ, Δ ⊢ φ / Γ ⊢ Δ, ¬φ`):
with `Γ = ∅`, `Δ = ∅`, `φ = (x = x)`, the printed premise `⊢ x = x` is valid, whereas the
printed conclusion `⊢ ¬(x = x)` is invalid. -/
theorem printed_notR_unsound :
    let φ : Formula emptySig ℕ := Formula.eqTerm (.var 0) (.var 0)
    Sequent.Valid.{0, 0, 0, 0, 0} (∅ : IndDefSet emptySig) ⟨∅, {φ}⟩ ∧
    ¬ Sequent.Valid.{0, 0, 0, 0, 0} (∅ : IndDefSet emptySig) ⟨∅, {.not φ}⟩ := by
  intro φ
  constructor
  · rw [Sequent.valid_iff]
    intro M v _
    refine ⟨φ, Finset.mem_singleton_self _, ?_⟩
    rw [Formula.realize_eqTerm]
  · intro hval
    rw [Sequent.valid_iff] at hval
    let v0 : ℕ → unitModel.Carrier := fun _ => ()
    rcases hval unitModel v0 (fun _ h => absurd h (Finset.notMem_empty _)) with
      ⟨ψ, hψ, hsat⟩
    rw [Finset.mem_singleton.mp hψ, Formula.realize_not, Formula.realize_eqTerm] at hsat
    exact hsat rfl

/-- Counterexample witness for `main.tex:355-356` (`→R` printed as `Γ, φ ⊢ ψ, Δ / Γ ⊢ Δ, φ ∨ ψ`):
with `Γ = ∅`, `Δ = ∅`, `φ = ψ = ¬(x = x)`, the printed premise `¬(x = x) ⊢ ¬(x = x)` is valid,
whereas the printed conclusion `⊢ ¬(x = x) ∨ ¬(x = x)` is invalid. -/
theorem printed_impR_unsound :
    let φ : Formula emptySig ℕ := .not (Formula.eqTerm (.var 0) (.var 0))
    Sequent.Valid.{0, 0, 0, 0, 0} (∅ : IndDefSet emptySig) ⟨{φ}, {φ}⟩ ∧
    ¬ Sequent.Valid.{0, 0, 0, 0, 0} (∅ : IndDefSet emptySig) ⟨∅, {.or φ φ}⟩ := by
  intro φ
  constructor
  · rw [Sequent.valid_iff]
    intro M v hant
    exact ⟨φ, Finset.mem_singleton_self _, hant φ (Finset.mem_singleton_self _)⟩
  · intro hval
    rw [Sequent.valid_iff] at hval
    let v0 : ℕ → unitModel.Carrier := fun _ => ()
    rcases hval unitModel v0 (fun _ h => absurd h (Finset.notMem_empty _)) with
      ⟨ψ, hψ, hsat⟩
    rw [Finset.mem_singleton.mp hψ, Formula.realize_or] at hsat
    rcases hsat with h | h <;>
      · rw [Formula.realize_not, Formula.realize_eqTerm] at h
        exact h rfl

end FormalizationNoteWitnesses

end

end Papers.arxiv_2510_14749
