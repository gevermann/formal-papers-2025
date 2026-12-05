module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Karniel, Michael Kaminski,
   "Many-Valued Modal Logic", arXiv:2501.00489, https://arxiv.org/abs/2501.00489, DOI:
   https://doi.org/10.4204/EPTCS.415.13. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Many-Valued Modal Logic: Syntax and Labelled Sequents

Foundational syntax, subformula closure, modal-free fragment, truth-value lattice extrema,
labelled formulas, interval/slice sets, the cross operator $\Gamma^\times$, and finite sequents
for Karniel and Kaminski's many-valued modal logics, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00489.finInf`, `Papers.arxiv_2501_00489.finSup`: totalized infimum and
  supremum on subsets of a finite bounded linear order (`∅ ↦ ⊤` and `∅ ↦ ⊥`).
- `Papers.arxiv_2501_00489.PropSignature`, `Papers.arxiv_2501_00489.Formula`,
  `Papers.arxiv_2501_00489.Formula.complexity`, `Papers.arxiv_2501_00489.Formula.IsSubformula`,
  `Papers.arxiv_2501_00489.Formula.subformulaSet`,
  `Papers.arxiv_2501_00489.Formula.subformulas`,
  `Papers.arxiv_2501_00489.IsSubformulaClosed`,
  `Papers.arxiv_2501_00489.subformulaClosure`, `Papers.arxiv_2501_00489.PropFormula`,
  `Papers.arxiv_2501_00489.Formula.IsPropFormula`: propositional signatures, modal formulas,
  subformula closure, and the modal-free propositional fragment.
- `Papers.arxiv_2501_00489.LabelledFormula`, `Papers.arxiv_2501_00489.labelInterval`,
  `Papers.arxiv_2501_00489.complInterval`, `Papers.arxiv_2501_00489.complSingleton`,
  `Papers.arxiv_2501_00489.labelSlice`, `Papers.arxiv_2501_00489.labelAtLeast`,
  `Papers.arxiv_2501_00489.labelAtMost`, `Papers.arxiv_2501_00489.crossSet`,
  `Papers.arxiv_2501_00489.Sequent`: labelled formulas, interval/slice sets, the cross operator
  $\Gamma^\times$, and finite sequents $\Gamma \rightarrow \Delta$.

## Source correspondence

- Section 2: truth values $\mathbf{V}$, propositional connectives and
  formulas $\mathcal{F}$, labelled formulas $(\varphi, k)$, finite sequents $\Gamma \to \Delta$,
  intervals $[i, j]$, complements $\overline{[i, j]}$, $(\varphi, k)^+$, $(\varphi, k)^-$, and
  Definition 1 for $\Gamma^\times$.
- Section 5: Footnote 11 subformula-closed sets.
- Section 7: modal-free propositional language `PropFormula`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uV uC uP

section TruthValues

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]

/-- Totalized infimum of a subset `T : Set V` in a finite bounded linear order, returning `⊤` when
`T` is empty and the least element of `T` when `T` is nonempty. -/
noncomputable def finInf (T : Set V) : V := by
  classical
  exact T.toFinset.inf id

lemma finInf_def (T : Set V) :
    finInf T = @Finset.inf V V _ _ (by classical exact T.toFinset) id := by
  classical
  rfl

/-- Totalized supremum of a subset `T : Set V` in a finite bounded linear order, returning `⊥` when
`T` is empty and the greatest element of `T` when `T` is nonempty. -/
noncomputable def finSup (T : Set V) : V := by
  classical
  exact T.toFinset.sup id

lemma finSup_def (T : Set V) :
    finSup T = @Finset.sup V V _ _ (by classical exact T.toFinset) id := by
  classical
  rfl

@[simp]
theorem finInf_empty : finInf (∅ : Set V) = ⊤ := by
  classical
  simp [finInf]

@[simp]
theorem finSup_empty : finSup (∅ : Set V) = ⊥ := by
  classical
  simp [finSup]

@[simp]
theorem finInf_singleton (a : V) : finInf ({a} : Set V) = a := by
  classical
  simp [finInf]

@[simp]
theorem finSup_singleton (a : V) : finSup ({a} : Set V) = a := by
  classical
  simp [finSup]

theorem le_finInf_iff {k : V} {T : Set V} : k ≤ finInf T ↔ ∀ x ∈ T, k ≤ x := by
  classical
  simp [finInf, Finset.le_inf_iff]

theorem finSup_le_iff {k : V} {T : Set V} : finSup T ≤ k ↔ ∀ x ∈ T, x ≤ k := by
  classical
  simp [finSup, Finset.sup_le_iff]

theorem finInf_le_of_mem {x : V} {T : Set V} (hx : x ∈ T) : finInf T ≤ x :=
  le_finInf_iff.mp le_rfl x hx

theorem le_finSup_of_mem {x : V} {T : Set V} (hx : x ∈ T) : x ≤ finSup T :=
  finSup_le_iff.mp le_rfl x hx

theorem finInf_mem_of_nonempty {T : Set V} (hne : T.Nonempty) : finInf T ∈ T := by
  classical
  have hne' : T.toFinset.Nonempty := Set.toFinset_nonempty.mpr hne
  have hmem : T.toFinset.inf id ∈ T.toFinset := by
    simpa using Finset.inf_mem_of_nonempty (s := T.toFinset) (f := id) hne'
  exact Set.mem_toFinset.mp hmem

theorem finSup_mem_of_nonempty {T : Set V} (hne : T.Nonempty) : finSup T ∈ T := by
  classical
  have hne' : T.toFinset.Nonempty := Set.toFinset_nonempty.mpr hne
  have hmem : T.toFinset.sup id ∈ T.toFinset := by
    simpa using Finset.sup_mem_of_nonempty (s := T.toFinset) (f := id) hne'
  exact Set.mem_toFinset.mp hmem

theorem isLeast_finInf_of_nonempty {T : Set V} (hne : T.Nonempty) : IsLeast T (finInf T) :=
  ⟨finInf_mem_of_nonempty hne, fun _ hx ↦ finInf_le_of_mem hx⟩

theorem isGreatest_finSup_of_nonempty {T : Set V} (hne : T.Nonempty) : IsGreatest T (finSup T) :=
  ⟨finSup_mem_of_nonempty hne, fun _ hx ↦ le_finSup_of_mem hx⟩

theorem finInf_eq_iff {T : Set V} {k : V} :
    finInf T = k ↔ (∀ x ∈ T, k ≤ x) ∧ (k ≠ ⊤ → k ∈ T) := by
  constructor
  · rintro rfl
    refine ⟨fun x hx ↦ finInf_le_of_mem hx, fun hne ↦ ?_⟩
    by_cases hT : T.Nonempty
    · exact finInf_mem_of_nonempty hT
    · rw [Set.not_nonempty_iff_eq_empty] at hT
      exact absurd (by simp [hT]) hne
  · rintro ⟨hlb, hmem⟩
    refine le_antisymm ?_ (le_finInf_iff.mpr hlb)
    by_cases hk : k = ⊤
    · exact hk ▸ le_top
    · exact finInf_le_of_mem (hmem hk)

theorem finSup_eq_iff {T : Set V} {k : V} :
    finSup T = k ↔ (∀ x ∈ T, x ≤ k) ∧ (k ≠ ⊥ → k ∈ T) := by
  constructor
  · rintro rfl
    refine ⟨fun x hx ↦ le_finSup_of_mem hx, fun hne ↦ ?_⟩
    by_cases hT : T.Nonempty
    · exact finSup_mem_of_nonempty hT
    · rw [Set.not_nonempty_iff_eq_empty] at hT
      exact absurd (by simp [hT]) hne
  · rintro ⟨hub, hmem⟩
    refine le_antisymm (finSup_le_iff.mpr hub) ?_
    by_cases hk : k = ⊥
    · exact hk ▸ bot_le
    · exact le_finSup_of_mem (hmem hk)

theorem finInf_eq_top_iff {T : Set V} : finInf T = ⊤ ↔ ∀ x ∈ T, x = ⊤ := by
  simp [finInf_eq_iff, top_le_iff]

theorem finSup_eq_bot_iff {T : Set V} : finSup T = ⊥ ↔ ∀ x ∈ T, x = ⊥ := by
  simp [finSup_eq_iff, le_bot_iff]

theorem finInf_le_finSup_of_nonempty {T : Set V} (hne : T.Nonempty) : finInf T ≤ finSup T :=
  let ⟨_, hx⟩ := hne
  (finInf_le_of_mem hx).trans (le_finSup_of_mem hx)

theorem finInf_anti {T₁ T₂ : Set V} (h : T₁ ⊆ T₂) : finInf T₂ ≤ finInf T₁ :=
  le_finInf_iff.mpr fun _ hx ↦ finInf_le_of_mem (h hx)

theorem finSup_mono {T₁ T₂ : Set V} (h : T₁ ⊆ T₂) : finSup T₁ ≤ finSup T₂ :=
  finSup_le_iff.mpr fun _ hx ↦ le_finSup_of_mem (h hx)

end TruthValues

section FormulasAndSignatures

/-- A truth-table signature of propositional connectives of arbitrary finite arities over a
truth-value carrier `V`. -/
structure PropSignature.{uC', uV'} (V : Type uV') : Type (max uV' (uC' + 1)) where
  /-- Carrier type of propositional connective symbols. -/
  Conn : Type uC'
  /-- Arity $\ell \in \mathbb{N}$ of each propositional connective. -/
  arity : Conn → ℕ
  /-- Truth table $\ast : \mathbf{V}^{\ell} \to \mathbf{V}$ interpreting each connective. -/
  table : (c : Conn) → (Fin (arity c) → V) → V

/-- Formulas of many-valued modal logic built from propositional variables `P`, propositional
connectives from `S`, and independent modal operators $\Box$ and $\Diamond$. -/
inductive Formula {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP)
  /-- Propositional variable $p \in \mathcal{P}$. -/
  | var (p : P) : Formula S P
  /-- Propositional compound $\ast(\varphi_1, \dots, \varphi_\ell)$. -/
  | conn (c : S.Conn) (args : Fin (S.arity c) → Formula S P) : Formula S P
  /-- Necessity formula $\Box \varphi$. -/
  | box (φ : Formula S P) : Formula S P
  /-- Possibility formula $\Diamond \varphi$. -/
  | dia (φ : Formula S P) : Formula S P

namespace Formula

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

theorem var_injective : Function.Injective (Formula.var (S := S) (P := P)) :=
  fun _ _ h ↦ Formula.var.inj h

theorem box_injective : Function.Injective (Formula.box (S := S) (P := P)) :=
  fun _ _ h ↦ Formula.box.inj h

theorem dia_injective : Function.Injective (Formula.dia (S := S) (P := P)) :=
  fun _ _ h ↦ Formula.dia.inj h

/-- Constructive decidable equality on `Formula S P` whenever `S.Conn` and `P` have
decidable equality. -/
def decEq [DecidableEq S.Conn] [DecidableEq P] : (φ ψ : Formula S P) → Decidable (φ = ψ)
  | .var p, .var q =>
    if h : p = q then isTrue (h ▸ rfl) else isFalse (fun heq ↦ h (Formula.var.inj heq))
  | .var _, .conn _ _ => isFalse (by rintro ⟨⟩)
  | .var _, .box _ => isFalse (by rintro ⟨⟩)
  | .var _, .dia _ => isFalse (by rintro ⟨⟩)
  | .conn _ _, .var _ => isFalse (by rintro ⟨⟩)
  | .conn c₁ a₁, .conn c₂ a₂ =>
    if hc : c₁ = c₂ then by
      subst hc
      let _ : ∀ i : Fin (S.arity c₁), Decidable (a₁ i = a₂ i) :=
        fun i ↦ decEq (a₁ i) (a₂ i)
      exact decidable_of_iff (∀ i : Fin (S.arity c₁), a₁ i = a₂ i)
        ⟨fun h ↦ congrArg (Formula.conn c₁) (funext h),
         fun heq i ↦ by cases heq; rfl⟩
    else isFalse (fun heq ↦ hc (by cases heq; rfl))
  | .conn _ _, .box _ => isFalse (by rintro ⟨⟩)
  | .conn _ _, .dia _ => isFalse (by rintro ⟨⟩)
  | .box _, .var _ => isFalse (by rintro ⟨⟩)
  | .box _, .conn _ _ => isFalse (by rintro ⟨⟩)
  | .box φ, .box ψ =>
    match decEq φ ψ with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun heq ↦ h (Formula.box.inj heq))
  | .box _, .dia _ => isFalse (by rintro ⟨⟩)
  | .dia _, .var _ => isFalse (by rintro ⟨⟩)
  | .dia _, .conn _ _ => isFalse (by rintro ⟨⟩)
  | .dia _, .box _ => isFalse (by rintro ⟨⟩)
  | .dia φ, .dia ψ =>
    match decEq φ ψ with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun heq ↦ h (Formula.dia.inj heq))

instance instDecidableEq [DecidableEq S.Conn] [DecidableEq P] : DecidableEq (Formula S P) :=
  decEq

/-- Structural complexity (operator height) of a modal formula. -/
def complexity : Formula S P → ℕ
  | .var _ => 0
  | .conn _ args => (Finset.univ.sup fun i ↦ (args i).complexity) + 1
  | .box φ => φ.complexity + 1
  | .dia φ => φ.complexity + 1

lemma complexity_def (φ : Formula S P) :
    φ.complexity = match φ with
      | .var _ => 0
      | .conn _ args => (Finset.univ.sup fun i ↦ (args i).complexity) + 1
      | .box ψ => ψ.complexity + 1
      | .dia ψ => ψ.complexity + 1 := by
  cases φ <;> rfl

@[simp, grind =]
theorem complexity_var (p : P) : (Formula.var p : Formula S P).complexity = 0 := rfl

@[simp, grind =]
theorem complexity_conn (c : S.Conn) (args : Fin (S.arity c) → Formula S P) :
    (Formula.conn c args).complexity = (Finset.univ.sup fun i ↦ (args i).complexity) + 1 :=
  rfl

@[simp, grind =]
theorem complexity_box (φ : Formula S P) : (Formula.box φ).complexity = φ.complexity + 1 := rfl

@[simp, grind =]
theorem complexity_dia (φ : Formula S P) : (Formula.dia φ).complexity = φ.complexity + 1 := rfl

theorem complexity_arg_lt (c : S.Conn) (args : Fin (S.arity c) → Formula S P)
    (i : Fin (S.arity c)) :
    (args i).complexity < (Formula.conn c args).complexity :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ (args j).complexity) (Finset.mem_univ i))

/-- Subformula relation `IsSubformula ψ φ`, holding when `ψ` is a subformula of `φ`. -/
inductive IsSubformula : Formula S P → Formula S P → Prop
  | refl (φ : Formula S P) : IsSubformula φ φ
  | conn {c : S.Conn} {args : Fin (S.arity c) → Formula S P} {ψ : Formula S P}
      (i : Fin (S.arity c)) : IsSubformula ψ (args i) → IsSubformula ψ (.conn c args)
  | box {φ ψ : Formula S P} : IsSubformula ψ φ → IsSubformula ψ (.box φ)
  | dia {φ ψ : Formula S P} : IsSubformula ψ φ → IsSubformula ψ (.dia φ)

theorem IsSubformula.rfl (φ : Formula S P) : IsSubformula φ φ :=
  IsSubformula.refl φ

theorem IsSubformula.conn_arg {c : S.Conn} {args : Fin (S.arity c) → Formula S P}
    (i : Fin (S.arity c)) : IsSubformula (args i) (.conn c args) :=
  IsSubformula.conn i (IsSubformula.refl (args i))

theorem IsSubformula.box_self (φ : Formula S P) : IsSubformula φ (.box φ) :=
  IsSubformula.box (IsSubformula.refl φ)

theorem IsSubformula.dia_self (φ : Formula S P) : IsSubformula φ (.dia φ) :=
  IsSubformula.dia (IsSubformula.refl φ)

theorem IsSubformula.trans {χ ψ φ : Formula S P}
    (h₁ : IsSubformula χ ψ) (h₂ : IsSubformula ψ φ) : IsSubformula χ φ := by
  induction h₂ with
  | refl => exact h₁
  | conn i _ ih => exact IsSubformula.conn i (ih h₁)
  | box _ ih => exact IsSubformula.box (ih h₁)
  | dia _ ih => exact IsSubformula.dia (ih h₁)

theorem IsSubformula.complexity_le {ψ φ : Formula S P} (h : IsSubformula ψ φ) :
    ψ.complexity ≤ φ.complexity := by
  induction h with
  | refl => exact le_rfl
  | conn i _ ih => exact ih.trans (complexity_arg_lt _ _ i).le
  | box _ ih => exact ih.trans (Nat.le_succ _)
  | dia _ ih => exact ih.trans (Nat.le_succ _)

@[simp, grind =]
theorem isSubformula_var_iff {ψ : Formula S P} {p : P} :
    IsSubformula ψ (.var p) ↔ ψ = .var p := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact IsSubformula.refl _

@[simp, grind =]
theorem isSubformula_conn_iff {ψ : Formula S P} {c : S.Conn}
    {args : Fin (S.arity c) → Formula S P} :
    IsSubformula ψ (.conn c args) ↔ ψ = .conn c args ∨ ∃ i, IsSubformula ψ (args i) := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | conn i hi => exact Or.inr ⟨i, hi⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact IsSubformula.refl _
    · exact IsSubformula.conn i hi

@[simp, grind =]
theorem isSubformula_box_iff {ψ φ : Formula S P} :
    IsSubformula ψ (.box φ) ↔ ψ = .box φ ∨ IsSubformula ψ φ := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | box h' => exact Or.inr h'
  · rintro (rfl | h')
    · exact IsSubformula.refl _
    · exact IsSubformula.box h'

@[simp, grind =]
theorem isSubformula_dia_iff {ψ φ : Formula S P} :
    IsSubformula ψ (.dia φ) ↔ ψ = .dia φ ∨ IsSubformula ψ φ := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | dia h' => exact Or.inr h'
  · rintro (rfl | h')
    · exact IsSubformula.refl _
    · exact IsSubformula.dia h'

/-- The set `{ψ | ψ.IsSubformula φ}` of all subformulas of `φ`. -/
def subformulaSet (φ : Formula S P) : Set (Formula S P) :=
  {ψ : Formula S P | ψ.IsSubformula φ}

@[simp, grind =]
theorem mem_subformulaSet_iff {ψ φ : Formula S P} :
    ψ ∈ φ.subformulaSet ↔ ψ.IsSubformula φ := Iff.rfl

theorem self_mem_subformulaSet (φ : Formula S P) : φ ∈ φ.subformulaSet :=
  IsSubformula.refl φ

theorem finite_subformulas (φ : Formula S P) : φ.subformulaSet.Finite := by
  induction φ with
  | var p =>
    have hset : (Formula.var p : Formula S P).subformulaSet = {.var p} := by
      ext ψ
      simp
    exact hset ▸ Set.finite_singleton _
  | conn c args ih =>
    have hset : (Formula.conn c args).subformulaSet =
        {.conn c args} ∪ ⋃ i : Fin (S.arity c), (args i).subformulaSet := by
      ext ψ
      simp
    rw [hset]
    exact (Set.finite_singleton _).union (Set.finite_iUnion ih)
  | box φ ih =>
    have hset : (Formula.box φ).subformulaSet = {.box φ} ∪ φ.subformulaSet := by
      ext ψ
      simp
    rw [hset]
    exact (Set.finite_singleton _).union ih
  | dia φ ih =>
    have hset : (Formula.dia φ).subformulaSet = {.dia φ} ∪ φ.subformulaSet := by
      ext ψ
      simp
    rw [hset]
    exact (Set.finite_singleton _).union ih

/-- The finite set of all subformulas of `φ` packaged as a `Finset`. -/
noncomputable def subformulas (φ : Formula S P) : Finset (Formula S P) :=
  (φ.finite_subformulas).toFinset

@[simp, grind =]
theorem mem_subformulas_iff {ψ φ : Formula S P} :
    ψ ∈ φ.subformulas ↔ ψ.IsSubformula φ :=
  Set.Finite.mem_toFinset (φ.finite_subformulas)

theorem self_mem_subformulas (φ : Formula S P) : φ ∈ φ.subformulas :=
  mem_subformulas_iff.mpr (IsSubformula.refl φ)

end Formula

/-- A set `Φ` of modal formulas is *subformula-closed* if every subformula of an element of `Φ`
also belongs to `Φ`. -/
def IsSubformulaClosed {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (Φ : Set (Formula S P)) : Prop :=
  ∀ ⦃φ ψ : Formula S P⦄, φ ∈ Φ → ψ.IsSubformula φ → ψ ∈ Φ

lemma isSubformulaClosed_def {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (Φ : Set (Formula S P)) :
    IsSubformulaClosed Φ = ∀ ⦃φ ψ : Formula S P⦄, φ ∈ Φ → ψ.IsSubformula φ → ψ ∈ Φ := rfl

@[simp, grind =]
theorem isSubformulaClosed_iff {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    {Φ : Set (Formula S P)} :
    IsSubformulaClosed Φ ↔ ∀ ⦃φ ψ : Formula S P⦄, φ ∈ Φ → ψ.IsSubformula φ → ψ ∈ Φ :=
  Iff.rfl

namespace IsSubformulaClosed

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

theorem conn_mem_imp_arg_mem {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ)
    {c : S.Conn} {args : Fin (S.arity c) → Formula S P} (h : .conn c args ∈ Φ)
    (i : Fin (S.arity c)) : args i ∈ Φ :=
  hΦ h (Formula.IsSubformula.conn_arg i)

theorem box_mem_imp_mem {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ)
    {φ : Formula S P} (h : .box φ ∈ Φ) : φ ∈ Φ :=
  hΦ h (Formula.IsSubformula.box_self φ)

theorem dia_mem_imp_mem {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ)
    {φ : Formula S P} (h : .dia φ ∈ Φ) : φ ∈ Φ :=
  hΦ h (Formula.IsSubformula.dia_self φ)

end IsSubformulaClosed

/-- The subformula closure of a set `Φ` of modal formulas. -/
def subformulaClosure {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (Φ : Set (Formula S P)) : Set (Formula S P) :=
  {ψ : Formula S P | ∃ φ ∈ Φ, ψ.IsSubformula φ}

@[simp, grind =]
theorem mem_subformulaClosure_iff {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    {Φ : Set (Formula S P)} {ψ : Formula S P} :
    ψ ∈ subformulaClosure Φ ↔ ∃ φ ∈ Φ, ψ.IsSubformula φ := Iff.rfl

theorem subset_subformulaClosure {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (Φ : Set (Formula S P)) : Φ ⊆ subformulaClosure Φ :=
  fun φ hφ ↦ ⟨φ, hφ, Formula.IsSubformula.refl φ⟩

theorem isSubformulaClosed_subformulaClosure {V : Type uV} {S : PropSignature.{uC, uV} V}
    {P : Type uP} (Φ : Set (Formula S P)) : IsSubformulaClosed (subformulaClosure Φ) := by
  rintro φ ψ ⟨χ, hχ, hφχ⟩ hψφ
  exact ⟨χ, hχ, hψφ.trans hφχ⟩

theorem subformulaClosure_finite {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    {Φ : Set (Formula S P)} (hΦ : Φ.Finite) : (subformulaClosure Φ).Finite := by
  have heq : subformulaClosure Φ = ⋃ φ ∈ Φ, φ.subformulaSet := by
    ext ψ
    simp [Set.mem_iUnion]
  rw [heq]
  exact hΦ.biUnion fun φ _ ↦ φ.finite_subformulas

/-- Modal-free propositional formulas built from `P` and `S` (the language of many-valued
intuitionistic logic). -/
inductive PropFormula {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP)
  | var (p : P) : PropFormula S P
  | conn (c : S.Conn) (args : Fin (S.arity c) → PropFormula S P) : PropFormula S P

namespace PropFormula

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Canonical syntactic embedding of a modal-free propositional formula into `Formula S P`. -/
def toFormula : PropFormula S P → Formula S P
  | .var p => .var p
  | .conn c args => .conn c (fun i ↦ (args i).toFormula)

@[simp, grind =]
theorem toFormula_var (p : P) : (PropFormula.var p : PropFormula S P).toFormula = .var p := rfl

@[simp, grind =]
theorem toFormula_conn (c : S.Conn) (args : Fin (S.arity c) → PropFormula S P) :
    (PropFormula.conn c args).toFormula = .conn c (fun i ↦ (args i).toFormula) := rfl

theorem toFormula_injective : Function.Injective (toFormula (S := S) (P := P)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p =>
    cases ψ with
    | var q => exact congrArg var (Formula.var.inj h)
    | conn _ _ => cases h
  | conn c₁ a₁ ih =>
    cases ψ with
    | var _ => cases h
    | conn c₂ a₂ =>
      simp only [toFormula_conn, Formula.conn.injEq] at h
      rcases h with ⟨rfl, ha⟩
      refine congrArg (conn c₁) (funext fun i ↦ ih i ?_)
      have ha' := heq_iff_eq.mp ha
      exact congrFun ha' i

@[simp]
theorem toFormula_inj {φ ψ : PropFormula S P} : φ.toFormula = ψ.toFormula ↔ φ = ψ :=
  toFormula_injective.eq_iff

/-- Constructive decidable equality on `PropFormula S P`. -/
def decEq [DecidableEq S.Conn] [DecidableEq P] : (φ ψ : PropFormula S P) → Decidable (φ = ψ)
  | .var p, .var q =>
    if h : p = q then isTrue (h ▸ rfl) else isFalse (fun heq ↦ h (PropFormula.var.inj heq))
  | .var _, .conn _ _ => isFalse (by rintro ⟨⟩)
  | .conn _ _, .var _ => isFalse (by rintro ⟨⟩)
  | .conn c₁ a₁, .conn c₂ a₂ =>
    if hc : c₁ = c₂ then by
      subst hc
      let _ : ∀ i : Fin (S.arity c₁), Decidable (a₁ i = a₂ i) :=
        fun i ↦ decEq (a₁ i) (a₂ i)
      exact decidable_of_iff (∀ i : Fin (S.arity c₁), a₁ i = a₂ i)
        ⟨fun h ↦ congrArg (PropFormula.conn c₁) (funext h),
         fun heq i ↦ by cases heq; rfl⟩
    else isFalse (fun heq ↦ hc (by cases heq; rfl))

instance instDecidableEq [DecidableEq S.Conn] [DecidableEq P] : DecidableEq (PropFormula S P) :=
  decEq

/-- Structural complexity of a modal-free propositional formula. -/
def complexity : PropFormula S P → ℕ
  | .var _ => 0
  | .conn _ args => (Finset.univ.sup fun i ↦ (args i).complexity) + 1

@[simp]
theorem complexity_toFormula (φ : PropFormula S P) : φ.toFormula.complexity = φ.complexity := by
  induction φ with
  | var p => rfl
  | conn c args ih => simp [toFormula, complexity, ih]

end PropFormula

/-- Predicate identifying modal formulas belonging to the modal-free propositional fragment. -/
def Formula.IsPropFormula {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) : Prop :=
  φ ∈ Set.range (PropFormula.toFormula (S := S) (P := P))

@[simp]
theorem Formula.isPropFormula_toFormula {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : PropFormula S P) : φ.toFormula.IsPropFormula :=
  ⟨φ, rfl⟩

@[simp]
theorem Formula.isPropFormula_var {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (p : P) : (Formula.var p : Formula S P).IsPropFormula :=
  ⟨.var p, rfl⟩

@[simp]
theorem Formula.isPropFormula_conn_iff {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    {c : S.Conn} {args : Fin (S.arity c) → Formula S P} :
    (Formula.conn c args).IsPropFormula ↔ ∀ i, (args i).IsPropFormula := by
  classical
  constructor
  · rintro ⟨ψ, hψ⟩ i
    cases ψ with
    | var _ => cases hψ
    | conn c' a' =>
      have hc : c' = c := by cases hψ; rfl
      subst hc
      exact ⟨a' i, by cases hψ; rfl⟩
  · intro h
    refine ⟨.conn c (fun i ↦ Classical.choose (h i)), ?_⟩
    exact congrArg (Formula.conn c) (funext fun i ↦ Classical.choose_spec (h i))

@[simp]
theorem Formula.not_isPropFormula_box {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) : ¬ (Formula.box φ).IsPropFormula := by
  rintro ⟨ψ, hψ⟩
  cases ψ <;> cases hψ

@[simp]
theorem Formula.not_isPropFormula_dia {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}
    (φ : Formula S P) : ¬ (Formula.dia φ).IsPropFormula := by
  rintro ⟨ψ, hψ⟩
  cases ψ <;> cases hψ

end FormulasAndSignatures

section LabelledSequents

/-- A labelled formula $(\varphi, k)$, associating a truth value $k \in \mathbf{V}$ with a
modal formula $\varphi$. -/
abbrev LabelledFormula {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP uV) :=
  Formula S P × V

section SlicesNoOrder

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Complement $\overline{\{k\}} = \mathbf{V} \setminus \{k\}$ of a singleton truth value. -/
def complSingleton (k : V) : Set V :=
  ({k} : Set V)ᶜ

@[simp, grind =]
theorem mem_complSingleton_iff {k j : V} : j ∈ complSingleton k ↔ j ≠ k :=
  Iff.rfl

/-- Labelled-formula slice $\{\varphi\} \times K$ for a formula `φ` and truth-value set `K`. -/
def labelSlice (φ : Formula S P) (K : Set V) : Set (LabelledFormula S P) :=
  {φ} ×ˢ K

@[simp, grind =]
theorem mem_labelSlice_iff {φ : Formula S P} {K : Set V} {lf : LabelledFormula S P} :
    lf ∈ labelSlice φ K ↔ lf.1 = φ ∧ lf.2 ∈ K := by
  simp [labelSlice]

@[simp]
theorem labelSlice_empty (φ : Formula S P) : labelSlice φ (∅ : Set V) = ∅ := by
  ext lf
  simp

theorem labelSlice_finite [Finite V] (φ : Formula S P) (K : Set V) :
    (labelSlice φ K).Finite := by
  have heq : labelSlice φ K = (fun k : V ↦ (φ, k)) '' K := by
    ext ⟨ψ, k⟩
    simp [labelSlice, eq_comm, and_comm]
  rw [heq]
  exact (Set.toFinite K).image _

end SlicesNoOrder

section IntervalsAndCross

variable {V : Type uV} [LinearOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Closed truth-value interval $[i, j] = \{k \in \mathbf{V} \mid i \le k \le j\}$; empty when
$i > j$. -/
def labelInterval (i j : V) : Set V :=
  Set.Icc i j

@[simp, grind =]
theorem mem_labelInterval_iff {i j k : V} : k ∈ labelInterval i j ↔ i ≤ k ∧ k ≤ j :=
  Iff.rfl

theorem labelInterval_eq_empty_of_lt {i j : V} (h : j < i) : labelInterval i j = ∅ :=
  Set.Icc_eq_empty_of_lt h

/-- Complement $\overline{[i, j]} = \mathbf{V} \setminus [i, j]$ of a truth-value interval. -/
def complInterval (i j : V) : Set V :=
  (labelInterval i j)ᶜ

@[simp, grind =]
theorem mem_complInterval_iff {i j k : V} : k ∈ complInterval i j ↔ k < i ∨ j < k := by
  simp only [complInterval, Set.mem_compl_iff, mem_labelInterval_iff, not_and, not_le]
  constructor
  · intro h
    rcases lt_or_ge k i with hlt | hle
    · exact Or.inl hlt
    · exact Or.inr (h hle)
  · rintro (hlt | hlt) hle
    · exact absurd hle (not_le_of_gt hlt)
    · exact hlt

theorem complInterval_eq_Iio_union_Ioi (i j : V) :
    complInterval i j = Set.Iio i ∪ Set.Ioi j := by
  ext k
  simp [mem_complInterval_iff]

theorem complInterval_eq_univ_of_lt {i j : V} (h : j < i) : complInterval i j = Set.univ := by
  simp [complInterval, labelInterval_eq_empty_of_lt h]

/-- Upper labelled slice $(\varphi, k)^+ = \{\varphi\} \times [k, \top]$. -/
def labelAtLeast (φ : Formula S P) (k : V) : Set (LabelledFormula S P) :=
  labelSlice φ (Set.Ici k)

@[simp, grind =]
theorem mem_labelAtLeast_iff {φ : Formula S P} {k : V} {lf : LabelledFormula S P} :
    lf ∈ labelAtLeast φ k ↔ lf.1 = φ ∧ k ≤ lf.2 := by
  simp [labelAtLeast]

theorem labelAtLeast_eq_labelSlice_interval_top [BoundedOrder V]
    (φ : Formula S P) (k : V) :
    labelAtLeast φ k = labelSlice φ (labelInterval k ⊤) := by
  ext lf
  simp [le_top]

theorem labelAtLeast_finite [Finite V] (φ : Formula S P) (k : V) :
    (labelAtLeast φ k).Finite :=
  labelSlice_finite φ _

/-- Lower labelled slice $(\varphi, k)^- = \{\varphi\} \times [\bot, k]$. -/
def labelAtMost (φ : Formula S P) (k : V) : Set (LabelledFormula S P) :=
  labelSlice φ (Set.Iic k)

@[simp, grind =]
theorem mem_labelAtMost_iff {φ : Formula S P} {k : V} {lf : LabelledFormula S P} :
    lf ∈ labelAtMost φ k ↔ lf.1 = φ ∧ lf.2 ≤ k := by
  simp [labelAtMost]

theorem labelAtMost_eq_labelSlice_interval_bot [BoundedOrder V]
    (φ : Formula S P) (k : V) :
    labelAtMost φ k = labelSlice φ (labelInterval ⊥ k) := by
  ext lf
  simp [bot_le]

theorem labelAtMost_finite [Finite V] (φ : Formula S P) (k : V) :
    (labelAtMost φ k).Finite :=
  labelSlice_finite φ _

/-- The cross set $\Gamma^\times$ of a set $\Gamma$ of labelled formulas:
$\bigcup \{\{\psi\} \times \overline{[i_\psi, j_\psi]} \mid (\Box\psi, i_\psi),
(\Diamond\psi, j_\psi) \in \Gamma\}$. -/
def crossSet (Γ : Set (LabelledFormula S P)) : Set (LabelledFormula S P) :=
  {lf | ∃ i j : V, (.box lf.1, i) ∈ Γ ∧ (.dia lf.1, j) ∈ Γ ∧ lf.2 ∈ complInterval i j}

lemma crossSet_def (Γ : Set (LabelledFormula S P)) :
    crossSet Γ =
      {lf | ∃ i j : V, (.box lf.1, i) ∈ Γ ∧ (.dia lf.1, j) ∈ Γ ∧ lf.2 ∈ complInterval i j} :=
  rfl

@[simp, grind =]
theorem mem_crossSet_iff {Γ : Set (LabelledFormula S P)} {lf : LabelledFormula S P} :
    lf ∈ crossSet Γ ↔
      ∃ i j : V, (.box lf.1, i) ∈ Γ ∧ (.dia lf.1, j) ∈ Γ ∧ lf.2 ∈ complInterval i j :=
  Iff.rfl

theorem crossSet_eq_biUnion (Γ : Set (LabelledFormula S P)) :
    crossSet Γ =
      ⋃ (ψ : Formula S P) (i : V) (_ : (.box ψ, i) ∈ Γ) (j : V) (_ : (.dia ψ, j) ∈ Γ),
        labelSlice ψ (complInterval i j) := by
  ext ⟨ψ, k⟩
  simp [Set.mem_iUnion]

theorem crossSet_mono {Γ₁ Γ₂ : Set (LabelledFormula S P)} (h : Γ₁ ⊆ Γ₂) :
    crossSet Γ₁ ⊆ crossSet Γ₂ := by
  rintro lf ⟨i, j, hi, hj, hmem⟩
  exact ⟨i, j, h hi, h hj, hmem⟩

theorem crossSet_finite [Finite V] {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) :
    (crossSet Γ).Finite := by
  have hfst : (Formula.box ⁻¹' (Prod.fst '' Γ)).Finite :=
    (hΓ.image Prod.fst).preimage Formula.box_injective.injOn
  have huni : (⋃ ψ ∈ Formula.box ⁻¹' (Prod.fst '' Γ), labelSlice ψ Set.univ).Finite :=
    hfst.biUnion fun ψ _ ↦ labelSlice_finite ψ Set.univ
  refine huni.subset ?_
  rintro ⟨ψ, k⟩ ⟨i, j, hi, _, _⟩
  exact Set.mem_biUnion ⟨(.box ψ, i), hi, rfl⟩ (by simp)

end IntervalsAndCross

/-- A finite sequent $\Gamma \rightarrow \Delta$ of labelled formulas, consisting of a finite
antecedent set $\Gamma$ and a finite succedent set $\Delta$. -/
@[ext]
structure Sequent {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) where
  /-- Finite antecedent set $\Gamma$ of labelled formulas. -/
  antecedent : Set (LabelledFormula S P)
  /-- Finiteness proof for `antecedent`. -/
  antecedent_finite : antecedent.Finite
  /-- Finite succedent set $\Delta$ of labelled formulas. -/
  succedent : Set (LabelledFormula S P)
  /-- Finiteness proof for `succedent`. -/
  succedent_finite : succedent.Finite

namespace Sequent

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- The empty sequent $\rightarrow$. -/
def empty : Sequent S P where
  antecedent := ∅
  antecedent_finite := Set.finite_empty
  succedent := ∅
  succedent_finite := Set.finite_empty

@[simp, grind =]
theorem antecedent_empty : (Sequent.empty : Sequent S P).antecedent = ∅ := rfl

@[simp, grind =]
theorem succedent_empty : (Sequent.empty : Sequent S P).succedent = ∅ := rfl

/-- Singleton sequent `(lhs) → (rhs)`. -/
def singleton (lhs rhs : LabelledFormula S P) : Sequent S P where
  antecedent := {lhs}
  antecedent_finite := Set.finite_singleton lhs
  succedent := {rhs}
  succedent_finite := Set.finite_singleton rhs

@[simp, grind =]
theorem antecedent_singleton (lhs rhs : LabelledFormula S P) :
    (Sequent.singleton lhs rhs).antecedent = {lhs} := rfl

@[simp, grind =]
theorem succedent_singleton (lhs rhs : LabelledFormula S P) :
    (Sequent.singleton lhs rhs).succedent = {rhs} := rfl

/-- Construct a `Sequent` from a pair of `Finset`s of labelled formulas. -/
def ofFinset (Γ Δ : Finset (LabelledFormula S P)) : Sequent S P where
  antecedent := (Γ : Set (LabelledFormula S P))
  antecedent_finite := Γ.finite_toSet
  succedent := (Δ : Set (LabelledFormula S P))
  succedent_finite := Δ.finite_toSet

@[simp, grind =]
theorem antecedent_ofFinset (Γ Δ : Finset (LabelledFormula S P)) :
    (Sequent.ofFinset Γ Δ).antecedent = (Γ : Set (LabelledFormula S P)) := rfl

@[simp, grind =]
theorem succedent_ofFinset (Γ Δ : Finset (LabelledFormula S P)) :
    (Sequent.ofFinset Γ Δ).succedent = (Δ : Set (LabelledFormula S P)) := rfl

/-- Noncomputable equivalence between `Sequent S P` and pairs of `Finset (LabelledFormula S P)`.
-/
noncomputable def equivFinsetProd :
    Sequent S P ≃ Finset (LabelledFormula S P) × Finset (LabelledFormula S P) where
  toFun s := (s.antecedent_finite.toFinset, s.succedent_finite.toFinset)
  invFun p := ofFinset p.1 p.2
  left_inv s := by
    ext x <;> simp
  right_inv p := by
    ext x <;> simp

/-- Insert a labelled formula into the antecedent of a sequent. -/
def insertLeft (lf : LabelledFormula S P) (s : Sequent S P) : Sequent S P where
  antecedent := insert lf s.antecedent
  antecedent_finite := s.antecedent_finite.insert lf
  succedent := s.succedent
  succedent_finite := s.succedent_finite

/-- Insert a labelled formula into the succedent of a sequent. -/
def insertRight (lf : LabelledFormula S P) (s : Sequent S P) : Sequent S P where
  antecedent := s.antecedent
  antecedent_finite := s.antecedent_finite
  succedent := insert lf s.succedent
  succedent_finite := s.succedent_finite.insert lf

/-- Union of two sequents: `(Γ₁ ∪ Γ₂) → (Δ₁ ∪ Δ₂)`. -/
def union (s₁ s₂ : Sequent S P) : Sequent S P where
  antecedent := s₁.antecedent ∪ s₂.antecedent
  antecedent_finite := s₁.antecedent_finite.union s₂.antecedent_finite
  succedent := s₁.succedent ∪ s₂.succedent
  succedent_finite := s₁.succedent_finite.union s₂.succedent_finite

@[simp, grind =]
theorem antecedent_insertLeft (lf : LabelledFormula S P) (s : Sequent S P) :
    (s.insertLeft lf).antecedent = insert lf s.antecedent := rfl

@[simp, grind =]
theorem succedent_insertLeft (lf : LabelledFormula S P) (s : Sequent S P) :
    (s.insertLeft lf).succedent = s.succedent := rfl

@[simp, grind =]
theorem antecedent_insertRight (lf : LabelledFormula S P) (s : Sequent S P) :
    (s.insertRight lf).antecedent = s.antecedent := rfl

@[simp, grind =]
theorem succedent_insertRight (lf : LabelledFormula S P) (s : Sequent S P) :
    (s.insertRight lf).succedent = insert lf s.succedent := rfl

@[simp, grind =]
theorem antecedent_union (s₁ s₂ : Sequent S P) :
    (s₁.union s₂).antecedent = s₁.antecedent ∪ s₂.antecedent := rfl

@[simp, grind =]
theorem succedent_union (s₁ s₂ : Sequent S P) :
    (s₁.union s₂).succedent = s₁.succedent ∪ s₂.succedent := rfl

end Sequent

end LabelledSequents

end Papers.arxiv_2501_00489
