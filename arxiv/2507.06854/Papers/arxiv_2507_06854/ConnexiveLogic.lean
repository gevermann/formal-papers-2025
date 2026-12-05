module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Ayhan, Hrafn Valtýr Oddsson,
   "Proof-Theoretic Functional Completeness for the Connexive Logic C", arXiv:2507.06854 (v1),
   https://arxiv.org/abs/2507.06854v1, DOI: https://doi.org/10.1007/s11225-025-10200-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Defs

/-!
# Connexive Logic `C`: Propositional Syntax, Semantics, and Natural Deduction `NC`

Propositional syntax, four-valued support semantics, and the bilateral natural deduction system
$\mathtt{NC}$ for Wansing's connexive logic $\mathtt{C}$.

## Main declarations

- `CFormula`: formulas over atomic propositions `α` with strong negation ${\sim}$, conjunction
  $\wedge$, disjunction $\vee$, and connexive implication $\rightarrow$.
- `NCDeriv`, `NCProves`: bilateral natural deduction calculus $\mathtt{NC}$ and provability.
- `CVal`, `CFormula.eval`, `CFormula.evalPos`, `CFormula.evalNeg`: four-valued support-of-truth and
  support-of-falsity semantics, with soundness (`NCDeriv.sound`).
- `IsConnexiveLogic`, `nc_isConnexive`: verification of Aristotle's theses (`AT`, `AT'`), Boethius'
  theses (`BT`, `BT'`), hyperconnexive converses, non-symmetry of implication, provable
  contradictions (`nc_contradiction_1`, `nc_contradiction_2`), paraconsistency
  (`nc_paraconsistent`), and non-triviality (`nc_nonTrivial`).

## Source correspondence

- Source file `Ayhan_Oddsson_2025_Prooftheoretic_Functional_Completeness_for_C.tex`
  (`arXiv:2507.06854v1`):
  - Section 2: Definition 1 (`IsConnexiveLogic`), calculus $\mathtt{NC}$ (`NCDeriv`),
    hyperconnexivity (footnote 4), and contradictory theorems (`nc_contradiction_1`,
    `nc_contradiction_2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_06854

universe u

/-! ### Propositional Syntax of `C` -/

/-- Formulas of the connexive logic $\mathtt{C}$ over atomic propositions `α`. -/
inductive CFormula (α : Type u) : Type u
  /-- Atomic proposition $p$. -/
  | atom (p : α) : CFormula α
  /-- Strong negation ${\sim} A$. -/
  | neg (A : CFormula α) : CFormula α
  /-- Conjunction $A \wedge B$. -/
  | conj (A B : CFormula α) : CFormula α
  /-- Disjunction $A \vee B$. -/
  | disj (A B : CFormula α) : CFormula α
  /-- Connexive implication $A \rightarrow B$. -/
  | imp (A B : CFormula α) : CFormula α
  deriving DecidableEq, Repr

namespace CFormula

variable {α : Type u}

/-- `CFormula α` is inhabited whenever `α` is inhabited. -/
instance instInhabited [Inhabited α] : Inhabited (CFormula α) := ⟨.atom default⟩

/-- Bilateral complexity weight of a `CFormula` for cut elimination in $\mathtt{G3C}$. -/
@[expose, simp] def weight : CFormula α → ℕ
  | atom _ => 0
  | neg (atom _) => 0
  | neg (neg A) => A.weight + 1
  | neg (conj A B) => (neg A).weight + (neg B).weight + 1
  | neg (disj A B) => (neg A).weight + (neg B).weight + 1
  | neg (imp A B) => A.weight + (neg B).weight + 1
  | conj A B => A.weight + B.weight + 1
  | disj A B => A.weight + B.weight + 1
  | imp A B => A.weight + B.weight + 1

/-- Weight of an atomic formula is `0`. -/
theorem weight_atom (p : α) : (atom p).weight = 0 := by simp [weight]

/-- Weight of a negated atomic formula is `0`. -/
theorem weight_neg_atom (p : α) : (neg (atom p)).weight = 0 := by simp [weight]

/-- Weight of a double negation. -/
theorem weight_neg_neg (A : CFormula α) : (neg (neg A)).weight = A.weight + 1 := by
  simp [weight]

/-- Weight of a negated conjunction. -/
theorem weight_neg_conj (A B : CFormula α) :
    (neg (conj A B)).weight = (neg A).weight + (neg B).weight + 1 := by simp [weight]

/-- Weight of a negated disjunction. -/
theorem weight_neg_disj (A B : CFormula α) :
    (neg (disj A B)).weight = (neg A).weight + (neg B).weight + 1 := by simp [weight]

/-- Weight of a negated implication. -/
theorem weight_neg_imp (A B : CFormula α) :
    (neg (imp A B)).weight = A.weight + (neg B).weight + 1 := by simp [weight]

/-- Weight of a conjunction. -/
theorem weight_conj (A B : CFormula α) :
    (conj A B).weight = A.weight + B.weight + 1 := by simp [weight]

/-- Weight of a disjunction. -/
theorem weight_disj (A B : CFormula α) :
    (disj A B).weight = A.weight + B.weight + 1 := by simp [weight]

/-- Weight of an implication. -/
theorem weight_imp (A B : CFormula α) :
    (imp A B).weight = A.weight + B.weight + 1 := by simp [weight]

end CFormula

/-! ### Natural Deduction Calculus `NC` -/

/-- Derivation trees in the bilateral natural deduction calculus $\mathtt{NC}$ for $\mathtt{C}$. -/
inductive NCDeriv {α : Type u} : List (CFormula α) → CFormula α → Type u
  /-- Assumption rule $A \in \Gamma \vdash A$. -/
  | ax {Γ : List (CFormula α)} {A : CFormula α} (h : A ∈ Γ) : NCDeriv Γ A
  /-- Double negation introduction ${\sim}{\sim}I$. -/
  | negNegI {Γ : List (CFormula α)} {A : CFormula α} :
      NCDeriv Γ A → NCDeriv Γ (.neg (.neg A))
  /-- Double negation elimination ${\sim}{\sim}E$. -/
  | negNegE {Γ : List (CFormula α)} {A : CFormula α} :
      NCDeriv Γ (.neg (.neg A)) → NCDeriv Γ A
  /-- Conjunction introduction $\wedge I$. -/
  | andI {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ A → NCDeriv Γ B → NCDeriv Γ (.conj A B)
  /-- Left conjunction elimination $\wedge E_1$. -/
  | andE1 {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ (.conj A B) → NCDeriv Γ A
  /-- Right conjunction elimination $\wedge E_2$. -/
  | andE2 {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ (.conj A B) → NCDeriv Γ B
  /-- First negated conjunction introduction ${\sim}\wedge I_1$. -/
  | negAndI1 {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ (.neg A) → NCDeriv Γ (.neg (.conj A B))
  /-- Second negated conjunction introduction ${\sim}\wedge I_2$. -/
  | negAndI2 {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ (.neg B) → NCDeriv Γ (.neg (.conj A B))
  /-- Negated conjunction elimination ${\sim}\wedge E$. -/
  | negAndE {Γ : List (CFormula α)} {A B C : CFormula α} :
      NCDeriv Γ (.neg (.conj A B)) →
      NCDeriv (.neg A :: Γ) C →
      NCDeriv (.neg B :: Γ) C →
      NCDeriv Γ C
  /-- First disjunction introduction $\vee I_1$. -/
  | orI1 {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ A → NCDeriv Γ (.disj A B)
  /-- Second disjunction introduction $\vee I_2$. -/
  | orI2 {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ B → NCDeriv Γ (.disj A B)
  /-- Disjunction elimination $\vee E$. -/
  | orE {Γ : List (CFormula α)} {A B C : CFormula α} :
      NCDeriv Γ (.disj A B) →
      NCDeriv (A :: Γ) C →
      NCDeriv (B :: Γ) C →
      NCDeriv Γ C
  /-- Negated disjunction introduction ${\sim}\vee I$. -/
  | negOrI {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ (.neg A) → NCDeriv Γ (.neg B) → NCDeriv Γ (.neg (.disj A B))
  /-- First negated disjunction elimination ${\sim}\vee E_1$. -/
  | negOrE1 {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ (.neg (.disj A B)) → NCDeriv Γ (.neg A)
  /-- Second negated disjunction elimination ${\sim}\vee E_2$. -/
  | negOrE2 {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ (.neg (.disj A B)) → NCDeriv Γ (.neg B)
  /-- Implication introduction $\rightarrow I$. -/
  | impI {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv (A :: Γ) B → NCDeriv Γ (.imp A B)
  /-- Implication elimination $\rightarrow E$. -/
  | impE {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ A → NCDeriv Γ (.imp A B) → NCDeriv Γ B
  /-- Connexive negated implication introduction ${\sim}\rightarrow I$. -/
  | negImpI {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv (A :: Γ) (.neg B) → NCDeriv Γ (.neg (.imp A B))
  /-- Connexive negated implication elimination ${\sim}\rightarrow E$. -/
  | negImpE {Γ : List (CFormula α)} {A B : CFormula α} :
      NCDeriv Γ A → NCDeriv Γ (.neg (.imp A B)) → NCDeriv Γ (.neg B)

private lemma mem_cons_mono {β : Type*} {Γ Γ' : List β} (h : ∀ x ∈ Γ, x ∈ Γ') (a : β) :
    ∀ x ∈ a :: Γ, x ∈ a :: Γ' :=
  fun _ hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (h _))

namespace NCDeriv

variable {α : Type u}

/-- Context weakening and permutation admissibility for $\mathtt{NC}$ derivations. -/
def weaken {Γ Γ' : List (CFormula α)} {A : CFormula α} (h : ∀ x ∈ Γ, x ∈ Γ') :
    NCDeriv Γ A → NCDeriv Γ' A
  | .ax ha => .ax (h _ ha)
  | .negNegI d => .negNegI (d.weaken h)
  | .negNegE d => .negNegE (d.weaken h)
  | .andI d₁ d₂ => .andI (d₁.weaken h) (d₂.weaken h)
  | .andE1 d => .andE1 (d.weaken h)
  | .andE2 d => .andE2 (d.weaken h)
  | .negAndI1 d => .negAndI1 (d.weaken h)
  | .negAndI2 d => .negAndI2 (d.weaken h)
  | .negAndE d d₁ d₂ => .negAndE (d.weaken h)
      (d₁.weaken (mem_cons_mono h _)) (d₂.weaken (mem_cons_mono h _))
  | .orI1 d => .orI1 (d.weaken h)
  | .orI2 d => .orI2 (d.weaken h)
  | .orE d d₁ d₂ => .orE (d.weaken h)
      (d₁.weaken (mem_cons_mono h _)) (d₂.weaken (mem_cons_mono h _))
  | .negOrI d₁ d₂ => .negOrI (d₁.weaken h) (d₂.weaken h)
  | .negOrE1 d => .negOrE1 (d.weaken h)
  | .negOrE2 d => .negOrE2 (d.weaken h)
  | .impI d => .impI (d.weaken (mem_cons_mono h _))
  | .impE d₁ d₂ => .impE (d₁.weaken h) (d₂.weaken h)
  | .negImpI d => .negImpI (d.weaken (mem_cons_mono h _))
  | .negImpE d₁ d₂ => .negImpE (d₁.weaken h) (d₂.weaken h)

end NCDeriv

/-- Provability in the natural deduction calculus $\mathtt{NC}$. -/
@[expose] def NCProves {α : Type u} (Γ : List (CFormula α)) (A : CFormula α) : Prop :=
  Nonempty (NCDeriv Γ A)

/-- Definitional expansion of `NCProves`. -/
lemma ncProves_def {α : Type u} (Γ : List (CFormula α)) (A : CFormula α) :
    NCProves Γ A = Nonempty (NCDeriv Γ A) := rfl

/-- Characterization of `NCProves` as nonemptiness of `NCDeriv`. -/
@[simp, grind =] theorem ncProves_iff {α : Type u} {Γ : List (CFormula α)} {A : CFormula α} :
    NCProves Γ A ↔ Nonempty (NCDeriv Γ A) := Iff.rfl

/-- Weakening for `NCProves`. -/
theorem NCProves.weaken {α : Type u} {Γ Γ' : List (CFormula α)} {A : CFormula α}
    (h : ∀ x ∈ Γ, x ∈ Γ') (hd : NCProves Γ A) : NCProves Γ' A :=
  hd.elim fun d ↦ ⟨d.weaken h⟩

/-! ### Four-Valued Semantics and Connexivity of `C` -/

/-- Four-valued truth/falsity support valuation `(t, f)` for $\mathtt{C}$. -/
abbrev CVal (α : Type u) : Type u := α → Bool × Bool

namespace CFormula

variable {α : Type u}

/-- Recursive truth and falsity support pair `(evalPos, evalNeg)` in Wansing's four-valued
semantics for $\mathtt{C}$. -/
@[expose, simp] def eval (v : CVal α) : CFormula α → Bool × Bool
  | atom p => v p
  | neg A => let (t, f) := A.eval v; (f, t)
  | conj A B => let (t₁, f₁) := A.eval v; let (t₂, f₂) := B.eval v; (t₁ && t₂, f₁ || f₂)
  | disj A B => let (t₁, f₁) := A.eval v; let (t₂, f₂) := B.eval v; (t₁ || t₂, f₁ && f₂)
  | imp A B => let (t₁, _) := A.eval v; let (t₂, f₂) := B.eval v; (!t₁ || t₂, !t₁ || f₂)

/-- Support of truth (`+`) for a formula under valuation `v`. -/
@[expose, simp] def evalPos (v : CVal α) (A : CFormula α) : Bool := (A.eval v).1

/-- Support of falsity (`-`) for a formula under valuation `v`. -/
@[expose, simp] def evalNeg (v : CVal α) (A : CFormula α) : Bool := (A.eval v).2

/-- Positive support of an atomic formula. -/
@[simp] theorem evalPos_atom (v : CVal α) (p : α) : (atom p).evalPos v = (v p).1 := rfl

/-- Positive support of a negated formula equals negative support of the body. -/
@[simp] theorem evalPos_neg (v : CVal α) (A : CFormula α) : (neg A).evalPos v = A.evalNeg v := rfl

/-- Positive support of a conjunction. -/
@[simp] theorem evalPos_conj (v : CVal α) (A B : CFormula α) :
    (conj A B).evalPos v = (A.evalPos v && B.evalPos v) := rfl

/-- Positive support of a disjunction. -/
@[simp] theorem evalPos_disj (v : CVal α) (A B : CFormula α) :
    (disj A B).evalPos v = (A.evalPos v || B.evalPos v) := rfl

/-- Positive support of a connexive implication. -/
@[simp] theorem evalPos_imp (v : CVal α) (A B : CFormula α) :
    (imp A B).evalPos v = (!A.evalPos v || B.evalPos v) := rfl

/-- Negative support of an atomic formula. -/
@[simp] theorem evalNeg_atom (v : CVal α) (p : α) : (atom p).evalNeg v = (v p).2 := rfl

/-- Negative support of a negated formula equals positive support of the body. -/
@[simp] theorem evalNeg_neg (v : CVal α) (A : CFormula α) : (neg A).evalNeg v = A.evalPos v := rfl

/-- Negative support of a conjunction. -/
@[simp] theorem evalNeg_conj (v : CVal α) (A B : CFormula α) :
    (conj A B).evalNeg v = (A.evalNeg v || B.evalNeg v) := rfl

/-- Negative support of a disjunction. -/
@[simp] theorem evalNeg_disj (v : CVal α) (A B : CFormula α) :
    (disj A B).evalNeg v = (A.evalNeg v && B.evalNeg v) := rfl

/-- Negative support of a connexive implication. -/
@[simp] theorem evalNeg_imp (v : CVal α) (A B : CFormula α) :
    (imp A B).evalNeg v = (!A.evalPos v || B.evalNeg v) := rfl

end CFormula

/-- Soundness of $\mathtt{NC}$ with respect to four-valued support semantics. -/
theorem NCDeriv.sound {α : Type u} {Γ : List (CFormula α)} {A : CFormula α}
    (d : NCDeriv Γ A) (v : CVal α) (hΓ : ∀ B ∈ Γ, B.evalPos v = true) :
    A.evalPos v = true := by
  induction d with
  | ax h => exact hΓ _ h
  | negNegI _ ih => simpa using ih hΓ
  | negNegE _ ih => simpa using ih hΓ
  | andI _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hΓ; have h₂ := ih₂ hΓ
    simp_all
  | andE1 _ ih =>
    have h := ih hΓ
    simp_all
  | andE2 _ ih =>
    have h := ih hΓ
    simp_all
  | negAndI1 _ ih =>
    have h := ih hΓ
    simp_all
  | negAndI2 _ ih =>
    have h := ih hΓ
    simp_all
  | negAndE _ _ _ ih ih₁ ih₂ =>
    have h := ih hΓ
    simp only [CFormula.evalPos, CFormula.eval, Bool.or_eq_true] at h
    rcases h with hA | hB
    · exact ih₁ fun _ hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hA) (hΓ _)
    · exact ih₂ fun _ hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hB) (hΓ _)
  | orI1 _ ih =>
    have h := ih hΓ
    simp_all
  | orI2 _ ih =>
    have h := ih hΓ
    simp_all
  | orE _ _ _ ih ih₁ ih₂ =>
    have h := ih hΓ
    simp only [CFormula.evalPos, CFormula.eval, Bool.or_eq_true] at h
    rcases h with hA | hB
    · exact ih₁ fun _ hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hA) (hΓ _)
    · exact ih₂ fun _ hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hB) (hΓ _)
  | negOrI _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hΓ; have h₂ := ih₂ hΓ
    simp_all
  | negOrE1 _ ih =>
    have h := ih hΓ
    simp_all
  | negOrE2 _ ih =>
    have h := ih hΓ
    simp_all
  | @impI _ A _ _ ih =>
    by_cases hA : A.evalPos v = true
    · have hB := ih fun _ hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hA) (hΓ _)
      simp_all
    · simp_all
  | impE _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hΓ
    have h₂ := ih₂ hΓ
    simp_all
  | @negImpI _ A _ _ ih =>
    by_cases hA : A.evalPos v = true
    · have hB := ih fun _ hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hA) (hΓ _)
      simp_all
    · simp_all
  | negImpE _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hΓ
    have h₂ := ih₂ hΓ
    simp_all

/-- Aristotle's first thesis `AT`: ${\sim}({\sim} A \rightarrow A)$ is provable in $\mathtt{NC}$. -/
theorem nc_aristotle_1 {α : Type u} (A : CFormula α) :
    NCProves [] (.neg (.imp (.neg A) A)) :=
  ⟨.negImpI (.ax List.mem_cons_self)⟩

/-- Aristotle's second thesis `AT'`: ${\sim}(A \rightarrow {\sim} A)$ is provable in
$\mathtt{NC}$. -/
theorem nc_aristotle_2 {α : Type u} (A : CFormula α) :
    NCProves [] (.neg (.imp A (.neg A))) :=
  ⟨.negImpI (.negNegI (.ax List.mem_cons_self))⟩

/-- Boethius' first thesis `BT`: $(A \rightarrow B) \rightarrow {\sim}(A \rightarrow {\sim} B)$ is
provable in $\mathtt{NC}$. -/
theorem nc_boethius_1 {α : Type u} (A B : CFormula α) :
    NCProves [] (.imp (.imp A B) (.neg (.imp A (.neg B)))) :=
  ⟨.impI (.negImpI (.negNegI
    (.impE (.ax List.mem_cons_self) (.ax (List.mem_cons_of_mem A List.mem_cons_self)))))⟩

/-- Boethius' second thesis `BT'`: $(A \rightarrow {\sim} B) \rightarrow {\sim}(A \rightarrow B)$ is
provable in $\mathtt{NC}$. -/
theorem nc_boethius_2 {α : Type u} (A B : CFormula α) :
    NCProves [] (.imp (.imp A (.neg B)) (.neg (.imp A B))) :=
  ⟨.impI (.negImpI
    (.impE (.ax List.mem_cons_self) (.ax (List.mem_cons_of_mem A List.mem_cons_self))))⟩

/-- Hyperconnexive converse of Boethius' first thesis:
${\sim}(A \rightarrow {\sim} B) \rightarrow (A \rightarrow B)$ is provable in $\mathtt{NC}$. -/
theorem nc_boethius_converse {α : Type u} (A B : CFormula α) :
    NCProves [] (.imp (.neg (.imp A (.neg B))) (.imp A B)) :=
  ⟨.impI (.impI (.negNegE
    (.negImpE (.ax List.mem_cons_self) (.ax (List.mem_cons_of_mem A List.mem_cons_self)))))⟩

/-- Hyperconnexive converse of Boethius' second thesis:
${\sim}(A \rightarrow B) \rightarrow (A \rightarrow {\sim} B)$ is provable in $\mathtt{NC}$. -/
theorem nc_boethius_2_converse {α : Type u} (A B : CFormula α) :
    NCProves [] (.imp (.neg (.imp A B)) (.imp A (.neg B))) :=
  ⟨.impI (.impI
    (.negImpE (.ax List.mem_cons_self) (.ax (List.mem_cons_of_mem A List.mem_cons_self))))⟩

/-- First half of Wansing's provable contradiction in $\mathtt{NC}$:
$(A \wedge {\sim} A) \rightarrow A$. -/
theorem nc_contradiction_1 {α : Type u} (A : CFormula α) :
    NCProves [] (.imp (.conj A (.neg A)) A) :=
  ⟨.impI (.andE1 (.ax List.mem_cons_self))⟩

/-- Second half of Wansing's provable contradiction in $\mathtt{NC}$:
${\sim}((A \wedge {\sim} A) \rightarrow A)$. -/
theorem nc_contradiction_2 {α : Type u} (A : CFormula α) :
    NCProves [] (.neg (.imp (.conj A (.neg A)) A)) :=
  ⟨.negImpI (.andE2 (.ax List.mem_cons_self))⟩

/-- Non-symmetry of implication in $\mathtt{NC}$: $(p \rightarrow q) \rightarrow (q \rightarrow p)$
is unprovable for distinct atoms `p ≠ q`. -/
theorem nc_not_symm_imp {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ NCProves [] (.imp (.imp (.atom p) (.atom q)) (.imp (.atom q) (.atom p))) := by
  classical
  rintro ⟨d⟩
  let v : CVal α := fun r ↦ if r = p then (false, false) else (true, false)
  have hs := d.sound v (fun _ h ↦ nomatch h)
  simp [v, hpq.symm] at hs

/-- Paraconsistency (failure of ex contradictione quodlibet) in $\mathtt{NC}$:
$(p \wedge {\sim} p) \rightarrow q$ is unprovable for distinct atoms `p ≠ q`. -/
theorem nc_paraconsistent {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ NCProves [] (.imp (.conj (.atom p) (.neg (.atom p))) (.atom q)) := by
  classical
  rintro ⟨d⟩
  let v : CVal α := fun r ↦ if r = p then (true, true) else (false, false)
  have hs := d.sound v (fun _ h ↦ nomatch h)
  simp [v, hpq.symm] at hs

/-- Non-triviality of $\mathtt{NC}$: no atomic formula `atom p` is provable from empty context. -/
theorem nc_nonTrivial {α : Type u} (p : α) : ¬ NCProves [] (.atom p) := by
  rintro ⟨d⟩
  have hs := d.sound (fun _ ↦ (false, false)) (fun _ h ↦ nomatch h)
  simp at hs

/-- A logic over `CFormula α` is connexive if it validates Aristotle's theses (`AT`, `AT'`),
Boethius' theses (`BT`, `BT'`), and fails symmetry of implication. -/
@[expose] def IsConnexiveLogic {α : Type u} (Prov : CFormula α → Prop) : Prop :=
  (∀ A, Prov (.neg (.imp (.neg A) A))) ∧
  (∀ A, Prov (.neg (.imp A (.neg A)))) ∧
  (∀ A B, Prov (.imp (.imp A B) (.neg (.imp A (.neg B))))) ∧
  (∀ A B, Prov (.imp (.imp A (.neg B)) (.neg (.imp A B)))) ∧
  (∃ A B, ¬ Prov (.imp (.imp A B) (.imp B A)))

/-- Definitional expansion of `IsConnexiveLogic`. -/
lemma isConnexiveLogic_def {α : Type u} (Prov : CFormula α → Prop) :
    IsConnexiveLogic Prov =
      ((∀ A, Prov (.neg (.imp (.neg A) A))) ∧
       (∀ A, Prov (.neg (.imp A (.neg A)))) ∧
       (∀ A B, Prov (.imp (.imp A B) (.neg (.imp A (.neg B))))) ∧
       (∀ A B, Prov (.imp (.imp A (.neg B)) (.neg (.imp A B)))) ∧
       (∃ A B, ¬ Prov (.imp (.imp A B) (.imp B A)))) := rfl

/-- The natural deduction system $\mathtt{NC}$ is connexive whenever `α` has two distinct atoms. -/
theorem nc_isConnexive {α : Type u} [Nontrivial α] :
    IsConnexiveLogic (NCProves (α := α) []) := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne α
  exact ⟨nc_aristotle_1, nc_aristotle_2, nc_boethius_1, nc_boethius_2,
    ⟨.atom p, .atom q, nc_not_symm_imp hpq⟩⟩

end Papers.arxiv_2507_06854
