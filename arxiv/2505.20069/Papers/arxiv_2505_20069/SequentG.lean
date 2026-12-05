module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.DQBFGrow
import Mathlib.Tactic.Linarith

/-!
# Sequent Calculus `G`, Lemma 13, and Definition 8 QBF Extension Encoding (Section 4.4)

This module formalizes the QBF sequent calculus **G** (Figure 7, `mainlncs.tex:1623–1742`)
directly over `Cslib.Logic.PL.QBF`, proves its soundness (`G_sound`) and variable-renaming
invariance (**Lemma 13**, `lem_newvar`, `mainlncs.tex:2026`), formalizes **Definition 8**
(`QBFExtEnc`, `mainlncs.tex:1749`) together with its exact free-variable dependency property
(**Proposition**, `defExtQBF_depSet_eq_freeVars`, `mainlncs.tex:1771`), and proves **Lemma 9**
(`lem_LK`, `mainlncs.tex:1790`) and **Lemma 10** (`lem_aequiv`, `mainlncs.tex:1926`).

## Main definitions

- `Papers.arxiv_2505_20069.qbfBoundVars`, `Papers.arxiv_2505_20069.qbfSubst`,
  `Papers.arxiv_2505_20069.qbfRename`: bound variables, capture-avoiding substitution, and
  variable renaming on `Cslib.Logic.PL.QBF`.
- `Papers.arxiv_2505_20069.GSequent`, `Papers.arxiv_2505_20069.GProof`: DAG-like sequent
  calculus **G** (Figure 7).
- `Papers.arxiv_2505_20069.QBFExtEnc`, `Papers.arxiv_2505_20069.IndExtChain`: Definition 8
  QBF-to-extension-variable encoding and general iterative `IndExt` chain for Lemma 10.

## Main results

- `Papers.arxiv_2505_20069.G_sound`: soundness of the sequent calculus **G**.
- `Papers.arxiv_2505_20069.lem_newvar`: **Lemma 13 (`mainlncs.tex:2026`)**.
- `Papers.arxiv_2505_20069.defExtQBF_depSet_eq_freeVars`: **Proposition (`mainlncs.tex:1771`)**.
- `Papers.arxiv_2505_20069.lem_LK`: **Lemma 9 (`mainlncs.tex:1790`)**.
- `Papers.arxiv_2505_20069.lem_aequiv`: **Lemma 10 (`mainlncs.tex:1926`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Bound variables, substitution, and renaming on `Cslib.Logic.PL.QBF` -/

/-- Set of bound (quantified) variables occurring in a QBF. -/
@[expose] def qbfBoundVars [DecidableEq V] : QBF V → Finset V
  | .var _ | .top | .bot => ∅
  | .not A => qbfBoundVars A
  | .and A B | .or A B => qbfBoundVars A ∪ qbfBoundVars B
  | .ex x A | .all x A => insert x (qbfBoundVars A)

/-- Substitute `B` for every free occurrence of `x` in `A`. -/
@[expose] def qbfSubst [DecidableEq V] (x : V) (B : QBF V) : QBF V → QBF V
  | .var v => if v = x then B else .var v
  | .top => .top
  | .bot => .bot
  | .not A => .not (qbfSubst x B A)
  | .and A₁ A₂ => .and (qbfSubst x B A₁) (qbfSubst x B A₂)
  | .or A₁ A₂ => .or (qbfSubst x B A₁) (qbfSubst x B A₂)
  | .ex y A => if y = x then .ex y A else .ex y (qbfSubst x B A)
  | .all y A => if y = x then .all y A else .all y (qbfSubst x B A)

/-- Rename every variable (free or bound) in a QBF by `ρ`. -/
@[expose] def qbfRename (ρ : V → V) : QBF V → QBF V
  | .var v => .var (ρ v)
  | .top => .top
  | .bot => .bot
  | .not A => .not (qbfRename ρ A)
  | .and A₁ A₂ => .and (qbfRename ρ A₁) (qbfRename ρ A₂)
  | .or A₁ A₂ => .or (qbfRename ρ A₁) (qbfRename ρ A₂)
  | .ex y A => .ex (ρ y) (qbfRename ρ A)
  | .all y A => .all (ρ y) (qbfRename ρ A)

@[simp] theorem qbfBoundVars_var [DecidableEq V] (v : V) : qbfBoundVars (.var v) = ∅ := rfl
@[simp] theorem qbfBoundVars_top [DecidableEq V] : qbfBoundVars (.top : QBF V) = ∅ := rfl
@[simp] theorem qbfBoundVars_bot [DecidableEq V] : qbfBoundVars (.bot : QBF V) = ∅ := rfl
@[simp] theorem qbfBoundVars_not [DecidableEq V] (A : QBF V) :
    qbfBoundVars (.not A) = qbfBoundVars A := rfl
@[simp] theorem qbfBoundVars_and [DecidableEq V] (A B : QBF V) :
    qbfBoundVars (.and A B) = qbfBoundVars A ∪ qbfBoundVars B := rfl
@[simp] theorem qbfBoundVars_or [DecidableEq V] (A B : QBF V) :
    qbfBoundVars (.or A B) = qbfBoundVars A ∪ qbfBoundVars B := rfl
@[simp] theorem qbfBoundVars_ex [DecidableEq V] (x : V) (A : QBF V) :
    qbfBoundVars (.ex x A) = insert x (qbfBoundVars A) := rfl
@[simp] theorem qbfBoundVars_all [DecidableEq V] (x : V) (A : QBF V) :
    qbfBoundVars (.all x A) = insert x (qbfBoundVars A) := rfl

@[simp] theorem qbfSubst_var [DecidableEq V] (x : V) (B : QBF V) (v : V) :
    qbfSubst x B (.var v) = if v = x then B else .var v := rfl
@[simp] theorem qbfSubst_top [DecidableEq V] (x : V) (B : QBF V) :
    qbfSubst x B .top = .top := rfl
@[simp] theorem qbfSubst_bot [DecidableEq V] (x : V) (B : QBF V) :
    qbfSubst x B .bot = .bot := rfl
@[simp] theorem qbfSubst_not [DecidableEq V] (x : V) (B A : QBF V) :
    qbfSubst x B (.not A) = .not (qbfSubst x B A) := rfl
@[simp] theorem qbfSubst_and [DecidableEq V] (x : V) (B A₁ A₂ : QBF V) :
    qbfSubst x B (.and A₁ A₂) = .and (qbfSubst x B A₁) (qbfSubst x B A₂) := rfl
@[simp] theorem qbfSubst_or [DecidableEq V] (x : V) (B A₁ A₂ : QBF V) :
    qbfSubst x B (.or A₁ A₂) = .or (qbfSubst x B A₁) (qbfSubst x B A₂) := rfl
@[simp] theorem qbfSubst_ex [DecidableEq V] (x : V) (B : QBF V) (y : V) (A : QBF V) :
    qbfSubst x B (.ex y A) = if y = x then .ex y A else .ex y (qbfSubst x B A) := rfl
@[simp] theorem qbfSubst_all [DecidableEq V] (x : V) (B : QBF V) (y : V) (A : QBF V) :
    qbfSubst x B (.all y A) = if y = x then .all y A else .all y (qbfSubst x B A) := rfl

@[simp] theorem qbfRename_var (ρ : V → V) (v : V) : qbfRename ρ (.var v) = .var (ρ v) := rfl
@[simp] theorem qbfRename_top (ρ : V → V) : qbfRename ρ .top = .top := rfl
@[simp] theorem qbfRename_bot (ρ : V → V) : qbfRename ρ .bot = .bot := rfl
@[simp] theorem qbfRename_not (ρ : V → V) (A : QBF V) :
    qbfRename ρ (.not A) = .not (qbfRename ρ A) := rfl
@[simp] theorem qbfRename_and (ρ : V → V) (A₁ A₂ : QBF V) :
    qbfRename ρ (.and A₁ A₂) = .and (qbfRename ρ A₁) (qbfRename ρ A₂) := rfl
@[simp] theorem qbfRename_or (ρ : V → V) (A₁ A₂ : QBF V) :
    qbfRename ρ (.or A₁ A₂) = .or (qbfRename ρ A₁) (qbfRename ρ A₂) := rfl
@[simp] theorem qbfRename_ex (ρ : V → V) (y : V) (A : QBF V) :
    qbfRename ρ (.ex y A) = .ex (ρ y) (qbfRename ρ A) := rfl
@[simp] theorem qbfRename_all (ρ : V → V) (y : V) (A : QBF V) :
    qbfRename ρ (.all y A) = .all (ρ y) (qbfRename ρ A) := rfl

theorem qbf_eval_subst [DecidableEq V] {x : V} {B A : QBF V}
    (hdisj : Disjoint B.freeVars (qbfBoundVars A)) (σ : V → Bool) :
    (qbfSubst x B A).eval σ = A.eval (Function.update σ x (B.eval σ)) := by
  induction A generalizing σ with
  | var v =>
    simp only [qbfSubst]
    by_cases hvx : v = x
    · subst hvx; simp [QBF.eval_var]
    · simp [hvx, QBF.eval_var]
  | top => simp
  | bot => simp
  | not A ih =>
    simp only [qbfSubst, QBF.eval_not]
    exact congrArg (!·) (ih hdisj σ)
  | and A₁ A₂ ih1 ih2 =>
    simp only [qbfBoundVars, Finset.disjoint_union_right] at hdisj
    simp only [qbfSubst, QBF.eval_and, ih1 hdisj.1 σ, ih2 hdisj.2 σ]
  | or A₁ A₂ ih1 ih2 =>
    simp only [qbfBoundVars, Finset.disjoint_union_right] at hdisj
    simp only [qbfSubst, QBF.eval_or, ih1 hdisj.1 σ, ih2 hdisj.2 σ]
  | ex y A ih =>
    simp only [qbfBoundVars, Finset.disjoint_insert_right] at hdisj
    simp only [qbfSubst]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      exact (QBF.eval_update_of_notMem_freeVars (by simp [QBF.freeVars_ex]) σ (B.eval σ)).symm
    · simp only [hyx, ↓reduceIte, QBF.eval_ex]
      have hB : ∀ b : Bool, B.eval (Function.update σ y b) = B.eval σ :=
        fun b => QBF.eval_update_of_notMem_freeVars hdisj.1 σ b
      rw [ih hdisj.2, ih hdisj.2, hB false, hB true, Function.update_comm hyx,
        Function.update_comm hyx]
  | all y A ih =>
    simp only [qbfBoundVars, Finset.disjoint_insert_right] at hdisj
    simp only [qbfSubst]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      exact (QBF.eval_update_of_notMem_freeVars (by simp [QBF.freeVars_all]) σ (B.eval σ)).symm
    · simp only [hyx, ↓reduceIte, QBF.eval_all]
      have hB : ∀ b : Bool, B.eval (Function.update σ y b) = B.eval σ :=
        fun b => QBF.eval_update_of_notMem_freeVars hdisj.1 σ b
      rw [ih hdisj.2, ih hdisj.2, hB false, hB true, Function.update_comm hyx,
        Function.update_comm hyx]

theorem qbfFreeVars_subst_subset [DecidableEq V] (x : V) (B A : QBF V) :
    (qbfSubst x B A).freeVars ⊆ A.freeVars.erase x ∪ B.freeVars := by
  induction A with
  | var v =>
    simp only [qbfSubst, QBF.freeVars_var]
    by_cases hvx : v = x
    · subst hvx; simp only [↓reduceIte]; intro w hw; exact Finset.mem_union_right _ hw
    · intro w hw
      simp only [hvx, ↓reduceIte, QBF.freeVars_var, Finset.mem_singleton] at hw
      subst hw
      exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hvx, Finset.mem_singleton_self _⟩)
  | top | bot => simp
  | not A ih => simpa [QBF.freeVars_not] using ih
  | and A₁ A₂ ih1 ih2 =>
    intro w hw
    simp only [qbfSubst, QBF.freeVars_and, Finset.mem_union] at hw ⊢
    rcases hw with h | h
    · rcases Finset.mem_union.1 (ih1 h) with h1 | h2
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 h1
        exact Or.inl (Finset.mem_erase.2 ⟨hne, Finset.mem_union_left _ hm⟩)
      · exact Or.inr h2
    · rcases Finset.mem_union.1 (ih2 h) with h1 | h2
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 h1
        exact Or.inl (Finset.mem_erase.2 ⟨hne, Finset.mem_union_right _ hm⟩)
      · exact Or.inr h2
  | or A₁ A₂ ih1 ih2 =>
    intro w hw
    simp only [qbfSubst, QBF.freeVars_or, Finset.mem_union] at hw ⊢
    rcases hw with h | h
    · rcases Finset.mem_union.1 (ih1 h) with h1 | h2
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 h1
        exact Or.inl (Finset.mem_erase.2 ⟨hne, Finset.mem_union_left _ hm⟩)
      · exact Or.inr h2
    · rcases Finset.mem_union.1 (ih2 h) with h1 | h2
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 h1
        exact Or.inl (Finset.mem_erase.2 ⟨hne, Finset.mem_union_right _ hm⟩)
      · exact Or.inr h2
  | ex y A ih =>
    simp only [qbfSubst]
    by_cases hyx : y = x
    · subst hyx
      intro w hw; simp only [↓reduceIte, QBF.freeVars_ex] at hw ⊢
      exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hw).1, hw⟩)
    · intro w hw
      simp only [hyx, ↓reduceIte, QBF.freeVars_ex, Finset.mem_erase] at hw ⊢
      rcases Finset.mem_union.1 (ih hw.2) with h1 | h2
      · obtain ⟨hwx, hm⟩ := Finset.mem_erase.1 h1
        exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hwx, Finset.mem_erase.2 ⟨hw.1, hm⟩⟩)
      · exact Finset.mem_union_right _ h2
  | all y A ih =>
    simp only [qbfSubst]
    by_cases hyx : y = x
    · subst hyx
      intro w hw; simp only [↓reduceIte, QBF.freeVars_all] at hw ⊢
      exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hw).1, hw⟩)
    · intro w hw
      simp only [hyx, ↓reduceIte, QBF.freeVars_all, Finset.mem_erase] at hw ⊢
      rcases Finset.mem_union.1 (ih hw.2) with h1 | h2
      · obtain ⟨hwx, hm⟩ := Finset.mem_erase.1 h1
        exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hwx, Finset.mem_erase.2 ⟨hw.1, hm⟩⟩)
      · exact Finset.mem_union_right _ h2

theorem qbfFreeVars_rename [DecidableEq V] {ρ : V → V} (hρ : Function.Injective ρ) (A : QBF V) :
    (qbfRename ρ A).freeVars = A.freeVars.image ρ := by
  induction A with
  | var v => simp
  | top | bot => simp
  | not A ih => simpa using ih
  | and A B ihA ihB => simp [ihA, ihB, Finset.image_union]
  | or A B ihA ihB => simp [ihA, ihB, Finset.image_union]
  | ex y A ih => simp [ih, Finset.image_erase hρ]
  | all y A ih => simp [ih, Finset.image_erase hρ]

theorem qbfBoundVars_rename [DecidableEq V] (ρ : V → V) (A : QBF V) :
    qbfBoundVars (qbfRename ρ A) = (qbfBoundVars A).image ρ := by
  induction A with
  | var _ | top | bot => simp
  | not A ih => simpa using ih
  | and A B ihA ihB => simp [ihA, ihB, Finset.image_union]
  | or A B ihA ihB => simp [ihA, ihB, Finset.image_union]
  | ex y A ih => simp [ih, Finset.image_insert]
  | all y A ih => simp [ih, Finset.image_insert]

theorem qbfRename_subst [DecidableEq V] {ρ : V → V} (hρ : Function.Injective ρ)
    (x : V) (B A : QBF V) :
    qbfRename ρ (qbfSubst x B A) = qbfSubst (ρ x) (qbfRename ρ B) (qbfRename ρ A) := by
  induction A with
  | var v =>
    simp only [qbfSubst, qbfRename]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hne : ρ v ≠ ρ x := fun h => hvx (hρ h)
      simp [hvx, hne]
  | top | bot => rfl
  | not A ih => simp [ih]
  | and A₁ A₂ ih1 ih2 => simp [ih1, ih2]
  | or A₁ A₂ ih1 ih2 => simp [ih1, ih2]
  | ex y A ih =>
    simp only [qbfSubst, qbfRename]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : ρ y ≠ ρ x := fun h => hyx (hρ h)
      simp [hyx, hne, ih]
  | all y A ih =>
    simp only [qbfSubst, qbfRename]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : ρ y ≠ ρ x := fun h => hyx (hρ h)
      simp [hyx, hne, ih]

theorem qbfSize_rename (ρ : V → V) (A : QBF V) : (qbfRename ρ A).size = A.size := by
  induction A with
  | var _ | top | bot => rfl
  | not A ih => simp [QBF.size, ih]
  | and A B ihA ihB | or A B ihA ihB => simp [QBF.size, ihA, ihB]
  | ex _ A ih | all _ A ih => simp [QBF.size, ih]

/-! ### 2. The Sequent Calculus `G` (Figure 7, `mainlncs.tex:1623–1742`), Soundness, and Lemma 13 -/

/-- A sequent `Γ ⊢ Ψ` of QBFs (`mainlncs.tex:1616`). -/
abbrev GSequent (V : Type*) := List (QBF V) × List (QBF V)

/-- Semantic validity of a sequent `Γ ⊢ Σ`: every Boolean valuation satisfying all formulas in `Γ`
satisfies at least one formula in `Σ` (`mainlncs.tex:1616`). -/
@[expose] def SequentValid [DecidableEq V] (s : GSequent V) : Prop :=
  ∀ σ : V → Bool, (∀ A ∈ s.1, A.eval σ = true) → ∃ B ∈ s.2, B.eval σ = true

/-- DAG-like derivation in the QBF sequent calculus **G** (Figure 7, `mainlncs.tex:1623–1742`).
Each step prepends a newly derived sequent to `π`. Structural weakening, exchange, and contraction
are unified in `subL` / `subR` matching Figure 7's set-sequent semantics. -/
inductive GProof [DecidableEq V] : List (GSequent V) → Prop
  | nil : GProof []
  | id {π} (A : QBF V) : GProof π → GProof (([A], [A]) :: π)
  | botL {π} : GProof π → GProof (([.bot], []) :: π)
  | topR {π} : GProof π → GProof (([], [.top]) :: π)
  | subL {π Γ Γ' Ψ} : GProof π → (Γ, Ψ) ∈ π → Γ ⊆ Γ' → GProof ((Γ', Ψ) :: π)
  | subR {π Γ Ψ Ψ'} : GProof π → (Γ, Ψ) ∈ π → Ψ ⊆ Ψ' → GProof ((Γ, Ψ') :: π)
  | negL {π Γ Ψ A} : GProof π → (Γ, A :: Ψ) ∈ π → GProof ((.not A :: Γ, Ψ) :: π)
  | negR {π Γ Ψ A} : GProof π → (A :: Γ, Ψ) ∈ π → GProof ((Γ, .not A :: Ψ) :: π)
  | andL1 {π Γ Ψ A B} : GProof π → (A :: Γ, Ψ) ∈ π → GProof ((.and B A :: Γ, Ψ) :: π)
  | andL2 {π Γ Ψ A B} : GProof π → (A :: Γ, Ψ) ∈ π → GProof ((.and A B :: Γ, Ψ) :: π)
  | andR {π Γ Λ Ψ Δ A B} :
      GProof π → (Γ, A :: Ψ) ∈ π → (Λ, B :: Δ) ∈ π →
      GProof ((Γ ++ Λ, .and A B :: (Ψ ++ Δ)) :: π)
  | orR1 {π Γ Ψ A B} : GProof π → (Γ, A :: Ψ) ∈ π → GProof ((Γ, .or B A :: Ψ) :: π)
  | orR2 {π Γ Ψ A B} : GProof π → (Γ, A :: Ψ) ∈ π → GProof ((Γ, .or A B :: Ψ) :: π)
  | orL {π Γ Λ Ψ Δ A B} :
      GProof π → (A :: Γ, Ψ) ∈ π → (B :: Λ, Δ) ∈ π →
      GProof ((.or A B :: (Γ ++ Λ), Ψ ++ Δ) :: π)
  | cut {π Γ Λ Ψ Δ A} :
      GProof π → (Γ, A :: Ψ) ∈ π → (A :: Λ, Δ) ∈ π →
      GProof ((Γ ++ Λ, Ψ ++ Δ) :: π)
  | allL {π Γ Ψ x B A} :
      GProof π → (qbfSubst x B A :: Γ, Ψ) ∈ π →
      Disjoint B.freeVars (qbfBoundVars A) → x ∉ qbfBoundVars A →
      GProof ((.all x A :: Γ, Ψ) :: π)
  | allR {π Γ Ψ x p A} :
      GProof π → (Γ, qbfSubst x (.var p) A :: Ψ) ∈ π →
      p ∉ qbfBoundVars A → x ∉ qbfBoundVars A →
      (∀ F ∈ Γ, p ∉ F.freeVars) → (∀ F ∈ Ψ, p ∉ F.freeVars) → p ∉ (QBF.all x A).freeVars →
      GProof ((Γ, .all x A :: Ψ) :: π)
  | exL {π Γ Ψ x p A} :
      GProof π → (qbfSubst x (.var p) A :: Γ, Ψ) ∈ π →
      p ∉ qbfBoundVars A → x ∉ qbfBoundVars A →
      (∀ F ∈ Γ, p ∉ F.freeVars) → (∀ F ∈ Ψ, p ∉ F.freeVars) → p ∉ (QBF.ex x A).freeVars →
      GProof ((.ex x A :: Γ, Ψ) :: π)
  | exR {π Γ Ψ x B A} :
      GProof π → (Γ, qbfSubst x B A :: Ψ) ∈ π →
      Disjoint B.freeVars (qbfBoundVars A) → x ∉ qbfBoundVars A →
      GProof ((Γ, .ex x A :: Ψ) :: π)

/-- **Soundness of the QBF sequent calculus `G`**: every sequent derived in `GProof π` is
semantically valid. -/
theorem G_sound [DecidableEq V] {π : List (GSequent V)} (h : GProof π) :
    ∀ s ∈ π, SequentValid s := by
  induction h with
  | nil => intro _ hs; simp at hs
  | id A _ ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ; exact ⟨A, List.mem_cons_self, hσ A List.mem_cons_self⟩
    · exact ih s hs
  | botL _ ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ; have := hσ .bot List.mem_cons_self; simp at this
    · exact ih s hs
  | topR _ ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ _; exact ⟨.top, List.mem_cons_self, rfl⟩
    · exact ih s hs
  | subL _ hmem hsub ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ; exact ih _ hmem σ fun F hF => hσ F (hsub hF)
    · exact ih s hs
  | subR _ hmem hsub ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ; obtain ⟨B, hB, hv⟩ := ih _ hmem σ hσ; exact ⟨B, hsub hB, hv⟩
    · exact ih s hs
  | negL _ hmem ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      have hnA := hσ _ List.mem_cons_self
      rw [QBF.eval_not] at hnA
      obtain ⟨B, hB, hv⟩ := ih _ hmem σ fun F hF => hσ F (List.mem_cons_of_mem _ hF)
      rcases List.mem_cons.1 hB with rfl | hB
      · simp [hv] at hnA
      · exact ⟨B, hB, hv⟩
    · exact ih s hs
  | negR _ hmem ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      cases hA : (‹QBF V›).eval σ
      · exact ⟨.not _, List.mem_cons_self, by simp [QBF.eval_not, hA]⟩
      · obtain ⟨B, hB, hv⟩ := ih _ hmem σ fun F hF => by
          rcases List.mem_cons.1 hF with rfl | hF
          · exact hA
          · exact hσ F hF
        exact ⟨B, List.mem_cons_of_mem _ hB, hv⟩
    · exact ih s hs
  | andL1 _ hmem ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      have hAB := hσ _ List.mem_cons_self
      rw [QBF.eval_and, Bool.and_eq_true] at hAB
      exact ih _ hmem σ fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · exact hAB.2
        · exact hσ F (List.mem_cons_of_mem _ hF)
    · exact ih s hs
  | andL2 _ hmem ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      have hAB := hσ _ List.mem_cons_self
      rw [QBF.eval_and, Bool.and_eq_true] at hAB
      exact ih _ hmem σ fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · exact hAB.1
        · exact hσ F (List.mem_cons_of_mem _ hF)
    · exact ih s hs
  | andR _ h1 h2 ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      obtain ⟨F1, hF1, hv1⟩ := ih _ h1 σ fun F hF => hσ F (List.mem_append_left _ hF)
      obtain ⟨F2, hF2, hv2⟩ := ih _ h2 σ fun F hF => hσ F (List.mem_append_right _ hF)
      rcases List.mem_cons.1 hF1 with rfl | hF1
      · rcases List.mem_cons.1 hF2 with rfl | hF2
        · exact ⟨.and _ _, List.mem_cons_self, by simp [QBF.eval_and, hv1, hv2]⟩
        · exact ⟨F2, List.mem_cons_of_mem _ (List.mem_append_right _ hF2), hv2⟩
      · exact ⟨F1, List.mem_cons_of_mem _ (List.mem_append_left _ hF1), hv1⟩
    · exact ih s hs
  | orR1 _ hmem ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      obtain ⟨F, hF, hv⟩ := ih _ hmem σ hσ
      rcases List.mem_cons.1 hF with rfl | hF
      · exact ⟨.or _ _, List.mem_cons_self, by simp [QBF.eval_or, hv]⟩
      · exact ⟨F, List.mem_cons_of_mem _ hF, hv⟩
    · exact ih s hs
  | orR2 _ hmem ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      obtain ⟨F, hF, hv⟩ := ih _ hmem σ hσ
      rcases List.mem_cons.1 hF with rfl | hF
      · exact ⟨.or _ _, List.mem_cons_self, by simp [QBF.eval_or, hv]⟩
      · exact ⟨F, List.mem_cons_of_mem _ hF, hv⟩
    · exact ih s hs
  | orL _ h1 h2 ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      have hAB := hσ _ List.mem_cons_self
      rw [QBF.eval_or, Bool.or_eq_true] at hAB
      rcases hAB with hA | hB
      · obtain ⟨F, hF, hv⟩ := ih _ h1 σ fun F hF => by
          rcases List.mem_cons.1 hF with rfl | hF
          · exact hA
          · exact hσ F (List.mem_cons_of_mem _ (List.mem_append_left _ hF))
        exact ⟨F, List.mem_append_left _ hF, hv⟩
      · obtain ⟨F, hF, hv⟩ := ih _ h2 σ fun F hF => by
          rcases List.mem_cons.1 hF with rfl | hF
          · exact hB
          · exact hσ F (List.mem_cons_of_mem _ (List.mem_append_right _ hF))
        exact ⟨F, List.mem_append_right _ hF, hv⟩
    · exact ih s hs
  | cut _ h1 h2 ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      obtain ⟨F1, hF1, hv1⟩ := ih _ h1 σ fun F hF => hσ F (List.mem_append_left _ hF)
      rcases List.mem_cons.1 hF1 with rfl | hF1
      · obtain ⟨F2, hF2, hv2⟩ := ih _ h2 σ fun F hF => by
          rcases List.mem_cons.1 hF with rfl | hF
          · exact hv1
          · exact hσ F (List.mem_append_right _ hF)
        exact ⟨F2, List.mem_append_right _ hF2, hv2⟩
      · exact ⟨F1, List.mem_append_left _ hF1, hv1⟩
    · exact ih s hs
  | @allL _ _ _ x B A _ hmem hdisj _ ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      have hall := (QBF.eval_all_eq_true_iff σ x A).1 (hσ _ List.mem_cons_self)
      refine ih _ hmem σ fun F hF => ?_
      rcases List.mem_cons.1 hF with rfl | hF
      · rw [qbf_eval_subst hdisj]; exact hall (B.eval σ)
      · exact hσ F (List.mem_cons_of_mem _ hF)
    · exact ih s hs
  | @allR _ Γ Ψ x p A _ hmem hpA _ hΓp hΨp hpAll ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      by_cases hΨ : ∃ F ∈ Ψ, F.eval σ = true
      · obtain ⟨F, hF, hv⟩ := hΨ
        exact ⟨F, List.mem_cons_of_mem _ hF, hv⟩
      · refine ⟨.all x A, List.mem_cons_self, (QBF.eval_all_eq_true_iff σ x A).2 fun b => ?_⟩
        let σ' := Function.update σ p b
        have hΓ' : ∀ F ∈ Γ, F.eval σ' = true := fun F hF => by
          rw [QBF.eval_update_of_notMem_freeVars (hΓp F hF)]; exact hσ F hF
        obtain ⟨F, hF, hv⟩ := ih _ hmem σ' hΓ'
        rcases List.mem_cons.1 hF with rfl | hF
        · have hdisj : Disjoint (QBF.var p).freeVars (qbfBoundVars A) := by
            simp [hpA]
          rw [qbf_eval_subst hdisj] at hv
          simp only [QBF.eval_var, σ', Function.update_self] at hv
          rw [← hv]
          refine QBF.eval_congr fun w hw => ?_
          by_cases hwx : w = x
          · subst hwx; simp
          · have hwp : w ≠ p := fun h => hpAll (by
              rw [QBF.freeVars_all, Finset.mem_erase]; exact ⟨by rw [← h]; exact hwx, h ▸ hw⟩)
            simp [Function.update_of_ne hwx, Function.update_of_ne hwp]
        · exfalso
          rw [QBF.eval_update_of_notMem_freeVars (hΨp F hF)] at hv
          exact hΨ ⟨F, hF, hv⟩
    · exact ih s hs
  | @exL _ Γ Ψ x p A _ hmem hpA _ hΓp hΨp hpEx ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      obtain ⟨b, hb⟩ := (QBF.eval_ex_eq_true_iff σ x A).1 (hσ _ List.mem_cons_self)
      let σ' := Function.update σ p b
      have hdisj : Disjoint (QBF.var p).freeVars (qbfBoundVars A) := by simp [hpA]
      have hΓ' : ∀ F ∈ qbfSubst x (.var p) A :: Γ, F.eval σ' = true := fun F hF => by
        rcases List.mem_cons.1 hF with rfl | hF
        · rw [qbf_eval_subst hdisj]
          simp only [QBF.eval_var, σ', Function.update_self]
          rw [← hb]
          refine QBF.eval_congr fun w hw => ?_
          by_cases hwx : w = x
          · subst hwx; simp
          · have hwp : w ≠ p := fun h => hpEx (by
              rw [QBF.freeVars_ex, Finset.mem_erase]; exact ⟨by rw [← h]; exact hwx, h ▸ hw⟩)
            simp [Function.update_of_ne hwx, Function.update_of_ne hwp]
        · rw [QBF.eval_update_of_notMem_freeVars (hΓp F hF)]
          exact hσ F (List.mem_cons_of_mem _ hF)
      obtain ⟨F, hF, hv⟩ := ih _ hmem σ' hΓ'
      rw [QBF.eval_update_of_notMem_freeVars (hΨp F hF)] at hv
      exact ⟨F, hF, hv⟩
    · exact ih s hs
  | @exR _ Γ Ψ x B A _ hmem hdisj _ ih =>
    intro s hs; rcases List.mem_cons.1 hs with rfl | hs
    · intro σ hσ
      obtain ⟨F, hF, hv⟩ := ih _ hmem σ hσ
      rcases List.mem_cons.1 hF with rfl | hF
      · rw [qbf_eval_subst hdisj] at hv
        exact ⟨.ex x A, List.mem_cons_self,
          (QBF.eval_ex_eq_true_iff σ x A).2 ⟨B.eval σ, hv⟩⟩
      · exact ⟨F, List.mem_cons_of_mem _ hF, hv⟩
    · exact ih s hs

/-- **Lemma 13 (`lem:newvar`, `mainlncs.tex:2026`)**: any **G** derivation can be lifted along an
injective variable renaming `ρ` with identical length and formula sizes. -/
theorem lem_newvar [DecidableEq V] {π : List (GSequent V)} {ρ : V → V}
    (h : GProof π) (hρ : Function.Injective ρ) :
    GProof (π.map fun s => (s.1.map (qbfRename ρ), s.2.map (qbfRename ρ))) := by
  let renSeq (s : GSequent V) : GSequent V := (s.1.map (qbfRename ρ), s.2.map (qbfRename ρ))
  change GProof (π.map renSeq)
  induction h with
  | nil => exact .nil
  | id A _ ih => exact ih.id (qbfRename ρ A)
  | botL _ ih => exact ih.botL
  | topR _ ih => exact ih.topR
  | subL _ hmem hsub ih =>
    exact ih.subL (by simpa [renSeq] using List.mem_map_of_mem (f := renSeq) hmem)
      (List.map_subset _ hsub)
  | subR _ hmem hsub ih =>
    exact ih.subR (by simpa [renSeq] using List.mem_map_of_mem (f := renSeq) hmem)
      (List.map_subset _ hsub)
  | negL _ hmem ih => exact ih.negL (List.mem_map_of_mem (f := renSeq) hmem)
  | negR _ hmem ih => exact ih.negR (List.mem_map_of_mem (f := renSeq) hmem)
  | andL1 _ hmem ih => exact ih.andL1 (List.mem_map_of_mem (f := renSeq) hmem)
  | andL2 _ hmem ih => exact ih.andL2 (List.mem_map_of_mem (f := renSeq) hmem)
  | andR _ h1 h2 ih =>
    simpa only [renSeq, qbfRename, List.map_append, List.map_cons] using
      ih.andR (List.mem_map_of_mem (f := renSeq) h1) (List.mem_map_of_mem (f := renSeq) h2)
  | orR1 _ hmem ih => exact ih.orR1 (List.mem_map_of_mem (f := renSeq) hmem)
  | orR2 _ hmem ih => exact ih.orR2 (List.mem_map_of_mem (f := renSeq) hmem)
  | orL _ h1 h2 ih =>
    simpa only [renSeq, qbfRename, List.map_append, List.map_cons] using
      ih.orL (List.mem_map_of_mem (f := renSeq) h1) (List.mem_map_of_mem (f := renSeq) h2)
  | cut _ h1 h2 ih =>
    simpa only [renSeq, List.map_append, List.map_cons] using
      ih.cut (List.mem_map_of_mem (f := renSeq) h1) (List.mem_map_of_mem (f := renSeq) h2)
  | @allL π' Γ Ψ x B A _ hmem hdisj hxA ih =>
    have hm : (qbfSubst (ρ x) (qbfRename ρ B) (qbfRename ρ A) :: Γ.map (qbfRename ρ),
        Ψ.map (qbfRename ρ)) ∈ π'.map renSeq := by
      rw [← qbfRename_subst hρ]
      simpa only [renSeq, List.map_cons] using List.mem_map_of_mem (f := renSeq) hmem
    refine ih.allL hm ?_ ?_
    · rw [qbfFreeVars_rename hρ, qbfBoundVars_rename]
      exact Finset.disjoint_left.2 fun v hv1 hv2 => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv1
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hv2
        exact Finset.disjoint_left.1 hdisj ha (hρ hba ▸ hb)
    · rw [qbfBoundVars_rename]; exact fun hm => hxA (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
  | @allR π' Γ Ψ x p A _ hmem hpA hxA hΓp hΨp hpAll ih =>
    have hm : (Γ.map (qbfRename ρ),
        qbfSubst (ρ x) (.var (ρ p)) (qbfRename ρ A) :: Ψ.map (qbfRename ρ)) ∈ π'.map renSeq := by
      change (Γ.map (qbfRename ρ),
        qbfSubst (ρ x) (qbfRename ρ (.var p)) (qbfRename ρ A) :: Ψ.map (qbfRename ρ)) ∈
        π'.map renSeq
      rw [← qbfRename_subst hρ]
      simpa only [renSeq, List.map_cons] using List.mem_map_of_mem (f := renSeq) hmem
    refine ih.allR hm ?_ ?_ ?_ ?_ ?_
    · rw [qbfBoundVars_rename]; exact fun hm => hpA (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
    · rw [qbfBoundVars_rename]; exact fun hm => hxA (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
    · intro F hF
      obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.1 hF
      rw [qbfFreeVars_rename hρ]
      exact fun hm => hΓp F₀ hF₀ (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
    · intro F hF
      obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.1 hF
      rw [qbfFreeVars_rename hρ]
      exact fun hm => hΨp F₀ hF₀ (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
    · change ρ p ∉ (qbfRename ρ (.all x A)).freeVars
      rw [qbfFreeVars_rename hρ]
      exact fun hm => hpAll (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
  | @exL π' Γ Ψ x p A _ hmem hpA hxA hΓp hΨp hpEx ih =>
    have hm : (qbfSubst (ρ x) (.var (ρ p)) (qbfRename ρ A) :: Γ.map (qbfRename ρ),
        Ψ.map (qbfRename ρ)) ∈ π'.map renSeq := by
      change (qbfSubst (ρ x) (qbfRename ρ (.var p)) (qbfRename ρ A) :: Γ.map (qbfRename ρ),
        Ψ.map (qbfRename ρ)) ∈ π'.map renSeq
      rw [← qbfRename_subst hρ]
      simpa only [renSeq, List.map_cons] using List.mem_map_of_mem (f := renSeq) hmem
    refine ih.exL hm ?_ ?_ ?_ ?_ ?_
    · rw [qbfBoundVars_rename]; exact fun hm => hpA (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
    · rw [qbfBoundVars_rename]; exact fun hm => hxA (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
    · intro F hF
      obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.1 hF
      rw [qbfFreeVars_rename hρ]
      exact fun hm => hΓp F₀ hF₀ (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
    · intro F hF
      obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.1 hF
      rw [qbfFreeVars_rename hρ]
      exact fun hm => hΨp F₀ hF₀ (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
    · change ρ p ∉ (qbfRename ρ (.ex x A)).freeVars
      rw [qbfFreeVars_rename hρ]
      exact fun hm => hpEx (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)
  | @exR π' Γ Ψ x B A _ hmem hdisj hxA ih =>
    have hm : (Γ.map (qbfRename ρ),
        qbfSubst (ρ x) (qbfRename ρ B) (qbfRename ρ A) :: Ψ.map (qbfRename ρ)) ∈ π'.map renSeq := by
      rw [← qbfRename_subst hρ]
      simpa only [renSeq, List.map_cons] using List.mem_map_of_mem (f := renSeq) hmem
    refine ih.exR hm ?_ ?_
    · rw [qbfFreeVars_rename hρ, qbfBoundVars_rename]
      exact Finset.disjoint_left.2 fun v hv1 hv2 => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv1
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hv2
        exact Finset.disjoint_left.1 hdisj ha (hρ hba ▸ hb)
    · rw [qbfBoundVars_rename]; exact fun hm => hxA (by
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 hm; exact hρ heq ▸ hy)

/-! ### 3. Definition 8 (`mainlncs.tex:1749`) and Proposition (`mainlncs.tex:1771`) -/

/-- **Definition 8 (`def:extqbf`, `mainlncs.tex:1749`)**: inductive witness that variable `a`
represents the (possibly open, non-prenex) QBF `A` inside `(pfx, L)` via `IndExt` definitions. -/
inductive QBFExtEnc (pfx : DQBFPrefix ℕ) (L : List (Proposition ℕ)) : QBF ℕ → ℕ → Prop
  | var (u : ℕ) : u ∈ pfx.allVars → QBFExtEnc pfx L (.var u) u
  | bot (c : ℕ) :
      c ∈ pfx.existVars → pfx.deps c = ∅ → indExtOrFormula [] c [] ∈ L →
      QBFExtEnc pfx L .bot c
  | top (c : ℕ) :
      c ∈ pfx.existVars → pfx.deps c = ∅ → indExtAndFormula [] c [] ∈ L →
      QBFExtEnc pfx L .top c
  | not {A : QBF ℕ} {a c : ℕ} :
      QBFExtEnc pfx L A a →
      c ∈ pfx.existVars → pfx.deps c = pfx.depSet a →
      indExtAndFormula [] c [(a, false)] ∈ L →
      QBFExtEnc pfx L (.not A) c
  | and {A B : QBF ℕ} {a b c : ℕ} :
      QBFExtEnc pfx L A a → QBFExtEnc pfx L B b →
      c ∈ pfx.existVars → pfx.deps c = pfx.depSet a ∪ pfx.depSet b →
      indExtAndFormula [] c [(a, true), (b, true)] ∈ L →
      QBFExtEnc pfx L (.and A B) c
  | or {A B : QBF ℕ} {a b c : ℕ} :
      QBFExtEnc pfx L A a → QBFExtEnc pfx L B b →
      c ∈ pfx.existVars → pfx.deps c = pfx.depSet a ∪ pfx.depSet b →
      indExtOrFormula [] c [(a, true), (b, true)] ∈ L →
      QBFExtEnc pfx L (.or A B) c
  | all {x : ℕ} {A : QBF ℕ} {a ax anx c : ℕ} :
      x ∈ pfx.univVars → QBFExtEnc pfx L A a →
      ax ∈ pfx.existVars → anx ∈ pfx.existVars → c ∈ pfx.existVars →
      pfx.deps ax = pfx.depSet a \ {x} → pfx.deps anx = pfx.depSet a \ {x} →
      pfx.deps c = pfx.depSet a \ {x} →
      indExtAndFormula [(x, true)] ax [(a, true)] ∈ L →
      indExtAndFormula [(x, false)] anx [(a, true)] ∈ L →
      indExtAndFormula [] c [(anx, true), (ax, true)] ∈ L →
      QBFExtEnc pfx L (.all x A) c
  | ex {x : ℕ} {A : QBF ℕ} {a ax anx c : ℕ} :
      x ∈ pfx.univVars → QBFExtEnc pfx L A a →
      ax ∈ pfx.existVars → anx ∈ pfx.existVars → c ∈ pfx.existVars →
      pfx.deps ax = pfx.depSet a \ {x} → pfx.deps anx = pfx.depSet a \ {x} →
      pfx.deps c = pfx.depSet a \ {x} →
      indExtAndFormula [(x, true)] ax [(a, true)] ∈ L →
      indExtAndFormula [(x, false)] anx [(a, true)] ∈ L →
      indExtOrFormula [] c [(anx, true), (ax, true)] ∈ L →
      QBFExtEnc pfx L (.ex x A) c

theorem QBFExtEnc.var_in_allVars {pfx : DQBFPrefix ℕ} {L : List (Proposition ℕ)}
    {A : QBF ℕ} {a : ℕ} (h : QBFExtEnc pfx L A a) : a ∈ pfx.allVars := by
  cases h with
  | var _ hu => exact hu
  | bot _ hc _ _ | top _ hc _ _ | not _ hc _ _ | and _ _ hc _ _ | or _ _ hc _ _
  | all _ _ _ _ hc _ _ _ _ _ _ | ex _ _ _ _ hc _ _ _ _ _ _ => exact Finset.mem_union_right _ hc

theorem QBFExtEnc.mono {pfx1 pfx2 : DQBFPrefix ℕ} {L₁ L₂ : List (Proposition ℕ)}
    {A : QBF ℕ} {a : ℕ} (h : QBFExtEnc pfx1 L₁ A a)
    (hext : pfx1.Extends pfx2) (hL : L₁ ⊆ L₂) : QBFExtEnc pfx2 L₂ A a := by
  have hdep : ∀ v ∈ pfx1.allVars, pfx2.depSet v = pfx1.depSet v := fun v hv => by
    rcases Finset.mem_union.1 hv with hU | hE
    · rw [pfx1.depSet_univ hU, pfx2.depSet_univ (hext.1 hU)]
    · rw [pfx1.depSet_exist hE, pfx2.depSet_exist (hext.2.1 hE), hext.2.2 v hE]
  induction h with
  | var u hu => exact .var u ((Finset.union_subset_union hext.1 hext.2.1) hu)
  | bot c hc hd hf => exact .bot c (hext.2.1 hc) (by rw [hext.2.2 c hc, hd]) (hL hf)
  | top c hc hd hf => exact .top c (hext.2.1 hc) (by rw [hext.2.2 c hc, hd]) (hL hf)
  | @not A a c hA hc hd hf ih =>
    exact .not ih (hext.2.1 hc) (by rw [hext.2.2 c hc, hd, hdep _ hA.var_in_allVars]) (hL hf)
  | @and A B a b c hA hB hc hd hf ihA ihB =>
    exact .and ihA ihB (hext.2.1 hc)
      (by rw [hext.2.2 c hc, hd, hdep _ hA.var_in_allVars, hdep _ hB.var_in_allVars]) (hL hf)
  | @or A B a b c hA hB hc hd hf ihA ihB =>
    exact .or ihA ihB (hext.2.1 hc)
      (by rw [hext.2.2 c hc, hd, hdep _ hA.var_in_allVars, hdep _ hB.var_in_allVars]) (hL hf)
  | @all x A a ax anx c hx hA hax hanx hc dax danx dc f1 f2 f3 ih =>
    exact .all (hext.1 hx) ih (hext.2.1 hax) (hext.2.1 hanx) (hext.2.1 hc)
      (by rw [hext.2.2 _ hax, dax, hdep _ hA.var_in_allVars])
      (by rw [hext.2.2 _ hanx, danx, hdep _ hA.var_in_allVars])
      (by rw [hext.2.2 _ hc, dc, hdep _ hA.var_in_allVars])
      (hL f1) (hL f2) (hL f3)
  | @ex x A a ax anx c hx hA hax hanx hc dax danx dc f1 f2 f3 ih =>
    exact .ex (hext.1 hx) ih (hext.2.1 hax) (hext.2.1 hanx) (hext.2.1 hc)
      (by rw [hext.2.2 _ hax, dax, hdep _ hA.var_in_allVars])
      (by rw [hext.2.2 _ hanx, danx, hdep _ hA.var_in_allVars])
      (by rw [hext.2.2 _ hc, dc, hdep _ hA.var_in_allVars])
      (hL f1) (hL f2) (hL f3)

/-- General dependency-set characterization of `QBFExtEnc`: `pfx.depSet a` is the union of
`pfx.depSet v` over free variables `v ∈ A.freeVars` (when bound variables are disjoint from
free-variable dependency sets). -/
theorem QBFExtEnc.depSet_subset {pfx : DQBFPrefix ℕ} {L : List (Proposition ℕ)}
    {A : QBF ℕ} {a : ℕ} (h : QBFExtEnc pfx L A a) :
    pfx.depSet a ⊆ A.freeVars.biUnion pfx.depSet := by
  induction h with
  | var u _ => simp [QBF.freeVars_var]
  | bot c hc hd _ => simp [pfx.depSet_exist hc, hd, QBF.freeVars_bot]
  | top c hc hd _ => simp [pfx.depSet_exist hc, hd, QBF.freeVars_top]
  | not _ hc hd _ ih => simpa [pfx.depSet_exist hc, hd, QBF.freeVars_not] using ih
  | and _ _ hc hd _ ihA ihB =>
    rw [pfx.depSet_exist hc, hd, QBF.freeVars_and, Finset.union_biUnion]
    exact Finset.union_subset_union ihA ihB
  | or _ _ hc hd _ ihA ihB =>
    rw [pfx.depSet_exist hc, hd, QBF.freeVars_or, Finset.union_biUnion]
    exact Finset.union_subset_union ihA ihB
  | @all x A a ax anx c hx _ _ _ hc _ _ dc _ _ _ ih =>
    rw [pfx.depSet_exist hc, dc, QBF.freeVars_all]
    intro w hw
    obtain ⟨hwa, hwx⟩ := Finset.mem_sdiff.1 hw
    obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 (ih hwa)
    refine Finset.mem_biUnion.2 ⟨v, Finset.mem_erase.2 ⟨?_, hv⟩, hwv⟩
    rintro rfl
    rw [pfx.depSet_univ hx] at hwv
    exact hwx hwv
  | @ex x A a ax anx c hx _ _ _ hc _ _ dc _ _ _ ih =>
    rw [pfx.depSet_exist hc, dc, QBF.freeVars_ex]
    intro w hw
    obtain ⟨hwa, hwx⟩ := Finset.mem_sdiff.1 hw
    obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 (ih hwa)
    refine Finset.mem_biUnion.2 ⟨v, Finset.mem_erase.2 ⟨?_, hv⟩, hwv⟩
    rintro rfl
    rw [pfx.depSet_univ hx] at hwv
    exact hwx hwv

/-- **Proposition (`mainlncs.tex:1771`)**: the dependency set `D_a` of an extension variable `a`
representing a QBF `A` under Definition 8 (all free variables universal in `pfx`) is exactly
`A.freeVars`. -/
theorem defExtQBF_depSet_eq_freeVars {pfx : DQBFPrefix ℕ} {L : List (Proposition ℕ)}
    {A : QBF ℕ} {a : ℕ} (h : QBFExtEnc pfx L A a) (hU : A.freeVars ⊆ pfx.univVars) :
    pfx.depSet a = A.freeVars := by
  induction h with
  | var u _ => rw [pfx.depSet_univ (hU (by simp [QBF.freeVars_var])), QBF.freeVars_var]
  | bot c hc hd _ => rw [pfx.depSet_exist hc, hd, QBF.freeVars_bot]
  | top c hc hd _ => rw [pfx.depSet_exist hc, hd, QBF.freeVars_top]
  | not _ hc hd _ ih =>
    rw [pfx.depSet_exist hc, hd, ih (by simpa [QBF.freeVars_not] using hU), QBF.freeVars_not]
  | and _ _ hc hd _ ihA ihB =>
    simp only [QBF.freeVars_and, Finset.union_subset_iff] at hU ⊢
    rw [pfx.depSet_exist hc, hd, ihA hU.1, ihB hU.2]
  | or _ _ hc hd _ ihA ihB =>
    simp only [QBF.freeVars_or, Finset.union_subset_iff] at hU ⊢
    rw [pfx.depSet_exist hc, hd, ihA hU.1, ihB hU.2]
  | @all x A a ax anx c hx _ _ _ hc _ _ dc _ _ _ ih =>
    have hUA : A.freeVars ⊆ pfx.univVars := fun w hw => by
      by_cases hwx : w = x
      · exact hwx ▸ hx
      · exact hU (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨hwx, hw⟩)
    rw [pfx.depSet_exist hc, dc, ih hUA, QBF.freeVars_all, Finset.sdiff_singleton_eq_erase]
  | @ex x A a ax anx c hx _ _ _ hc _ _ dc _ _ _ ih =>
    have hUA : A.freeVars ⊆ pfx.univVars := fun w hw => by
      by_cases hwx : w = x
      · exact hwx ▸ hx
      · exact hU (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨hwx, hw⟩)
    rw [pfx.depSet_exist hc, dc, ih hUA, QBF.freeVars_ex, Finset.sdiff_singleton_eq_erase]

/-- Construct a Definition 8 extension variable representing any QBF `A` (all of whose free
variables are declared in `pfx1` and bound variables are universal in `pfx1`) in at most
`3 * A.size` `IndExtFrege + ∀red` steps and constant formula size `≤ 40`. -/
theorem encodeQBF {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)} (A : QBF ℕ)
    (hφ : VarsInPrefix pfx0 φ) (hL₁ : VarsInPrefix pfx1 L₁) (hext0 : pfx0.Extends pfx1)
    (hfree : A.freeVars ⊆ pfx1.allVars) (hbound : qbfBoundVars A ⊆ pfx1.univVars) :
    ∃ pfx2 L₂ a,
      IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ (3 * A.size) 40 ∧
      pfx2.univVars = pfx1.univVars ∧
      QBFExtEnc pfx2 L₂ A a := by
  induction A generalizing pfx1 L₁ with
  | var u =>
    exact ⟨pfx1, L₁, u, IndExtGrows.refl.mono (by simp) (by omega), rfl,
      .var u (hfree (Finset.mem_singleton_self u))⟩
  | bot =>
    obtain ⟨pfx2, c, hg, _, hcE, hU, hdc⟩ :=
      IndExtGrows.addIndExtOrFresh (pfx0 := pfx0) (φ := φ) (L₁ := L₁) [] [] hφ hL₁ hext0
        (by simp) (by simp)
    have hd : pfx2.deps c = ∅ := by rw [hdc]; ext w; simp [indExtDepSet_eq_sdiff,
      DQBFPrefix.mem_litListDeps]
    exact ⟨pfx2, _, c, hg.mono (by simp [QBF.size]) (by simp), hU, .bot c hcE hd List.mem_cons_self⟩
  | top =>
    obtain ⟨pfx2, c, hg, _, hcE, hU, hdc⟩ :=
      IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := L₁) [] [] hφ hL₁ hext0
        (by simp) (by simp)
    have hd : pfx2.deps c = ∅ := by rw [hdc]; ext w; simp [indExtDepSet_eq_sdiff,
      DQBFPrefix.mem_litListDeps]
    exact ⟨pfx2, _, c, hg.mono (by simp [QBF.size]) (by simp), hU, .top c hcE hd List.mem_cons_self⟩
  | not A ih =>
    obtain ⟨pfxA, La, a, hgA, hUa, heA⟩ := ih hL₁ hext0 hfree hbound
    have hLa := hgA.varsInPrefix hL₁
    obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
      IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := La) [] [(a, false)] hφ hLa
        (hext0.trans hgA.1) (by simp) (by simp [heA.var_in_allVars])
    have hdep_eq : pfx2.deps c = pfx2.depSet a := by
      have ha_eq : pfx2.depSet a = pfxA.depSet a := by
        rcases Finset.mem_union.1 heA.var_in_allVars with hU | hE
        · rw [pfxA.depSet_univ hU, pfx2.depSet_univ (hgC.1.1 hU)]
        · rw [pfxA.depSet_exist hE, pfx2.depSet_exist (hgC.1.2.1 hE), hgC.1.2.2 a hE]
      rw [hdc, ha_eq]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
    exact ⟨pfx2, _, c, (hgA.trans hgC).mono (by simp [QBF.size]; omega) (by simp), hUc.trans hUa,
      .not (heA.mono hgC.1 hgC.subset) hcE hdep_eq List.mem_cons_self⟩
  | and A B ihA ihB =>
    simp only [QBF.freeVars_and, qbfBoundVars, Finset.union_subset_iff] at hfree hbound
    obtain ⟨pfxA, La, a, hgA, hUa, heA⟩ := ihA hL₁ hext0 hfree.1 hbound.1
    have hLa := hgA.varsInPrefix hL₁
    obtain ⟨pfxB, Lb, b, hgB, hUb, heB⟩ :=
      ihB hLa (hext0.trans hgA.1)
        (hfree.2.trans (Finset.union_subset_union hgA.1.1 hgA.1.2.1)) (hUa ▸ hbound.2)
    have hLb := hgB.varsInPrefix hLa
    have heA' := heA.mono hgB.1 hgB.subset
    obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
      IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := Lb) [] [(a, true), (b, true)]
        hφ hLb ((hext0.trans hgA.1).trans hgB.1) (by simp)
        (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact heA'.var_in_allVars
            · exact heB.var_in_allVars)
    have hdep_eq : pfx2.deps c = pfx2.depSet a ∪ pfx2.depSet b := by
      have hd_eq : ∀ v ∈ pfxB.allVars, pfx2.depSet v = pfxB.depSet v := fun v hv => by
        rcases Finset.mem_union.1 hv with hU | hE
        · rw [pfxB.depSet_univ hU, pfx2.depSet_univ (hgC.1.1 hU)]
        · rw [pfxB.depSet_exist hE, pfx2.depSet_exist (hgC.1.2.1 hE), hgC.1.2.2 v hE]
      rw [hdc, hd_eq a heA'.var_in_allVars, hd_eq b heB.var_in_allVars]
      ext w
      simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
        DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union]
      constructor
      · rintro ⟨l, rfl | rfl, hw⟩
        · exact Or.inl hw
        · exact Or.inr hw
      · rintro (hw | hw)
        · exact ⟨(a, true), Or.inl rfl, hw⟩
        · exact ⟨(b, true), Or.inr rfl, hw⟩
    exact ⟨pfx2, _, c, ((hgA.trans hgB).trans hgC).mono (by simp [QBF.size]; omega) (by simp),
      hUc.trans (hUb.trans hUa),
      .and (heA'.mono hgC.1 hgC.subset) (heB.mono hgC.1 hgC.subset) hcE hdep_eq List.mem_cons_self⟩
  | or A B ihA ihB =>
    simp only [QBF.freeVars_or, qbfBoundVars, Finset.union_subset_iff] at hfree hbound
    obtain ⟨pfxA, La, a, hgA, hUa, heA⟩ := ihA hL₁ hext0 hfree.1 hbound.1
    have hLa := hgA.varsInPrefix hL₁
    obtain ⟨pfxB, Lb, b, hgB, hUb, heB⟩ :=
      ihB hLa (hext0.trans hgA.1)
        (hfree.2.trans (Finset.union_subset_union hgA.1.1 hgA.1.2.1)) (hUa ▸ hbound.2)
    have hLb := hgB.varsInPrefix hLa
    have heA' := heA.mono hgB.1 hgB.subset
    obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
      IndExtGrows.addIndExtOrFresh (pfx0 := pfx0) (φ := φ) (L₁ := Lb) [] [(a, true), (b, true)]
        hφ hLb ((hext0.trans hgA.1).trans hgB.1) (by simp)
        (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact heA'.var_in_allVars
            · exact heB.var_in_allVars)
    have hdep_eq : pfx2.deps c = pfx2.depSet a ∪ pfx2.depSet b := by
      have hd_eq : ∀ v ∈ pfxB.allVars, pfx2.depSet v = pfxB.depSet v := fun v hv => by
        rcases Finset.mem_union.1 hv with hU | hE
        · rw [pfxB.depSet_univ hU, pfx2.depSet_univ (hgC.1.1 hU)]
        · rw [pfxB.depSet_exist hE, pfx2.depSet_exist (hgC.1.2.1 hE), hgC.1.2.2 v hE]
      rw [hdc, hd_eq a heA'.var_in_allVars, hd_eq b heB.var_in_allVars]
      ext w
      simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
        DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union]
      constructor
      · rintro ⟨l, rfl | rfl, hw⟩
        · exact Or.inl hw
        · exact Or.inr hw
      · rintro (hw | hw)
        · exact ⟨(a, true), Or.inl rfl, hw⟩
        · exact ⟨(b, true), Or.inr rfl, hw⟩
    exact ⟨pfx2, _, c, ((hgA.trans hgB).trans hgC).mono (by simp [QBF.size]; omega) (by simp),
      hUc.trans (hUb.trans hUa),
      .or (heA'.mono hgC.1 hgC.subset) (heB.mono hgC.1 hgC.subset) hcE hdep_eq List.mem_cons_self⟩
  | all x A ih =>
    simp only [qbfBoundVars, Finset.insert_subset_iff] at hbound
    have hfreeA : A.freeVars ⊆ pfx1.allVars := fun w hw => by
      by_cases hwx : w = x
      · exact Finset.mem_union_left _ (hwx ▸ hbound.1)
      · exact hfree (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨hwx, hw⟩)
    obtain ⟨pfxA, La, a, hgA, hUa, heA⟩ := ih hL₁ hext0 hfreeA hbound.2
    have hLa := hgA.varsInPrefix hL₁
    have hxA : x ∈ pfxA.univVars := hUa ▸ hbound.1
    obtain ⟨pfxP, ax, hgP, _, haxE, hUp, hdax⟩ :=
      IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := La) [(x, true)] [(a, true)]
        hφ hLa (hext0.trans hgA.1) (by simp [hxA]) (by simp [heA.var_in_allVars])
    have hLp := hgP.varsInPrefix hLa
    have hxP : x ∈ pfxP.univVars := hUp ▸ hxA
    have haP : a ∈ pfxP.allVars := (heA.mono hgP.1 hgP.subset).var_in_allVars
    obtain ⟨pfxN, anx, hgN, _, hanxE, hUn, hdanx⟩ :=
      IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := _ :: La) [(x, false)] [(a, true)]
        hφ hLp ((hext0.trans hgA.1).trans hgP.1) (by simp [hxP]) (by simp [haP])
    have hLn := hgN.varsInPrefix hLp
    have haxN : ax ∈ pfxN.existVars := hgN.1.2.1 haxE
    obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
      IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := _ :: _ :: La)
        [] [(anx, true), (ax, true)] hφ hLn (((hext0.trans hgA.1).trans hgP.1).trans hgN.1)
        (by simp)
        (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact Finset.mem_union_right _ hanxE
            · exact Finset.mem_union_right _ haxN)
    have hextA2 : pfxA.Extends pfx2 := (hgP.1.trans hgN.1).trans hgC.1
    have hd_a : ∀ p : DQBFPrefix ℕ, pfxA.Extends p → p.depSet a = pfxA.depSet a := fun p hp => by
      rcases Finset.mem_union.1 heA.var_in_allVars with hU | hE
      · rw [pfxA.depSet_univ hU, p.depSet_univ (hp.1 hU)]
      · rw [pfxA.depSet_exist hE, p.depSet_exist (hp.2.1 hE), hp.2.2 a hE]
    have hdax_eq : pfxP.deps ax = pfxA.depSet a \ {x} := by
      rw [hdax]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
    have hdanx_eq : pfxN.deps anx = pfxA.depSet a \ {x} := by
      rw [hdanx, ← hd_a pfxP hgP.1]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
    have hdc_eq : pfx2.deps c = pfx2.depSet a \ {x} := by
      rw [hdc, hd_a pfx2 hextA2]; ext w
      simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
        DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨l, rfl | rfl, hw⟩
        · rw [pfxN.depSet_exist hanxE, hdanx_eq] at hw; exact hw
        · rw [pfxN.depSet_exist haxN, hgN.1.2.2 ax haxE, hdax_eq] at hw; exact hw
      · intro hw
        exact ⟨(anx, true), Or.inl rfl, by rw [pfxN.depSet_exist hanxE, hdanx_eq]; exact hw⟩
    have hgAll := ((hgA.trans hgP).trans hgN).trans hgC
    refine ⟨pfx2, _, c, hgAll.mono (by simp [QBF.size]; omega) (by simp),
      hUc.trans (hUn.trans (hUp.trans hUa)),
      .all (hextA2.1 hxA)
        (heA.mono hextA2 (List.Subset.trans (List.Subset.trans hgP.subset hgN.subset) hgC.subset))
        (hgC.1.2.1 haxN) (hgC.1.2.1 hanxE) hcE
        (by rw [(hgN.1.trans hgC.1).2.2 ax haxE, hdax_eq, hd_a pfx2 hextA2])
        (by rw [hgC.1.2.2 anx hanxE, hdanx_eq, hd_a pfx2 hextA2])
        hdc_eq
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self⟩
  | ex x A ih =>
    simp only [qbfBoundVars, Finset.insert_subset_iff] at hbound
    have hfreeA : A.freeVars ⊆ pfx1.allVars := fun w hw => by
      by_cases hwx : w = x
      · exact Finset.mem_union_left _ (hwx ▸ hbound.1)
      · exact hfree (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨hwx, hw⟩)
    obtain ⟨pfxA, La, a, hgA, hUa, heA⟩ := ih hL₁ hext0 hfreeA hbound.2
    have hLa := hgA.varsInPrefix hL₁
    have hxA : x ∈ pfxA.univVars := hUa ▸ hbound.1
    obtain ⟨pfxP, ax, hgP, _, haxE, hUp, hdax⟩ :=
      IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := La) [(x, true)] [(a, true)]
        hφ hLa (hext0.trans hgA.1) (by simp [hxA]) (by simp [heA.var_in_allVars])
    have hLp := hgP.varsInPrefix hLa
    have hxP : x ∈ pfxP.univVars := hUp ▸ hxA
    have haP : a ∈ pfxP.allVars := (heA.mono hgP.1 hgP.subset).var_in_allVars
    obtain ⟨pfxN, anx, hgN, _, hanxE, hUn, hdanx⟩ :=
      IndExtGrows.addIndExtAndFresh (pfx0 := pfx0) (φ := φ) (L₁ := _ :: La) [(x, false)] [(a, true)]
        hφ hLp ((hext0.trans hgA.1).trans hgP.1) (by simp [hxP]) (by simp [haP])
    have hLn := hgN.varsInPrefix hLp
    have haxN : ax ∈ pfxN.existVars := hgN.1.2.1 haxE
    obtain ⟨pfx2, c, hgC, _, hcE, hUc, hdc⟩ :=
      IndExtGrows.addIndExtOrFresh (pfx0 := pfx0) (φ := φ) (L₁ := _ :: _ :: La)
        [] [(anx, true), (ax, true)] hφ hLn (((hext0.trans hgA.1).trans hgP.1).trans hgN.1)
        (by simp)
        (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact Finset.mem_union_right _ hanxE
            · exact Finset.mem_union_right _ haxN)
    have hextA2 : pfxA.Extends pfx2 := (hgP.1.trans hgN.1).trans hgC.1
    have hd_a : ∀ p : DQBFPrefix ℕ, pfxA.Extends p → p.depSet a = pfxA.depSet a := fun p hp => by
      rcases Finset.mem_union.1 heA.var_in_allVars with hU | hE
      · rw [pfxA.depSet_univ hU, p.depSet_univ (hp.1 hU)]
      · rw [pfxA.depSet_exist hE, p.depSet_exist (hp.2.1 hE), hp.2.2 a hE]
    have hdax_eq : pfxP.deps ax = pfxA.depSet a \ {x} := by
      rw [hdax]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
    have hdanx_eq : pfxN.deps anx = pfxA.depSet a \ {x} := by
      rw [hdanx, ← hd_a pfxP hgP.1]; ext w; simp [indExtDepSet_eq_sdiff, DQBFPrefix.mem_litListDeps]
    have hdc_eq : pfx2.deps c = pfx2.depSet a \ {x} := by
      rw [hdc, hd_a pfx2 hextA2]; ext w
      simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
        DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨l, rfl | rfl, hw⟩
        · rw [pfxN.depSet_exist hanxE, hdanx_eq] at hw; exact hw
        · rw [pfxN.depSet_exist haxN, hgN.1.2.2 ax haxE, hdax_eq] at hw; exact hw
      · intro hw
        exact ⟨(anx, true), Or.inl rfl, by rw [pfxN.depSet_exist hanxE, hdanx_eq]; exact hw⟩
    have hgAll := ((hgA.trans hgP).trans hgN).trans hgC
    refine ⟨pfx2, _, c, hgAll.mono (by simp [QBF.size]; omega) (by simp),
      hUc.trans (hUn.trans (hUp.trans hUa)),
      .ex (hextA2.1 hxA)
        (heA.mono hextA2 (List.Subset.trans (List.Subset.trans hgP.subset hgN.subset) hgC.subset))
        (hgC.1.2.1 haxN) (hgC.1.2.1 hanxE) hcE
        (by rw [(hgN.1.trans hgC.1).2.2 ax haxE, hdax_eq, hd_a pfx2 hextA2])
        (by rw [hgC.1.2.2 anx hanxE, hdanx_eq, hd_a pfx2 hextA2])
        hdc_eq
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self⟩

end Papers.arxiv_2505_20069
