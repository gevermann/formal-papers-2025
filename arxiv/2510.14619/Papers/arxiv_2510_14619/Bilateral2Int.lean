module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Ayhan, "Problems and Consequences of
   Bilateral Notions of (Meta-)Derivability", arXiv:2510.14619,
   https://arxiv.org/abs/2510.14619, DOI: https://doi.org/10.1007/s10670-025-01004-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Papers.arxiv_2510_14619.BHK
public import Papers.arxiv_2510_14619.Defs

/-! # Bilateral Natural Deduction (`N2Int`), Cut-Free Sequent Calculus (`SC2Int`), and `2Int` Models

Formalization of the `{atom, ⊥, ∧, ∨, →}` fragment of the bilateral proof systems `N2Int`
(Wansing, 2017) and `SC2Int` (Ayhan, 2021) together with Wansing's (2016a) bilateral Kripke
semantics, matching Section 2 (`paper.md:36–90`, Footnotes 8, 10, 11), Footnote 13
(`paper.md:161`), and Section 4.3.2 (`paper.md:258`) of Sara Ayhan, *Problems and Consequences of
Bilateral Notions of (Meta-)Derivability* (`arXiv:2510.14619`).

## Main definitions

- `N2IntDerivation` and `N2IntTag`: bilateral natural deduction with single-line proof rules and
  double-line refutation rules, instantiated as a `Cslib.Logic.InferenceSystem`.
- `SC2IntDerivation` and `SC2IntTag`: cut-free bilateral sequent calculus with signed sequents
  `(Γ; Δ) ⊢⁺ A` and `(Γ; Δ) ⊢⁻ A`, including `∧R₁⁺`, `∧R₁ₐ⁻`, and `∧R₁ᵦ⁻` (`paper.md:78–81`).
- `KripkeModel2Int`: bilateral Kripke frames with independent hereditary support of truth
  (`forcesPos`) and support of falsity (`forcesNeg`) (Wansing, 2016a, p. 442; `paper.md:258`).

## Main results

- `ndIPL_to_n2Int` and `sc2Int_emptyNeg_to_ndIPL`: faithful embedding and projection between
  `Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom)` and the positive fragment of `N2Int` /
  `SC2Int`.
- `sc2Int_to_n2Int`: translation from cut-free `SC2Int` derivations into `N2Int` derivations
  (`paper.md:84`).
- `n2Int_bhk_sound`, `sc2Int_bhk_sound`, `n2Int_kripke_sound`, and `sc2Int_kripke_sound`:
  constructive BHK/dual-BHK realizability and `2Int` Kripke soundness.
- `sc2Int_disjunction_property` and `sc2Int_dual_conjunction_property`: the disjunction property
  and dual conjunction property of `SC2Int` (Section 2, `paper.md:36`).
- `sc2Int_empty_consistent` and `n2Int_empty_consistent`: mutual exclusivity of provability and
  refutability on the empty context `(∅; ∅)` (Footnote 13, `paper.md:161`).
- `sc2Int_inconsistent_ctx_both_derivable` and `sc2Int_inconsistent_ctx_nontrivial`: on an
  inconsistent context `({p}; {p})`, both `⊢⁺ p` and `⊢⁻ p` are derivable, yet distinct atoms
  `q ≠ p` remain neither derivable nor dually derivable (Footnote 13 & Section 4.3.2,
  `paper.md:161,258`).
-/

public section

namespace Papers.arxiv_2510_14619

open Cslib.Logic Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

universe u v

/-! ### Bilateral Natural Deduction (`N2Int`) -/

/-- Bilateral natural deduction derivations in the `{atom, ⊥, ∧, ∨, →}` fragment of `N2Int`
(Wansing, 2017; Section 2, `paper.md:38–72`), indexed by bilateral context `(Γ; Δ)`, polarity
(`pos` for single-line proof rules, `neg` for double-line refutation rules), and conclusion
formula. -/
inductive N2IntDerivation {Atom : Type u} [DecidableEq Atom] :
    BilateralCtx Atom → Polarity → Proposition Atom → Type u where
  /-- Assumption rule: `A ∈ Γ` yields a proof of `A`. -/
  | assPos {ctx : BilateralCtx Atom} {A : Proposition Atom} (h : A ∈ ctx.assumptions) :
      N2IntDerivation ctx .pos A
  /-- Counterassumption rule: `A ∈ Δ` yields a refutation of `A`. -/
  | assNeg {ctx : BilateralCtx Atom} {A : Proposition Atom} (h : A ∈ ctx.counterassumptions) :
      N2IntDerivation ctx .neg A
  /-- Intuitionistic ex falso quodlibet for positive proofs (`⊥` has no proof). -/
  | efqPos {ctx : BilateralCtx Atom} (A : Proposition Atom) :
      N2IntDerivation ctx .pos ⊥ → N2IntDerivation ctx .pos A
  /-- Canonical refutation of `⊥`. -/
  | botINeg {ctx : BilateralCtx Atom} : N2IntDerivation ctx .neg ⊥
  /-- Positive conjunction introduction `∧I` (single line, `paper.md:70`). -/
  | andIPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .pos A → N2IntDerivation ctx .pos B →
      N2IntDerivation ctx .pos (.and A B)
  /-- Positive conjunction elimination (left). -/
  | andE1Pos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .pos (.and A B) → N2IntDerivation ctx .pos A
  /-- Positive conjunction elimination (right). -/
  | andE2Pos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .pos (.and A B) → N2IntDerivation ctx .pos B
  /-- Negative conjunction introduction `∧I₁^d` (double line, `paper.md:70`). -/
  | andI1Neg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .neg A → N2IntDerivation ctx .neg (.and A B)
  /-- Negative conjunction introduction `∧I₂^d` (double line, `paper.md:70`). -/
  | andI2Neg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .neg B → N2IntDerivation ctx .neg (.and A B)
  /-- Negative conjunction elimination (dual to disjunction elimination). -/
  | andENeg {ctx : BilateralCtx Atom} {A B C : Proposition Atom} {s : Polarity} :
      N2IntDerivation ctx .neg (.and A B) →
      N2IntDerivation (ctx.insertNeg A) s C →
      N2IntDerivation (ctx.insertNeg B) s C →
      N2IntDerivation ctx s C
  /-- Positive disjunction introduction (left). -/
  | orI1Pos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .pos A → N2IntDerivation ctx .pos (.or A B)
  /-- Positive disjunction introduction (right). -/
  | orI2Pos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .pos B → N2IntDerivation ctx .pos (.or A B)
  /-- Positive disjunction elimination. -/
  | orEPos {ctx : BilateralCtx Atom} {A B C : Proposition Atom} {s : Polarity} :
      N2IntDerivation ctx .pos (.or A B) →
      N2IntDerivation (ctx.insertPos A) s C →
      N2IntDerivation (ctx.insertPos B) s C →
      N2IntDerivation ctx s C
  /-- Negative disjunction introduction. -/
  | orINeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .neg A → N2IntDerivation ctx .neg B →
      N2IntDerivation ctx .neg (.or A B)
  /-- Negative disjunction elimination (left). -/
  | orE1Neg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .neg (.or A B) → N2IntDerivation ctx .neg A
  /-- Negative disjunction elimination (right). -/
  | orE2Neg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .neg (.or A B) → N2IntDerivation ctx .neg B
  /-- Positive implication introduction. -/
  | impIPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation (ctx.insertPos A) .pos B → N2IntDerivation ctx .pos (.imp A B)
  /-- Positive implication elimination (modus ponens). -/
  | impEPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .pos (.imp A B) → N2IntDerivation ctx .pos A →
      N2IntDerivation ctx .pos B
  /-- Negative implication introduction (López-Escobar clause `iii)^d`). -/
  | impINeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .pos A → N2IntDerivation ctx .neg B →
      N2IntDerivation ctx .neg (.imp A B)
  /-- Negative implication elimination (extracting proof of antecedent). -/
  | impE1Neg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .neg (.imp A B) → N2IntDerivation ctx .pos A
  /-- Negative implication elimination (extracting refutation of consequent). -/
  | impE2Neg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      N2IntDerivation ctx .neg (.imp A B) → N2IntDerivation ctx .neg B

/-- Tag type identifying the `N2Int` inference system in `Cslib.Logic.InferenceSystem`. -/
inductive N2IntTag : Type where
  /-- Unique tag for the `N2Int` natural deduction system. -/
  | mk

/-- `Cslib.Logic.InferenceSystem` instance for `N2Int` over signed bilateral sequents. -/
instance instInferenceSystemN2Int {Atom : Type u} [DecidableEq Atom] :
    InferenceSystem N2IntTag (BilateralSequent Atom) where
  derivation seq := N2IntDerivation seq.ctx seq.sign seq.formula

namespace N2IntDerivation

variable {Atom : Type u} [DecidableEq Atom]

private theorem insert_subset_insert_swap {α : Type u} [DecidableEq α] {s t : Finset α}
    {a b : α} (h : s ⊆ insert a t) : insert b s ⊆ insert a (insert b t) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rcases Finset.mem_insert.mp (h hx') with rfl | hx''
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx'')

/-- Weakening of bilateral contexts in `N2Int`. -/
def weaken {ctx₁ : BilateralCtx Atom} {s : Polarity} {A : Proposition Atom} :
    N2IntDerivation ctx₁ s A → ∀ {ctx₂ : BilateralCtx Atom},
      ctx₁.Subset ctx₂ → N2IntDerivation ctx₂ s A
  | .assPos hA, _, h => .assPos ((BilateralCtx.subset_iff.mp h).1 hA)
  | .assNeg hA, _, h => .assNeg ((BilateralCtx.subset_iff.mp h).2 hA)
  | .efqPos C d, _, h => .efqPos C (d.weaken h)
  | .botINeg, _, _ => .botINeg
  | .andIPos d₁ d₂, _, h => .andIPos (d₁.weaken h) (d₂.weaken h)
  | .andE1Pos d, _, h => .andE1Pos (d.weaken h)
  | .andE2Pos d, _, h => .andE2Pos (d.weaken h)
  | .andI1Neg d, _, h => .andI1Neg (d.weaken h)
  | .andI2Neg d, _, h => .andI2Neg (d.weaken h)
  | .andENeg d d₁ d₂, _, h =>
    .andENeg (d.weaken h)
      (d₁.weaken (BilateralCtx.subset_iff.mpr
        ⟨(BilateralCtx.subset_iff.mp h).1,
         Finset.insert_subset_insert _ (BilateralCtx.subset_iff.mp h).2⟩))
      (d₂.weaken (BilateralCtx.subset_iff.mpr
        ⟨(BilateralCtx.subset_iff.mp h).1,
         Finset.insert_subset_insert _ (BilateralCtx.subset_iff.mp h).2⟩))
  | .orI1Pos d, _, h => .orI1Pos (d.weaken h)
  | .orI2Pos d, _, h => .orI2Pos (d.weaken h)
  | .orEPos d d₁ d₂, _, h =>
    .orEPos (d.weaken h)
      (d₁.weaken (BilateralCtx.subset_iff.mpr
        ⟨Finset.insert_subset_insert _ (BilateralCtx.subset_iff.mp h).1,
         (BilateralCtx.subset_iff.mp h).2⟩))
      (d₂.weaken (BilateralCtx.subset_iff.mpr
        ⟨Finset.insert_subset_insert _ (BilateralCtx.subset_iff.mp h).1,
         (BilateralCtx.subset_iff.mp h).2⟩))
  | .orINeg d₁ d₂, _, h => .orINeg (d₁.weaken h) (d₂.weaken h)
  | .orE1Neg d, _, h => .orE1Neg (d.weaken h)
  | .orE2Neg d, _, h => .orE2Neg (d.weaken h)
  | .impIPos d, _, h =>
    .impIPos (d.weaken (BilateralCtx.subset_iff.mpr
      ⟨Finset.insert_subset_insert _ (BilateralCtx.subset_iff.mp h).1,
       (BilateralCtx.subset_iff.mp h).2⟩))
  | .impEPos d₁ d₂, _, h => .impEPos (d₁.weaken h) (d₂.weaken h)
  | .impINeg d₁ d₂, _, h => .impINeg (d₁.weaken h) (d₂.weaken h)
  | .impE1Neg d, _, h => .impE1Neg (d.weaken h)
  | .impE2Neg d, _, h => .impE2Neg (d.weaken h)

private def substPosAux {ctx₂ : BilateralCtx Atom} {s : Polarity} {B : Proposition Atom} :
    N2IntDerivation ctx₂ s B →
    ∀ {ctx₁ : BilateralCtx Atom} {A : Proposition Atom},
      ctx₂.assumptions ⊆ insert A ctx₁.assumptions →
      ctx₂.counterassumptions ⊆ ctx₁.counterassumptions →
      N2IntDerivation ctx₁ .pos A →
      N2IntDerivation ctx₁ s B
  | .assPos (A := X) hX, _, A, hΓ, _, d₁ =>
    if hXA : X = A then hXA ▸ d₁
    else .assPos ((Finset.mem_insert.mp (hΓ hX)).resolve_left hXA)
  | .assNeg hX, _, _, _, hΔ, _ => .assNeg (hΔ hX)
  | .efqPos C d, _, _, hΓ, hΔ, d₁ => .efqPos C (substPosAux d hΓ hΔ d₁)
  | .botINeg, _, _, _, _, _ => .botINeg
  | .andIPos da db, _, _, hΓ, hΔ, d₁ =>
    .andIPos (substPosAux da hΓ hΔ d₁) (substPosAux db hΓ hΔ d₁)
  | .andE1Pos d, _, _, hΓ, hΔ, d₁ => .andE1Pos (substPosAux d hΓ hΔ d₁)
  | .andE2Pos d, _, _, hΓ, hΔ, d₁ => .andE2Pos (substPosAux d hΓ hΔ d₁)
  | .andI1Neg d, _, _, hΓ, hΔ, d₁ => .andI1Neg (substPosAux d hΓ hΔ d₁)
  | .andI2Neg d, _, _, hΓ, hΔ, d₁ => .andI2Neg (substPosAux d hΓ hΔ d₁)
  | .andENeg d da db, _, _, hΓ, hΔ, d₁ =>
    .andENeg (substPosAux d hΓ hΔ d₁)
      (substPosAux da hΓ (Finset.insert_subset_insert _ hΔ)
        (d₁.weaken (BilateralCtx.subset_insertNeg _ _)))
      (substPosAux db hΓ (Finset.insert_subset_insert _ hΔ)
        (d₁.weaken (BilateralCtx.subset_insertNeg _ _)))
  | .orI1Pos d, _, _, hΓ, hΔ, d₁ => .orI1Pos (substPosAux d hΓ hΔ d₁)
  | .orI2Pos d, _, _, hΓ, hΔ, d₁ => .orI2Pos (substPosAux d hΓ hΔ d₁)
  | .orEPos d da db, _, _, hΓ, hΔ, d₁ =>
    .orEPos (substPosAux d hΓ hΔ d₁)
      (substPosAux da (insert_subset_insert_swap hΓ) hΔ
        (d₁.weaken (BilateralCtx.subset_insertPos _ _)))
      (substPosAux db (insert_subset_insert_swap hΓ) hΔ
        (d₁.weaken (BilateralCtx.subset_insertPos _ _)))
  | .orINeg da db, _, _, hΓ, hΔ, d₁ =>
    .orINeg (substPosAux da hΓ hΔ d₁) (substPosAux db hΓ hΔ d₁)
  | .orE1Neg d, _, _, hΓ, hΔ, d₁ => .orE1Neg (substPosAux d hΓ hΔ d₁)
  | .orE2Neg d, _, _, hΓ, hΔ, d₁ => .orE2Neg (substPosAux d hΓ hΔ d₁)
  | .impIPos d, _, _, hΓ, hΔ, d₁ =>
    .impIPos (substPosAux d (insert_subset_insert_swap hΓ) hΔ
      (d₁.weaken (BilateralCtx.subset_insertPos _ _)))
  | .impEPos da db, _, _, hΓ, hΔ, d₁ =>
    .impEPos (substPosAux da hΓ hΔ d₁) (substPosAux db hΓ hΔ d₁)
  | .impINeg da db, _, _, hΓ, hΔ, d₁ =>
    .impINeg (substPosAux da hΓ hΔ d₁) (substPosAux db hΓ hΔ d₁)
  | .impE1Neg d, _, _, hΓ, hΔ, d₁ => .impE1Neg (substPosAux d hΓ hΔ d₁)
  | .impE2Neg d, _, _, hΓ, hΔ, d₁ => .impE2Neg (substPosAux d hΓ hΔ d₁)

private def substNegAux {ctx₂ : BilateralCtx Atom} {s : Polarity} {B : Proposition Atom} :
    N2IntDerivation ctx₂ s B →
    ∀ {ctx₁ : BilateralCtx Atom} {A : Proposition Atom},
      ctx₂.assumptions ⊆ ctx₁.assumptions →
      ctx₂.counterassumptions ⊆ insert A ctx₁.counterassumptions →
      N2IntDerivation ctx₁ .neg A →
      N2IntDerivation ctx₁ s B
  | .assPos hX, _, _, hΓ, _, _ => .assPos (hΓ hX)
  | .assNeg (A := X) hX, _, A, _, hΔ, d₁ =>
    if hXA : X = A then hXA ▸ d₁
    else .assNeg ((Finset.mem_insert.mp (hΔ hX)).resolve_left hXA)
  | .efqPos C d, _, _, hΓ, hΔ, d₁ => .efqPos C (substNegAux d hΓ hΔ d₁)
  | .botINeg, _, _, _, _, _ => .botINeg
  | .andIPos da db, _, _, hΓ, hΔ, d₁ =>
    .andIPos (substNegAux da hΓ hΔ d₁) (substNegAux db hΓ hΔ d₁)
  | .andE1Pos d, _, _, hΓ, hΔ, d₁ => .andE1Pos (substNegAux d hΓ hΔ d₁)
  | .andE2Pos d, _, _, hΓ, hΔ, d₁ => .andE2Pos (substNegAux d hΓ hΔ d₁)
  | .andI1Neg d, _, _, hΓ, hΔ, d₁ => .andI1Neg (substNegAux d hΓ hΔ d₁)
  | .andI2Neg d, _, _, hΓ, hΔ, d₁ => .andI2Neg (substNegAux d hΓ hΔ d₁)
  | .andENeg d da db, _, _, hΓ, hΔ, d₁ =>
    .andENeg (substNegAux d hΓ hΔ d₁)
      (substNegAux da hΓ (insert_subset_insert_swap hΔ)
        (d₁.weaken (BilateralCtx.subset_insertNeg _ _)))
      (substNegAux db hΓ (insert_subset_insert_swap hΔ)
        (d₁.weaken (BilateralCtx.subset_insertNeg _ _)))
  | .orI1Pos d, _, _, hΓ, hΔ, d₁ => .orI1Pos (substNegAux d hΓ hΔ d₁)
  | .orI2Pos d, _, _, hΓ, hΔ, d₁ => .orI2Pos (substNegAux d hΓ hΔ d₁)
  | .orEPos d da db, _, _, hΓ, hΔ, d₁ =>
    .orEPos (substNegAux d hΓ hΔ d₁)
      (substNegAux da (Finset.insert_subset_insert _ hΓ) hΔ
        (d₁.weaken (BilateralCtx.subset_insertPos _ _)))
      (substNegAux db (Finset.insert_subset_insert _ hΓ) hΔ
        (d₁.weaken (BilateralCtx.subset_insertPos _ _)))
  | .orINeg da db, _, _, hΓ, hΔ, d₁ =>
    .orINeg (substNegAux da hΓ hΔ d₁) (substNegAux db hΓ hΔ d₁)
  | .orE1Neg d, _, _, hΓ, hΔ, d₁ => .orE1Neg (substNegAux d hΓ hΔ d₁)
  | .orE2Neg d, _, _, hΓ, hΔ, d₁ => .orE2Neg (substNegAux d hΓ hΔ d₁)
  | .impIPos d, _, _, hΓ, hΔ, d₁ =>
    .impIPos (substNegAux d (Finset.insert_subset_insert _ hΓ) hΔ
      (d₁.weaken (BilateralCtx.subset_insertPos _ _)))
  | .impEPos da db, _, _, hΓ, hΔ, d₁ =>
    .impEPos (substNegAux da hΓ hΔ d₁) (substNegAux db hΓ hΔ d₁)
  | .impINeg da db, _, _, hΓ, hΔ, d₁ =>
    .impINeg (substNegAux da hΓ hΔ d₁) (substNegAux db hΓ hΔ d₁)
  | .impE1Neg d, _, _, hΓ, hΔ, d₁ => .impE1Neg (substNegAux d hΓ hΔ d₁)
  | .impE2Neg d, _, _, hΓ, hΔ, d₁ => .impE2Neg (substNegAux d hΓ hΔ d₁)

/-- Positive substitution (cut) in `N2Int`: substituting a proof of `A` for an assumption `A`. -/
def cutPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} {s : Polarity}
    (d₁ : N2IntDerivation ctx .pos A) (d₂ : N2IntDerivation (ctx.insertPos A) s B) :
    N2IntDerivation ctx s B :=
  substPosAux d₂ (Finset.Subset.refl _) (Finset.Subset.refl _) d₁

/-- Negative substitution (dual cut) in `N2Int`: substituting a refutation of `A` for a
counterassumption `A`. -/
def cutNeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} {s : Polarity}
    (d₁ : N2IntDerivation ctx .neg A) (d₂ : N2IntDerivation (ctx.insertNeg A) s B) :
    N2IntDerivation ctx s B :=
  substNegAux d₂ (Finset.Subset.refl _) (Finset.Subset.refl _) d₁

end N2IntDerivation

/-- Embedding of `Cslib`'s intuitionistic natural deduction `Derivation (IPL Atom)` into the
positive (empty-counterassumption) fragment of `N2Int` (Section 2, `paper.md:36`). -/
def ndIPL_to_n2Int {Atom : Type u} [DecidableEq Atom] {Γ : Ctx Atom} {A : Proposition Atom} :
    Derivation (IPL Atom) Γ A → N2IntDerivation ⟨Γ, ∅⟩ .pos A
  | .ax h => False.elim h
  | .ass h => .assPos h
  | .efq C d => .efqPos C (ndIPL_to_n2Int d)
  | .andI d₁ d₂ => .andIPos (ndIPL_to_n2Int d₁) (ndIPL_to_n2Int d₂)
  | .andE₁ d => .andE1Pos (ndIPL_to_n2Int d)
  | .andE₂ d => .andE2Pos (ndIPL_to_n2Int d)
  | .orI₁ d => .orI1Pos (ndIPL_to_n2Int d)
  | .orI₂ d => .orI2Pos (ndIPL_to_n2Int d)
  | .orE d d₁ d₂ => .orEPos (ndIPL_to_n2Int d) (ndIPL_to_n2Int d₁) (ndIPL_to_n2Int d₂)
  | .impI _ d => .impIPos (ndIPL_to_n2Int d)
  | .impE d₁ d₂ => .impEPos (ndIPL_to_n2Int d₁) (ndIPL_to_n2Int d₂)

/-! ### Cut-Free Bilateral Sequent Calculus (`SC2Int`) -/

/-- Cut-free bilateral sequent calculus `SC2Int` (Ayhan, 2021; Section 2, `paper.md:74–82`) on
the `{atom, ⊥, ∧, ∨, →}` fragment. Its right conjunction rules `andR1Pos`, `andR1aNeg`, and
`andR1bNeg` correspond verbatim to `∧R₁⁺`, `∧R₁ₐ⁻`, and `∧R₁ᵦ⁻` in `paper.md:78–81`. -/
inductive SC2IntDerivation {Atom : Type u} [DecidableEq Atom] :
    BilateralCtx Atom → Polarity → Proposition Atom → Type u where
  /-- Initial positive sequent: `A ∈ Γ` gives `(Γ; Δ) ⊢⁺ A`. -/
  | idPos {ctx : BilateralCtx Atom} {A : Proposition Atom} (h : A ∈ ctx.assumptions) :
      SC2IntDerivation ctx .pos A
  /-- Initial negative sequent: `A ∈ Δ` gives `(Γ; Δ) ⊢⁻ A`. -/
  | idNeg {ctx : BilateralCtx Atom} {A : Proposition Atom} (h : A ∈ ctx.counterassumptions) :
      SC2IntDerivation ctx .neg A
  /-- Left falsum rule: `⊥ ∈ Γ` gives `(Γ; Δ) ⊢⁺ C`. -/
  | botLPos {ctx : BilateralCtx Atom} {C : Proposition Atom} (h : ⊥ ∈ ctx.assumptions) :
      SC2IntDerivation ctx .pos C
  /-- Right falsum refutation rule: `(Γ; Δ) ⊢⁻ ⊥`. -/
  | botRNeg {ctx : BilateralCtx Atom} : SC2IntDerivation ctx .neg ⊥
  /-- Rule `∧R₁⁺` (`paper.md:79`): from `(Γ; Δ) ⊢⁺ A` and `(Γ; Δ) ⊢⁺ B`, infer
  `(Γ; Δ) ⊢⁺ A ∧ B`. -/
  | andR1Pos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      SC2IntDerivation ctx .pos A → SC2IntDerivation ctx .pos B →
      SC2IntDerivation ctx .pos (.and A B)
  /-- Rule `∧R₁ₐ⁻` (`paper.md:80`): from `(Γ; Δ) ⊢⁻ A`, infer `(Γ; Δ) ⊢⁻ A ∧ B`. -/
  | andR1aNeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      SC2IntDerivation ctx .neg A → SC2IntDerivation ctx .neg (.and A B)
  /-- Rule `∧R₁ᵦ⁻` (`paper.md:80`): from `(Γ; Δ) ⊢⁻ B`, infer `(Γ; Δ) ⊢⁻ A ∧ B`. -/
  | andR1bNeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      SC2IntDerivation ctx .neg B → SC2IntDerivation ctx .neg (.and A B)
  /-- Right positive disjunction introduction (left disjunct). -/
  | orR1Pos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      SC2IntDerivation ctx .pos A → SC2IntDerivation ctx .pos (.or A B)
  /-- Right positive disjunction introduction (right disjunct). -/
  | orR2Pos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      SC2IntDerivation ctx .pos B → SC2IntDerivation ctx .pos (.or A B)
  /-- Right negative disjunction introduction. -/
  | orRNeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      SC2IntDerivation ctx .neg A → SC2IntDerivation ctx .neg B →
      SC2IntDerivation ctx .neg (.or A B)
  /-- Right positive implication introduction. -/
  | impRPos {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      SC2IntDerivation (ctx.insertPos A) .pos B → SC2IntDerivation ctx .pos (.imp A B)
  /-- Right negative implication introduction. -/
  | impRNeg {ctx : BilateralCtx Atom} {A B : Proposition Atom} :
      SC2IntDerivation ctx .pos A → SC2IntDerivation ctx .neg B →
      SC2IntDerivation ctx .neg (.imp A B)
  /-- Left assumption rule for conjunction. -/
  | andLPos {ctx : BilateralCtx Atom} {A B C : Proposition Atom} {s : Polarity}
      (h : Proposition.and A B ∈ ctx.assumptions) :
      SC2IntDerivation ((ctx.insertPos A).insertPos B) s C → SC2IntDerivation ctx s C
  /-- Left counterassumption rule for conjunction. -/
  | andLNeg {ctx : BilateralCtx Atom} {A B C : Proposition Atom} {s : Polarity}
      (h : Proposition.and A B ∈ ctx.counterassumptions) :
      SC2IntDerivation (ctx.insertNeg A) s C → SC2IntDerivation (ctx.insertNeg B) s C →
      SC2IntDerivation ctx s C
  /-- Left assumption rule for disjunction. -/
  | orLPos {ctx : BilateralCtx Atom} {A B C : Proposition Atom} {s : Polarity}
      (h : Proposition.or A B ∈ ctx.assumptions) :
      SC2IntDerivation (ctx.insertPos A) s C → SC2IntDerivation (ctx.insertPos B) s C →
      SC2IntDerivation ctx s C
  /-- Left counterassumption rule for disjunction. -/
  | orLNeg {ctx : BilateralCtx Atom} {A B C : Proposition Atom} {s : Polarity}
      (h : Proposition.or A B ∈ ctx.counterassumptions) :
      SC2IntDerivation ((ctx.insertNeg A).insertNeg B) s C → SC2IntDerivation ctx s C
  /-- Left assumption rule for implication. -/
  | impLPos {ctx : BilateralCtx Atom} {A B C : Proposition Atom} {s : Polarity}
      (h : Proposition.imp A B ∈ ctx.assumptions) :
      SC2IntDerivation ctx .pos A → SC2IntDerivation (ctx.insertPos B) s C →
      SC2IntDerivation ctx s C
  /-- Left counterassumption rule for implication. -/
  | impLNeg {ctx : BilateralCtx Atom} {A B C : Proposition Atom} {s : Polarity}
      (h : Proposition.imp A B ∈ ctx.counterassumptions) :
      SC2IntDerivation ((ctx.insertPos A).insertNeg B) s C → SC2IntDerivation ctx s C

/-- Tag type identifying the `SC2Int` inference system in `Cslib.Logic.InferenceSystem`. -/
inductive SC2IntTag : Type where
  /-- Unique tag for the `SC2Int` sequent calculus. -/
  | mk

/-- `Cslib.Logic.InferenceSystem` instance for `SC2Int` over signed bilateral sequents. -/
instance instInferenceSystemSC2Int {Atom : Type u} [DecidableEq Atom] :
    InferenceSystem SC2IntTag (BilateralSequent Atom) where
  derivation seq := SC2IntDerivation seq.ctx seq.sign seq.formula

/-- Faithful translation from cut-free `SC2Int` derivations into `N2Int` derivations, matching
Section 2 (`paper.md:84`) where `⊢⁺` translates to single-line proofs and `⊢⁻` to double-line
refutations. -/
def sc2Int_to_n2Int {Atom : Type u} [DecidableEq Atom]
    {ctx : BilateralCtx Atom} {s : Polarity} {A : Proposition Atom} :
    SC2IntDerivation ctx s A → N2IntDerivation ctx s A
  | .idPos h => .assPos h
  | .idNeg h => .assNeg h
  | .botLPos h => .efqPos _ (.assPos h)
  | .botRNeg => .botINeg
  | .andR1Pos d₁ d₂ => .andIPos (sc2Int_to_n2Int d₁) (sc2Int_to_n2Int d₂)
  | .andR1aNeg d => .andI1Neg (sc2Int_to_n2Int d)
  | .andR1bNeg d => .andI2Neg (sc2Int_to_n2Int d)
  | .orR1Pos d => .orI1Pos (sc2Int_to_n2Int d)
  | .orR2Pos d => .orI2Pos (sc2Int_to_n2Int d)
  | .orRNeg d₁ d₂ => .orINeg (sc2Int_to_n2Int d₁) (sc2Int_to_n2Int d₂)
  | .impRPos d => .impIPos (sc2Int_to_n2Int d)
  | .impRNeg d₁ d₂ => .impINeg (sc2Int_to_n2Int d₁) (sc2Int_to_n2Int d₂)
  | .andLPos h d =>
    let dA : N2IntDerivation _ .pos _ := .andE1Pos (.assPos h)
    let dB : N2IntDerivation _ .pos _ :=
      N2IntDerivation.weaken (.andE2Pos (.assPos h)) (BilateralCtx.subset_insertPos _ _)
    N2IntDerivation.cutPos dA (N2IntDerivation.cutPos dB (sc2Int_to_n2Int d))
  | .andLNeg h d₁ d₂ => .andENeg (.assNeg h) (sc2Int_to_n2Int d₁) (sc2Int_to_n2Int d₂)
  | .orLPos h d₁ d₂ => .orEPos (.assPos h) (sc2Int_to_n2Int d₁) (sc2Int_to_n2Int d₂)
  | .orLNeg h d =>
    let dA : N2IntDerivation _ .neg _ := .orE1Neg (.assNeg h)
    let dB : N2IntDerivation _ .neg _ :=
      N2IntDerivation.weaken (.orE2Neg (.assNeg h)) (BilateralCtx.subset_insertNeg _ _)
    N2IntDerivation.cutNeg dA (N2IntDerivation.cutNeg dB (sc2Int_to_n2Int d))
  | .impLPos h d₁ d₂ =>
    let dB : N2IntDerivation _ .pos _ := .impEPos (.assPos h) (sc2Int_to_n2Int d₁)
    N2IntDerivation.cutPos dB (sc2Int_to_n2Int d₂)
  | .impLNeg h d =>
    let dA : N2IntDerivation _ .pos _ := .impE1Neg (.assNeg h)
    let dB : N2IntDerivation _ .neg _ :=
      N2IntDerivation.weaken (.impE2Neg (.assNeg h)) (BilateralCtx.subset_insertPos _ _)
    N2IntDerivation.cutPos dA (N2IntDerivation.cutNeg dB (sc2Int_to_n2Int d))

private def sc2Int_emptyNeg_to_ndIPL_aux {Atom : Type u} [DecidableEq Atom]
    {ctx : BilateralCtx Atom} {s : Polarity} {A : Proposition Atom} :
    SC2IntDerivation ctx s A → ctx.counterassumptions = ∅ → s = .pos →
    Derivation (IPL Atom) ctx.assumptions A
  | .idPos h, _, _ => .ass h
  | .idNeg h, hΔ, _ => False.elim (Finset.notMem_empty _ (hΔ ▸ h))
  | .botLPos h, _, _ => .efq _ (.ass h)
  | .botRNeg, _, hs => Polarity.noConfusion hs
  | .andR1Pos d₁ d₂, hΔ, _ =>
    .andI (sc2Int_emptyNeg_to_ndIPL_aux d₁ hΔ rfl) (sc2Int_emptyNeg_to_ndIPL_aux d₂ hΔ rfl)
  | .andR1aNeg _, _, hs => Polarity.noConfusion hs
  | .andR1bNeg _, _, hs => Polarity.noConfusion hs
  | .orR1Pos d, hΔ, _ => .orI₁ (sc2Int_emptyNeg_to_ndIPL_aux d hΔ rfl)
  | .orR2Pos d, hΔ, _ => .orI₂ (sc2Int_emptyNeg_to_ndIPL_aux d hΔ rfl)
  | .orRNeg _ _, _, hs => Polarity.noConfusion hs
  | .impRPos d, hΔ, _ => .impI _ (sc2Int_emptyNeg_to_ndIPL_aux d hΔ rfl)
  | .impRNeg _ _, _, hs => Polarity.noConfusion hs
  | .andLPos (A := X) (B := Y) h d, hΔ, hs =>
    let dAB : Derivation (IPL Atom) ctx.assumptions (.and X Y) := .ass h
    let dA : Derivation (IPL Atom) ctx.assumptions X := .andE₁ dAB
    let dB : Derivation (IPL Atom) (insert X ctx.assumptions) Y :=
      Derivation.weakenCtx (Finset.subset_insert X ctx.assumptions) (.andE₂ dAB)
    let d₁ : Derivation (IPL Atom) (insert Y (insert X ctx.assumptions)) A :=
      sc2Int_emptyNeg_to_ndIPL_aux d hΔ hs
    let d₂ : Derivation (IPL Atom) (insert X ctx.assumptions) A :=
      Derivation.weakenCtx (by simp) (Derivation.cut dB d₁)
    Derivation.weakenCtx (by simp) (Derivation.cut dA d₂)
  | .andLNeg h _ _, hΔ, _ => False.elim (Finset.notMem_empty _ (hΔ ▸ h))
  | .orLPos h d₁ d₂, hΔ, hs =>
    .orE (.ass h) (sc2Int_emptyNeg_to_ndIPL_aux d₁ hΔ hs)
      (sc2Int_emptyNeg_to_ndIPL_aux d₂ hΔ hs)
  | .orLNeg h _, hΔ, _ => False.elim (Finset.notMem_empty _ (hΔ ▸ h))
  | .impLPos h d₁ d₂, hΔ, hs =>
    let dB : Derivation (IPL Atom) _ _ :=
      .impE (.ass h) (sc2Int_emptyNeg_to_ndIPL_aux d₁ hΔ rfl)
    Derivation.weakenCtx (by simp) (Derivation.cut dB (sc2Int_emptyNeg_to_ndIPL_aux d₂ hΔ hs))
  | .impLNeg h _, hΔ, _ => False.elim (Finset.notMem_empty _ (hΔ ▸ h))

/-- Conservativity projection from positive empty-counterassumption `SC2Int` derivations into
`Cslib`'s intuitionistic natural deduction `Derivation (IPL Atom)` (Section 2, `paper.md:36`). -/
def sc2Int_emptyNeg_to_ndIPL {Atom : Type u} [DecidableEq Atom]
    {Γ : Ctx Atom} {A : Proposition Atom} (d : SC2IntDerivation ⟨Γ, ∅⟩ .pos A) :
    Derivation (IPL Atom) Γ A :=
  sc2Int_emptyNeg_to_ndIPL_aux d rfl rfl

/-! ### Constructive BHK Soundness of `N2Int` and `SC2Int` -/

/-- Constructive BHK/dual-BHK realizability of `N2Int`: every derivation of `(Γ; Δ) ⊢^* A`
produces a function transforming any proof of `(Γ; Δ)` into a proof (`+`) or refutation (`-`) of
`A`. -/
def n2Int_bhk_sound {Atom : Type u} [DecidableEq Atom] (I : BilateralInterp.{u, v} Atom)
    {ctx : BilateralCtx Atom} {s : Polarity} {A : Proposition Atom} :
    N2IntDerivation ctx s A → CtxProof I ctx → BHKVal I s A
  | .assPos h, c => c.assump _ h
  | .assNeg h, c => c.counter _ h
  | .efqPos _ d, c => PEmpty.elim (n2Int_bhk_sound I d c)
  | .botINeg, _ => PUnit.unit
  | .andIPos d₁ d₂, c => (n2Int_bhk_sound I d₁ c, n2Int_bhk_sound I d₂ c)
  | .andE1Pos d, c => (n2Int_bhk_sound I d c).1
  | .andE2Pos d, c => (n2Int_bhk_sound I d c).2
  | .andI1Neg d, c => Sum.inl (n2Int_bhk_sound I d c)
  | .andI2Neg d, c => Sum.inr (n2Int_bhk_sound I d c)
  | .andENeg d d₁ d₂, c =>
    match n2Int_bhk_sound I d c with
    | Sum.inl rA => n2Int_bhk_sound I d₁ (c.extendNeg rA)
    | Sum.inr rB => n2Int_bhk_sound I d₂ (c.extendNeg rB)
  | .orI1Pos d, c => Sum.inl (n2Int_bhk_sound I d c)
  | .orI2Pos d, c => Sum.inr (n2Int_bhk_sound I d c)
  | .orEPos d d₁ d₂, c =>
    match n2Int_bhk_sound I d c with
    | Sum.inl pA => n2Int_bhk_sound I d₁ (c.extendPos pA)
    | Sum.inr pB => n2Int_bhk_sound I d₂ (c.extendPos pB)
  | .orINeg d₁ d₂, c => (n2Int_bhk_sound I d₁ c, n2Int_bhk_sound I d₂ c)
  | .orE1Neg d, c => (n2Int_bhk_sound I d c).1
  | .orE2Neg d, c => (n2Int_bhk_sound I d c).2
  | .impIPos d, c => fun pA ↦ n2Int_bhk_sound I d (c.extendPos pA)
  | .impEPos d₁ d₂, c => n2Int_bhk_sound I d₁ c (n2Int_bhk_sound I d₂ c)
  | .impINeg d₁ d₂, c => (n2Int_bhk_sound I d₁ c, n2Int_bhk_sound I d₂ c)
  | .impE1Neg d, c => (n2Int_bhk_sound I d c).1
  | .impE2Neg d, c => (n2Int_bhk_sound I d c).2

/-- Constructive BHK/dual-BHK realizability of `SC2Int`. -/
def sc2Int_bhk_sound {Atom : Type u} [DecidableEq Atom] (I : BilateralInterp.{u, v} Atom)
    {ctx : BilateralCtx Atom} {s : Polarity} {A : Proposition Atom}
    (d : SC2IntDerivation ctx s A) : CtxProof I ctx → BHKVal I s A :=
  n2Int_bhk_sound I (sc2Int_to_n2Int d)

/-! ### Wansing's `2Int` Bilateral Kripke Models -/

/-- Bilateral Kripke model for `2Int` (Wansing, 2016a, p. 442; Section 4.3.2, `paper.md:258`),
with a preorder on information states and independent hereditary valuations `valPos` (support of
truth) and `valNeg` (support of falsity) allowing both truth-value gaps and truth-value gluts. -/
structure KripkeModel2Int (Atom : Type u) : Type (max u (v + 1)) where
  /-- Type of information states (worlds). -/
  World : Type v
  /-- Accessibility preorder `w ≤ w'`. -/
  preorder : Preorder World
  /-- Atomic support of truth `p ∈ valPos w` (`w ⊨⁺ p`). -/
  valPos : World → Set Atom
  /-- Atomic support of falsity `p ∈ valNeg w` (`w ⊨⁻ p`). -/
  valNeg : World → Set Atom
  /-- Hereditary persistence of atomic support of truth. -/
  valPos_mono : ∀ {w w' p}, preorder.le w w' → p ∈ valPos w → p ∈ valPos w'
  /-- Hereditary persistence of atomic support of falsity. -/
  valNeg_mono : ∀ {w w' p}, preorder.le w w' → p ∈ valNeg w → p ∈ valNeg w'

namespace KripkeModel2Int

/-- Support of truth `w ⊨⁺ A` in a bilateral `2Int` Kripke model. -/
@[expose]
def forcesPos {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom) (w : M.World) :
    Proposition Atom → Prop
  | .atom p => p ∈ M.valPos w
  | .falsum => False
  | .and A B => forcesPos M w A ∧ forcesPos M w B
  | .or A B => forcesPos M w A ∨ forcesPos M w B
  | .imp A B => ∀ w', M.preorder.le w w' → forcesPos M w' A → forcesPos M w' B

/-- Support of falsity `w ⊨⁻ A` in a bilateral `2Int` Kripke model (Wansing, 2016a). -/
@[expose]
def forcesNeg {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom) (w : M.World) :
    Proposition Atom → Prop
  | .atom p => p ∈ M.valNeg w
  | .falsum => True
  | .and A B => forcesNeg M w A ∨ forcesNeg M w B
  | .or A B => forcesNeg M w A ∧ forcesNeg M w B
  | .imp A B => forcesPos M w A ∧ forcesNeg M w B

/-- Polarity-indexed forcing `w ⊨^* A`. -/
@[expose]
def forces {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom) (w : M.World) :
    Polarity → Proposition Atom → Prop
  | .pos, A => M.forcesPos w A
  | .neg, A => M.forcesNeg w A

/-- Satisfaction of a bilateral context `(Γ; Δ)` at state `w`: every assumption in `Γ` is
supported as true and every counterassumption in `Δ` is supported as false. -/
def satisfiesCtx {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom) (w : M.World)
    (ctx : BilateralCtx Atom) : Prop :=
  (∀ A ∈ ctx.assumptions, M.forcesPos w A) ∧ (∀ B ∈ ctx.counterassumptions, M.forcesNeg w B)

/-- Hereditary persistence of `forcesPos` along accessibility. -/
theorem forcesPos_mono {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom)
    {w w' : M.World} (h : M.preorder.le w w') :
    ∀ {A : Proposition Atom}, M.forcesPos w A → M.forcesPos w' A
  | .atom _, hp => M.valPos_mono h hp
  | .falsum, hp => False.elim hp
  | .and _ _, ⟨hA, hB⟩ => ⟨M.forcesPos_mono h hA, M.forcesPos_mono h hB⟩
  | .or _ _, Or.inl hA => Or.inl (M.forcesPos_mono h hA)
  | .or _ _, Or.inr hB => Or.inr (M.forcesPos_mono h hB)
  | .imp _ _, hf => fun w'' h' hA ↦ hf w'' (M.preorder.le_trans _ _ _ h h') hA

/-- Hereditary persistence of `forcesNeg` along accessibility. -/
theorem forcesNeg_mono {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom)
    {w w' : M.World} (h : M.preorder.le w w') :
    ∀ {A : Proposition Atom}, M.forcesNeg w A → M.forcesNeg w' A
  | .atom _, hn => M.valNeg_mono h hn
  | .falsum, _ => trivial
  | .and _ _, Or.inl hA => Or.inl (M.forcesNeg_mono h hA)
  | .and _ _, Or.inr hB => Or.inr (M.forcesNeg_mono h hB)
  | .or _ _, ⟨hA, hB⟩ => ⟨M.forcesNeg_mono h hA, M.forcesNeg_mono h hB⟩
  | .imp _ _, ⟨hA, hB⟩ => ⟨M.forcesPos_mono h hA, M.forcesNeg_mono h hB⟩

/-- Hereditary persistence of bilateral context satisfaction. -/
theorem satisfiesCtx_mono {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom)
    {w w' : M.World} {ctx : BilateralCtx Atom}
    (h : M.preorder.le w w') (hc : M.satisfiesCtx w ctx) : M.satisfiesCtx w' ctx :=
  ⟨fun A hA ↦ M.forcesPos_mono h (hc.1 A hA), fun B hB ↦ M.forcesNeg_mono h (hc.2 B hB)⟩

/-- A `2Int` Kripke model is consistent if no state supports both truth and falsity of the same
atom. -/
def IsConsistent {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom) : Prop :=
  ∀ w p, ¬ (p ∈ M.valPos w ∧ p ∈ M.valNeg w)

/-- Characterization of consistency of a `2Int` Kripke model. -/
theorem isConsistent_iff {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom) :
    M.IsConsistent ↔ ∀ w p, ¬ (p ∈ M.valPos w ∧ p ∈ M.valNeg w) :=
  Iff.rfl

/-- Consistency of a `2Int` Kripke model lifts from atoms to all formulas. -/
theorem consistent_forces {Atom : Type u} (M : KripkeModel2Int.{u, v} Atom)
    (hM : M.IsConsistent) :
    ∀ (w : M.World) (A : Proposition Atom), ¬ (M.forcesPos w A ∧ M.forcesNeg w A)
  | w, .atom p => hM w p
  | _, .falsum => fun ⟨h, _⟩ ↦ h
  | w, .and A B => fun ⟨⟨hAp, hBp⟩, hABn⟩ ↦
    hABn.elim (fun hAn ↦ M.consistent_forces hM w A ⟨hAp, hAn⟩)
      (fun hBn ↦ M.consistent_forces hM w B ⟨hBp, hBn⟩)
  | w, .or A B => fun ⟨hABp, ⟨hAn, hBn⟩⟩ ↦
    hABp.elim (fun hAp ↦ M.consistent_forces hM w A ⟨hAp, hAn⟩)
      (fun hBp ↦ M.consistent_forces hM w B ⟨hBp, hBn⟩)
  | w, .imp _ B => fun ⟨hImp, ⟨hAp, hBn⟩⟩ ↦
    M.consistent_forces hM w B ⟨hImp w (M.preorder.le_refl w) hAp, hBn⟩

end KripkeModel2Int

/-- Soundness of `N2Int` with respect to Wansing's `2Int` bilateral Kripke models. -/
theorem n2Int_kripke_sound {Atom : Type u} [DecidableEq Atom]
    {ctx : BilateralCtx Atom} {s : Polarity} {A : Proposition Atom}
    (d : N2IntDerivation ctx s A) (M : KripkeModel2Int.{u, v} Atom)
    {w : M.World} (hc : M.satisfiesCtx w ctx) : M.forces w s A := by
  induction d generalizing w with
  | assPos h => exact hc.1 _ h
  | assNeg h => exact hc.2 _ h
  | efqPos _ _ ih => exact False.elim (ih hc)
  | botINeg => trivial
  | andIPos _ _ ih₁ ih₂ => exact ⟨ih₁ hc, ih₂ hc⟩
  | andE1Pos _ ih => exact (ih hc).1
  | andE2Pos _ ih => exact (ih hc).2
  | andI1Neg _ ih => exact Or.inl (ih hc)
  | andI2Neg _ ih => exact Or.inr (ih hc)
  | andENeg _ _ _ ih ih₁ ih₂ =>
    rcases ih hc with hA | hB
    · refine ih₁ ⟨hc.1, fun X hX ↦ ?_⟩
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hA
      · exact hc.2 X hX'
    · refine ih₂ ⟨hc.1, fun X hX ↦ ?_⟩
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hB
      · exact hc.2 X hX'
  | orI1Pos _ ih => exact Or.inl (ih hc)
  | orI2Pos _ ih => exact Or.inr (ih hc)
  | orEPos _ _ _ ih ih₁ ih₂ =>
    rcases ih hc with hA | hB
    · refine ih₁ ⟨fun X hX ↦ ?_, hc.2⟩
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hA
      · exact hc.1 X hX'
    · refine ih₂ ⟨fun X hX ↦ ?_, hc.2⟩
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hB
      · exact hc.1 X hX'
  | orINeg _ _ ih₁ ih₂ => exact ⟨ih₁ hc, ih₂ hc⟩
  | orE1Neg _ ih => exact (ih hc).1
  | orE2Neg _ ih => exact (ih hc).2
  | impIPos _ ih =>
    intro w' hww' hA
    have hc' := M.satisfiesCtx_mono hww' hc
    refine ih ⟨fun X hX ↦ ?_, hc'.2⟩
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact hA
    · exact hc'.1 X hX'
  | impEPos _ _ ih₁ ih₂ => exact ih₁ hc w (M.preorder.le_refl w) (ih₂ hc)
  | impINeg _ _ ih₁ ih₂ => exact ⟨ih₁ hc, ih₂ hc⟩
  | impE1Neg _ ih => exact (ih hc).1
  | impE2Neg _ ih => exact (ih hc).2

/-- Soundness of `SC2Int` with respect to Wansing's `2Int` bilateral Kripke models. -/
theorem sc2Int_kripke_sound {Atom : Type u} [DecidableEq Atom]
    {ctx : BilateralCtx Atom} {s : Polarity} {A : Proposition Atom}
    (d : SC2IntDerivation ctx s A) (M : KripkeModel2Int.{u, v} Atom)
    {w : M.World} (hc : M.satisfiesCtx w ctx) : M.forces w s A :=
  n2Int_kripke_sound (sc2Int_to_n2Int d) M hc

/-! ### Constructive Properties and Consistency/Paraconsistency of `SC2Int` and `N2Int` -/

section ConstructiveAndConsistency

variable {Atom : Type u} [DecidableEq Atom]

/-- Disjunction property for cut-free `SC2Int` (Section 2, `paper.md:36`): if `(∅; ∅) ⊢⁺ A ∨ B`
is derivable in `SC2Int`, then either `(∅; ∅) ⊢⁺ A` or `(∅; ∅) ⊢⁺ B` is derivable. -/
theorem sc2Int_disjunction_property {A B : Proposition Atom}
    (h : DerivableIn SC2IntTag (BilateralSequent.mk .empty .pos (.or A B))) :
    DerivableIn SC2IntTag (BilateralSequent.mk .empty .pos A) ∨
      DerivableIn SC2IntTag (BilateralSequent.mk .empty .pos B) := by
  rcases h with ⟨d⟩
  cases d with
  | idPos hm => exact False.elim (Finset.notMem_empty _ hm)
  | botLPos hm => exact False.elim (Finset.notMem_empty _ hm)
  | orR1Pos dA => exact Or.inl ⟨dA⟩
  | orR2Pos dB => exact Or.inr ⟨dB⟩
  | andLPos hm _ => exact False.elim (Finset.notMem_empty _ hm)
  | andLNeg hm _ _ => exact False.elim (Finset.notMem_empty _ hm)
  | orLPos hm _ _ => exact False.elim (Finset.notMem_empty _ hm)
  | orLNeg hm _ => exact False.elim (Finset.notMem_empty _ hm)
  | impLPos hm _ _ => exact False.elim (Finset.notMem_empty _ hm)
  | impLNeg hm _ => exact False.elim (Finset.notMem_empty _ hm)

/-- Dual conjunction property for cut-free `SC2Int` (Section 2, `paper.md:36`): if
`(∅; ∅) ⊢⁻ A ∧ B` is derivable in `SC2Int`, then either `(∅; ∅) ⊢⁻ A` or `(∅; ∅) ⊢⁻ B` is
derivable. -/
theorem sc2Int_dual_conjunction_property {A B : Proposition Atom}
    (h : DerivableIn SC2IntTag (BilateralSequent.mk .empty .neg (.and A B))) :
    DerivableIn SC2IntTag (BilateralSequent.mk .empty .neg A) ∨
      DerivableIn SC2IntTag (BilateralSequent.mk .empty .neg B) := by
  rcases h with ⟨d⟩
  cases d with
  | idNeg hm => exact False.elim (Finset.notMem_empty _ hm)
  | andR1aNeg dA => exact Or.inl ⟨dA⟩
  | andR1bNeg dB => exact Or.inr ⟨dB⟩
  | andLPos hm _ => exact False.elim (Finset.notMem_empty _ hm)
  | andLNeg hm _ _ => exact False.elim (Finset.notMem_empty _ hm)
  | orLPos hm _ _ => exact False.elim (Finset.notMem_empty _ hm)
  | orLNeg hm _ => exact False.elim (Finset.notMem_empty _ hm)
  | impLPos hm _ _ => exact False.elim (Finset.notMem_empty _ hm)
  | impLNeg hm _ => exact False.elim (Finset.notMem_empty _ hm)

/-- Empty-context positive conjunction characterization in cut-free `SC2Int`. -/
theorem sc2Int_conjunction_provability_iff (A B : Proposition Atom) :
    DerivableIn SC2IntTag (BilateralSequent.mk .empty .pos (.and A B)) ↔
      DerivableIn SC2IntTag (BilateralSequent.mk .empty .pos A) ∧
      DerivableIn SC2IntTag (BilateralSequent.mk .empty .pos B) := by
  constructor
  · rintro ⟨d⟩
    cases d with
    | idPos hm => exact False.elim (Finset.notMem_empty _ hm)
    | botLPos hm => exact False.elim (Finset.notMem_empty _ hm)
    | andR1Pos dA dB => exact ⟨⟨dA⟩, ⟨dB⟩⟩
    | andLPos hm _ => exact False.elim (Finset.notMem_empty _ hm)
    | andLNeg hm _ _ => exact False.elim (Finset.notMem_empty _ hm)
    | orLPos hm _ _ => exact False.elim (Finset.notMem_empty _ hm)
    | orLNeg hm _ => exact False.elim (Finset.notMem_empty _ hm)
    | impLPos hm _ _ => exact False.elim (Finset.notMem_empty _ hm)
    | impLNeg hm _ => exact False.elim (Finset.notMem_empty _ hm)
  · rintro ⟨⟨dA⟩, ⟨dB⟩⟩
    exact ⟨SC2IntDerivation.andR1Pos dA dB⟩

/-- Empty-context negative conjunction characterization in cut-free `SC2Int`. -/
theorem sc2Int_conjunction_refutability_iff (A B : Proposition Atom) :
    DerivableIn SC2IntTag (BilateralSequent.mk .empty .neg (.and A B)) ↔
      DerivableIn SC2IntTag (BilateralSequent.mk .empty .neg A) ∨
      DerivableIn SC2IntTag (BilateralSequent.mk .empty .neg B) :=
  ⟨sc2Int_dual_conjunction_property, fun h ↦
    h.elim (fun ⟨dA⟩ ↦ ⟨SC2IntDerivation.andR1aNeg dA⟩)
      (fun ⟨dB⟩ ↦ ⟨SC2IntDerivation.andR1bNeg dB⟩)⟩

/-- Empty-context consistency of `N2Int` (Footnote 13, `paper.md:161`): no formula is both
provable and refutable from `(∅; ∅)`. -/
theorem n2Int_empty_consistent (A : Proposition Atom) :
    ¬ (DerivableIn N2IntTag (BilateralSequent.mk .empty .pos A) ∧
       DerivableIn N2IntTag (BilateralSequent.mk .empty .neg A)) := by
  rintro ⟨⟨dP⟩, ⟨dN⟩⟩
  let I : BilateralInterp.{u, 0} Atom := { proof := fun _ ↦ PEmpty, refut := fun _ ↦ PEmpty }
  have hI : I.IsConsistent :=
    (BilateralInterp.isConsistent_iff I).mpr (fun _ ⟨⟨h⟩, _⟩ ↦ PEmpty.elim h)
  exact bhk_consistent_of_atomic hI A
    ⟨⟨n2Int_bhk_sound I dP CtxProof.empty⟩, ⟨n2Int_bhk_sound I dN CtxProof.empty⟩⟩

/-- Empty-context consistency of `SC2Int` (Footnote 13, `paper.md:161`): no formula is both
provable and refutable from `(∅; ∅)`. -/
theorem sc2Int_empty_consistent (A : Proposition Atom) :
    ¬ (DerivableIn SC2IntTag (BilateralSequent.mk .empty .pos A) ∧
       DerivableIn SC2IntTag (BilateralSequent.mk .empty .neg A)) := by
  rintro ⟨⟨dP⟩, ⟨dN⟩⟩
  exact n2Int_empty_consistent A ⟨⟨sc2Int_to_n2Int dP⟩, ⟨sc2Int_to_n2Int dN⟩⟩

/-- Footnote 13 (`paper.md:161`) and Section 4.3.2 (`paper.md:258`): on an inconsistent context
`(Γ; Δ)` where `A ∈ Γ` and `A ∈ Δ`, BOTH `(Γ; Δ) ⊢⁺ A` and `(Γ; Δ) ⊢⁻ A` are derivable in
`SC2Int` (and hence in `N2Int`), refuting unrestricted open-context mutual exclusivity in `2Int`.
-/
theorem sc2Int_inconsistent_ctx_both_derivable {ctx : BilateralCtx Atom} {A : Proposition Atom}
    (hΓ : A ∈ ctx.assumptions) (hΔ : A ∈ ctx.counterassumptions) :
    DerivableIn SC2IntTag (BilateralSequent.mk ctx .pos A) ∧
      DerivableIn SC2IntTag (BilateralSequent.mk ctx .neg A) :=
  ⟨⟨SC2IntDerivation.idPos hΓ⟩, ⟨SC2IntDerivation.idNeg hΔ⟩⟩

/-- The contradictory bilateral context `({p}; {p})` placing a single atom in both assumptions
and counterassumptions (Footnote 13, `paper.md:161`; Section 4.3.2, `paper.md:258`). -/
@[expose]
def contradictoryCtx (p : Atom) : BilateralCtx Atom :=
  ⟨{.atom p}, {.atom p}⟩

/-- Section 4.3.2 (`paper.md:258`): `2Int` is paraconsistent (non-trivial under inconsistent open
contexts): from the contradictory context `({p}; {p})`, both `⊢⁺ p` and `⊢⁻ p` hold, yet for any
distinct atom `q ≠ p`, neither `({p}; {p}) ⊢⁺ q` nor `({p}; {p}) ⊢⁻ q` is derivable in `N2Int`
(or `SC2Int`). -/
theorem n2Int_inconsistent_ctx_nontrivial {p q : Atom} (hpq : p ≠ q) :
    DerivableIn N2IntTag (BilateralSequent.mk (contradictoryCtx p) .pos (.atom p)) ∧
    DerivableIn N2IntTag (BilateralSequent.mk (contradictoryCtx p) .neg (.atom p)) ∧
    ¬ DerivableIn N2IntTag (BilateralSequent.mk (contradictoryCtx p) .pos (.atom q)) ∧
    ¬ DerivableIn N2IntTag (BilateralSequent.mk (contradictoryCtx p) .neg (.atom q)) := by
  let M : KripkeModel2Int.{u, 0} Atom :=
    { World := Unit
      preorder := inferInstance
      valPos := fun _ ↦ {p}
      valNeg := fun _ ↦ {p}
      valPos_mono := fun _ h ↦ h
      valNeg_mono := fun _ h ↦ h }
  have hc : M.satisfiesCtx () (contradictoryCtx p) := by
    refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_⟩
    · rcases Finset.mem_singleton.mp hA with rfl
      change p = p
      rfl
    · rcases Finset.mem_singleton.mp hB with rfl
      change p = p
      rfl
  refine ⟨⟨N2IntDerivation.assPos (Finset.mem_singleton_self _)⟩,
    ⟨N2IntDerivation.assNeg (Finset.mem_singleton_self _)⟩, ?_, ?_⟩
  · rintro ⟨d⟩
    have hq : q = p := n2Int_kripke_sound d M hc
    exact hpq hq.symm
  · rintro ⟨d⟩
    have hq : q = p := n2Int_kripke_sound d M hc
    exact hpq hq.symm

/-- Non-triviality of `SC2Int` under the contradictory context `({p}; {p})` for distinct atoms
`p ≠ q` (Footnote 13 & Section 4.3.2, `paper.md:161,258`). -/
theorem sc2Int_inconsistent_ctx_nontrivial {p q : Atom} (hpq : p ≠ q) :
    DerivableIn SC2IntTag (BilateralSequent.mk (contradictoryCtx p) .pos (.atom p)) ∧
    DerivableIn SC2IntTag (BilateralSequent.mk (contradictoryCtx p) .neg (.atom p)) ∧
    ¬ DerivableIn SC2IntTag (BilateralSequent.mk (contradictoryCtx p) .pos (.atom q)) ∧
    ¬ DerivableIn SC2IntTag (BilateralSequent.mk (contradictoryCtx p) .neg (.atom q)) := by
  have h := n2Int_inconsistent_ctx_nontrivial hpq
  refine ⟨⟨SC2IntDerivation.idPos (Finset.mem_singleton_self _)⟩,
    ⟨SC2IntDerivation.idNeg (Finset.mem_singleton_self _)⟩, ?_, ?_⟩
  · rintro ⟨d⟩; exact h.2.2.1 ⟨sc2Int_to_n2Int d⟩
  · rintro ⟨d⟩; exact h.2.2.2 ⟨sc2Int_to_n2Int d⟩

end ConstructiveAndConsistency

end Papers.arxiv_2510_14619
