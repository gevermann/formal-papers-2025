module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, Jonas Hofer, Christian
   Sattler, "A Note About Models of Synthetic Algebraic Geometry", arXiv:2512.06025,
   https://arxiv.org/abs/2512.06025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06025.TermModels
public import PaperLib.AlgebraicTopology.CubeCategory.CobarModality
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Section 3: Finitely Presented Distributive Lattices in Cubical Sets and Cobar Presheaves

This module formalizes Section 3 (*Another example*, `note.tex`, lines 321–327) of
Coquand–Höfer–Sattler, *A Note About Models of Synthetic Algebraic Geometry* (`arXiv:2512.06025`),
under standard Lean axioms.

We define the algebraic first-order equational theory `fpDistribLatticeEqTheory n m p q` of a
finitely presented bounded distributive lattice `FD(X_1, ..., X_n) / (p_1 = q_1, ..., p_m = q_m)`,
prove that every closed term reduces to a canonical disjunctive normal form over subsets of
generators, construct explicit `NormalFormData` (`dlNormalFormData`), and apply Lemma 2.2
(`lemma_2_2_initial_hset_model`) together with the cobar modality (`CubeSet.cobar`) over the site
of finitely presented bounded distributive lattices (`FpDistribLatticeSite`).

## Main declarations

* `DLFunc`, `fpDLLang`, `fpDistribLatticeEqTheory`, `FpDistribLatticeQuot`:
  first-order equational theory and set-theoretic quotient `FD(X_1, ..., X_n) / (p_j = q_j)` of a
  finitely presented bounded distributive lattice, equipped with `DistribLattice` and
  `BoundedOrder` instances.
* `dlNormalFormData`, `distribLattice_initial_hset_quotient`:
  disjunctive-normal-form `NormalFormData` and initiality of `Δ(FD(X_1, ..., X_n) / (p_j = q_j))`
  among cubical homotopy-set models via Lemma 2.2.
* `FpDistribLatticeSite`, `dlCobarModality`, `dlPresentedPresheaf`,
  `distribLattice_cobar_modal_strictify`:
  presentation site of finitely presented bounded distributive lattices, cobar-modal constant
  presheaves of presented distributive lattices, and strictification of homotopy-coherent morphisms
  into modal Kan h-set presheaves.

## Source correspondence

* `note.tex`, Section 3 (`lines 321–327`, `arXiv:2512.06025`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06025

open CategoryTheory Opposite

/-! ### 1. Equational Theory of Finitely Presented Bounded Distributive Lattices -/

/-- Function symbols of the bounded distributive lattice language on `n` generators `Fin n`. -/
inductive DLFunc (n : ℕ) : ℕ → Type where
  /-- Bottom element `⊥`. -/
  | bot : DLFunc n 0
  /-- Top element `⊤`. -/
  | top : DLFunc n 0
  /-- Generator `X_i` (`i : Fin n`). -/
  | gen : Fin n → DLFunc n 0
  /-- Binary meet `⊓`. -/
  | inf : DLFunc n 2
  /-- Binary join `⊔`. -/
  | sup : DLFunc n 2

/-- First-order algebraic language of bounded distributive lattices on `n` generators. -/
abbrev fpDLLang (n : ℕ) : FirstOrder.Language.{0, 0} where
  Functions := DLFunc n
  Relations _ := Empty

namespace DLTerm

/-- Closed or open bottom term `⊥`. -/
@[expose] def bot {n : ℕ} {α : Type} : (fpDLLang n).Term α :=
  .func DLFunc.bot Fin.elim0

/-- Closed or open top term `⊤`. -/
@[expose] def top {n : ℕ} {α : Type} : (fpDLLang n).Term α :=
  .func DLFunc.top Fin.elim0

/-- Generator term `X_i`. -/
@[expose] def gen {n : ℕ} {α : Type} (i : Fin n) : (fpDLLang n).Term α :=
  .func (DLFunc.gen i) Fin.elim0

/-- Binary meet term `s ⊓ t`. -/
@[expose] def inf {n : ℕ} {α : Type} (s t : (fpDLLang n).Term α) : (fpDLLang n).Term α :=
  .func DLFunc.inf fun k ↦ if k.val = 0 then s else t

/-- Binary join term `s ⊔ t`. -/
@[expose] def sup {n : ℕ} {α : Type} (s t : (fpDLLang n).Term α) : (fpDLLang n).Term α :=
  .func DLFunc.sup fun k ↦ if k.val = 0 then s else t

end DLTerm

/-- Equational axioms of bounded distributive lattices in `fpDLLang n`. -/
@[expose] def baseDLAxioms (n : ℕ) : Set (FinEquation (fpDLLang n)) :=
  let x0 : (fpDLLang n).Term (Fin 3) := .var 0
  let x1 : (fpDLLang n).Term (Fin 3) := .var 1
  let x2 : (fpDLLang n).Term (Fin 3) := .var 2
  let y0 : (fpDLLang n).Term (Fin 2) := .var 0
  let y1 : (fpDLLang n).Term (Fin 2) := .var 1
  let z0 : (fpDLLang n).Term (Fin 1) := .var 0
  { ⟨3, (DLTerm.sup (DLTerm.sup x0 x1) x2, DLTerm.sup x0 (DLTerm.sup x1 x2))⟩,
    ⟨2, (DLTerm.sup y0 y1, DLTerm.sup y1 y0)⟩,
    ⟨1, (DLTerm.sup z0 z0, z0)⟩,
    ⟨1, (DLTerm.sup DLTerm.bot z0, z0)⟩,
    ⟨3, (DLTerm.inf (DLTerm.inf x0 x1) x2, DLTerm.inf x0 (DLTerm.inf x1 x2))⟩,
    ⟨2, (DLTerm.inf y0 y1, DLTerm.inf y1 y0)⟩,
    ⟨1, (DLTerm.inf z0 z0, z0)⟩,
    ⟨1, (DLTerm.inf DLTerm.top z0, z0)⟩,
    ⟨2, (DLTerm.inf y0 (DLTerm.sup y0 y1), y0)⟩,
    ⟨2, (DLTerm.sup y0 (DLTerm.inf y0 y1), y0)⟩,
    ⟨3, (DLTerm.inf x0 (DLTerm.sup x1 x2),
         DLTerm.sup (DLTerm.inf x0 x1) (DLTerm.inf x0 x2))⟩ }

/-- Algebraic equational theory of the finitely presented bounded distributive lattice on `n`
generators subject to `m` defining equations `p j = q j`. -/
abbrev fpDistribLatticeEqTheory (n m : ℕ)
    (p q : Fin m → ClosedTerm (fpDLLang n)) : AlgEqTheory.{0} where
  L := fpDLLang n
  isEmpty_relations _ := Empty.instIsEmpty
  axioms := baseDLAxioms n ∪ Set.range fun j : Fin m ↦
    (⟨0, ((p j).relabel Empty.elim, (q j).relabel Empty.elim)⟩ : FinEquation (fpDLLang n))

/-- Set-theoretic presented bounded distributive lattice `FD(X_1, ..., X_n) / (p_j = q_j)`. -/
abbrev FpDistribLatticeQuot (n m : ℕ) (p q : Fin m → ClosedTerm (fpDLLang n)) : Type :=
  SetInitialModel (fpDistribLatticeEqTheory n m p q)

private lemma dl_subst_func0 {n : ℕ} {α β : Type} (f : DLFunc n 0)
    (ts : Fin 0 → (fpDLLang n).Term α) (σ : α → (fpDLLang n).Term β) :
    (FirstOrder.Language.Term.func (L := fpDLLang n) f ts).subst σ =
      FirstOrder.Language.Term.func (L := fpDLLang n) f Fin.elim0 :=
  congrArg (FirstOrder.Language.Term.func (L := fpDLLang n) f) (Subsingleton.elim _ _)

private lemma dl_subst_bot_eq {n : ℕ} {α β : Type} (σ : α → (fpDLLang n).Term β) :
    (DLTerm.bot : (fpDLLang n).Term α).subst σ = DLTerm.bot :=
  dl_subst_func0 .bot _ _

private lemma dl_subst_top_eq {n : ℕ} {α β : Type} (σ : α → (fpDLLang n).Term β) :
    (DLTerm.top : (fpDLLang n).Term α).subst σ = DLTerm.top :=
  dl_subst_func0 .top _ _

private lemma dl_subst_inf_eq {n : ℕ} {α β : Type}
    (s t : (fpDLLang n).Term α) (σ : α → (fpDLLang n).Term β) :
    (DLTerm.inf s t).subst σ = DLTerm.inf (s.subst σ) (t.subst σ) := by
  dsimp only [DLTerm.inf, FirstOrder.Language.Term.subst]
  congr 1; funext k; split_ifs <;> rfl

private lemma dl_subst_sup_eq {n : ℕ} {α β : Type}
    (s t : (fpDLLang n).Term α) (σ : α → (fpDLLang n).Term β) :
    (DLTerm.sup s t).subst σ = DLTerm.sup (s.subst σ) (t.subst σ) := by
  dsimp only [DLTerm.sup, FirstOrder.Language.Term.subst]
  congr 1; funext k; split_ifs <;> rfl

private lemma dl_axiom_eq {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    {k : ℕ} {lhs rhs : (fpDLLang n).Term (Fin k)}
    (hmem : (⟨k, (lhs, rhs)⟩ : FinEquation (fpDLLang n)) ∈ baseDLAxioms n)
    (σ : Fin k → ClosedTerm (fpDLLang n)) :
    mkSetModel (fpDistribLatticeEqTheory n m p q) (lhs.subst σ) =
      mkSetModel (fpDistribLatticeEqTheory n m p q) (rhs.subst σ) := by
  rw [mkSetModel_eq_iff]
  exact ⟨EqDer.of_axiom (T := fpDistribLatticeEqTheory n m p q)
    (lhs, rhs) (Set.mem_union_left _ hmem) σ⟩

private def dlPair {α : Type} (a b : α) : Fin 2 → α :=
  fun k ↦ if k.val = 0 then a else b

private def dlTriple {α : Type} (a b c : α) : Fin 3 → α :=
  fun k ↦ if k.val = 0 then a else if k.val = 1 then b else c

lemma dlSup_congr_right {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (s t₁ t₂ : ClosedTerm (fpDLLang n))
    (ht : DerEquiv (fpDistribLatticeEqTheory n m p q) t₁ t₂) :
    mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.sup s t₁) =
      mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.sup s t₂) := by
  rw [mkSetModel_eq_iff]
  refine ⟨EqDer.func (T := fpDistribLatticeEqTheory n m p q) DLFunc.sup _ _ fun k ↦ ?_⟩
  split_ifs
  · exact EqDer.refl (T := fpDistribLatticeEqTheory n m p q) s
  · exact Classical.choice ht

lemma dlSup_congr_left {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (s₁ s₂ : ClosedTerm (fpDLLang n))
    (hs : DerEquiv (fpDistribLatticeEqTheory n m p q) s₁ s₂) :
    setInitialModelLift (T := fpDistribLatticeEqTheory n m p q)
        (fun t ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.sup s₁ t))
        (dlSup_congr_right (p := p) (q := q) s₁) =
      setInitialModelLift (T := fpDistribLatticeEqTheory n m p q)
        (fun t ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.sup s₂ t))
        (dlSup_congr_right (p := p) (q := q) s₂) := by
  ext b
  obtain ⟨t, rfl⟩ := mkSetModel_surjective (fpDistribLatticeEqTheory n m p q) b
  simp only [setInitialModelLift_mk, mkSetModel_eq_iff]
  refine ⟨EqDer.func (T := fpDistribLatticeEqTheory n m p q) DLFunc.sup _ _ fun k ↦ ?_⟩
  split_ifs
  · exact Classical.choice hs
  · exact EqDer.refl (T := fpDistribLatticeEqTheory n m p q) t

lemma dlInf_congr_right {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (s t₁ t₂ : ClosedTerm (fpDLLang n))
    (ht : DerEquiv (fpDistribLatticeEqTheory n m p q) t₁ t₂) :
    mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.inf s t₁) =
      mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.inf s t₂) := by
  rw [mkSetModel_eq_iff]
  refine ⟨EqDer.func (T := fpDistribLatticeEqTheory n m p q) DLFunc.inf _ _ fun k ↦ ?_⟩
  split_ifs
  · exact EqDer.refl (T := fpDistribLatticeEqTheory n m p q) s
  · exact Classical.choice ht

lemma dlInf_congr_left {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (s₁ s₂ : ClosedTerm (fpDLLang n))
    (hs : DerEquiv (fpDistribLatticeEqTheory n m p q) s₁ s₂) :
    setInitialModelLift (T := fpDistribLatticeEqTheory n m p q)
        (fun t ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.inf s₁ t))
        (dlInf_congr_right (p := p) (q := q) s₁) =
      setInitialModelLift (T := fpDistribLatticeEqTheory n m p q)
        (fun t ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.inf s₂ t))
        (dlInf_congr_right (p := p) (q := q) s₂) := by
  ext b
  obtain ⟨t, rfl⟩ := mkSetModel_surjective (fpDistribLatticeEqTheory n m p q) b
  simp only [setInitialModelLift_mk, mkSetModel_eq_iff]
  refine ⟨EqDer.func (T := fpDistribLatticeEqTheory n m p q) DLFunc.inf _ _ fun k ↦ ?_⟩
  split_ifs
  · exact Classical.choice hs
  · exact EqDer.refl (T := fpDistribLatticeEqTheory n m p q) t

/-- Join operation on `FpDistribLatticeQuot n m p q`. -/
def dlQuotSup {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)} :
    FpDistribLatticeQuot n m p q → FpDistribLatticeQuot n m p q →
      FpDistribLatticeQuot n m p q :=
  setInitialModelLift (T := fpDistribLatticeEqTheory n m p q)
    (fun s ↦ setInitialModelLift (T := fpDistribLatticeEqTheory n m p q)
      (fun t ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.sup s t))
      (dlSup_congr_right (p := p) (q := q) s))
    (dlSup_congr_left (p := p) (q := q))

/-- Meet operation on `FpDistribLatticeQuot n m p q`. -/
def dlQuotInf {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)} :
    FpDistribLatticeQuot n m p q → FpDistribLatticeQuot n m p q →
      FpDistribLatticeQuot n m p q :=
  setInitialModelLift (T := fpDistribLatticeEqTheory n m p q)
    (fun s ↦ setInitialModelLift (T := fpDistribLatticeEqTheory n m p q)
      (fun t ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.inf s t))
      (dlInf_congr_right (p := p) (q := q) s))
    (dlInf_congr_left (p := p) (q := q))

private lemma dlQuotSup_mk {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (s t : ClosedTerm (fpDLLang n)) :
    dlQuotSup (p := p) (q := q) (mkSetModel _ s) (mkSetModel _ t) =
      mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.sup s t) := by
  simp only [dlQuotSup, setInitialModelLift_mk]

private lemma dlQuotInf_mk {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (s t : ClosedTerm (fpDLLang n)) :
    dlQuotInf (p := p) (q := q) (mkSetModel _ s) (mkSetModel _ t) =
      mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.inf s t) := by
  simp only [dlQuotInf, setInitialModelLift_mk]

lemma dlQuotSup_assoc {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (a b c : FpDistribLatticeQuot n m p q) :
    dlQuotSup (dlQuotSup a b) c = dlQuotSup a (dlQuotSup b c) := by
  obtain ⟨s, rfl⟩ := mkSetModel_surjective _ a
  obtain ⟨t, rfl⟩ := mkSetModel_surjective _ b
  obtain ⟨u, rfl⟩ := mkSetModel_surjective _ c
  rw [dlQuotSup_mk, dlQuotSup_mk, dlQuotSup_mk, dlQuotSup_mk]
  have h := dl_axiom_eq (p := p) (q := q) (Or.inl rfl) (dlTriple s t u)
  rw [dl_subst_sup_eq, dl_subst_sup_eq, dl_subst_sup_eq, dl_subst_sup_eq] at h
  exact h

lemma dlQuotSup_comm {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (a b : FpDistribLatticeQuot n m p q) :
    dlQuotSup a b = dlQuotSup b a := by
  obtain ⟨s, rfl⟩ := mkSetModel_surjective _ a
  obtain ⟨t, rfl⟩ := mkSetModel_surjective _ b
  rw [dlQuotSup_mk, dlQuotSup_mk]
  have h := dl_axiom_eq (p := p) (q := q) (Or.inr (Or.inl rfl)) (dlPair s t)
  rw [dl_subst_sup_eq, dl_subst_sup_eq] at h
  exact h

lemma dlQuotInf_assoc {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (a b c : FpDistribLatticeQuot n m p q) :
    dlQuotInf (dlQuotInf a b) c = dlQuotInf a (dlQuotInf b c) := by
  obtain ⟨s, rfl⟩ := mkSetModel_surjective _ a
  obtain ⟨t, rfl⟩ := mkSetModel_surjective _ b
  obtain ⟨u, rfl⟩ := mkSetModel_surjective _ c
  rw [dlQuotInf_mk, dlQuotInf_mk, dlQuotInf_mk, dlQuotInf_mk]
  have h := dl_axiom_eq (p := p) (q := q)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (dlTriple s t u)
  rw [dl_subst_inf_eq, dl_subst_inf_eq, dl_subst_inf_eq, dl_subst_inf_eq] at h
  exact h

lemma dlQuotInf_comm {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (a b : FpDistribLatticeQuot n m p q) :
    dlQuotInf a b = dlQuotInf b a := by
  obtain ⟨s, rfl⟩ := mkSetModel_surjective _ a
  obtain ⟨t, rfl⟩ := mkSetModel_surjective _ b
  rw [dlQuotInf_mk, dlQuotInf_mk]
  have h := dl_axiom_eq (p := p) (q := q)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (dlPair s t)
  rw [dl_subst_inf_eq, dl_subst_inf_eq] at h
  exact h

lemma dlQuotInf_sup {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (a b : FpDistribLatticeQuot n m p q) :
    dlQuotInf a (dlQuotSup a b) = a := by
  obtain ⟨s, rfl⟩ := mkSetModel_surjective _ a
  obtain ⟨t, rfl⟩ := mkSetModel_surjective _ b
  rw [dlQuotSup_mk, dlQuotInf_mk]
  have h := dl_axiom_eq (p := p) (q := q)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    (dlPair s t)
  rw [dl_subst_inf_eq, dl_subst_sup_eq] at h
  exact h

lemma dlQuotSup_inf {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (a b : FpDistribLatticeQuot n m p q) :
    dlQuotSup a (dlQuotInf a b) = a := by
  obtain ⟨s, rfl⟩ := mkSetModel_surjective _ a
  obtain ⟨t, rfl⟩ := mkSetModel_surjective _ b
  rw [dlQuotInf_mk, dlQuotSup_mk]
  have h := dl_axiom_eq (p := p) (q := q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) (dlPair s t)
  rw [dl_subst_sup_eq, dl_subst_inf_eq] at h
  exact h

lemma dlQuot_distrib {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (a b c : FpDistribLatticeQuot n m p q) :
    dlQuotInf a (dlQuotSup b c) = dlQuotSup (dlQuotInf a b) (dlQuotInf a c) := by
  obtain ⟨s, rfl⟩ := mkSetModel_surjective _ a
  obtain ⟨t, rfl⟩ := mkSetModel_surjective _ b
  obtain ⟨u, rfl⟩ := mkSetModel_surjective _ c
  rw [dlQuotSup_mk, dlQuotInf_mk, dlQuotInf_mk, dlQuotInf_mk, dlQuotSup_mk]
  have h := dl_axiom_eq (p := p) (q := q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))) (dlTriple s t u)
  rw [dl_subst_inf_eq, dl_subst_sup_eq, dl_subst_sup_eq, dl_subst_inf_eq, dl_subst_inf_eq] at h
  exact h

/-- Bounded distributive lattice structure on `FpDistribLatticeQuot n m p q`. -/
instance instDistribLatticeFpDistribLatticeQuot (n m : ℕ)
    (p q : Fin m → ClosedTerm (fpDLLang n)) :
    DistribLattice (FpDistribLatticeQuot n m p q) :=
  let _ : Max (FpDistribLatticeQuot n m p q) := ⟨dlQuotSup⟩
  let _ : Min (FpDistribLatticeQuot n m p q) := ⟨dlQuotInf⟩
  let lat : Lattice (FpDistribLatticeQuot n m p q) :=
    Lattice.mk' dlQuotSup_comm dlQuotSup_assoc dlQuotInf_comm dlQuotInf_assoc
      dlQuotSup_inf dlQuotInf_sup
  @DistribLattice.ofInfSupLe (FpDistribLatticeQuot n m p q) lat fun a b c ↦ by
    change @LE.le _ lat.toLE (dlQuotInf a (dlQuotSup b c))
      (dlQuotSup (dlQuotInf a b) (dlQuotInf a c))
    rw [dlQuot_distrib]

private lemma mkSetModel_inf {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (s t : ClosedTerm (fpDLLang n)) :
    mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.inf s t) =
      (mkSetModel (fpDistribLatticeEqTheory n m p q) s : FpDistribLatticeQuot n m p q) ⊓
        mkSetModel (fpDistribLatticeEqTheory n m p q) t := by
  exact (dlQuotInf_mk s t).symm

private lemma mkSetModel_sup {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)}
    (s t : ClosedTerm (fpDLLang n)) :
    mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.sup s t) =
      (mkSetModel (fpDistribLatticeEqTheory n m p q) s : FpDistribLatticeQuot n m p q) ⊔
        mkSetModel (fpDistribLatticeEqTheory n m p q) t := by
  exact (dlQuotSup_mk s t).symm

/-- Bounded order (`⊥`, `⊤`) on `FpDistribLatticeQuot n m p q`. -/
instance instBoundedOrderFpDistribLatticeQuot (n m : ℕ)
    (p q : Fin m → ClosedTerm (fpDLLang n)) :
    BoundedOrder (FpDistribLatticeQuot n m p q) where
  bot := mkSetModel (fpDistribLatticeEqTheory n m p q) DLTerm.bot
  bot_le a := by
    obtain ⟨s, rfl⟩ := mkSetModel_surjective _ a
    have h := dl_axiom_eq (p := p) (q := q) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun _ ↦ s)
    rw [dl_subst_sup_eq, dl_subst_bot_eq] at h
    have hvar : (FirstOrder.Language.Term.var (L := fpDLLang n) (0 : Fin 1)).subst (fun _ ↦ s) =
        s := rfl
    rw [hvar, mkSetModel_sup] at h
    exact sup_eq_right.mp h
  top := mkSetModel (fpDistribLatticeEqTheory n m p q) DLTerm.top
  le_top a := by
    obtain ⟨s, rfl⟩ := mkSetModel_surjective _ a
    have h := dl_axiom_eq (p := p) (q := q)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (fun _ ↦ s)
    rw [dl_subst_inf_eq, dl_subst_top_eq] at h
    have hvar : (FirstOrder.Language.Term.var (L := fpDLLang n) (0 : Fin 1)).subst (fun _ ↦ s) =
        s := rfl
    rw [hvar, mkSetModel_inf] at h
    exact inf_eq_right.mp h

private lemma mkSetModel_bot {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)} :
    mkSetModel (fpDistribLatticeEqTheory n m p q) DLTerm.bot =
      (⊥ : FpDistribLatticeQuot n m p q) := by rfl

private lemma mkSetModel_top {n m : ℕ} {p q : Fin m → ClosedTerm (fpDLLang n)} :
    mkSetModel (fpDistribLatticeEqTheory n m p q) DLTerm.top =
      (⊤ : FpDistribLatticeQuot n m p q) := by rfl

/-! ### 2. Canonical Disjunctive Normal Form Data and Lemma 2.2 Quotient Theorem -/

/-- Prefix conjunction term over the first `k` generators selected by `S : Fin n → Bool`. -/
@[expose] def conjAux {n : ℕ} (S : Fin n → Bool) : ∀ k : ℕ, k ≤ n → ClosedTerm (fpDLLang n)
  | 0, _ => DLTerm.top
  | k + 1, hk =>
    let prev := conjAux S k (Nat.le_of_succ_le hk)
    if S ⟨k, hk⟩ then DLTerm.inf prev (DLTerm.gen ⟨k, hk⟩) else prev

/-- Closed term representing the conjunction of generators selected by `S : Fin n → Bool`. -/
@[expose] def conjClosedTerm {n : ℕ} (S : Fin n → Bool) : ClosedTerm (fpDLLang n) :=
  conjAux S n (le_refl n)

private lemma conjClosedTerm_eval_eq_finsetInf {n m : ℕ}
    (p q : Fin m → ClosedTerm (fpDLLang n)) (S : Fin n → Bool) :
    (mkSetModel (fpDistribLatticeEqTheory n m p q) (conjClosedTerm S) :
      FpDistribLatticeQuot n m p q) =
      (Finset.univ.filter fun i : Fin n ↦ S i).inf
        (fun i ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.gen i)) := by
  have haux : ∀ (k : ℕ) (hk : k ≤ n),
      (mkSetModel (fpDistribLatticeEqTheory n m p q) (conjAux S k hk) :
        FpDistribLatticeQuot n m p q) =
      (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ S i = true).inf
        (fun i ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (DLTerm.gen i)) := by
    intro k hk
    induction k with
    | zero =>
      have hemp : (Finset.univ.filter fun i : Fin n ↦ i.val < 0 ∧ S i = true) = ∅ := by
        ext i; simp
      rw [hemp, Finset.inf_empty]
      exact mkSetModel_top
    | succ k ih =>
      dsimp only [conjAux]
      have hsplit : (Finset.univ.filter fun i : Fin n ↦ i.val < k + 1 ∧ S i = true) =
          if S ⟨k, hk⟩ then
            insert (⟨k, hk⟩ : Fin n)
              (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ S i = true)
          else (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ S i = true) := by
        split_ifs with hSk
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hSi⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inr ⟨hlt', hSi⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨hlt', hSi⟩)
            · exact ⟨Nat.lt_succ_self k, hSk⟩
            · exact ⟨Nat.lt_succ_of_lt hlt', hSi⟩
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hlt, hSi⟩ ↦ ⟨?_, hSi⟩, fun ⟨hlt, hSi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hSi⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact hlt'
          · exfalso; exact hSk ((Fin.ext heq : i = ⟨k, hk⟩) ▸ hSi)
      rw [hsplit]
      split_ifs with hSk
      · rw [Finset.inf_insert, mkSetModel_inf, ih (Nat.le_of_succ_le hk), inf_comm]
      · exact ih (Nat.le_of_succ_le hk)
  have hfull : (Finset.univ.filter fun i : Fin n ↦ i.val < n ∧ S i = true) =
      (Finset.univ.filter fun i : Fin n ↦ S i) := by
    ext i; simp
  simpa [conjClosedTerm, hfull] using haux n (le_refl n)

/-- Auxiliary finite fold building the disjunction of conjunctions in `F`. -/
@[expose] noncomputable def dnfLoop {n : ℕ} (F : Finset (Fin n → Bool))
    (e : (Fin n → Bool) ≃ Fin (Fintype.card (Fin n → Bool))) :
    ℕ → ClosedTerm (fpDLLang n)
  | 0 => DLTerm.bot
  | k + 1 =>
    if h : k < Fintype.card (Fin n → Bool) then
      let S := e.symm ⟨k, h⟩
      if S ∈ F then DLTerm.sup (dnfLoop F e k) (conjClosedTerm S) else dnfLoop F e k
    else dnfLoop F e k

/-- Closed term representing the disjunction of conjunctions in `F : Finset (Fin n → Bool)`. -/
@[expose] noncomputable def dnfClosedTerm {n : ℕ} (F : Finset (Fin n → Bool)) :
    ClosedTerm (fpDLLang n) :=
  dnfLoop F (Fintype.equivFin (Fin n → Bool)) (Fintype.card (Fin n → Bool))

private lemma dnfClosedTerm_eval_eq_finsetSup {n m : ℕ}
    (p q : Fin m → ClosedTerm (fpDLLang n)) (F : Finset (Fin n → Bool)) :
    (mkSetModel (fpDistribLatticeEqTheory n m p q) (dnfClosedTerm F) :
      FpDistribLatticeQuot n m p q) =
      F.sup (fun S ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (conjClosedTerm S)) := by
  let e := Fintype.equivFin (Fin n → Bool)
  have haux : ∀ (k : ℕ), k ≤ Fintype.card (Fin n → Bool) →
      (mkSetModel (fpDistribLatticeEqTheory n m p q) (dnfLoop F e k) :
        FpDistribLatticeQuot n m p q) =
      (F.filter fun S ↦ (e S).val < k).sup
        (fun S ↦ mkSetModel (fpDistribLatticeEqTheory n m p q) (conjClosedTerm S)) := by
    intro k hk
    induction k with
    | zero =>
      have hemp : (F.filter fun S ↦ (e S).val < 0) = ∅ := by ext S; simp
      rw [hemp, Finset.sup_empty]
      exact mkSetModel_bot
    | succ k ih =>
      have hklt : k < Fintype.card (Fin n → Bool) := Nat.lt_of_succ_le hk
      dsimp only [dnfLoop]
      simp only [hklt, ↓reduceDIte]
      let S₀ := e.symm ⟨k, hklt⟩
      have hsplit : (F.filter fun S ↦ (e S).val < k + 1) =
          if S₀ ∈ F then insert S₀ (F.filter fun S ↦ (e S).val < k)
          else (F.filter fun S ↦ (e S).val < k) := by
        split_ifs with hS₀
        · ext S
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hSF, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inr ⟨hSF, hlt'⟩
            · left
              apply e.injective
              rw [e.apply_symm_apply]
              exact Fin.ext heq
          · rintro (rfl | ⟨hSF, hlt'⟩)
            · refine ⟨hS₀, ?_⟩
              simp [S₀]
            · exact ⟨hSF, Nat.lt_succ_of_lt hlt'⟩
        · ext S
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨hSF, hlt⟩ ↦ ⟨hSF, ?_⟩,
            fun ⟨hSF, hlt⟩ ↦ ⟨hSF, Nat.lt_succ_of_lt hlt⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact hlt'
          · exfalso
            have hS : S = S₀ := e.injective (by rw [e.apply_symm_apply]; exact Fin.ext heq)
            exact hS₀ (hS ▸ hSF)
      rw [hsplit]
      split_ifs with hS₀
      · rw [Finset.sup_insert, mkSetModel_sup, ih (Nat.le_of_succ_le hk), sup_comm]
      · exact ih (Nat.le_of_succ_le hk)
  have hfull : (F.filter fun S ↦ (e S).val < Fintype.card (Fin n → Bool)) = F :=
    Finset.filter_true_of_mem fun S _ ↦ (e S).isLt
  dsimp only [dnfClosedTerm]
  conv_rhs => rw [← hfull]
  exact haux (Fintype.card (Fin n → Bool)) (le_refl _)

private lemma exists_dnf_for_closedTerm {n m : ℕ}
    (p q : Fin m → ClosedTerm (fpDLLang n)) (t : ClosedTerm (fpDLLang n)) :
    ∃ F : Finset (Fin n → Bool),
      mkSetModel (fpDistribLatticeEqTheory n m p q) t =
        mkSetModel (fpDistribLatticeEqTheory n m p q) (dnfClosedTerm F) := by
  let T := fpDistribLatticeEqTheory n m p q
  suffices h : ∃ F : Finset (Fin n → Bool),
      (mkSetModel T t : FpDistribLatticeQuot n m p q) =
        F.sup fun S ↦ mkSetModel T (conjClosedTerm S) by
    obtain ⟨F, hF⟩ := h
    exact ⟨F, hF.trans (dnfClosedTerm_eval_eq_finsetSup p q F).symm⟩
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    cases f with
    | bot =>
      have hts : ts = Fin.elim0 := Subsingleton.elim _ _
      exact ⟨∅, by rw [hts, Finset.sup_empty]; exact mkSetModel_bot⟩
    | top =>
      have hts : ts = Fin.elim0 := Subsingleton.elim _ _
      refine ⟨{fun _ ↦ false}, ?_⟩
      rw [hts, Finset.sup_singleton, conjClosedTerm_eval_eq_finsetInf]
      have hemp : (Finset.univ.filter fun i : Fin n ↦ (fun _ ↦ false) i = true) = ∅ := by
        ext i; simp
      rw [hemp, Finset.inf_empty]; exact mkSetModel_top
    | gen i₀ =>
      have hts : ts = Fin.elim0 := Subsingleton.elim _ _
      refine ⟨{fun i ↦ decide (i = i₀)}, ?_⟩
      rw [hts, Finset.sup_singleton, conjClosedTerm_eval_eq_finsetInf]
      have hsing : (Finset.univ.filter fun i : Fin n ↦ decide (i = i₀) = true) = {i₀} := by
        ext i; simp
      rw [hsing, Finset.inf_singleton]; rfl
    | sup =>
      obtain ⟨F₀, hF₀⟩ := ih 0
      obtain ⟨F₁, hF₁⟩ := ih 1
      refine ⟨F₀ ∪ F₁, ?_⟩
      have hts : FirstOrder.Language.Term.func (L := fpDLLang n) DLFunc.sup ts =
          DLTerm.sup (ts 0) (ts 1) := by
        dsimp only [DLTerm.sup]; congr 1; funext k
        rcases k with ⟨_ | _ | _, hk⟩
        · rfl
        · rfl
        · omega
      rw [hts, mkSetModel_sup, hF₀, hF₁, Finset.sup_union]
    | inf =>
      obtain ⟨F₀, hF₀⟩ := ih 0
      obtain ⟨F₁, hF₁⟩ := ih 1
      refine ⟨(F₀ ×ˢ F₁).image (fun pair i ↦ pair.1 i || pair.2 i), ?_⟩
      have hts : FirstOrder.Language.Term.func (L := fpDLLang n) DLFunc.inf ts =
          DLTerm.inf (ts 0) (ts 1) := by
        dsimp only [DLTerm.inf]; congr 1; funext k
        rcases k with ⟨_ | _ | _, hk⟩
        · rfl
        · rfl
        · omega
      rw [hts, mkSetModel_inf, hF₀, hF₁, Finset.sup_inf_distrib_right]
      simp_rw [Finset.sup_inf_distrib_left]
      have hconj : ∀ (S₀ S₁ : Fin n → Bool),
          mkSetModel T (conjClosedTerm S₀) ⊓ mkSetModel T (conjClosedTerm S₁) =
            mkSetModel T (conjClosedTerm fun i ↦ S₀ i || S₁ i) := fun S₀ S₁ ↦ by
        rw [conjClosedTerm_eval_eq_finsetInf, conjClosedTerm_eval_eq_finsetInf,
          conjClosedTerm_eval_eq_finsetInf, ← Finset.inf_union]
        congr 1; ext i; simp [Bool.or_eq_true]
      simp_rw [hconj]
      refine le_antisymm
        (Finset.sup_le fun S₀ h₀ ↦ Finset.sup_le fun S₁ h₁ ↦
          Finset.le_sup (f := fun S ↦ mkSetModel T (conjClosedTerm S))
            (Finset.mem_image.mpr ⟨(S₀, S₁), Finset.mem_product.mpr ⟨h₀, h₁⟩, rfl⟩))
        (Finset.sup_le fun S hmem ↦ by
          obtain ⟨⟨S₀, S₁⟩, hp, rfl⟩ := Finset.mem_image.mp hmem
          obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp hp
          exact le_trans
            (Finset.le_sup (f := fun S₁ ↦
              mkSetModel T (conjClosedTerm fun i ↦ S₀ i || S₁ i)) h₁)
            (Finset.le_sup (f := fun S₀ ↦ F₁.sup fun S₁ ↦
              mkSetModel T (conjClosedTerm fun i ↦ S₀ i || S₁ i)) h₀))

/-- Constructive/canonical normal-form data `NormalFormData (fpDistribLatticeEqTheory n m p q)`
selecting the lexicographically least DNF code representing each equivalence class. -/
noncomputable def dlNormalFormData (n m : ℕ)
    (p q : Fin m → ClosedTerm (fpDLLang n)) :
    NormalFormData (fpDistribLatticeEqTheory n m p q) :=
  let T := fpDistribLatticeEqTheory n m p q
  let M := Fintype.card (Finset (Fin n → Bool))
  let eF := Fintype.equivFin (Finset (Fin n → Bool))
  have hex : ∀ x : SetInitialModel T, ∃ k : ℕ, ∃ hk : k < M,
      mkSetModel T (dnfClosedTerm (eF.symm ⟨k, hk⟩)) = x := fun x ↦ by
    obtain ⟨t, rfl⟩ := mkSetModel_surjective T x
    obtain ⟨F, hF⟩ := exists_dnf_for_closedTerm p q t
    exact ⟨(eF F).val, (eF F).isLt, by simpa [eF] using hF.symm⟩
  let decP : ∀ x : SetInitialModel T, DecidablePred (fun k : ℕ ↦ ∃ hk : k < M,
      mkSetModel T (dnfClosedTerm (eF.symm ⟨k, hk⟩)) = x) := fun _ ↦ Classical.decPred _
  let minTerm : SetInitialModel T → ClosedTerm (fpDLLang n) := fun x ↦
    have hspec := @Nat.find_spec _ (decP x) (hex x)
    dnfClosedTerm (eF.symm ⟨@Nat.find _ (decP x) (hex x), hspec.1⟩)
  have hmin_eq : ∀ x : SetInitialModel T, mkSetModel T (minTerm x) = x := fun x ↦
    (@Nat.find_spec _ (decP x) (hex x)).2
  { nf := fun t ↦ minTerm (mkSetModel T t)
    idem := fun t ↦ congrArg minTerm (hmin_eq (mkSetModel T t))
    equiv_iff := fun t u ↦ by
      rw [← mkSetModel_eq_iff]
      refine ⟨congrArg minTerm, fun h ↦ ?_⟩
      rw [← hmin_eq (mkSetModel T t), ← hmin_eq (mkSetModel T u), h]
    section_der := fun t ↦
      Classical.choice ((mkSetModel_eq_iff T t _).mp (hmin_eq (mkSetModel T t)).symm) }

/-- **Section 3 Main Quotient Theorem** (`note.tex`, lines 323–325): By Lemma 2.2,
for every finite presentation `(n, m, p, q)` of a bounded distributive lattice, the constant cubical
set `Δ(FD(X_1, ..., X_n) / (p_1 = q_1, ..., p_m = q_m))` is the initial cubical homotopy-set model
of `fpDistribLatticeEqTheory n m p q`. -/
theorem distribLattice_initial_hset_quotient (n m : ℕ)
    (p q : Fin m → ClosedTerm (fpDLLang n))
    (A : CubeSet.{0}) [CubicalEqModel (fpDistribLatticeEqTheory n m p q) A] :
    Nonempty (NormalForms (dlNormalFormData n m p q) ≃ FpDistribLatticeQuot n m p q) ∧
      (∃ i : CubicalEqHom (fpDistribLatticeEqTheory n m p q)
          (CubeSet.const.obj (FpDistribLatticeQuot n m p q)) A,
        Nonempty (CubeSet.Homotopy
          (CubeSet.const.map (TypeCat.ofHom fun t ↦
            mkSetModel (fpDistribLatticeEqTheory n m p q) ((dlNormalFormData n m p q).nf t)) ≫
            i.toHom)
          (evalClosedTermHom (fpDistribLatticeEqTheory n m p q) A))) ∧
      (∀ i₁ i₂ : CubicalEqHom (fpDistribLatticeEqTheory n m p q)
          (CubeSet.const.obj (FpDistribLatticeQuot n m p q)) A,
        Nonempty (CubeSet.Homotopy i₁.toHom i₂.toHom)) ∧
      (∀ {x y : A.obj (op (Cube.mk 0))} (p' q' : CubeSet.Path A x y),
        ∃ c : A.obj (op (Cube.mk 2)), ∀ k ε,
          A.map (op (Cube.face 1 k ε)) c = (parallelPathsBoundary p' q').face k ε) :=
  lemma_2_2_initial_hset_model (dlNormalFormData n m p q) A

/-! ### 3. Presentation Site and Cobar-Modal Relativization for Distributive Lattices -/

/-- Small site of finite presentations of bounded distributive lattices. -/
structure FpDistribLatticeSite : Type where
  /-- Number of lattice generators. -/
  numVars : ℕ
  /-- Number of defining equations. -/
  numRels : ℕ
  /-- Left-hand sides of defining equations. -/
  lhs : Fin numRels → ClosedTerm (fpDLLang numVars)
  /-- Right-hand sides of defining equations. -/
  rhs : Fin numRels → ClosedTerm (fpDLLang numVars)

/-- Bounded distributive lattice presented by `ξ : FpDistribLatticeSite`. -/
abbrev presentedDistribLattice (ξ : FpDistribLatticeSite) : Type :=
  FpDistribLatticeQuot ξ.numVars ξ.numRels ξ.lhs ξ.rhs

/-- Bounded lattice homomorphisms between presented bounded distributive lattices. -/
@[ext]
structure BoundedLatticeHom (L M : Type*) [Lattice L] [BoundedOrder L]
    [Lattice M] [BoundedOrder M] where
  /-- Underlying function. -/
  toFun : L → M
  /-- Preserves `⊥`. -/
  map_bot : toFun ⊥ = ⊥
  /-- Preserves `⊤`. -/
  map_top : toFun ⊤ = ⊤
  /-- Preserves `⊓`. -/
  map_inf : ∀ a b, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preserves `⊔`. -/
  map_sup : ∀ a b, toFun (a ⊔ b) = toFun a ⊔ toFun b

/-- Small category structure on `FpDistribLatticeSite`. -/
noncomputable instance instSmallCategoryFpDistribLatticeSite :
    SmallCategory FpDistribLatticeSite where
  Hom ξ η := BoundedLatticeHom (presentedDistribLattice ξ) (presentedDistribLattice η)
  id _ := ⟨id, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      map_bot := by simp [f.map_bot, g.map_bot]
      map_top := by simp [f.map_top, g.map_top]
      map_inf := fun a b ↦ by simp [f.map_inf, g.map_inf]
      map_sup := fun a b ↦ by simp [f.map_sup, g.map_sup] }

/-- Cobar modality endofunctor on cubical presheaves `FpDistribLatticeSite ⥤ CubeSet.{0}`. -/
noncomputable abbrev dlCobarModality :
    (FpDistribLatticeSite ⥤ CubeSet.{0}) ⥤ (FpDistribLatticeSite ⥤ CubeSet.{0}) :=
  CubeSet.cobar (𝟭 FpDistribLatticeSite)

/-- Constant tautological distributive-lattice presheaf sending `ξ` to
`Δ(presentedDistribLattice ξ)`. -/
noncomputable def dlTautologicalPresheaf : FpDistribLatticeSite ⥤ CubeSet.{0} :=
  { obj := fun ξ ↦ presentedDistribLattice ξ
    map := fun f ↦ TypeCat.ofHom f.toFun } ⋙ CubeSet.const

/-- Every constant set-valued presheaf on `FpDistribLatticeSite` (in particular
`dlTautologicalPresheaf`) is cobar modal, and any homotopy-coherent family of cubical maps into a
cobar-modal levelwise Kan h-set presheaf strictifies to a genuine natural transformation. -/
theorem distribLattice_cobar_modal_strictify
    (E : FpDistribLatticeSite ⥤ Type)
    {F G : FpDistribLatticeSite ⥤ CubeSet.{0}}
    [∀ ξ, CubeSet.IsKan (G.obj ξ)] [∀ ξ, CubeSet.IsHSet (G.obj ξ)]
    (hG : CubeSet.IsCobarModal (𝟭 FpDistribLatticeSite) G)
    (v : ∀ ξ : FpDistribLatticeSite, F.obj ξ ⟶ G.obj ξ)
    (hv : ∀ {ξ η : FpDistribLatticeSite} (f : ξ ⟶ η),
      Nonempty (CubeSet.Homotopy (v ξ ≫ G.map f) (F.map f ≫ v η))) :
    CubeSet.IsCobarModal (𝟭 FpDistribLatticeSite) dlTautologicalPresheaf ∧
      CubeSet.IsCobarModal (𝟭 FpDistribLatticeSite) (E ⋙ CubeSet.const) ∧
      ∃ w : F ⟶ G, ∀ ξ : FpDistribLatticeSite, Nonempty (CubeSet.Homotopy (v ξ) (w.app ξ)) :=
  ⟨CubeSet.isCobarModal_constPresheaf (𝟭 FpDistribLatticeSite) _,
   CubeSet.isCobarModal_constPresheaf (𝟭 FpDistribLatticeSite) E,
   CubeSet.strictify_into_modal (𝟭 FpDistribLatticeSite) hG v (fun f ↦ Classical.choice (hv f))⟩

end Papers.arxiv_2512_06025
