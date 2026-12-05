module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Shirmohammadzadeh Maleki, "Sequent
   calculus for the subintuitionistic logic ${\sf WF_{N_{2}}} $", arXiv:2501.02322,
   https://arxiv.org/abs/2501.02322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2501_02322.HilbertCompleteness
public import Papers.arxiv_2501_02322.SequentCalculus

/-!
# Cut Admissibility, Subformula Property, and Equivalence with $\mathsf{WF_{N_2}}$

This module establishes the syntactic metatheory of the Gentzen-style sequent calculus
$\mathsf{GWF_{N_2}}$ and its equivalence with the Hilbert-style axiomatic system
$\mathsf{WF_{N_2}}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02322.GWFDeriv.contrLMultiset`,
  `Papers.arxiv_2501_02322.GWFDeriv.contrRMultiset`: multiset left and right contraction.
- `Papers.arxiv_2501_02322.GWFDeriv.cutHeight`, `Papers.arxiv_2501_02322.GWFDeriv.cut`,
  `Papers.arxiv_2501_02322.GWFDeriv.cut_singleton`,
  `Papers.arxiv_2501_02322.GWFProves.cut`, `Papers.arxiv_2501_02322.GWFProves.cut_singleton`:
  cut-height and cut admissibility for $\mathsf{GWF_{N_2}}$.
- `Papers.arxiv_2501_02322.SeqForm.extSubformulas`,
  `Papers.arxiv_2501_02322.WFForm.toSeqForm_mem_extSubformulas_of_mem_subformulas`,
  `Papers.arxiv_2501_02322.GWFDeriv.Occurs`,
  `Papers.arxiv_2501_02322.GWFDeriv.extSubformula_property`: extended subformula sets
  $\mathrm{sub}^*(X)$ and the extended subformula property for $\mathsf{GWF_{N_2}}$.
- `Papers.arxiv_2501_02322.GWFDeriv.UsesMatImpR`,
  `Papers.arxiv_2501_02322.GWFDeriv.not_usesMatImpR_of_forall_isFrm`: absence of $(R_\supset)$
  applications in derivations whose succedent lies in $\mathsf{Frm}$.
- `Papers.arxiv_2501_02322.WFForm.conjMultiset`, `Papers.arxiv_2501_02322.WFForm.disjMultiset`,
  `Papers.arxiv_2501_02322.wfProves_conjMultiset_imp_iff`,
  `Papers.arxiv_2501_02322.wfProves_imp_disjMultiset_iff`: multiset conjunctions and
  disjunctions for $\mathsf{WF_{N_2}}$.
- `Papers.arxiv_2501_02322.gwfProves_of_wfProves_conjList_imp_disjList`,
  `Papers.arxiv_2501_02322.gwfProves_of_wfProves_conjMultiset_imp_disjMultiset`,
  `Papers.arxiv_2501_02322.gwfProves_of_wfProves_conjFinset_imp_disjFinset`,
  `Papers.arxiv_2501_02322.wfProves_conjList_imp_disjList_of_gwfProves`,
  `Papers.arxiv_2501_02322.wfProves_conjMultiset_imp_disjMultiset_of_gwfProves`,
  `Papers.arxiv_2501_02322.wfProves_conjFinset_imp_disjFinset_of_gwfProves`,
  `Papers.arxiv_2501_02322.wfProves_conjMultiset_imp_disjMultiset_iff_gwfProves`,
  `Papers.arxiv_2501_02322.wfProves_conjFinset_imp_disjFinset_iff_gwfProves`: equivalence of
  $\mathsf{WF_{N_2}}$ and $\mathsf{GWF_{N_2}}$.

## Source correspondence

- `Gentzen-style_for_WFN2.tex`:
  - Cut-height definition & `\label{1d}`: `GWFDeriv.cutHeight`, `GWFDeriv.cut`,
    `GWFDeriv.cut_singleton`, `GWFProves.cut`, `GWFProves.cut_singleton`.
  - Extended subformula definition, corollary, and $(R_\supset)$-free lemma:
    `SeqForm.extSubformulas`, `WFForm.toSeqForm_mem_extSubformulas_of_mem_subformulas`,
    `GWFDeriv.Occurs`, `GWFDeriv.extSubformula_property`, `GWFDeriv.UsesMatImpR`,
    `GWFDeriv.not_usesMatImpR_of_forall_isFrm`.
  - Section 3.2 equivalence theorems: `WFForm.conjMultiset`, `WFForm.disjMultiset`,
    `gwfProves_of_wfProves_conjList_imp_disjList`,
    `gwfProves_of_wfProves_conjMultiset_imp_disjMultiset`,
    `gwfProves_of_wfProves_conjFinset_imp_disjFinset`,
    `wfProves_conjList_imp_disjList_of_gwfProves`,
    `wfProves_conjMultiset_imp_disjMultiset_of_gwfProves`,
    `wfProves_conjFinset_imp_disjFinset_of_gwfProves`,
    `wfProves_conjMultiset_imp_disjMultiset_iff_gwfProves`,
    `wfProves_conjFinset_imp_disjFinset_iff_gwfProves`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02322

universe u

/-! ### Multiset Contraction and Cut Admissibility -/

private lemma cons_eq_cons_cases' {α : Type u} {a b : α} {s t : Multiset α}
    (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ (∃ u, s = b ::ₘ u ∧ t = a ::ₘ u) :=
  (Multiset.cons_eq_cons.mp h).imp_right fun ⟨_, h'⟩ ↦ h'

private lemma cons_eq_cons_of_ne' {α : Type u} {a b : α} {s t : Multiset α}
    (hne : a ≠ b) (h : a ::ₘ s = b ::ₘ t) :
    ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u :=
  (cons_eq_cons_cases' h).resolve_left fun ⟨hab, _⟩ ↦ hne hab

namespace GWFDeriv

variable {V : Type u}

/-- Multiset left contraction: from $\Xi, \Xi, \Gamma \Rightarrow \Delta$ obtain
$\Xi, \Gamma \Rightarrow \Delta$ without increasing proof-tree height. -/
theorem contrLMultiset (Ξ : Multiset (SeqForm V)) {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv (Ξ + (Ξ + Γ)) Δ) :
    ∃ d' : GWFDeriv (Ξ + Γ) Δ, d'.height ≤ d.height := by
  induction Ξ using Multiset.induction_on generalizing Γ with
  | empty =>
    refine ⟨d.cast (by simp) rfl, by simp⟩
  | @cons X Ξ ih =>
    have h1 : (X ::ₘ Ξ) + ((X ::ₘ Ξ) + Γ) = Ξ + (Ξ + (X ::ₘ X ::ₘ Γ)) := by
      simp only [Multiset.cons_add, Multiset.add_cons]
    obtain ⟨d₁, hd₁⟩ := ih (d.cast h1 rfl)
    have h2 : Ξ + (X ::ₘ X ::ₘ Γ) = X ::ₘ X ::ₘ (Ξ + Γ) := by
      simp only [Multiset.add_cons]
    obtain ⟨d₂, hd₂⟩ := (d₁.cast h2 rfl).contrL X
    have h3 : X ::ₘ (Ξ + Γ) = (X ::ₘ Ξ) + Γ := (Multiset.cons_add X Ξ Γ).symm
    refine ⟨d₂.cast h3 rfl, ?_⟩
    simp only [height_cast] at hd₁ hd₂ ⊢
    exact hd₂.trans hd₁

/-- Multiset right contraction: from $\Gamma \Rightarrow \Delta, \Xi, \Xi$ obtain
$\Gamma \Rightarrow \Delta, \Xi$ without increasing proof-tree height. -/
theorem contrRMultiset (Ξ : Multiset (SeqForm V)) {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ (Ξ + (Ξ + Δ))) :
    ∃ d' : GWFDeriv Γ (Ξ + Δ), d'.height ≤ d.height := by
  induction Ξ using Multiset.induction_on generalizing Δ with
  | empty =>
    refine ⟨d.cast rfl (by simp), by simp⟩
  | @cons X Ξ ih =>
    have h1 : (X ::ₘ Ξ) + ((X ::ₘ Ξ) + Δ) = Ξ + (Ξ + (X ::ₘ X ::ₘ Δ)) := by
      simp only [Multiset.cons_add, Multiset.add_cons]
    obtain ⟨d₁, hd₁⟩ := ih (d.cast rfl h1)
    have h2 : Ξ + (X ::ₘ X ::ₘ Δ) = X ::ₘ X ::ₘ (Ξ + Δ) := by
      simp only [Multiset.add_cons]
    obtain ⟨d₂, hd₂⟩ := (d₁.cast rfl h2).contrR X
    have h3 : X ::ₘ (Ξ + Δ) = (X ::ₘ Ξ) + Δ := (Multiset.cons_add X Ξ Δ).symm
    refine ⟨d₂.cast rfl h3, ?_⟩
    simp only [height_cast] at hd₁ hd₂ ⊢
    exact hd₂.trans hd₁

private theorem cut_imp_right_aux {A B : WFForm V}
    (ih_mat : ∀ {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (SeqForm V)},
      GWFDeriv Γ₁ (SeqForm.matImp A B ::ₘ Δ₁) →
      GWFDeriv (SeqForm.matImp A B ::ₘ Γ₂) Δ₂ →
      Nonempty (GWFDeriv (Γ₁ + Γ₂) (Δ₁ + Δ₂)))
    (Ξ Γ Δ : Multiset (SeqForm V))
    (d_mat : GWFDeriv Ξ (SeqForm.matImp A B ::ₘ ∅))
    (mk_imp : ∀ (A' B' : WFForm V) (Γ' Δ' : Multiset (SeqForm V)),
      GWFDeriv (Ξ + (A'.toSeqForm ::ₘ ∅)) (B'.toSeqForm ::ₘ ∅) →
      GWFDeriv (Γ + Γ') (Δ + (SeqForm.imp A' B' ::ₘ Δ')))
    {Γ'₀ Δ' : Multiset (SeqForm V)} (d₂ : GWFDeriv Γ'₀ Δ') :
    ∀ {Γ' : Multiset (SeqForm V)}, Γ'₀ = SeqForm.imp A B ::ₘ Γ' →
      Nonempty (GWFDeriv (Γ + Γ') (Δ + Δ')) := by
  induction d₂ with
  | id p Γ'₁ Δ'₀ =>
    intro Γ' hΓ'
    obtain ⟨v, rfl, rfl⟩ := cons_eq_cons_of_ne' (by rintro ⟨⟩) hΓ'
    exact ⟨(id p (Γ + v) (Δ + Δ'₀)).cast
      (Multiset.add_cons (.var p) Γ v).symm
      (Multiset.add_cons (.var p) Δ Δ'₀).symm⟩
  | botL Γ'₁ Δ'₀ =>
    intro Γ' hΓ'
    obtain ⟨v, rfl, rfl⟩ := cons_eq_cons_of_ne' (by rintro ⟨⟩) hΓ'
    exact ⟨(botL (Γ + v) (Δ + Δ'₀)).cast (Multiset.add_cons .bot Γ v).symm rfl⟩
  | andL X Y Γ'₁ Δ'₀ d₂₀ ih =>
    intro Γ' hΓ'
    obtain ⟨v, rfl, rfl⟩ := cons_eq_cons_of_ne' (by rintro ⟨⟩) hΓ'
    have hcast : X ::ₘ Y ::ₘ SeqForm.imp A B ::ₘ v =
        SeqForm.imp A B ::ₘ (X ::ₘ Y ::ₘ v) := by
      rw [Multiset.cons_swap Y (SeqForm.imp A B), Multiset.cons_swap X (SeqForm.imp A B)]
    obtain ⟨d'⟩ := ih hcast
    have h1 : Γ + (X ::ₘ Y ::ₘ v) = X ::ₘ Y ::ₘ (Γ + v) := by
      simp only [Multiset.add_cons]
    have h2 : X.and Y ::ₘ (Γ + v) = Γ + (X.and Y ::ₘ v) :=
      (Multiset.add_cons (X.and Y) Γ v).symm
    exact ⟨(andL X Y (Γ + v) (Δ + Δ'₀) (d'.cast h1 rfl)).cast h2 rfl⟩
  | andR X Y Γ'₁ Δ'₀ d₂₁ d₂₂ ih₁ ih₂ =>
    intro Γ' hΓ'
    obtain ⟨d₁'⟩ := ih₁ hΓ'
    obtain ⟨d₂'⟩ := ih₂ hΓ'
    exact ⟨(andR X Y (Γ + Γ') (Δ + Δ'₀)
      (d₁'.cast rfl (Multiset.add_cons X Δ Δ'₀))
      (d₂'.cast rfl (Multiset.add_cons Y Δ Δ'₀))).cast
      rfl (Multiset.add_cons (X.and Y) Δ Δ'₀).symm⟩
  | orL X Y Γ'₁ Δ'₀ d₂₁ d₂₂ ih₁ ih₂ =>
    intro Γ' hΓ'
    obtain ⟨v, rfl, rfl⟩ := cons_eq_cons_of_ne' (by rintro ⟨⟩) hΓ'
    obtain ⟨d₁'⟩ := ih₁ (Multiset.cons_swap X (SeqForm.imp A B) v)
    obtain ⟨d₂'⟩ := ih₂ (Multiset.cons_swap Y (SeqForm.imp A B) v)
    exact ⟨(orL X Y (Γ + v) (Δ + Δ'₀)
      (d₁'.cast (Multiset.add_cons X Γ v) rfl)
      (d₂'.cast (Multiset.add_cons Y Γ v) rfl)).cast
      (Multiset.add_cons (X.or Y) Γ v).symm rfl⟩
  | orR X Y Γ'₁ Δ'₀ d₂₀ ih =>
    intro Γ' hΓ'
    obtain ⟨d'⟩ := ih hΓ'
    have hR : Δ + (X ::ₘ Y ::ₘ Δ'₀) = X ::ₘ Y ::ₘ (Δ + Δ'₀) := by
      simp only [Multiset.add_cons]
    exact ⟨(orR X Y (Γ + Γ') (Δ + Δ'₀) (d'.cast rfl hR)).cast
      rfl (Multiset.add_cons (X.or Y) Δ Δ'₀).symm⟩
  | matImpL A₀ B₀ Γ'₁ Δ'₀ d₂₁ d₂₂ ih₁ ih₂ =>
    intro Γ' hΓ'
    obtain ⟨v, rfl, rfl⟩ := cons_eq_cons_of_ne' (by rintro ⟨⟩) hΓ'
    obtain ⟨d₁'⟩ := ih₁ rfl
    obtain ⟨d₂'⟩ := ih₂ (Multiset.cons_swap B₀.toSeqForm (SeqForm.imp A B) v)
    exact ⟨(matImpL A₀ B₀ (Γ + v) (Δ + Δ'₀)
      (d₁'.cast rfl (Multiset.add_cons A₀.toSeqForm Δ Δ'₀))
      (d₂'.cast (Multiset.add_cons B₀.toSeqForm Γ v) rfl)).cast
      (Multiset.add_cons (SeqForm.matImp A₀ B₀) Γ v).symm rfl⟩
  | matImpR A₀ B₀ Γ'₁ Δ'₀ d₂₀ ih =>
    intro Γ' hΓ'
    subst hΓ'
    obtain ⟨d'⟩ := ih (Multiset.cons_swap A₀.toSeqForm (SeqForm.imp A B) Γ')
    exact ⟨(matImpR A₀ B₀ (Γ + Γ') (Δ + Δ'₀)
      (d'.cast (Multiset.add_cons A₀.toSeqForm Γ Γ')
        (Multiset.add_cons B₀.toSeqForm Δ Δ'₀))).cast
      rfl (Multiset.add_cons (SeqForm.matImp A₀ B₀) Δ Δ'₀).symm⟩
  | impLR C' E' A' B' Γ'₁ Δ'₀ d₂₀ =>
    intro Γ' hΓ'
    rcases cons_eq_cons_cases' hΓ' with ⟨h, rfl⟩ | ⟨v, _, hΓ'⟩
    · injection h with hCA hEB
      subst hCA; subst hEB
      obtain ⟨d₃⟩ := ih_mat d_mat d₂₀
      exact ⟨mk_imp A' B' _ Δ'₀ (d₃.cast rfl (by simp))⟩
    · exact ⟨(impLR C' E' A' B' (Γ + v) (Δ + Δ'₀) d₂₀).cast
        ((Multiset.add_cons (SeqForm.imp C' E') Γ v).symm.trans
          (congrArg (Γ + ·) hΓ').symm)
        (Multiset.add_cons (SeqForm.imp A' B') Δ Δ'₀).symm⟩
  | impR A' B' Γ'₁ Δ'₀ d₂₀ =>
    intro Γ' _
    exact ⟨(impR A' B' (Γ + Γ') (Δ + Δ'₀) d₂₀).cast
      rfl (Multiset.add_cons (SeqForm.imp A' B') Δ Δ'₀).symm⟩

private theorem cut_aux : ∀ (w : ℕ) (D : SeqForm V), D.weight ≤ w →
    ∀ {Γ Δ Γ' Δ' : Multiset (SeqForm V)},
      GWFDeriv Γ (D ::ₘ Δ) → GWFDeriv (D ::ₘ Γ') Δ' →
      Nonempty (GWFDeriv (Γ + Γ') (Δ + Δ')) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro D hw
    suffices ∀ {Γ₀ Δ₀ : Multiset (SeqForm V)} (d : GWFDeriv Γ₀ Δ₀)
        (Δ : Multiset (SeqForm V)), Δ₀ = D ::ₘ Δ →
        ∀ {Γ' Δ' : Multiset (SeqForm V)},
        GWFDeriv (D ::ₘ Γ') Δ' → Nonempty (GWFDeriv (Γ₀ + Γ') (Δ + Δ')) from
      fun {Γ Δ Γ' Δ'} d₁ d₂ ↦ this d₁ Δ rfl d₂
    intro Γ₀ Δ₀ d₁
    induction d₁ with
    | id p Γ₀ Δ₁ =>
      intro Δ hΔ Γ' Δ' d₂
      rcases cons_eq_cons_cases' hΔ with ⟨rfl, hΔ'⟩ | ⟨u, rfl, hΔ'⟩
      · obtain rfl := hΔ'.symm
        exact ⟨((d₂.weakenLMultiset Γ₀).weakenRMultiset Δ).cast
          ((Multiset.add_cons (.var p) Γ₀ Γ').trans
            (Multiset.cons_add (.var p) Γ₀ Γ').symm) rfl⟩
      · obtain rfl := hΔ'.symm
        exact ⟨(id p (Γ₀ + Γ') (u + Δ')).cast
          (Multiset.cons_add (.var p) Γ₀ Γ').symm
          (Multiset.cons_add (.var p) u Δ').symm⟩
    | botL Γ₀ Δ₁ =>
      intro Δ hΔ Γ' Δ' _
      subst hΔ
      exact ⟨(botL (Γ₀ + Γ') (Δ + Δ')).cast (Multiset.cons_add .bot Γ₀ Γ').symm rfl⟩
    | andL X Y Γ₀ Δ₁ d₁₀ ih₁ =>
      intro Δ hΔ Γ' Δ' d₂
      obtain ⟨d'⟩ := ih₁ Δ hΔ d₂
      have h1 : (X ::ₘ Y ::ₘ Γ₀) + Γ' = X ::ₘ Y ::ₘ (Γ₀ + Γ') := by
        simp only [Multiset.cons_add]
      have h2 : X.and Y ::ₘ (Γ₀ + Γ') = (X.and Y ::ₘ Γ₀) + Γ' :=
        (Multiset.cons_add (X.and Y) Γ₀ Γ').symm
      exact ⟨(andL X Y (Γ₀ + Γ') (Δ + Δ') (d'.cast h1 rfl)).cast h2 rfl⟩
    | andR X Y Γ₀ Δ₁ d₁₁ d₁₂ ih₁ ih₂ =>
      intro Δ hΔ Γ' Δ' d₂
      rcases cons_eq_cons_cases' hΔ with ⟨rfl, hΔ'⟩ | ⟨u, rfl, hΔ'⟩
      · obtain rfl := hΔ'.symm
        simp only [SeqForm.weight_and] at hw
        obtain ⟨d₂', _⟩ := d₂.invAndL
        obtain ⟨d₃⟩ := ih X.weight (by omega) X le_rfl d₁₁ d₂'
        obtain ⟨d₄⟩ := ih Y.weight (by omega) Y le_rfl d₁₂
          (d₃.cast (Multiset.add_cons Y Γ₀ Γ') (Multiset.add_comm Δ Δ'))
        have hR : (Δ + (Δ' + Δ)) = Δ + (Δ + Δ') := by ac_rfl
        obtain ⟨d₅, _⟩ := (d₄.cast rfl hR).contrLMultiset Γ₀
        obtain ⟨d₆, _⟩ := d₅.contrRMultiset Δ
        exact ⟨d₆⟩
      · obtain rfl := hΔ'.symm
        obtain ⟨d₁'⟩ := ih₁ (X ::ₘ u) (Multiset.cons_swap X D u) d₂
        obtain ⟨d₂'⟩ := ih₂ (Y ::ₘ u) (Multiset.cons_swap Y D u) d₂
        exact ⟨(andR X Y (Γ₀ + Γ') (u + Δ')
          (d₁'.cast rfl (Multiset.cons_add X u Δ'))
          (d₂'.cast rfl (Multiset.cons_add Y u Δ'))).cast
          rfl (Multiset.cons_add (X.and Y) u Δ').symm⟩
    | orL X Y Γ₀ Δ₁ d₁₁ d₁₂ ih₁ ih₂ =>
      intro Δ hΔ Γ' Δ' d₂
      obtain ⟨d₁'⟩ := ih₁ Δ hΔ d₂
      obtain ⟨d₂'⟩ := ih₂ Δ hΔ d₂
      exact ⟨(orL X Y (Γ₀ + Γ') (Δ + Δ')
        (d₁'.cast (Multiset.cons_add X Γ₀ Γ') rfl)
        (d₂'.cast (Multiset.cons_add Y Γ₀ Γ') rfl)).cast
        (Multiset.cons_add (X.or Y) Γ₀ Γ').symm rfl⟩
    | orR X Y Γ₀ Δ₁ d₁₀ ih₁ =>
      intro Δ hΔ Γ' Δ' d₂
      rcases cons_eq_cons_cases' hΔ with ⟨rfl, hΔ'⟩ | ⟨u, rfl, hΔ'⟩
      · obtain rfl := hΔ'.symm
        simp only [SeqForm.weight_or] at hw
        obtain ⟨d₂₁, _⟩ := d₂.invOrL_left
        obtain ⟨d₂₂, _⟩ := d₂.invOrL_right
        obtain ⟨d₃⟩ := ih X.weight (by omega) X le_rfl d₁₀ d₂₁
        obtain ⟨d₄⟩ := ih Y.weight (by omega) Y le_rfl
          (d₃.cast rfl (Multiset.cons_add Y Δ Δ')) d₂₂
        have hL : (Γ₀ + Γ' + Γ') = Γ' + (Γ' + Γ₀) := by ac_rfl
        have hR : (Δ + Δ' + Δ') = Δ' + (Δ' + Δ) := by ac_rfl
        obtain ⟨d₅, _⟩ := (d₄.cast hL hR).contrLMultiset Γ'
        obtain ⟨d₆, _⟩ := d₅.contrRMultiset Δ'
        exact ⟨d₆.cast (Multiset.add_comm Γ' Γ₀) (Multiset.add_comm Δ' Δ)⟩
      · obtain rfl := hΔ'.symm
        have hswap : X ::ₘ Y ::ₘ D ::ₘ u = D ::ₘ X ::ₘ Y ::ₘ u := by
          rw [Multiset.cons_swap Y D, Multiset.cons_swap X D]
        obtain ⟨d'⟩ := ih₁ (X ::ₘ Y ::ₘ u) hswap d₂
        have hR : (X ::ₘ Y ::ₘ u) + Δ' = X ::ₘ Y ::ₘ (u + Δ') := by
          simp only [Multiset.cons_add]
        exact ⟨(orR X Y (Γ₀ + Γ') (u + Δ') (d'.cast rfl hR)).cast
          rfl (Multiset.cons_add (X.or Y) u Δ').symm⟩
    | matImpL A B Γ₀ Δ₁ d₁₁ d₁₂ ih₁ ih₂ =>
      intro Δ hΔ Γ' Δ' d₂
      subst hΔ
      obtain ⟨d₁'⟩ := ih₁ (A.toSeqForm ::ₘ Δ) (Multiset.cons_swap A.toSeqForm D Δ) d₂
      obtain ⟨d₂'⟩ := ih₂ Δ rfl d₂
      exact ⟨(matImpL A B (Γ₀ + Γ') (Δ + Δ')
        (d₁'.cast rfl (Multiset.cons_add A.toSeqForm Δ Δ'))
        (d₂'.cast (Multiset.cons_add B.toSeqForm Γ₀ Γ') rfl)).cast
        (Multiset.cons_add (SeqForm.matImp A B) Γ₀ Γ').symm rfl⟩
    | matImpR A B Γ₀ Δ₁ d₁₀ ih₁ =>
      intro Δ hΔ Γ' Δ' d₂
      rcases cons_eq_cons_cases' hΔ with ⟨rfl, hΔ'⟩ | ⟨u, rfl, hΔ'⟩
      · obtain rfl := hΔ'.symm
        simp only [SeqForm.weight_matImp] at hw
        obtain ⟨d₂₁, _⟩ := d₂.invMatImpL_left
        obtain ⟨d₂₂, _⟩ := d₂.invMatImpL_right
        obtain ⟨d₃⟩ := ih A.toSeqForm.weight (by simp; omega) A.toSeqForm le_rfl d₂₁ d₁₀
        obtain ⟨d₄⟩ := ih B.toSeqForm.weight (by simp; omega) B.toSeqForm le_rfl
          (d₃.cast (Multiset.add_comm Γ' Γ₀)
            (Multiset.add_cons B.toSeqForm Δ' Δ))
          d₂₂
        have hL : (Γ₀ + Γ' + Γ') = Γ' + (Γ' + Γ₀) := by ac_rfl
        have hR : (Δ' + Δ + Δ') = Δ' + (Δ' + Δ) := by ac_rfl
        obtain ⟨d₅, _⟩ := (d₄.cast hL hR).contrLMultiset Γ'
        obtain ⟨d₆, _⟩ := d₅.contrRMultiset Δ'
        exact ⟨d₆.cast (Multiset.add_comm Γ' Γ₀) (Multiset.add_comm Δ' Δ)⟩
      · obtain rfl := hΔ'.symm
        obtain ⟨d'⟩ := ih₁ (B.toSeqForm ::ₘ u) (Multiset.cons_swap B.toSeqForm D u) d₂
        exact ⟨(matImpR A B (Γ₀ + Γ') (u + Δ')
          (d'.cast (Multiset.cons_add A.toSeqForm Γ₀ Γ')
            (Multiset.cons_add B.toSeqForm u Δ'))).cast
          rfl (Multiset.cons_add (SeqForm.matImp A B) u Δ').symm⟩
    | impLR C E A B Γ₀ Δ₁ d₁₀ =>
      intro Δ hΔ Γ' Δ' d₂
      rcases cons_eq_cons_cases' hΔ with ⟨rfl, hΔ'⟩ | ⟨u, rfl, hΔ'⟩
      · obtain rfl := hΔ'.symm
        simp only [SeqForm.weight_imp] at hw
        have ih_mat : ∀ {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (SeqForm V)},
            GWFDeriv Γ₁ (SeqForm.matImp A B ::ₘ Δ₁) →
            GWFDeriv (SeqForm.matImp A B ::ₘ Γ₂) Δ₂ →
            Nonempty (GWFDeriv (Γ₁ + Γ₂) (Δ₁ + Δ₂)) :=
          ih (SeqForm.matImp A B).weight (by simp; omega) (SeqForm.matImp A B) le_rfl
        let d_mat : GWFDeriv (SeqForm.matImp C E ::ₘ ∅) (SeqForm.matImp A B ::ₘ ∅) :=
          matImpR A B (SeqForm.matImp C E ::ₘ ∅) ∅
            (d₁₀.cast (Multiset.cons_swap (SeqForm.matImp C E) A.toSeqForm ∅) rfl)
        let mk_imp : ∀ (A' B' : WFForm V) (Γ'₁ Δ'₁ : Multiset (SeqForm V)),
            GWFDeriv ((SeqForm.matImp C E ::ₘ ∅) + (A'.toSeqForm ::ₘ ∅))
              (B'.toSeqForm ::ₘ ∅) →
            GWFDeriv ((SeqForm.imp C E ::ₘ Γ₀) + Γ'₁)
              (Δ + (SeqForm.imp A' B' ::ₘ Δ'₁)) := by
          intro A' B' Γ'₁ Δ'₁ d₃
          exact (impLR C E A' B' (Γ₀ + Γ'₁) (Δ + Δ'₁)
            (d₃.cast (by simp) rfl)).cast
            (Multiset.cons_add (SeqForm.imp C E) Γ₀ Γ'₁).symm
            (Multiset.add_cons (SeqForm.imp A' B') Δ Δ'₁).symm
        exact cut_imp_right_aux ih_mat (SeqForm.matImp C E ::ₘ ∅)
          (SeqForm.imp C E ::ₘ Γ₀) Δ d_mat mk_imp d₂ rfl
      · obtain rfl := hΔ'.symm
        exact ⟨(impLR C E A B (Γ₀ + Γ') (u + Δ') d₁₀).cast
          (Multiset.cons_add (SeqForm.imp C E) Γ₀ Γ').symm
          (Multiset.cons_add (SeqForm.imp A B) u Δ').symm⟩
    | impR A B Γ₀ Δ₁ d₁₀ =>
      intro Δ hΔ Γ' Δ' d₂
      rcases cons_eq_cons_cases' hΔ with ⟨rfl, hΔ'⟩ | ⟨u, rfl, hΔ'⟩
      · obtain rfl := hΔ'.symm
        simp only [SeqForm.weight_imp] at hw
        have ih_mat : ∀ {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (SeqForm V)},
            GWFDeriv Γ₁ (SeqForm.matImp A B ::ₘ Δ₁) →
            GWFDeriv (SeqForm.matImp A B ::ₘ Γ₂) Δ₂ →
            Nonempty (GWFDeriv (Γ₁ + Γ₂) (Δ₁ + Δ₂)) :=
          ih (SeqForm.matImp A B).weight (by simp; omega) (SeqForm.matImp A B) le_rfl
        let d_mat : GWFDeriv ∅ (SeqForm.matImp A B ::ₘ ∅) :=
          matImpR A B ∅ ∅ d₁₀
        let mk_imp : ∀ (A' B' : WFForm V) (Γ'₁ Δ'₁ : Multiset (SeqForm V)),
            GWFDeriv (∅ + (A'.toSeqForm ::ₘ ∅)) (B'.toSeqForm ::ₘ ∅) →
            GWFDeriv (Γ₀ + Γ'₁) (Δ + (SeqForm.imp A' B' ::ₘ Δ'₁)) := by
          intro A' B' Γ'₁ Δ'₁ d₃
          exact (impR A' B' (Γ₀ + Γ'₁) (Δ + Δ'₁) (d₃.cast (zero_add _) rfl)).cast
            rfl (Multiset.add_cons (SeqForm.imp A' B') Δ Δ'₁).symm
        exact cut_imp_right_aux ih_mat ∅ Γ₀ Δ d_mat mk_imp d₂ rfl
      · obtain rfl := hΔ'.symm
        exact ⟨(impR A B (Γ₀ + Γ') (u + Δ') d₁₀).cast
          rfl (Multiset.cons_add (SeqForm.imp A B) u Δ').symm⟩

/-- Cut-height of an application of the cut rule to premises `d₁` and `d₂`, defined as the sum
`d₁.height + d₂.height` of the heights of the two premise derivations. -/
def cutHeight {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (SeqForm V)}
    (d₁ : GWFDeriv Γ₁ Δ₁) (d₂ : GWFDeriv Γ₂ Δ₂) : ℕ :=
  d₁.height + d₂.height

/-- Definitional expansion of `GWFDeriv.cutHeight`. -/
lemma cutHeight_def {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (SeqForm V)}
    (d₁ : GWFDeriv Γ₁ Δ₁) (d₂ : GWFDeriv Γ₂ Δ₂) :
    cutHeight d₁ d₂ = d₁.height + d₂.height := rfl

/-- Evaluation of `GWFDeriv.cutHeight` as the sum of premise heights. -/
@[simp, grind =] theorem cutHeight_apply {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (SeqForm V)}
    (d₁ : GWFDeriv Γ₁ Δ₁) (d₂ : GWFDeriv Γ₂ Δ₂) :
    cutHeight d₁ d₂ = d₁.height + d₂.height := rfl

/-- Admissibility of the cut rule in $\mathsf{GWF_{N_2}}$: from derivations of
$\Gamma \Rightarrow D, \Delta$ and $D, \Gamma' \Rightarrow \Delta'$, there exists a derivation of
$\Gamma, \Gamma' \Rightarrow \Delta, \Delta'$. -/
theorem cut (D : SeqForm V) {Γ Δ Γ' Δ' : Multiset (SeqForm V)}
    (d₁ : GWFDeriv Γ (D ::ₘ Δ)) (d₂ : GWFDeriv (D ::ₘ Γ') Δ') :
    Nonempty (GWFDeriv (Γ + Γ') (Δ + Δ')) :=
  cut_aux D.weight D le_rfl d₁ d₂

/-- Admissibility of singleton-context cut in $\mathsf{GWF_{N_2}}$: from derivations of
$\Gamma \Rightarrow D$ and $D \Rightarrow \Delta'$, there exists a derivation of
$\Gamma \Rightarrow \Delta'$. -/
theorem cut_singleton (D : SeqForm V) {Γ Δ' : Multiset (SeqForm V)}
    (d₁ : GWFDeriv Γ (D ::ₘ ∅)) (d₂ : GWFDeriv (D ::ₘ ∅) Δ') :
    Nonempty (GWFDeriv Γ Δ') := by
  simpa using d₁.cut D d₂

end GWFDeriv

/-- Admissibility of left weakening for `GWFProves`. -/
theorem GWFProves.weakenL {V : Type u} (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)}
    (h : GWFProves Γ Δ) : GWFProves (D ::ₘ Γ) Δ :=
  h.elim fun d ↦ ⟨d.weakenL D⟩

/-- Admissibility of right weakening for `GWFProves`. -/
theorem GWFProves.weakenR {V : Type u} (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)}
    (h : GWFProves Γ Δ) : GWFProves Γ (D ::ₘ Δ) :=
  h.elim fun d ↦ ⟨d.weakenR D⟩

/-- Admissibility of multiset left weakening for `GWFProves`. -/
theorem GWFProves.weakenLMultiset {V : Type u} (Ξ : Multiset (SeqForm V))
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProves Γ Δ) : GWFProves (Ξ + Γ) Δ :=
  h.elim fun d ↦ ⟨d.weakenLMultiset Ξ⟩

/-- Admissibility of multiset right weakening for `GWFProves`. -/
theorem GWFProves.weakenRMultiset {V : Type u} (Ξ : Multiset (SeqForm V))
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProves Γ Δ) : GWFProves Γ (Ξ + Δ) :=
  h.elim fun d ↦ ⟨d.weakenRMultiset Ξ⟩

/-- Admissibility of left contraction for `GWFProves`. -/
theorem GWFProves.contrL {V : Type u} (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)}
    (h : GWFProves (D ::ₘ D ::ₘ Γ) Δ) : GWFProves (D ::ₘ Γ) Δ :=
  h.elim fun d ↦ let ⟨d', _⟩ := d.contrL D; ⟨d'⟩

/-- Admissibility of right contraction for `GWFProves`. -/
theorem GWFProves.contrR {V : Type u} (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)}
    (h : GWFProves Γ (D ::ₘ D ::ₘ Δ)) : GWFProves Γ (D ::ₘ Δ) :=
  h.elim fun d ↦ let ⟨d', _⟩ := d.contrR D; ⟨d'⟩

/-- Admissibility of the cut rule for `GWFProves`: from $\vdash \Gamma \Rightarrow D, \Delta$ and
$\vdash D, \Gamma' \Rightarrow \Delta'$, derive $\vdash \Gamma, \Gamma' \Rightarrow \Delta,
\Delta'$. -/
theorem GWFProves.cut {V : Type u} (D : SeqForm V) {Γ Δ Γ' Δ' : Multiset (SeqForm V)}
    (h₁ : GWFProves Γ (D ::ₘ Δ)) (h₂ : GWFProves (D ::ₘ Γ') Δ') :
    GWFProves (Γ + Γ') (Δ + Δ') :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ d₁.cut D d₂

/-- Admissibility of singleton-context cut for `GWFProves`: from $\vdash \Gamma \Rightarrow D$
and $\vdash D \Rightarrow \Delta'$, derive $\vdash \Gamma \Rightarrow \Delta'$. -/
theorem GWFProves.cut_singleton {V : Type u} (D : SeqForm V) {Γ Δ' : Multiset (SeqForm V)}
    (h₁ : GWFProves Γ (D ::ₘ ∅)) (h₂ : GWFProves (D ::ₘ ∅) Δ') :
    GWFProves Γ Δ' :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ d₁.cut_singleton D d₂

/-! ### Extended Subformula Property and $(R_\supset)$-Free Property -/

namespace SeqForm

variable {V : Type u}

/-- Set of extended subformulas $\mathrm{sub}^*(X)$ of a sequent formula $X \in \mathsf{Frm_2}$:
$\mathrm{sub}^*(p) = \{p\}$, $\mathrm{sub}^*(\bot) = \{\bot\}$,
$\mathrm{sub}^*(X \circ Y) = \{X \circ Y\} \cup \mathrm{sub}^*(X) \cup \mathrm{sub}^*(Y)$ for
$\circ \in \{\wedge, \vee, \supset\}$, and
$\mathrm{sub}^*(A \rightarrow B) = \{A \rightarrow B\} \cup \mathrm{sub}^*(A \supset B)$. -/
def extSubformulas : SeqForm V → Set (SeqForm V)
  | .var p => {.var p}
  | .bot => {.bot}
  | .and X Y => insert (X.and Y) (X.extSubformulas ∪ Y.extSubformulas)
  | .or X Y => insert (X.or Y) (X.extSubformulas ∪ Y.extSubformulas)
  | .imp A B => insert (imp A B) (matImp A B).extSubformulas
  | .matImp A B =>
    insert (matImp A B) (A.toSeqForm.extSubformulas ∪ B.toSeqForm.extSubformulas)
termination_by X => X.weight
decreasing_by
  all_goals simp only [weight_and, weight_or, weight_imp, weight_matImp, weight_toSeqForm]; omega

/-- Definitional expansion of `SeqForm.extSubformulas`. -/
lemma extSubformulas_def (X : SeqForm V) :
    X.extSubformulas = match X with
      | .var p => {.var p}
      | .bot => {.bot}
      | .and Y Z => insert (Y.and Z) (Y.extSubformulas ∪ Z.extSubformulas)
      | .or Y Z => insert (Y.or Z) (Y.extSubformulas ∪ Z.extSubformulas)
      | .imp A B => insert (imp A B) (matImp A B).extSubformulas
      | .matImp A B =>
        insert (matImp A B) (A.toSeqForm.extSubformulas ∪ B.toSeqForm.extSubformulas) := by
  cases X <;> simp [extSubformulas]

/-- Extended subformulas of an atomic variable `var p`. -/
@[simp, grind =] theorem extSubformulas_var (p : V) :
    (var p).extSubformulas = {.var p} := by
  simp [extSubformulas]

/-- Extended subformulas of `SeqForm.bot`. -/
@[simp, grind =] theorem extSubformulas_bot :
    (bot : SeqForm V).extSubformulas = {.bot} := by
  simp [extSubformulas]

/-- Extended subformulas of a conjunction `X.and Y`. -/
@[simp, grind =] theorem extSubformulas_and (X Y : SeqForm V) :
    (X.and Y).extSubformulas = insert (X.and Y) (X.extSubformulas ∪ Y.extSubformulas) := by
  simp [extSubformulas]

/-- Extended subformulas of a disjunction `X.or Y`. -/
@[simp, grind =] theorem extSubformulas_or (X Y : SeqForm V) :
    (X.or Y).extSubformulas = insert (X.or Y) (X.extSubformulas ∪ Y.extSubformulas) := by
  simp [extSubformulas]

/-- Extended subformulas of a material implication `matImp A B`. -/
@[simp, grind =] theorem extSubformulas_matImp (A B : WFForm V) :
    (matImp A B).extSubformulas =
      insert (matImp A B) (A.toSeqForm.extSubformulas ∪ B.toSeqForm.extSubformulas) := by
  simp [extSubformulas]

/-- Extended subformulas of a strict implication `imp A B`. -/
@[simp, grind =] theorem extSubformulas_imp (A B : WFForm V) :
    (imp A B).extSubformulas = insert (imp A B) (matImp A B).extSubformulas := by
  simp [extSubformulas]

/-- Every formula belongs to its own set of extended subformulas. -/
@[simp] theorem self_mem_extSubformulas (X : SeqForm V) : X ∈ X.extSubformulas := by
  cases X <;> simp

/-- Transitivity of membership in extended subformula sets. -/
theorem extSubformulas_trans {X Y Z : SeqForm V}
    (hXY : X ∈ Y.extSubformulas) (hYZ : Y ∈ Z.extSubformulas) :
    X ∈ Z.extSubformulas := by
  suffices ∀ (w : ℕ) {Z : SeqForm V}, Z.weight ≤ w →
      Y ∈ Z.extSubformulas → X ∈ Y.extSubformulas → X ∈ Z.extSubformulas from
    this Z.weight le_rfl hYZ hXY
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro Z hw hYZ hXY
    cases Z with
    | var p =>
      rw [extSubformulas_var, Set.mem_singleton_iff] at hYZ
      exact hYZ ▸ hXY
    | bot =>
      rw [extSubformulas_bot, Set.mem_singleton_iff] at hYZ
      exact hYZ ▸ hXY
    | and Z₁ Z₂ =>
      simp only [weight_and] at hw
      simp only [extSubformulas_and, Set.mem_insert_iff, Set.mem_union] at hYZ ⊢
      rcases hYZ with rfl | hZ₁ | hZ₂
      · simpa only [extSubformulas_and, Set.mem_insert_iff, Set.mem_union] using hXY
      · exact Or.inr (Or.inl (ih Z₁.weight (by omega) le_rfl hZ₁ hXY))
      · exact Or.inr (Or.inr (ih Z₂.weight (by omega) le_rfl hZ₂ hXY))
    | or Z₁ Z₂ =>
      simp only [weight_or] at hw
      simp only [extSubformulas_or, Set.mem_insert_iff, Set.mem_union] at hYZ ⊢
      rcases hYZ with rfl | hZ₁ | hZ₂
      · simpa only [extSubformulas_or, Set.mem_insert_iff, Set.mem_union] using hXY
      · exact Or.inr (Or.inl (ih Z₁.weight (by omega) le_rfl hZ₁ hXY))
      · exact Or.inr (Or.inr (ih Z₂.weight (by omega) le_rfl hZ₂ hXY))
    | matImp A B =>
      simp only [weight_matImp] at hw
      simp only [extSubformulas_matImp, Set.mem_insert_iff, Set.mem_union] at hYZ ⊢
      rcases hYZ with rfl | hA | hB
      · simpa only [extSubformulas_matImp, Set.mem_insert_iff, Set.mem_union] using hXY
      · exact Or.inr (Or.inl (ih A.toSeqForm.weight (by simp; omega) le_rfl hA hXY))
      · exact Or.inr (Or.inr (ih B.toSeqForm.weight (by simp; omega) le_rfl hB hXY))
    | imp A B =>
      simp only [weight_imp] at hw
      simp only [extSubformulas_imp, Set.mem_insert_iff] at hYZ ⊢
      rcases hYZ with rfl | hAB
      · simpa only [extSubformulas_imp, Set.mem_insert_iff] using hXY
      · exact Or.inr (ih (matImp A B).weight (by simp; omega) le_rfl hAB hXY)

end SeqForm

/-- Every subformula $B \in \mathrm{sub}(A)$ of $A \in \mathsf{Frm}$ embeds into the extended
subformula set $\mathrm{sub}^*(A)$ via `WFForm.toSeqForm`. -/
theorem WFForm.toSeqForm_mem_extSubformulas_of_mem_subformulas {V : Type u}
    {A B : WFForm V} (h : B ∈ A.subformulas) :
    B.toSeqForm ∈ A.toSeqForm.extSubformulas := by
  induction A with
  | var p =>
    rw [WFForm.subformulas_var, Set.mem_singleton_iff] at h
    subst h; simp
  | bot =>
    rw [WFForm.subformulas_bot, Set.mem_singleton_iff] at h
    subst h; simp
  | and A₁ A₂ ih₁ ih₂ =>
    simp only [WFForm.subformulas_and, Set.mem_insert_iff, Set.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · simp
    · simp [ih₁ h₁]
    · simp [ih₂ h₂]
  | or A₁ A₂ ih₁ ih₂ =>
    simp only [WFForm.subformulas_or, Set.mem_insert_iff, Set.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · simp
    · simp [ih₁ h₁]
    · simp [ih₂ h₂]
  | imp A₁ A₂ ih₁ ih₂ =>
    simp only [WFForm.subformulas_imp, Set.mem_insert_iff, Set.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · simp
    · simp [ih₁ h₁]
    · simp [ih₂ h₂]

namespace GWFDeriv

variable {V : Type u}

/-- Predicate stating that sequent formula `Z` appears in the antecedent or succedent of some
sequent in the $\mathsf{GWF_{N_2}}$ derivation tree `d`. -/
def Occurs (Z : SeqForm V) : ∀ {Γ Δ : Multiset (SeqForm V)}, GWFDeriv Γ Δ → Prop
  | _, _, .id p Γ₀ Δ₀ => Z ∈ SeqForm.var p ::ₘ Γ₀ ∨ Z ∈ SeqForm.var p ::ₘ Δ₀
  | _, _, .botL Γ₀ Δ₀ => Z ∈ SeqForm.bot ::ₘ Γ₀ ∨ Z ∈ Δ₀
  | _, _, .andL X Y Γ₀ Δ₀ d₁ =>
    (Z ∈ X.and Y ::ₘ Γ₀ ∨ Z ∈ Δ₀) ∨ d₁.Occurs Z
  | _, _, .andR X Y Γ₀ Δ₀ d₁ d₂ =>
    (Z ∈ Γ₀ ∨ Z ∈ X.and Y ::ₘ Δ₀) ∨ d₁.Occurs Z ∨ d₂.Occurs Z
  | _, _, .orL X Y Γ₀ Δ₀ d₁ d₂ =>
    (Z ∈ X.or Y ::ₘ Γ₀ ∨ Z ∈ Δ₀) ∨ d₁.Occurs Z ∨ d₂.Occurs Z
  | _, _, .orR X Y Γ₀ Δ₀ d₁ =>
    (Z ∈ Γ₀ ∨ Z ∈ X.or Y ::ₘ Δ₀) ∨ d₁.Occurs Z
  | _, _, .matImpL A B Γ₀ Δ₀ d₁ d₂ =>
    (Z ∈ SeqForm.matImp A B ::ₘ Γ₀ ∨ Z ∈ Δ₀) ∨ d₁.Occurs Z ∨ d₂.Occurs Z
  | _, _, .matImpR A B Γ₀ Δ₀ d₁ =>
    (Z ∈ Γ₀ ∨ Z ∈ SeqForm.matImp A B ::ₘ Δ₀) ∨ d₁.Occurs Z
  | _, _, .impLR C D A B Γ₀ Δ₀ d₁ =>
    (Z ∈ SeqForm.imp C D ::ₘ Γ₀ ∨ Z ∈ SeqForm.imp A B ::ₘ Δ₀) ∨ d₁.Occurs Z
  | _, _, .impR A B Γ₀ Δ₀ d₁ =>
    (Z ∈ Γ₀ ∨ Z ∈ SeqForm.imp A B ::ₘ Δ₀) ∨ d₁.Occurs Z

/-- Every formula occurring in the root sequent of `d` occurs in `d`. -/
theorem occurs_of_mem_root {Γ Δ : Multiset (SeqForm V)} (d : GWFDeriv Γ Δ) {Z : SeqForm V}
    (hZ : Z ∈ Γ ∨ Z ∈ Δ) : d.Occurs Z := by
  cases d
  · exact hZ
  · exact hZ
  all_goals exact Or.inl hZ

/-- Extended subformula property for $\mathsf{GWF_{N_2}}$: every formula `Z` occurring in a
derivation `d : GWFDeriv Γ Δ` belongs to `Y.extSubformulas` for some formula `Y` in the root
sequent `Γ ⇒ Δ`. -/
theorem extSubformula_property {Γ Δ : Multiset (SeqForm V)} (d : GWFDeriv Γ Δ) {Z : SeqForm V}
    (hZ : d.Occurs Z) : ∃ Y : SeqForm V, (Y ∈ Γ ∨ Y ∈ Δ) ∧ Z ∈ Y.extSubformulas := by
  induction d with
  | id p Γ₀ Δ₀ =>
    exact ⟨Z, hZ, SeqForm.self_mem_extSubformulas Z⟩
  | botL Γ₀ Δ₀ =>
    exact ⟨Z, hZ, SeqForm.self_mem_extSubformulas Z⟩
  | andL X Y Γ₀ Δ₀ d₁ ih =>
    rcases hZ with hroot | hd₁
    · exact ⟨Z, hroot, SeqForm.self_mem_extSubformulas Z⟩
    · obtain ⟨W, hW, hZW⟩ := ih hd₁
      rcases hW with hWL | hWR
      · simp only [Multiset.mem_cons] at hWL
        rcases hWL with hW1 | hW2 | hΓ₀
        · exact ⟨X.and Y, Or.inl (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨X.and Y, Or.inl (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW2 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inl (Multiset.mem_cons.mpr (Or.inr hΓ₀)), hZW⟩
      · exact ⟨W, Or.inr hWR, hZW⟩
  | andR X Y Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    rcases hZ with hroot | hd₁ | hd₂
    · exact ⟨Z, hroot, SeqForm.self_mem_extSubformulas Z⟩
    · obtain ⟨W, hW, hZW⟩ := ih₁ hd₁
      rcases hW with hWL | hWR
      · exact ⟨W, Or.inl hWL, hZW⟩
      · rcases Multiset.mem_cons.mp hWR with hW1 | hΔ₀
        · exact ⟨X.and Y, Or.inr (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inr (Multiset.mem_cons.mpr (Or.inr hΔ₀)), hZW⟩
    · obtain ⟨W, hW, hZW⟩ := ih₂ hd₂
      rcases hW with hWL | hWR
      · exact ⟨W, Or.inl hWL, hZW⟩
      · rcases Multiset.mem_cons.mp hWR with hW1 | hΔ₀
        · exact ⟨X.and Y, Or.inr (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inr (Multiset.mem_cons.mpr (Or.inr hΔ₀)), hZW⟩
  | orL X Y Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    rcases hZ with hroot | hd₁ | hd₂
    · exact ⟨Z, hroot, SeqForm.self_mem_extSubformulas Z⟩
    · obtain ⟨W, hW, hZW⟩ := ih₁ hd₁
      rcases hW with hWL | hWR
      · rcases Multiset.mem_cons.mp hWL with hW1 | hΓ₀
        · exact ⟨X.or Y, Or.inl (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inl (Multiset.mem_cons.mpr (Or.inr hΓ₀)), hZW⟩
      · exact ⟨W, Or.inr hWR, hZW⟩
    · obtain ⟨W, hW, hZW⟩ := ih₂ hd₂
      rcases hW with hWL | hWR
      · rcases Multiset.mem_cons.mp hWL with hW1 | hΓ₀
        · exact ⟨X.or Y, Or.inl (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inl (Multiset.mem_cons.mpr (Or.inr hΓ₀)), hZW⟩
      · exact ⟨W, Or.inr hWR, hZW⟩
  | orR X Y Γ₀ Δ₀ d₁ ih =>
    rcases hZ with hroot | hd₁
    · exact ⟨Z, hroot, SeqForm.self_mem_extSubformulas Z⟩
    · obtain ⟨W, hW, hZW⟩ := ih hd₁
      rcases hW with hWL | hWR
      · exact ⟨W, Or.inl hWL, hZW⟩
      · simp only [Multiset.mem_cons] at hWR
        rcases hWR with hW1 | hW2 | hΔ₀
        · exact ⟨X.or Y, Or.inr (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨X.or Y, Or.inr (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW2 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inr (Multiset.mem_cons.mpr (Or.inr hΔ₀)), hZW⟩
  | matImpL A B Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    rcases hZ with hroot | hd₁ | hd₂
    · exact ⟨Z, hroot, SeqForm.self_mem_extSubformulas Z⟩
    · obtain ⟨W, hW, hZW⟩ := ih₁ hd₁
      rcases hW with hWL | hWR
      · exact ⟨W, Or.inl (Multiset.mem_cons.mpr (Or.inr hWL)), hZW⟩
      · rcases Multiset.mem_cons.mp hWR with hW1 | hΔ₀
        · exact ⟨SeqForm.matImp A B, Or.inl (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inr hΔ₀, hZW⟩
    · obtain ⟨W, hW, hZW⟩ := ih₂ hd₂
      rcases hW with hWL | hWR
      · rcases Multiset.mem_cons.mp hWL with hW1 | hΓ₀
        · exact ⟨SeqForm.matImp A B, Or.inl (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inl (Multiset.mem_cons.mpr (Or.inr hΓ₀)), hZW⟩
      · exact ⟨W, Or.inr hWR, hZW⟩
  | matImpR A B Γ₀ Δ₀ d₁ ih =>
    rcases hZ with hroot | hd₁
    · exact ⟨Z, hroot, SeqForm.self_mem_extSubformulas Z⟩
    · obtain ⟨W, hW, hZW⟩ := ih hd₁
      rcases hW with hWL | hWR
      · rcases Multiset.mem_cons.mp hWL with hW1 | hΓ₀
        · exact ⟨SeqForm.matImp A B, Or.inr (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inl hΓ₀, hZW⟩
      · rcases Multiset.mem_cons.mp hWR with hW1 | hΔ₀
        · exact ⟨SeqForm.matImp A B, Or.inr (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact ⟨W, Or.inr (Multiset.mem_cons.mpr (Or.inr hΔ₀)), hZW⟩
  | impLR C D A B Γ₀ Δ₀ d₁ ih =>
    rcases hZ with hroot | hd₁
    · exact ⟨Z, hroot, SeqForm.self_mem_extSubformulas Z⟩
    · obtain ⟨W, hW, hZW⟩ := ih hd₁
      rcases hW with hWL | hWR
      · rcases Multiset.mem_cons.mp hWL with hW1 | hWL'
        · exact ⟨SeqForm.imp C D, Or.inl (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · rcases Multiset.mem_cons.mp hWL' with hW2 | hfalse
          · exact ⟨SeqForm.imp A B, Or.inr (Multiset.mem_cons_self _ _),
              SeqForm.extSubformulas_trans (hW2 ▸ hZW) (by simp)⟩
          · exact False.elim (Multiset.notMem_zero W hfalse)
      · rcases Multiset.mem_cons.mp hWR with hW1 | hfalse
        · exact ⟨SeqForm.imp A B, Or.inr (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact False.elim (Multiset.notMem_zero W hfalse)
  | impR A B Γ₀ Δ₀ d₁ ih =>
    rcases hZ with hroot | hd₁
    · exact ⟨Z, hroot, SeqForm.self_mem_extSubformulas Z⟩
    · obtain ⟨W, hW, hZW⟩ := ih hd₁
      rcases hW with hWL | hWR
      · rcases Multiset.mem_cons.mp hWL with hW1 | hfalse
        · exact ⟨SeqForm.imp A B, Or.inr (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact False.elim (Multiset.notMem_zero W hfalse)
      · rcases Multiset.mem_cons.mp hWR with hW1 | hfalse
        · exact ⟨SeqForm.imp A B, Or.inr (Multiset.mem_cons_self _ _),
            SeqForm.extSubformulas_trans (hW1 ▸ hZW) (by simp)⟩
        · exact False.elim (Multiset.notMem_zero W hfalse)

/-- Predicate stating that the right material implication rule $(R_\supset)$ is applied at least
once in the $\mathsf{GWF_{N_2}}$ derivation tree `d`. -/
def UsesMatImpR : ∀ {Γ Δ : Multiset (SeqForm V)}, GWFDeriv Γ Δ → Prop
  | _, _, .id _ _ _ => False
  | _, _, .botL _ _ => False
  | _, _, .andL _ _ _ _ d₁ => d₁.UsesMatImpR
  | _, _, .andR _ _ _ _ d₁ d₂ => d₁.UsesMatImpR ∨ d₂.UsesMatImpR
  | _, _, .orL _ _ _ _ d₁ d₂ => d₁.UsesMatImpR ∨ d₂.UsesMatImpR
  | _, _, .orR _ _ _ _ d₁ => d₁.UsesMatImpR
  | _, _, .matImpL _ _ _ _ d₁ d₂ => d₁.UsesMatImpR ∨ d₂.UsesMatImpR
  | _, _, .matImpR _ _ _ _ _ => True
  | _, _, .impLR _ _ _ _ _ _ d₁ => d₁.UsesMatImpR
  | _, _, .impR _ _ _ _ d₁ => d₁.UsesMatImpR

/-- Absence of $(R_\supset)$ applications when the succedent consists exclusively of base
formulas in $\mathsf{Frm}$: if `∀ Y ∈ Δ, Y.IsFrm`, then `¬ d.UsesMatImpR`. -/
theorem not_usesMatImpR_of_forall_isFrm {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) (hΔ : ∀ Y ∈ Δ, Y.IsFrm) : ¬ d.UsesMatImpR := by
  induction d with
  | id _ _ _ => exact False.elim
  | botL _ _ => exact False.elim
  | andL _ _ _ _ _ ih => exact ih hΔ
  | andR X Y _ Δ₀ _ _ ih₁ ih₂ =>
    have hXY : (X.and Y).IsFrm := hΔ (X.and Y) (Multiset.mem_cons_self _ _)
    rw [SeqForm.isFrm_and] at hXY
    have hΔ₀ : ∀ Z ∈ Δ₀, Z.IsFrm := fun Z hZ ↦ hΔ Z (Multiset.mem_cons.mpr (Or.inr hZ))
    rintro (h | h)
    · exact ih₁ (fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim
        (fun hEq ↦ hEq ▸ hXY.1) (fun hmem ↦ hΔ₀ Z hmem)) h
    · exact ih₂ (fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim
        (fun hEq ↦ hEq ▸ hXY.2) (fun hmem ↦ hΔ₀ Z hmem)) h
  | orL _ _ _ _ _ _ ih₁ ih₂ =>
    rintro (h | h)
    · exact ih₁ hΔ h
    · exact ih₂ hΔ h
  | orR X Y _ Δ₀ _ ih =>
    have hXY : (X.or Y).IsFrm := hΔ (X.or Y) (Multiset.mem_cons_self _ _)
    rw [SeqForm.isFrm_or] at hXY
    have hΔ₀ : ∀ Z ∈ Δ₀, Z.IsFrm := fun Z hZ ↦ hΔ Z (Multiset.mem_cons.mpr (Or.inr hZ))
    exact ih (fun Z hZ ↦ by
      simp only [Multiset.mem_cons] at hZ
      rcases hZ with rfl | rfl | hmem
      · exact hXY.1
      · exact hXY.2
      · exact hΔ₀ Z hmem)
  | matImpL A B _ _ _ _ ih₁ ih₂ =>
    rintro (h | h)
    · exact ih₁ (fun Z hZ ↦ (Multiset.mem_cons.mp hZ).elim
        (fun hEq ↦ hEq ▸ SeqForm.isFrm_toSeqForm A)
        (fun hmem ↦ hΔ Z hmem)) h
    · exact ih₂ hΔ h
  | matImpR A B _ _ _ =>
    exact fun _ ↦ SeqForm.not_isFrm_matImp A B
      (hΔ (SeqForm.matImp A B) (Multiset.mem_cons_self _ _))
  | impLR _ _ _ B _ _ _ ih =>
    exact ih (fun Z hZ ↦ by
      rw [Multiset.mem_cons] at hZ
      rcases hZ with rfl | hfalse
      · exact SeqForm.isFrm_toSeqForm B
      · exact False.elim (Multiset.notMem_zero Z hfalse))
  | impR _ B _ _ _ ih =>
    exact ih (fun Z hZ ↦ by
      rw [Multiset.mem_cons] at hZ
      rcases hZ with rfl | hfalse
      · exact SeqForm.isFrm_toSeqForm B
      · exact False.elim (Multiset.notMem_zero Z hfalse))

end GWFDeriv

/-! ### Equivalence of $\mathsf{WF_{N_2}}$ and $\mathsf{GWF_{N_2}}$ -/

namespace WFForm

variable {V : Type u}

/-- Finite conjunction of a multiset of $\mathsf{WF_{N_2}}$ formulas. -/
noncomputable def conjMultiset (Γ : Multiset (WFForm V)) : WFForm V :=
  conjList Γ.toList

/-- Definitional expansion of `WFForm.conjMultiset`. -/
lemma conjMultiset_def (Γ : Multiset (WFForm V)) :
    WFForm.conjMultiset Γ = conjList Γ.toList := rfl

/-- Finite disjunction of a multiset of $\mathsf{WF_{N_2}}$ formulas. -/
noncomputable def disjMultiset (Δ : Multiset (WFForm V)) : WFForm V :=
  disjList Δ.toList

/-- Definitional expansion of `WFForm.disjMultiset`. -/
lemma disjMultiset_def (Δ : Multiset (WFForm V)) :
    WFForm.disjMultiset Δ = disjList Δ.toList := rfl

end WFForm

namespace WFProves

variable {V : Type u}

/-- Projection from a multiset conjunction `WFForm.conjMultiset Γ` to any member `A ∈ Γ`. -/
theorem conjMultiset_imp_mem {Γ : Multiset (WFForm V)} {A : WFForm V} (h : A ∈ Γ) :
    WFProves ((WFForm.conjMultiset Γ).imp A) :=
  conjList_imp_mem (Multiset.mem_toList.mpr h)

/-- Injection from any member `A ∈ Δ` into a multiset disjunction `WFForm.disjMultiset Δ`. -/
theorem imp_disjMultiset_of_mem {Δ : Multiset (WFForm V)} {A : WFForm V} (h : A ∈ Δ) :
    WFProves (A.imp (WFForm.disjMultiset Δ)) :=
  imp_disjList_of_mem (Multiset.mem_toList.mpr h)

/-- Introduction of a multiset conjunction on the right of an implication: if
$\vdash A \rightarrow B$ for all $B \in \Gamma$, then $\vdash A \rightarrow \bigwedge \Gamma$. -/
theorem imp_conjMultiset (A : WFForm V) (Γ : Multiset (WFForm V))
    (h : ∀ B ∈ Γ, WFProves (A.imp B)) :
    WFProves (A.imp (WFForm.conjMultiset Γ)) :=
  imp_conjList A Γ.toList (fun B hB ↦ h B (Multiset.mem_toList.mp hB))

/-- Elimination of a multiset disjunction on the left of an implication: if
$\vdash A \rightarrow C$ for all $A \in \Delta$, then $\vdash \bigvee \Delta \rightarrow C$. -/
theorem disjMultiset_imp (Δ : Multiset (WFForm V)) (C : WFForm V)
    (h : ∀ A ∈ Δ, WFProves (A.imp C)) :
    WFProves ((WFForm.disjMultiset Δ).imp C) :=
  disjList_imp Δ.toList C (fun A hA ↦ h A (Multiset.mem_toList.mp hA))

/-- Inclusion monotonicity for multiset conjunctions: if every member of $\Gamma_1$ belongs to
$\Gamma_2$, then $\vdash \bigwedge \Gamma_2 \rightarrow \bigwedge \Gamma_1$. -/
theorem conjMultiset_imp_of_subset {Γ₁ Γ₂ : Multiset (WFForm V)} (h : ∀ A ∈ Γ₁, A ∈ Γ₂) :
    WFProves ((WFForm.conjMultiset Γ₂).imp (WFForm.conjMultiset Γ₁)) :=
  imp_conjMultiset (WFForm.conjMultiset Γ₂) Γ₁ (fun A hA ↦ conjMultiset_imp_mem (h A hA))

/-- Inclusion monotonicity for multiset disjunctions: if every member of $\Delta_1$ belongs to
$\Delta_2$, then $\vdash \bigvee \Delta_1 \rightarrow \bigvee \Delta_2$. -/
theorem disjMultiset_imp_of_subset {Δ₁ Δ₂ : Multiset (WFForm V)} (h : ∀ A ∈ Δ₁, A ∈ Δ₂) :
    WFProves ((WFForm.disjMultiset Δ₁).imp (WFForm.disjMultiset Δ₂)) :=
  disjMultiset_imp Δ₁ (WFForm.disjMultiset Δ₂) (fun A hA ↦ imp_disjMultiset_of_mem (h A hA))

/-- Folding a formula into `WFForm.conjMultiset`: $\vdash (A \wedge \bigwedge \Gamma)
\rightarrow \bigwedge (A :: \Gamma)$. -/
theorem conjMultiset_cons (A : WFForm V) (Γ : Multiset (WFForm V)) :
    WFProves ((A.and (WFForm.conjMultiset Γ)).imp (WFForm.conjMultiset (A ::ₘ Γ))) :=
  imp_conjMultiset (A.and (WFForm.conjMultiset Γ)) (A ::ₘ Γ) (fun _ hB ↦
    (Multiset.mem_cons.mp hB).elim
      (fun hEq ↦ hEq ▸ and_elim_left A (WFForm.conjMultiset Γ))
      (fun hΓ ↦ (and_elim_right A (WFForm.conjMultiset Γ)).imp_trans
        (conjMultiset_imp_mem hΓ)))

/-- Unfolding a formula from `WFForm.conjMultiset`: $\vdash \bigwedge (A :: \Gamma) \rightarrow
(A \wedge \bigwedge \Gamma)$. -/
theorem conjMultiset_cons_inv (A : WFForm V) (Γ : Multiset (WFForm V)) :
    WFProves ((WFForm.conjMultiset (A ::ₘ Γ)).imp (A.and (WFForm.conjMultiset Γ))) :=
  imp_and (conjMultiset_imp_mem (Multiset.mem_cons_self A Γ))
    (conjMultiset_imp_of_subset (fun _ hB ↦ Multiset.mem_cons.mpr (Or.inr hB)))

/-- Folding a formula into `WFForm.disjMultiset`: $\vdash (A \vee \bigvee \Delta) \rightarrow
\bigvee (A :: \Delta)$. -/
theorem disjMultiset_cons (A : WFForm V) (Δ : Multiset (WFForm V)) :
    WFProves ((A.or (WFForm.disjMultiset Δ)).imp (WFForm.disjMultiset (A ::ₘ Δ))) :=
  or_imp (imp_disjMultiset_of_mem (Multiset.mem_cons_self A Δ))
    (disjMultiset_imp_of_subset (fun _ hB ↦ Multiset.mem_cons.mpr (Or.inr hB)))

/-- Unfolding a formula from `WFForm.disjMultiset`: $\vdash \bigvee (A :: \Delta) \rightarrow
(A \vee \bigvee \Delta)$. -/
theorem disjMultiset_cons_inv (A : WFForm V) (Δ : Multiset (WFForm V)) :
    WFProves ((WFForm.disjMultiset (A ::ₘ Δ)).imp (A.or (WFForm.disjMultiset Δ))) :=
  disjMultiset_imp (A ::ₘ Δ) (A.or (WFForm.disjMultiset Δ)) (fun _ hB ↦
    (Multiset.mem_cons.mp hB).elim
      (fun hEq ↦ hEq ▸ or_intro_left A (WFForm.disjMultiset Δ))
      (fun hΔ ↦ (imp_disjMultiset_of_mem hΔ).imp_trans
        (or_intro_right A (WFForm.disjMultiset Δ))))

end WFProves

/-- Equivalence between implicational provability from a multiset conjunction
`WFForm.conjMultiset (l : Multiset (WFForm V))` and from `WFForm.conjList l`. -/
theorem wfProves_conjMultiset_imp_iff {V : Type u} (l : List (WFForm V)) (C : WFForm V) :
    WFProves ((WFForm.conjMultiset (l : Multiset (WFForm V))).imp C) ↔
      WFProves ((WFForm.conjList l).imp C) := by
  have h1 : WFProves ((WFForm.conjList l).imp
      (WFForm.conjMultiset (l : Multiset (WFForm V)))) :=
    WFProves.imp_conjMultiset (WFForm.conjList l) (l : Multiset (WFForm V))
      (fun A hA ↦ WFProves.conjList_imp_mem (Multiset.mem_coe.mp hA))
  have h2 : WFProves ((WFForm.conjMultiset (l : Multiset (WFForm V))).imp
      (WFForm.conjList l)) :=
    WFProves.imp_conjList (WFForm.conjMultiset (l : Multiset (WFForm V))) l
      (fun A hA ↦ WFProves.conjMultiset_imp_mem (Multiset.mem_coe.mpr hA))
  exact ⟨fun h ↦ h1.imp_trans h, fun h ↦ h2.imp_trans h⟩

/-- Equivalence between implicational provability into a multiset disjunction
`WFForm.disjMultiset (l : Multiset (WFForm V))` and into `WFForm.disjList l`. -/
theorem wfProves_imp_disjMultiset_iff {V : Type u} (C : WFForm V) (l : List (WFForm V)) :
    WFProves (C.imp (WFForm.disjMultiset (l : Multiset (WFForm V)))) ↔
      WFProves (C.imp (WFForm.disjList l)) := by
  have h1 : WFProves ((WFForm.disjMultiset (l : Multiset (WFForm V))).imp
      (WFForm.disjList l)) :=
    WFProves.disjMultiset_imp (l : Multiset (WFForm V)) (WFForm.disjList l)
      (fun A hA ↦ WFProves.imp_disjList_of_mem (Multiset.mem_coe.mp hA))
  have h2 : WFProves ((WFForm.disjList l).imp
      (WFForm.disjMultiset (l : Multiset (WFForm V)))) :=
    WFProves.disjList_imp l (WFForm.disjMultiset (l : Multiset (WFForm V)))
      (fun A hA ↦ WFProves.imp_disjMultiset_of_mem (Multiset.mem_coe.mpr hA))
  exact ⟨fun h ↦ h.imp_trans h1, fun h ↦ h.imp_trans h2⟩

private theorem gwfProves_isWFAxiom {V : Type u} {A : WFForm V} (h : IsWFAxiom A) :
    GWFProves (∅ : Multiset (SeqForm V)) (A.toSeqForm ::ₘ ∅) := by
  rcases h with ⟨B, C, rfl⟩ | ⟨B, C, rfl⟩ | ⟨B, C, rfl⟩ | ⟨B, C, rfl⟩ |
    ⟨B, C, D, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩
  · exact ⟨.impR B (B.or C) ∅ ∅ (.orR B.toSeqForm C.toSeqForm _ ∅
      (GWFDeriv.idGeneral B.toSeqForm ∅ (C.toSeqForm ::ₘ ∅)))⟩
  · exact ⟨.impR C (B.or C) ∅ ∅ (.orR B.toSeqForm C.toSeqForm _ ∅
      ((GWFDeriv.idGeneral C.toSeqForm ∅ (B.toSeqForm ::ₘ ∅)).cast
        rfl (Multiset.cons_swap C.toSeqForm B.toSeqForm ∅)))⟩
  · exact ⟨.impR (B.and C) B ∅ ∅ (.andL B.toSeqForm C.toSeqForm ∅ _
      (GWFDeriv.idGeneral B.toSeqForm (C.toSeqForm ::ₘ ∅) ∅))⟩
  · exact ⟨.impR (B.and C) C ∅ ∅ (.andL B.toSeqForm C.toSeqForm ∅ _
      ((GWFDeriv.idGeneral C.toSeqForm (B.toSeqForm ::ₘ ∅) ∅).cast
        (Multiset.cons_swap C.toSeqForm B.toSeqForm ∅) rfl))⟩
  · have dB : GWFDeriv (B.toSeqForm ::ₘ C.toSeqForm ::ₘ ∅)
        ((B.and C).toSeqForm ::ₘ (B.and D).toSeqForm ::ₘ ∅) :=
      .andR B.toSeqForm C.toSeqForm _ _
        (GWFDeriv.idGeneral B.toSeqForm (C.toSeqForm ::ₘ ∅) _)
        ((GWFDeriv.idGeneral C.toSeqForm (B.toSeqForm ::ₘ ∅) _).cast
          (Multiset.cons_swap C.toSeqForm B.toSeqForm ∅) rfl)
    have dC : GWFDeriv (B.toSeqForm ::ₘ D.toSeqForm ::ₘ ∅)
        ((B.and C).toSeqForm ::ₘ (B.and D).toSeqForm ::ₘ ∅) :=
      (GWFDeriv.andR B.toSeqForm D.toSeqForm _ ((B.and C).toSeqForm ::ₘ ∅)
        (GWFDeriv.idGeneral B.toSeqForm (D.toSeqForm ::ₘ ∅) ((B.and C).toSeqForm ::ₘ ∅))
        ((GWFDeriv.idGeneral D.toSeqForm (B.toSeqForm ::ₘ ∅)
          ((B.and C).toSeqForm ::ₘ ∅)).cast
          (Multiset.cons_swap D.toSeqForm B.toSeqForm ∅) rfl)).cast
        rfl (Multiset.cons_swap (B.and D).toSeqForm (B.and C).toSeqForm ∅)
    have dOr : GWFDeriv ((C.or D).toSeqForm ::ₘ B.toSeqForm ::ₘ ∅)
        ((B.and C).toSeqForm ::ₘ (B.and D).toSeqForm ::ₘ ∅) :=
      .orL C.toSeqForm D.toSeqForm (B.toSeqForm ::ₘ ∅) _
        (dB.cast (Multiset.cons_swap B.toSeqForm C.toSeqForm ∅) rfl)
        (dC.cast (Multiset.cons_swap B.toSeqForm D.toSeqForm ∅) rfl)
    exact ⟨.impR (B.and (C.or D)) ((B.and C).or (B.and D)) ∅ ∅
      (.orR (B.and C).toSeqForm (B.and D).toSeqForm _ ∅
        (.andL B.toSeqForm (C.or D).toSeqForm ∅ _
          (dOr.cast (Multiset.cons_swap (C.or D).toSeqForm B.toSeqForm ∅) rfl)))⟩
  · exact ⟨.impR B B ∅ ∅ (GWFDeriv.idGeneral B.toSeqForm ∅ ∅)⟩
  · exact ⟨.impR .bot B ∅ ∅ (.botL ∅ (B.toSeqForm ::ₘ ∅))⟩

private theorem gwfProves_of_wfDerives_empty {V : Type u} {Γ : Set (WFForm V)}
    {A : WFForm V} (h : WFDerives Γ A) :
    Γ = ∅ → GWFProves (∅ : Multiset (SeqForm V)) (A.toSeqForm ::ₘ ∅) := by
  induction h with
  | mem hmem => intro hΓ; subst hΓ; exact False.elim hmem
  | ax hAx => intro _; exact gwfProves_isWFAxiom hAx
  | mp _ _ ih1 ih2 =>
    intro hΓ; obtain ⟨d1⟩ := ih1 hΓ; obtain ⟨d2⟩ := ih2 rfl
    obtain ⟨d2', _⟩ := d2.invImpR_empty; exact d1.cut_singleton _ d2'
  | af _ ih1 => intro _; obtain ⟨d1⟩ := ih1 rfl; exact ⟨.impR _ _ ∅ ∅ (d1.weakenL _)⟩
  | imp_trans _ _ ih1 ih2 =>
    intro _; obtain ⟨d1⟩ := ih1 rfl; obtain ⟨d2⟩ := ih2 rfl
    obtain ⟨d1', _⟩ := d1.invImpR_empty; obtain ⟨d2', _⟩ := d2.invImpR_empty
    obtain ⟨d3⟩ := d1'.cut_singleton _ d2'; exact ⟨.impR _ _ ∅ ∅ d3⟩
  | imp_and _ _ ih1 ih2 =>
    intro _; obtain ⟨d1⟩ := ih1 rfl; obtain ⟨d2⟩ := ih2 rfl
    obtain ⟨d1', _⟩ := d1.invImpR_empty; obtain ⟨d2', _⟩ := d2.invImpR_empty
    exact ⟨.impR _ _ ∅ ∅ (.andR _ _ _ ∅ d1' d2')⟩
  | or_imp _ _ ih1 ih2 =>
    intro _; obtain ⟨d1⟩ := ih1 rfl; obtain ⟨d2⟩ := ih2 rfl
    obtain ⟨d1', _⟩ := d1.invImpR_empty; obtain ⟨d2', _⟩ := d2.invImpR_empty
    exact ⟨.impR _ _ ∅ ∅ (.orL _ _ ∅ _ d1' d2')⟩
  | and_intro _ _ ih1 ih2 =>
    intro hΓ; obtain ⟨d1⟩ := ih1 hΓ; obtain ⟨d2⟩ := ih2 hΓ
    exact ⟨.andR _ _ ∅ ∅ d1 d2⟩
  | @ruleN2 A B C D _ _ ih1 ih2 =>
    intro _; obtain ⟨d1⟩ := ih1 rfl; obtain ⟨d2⟩ := ih2 rfl
    obtain ⟨d1', _⟩ := d1.invImpR_empty; obtain ⟨d1'', _⟩ := d1'.invOrR
    obtain ⟨d2', _⟩ := d2.invImpR_empty; obtain ⟨d2'', _⟩ := d2'.invAndL
    have dMat : GWFDeriv (SeqForm.matImp A B ::ₘ C.toSeqForm ::ₘ ∅) (D.toSeqForm ::ₘ ∅) :=
      .matImpL A B (C.toSeqForm ::ₘ ∅) (D.toSeqForm ::ₘ ∅)
        d1'' (d2''.cast (Multiset.cons_swap C.toSeqForm B.toSeqForm ∅) rfl)
    exact ⟨.impR (A.imp B) (C.imp D) ∅ ∅ (.impLR A B C D ∅ ∅ dMat)⟩

/-- Every theorem of $\mathsf{WF_{N_2}}$ is derivable with empty antecedent in
$\mathsf{GWF_{N_2}}$: if $\vdash_{\mathsf{WF_{N_2}}} A$, then $\vdash \Rightarrow A$. -/
theorem gwfProves_of_wfProves {V : Type u} {A : WFForm V} (h : WFProves A) :
    GWFProves (∅ : Multiset (SeqForm V)) (A.toSeqForm ::ₘ ∅) :=
  gwfProves_of_wfDerives_empty h rfl

private theorem gwfProves_conjList_left {V : Type u} (Γ : List (WFForm V)) :
    GWFProves ((Γ : Multiset (WFForm V)).map WFForm.toSeqForm)
      ((WFForm.conjList Γ).toSeqForm ::ₘ ∅) := by
  induction Γ with
  | nil =>
    exact ⟨.impR .bot .bot ∅ ∅ (GWFDeriv.idGeneral .bot ∅ ∅)⟩
  | cons A tl ih =>
    cases tl with
    | nil =>
      exact ⟨GWFDeriv.idGeneral A.toSeqForm ∅ ∅⟩
    | cons B tl' =>
      obtain ⟨d⟩ := ih
      have hmap : (((A :: B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map
          WFForm.toSeqForm) =
          A.toSeqForm ::ₘ (((B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map
            WFForm.toSeqForm) := by
        simp
      have d1 : GWFDeriv (((A :: B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map
          WFForm.toSeqForm) (A.toSeqForm ::ₘ ∅) :=
        (GWFDeriv.idGeneral A.toSeqForm
          (((B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map WFForm.toSeqForm) ∅).cast
          hmap.symm rfl
      have d2 : GWFDeriv (((A :: B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map
          WFForm.toSeqForm) ((WFForm.conjList (B :: tl')).toSeqForm ::ₘ ∅) :=
        (d.weakenL A.toSeqForm).cast hmap.symm rfl
      exact ⟨.andR A.toSeqForm (WFForm.conjList (B :: tl')).toSeqForm _ ∅ d1 d2⟩

private theorem gwfProves_disjList_right {V : Type u} (Δ : List (WFForm V)) :
    GWFProves ((WFForm.disjList Δ).toSeqForm ::ₘ ∅)
      ((Δ : Multiset (WFForm V)).map WFForm.toSeqForm) := by
  induction Δ with
  | nil =>
    exact ⟨.botL ∅ ∅⟩
  | cons A tl ih =>
    cases tl with
    | nil =>
      exact ⟨GWFDeriv.idGeneral A.toSeqForm ∅ ∅⟩
    | cons B tl' =>
      obtain ⟨d⟩ := ih
      have hmap : (((A :: B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map
          WFForm.toSeqForm) =
          A.toSeqForm ::ₘ (((B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map
            WFForm.toSeqForm) := by
        simp
      have d1 : GWFDeriv (A.toSeqForm ::ₘ ∅)
          (((A :: B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map
            WFForm.toSeqForm) :=
        (GWFDeriv.idGeneral A.toSeqForm ∅
          (((B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map WFForm.toSeqForm)).cast
          rfl hmap.symm
      have d2 : GWFDeriv ((WFForm.disjList (B :: tl')).toSeqForm ::ₘ ∅)
          (((A :: B :: tl' : List (WFForm V)) : Multiset (WFForm V)).map
            WFForm.toSeqForm) :=
        (d.weakenR A.toSeqForm).cast rfl hmap.symm
      exact ⟨.orL A.toSeqForm (WFForm.disjList (B :: tl')).toSeqForm ∅ _ d1 d2⟩

/-- Soundness direction of the Hilbert–sequent correspondence for lists of $\mathsf{Frm}$ formulas:
if $\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow \bigvee \Delta$, then
$\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$. -/
theorem gwfProves_of_wfProves_conjList_imp_disjList {V : Type u}
    (Γ Δ : List (WFForm V))
    (h : WFProves ((WFForm.conjList Γ).imp (WFForm.disjList Δ))) :
    GWFProves ((Γ : Multiset (WFForm V)).map WFForm.toSeqForm)
      ((Δ : Multiset (WFForm V)).map WFForm.toSeqForm) := by
  obtain ⟨dImp⟩ := gwfProves_of_wfProves h
  obtain ⟨dBody, _⟩ := dImp.invImpR_empty
  exact (gwfProves_conjList_left Γ).cut_singleton _
    (GWFProves.cut_singleton _ ⟨dBody⟩ (gwfProves_disjList_right Δ))

/-- Soundness direction of the Hilbert–sequent correspondence for finite multisets of
$\mathsf{Frm}$ formulas: if $\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow
\bigvee \Delta$, then $\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$. -/
theorem gwfProves_of_wfProves_conjMultiset_imp_disjMultiset {V : Type u}
    (Γ Δ : Multiset (WFForm V))
    (h : WFProves ((WFForm.conjMultiset Γ).imp (WFForm.disjMultiset Δ))) :
    GWFProves (Γ.map WFForm.toSeqForm) (Δ.map WFForm.toSeqForm) := by
  have h1 := gwfProves_of_wfProves_conjList_imp_disjList Γ.toList Δ.toList h
  simpa only [Multiset.coe_toList] using h1

/-- Soundness direction of the Hilbert–sequent correspondence for finite sets of $\mathsf{Frm}$
formulas: if $\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow \bigvee \Delta$, then
$\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$. -/
theorem gwfProves_of_wfProves_conjFinset_imp_disjFinset {V : Type u}
    (Γ Δ : Finset (WFForm V))
    (h : WFProves ((WFForm.conjMultiset Γ.val).imp (WFForm.disjMultiset Δ.val))) :
    GWFProves (Γ.val.map WFForm.toSeqForm) (Δ.val.map WFForm.toSeqForm) :=
  gwfProves_of_wfProves_conjMultiset_imp_disjMultiset Γ.val Δ.val h

private lemma exists_cons_of_map_eq_cons {V : Type u} {Γ : Multiset (WFForm V)}
    {X : SeqForm V} {Γ₁ : Multiset (SeqForm V)} (h : X ::ₘ Γ₁ = Γ.map WFForm.toSeqForm) :
    ∃ A : WFForm V, ∃ Γ' : Multiset (WFForm V),
      Γ = A ::ₘ Γ' ∧ A.toSeqForm = X ∧ Γ₁ = Γ'.map WFForm.toSeqForm := by
  obtain ⟨A, hAΓ, rfl⟩ := Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self X Γ₁)
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hAΓ
  rw [Multiset.map_cons, Multiset.cons_inj_right] at h
  exact ⟨A, Γ', rfl, rfl, h⟩

private theorem WFProves.imp_and_or {V : Type u} {C A B D : WFForm V}
    (h1 : WFProves (C.imp (A.or D))) (h2 : WFProves (C.imp (B.or D))) :
    WFProves (C.imp ((A.and B).or D)) := by
  have hstep1 : WFProves (((A.or D).and B).imp ((A.and B).or D)) :=
    ((and_comm (A.or D) B).imp_trans (and_or_distrib B A D)).imp_trans
      (disj_imp_disj (and_comm B A) (and_elim_right B D))
  have hstep2 : WFProves (((A.or D).and D).imp ((A.and B).or D)) :=
    (and_elim_right (A.or D) D).imp_trans (or_intro_right (A.and B) D)
  exact (imp_and h1 h2).imp_trans
    ((and_or_distrib (A.or D) B D).imp_trans (or_imp hstep1 hstep2))

private theorem WFProves.or_and_imp {V : Type u} {A B C D : WFForm V}
    (h1 : WFProves ((A.and C).imp D)) (h2 : WFProves ((B.and C).imp D)) :
    WFProves (((A.or B).and C).imp D) :=
  ((and_comm (A.or B) C).imp_trans (and_or_distrib C A B)).imp_trans
    (or_imp ((and_comm C A).imp_trans h1) ((and_comm C B).imp_trans h2))

private theorem wfProves_singleton_conjMultiset_imp {V : Type u} (A : WFForm V) :
    WFProves (A.imp (WFForm.conjMultiset (A ::ₘ ∅))) :=
  WFProves.imp_conjMultiset A (A ::ₘ ∅) (fun Z hZ ↦ by
    rcases Multiset.mem_cons.mp hZ with hEq | hfalse
    · exact hEq ▸ WFProves.refl A
    · exact False.elim (Multiset.notMem_zero Z hfalse))

private theorem wfProves_pair_conjMultiset_imp {V : Type u} (A B : WFForm V) :
    WFProves ((A.and B).imp (WFForm.conjMultiset (A ::ₘ B ::ₘ ∅))) :=
  WFProves.imp_conjMultiset (A.and B) (A ::ₘ B ::ₘ ∅) (fun Z hZ ↦ by
    rcases Multiset.mem_cons.mp hZ with hEq | hZ'
    · exact hEq ▸ WFProves.and_elim_left A B
    · rcases Multiset.mem_cons.mp hZ' with hEq | hfalse
      · exact hEq ▸ WFProves.and_elim_right A B
      · exact False.elim (Multiset.notMem_zero Z hfalse))

private theorem wfProves_disjMultiset_singleton_imp {V : Type u} (B : WFForm V) :
    WFProves ((WFForm.disjMultiset (B ::ₘ ∅)).imp B) :=
  WFProves.disjMultiset_imp (B ::ₘ ∅) B (fun Z hZ ↦ by
    rcases Multiset.mem_cons.mp hZ with hEq | hfalse
    · exact hEq ▸ WFProves.refl B
    · exact False.elim (Multiset.notMem_zero Z hfalse))

private theorem wfProves_disjMultiset_pair_imp {V : Type u} (A B : WFForm V) :
    WFProves ((WFForm.disjMultiset (A ::ₘ B ::ₘ ∅)).imp (A.or B)) :=
  WFProves.disjMultiset_imp (A ::ₘ B ::ₘ ∅) (A.or B) (fun Z hZ ↦ by
    rcases Multiset.mem_cons.mp hZ with hEq | hZ'
    · exact hEq ▸ WFProves.or_intro_left A B
    · rcases Multiset.mem_cons.mp hZ' with hEq | hfalse
      · exact hEq ▸ WFProves.or_intro_right A B
      · exact False.elim (Multiset.notMem_zero Z hfalse))

private theorem wfProves_conjMultiset_imp_disjMultiset_aux :
    ∀ (n : ℕ) {V : Type u} {Γ Δ : Multiset (WFForm V)}
      (d : GWFDeriv (Γ.map WFForm.toSeqForm) (Δ.map WFForm.toSeqForm)),
      d.height ≤ n → WFProves ((WFForm.conjMultiset Γ).imp (WFForm.disjMultiset Δ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V Γ Δ d hd
    suffices ∀ {Γ₀ Δ₀ : Multiset (SeqForm V)} (d : GWFDeriv Γ₀ Δ₀),
        Γ₀ = Γ.map WFForm.toSeqForm → Δ₀ = Δ.map WFForm.toSeqForm →
        d.height ≤ n → WFProves ((WFForm.conjMultiset Γ).imp (WFForm.disjMultiset Δ)) from
      this d rfl rfl hd
    intro Γ₀ Δ₀ d
    cases d with
    | id p Γ₁ Δ₁ =>
      intro hΓ hΔ _
      obtain ⟨F₁, Γ', rfl, hF₁, _⟩ := exists_cons_of_map_eq_cons hΓ
      obtain ⟨F₂, Δ', rfl, hF₂, _⟩ := exists_cons_of_map_eq_cons hΔ
      cases F₁ with
      | var p₁ =>
        simp only [WFForm.toSeqForm_var, SeqForm.var.injEq] at hF₁
        subst hF₁
        cases F₂ with
        | var p₂ =>
          simp only [WFForm.toSeqForm_var, SeqForm.var.injEq] at hF₂
          subst hF₂
          exact (WFProves.conjMultiset_imp_mem (Multiset.mem_cons_self _ _)).imp_trans
            (WFProves.imp_disjMultiset_of_mem (Multiset.mem_cons_self _ _))
        | _ => simp at hF₂
      | _ => simp at hF₁
    | botL Γ₁ Δ₁ =>
      intro hΓ _ _
      obtain ⟨F₁, Γ', rfl, hF₁, _⟩ := exists_cons_of_map_eq_cons hΓ
      cases F₁ with
      | bot =>
        exact (WFProves.conjMultiset_imp_mem (Multiset.mem_cons_self _ _)).imp_trans
          (WFProves.bot_elim (WFForm.disjMultiset Δ))
      | _ => simp at hF₁
    | andL X Y Γ₁ Δ₁ d₁ =>
      intro hΓ hΔ hd
      simp only [GWFDeriv.height_andL] at hd
      obtain ⟨F₁, Γ', rfl, hF₁, hΓ₁⟩ := exists_cons_of_map_eq_cons hΓ
      cases F₁ with
      | and A₀ B₀ =>
        obtain ⟨hA₀, hB₀⟩ := SeqForm.and.inj hF₁
        have hcast : X ::ₘ Y ::ₘ Γ₁ = ((A₀ ::ₘ B₀ ::ₘ Γ').map WFForm.toSeqForm) := by
          rw [Multiset.map_cons, Multiset.map_cons, hA₀, hB₀, hΓ₁]
        have hih := ih (Γ := A₀ ::ₘ B₀ ::ₘ Γ') (Δ := Δ)
          d₁.height (by omega) (d₁.cast hcast hΔ)
          (le_of_eq (GWFDeriv.height_cast hcast hΔ d₁))
        have hstep : WFProves ((WFForm.conjMultiset (A₀.and B₀ ::ₘ Γ')).imp
            (WFForm.conjMultiset (A₀ ::ₘ B₀ ::ₘ Γ'))) := by
          refine WFProves.imp_conjMultiset _ _ (fun Z hZ ↦ ?_)
          simp only [Multiset.mem_cons] at hZ
          rcases hZ with hZ1 | hZ2 | hΓ'
          · exact (WFProves.conjMultiset_imp_mem (Multiset.mem_cons_self _ _)).imp_trans
              (hZ1 ▸ WFProves.and_elim_left A₀ B₀)
          · exact (WFProves.conjMultiset_imp_mem (Multiset.mem_cons_self _ _)).imp_trans
              (hZ2 ▸ WFProves.and_elim_right A₀ B₀)
          · exact WFProves.conjMultiset_imp_mem (Multiset.mem_cons.mpr (Or.inr hΓ'))
        exact hstep.imp_trans hih
      | _ => simp at hF₁
    | andR X Y Γ₁ Δ₁ d₁ d₂ =>
      intro hΓ hΔ hd
      simp only [GWFDeriv.height_andR] at hd
      obtain ⟨F₂, Δ', rfl, hF₂, hΔ₁⟩ := exists_cons_of_map_eq_cons hΔ
      cases F₂ with
      | and A₀ B₀ =>
        obtain ⟨hA₀, hB₀⟩ := SeqForm.and.inj hF₂
        have hcast₁ : X ::ₘ Δ₁ = ((A₀ ::ₘ Δ').map WFForm.toSeqForm) := by
          rw [Multiset.map_cons, hA₀, hΔ₁]
        have hcast₂ : Y ::ₘ Δ₁ = ((B₀ ::ₘ Δ').map WFForm.toSeqForm) := by
          rw [Multiset.map_cons, hB₀, hΔ₁]
        have h₁ := ih (Γ := Γ) (Δ := A₀ ::ₘ Δ')
          d₁.height (by omega) (d₁.cast hΓ hcast₁)
          (le_of_eq (GWFDeriv.height_cast hΓ hcast₁ d₁))
        have h₂ := ih (Γ := Γ) (Δ := B₀ ::ₘ Δ')
          d₂.height (by omega) (d₂.cast hΓ hcast₂)
          (le_of_eq (GWFDeriv.height_cast hΓ hcast₂ d₂))
        exact (WFProves.imp_and_or
          (h₁.imp_trans (WFProves.disjMultiset_cons_inv A₀ Δ'))
          (h₂.imp_trans (WFProves.disjMultiset_cons_inv B₀ Δ'))).imp_trans
          (WFProves.disjMultiset_cons (A₀.and B₀) Δ')
      | _ => simp at hF₂
    | orL X Y Γ₁ Δ₁ d₁ d₂ =>
      intro hΓ hΔ hd
      simp only [GWFDeriv.height_orL] at hd
      obtain ⟨F₁, Γ', rfl, hF₁, hΓ₁⟩ := exists_cons_of_map_eq_cons hΓ
      cases F₁ with
      | or A₀ B₀ =>
        obtain ⟨hA₀, hB₀⟩ := SeqForm.or.inj hF₁
        have hcast₁ : X ::ₘ Γ₁ = ((A₀ ::ₘ Γ').map WFForm.toSeqForm) := by
          rw [Multiset.map_cons, hA₀, hΓ₁]
        have hcast₂ : Y ::ₘ Γ₁ = ((B₀ ::ₘ Γ').map WFForm.toSeqForm) := by
          rw [Multiset.map_cons, hB₀, hΓ₁]
        have h₁ := ih (Γ := A₀ ::ₘ Γ') (Δ := Δ)
          d₁.height (by omega) (d₁.cast hcast₁ hΔ)
          (le_of_eq (GWFDeriv.height_cast hcast₁ hΔ d₁))
        have h₂ := ih (Γ := B₀ ::ₘ Γ') (Δ := Δ)
          d₂.height (by omega) (d₂.cast hcast₂ hΔ)
          (le_of_eq (GWFDeriv.height_cast hcast₂ hΔ d₂))
        exact (WFProves.conjMultiset_cons_inv (A₀.or B₀) Γ').imp_trans
          (WFProves.or_and_imp
            ((WFProves.conjMultiset_cons A₀ Γ').imp_trans h₁)
            ((WFProves.conjMultiset_cons B₀ Γ').imp_trans h₂))
      | _ => simp at hF₁
    | orR X Y Γ₁ Δ₁ d₁ =>
      intro hΓ hΔ hd
      simp only [GWFDeriv.height_orR] at hd
      obtain ⟨F₂, Δ', rfl, hF₂, hΔ₁⟩ := exists_cons_of_map_eq_cons hΔ
      cases F₂ with
      | or A₀ B₀ =>
        obtain ⟨hA₀, hB₀⟩ := SeqForm.or.inj hF₂
        have hcast : X ::ₘ Y ::ₘ Δ₁ = ((A₀ ::ₘ B₀ ::ₘ Δ').map WFForm.toSeqForm) := by
          rw [Multiset.map_cons, Multiset.map_cons, hA₀, hB₀, hΔ₁]
        have hih := ih (Γ := Γ) (Δ := A₀ ::ₘ B₀ ::ₘ Δ')
          d₁.height (by omega) (d₁.cast hΓ hcast)
          (le_of_eq (GWFDeriv.height_cast hΓ hcast d₁))
        have hstepR : WFProves ((WFForm.disjMultiset (A₀ ::ₘ B₀ ::ₘ Δ')).imp
            (WFForm.disjMultiset (A₀.or B₀ ::ₘ Δ'))) := by
          refine WFProves.disjMultiset_imp _ _ (fun Z hZ ↦ ?_)
          simp only [Multiset.mem_cons] at hZ
          rcases hZ with hZ1 | hZ2 | hΔ'
          · exact hZ1 ▸ (WFProves.or_intro_left A₀ B₀).imp_trans
              (WFProves.imp_disjMultiset_of_mem (Multiset.mem_cons_self _ _))
          · exact hZ2 ▸ (WFProves.or_intro_right A₀ B₀).imp_trans
              (WFProves.imp_disjMultiset_of_mem (Multiset.mem_cons_self _ _))
          · exact WFProves.imp_disjMultiset_of_mem (Multiset.mem_cons.mpr (Or.inr hΔ'))
        exact hih.imp_trans hstepR
      | _ => simp at hF₂
    | matImpL A B Γ₁ Δ₁ _ _ =>
      intro hΓ _ _
      obtain ⟨F₁, _, _, hF₁, _⟩ := exists_cons_of_map_eq_cons hΓ
      cases F₁ <;> simp at hF₁
    | matImpR A B Γ₁ Δ₁ _ =>
      intro _ hΔ _
      obtain ⟨F₂, _, _, hF₂, _⟩ := exists_cons_of_map_eq_cons hΔ
      cases F₂ <;> simp at hF₂
    | impLR C E A B Γ₁ Δ₁ d₁ =>
      intro hΓ hΔ hd
      simp only [GWFDeriv.height_impLR] at hd
      obtain ⟨G₁, Γ', rfl, hG₁, _⟩ := exists_cons_of_map_eq_cons hΓ
      obtain ⟨G₂, Δ', rfl, hG₂, _⟩ := exists_cons_of_map_eq_cons hΔ
      cases G₁ with
      | imp C₀ E₀ =>
        obtain ⟨hC₀, hE₀⟩ := SeqForm.imp.inj hG₁
        subst hC₀; subst hE₀
        cases G₂ with
        | imp A₀ B₀ =>
          obtain ⟨hA₀, hB₀⟩ := SeqForm.imp.inj hG₂
          subst hA₀; subst hB₀
          obtain ⟨d₁L, hd₁L⟩ := d₁.invMatImpL_left
          obtain ⟨d₁R, hd₁R⟩ := d₁.invMatImpL_right
          have hL1 : A₀.toSeqForm ::ₘ ∅ =
              ((A₀ ::ₘ ∅ : Multiset (WFForm V)).map WFForm.toSeqForm) := by simp
          have hL2 : C₀.toSeqForm ::ₘ B₀.toSeqForm ::ₘ ∅ =
              ((C₀ ::ₘ B₀ ::ₘ ∅ : Multiset (WFForm V)).map WFForm.toSeqForm) := by simp
          have hR1 : E₀.toSeqForm ::ₘ A₀.toSeqForm ::ₘ ∅ =
              ((E₀ ::ₘ A₀ ::ₘ ∅ : Multiset (WFForm V)).map WFForm.toSeqForm) := by simp
          have hR2 : B₀.toSeqForm ::ₘ ∅ =
              ((B₀ ::ₘ ∅ : Multiset (WFForm V)).map WFForm.toSeqForm) := by simp
          have hL := ih (Γ := A₀ ::ₘ ∅) (Δ := C₀ ::ₘ B₀ ::ₘ ∅)
            d₁L.height (by omega) (d₁L.cast hL1 hL2)
            (le_of_eq (GWFDeriv.height_cast hL1 hL2 d₁L))
          have hR := ih (Γ := E₀ ::ₘ A₀ ::ₘ ∅) (Δ := B₀ ::ₘ ∅)
            d₁R.height (by omega) (d₁R.cast hR1 hR2)
            (le_of_eq (GWFDeriv.height_cast hR1 hR2 d₁R))
          have h1 : WFProves (A₀.imp (C₀.or B₀)) :=
            ((wfProves_singleton_conjMultiset_imp A₀).imp_trans hL).imp_trans
              (wfProves_disjMultiset_pair_imp C₀ B₀)
          have h2 : WFProves ((E₀.and A₀).imp B₀) :=
            ((wfProves_pair_conjMultiset_imp E₀ A₀).imp_trans hR).imp_trans
              (wfProves_disjMultiset_singleton_imp B₀)
          have hImp : WFProves ((C₀.imp E₀).imp (A₀.imp B₀)) :=
            WFProves.imp_ruleN2_comm h1 h2
          exact ((WFProves.conjMultiset_imp_mem (Multiset.mem_cons_self _ _)).imp_trans
            hImp).imp_trans (WFProves.imp_disjMultiset_of_mem (Multiset.mem_cons_self _ _))
        | _ => simp at hG₂
      | _ => simp at hG₁
    | impR A B Γ₁ Δ₁ d₁ =>
      intro _ hΔ hd
      simp only [GWFDeriv.height_impR] at hd
      obtain ⟨G₂, Δ', rfl, hG₂, _⟩ := exists_cons_of_map_eq_cons hΔ
      cases G₂ with
      | imp A₀ B₀ =>
        obtain ⟨hA₀, hB₀⟩ := SeqForm.imp.inj hG₂
        subst hA₀; subst hB₀
        have h1L : A₀.toSeqForm ::ₘ ∅ =
            ((A₀ ::ₘ ∅ : Multiset (WFForm V)).map WFForm.toSeqForm) := by simp
        have h1R : B₀.toSeqForm ::ₘ ∅ =
            ((B₀ ::ₘ ∅ : Multiset (WFForm V)).map WFForm.toSeqForm) := by simp
        have h1 := ih (Γ := A₀ ::ₘ ∅) (Δ := B₀ ::ₘ ∅)
          d₁.height (by omega) (d₁.cast h1L h1R)
          (le_of_eq (GWFDeriv.height_cast h1L h1R d₁))
        have hImp : WFProves (A₀.imp B₀) :=
          ((wfProves_singleton_conjMultiset_imp A₀).imp_trans h1).imp_trans
            (wfProves_disjMultiset_singleton_imp B₀)
        exact (WFProves.af hImp).imp_trans
          (WFProves.imp_disjMultiset_of_mem (Multiset.mem_cons_self _ _))
      | _ => simp at hG₂

/-- Completeness direction of the Hilbert–sequent correspondence for finite multisets of
$\mathsf{Frm}$ formulas: if $\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$, then
$\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow \bigvee \Delta$. -/
theorem wfProves_conjMultiset_imp_disjMultiset_of_gwfProves {V : Type u}
    (Γ Δ : Multiset (WFForm V))
    (h : GWFProves (Γ.map WFForm.toSeqForm) (Δ.map WFForm.toSeqForm)) :
    WFProves ((WFForm.conjMultiset Γ).imp (WFForm.disjMultiset Δ)) :=
  h.elim fun d ↦ wfProves_conjMultiset_imp_disjMultiset_aux d.height d le_rfl

/-- Completeness direction of the Hilbert–sequent correspondence for lists of $\mathsf{Frm}$
formulas: if $\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$, then
$\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow \bigvee \Delta$. -/
theorem wfProves_conjList_imp_disjList_of_gwfProves {V : Type u}
    (Γ Δ : List (WFForm V))
    (h : GWFProves ((Γ : Multiset (WFForm V)).map WFForm.toSeqForm)
      ((Δ : Multiset (WFForm V)).map WFForm.toSeqForm)) :
    WFProves ((WFForm.conjList Γ).imp (WFForm.disjList Δ)) := by
  have h1 := wfProves_conjMultiset_imp_disjMultiset_of_gwfProves
    (Γ : Multiset (WFForm V)) (Δ : Multiset (WFForm V)) h
  exact (wfProves_conjMultiset_imp_iff Γ (WFForm.disjList Δ)).mp
    ((wfProves_imp_disjMultiset_iff _ Δ).mp h1)

/-- Completeness direction of the Hilbert–sequent correspondence for finite sets of $\mathsf{Frm}$
formulas: if $\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$, then
$\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow \bigvee \Delta$. -/
theorem wfProves_conjFinset_imp_disjFinset_of_gwfProves {V : Type u}
    (Γ Δ : Finset (WFForm V))
    (h : GWFProves (Γ.val.map WFForm.toSeqForm) (Δ.val.map WFForm.toSeqForm)) :
    WFProves ((WFForm.conjMultiset Γ.val).imp (WFForm.disjMultiset Δ.val)) :=
  wfProves_conjMultiset_imp_disjMultiset_of_gwfProves Γ.val Δ.val h

/-- Equivalence of Hilbert provability $\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow
\bigvee \Delta$ and sequent derivability $\vdash \Gamma \Rightarrow \Delta$ for finite
multisets $\Gamma, \Delta$ of $\mathsf{Frm}$ formulas. -/
theorem wfProves_conjMultiset_imp_disjMultiset_iff_gwfProves {V : Type u}
    (Γ Δ : Multiset (WFForm V)) :
    WFProves ((WFForm.conjMultiset Γ).imp (WFForm.disjMultiset Δ)) ↔
      GWFProves (Γ.map WFForm.toSeqForm) (Δ.map WFForm.toSeqForm) :=
  ⟨gwfProves_of_wfProves_conjMultiset_imp_disjMultiset Γ Δ,
   wfProves_conjMultiset_imp_disjMultiset_of_gwfProves Γ Δ⟩

/-- Equivalence of Hilbert provability $\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow
\bigvee \Delta$ and sequent derivability $\vdash \Gamma \Rightarrow \Delta$ for finite sets
$\Gamma, \Delta \subseteq \mathsf{Frm}$. -/
theorem wfProves_conjFinset_imp_disjFinset_iff_gwfProves {V : Type u}
    (Γ Δ : Finset (WFForm V)) :
    WFProves ((WFForm.conjMultiset Γ.val).imp (WFForm.disjMultiset Δ.val)) ↔
      GWFProves (Γ.val.map WFForm.toSeqForm) (Δ.val.map WFForm.toSeqForm) :=
  ⟨gwfProves_of_wfProves_conjFinset_imp_disjFinset Γ Δ,
   wfProves_conjFinset_imp_disjFinset_of_gwfProves Γ Δ⟩

end Papers.arxiv_2501_02322
