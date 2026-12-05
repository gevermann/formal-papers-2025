module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Majid
   Alizadeh, Alireza Mahmoudian, "A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic
   Topological Logic", arXiv:2502.09456 (v1), https://arxiv.org/abs/2502.09456v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09456.DeductionTheorem

/-!
# Craig Interpolation for $\mathsf{iK_d}$ and Deductive Interpolation for $\mathbf{iK_d^+}$

This module formalizes Section 6 of Amirhossein Akbar Tabatabai, Majid Alizadeh, and Alireza
Mahmoudian, *"A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic Topological Logic"*,
arXiv:2502.09456v1, under standard Lean axioms.

Using a Maehara-style partition induction over cut-free proof trees in $\mathbf{iK_d}$, we prove
sequent interpolation for $\mathbf{iK_d}$, deduce that the logic $\mathsf{iK_d}$ enjoys the Craig
interpolation property, and combine sequent interpolation with the modified deduction theorem for
$\mathbf{iK_d^+}$ to obtain deductive interpolation for $\mathbf{iK_d^+}$.

## Main declarations

- `Papers.arxiv_2502_09456.HasCraigInterpolation`: the Craig interpolation property for a set of
  $\mathcal{L}$-formulas $L$.
- `Papers.arxiv_2502_09456.ikdProves_craig_interpolation`: Maehara sequent interpolation for the
  cut-free calculus $\mathbf{iK_d}$.
- `Papers.arxiv_2502_09456.hasCraigInterpolation_ikdLogic`: the logic $\mathsf{iK_d}$ satisfies
  the Craig interpolation property.
- `Papers.arxiv_2502_09456.ikdPlus_deductive_interpolation`: deductive interpolation for the
  calculus $\mathbf{iK_d^+}$.

## Source correspondence

- `main.tex`, Section 6:
  - Definition 5, Craig Interpolation Property (lines 1531–1533): `HasCraigInterpolation`,
    `hasCraigInterpolation_def`, `hasCraigInterpolation_iff`.
  - Theorem 18 (`\label{thm:craig}`, lines 1537–1740): `ikdProves_craig_interpolation`,
    `hasCraigInterpolation_ikdLogic`.
  - Theorem 19 (`\label{thm:deductive}`, lines 1748–1764): `ikdPlus_deductive_interpolation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09456

universe u

/-! ### Craig Interpolation Property -/

/-- A logic $L \subseteq \mathcal{L}$ has the Craig interpolation property if for all formulas
$A, B \in \mathcal{L}$ with $(A \to B) \in L$, there exists a formula $C \in \mathcal{L}$ such that
$(A \to C) \in L$, $(C \to B) \in L$, and $V(C) \subseteq V(A) \cap V(B)$. -/
def HasCraigInterpolation {V : Type u} (L : Set (Formula V)) : Prop :=
  ∀ ⦃A B : Formula V⦄, A.imp B ∈ L →
    ∃ C : Formula V, A.imp C ∈ L ∧ C.imp B ∈ L ∧ C.vars ⊆ A.vars ∩ B.vars

/-- Definitional unfolding of `HasCraigInterpolation`. -/
theorem hasCraigInterpolation_def {V : Type u} (L : Set (Formula V)) :
    HasCraigInterpolation L =
      (∀ ⦃A B : Formula V⦄, A.imp B ∈ L →
        ∃ C : Formula V, A.imp C ∈ L ∧ C.imp B ∈ L ∧ C.vars ⊆ A.vars ∩ B.vars) := by
  rfl

/-- Equivalence characterization of `HasCraigInterpolation`. -/
@[simp, grind =]
theorem hasCraigInterpolation_iff {V : Type u} {L : Set (Formula V)} :
    HasCraigInterpolation L ↔
      ∀ ⦃A B : Formula V⦄, A.imp B ∈ L →
        ∃ C : Formula V, A.imp C ∈ L ∧ C.imp B ∈ L ∧ C.vars ⊆ A.vars ∩ B.vars := by
  exact Iff.rfl

/-! ### Maehara Sequent Interpolation for $\mathbf{iK_d}$ -/

section MaeharaInterpolation
variable {V : Type u}

private theorem multiset_add_eq_zero {α : Type u} {Γ₁ Γ₂ : Multiset α}
    (h : Γ₁ + Γ₂ = 0) : Γ₁ = 0 ∧ Γ₂ = 0 := by
  induction Γ₁ using Multiset.induction_on with
  | empty => exact ⟨rfl, by simpa only [zero_add] using h⟩
  | cons _ _ _ => simp at h

private theorem multiset_add_eq_singleton {α : Type u} {Γ₁ Γ₂ : Multiset α} {a : α}
    (h : Γ₁ + Γ₂ = {a}) : (Γ₁ = {a} ∧ Γ₂ = 0) ∨ (Γ₁ = 0 ∧ Γ₂ = {a}) := by
  have h' : (0 : Multiset α) + {a} = Γ₁ + Γ₂ := by simpa only [zero_add] using h.symm
  rcases multiset_add_singleton_eq_add.mp h' with ⟨Γ₁', rfl, h₀⟩ | ⟨Γ₂', rfl, h₀⟩
  · rcases multiset_add_eq_zero h₀.symm with ⟨rfl, rfl⟩
    exact Or.inl ⟨by simp, rfl⟩
  · rcases multiset_add_eq_zero h₀.symm with ⟨rfl, rfl⟩
    exact Or.inr ⟨rfl, by simp⟩

private theorem ikdProves_andL1 {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (D E : Formula V) (h : IKdProves ⟨Γ + {D}, Δ⟩) :
    IKdProves ⟨Γ + {D.and E}, Δ⟩ := by
  have hw : IKdProves ⟨Γ + {D.nablaIter 0} + {E.nablaIter 0}, Δ⟩ := by
    simpa only [Formula.nablaIter_zero] using h.weakL {E}
  simpa only [Formula.nablaIter_zero] using IKdProves.andL 0 D E hw

private theorem ikdProves_andL2 {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (D E : Formula V) (h : IKdProves ⟨Γ + {E}, Δ⟩) :
    IKdProves ⟨Γ + {D.and E}, Δ⟩ := by
  have hw : IKdProves ⟨Γ + {D.nablaIter 0} + {E.nablaIter 0}, Δ⟩ := by
    have h₁ : IKdProves ⟨(Γ + {E}) + {D}, Δ⟩ := h.weakL {D}
    simpa only [Formula.nablaIter_zero] using h₁.castAnt (by ac_rfl)
  simpa only [Formula.nablaIter_zero] using IKdProves.andL 0 D E hw

private theorem interp_weakL {Γ₀ Γ₁ Γ₂ Θ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (hAnt : Γ₀ + Θ = Γ₁ + Γ₂)
    (ih : ∀ {M₁ M₂ : Multiset (Formula V)} {Λ : Option (Formula V)},
      Sequent.mk Γ₀ Δ = ⟨M₁ + M₂, Λ⟩ →
      ∃ C : Formula V, IKdProves ⟨M₁, some C⟩ ∧ IKdProves ⟨M₂ + {C}, Λ⟩ ∧
        C.vars ⊆ varsMultiset M₁ ∩ (varsMultiset M₂ ∪ succedentVars Λ)) :
    ∃ C : Formula V, IKdProves ⟨Γ₁, some C⟩ ∧ IKdProves ⟨Γ₂ + {C}, Δ⟩ ∧
      C.vars ⊆ varsMultiset Γ₁ ∩ (varsMultiset Γ₂ ∪ succedentVars Δ) := by
  rcases multiset_add_eq_add_partition hAnt.symm with ⟨M₁₁, M₁₂, M₂₁, M₂₂, rfl, rfl, rfl, rfl⟩
  rcases ih rfl with ⟨D, hD₁, hD₂, hDv⟩
  refine ⟨D, hD₁.weakL M₁₂, (hD₂.weakL M₂₂).castAnt (by ac_rfl), fun p hp ↦ ?_⟩
  rcases hDv hp with ⟨hp₁, hp₂⟩
  refine ⟨?_, ?_⟩
  · simp only [varsMultiset_add]
    exact Or.inl hp₁
  · simp only [varsMultiset_add]
    rcases hp₂ with hp₂ | hpΔ
    · exact Or.inl (Or.inl hp₂)
    · exact Or.inr hpΔ

private theorem interp_andL {Γ₀ Γ₁ Γ₂ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (n : ℕ) (A B : Formula V)
    (hAnt : Γ₀ + {(A.and B).nablaIter n} = Γ₁ + Γ₂)
    (ih : ∀ {M₁ M₂ : Multiset (Formula V)} {Λ : Option (Formula V)},
      Sequent.mk (Γ₀ + {A.nablaIter n} + {B.nablaIter n}) Δ = ⟨M₁ + M₂, Λ⟩ →
      ∃ C : Formula V, IKdProves ⟨M₁, some C⟩ ∧ IKdProves ⟨M₂ + {C}, Λ⟩ ∧
        C.vars ⊆ varsMultiset M₁ ∩ (varsMultiset M₂ ∪ succedentVars Λ)) :
    ∃ C : Formula V, IKdProves ⟨Γ₁, some C⟩ ∧ IKdProves ⟨Γ₂ + {C}, Δ⟩ ∧
      C.vars ⊆ varsMultiset Γ₁ ∩ (varsMultiset Γ₂ ∪ succedentVars Δ) := by
  rcases multiset_add_singleton_eq_add.mp hAnt with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
  · have hPrem : Sequent.mk ((Γ₁' + Γ₂) + {A.nablaIter n} + {B.nablaIter n}) Δ =
        ⟨(Γ₁' + {A.nablaIter n} + {B.nablaIter n}) + Γ₂, Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    rcases ih hPrem with ⟨C, hC₁, hC₂, hCv⟩
    refine ⟨C, IKdProves.andL n A B hC₁, hC₂, ?_⟩
    simpa only [varsMultiset_add, varsMultiset_singleton, Formula.vars_nablaIter,
      Formula.vars_and, Set.union_assoc] using hCv
  · have hPrem : Sequent.mk ((Γ₁ + Γ₂') + {A.nablaIter n} + {B.nablaIter n}) Δ =
        ⟨Γ₁ + (Γ₂' + {A.nablaIter n} + {B.nablaIter n}), Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    rcases ih hPrem with ⟨C, hC₁, hC₂, hCv⟩
    have hC₂' : IKdProves ⟨(Γ₂' + {(A.and B).nablaIter n}) + {C}, Δ⟩ :=
      (IKdProves.andL (Γ := Γ₂' + {C}) n A B (hC₂.castAnt (by ac_rfl))).castAnt (by ac_rfl)
    refine ⟨C, hC₁, hC₂', ?_⟩
    simpa only [varsMultiset_add, varsMultiset_singleton, Formula.vars_nablaIter,
      Formula.vars_and, Set.union_assoc] using hCv

private theorem interp_orL {Γ₀ Γ₁ Γ₂ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (n : ℕ) (A B : Formula V)
    (hAnt : Γ₀ + {(A.or B).nablaIter n} = Γ₁ + Γ₂)
    (ih₁ : ∀ {M₁ M₂ : Multiset (Formula V)} {Λ : Option (Formula V)},
      Sequent.mk (Γ₀ + {A.nablaIter n}) Δ = ⟨M₁ + M₂, Λ⟩ →
      ∃ C : Formula V, IKdProves ⟨M₁, some C⟩ ∧ IKdProves ⟨M₂ + {C}, Λ⟩ ∧
        C.vars ⊆ varsMultiset M₁ ∩ (varsMultiset M₂ ∪ succedentVars Λ))
    (ih₂ : ∀ {M₁ M₂ : Multiset (Formula V)} {Λ : Option (Formula V)},
      Sequent.mk (Γ₀ + {B.nablaIter n}) Δ = ⟨M₁ + M₂, Λ⟩ →
      ∃ C : Formula V, IKdProves ⟨M₁, some C⟩ ∧ IKdProves ⟨M₂ + {C}, Λ⟩ ∧
        C.vars ⊆ varsMultiset M₁ ∩ (varsMultiset M₂ ∪ succedentVars Λ)) :
    ∃ C : Formula V, IKdProves ⟨Γ₁, some C⟩ ∧ IKdProves ⟨Γ₂ + {C}, Δ⟩ ∧
      C.vars ⊆ varsMultiset Γ₁ ∩ (varsMultiset Γ₂ ∪ succedentVars Δ) := by
  rcases multiset_add_singleton_eq_add.mp hAnt with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
  · have hP₁ : Sequent.mk ((Γ₁' + Γ₂) + {A.nablaIter n}) Δ =
        ⟨(Γ₁' + {A.nablaIter n}) + Γ₂, Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    have hP₂ : Sequent.mk ((Γ₁' + Γ₂) + {B.nablaIter n}) Δ =
        ⟨(Γ₁' + {B.nablaIter n}) + Γ₂, Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    rcases ih₁ hP₁ with ⟨D, hD₁, hD₂, hDv⟩
    rcases ih₂ hP₂ with ⟨E, hE₁, hE₂, hEv⟩
    have hLeft : IKdProves ⟨Γ₁' + {(A.or B).nablaIter n}, some (D.or E)⟩ :=
      IKdProves.orL n A B (hD₁.orR1 D E) (hE₁.orR2 D E)
    have hRight : IKdProves ⟨Γ₂ + {D.or E}, Δ⟩ := by
      simpa only [Formula.nablaIter_zero] using
        IKdProves.orL 0 D E
          (by simpa only [Formula.nablaIter_zero] using hD₂)
          (by simpa only [Formula.nablaIter_zero] using hE₂)
    refine ⟨D.or E, hLeft, hRight, fun p hp ↦ ?_⟩
    simp only [Formula.vars_or] at hp
    simp only [varsMultiset_add, varsMultiset_singleton, Formula.vars_nablaIter,
      Formula.vars_or] at hDv hEv ⊢
    rcases hp with hpD | hpE
    · rcases hDv hpD with ⟨h₁, h₂⟩
      exact ⟨h₁.elim Or.inl (fun hA ↦ Or.inr (Or.inl hA)), h₂⟩
    · rcases hEv hpE with ⟨h₁, h₂⟩
      exact ⟨h₁.elim Or.inl (fun hB ↦ Or.inr (Or.inr hB)), h₂⟩
  · have hP₁ : Sequent.mk ((Γ₁ + Γ₂') + {A.nablaIter n}) Δ =
        ⟨Γ₁ + (Γ₂' + {A.nablaIter n}), Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    have hP₂ : Sequent.mk ((Γ₁ + Γ₂') + {B.nablaIter n}) Δ =
        ⟨Γ₁ + (Γ₂' + {B.nablaIter n}), Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    rcases ih₁ hP₁ with ⟨D, hD₁, hD₂, hDv⟩
    rcases ih₂ hP₂ with ⟨E, hE₁, hE₂, hEv⟩
    have hR₁ : IKdProves ⟨(Γ₂' + {D.and E}) + {A.nablaIter n}, Δ⟩ :=
      (ikdProves_andL1 D E hD₂).castAnt (by ac_rfl)
    have hR₂ : IKdProves ⟨(Γ₂' + {D.and E}) + {B.nablaIter n}, Δ⟩ :=
      (ikdProves_andL2 D E hE₂).castAnt (by ac_rfl)
    have hRight : IKdProves ⟨(Γ₂' + {(A.or B).nablaIter n}) + {D.and E}, Δ⟩ :=
      (IKdProves.orL n A B hR₁ hR₂).castAnt (by ac_rfl)
    refine ⟨D.and E, IKdProves.andR hD₁ hE₁, hRight, fun p hp ↦ ?_⟩
    simp only [Formula.vars_and] at hp
    simp only [varsMultiset_add, varsMultiset_singleton, Formula.vars_nablaIter,
      Formula.vars_or] at hDv hEv ⊢
    rcases hp with hpD | hpE
    · rcases hDv hpD with ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      rcases h₂ with (hΓ₂' | hA) | hΔ
      · exact Or.inl (Or.inl hΓ₂')
      · exact Or.inl (Or.inr (Or.inl hA))
      · exact Or.inr hΔ
    · rcases hEv hpE with ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      rcases h₂ with (hΓ₂' | hB) | hΔ
      · exact Or.inl (Or.inl hΓ₂')
      · exact Or.inl (Or.inr (Or.inr hB))
      · exact Or.inr hΔ

private theorem interp_impL {Γ₀ Γ₁ Γ₂ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (n : ℕ) (A B : Formula V)
    (hAnt : Γ₀ + {(A.imp B).nablaIter (n + 1)} = Γ₁ + Γ₂)
    (ih₁ : ∀ {M₁ M₂ : Multiset (Formula V)} {Λ : Option (Formula V)},
      Sequent.mk (Γ₀ + {(A.imp B).nablaIter (n + 1)}) (some (A.nablaIter n)) = ⟨M₁ + M₂, Λ⟩ →
      ∃ C : Formula V, IKdProves ⟨M₁, some C⟩ ∧ IKdProves ⟨M₂ + {C}, Λ⟩ ∧
        C.vars ⊆ varsMultiset M₁ ∩ (varsMultiset M₂ ∪ succedentVars Λ))
    (ih₂ : ∀ {M₁ M₂ : Multiset (Formula V)} {Λ : Option (Formula V)},
      Sequent.mk (Γ₀ + {(A.imp B).nablaIter (n + 1)} + {B.nablaIter n}) Δ = ⟨M₁ + M₂, Λ⟩ →
      ∃ C : Formula V, IKdProves ⟨M₁, some C⟩ ∧ IKdProves ⟨M₂ + {C}, Λ⟩ ∧
        C.vars ⊆ varsMultiset M₁ ∩ (varsMultiset M₂ ∪ succedentVars Λ)) :
    ∃ C : Formula V, IKdProves ⟨Γ₁, some C⟩ ∧ IKdProves ⟨Γ₂ + {C}, Δ⟩ ∧
      C.vars ⊆ varsMultiset Γ₁ ∩ (varsMultiset Γ₂ ∪ succedentVars Δ) := by
  rcases multiset_add_singleton_eq_add.mp hAnt with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
  · have hP₁ : Sequent.mk ((Γ₁' + Γ₂) + {(A.imp B).nablaIter (n + 1)}) (some (A.nablaIter n)) =
        ⟨Γ₂ + (Γ₁' + {(A.imp B).nablaIter (n + 1)}), some (A.nablaIter n)⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    have hP₂ : Sequent.mk
        ((Γ₁' + Γ₂) + {(A.imp B).nablaIter (n + 1)} + {B.nablaIter n}) Δ =
        ⟨(Γ₁' + {(A.imp B).nablaIter (n + 1)} + {B.nablaIter n}) + Γ₂, Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    rcases ih₁ hP₁ with ⟨D, hD₁, hD₂, hDv⟩
    rcases ih₂ hP₂ with ⟨E, hE₁, hE₂, hEv⟩
    have hL₁ : IKdProves ⟨(Γ₁' + {D}) + {(A.imp B).nablaIter (n + 1)}, some (A.nablaIter n)⟩ :=
      hD₂.castAnt (by ac_rfl)
    have hL₂ : IKdProves
        ⟨(Γ₁' + {D}) + {(A.imp B).nablaIter (n + 1)} + {B.nablaIter n}, some E⟩ :=
      (hE₁.weakL {D}).castAnt (by ac_rfl)
    have hLeft : IKdProves ⟨Γ₁' + {(A.imp B).nablaIter (n + 1)}, some (D.himp E)⟩ :=
      IKdProves.himpR ((IKdProves.impL n A B hL₁ hL₂).castAnt (by ac_rfl))
    have hRight : IKdProves ⟨Γ₂ + {D.himp E}, Δ⟩ := by
      simpa only [Formula.nablaIter_zero] using
        IKdProves.himpL (Γ := Γ₂) 0 D E
          (by simpa only [Formula.nablaIter_zero] using hD₁.weakL {D.himp E})
          (by simpa only [Formula.nablaIter_zero] using hE₂)
    refine ⟨D.himp E, hLeft, hRight, fun p hp ↦ ?_⟩
    simp only [Formula.vars_himp] at hp
    simp only [varsMultiset_add, varsMultiset_singleton, Formula.vars_nablaIter,
      Formula.vars_imp, succedentVars_some] at hDv hEv ⊢
    rcases hp with hpD | hpE
    · rcases hDv hpD with ⟨hpΓ₂, hp₁ | hpA⟩
      · exact ⟨hp₁, Or.inl hpΓ₂⟩
      · exact ⟨Or.inr (Or.inl hpA), Or.inl hpΓ₂⟩
    · rcases hEv hpE with ⟨hp₁ | hpB, hp₂⟩
      · exact ⟨hp₁, hp₂⟩
      · exact ⟨Or.inr (Or.inr hpB), hp₂⟩
  · have hP₁ : Sequent.mk ((Γ₁ + Γ₂') + {(A.imp B).nablaIter (n + 1)}) (some (A.nablaIter n)) =
        ⟨Γ₁ + (Γ₂' + {(A.imp B).nablaIter (n + 1)}), some (A.nablaIter n)⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    have hP₂ : Sequent.mk
        ((Γ₁ + Γ₂') + {(A.imp B).nablaIter (n + 1)} + {B.nablaIter n}) Δ =
        ⟨Γ₁ + (Γ₂' + {(A.imp B).nablaIter (n + 1)} + {B.nablaIter n}), Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    rcases ih₁ hP₁ with ⟨D, hD₁, hD₂, hDv⟩
    rcases ih₂ hP₂ with ⟨E, hE₁, hE₂, hEv⟩
    have hR₁ : IKdProves
        ⟨(Γ₂' + {D.and E}) + {(A.imp B).nablaIter (n + 1)}, some (A.nablaIter n)⟩ :=
      (ikdProves_andL1 D E hD₂).castAnt (by ac_rfl)
    have hR₂ : IKdProves
        ⟨(Γ₂' + {D.and E}) + {(A.imp B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩ :=
      (ikdProves_andL2 D E hE₂).castAnt (by ac_rfl)
    have hRight : IKdProves ⟨(Γ₂' + {(A.imp B).nablaIter (n + 1)}) + {D.and E}, Δ⟩ :=
      (IKdProves.impL n A B hR₁ hR₂).castAnt (by ac_rfl)
    refine ⟨D.and E, IKdProves.andR hD₁ hE₁, hRight, fun p hp ↦ ?_⟩
    simp only [Formula.vars_and] at hp
    simp only [varsMultiset_add, varsMultiset_singleton, Formula.vars_nablaIter,
      Formula.vars_imp, succedentVars_some] at hDv hEv ⊢
    rcases hp with hpD | hpE
    · rcases hDv hpD with ⟨hpΓ₁, hp₂ | hpA⟩
      · exact ⟨hpΓ₁, Or.inl hp₂⟩
      · exact ⟨hpΓ₁, Or.inl (Or.inr (Or.inl hpA))⟩
    · rcases hEv hpE with ⟨hpΓ₁, (hp₂ | hpB) | hpΔ⟩
      · exact ⟨hpΓ₁, Or.inl hp₂⟩
      · exact ⟨hpΓ₁, Or.inl (Or.inr (Or.inr hpB))⟩
      · exact ⟨hpΓ₁, Or.inr hpΔ⟩

private theorem interp_himpL {Γ₀ Γ₁ Γ₂ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (n : ℕ) (A B : Formula V)
    (hAnt : Γ₀ + {(A.himp B).nablaIter n} = Γ₁ + Γ₂)
    (ih₁ : ∀ {M₁ M₂ : Multiset (Formula V)} {Λ : Option (Formula V)},
      Sequent.mk (Γ₀ + {(A.himp B).nablaIter n}) (some (A.nablaIter n)) = ⟨M₁ + M₂, Λ⟩ →
      ∃ C : Formula V, IKdProves ⟨M₁, some C⟩ ∧ IKdProves ⟨M₂ + {C}, Λ⟩ ∧
        C.vars ⊆ varsMultiset M₁ ∩ (varsMultiset M₂ ∪ succedentVars Λ))
    (ih₂ : ∀ {M₁ M₂ : Multiset (Formula V)} {Λ : Option (Formula V)},
      Sequent.mk (Γ₀ + {B.nablaIter n}) Δ = ⟨M₁ + M₂, Λ⟩ →
      ∃ C : Formula V, IKdProves ⟨M₁, some C⟩ ∧ IKdProves ⟨M₂ + {C}, Λ⟩ ∧
        C.vars ⊆ varsMultiset M₁ ∩ (varsMultiset M₂ ∪ succedentVars Λ)) :
    ∃ C : Formula V, IKdProves ⟨Γ₁, some C⟩ ∧ IKdProves ⟨Γ₂ + {C}, Δ⟩ ∧
      C.vars ⊆ varsMultiset Γ₁ ∩ (varsMultiset Γ₂ ∪ succedentVars Δ) := by
  rcases multiset_add_singleton_eq_add.mp hAnt with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
  · have hP₁ : Sequent.mk ((Γ₁' + Γ₂) + {(A.himp B).nablaIter n}) (some (A.nablaIter n)) =
        ⟨Γ₂ + (Γ₁' + {(A.himp B).nablaIter n}), some (A.nablaIter n)⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    have hP₂ : Sequent.mk ((Γ₁' + Γ₂) + {B.nablaIter n}) Δ =
        ⟨(Γ₁' + {B.nablaIter n}) + Γ₂, Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    rcases ih₁ hP₁ with ⟨D, hD₁, hD₂, hDv⟩
    rcases ih₂ hP₂ with ⟨E, hE₁, hE₂, hEv⟩
    have hL₁ : IKdProves ⟨(Γ₁' + {D}) + {(A.himp B).nablaIter n}, some (A.nablaIter n)⟩ :=
      hD₂.castAnt (by ac_rfl)
    have hL₂ : IKdProves ⟨(Γ₁' + {D}) + {B.nablaIter n}, some E⟩ :=
      (hE₁.weakL {D}).castAnt (by ac_rfl)
    have hLeft : IKdProves ⟨Γ₁' + {(A.himp B).nablaIter n}, some (D.himp E)⟩ :=
      IKdProves.himpR ((IKdProves.himpL n A B hL₁ hL₂).castAnt (by ac_rfl))
    have hRight : IKdProves ⟨Γ₂ + {D.himp E}, Δ⟩ := by
      simpa only [Formula.nablaIter_zero] using
        IKdProves.himpL (Γ := Γ₂) 0 D E
          (by simpa only [Formula.nablaIter_zero] using hD₁.weakL {D.himp E})
          (by simpa only [Formula.nablaIter_zero] using hE₂)
    refine ⟨D.himp E, hLeft, hRight, fun p hp ↦ ?_⟩
    simp only [Formula.vars_himp] at hp
    simp only [varsMultiset_add, varsMultiset_singleton, Formula.vars_nablaIter,
      Formula.vars_himp, succedentVars_some] at hDv hEv ⊢
    rcases hp with hpD | hpE
    · rcases hDv hpD with ⟨hpΓ₂, hp₁ | hpA⟩
      · exact ⟨hp₁, Or.inl hpΓ₂⟩
      · exact ⟨Or.inr (Or.inl hpA), Or.inl hpΓ₂⟩
    · rcases hEv hpE with ⟨hpΓ₁' | hpB, hp₂⟩
      · exact ⟨Or.inl hpΓ₁', hp₂⟩
      · exact ⟨Or.inr (Or.inr hpB), hp₂⟩
  · have hP₁ : Sequent.mk ((Γ₁ + Γ₂') + {(A.himp B).nablaIter n}) (some (A.nablaIter n)) =
        ⟨Γ₁ + (Γ₂' + {(A.himp B).nablaIter n}), some (A.nablaIter n)⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    have hP₂ : Sequent.mk ((Γ₁ + Γ₂') + {B.nablaIter n}) Δ =
        ⟨Γ₁ + (Γ₂' + {B.nablaIter n}), Δ⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    rcases ih₁ hP₁ with ⟨D, hD₁, hD₂, hDv⟩
    rcases ih₂ hP₂ with ⟨E, hE₁, hE₂, hEv⟩
    have hR₁ : IKdProves
        ⟨(Γ₂' + {D.and E}) + {(A.himp B).nablaIter n}, some (A.nablaIter n)⟩ :=
      (ikdProves_andL1 D E hD₂).castAnt (by ac_rfl)
    have hR₂ : IKdProves ⟨(Γ₂' + {D.and E}) + {B.nablaIter n}, Δ⟩ :=
      (ikdProves_andL2 D E hE₂).castAnt (by ac_rfl)
    have hRight : IKdProves ⟨(Γ₂' + {(A.himp B).nablaIter n}) + {D.and E}, Δ⟩ :=
      (IKdProves.himpL n A B hR₁ hR₂).castAnt (by ac_rfl)
    refine ⟨D.and E, IKdProves.andR hD₁ hE₁, hRight, fun p hp ↦ ?_⟩
    simp only [Formula.vars_and] at hp
    simp only [varsMultiset_add, varsMultiset_singleton, Formula.vars_nablaIter,
      Formula.vars_himp, succedentVars_some] at hDv hEv ⊢
    rcases hp with hpD | hpE
    · rcases hDv hpD with ⟨hpΓ₁, hp₂ | hpA⟩
      · exact ⟨hpΓ₁, Or.inl hp₂⟩
      · exact ⟨hpΓ₁, Or.inl (Or.inr (Or.inl hpA))⟩
    · rcases hEv hpE with ⟨hpΓ₁, (hpΓ₂' | hpB) | hpΔ⟩
      · exact ⟨hpΓ₁, Or.inl (Or.inl hpΓ₂')⟩
      · exact ⟨hpΓ₁, Or.inl (Or.inr (Or.inr hpB))⟩
      · exact ⟨hpΓ₁, Or.inr hpΔ⟩

private theorem interp_impR {Γ₁ Γ₂ : Multiset (Formula V)} {A B : Formula V}
    (ih : ∀ {M₁ M₂ : Multiset (Formula V)} {Λ : Option (Formula V)},
      Sequent.mk (nablaMultiset 1 (Γ₁ + Γ₂) + {A}) (some B) = ⟨M₁ + M₂, Λ⟩ →
      ∃ C : Formula V, IKdProves ⟨M₁, some C⟩ ∧ IKdProves ⟨M₂ + {C}, Λ⟩ ∧
        C.vars ⊆ varsMultiset M₁ ∩ (varsMultiset M₂ ∪ succedentVars Λ)) :
    ∃ C : Formula V, IKdProves ⟨Γ₁, some C⟩ ∧ IKdProves ⟨Γ₂ + {C}, some (A.imp B)⟩ ∧
      C.vars ⊆ varsMultiset Γ₁ ∩ (varsMultiset Γ₂ ∪ succedentVars (some (A.imp B))) := by
  have hPrem : Sequent.mk (nablaMultiset 1 (Γ₁ + Γ₂) + {A}) (some B) =
      ⟨nablaMultiset 1 Γ₁ + (nablaMultiset 1 Γ₂ + {A}), some B⟩ := by
    rw [Sequent.mk.injEq, nablaMultiset_add_multiset, add_assoc]
    exact ⟨rfl, rfl⟩
  rcases ih hPrem with ⟨D, hD₁, hD₂, hDv⟩
  have hLeft : IKdProves ⟨Γ₁, some D.box⟩ := by
    rw [Formula.box_def]
    exact IKdProves.impR (hD₁.weakL {.top})
  have hBoxPrem : IKdProves ⟨nablaMultiset 1 (Γ₂ + {D.box}) + {A}, some B⟩ := by
    have h₁ := ikdProves_nabla_box_left hD₂
    have hEq : (nablaMultiset 1 Γ₂ + {A}) + {.nabla D.box} =
        nablaMultiset 1 (Γ₂ + {D.box}) + {A} := by
      rw [nablaMultiset_add_multiset, nablaMultiset_singleton, Formula.nablaIter_one]
      ac_rfl
    exact h₁.castAnt hEq
  refine ⟨D.box, hLeft, IKdProves.impR hBoxPrem, ?_⟩
  simpa only [Formula.vars_box, varsMultiset_nablaMultiset, varsMultiset_add,
    varsMultiset_singleton, succedentVars_some, Formula.vars_imp, Set.union_assoc] using hDv

private theorem ikdTree_craig_interpolation {S : Sequent V} (d : IKdTree ∅ S) :
    ∀ {Γ₁ Γ₂ : Multiset (Formula V)} {Δ : Option (Formula V)},
      S = ⟨Γ₁ + Γ₂, Δ⟩ →
      ∃ C : Formula V,
        IKdProves ⟨Γ₁, some C⟩ ∧
        IKdProves ⟨Γ₂ + {C}, Δ⟩ ∧
        C.vars ⊆ varsMultiset Γ₁ ∩ (varsMultiset Γ₂ ∪ succedentVars Δ) := by
  induction d with
  | byAssumption hS => cases hS
  | idAtom p =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    rcases multiset_add_eq_singleton hAnt.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.atom p, .idAtom p, (IKdProves.idAtom p).castAnt (by simp), by simp⟩
    · exact ⟨.top, .topR, (IKdProves.idAtom p).weakL {.top}, by simp⟩
  | botL =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    rcases multiset_add_eq_singleton hAnt.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.bot, IKdProves.botL.weakR .bot, IKdProves.botL.castAnt (by simp), by simp⟩
    · exact ⟨.top, .topR, IKdProves.botL.weakL {.top}, by simp⟩
  | topR =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    rcases multiset_add_eq_zero hAnt.symm with ⟨rfl, rfl⟩
    exact ⟨.top, .topR, IKdProves.topR.weakL {.top}, by simp⟩
  | @weakL Γ₀ Δ₀ Θ _ ih =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    exact interp_weakL hAnt ih
  | weakR A _ ih =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    rcases ih rfl with ⟨C, hC₁, hC₂, hCv⟩
    refine ⟨C, hC₁, hC₂.weakR A, fun p hp ↦ ?_⟩
    rcases hCv hp with ⟨hp₁, hp₂⟩
    simp only [succedentVars_none, Set.union_empty] at hp₂
    exact ⟨hp₁, Or.inl hp₂⟩
  | @andL Γ₀ Δ₀ n A B _ ih =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    exact interp_andL n A B hAnt ih
  | andR _ _ ih₁ ih₂ =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    rcases ih₁ rfl with ⟨D, hD₁, hD₂, hDv⟩
    rcases ih₂ rfl with ⟨E, hE₁, hE₂, hEv⟩
    refine ⟨D.and E, IKdProves.andR hD₁ hE₁,
      IKdProves.andR (ikdProves_andL1 D E hD₂) (ikdProves_andL2 D E hE₂), fun p hp ↦ ?_⟩
    simp only [Formula.vars_and] at hp
    simp only [succedentVars_some, Formula.vars_and] at hDv hEv ⊢
    rcases hp with hpD | hpE
    · rcases hDv hpD with ⟨h₁, h₂ | hA⟩
      · exact ⟨h₁, Or.inl h₂⟩
      · exact ⟨h₁, Or.inr (Or.inl hA)⟩
    · rcases hEv hpE with ⟨h₁, h₂ | hB⟩
      · exact ⟨h₁, Or.inl h₂⟩
      · exact ⟨h₁, Or.inr (Or.inr hB)⟩
  | @orL Γ₀ Δ₀ n A B _ _ ih₁ ih₂ =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    exact interp_orL n A B hAnt ih₁ ih₂
  | orR1 A B _ ih =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    rcases ih rfl with ⟨C, hC₁, hC₂, hCv⟩
    refine ⟨C, hC₁, hC₂.orR1 A B, fun p hp ↦ ?_⟩
    rcases hCv hp with ⟨h₁, h₂⟩
    simp only [succedentVars_some] at h₂
    simp only [succedentVars_some, Formula.vars_or]
    exact ⟨h₁, h₂.elim Or.inl (fun hA ↦ Or.inr (Or.inl hA))⟩
  | orR2 A B _ ih =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    rcases ih rfl with ⟨C, hC₁, hC₂, hCv⟩
    refine ⟨C, hC₁, hC₂.orR2 A B, fun p hp ↦ ?_⟩
    rcases hCv hp with ⟨h₁, h₂⟩
    simp only [succedentVars_some] at h₂
    simp only [succedentVars_some, Formula.vars_or]
    exact ⟨h₁, h₂.elim Or.inl (fun hB ↦ Or.inr (Or.inr hB))⟩
  | @impL Γ₀ Δ₀ n A B _ _ ih₁ ih₂ =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    exact interp_impL n A B hAnt ih₁ ih₂
  | @impR Γ₀ A B _ ih =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    exact interp_impR ih
  | @himpL Γ₀ Δ₀ n A B _ _ ih₁ ih₂ =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    exact interp_himpL n A B hAnt ih₁ ih₂
  | @himpR Γ₀ A B _ ih =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    have hPrem : Sequent.mk ((Γ₁ + Γ₂) + {A}) (some B) = ⟨Γ₁ + (Γ₂ + {A}), some B⟩ := by
      rw [Sequent.mk.injEq, add_assoc]
      exact ⟨rfl, rfl⟩
    rcases ih hPrem with ⟨C, hC₁, hC₂, hCv⟩
    refine ⟨C, hC₁, IKdProves.himpR (hC₂.castAnt (by ac_rfl)), ?_⟩
    simpa only [varsMultiset_add, varsMultiset_singleton, succedentVars_some,
      Formula.vars_himp, Set.union_assoc] using hCv
  | @ruleN Γ₀ Δ₀ _ ih =>
    intro Γ₁ Γ₂ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    rcases multiset_add_eq_nablaMultiset_one hAnt.symm with ⟨Γ₁', Γ₂', rfl, rfl, rfl⟩
    rcases ih rfl with ⟨D, hD₁, hD₂, hDv⟩
    have hRight : IKdProves ⟨nablaMultiset 1 Γ₂' + {.nabla D}, Δ₀.map Formula.nabla⟩ := by
      have hEq : nablaMultiset 1 (Γ₂' + {D}) = nablaMultiset 1 Γ₂' + {.nabla D} := by
        rw [nablaMultiset_add_multiset, nablaMultiset_singleton, Formula.nablaIter_one]
      exact hD₂.ruleN.castAnt hEq
    refine ⟨.nabla D, hD₁.ruleN, hRight, ?_⟩
    simpa only [Formula.vars_nabla, varsMultiset_nablaMultiset, succedentVars_map_nabla] using hDv

end MaeharaInterpolation

/-- Sequent-level Maehara interpolation for $\mathbf{iK_d}$: whenever
$\mathbf{iK_d} \vdash \Gamma_1, \Gamma_2 \Rightarrow \Delta$, there exists a formula
$C \in \mathcal{L}$ such that $\mathbf{iK_d} \vdash \Gamma_1 \Rightarrow C$,
$\mathbf{iK_d} \vdash \Gamma_2, C \Rightarrow \Delta$, and
$V(C) \subseteq V(\Gamma_1) \cap (V(\Gamma_2) \cup V(\Delta))$. -/
theorem ikdProves_craig_interpolation {V : Type u}
    {Γ₁ Γ₂ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (h : IKdProves ⟨Γ₁ + Γ₂, Δ⟩) :
    ∃ C : Formula V,
      IKdProves ⟨Γ₁, some C⟩ ∧
      IKdProves ⟨Γ₂ + {C}, Δ⟩ ∧
      C.vars ⊆ varsMultiset Γ₁ ∩ (varsMultiset Γ₂ ∪ succedentVars Δ) := by
  rw [ikdProves_def, ikdProvesFrom_def] at h
  rcases h with ⟨d⟩
  exact ikdTree_craig_interpolation d rfl

/-- The basic intuitionistic dynamic topological logic $\mathsf{iK_d}$ enjoys the Craig
interpolation property. -/
theorem hasCraigInterpolation_ikdLogic (V : Type u) : HasCraigInterpolation (ikdLogic V) := by
  intro A B hAB
  have hSeq : IKdProves ⟨{A} + 0, some B⟩ := by
    simpa only [add_zero] using
      (ikdProves_empty_imp_iff A B).mp (mem_ikdLogic_iff_ikdProves.mp hAB)
  rcases ikdProves_craig_interpolation hSeq with ⟨C, hAC, hCB, hVars⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · exact mem_ikdLogic_iff_ikdProves.mpr ((ikdProves_empty_imp_iff A C).mpr hAC)
  · have hCB' : IKdProves ⟨{C}, some B⟩ := by simpa only [zero_add] using hCB
    exact mem_ikdLogic_iff_ikdProves.mpr ((ikdProves_empty_imp_iff C B).mpr hCB')
  · simpa only [varsMultiset_singleton, varsMultiset_zero, succedentVars_some,
      Set.empty_union] using hVars

/-! ### Deductive Interpolation for $\mathbf{iK_d^+}$ -/

/-- Deductive interpolation for $\mathbf{iK_d^+}$: for all formulas $A, B \in \mathcal{L}$, if
$\{\Rightarrow A\} \vdash_{\mathbf{iK_d^+}} \, \Rightarrow B$, then there exists an interpolant
$C \in \mathcal{L}$ such that $\{\Rightarrow A\} \vdash_{\mathbf{iK_d^+}} \, \Rightarrow C$,
$\{\Rightarrow C\} \vdash_{\mathbf{iK_d^+}} \, \Rightarrow B$, and
$V(C) \subseteq V(A) \cap V(B)$. -/
theorem ikdPlus_deductive_interpolation {V : Type u} {A B : Formula V}
    (h : IKdPlusProvesFrom {⟨0, some A⟩} ⟨0, some B⟩) :
    ∃ C : Formula V,
      IKdPlusProvesFrom {⟨0, some A⟩} ⟨0, some C⟩ ∧
      IKdPlusProvesFrom {⟨0, some C⟩} ⟨0, some B⟩ ∧
      C.vars ⊆ A.vars ∩ B.vars := by
  rcases (ikdPlusProvesFrom_singleton_iff_multiset 0 (some B) A).mp h with ⟨Ξ, hΞ, hProv⟩
  have hSeq : IKdProves ⟨Ξ + 0, some B⟩ := by
    simpa only [zero_add, add_zero] using hProv
  rcases ikdProves_craig_interpolation hSeq with ⟨C, hAC, hCB, hVars⟩
  refine ⟨C, ?_, ?_, fun p hp ↦ ?_⟩
  · refine (ikdPlusProvesFrom_singleton_iff_multiset 0 (some C) A).mpr ⟨Ξ, hΞ, ?_⟩
    simpa only [zero_add] using hAC
  · refine (ikdPlusProvesFrom_singleton_iff_multiset 0 (some B) C).mpr ⟨{C}, ?_, hCB⟩
    intro D hD
    rw [Multiset.mem_singleton] at hD
    subst hD
    exact Formula.mem_variants_iff.mpr .refl
  · rcases hVars hp with ⟨hpΞ, hpB⟩
    simp only [varsMultiset_zero, succedentVars_some, Set.empty_union] at hpB
    rcases mem_varsMultiset.mp hpΞ with ⟨D, hD, hpD⟩
    have hVar : A.IsVariant D := Formula.mem_variants_iff.mp (hΞ D hD)
    rw [hVar.vars_eq] at hpD
    exact ⟨hpD, hpB⟩

end Papers.arxiv_2502_09456

end
