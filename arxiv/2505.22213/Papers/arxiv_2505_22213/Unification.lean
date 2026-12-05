module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22213.Syntax

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# First-Order Unification and Idempotent Most General Unifiers

This module defines unifiers, most general unifiers (`IsMGU`), and idempotent most general
unifiers (`IsIdempotentMGU`) for first-order terms over an arbitrary signature `L`, and proves
Robinson's theorem that every unifiable pair of terms admits an idempotent MGU (Section 2 of
*Partial Redundancy in Saturation*, `arXiv:2505.22213`).

## Main definitions

- `IsUnifier`: `s.subst σ = t.subst σ`.
- `IsMGU`: `σ` is a most general unifier of `s` and `t`.
- `IsIdempotentMGU`: `σ` is an idempotent MGU of `s` and `t`.

## Main results

- `exists_idempotentMGU_of_unifiable`: every unifiable pair of terms admits an idempotent MGU.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder FirstOrder.Language

universe u v w

/-- `σ` is a unifier of `s` and `t`. -/
@[expose] def IsUnifier {L : Language.{u, v}} {V : Type w} (σ : Subst L V) (s t : L.Term V) :
    Prop :=
  s.subst σ = t.subst σ

theorem isUnifier_iff {L : Language.{u, v}} {V : Type w} {σ : Subst L V} {s t : L.Term V} :
    IsUnifier σ s t ↔ s.subst σ = t.subst σ :=
  Iff.rfl

theorem IsUnifier.eq {L : Language.{u, v}} {V : Type w} {σ : Subst L V} {s t : L.Term V}
    (h : IsUnifier σ s t) : s.subst σ = t.subst σ :=
  h

/-- `σ` is a most general unifier (MGU) of `s` and `t`. -/
@[expose] def IsMGU {L : Language.{u, v}} {V : Type w} (σ : Subst L V) (s t : L.Term V) : Prop :=
  IsUnifier σ s t ∧ ∀ η : Subst L V, IsUnifier η s t → ∃ μ : Subst L V, σ.comp μ = η

/-- `σ` is an idempotent most general unifier of `s` and `t`. -/
@[expose] def IsIdempotentMGU {L : Language.{u, v}} {V : Type w} (σ : Subst L V)
    (s t : L.Term V) : Prop :=
  IsMGU σ s t ∧ σ.comp σ = σ

theorem IsIdempotentMGU.comp_eq_of_isUnifier {L : Language.{u, v}} {V : Type w}
    {σ η : Subst L V} {s t : L.Term V} (hσ : IsIdempotentMGU σ s t) (hη : IsUnifier η s t) :
    σ.comp η = η := by
  obtain ⟨⟨_, hmgu⟩, hidem⟩ := hσ
  obtain ⟨μ, rfl⟩ := hmgu η hη
  rw [← Subst.comp_assoc, hidem]

private def eqListVars {L : Language.{u, v}} {V : Type w} [DecidableEq V] :
    List (L.Term V × L.Term V) → Finset V
  | [] => ∅
  | (s, t) :: rest => s.varFinset ∪ t.varFinset ∪ eqListVars rest

private def eqListSize {L : Language.{u, v}} {V : Type w} :
    List (L.Term V × L.Term V) → ℕ
  | [] => 0
  | (s, t) :: rest => termSize s + termSize t + eqListSize rest

private def UnifiesList {L : Language.{u, v}} {V : Type w} (σ : Subst L V)
    (eqs : List (L.Term V × L.Term V)) : Prop :=
  ∀ p ∈ eqs, p.1.subst σ = p.2.subst σ

private lemma eqListVars_append {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (l₁ l₂ : List (L.Term V × L.Term V)) :
    eqListVars (l₁ ++ l₂) = eqListVars l₁ ∪ eqListVars l₂ := by
  induction l₁ with
  | nil => simp [eqListVars]
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp [eqListVars, ih, Finset.union_assoc]

private lemma eqListSize_append {L : Language.{u, v}} {V : Type w}
    (l₁ l₂ : List (L.Term V × L.Term V)) :
    eqListSize (l₁ ++ l₂) = eqListSize l₁ + eqListSize l₂ := by
  induction l₁ with
  | nil => simp [eqListSize]
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp [eqListSize, ih, Nat.add_assoc]

private lemma eqListVars_ofFn {L : Language.{u, v}} {V : Type w} [DecidableEq V] {n : ℕ}
    (ts us : Fin n → L.Term V) :
    eqListVars (List.ofFn (fun i ↦ (ts i, us i))) =
      (Finset.univ.biUnion fun i ↦ (ts i).varFinset) ∪
      (Finset.univ.biUnion fun i ↦ (us i).varFinset) := by
  induction n with
  | zero => simp [eqListVars]
  | succ n ih =>
    rw [List.ofFn_succ, eqListVars, ih]
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
    tauto

private lemma eqListSize_ofFn {L : Language.{u, v}} {V : Type w} {n : ℕ}
    (ts us : Fin n → L.Term V) :
    eqListSize (List.ofFn (fun i ↦ (ts i, us i))) =
      (∑ i, termSize (ts i)) + (∑ i, termSize (us i)) := by
  induction n with
  | zero => simp [eqListSize]
  | succ n ih =>
    rw [List.ofFn_succ, eqListSize, ih, Fin.sum_univ_succ, Fin.sum_univ_succ]
    omega

private lemma eqListVars_subst_single_subset {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    (x : V) (t : L.Term V) (hx : x ∉ t.varFinset) (rest : List (L.Term V × L.Term V)) :
    eqListVars (rest.map (fun p ↦ (p.1.subst (Subst.single x t),
      p.2.subst (Subst.single x t)))) ⊆
      (t.varFinset ∪ eqListVars rest).erase x := by
  have hterm : ∀ u : L.Term V, (u.subst (Subst.single x t)).varFinset ⊆
      (t.varFinset ∪ u.varFinset).erase x := by
    intro u y hy
    rw [term_varFinset_subst, Finset.mem_biUnion] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    rw [Finset.mem_erase, Finset.mem_union]
    by_cases hzx : z = x
    · subst hzx
      simp only [Subst.single_self] at hyz
      exact ⟨fun h ↦ hx (h ▸ hyz), Or.inl hyz⟩
    · simp only [Subst.single_of_ne hzx, Term.varFinset, Finset.mem_singleton] at hyz
      subst hyz
      exact ⟨hzx, Or.inr hz⟩
  induction rest with
  | nil => simp [eqListVars]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [List.map_cons, eqListVars]
    intro y hy
    simp only [Finset.mem_union] at hy
    rcases hy with (hy | hy) | hy
    · have h1 := hterm u hy
      simp only [Finset.mem_erase, Finset.mem_union] at h1 ⊢
      exact ⟨h1.1, by tauto⟩
    · have h2 := hterm v hy
      simp only [Finset.mem_erase, Finset.mem_union] at h2 ⊢
      exact ⟨h2.1, by tauto⟩
    · have h3 := ih hy
      simp only [Finset.mem_erase, Finset.mem_union] at h3 ⊢
      exact ⟨h3.1, by tauto⟩

private lemma exists_strong_mgu_list {L : Language.{u, v}} {V : Type w}
    (eqs : List (L.Term V × L.Term V)) (hunif : ∃ η : Subst L V, UnifiesList η eqs) :
    ∃ σ : Subst L V, UnifiesList σ eqs ∧ ∀ η : Subst L V, UnifiesList η eqs → σ.comp η = η := by
  classical
  let measure : List (L.Term V × L.Term V) → ℕ ×ₗ ℕ :=
    fun l ↦ toLex ((eqListVars l).card, eqListSize l)
  have hwf : WellFounded (fun l₁ l₂ : List (L.Term V × L.Term V) ↦ measure l₁ < measure l₂) :=
    InvImage.wf measure wellFounded_lt
  refine hwf.induction eqs (C := fun eqs ↦
    (∃ η : Subst L V, UnifiesList η eqs) →
    ∃ σ : Subst L V, UnifiesList σ eqs ∧
      ∀ η : Subst L V, UnifiesList η eqs → σ.comp η = η) ?_ hunif
  intro eqs ih ⟨η₀, hη₀⟩
  cases eqs with
  | nil =>
    refine ⟨Subst.id, ?_, fun η _ ↦ Subst.id_comp η⟩
    intro _ hp
    cases hp
  | cons p rest =>
    rcases p with ⟨s, t⟩
    have hst₀ : s.subst η₀ = t.subst η₀ := hη₀ (s, t) (by simp)
    have hrest₀ : UnifiesList η₀ rest := fun q hq ↦ hη₀ q (by simp [hq])
    by_cases hst : s = t
    · subst hst
      have hmeas : measure rest < measure ((s, s) :: rest) := by
        have hsub : eqListVars rest ⊆ eqListVars ((s, s) :: rest) := by
          intro y hy; simp [eqListVars, hy]
        have hcard := Finset.card_le_card hsub
        have hsize : eqListSize rest < eqListSize ((s, s) :: rest) := by
          have := termSize_pos s
          simp only [eqListSize]; omega
        rcases eq_or_lt_of_le hcard with hceq | hclt
        · exact Prod.Lex.right' _ (le_of_eq hceq) hsize
        · exact Prod.Lex.left _ _ hclt
      obtain ⟨σ, hσ, hgen⟩ := ih rest hmeas ⟨η₀, hrest₀⟩
      refine ⟨σ, ?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rfl
        · exact hσ q hq
      · intro η hη
        exact hgen η (fun q hq ↦ hη q (by simp [hq]))
    · cases s with
      | var x =>
        have hx_not_mem : x ∉ t.varFinset := by
          intro hx
          have hlt := termSize_lt_subst_of_mem_ne_var hx (Ne.symm hst) η₀
          rw [← hst₀, Term.subst] at hlt
          exact Nat.lt_irrefl _ hlt
        let τ : Subst L V := Subst.single x t
        let rest' := rest.map (fun q ↦ (q.1.subst τ, q.2.subst τ))
        have hτ_comp : ∀ η : Subst L V, η x = t.subst η → τ.comp η = η := by
          intro η hη
          ext y
          rw [Subst.comp_apply]
          by_cases hyx : y = x
          · subst hyx
            simp only [τ, Subst.single_self, hη]
          · simp only [τ, Subst.single_of_ne hyx, Term.subst]
        have hτ_t : t.subst τ = t := by
          conv_rhs => rw [← Term.subst_var t]
          apply term_subst_eq_of_eq_on_varFinset
          intro y hy
          have hyx : y ≠ x := fun h ↦ hx_not_mem (h ▸ hy)
          exact Subst.single_of_ne hyx t
        have hmeas : measure rest' < measure ((Term.var x, t) :: rest) := by
          apply Prod.Lex.left
          have hsub := eqListVars_subst_single_subset x t hx_not_mem rest
          have hxmem : x ∈ eqListVars ((Term.var x, t) :: rest) := by
            simp [eqListVars, Term.varFinset]
          have hsub2 : (t.varFinset ∪ eqListVars rest).erase x ⊆
              (eqListVars ((Term.var x, t) :: rest)).erase x := by
            intro y hy
            rw [Finset.mem_erase] at hy ⊢
            refine ⟨hy.1, ?_⟩
            simp only [eqListVars, Finset.mem_union] at hy ⊢
            tauto
          calc (eqListVars rest').card
              ≤ ((eqListVars ((Term.var x, t) :: rest)).erase x).card :=
                Finset.card_le_card (hsub.trans hsub2)
            _ < (eqListVars ((Term.var x, t) :: rest)).card :=
                Finset.card_erase_lt_of_mem hxmem
        have hrest'₀ : UnifiesList η₀ rest' := by
          intro q hq
          rw [List.mem_map] at hq
          obtain ⟨q₀, hq₀, rfl⟩ := hq
          rw [Subst.term_subst_comp, Subst.term_subst_comp, hτ_comp η₀ hst₀]
          exact hrest₀ q₀ hq₀
        obtain ⟨σ', hσ', hgen'⟩ := ih rest' hmeas ⟨η₀, hrest'₀⟩
        refine ⟨τ.comp σ', ?_, ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · rw [← Subst.term_subst_comp, ← Subst.term_subst_comp, Term.subst, hτ_t]
            simp only [τ, Subst.single_self]
          · rw [← Subst.term_subst_comp, ← Subst.term_subst_comp]
            exact hσ' _ (List.mem_map_of_mem hq)
        · intro η hη
          have hηx : η x = t.subst η := hη (Term.var x, t) (by simp)
          have hη' : UnifiesList η rest' := by
            intro q hq
            rw [List.mem_map] at hq
            obtain ⟨q₀, hq₀, rfl⟩ := hq
            rw [Subst.term_subst_comp, Subst.term_subst_comp, hτ_comp η hηx]
            exact hη q₀ (by simp [hq₀])
          rw [Subst.comp_assoc, hgen' η hη', hτ_comp η hηx]
      | func f ts =>
        cases t with
        | var x =>
          have hx_not_mem : x ∉ (Term.func f ts).varFinset := by
            intro hx
            have hlt := termSize_lt_subst_of_mem_ne_var hx hst η₀
            rw [hst₀, Term.subst] at hlt
            exact Nat.lt_irrefl _ hlt
          let τ : Subst L V := Subst.single x (Term.func f ts)
          let rest' := rest.map (fun q ↦ (q.1.subst τ, q.2.subst τ))
          have hτ_comp : ∀ η : Subst L V, (Term.func f ts).subst η = η x → τ.comp η = η := by
            intro η hη
            ext y
            rw [Subst.comp_apply]
            by_cases hyx : y = x
            · subst hyx
              simp only [τ, Subst.single_self, hη]
            · simp only [τ, Subst.single_of_ne hyx, Term.subst]
          have hτ_s : (Term.func f ts).subst τ = Term.func f ts := by
            conv_rhs => rw [← Term.subst_var (Term.func f ts)]
            apply term_subst_eq_of_eq_on_varFinset
            intro y hy
            have hyx : y ≠ x := fun h ↦ hx_not_mem (h ▸ hy)
            exact Subst.single_of_ne hyx (Term.func f ts)
          have hmeas : measure rest' < measure ((Term.func f ts, Term.var x) :: rest) := by
            apply Prod.Lex.left
            have hsub := eqListVars_subst_single_subset x (Term.func f ts) hx_not_mem rest
            have hxmem : x ∈ eqListVars ((Term.func f ts, Term.var x) :: rest) := by
              simp [eqListVars, Term.varFinset]
            have hsub2 : ((Term.func f ts).varFinset ∪ eqListVars rest).erase x ⊆
                (eqListVars ((Term.func f ts, Term.var x) :: rest)).erase x := by
              intro y hy
              rw [Finset.mem_erase] at hy ⊢
              refine ⟨hy.1, ?_⟩
              simp only [eqListVars, Finset.mem_union] at hy ⊢
              tauto
            calc (eqListVars rest').card
                ≤ ((eqListVars ((Term.func f ts, Term.var x) :: rest)).erase x).card :=
                  Finset.card_le_card (hsub.trans hsub2)
              _ < (eqListVars ((Term.func f ts, Term.var x) :: rest)).card :=
                  Finset.card_erase_lt_of_mem hxmem
          have hrest'₀ : UnifiesList η₀ rest' := by
            intro q hq
            rw [List.mem_map] at hq
            obtain ⟨q₀, hq₀, rfl⟩ := hq
            rw [Subst.term_subst_comp, Subst.term_subst_comp, hτ_comp η₀ hst₀]
            exact hrest₀ q₀ hq₀
          obtain ⟨σ', hσ', hgen'⟩ := ih rest' hmeas ⟨η₀, hrest'₀⟩
          refine ⟨τ.comp σ', ?_, ?_⟩
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · rw [← Subst.term_subst_comp, ← Subst.term_subst_comp, hτ_s, Term.subst]
              simp only [τ, Subst.single_self]
            · rw [← Subst.term_subst_comp, ← Subst.term_subst_comp]
              exact hσ' _ (List.mem_map_of_mem hq)
          · intro η hη
            have hηx : (Term.func f ts).subst η = η x := hη (Term.func f ts, Term.var x) (by simp)
            have hη' : UnifiesList η rest' := by
              intro q hq
              rw [List.mem_map] at hq
              obtain ⟨q₀, hq₀, rfl⟩ := hq
              rw [Subst.term_subst_comp, Subst.term_subst_comp, hτ_comp η hηx]
              exact hη q₀ (by simp [hq₀])
            rw [Subst.comp_assoc, hgen' η hη', hτ_comp η hηx]
        | func g us =>
          simp only [Term.subst] at hst₀
          obtain ⟨hn, hfg, hargs₀⟩ := term_func_inj hst₀
          subst hn
          subst hfg
          let eqs' := List.ofFn (fun i ↦ (ts i, us i)) ++ rest
          have hvars : eqListVars eqs' = eqListVars ((Term.func f ts, Term.func f us) :: rest) := by
            simp only [eqs', eqListVars_append, eqListVars_ofFn, eqListVars, Term.varFinset]
          have hsize : eqListSize eqs' < eqListSize ((Term.func f ts, Term.func f us) :: rest) := by
            simp only [eqs', eqListSize_append, eqListSize_ofFn, eqListSize, termSize_func]
            omega
          have hmeas : measure eqs' < measure ((Term.func f ts, Term.func f us) :: rest) :=
            Prod.Lex.right' _ (le_of_eq (congrArg Finset.card hvars)) hsize
          have heqs'₀ : UnifiesList η₀ eqs' := by
            intro q hq
            rw [List.mem_append] at hq
            rcases hq with hq | hq
            · rw [List.mem_ofFn] at hq
              obtain ⟨i, rfl⟩ := hq
              exact congrFun hargs₀ i
            · exact hrest₀ q hq
          obtain ⟨σ, hσ, hgen⟩ := ih eqs' hmeas ⟨η₀, heqs'₀⟩
          refine ⟨σ, ?_, ?_⟩
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · simp only [Term.subst]
              congr 1
              funext i
              exact hσ (ts i, us i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
            · exact hσ q (List.mem_append_right _ hq)
          · intro η hη
            apply hgen η
            intro q hq
            rw [List.mem_append] at hq
            rcases hq with hq | hq
            · rw [List.mem_ofFn] at hq
              obtain ⟨i, rfl⟩ := hq
              have hft : (Term.func f ts).subst η = (Term.func f us).subst η :=
                hη (Term.func f ts, Term.func f us) (by simp)
              simp only [Term.subst] at hft
              obtain ⟨_, _, hargs⟩ := term_func_inj hft
              exact congrFun hargs i
            · exact hη q (by simp [hq])

/-- Robinson's unification theorem: every unifiable pair of terms admits an idempotent MGU. -/
theorem exists_idempotentMGU_of_unifiable {L : Language.{u, v}} {V : Type w}
    {s t : L.Term V} (h : ∃ η : Subst L V, IsUnifier η s t) :
    ∃ σ : Subst L V, IsIdempotentMGU σ s t := by
  classical
  obtain ⟨η, hη⟩ := h
  obtain ⟨σ, hσ, hgen⟩ := exists_strong_mgu_list [(s, t)] ⟨η, by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hη⟩
  have hσu : IsUnifier σ s t := hσ (s, t) (by simp)
  refine ⟨σ, ⟨hσu, fun η' hη' ↦ ⟨η', hgen η' ?_⟩⟩, hgen σ hσ⟩
  intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hη'

end Papers.arxiv_2505_22213

end
