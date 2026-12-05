module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Caires, "Thread and Memory-Safe
   Programming with CLASS", arXiv:2505.20848, https://arxiv.org/abs/2505.20848, DOI:
   https://doi.org/10.4204/EPTCS.420.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20848.CoreSyntax

/-!
# CLASS Typing Metatheory, Propositions-as-Types Soundness, and Cell Protocol Compliance

This module proves the structural metatheory of the CLASS typing judgment (`Typing`):

- nominal equivariance under channel bijections (`Typing.perm`),
- value-substitution preservation (`Typing.substInt`, `Typing.substStr`),
- channel-occurrence and context-uniqueness (`Typing.nodup_chans`, `Typing.mem_allChans`),
- weight lower bounds (`Typing.weight_ge_three_card`) and discardable-context disposal,
- Propositions-as-Types soundness (`typing_to_cll_proof`) into `Cslib.Logic.CLL.Proof`,
- reference-cell protocol compliance (`cell_protocol_sound`) for `(take; put)*; drop`.
-/

public section

namespace Papers.arxiv_2505_20848

open Cslib.Logic.CLL

/-- Two association lists with identical key lists agree on key lookup existence. -/
theorem lookup_exists_of_map_fst {α β γ : Type*} [DecidableEq α]
    {l₁ : List (α × β)} {l₂ : List (α × γ)} (hkeys : l₁.map Prod.fst = l₂.map Prod.fst)
    {k : α} {v : γ} (h : l₂.lookup k = some v) :
    ∃ u, l₁.lookup k = some u := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [List.lookup] at h
    | cons _ _ => simp at hkeys
  | cons p₁ r₁ ih =>
    cases l₂ with
    | nil => simp at hkeys
    | cons p₂ r₂ =>
      cases p₁ with
      | mk k₁ v₁ =>
        cases p₂ with
        | mk k₂ v₂ =>
          simp only [List.map_cons, List.cons.injEq] at hkeys
          rcases hkeys with ⟨rfl, hrest⟩
          simp only [List.lookup] at h ⊢
          by_cases hkeq : k == k₁
          · simp [hkeq]
          · simp only [hkeq] at h ⊢
            exact ih hrest h

/-- Every key-value pair returned by `List.lookup` belongs to the association list. -/
theorem mem_of_lookup_eq_some {α β : Type*} [DecidableEq α] {l : List (α × β)}
    {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    cases p with
    | mk a b =>
      simp only [List.lookup] at h
      by_cases hka : k == a
      · simp only [hka, Option.some.injEq] at h
        have hkeq : k = a := beq_iff_eq.mp hka
        subst hkeq; subst h
        simp
      · simp only [hka] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- If an association list has distinct keys, every member pair is returned by `List.lookup`. -/
theorem lookup_eq_some_of_mem_nodup {α β : Type*} [DecidableEq α] {l : List (α × β)}
    (hnodup : (l.map Prod.fst).Nodup) {k : α} {v : β} (hmem : (k, v) ∈ l) :
    l.lookup k = some v := by
  induction l with
  | nil => simp at hmem
  | cons p rest ih =>
    cases p with
    | mk a b =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · cases hhead
        simp [List.lookup]
      · have hne : k ≠ a := fun heq ↦ by
          subst heq
          exact hnodup.1 (List.mem_map.mpr ⟨(k, v), htail, rfl⟩)
        have hbeq : (k == a) = false := beq_false_of_ne hne
        simp [List.lookup, hbeq, ih hnodup.2 htail]

/-- `List.lookup` commutes with mapping on the value component. -/
theorem lookup_map_snd {α β γ : Type*} [DecidableEq α] (f : β → γ)
    (l : List (α × β)) (k : α) :
    (l.map (fun p ↦ (p.1, f p.2))).lookup k = (l.lookup k).map f := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk a b =>
      simp only [List.map_cons, List.lookup]
      by_cases h : k == a
      · simp [h]
      · simp [h, ih]

/-- Nominal equivariance: applying any channel bijection `σ` preserves CLASS typing. -/
theorem Typing.perm {Γ : LCtx} {p : Process} (σ : Equiv.Perm Chan) (h : Typing Γ p) :
    Typing (LCtx.mapChans σ Γ) (p.perm σ) := by
  induction h with
  | zero => exact .zero
  | par _ _ hdisj ihp ihq =>
    rw [LCtx.mapChans_add]
    exact .par ihp ihq (hdisj.mapChans σ)
  | cut _ _ hx₁ hx₂ hdisj ihp ihq =>
    rw [LCtx.mapChans_cons] at ihp ihq
    rw [LCtx.mapChans_add]
    exact .cut ihp ihq (by simpa [LCtx.mem_chans_mapChans_apply] using hx₁)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₂) (hdisj.mapChans σ)
  | fwd hne =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_cons, LCtx.mapChans_zero]
    exact .fwd (fun heq ↦ hne (σ.injective heq))
  | println _ ih => exact .println ih
  | close =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_zero]
    exact .close
  | wait _ hx ih =>
    rw [LCtx.mapChans_cons]
    exact .wait ih (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | valInt =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_zero]
    exact .valInt
  | letInt _ hx ih =>
    rw [LCtx.mapChans_cons]
    exact .letInt ih (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | valStr =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_zero]
    exact .valStr
  | letStr _ hx ih =>
    rw [LCtx.mapChans_cons]
    exact .letStr ih (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | send _ _ hy hx₁ hx₂ hdisj ihp ihq =>
    rw [LCtx.mapChans_cons] at ihp ihq
    rw [LCtx.mapChans_cons, LCtx.mapChans_add]
    exact .send ihp ihq
      (by simpa [LCtx.mem_chans_mapChans_apply] using hy)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₁)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₂)
      (hdisj.mapChans σ)
  | recv _ hne hy hx ih =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_cons] at ih
    rw [LCtx.mapChans_cons]
    exact .recv ih (fun heq ↦ hne (σ.injective heq))
      (by simpa [LCtx.mem_chans_mapChans_apply] using hy)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | select hlook _ hx ih =>
    rw [LCtx.mapChans_cons] at ih ⊢
    exact .select hlook ih (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | offer hne hnodup hkeys _ hx ih =>
    rw [LCtx.mapChans_cons]
    refine .offer hne hnodup ?_ ?_ (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
    · rw [Process.permBranches_eq_map, List.map_map]
      simpa [Function.comp_def] using hkeys
    · intro lbl a q hlook hqlook
      rw [Process.permBranches_eq_map, lookup_map_snd, Option.map_eq_some_iff] at hqlook
      rcases hqlook with ⟨q₀, hq₀, rfl⟩
      have hq := ih lbl a q₀ hlook hq₀
      rwa [LCtx.mapChans_cons] at hq
  | affine hdisc _ hx ih =>
    rw [LCtx.mapChans_cons] at ih ⊢
    exact .affine (hdisc.mapChans σ) ih (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | use _ hx ih =>
    rw [LCtx.mapChans_cons] at ih ⊢
    exact .use ih (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | discard =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_zero]
    exact .discard
  | cell hdisp _ hy hx ih =>
    rw [LCtx.mapChans_cons] at ih ⊢
    exact .cell hdisp ih
      (by simpa [LCtx.mem_chans_mapChans_apply] using hy)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | empty hdisp =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_zero]
    exact .empty hdisp
  | take hdisp _ hne hy hx ih =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_cons] at ih
    rw [LCtx.mapChans_cons]
    exact .take hdisp ih (fun heq ↦ hne (σ.injective heq))
      (by simpa [LCtx.mem_chans_mapChans_apply] using hy)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | put hdisp _ _ hy hx₁ hx₂ hdisj ihp ihq =>
    rw [LCtx.mapChans_cons] at ihp ihq
    rw [LCtx.mapChans_cons, LCtx.mapChans_add]
    exact .put hdisp ihp ihq
      (by simpa [LCtx.mem_chans_mapChans_apply] using hy)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₁)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₂)
      (hdisj.mapChans σ)
  | drop hdisp =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_zero]
    exact .drop hdisp
  | shareBoth hdisp _ _ hx₁ hx₂ hdisj ihp ihq =>
    rw [LCtx.mapChans_cons] at ihp ihq
    rw [LCtx.mapChans_cons, LCtx.mapChans_add]
    exact .shareBoth hdisp ihp ihq
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₁)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₂)
      (hdisj.mapChans σ)
  | shareLeft hdisp _ _ hx₁ hx₂ hdisj ihp ihq =>
    rw [LCtx.mapChans_cons] at ihp ihq
    rw [LCtx.mapChans_cons, LCtx.mapChans_add]
    exact .shareLeft hdisp ihp ihq
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₁)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₂)
      (hdisj.mapChans σ)
  | shareRight hdisp _ _ hx₁ hx₂ hdisj ihp ihq =>
    rw [LCtx.mapChans_cons] at ihp ihq
    rw [LCtx.mapChans_cons, LCtx.mapChans_add]
    exact .shareRight hdisp ihp ihq
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₁)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₂)
      (hdisj.mapChans σ)
  | bang _ ih =>
    rw [LCtx.mapChans_cons, LCtx.mapChans_zero] at ih ⊢
    exact .bang ih
  | call _ hy hx ih =>
    rw [LCtx.mapChans_cons] at ih ⊢
    exact .call ih
      (by simpa [LCtx.mem_chans_mapChans_apply] using hy)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx)
  | shareExp _ _ hx₁ hx₂ hdisj ihp ihq =>
    rw [LCtx.mapChans_cons] at ihp ihq
    rw [LCtx.mapChans_cons, LCtx.mapChans_add]
    exact .shareExp ihp ihq
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₁)
      (by simpa [LCtx.mem_chans_mapChans_apply] using hx₂)
      (hdisj.mapChans σ)
  | weaken _ hx ih =>
    rw [LCtx.mapChans_cons]
    exact .weaken ih (by simpa [LCtx.mem_chans_mapChans_apply] using hx)

/-- Integer value substitution preserves CLASS typing. -/
theorem Typing.substInt {Γ : LCtx} {p : Process} (v : VVar) (n : ℤ) (h : Typing Γ p) :
    Typing Γ (p.substInt v n) := by
  induction h with
  | zero => exact .zero
  | par _ _ hdisj ihp ihq => exact .par ihp ihq hdisj
  | cut _ _ hx₁ hx₂ hdisj ihp ihq => exact .cut ihp ihq hx₁ hx₂ hdisj
  | fwd hne => exact .fwd hne
  | println _ ih => exact .println ih
  | close => exact .close
  | wait _ hx ih => exact .wait ih hx
  | valInt => exact .valInt
  | letInt hbody hx ih =>
    rename_i Γ' x w body
    by_cases hw : w = v
    · simpa [hw] using Typing.letInt hbody hx
    · simpa [hw] using Typing.letInt ih hx
  | valStr => exact .valStr
  | letStr _ hx ih => exact .letStr ih hx
  | send _ _ hy hx₁ hx₂ hdisj ihp ihq => exact .send ihp ihq hy hx₁ hx₂ hdisj
  | recv _ hne hy hx ih => exact .recv ih hne hy hx
  | select hlook _ hx ih => exact .select hlook ih hx
  | offer hne hnodup hkeys _ hx ih =>
    refine .offer hne hnodup ?_ ?_ hx
    · rw [Process.substIntBranches_eq_map, List.map_map]
      simpa [Function.comp_def] using hkeys
    · intro lbl a q hlook hqlook
      rw [Process.substIntBranches_eq_map, lookup_map_snd, Option.map_eq_some_iff] at hqlook
      rcases hqlook with ⟨q₀, hq₀, rfl⟩
      exact ih lbl a q₀ hlook hq₀
  | affine hdisc _ hx ih => exact .affine hdisc ih hx
  | use _ hx ih => exact .use ih hx
  | discard => exact .discard
  | cell hdisp _ hy hx ih => exact .cell hdisp ih hy hx
  | empty hdisp => exact .empty hdisp
  | take hdisp _ hne hy hx ih => exact .take hdisp ih hne hy hx
  | put hdisp _ _ hy hx₁ hx₂ hdisj ihp ihq => exact .put hdisp ihp ihq hy hx₁ hx₂ hdisj
  | drop hdisp => exact .drop hdisp
  | shareBoth hdisp _ _ hx₁ hx₂ hdisj ihp ihq => exact .shareBoth hdisp ihp ihq hx₁ hx₂ hdisj
  | shareLeft hdisp _ _ hx₁ hx₂ hdisj ihp ihq => exact .shareLeft hdisp ihp ihq hx₁ hx₂ hdisj
  | shareRight hdisp _ _ hx₁ hx₂ hdisj ihp ihq => exact .shareRight hdisp ihp ihq hx₁ hx₂ hdisj
  | bang _ ih => exact .bang ih
  | call _ hy hx ih => exact .call ih hy hx
  | shareExp _ _ hx₁ hx₂ hdisj ihp ihq => exact .shareExp ihp ihq hx₁ hx₂ hdisj
  | weaken _ hx ih => exact .weaken ih hx

/-- String value substitution preserves CLASS typing. -/
theorem Typing.substStr {Γ : LCtx} {p : Process} (v : VVar) (s : String) (h : Typing Γ p) :
    Typing Γ (p.substStr v s) := by
  induction h with
  | zero => exact .zero
  | par _ _ hdisj ihp ihq => exact .par ihp ihq hdisj
  | cut _ _ hx₁ hx₂ hdisj ihp ihq => exact .cut ihp ihq hx₁ hx₂ hdisj
  | fwd hne => exact .fwd hne
  | println _ ih => exact .println ih
  | close => exact .close
  | wait _ hx ih => exact .wait ih hx
  | valInt => exact .valInt
  | letInt _ hx ih => exact .letInt ih hx
  | valStr => exact .valStr
  | letStr hbody hx ih =>
    rename_i Γ' x w body
    by_cases hw : w = v
    · simpa [hw] using Typing.letStr hbody hx
    · simpa [hw] using Typing.letStr ih hx
  | send _ _ hy hx₁ hx₂ hdisj ihp ihq => exact .send ihp ihq hy hx₁ hx₂ hdisj
  | recv _ hne hy hx ih => exact .recv ih hne hy hx
  | select hlook _ hx ih => exact .select hlook ih hx
  | offer hne hnodup hkeys _ hx ih =>
    refine .offer hne hnodup ?_ ?_ hx
    · rw [Process.substStrBranches_eq_map, List.map_map]
      simpa [Function.comp_def] using hkeys
    · intro lbl a q hlook hqlook
      rw [Process.substStrBranches_eq_map, lookup_map_snd, Option.map_eq_some_iff] at hqlook
      rcases hqlook with ⟨q₀, hq₀, rfl⟩
      exact ih lbl a q₀ hlook hq₀
  | affine hdisc _ hx ih => exact .affine hdisc ih hx
  | use _ hx ih => exact .use ih hx
  | discard => exact .discard
  | cell hdisp _ hy hx ih => exact .cell hdisp ih hy hx
  | empty hdisp => exact .empty hdisp
  | take hdisp _ hne hy hx ih => exact .take hdisp ih hne hy hx
  | put hdisp _ _ hy hx₁ hx₂ hdisj ihp ihq => exact .put hdisp ihp ihq hy hx₁ hx₂ hdisj
  | drop hdisp => exact .drop hdisp
  | shareBoth hdisp _ _ hx₁ hx₂ hdisj ihp ihq => exact .shareBoth hdisp ihp ihq hx₁ hx₂ hdisj
  | shareLeft hdisp _ _ hx₁ hx₂ hdisj ihp ihq => exact .shareLeft hdisp ihp ihq hx₁ hx₂ hdisj
  | shareRight hdisp _ _ hx₁ hx₂ hdisj ihp ihq => exact .shareRight hdisp ihp ihq hx₁ hx₂ hdisj
  | bang _ ih => exact .bang ih
  | call _ hy hx ih => exact .call ih hy hx
  | shareExp _ _ hx₁ hx₂ hdisj ihp ihq => exact .shareExp ihp ihq hx₁ hx₂ hdisj
  | weaken _ hx ih => exact .weaken ih hx

/-- Every well-typed context binds pairwise distinct channels (`Γ.chans.Nodup`). -/
theorem Typing.nodup_chans {Γ : LCtx} {p : Process} (h : Typing Γ p) :
    Γ.chans.Nodup := by
  induction h with
  | zero => simp
  | par _ _ hdisj ihp ihq =>
    rw [LCtx.chans_add, Multiset.nodup_add]
    exact ⟨ihp, ihq, Multiset.disjoint_left.mpr (fun {_} hc₁ hc₂ ↦ hdisj.not_mem_right hc₁ hc₂)⟩
  | cut _ _ _ _ hdisj ihp ihq =>
    rw [LCtx.chans_cons, Multiset.nodup_cons] at ihp ihq
    rw [LCtx.chans_add, Multiset.nodup_add]
    exact ⟨ihp.2, ihq.2,
      Multiset.disjoint_left.mpr (fun {_} hc₁ hc₂ ↦ hdisj.not_mem_right hc₁ hc₂)⟩
  | fwd hne =>
    simp [hne]
  | println _ ih => exact ih
  | close | valInt | valStr | discard | empty _ | drop _ | bang _ _ =>
    simp
  | wait _ hx ih | letInt _ hx ih | letStr _ hx ih | weaken _ hx ih =>
    rw [LCtx.chans_cons, Multiset.nodup_cons]
    exact ⟨hx, ih⟩
  | select _ _ hx ih | affine _ _ hx ih | use _ hx ih =>
    rw [LCtx.chans_cons, Multiset.nodup_cons] at ih ⊢
    exact ⟨hx, ih.2⟩
  | cell _ _ _ hx ih | call _ _ hx ih =>
    rw [LCtx.chans_cons, Multiset.nodup_cons] at ih ⊢
    exact ⟨hx, ih.2⟩
  | recv _ _ _ hx ih | take _ _ _ _ hx ih =>
    rw [LCtx.chans_cons, Multiset.nodup_cons, LCtx.chans_cons, Multiset.nodup_cons] at ih
    rw [LCtx.chans_cons, Multiset.nodup_cons]
    exact ⟨hx, ih.2.2⟩
  | send _ _ _ hx₁ hx₂ hdisj ihp ihq | put _ _ _ _ hx₁ hx₂ hdisj ihp ihq
  | shareBoth _ _ _ hx₁ hx₂ hdisj ihp ihq | shareLeft _ _ _ hx₁ hx₂ hdisj ihp ihq
  | shareRight _ _ _ hx₁ hx₂ hdisj ihp ihq | shareExp _ _ hx₁ hx₂ hdisj ihp ihq =>
    rw [LCtx.chans_cons, Multiset.nodup_cons] at ihp ihq
    rw [LCtx.chans_cons, Multiset.nodup_cons, LCtx.chans_add, Multiset.nodup_add]
    refine ⟨?_, ihp.2, ihq.2,
      Multiset.disjoint_left.mpr (fun {_} hc₁ hc₂ ↦ hdisj.not_mem_right hc₁ hc₂)⟩
    rw [Multiset.mem_add]
    rintro (h1 | h2)
    · exact hx₁ h1
    · exact hx₂ h2
  | @offer Γ x bs ps hne _ hkeys _ hx ih =>
    cases hbs : bs with
    | nil => exact absurd hbs hne
    | cons head tail =>
      cases head with
      | mk lbl a =>
        have hlook : bs.lookup lbl = some a := by simp [hbs]
        obtain ⟨q, hqlook⟩ := lookup_exists_of_map_fst hkeys hlook
        have hnod := ih lbl a q hlook hqlook
        rw [LCtx.chans_cons, Multiset.nodup_cons] at hnod ⊢
        exact ⟨hx, hnod.2⟩

/-- Every channel bound in `Γ` occurs in `P.allChans` whenever `Typing Γ P`. -/
theorem Typing.mem_allChans {Γ : LCtx} {p : Process} (h : Typing Γ p) :
    ∀ c ∈ Γ.chans, c ∈ p.allChans := by
  induction h with
  | zero => simp
  | par _ _ _ ihp ihq =>
    intro c hc
    rw [LCtx.chans_add, Multiset.mem_add] at hc
    rcases hc with hc | hc
    · exact Finset.mem_union_left _ (ihp c hc)
    · exact Finset.mem_union_right _ (ihq c hc)
  | cut _ _ _ _ _ ihp ihq =>
    intro c hc
    rw [LCtx.chans_add, Multiset.mem_add] at hc
    rcases hc with hc | hc
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihp c (by simp [hc])))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihq c (by simp [hc])))
  | fwd _ =>
    intro c hc
    simp only [LCtx.chans_cons, LCtx.chans_zero, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  | println _ ih => exact ih
  | close | valInt | valStr | discard | empty _ | drop _ | bang _ _ =>
    intro c hc
    simp only [LCtx.chans_cons, LCtx.chans_zero, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at hc
    subst hc
    simp
  | wait _ _ ih | letInt _ _ ih | letStr _ _ ih | select _ _ _ ih
  | use _ _ ih | weaken _ _ ih =>
    intro c hc
    simp only [LCtx.chans_cons, Multiset.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · exact Finset.mem_insert_of_mem (ih c (by simp [hc]))
  | affine _ _ _ ih =>
    intro c hc
    simp only [LCtx.chans_cons, Multiset.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih c (by simp [hc])))
  | send _ _ _ _ _ _ ihp ihq | put _ _ _ _ _ _ _ ihp ihq =>
    intro c hc
    simp only [LCtx.chans_cons, LCtx.chans_add, Multiset.mem_cons, Multiset.mem_add] at hc
    rcases hc with rfl | hc | hc
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (ihp c (by simp [hc]))))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (ihq c (by simp [hc]))))
  | recv _ _ _ _ ih | take _ _ _ _ _ ih | cell _ _ _ _ ih | call _ _ _ ih =>
    intro c hc
    simp only [LCtx.chans_cons, Multiset.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih c (by simp [hc])))
  | shareBoth _ _ _ _ _ _ ihp ihq | shareLeft _ _ _ _ _ _ ihp ihq
  | shareRight _ _ _ _ _ _ ihp ihq | shareExp _ _ _ _ _ ihp ihq =>
    intro c hc
    simp only [LCtx.chans_cons, LCtx.chans_add, Multiset.mem_cons, Multiset.mem_add] at hc
    rcases hc with rfl | hc | hc
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihp c (by simp [hc])))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihq c (by simp [hc])))
  | @offer Γ x bs ps hne _ hkeys hbr _ ih =>
    intro c hc
    simp only [LCtx.chans_cons, Multiset.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · cases hbs : bs with
      | nil => exact absurd hbs hne
      | cons head tail =>
        cases head with
        | mk lbl a =>
          have hlook : bs.lookup lbl = some a := by simp [hbs]
          obtain ⟨q, hqlook⟩ := lookup_exists_of_map_fst hkeys hlook
          have hq : c ∈ q.allChans := ih lbl a q hlook hqlook c (by simp [hc])
          have hmem : (lbl, q) ∈ ps := mem_of_lookup_eq_some hqlook
          refine Finset.mem_insert_of_mem ?_
          clear hbs hne hkeys hbr hlook hqlook ih
          induction ps with
          | nil => simp at hmem
          | cons pr rest ihps =>
            cases pr with
            | mk l' r' =>
              simp only [List.mem_cons] at hmem
              rcases hmem with hhead | htail
              · cases hhead
                exact Finset.mem_union_left _ hq
              · exact Finset.mem_union_right _ (ihps htail)

private theorem mem_freeChansBranches_iff {c : Chan} {ps : List (String × Process)} :
    c ∈ Process.freeChans.freeChansBranches ps ↔ ∃ lbl q, (lbl, q) ∈ ps ∧ c ∈ q.freeChans := by
  induction ps with
  | nil => simp [Process.freeChans.freeChansBranches]
  | cons pr rest ih =>
    cases pr with
    | mk l r =>
      simp only [Process.freeChans.freeChansBranches, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hr | ⟨lbl, q, hmem, hc⟩)
        · exact ⟨l, r, Or.inl rfl, hr⟩
        · exact ⟨lbl, q, Or.inr hmem, hc⟩
      · rintro ⟨lbl, q, hhead | htail, hc⟩
        · cases hhead; exact Or.inl hc
        · exact Or.inr ⟨lbl, q, htail, hc⟩

/-- Exact free-channel characterization: for every well-typed process `Γ ⊢ P`, the free channels
`P.freeChans` coincide with the channels bound in `Γ`. -/
theorem Typing.mem_freeChans_iff {Γ : LCtx} {p : Process} (h : Typing Γ p) (c : Chan) :
    c ∈ p.freeChans ↔ c ∈ Γ.chans := by
  induction h with
  | zero => simp
  | par _ _ _ ihp ihq =>
    simp [ihp, ihq]
  | @cut Γ₁ Γ₂ x _ _ _ _ _ hx₁ hx₂ _ ihp ihq =>
    by_cases hcx : c = x
    · subst hcx; simp [ihp, ihq, hx₁, hx₂]
    · simp [hcx, ihp, ihq]
  | fwd _ =>
    simp
  | println _ ih => exact ih
  | close | valInt | valStr | discard | empty _ | drop _ =>
    simp
  | wait _ _ ih | letInt _ _ ih | letStr _ _ ih | weaken _ _ ih =>
    simp [ih]
  | select _ _ _ ih | affine _ _ _ ih | use _ _ ih =>
    simp [ih]
  | @send Γ₁ Γ₂ x y _ _ _ _ _ _ hy _ _ _ ihp ihq
  | @put Γ₁ Γ₂ x y _ _ _ _ _ _ hy _ _ _ ihp ihq =>
    by_cases hcx : c = x
    · subst hcx; simp
    · by_cases hcy : c = y
      · subst hcy; simp [hcx, ihp, ihq, hy]
      · simp [hcx, hcy, ihp, ihq]
  | @recv Γ x y _ _ _ _ _ hy _ ih | @take Γ x y _ _ _ _ _ hy _ ih =>
    by_cases hcx : c = x
    · subst hcx; simp
    · by_cases hcy : c = y
      · subst hcy; simp [hcx, ih, hy]
      · simp [hcx, hcy, ih]
  | @cell Γ x y _ _ _ _ hy _ ih | @call Γ x y _ _ _ hy _ ih =>
    by_cases hcx : c = x
    · subst hcx; simp
    · by_cases hcy : c = y
      · subst hcy; simp [hcx, ih, hy]
      · simp [hcx, hcy, ih]
  | bang _ ih =>
    simp [ih]
  | shareBoth _ _ _ _ _ _ ihp ihq | shareLeft _ _ _ _ _ _ ihp ihq
  | shareRight _ _ _ _ _ _ ihp ihq | shareExp _ _ _ _ _ ihp ihq =>
    simp [ihp, ihq]
    tauto
  | @offer Γ x bs ps hne hnodup hkeys hbr _ ih =>
    suffices (c = x ∨ ∃ lbl q, (lbl, q) ∈ ps ∧ c ∈ q.freeChans) ↔ c = x ∨ c ∈ Γ.chans by
      simpa [mem_freeChansBranches_iff] using this
    constructor
    · rintro (rfl | ⟨lbl, q, hmem, hc⟩)
      · exact Or.inl rfl
      · have hps_nodup : (ps.map Prod.fst).Nodup := hkeys ▸ hnodup
        have hqlook : ps.lookup lbl = some q := lookup_eq_some_of_mem_nodup hps_nodup hmem
        obtain ⟨a, hlook⟩ := lookup_exists_of_map_fst hkeys.symm hqlook
        have hch := (ih lbl a q hlook hqlook).mp hc
        simpa [LCtx.chans_cons] using hch
    · rintro (rfl | hc)
      · exact Or.inl rfl
      · cases hbs : bs with
        | nil => exact absurd hbs hne
        | cons head tail =>
          cases head with
          | mk lbl a =>
            have hlook : bs.lookup lbl = some a := by simp [hbs]
            obtain ⟨q, hqlook⟩ := lookup_exists_of_map_fst hkeys hlook
            have hq : c ∈ q.freeChans := (ih lbl a q hlook hqlook).mpr (by simp [hc])
            exact Or.inr ⟨lbl, q, mem_of_lookup_eq_some hqlook, hq⟩

/-- Every channel bound in `Γ` belongs to `P.freeChans` whenever `Typing Γ P`. -/
theorem Typing.mem_freeChans {Γ : LCtx} {p : Process} (h : Typing Γ p) :
    ∀ c ∈ Γ.chans, c ∈ p.freeChans :=
  fun c hc ↦ (h.mem_freeChans_iff c).mpr hc

/-- Every free channel of `P` is bound in `Γ` whenever `Typing Γ P`. -/
theorem Typing.freeChans_subset {Γ : LCtx} {p : Process} (h : Typing Γ p) :
    ∀ c ∈ p.freeChans, c ∈ Γ.chans :=
  fun c hc ↦ (h.mem_freeChans_iff c).mp hc

/-- Every well-typed CLASS process satisfies `3 * Γ.card ≤ P.weight`. -/
theorem Typing.weight_ge_three_card {Γ : LCtx} {p : Process} (h : Typing Γ p) :
    3 * Multiset.card Γ ≤ p.weight := by
  induction h with
  | zero => simp
  | par _ _ _ ihp ihq =>
    simp [Multiset.card_add]
    omega
  | cut _ _ _ _ _ ihp ihq =>
    simp [Multiset.card_add, Multiset.card_cons] at ihp ihq ⊢
    omega
  | fwd _ => simp
  | println _ ih =>
    simp
    omega
  | close | valInt | valStr | discard | empty _ | drop _ => simp
  | wait _ _ ih | letInt _ _ ih | letStr _ _ ih | select _ _ _ ih
  | affine _ _ _ ih | use _ _ ih | weaken _ _ ih | cell _ _ _ _ ih | call _ _ _ ih =>
    simp [Multiset.card_cons] at ih ⊢
    omega
  | send _ _ _ _ _ _ ihp ihq | put _ _ _ _ _ _ _ ihp ihq
  | shareBoth _ _ _ _ _ _ ihp ihq | shareLeft _ _ _ _ _ _ ihp ihq
  | shareRight _ _ _ _ _ _ ihp ihq | shareExp _ _ _ _ _ ihp ihq =>
    simp [Multiset.card_add, Multiset.card_cons] at ihp ihq ⊢
    omega
  | recv _ _ _ _ ih | take _ _ _ _ _ ih =>
    simp [Multiset.card_cons] at ih ⊢
    omega
  | bang _ ih =>
    simp
  | @offer Γ x bs ps hne _ hkeys hbr _ ih =>
    cases hbs : bs with
    | nil => exact absurd hbs hne
    | cons head tail =>
      cases head with
      | mk lbl a =>
        have hlook : bs.lookup lbl = some a := by simp [hbs]
        obtain ⟨q, hqlook⟩ := lookup_exists_of_map_fst hkeys hlook
        have hqw := ih lbl a q hlook hqlook
        have hmem : (lbl, q) ∈ ps := mem_of_lookup_eq_some hqlook
        have hle : q.weight ≤ Process.weight.weightBranches ps := by
          clear hbs hne hkeys hbr hlook hqlook hqw ih
          induction ps with
          | nil => simp at hmem
          | cons pr rest ihps =>
            cases pr with
            | mk l' r' =>
              simp only [List.mem_cons] at hmem
              rcases hmem with hhead | htail
              · cases hhead
                simp only [Process.weight.weightBranches]
                omega
              · simp only [Process.weight.weightBranches]
                have := ihps htail
                omega
        simp [Multiset.card_cons] at hqw ⊢
        omega

/-- Typing of `disposeEnv env` whenever `EnvMatchesCtx env Γ`. -/
theorem disposeEnv_typing {env : List (Chan × Bool)} {Γ : LCtx} (h : EnvMatchesCtx env Γ) :
    Typing Γ (disposeEnv env) := by
  induction h with
  | nil => exact .zero
  | @consCoaffine c b env' Γ' hc _ ih =>
    have hdisj : LCtx.Disjoint ((c, .coaffine b) ::ₘ 0) Γ' :=
      LCtx.Disjoint.mk (fun z hz hmem ↦ by
        simp only [LCtx.chans_cons, LCtx.chans_zero, Multiset.mem_cons,
          Multiset.notMem_zero, or_false] at hz
        subst hz
        exact hc hmem)
    have hadd : ((c, .coaffine b) ::ₘ 0) + Γ' = (c, .coaffine b) ::ₘ Γ' := by simp
    rw [← hadd]
    exact .par .discard ih hdisj
  | @consUsage c b env' Γ' hdisp hc _ ih =>
    have hdisj : LCtx.Disjoint ((c, .usage b.dual) ::ₘ 0) Γ' :=
      LCtx.Disjoint.mk (fun z hz hmem ↦ by
        simp only [LCtx.chans_cons, LCtx.chans_zero, Multiset.mem_cons,
          Multiset.notMem_zero, or_false] at hz
        subst hz
        exact hc hmem)
    have hadd : ((c, .usage b.dual) ::ₘ 0) + Γ' = (c, .usage b.dual) ::ₘ Γ' := by simp
    rw [← hadd]
    exact .par (.drop hdisp) ih hdisj

/-- Dispose a single channel of discardable type (`discard` or `drop`). -/
@[expose] def disposeSingle (x : Chan) : SessTy → Process
  | .coaffine _ => .discard x
  | .usage _ => .drop x
  | _ => .zero

/-- `disposeSingle` is well-typed on every discardable type. -/
theorem disposeSingle_typing {x : Chan} {a : SessTy} (h : IsDiscardableTy a) :
    Typing ((x, a) ::ₘ 0) (disposeSingle x a) := by
  cases h with
  | coaffine _ => exact .discard
  | usage hdisp => exact .drop hdisp

/-- Weight of `disposeSingle` is at most `3`. -/
theorem disposeSingle_weight_le (x : Chan) (a : SessTy) :
    (disposeSingle x a).weight ≤ 3 := by
  cases a <;> simp [disposeSingle]

/-- Every discardable context `Γ` with distinct channels admits a well-typed disposal process
with weight at most `3 * Γ.card + 1`, `FirstOrderExp`, and `expUses = 0`. -/
theorem exists_dispose_of_discardable {Γ : LCtx}
    (hdisc : IsDiscardableCtx Γ) (hnodup : Γ.chans.Nodup) :
    ∃ d : Process, Typing Γ d ∧ d.weight ≤ 3 * Multiset.card Γ + 1 ∧
      d.FirstOrderExp ∧ d.expUses = 0 := by
  induction Γ using Multiset.induction_on with
  | empty =>
    refine ⟨.zero, .zero, by simp, trivial, rfl⟩
  | cons hd tl ih =>
    cases hd with
    | mk x a =>
      have hdisc_hd : IsDiscardableTy a := hdisc.mem (p := (x, a)) (by simp)
      have hdisc_tl : IsDiscardableCtx tl :=
        IsDiscardableCtx.mk (fun p hp ↦ hdisc.mem (by simp [hp]))
      rw [LCtx.chans_cons, Multiset.nodup_cons] at hnodup
      rcases hnodup with ⟨hx_not_mem, hnodup_tl⟩
      obtain ⟨d_tl, htyp_tl, hw_tl, hfo_tl, hexp_tl⟩ := ih hdisc_tl hnodup_tl
      have hdisj : LCtx.Disjoint ((x, a) ::ₘ 0) tl := LCtx.Disjoint.mk (fun c hc₁ hc₂ ↦ by
        simp only [LCtx.chans_cons, LCtx.chans_zero, Multiset.mem_cons,
          Multiset.notMem_zero, or_false] at hc₁
        subst hc₁
        exact hx_not_mem hc₂)
      have htyp : Typing ((x, a) ::ₘ tl) (.par (disposeSingle x a) d_tl) := by
        have hadd : ((x, a) ::ₘ 0) + tl = (x, a) ::ₘ tl := by simp
        rw [← hadd]
        exact .par (disposeSingle_typing hdisc_hd) htyp_tl hdisj
      refine ⟨.par (disposeSingle x a) d_tl, htyp, ?_, ?_, ?_⟩
      · have hw1 := disposeSingle_weight_le x a
        simp [Multiset.card_cons]
        omega
      · refine ⟨?_, hfo_tl⟩
        cases a <;> simp [disposeSingle]
      · have h1 : (disposeSingle x a).expUses = 0 := by
          cases hdisc_hd <;> rfl
        simp [h1, hexp_tl]

/-! ### Propositions-as-Types Soundness into `Cslib.Logic.CLL.Proof` -/

/-- Pure Classical Linear Logic (CLL) fragment of CLASS processes (binary choice/offer, no
affine/cell/mix/print extensions). -/
inductive PureCLLTyping : LCtx → Process → Prop where
  /-- Forwarding (`ax`). -/
  | fwd {x y : Chan} {a : SessTy} :
      a.IsLinearTy → x ≠ y →
      PureCLLTyping ((x, a) ::ₘ (y, a.dual) ::ₘ 0) (.fwd x y)
  /-- Linear cut (`cut`). -/
  | cut {Γ₁ Γ₂ : LCtx} {x : Chan} {a : SessTy} {p q : Process} :
      a.IsLinearTy →
      PureCLLTyping ((x, a) ::ₘ Γ₁) p → PureCLLTyping ((x, a.dual) ::ₘ Γ₂) q →
      x ∉ Γ₁.chans → x ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
      PureCLLTyping (Γ₁ + Γ₂) (.cut x a p q)
  /-- Close (`1`). -/
  | close {x : Chan} : PureCLLTyping ((x, .close) ::ₘ 0) (.close x)
  /-- Wait (`⊥`). -/
  | wait {Γ : LCtx} {x : Chan} {p : Process} :
      PureCLLTyping Γ p → x ∉ Γ.chans →
      PureCLLTyping ((x, .wait) ::ₘ Γ) (.wait x p)
  /-- Send (`⊗`). -/
  | send {Γ₁ Γ₂ : LCtx} {x y : Chan} {a b : SessTy} {p q : Process} :
      PureCLLTyping ((y, a) ::ₘ Γ₁) p → PureCLLTyping ((x, b) ::ₘ Γ₂) q →
      y ∉ Γ₁.chans → x ∉ Γ₁.chans → x ∉ Γ₂.chans → LCtx.Disjoint Γ₁ Γ₂ →
      PureCLLTyping ((x, .send a b) ::ₘ (Γ₁ + Γ₂)) (.send x y p q)
  /-- Recv (`⅋`). -/
  | recv {Γ : LCtx} {x y : Chan} {a b : SessTy} {p : Process} :
      PureCLLTyping ((y, a) ::ₘ (x, b) ::ₘ Γ) p →
      x ≠ y → y ∉ Γ.chans → x ∉ Γ.chans →
      PureCLLTyping ((x, .recv a b) ::ₘ Γ) (.recv x y p)
  /-- Binary left selection (`⊕₁`). -/
  | selectL {Γ : LCtx} {x : Chan} {l₁ l₂ : String} {a b : SessTy} {p : Process} :
      l₁ ≠ l₂ → PureCLLTyping ((x, a) ::ₘ Γ) p → x ∉ Γ.chans →
      PureCLLTyping ((x, .choice [(l₁, a), (l₂, b)]) ::ₘ Γ) (.select x l₁ p)
  /-- Binary right selection (`⊕₂`). -/
  | selectR {Γ : LCtx} {x : Chan} {l₁ l₂ : String} {a b : SessTy} {p : Process} :
      l₁ ≠ l₂ → PureCLLTyping ((x, b) ::ₘ Γ) p → x ∉ Γ.chans →
      PureCLLTyping ((x, .choice [(l₁, a), (l₂, b)]) ::ₘ Γ) (.select x l₂ p)
  /-- Binary offer (`&`). -/
  | offer2 {Γ : LCtx} {x : Chan} {l₁ l₂ : String} {a b : SessTy} {p₁ p₂ : Process} :
      l₁ ≠ l₂ → PureCLLTyping ((x, a) ::ₘ Γ) p₁ → PureCLLTyping ((x, b) ::ₘ Γ) p₂ →
      x ∉ Γ.chans →
      PureCLLTyping ((x, .offer [(l₁, a), (l₂, b)]) ::ₘ Γ) (.offer x [(l₁, p₁), (l₂, p₂)])
  /-- Replicated server (`!`). -/
  | bang {x y : Chan} {a : SessTy} {p : Process} :
      PureCLLTyping ((y, a) ::ₘ 0) p →
      PureCLLTyping ((x, .bang a) ::ₘ 0) (.bang x y p)
  /-- Replicated call (`?` dereliction). -/
  | call {Γ : LCtx} {x y : Chan} {a : SessTy} {p : Process} :
      PureCLLTyping ((y, a) ::ₘ Γ) p → y ∉ Γ.chans → x ∉ Γ.chans →
      PureCLLTyping ((x, .quest a) ::ₘ Γ) (.call x y p)
  /-- Exponential weakening (`?` weaken). -/
  | weaken {Γ : LCtx} {x : Chan} {a : SessTy} {p : Process} :
      PureCLLTyping Γ p → x ∉ Γ.chans →
      PureCLLTyping ((x, .quest a) ::ₘ Γ) (.weaken x p)

/-- Erase a CLASS typing context `Γ` into a `Cslib.Logic.CLL.Sequent BaseTy`. -/
@[expose] def LCtx.toCLL (Γ : LCtx) : Sequent BaseTy :=
  Γ.map (fun p ↦ p.2.toCLL)

@[simp]
theorem LCtx.toCLL_zero : LCtx.toCLL 0 = 0 := rfl

@[simp]
theorem LCtx.toCLL_cons (x : Chan) (a : SessTy) (Γ : LCtx) :
    LCtx.toCLL ((x, a) ::ₘ Γ) = a.toCLL ::ₘ Γ.toCLL :=
  Multiset.map_cons _ _ _

@[simp]
theorem LCtx.toCLL_add (Γ₁ Γ₂ : LCtx) :
    LCtx.toCLL (Γ₁ + Γ₂) = Γ₁.toCLL + Γ₂.toCLL :=
  Multiset.map_add _ _ _

/-- Every pure CLL CLASS typing derivation is also a full CLASS `Typing` derivation. -/
theorem PureCLLTyping.toTyping {Γ : LCtx} {p : Process} (h : PureCLLTyping Γ p) :
    Typing Γ p := by
  induction h with
  | fwd _ hne => exact .fwd hne
  | cut _ _ _ hx₁ hx₂ hdisj ihp ihq => exact .cut ihp ihq hx₁ hx₂ hdisj
  | close => exact .close
  | wait _ hx ih => exact .wait ih hx
  | send _ _ hy hx₁ hx₂ hdisj ihp ihq => exact .send ihp ihq hy hx₁ hx₂ hdisj
  | recv _ hne hy hx ih => exact .recv ih hne hy hx
  | selectL _ _ hx ih =>
    exact .select (by simp [List.lookup]) ih hx
  | @selectR _ _ l₁ l₂ _ _ _ hne _ hx ih =>
    have hbeq : (l₂ == l₁) = false := beq_false_of_ne hne.symm
    refine .select ?_ ih hx
    simp [List.lookup, hbeq]
  | @offer2 Γ x l₁ l₂ a b p₁ p₂ hne _ _ hx ih₁ ih₂ =>
    refine .offer (by simp) (by simp [hne]) (by simp) ?_ hx
    intro lbl ty q hlook hqlook
    simp only [List.lookup] at hlook hqlook
    by_cases h1 : lbl == l₁
    · simp only [h1, Option.some.injEq] at hlook hqlook
      subst hlook; subst hqlook
      exact ih₁
    · simp only [h1] at hlook hqlook
      by_cases h2 : lbl == l₂
      · simp only [h2, Option.some.injEq] at hlook hqlook
        subst hlook; subst hqlook
        exact ih₂
      · simp [h2] at hlook
  | bang _ ih => exact .bang ih
  | call _ hy hx ih => exact .call ih hy hx
  | weaken _ hx ih => exact .weaken ih hx

/-- **Propositions-as-Types Soundness (`arXiv:2505.20848`, Abstract & §1)**:
Every well-typed pure linear CLASS process erases directly to a valid sequent calculus
derivation in `Cslib.Logic.CLL.Proof`. -/
theorem typing_to_cll_proof {Γ : LCtx} {p : Process} (h : PureCLLTyping Γ p) :
    Nonempty (Cslib.Logic.CLL.Proof Γ.toCLL) := by
  induction h with
  | @fwd x y a hlin _ =>
    refine ⟨?_⟩
    have hdual := SessTy.toCLL_dual hlin
    have hseq : LCtx.toCLL ((x, a) ::ₘ (y, a.dual) ::ₘ 0) =
        ({a.toCLL, a.toCLL.dual} : Sequent BaseTy) := by
      rw [LCtx.toCLL_cons, LCtx.toCLL_cons, LCtx.toCLL_zero, hdual]
      rfl
    rw [hseq]
    exact Proof.ax
  | cut hlin _ _ _ _ _ ihp ihq =>
    rcases ihp with ⟨dp⟩
    rcases ihq with ⟨dq⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_add]
    have hdual := SessTy.toCLL_dual hlin
    rw [LCtx.toCLL_cons, hdual] at dq
    rw [LCtx.toCLL_cons] at dp
    exact Proof.cut dp dq
  | @close x =>
    refine ⟨?_⟩
    have hseq : LCtx.toCLL ((x, SessTy.close) ::ₘ 0) = ({1} : Sequent BaseTy) := by
      rw [LCtx.toCLL_cons, LCtx.toCLL_zero, SessTy.toCLL_close]
      rfl
    rw [hseq]
    exact Proof.one
  | wait _ _ ih =>
    rcases ih with ⟨dp⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_cons, SessTy.toCLL_wait]
    exact Proof.bot dp
  | send _ _ _ _ _ _ ihp ihq =>
    rcases ihp with ⟨dp⟩
    rcases ihq with ⟨dq⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_cons, LCtx.toCLL_add, SessTy.toCLL_send]
    rw [LCtx.toCLL_cons] at dp dq
    exact Proof.tensor dp dq
  | recv _ _ _ _ ih =>
    rcases ih with ⟨dp⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_cons, SessTy.toCLL_recv]
    rw [LCtx.toCLL_cons, LCtx.toCLL_cons] at dp
    exact Proof.parr dp
  | selectL _ _ _ ih =>
    rcases ih with ⟨dp⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_cons, SessTy.toCLL_choice_pair]
    rw [LCtx.toCLL_cons] at dp
    exact Proof.oplus₁ dp
  | selectR _ _ _ ih =>
    rcases ih with ⟨dp⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_cons, SessTy.toCLL_choice_pair]
    rw [LCtx.toCLL_cons] at dp
    exact Proof.oplus₂ dp
  | offer2 _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_cons, SessTy.toCLL_offer_pair]
    rw [LCtx.toCLL_cons] at d₁ d₂
    exact Proof.with d₁ d₂
  | bang _ ih =>
    rcases ih with ⟨dp⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_cons, LCtx.toCLL_zero, SessTy.toCLL_bang]
    rw [LCtx.toCLL_cons, LCtx.toCLL_zero] at dp
    exact Proof.bang rfl dp
  | call _ _ _ ih =>
    rcases ih with ⟨dp⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_cons, SessTy.toCLL_quest]
    rw [LCtx.toCLL_cons] at dp
    exact Proof.quest dp
  | weaken _ _ ih =>
    rcases ih with ⟨dp⟩
    refine ⟨?_⟩
    rw [LCtx.toCLL_cons, SessTy.toCLL_quest]
    exact Proof.weaken dp

/-! ### Reference-Cell Protocol Compliance `(take; put)*; drop` (§1.6) -/

/-- Operations a client can perform on a CLASS reference cell handle (`main.tex:762`). -/
inductive CellAction : Type where
  /-- Linear move-out `take`. -/
  | take
  /-- Linear move-in `put`. -/
  | put
  /-- Handle release `drop`. -/
  | drop
deriving DecidableEq, Repr

/-- Finite automaton states enforcing the regular protocol `(take; put)*; drop`. -/
inductive CellProtocolState : Type where
  /-- Unlocked handle (`usage ~A`): `take` or `drop` enabled. -/
  | ready
  /-- Locked handle (`usageL ~A`): only `put` enabled. -/
  | holding
  /-- Released handle: no further actions allowed. -/
  | dropped
deriving DecidableEq, Repr

/-- Deterministic transition relation for the `(take; put)*; drop` cell protocol automaton. -/
inductive CellProtocolStep : CellProtocolState → CellAction → CellProtocolState → Prop where
  /-- `take` acquires the cell and enters `holding`. -/
  | take : CellProtocolStep .ready .take .holding
  /-- `put` restores the cell and returns to `ready`. -/
  | put : CellProtocolStep .holding .put .ready
  /-- `drop` releases the handle and enters terminal `dropped`. -/
  | drop : CellProtocolStep .ready .drop .dropped

/-- Map a cell usage session type to its protocol state (`usage ↦ ready`, `usageL ↦ holding`). -/
def cellStateOfTy : SessTy → Option CellProtocolState
  | .usage _ => some .ready
  | .usageL _ => some .holding
  | _ => none

/-- **Cell Protocol Compliance (`arXiv:2505.20848`, §1.6, `main.tex:762`)**:
Every well-typed cell operation (`take`, `put`, `drop`) on channel `x` strictly follows a valid
transition of the `(take; put)*; drop` protocol automaton. -/
theorem cell_protocol_sound {Γ : LCtx} {x y : Chan} {a : SessTy} {p q : Process} :
    (Typing ((x, a) ::ₘ Γ) (.take x y p) →
      cellStateOfTy a = some .ready ∧ CellProtocolStep .ready .take .holding) ∧
    (Typing ((x, a) ::ₘ Γ) (.put x y p q) →
      cellStateOfTy a = some .holding ∧ CellProtocolStep .holding .put .ready) ∧
    (Typing ((x, a) ::ₘ Γ) (.drop x) →
      cellStateOfTy a = some .ready ∧ CellProtocolStep .ready .drop .dropped) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    generalize hΔ : ((x, a) ::ₘ Γ : LCtx) = Δ at h
    cases h with
    | @take Γ' _ _ a' _ _ _ _ _ hx =>
      have hmem : (x, a) ∈ (x, SessTy.usage a'.dual) ::ₘ Γ' := by
        rw [← hΔ]; simp
      rw [Multiset.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · cases heq
        exact ⟨rfl, .take⟩
      · exact absurd (Multiset.mem_map.mpr ⟨(x, a), hmem', rfl⟩) hx
  · intro h
    generalize hΔ : ((x, a) ::ₘ Γ : LCtx) = Δ at h
    cases h with
    | @put Γ₁ Γ₂ _ _ a' _ _ _ _ _ _ hx₁ hx₂ _ =>
      have hmem : (x, a) ∈ (x, SessTy.usageL a'.dual) ::ₘ (Γ₁ + Γ₂) := by
        rw [← hΔ]; simp
      rw [Multiset.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · cases heq
        exact ⟨rfl, .put⟩
      · have hch : x ∈ (Γ₁ + Γ₂).chans := Multiset.mem_map.mpr ⟨(x, a), hmem', rfl⟩
        rw [LCtx.chans_add, Multiset.mem_add] at hch
        rcases hch with h1 | h2
        · exact absurd h1 hx₁
        · exact absurd h2 hx₂
  · intro h
    generalize hΔ : ((x, a) ::ₘ Γ : LCtx) = Δ at h
    cases h with
    | @drop _ a' _ =>
      have hmem : (x, a) ∈ ((x, SessTy.usage a'.dual) ::ₘ 0 : LCtx) := by
        rw [← hΔ]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, Prod.mk.injEq, true_and] at hmem
      subst hmem
      exact ⟨rfl, .drop⟩

end Papers.arxiv_2505_20848
