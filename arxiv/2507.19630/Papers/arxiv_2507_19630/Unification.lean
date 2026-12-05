module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Ayala-Rincón, Thaynara Arielly de
   Lima, Georg Ehling, Temur Kutsia, "Graded Quantitative Narrowing", arXiv:2507.19630,
   https://arxiv.org/abs/2507.19630. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19630.Subst

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Basic

/-!
# Syntactic Unification and Canonical MGU Properties

This module establishes Martelli–Montanari MGU existence and structural properties of syntactic
most general unifiers on `FirstOrder.Language.Term` under standard Lean axioms, used throughout
Sections 4 and 5 of *Graded Quantitative Narrowing* (`arXiv:2507.19630`).

## Main definitions

* `eqListVars`: the finite set of variables appearing in a list of term equations.
* `eqListSize`: total structural size of a list of term equations.

## Main results

* `isIdempotent_comp_of_disjoint`: composition of idempotent substitutions preserves idempotence
  under range/domain disjointness.
* `exists_idempotent_mgu`: every unifiable finite equation list admits an idempotent MGU `μ`
  with `μ.supportVars ⊆ eqListVars C`.
* `mgu_maps_outside_to_var_inj`: any MGU maps variables outside `eqListVars C` injectively to
  variables (used for Remark `rem:rightground:basic`).
* `exists_mgu_of_eqTerm_fresh_var`: lifting an MGU of `(u =? v, x₀ =? x₀)` (with `x₀` fresh)
  to an MGU of `(u, v)` agreeing on any finite set not containing `x₀` (used for Theorem
  `cor:basic:narrowing:to:calculus`).
-/

public section

namespace Papers.arxiv_2507_19630

open FirstOrder FirstOrder.Language

universe v w u'

section UnificationHelpers

variable {L : FirstOrder.Language.{v, w}} {V : Type u'}

/-- All variables occurring in a list of term equations. -/
def eqListVars [DecidableEq V] : List (L.Term V × L.Term V) → Finset V
  | [] => ∅
  | (a, b) :: rest => a.varFinset ∪ b.varFinset ∪ eqListVars rest

/-- Total structural size of a list of term equations. -/
def eqListSize : List (L.Term V × L.Term V) → ℕ
  | [] => 0
  | (a, b) :: rest => termSize a + termSize b + eqListSize rest

@[simp]
theorem eqListVars_nil [DecidableEq V] : eqListVars ([] : List (L.Term V × L.Term V)) = ∅ := by rfl

@[simp]
theorem eqListVars_cons [DecidableEq V] (a b : L.Term V) (rest : List (L.Term V × L.Term V)) :
    eqListVars ((a, b) :: rest) = a.varFinset ∪ b.varFinset ∪ eqListVars rest := by rfl

theorem eqListVars_append [DecidableEq V] (C₁ C₂ : List (L.Term V × L.Term V)) :
    eqListVars (C₁ ++ C₂) = eqListVars C₁ ∪ eqListVars C₂ := by
  induction C₁ with
  | nil => simp only [List.nil_append, eqListVars_nil, Finset.empty_union]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, eqListVars_cons, ih, Finset.union_assoc]

@[simp]
theorem eqListSize_nil : eqListSize ([] : List (L.Term V × L.Term V)) = 0 := by rfl

@[simp]
theorem eqListSize_cons (a b : L.Term V) (rest : List (L.Term V × L.Term V)) :
    eqListSize ((a, b) :: rest) = termSize a + termSize b + eqListSize rest := by rfl

theorem eqListSize_append (C₁ C₂ : List (L.Term V × L.Term V)) :
    eqListSize (C₁ ++ C₂) = eqListSize C₁ + eqListSize C₂ := by
  induction C₁ with
  | nil => simp only [List.nil_append, eqListSize_nil, Nat.zero_add]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, eqListSize_cons, ih, Nat.add_assoc]

theorem mem_eqListVars_of_mem [DecidableEq V] {C : List (L.Term V × L.Term V)}
    {p : L.Term V × L.Term V} (hp : p ∈ C) :
    p.1.varFinset ⊆ eqListVars C ∧ p.2.varFinset ⊆ eqListVars C := by
  induction C with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨a, b⟩
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨Finset.subset_union_left.trans Finset.subset_union_left,
             Finset.subset_union_right.trans Finset.subset_union_left⟩
    · rcases ih hrest with ⟨h1, h2⟩
      exact ⟨h1.trans Finset.subset_union_right, h2.trans Finset.subset_union_right⟩

/-- Composing two idempotent substitutions `σ₁, σ₂` yields an idempotent substitution whenever
`V(ran(σ₂))` is disjoint from `dom(σ₁)`. -/
theorem isIdempotent_comp_of_disjoint [DecidableEq V] {σ₁ σ₂ : Subst L V}
    (h1 : σ₁.IsIdempotent) (h2 : σ₂.IsIdempotent)
    (hdisj : Disjoint σ₂.ranVars σ₁.dom) :
    (σ₁.comp σ₂).IsIdempotent := by
  rw [Subst.isIdempotent_iff]
  ext x
  change ((σ₁.comp σ₂).comp (σ₁.comp σ₂)) x = (σ₁.comp σ₂) x
  rw [Subst.comp_apply, Subst.comp_apply, Subst.subst_comp]
  have hfix : ((σ₁ x).subst σ₂).subst σ₁ = (σ₁ x).subst σ₂ := by
    apply Subst.subst_eq_self_of_disjoint_dom
    rw [Finset.disjoint_left]
    intro y hy hyd
    rw [varFinset_subst, Finset.mem_biUnion] at hy
    rcases hy with ⟨z, hz, hyz⟩
    by_cases hzd : z ∈ σ₂.dom
    · exact Finset.disjoint_left.mp hdisj ((σ₂.mem_ranVars_iff y).mpr ⟨z, hzd, hyz⟩) hyd
    · rw [Subst.mem_dom_iff, not_not] at hzd
      rw [hzd] at hyz
      simp only [Term.varFinset, Finset.mem_singleton] at hyz
      subst hyz
      by_cases hxd : x ∈ σ₁.dom
      · exact Finset.disjoint_left.mp ((Subst.isIdempotent_iff_disjoint σ₁).mp h1)
          hyd ((σ₁.mem_ranVars_iff y).mpr ⟨x, hxd, hz⟩)
      · have hnd : x ∉ σ₁.dom := hxd
        rw [Subst.mem_dom_iff, not_not] at hxd
        rw [hxd] at hz
        simp only [Term.varFinset, Finset.mem_singleton] at hz
        exact hnd (hz ▸ hyd)
  rw [hfix, ← Subst.subst_comp, Subst.isIdempotent_iff.mp h2]

/-- Occurs-check size bound: if `x ∈ t.varFinset` and `t ≠ .var x`, then
`termSize (σ x) < termSize (t.subst σ)`. -/
theorem termSize_lt_subst_of_mem_varFinset [DecidableEq V] {t : L.Term V} {x : V}
    (hx : x ∈ t.varFinset) (hne : t ≠ .var x) (σ : V → L.Term V) :
    termSize (σ x) < termSize (t.subst σ) := by
  induction t with
  | var y =>
    simp only [Term.varFinset, Finset.mem_singleton] at hx
    subst hx
    exact absurd rfl hne
  | func f ts ih =>
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hi⟩
    simp only [Term.subst, termSize_func]
    have hle : termSize (σ x) ≤ termSize ((ts i).subst σ) := by
      by_cases hvar : ts i = .var x
      · rw [hvar, Term.subst]
      · exact Nat.le_of_lt (ih i hi hvar)
    have hsum : termSize ((ts i).subst σ) ≤ ∑ j, termSize ((ts j).subst σ) :=
      Finset.single_le_sum (f := fun j ↦ termSize ((ts j).subst σ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Occurs check: if `x ∈ b.varFinset` and `b ≠ .var x`, then `(.var x)` and `b` have no
unifier. -/
theorem not_mem_varFinset_of_unifies_var [DecidableEq V] {x : V} {b : L.Term V}
    {θ : Subst L V} (h : θ x = b.subst θ) (hne : b ≠ .var x) :
    x ∉ b.varFinset := by
  intro hx
  have hlt := termSize_lt_subst_of_mem_varFinset hx hne θ
  rw [← h] at hlt
  exact Nat.lt_irrefl _ hlt

theorem single_idempotent_of_notMem [DecidableEq V] {x : V} {b : L.Term V}
    (hxb : x ∉ b.varFinset) : (Subst.single x b).IsIdempotent := by
  rw [Subst.isIdempotent_iff]
  ext y
  change ((Subst.single x b).comp (Subst.single x b)) y = (Subst.single x b) y
  rw [Subst.comp_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [Subst.single_apply_self]
    apply Subst.subst_eq_self_of_disjoint_dom
    rw [Finset.disjoint_left]
    intro z hzb hzd
    rw [Subst.mem_dom_iff] at hzd
    by_cases hzx : z = y
    · exact hxb (hzx ▸ hzb)
    · exact hzd (Subst.single_apply_ne b hzx)
  · rw [Subst.single_apply_ne b hyx, Term.subst, Subst.single_apply_ne b hyx]

theorem single_comp_eq_of_eq [DecidableEq V] {x : V} {b : L.Term V} {θ : Subst L V}
    (h : θ x = b.subst θ) : (Subst.single x b).comp θ = θ := by
  ext y
  change ((Subst.single x b).comp θ) y = θ y
  rw [Subst.comp_apply]
  by_cases hyx : y = x
  · subst hyx; rw [Subst.single_apply_self, h]
  · rw [Subst.single_apply_ne b hyx, Term.subst]

theorem single_dom_subset [DecidableEq V] (x : V) (b : L.Term V) :
    (Subst.single x b).dom ⊆ {x} := by
  intro y hy
  rw [Subst.mem_dom_iff] at hy
  rw [Finset.mem_singleton]
  by_contra hyx
  exact hy (Subst.single_apply_ne b hyx)

theorem single_supportVars_subset [DecidableEq V] (x : V) (b : L.Term V) :
    (Subst.single x b).supportVars ⊆ insert x b.varFinset := by
  intro y hy
  rcases (Subst.mem_supportVars_iff _ _).mp hy with hd | hr
  · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (single_dom_subset x b hd)))
  · rcases (Subst.mem_ranVars_iff _ _).mp hr with ⟨z, hz, hyz⟩
    have hzx : z = x := Finset.mem_singleton.mp (single_dom_subset x b hz)
    subst hzx
    rw [Subst.single_apply_self] at hyz
    exact Finset.mem_insert_of_mem hyz

private theorem eqListVars_ofFn [DecidableEq V] {n : ℕ} (ts us : Fin n → L.Term V) :
    eqListVars (List.ofFn fun i : Fin n ↦ (ts i, us i)) =
      (Finset.univ.biUnion fun i ↦ (ts i).varFinset) ∪
      (Finset.univ.biUnion fun i ↦ (us i).varFinset) := by
  induction n with
  | zero => simp only [List.ofFn_zero, eqListVars_nil, Finset.univ_eq_empty, Finset.biUnion_empty,
      Finset.union_idempotent]
  | succ m ih =>
    rw [List.ofFn_succ, eqListVars_cons, ih]
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
    tauto

private theorem eqListSize_ofFn {n : ℕ} (ts us : Fin n → L.Term V) :
    eqListSize (List.ofFn fun i : Fin n ↦ (ts i, us i)) =
      (∑ i : Fin n, termSize (ts i)) + (∑ i : Fin n, termSize (us i)) := by
  induction n with
  | zero => simp only [List.ofFn_zero, eqListSize_nil, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.add_zero]
  | succ m ih =>
    rw [List.ofFn_succ, eqListSize_cons, ih, Fin.sum_univ_succ, Fin.sum_univ_succ]
    omega

private theorem map_single_eqListVars_subset [DecidableEq V] (x : V) (b : L.Term V)
    (hxb : x ∉ b.varFinset) (rest : List (L.Term V × L.Term V)) :
    eqListVars (rest.map fun p ↦ (p.1.subst (Subst.single x b), p.2.subst (Subst.single x b))) ⊆
      (eqListVars rest ∪ b.varFinset) \ {x} := by
  induction rest with
  | nil => simp only [List.map_nil, eqListVars_nil, Finset.empty_subset]
  | cons p tl ih =>
    rcases p with ⟨u, v⟩
    simp only [List.map_cons, eqListVars_cons]
    intro y hy
    have hterm : ∀ t : L.Term V, ∀ z ∈ (t.subst (Subst.single x b)).varFinset,
        z ∈ (t.varFinset ∪ b.varFinset) \ {x} := by
      intro t z hz
      rw [varFinset_subst, Finset.mem_biUnion] at hz
      rcases hz with ⟨w, hw, hzw⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union]
      by_cases hwx : w = x
      · subst hwx
        rw [Subst.single_apply_self] at hzw
        exact ⟨Or.inr hzw, fun hzx ↦ hxb (hzx ▸ hzw)⟩
      · rw [Subst.single_apply_ne _ hwx] at hzw
        simp only [Term.varFinset, Finset.mem_singleton] at hzw
        subst hzw
        exact ⟨Or.inl hw, hwx⟩
    rcases Finset.mem_union.mp hy with h12 | htl
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have h := hterm u y h1
        rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union] at h ⊢
        exact ⟨h.1.elim (fun hu ↦ Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
          Or.inr, h.2⟩
      · have h := hterm v y h2
        rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union] at h ⊢
        exact ⟨h.1.elim (fun hv ↦ Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
          Or.inr, h.2⟩
    · have h := ih htl
      rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union] at h ⊢
      exact ⟨h.1.elim (fun hr ↦ Or.inl (Finset.mem_union_right _ hr)) Or.inr, h.2⟩

/-- Core Martelli–Montanari MGU existence theorem: any unifiable finite list of first-order
term equations admits an idempotent MGU whose support variables lie inside `eqListVars C`. -/
theorem exists_idempotent_mgu [DecidableEq V] (C : List (L.Term V × L.Term V))
    (hunif : ∃ θ : Subst L V, Unifies C θ) :
    ∃ μ : Subst L V, μ.IsIdempotent ∧ IsMGU C μ ∧ μ.supportVars ⊆ eqListVars C := by
  classical
  have hmain : ∀ k m : ℕ, ∀ C : List (L.Term V × L.Term V),
      (eqListVars C).card ≤ k → eqListSize C ≤ m →
      (∃ θ : Subst L V, Unifies C θ) →
      ∃ μ : Subst L V, μ.IsIdempotent ∧ IsMGU C μ ∧ μ.supportVars ⊆ eqListVars C := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro C hcard hsize ⟨θ, hθ⟩
        cases C with
        | nil =>
          refine ⟨Subst.id, Subst.isIdempotent_id,
            isMGU_iff.mpr ⟨unifies_iff.mpr (fun _ h ↦ nomatch h),
              fun τ _ ↦ Subst.le_iff.mpr ⟨τ, Subst.id_comp τ⟩⟩, ?_⟩
          rw [Subst.supportVars_id]
          exact Finset.empty_subset _
        | cons p rest =>
          rcases p with ⟨a, b⟩
          have hθab : a.subst θ = b.subst θ := unifies_iff.mp hθ (a, b) List.mem_cons_self
          have hθrest : Unifies rest θ :=
            unifies_iff.mpr fun q hq ↦ unifies_iff.mp hθ q (List.mem_cons_of_mem _ hq)
          by_cases hab : a = b
          · subst hab
            have hvars_sub : eqListVars rest ⊆ eqListVars ((a, a) :: rest) :=
              Finset.subset_union_right
            have hcard' : (eqListVars rest).card ≤ k :=
              le_trans (Finset.card_le_card hvars_sub) hcard
            have hsz_lt : eqListSize rest < m := by
              have ha_pos := termSize_pos a
              simp only [eqListSize_cons] at hsize
              omega
            rcases ihm (eqListSize rest) hsz_lt rest hcard' (le_refl _) ⟨θ, hθrest⟩ with
              ⟨μ, hid, hmgu, hsupp⟩
            refine ⟨μ, hid, isMGU_iff.mpr ⟨unifies_iff.mpr fun q hq ↦ ?_, fun τ hτ ↦
              (isMGU_iff.mp hmgu).2 τ (unifies_iff.mpr fun q hq ↦
                unifies_iff.mp hτ q (List.mem_cons_of_mem _ hq))⟩, hsupp.trans hvars_sub⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · rfl
            · exact unifies_iff.mp (isMGU_iff.mp hmgu).1 q hq'
          · cases a with
            | var x =>
              have hxb : x ∉ b.varFinset :=
                not_mem_varFinset_of_unifies_var (by simpa only [Term.subst] using hθab)
                  (Ne.symm hab)
              let σ₁ : Subst L V := Subst.single x b
              let C' : List (L.Term V × L.Term V) :=
                rest.map fun q ↦ (q.1.subst σ₁, q.2.subst σ₁)
              have hσ₁θ : σ₁.comp θ = θ :=
                single_comp_eq_of_eq (by simpa only [Term.subst] using hθab)
              have hθ' : Unifies C' θ := by
                rw [unifies_iff]
                intro q hq
                rcases List.mem_map.mp hq with ⟨⟨u, v⟩, huv, rfl⟩
                rw [← Subst.subst_comp, ← Subst.subst_comp, hσ₁θ]
                exact unifies_iff.mp hθrest (u, v) huv
              have hsub_sdiff : eqListVars C' ⊆ eqListVars ((Term.var x, b) :: rest) \ {x} := by
                refine (map_single_eqListVars_subset x b hxb rest).trans ?_
                intro z hz
                rw [Finset.mem_sdiff] at hz ⊢
                rw [Finset.mem_union] at hz
                refine ⟨?_, hz.2⟩
                rcases hz.1 with hr | hb
                · exact Finset.mem_union_right _ hr
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
              have hxmem : x ∈ eqListVars ((Term.var x, b) :: rest) := by
                simp only [eqListVars_cons, Term.varFinset, Finset.mem_union,
                  Finset.mem_singleton, true_or]
              have hcard_lt : (eqListVars C').card < k := by
                have hlt : (eqListVars ((Term.var x, b) :: rest) \ {x}).card <
                    (eqListVars ((Term.var x, b) :: rest)).card := by
                  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxmem),
                    Finset.card_singleton]
                  have hpos : 0 < (eqListVars ((Term.var x, b) :: rest)).card :=
                    Finset.card_pos.mpr ⟨x, hxmem⟩
                  omega
                exact lt_of_le_of_lt (Finset.card_le_card hsub_sdiff) (lt_of_lt_of_le hlt hcard)
              rcases ihk (eqListVars C').card hcard_lt (eqListSize C') C' (le_refl _) (le_refl _)
                ⟨θ, hθ'⟩ with ⟨μ₂, hid₂, hmgu₂, hsupp₂⟩
              let μ : Subst L V := σ₁.comp μ₂
              have hxnot₂ : x ∉ μ₂.supportVars := fun hx₂ ↦
                (Finset.mem_sdiff.mp (hsub_sdiff (hsupp₂ hx₂))).2 (Finset.mem_singleton_self x)
              have hid : μ.IsIdempotent := by
                refine isIdempotent_comp_of_disjoint (single_idempotent_of_notMem hxb) hid₂ ?_
                rw [Finset.disjoint_left]
                intro z hzr hzd
                have hzx : z = x := Finset.mem_singleton.mp (single_dom_subset x b hzd)
                exact hxnot₂ (hzx ▸ μ₂.ranVars_subset_supportVars hzr)
              have hunif_μ : Unifies ((Term.var x, b) :: rest) μ := by
                rw [unifies_iff]
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · change (Term.var x).subst (σ₁.comp μ₂) = b.subst (σ₁.comp μ₂)
                  rw [Subst.subst_comp, Subst.subst_comp, Term.subst, Subst.single_apply_self]
                  have hbσ₁ : b.subst σ₁ = b := by
                    apply Subst.subst_eq_self_of_disjoint_dom
                    rw [Finset.disjoint_left]
                    intro z hzb hzd
                    exact hxb (Finset.mem_singleton.mp (single_dom_subset x b hzd) ▸ hzb)
                  rw [hbσ₁]
                · rw [Subst.subst_comp, Subst.subst_comp]
                  exact unifies_iff.mp (isMGU_iff.mp hmgu₂).1 (q.1.subst σ₁, q.2.subst σ₁)
                    (List.mem_map.mpr ⟨q, hq', rfl⟩)
              have hmgu : IsMGU ((Term.var x, b) :: rest) μ := by
                refine isMGU_iff.mpr ⟨hunif_μ, fun τ hτ ↦ ?_⟩
                have hτab : τ x = b.subst τ := by
                  simpa only [Term.subst] using unifies_iff.mp hτ (Term.var x, b) List.mem_cons_self
                have hσ₁τ : σ₁.comp τ = τ := single_comp_eq_of_eq hτab
                have hτ' : Unifies C' τ := by
                  rw [unifies_iff]
                  intro q hq
                  rcases List.mem_map.mp hq with ⟨⟨u, v⟩, huv, rfl⟩
                  rw [← Subst.subst_comp, ← Subst.subst_comp, hσ₁τ]
                  exact unifies_iff.mp hτ (u, v) (List.mem_cons_of_mem _ huv)
                rcases Subst.le_iff.mp ((isMGU_iff.mp hmgu₂).2 τ hτ') with ⟨χ, hχ⟩
                exact Subst.le_iff.mpr ⟨χ, by rw [Subst.comp_assoc, hχ, hσ₁τ]⟩
              have hsupp : μ.supportVars ⊆ eqListVars ((Term.var x, b) :: rest) := by
                refine (Subst.supportVars_comp_subset σ₁ μ₂).trans
                  (Finset.union_subset ?_ (hsupp₂.trans (hsub_sdiff.trans Finset.sdiff_subset)))
                refine (single_supportVars_subset x b).trans ?_
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hzb
                · exact hxmem
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzb)
              exact ⟨μ, hid, hmgu, hsupp⟩
            | @func n f ts =>
              cases b with
              | var y =>
                have hya : y ∉ (Term.func f ts).varFinset :=
                  not_mem_varFinset_of_unifies_var
                    (by simpa only [Term.subst] using hθab.symm) hab
                let σ₁ : Subst L V := Subst.single y (.func f ts)
                let C' : List (L.Term V × L.Term V) :=
                  rest.map fun q ↦ (q.1.subst σ₁, q.2.subst σ₁)
                have hσ₁θ : σ₁.comp θ = θ :=
                  single_comp_eq_of_eq (by simpa only [Term.subst] using hθab.symm)
                have hθ' : Unifies C' θ := by
                  rw [unifies_iff]
                  intro q hq
                  rcases List.mem_map.mp hq with ⟨⟨u, v⟩, huv, rfl⟩
                  rw [← Subst.subst_comp, ← Subst.subst_comp, hσ₁θ]
                  exact unifies_iff.mp hθrest (u, v) huv
                have hsub_sdiff :
                    eqListVars C' ⊆ eqListVars ((Term.func f ts, Term.var y) :: rest) \ {y} := by
                  refine (map_single_eqListVars_subset y (.func f ts) hya rest).trans ?_
                  intro z hz
                  rw [Finset.mem_sdiff] at hz ⊢
                  rw [Finset.mem_union] at hz
                  refine ⟨?_, hz.2⟩
                  rcases hz.1 with hr | ha
                  · exact Finset.mem_union_right _ hr
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
                have hymem : y ∈ eqListVars ((Term.func f ts, Term.var y) :: rest) := by
                  simp only [eqListVars_cons, Term.varFinset, Finset.mem_union,
                    Finset.mem_singleton, or_true, true_or]
                have hcard_lt : (eqListVars C').card < k := by
                  have hlt : (eqListVars ((Term.func f ts, Term.var y) :: rest) \ {y}).card <
                      (eqListVars ((Term.func f ts, Term.var y) :: rest)).card := by
                    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hymem),
                      Finset.card_singleton]
                    have hpos : 0 < (eqListVars ((Term.func f ts, Term.var y) :: rest)).card :=
                      Finset.card_pos.mpr ⟨y, hymem⟩
                    omega
                  exact lt_of_le_of_lt (Finset.card_le_card hsub_sdiff) (lt_of_lt_of_le hlt hcard)
                rcases ihk (eqListVars C').card hcard_lt (eqListSize C') C' (le_refl _) (le_refl _)
                  ⟨θ, hθ'⟩ with ⟨μ₂, hid₂, hmgu₂, hsupp₂⟩
                let μ : Subst L V := σ₁.comp μ₂
                have hynot₂ : y ∉ μ₂.supportVars := fun hy₂ ↦
                  (Finset.mem_sdiff.mp (hsub_sdiff (hsupp₂ hy₂))).2 (Finset.mem_singleton_self y)
                have hid : μ.IsIdempotent := by
                  refine isIdempotent_comp_of_disjoint (single_idempotent_of_notMem hya) hid₂ ?_
                  rw [Finset.disjoint_left]
                  intro z hzr hzd
                  have hzy : z = y := Finset.mem_singleton.mp (single_dom_subset y _ hzd)
                  exact hynot₂ (hzy ▸ μ₂.ranVars_subset_supportVars hzr)
                have hunif_μ : Unifies ((Term.func f ts, Term.var y) :: rest) μ := by
                  rw [unifies_iff]
                  intro q hq
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · change (Term.func f ts).subst (σ₁.comp μ₂) = (Term.var y).subst (σ₁.comp μ₂)
                    rw [Subst.subst_comp, Subst.subst_comp, Term.subst, Subst.single_apply_self]
                    have haσ₁ : (Term.func f ts).subst σ₁ = Term.func f ts := by
                      apply Subst.subst_eq_self_of_disjoint_dom
                      rw [Finset.disjoint_left]
                      intro z hza hzd
                      exact hya (Finset.mem_singleton.mp (single_dom_subset y _ hzd) ▸ hza)
                    rw [haσ₁]
                  · rw [Subst.subst_comp, Subst.subst_comp]
                    exact unifies_iff.mp (isMGU_iff.mp hmgu₂).1 (q.1.subst σ₁, q.2.subst σ₁)
                      (List.mem_map.mpr ⟨q, hq', rfl⟩)
                have hmgu : IsMGU ((Term.func f ts, Term.var y) :: rest) μ := by
                  refine isMGU_iff.mpr ⟨hunif_μ, fun τ hτ ↦ ?_⟩
                  have hτab : τ y = (Term.func f ts).subst τ := by
                    simpa only [Term.subst] using (unifies_iff.mp hτ (Term.func f ts, Term.var y)
                      List.mem_cons_self).symm
                  have hσ₁τ : σ₁.comp τ = τ := single_comp_eq_of_eq hτab
                  have hτ' : Unifies C' τ := by
                    rw [unifies_iff]
                    intro q hq
                    rcases List.mem_map.mp hq with ⟨⟨u, v⟩, huv, rfl⟩
                    rw [← Subst.subst_comp, ← Subst.subst_comp, hσ₁τ]
                    exact unifies_iff.mp hτ (u, v) (List.mem_cons_of_mem _ huv)
                  rcases Subst.le_iff.mp ((isMGU_iff.mp hmgu₂).2 τ hτ') with ⟨χ, hχ⟩
                  exact Subst.le_iff.mpr ⟨χ, by rw [Subst.comp_assoc, hχ, hσ₁τ]⟩
                have hsupp : μ.supportVars ⊆ eqListVars ((Term.func f ts, Term.var y) :: rest) := by
                  refine (Subst.supportVars_comp_subset σ₁ μ₂).trans
                    (Finset.union_subset ?_ (hsupp₂.trans (hsub_sdiff.trans Finset.sdiff_subset)))
                  refine (single_supportVars_subset y (.func f ts)).trans ?_
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hza
                  · exact hymem
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hza)
                exact ⟨μ, hid, hmgu, hsupp⟩
              | @func m' g us =>
                simp only [Term.subst] at hθab
                injection hθab with hnm hfg hts
                subst hnm
                have hfg' : f = g := eq_of_heq hfg
                subst hfg'
                have hts' : ∀ i : Fin n, (ts i).subst θ = (us i).subst θ :=
                  congrFun (eq_of_heq hts)
                let C' : List (L.Term V × L.Term V) :=
                  (List.ofFn fun i : Fin n ↦ (ts i, us i)) ++ rest
                have hvars_eq : eqListVars C' =
                    eqListVars ((Term.func f ts, Term.func f us) :: rest) := by
                  simp only [C', eqListVars_append, eqListVars_ofFn, eqListVars_cons,
                    Term.varFinset]
                have hsz_lt : eqListSize C' < m := by
                  simp only [C', eqListSize_append, eqListSize_ofFn]
                  simp only [eqListSize_cons, termSize_func] at hsize
                  omega
                have hθ' : Unifies C' θ := by
                  rw [unifies_iff]
                  intro q hq
                  rcases List.mem_append.mp hq with h1 | h2
                  · rcases List.mem_ofFn.mp h1 with ⟨i, rfl⟩
                    exact hts' i
                  · exact unifies_iff.mp hθrest q h2
                rcases ihm (eqListSize C') hsz_lt C' (hvars_eq ▸ hcard) (le_refl _) ⟨θ, hθ'⟩ with
                  ⟨μ, hid, hmgu, hsupp⟩
                refine ⟨μ, hid, isMGU_iff.mpr ⟨unifies_iff.mpr fun q hq ↦ ?_,
                  fun τ hτ ↦ (isMGU_iff.mp hmgu).2 τ (unifies_iff.mpr fun q hq ↦ ?_)⟩,
                  hvars_eq ▸ hsupp⟩
                · rcases List.mem_cons.mp hq with rfl | hq'
                  · simp only [Term.subst]
                    congr 1; funext i
                    exact unifies_iff.mp (isMGU_iff.mp hmgu).1 (ts i, us i)
                      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
                  · exact unifies_iff.mp (isMGU_iff.mp hmgu).1 q (List.mem_append_right _ hq')
                · rcases List.mem_append.mp hq with h1 | h2
                  · rcases List.mem_ofFn.mp h1 with ⟨i, rfl⟩
                    have hfunc := unifies_iff.mp hτ (Term.func f ts, Term.func f us)
                      List.mem_cons_self
                    simp only [Term.subst] at hfunc
                    injection hfunc with _ _ htu
                    exact congrFun htu i
                  · exact unifies_iff.mp hτ q (List.mem_cons_of_mem _ h2)
  exact hmain (eqListVars C).card (eqListSize C) C (le_refl _) (le_refl _) hunif

end UnificationHelpers

/-! ### Consequences of Canonical MGU Existence -/

section MGUProperties

variable {L : FirstOrder.Language.{v, w}} {V : Type u'}

/-- Any MGU maps variables outside `eqListVars C` injectively to variables
(used in Remark `rem:rightground:basic`). -/
theorem mgu_maps_outside_to_var_inj [DecidableEq V] {C : List (L.Term V × L.Term V)}
    {σ : Subst L V} (hσ : IsMGU C σ) :
    (∀ x ∉ eqListVars C, ∃ y : V, σ x = .var y) ∧
    (∀ x ∉ eqListVars C, ∀ y ∉ eqListVars C, σ x = σ y → x = y) := by
  rcases exists_idempotent_mgu C ⟨σ, (isMGU_iff.mp hσ).1⟩ with ⟨μ, _, hμ, hsupp⟩
  rcases Subst.le_iff.mp ((isMGU_iff.mp hσ).2 μ (isMGU_iff.mp hμ).1) with ⟨χ, hχ⟩
  have hμ_out : ∀ x ∉ eqListVars C, μ x = .var x := by
    intro x hx
    have hnd : x ∉ μ.dom := fun hd ↦ hx (hsupp (μ.dom_subset_supportVars hd))
    rwa [Subst.mem_dom_iff, not_not] at hnd
  constructor
  · intro x hx
    have h1 : (σ x).subst χ = .var x := by
      rw [← Subst.comp_apply, hχ, hμ_out x hx]
    cases hσx : σ x with
    | var y => exact ⟨y, rfl⟩
    | func f ts =>
      rw [hσx, Term.subst] at h1
      cases h1
  · intro x hx y hy hxy
    have h1 : (σ x).subst χ = .var x := by rw [← Subst.comp_apply, hχ, hμ_out x hx]
    have h2 : (σ y).subst χ = .var y := by rw [← Subst.comp_apply, hχ, hμ_out y hy]
    rw [hxy] at h1
    exact Term.var.inj (h1.symm.trans h2)

/-- Applying a substitution that maps a term's variables to variables preserves `nvposFinset`. -/
theorem nvposFinset_subst_of_maps_to_var [DecidableEq V] {t : L.Term V} {σ : Subst L V}
    (hvar : ∀ x ∈ t.varFinset, ∃ y : V, σ x = .var y) :
    nvposFinset (t.subst σ) = nvposFinset t := by
  ext p
  constructor
  · intro hp
    have hpos := nvposFinset_subset_posFinset (t.subst σ) hp
    rcases posFinset_subst_split σ hpos with hnv | ⟨q, p', x, _, hq, rfl, hp'⟩
    · exact hnv
    · exfalso
      have hx : x ∈ t.varFinset := (mem_varFinset_iff_exists_subtermAt t x).mpr ⟨q, hq⟩
      rcases hvar x hx with ⟨y, hy⟩
      rw [hy, posFinset_var, Finset.mem_singleton] at hp'
      subst hp'
      rw [List.append_nil] at hp
      rcases (mem_nvposFinset_iff _ _).mp hp with ⟨n, f, ts, hsub⟩
      rw [subtermAt_subst σ (mem_posFinset_of_subtermAt_eq_some hq), hq] at hsub
      simp only [Option.map_some, Term.subst, hy, Option.some.injEq, reduceCtorEq] at hsub
  · exact fun hp ↦ nvposFinset_subset_subst σ hp

/-- Lifting an MGU of `(u =? v, x₀ =? x₀)` (with `x₀` fresh) to an MGU of `(u, v)` that
agrees with the given MGU on any finite variable set `F` not containing `x₀`
(used in Theorem `cor:basic:narrowing:to:calculus`). -/
theorem exists_mgu_of_eqTerm_fresh_var [DecidableEq V]
    {u v : (extLang L).Term V} {x₀ : V} {ρ : Subst (extLang L) V} {F : Finset V}
    (hxuv : x₀ ∉ u.varFinset ∪ v.varFinset) (hxF : x₀ ∉ F)
    (hρ : IsPairMGU (eqTerm u v) (eqTerm (.var x₀) (.var x₀)) ρ) :
    ∃ ρ' : Subst (extLang L) V, IsPairMGU u v ρ' ∧ ∀ a ∈ F, ρ' a = ρ a := by
  have huv_unif : u.subst ρ = v.subst ρ := by
    have h1 := (isPairMGU_iff.mp hρ).1
    simp only [eqTerm_subst, Term.subst] at h1
    rcases eqTerm_inj h1 with ⟨hu, hv⟩
    exact hu.trans hv.symm
  rcases exists_idempotent_mgu [(u, v)] ⟨ρ, unifies_iff.mpr fun q hq ↦ by
    rcases List.mem_singleton.mp hq with rfl; exact huv_unif⟩ with ⟨μ, hidμ, hμ, hsuppμ⟩
  have hvars_uv : eqListVars [(u, v)] = u.varFinset ∪ v.varFinset := by
    simp only [eqListVars_cons, eqListVars_nil, Finset.union_empty]
  rw [hvars_uv] at hsuppμ
  have hxnotμ : x₀ ∉ μ.supportVars := fun h ↦ hxuv (hsuppμ h)
  let μ₁ : Subst (extLang L) V := μ.update x₀ (u.subst μ)
  have hμ₁_eq : (eqTerm u v).subst μ₁ = (eqTerm (.var x₀) (.var x₀)).subst μ₁ := by
    have hux : ∀ t : (extLang L).Term V, x₀ ∉ t.varFinset → t.subst μ₁ = t.subst μ := by
      intro t ht
      apply subst_congr
      intro a ha
      exact Subst.update_apply_ne μ (u.subst μ) (fun h ↦ ht (h ▸ ha))
    simp only [eqTerm_subst, Term.subst, μ₁, Subst.update_apply_self]
    rw [hux u (fun h ↦ hxuv (Finset.mem_union_left _ h)),
      hux v (fun h ↦ hxuv (Finset.mem_union_right _ h)),
      unifies_iff.mp (isMGU_iff.mp hμ).1 (u, v) List.mem_cons_self]
  have hμ₁_mgu : IsPairMGU (eqTerm u v) (eqTerm (.var x₀) (.var x₀)) μ₁ := by
    refine isPairMGU_iff.mpr ⟨hμ₁_eq, fun τ hτ ↦ Subst.le_iff.mpr ⟨τ, ?_⟩⟩
    simp only [eqTerm_subst, Term.subst] at hτ
    rcases eqTerm_inj hτ with ⟨hu, hv⟩
    have hτuv : Unifies [(u, v)] τ := unifies_iff.mpr fun q hq ↦ by
      rcases List.mem_singleton.mp hq with rfl; exact hu.trans hv.symm
    have hμτ : μ.comp τ = τ := isMGU_idempotent_comp_unifier hidμ hμ hτuv
    ext a
    change (μ₁.comp τ) a = τ a
    rw [Subst.comp_apply]
    by_cases hax : a = x₀
    · subst hax
      simp only [μ₁, Subst.update_apply_self, ← Subst.subst_comp, hμτ, hu]
    · simp only [μ₁, Subst.update_apply_ne _ _ hax, ← Subst.comp_apply, hμτ]
  rcases Subst.le_iff.mp ((isPairMGU_iff.mp hμ₁_mgu).2 ρ (isPairMGU_iff.mp hρ).1) with ⟨χ₁, hχ₁⟩
  rcases Subst.le_iff.mp ((isPairMGU_iff.mp hρ).2 μ₁ hμ₁_eq) with ⟨χ₂, hχ₂⟩
  have hχ12 : μ₁.comp (χ₁.comp χ₂) = μ₁ := by rw [← Subst.comp_assoc, hχ₁, hχ₂]
  let S : Finset V := F.biUnion fun a ↦ (μ a).varFinset
  have hS_fixed : ∀ b ∈ S, (χ₁.comp χ₂) b = .var b := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨a, haF, hba⟩
    have hax : a ≠ x₀ := fun h ↦ hxF (h ▸ haF)
    have hbx : b ≠ x₀ := by
      rintro rfl
      by_cases had : a ∈ μ.dom
      · exact hxnotμ (μ.ranVars_subset_supportVars ((μ.mem_ranVars_iff b).mpr ⟨a, had, hba⟩))
      · rw [Subst.mem_dom_iff, not_not] at had
        rw [had] at hba
        simp only [Term.varFinset, Finset.mem_singleton] at hba
        exact hax hba.symm
    have hbd : b ∉ μ.dom := by
      intro hdom
      by_cases had : a ∈ μ.dom
      · have hbr : b ∈ μ.ranVars := (μ.mem_ranVars_iff b).mpr ⟨a, had, hba⟩
        exact Finset.disjoint_left.mp ((Subst.isIdempotent_iff_disjoint μ).mp hidμ) hdom hbr
      · have hnd : a ∉ μ.dom := had
        rw [Subst.mem_dom_iff, not_not] at had
        rw [had] at hba
        simp only [Term.varFinset, Finset.mem_singleton] at hba
        exact hnd (hba ▸ hdom)
    have hμb : μ b = .var b := by rwa [Subst.mem_dom_iff, not_not] at hbd
    have hμ₁b : μ₁ b = .var b := by simp only [μ₁, Subst.update_apply_ne _ _ hbx, hμb]
    have hEq := congrArg (fun f : Subst (extLang L) V ↦ f b) hχ12
    simpa only [Subst.comp_apply, hμ₁b, Term.subst] using hEq
  have hχ₁_var : ∀ b ∈ S, ∃ c : V, χ₁ b = .var c := by
    intro b hb
    have hfix := hS_fixed b hb
    rw [Subst.comp_apply] at hfix
    cases h : χ₁ b with
    | var c => exact ⟨c, rfl⟩
    | func _ _ => rw [h, Term.subst] at hfix; cases hfix
  classical
  let f : V → V := fun b ↦
    if hb : b ∈ S then (hχ₁_var b hb).choose else b
  have hf_spec : ∀ b ∈ S, χ₁ b = .var (f b) := by
    intro b hb
    simp only [f, hb, ↓reduceDIte]
    exact (hχ₁_var b hb).choose_spec
  have hf_inj : Set.InjOn f (S : Set V) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := hS_fixed b₁ hb₁
    have h2 := hS_fixed b₂ hb₂
    rw [Subst.comp_apply, hf_spec b₁ hb₁, Term.subst] at h1
    rw [Subst.comp_apply, hf_spec b₂ hb₂, Term.subst] at h2
    rw [heq] at h1
    exact Term.var.inj (h1.symm.trans h2)
  rcases Subst.exists_perm_of_injOn S f hf_inj with ⟨e, hfin, he⟩
  refine ⟨μ.comp (Subst.ofPerm e hfin), isPairMGU_iff_isMGU.mpr (isMGU_comp_perm hμ e hfin),
    fun a haF ↦ ?_⟩
  have hax : a ≠ x₀ := fun h ↦ hxF (h ▸ haF)
  have hρa : ρ a = (μ a).subst χ₁ := by
    have hEq := congrArg (fun g : Subst (extLang L) V ↦ g a) hχ₁
    simpa only [Subst.comp_apply, μ₁, Subst.update_apply_ne _ _ hax] using hEq.symm
  rw [hρa, Subst.comp_apply]
  apply subst_congr
  intro b hb
  have hbS : b ∈ S := Finset.mem_biUnion.mpr ⟨a, haF, hb⟩
  rw [Subst.ofPerm_apply, he b hbS, hf_spec b hbS]

end MGUProperties

end Papers.arxiv_2507_19630
