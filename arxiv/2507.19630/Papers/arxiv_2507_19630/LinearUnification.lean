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

public import Papers.arxiv_2507_19630.Unification

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Basic

/-!
# Linear-Term Syntactic Unification and Linearity Preservation

This module proves the linear-term unification lemma used in the completeness proof of
ordinary quantitative narrowing (Theorem `lem:weak:completeness`, `main.tex:979-981`).

## Main results

* `exists_linear_mgu`: unifying a linear term `s` with a variable-disjoint term `l` yields an
  idempotent MGU `φ` with `φ.supportVars ⊆ s.varFinset ∪ l.varFinset` mapping each variable of
  `l` to a linear term, with pairwise variable-disjoint images across distinct variables of `l`.
* `mgu_replaceAt_isLinear`: applying `φ` to `t[r]_p` preserves linearity whenever `t` and `r`
  are linear, `t|_p = s`, `V(r) ⊆ V(l)`, and `V(t)` is disjoint from `V(l)`.
-/

public section

namespace Papers.arxiv_2507_19630

open FirstOrder FirstOrder.Language

universe v w u'

section LinearUnification

variable {L : FirstOrder.Language.{v, w}} {V : Type u'}

/-- Disjoint union of a finite family of substitutions on pairwise-disjoint variable sets. -/
private noncomputable def disjointUnionSubst [DecidableEq V] {ι : Type*} [Fintype ι]
    (S : ι → Finset V) (μ : ι → Subst L V) : Subst L V where
  toFun x := by
    classical
    exact if h : ∃ i : ι, x ∈ S i then μ h.choose x else .var x
  finite_dom := by
    classical
    refine (Finset.univ.biUnion S).finite_toSet.subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx
    by_contra hnot
    have hno : ¬ ∃ i : ι, x ∈ S i := by
      rintro ⟨i, hi⟩
      exact hnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩))
    simp only [hno, ↓reduceDIte, not_true_eq_false] at hx

private theorem disjointUnionSubst_apply_mem [DecidableEq V] {ι : Type*} [Fintype ι]
    {S : ι → Finset V} (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (μ : ι → Subst L V) {i : ι} {x : V} (hx : x ∈ S i) :
    disjointUnionSubst S μ x = μ i x := by
  classical
  change (if h : ∃ j : ι, x ∈ S j then μ h.choose x else .var x) = μ i x
  have hex : ∃ j : ι, x ∈ S j := ⟨i, hx⟩
  simp only [hex, ↓reduceDIte]
  have hEq : hex.choose = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hex.choose i hne) hex.choose_spec hx
  rw [hEq]

private theorem disjointUnionSubst_apply_notMem [DecidableEq V] {ι : Type*} [Fintype ι]
    {S : ι → Finset V} (μ : ι → Subst L V) {x : V} (hx : ∀ i, x ∉ S i) :
    disjointUnionSubst S μ x = .var x := by
  classical
  change (if h : ∃ j : ι, x ∈ S j then μ h.choose x else .var x) = .var x
  have hno : ¬ ∃ j : ι, x ∈ S j := fun ⟨i, hi⟩ ↦ hx i hi
  simp only [hno, ↓reduceDIte]

/-- Unifying two variable-disjoint linear terms yields an idempotent variable-bounded MGU
whose unified term is linear. -/
private theorem exists_linear_mgu_two [DecidableEq V] (u₁ u₂ : L.Term V)
    (h1 : IsLinear u₁) (h2 : IsLinear u₂) (hdisj : Disjoint u₁.varFinset u₂.varFinset)
    (hunif : ∃ θ : Subst L V, u₁.subst θ = u₂.subst θ) :
    ∃ μ : Subst L V, μ.IsIdempotent ∧ IsPairMGU u₁ u₂ μ ∧
      μ.supportVars ⊆ u₁.varFinset ∪ u₂.varFinset ∧ IsLinear (u₁.subst μ) := by
  have hmain : ∀ m : ℕ, ∀ u₁ u₂ : L.Term V, termSize u₁ + termSize u₂ ≤ m →
      IsLinear u₁ → IsLinear u₂ → Disjoint u₁.varFinset u₂.varFinset →
      (∃ θ : Subst L V, u₁.subst θ = u₂.subst θ) →
      ∃ μ : Subst L V, μ.IsIdempotent ∧ IsPairMGU u₁ u₂ μ ∧
        μ.supportVars ⊆ u₁.varFinset ∪ u₂.varFinset ∧ IsLinear (u₁.subst μ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u₁ u₂ hsize h1 h2 hdisj ⟨θ, hθ⟩
      cases u₁ with
      | var x =>
        have hxu₂ : x ∉ u₂.varFinset :=
          Finset.disjoint_left.mp hdisj (by simp only [Term.varFinset, Finset.mem_singleton])
        let μ : Subst L V := Subst.single x u₂
        have hid : μ.IsIdempotent := single_idempotent_of_notMem hxu₂
        have hu₂μ : u₂.subst μ = u₂ := by
          apply Subst.subst_eq_self_of_disjoint_dom
          rw [Finset.disjoint_left]
          intro z hzu₂ hzd
          exact hxu₂ (Finset.mem_singleton.mp (single_dom_subset x u₂ hzd) ▸ hzu₂)
        refine ⟨μ, hid, isPairMGU_iff.mpr ⟨?_, fun τ hτ ↦ Subst.le_iff.mpr ⟨τ,
          single_comp_eq_of_eq (by simpa only [Term.subst] using hτ)⟩⟩, ?_, ?_⟩
        · simp only [Term.subst, μ, Subst.single_apply_self, hu₂μ]
        · refine (single_supportVars_subset x u₂).trans ?_
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzu₂
          · exact Finset.mem_union_left _ (by simp only [Term.varFinset, Finset.mem_singleton])
          · exact Finset.mem_union_right _ hzu₂
        · simp only [Term.subst, μ, Subst.single_apply_self]; exact h2
      | @func n f ts =>
        cases u₂ with
        | var y =>
          have hyu₁ : y ∉ (Term.func f ts).varFinset :=
            Finset.disjoint_right.mp hdisj (by simp only [Term.varFinset, Finset.mem_singleton])
          let μ : Subst L V := Subst.single y (.func f ts)
          have hid : μ.IsIdempotent := single_idempotent_of_notMem hyu₁
          have hu₁μ : (Term.func f ts).subst μ = Term.func f ts := by
            apply Subst.subst_eq_self_of_disjoint_dom
            rw [Finset.disjoint_left]
            intro z hzu₁ hzd
            exact hyu₁ (Finset.mem_singleton.mp (single_dom_subset y _ hzd) ▸ hzu₁)
          refine ⟨μ, hid, isPairMGU_iff.mpr ⟨?_, fun τ hτ ↦ Subst.le_iff.mpr ⟨τ,
            single_comp_eq_of_eq (by simpa only [Term.subst] using hτ.symm)⟩⟩, ?_, ?_⟩
          · rw [hu₁μ, Term.subst, Subst.single_apply_self]
          · refine (single_supportVars_subset y (.func f ts)).trans ?_
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzu₁
            · exact Finset.mem_union_right _ (by simp only [Term.varFinset, Finset.mem_singleton])
            · exact Finset.mem_union_left _ hzu₁
          · rw [hu₁μ]; exact h1
        | @func m' g us =>
          simp only [Term.subst] at hθ
          injection hθ with hnm hfg hts
          subst hnm
          have hfg' : f = g := eq_of_heq hfg
          subst hfg'
          have hts' : ∀ i : Fin n, (ts i).subst θ = (us i).subst θ := congrFun (eq_of_heq hts)
          rcases (isLinear_func_iff f ts).mp h1 with ⟨h1l, h1d⟩
          rcases (isLinear_func_iff f us).mp h2 with ⟨h2l, h2d⟩
          have hchild : ∀ i : Fin n, ∃ μi : Subst L V, μi.IsIdempotent ∧
              IsPairMGU (ts i) (us i) μi ∧
              μi.supportVars ⊆ (ts i).varFinset ∪ (us i).varFinset ∧
              IsLinear ((ts i).subst μi) := by
            intro i
            have hsz_i : termSize (ts i) + termSize (us i) < m := by
              simp only [termSize_func] at hsize
              have hle1 : termSize (ts i) ≤ ∑ j, termSize (ts j) :=
                Finset.single_le_sum (f := fun j ↦ termSize (ts j))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              have hle2 : termSize (us i) ≤ ∑ j, termSize (us j) :=
                Finset.single_le_sum (f := fun j ↦ termSize (us j))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              omega
            have hdisj_i : Disjoint (ts i).varFinset (us i).varFinset := by
              refine hdisj.mono ?_ ?_
              · intro x hx
                simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨i, hx⟩
              · intro x hx
                simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨i, hx⟩
            exact ih (termSize (ts i) + termSize (us i)) hsz_i (ts i) (us i) (le_refl _)
              (h1l i) (h2l i) hdisj_i ⟨θ, hts' i⟩
          classical
          let μi : Fin n → Subst L V := fun i ↦ (hchild i).choose
          have hμi_spec : ∀ i, (μi i).IsIdempotent ∧ IsPairMGU (ts i) (us i) (μi i) ∧
              (μi i).supportVars ⊆ (ts i).varFinset ∪ (us i).varFinset ∧
              IsLinear ((ts i).subst (μi i)) := fun i ↦ (hchild i).choose_spec
          let S : Fin n → Finset V := fun i ↦ (ts i).varFinset ∪ (us i).varFinset
          have hSdisj : ∀ i j : Fin n, i ≠ j → Disjoint (S i) (S j) := by
            intro i j hij
            refine Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_right.mpr ⟨h1d i j hij, ?_⟩,
               Finset.disjoint_union_right.mpr ⟨?_, h2d i j hij⟩⟩
            · refine hdisj.mono ?_ ?_
              · intro x hx
                simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨i, hx⟩
              · intro x hx
                simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨j, hx⟩
            · refine hdisj.symm.mono ?_ ?_
              · intro x hx
                simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨i, hx⟩
              · intro x hx
                simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨j, hx⟩
          let μ : Subst L V := disjointUnionSubst S μi
          have hμ_on : ∀ i : Fin n, ∀ t : L.Term V, t.varFinset ⊆ S i →
              t.subst μ = t.subst (μi i) := by
            intro i t ht
            apply subst_congr
            intro x hx
            exact disjointUnionSubst_apply_mem hSdisj μi (ht hx)
          have hsupp : μ.supportVars ⊆ (Term.func f ts).varFinset ∪ (Term.func f us).varFinset := by
            have hSsub : ∀ i, S i ⊆ (Term.func f ts).varFinset ∪ (Term.func f us).varFinset := by
              intro i x hx
              rcases Finset.mem_union.mp hx with h1 | h2
              · exact Finset.mem_union_left _
                  (by simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                      exact ⟨i, h1⟩)
              · exact Finset.mem_union_right _
                  (by simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
                      exact ⟨i, h2⟩)
            intro x hx
            rcases (μ.mem_supportVars_iff x).mp hx with hd | hr
            · rw [Subst.mem_dom_iff] at hd
              by_cases hex : ∃ i, x ∈ S i
              · rcases hex with ⟨i, hi⟩; exact hSsub i hi
              · exact absurd (disjointUnionSubst_apply_notMem μi (fun i hi ↦ hex ⟨i, hi⟩)) hd
            · rcases (μ.mem_ranVars_iff x).mp hr with ⟨y, hyd, hxy⟩
              rw [Subst.mem_dom_iff] at hyd
              by_cases hex : ∃ i, y ∈ S i
              · rcases hex with ⟨i, hi⟩
                rw [disjointUnionSubst_apply_mem hSdisj μi hi] at hxy hyd
                have hxr : x ∈ (μi i).ranVars :=
                  ((μi i).mem_ranVars_iff x).mpr ⟨y, (Subst.mem_dom_iff _ _).mpr hyd, hxy⟩
                exact hSsub i ((hμi_spec i).2.2.1 ((μi i).ranVars_subset_supportVars hxr))
              · exact absurd (disjointUnionSubst_apply_notMem μi (fun i hi ↦ hex ⟨i, hi⟩)) hyd
          have hid : μ.IsIdempotent := by
            rw [Subst.isIdempotent_iff]
            ext x
            change (μ.comp μ) x = μ x
            rw [Subst.comp_apply]
            by_cases hex : ∃ i, x ∈ S i
            · rcases hex with ⟨i, hi⟩
              rw [disjointUnionSubst_apply_mem hSdisj μi hi]
              by_cases hxd : x ∈ (μi i).dom
              · have hsub : (μi i x).varFinset ⊆ S i := fun z hz ↦
                  (hμi_spec i).2.2.1 ((μi i).ranVars_subset_supportVars
                    (((μi i).mem_ranVars_iff z).mpr ⟨x, hxd, hz⟩))
                rw [hμ_on i _ hsub, ← Subst.comp_apply]
                exact congrArg (fun g : Subst L V ↦ g x) (Subst.isIdempotent_iff.mp (hμi_spec i).1)
              · rw [Subst.mem_dom_iff, not_not] at hxd
                rw [hxd, Term.subst, disjointUnionSubst_apply_mem hSdisj μi hi, hxd]
            · rw [disjointUnionSubst_apply_notMem μi (fun i hi ↦ hex ⟨i, hi⟩), Term.subst,
                disjointUnionSubst_apply_notMem μi (fun i hi ↦ hex ⟨i, hi⟩)]
          have hunif_μ : (Term.func f ts).subst μ = (Term.func f us).subst μ := by
            simp only [Term.subst]
            congr 1; funext i
            rw [hμ_on i (ts i) Finset.subset_union_left, hμ_on i (us i) Finset.subset_union_right]
            exact (isPairMGU_iff.mp (hμi_spec i).2.1).1
          have hmgu : IsPairMGU (Term.func f ts) (Term.func f us) μ := by
            refine isPairMGU_iff.mpr ⟨hunif_μ, fun τ hτ ↦ Subst.le_iff.mpr ⟨τ, ?_⟩⟩
            simp only [Term.subst] at hτ
            injection hτ with _ _ htu
            have htu' : ∀ i, (ts i).subst τ = (us i).subst τ := congrFun htu
            ext x
            change (μ.comp τ) x = τ x
            rw [Subst.comp_apply]
            by_cases hex : ∃ i, x ∈ S i
            · rcases hex with ⟨i, hi⟩
              rw [disjointUnionSubst_apply_mem hSdisj μi hi]
              have hcomp := isMGU_idempotent_comp_unifier (hμi_spec i).1
                (isPairMGU_iff_isMGU.mp (hμi_spec i).2.1)
                (unifies_iff.mpr fun q hq ↦ by
                  rcases List.mem_singleton.mp hq with rfl; exact htu' i)
              rw [← Subst.comp_apply]
              exact congrArg (fun g : Subst L V ↦ g x) hcomp
            · rw [disjointUnionSubst_apply_notMem μi (fun i hi ↦ hex ⟨i, hi⟩), Term.subst]
          have hlin : IsLinear ((Term.func f ts).subst μ) := by
            simp only [Term.subst]
            refine (isLinear_func_iff f _).mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
            · rw [hμ_on i (ts i) Finset.subset_union_left]
              exact (hμi_spec i).2.2.2
            · rw [hμ_on i (ts i) Finset.subset_union_left, hμ_on j (ts j) Finset.subset_union_left]
              have hvar_sub : ∀ k, ((ts k).subst (μi k)).varFinset ⊆ S k := by
                intro k z hz
                rw [varFinset_subst, Finset.mem_biUnion] at hz
                rcases hz with ⟨w, hw, hzw⟩
                by_cases hwd : w ∈ (μi k).dom
                · exact (hμi_spec k).2.2.1 ((μi k).ranVars_subset_supportVars
                    (((μi k).mem_ranVars_iff z).mpr ⟨w, hwd, hzw⟩))
                · rw [Subst.mem_dom_iff, not_not] at hwd
                  rw [hwd] at hzw
                  simp only [Term.varFinset, Finset.mem_singleton] at hzw
                  subst hzw
                  exact Finset.mem_union_left _ hw
              exact (hSdisj i j hij).mono (hvar_sub i) (hvar_sub j)
          exact ⟨μ, hid, hmgu, hsupp, hlin⟩
  exact hmain (termSize u₁ + termSize u₂) u₁ u₂ (le_refl _) h1 h2 hdisj hunif

/-- Unifying a nonempty list of pairwise variable-disjoint linear terms yields an idempotent
variable-bounded MGU whose common unified term is linear. -/
private theorem exists_linear_mgu_list [DecidableEq V] (t₀ : L.Term V) (ts : List (L.Term V))
    (hlin : ∀ t ∈ t₀ :: ts, IsLinear t)
    (hdisj : (t₀ :: ts).Pairwise fun a b ↦ Disjoint a.varFinset b.varFinset)
    (hunif : ∃ θ : Subst L V, ∀ t ∈ t₀ :: ts, t.subst θ = t₀.subst θ) :
    ∃ μ : Subst L V, μ.IsIdempotent ∧
      IsMGU (ts.map fun t ↦ (t₀, t)) μ ∧
      μ.supportVars ⊆ (t₀ :: ts).foldr (fun t acc ↦ t.varFinset ∪ acc) ∅ ∧
      IsLinear (t₀.subst μ) := by
  induction ts generalizing t₀ with
  | nil =>
    refine ⟨Subst.id, Subst.isIdempotent_id,
      isMGU_iff.mpr ⟨unifies_iff.mpr (fun _ h ↦ nomatch h),
        fun τ _ ↦ Subst.le_iff.mpr ⟨τ, Subst.id_comp τ⟩⟩, ?_, ?_⟩
    · rw [Subst.supportVars_id]; exact Finset.empty_subset _
    · rw [Subst.subst_id]; exact hlin t₀ List.mem_cons_self
  | cons t₁ rest ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hd0, hdtail⟩
    rcases hunif with ⟨θ, hθ⟩
    have hθtail : ∀ t ∈ t₁ :: rest, t.subst θ = t₁.subst θ := by
      intro t ht
      have h1 := hθ t (List.mem_cons_of_mem _ ht)
      have h2 := hθ t₁ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact h1.trans h2.symm
    rcases ih t₁ (fun t ht ↦ hlin t (List.mem_cons_of_mem _ ht)) hdtail ⟨θ, hθtail⟩ with
      ⟨μr, hidr, hmgur, hsuppr, hlinr⟩
    let w : L.Term V := t₁.subst μr
    let U : Finset V := (t₁ :: rest).foldr (fun t acc ↦ t.varFinset ∪ acc) ∅
    have hw_vars : w.varFinset ⊆ U := by
      intro z hz
      rw [varFinset_subst, Finset.mem_biUnion] at hz
      rcases hz with ⟨x, hx, hzx⟩
      by_cases hxd : x ∈ μr.dom
      · exact hsuppr (μr.ranVars_subset_supportVars ((μr.mem_ranVars_iff z).mpr ⟨x, hxd, hzx⟩))
      · rw [Subst.mem_dom_iff, not_not] at hxd
        rw [hxd] at hzx
        simp only [Term.varFinset, Finset.mem_singleton] at hzx
        subst hzx
        exact Finset.mem_union_left _ hx
    have ht0U : Disjoint t₀.varFinset U := by
      have hfold : ∀ (l : List (L.Term V)), (∀ t ∈ l, Disjoint t₀.varFinset t.varFinset) →
          Disjoint t₀.varFinset (l.foldr (fun t acc ↦ t.varFinset ∪ acc) ∅) := by
        intro l hl
        induction l with
        | nil => exact Finset.disjoint_empty_right _
        | cons a tl iht =>
          exact Finset.disjoint_union_right.mpr
            ⟨hl a List.mem_cons_self, iht (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))⟩
      exact hfold (t₁ :: rest) hd0
    have hθr : μr.comp θ = θ := isMGU_idempotent_comp_unifier hidr hmgur
      (unifies_iff.mpr fun q hq ↦ by
        rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
        exact (hθtail t (List.mem_cons_of_mem _ ht)).symm)
    have hwθ : t₀.subst θ = w.subst θ := by
      rw [← Subst.subst_comp, hθr]
      exact (hθ t₁ (List.mem_cons_of_mem _ List.mem_cons_self)).symm
    rcases exists_linear_mgu_two t₀ w (hlin t₀ List.mem_cons_self) hlinr
      (ht0U.mono_right hw_vars) ⟨θ, hwθ⟩ with ⟨μ₁, hid₁, hmgu₁, hsupp₁, hlin₁⟩
    let μ : Subst L V := μr.comp μ₁
    have ht0μr : t₀.subst μr = t₀ :=
      Subst.subst_eq_self_of_disjoint_dom (ht0U.mono_right (μr.dom_subset_supportVars.trans hsuppr))
    have hμ₁_disj_domr : Disjoint μ₁.ranVars μr.dom := by
      rw [Finset.disjoint_left]
      intro z hzr hzd
      have hz1 : z ∈ t₀.varFinset ∪ w.varFinset := hsupp₁ (μ₁.ranVars_subset_supportVars hzr)
      rcases Finset.mem_union.mp hz1 with hzt0 | hzw
      · exact Finset.disjoint_left.mp ht0U hzt0 (hsuppr (μr.dom_subset_supportVars hzd))
      · rw [varFinset_subst, Finset.mem_biUnion] at hzw
        rcases hzw with ⟨x, _, hzx⟩
        by_cases hxd : x ∈ μr.dom
        · exact Finset.disjoint_left.mp ((Subst.isIdempotent_iff_disjoint μr).mp hidr)
            hzd ((μr.mem_ranVars_iff z).mpr ⟨x, hxd, hzx⟩)
        · have hnd : x ∉ μr.dom := hxd
          rw [Subst.mem_dom_iff, not_not] at hxd
          rw [hxd] at hzx
          simp only [Term.varFinset, Finset.mem_singleton] at hzx
          exact hnd (hzx ▸ hzd)
    have hid : μ.IsIdempotent := isIdempotent_comp_of_disjoint hidr hid₁ hμ₁_disj_domr
    have hunif_μ : Unifies ((t₁ :: rest).map fun t ↦ (t₀, t)) μ := by
      rw [unifies_iff]
      intro q hq
      rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
      rw [Subst.subst_comp, Subst.subst_comp, ht0μr]
      rcases List.mem_cons.mp ht with rfl | hrest
      · exact (isPairMGU_iff.mp hmgu₁).1
      · have hwt : t.subst μr = w :=
          (unifies_iff.mp (isMGU_iff.mp hmgur).1 (t₁, t) (List.mem_map.mpr ⟨t, hrest, rfl⟩)).symm
        rw [hwt]
        exact (isPairMGU_iff.mp hmgu₁).1
    have hmgu : IsMGU ((t₁ :: rest).map fun t ↦ (t₀, t)) μ := by
      refine isMGU_iff.mpr ⟨hunif_μ, fun τ hτ ↦ Subst.le_iff.mpr ⟨τ, ?_⟩⟩
      have hτr : Unifies (rest.map fun t ↦ (t₁, t)) τ := by
        rw [unifies_iff]
        intro q hq
        rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
        have h1 := unifies_iff.mp hτ (t₀, t₁) (List.mem_map.mpr ⟨t₁, List.mem_cons_self, rfl⟩)
        have h2 := unifies_iff.mp hτ (t₀, t)
          (List.mem_map.mpr ⟨t, List.mem_cons_of_mem _ ht, rfl⟩)
        exact h1.symm.trans h2
      have hcomp_r : μr.comp τ = τ := isMGU_idempotent_comp_unifier hidr hmgur hτr
      have hτ1 : Unifies [(t₀, w)] τ := unifies_iff.mpr fun q hq ↦ by
        rcases List.mem_singleton.mp hq with rfl
        rw [← Subst.subst_comp, hcomp_r]
        exact unifies_iff.mp hτ (t₀, t₁) (List.mem_map.mpr ⟨t₁, List.mem_cons_self, rfl⟩)
      have hcomp_1 : μ₁.comp τ = τ :=
        isMGU_idempotent_comp_unifier hid₁ (isPairMGU_iff_isMGU.mp hmgu₁) hτ1
      rw [Subst.comp_assoc, hcomp_1, hcomp_r]
    have hsupp : μ.supportVars ⊆ (t₀ :: t₁ :: rest).foldr (fun t acc ↦ t.varFinset ∪ acc) ∅ := by
      change μ.supportVars ⊆ t₀.varFinset ∪ U
      refine (Subst.supportVars_comp_subset μr μ₁).trans (Finset.union_subset
        (hsuppr.trans Finset.subset_union_right)
        (hsupp₁.trans (Finset.union_subset Finset.subset_union_left
          (hw_vars.trans Finset.subset_union_right))))
    have hlin_out : IsLinear (t₀.subst μ) := by
      rw [Subst.subst_comp, ht0μr]
      exact hlin₁
    exact ⟨μ, hid, hmgu, hsupp, hlin_out⟩

/-- Simultaneous decomposition of `(s, l)` into variable bindings `(v, u)` for `v ∈ V(s)` and
variable bindings `(x, t)` for `x ∈ V(l)` whenever `s` and `l` are unifiable. -/
private theorem align_linear [DecidableEq V] (s l : L.Term V)
    (hs : IsLinear s) (hdisj : Disjoint s.varFinset l.varFinset)
    (hunif : ∃ θ : Subst L V, s.subst θ = l.subst θ) :
    ∃ (vEqs : List (V × L.Term V)) (xEqs : List (V × L.Term V)),
      (∀ θ : Subst L V, s.subst θ = l.subst θ ↔
        (∀ p ∈ vEqs, θ p.1 = p.2.subst θ) ∧ ∀ p ∈ xEqs, θ p.1 = p.2.subst θ) ∧
      (vEqs.map Prod.fst).Nodup ∧
      (∀ p ∈ vEqs, p.1 ∈ s.varFinset ∧ p.2.varFinset ⊆ l.varFinset) ∧
      (∀ p ∈ xEqs, p.1 ∈ l.varFinset ∧ IsLinear p.2 ∧ p.2.varFinset ⊆ s.varFinset) ∧
      (xEqs.Pairwise fun a b ↦ Disjoint a.2.varFinset b.2.varFinset) ∧
      (∀ p ∈ vEqs, ∀ q ∈ xEqs, p.1 ∉ q.2.varFinset) := by
  induction s generalizing l with
  | var v =>
    refine ⟨[(v, l)], [], ?_, List.nodup_singleton v, ?_, (fun _ h ↦ nomatch h),
      List.Pairwise.nil, (fun _ _ _ h ↦ nomatch h)⟩
    · intro θ
      simp only [Term.subst, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies,
        implies_true, and_true]
    · intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨by simp only [Term.varFinset, Finset.mem_singleton], Finset.Subset.refl _⟩
  | @func n f ts ih =>
    cases l with
    | var x =>
      refine ⟨[], [(x, .func f ts)], ?_, List.nodup_nil, (fun _ h ↦ nomatch h), ?_,
        List.pairwise_singleton _ _, (fun _ h _ _ ↦ nomatch h)⟩
      · intro θ
        simp only [Term.subst, List.not_mem_nil, false_implies, implies_true, true_and,
          List.mem_singleton, forall_eq, eq_comm]
      · intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact ⟨by simp only [Term.varFinset, Finset.mem_singleton], hs, Finset.Subset.refl _⟩
    | @func m g us =>
      rcases hunif with ⟨θ, hθ⟩
      simp only [Term.subst] at hθ
      injection hθ with hnm hfg hts
      subst hnm
      have hfg' : f = g := eq_of_heq hfg
      subst hfg'
      have hts' : ∀ i : Fin n, (ts i).subst θ = (us i).subst θ := congrFun (eq_of_heq hts)
      rcases (isLinear_func_iff f ts).mp hs with ⟨hsl, hsd⟩
      have hsub_s : ∀ i, (ts i).varFinset ⊆ (Term.func f ts).varFinset := fun i z hz ↦ by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hz⟩
      have hsub_l : ∀ i, (us i).varFinset ⊆ (Term.func f us).varFinset := fun i z hz ↦ by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hz⟩
      have hch : ∀ i : Fin n, ∃ (vEqs xEqs : List (V × L.Term V)),
          (∀ η : Subst L V, (ts i).subst η = (us i).subst η ↔
            (∀ p ∈ vEqs, η p.1 = p.2.subst η) ∧ ∀ p ∈ xEqs, η p.1 = p.2.subst η) ∧
          (vEqs.map Prod.fst).Nodup ∧
          (∀ p ∈ vEqs, p.1 ∈ (ts i).varFinset ∧ p.2.varFinset ⊆ (us i).varFinset) ∧
          (∀ p ∈ xEqs, p.1 ∈ (us i).varFinset ∧ IsLinear p.2 ∧ p.2.varFinset ⊆ (ts i).varFinset) ∧
          (xEqs.Pairwise fun a b ↦ Disjoint a.2.varFinset b.2.varFinset) ∧
          (∀ p ∈ vEqs, ∀ q ∈ xEqs, p.1 ∉ q.2.varFinset) := fun i ↦
        ih i (us i) (hsl i) (hdisj.mono (hsub_s i) (hsub_l i)) ⟨θ, hts' i⟩
      classical
      let vE : Fin n → List (V × L.Term V) := fun i ↦ (hch i).choose
      let xE : Fin n → List (V × L.Term V) := fun i ↦ (hch i).choose_spec.choose
      have hspec : ∀ i,
          (∀ η : Subst L V, (ts i).subst η = (us i).subst η ↔
            (∀ p ∈ vE i, η p.1 = p.2.subst η) ∧ ∀ p ∈ xE i, η p.1 = p.2.subst η) ∧
          ((vE i).map Prod.fst).Nodup ∧
          (∀ p ∈ vE i, p.1 ∈ (ts i).varFinset ∧ p.2.varFinset ⊆ (us i).varFinset) ∧
          (∀ p ∈ xE i, p.1 ∈ (us i).varFinset ∧ IsLinear p.2 ∧ p.2.varFinset ⊆ (ts i).varFinset) ∧
          ((xE i).Pairwise fun a b ↦ Disjoint a.2.varFinset b.2.varFinset) ∧
          (∀ p ∈ vE i, ∀ q ∈ xE i, p.1 ∉ q.2.varFinset) :=
        fun i ↦ (hch i).choose_spec.choose_spec
      let idxs : List (Fin n) := List.finRange n
      let vAll : List (V × L.Term V) := idxs.flatMap vE
      let xAll : List (V × L.Term V) := idxs.flatMap xE
      refine ⟨vAll, xAll, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro η
        constructor
        · intro hη
          simp only [Term.subst] at hη
          injection hη with _ _ htu
          have htu' : ∀ i, (ts i).subst η = (us i).subst η := congrFun htu
          constructor
          · intro p hp
            rcases List.mem_flatMap.mp hp with ⟨i, _, hpi⟩
            exact ((hspec i).1 η).mp (htu' i) |>.1 p hpi
          · intro p hp
            rcases List.mem_flatMap.mp hp with ⟨i, _, hpi⟩
            exact ((hspec i).1 η).mp (htu' i) |>.2 p hpi
        · rintro ⟨hv, hx⟩
          simp only [Term.subst]
          congr 1; funext i
          refine ((hspec i).1 η).mpr ⟨fun p hp ↦ hv p ?_, fun p hp ↦ hx p ?_⟩
          · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩
          · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩
      · rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun i _ ↦ (hspec i).2.1, ?_⟩
        refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
        intro i j _ _ hij v hvi hvj
        rcases List.mem_map.mp hvi with ⟨p, hpi, rfl⟩
        rcases List.mem_map.mp hvj with ⟨q, hqj, hEq⟩
        have h1 := ((hspec i).2.2.1 p hpi).1
        have h2 := ((hspec j).2.2.1 q hqj).1
        exact Finset.disjoint_left.mp (hsd i j hij) h1 (hEq ▸ h2)
      · intro p hp
        rcases List.mem_flatMap.mp hp with ⟨i, _, hpi⟩
        rcases (hspec i).2.2.1 p hpi with ⟨h1, h2⟩
        exact ⟨hsub_s i h1, h2.trans (hsub_l i)⟩
      · intro p hp
        rcases List.mem_flatMap.mp hp with ⟨i, _, hpi⟩
        rcases (hspec i).2.2.2.1 p hpi with ⟨h1, h2, h3⟩
        exact ⟨hsub_l i h1, h2, h3.trans (hsub_s i)⟩
      · rw [List.pairwise_flatMap]
        refine ⟨fun i _ ↦ (hspec i).2.2.2.2.1, ?_⟩
        refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
        intro i j _ _ hij p hp q hq
        exact (hsd i j hij).mono ((hspec i).2.2.2.1 p hp).2.2 ((hspec j).2.2.2.1 q hq).2.2
      · intro p hp q hq
        rcases List.mem_flatMap.mp hp with ⟨i, _, hpi⟩
        rcases List.mem_flatMap.mp hq with ⟨j, _, hqj⟩
        by_cases hij : i = j
        · subst hij
          exact (hspec i).2.2.2.2.2 p hpi q hqj
        · intro hmem
          exact Finset.disjoint_left.mp (hsd i j hij)
            ((hspec i).2.2.1 p hpi).1 (((hspec j).2.2.2.1 q hqj).2.2 hmem)

/-- **Linear-Term Unification Lemma** (key step in Theorem `lem:weak:completeness`,
`main.tex:979-981`): unifying a linear term `s` with a variable-disjoint term `l` yields an
idempotent MGU `φ` with `φ.supportVars ⊆ s.varFinset ∪ l.varFinset` such that every `φ x`
for `x ∈ l.varFinset` is linear and distinct variables of `l` map to variable-disjoint terms. -/
theorem exists_linear_mgu [DecidableEq V] (s l : L.Term V)
    (hs : IsLinear s) (hdisj : Disjoint s.varFinset l.varFinset)
    (hunif : ∃ θ : Subst L V, s.subst θ = l.subst θ) :
    ∃ φ : Subst L V, φ.IsIdempotent ∧ IsPairMGU s l φ ∧
      φ.supportVars ⊆ s.varFinset ∪ l.varFinset ∧
      (∀ x ∈ l.varFinset, IsLinear (φ x)) ∧
      (∀ x ∈ l.varFinset, ∀ y ∈ l.varFinset, x ≠ y →
        Disjoint (φ x).varFinset (φ y).varFinset) := by
  classical
  rcases align_linear s l hs hdisj hunif with
    ⟨vEqs, xEqs, halign, hvNodup, hvMem, hxMem, hxPairwise, hvxDisj⟩
  rcases hunif with ⟨θ₀, hθ₀⟩
  have hθ₀_split := (halign θ₀).mp hθ₀
  let xTerms : V → List (L.Term V) := fun x ↦ (xEqs.filter fun p ↦ p.1 = x).map Prod.snd
  let xVars : V → Finset V := fun x ↦ (xTerms x).foldr (fun t acc ↦ t.varFinset ∪ acc) ∅
  have hxVars_mem : ∀ x z, z ∈ xVars x ↔ ∃ p ∈ xEqs, p.1 = x ∧ z ∈ p.2.varFinset := by
    intro x z
    have hfold : ∀ (l : List (L.Term V)),
        z ∈ l.foldr (fun t acc ↦ t.varFinset ∪ acc) ∅ ↔ ∃ t ∈ l, z ∈ t.varFinset := by
      intro l
      induction l with
      | nil => simp only [List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and,
          exists_false]
      | cons a tl ih =>
        simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
        constructor
        · rintro (ha | ⟨t, ht, hzt⟩)
          · exact ⟨a, Or.inl rfl, ha⟩
          · exact ⟨t, Or.inr ht, hzt⟩
        · rintro ⟨t, rfl | ht, hzt⟩
          · exact Or.inl hzt
          · exact Or.inr ⟨t, ht, hzt⟩
    rw [hfold]
    simp only [xTerms, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨p, ⟨hp, hpx⟩, rfl⟩, hzp⟩; exact ⟨p, hp, hpx, hzp⟩
    · rintro ⟨p, hp, hpx, hzp⟩; exact ⟨p.2, ⟨p, ⟨hp, hpx⟩, rfl⟩, hzp⟩
  have hxVars_sub_s : ∀ x, xVars x ⊆ s.varFinset := by
    intro x z hz
    rcases (hxVars_mem x z).mp hz with ⟨p, hp, _, hzp⟩
    exact (hxMem p hp).2.2 hzp
  have hxVars_disj : ∀ x y : V, x ≠ y → Disjoint (xVars x) (xVars y) := by
    intro x y hxy
    rw [Finset.disjoint_left]
    intro z hzx hzy
    rcases (hxVars_mem x z).mp hzx with ⟨p, hp, rfl, hzp⟩
    rcases (hxVars_mem y z).mp hzy with ⟨q, hq, rfl, hzq⟩
    have hne : p ≠ q := fun h ↦ hxy (congrArg Prod.fst h)
    have hpw := List.pairwise_iff_getElem.mp hxPairwise
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Finset.disjoint_left.mp (hpw i j hi hj hlt) hzp hzq
    · exact Finset.disjoint_right.mp (hpw j i hj hi hgt) hzp hzq
  have hxMGU : ∀ x : l.varFinset, ∃ (μx : Subst L V) (ux : L.Term V),
      μx.IsIdempotent ∧
      μx.supportVars ⊆ xVars x.val ∧
      IsLinear ux ∧
      ux.varFinset ⊆ insert x.val (xVars x.val) ∧
      (xTerms x.val = [] → μx = Subst.id ∧ ux = .var x.val) ∧
      (∀ t ∈ xTerms x.val, t.subst μx = ux ∧ ux.varFinset ⊆ xVars x.val) ∧
      (∀ η : Subst L V, (∀ t ∈ xTerms x.val, η x.val = t.subst η) →
        μx.comp η = η ∧ ux.subst η = η x.val) := by
    intro ⟨x, hx⟩
    cases hxt : xTerms x with
    | nil =>
      refine ⟨Subst.id, .var x, Subst.isIdempotent_id,
        by rw [Subst.supportVars_id]; exact Finset.empty_subset _,
        isLinear_var x, by simp only [Term.varFinset, Finset.singleton_subset_iff,
          Finset.mem_insert_self],
        fun _ ↦ ⟨rfl, rfl⟩, (fun _ h ↦ nomatch h), fun η _ ↦ ⟨Subst.id_comp η, rfl⟩⟩
    | cons t₀ rest =>
      have hlin_xt : ∀ t ∈ t₀ :: rest, IsLinear t := by
        intro t ht
        have ht' : t ∈ xTerms x := hxt ▸ ht
        simp only [xTerms, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht'
        rcases ht' with ⟨p, ⟨hp, _⟩, rfl⟩
        exact (hxMem p hp).2.1
      have hpw_xt : (t₀ :: rest).Pairwise fun a b ↦ Disjoint a.varFinset b.varFinset := by
        rw [← hxt]
        rw [List.pairwise_map]
        exact hxPairwise.filter _
      have hunif_xt : ∃ θ : Subst L V, ∀ t ∈ t₀ :: rest, t.subst θ = t₀.subst θ := by
        refine ⟨θ₀, fun t ht ↦ ?_⟩
        have hget : ∀ u ∈ t₀ :: rest, θ₀ x = u.subst θ₀ := by
          intro u hu
          have hu' : u ∈ xTerms x := hxt ▸ hu
          simp only [xTerms, List.mem_map, List.mem_filter, decide_eq_true_eq] at hu'
          rcases hu' with ⟨p, ⟨hp, hpx⟩, rfl⟩
          exact hpx ▸ hθ₀_split.2 p hp
        exact (hget t ht).symm.trans (hget t₀ List.mem_cons_self)
      rcases exists_linear_mgu_list t₀ rest hlin_xt hpw_xt hunif_xt with
        ⟨μx, hidx, hmgux, hsuppx, hlinx⟩
      have hfold_eq : (t₀ :: rest).foldr (fun t acc ↦ t.varFinset ∪ acc) ∅ = xVars x := by
        simp only [xVars, hxt]
      rw [hfold_eq] at hsuppx
      let ux : L.Term V := t₀.subst μx
      have hux_sub : ux.varFinset ⊆ xVars x := by
        intro z hz
        rw [varFinset_subst, Finset.mem_biUnion] at hz
        rcases hz with ⟨w, hw, hzw⟩
        by_cases hwd : w ∈ μx.dom
        · exact hsuppx (μx.ranVars_subset_supportVars ((μx.mem_ranVars_iff z).mpr ⟨w, hwd, hzw⟩))
        · rw [Subst.mem_dom_iff, not_not] at hwd
          rw [hwd] at hzw
          simp only [Term.varFinset, Finset.mem_singleton] at hzw
          subst hzw
          have ht0_mem : t₀ ∈ xTerms x := hxt ▸ List.mem_cons_self
          simp only [xTerms, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht0_mem
          rcases ht0_mem with ⟨p, ⟨hp, hpx⟩, rfl⟩
          exact (hxVars_mem x z).mpr ⟨p, hp, hpx, hw⟩
      refine ⟨μx, ux, hidx, hsuppx, hlinx, hux_sub.trans (Finset.subset_insert x _),
        (fun h ↦ nomatch h), ?_, ?_⟩
      · intro t ht
        refine ⟨?_, hux_sub⟩
        rcases List.mem_cons.mp ht with rfl | hrest
        · rfl
        · exact (unifies_iff.mp (isMGU_iff.mp hmgux).1 (t₀, t)
            (List.mem_map.mpr ⟨t, hrest, rfl⟩)).symm
      · intro η hη
        have hη_unif : Unifies (rest.map fun t ↦ (t₀, t)) η := by
          rw [unifies_iff]
          intro q hq
          rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
          exact (hη t₀ List.mem_cons_self).symm.trans (hη t (List.mem_cons_of_mem _ ht))
        have hcomp := isMGU_idempotent_comp_unifier hidx hmgux hη_unif
        refine ⟨hcomp, ?_⟩
        rw [← Subst.subst_comp, hcomp]
        exact (hη t₀ List.mem_cons_self).symm
  let μx : l.varFinset → Subst L V := fun x ↦ (hxMGU x).choose
  let ux : l.varFinset → L.Term V := fun x ↦ (hxMGU x).choose_spec.choose
  have hspecx : ∀ x : l.varFinset,
      (μx x).IsIdempotent ∧
      (μx x).supportVars ⊆ xVars x.val ∧
      IsLinear (ux x) ∧
      (ux x).varFinset ⊆ insert x.val (xVars x.val) ∧
      (xTerms x.val = [] → μx x = Subst.id ∧ ux x = .var x.val) ∧
      (∀ t ∈ xTerms x.val, t.subst (μx x) = ux x ∧ (ux x).varFinset ⊆ xVars x.val) ∧
      (∀ η : Subst L V, (∀ t ∈ xTerms x.val, η x.val = t.subst η) →
        (μx x).comp η = η ∧ (ux x).subst η = η x.val) :=
    fun x ↦ (hxMGU x).choose_spec.choose_spec
  let Sx : l.varFinset → Finset V := fun x ↦ insert x.val (xVars x.val)
  have hSx_disj : ∀ x y : l.varFinset, x ≠ y → Disjoint (Sx x) (Sx y) := by
    intro x y hxy
    have hval : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
    rw [Finset.disjoint_insert_left, Finset.mem_insert, not_or, Finset.disjoint_insert_right]
    exact ⟨⟨hval, fun h ↦ Finset.disjoint_left.mp hdisj (hxVars_sub_s y.val h) x.prop⟩,
      fun h ↦ Finset.disjoint_left.mp hdisj (hxVars_sub_s x.val h) y.prop,
      hxVars_disj x.val y.val hval⟩
  let φx : l.varFinset → Subst L V := fun x ↦ (μx x).update x.val (ux x)
  have hφx_supp : ∀ x : l.varFinset, (φx x).supportVars ⊆ Sx x := by
    intro x z hz
    rcases ((φx x).mem_supportVars_iff z).mp hz with hd | hr
    · rw [Subst.mem_dom_iff] at hd
      by_cases hzx : z = x.val
      · exact hzx ▸ Finset.mem_insert_self x.val _
      · rw [Subst.update_apply_ne _ _ hzx] at hd
        exact Finset.mem_insert_of_mem ((hspecx x).2.1 ((μx x).dom_subset_supportVars
          ((Subst.mem_dom_iff _ _).mpr hd)))
    · rcases ((φx x).mem_ranVars_iff z).mp hr with ⟨w, hwd, hzw⟩
      rw [Subst.mem_dom_iff] at hwd
      by_cases hwx : w = x.val
      · subst hwx
        rw [Subst.update_apply_self] at hzw
        exact (hspecx x).2.2.2.1 hzw
      · rw [Subst.update_apply_ne _ _ hwx] at hzw hwd
        exact Finset.mem_insert_of_mem ((hspecx x).2.1 ((μx x).ranVars_subset_supportVars
          (((μx x).mem_ranVars_iff z).mpr ⟨w, (Subst.mem_dom_iff _ _).mpr hwd, hzw⟩)))
  have hφx_id : ∀ x : l.varFinset, (φx x).IsIdempotent := by
    intro x
    have hxnotμ : x.val ∉ (μx x).supportVars := fun h ↦
      Finset.disjoint_left.mp hdisj (hxVars_sub_s x.val ((hspecx x).2.1 h)) x.prop
    rw [Subst.isIdempotent_iff]
    ext z
    change ((φx x).comp (φx x)) z = (φx x) z
    rw [Subst.comp_apply]
    have hsubst_eq : ∀ t : L.Term V, x.val ∉ t.varFinset → t.subst (φx x) = t.subst (μx x) := by
      intro t ht
      apply subst_congr
      intro w hw
      exact Subst.update_apply_ne _ _ (fun h ↦ ht (h ▸ hw))
    by_cases hzx : z = x.val
    · subst hzx
      simp only [φx, Subst.update_apply_self]
      cases hxt : xTerms x.val with
      | nil =>
        rcases (hspecx x).2.2.2.2.1 hxt with ⟨_, hux⟩
        rw [hux, Term.subst, Subst.update_apply_self]
      | cons t₀ rest =>
        have ht0 := (hspecx x).2.2.2.2.2.1 t₀ (hxt ▸ List.mem_cons_self)
        have hxnot_ux : x.val ∉ (ux x).varFinset := fun h ↦
          Finset.disjoint_left.mp hdisj (hxVars_sub_s x.val (ht0.2 h)) x.prop
        rw [hsubst_eq _ hxnot_ux, ← ht0.1, ← Subst.subst_comp,
          Subst.isIdempotent_iff.mp (hspecx x).1]
    · simp only [φx, Subst.update_apply_ne _ _ hzx]
      have hxnot_μz : x.val ∉ (μx x z).varFinset := by
        intro hmem
        by_cases hzd : z ∈ (μx x).dom
        · exact hxnotμ ((μx x).ranVars_subset_supportVars
            (((μx x).mem_ranVars_iff x.val).mpr ⟨z, hzd, hmem⟩))
        · rw [Subst.mem_dom_iff, not_not] at hzd
          rw [hzd] at hmem
          simp only [Term.varFinset, Finset.mem_singleton] at hmem
          exact hzx hmem.symm
      rw [hsubst_eq _ hxnot_μz, ← Subst.comp_apply]
      exact congrArg (fun g : Subst L V ↦ g z) (Subst.isIdempotent_iff.mp (hspecx x).1)
  let φ₁ : Subst L V := disjointUnionSubst Sx φx
  have hφ₁_on : ∀ x : l.varFinset, ∀ t : L.Term V, t.varFinset ⊆ Sx x →
      t.subst φ₁ = t.subst (φx x) := by
    intro x t ht
    apply subst_congr
    intro w hw
    exact disjointUnionSubst_apply_mem hSx_disj φx (ht hw)
  have hφ₁_id : φ₁.IsIdempotent := by
    rw [Subst.isIdempotent_iff]
    ext z
    change (φ₁.comp φ₁) z = φ₁ z
    rw [Subst.comp_apply]
    by_cases hex : ∃ x : l.varFinset, z ∈ Sx x
    · rcases hex with ⟨x, hx⟩
      rw [disjointUnionSubst_apply_mem hSx_disj φx hx]
      by_cases hzd : z ∈ (φx x).dom
      · have hsub : (φx x z).varFinset ⊆ Sx x := fun w hw ↦
          hφx_supp x ((φx x).ranVars_subset_supportVars
            (((φx x).mem_ranVars_iff w).mpr ⟨z, hzd, hw⟩))
        rw [hφ₁_on x _ hsub, ← Subst.comp_apply]
        exact congrArg (fun g : Subst L V ↦ g z) (Subst.isIdempotent_iff.mp (hφx_id x))
      · rw [Subst.mem_dom_iff, not_not] at hzd
        rw [hzd, Term.subst, disjointUnionSubst_apply_mem hSx_disj φx hx, hzd]
    · rw [disjointUnionSubst_apply_notMem φx (fun x hx ↦ hex ⟨x, hx⟩), Term.subst,
        disjointUnionSubst_apply_notMem φx (fun x hx ↦ hex ⟨x, hx⟩)]
  have hφ₁_supp : φ₁.supportVars ⊆
      l.varFinset ∪ Finset.univ.biUnion (fun x : l.varFinset ↦ xVars x.val) := by
    have hSx_sub : ∀ x : l.varFinset, Sx x ⊆ l.varFinset ∪
        Finset.univ.biUnion (fun y : l.varFinset ↦ xVars y.val) := by
      intro x w hw
      rcases Finset.mem_insert.mp hw with rfl | hwx
      · exact Finset.mem_union_left _ x.prop
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hwx⟩)
    intro z hz
    rcases (φ₁.mem_supportVars_iff z).mp hz with hd | hr
    · rw [Subst.mem_dom_iff] at hd
      by_cases hex : ∃ x : l.varFinset, z ∈ Sx x
      · rcases hex with ⟨x, hx⟩; exact hSx_sub x hx
      · exact absurd (disjointUnionSubst_apply_notMem φx (fun x hx ↦ hex ⟨x, hx⟩)) hd
    · rcases (φ₁.mem_ranVars_iff z).mp hr with ⟨w, hwd, hzw⟩
      rw [Subst.mem_dom_iff] at hwd
      by_cases hex : ∃ x : l.varFinset, w ∈ Sx x
      · rcases hex with ⟨x, hx⟩
        rw [disjointUnionSubst_apply_mem hSx_disj φx hx] at hzw hwd
        exact hSx_sub x (hφx_supp x ((φx x).ranVars_subset_supportVars
          (((φx x).mem_ranVars_iff z).mpr ⟨w, (Subst.mem_dom_iff _ _).mpr hwd, hzw⟩)))
      · exact absurd (disjointUnionSubst_apply_notMem φx (fun x hx ↦ hex ⟨x, hx⟩)) hwd
  have hφ₁_disj_v : ∀ p ∈ vEqs, p.1 ∉ φ₁.supportVars := by
    intro p hp hmem
    rcases Finset.mem_union.mp (hφ₁_supp hmem) with hl | hxv
    · exact Finset.disjoint_left.mp hdisj (hvMem p hp).1 hl
    · rcases Finset.mem_biUnion.mp hxv with ⟨x, _, hpx⟩
      rcases (hxVars_mem x.val p.1).mp hpx with ⟨q, hq, _, hpq⟩
      exact hvxDisj p hp q hq hpq
  let φ : Subst L V :=
    { toFun := fun z ↦
        if h : ∃ p ∈ vEqs, p.1 = z then (h.choose.2).subst φ₁ else φ₁ z
      finite_dom := by
        refine ((vEqs.map Prod.fst).toFinset.finite_toSet.union φ₁.finite_dom).subset ?_
        intro z hz
        simp only [Set.mem_ofPred_eq, ne_eq] at hz
        by_cases h : ∃ p ∈ vEqs, p.1 = z
        · left
          rcases h with ⟨p, hp, rfl⟩
          exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
        · right
          simp only [h, ↓reduceDIte] at hz
          exact hz }
  have hφ_apply_v : ∀ p ∈ vEqs, φ p.1 = p.2.subst φ₁ := by
    intro p hp
    have hex : ∃ q ∈ vEqs, q.1 = p.1 := ⟨p, hp, rfl⟩
    change (if h : ∃ q ∈ vEqs, q.1 = p.1 then (h.choose.2).subst φ₁ else φ₁ p.1) = p.2.subst φ₁
    simp only [hex, ↓reduceDIte]
    have hq_mem : hex.choose ∈ vEqs := hex.choose_spec.1
    have hq_fst : hex.choose.1 = p.1 := hex.choose_spec.2
    have hEq : hex.choose = p := by
      rcases List.mem_iff_getElem.mp hq_mem with ⟨i, hi, hiEq⟩
      rcases List.mem_iff_getElem.mp hp with ⟨j, hj, hjEq⟩
      have hij : i = j := by
        have hnodup := List.nodup_iff_injective_getElem.mp hvNodup
        have hlen_i : i < (vEqs.map Prod.fst).length := by rw [List.length_map]; exact hi
        have hlen_j : j < (vEqs.map Prod.fst).length := by rw [List.length_map]; exact hj
        have hval : (vEqs.map Prod.fst)[i]'hlen_i = (vEqs.map Prod.fst)[j]'hlen_j := by
          simp only [List.getElem_map, hiEq, hjEq, hq_fst]
        exact Fin.val_eq_of_eq (hnodup (a₁ := ⟨i, hlen_i⟩) (a₂ := ⟨j, hlen_j⟩) hval)
      subst hij
      rw [← hiEq, ← hjEq]
    rw [hEq]
  have hφ_apply_not_v : ∀ z : V, (∀ p ∈ vEqs, p.1 ≠ z) → φ z = φ₁ z := by
    intro z hz
    have hno : ¬ ∃ p ∈ vEqs, p.1 = z := fun ⟨p, hp, hpe⟩ ↦ hz p hp hpe
    change (if h : ∃ p ∈ vEqs, p.1 = z then (h.choose.2).subst φ₁ else φ₁ z) = φ₁ z
    simp only [hno, ↓reduceDIte]
  have hφ_eq_φ₁_on : ∀ t : L.Term V, (∀ p ∈ vEqs, p.1 ∉ t.varFinset) →
      t.subst φ = t.subst φ₁ := by
    intro t ht
    apply subst_congr
    intro z hz
    exact hφ_apply_not_v z (fun p hp hpe ↦ ht p hp (hpe ▸ hz))
  have hφ_l_eq : ∀ (x : V) (hx : x ∈ l.varFinset), φ x = ux ⟨x, hx⟩ := by
    intro x hx
    rw [hφ_apply_not_v x (fun p hp hpe ↦ Finset.disjoint_left.mp hdisj (hvMem p hp).1 (hpe ▸ hx))]
    have hmemSx : x ∈ Sx ⟨x, hx⟩ := Finset.mem_insert_self x _
    rw [disjointUnionSubst_apply_mem hSx_disj φx hmemSx]
    exact Subst.update_apply_self _ _ _
  have hφ_id : φ.IsIdempotent := by
    rw [Subst.isIdempotent_iff]
    ext z
    change (φ.comp φ) z = φ z
    rw [Subst.comp_apply]
    by_cases hz : ∃ p ∈ vEqs, p.1 = z
    · rcases hz with ⟨p, hp, rfl⟩
      rw [hφ_apply_v p hp]
      have hnov : ∀ q ∈ vEqs, q.1 ∉ (p.2.subst φ₁).varFinset := by
        intro q hq hmem
        rw [varFinset_subst, Finset.mem_biUnion] at hmem
        rcases hmem with ⟨w, hw, hqw⟩
        by_cases hwd : w ∈ φ₁.dom
        · exact hφ₁_disj_v q hq (φ₁.ranVars_subset_supportVars
            ((φ₁.mem_ranVars_iff q.1).mpr ⟨w, hwd, hqw⟩))
        · rw [Subst.mem_dom_iff, not_not] at hwd
          rw [hwd] at hqw
          simp only [Term.varFinset, Finset.mem_singleton] at hqw
          exact Finset.disjoint_left.mp hdisj (hvMem q hq).1 ((hvMem p hp).2 (hqw ▸ hw))
      rw [hφ_eq_φ₁_on _ hnov, ← Subst.subst_comp, Subst.isIdempotent_iff.mp hφ₁_id]
    · have hzn : ∀ p ∈ vEqs, p.1 ≠ z := fun p hp hpe ↦ hz ⟨p, hp, hpe⟩
      rw [hφ_apply_not_v z hzn]
      have hnov : ∀ q ∈ vEqs, q.1 ∉ (φ₁ z).varFinset := by
        intro q hq hmem
        by_cases hzd : z ∈ φ₁.dom
        · exact hφ₁_disj_v q hq (φ₁.ranVars_subset_supportVars
            ((φ₁.mem_ranVars_iff q.1).mpr ⟨z, hzd, hmem⟩))
        · rw [Subst.mem_dom_iff, not_not] at hzd
          rw [hzd] at hmem
          simp only [Term.varFinset, Finset.mem_singleton] at hmem
          exact hzn q hq hmem
      rw [hφ_eq_φ₁_on _ hnov, ← Subst.comp_apply]
      exact congrArg (fun g : Subst L V ↦ g z) (Subst.isIdempotent_iff.mp hφ₁_id)
  have hφ_unif : s.subst φ = l.subst φ := by
    refine (halign φ).mpr ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rw [hφ_apply_v p hp]
      have hnov : ∀ r ∈ vEqs, r.1 ∉ p.2.varFinset := fun r hr hmem ↦
        Finset.disjoint_left.mp hdisj (hvMem r hr).1 ((hvMem p hp).2 hmem)
      rw [hφ_eq_φ₁_on p.2 hnov]
    · have hql : q.1 ∈ l.varFinset := (hxMem q hq).1
      rw [hφ_l_eq q.1 hql]
      have hnov : ∀ r ∈ vEqs, r.1 ∉ q.2.varFinset := fun r hr ↦ hvxDisj r hr q hq
      rw [hφ_eq_φ₁_on q.2 hnov]
      have hqsub : q.2.varFinset ⊆ Sx ⟨q.1, hql⟩ := fun w hw ↦
        Finset.mem_insert_of_mem ((hxVars_mem q.1 w).mpr ⟨q, hq, rfl, hw⟩)
      rw [hφ₁_on ⟨q.1, hql⟩ q.2 hqsub]
      have hqnot : q.1 ∉ q.2.varFinset := fun hmem ↦
        Finset.disjoint_left.mp hdisj ((hxMem q hq).2.2 hmem) hql
      have hsub_eq : q.2.subst (φx ⟨q.1, hql⟩) = q.2.subst (μx ⟨q.1, hql⟩) := by
        apply subst_congr
        intro w hw
        have hne : w ≠ q.1 := fun h ↦ hqnot (h ▸ hw)
        exact Subst.update_apply_ne _ _ hne
      rw [hsub_eq]
      have hmem_xt : q.2 ∈ xTerms q.1 := by
        simp only [xTerms, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨q, ⟨hq, rfl⟩, rfl⟩
      exact ((hspecx ⟨q.1, hql⟩).2.2.2.2.2.1 q.2 hmem_xt).1.symm
  have hφ_mgu : IsPairMGU s l φ := by
    refine isPairMGU_iff.mpr ⟨hφ_unif, fun τ hτ ↦ Subst.le_iff.mpr ⟨τ, ?_⟩⟩
    rcases (halign τ).mp hτ with ⟨hτv, hτx⟩
    have hφ₁τ : φ₁.comp τ = τ := by
      ext z
      change (φ₁.comp τ) z = τ z
      rw [Subst.comp_apply]
      by_cases hex : ∃ x : l.varFinset, z ∈ Sx x
      · rcases hex with ⟨x, hx⟩
        rw [disjointUnionSubst_apply_mem hSx_disj φx hx]
        have hτxt : ∀ t ∈ xTerms x.val, τ x.val = t.subst τ := by
          intro t ht
          simp only [xTerms, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
          rcases ht with ⟨q, ⟨hq, hqx⟩, rfl⟩
          exact hqx ▸ hτx q hq
        rcases (hspecx x).2.2.2.2.2.2 τ hτxt with ⟨hμτ, huxτ⟩
        by_cases hzx : z = x.val
        · subst hzx
          simp only [φx, Subst.update_apply_self, huxτ]
        · simp only [φx, Subst.update_apply_ne _ _ hzx, ← Subst.comp_apply, hμτ]
      · rw [disjointUnionSubst_apply_notMem φx (fun x hx ↦ hex ⟨x, hx⟩), Term.subst]
    ext z
    change (φ.comp τ) z = τ z
    rw [Subst.comp_apply]
    by_cases hz : ∃ p ∈ vEqs, p.1 = z
    · rcases hz with ⟨p, hp, rfl⟩
      rw [hφ_apply_v p hp, ← Subst.subst_comp, hφ₁τ]
      exact (hτv p hp).symm
    · rw [hφ_apply_not_v z (fun p hp hpe ↦ hz ⟨p, hp, hpe⟩), ← Subst.comp_apply, hφ₁τ]
  have hφ_supp : φ.supportVars ⊆ s.varFinset ∪ l.varFinset := by
    have hφ₁_sl : φ₁.supportVars ⊆ s.varFinset ∪ l.varFinset := by
      refine hφ₁_supp.trans (Finset.union_subset Finset.subset_union_right ?_)
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨x, _, hzx⟩
      exact Finset.mem_union_left _ (hxVars_sub_s x.val hzx)
    intro z hz
    rcases (φ.mem_supportVars_iff z).mp hz with hd | hr
    · rw [Subst.mem_dom_iff] at hd
      by_cases hzv : ∃ p ∈ vEqs, p.1 = z
      · rcases hzv with ⟨p, hp, rfl⟩
        exact Finset.mem_union_left _ (hvMem p hp).1
      · rw [hφ_apply_not_v z (fun p hp hpe ↦ hzv ⟨p, hp, hpe⟩)] at hd
        exact hφ₁_sl (φ₁.dom_subset_supportVars ((Subst.mem_dom_iff _ _).mpr hd))
    · rcases (φ.mem_ranVars_iff z).mp hr with ⟨w, hwd, hzw⟩
      rw [Subst.mem_dom_iff] at hwd
      by_cases hwv : ∃ p ∈ vEqs, p.1 = w
      · rcases hwv with ⟨p, hp, rfl⟩
        rw [hφ_apply_v p hp, varFinset_subst, Finset.mem_biUnion] at hzw
        rcases hzw with ⟨a, ha, hza⟩
        by_cases had : a ∈ φ₁.dom
        · exact hφ₁_sl (φ₁.ranVars_subset_supportVars
            ((φ₁.mem_ranVars_iff z).mpr ⟨a, had, hza⟩))
        · rw [Subst.mem_dom_iff, not_not] at had
          rw [had] at hza
          simp only [Term.varFinset, Finset.mem_singleton] at hza
          subst hza
          exact Finset.mem_union_right _ ((hvMem p hp).2 ha)
      · rw [hφ_apply_not_v w (fun p hp hpe ↦ hwv ⟨p, hp, hpe⟩)] at hwd hzw
        exact hφ₁_sl (φ₁.ranVars_subset_supportVars
          ((φ₁.mem_ranVars_iff z).mpr ⟨w, (Subst.mem_dom_iff _ _).mpr hwd, hzw⟩))
  refine ⟨φ, hφ_id, hφ_mgu, hφ_supp, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [hφ_l_eq x hx]; exact (hspecx ⟨x, hx⟩).2.2.1
  · rw [hφ_l_eq x hx, hφ_l_eq y hy]
    have hne : (⟨x, hx⟩ : l.varFinset) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
    exact (hSx_disj ⟨x, hx⟩ ⟨y, hy⟩ hne).mono (hspecx ⟨x, hx⟩).2.2.2.1 (hspecx ⟨y, hy⟩).2.2.2.1

/-- Linearity preservation across a narrowing step on a linear term `t` using a right-linear
rule `l ↦ r` (`main.tex:979-981`): for the canonical linear MGU `φ` of `(t|_p, l)` from
`exists_linear_mgu`, the narrowed term `(replaceAt t p r).subst φ` is linear. -/
theorem mgu_replaceAt_isLinear [DecidableEq V] {t s l r : L.Term V} {p : Position}
    {φ : Subst L V}
    (ht : IsLinear t) (hr : IsLinear r) (hp : subtermAt t p = some s)
    (hrl : r.varFinset ⊆ l.varFinset) (hdisj : Disjoint t.varFinset l.varFinset)
    (hsupp : φ.supportVars ⊆ s.varFinset ∪ l.varFinset)
    (hlin_l : ∀ x ∈ l.varFinset, IsLinear (φ x))
    (hdisj_l : ∀ x ∈ l.varFinset, ∀ y ∈ l.varFinset, x ≠ y →
      Disjoint (φ x).varFinset (φ y).varFinset) :
    IsLinear ((replaceAt t p r).subst φ) := by
  have hrep_lin : IsLinear (replaceAt t p r) :=
    isLinear_replaceAt ht hr hp (hdisj.mono Finset.sdiff_subset hrl)
  have hrep_vars : ∀ x ∈ (replaceAt t p r).varFinset,
      x ∈ r.varFinset ∨ (x ∈ t.varFinset ∧ x ∉ s.varFinset) := by
    intro x hx
    by_cases hxr : x ∈ r.varFinset
    · exact Or.inl hxr
    · right
      rcases (mem_varFinset_iff_exists_subtermAt _ _).mp hx with ⟨q, hq⟩
      have hnot_pre : ¬ p <+: q := by
        rintro ⟨u, rfl⟩
        have hs := subtermAt_append (subtermAt_replaceAt_self (u := r)
          (mem_posFinset_of_subtermAt_eq_some hp)) (q := u)
        rw [hs] at hq
        exact hxr ((mem_varFinset_iff_exists_subtermAt r x).mpr ⟨u, hq⟩)
      have hnot_rev : ¬ q <+: p := by
        rintro ⟨u, rfl⟩
        cases u with
        | nil =>
          simp only [List.append_nil] at hnot_pre
          exact hnot_pre (List.prefix_refl q)
        | cons k u' =>
          have hpos_p : q ++ k :: u' ∈ posFinset t := mem_posFinset_of_subtermAt_eq_some hp
          obtain ⟨w, hw⟩ := subtermAt_eq_some_of_mem_posFinset
            (posFinset_prefix_closed hpos_p ⟨k :: u', rfl⟩)
          cases w with
          | var y =>
            have happ := subtermAt_append hw (q := k :: u')
            rw [subtermAt_var_cons] at happ
            have h1 := (mem_posFinset_iff_isSome t (q ++ k :: u')).mp hpos_p
            rw [happ] at h1
            simp only [Option.isSome_none, Bool.false_eq_true] at h1
          | func f ts =>
            rw [replaceAt_append hw,
              subtermAt_replaceAt_self (mem_posFinset_of_subtermAt_eq_some hw),
              replaceAt_func_cons] at hq
            simp only [Option.some.injEq, reduceCtorEq] at hq
      rw [subtermAt_replaceAt_of_not_prefix hnot_pre hnot_rev] at hq
      exact ⟨(mem_varFinset_iff_exists_subtermAt t x).mpr ⟨q, hq⟩,
             isLinear_not_mem_varFinset_outside ht hp hq hnot_pre⟩
  have hφ_out : ∀ x, x ∈ t.varFinset → x ∉ s.varFinset → φ x = .var x := by
    intro x hxt hxs
    have hnd : x ∉ φ.dom := by
      intro hd
      rcases Finset.mem_union.mp (hsupp (φ.dom_subset_supportVars hd)) with h1 | h2
      · exact hxs h1
      · exact Finset.disjoint_left.mp hdisj hxt h2
    rwa [Subst.mem_dom_iff, not_not] at hnd
  have hφ_in_l : ∀ x ∈ l.varFinset, (φ x).varFinset ⊆ s.varFinset ∪ l.varFinset := by
    intro x hxl z hz
    by_cases hxd : x ∈ φ.dom
    · exact hsupp (φ.ranVars_subset_supportVars ((φ.mem_ranVars_iff z).mpr ⟨x, hxd, hz⟩))
    · rw [Subst.mem_dom_iff, not_not] at hxd
      rw [hxd] at hz
      simp only [Term.varFinset, Finset.mem_singleton] at hz
      exact Finset.mem_union_right _ (hz ▸ hxl)
  apply isLinear_subst_of_linear_disjoint hrep_lin
  · intro x hx
    rcases hrep_vars x hx with hxr | ⟨hxt, hxs⟩
    · exact hlin_l x (hrl hxr)
    · rw [hφ_out x hxt hxs]; exact isLinear_var x
  · intro x hx y hy hxy
    rcases hrep_vars x hx with hxr | ⟨hxt, hxs⟩ <;>
    rcases hrep_vars y hy with hyr | ⟨hyt, hys⟩
    · exact hdisj_l x (hrl hxr) y (hrl hyr) hxy
    · rw [hφ_out y hyt hys, Term.varFinset, Finset.disjoint_singleton_right]
      intro hyin
      rcases Finset.mem_union.mp (hφ_in_l x (hrl hxr) hyin) with h1 | h2
      · exact hys h1
      · exact Finset.disjoint_left.mp hdisj hyt h2
    · rw [hφ_out x hxt hxs, Term.varFinset, Finset.disjoint_singleton_left]
      intro hxin
      rcases Finset.mem_union.mp (hφ_in_l y (hrl hyr) hxin) with h1 | h2
      · exact hxs h1
      · exact Finset.disjoint_left.mp hdisj hxt h2
    · rw [hφ_out x hxt hxs, hφ_out y hyt hys, Term.varFinset, Term.varFinset,
        Finset.disjoint_singleton]
      exact hxy

end LinearUnification

end Papers.arxiv_2507_19630
