module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Baumgartner, Temur Kutsia,
   "Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison",
   arXiv:2509.25023, https://arxiv.org/abs/2509.25023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25023.CompletenessPhases

/-!
# Completeness of `VNAU` (Theorem 3)

This module formalizes **Theorem 3 (Completeness)** (`thm:completeness`) of Baumgartner and
Kutsia (`arXiv:2509.25023`, Section 4): given `A`-based hedges `l, r`, an `A`-based freshness
context `Δ`, a fresh hedge variable `X`, and any `A`-based generalization `G` of `⟨Δ, l⟩` and
`⟨Δ, r⟩`, there exists a `VNAU` derivation from `{X : l ≜ r}; ∅; ∅; id` to a final state
`∅; S; Γ; σ` such that `G ⪯ ⟨Γ, Xσ⟩`.

## Main results

- `vnau_completeness` (Theorem 3): completeness of `VNAU` for all `A`-based generalizations.
-/

public section

namespace Papers.arxiv_2509_25023

section Completeness

variable {Atom Func IVar HVar : Type*}

/-! ### Guided plan construction and Theorem 3 (Completeness) -/

private abbrev LeafKey (IVar HVar : Type*) := (IVar × ℕ) ⊕ (HVar × ℕ × ℕ)

private theorem buildGuidedPlan_all [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar} {σ₁ σ₂ : Subst Atom Func IVar HVar}
    (pIV : IVar → Plan Atom Func)
    (lsIV : IVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
    (hvIV : ∀ x, Plan.Valid A Δ (pIV x) [.term (σ₁.ivarMap x)] [.term (σ₂.ivarMap x)] (lsIV x))
    (psHV : HVar → List (Plan Atom Func))
    (prsHV : HVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
    (lssHV : HVar → List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
    (hprsHV_fst : ∀ W, (prsHV W).flatMap Prod.fst = σ₁.hvarMap W)
    (hprsHV_snd : ∀ W, (prsHV W).flatMap Prod.snd = σ₂.hvarMap W)
    (hlenHV : ∀ W, (prsHV W).length = (psHV W).length)
    (hlssHV : ∀ W, (lssHV W).length = (psHV W).length)
    (hatomHV : ∀ W i (hi : i < (psHV W).length),
      IsAtomicPair ((prsHV W)[i]'(by rw [hlenHV]; exact hi)).1
        ((prsHV W)[i]'(by rw [hlenHV]; exact hi)).2)
    (hvHV : ∀ W i (hi : i < (psHV W).length),
      Plan.Valid A Δ (psHV W)[i]
        ((prsHV W)[i]'(by rw [hlenHV]; exact hi)).1
        ((prsHV W)[i]'(by rw [hlenHV]; exact hi)).2
        ((lssHV W)[i]'(by rw [hlssHV]; exact hi)))
    (baseL baseR : LeafKey IVar HVar → Hedge Atom Func IVar HVar)
    (hbaseIV : ∀ x k (hk : k < (lsIV x).length),
      baseL (Sum.inl (x, k)) = (lsIV x)[k].1 ∧ baseR (Sum.inl (x, k)) = (lsIV x)[k].2)
    (hbaseHV : ∀ W j (hj : j < (psHV W).length) k
      (hk : k < ((lssHV W)[j]'(by rw [hlssHV]; exact hj)).length),
      baseL (Sum.inr (W, j, k)) = ((lssHV W)[j]'(by rw [hlssHV]; exact hj))[k].1 ∧
      baseR (Sum.inr (W, j, k)) = ((lssHV W)[j]'(by rw [hlssHV]; exact hj))[k].2) :
    (∀ (t : Term Atom Func IVar HVar) (u₁ u₂ : Term Atom Func IVar HVar),
      atomsTerm t ⊆ A →
      AlphaEqTerm Δ (σ₁.applyTerm t) u₁ → AlphaEqTerm Δ (σ₂.applyTerm t) u₂ →
      ∃ (p : Plan Atom Func)
        (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
        (tags : List (LeafKey IVar HVar × AtomPerm Atom))
        (htags : tags.length = ls.length),
        Plan.Valid A Δ p [.term u₁] [.term u₂] ls ∧
        (∀ k (hk : k < ls.length),
          AtomPerm.IsBasedOn A (tags[k]'(by rw [htags]; exact hk)).2 ∧
          AlphaEqHedge Δ (permActHedge (tags[k]'(by rw [htags]; exact hk)).2
            (baseL (tags[k]'(by rw [htags]; exact hk)).1)) ls[k].1 ∧
          AlphaEqHedge Δ (permActHedge (tags[k]'(by rw [htags]; exact hk)).2
            (baseR (tags[k]'(by rw [htags]; exact hk)).1)) ls[k].2) ∧
        (∀ x, Var.ivar x ∈ varsTerm t → ∀ k < (lsIV x).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inl (x, k)) ∧
        (∀ W, Var.hvar W ∈ varsTerm t → ∀ j (hj : j < (psHV W).length),
          ∀ k < ((lssHV W)[j]'(by rw [hlssHV]; exact hj)).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inr (W, j, k)) ∧
        (∀ (γ : Subst Atom Func IVar HVar) (repP : LeafKey IVar HVar → AtomPerm Atom)
          (repV : LeafKey IVar HVar → Var IVar HVar),
          (∀ x, Var.ivar x ∈ varsTerm t →
            [HedgeElem.term (γ.ivarMap x)] = Plan.buildHedge (pIV x)
              ((List.finRange (lsIV x).length).map fun k ↦
                ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1))))) →
          (∀ W, Var.hvar W ∈ varsTerm t →
            γ.hvarMap W = Plan.buildHedgeList (psHV W)
              ((List.finRange (psHV W).length).flatMap fun j ↦
                (List.finRange ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length).map fun k ↦
                  ((repP (Sum.inr (W, j.1, k.1)))⁻¹, repV (Sum.inr (W, j.1, k.1))))) →
          Plan.buildHedge p (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
            [.term (γ.applyTerm t)])) ∧
    (∀ (r : HedgeElem Atom HVar (Term Atom Func IVar HVar))
      (s₁ s₂ : Hedge Atom Func IVar HVar),
      atomsElem r ⊆ A →
      AlphaEqHedge Δ (σ₁.applyElem r) s₁ → AlphaEqHedge Δ (σ₂.applyElem r) s₂ →
      ∃ (subs : List (Plan Atom Func))
        (ps : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
        (lss : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
        (tags : List (LeafKey IVar HVar × AtomPerm Atom))
        (hlen_ps : ps.length = subs.length) (hlss : lss.length = subs.length)
        (htags : tags.length = (lss.flatMap id).length),
        ps.flatMap Prod.fst = s₁ ∧ ps.flatMap Prod.snd = s₂ ∧
        (∀ i (hi : i < subs.length),
          IsAtomicPair (ps[i]'(by rw [hlen_ps]; exact hi)).1
            (ps[i]'(by rw [hlen_ps]; exact hi)).2) ∧
        (∀ i (hi : i < subs.length),
          Plan.Valid A Δ subs[i] (ps[i]'(by rw [hlen_ps]; exact hi)).1
            (ps[i]'(by rw [hlen_ps]; exact hi)).2 (lss[i]'(by rw [hlss]; exact hi))) ∧
        (∀ k (hk : k < (lss.flatMap id).length),
          AtomPerm.IsBasedOn A (tags[k]'(by rw [htags]; exact hk)).2 ∧
          AlphaEqHedge Δ (permActHedge (tags[k]'(by rw [htags]; exact hk)).2
            (baseL (tags[k]'(by rw [htags]; exact hk)).1)) (lss.flatMap id)[k].1 ∧
          AlphaEqHedge Δ (permActHedge (tags[k]'(by rw [htags]; exact hk)).2
            (baseR (tags[k]'(by rw [htags]; exact hk)).1)) (lss.flatMap id)[k].2) ∧
        (∀ x, Var.ivar x ∈ varsElem r → ∀ k < (lsIV x).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inl (x, k)) ∧
        (∀ W, Var.hvar W ∈ varsElem r → ∀ j (hj : j < (psHV W).length),
          ∀ k < ((lssHV W)[j]'(by rw [hlssHV]; exact hj)).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inr (W, j, k)) ∧
        (∀ (γ : Subst Atom Func IVar HVar) (repP : LeafKey IVar HVar → AtomPerm Atom)
          (repV : LeafKey IVar HVar → Var IVar HVar),
          (∀ x, Var.ivar x ∈ varsElem r →
            [HedgeElem.term (γ.ivarMap x)] = Plan.buildHedge (pIV x)
              ((List.finRange (lsIV x).length).map fun k ↦
                ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1))))) →
          (∀ W, Var.hvar W ∈ varsElem r →
            γ.hvarMap W = Plan.buildHedgeList (psHV W)
              ((List.finRange (psHV W).length).flatMap fun j ↦
                (List.finRange ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length).map fun k ↦
                  ((repP (Sum.inr (W, j.1, k.1)))⁻¹, repV (Sum.inr (W, j.1, k.1))))) →
          Plan.buildHedgeList subs (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
            γ.applyElem r)) ∧
    (∀ (h : Hedge Atom Func IVar HVar) (s₁ s₂ : Hedge Atom Func IVar HVar),
      atomsHedge h ⊆ A →
      AlphaEqHedge Δ (σ₁.applyHedge h) s₁ → AlphaEqHedge Δ (σ₂.applyHedge h) s₂ →
      ∃ (subs : List (Plan Atom Func))
        (ps : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
        (lss : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
        (tags : List (LeafKey IVar HVar × AtomPerm Atom))
        (hlen_ps : ps.length = subs.length) (hlss : lss.length = subs.length)
        (htags : tags.length = (lss.flatMap id).length),
        ps.flatMap Prod.fst = s₁ ∧ ps.flatMap Prod.snd = s₂ ∧
        (∀ i (hi : i < subs.length),
          IsAtomicPair (ps[i]'(by rw [hlen_ps]; exact hi)).1
            (ps[i]'(by rw [hlen_ps]; exact hi)).2) ∧
        (∀ i (hi : i < subs.length),
          Plan.Valid A Δ subs[i] (ps[i]'(by rw [hlen_ps]; exact hi)).1
            (ps[i]'(by rw [hlen_ps]; exact hi)).2 (lss[i]'(by rw [hlss]; exact hi))) ∧
        (∀ k (hk : k < (lss.flatMap id).length),
          AtomPerm.IsBasedOn A (tags[k]'(by rw [htags]; exact hk)).2 ∧
          AlphaEqHedge Δ (permActHedge (tags[k]'(by rw [htags]; exact hk)).2
            (baseL (tags[k]'(by rw [htags]; exact hk)).1)) (lss.flatMap id)[k].1 ∧
          AlphaEqHedge Δ (permActHedge (tags[k]'(by rw [htags]; exact hk)).2
            (baseR (tags[k]'(by rw [htags]; exact hk)).1)) (lss.flatMap id)[k].2) ∧
        (∀ x, Var.ivar x ∈ varsHedge h → ∀ k < (lsIV x).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inl (x, k)) ∧
        (∀ W, Var.hvar W ∈ varsHedge h → ∀ j (hj : j < (psHV W).length),
          ∀ k < ((lssHV W)[j]'(by rw [hlssHV]; exact hj)).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inr (W, j, k)) ∧
        (∀ (γ : Subst Atom Func IVar HVar) (repP : LeafKey IVar HVar → AtomPerm Atom)
          (repV : LeafKey IVar HVar → Var IVar HVar),
          (∀ x, Var.ivar x ∈ varsHedge h →
            [HedgeElem.term (γ.ivarMap x)] = Plan.buildHedge (pIV x)
              ((List.finRange (lsIV x).length).map fun k ↦
                ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1))))) →
          (∀ W, Var.hvar W ∈ varsHedge h →
            γ.hvarMap W = Plan.buildHedgeList (psHV W)
              ((List.finRange (psHV W).length).flatMap fun j ↦
                (List.finRange ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length).map fun k ↦
                  ((repP (Sum.inr (W, j.1, k.1)))⁻¹, repV (Sum.inr (W, j.1, k.1))))) →
          Plan.buildHedgeList subs (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
            γ.applyHedge h)) := by
  classical
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- atom a
    intro a u₁ u₂ _ h1 h2
    rw [Subst.applyTerm_atom] at h1 h2
    have hu₁ := alphaEqTerm_eq_atom h1; have hu₂ := alphaEqTerm_eq_atom h2
    subst hu₁; subst hu₂
    refine ⟨.triT a, [], [], rfl, Plan.Valid.triT a,
      fun k hk ↦ (Nat.not_lt_zero k hk).elim,
      fun x hx ↦ (by simp at hx), fun W hW ↦ (by simp at hW),
      fun γ _ _ _ _ ↦ (by simp)⟩
  · -- ivar π x
    intro π x u₁ u₂ hat h1 h2
    have hπA : AtomPerm.IsBasedOn A π := by
      rw [AtomPerm.isBasedOn_iff]; simpa using hat
    rw [Subst.applyTerm_ivar] at h1 h2
    have h1' : AlphaEqHedge Δ (permActHedge π [.term (σ₁.ivarMap x)]) [.term u₁] := by
      simpa using h1
    have h2' : AlphaEqHedge Δ (permActHedge π [.term (σ₂.ivarMap x)]) [.term u₂] := by
      simpa using h2
    rcases Plan.valid_permAct hπA (hvIV x) h1' h2' with
      ⟨ls₂, hlen₂, hv₂, hpt₂⟩
    let tags : List (LeafKey IVar HVar × AtomPerm Atom) :=
      (List.finRange (lsIV x).length).map fun k ↦ (Sum.inl (x, k.1), π)
    have htags : tags.length = ls₂.length := by simp [tags, hlen₂]
    refine ⟨(pIV x).permAct π, ls₂, tags, htags, hv₂, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hk1 : k < (lsIV x).length := by rw [← hlen₂]; exact hk
      have htg : tags[k]'(by rw [htags]; exact hk) = (Sum.inl (x, k), π) := by simp [tags]
      rw [htg]
      rcases hbaseIV x k hk1 with ⟨hbL, hbR⟩
      rcases hpt₂ k hk1 with ⟨hL, hR⟩
      exact ⟨hπA, by simpa [hbL] using hL, by simpa [hbR] using hR⟩
    · intro x' hx' k hk
      simp only [varsTerm_ivar, Finset.mem_singleton, Var.ivar.injEq] at hx'
      subst hx'
      exact ⟨k, by simp [tags, hk], by simp [tags]⟩
    · intro W hW; simp at hW
    · intro γ repP repV hγIV _
      have hγx := hγIV x (by simp)
      have hmap : tags.map (fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
          ((List.finRange (lsIV x).length).map fun k ↦
            ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))).map
            fun z ↦ (π * z.1, z.2) := by
        simp [tags, List.map_map]
      rw [hmap, ← (Plan.buildHedge_permAct π).1, ← hγx]
      simp
  · -- abs a t
    intro a t ih u₁ u₂ hat h1 h2
    have haA : a ∈ A := hat (by simp : a ∈ atomsTerm (.abs a t))
    have hat_t : atomsTerm t ⊆ A := fun b hb ↦ hat (by simp [hb])
    rw [Subst.applyTerm_abs] at h1 h2
    rcases alphaEqTerm_eq_abs h1 with ⟨a₁, t₁, rfl, _, _⟩
    rcases alphaEqTerm_eq_abs h2 with ⟨a₂, t₂, rfl, _, _⟩
    have hfc₁ : FreshTerm Δ a (.abs a₁ t₁) :=
      (freshTerm_iff_of_alphaEq h1 a).mp (freshTerm_abs_self Δ a _)
    have hfc₂ : FreshTerm Δ a (.abs a₂ t₂) :=
      (freshTerm_iff_of_alphaEq h2 a).mp (freshTerm_abs_self Δ a _)
    have hbody₁ : AlphaEqTerm Δ (σ₁.applyTerm t) (permActTerm (AtomPerm.swap a a₁) t₁) := by
      have h := alphaEqTerm_abs_body_perm (ρ := 1) (c := a) (freshTerm_abs_self Δ a _)
        (by simpa using h1)
      simpa using h
    have hbody₂ : AlphaEqTerm Δ (σ₂.applyTerm t) (permActTerm (AtomPerm.swap a a₂) t₂) := by
      have h := alphaEqTerm_abs_body_perm (ρ := 1) (c := a) (freshTerm_abs_self Δ a _)
        (by simpa using h2)
      simpa using h
    rcases ih _ _ hat_t hbody₁ hbody₂ with
      ⟨sub, ls, tags, htags, hv_sub, hleaf, hcovIV, hcovHV, hbuild⟩
    refine ⟨.absT a sub, ls, tags, htags,
      Plan.Valid.absT a₁ a₂ a t₁ t₂ sub ls haA hfc₁ hfc₂ hv_sub,
      hleaf,
      fun x hx ↦ hcovIV x (by simpa using hx),
      fun W hW ↦ hcovHV W (by simpa using hW),
      fun γ repP repV hγIV hγHV ↦ ?_⟩
    have hb := hbuild γ repP repV
      (fun x hx ↦ hγIV x (by simpa using hx)) (fun W hW ↦ hγHV W (by simpa using hW))
    rw [Plan.buildHedge_absT a sub _ hb]
    simp
  · -- app f h
    intro f h ih u₁ u₂ hat h1 h2
    rw [Subst.applyTerm_app] at h1 h2
    rcases alphaEqTerm_eq_app h1 with ⟨s₁, rfl, hs₁⟩
    rcases alphaEqTerm_eq_app h2 with ⟨s₂, rfl, hs₂⟩
    rcases ih s₁ s₂ (by simpa using hat) hs₁ hs₂ with
      ⟨subs, ps, lss, tags, hlen_ps, hlss, htags, hfst, hsnd, hatom, hsub, hleaf, hcovIV,
        hcovHV, hbuild⟩
    have hval : Plan.Valid A Δ (.decT f subs) [.term (.app f s₁)] [.term (.app f s₂)]
        (lss.flatMap id) := by
      rw [← hfst, ← hsnd]
      exact Plan.Valid.decT f subs ps lss hlen_ps hlss hatom hsub
    refine ⟨.decT f subs, lss.flatMap id, tags, htags, hval, hleaf,
      fun x hx ↦ hcovIV x (by simpa using hx),
      fun W hW ↦ hcovHV W (by simpa using hW),
      fun γ repP repV hγIV hγHV ↦ ?_⟩
    have hb := hbuild γ repP repV
      (fun x hx ↦ hγIV x (by simpa using hx)) (fun W hW ↦ hγHV W (by simpa using hW))
    simp [Plan.buildHedge_decT, hb]
  · -- elem hvar π W
    intro π W s₁ s₂ hat h1 h2
    have hπA : AtomPerm.IsBasedOn A π := by
      rw [AtomPerm.isBasedOn_iff]; simpa using hat
    rw [Subst.applyElem_hvar, ← hprsHV_fst W] at h1
    rw [Subst.applyElem_hvar, ← hprsHV_snd W] at h2
    have hpermL : permActHedge π ((prsHV W).flatMap Prod.fst) =
        ((prsHV W).map fun p ↦ permActHedge π p.1).flatMap id := by
      induction prsHV W with | nil => simp | cons hd tl ihl => simp [ihl]
    have hpermR : permActHedge π ((prsHV W).flatMap Prod.snd) =
        ((prsHV W).map fun p ↦ permActHedge π p.2).flatMap id := by
      induction prsHV W with | nil => simp | cons hd tl ihr => simp [ihr]
    rw [hpermL] at h1; rw [hpermR] at h2
    rcases alphaEqHedge_chop _ _ h1 with ⟨_, hflatL, hidxL⟩
    rcases alphaEqHedge_chop _ _ h2 with ⟨_, hflatR, hidxR⟩
    let hsL := chopList (((prsHV W).map fun p ↦ permActHedge π p.1).map List.length) s₁
    let hsR := chopList (((prsHV W).map fun p ↦ permActHedge π p.2).map List.length) s₂
    let ps' := List.zip hsL hsR
    let subs' := (psHV W).map (Plan.permAct π)
    have hlen_ps' : ps'.length = subs'.length := by
      simp only [ps', subs', List.length_zip, hsL, hsR, chopList_length, List.length_map,
        hlenHV W, min_self]
    have hfst_ps' : ps'.flatMap Prod.fst = s₁ := by
      rw [← flatMap_id_eq_flatMap_fst,
        List.map_fst_zip (by simp [hsL, hsR, chopList_length])]; exact hflatL
    have hsnd_ps' : ps'.flatMap Prod.snd = s₂ := by
      rw [← flatMap_id_eq_flatMap_snd,
        List.map_snd_zip (by simp [hsL, hsR, chopList_length])]; exact hflatR
    have hex : ∀ j : Fin (psHV W).length,
        ∃ (ls₂ : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
          (hlen₂ : ls₂.length = ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length),
          Plan.Valid A Δ ((psHV W)[j.1].permAct π)
            (ps'[j.1]'(by rw [hlen_ps']; simp [subs', j.2])).1
            (ps'[j.1]'(by rw [hlen_ps']; simp [subs', j.2])).2 ls₂ ∧
          ∀ k (hk : k < ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length),
            AlphaEqHedge Δ (permActHedge π ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2))[k].1)
              (ls₂[k]'(by rw [hlen₂]; exact hk)).1 ∧
            AlphaEqHedge Δ (permActHedge π ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2))[k].2)
              (ls₂[k]'(by rw [hlen₂]; exact hk)).2 := by
      intro j
      have hj_p : j.1 < (prsHV W).length := by rw [hlenHV]; exact j.2
      have hzip : ps'[j.1]'(by rw [hlen_ps']; simp [subs', j.2]) =
          (hsL[j.1]'(by simp [hsL, chopList_length, hj_p]),
           hsR[j.1]'(by simp [hsR, chopList_length, hj_p])) := List.getElem_zip
      simp only [hzip]
      exact Plan.valid_permAct hπA (hvHV W j.1 j.2)
        (by
          have h := (hidxL j.1 (by simpa using hj_p)).2
          simpa only [List.getElem_map] using h)
        (by
          have h := (hidxR j.1 (by simpa using hj_p)).2
          simpa only [List.getElem_map] using h)
    let lss' := (List.finRange (psHV W).length).map fun j ↦ Classical.choose (hex j)
    let tagss : List (List (LeafKey IVar HVar × AtomPerm Atom)) :=
      (List.finRange (psHV W).length).map fun j ↦
        (List.finRange ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length).map fun k ↦
          (Sum.inr (W, j.1, k.1), π)
    let tags := tagss.flatMap id
    have hlss' : lss'.length = subs'.length := by simp [lss', subs']
    have htagss_len : tagss.length = lss'.length := by simp [tagss, lss']
    have hflat_tags : ∀ (a : List (List (LeafKey IVar HVar × AtomPerm Atom)))
        (b : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))),
        (hab : a.length = b.length) →
        (∀ j (hj : j < a.length),
          ∃ (hlj : a[j].length = (b[j]'(by rw [← hab]; exact hj)).length),
            ∀ k (hk : k < (b[j]'(by rw [← hab]; exact hj)).length),
              AtomPerm.IsBasedOn A (a[j][k]'(by rw [hlj]; exact hk)).2 ∧
              AlphaEqHedge Δ (permActHedge (a[j][k]'(by rw [hlj]; exact hk)).2
                (baseL (a[j][k]'(by rw [hlj]; exact hk)).1))
                (b[j]'(by rw [← hab]; exact hj))[k].1 ∧
              AlphaEqHedge Δ (permActHedge (a[j][k]'(by rw [hlj]; exact hk)).2
                (baseR (a[j][k]'(by rw [hlj]; exact hk)).1))
                (b[j]'(by rw [← hab]; exact hj))[k].2) →
        ∃ (hfl : (a.flatMap id).length = (b.flatMap id).length),
          ∀ k (hk : k < (b.flatMap id).length),
            AtomPerm.IsBasedOn A ((a.flatMap id)[k]'(by rw [hfl]; exact hk)).2 ∧
            AlphaEqHedge Δ (permActHedge ((a.flatMap id)[k]'(by rw [hfl]; exact hk)).2
              (baseL ((a.flatMap id)[k]'(by rw [hfl]; exact hk)).1)) (b.flatMap id)[k].1 ∧
            AlphaEqHedge Δ (permActHedge ((a.flatMap id)[k]'(by rw [hfl]; exact hk)).2
              (baseR ((a.flatMap id)[k]'(by rw [hfl]; exact hk)).1)) (b.flatMap id)[k].2 := by
      intro a
      induction a with
      | nil =>
        intro b hab _
        have hb := List.eq_nil_of_length_eq_zero hab.symm; subst hb
        exact ⟨rfl, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
      | cons ah at_ iha =>
        intro b hab hpt
        rcases b with _ | ⟨bh, bt⟩; · simp at hab
        rcases hpt 0 (by simp) with ⟨h0l, h0p⟩
        simp only [List.getElem_cons_zero] at h0l h0p
        rcases iha bt (by simpa using hab) (fun j hj ↦ hpt (j + 1) (Nat.add_lt_add_right hj 1)) with
          ⟨htl, htp⟩
        have hfl : ((ah :: at_).flatMap id).length = ((bh :: bt).flatMap id).length := by
          simp only [List.flatMap_cons, id_eq, List.length_append, h0l, htl]
        refine ⟨hfl, fun k hk ↦ ?_⟩
        by_cases hk0 : k < bh.length
        · have heq1 : ((ah :: at_).flatMap id)[k]'(by rw [hfl]; exact hk) =
              ah[k]'(by rw [h0l]; exact hk0) := by
            simpa only [List.flatMap_cons, id_eq] using
              List.getElem_append_left (by rw [h0l]; exact hk0)
          have heq2 : ((bh :: bt).flatMap id)[k] = bh[k] := by
            simpa only [List.flatMap_cons, id_eq] using List.getElem_append_left hk0
          rw [heq1, heq2]; exact h0p k hk0
        · have hge : bh.length ≤ k := Nat.le_of_not_lt hk0
          have hk_app : k < bh.length + (bt.flatMap id).length := by
            simpa only [List.flatMap_cons, id_eq, List.length_append] using hk
          have hk1 : k - bh.length < (bt.flatMap id).length := by omega
          have heq1 : ((ah :: at_).flatMap id)[k]'(by rw [hfl]; exact hk) =
              (at_.flatMap id)[k - bh.length]'(by rw [htl]; exact hk1) := by
            have h := List.getElem_append_right (as := ah) (bs := at_.flatMap id) (i := k)
              (h₂ := by rw [List.length_append, h0l, htl]; exact hk_app) (by rw [h0l]; exact hge)
            simpa only [List.flatMap_cons, id_eq, h0l] using h
          have heq2 : ((bh :: bt).flatMap id)[k] = (bt.flatMap id)[k - bh.length] := by
            simpa only [List.flatMap_cons, id_eq] using
              List.getElem_append_right (as := bh) (bs := bt.flatMap id) hge
          rw [heq1, heq2]; exact htp (k - bh.length) hk1
    rcases hflat_tags tagss lss' htagss_len (fun j hj ↦ by
      have hj' : j < (psHV W).length := by simpa [tagss] using hj
      have hlssj : lss'[j]'(by rw [← htagss_len]; exact hj) = Classical.choose (hex ⟨j, hj'⟩) := by
        simp [lss']
      rcases Classical.choose_spec (hex ⟨j, hj'⟩) with ⟨hlen_j, _, hpt_j⟩
      have htagj : tagss[j] =
          (List.finRange ((lssHV W)[j]'(by rw [hlssHV]; exact hj')).length).map fun k ↦
            (Sum.inr (W, j, k.1), π) := by
        apply List.ext_getElem <;> simp [tagss]
      refine ⟨by rw [htagj, hlssj, List.length_map, List.length_finRange, hlen_j], fun k hk ↦ ?_⟩
      have hk1 : k < ((lssHV W)[j]'(by rw [hlssHV]; exact hj')).length := by
        rw [← hlen_j, ← hlssj]; exact hk
      have htgk : (tagss[j])[k]'(by rw [htagj]; simp [hk1]) = (Sum.inr (W, j, k), π) := by
        simp [htagj]
      rw [htgk]
      rcases hbaseHV W j hj' k hk1 with ⟨hbL, hbR⟩
      rcases hpt_j k hk1 with ⟨hL, hR⟩
      exact ⟨hπA, by simpa [hbL, hlssj] using hL, by simpa [hbR, hlssj] using hR⟩) with
      ⟨htags, hleaf⟩
    refine ⟨subs', ps', lss', tags, hlen_ps', hlss', htags, hfst_ps', hsnd_ps', ?_, ?_, hleaf,
      fun x hx ↦ (by simp at hx), ?_, ?_⟩
    · intro j hj
      have hj' : j < (psHV W).length := by simpa [subs'] using hj
      have hj_p : j < (prsHV W).length := by rw [hlenHV]; exact hj'
      have h1 := (hidxL j (by simpa using hj_p)).1
      have h2 := (hidxR j (by simpa using hj_p)).1
      simp only [List.getElem_map, length_permActHedge] at h1 h2
      have hzip : ps'[j]'(by rw [hlen_ps']; exact hj) =
          (hsL[j]'(by simp [hsL, chopList_length, hj_p]),
           hsR[j]'(by simp [hsR, chopList_length, hj_p])) := List.getElem_zip
      rw [hzip, isAtomicPair_iff, h1, h2]
      exact isAtomicPair_iff.mp (hatomHV W j hj')
    · intro j hj
      have hj' : j < (psHV W).length := by simpa [subs'] using hj
      have hlssj : lss'[j]'(by rw [hlss']; exact hj) = Classical.choose (hex ⟨j, hj'⟩) := by
        simp [lss']
      rw [hlssj]
      simpa [subs'] using (Classical.choose_spec (Classical.choose_spec (hex ⟨j, hj'⟩))).1
    · intro W' hW' j hj k hk
      simp only [varsElem_hvar, Finset.mem_singleton, Var.hvar.injEq] at hW'
      subst W'
      have hmem : (Sum.inr (W, j, k), π) ∈ tags := by
        simp only [tags, List.mem_flatMap, id_eq]
        refine ⟨(List.finRange ((lssHV W)[j]'(by rw [hlssHV]; exact hj)).length).map fun k' ↦
            (Sum.inr (W, j, k'.1), π), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩
        · exact List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
      rcases List.getElem_of_mem hmem with ⟨idx, hidx, hEq⟩
      exact ⟨idx, hidx, congrArg Prod.fst hEq⟩
    · intro γ repP repV _ hγHV
      have hγW := hγHV W (by simp)
      have hmap : tags.map (fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
          ((List.finRange (psHV W).length).flatMap fun j ↦
            (List.finRange ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length).map fun k ↦
              ((repP (Sum.inr (W, j.1, k.1)))⁻¹, repV (Sum.inr (W, j.1, k.1)))).map
            fun z ↦ (π * z.1, z.2) := by
        simp only [tags, tagss, List.flatMap_map, List.map_flatMap, List.map_map,
          Function.comp_def, id_eq]
      rw [hmap, show subs' = (psHV W).map (Plan.permAct π) from rfl,
        ← (Plan.buildHedge_permAct π).2, ← hγW]
      simp
  · -- elem term t
    intro t ih s₁ s₂ hat h1 h2
    rcases s₁ with _ | ⟨r₁, s₁'⟩; · simp at h1
    rcases s₂ with _ | ⟨r₂, s₂'⟩; · simp at h2
    simp only [Subst.applyElem_term, alphaEqHedge_cons_cons] at h1 h2
    have hs1 : s₁' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length h1.2).symm
    have hs2 : s₂' = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length h2.2).symm
    subst hs1; subst hs2
    cases r₁ with
    | hvar _ _ => simp at h1
    | term u₁ =>
      cases r₂ with
      | hvar _ _ => simp at h2
      | term u₂ =>
        rw [alphaEqElem_term_term] at h1 h2
        rcases ih u₁ u₂ (by simpa using hat) h1.1 h2.1 with
          ⟨p, ls, tags, htags, hv, hleaf, hcovIV, hcovHV, hbuild⟩
        refine ⟨[p], [([.term u₁], [.term u₂])], [ls], tags, rfl, rfl, (by simpa using htags),
          (by simp), (by simp), fun i hi ↦ (by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact isAtomicPair_iff.mpr (Or.inr ⟨rfl, rfl⟩)),
          fun i hi ↦ (by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact hv),
          fun k hk ↦ (by simpa using hleaf k (by simpa using hk)),
          fun x hx ↦ hcovIV x (by simpa using hx),
          fun W hW ↦ hcovHV W (by simpa using hW),
          fun γ repP repV hγIV hγHV ↦ ?_⟩
        have hb := hbuild γ repP repV
          (fun x hx ↦ hγIV x (by simpa using hx)) (fun W hW ↦ hγHV W (by simpa using hW))
        have htake : (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)).take p.leafCount =
            tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1) := by
          rw [List.take_of_length_le (by rw [List.length_map, htags, hv.length_eq])]
        simp [Plan.buildHedgeList_cons, htake, hb]
  · -- hedge nil
    intro s₁ s₂ _ h1 h2
    simp only [Subst.applyHedge_nil] at h1 h2
    have hs1 : s₁ = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length h1).symm
    have hs2 : s₂ = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length h2).symm
    subst hs1; subst hs2
    refine ⟨[], [], [], [], rfl, rfl, rfl, rfl, rfl,
      fun i hi ↦ (Nat.not_lt_zero i hi).elim,
      fun i hi ↦ (Nat.not_lt_zero i hi).elim,
      fun k hk ↦ (Nat.not_lt_zero k hk).elim,
      fun x hx ↦ (by simp at hx), fun W hW ↦ (by simp at hW), fun γ _ _ _ _ ↦ (by simp)⟩
  · -- hedge cons r s
    intro r s ihr ihs s₁ s₂ hat h1 h2
    have hat_r : atomsElem r ⊆ A := fun a ha ↦ hat (by simp [ha])
    have hat_s : atomsHedge s ⊆ A := fun a ha ↦ hat (by simp [ha])
    rw [Subst.applyHedge_cons] at h1 h2
    have hlen1 : (σ₁.applyElem r).length ≤ s₁.length := by
      have := alphaEqHedge_length h1; rw [List.length_append] at this; omega
    have hlen2 : (σ₂.applyElem r).length ≤ s₂.length := by
      have := alphaEqHedge_length h2; rw [List.length_append] at this; omega
    have hsp1 : s₁ = s₁.take (σ₁.applyElem r).length ++ s₁.drop (σ₁.applyElem r).length :=
      (List.take_append_drop _ _).symm
    have hsp2 : s₂ = s₂.take (σ₂.applyElem r).length ++ s₂.drop (σ₂.applyElem r).length :=
      (List.take_append_drop _ _).symm
    have htk1 : (σ₁.applyElem r).length = (s₁.take (σ₁.applyElem r).length).length := by
      rw [List.length_take]; omega
    have htk2 : (σ₂.applyElem r).length = (s₂.take (σ₂.applyElem r).length).length := by
      rw [List.length_take]; omega
    rw [hsp1] at h1; rw [hsp2] at h2
    rcases (alphaEqHedge_append_iff htk1).mp h1 with ⟨h1r, h1s⟩
    rcases (alphaEqHedge_append_iff htk2).mp h2 with ⟨h2r, h2s⟩
    rcases ihr _ _ hat_r h1r h2r with
      ⟨subs₁, ps₁, lss₁, tags₁, hlp₁, hll₁, ht₁, hfst₁, hsnd₁, ha₁, hv₁, hl₁, hciv₁, hchv₁, hb₁⟩
    rcases ihs _ _ hat_s h1s h2s with
      ⟨subs₂, ps₂, lss₂, tags₂, hlp₂, hll₂, ht₂, hfst₂, hsnd₂, ha₂, hv₂, hl₂, hciv₂, hchv₂, hb₂⟩
    have hlen_ps : (ps₁ ++ ps₂).length = (subs₁ ++ subs₂).length := by
      simp [hlp₁, hlp₂]
    have hlss : (lss₁ ++ lss₂).length = (subs₁ ++ subs₂).length := by
      simp [hll₁, hll₂]
    have htags : (tags₁ ++ tags₂).length = ((lss₁ ++ lss₂).flatMap id).length := by
      simp [List.flatMap_append, ht₁, ht₂]
    have hsum1 : tags₁.length = (subs₁.map Plan.leafCount).sum := by
      rw [ht₁, List.length_flatMap]
      congr 1
      apply List.ext_getElem (by simp [hll₁])
      intro i h1i h2i
      simp only [List.getElem_map, id_eq]
      exact (hv₁ i (by simpa using h2i)).length_eq
    refine ⟨subs₁ ++ subs₂, ps₁ ++ ps₂, lss₁ ++ lss₂, tags₁ ++ tags₂, hlen_ps, hlss, htags,
      (by rw [List.flatMap_append, hfst₁, hfst₂, ← hsp1]),
      (by rw [List.flatMap_append, hsnd₁, hsnd₂, ← hsp2]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hi1 : i < subs₁.length
      · rw [List.getElem_append_left (by rw [hlp₁]; exact hi1)]; exact ha₁ i hi1
      · have hge : subs₁.length ≤ i := Nat.le_of_not_lt hi1
        have hi2 : i - subs₁.length < subs₂.length := by simp at hi; omega
        have hp_eq : (ps₁ ++ ps₂)[i]'(by rw [hlen_ps]; exact hi) =
            ps₂[i - subs₁.length]'(by rw [hlp₂]; exact hi2) := by
          have h := List.getElem_append_right (as := ps₁) (bs := ps₂) (i := i)
            (h₂ := by rw [hlen_ps]; exact hi) (by rw [hlp₁]; exact hge)
          simpa only [hlp₁] using h
        rw [hp_eq]; exact ha₂ (i - subs₁.length) hi2
    · intro i hi
      by_cases hi1 : i < subs₁.length
      · rw [List.getElem_append_left hi1, List.getElem_append_left (by rw [hlp₁]; exact hi1),
          List.getElem_append_left (by rw [hll₁]; exact hi1)]
        exact hv₁ i hi1
      · have hge : subs₁.length ≤ i := Nat.le_of_not_lt hi1
        have hi2 : i - subs₁.length < subs₂.length := by simp at hi; omega
        have hs_eq : (subs₁ ++ subs₂)[i] = subs₂[i - subs₁.length] :=
          List.getElem_append_right (as := subs₁) (bs := subs₂) hge
        have hp_eq : (ps₁ ++ ps₂)[i]'(by rw [hlen_ps]; exact hi) =
            ps₂[i - subs₁.length]'(by rw [hlp₂]; exact hi2) := by
          have h := List.getElem_append_right (as := ps₁) (bs := ps₂) (i := i)
            (h₂ := by rw [hlen_ps]; exact hi) (by rw [hlp₁]; exact hge)
          simpa only [hlp₁] using h
        have hl_eq : (lss₁ ++ lss₂)[i]'(by rw [hlss]; exact hi) =
            lss₂[i - subs₁.length]'(by rw [hll₂]; exact hi2) := by
          have h := List.getElem_append_right (as := lss₁) (bs := lss₂) (i := i)
            (h₂ := by rw [hlss]; exact hi) (by rw [hll₁]; exact hge)
          simpa only [hll₁] using h
        rw [hs_eq, hp_eq, hl_eq]
        exact hv₂ (i - subs₁.length) hi2
    · intro k hk
      by_cases hk1 : k < (lss₁.flatMap id).length
      · have heq1 : (tags₁ ++ tags₂)[k]'(by rw [htags]; exact hk) =
            tags₁[k]'(by rw [ht₁]; exact hk1) :=
          List.getElem_append_left (by rw [ht₁]; exact hk1)
        have heq2 : ((lss₁ ++ lss₂).flatMap id)[k] = (lss₁.flatMap id)[k] := by
          simpa only [List.flatMap_append] using List.getElem_append_left hk1
        rw [heq1, heq2]; exact hl₁ k hk1
      · have hge : (lss₁.flatMap id).length ≤ k := Nat.le_of_not_lt hk1
        have hk_app : k < (lss₁.flatMap id).length + (lss₂.flatMap id).length := by
          simpa only [List.flatMap_append, List.length_append] using hk
        have hk2 : k - (lss₁.flatMap id).length < (lss₂.flatMap id).length := by omega
        have heq1 : (tags₁ ++ tags₂)[k]'(by rw [htags]; exact hk) =
            tags₂[k - (lss₁.flatMap id).length]'(by rw [ht₂]; exact hk2) := by
          have h := List.getElem_append_right (as := tags₁) (bs := tags₂) (i := k)
            (h₂ := by rw [htags]; exact hk) (by rw [ht₁]; exact hge)
          simpa only [ht₁] using h
        have heq2 : ((lss₁ ++ lss₂).flatMap id)[k] =
            (lss₂.flatMap id)[k - (lss₁.flatMap id).length] := by
          simpa only [List.flatMap_append] using
            List.getElem_append_right (as := lss₁.flatMap id) (bs := lss₂.flatMap id) hge
        rw [heq1, heq2]; exact hl₂ (k - (lss₁.flatMap id).length) hk2
    · intro x hx k hk
      rcases Finset.mem_union.mp (by simpa using hx) with hxr | hxs
      · rcases hciv₁ x hxr k hk with ⟨idx, hidx, hEq⟩
        exact ⟨idx, by simp; omega, by rw [List.getElem_append_left hidx]; exact hEq⟩
      · rcases hciv₂ x hxs k hk with ⟨idx, hidx, hEq⟩
        refine ⟨tags₁.length + idx, by simp; omega, ?_⟩
        rw [List.getElem_append_right (as := tags₁) (bs := tags₂) (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hEq
    · intro W hW j hj k hk
      rcases Finset.mem_union.mp (by simpa using hW) with hWr | hWs
      · rcases hchv₁ W hWr j hj k hk with ⟨idx, hidx, hEq⟩
        exact ⟨idx, by simp; omega, by rw [List.getElem_append_left hidx]; exact hEq⟩
      · rcases hchv₂ W hWs j hj k hk with ⟨idx, hidx, hEq⟩
        refine ⟨tags₁.length + idx, by simp; omega, ?_⟩
        rw [List.getElem_append_right (as := tags₁) (bs := tags₂) (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hEq
    · intro γ repP repV hγIV hγHV
      rw [List.map_append, Plan.buildHedgeList_append _ _ _ _ (by rw [List.length_map, hsum1])]
      rw [hb₁ γ repP repV (fun x hx ↦ hγIV x (by simp [hx])) (fun W hW ↦ hγHV W (by simp [hW])),
        hb₂ γ repP repV (fun x hx ↦ hγIV x (by simp [hx])) (fun W hW ↦ hγHV W (by simp [hW]))]
      simp

/-- **Theorem 3 (Completeness)** (`thm:completeness`, Section 4): given `A`-based hedges `l, r`,
an `A`-based freshness context `Δ`, a fresh hedge variable `X`, and any `A`-based generalization
`G` of `⟨Δ, l⟩` and `⟨Δ, r⟩`, there exists a `VNAU` derivation from `{X : l ≜ r}; ∅; ∅; id` to
a final state `⟨∅, S, Γ, σ⟩` such that `G ⪯ ⟨Γ, Xσ⟩`. -/
public theorem vnau_completeness [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar] {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {X : HVar} {l r : Hedge Atom Func IVar HVar} {G : TermInCtx Atom Func IVar HVar}
    (hl : Hedge.IsBasedOn A l) (hr : Hedge.IsBasedOn A r)
    (hXl : Var.hvar X ∉ varsHedge l) (hXr : Var.hvar X ∉ varsHedge r)
    (hG : IsABasedGeneralization A ⟨Δ, l⟩ ⟨Δ, r⟩ G) :
    ∃ (S : Finset (AUP Atom Func IVar HVar)) (Γ : FreshCtx Atom IVar HVar)
      (σ : Subst Atom Func IVar HVar),
      VNAUDerivPlus A Δ (State.init X l r) ⟨∅, S, Γ, σ⟩ ∧
      IsFinalState A Δ ⟨∅, S, Γ, σ⟩ ∧
      MoreGeneral G ⟨Γ, σ.hvarMap X⟩ := by
  classical
  rw [isABasedGeneralization_iff, TermInCtx.isBasedOn_iff, isGeneralization_iff] at hG
  rcases hG with ⟨⟨hΓG_A, huG_A⟩, hmg1, hmg2⟩
  rw [moreGeneral_iff] at hmg1 hmg2
  rcases hmg1 with ⟨σ₁, hfr1, heq1⟩
  rcases hmg2 with ⟨σ₂, hfr2, heq2⟩
  -- Choose canonical valid plans for each individual and hedge variable
  have hexIV : ∀ x : IVar, ∃ (p : Plan Atom Func)
      (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)),
      Plan.Valid A Δ p [.term (σ₁.ivarMap x)] [.term (σ₂.ivarMap x)] ls :=
    fun x ↦ Plan.exists_valid_atomic A Δ [.term (σ₁.ivarMap x)] [.term (σ₂.ivarMap x)]
      (isAtomicPair_iff.mpr (Or.inr ⟨rfl, rfl⟩))
  let pIV : IVar → Plan Atom Func := fun x ↦ Classical.choose (hexIV x)
  let lsIV : IVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar) :=
    fun x ↦ Classical.choose (Classical.choose_spec (hexIV x))
  have hvIV : ∀ x, Plan.Valid A Δ (pIV x) [.term (σ₁.ivarMap x)] [.term (σ₂.ivarMap x)] (lsIV x) :=
    fun x ↦ Classical.choose_spec (Classical.choose_spec (hexIV x))
  let prsHV : HVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar) :=
    fun W ↦ splitPairs (σ₁.hvarMap W) (σ₂.hvarMap W)
  have hexHV : ∀ (W : HVar) (j : Fin (prsHV W).length), ∃ (p : Plan Atom Func)
      (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)),
      Plan.Valid A Δ p (prsHV W)[j.1].1 (prsHV W)[j.1].2 ls :=
    fun W j ↦ Plan.exists_valid_atomic A Δ _ _ (splitPairs_atomic _ _ _ (List.getElem_mem j.2))
  let psHV : HVar → List (Plan Atom Func) :=
    fun W ↦ (List.finRange (prsHV W).length).map fun j ↦ Classical.choose (hexHV W j)
  let lssHV : HVar → List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)) :=
    fun W ↦ (List.finRange (prsHV W).length).map fun j ↦
      Classical.choose (Classical.choose_spec (hexHV W j))
  have hlenHV : ∀ W, (prsHV W).length = (psHV W).length := fun W ↦ by simp [psHV]
  have hlssHV : ∀ W, (lssHV W).length = (psHV W).length := fun W ↦ by simp [psHV, lssHV]
  have hvHV : ∀ W i (hi : i < (psHV W).length),
      Plan.Valid A Δ (psHV W)[i]
        ((prsHV W)[i]'(by rw [hlenHV]; exact hi)).1
        ((prsHV W)[i]'(by rw [hlenHV]; exact hi)).2
        ((lssHV W)[i]'(by rw [hlssHV]; exact hi)) := by
    intro W i hi
    have hi' : i < (prsHV W).length := by rw [hlenHV]; exact hi
    have h1 : (psHV W)[i] = Classical.choose (hexHV W ⟨i, hi'⟩) := by simp [psHV]
    have h2 : (lssHV W)[i]'(by rw [hlssHV]; exact hi) =
        Classical.choose (Classical.choose_spec (hexHV W ⟨i, hi'⟩)) := by simp [lssHV]
    rw [h1, h2]; exact Classical.choose_spec (Classical.choose_spec (hexHV W ⟨i, hi'⟩))
  let baseL : LeafKey IVar HVar → Hedge Atom Func IVar HVar := fun k ↦
    match k with
    | Sum.inl (x, i) => if hi : i < (lsIV x).length then (lsIV x)[i].1 else []
    | Sum.inr (W, j, i) =>
      if hj : j < (psHV W).length then
        if hi : i < ((lssHV W)[j]'(by rw [hlssHV]; exact hj)).length then
          ((lssHV W)[j]'(by rw [hlssHV]; exact hj))[i].1
        else []
      else []
  let baseR : LeafKey IVar HVar → Hedge Atom Func IVar HVar := fun k ↦
    match k with
    | Sum.inl (x, i) => if hi : i < (lsIV x).length then (lsIV x)[i].2 else []
    | Sum.inr (W, j, i) =>
      if hj : j < (psHV W).length then
        if hi : i < ((lssHV W)[j]'(by rw [hlssHV]; exact hj)).length then
          ((lssHV W)[j]'(by rw [hlssHV]; exact hj))[i].2
        else []
      else []
  have hbaseIV : ∀ x k (hk : k < (lsIV x).length),
      baseL (Sum.inl (x, k)) = (lsIV x)[k].1 ∧ baseR (Sum.inl (x, k)) = (lsIV x)[k].2 :=
    fun x k hk ↦ by simp [baseL, baseR, hk]
  have hbaseHV : ∀ W j (hj : j < (psHV W).length) k
      (hk : k < ((lssHV W)[j]'(by rw [hlssHV]; exact hj)).length),
      baseL (Sum.inr (W, j, k)) = ((lssHV W)[j]'(by rw [hlssHV]; exact hj))[k].1 ∧
      baseR (Sum.inr (W, j, k)) = ((lssHV W)[j]'(by rw [hlssHV]; exact hj))[k].2 :=
    fun W j hj k hk ↦ by simp [baseL, baseR, hj, hk]
  -- Build guided decomposition plan for G.term
  rcases (buildGuidedPlan_all pIV lsIV hvIV psHV prsHV lssHV
      (fun W ↦ splitPairs_flatMap_fst _ _) (fun W ↦ splitPairs_flatMap_snd _ _)
      hlenHV hlssHV
      (fun W i hi ↦ splitPairs_atomic _ _ _ (List.getElem_mem (by rw [hlenHV]; exact hi)))
      hvHV baseL baseR hbaseIV hbaseHV).2.2
      G.term l r (Hedge.isBasedOn_iff.mp huG_A) heq1 heq2 with
    ⟨subs, ps, lss, tags, hlen_ps, hlss, htags, hfst, hsnd, hatom, hsub, hleaf,
      hcovIV, hcovHV, hbuild⟩
  -- Phase 1: Execute guided plan from State.init X l r
  have hmem0 : ⟨.hvar X, ps.flatMap Prod.fst, ps.flatMap Prod.snd⟩ ∉
      (∅ : Finset (AUP Atom Func IVar HVar)) := Finset.notMem_empty _
  have hinit_eq : State.init X l r =
      ⟨(∅ : Finset (AUP Atom Func IVar HVar)).cons
        ⟨.hvar X, ps.flatMap Prod.fst, ps.flatMap Prod.snd⟩ hmem0, ∅, ∅, Subst.id⟩ := by
    ext <;> simp [hfst, hsnd]
  have hinv0 : StateInv A Δ ⟨(∅ : Finset (AUP Atom Func IVar HVar)).cons
      ⟨.hvar X, ps.flatMap Prod.fst, ps.flatMap Prod.snd⟩ hmem0, ∅, ∅, Subst.id⟩ := by
    rw [← hinit_eq]; exact stateInv_init hl hr hXl hXr
  rcases (vnau_executePlan_all _).2 subs ps lss hmem0 le_rfl hlen_ps hlss hatom hsub hinv0 with
    ⟨S₁, Γ₁, σ₁_st, θ₁, entries, hlen_ent, hstar₁, hinv₁, hσ₁, hθ₁X, hwt₁, _, hS₁, _,
      hfr₁, hpt₁⟩
  have hsol₁ : ∀ e ∈ S₁, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
      (a, e.var) ∈ Γ₁ := by
    intro e he
    rcases (hS₁ e).mp he with he_ent | he_emp
    · exact hfr₁ e he_ent
    · simp at he_emp
  -- Phase 2A: Exhaustive Nar-T
  rcases vnau_narrow_all_terms ⟨∅, S₁, Γ₁, σ₁_st⟩ rfl hinv₁ hsol₁ with
    ⟨st₂, θ₂, f₂, hstar₂, hP₂, hinv₂, hσ₂, hθ₂, hmap₂, hsol₂, hnar₂⟩
  -- Build tagged items list after Phase 2A
  let items₂ : List (LeafKey IVar HVar × AtomPerm Atom × Var IVar HVar) :=
    (List.finRange entries.length).map fun i ↦
      let tg := tags[i.1]'(by rw [htags, ← hlen_ent]; exact i.2)
      (tg.1, tg.2, f₂ entries[i.1].var)
  have hitems₂ : ∀ it ∈ items₂, AtomPerm.IsBasedOn A it.2.1 ∧
      ∃ e ∈ st₂.S, e.var = it.2.2 ∧
        AlphaEqHedge Δ (permActHedge it.2.1 (baseL it.1)) e.lhs ∧
        AlphaEqHedge Δ (permActHedge it.2.1 (baseR it.1)) e.rhs := by
    intro it hit
    rcases List.mem_map.mp hit with ⟨i, _, rfl⟩
    have hi_ls : i.1 < (lss.flatMap id).length := by rw [← hlen_ent]; exact i.2
    rcases hleaf i.1 hi_ls with ⟨hπA, hL, hR⟩
    rcases hpt₁ i.1 hi_ls with ⟨hEntL, hEntR⟩
    rcases hmap₂ entries[i.1] ((hS₁ _).mpr (Or.inl (List.getElem_mem i.2))) with
      ⟨e', he'S, hv', hL', hR'⟩
    exact ⟨hπA, e', he'S, hv', by rwa [hL', hEntL], by rwa [hR', hEntR]⟩
  -- Phase 2B: Exhaustive key-guided Mer
  rcases vnau_merge_tagged baseL baseR st₂ hP₂ hinv₂ hsol₂ hnar₂ items₂ hitems₂ with
    ⟨st₃, θ₃, ρ₃, w₃, items₃, hlen₃, hstar₃, hP₃, hinv₃, hσ₃, hθ₃, hsol₃, hnar₃, hspec₃, huniq₃⟩
  -- Choose a canonical representative (repP k, repV k) for each LeafKey occurring in items₃
  have hhas_key : ∀ k : LeafKey IVar HVar,
      (∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = k) →
      ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k := by
    intro k ⟨idx, hidx, hEq⟩
    have hidx' : idx < items₂.length := by
      rw [List.length_map, List.length_finRange, hlen_ent, ← htags]; exact hidx
    refine ⟨idx, by rw [hlen₃]; exact hidx', ?_⟩
    have hs := (hspec₃ idx hidx').1
    simpa [items₂, hEq] using hs
  let repP : LeafKey IVar HVar → AtomPerm Atom := fun k ↦
    if h : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k then
      (items₃[Classical.choose h]'(Classical.choose (Classical.choose_spec h))).2.1
    else 1
  let repV : LeafKey IVar HVar → Var IVar HVar := fun k ↦
    if h : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k then
      (items₃[Classical.choose h]'(Classical.choose (Classical.choose_spec h))).2.2
    else .hvar X
  have hrep_spec : ∀ k (h : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k),
      AtomPerm.IsBasedOn A (repP k) ∧
      ∃ e ∈ st₃.S, e.var = repV k ∧
        AlphaEqHedge Δ (permActHedge (repP k) (baseL k)) e.lhs ∧
        AlphaEqHedge Δ (permActHedge (repP k) (baseR k)) e.rhs := by
    intro k h
    let idx := Classical.choose h
    have hidx : idx < items₃.length := Classical.choose (Classical.choose_spec h)
    have hEq : items₃[idx].1 = k := Classical.choose_spec (Classical.choose_spec h)
    have hidx2 : idx < items₂.length := by rw [← hlen₃]; exact hidx
    rcases hspec₃ idx hidx2 with ⟨_, _, _, hπA, e, heS, hev, hL, hR⟩
    simp only [repP, repV, h, ↓reduceDIte]
    exact ⟨hπA, e, heS, hev, by rwa [hEq] at hL, by rwa [hEq] at hR⟩
  -- For every key in items₃, if baseL k and baseR k are single terms, repV k is an ivar
  have hrep_ivar : ∀ k (h : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k),
      (∃ u₁, baseL k = [.term u₁]) → (∃ u₂, baseR k = [.term u₂]) →
      ∃ x, repV k = .ivar x := by
    intro k h ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    rcases hrep_spec k h with ⟨_, e, heS, hev, hL, hR⟩
    rw [hu₁, permActHedge_cons, permActElem_term, permActHedge_nil] at hL
    rw [hu₂, permActHedge_cons, permActElem_term, permActHedge_nil] at hR
    have heL : ∃ t₁, e.lhs = [.term t₁] := by
      rcases heL_eq : e.lhs with _ | ⟨r₁, rs₁⟩
      · rw [heL_eq] at hL; simp at hL
      · rw [heL_eq, alphaEqHedge_cons_cons] at hL
        have hrs : rs₁ = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length hL.2).symm
        subst hrs
        cases r₁ with | hvar _ _ => simp at hL | term t₁ => exact ⟨t₁, rfl⟩
    have heR : ∃ t₂, e.rhs = [.term t₂] := by
      rcases heR_eq : e.rhs with _ | ⟨r₂, rs₂⟩
      · rw [heR_eq] at hR; simp at hR
      · rw [heR_eq, alphaEqHedge_cons_cons] at hR
        have hrs : rs₂ = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length hR.2).symm
        subst hrs
        cases r₂ with | hvar _ _ => simp at hR | term t₂ => exact ⟨t₂, rfl⟩
    rcases hnar₃ e heS heL heR with ⟨x, hx⟩
    exact ⟨x, hev.symm.trans hx⟩
  -- For every x ∈ varsHedge G.term, Plan.buildHedge (pIV x) ... produces a single term
  have hIV_term : ∀ x, Var.ivar x ∈ varsHedge G.term →
      let vs := (List.finRange (lsIV x).length).map fun k ↦
        ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))
      Plan.WellTyped (pIV x) vs ∧
        ∃ t : Term Atom Func IVar HVar, Plan.buildHedge (pIV x) vs = [.term t] := by
    intro x hx
    dsimp only
    let vs := (List.finRange (lsIV x).length).map fun k ↦
      ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))
    have hres := Plan.valid_wellTyped_and_term (hvIV x) (vs := vs) (by simp [vs])
      (fun k hk hu₁ hu₂ ↦ by
        have hhas := hhas_key (Sum.inl (x, k)) (hcovIV x hx k hk)
        have hb := hbaseIV x k hk
        simpa [vs] using hrep_ivar _ hhas (by simpa [hb.1] using hu₁) (by simpa [hb.2] using hu₂))
    exact ⟨hres.1, hres.2 ⟨_, rfl⟩ ⟨_, rfl⟩⟩
  -- Build matching substitution γ with finite domain
  let activeVars : Finset (Var IVar HVar) := varsHedge G.term ∪ FreshCtx.vars G.ctx
  let γ : Subst Atom Func IVar HVar :=
    { ivarMap := fun x ↦
        if hx : Var.ivar x ∈ varsHedge G.term then
          Classical.choose (hIV_term x hx).2
        else if hne : G.ctx.Nonempty then
          if Var.ivar x ∈ FreshCtx.vars G.ctx then
            .abs (Classical.choose hne).1 (.atom (Classical.choose hne).1)
          else .ivar 1 x
        else .ivar 1 x
      hvarMap := fun W ↦
        if Var.hvar W ∈ varsHedge G.term then
          Plan.buildHedgeList (psHV W)
            ((List.finRange (psHV W).length).flatMap fun j ↦
              (List.finRange ((lssHV W)[j.1]'(Nat.lt_of_lt_of_eq j.2 (hlssHV W).symm)).length).map
                fun k ↦
                ((repP (Sum.inr (W, j.1, k.1)))⁻¹, repV (Sum.inr (W, j.1, k.1))))
        else if Var.hvar W ∈ FreshCtx.vars G.ctx then []
        else [.hvar 1 W]
      finDomIVar := by
        refine (activeVars.preimage Var.ivar
          (fun _ _ _ _ h ↦ Var.ivar.inj h)).finite_toSet.subset ?_
        intro x hx
        simp only [Set.mem_ofPred_eq, ne_eq] at hx
        by_contra hnot
        have h1 : Var.ivar x ∉ varsHedge G.term := fun h ↦
          hnot (Finset.mem_preimage.mpr (Finset.mem_union_left _ h))
        have h2 : Var.ivar x ∉ FreshCtx.vars G.ctx := fun h ↦
          hnot (Finset.mem_preimage.mpr (Finset.mem_union_right _ h))
        apply hx
        simp [h1, h2]
      finDomHVar := by
        refine (activeVars.preimage Var.hvar
          (fun _ _ _ _ h ↦ Var.hvar.inj h)).finite_toSet.subset ?_
        intro W hW
        simp only [Set.mem_ofPred_eq, ne_eq] at hW
        by_contra hnot
        have h1 : Var.hvar W ∉ varsHedge G.term := fun h ↦
          hnot (Finset.mem_preimage.mpr (Finset.mem_union_left _ h))
        have h2 : Var.hvar W ∉ FreshCtx.vars G.ctx := fun h ↦
          hnot (Finset.mem_preimage.mpr (Finset.mem_union_right _ h))
        apply hW
        simp [h1, h2] }
  -- Express st₃.subst.hvarMap X via Plan.buildHedgeList subs
  have hX_st₁ : σ₁_st.hvarMap X = Plan.buildHedgeList subs (entries.map fun e ↦ (1, e.var)) := by
    simpa [hσ₁] using hθ₁X
  have hX_st₂ : Plan.WellTypedList subs (entries.map fun e ↦ (1, f₂ e.var)) ∧
      st₂.subst.hvarMap X = Plan.buildHedgeList subs (entries.map fun e ↦ (1, f₂ e.var)) := by
    have h := (Plan.buildHedge_apply_susp θ₂ (fun _ ↦ 1) f₂).2 subs _ hwt₁
      (fun x _ ↦ hθ₂ x.2)
    have hmap_eq : (entries.map fun e ↦ ((1 : AtomPerm Atom), e.var)).map
        (fun x ↦ (x.1 * 1, f₂ x.2)) = entries.map fun e ↦ (1, f₂ e.var) := by
      simp [List.map_map]
    rw [hmap_eq] at h
    exact ⟨h.1, by rw [hσ₂, Subst.comp_hvarMap, hX_st₁]; exact h.2⟩
  have hX_st₃ : Plan.WellTypedList subs (entries.map fun e ↦ (ρ₃ (f₂ e.var), w₃ (f₂ e.var))) ∧
      st₃.subst.hvarMap X =
        Plan.buildHedgeList subs (entries.map fun e ↦ (ρ₃ (f₂ e.var), w₃ (f₂ e.var))) := by
    have h := (Plan.buildHedge_apply_susp θ₃ ρ₃ w₃).2 subs _ hX_st₂.1 (fun x _ ↦ hθ₃ x.2)
    have hmap_eq : (entries.map fun e ↦ ((1 : AtomPerm Atom), f₂ e.var)).map
        (fun x ↦ (x.1 * ρ₃ x.2, w₃ x.2)) =
        entries.map fun e ↦ (ρ₃ (f₂ e.var), w₃ (f₂ e.var)) := by
      simp [List.map_map]
    rw [hmap_eq] at h
    exact ⟨h.1, by rw [hσ₃, Subst.comp_hvarMap, hX_st₂.2]; exact h.2⟩
  -- Express γ.applyHedge G.term via Plan.buildHedgeList subs
  have hγ_hedge : Plan.buildHedgeList subs (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
      γ.applyHedge G.term := by
    apply hbuild γ repP repV
    · intro x hx
      simp only [γ, hx, ↓reduceDIte]
      exact (Classical.choose_spec (hIV_term x hx).2).symm
    · intro W hW
      simp [γ, hW]
  -- Show Plan.WellTypedList subs on γ's leaf suspensions
  have hwt_γ : Plan.WellTypedList subs (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) := by
    have hlist : ∀ (subs' : List (Plan Atom Func))
        (lss' : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
        (vs' : List (AtomPerm Atom × Var IVar HVar)),
        (hll : lss'.length = subs'.length) →
        (hvl : vs'.length = (lss'.flatMap id).length) →
        (∀ i (hi : i < subs'.length),
          (lss'[i]'(by rw [hll]; exact hi)).length = subs'[i].leafCount ∧
          ∀ ws : List (AtomPerm Atom × Var IVar HVar),
            (hws : ws.length = (lss'[i]'(by rw [hll]; exact hi)).length) →
            (∀ k (hk : k < (lss'[i]'(by rw [hll]; exact hi)).length),
              (∃ u₁, (lss'[i]'(by rw [hll]; exact hi))[k].1 = [.term u₁]) →
              (∃ u₂, (lss'[i]'(by rw [hll]; exact hi))[k].2 = [.term u₂]) →
              ∃ x, (ws[k]'(by rw [hws]; exact hk)).2 = .ivar x) →
            Plan.WellTyped subs'[i] ws) →
        (∀ k (hk : k < (lss'.flatMap id).length),
          (∃ u₁, (lss'.flatMap id)[k].1 = [.term u₁]) →
          (∃ u₂, (lss'.flatMap id)[k].2 = [.term u₂]) →
          ∃ x, (vs'[k]'(by rw [hvl]; exact hk)).2 = .ivar x) →
        Plan.WellTypedList subs' vs' := by
      intro subs'
      induction subs' with
      | nil => intro _ _ _ _ _ _; exact Plan.wellTypedList_nil _
      | cons hd tl iht =>
        intro lss' vs' hll hvl hstep hiv
        rcases lss' with _ | ⟨ls0, lst⟩; · simp at hll
        have h0 := hstep 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        have hvl' : vs'.length = ls0.length + (lst.flatMap id).length := by
          simpa [List.flatMap_cons, List.length_append] using hvl
        have htake_len : (vs'.take hd.leafCount).length = ls0.length := by
          rw [List.length_take]; omega
        have hdrop_len : (vs'.drop hd.leafCount).length = (lst.flatMap id).length := by
          rw [List.length_drop]; omega
        rw [Plan.wellTypedList_cons_iff]
        refine ⟨h0.2 (vs'.take hd.leafCount) htake_len (fun k hk hu₁ hu₂ ↦ ?_),
          iht lst (vs'.drop hd.leafCount) (by simpa using hll) hdrop_len
            (fun i hi ↦ hstep (i + 1) (Nat.add_lt_add_right hi 1))
            (fun k hk hu₁ hu₂ ↦ ?_)⟩
        · have hk' : k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[k] = ls0[k] := by
            simpa only [List.flatMap_cons, id_eq] using List.getElem_append_left hk
          have heq_vs : (vs'.take hd.leafCount)[k]'(by rw [htake_len]; exact hk) =
              vs'[k]'(by rw [hvl]; exact hk') := List.getElem_take
          rw [heq_vs]
          exact hiv k hk' (by rw [heq_ls]; exact hu₁) (by rw [heq_ls]; exact hu₂)
        · have hk' : ls0.length + k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[ls0.length + k] = (lst.flatMap id)[k] := by
            simpa only [List.flatMap_cons, id_eq, Nat.add_sub_cancel_left] using
              List.getElem_append_right (as := ls0) (bs := lst.flatMap id)
                (i := ls0.length + k) (Nat.le_add_right _ _)
          have heq_vs : (vs'.drop hd.leafCount)[k]'(by rw [hdrop_len]; exact hk) =
              vs'[ls0.length + k]'(by rw [hvl]; exact hk') := by
            rw [List.getElem_drop]; congr 1; exact congrArg (· + k) h0.1.symm
          rw [heq_vs]
          exact hiv (ls0.length + k) hk' (by rw [heq_ls]; exact hu₁) (by rw [heq_ls]; exact hu₂)
    apply hlist subs lss _ hlss (by simp [htags])
      (fun i hi ↦ ⟨(hsub i hi).length_eq, fun ws hws hiv' ↦
        (Plan.valid_wellTyped_and_term (hsub i hi) hws hiv').1⟩)
    intro k hk ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    have hk_tg : k < tags.length := by rw [htags]; exact hk
    have hhas := hhas_key tags[k].1 ⟨k, hk_tg, rfl⟩
    rcases hleaf k hk with ⟨_, hL, hR⟩
    have hbL : ∃ s₁, baseL tags[k].1 = [.term s₁] := by
      rcases hbl_eq : baseL tags[k].1 with _ | ⟨r₁, rs₁⟩
      · rw [hbl_eq, permActHedge_nil, hu₁] at hL; simp at hL
      · rw [hbl_eq, permActHedge_cons, hu₁, alphaEqHedge_cons_cons] at hL
        have hrs : rs₁ = [] := by have h := alphaEqHedge_length hL.2; simpa using h
        subst hrs
        cases r₁ with | hvar _ _ => simp at hL | term s₁ => exact ⟨s₁, rfl⟩
    have hbR : ∃ s₂, baseR tags[k].1 = [.term s₂] := by
      rcases hbr_eq : baseR tags[k].1 with _ | ⟨r₂, rs₂⟩
      · rw [hbr_eq, permActHedge_nil, hu₂] at hR; simp at hR
      · rw [hbr_eq, permActHedge_cons, hu₂, alphaEqHedge_cons_cons] at hR
        have hrs : rs₂ = [] := by have h := alphaEqHedge_length hR.2; simpa using h
        subst hrs
        cases r₂ with | hvar _ _ => simp at hR | term s₂ => exact ⟨s₂, rfl⟩
    simpa [List.getElem_map] using hrep_ivar tags[k].1 hhas hbL hbR
  -- Prove MoreGeneral G ⟨st₃.ctx, st₃.subst.hvarMap X⟩ via γ
  have hsum_subs : (lss.flatMap id).length = (subs.map Plan.leafCount).sum := by
    rw [List.length_flatMap]
    congr 1
    apply List.ext_getElem (by simp [hlss])
    intro i h1i h2i
    simp only [List.getElem_map, id_eq]
    exact (hsub i (by simpa using h2i)).length_eq
  have hmg_mid : MoreGeneral G ⟨st₃.ctx, st₃.subst.hvarMap X⟩ := by
    rw [moreGeneral_iff]
    refine ⟨γ, ?_, ?_⟩
    · -- Freshness preservation: ∀ p ∈ G.ctx, FreshHedge st₃.ctx p.1 (γ.applyVar p.2)
      intro ⟨a, v⟩ hp
      have haA : a ∈ A := (FreshCtx.isBasedOn_iff.mp hΓG_A) (a, v) hp
      have hfr1_v : FreshHedge Δ a (σ₁.applyVar v) := hfr1 (a, v) hp
      have hfr2_v : FreshHedge Δ a (σ₂.applyVar v) := hfr2 (a, v) hp
      have hleaf_ctx : ∀ (k : LeafKey IVar HVar)
          (h : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k),
          ∀ b ∈ A, FreshHedge Δ b (baseL k) → FreshHedge Δ b (baseR k) →
          (AtomPerm.apply (repP k) b, repV k) ∈ st₃.ctx := by
        intro k h b hbA hfL hfR
        rcases hrep_spec k h with ⟨hπA, e, heS, hev, hL, hR⟩
        have hb'A : AtomPerm.apply (repP k) b ∈ A := atomPerm_apply_mem_of_isBasedOn hπA hbA
        have hfL' : FreshHedge Δ (AtomPerm.apply (repP k) b) e.lhs :=
          (freshHedge_iff_of_alphaEq hL _).mp ((freshHedge_permAct Δ (repP k) b _).mpr hfL)
        have hfR' : FreshHedge Δ (AtomPerm.apply (repP k) b) e.rhs :=
          (freshHedge_iff_of_alphaEq hR _).mp ((freshHedge_permAct Δ (repP k) b _).mpr hfR)
        rw [← hev]
        exact hsol₃ e heS _ hb'A hfL' hfR'
      cases v with
      | ivar x =>
        rw [Subst.applyVar_ivar]
        by_cases hx : Var.ivar x ∈ varsHedge G.term
        · have hγx : [HedgeElem.term (γ.ivarMap x)] = Plan.buildHedge (pIV x)
              ((List.finRange (lsIV x).length).map fun k ↦
                ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))) := by
            simp only [γ, hx, ↓reduceDIte]
            exact (Classical.choose_spec (hIV_term x hx).2).symm
          rw [hγx]
          apply Plan.valid_fresh (hvIV x) (by simp) (hIV_term x hx).1 _ haA
            (by simpa using hfr1_v) (by simpa using hfr2_v)
          intro k hk b hbA hfL hfR
          have hhas := hhas_key (Sum.inl (x, k)) (hcovIV x hx k hk)
          have hb := hbaseIV x k hk
          simpa using hleaf_ctx _ hhas b hbA (by simpa [hb.1] using hfL) (by simpa [hb.2] using hfR)
        · have hne : G.ctx.Nonempty := ⟨(a, .ivar x), hp⟩
          have hxC : Var.ivar x ∈ FreshCtx.vars G.ctx :=
            FreshCtx.mem_vars_iff.mpr ⟨(a, .ivar x), hp, rfl⟩
          simp only [γ, hx, ↓reduceDIte, hne, hxC, ↓reduceIte, freshHedge_cons, freshElem_term,
            freshHedge_nil, and_true]
          by_cases ha0 : a = (Classical.choose hne).1
          · rw [ha0]; exact freshTerm_abs_self _ _ _
          · exact (freshTerm_abs _ _ _ _).mpr (Or.inr ((freshTerm_atom _ _ _).mpr ha0))
      | hvar W =>
        rw [Subst.applyVar_hvar]
        by_cases hW : Var.hvar W ∈ varsHedge G.term
        · simp only [γ, hW, ↓reduceIte]
          have hfr_list : ∀ (js : List (Fin (psHV W).length)),
              FreshHedge Δ a (js.flatMap fun j ↦
                ((prsHV W)[j.1]'(by rw [hlenHV]; exact j.2)).1) →
              FreshHedge Δ a (js.flatMap fun j ↦
                ((prsHV W)[j.1]'(by rw [hlenHV]; exact j.2)).2) →
              FreshHedge st₃.ctx a (Plan.buildHedgeList (js.map fun j ↦ (psHV W)[j.1])
                (js.flatMap fun j ↦
                  (List.finRange ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length).map fun k ↦
                    ((repP (Sum.inr (W, j.1, k.1)))⁻¹, repV (Sum.inr (W, j.1, k.1))))) := by
            intro js
            induction js with
            | nil => intro _ _; simp
            | cons j jst ihj =>
              intro h1j h2j
              simp only [List.flatMap_cons, freshHedge_append] at h1j h2j
              simp only [List.map_cons, List.flatMap_cons, Plan.buildHedgeList_cons,
                freshHedge_append]
              have hlenj :
                  ((List.finRange ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length).map fun k ↦
                    ((repP (Sum.inr (W, j.1, k.1)))⁻¹, repV (Sum.inr (W, j.1, k.1)))).length =
                    (psHV W)[j.1].leafCount := by
                rw [List.length_map, List.length_finRange, (hvHV W j.1 j.2).length_eq]
              rw [← hlenj, List.take_left, List.drop_left]
              refine ⟨?_, ihj h1j.2 h2j.2⟩
              let vsj := (List.finRange ((lssHV W)[j.1]'(by rw [hlssHV]; exact j.2)).length).map
                fun k ↦ ((repP (Sum.inr (W, j.1, k.1)))⁻¹, repV (Sum.inr (W, j.1, k.1)))
              have hwtj : Plan.WellTyped (psHV W)[j.1] vsj :=
                (Plan.valid_wellTyped_and_term (hvHV W j.1 j.2) (vs := vsj) (by simp [vsj])
                  (fun k hk hu₁ hu₂ ↦ by
                    have hhas := hhas_key (Sum.inr (W, j.1, k)) (hcovHV W hW j.1 j.2 k hk)
                    have hb := hbaseHV W j.1 j.2 k hk
                    simpa [vsj] using hrep_ivar _ hhas (by simpa [hb.1] using hu₁)
                      (by simpa [hb.2] using hu₂))).1
              apply Plan.valid_fresh (hvHV W j.1 j.2) (vs := vsj) (by simp [vsj]) hwtj _ haA
                h1j.1 h2j.1
              intro k hk b hbA hfL hfR
              have hhas := hhas_key (Sum.inr (W, j.1, k)) (hcovHV W hW j.1 j.2 k hk)
              have hb := hbaseHV W j.1 j.2 k hk
              simpa [vsj] using hleaf_ctx _ hhas b hbA (by simpa [hb.1] using hfL)
                (by simpa [hb.2] using hfR)
          have hmap_id :
              (List.finRange (psHV W).length).map (fun j ↦ (psHV W)[j.1]) = psHV W := by
            apply List.ext_getElem (by simp); intro i h1 h2; simp
          have hflat_L : ((List.finRange (psHV W).length).flatMap fun j ↦
              ((prsHV W)[j.1]'(by rw [hlenHV]; exact j.2)).1) = σ₁.hvarMap W := by
            rw [← splitPairs_flatMap_fst (σ₁.hvarMap W) (σ₂.hvarMap W)]
            change ((List.finRange (psHV W).length).flatMap fun j ↦
              ((prsHV W)[j.1]'(by rw [hlenHV]; exact j.2)).1) = (prsHV W).flatMap Prod.fst
            have h1 : (List.finRange (psHV W).length).map
                (fun j ↦ (prsHV W)[j.1]'(by rw [hlenHV]; exact j.2)) = prsHV W := by
              apply List.ext_getElem (by simp [hlenHV]); intro i h1 h2; simp
            conv_rhs => rw [← h1]
            rw [List.flatMap_map]
          have hflat_R : ((List.finRange (psHV W).length).flatMap fun j ↦
              ((prsHV W)[j.1]'(by rw [hlenHV]; exact j.2)).2) = σ₂.hvarMap W := by
            rw [← splitPairs_flatMap_snd (σ₁.hvarMap W) (σ₂.hvarMap W)]
            change ((List.finRange (psHV W).length).flatMap fun j ↦
              ((prsHV W)[j.1]'(by rw [hlenHV]; exact j.2)).2) = (prsHV W).flatMap Prod.snd
            have h1 : (List.finRange (psHV W).length).map
                (fun j ↦ (prsHV W)[j.1]'(by rw [hlenHV]; exact j.2)) = prsHV W := by
              apply List.ext_getElem (by simp [hlenHV]); intro i h1 h2; simp
            conv_rhs => rw [← h1]
            rw [List.flatMap_map]
          have hres := hfr_list (List.finRange (psHV W).length)
            (by simpa [hflat_L] using hfr1_v) (by simpa [hflat_R] using hfr2_v)
          rwa [hmap_id] at hres
        · have hWC : Var.hvar W ∈ FreshCtx.vars G.ctx :=
            FreshCtx.mem_vars_iff.mpr ⟨(a, .hvar W), hp, rfl⟩
          simp [γ, hW, hWC]
    · -- α-equivalence: AlphaEqHedge st₃.ctx (γ.applyHedge G.term) (st₃.subst.hvarMap X)
      rw [← hγ_hedge, hX_st₃.2]
      apply Plan.buildHedge_alphaEq.2 subs _ _ (by rw [List.length_map, htags, hsum_subs])
        (by rw [List.length_map, hlen_ent, hsum_subs]) hwt_γ hX_st₃.1
      intro k hk
      have hk_ls : k < (lss.flatMap id).length := by rw [hsum_subs]; exact hk
      have hk_tg : k < tags.length := by rw [htags]; exact hk_ls
      have hk_ent : k < entries.length := by rw [hlen_ent]; exact hk_ls
      have hk_it2 : k < items₂.length := by simp [items₂, hk_ent]
      have hk_it3 : k < items₃.length := by rw [hlen₃]; exact hk_it2
      rcases hspec₃ k hk_it2 with ⟨hkey_k, hw_k, hmul_k, hπkA, ek, hekS, hekv, hLk, hRk⟩
      have hit2_k : items₂[k] = (tags[k].1, tags[k].2, f₂ entries[k].var) := by simp [items₂]
      simp only [hit2_k] at hkey_k hw_k hmul_k
      have hhas : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = tags[k].1 :=
        ⟨k, hk_it3, hkey_k⟩
      let idx₀ := Classical.choose hhas
      have hidx₀ : idx₀ < items₃.length := Classical.choose (Classical.choose_spec hhas)
      have hEq₀ : items₃[idx₀].1 = tags[k].1 := Classical.choose_spec (Classical.choose_spec hhas)
      have hv_eq : repV tags[k].1 = w₃ (f₂ entries[k].var) := by
        simp only [repV, hhas, ↓reduceDIte]
        rw [← hw_k]
        exact huniq₃ idx₀ k hidx₀ hk_it3 (hEq₀.trans hkey_k.symm)
      rcases hrep_spec tags[k].1 hhas with ⟨hπ0A, e0, he0S, he0v, hL0, hR0⟩
      have he_eq : e0 = ek :=
        hinv₃.uniqueVars e0 (State.mem_allAUPs_iff.mpr (Or.inr he0S)) ek
          (State.mem_allAUPs_iff.mpr (Or.inr hekS))
          (he0v.trans (hv_eq.trans (hw_k.symm.trans hekv.symm)))
      subst he_eq
      -- Every atom in the disagreement set of the two leaf permutations is fresh for e0 in st₃.ctx
      have hds_ok : ∀ d ∈ AtomPerm.ds (tags[k].2 * (repP tags[k].1)⁻¹) (ρ₃ (f₂ entries[k].var)),
          (d, repV tags[k].1) ∈ st₃.ctx := by
        intro d hd
        let ρ_sym : AtomPerm Atom := items₃[k].2.1 * (repP tags[k].1)⁻¹
        have hρ_symA : AtomPerm.IsBasedOn A ρ_sym :=
          AtomPerm.isBasedOn_mul hπkA (AtomPerm.isBasedOn_inv hπ0A)
        have hd_supp : d ∈ AtomPerm.supp ρ_sym := by
          rw [AtomPerm.mem_ds] at hd
          rw [AtomPerm.mem_supp]
          intro hfix
          apply hd
          have h1 : AtomPerm.apply (repP tags[k].1)⁻¹ d = AtomPerm.apply items₃[k].2.1⁻¹ d := by
            have := congrArg (AtomPerm.apply items₃[k].2.1⁻¹) hfix
            simpa [ρ_sym] using this
          have h2 : ρ₃ (f₂ entries[k].var) = tags[k].2 * items₃[k].2.1⁻¹ := by
            rw [← hmul_k, mul_inv_cancel_right]
          rw [h2, AtomPerm.apply_mul, AtomPerm.apply_mul, h1]
        have hdA : d ∈ A := (AtomPerm.isBasedOn_iff.mp hρ_symA) hd_supp
        have hsymL : AlphaEqHedge Δ (permActHedge ρ_sym e0.lhs) e0.lhs := by
          have h1 := (alphaEqHedge_permAct Δ (repP tags[k].1)⁻¹ _ _).mpr (alphaEqHedge_symm hL0)
          have h2 := (alphaEqHedge_permAct Δ items₃[k].2.1 _ _).mpr
            (by simpa [← permActHedge_mul] using h1)
          rw [← permActHedge_mul] at h2
          exact alphaEqHedge_trans h2 (by rwa [hkey_k] at hLk)
        have hsymR : AlphaEqHedge Δ (permActHedge ρ_sym e0.rhs) e0.rhs := by
          have h1 := (alphaEqHedge_permAct Δ (repP tags[k].1)⁻¹ _ _).mpr (alphaEqHedge_symm hR0)
          have h2 := (alphaEqHedge_permAct Δ items₃[k].2.1 _ _).mpr
            (by simpa [← permActHedge_mul] using h1)
          rw [← permActHedge_mul] at h2
          exact alphaEqHedge_trans h2 (by rwa [hkey_k] at hRk)
        rw [← he0v]
        exact hsol₃ e0 he0S d hdA (freshHedge_of_alphaEq_permAct hsymL hd_supp)
          (freshHedge_of_alphaEq_permAct hsymR hd_supp)
      simp only [List.getElem_map]
      rw [← hv_eq]
      cases hv0 : repV tags[k].1 with
      | ivar x =>
        rw [hv0] at hds_ok
        simp only [Hedge.ofVar_ivar, alphaEqHedge_cons_cons, alphaEqElem_term_term,
          alphaEqTerm_ivar_ivar, alphaEqHedge_nil_nil, and_true, true_and]
        exact hds_ok
      | hvar Z =>
        rw [hv0] at hds_ok
        simp only [Hedge.ofVar_hvar, alphaEqHedge_cons_cons, alphaEqElem_hvar_hvar,
          alphaEqHedge_nil_nil, and_true, true_and]
        exact hds_ok
  -- Phase 3: Reach a final state from st₃ while preserving ⪯
  rcases vnau_reach_final_from_empty_P (X := X) st₃ hP₃ with
    ⟨st_fin, hstar_fin, hP_fin, hfin, hmg_fin⟩
  have hstar_all : VNAUDerivStar A Δ (State.init X l r) st_fin := by
    rw [hinit_eq]
    exact ((hstar₁.trans hstar₂).trans hstar₃).trans hstar_fin
  have hplus : VNAUDerivPlus A Δ (State.init X l r) st_fin := by
    cases hstar_all using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have : (State.init X l r).P = ∅ := hP_fin
      simp at this
    | head hstep hrest => exact Relation.TransGen.head' hstep hrest
  refine ⟨st_fin.S, st_fin.ctx, st_fin.subst, ?_, ?_, moreGeneral_trans hmg_mid hmg_fin⟩
  · rcases st_fin with ⟨P_f, S_f, Γ_f, σ_f⟩
    simp only at hP_fin; subst hP_fin; exact hplus
  · rcases st_fin with ⟨P_f, S_f, Γ_f, σ_f⟩
    simp only at hP_fin; subst hP_fin; exact hfin

end Completeness

end Papers.arxiv_2509_25023
