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

public import Papers.arxiv_2509_25023.RigidCompletenessExec

/-!
# Completeness of Rigid Variadic Nominal Anti-Unification (`VNAU_R`, Section 5)

This module formalizes **Completeness of `VNAU_R`** (Section 5 of Baumgartner and Kutsia,
`arXiv:2509.25023`): given any equivariant rigidity function `R` (in particular `rlcs`), `A`-based
hedges `l, r`, an `A`-based freshness context `Δ`, a fresh hedge variable `X`, and any `A`-based
`R`-generalization `G` of `⟨Δ, l⟩` and `⟨Δ, r⟩` (Definition 3), there exists a `VNAU_R` derivation
from `{X : l ≜ r}; ∅; ∅; id` to a final state `∅; S; Γ; σ` such that `G ⪯ ⟨Γ, Xσ⟩`.

## Main results

- `vnaur_completeness`: completeness of `VNAU_R` for any equivariant rigidity function `R`.
- `vnaur_completeness_rlcs`: completeness of `VNAU_R` specialized to `rlcs`.
-/

public section

namespace Papers.arxiv_2509_25023

section RigidCompleteness

variable {Atom Func IVar HVar : Type*}

/-! ### Guided `PlanR` construction from `IsRAlignedWith` -/

private abbrev LeafKeyR (IVar HVar : Type*) := (IVar × ℕ) ⊕ (HVar × ℕ)

private theorem atomsHedge_splitByRigid_subset [DecidableEq Atom]
    (w : Hedge Atom Func IVar HVar) (m : ℕ) (hm : m < (splitByRigid w).length) :
    atomsHedge (splitByRigid w)[m] ⊆ atomsHedge w := by
  have hfm : ∀ (ls : List (Hedge Atom Func IVar HVar)) (u : Hedge Atom Func IVar HVar),
      u ∈ ls → atomsHedge u ⊆ atomsHedge (ls.flatMap id) := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro u hu
      simp only [List.flatMap_cons, id_eq, atomsHedge_append]
      rcases List.mem_cons.mp hu with rfl | htl
      · exact Finset.subset_union_left
      · exact (ih u htl).trans Finset.subset_union_right
  have := hfm (splitByRigid w) (splitByRigid w)[m] (List.getElem_mem hm)
  rwa [splitByRigid_flatMap] at this

private theorem varsHedge_splitByRigid_subset [DecidableEq IVar] [DecidableEq HVar]
    (w : Hedge Atom Func IVar HVar) (m : ℕ) (hm : m < (splitByRigid w).length) :
    varsHedge (splitByRigid w)[m] ⊆ varsHedge w := by
  have hfm : ∀ (ls : List (Hedge Atom Func IVar HVar)) (u : Hedge Atom Func IVar HVar),
      u ∈ ls → varsHedge u ⊆ varsHedge (ls.flatMap id) := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro u hu
      simp only [List.flatMap_cons, id_eq, varsHedge_append]
      rcases List.mem_cons.mp hu with rfl | htl
      · exact Finset.subset_union_left
      · exact (ih u htl).trans Finset.subset_union_right
  have := hfm (splitByRigid w) (splitByRigid w)[m] (List.getElem_mem hm)
  rwa [splitByRigid_flatMap] at this

private theorem mem_varsHedge_splitByRigid [DecidableEq IVar] [DecidableEq HVar]
    (w : Hedge Atom Func IVar HVar) {v : Var IVar HVar} (hv : v ∈ varsHedge w) :
    ∃ m, ∃ (hm : m < (splitByRigid w).length), v ∈ varsHedge (splitByRigid w)[m] := by
  have hfm : ∀ (ls : List (Hedge Atom Func IVar HVar)),
      v ∈ varsHedge (ls.flatMap id) → ∃ u ∈ ls, v ∈ varsHedge u := by
    intro ls
    induction ls with
    | nil => intro h; simp at h
    | cons a rest ih =>
      intro h
      simp only [List.flatMap_cons, id_eq, varsHedge_append, Finset.mem_union] at h
      rcases h with ha | hr
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · rcases ih hr with ⟨u, hu, hvu⟩
        exact ⟨u, List.mem_cons_of_mem _ hu, hvu⟩
  rw [← splitByRigid_flatMap w] at hv
  rcases hfm (splitByRigid w) hv with ⟨u, hu, hvu⟩
  rcases List.getElem_of_mem hu with ⟨m, hm, rfl⟩
  exact ⟨m, hm, hvu⟩

private theorem list_len_one_flatMap_eq {α : Type*} (l : List (List α)) (hl : l.length = 1) :
    l[0]'(by omega) = l.flatMap id := by
  rcases l with _ | ⟨a, rest⟩
  · simp at hl
  · have hr : rest = [] := by simpa using hl
    subst hr; simp

private theorem list_len_three_flatMap_eq {α : Type*} (l : List (List α)) (hl : l.length = 3) :
    l.flatMap id = l[0]'(by omega) ++ l[1]'(by omega) ++ l[2]'(by omega) := by
  match l with
  | [a, b, c] => simp [List.append_assoc]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hl

private theorem exists_lists_of_forall_fin {α β γ : Type*} {n : ℕ}
    {P : Fin n → α → β → γ → Prop}
    (h : ∀ m : Fin n, ∃ a b c, P m a b c) :
    ∃ (as : List α) (bs : List β) (cs : List γ)
      (_ : as.length = n) (_ : bs.length = n) (_ : cs.length = n),
      ∀ m (hm : m < n),
        P ⟨m, hm⟩ (as[m]'(by omega)) (bs[m]'(by omega)) (cs[m]'(by omega)) := by
  classical
  let fa : Fin n → α := fun m ↦ Classical.choose (h m)
  let fb : Fin n → β := fun m ↦ Classical.choose (Classical.choose_spec (h m))
  let fc : Fin n → γ := fun m ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (h m)))
  refine ⟨(List.finRange n).map fa, (List.finRange n).map fb, (List.finRange n).map fc,
    by simp, by simp, by simp, fun m hm ↦ ?_⟩
  simp only [List.getElem_map, List.getElem_finRange]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h ⟨m, hm⟩)))

private theorem combineDecRPieces [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    (pIV : IVar → PlanR Atom Func)
    (lsIV : IVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
    (pHV : HVar → PlanR Atom Func)
    (lsHV : HVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
    (baseL baseR : LeafKeyR IVar HVar → Hedge Atom Func IVar HVar)
    {s q w : Hedge Atom Func IVar HVar} {al : List (ℕ × ℕ)}
    (hsing : ¬ (s.length = 1 ∧ q.length = 1))
    (hal_mem : al ∈ R.aligns (hseq s) (hseq q)) (hal_nil : al ≠ [])
    (hsp_len : (splitByRigid w).length = 2 * al.length + 1)
    (hpiece_plan : ∀ m : Fin (2 * al.length + 1),
      ∃ (p : PlanR Atom Func)
        (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
        (tags : List (LeafKeyR IVar HVar × AtomPerm Atom))
        (htags : tags.length = ls.length),
        PlanR.Valid A R Δ p
          ((alignPieces al s q)[m.1]'(by rw [alignPieces_length]; exact m.2)).1
          ((alignPieces al s q)[m.1]'(by rw [alignPieces_length]; exact m.2)).2 ls ∧
        (∀ j (hj' : j < ls.length),
          AtomPerm.IsBasedOn A (tags[j]'(by omega)).2 ∧
          AlphaEqHedge Δ (permActHedge (tags[j]'(by omega)).2
            (baseL (tags[j]'(by omega)).1)) ls[j].1 ∧
          AlphaEqHedge Δ (permActHedge (tags[j]'(by omega)).2
            (baseR (tags[j]'(by omega)).1)) ls[j].2) ∧
        (∀ x, Var.ivar x ∈ varsHedge ((splitByRigid w)[m.1]'(by omega)) →
          ∀ j < (lsIV x).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inl (x, j)) ∧
        (∀ W, Var.hvar W ∈ varsHedge ((splitByRigid w)[m.1]'(by omega)) →
          ∀ j < (lsHV W).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inr (W, j)) ∧
        (∀ (γ : Subst Atom Func IVar HVar) (repP : LeafKeyR IVar HVar → AtomPerm Atom)
          (repV : LeafKeyR IVar HVar → Var IVar HVar),
          (∀ x, Var.ivar x ∈ varsHedge ((splitByRigid w)[m.1]'(by omega)) →
            PlanR.WellTyped (pIV x) ((List.finRange (lsIV x).length).map fun j ↦
              ((repP (Sum.inl (x, j.1)))⁻¹, repV (Sum.inl (x, j.1)))) ∧
            [HedgeElem.term (γ.ivarMap x)] = PlanR.buildHedge (pIV x)
              ((List.finRange (lsIV x).length).map fun j ↦
                ((repP (Sum.inl (x, j.1)))⁻¹, repV (Sum.inl (x, j.1))))) →
          (∀ W, Var.hvar W ∈ varsHedge ((splitByRigid w)[m.1]'(by omega)) →
            PlanR.WellTyped (pHV W) ((List.finRange (lsHV W).length).map fun j ↦
              ((repP (Sum.inr (W, j.1)))⁻¹, repV (Sum.inr (W, j.1)))) ∧
            γ.hvarMap W = PlanR.buildHedge (pHV W)
              ((List.finRange (lsHV W).length).map fun j ↦
                ((repP (Sum.inr (W, j.1)))⁻¹, repV (Sum.inr (W, j.1))))) →
          PlanR.buildHedge p (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
            γ.applyHedge ((splitByRigid w)[m.1]'(by omega)))) :
    ∃ (p : PlanR Atom Func)
      (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
      (tags : List (LeafKeyR IVar HVar × AtomPerm Atom))
      (htags : tags.length = ls.length),
      PlanR.Valid A R Δ p s q ls ∧
      (∀ k (hk : k < ls.length),
        AtomPerm.IsBasedOn A (tags[k]'(by omega)).2 ∧
        AlphaEqHedge Δ (permActHedge (tags[k]'(by omega)).2
          (baseL (tags[k]'(by omega)).1)) ls[k].1 ∧
        AlphaEqHedge Δ (permActHedge (tags[k]'(by omega)).2
          (baseR (tags[k]'(by omega)).1)) ls[k].2) ∧
      (∀ x, Var.ivar x ∈ varsHedge w → ∀ k < (lsIV x).length,
        ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inl (x, k)) ∧
      (∀ W, Var.hvar W ∈ varsHedge w → ∀ k < (lsHV W).length,
        ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inr (W, k)) ∧
      (∀ (γ : Subst Atom Func IVar HVar) (repP : LeafKeyR IVar HVar → AtomPerm Atom)
        (repV : LeafKeyR IVar HVar → Var IVar HVar),
        (∀ x, Var.ivar x ∈ varsHedge w →
          PlanR.WellTyped (pIV x) ((List.finRange (lsIV x).length).map fun k ↦
            ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))) ∧
          [HedgeElem.term (γ.ivarMap x)] = PlanR.buildHedge (pIV x)
            ((List.finRange (lsIV x).length).map fun k ↦
              ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1))))) →
        (∀ W, Var.hvar W ∈ varsHedge w →
          PlanR.WellTyped (pHV W) ((List.finRange (lsHV W).length).map fun k ↦
            ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1)))) ∧
          γ.hvarMap W = PlanR.buildHedge (pHV W)
            ((List.finRange (lsHV W).length).map fun k ↦
              ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1))))) →
        PlanR.buildHedge p (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
          γ.applyHedge w) := by
  rcases exists_lists_of_forall_fin hpiece_plan with
    ⟨subs, lss, tagss, hsubs_len, hlss_len, htagss_len, hspec⟩
  have hlen_m : ∀ m (hm : m < 2 * al.length + 1),
      (tagss[m]'(by omega)).length = (lss[m]'(by omega)).length :=
    fun m hm ↦ (hspec m hm).1
  have htags_len : (tagss.flatMap id).length = (lss.flatMap id).length := by
    rw [List.length_flatMap, List.length_flatMap]
    congr 1
    apply List.ext_getElem (by simp [htagss_len, hlss_len])
    intro m h1m _
    have hm : m < 2 * al.length + 1 := by
      simp only [List.length_map, htagss_len] at h1m; exact h1m
    simp only [List.getElem_map, id_eq]
    exact hlen_m m hm
  have hvalid_decR : PlanR.Valid A R Δ (.decR al subs) s q (lss.flatMap id) :=
    PlanR.Valid.decR s q al subs lss hsing hal_mem hal_nil hsubs_len hlss_len
      (fun m hm ↦ (hspec m hm).2.1)
  refine ⟨.decR al subs, lss.flatMap id, tagss.flatMap id, htags_len, hvalid_decR, ?_, ?_, ?_, ?_⟩
  · have hpt_all :
        ∀ (ts : List (List (LeafKeyR IVar HVar × AtomPerm Atom)))
          (ls' : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
          (hl : ts.length = ls'.length),
          (∀ i (hi : i < ts.length),
            ∃ (hli : ts[i].length = (ls'[i]'(by omega)).length),
            ∀ j (hj : j < (ls'[i]'(by omega)).length),
              AtomPerm.IsBasedOn A (ts[i][j]'(by omega)).2 ∧
              AlphaEqHedge Δ (permActHedge (ts[i][j]'(by omega)).2
                (baseL (ts[i][j]'(by omega)).1)) (ls'[i]'(by omega))[j].1 ∧
              AlphaEqHedge Δ (permActHedge (ts[i][j]'(by omega)).2
                (baseR (ts[i][j]'(by omega)).1)) (ls'[i]'(by omega))[j].2) →
          ∀ k (hk : k < (ls'.flatMap id).length) (hkt : k < (ts.flatMap id).length),
            AtomPerm.IsBasedOn A (ts.flatMap id)[k].2 ∧
            AlphaEqHedge Δ (permActHedge (ts.flatMap id)[k].2
              (baseL (ts.flatMap id)[k].1)) (ls'.flatMap id)[k].1 ∧
            AlphaEqHedge Δ (permActHedge (ts.flatMap id)[k].2
              (baseR (ts.flatMap id)[k].1)) (ls'.flatMap id)[k].2 := by
      intro ts
      induction ts with
      | nil => intro ls' hl _ _ hk _; rcases ls' with _ | _ <;> simp at hl hk
      | cons t0 trest iht =>
        intro ls' hl hstep k hk hkt
        rcases ls' with _ | ⟨l0, lrest⟩; · simp at hl
        rcases hstep 0 (by simp) with ⟨hl0, h0⟩
        simp only [List.getElem_cons_zero] at hl0 h0
        simp only [List.flatMap_cons, id_eq] at hk hkt ⊢
        by_cases hkl : k < l0.length
        · have hkt0 : k < t0.length := by omega
          rw [List.getElem_append_left hkt0, List.getElem_append_left hkl]
          exact h0 k hkl
        · have hge1 : l0.length ≤ k := Nat.le_of_not_lt hkl
          have hge2 : t0.length ≤ k := by omega
          rw [List.getElem_append_right hge2, List.getElem_append_right hge1]
          have hk1 : k - l0.length < (lrest.flatMap id).length := by
            rw [List.length_append] at hk; omega
          have hsub_eq : k - t0.length = k - l0.length := by omega
          simp only [hsub_eq]
          exact iht lrest (by simpa using hl)
            (fun i hi ↦ hstep (i + 1) (Nat.add_lt_add_right hi 1)) (k - l0.length) hk1
            (by rw [List.length_append] at hkt; omega)
    intro k hk
    exact hpt_all tagss lss (by omega)
      (fun i hi ↦ ⟨hlen_m i (by omega), (hspec i (by omega)).2.2.1⟩) k hk (by omega)
  · intro x hx k hk
    rcases mem_varsHedge_splitByRigid w hx with ⟨m, hm, hxm⟩
    have hm' : m < 2 * al.length + 1 := by omega
    rcases (hspec m hm').2.2.2.1 x hxm k hk with ⟨idx, hidx, heq⟩
    have hmem_tg : (tagss[m]'(by omega))[idx]'hidx ∈ tagss.flatMap id :=
      List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), List.getElem_mem hidx⟩
    rcases List.getElem_of_mem hmem_tg with ⟨idx', hidx', hEq'⟩
    exact ⟨idx', hidx', hEq' ▸ heq⟩
  · intro W hW k hk
    rcases mem_varsHedge_splitByRigid w hW with ⟨m, hm, hWm⟩
    have hm' : m < 2 * al.length + 1 := by omega
    rcases (hspec m hm').2.2.2.2.1 W hWm k hk with ⟨idx, hidx, heq⟩
    have hmem_tg : (tagss[m]'(by omega))[idx]'hidx ∈ tagss.flatMap id :=
      List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), List.getElem_mem hidx⟩
    rcases List.getElem_of_mem hmem_tg with ⟨idx', hidx', hEq'⟩
    exact ⟨idx', hidx', hEq' ▸ heq⟩
  · intro γ repP repV hγx hγW
    let f := fun tg : LeafKeyR IVar HVar × AtomPerm Atom ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)
    have hbuild_list :
        ∀ (ps : List (PlanR Atom Func))
          (tss : List (List (LeafKeyR IVar HVar × AtomPerm Atom)))
          (ws : List (Hedge Atom Func IVar HVar))
          (hl1 : tss.length = ps.length) (hl2 : ws.length = ps.length),
          (∀ i (hi : i < ps.length),
            (tss[i]'(by omega)).length = ps[i].leafCount ∧
            PlanR.buildHedge ps[i] ((tss[i]'(by omega)).map f) =
              γ.applyHedge (ws[i]'(by omega))) →
          PlanR.buildHedgeList ps ((tss.flatMap id).map f) = γ.applyHedge (ws.flatMap id) := by
      intro ps
      induction ps with
      | nil =>
        intro tss ws hl1 hl2 _
        have ht0 : tss = [] := List.eq_nil_of_length_eq_zero hl1
        have hw0 : ws = [] := List.eq_nil_of_length_eq_zero hl2
        subst ht0; subst hw0; simp
      | cons p0 prest ihp =>
        intro tss ws hl1 hl2 hstep
        rcases tss with _ | ⟨t0, trest⟩; · simp at hl1
        rcases ws with _ | ⟨w0, wrest⟩; · simp at hl2
        have h0 := hstep 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        simp only [List.flatMap_cons, id_eq, List.map_append, PlanR.buildHedgeList_cons,
          Subst.applyHedge_append]
        have hl_t0 : (t0.map f).length = p0.leafCount := by rw [List.length_map, h0.1]
        rw [List.take_left' hl_t0, List.drop_left' hl_t0, h0.2,
          ihp trest wrest (by simpa using hl1) (by simpa using hl2)
            (fun i hi ↦ hstep (i + 1) (Nat.add_lt_add_right hi 1))]
    rw [PlanR.buildHedge_decR]
    have hres := hbuild_list subs tagss (splitByRigid w) (by omega) (by omega) (fun m hm ↦ by
      have hm' : m < 2 * al.length + 1 := by omega
      have hsp := (hspec m hm').2
      have hsub_v := varsHedge_splitByRigid_subset w m (by omega)
      exact ⟨(hlen_m m hm').trans hsp.1.length_eq,
        hsp.2.2.2.2 γ repP repV
          (fun x hx ↦ hγx x (hsub_v hx)) (fun W hW ↦ hγW W (hsub_v hW))⟩)
    rwa [splitByRigid_flatMap] at hres

private theorem buildGuidedPlanR [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    (heqR : IsEquivariantRigidity R) {σ₁ σ₂ : Subst Atom Func IVar HVar}
    (pIV : IVar → PlanR Atom Func)
    (lsIV : IVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
    (hvIV : ∀ x, PlanR.Valid A R Δ (pIV x) [.term (σ₁.ivarMap x)] [.term (σ₂.ivarMap x)] (lsIV x))
    (pHV : HVar → PlanR Atom Func)
    (lsHV : HVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
    (hvHV : ∀ W, PlanR.Valid A R Δ (pHV W) (σ₁.hvarMap W) (σ₂.hvarMap W) (lsHV W))
    (hHV_nil : ∀ W, σ₁.hvarMap W = [] → σ₂.hvarMap W = [] → pHV W = .triH ∧ lsHV W = [])
    (baseL baseR : LeafKeyR IVar HVar → Hedge Atom Func IVar HVar)
    (hbaseIV : ∀ x k (hk : k < (lsIV x).length),
      baseL (Sum.inl (x, k)) = (lsIV x)[k].1 ∧ baseR (Sum.inl (x, k)) = (lsIV x)[k].2)
    (hbaseHV : ∀ W k (hk : k < (lsHV W).length),
      baseL (Sum.inr (W, k)) = (lsHV W)[k].1 ∧ baseR (Sum.inr (W, k)) = (lsHV W)[k].2)
    {s q w : Hedge Atom Func IVar HVar}
    (hal : IsRAlignedWith A R Δ Δ σ₁ σ₂ s q w)
    (hwA : atomsHedge w ⊆ A) :
    ∃ (p : PlanR Atom Func)
      (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
      (tags : List (LeafKeyR IVar HVar × AtomPerm Atom))
      (htags : tags.length = ls.length),
      PlanR.Valid A R Δ p s q ls ∧
      (∀ k (hk : k < ls.length),
        AtomPerm.IsBasedOn A (tags[k]'(by omega)).2 ∧
        AlphaEqHedge Δ (permActHedge (tags[k]'(by omega)).2
          (baseL (tags[k]'(by omega)).1)) ls[k].1 ∧
        AlphaEqHedge Δ (permActHedge (tags[k]'(by omega)).2
          (baseR (tags[k]'(by omega)).1)) ls[k].2) ∧
      (∀ x, Var.ivar x ∈ varsHedge w → ∀ k < (lsIV x).length,
        ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inl (x, k)) ∧
      (∀ W, Var.hvar W ∈ varsHedge w → ∀ k < (lsHV W).length,
        ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inr (W, k)) ∧
      (∀ (γ : Subst Atom Func IVar HVar) (repP : LeafKeyR IVar HVar → AtomPerm Atom)
        (repV : LeafKeyR IVar HVar → Var IVar HVar),
        (∀ x, Var.ivar x ∈ varsHedge w →
          PlanR.WellTyped (pIV x) ((List.finRange (lsIV x).length).map fun k ↦
            ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))) ∧
          [HedgeElem.term (γ.ivarMap x)] = PlanR.buildHedge (pIV x)
            ((List.finRange (lsIV x).length).map fun k ↦
              ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1))))) →
        (∀ W, Var.hvar W ∈ varsHedge w →
          PlanR.WellTyped (pHV W) ((List.finRange (lsHV W).length).map fun k ↦
            ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1)))) ∧
          γ.hvarMap W = PlanR.buildHedge (pHV W)
            ((List.finRange (lsHV W).length).map fun k ↦
              ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1))))) →
        PlanR.buildHedge p (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
          γ.applyHedge w) := by
  classical
  -- Shared helper for a suspension-only gap `g` of length ≤ 1.
  have handleGap : ∀ {sg qg g : Hedge Atom Func IVar HVar},
      g.length ≤ 1 → stripSusp g = [] → atomsHedge g ⊆ A →
      AlphaEqHedge Δ (σ₁.applyHedge g) sg → AlphaEqHedge Δ (σ₂.applyHedge g) qg →
      ∃ (p : PlanR Atom Func)
        (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
        (tags : List (LeafKeyR IVar HVar × AtomPerm Atom))
        (htags : tags.length = ls.length),
        PlanR.Valid A R Δ p sg qg ls ∧
        (∀ k (hk : k < ls.length),
          AtomPerm.IsBasedOn A (tags[k]'(by omega)).2 ∧
          AlphaEqHedge Δ (permActHedge (tags[k]'(by omega)).2
            (baseL (tags[k]'(by omega)).1)) ls[k].1 ∧
          AlphaEqHedge Δ (permActHedge (tags[k]'(by omega)).2
            (baseR (tags[k]'(by omega)).1)) ls[k].2) ∧
        (∀ x, Var.ivar x ∈ varsHedge g → ∀ k < (lsIV x).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inl (x, k)) ∧
        (∀ W, Var.hvar W ∈ varsHedge g → ∀ k < (lsHV W).length,
          ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inr (W, k)) ∧
        (∀ (γ : Subst Atom Func IVar HVar) (repP : LeafKeyR IVar HVar → AtomPerm Atom)
          (repV : LeafKeyR IVar HVar → Var IVar HVar),
          (∀ x, Var.ivar x ∈ varsHedge g →
            PlanR.WellTyped (pIV x) ((List.finRange (lsIV x).length).map fun k ↦
              ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))) ∧
            [HedgeElem.term (γ.ivarMap x)] = PlanR.buildHedge (pIV x)
              ((List.finRange (lsIV x).length).map fun k ↦
                ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1))))) →
          (∀ W, Var.hvar W ∈ varsHedge g →
            PlanR.WellTyped (pHV W) ((List.finRange (lsHV W).length).map fun k ↦
              ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1)))) ∧
            γ.hvarMap W = PlanR.buildHedge (pHV W)
              ((List.finRange (lsHV W).length).map fun k ↦
                ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1))))) →
          PlanR.buildHedge p (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
            γ.applyHedge g) := by
    intro sg qg g hlen_g hstr_g hgA h1g h2g
    rcases g with _ | ⟨r, rest⟩
    · have hsg : sg = [] := by simpa using (alphaEqHedge_length h1g).symm
      have hqg : qg = [] := by simpa using (alphaEqHedge_length h2g).symm
      subst hsg; subst hqg
      exact ⟨.triH, [], [], rfl, PlanR.Valid.triH, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim,
        fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ _ _ _ _ ↦ by simp⟩
    · have hrest : rest = [] := by simpa using hlen_g
      subst hrest
      cases r with
      | hvar π W =>
        have hπA : AtomPerm.IsBasedOn A π :=
          AtomPerm.isBasedOn_iff.mpr (by simpa using hgA)
        have h1' : AlphaEqHedge Δ (permActHedge π (σ₁.hvarMap W)) sg := by simpa using h1g
        have h2' : AlphaEqHedge Δ (permActHedge π (σ₂.hvarMap W)) qg := by simpa using h2g
        rcases PlanR.valid_permAct heqR hπA (hvHV W) h1' h2' with ⟨ls', hlen', hv', hpt'⟩
        let tags : List (LeafKeyR IVar HVar × AtomPerm Atom) :=
          (List.finRange (lsHV W).length).map fun k ↦ (Sum.inr (W, k.1), π)
        refine ⟨(pHV W).permAct π, ls', tags, by simp [tags, hlen'], hv', ?_, ?_, ?_, ?_⟩
        · intro k hk
          have hk0 : k < (lsHV W).length := by omega
          have htg : tags[k]'(by simp [tags, hk0]) = (Sum.inr (W, k), π) := by simp [tags]
          rw [htg]
          have hb := hbaseHV W k hk0
          exact ⟨hπA, by simpa [hb.1] using (hpt' k hk0).1, by simpa [hb.2] using (hpt' k hk0).2⟩
        · intro x hx; simp at hx
        · intro W' hW' k hk
          have hEq : W' = W := by simpa using hW'
          subst hEq
          exact ⟨k, by simp [tags, hk], by simp [tags]⟩
        · intro γ repP repV _ hγW
          rcases hγW W (by simp) with ⟨hwtW, hbuildW⟩
          have hmap_eq : tags.map (fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
              ((List.finRange (lsHV W).length).map fun k ↦
                ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1)))).map
                fun pr ↦ (π * pr.1, pr.2) := by
            simp [tags, List.map_map, Function.comp_def]
          rw [hmap_eq, ((PlanR.buildHedge_permAct π).1 (pHV W) _ hwtW).2, ← hbuildW]
          simp
      | term t =>
        cases t with
        | ivar π x =>
          have hπA : AtomPerm.IsBasedOn A π :=
            AtomPerm.isBasedOn_iff.mpr (by simpa using hgA)
          have h1' : AlphaEqHedge Δ (permActHedge π [.term (σ₁.ivarMap x)]) sg := by simpa using h1g
          have h2' : AlphaEqHedge Δ (permActHedge π [.term (σ₂.ivarMap x)]) qg := by simpa using h2g
          rcases PlanR.valid_permAct heqR hπA (hvIV x) h1' h2' with ⟨ls', hlen', hv', hpt'⟩
          let tags : List (LeafKeyR IVar HVar × AtomPerm Atom) :=
            (List.finRange (lsIV x).length).map fun k ↦ (Sum.inl (x, k.1), π)
          refine ⟨(pIV x).permAct π, ls', tags, by simp [tags, hlen'], hv', ?_, ?_, ?_, ?_⟩
          · intro k hk
            have hk0 : k < (lsIV x).length := by omega
            have htg : tags[k]'(by simp [tags, hk0]) = (Sum.inl (x, k), π) := by simp [tags]
            rw [htg]
            have hb := hbaseIV x k hk0
            exact ⟨hπA, by simpa [hb.1] using (hpt' k hk0).1, by simpa [hb.2] using (hpt' k hk0).2⟩
          · intro x' hx' k hk
            have hEq : x' = x := by simpa using hx'
            subst hEq
            exact ⟨k, by simp [tags, hk], by simp [tags]⟩
          · intro W hW; simp at hW
          · intro γ repP repV hγx _
            rcases hγx x (by simp) with ⟨hwtx, hbuildx⟩
            have hmap_eq : tags.map (fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
                ((List.finRange (lsIV x).length).map fun k ↦
                  ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))).map
                  fun pr ↦ (π * pr.1, pr.2) := by
              simp [tags, List.map_map, Function.comp_def]
            rw [hmap_eq, ((PlanR.buildHedge_permAct π).1 (pIV x) _ hwtx).2, ← hbuildx]
            simp
        | atom _ | abs _ _ | app _ _ => simp at hstr_g
  induction hal with
  | empty s q w _ hno hstr h1 h2 =>
    have hlen_w : w.length ≤ 1 := by
      rcases w with _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩
      · simp
      · simp
      · have hs1 : r₁.isSuspension := by
          cases r₁ with
          | hvar _ _ => trivial
          | term t => cases t with | ivar _ _ => trivial | _ => simp at hstr
        have hs2 : r₂.isSuspension := by
          have hstr' : stripSusp (r₂ :: rest) = [] := by
            cases r₁ with
            | hvar _ _ => simpa using hstr
            | term t => cases t with | ivar _ _ => simpa using hstr | _ => simp at hstr
          cases r₂ with
          | hvar _ _ => trivial
          | term t => cases t with | ivar _ _ => trivial | _ => simp at hstr'
        rw [noConsecSusp_cons_cons] at hno
        exact (hno.1 ⟨hs1, hs2⟩).elim
    exact handleGap hlen_w hstr hwA h1 h2
  | aligned s q w al hal_mem hno hlen hgaps hmatch happ habs ih_app ih_abs =>
    have hval := isAlignment_iff.mp (R.valid (hseq s) (hseq q) al hal_mem)
    have hbnd : ∀ p ∈ al, p.1 < s.length ∧ p.2 < q.length := fun p hp ↦ by
      rcases hval.2.2 p hp with ⟨h₁, h₂, _, _⟩
      exact ⟨by simpa using h₁, by simpa using h₂⟩
    -- Helper for any aligned rigid term `t = (stripSusp w)[k]`.
    have handleRigid : ∀ (k : ℕ) (hk : k < al.length),
        let hi := (hbnd al[k] (List.getElem_mem hk)).1
        let hj := (hbnd al[k] (List.getElem_mem hk)).2
        let t := (stripSusp w)[k]'(by rw [hlen]; exact hk)
        ∃ (p : PlanR Atom Func)
          (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
          (tags : List (LeafKeyR IVar HVar × AtomPerm Atom))
          (htags : tags.length = ls.length),
          PlanR.Valid A R Δ p [s[al[k].1]'hi] [q[al[k].2]'hj] ls ∧
          (∀ j (hj' : j < ls.length),
            AtomPerm.IsBasedOn A (tags[j]'(by omega)).2 ∧
            AlphaEqHedge Δ (permActHedge (tags[j]'(by omega)).2
              (baseL (tags[j]'(by omega)).1)) ls[j].1 ∧
            AlphaEqHedge Δ (permActHedge (tags[j]'(by omega)).2
              (baseR (tags[j]'(by omega)).1)) ls[j].2) ∧
          (∀ x, Var.ivar x ∈ varsHedge [.term t] → ∀ j < (lsIV x).length,
            ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inl (x, j)) ∧
          (∀ W, Var.hvar W ∈ varsHedge [.term t] → ∀ j < (lsHV W).length,
            ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inr (W, j)) ∧
          (∀ (γ : Subst Atom Func IVar HVar) (repP : LeafKeyR IVar HVar → AtomPerm Atom)
            (repV : LeafKeyR IVar HVar → Var IVar HVar),
            (∀ x, Var.ivar x ∈ varsHedge [.term t] →
              PlanR.WellTyped (pIV x) ((List.finRange (lsIV x).length).map fun j ↦
                ((repP (Sum.inl (x, j.1)))⁻¹, repV (Sum.inl (x, j.1)))) ∧
              [HedgeElem.term (γ.ivarMap x)] = PlanR.buildHedge (pIV x)
                ((List.finRange (lsIV x).length).map fun j ↦
                  ((repP (Sum.inl (x, j.1)))⁻¹, repV (Sum.inl (x, j.1))))) →
            (∀ W, Var.hvar W ∈ varsHedge [.term t] →
              PlanR.WellTyped (pHV W) ((List.finRange (lsHV W).length).map fun j ↦
                ((repP (Sum.inr (W, j.1)))⁻¹, repV (Sum.inr (W, j.1)))) ∧
              γ.hvarMap W = PlanR.buildHedge (pHV W)
                ((List.finRange (lsHV W).length).map fun j ↦
                  ((repP (Sum.inr (W, j.1)))⁻¹, repV (Sum.inr (W, j.1))))) →
            PlanR.buildHedge p (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
              γ.applyHedge [.term t]) := by
      intro k hk
      dsimp only
      rcases hmatch k hk with ⟨hi, hj, hhd, heqL, heqR, h_app, h_abs⟩
      have hodd_w : (splitByRigid w)[2 * k + 1]'(by rw [splitByRigid_length, hlen]; omega) =
          [.term ((stripSusp w)[k]'(by rw [hlen]; exact hk))] := by
        simpa [splitByRigid_eq_aux] using splitByRigidAux_odd_eq [] w k (by rw [hlen]; exact hk)
      have htA : atomsHedge [.term ((stripSusp w)[k]'(by rw [hlen]; exact hk))] ⊆ A := by
        rw [← hodd_w]
        exact (atomsHedge_splitByRigid_subset w (2 * k + 1) _).trans hwA
      have ht_nivar : ∀ π x, (stripSusp w)[k]'(by rw [hlen]; exact hk) ≠ .ivar π x := by
        have hno_iv : ∀ (u : Hedge Atom Func IVar HVar) (t' : Term Atom Func IVar HVar),
            t' ∈ stripSusp u → ∀ π x, t' ≠ .ivar π x := by
          intro u
          induction u with
          | nil => intro _ h; simp at h
          | cons r rest ihu =>
            intro t' ht' π x
            cases r with
            | hvar _ _ => exact ihu t' (by simpa using ht') π x
            | term v =>
              cases v with
              | ivar _ _ => exact ihu t' (by simpa using ht') π x
              | atom _ | abs _ _ | app _ _ =>
                rcases List.mem_cons.mp (by simpa using ht') with rfl | htl
                · intro h; cases h
                · exact ihu t' htl π x
        exact hno_iv w _ (List.getElem_mem _)
      cases ht_eq : (stripSusp w)[k]'(by rw [hlen]; exact hk) with
      | ivar π x => exact (ht_nivar π x ht_eq).elim
      | atom a =>
        rw [ht_eq] at heqL heqR
        simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_atom,
          Subst.applyHedge_nil, List.append_nil] at heqL heqR
        have hs_eq : s[al[k].1]'hi = .term (.atom a) := by
          cases h1 : s[al[k].1]'hi with
          | hvar _ _ => rw [h1] at heqL; simp at heqL
          | term u₁ =>
            rw [h1, alphaEqHedge_cons_cons, alphaEqElem_term_term] at heqL
            rw [alphaEqTerm_eq_atom heqL.1]
        have hq_eq : q[al[k].2]'hj = .term (.atom a) := by
          cases h2 : q[al[k].2]'hj with
          | hvar _ _ => rw [h2] at heqR; simp at heqR
          | term u₂ =>
            rw [h2, alphaEqHedge_cons_cons, alphaEqElem_term_term] at heqR
            rw [alphaEqTerm_eq_atom heqR.1]
        rw [hs_eq, hq_eq]
        exact ⟨.triT a, [], [], rfl, PlanR.Valid.triT a, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
          fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ _ _ _ _ ↦ by simp⟩
      | app f w_k =>
        rcases h_app f w_k ht_eq with ⟨s_k, q_k, hs_k, hq_k⟩
        have hw_kA : atomsHedge w_k ⊆ A := by
          rw [ht_eq] at htA; simpa using htA
        rcases ih_app k hk hi hj f w_k s_k q_k ht_eq hs_k hq_k hw_kA with
          ⟨p_sub, ls_sub, tags_sub, htags_sub, hv_sub, hpt_sub, hcovIV_sub, hcovHV_sub, hrec_sub⟩
        rw [hs_k, hq_k]
        refine ⟨.decT f p_sub, ls_sub, tags_sub, htags_sub,
          PlanR.Valid.decT f s_k q_k p_sub ls_sub hv_sub, hpt_sub,
          fun x hx ↦ hcovIV_sub x (by simpa using hx),
          fun W hW ↦ hcovHV_sub W (by simpa using hW), fun γ repP repV hγx hγW ↦ ?_⟩
        rw [PlanR.buildHedge_decT,
          hrec_sub γ repP repV (fun x hx ↦ hγx x (by simpa using hx))
            (fun W hW ↦ hγW W (by simpa using hW))]
        simp
      | abs a w_k =>
        rcases h_abs a w_k ht_eq with ⟨b, b', s_k, q_k, hs_k, hq_k⟩
        have haA : a ∈ A := by
          rw [ht_eq] at htA
          exact htA (by simp)
        have hw_kA : atomsHedge [.term w_k] ⊆ A := by
          rw [ht_eq] at htA
          intro d hd
          apply htA
          simp only [atomsHedge_cons, atomsElem_term, atomsHedge_nil, Finset.union_empty] at hd ⊢
          simp [hd]
        rw [ht_eq, hs_k] at heqL
        rw [ht_eq, hq_k] at heqR
        simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_abs,
          Subst.applyHedge_nil, List.append_nil, alphaEqHedge_cons_cons, alphaEqElem_term_term,
          alphaEqTerm_abs_abs, alphaEqHedge_nil_nil, and_true] at heqL heqR
        rcases ih_abs k hk hi hj a b b' w_k s_k q_k ht_eq hs_k hq_k hw_kA with
          ⟨p_sub, ls_sub, tags_sub, htags_sub, hv_sub, hpt_sub, hcovIV_sub, hcovHV_sub, hrec_sub⟩
        rw [hs_k, hq_k]
        refine ⟨.absT a p_sub, ls_sub, tags_sub, htags_sub,
          PlanR.Valid.absT b b' a s_k q_k p_sub ls_sub haA heqL.2 heqR.2 hv_sub, hpt_sub,
          fun x hx ↦ hcovIV_sub x (by simpa using hx),
          fun W hW ↦ hcovHV_sub W (by simpa using hW), fun γ repP repV hγx hγW ↦ ?_⟩
        have hsub_eq := hrec_sub γ repP repV (fun x hx ↦ hγx x (by simpa using hx))
          (fun W hW ↦ hγW W (by simpa using hW))
        simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyHedge_nil,
          List.append_nil] at hsub_eq
        rw [PlanR.buildHedge_absT a p_sub _ hsub_eq]
        simp
    by_cases hal_nil : al = []
    · have hstr : stripSusp w = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hal_nil])
      have hlen_w : w.length ≤ 1 := by
        have h := splitByRigidAux_even_len_le_one [] w (fun _ h ↦ by cases h)
          (by simpa using hno) 0 (by simp [hstr])
        have h1 : (splitByRigid w).length = 1 := by rw [splitByRigid_length, hstr]; rfl
        have hsp : (splitByRigid w)[0]'(by omega) = w := by
          rw [list_len_one_flatMap_eq (splitByRigid w) h1, splitByRigid_flatMap]
        rw [← hsp]
        simpa only [splitByRigid_eq_aux, Nat.mul_zero] using h
      have h12 := isRAlignedWith_alphaEq
        (IsRAlignedWith.aligned s q w al hal_mem hno hlen hgaps hmatch happ habs)
      exact handleGap hlen_w hstr hwA h12.1 h12.2
    · by_cases hsing : s.length = 1 ∧ q.length = 1
      · -- `s = [s₀]`, `q = [q₀]`, `al = [(0, 0)]`: empty gaps vanish, reuse `handleRigid 0`.
        have hal0 : al = [(0, 0)] := by
          rcases al with _ | ⟨p, rest⟩; · exact (hal_nil rfl).elim
          rcases hbnd p (List.mem_cons_self ..) with ⟨h1, h2⟩
          have hp : p = (0, 0) := Prod.ext (by omega) (by omega)
          have hrest : rest = [] := by
            rcases rest with _ | ⟨r, _⟩; · rfl
            have hpw := hval.1
            simp only [List.map_cons, List.pairwise_cons] at hpw
            have hlt := hpw.1 r.1 (by simp)
            have hr1 := (hbnd r (by simp)).1
            omega
          subst hp; subst hrest; rfl
        subst hal0
        have hs0 : [s[0]'(by omega)] = s := by
          rcases s with _ | ⟨a, rest⟩; · simp at hsing
          have hr : rest = [] := by simpa using hsing.1
          subst hr; rfl
        have hq0 : [q[0]'(by omega)] = q := by
          rcases q with _ | ⟨b, rest⟩; · simp at hsing
          have hr : rest = [] := by simpa using hsing.2
          subst hr; rfl
        rcases handleRigid 0 (by simp) with
          ⟨p, ls, tags, htags, hv_r, hpt_r, hcovIV_r, hcovHV_r, hrec_r⟩
        have hsp_len : (splitByRigid w).length = 3 := by rw [splitByRigid_length, hlen]; rfl
        have hgap_nil : ∀ (k : ℕ) (hk : k ≤ 1),
            let g := (splitByRigid w)[2 * k]'(by rw [hsp_len]; omega)
            (g = [] ∨ ∃ π W, g = [.hvar π W] ∧ σ₁.hvarMap W = [] ∧ σ₂.hvarMap W = []) := by
          intro k hk
          dsimp only
          have hge := hgaps k hk
          have h12_nil : ((alignPieces [(0, 0)] s q)[2 * k]'(by
              rw [alignPieces_length]; simp; omega)) = ([], []) := by
            have hk01 : k = 0 ∨ k = 1 := by omega
            rcases hk01 with rfl | rfl
            · simp [alignPieces_eq_aux]
            · simp only [alignPieces_eq_aux, alignPiecesAux_cons, alignPiecesAux_nil, Nat.mul_one,
                List.getElem_cons_succ, List.getElem_cons_zero]
              exact Prod.ext (List.drop_eq_nil_of_le (by omega)) (List.drop_eq_nil_of_le (by omega))
          rw [h12_nil] at hge
          have hle : ((splitByRigid w)[2 * k]'(by rw [hsp_len]; omega)).length ≤ 1 := by
            simpa only [splitByRigid_eq_aux] using splitByRigidAux_even_len_le_one [] w
              (fun _ h ↦ by cases h) (by simpa using hno) k (by rw [hlen]; exact hk)
          have hsusp : ∀ r ∈ (splitByRigid w)[2 * k]'(by rw [hsp_len]; omega), r.isSuspension := by
            simpa only [splitByRigid_eq_aux] using splitByRigidAux_even_susp [] w
              (fun _ h ↦ by cases h) k (by rw [hlen]; exact hk)
          rcases hg_eq : (splitByRigid w)[2 * k]'(by rw [hsp_len]; omega) with _ | ⟨r, rest⟩
          · exact Or.inl rfl
          · have hr : rest = [] := by rw [hg_eq] at hle; simpa using hle
            subst hr
            cases r with
            | hvar π W =>
              rw [hg_eq] at hge
              have h1 : σ₁.hvarMap W = [] := by
                have := alphaEqHedge_length hge.1; simpa using this
              have h2 : σ₂.hvarMap W = [] := by
                have := alphaEqHedge_length hge.2; simpa using this
              exact Or.inr ⟨π, W, rfl, h1, h2⟩
            | term t =>
              cases t with
              | ivar π x =>
                rw [hg_eq] at hge
                have := alphaEqHedge_length hge.1
                simp at this
              | atom _ | abs _ _ | app _ _ =>
                have := hsusp _ (hg_eq ▸ List.mem_cons_self ..)
                simp at this
        have hmid_eq : (splitByRigid w)[1]'(by omega) =
            [.term ((stripSusp w)[0]'(by rw [hlen]; simp))] := by
          simpa [splitByRigid_eq_aux] using splitByRigidAux_odd_eq [] w 0 (by rw [hlen]; simp)
        have hw_decomp : w = (splitByRigid w)[0]'(by omega) ++
            [.term ((stripSusp w)[0]'(by rw [hlen]; simp))] ++
            (splitByRigid w)[2]'(by omega) := by
          have h3 := list_len_three_flatMap_eq (splitByRigid w) hsp_len
          rw [splitByRigid_flatMap, hmid_eq] at h3
          exact h3
        refine ⟨p, ls, tags, htags, by simpa [hs0, hq0] using hv_r, hpt_r, ?_, ?_, ?_⟩
        · intro x hx j hj
          rw [hw_decomp, varsHedge_append, varsHedge_append, Finset.mem_union,
            Finset.mem_union] at hx
          rcases hx with (hx0 | hxt) | hx2
          · rcases hgap_nil 0 (by omega) with h0 | ⟨π, W, h0, _, _⟩ <;> simp [h0] at hx0
          · exact hcovIV_r x hxt j hj
          · rcases hgap_nil 1 (by omega) with h2 | ⟨π, W, h2, _, _⟩ <;> simp [h2] at hx2
        · intro W hW j hj
          rw [hw_decomp, varsHedge_append, varsHedge_append, Finset.mem_union,
            Finset.mem_union] at hW
          rcases hW with (hW0 | hWt) | hW2
          · rcases hgap_nil 0 (by omega) with h0 | ⟨π, W', h0, h1, h2⟩
            · simp [h0] at hW0
            · have hEq : W = W' := by simpa [h0] using hW0
              subst hEq
              simp [(hHV_nil W h1 h2).2] at hj
          · exact hcovHV_r W hWt j hj
          · rcases hgap_nil 1 (by omega) with h2 | ⟨π, W', h2, h1, h2'⟩
            · simp [h2] at hW2
            · have hEq : W = W' := by simpa [h2] using hW2
              subst hEq
              simp [(hHV_nil W h1 h2').2] at hj
        · intro γ repP repV hγx hγW
          have hsub_t :
              varsHedge [.term ((stripSusp w)[0]'(by rw [hlen]; simp))] ⊆ varsHedge w := by
            rw [← hmid_eq]
            exact varsHedge_splitByRigid_subset w 1 (by omega)
          have hrec := hrec_r γ repP repV (fun x hx ↦ hγx x (hsub_t hx))
            (fun W hW ↦ hγW W (hsub_t hW))
          have hγ_gap : ∀ (k : ℕ) (hk : k ≤ 1),
              γ.applyHedge ((splitByRigid w)[2 * k]'(by rw [hsp_len]; omega)) = [] := by
            intro k hk
            rcases hgap_nil k hk with hnil | ⟨π, W, hEq, h1, h2⟩
            · simp [hnil]
            · have hWmem : Var.hvar W ∈ varsHedge w :=
                varsHedge_splitByRigid_subset w (2 * k) (by omega) (by simp [hEq])
              have hbuildW := (hγW W hWmem).2
              rcases hHV_nil W h1 h2 with ⟨hpW, hlsW⟩
              rw [hpW] at hbuildW
              simp only [PlanR.buildHedge_triH] at hbuildW
              simp [hEq, hbuildW]
          rw [hw_decomp, Subst.applyHedge_append, Subst.applyHedge_append,
            hγ_gap 0 (by omega), hγ_gap 1 (by omega), List.nil_append, List.append_nil]
          exact hrec
      · -- Main `Dec-R` case: assemble `2 * al.length + 1` child plans.
        have hsp_len : (splitByRigid w).length = 2 * al.length + 1 := by
          rw [splitByRigid_length, hlen]
        have hpiece_plan : ∀ m : Fin (2 * al.length + 1),
            ∃ (p : PlanR Atom Func)
              (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
              (tags : List (LeafKeyR IVar HVar × AtomPerm Atom))
              (htags : tags.length = ls.length),
              PlanR.Valid A R Δ p
                ((alignPieces al s q)[m.1]'(by rw [alignPieces_length]; exact m.2)).1
                ((alignPieces al s q)[m.1]'(by rw [alignPieces_length]; exact m.2)).2 ls ∧
              (∀ j (hj' : j < ls.length),
                AtomPerm.IsBasedOn A (tags[j]'(by omega)).2 ∧
                AlphaEqHedge Δ (permActHedge (tags[j]'(by omega)).2
                  (baseL (tags[j]'(by omega)).1)) ls[j].1 ∧
                AlphaEqHedge Δ (permActHedge (tags[j]'(by omega)).2
                  (baseR (tags[j]'(by omega)).1)) ls[j].2) ∧
              (∀ x, Var.ivar x ∈ varsHedge ((splitByRigid w)[m.1]'(by omega)) →
                ∀ j < (lsIV x).length,
                ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inl (x, j)) ∧
              (∀ W, Var.hvar W ∈ varsHedge ((splitByRigid w)[m.1]'(by omega)) →
                ∀ j < (lsHV W).length,
                ∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = Sum.inr (W, j)) ∧
              (∀ (γ : Subst Atom Func IVar HVar) (repP : LeafKeyR IVar HVar → AtomPerm Atom)
                (repV : LeafKeyR IVar HVar → Var IVar HVar),
                (∀ x, Var.ivar x ∈ varsHedge ((splitByRigid w)[m.1]'(by omega)) →
                  PlanR.WellTyped (pIV x) ((List.finRange (lsIV x).length).map fun j ↦
                    ((repP (Sum.inl (x, j.1)))⁻¹, repV (Sum.inl (x, j.1)))) ∧
                  [HedgeElem.term (γ.ivarMap x)] = PlanR.buildHedge (pIV x)
                    ((List.finRange (lsIV x).length).map fun j ↦
                      ((repP (Sum.inl (x, j.1)))⁻¹, repV (Sum.inl (x, j.1))))) →
                (∀ W, Var.hvar W ∈ varsHedge ((splitByRigid w)[m.1]'(by omega)) →
                  PlanR.WellTyped (pHV W) ((List.finRange (lsHV W).length).map fun j ↦
                    ((repP (Sum.inr (W, j.1)))⁻¹, repV (Sum.inr (W, j.1)))) ∧
                  γ.hvarMap W = PlanR.buildHedge (pHV W)
                    ((List.finRange (lsHV W).length).map fun j ↦
                      ((repP (Sum.inr (W, j.1)))⁻¹, repV (Sum.inr (W, j.1))))) →
                PlanR.buildHedge p (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
                  γ.applyHedge ((splitByRigid w)[m.1]'(by omega))) := by
          intro ⟨m, hm⟩
          dsimp only
          obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
          · have hk : k ≤ al.length := by omega
            have hle : ((splitByRigid w)[2 * k]'(by omega)).length ≤ 1 := by
              simpa only [splitByRigid_eq_aux] using splitByRigidAux_even_len_le_one [] w
                (fun _ h ↦ by cases h) (by simpa using hno) k (by rw [hlen]; exact hk)
            have hsusp : ∀ r ∈ (splitByRigid w)[2 * k]'(by omega), r.isSuspension := by
              simpa only [splitByRigid_eq_aux] using splitByRigidAux_even_susp [] w
                (fun _ h ↦ by cases h) k (by rw [hlen]; exact hk)
            have hstr : stripSusp ((splitByRigid w)[2 * k]'(by omega)) = [] := by
              have haux : ∀ u : Hedge Atom Func IVar HVar,
                  (∀ r ∈ u, r.isSuspension) → stripSusp u = [] := by
                intro u hu
                induction u with
                | nil => simp
                | cons r rest ihu =>
                  have hr := hu r (List.mem_cons_self ..)
                  have htl := ihu (fun r' hr' ↦ hu r' (List.mem_cons_of_mem _ hr'))
                  cases r with
                  | hvar _ _ => simpa using htl
                  | term t => cases t with | ivar _ _ => simpa using htl | _ => cases hr
              exact haux _ hsusp
            exact handleGap hle hstr
              ((atomsHedge_splitByRigid_subset w (2 * k) _).trans hwA)
              (hgaps k hk).1 (hgaps k hk).2
          · have hk : k < al.length := by omega
            have hodd_w : (splitByRigid w)[2 * k + 1]'(by omega) =
                [.term ((stripSusp w)[k]'(by rw [hlen]; exact hk))] := by
              simpa [splitByRigid_eq_aux] using
                splitByRigidAux_odd_eq [] w k (by rw [hlen]; exact hk)
            have hodd_p := alignPieces_getElem_odd al s q hbnd k hk
            simp only [hodd_w, hodd_p]
            exact handleRigid k hk
        exact combineDecRPieces pIV lsIV pHV lsHV baseL baseR hsing hal_mem hal_nil hsp_len
          hpiece_plan

/-! ### Completeness of `VNAU_R` (Section 5) -/

/-- **Completeness of `VNAU_R`** (Section 5): for any equivariant rigidity function `R`, any
`A`-based hedges `l, r`, any `A`-based freshness context `Δ`, any fresh hedge variable `X`, and
any `A`-based `R`-generalization `G` of `⟨Δ, l⟩` and `⟨Δ, r⟩` (Definition 3), there exists a
`VNAU_R` derivation from `{X : l ≜ r}; ∅; ∅; id` to a final state `∅; S; Γ; σ` such that
`G ⪯ ⟨Γ, Xσ⟩`. -/
public theorem vnaur_completeness [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    (heqR : IsEquivariantRigidity R)
    {X : HVar} {l r : Hedge Atom Func IVar HVar} {G : TermInCtx Atom Func IVar HVar}
    (hl : Hedge.IsBasedOn A l) (hr : Hedge.IsBasedOn A r)
    (hXl : Var.hvar X ∉ varsHedge l) (hXr : Var.hvar X ∉ varsHedge r)
    (hgen : IsRGeneralization A R ⟨Δ, l⟩ ⟨Δ, r⟩ G) :
    ∃ (S : Finset (AUP Atom Func IVar HVar)) (Γ : FreshCtx Atom IVar HVar)
      (σ : Subst Atom Func IVar HVar),
      VNAURDerivPlus A R Δ (State.init X l r) ⟨∅, S, Γ, σ⟩ ∧
      IsFinalStateR A R Δ ⟨∅, S, Γ, σ⟩ ∧
      MoreGeneral G ⟨Γ, σ.hvarMap X⟩ := by
  classical
  rcases isRGeneralization_iff.mp hgen with ⟨hGA, σ₁, σ₂, hfr1, hfr2, hal⟩
  rcases TermInCtx.isBasedOn_iff.mp hGA with ⟨hΓG_A, hwG_A⟩
  have hwA : atomsHedge G.term ⊆ A := Hedge.isBasedOn_iff.mp hwG_A
  -- Step 1: Canonical `VNAU_R` plans for each `x : IVar` and `W : HVar`.
  let hexIV := fun x : IVar ↦
    PlanR.exists_valid A R Δ [.term (σ₁.ivarMap x)] [.term (σ₂.ivarMap x)]
  let pIV : IVar → PlanR Atom Func := fun x ↦ Classical.choose (hexIV x)
  let lsIV : IVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar) :=
    fun x ↦ Classical.choose (Classical.choose_spec (hexIV x))
  have hvIV : ∀ x, PlanR.Valid A R Δ (pIV x) [.term (σ₁.ivarMap x)] [.term (σ₂.ivarMap x)]
      (lsIV x) := fun x ↦ Classical.choose_spec (Classical.choose_spec (hexIV x))
  let hexHV := fun W : HVar ↦ PlanR.exists_valid A R Δ (σ₁.hvarMap W) (σ₂.hvarMap W)
  let pHV : HVar → PlanR Atom Func := fun W ↦
    if σ₁.hvarMap W = [] ∧ σ₂.hvarMap W = [] then .triH else Classical.choose (hexHV W)
  let lsHV : HVar → List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar) := fun W ↦
    if σ₁.hvarMap W = [] ∧ σ₂.hvarMap W = [] then []
    else Classical.choose (Classical.choose_spec (hexHV W))
  have hvHV : ∀ W, PlanR.Valid A R Δ (pHV W) (σ₁.hvarMap W) (σ₂.hvarMap W) (lsHV W) := fun W ↦ by
    by_cases h : σ₁.hvarMap W = [] ∧ σ₂.hvarMap W = []
    · simp only [pHV, lsHV, h, and_self, ↓reduceIte]
      exact PlanR.Valid.triH
    · simp only [pHV, lsHV, h, ↓reduceIte]
      exact Classical.choose_spec (Classical.choose_spec (hexHV W))
  have hHV_nil : ∀ W, σ₁.hvarMap W = [] → σ₂.hvarMap W = [] → pHV W = .triH ∧ lsHV W = [] :=
    fun W h1 h2 ↦ by simp [pHV, lsHV, h1, h2]
  let baseL : LeafKeyR IVar HVar → Hedge Atom Func IVar HVar := fun k ↦
    match k with
    | Sum.inl (x, i) => if hi : i < (lsIV x).length then (lsIV x)[i].1 else []
    | Sum.inr (W, i) => if hi : i < (lsHV W).length then (lsHV W)[i].1 else []
  let baseR : LeafKeyR IVar HVar → Hedge Atom Func IVar HVar := fun k ↦
    match k with
    | Sum.inl (x, i) => if hi : i < (lsIV x).length then (lsIV x)[i].2 else []
    | Sum.inr (W, i) => if hi : i < (lsHV W).length then (lsHV W)[i].2 else []
  have hbaseIV : ∀ x k (hk : k < (lsIV x).length),
      baseL (Sum.inl (x, k)) = (lsIV x)[k].1 ∧ baseR (Sum.inl (x, k)) = (lsIV x)[k].2 :=
    fun x k hk ↦ ⟨by simp [baseL, hk], by simp [baseR, hk]⟩
  have hbaseHV : ∀ W k (hk : k < (lsHV W).length),
      baseL (Sum.inr (W, k)) = (lsHV W)[k].1 ∧ baseR (Sum.inr (W, k)) = (lsHV W)[k].2 :=
    fun W k hk ↦ ⟨by simp [baseL, hk], by simp [baseR, hk]⟩
  -- Step 2: Build the guided `PlanR` for `(l, r)` from `hal`.
  rcases buildGuidedPlanR heqR pIV lsIV hvIV pHV lsHV hvHV hHV_nil baseL baseR hbaseIV hbaseHV
      hal hwA with ⟨p, ls, tags, htags, hv_p, hleaf, hcovIV, hcovHV, hrec⟩
  -- Step 3: Phase 1 — execute `p` on `State.init X l r` in `VNAU_R`.
  have hmem0 : ⟨.hvar X, l, r⟩ ∉ (∅ : Finset (AUP Atom Func IVar HVar)) := Finset.notMem_empty _
  have hinit_eq : State.init X l r = ⟨Finset.cons ⟨.hvar X, l, r⟩ ∅ hmem0, ∅, ∅, Subst.id⟩ := by
    ext1 <;> simp [State.init_P, State.init_S, State.init_ctx, State.init_subst]
  have hinv0 : StateInv A Δ ⟨Finset.cons ⟨.hvar X, l, r⟩ ∅ hmem0, ∅, ∅, Subst.id⟩ := by
    rw [← hinit_eq]; exact stateInv_init (Δ := Δ) hl hr hXl hXr
  rcases vnaur_executePlan hv_p hmem0 hinv0 (fun _ ↦ ⟨X, rfl⟩) with
    ⟨S₁, Γ₁, σ₁_st, θ₁, entries, hlen_ent, hstar₁, hinv₁, hσ₁, _, hwt₁, hθ₁X, _, hS₁, hfr₁, hpt₁⟩
  let st₁ : State Atom Func IVar HVar := ⟨∅, S₁, Γ₁, σ₁_st⟩
  have hX_st₁ : st₁.subst.hvarMap X = PlanR.buildHedge p (entries.map fun e ↦ (1, e.var)) := by
    simpa [st₁, hσ₁] using hθ₁X
  have hsol₁ : ∀ e ∈ st₁.S, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
      (a, e.var) ∈ st₁.ctx := fun e he ↦ by
    have he' : e ∈ entries := by
      rcases (hS₁ e).mp he with h | h
      · exact (Finset.notMem_empty e h).elim
      · exact h
    exact hfr₁ e he'
  -- Step 4: Phase 2A — narrow all singleton-term hedge variables via `Nar-T`.
  rcases vnau_narrow_all_terms st₁ rfl hinv₁ hsol₁ with
    ⟨st₂, θ₂, f₂, hstar₂_v, hP₂, hinv₂, hσ₂, hθ₂, hmap₂, hsol₂, hnar₂⟩
  have hstar₂ : VNAURDerivStar A R Δ st₁ st₂ := vnaurStar_of_vnauStar_emptyP rfl hstar₂_v
  have hX_st₂ : PlanR.WellTyped p (entries.map fun e ↦ (1, f₂ e.var)) ∧
      st₂.subst.hvarMap X = PlanR.buildHedge p (entries.map fun e ↦ (1, f₂ e.var)) := by
    have h1 := (PlanR.buildHedge_apply_susp hθ₂).1 p (entries.map fun e ↦ (1, e.var)) hwt₁
    have hmap_eq : (entries.map fun e ↦ ((1 : AtomPerm Atom), e.var)).map
        (fun pr ↦ (pr.1 * 1, f₂ pr.2)) = entries.map fun e ↦ (1, f₂ e.var) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap_eq] at h1
    refine ⟨h1.1, ?_⟩
    rw [hσ₂, Subst.comp_hvarMap, hX_st₁, h1.2]
  -- Step 5: Phase 2B — merge entries sharing the same `LeafKeyR` via `Mer`.
  let items₂ : List (LeafKeyR IVar HVar × AtomPerm Atom × Var IVar HVar) :=
    (List.finRange entries.length).map fun k ↦
      (tags[k.1]'(by omega), f₂ entries[k.1].var) |> fun pr ↦ (pr.1.1, pr.1.2, pr.2)
  have hitems₂ : ∀ it ∈ items₂, AtomPerm.IsBasedOn A it.2.1 ∧
      ∃ e ∈ st₂.S, e.var = it.2.2 ∧
        AlphaEqHedge Δ (permActHedge it.2.1 (baseL it.1)) e.lhs ∧
        AlphaEqHedge Δ (permActHedge it.2.1 (baseR it.1)) e.rhs := by
    intro it hit
    rcases List.mem_map.mp hit with ⟨k, _, rfl⟩
    have hk_ls : k.1 < ls.length := by omega
    have he_S₁ : entries[k.1] ∈ st₁.S := (hS₁ _).mpr (Or.inr (List.getElem_mem k.2))
    rcases hmap₂ entries[k.1] he_S₁ with ⟨e', he'S₂, he'v, he'L, he'R⟩
    rcases hleaf k.1 hk_ls with ⟨hπA, hL, hR⟩
    rcases hpt₁ k.1 hk_ls with ⟨hL_ent, hR_ent⟩
    exact ⟨hπA, e', he'S₂, he'v, by simpa [he'L, hL_ent] using hL, by simpa [he'R, hR_ent] using hR⟩
  rcases vnau_merge_tagged baseL baseR st₂ hP₂ hinv₂ hsol₂ hnar₂ items₂ hitems₂ with
    ⟨st₃, θ₃, ρ₃, w₃, items₃, hlen₃, hstar₃_v, hP₃, hinv₃, hσ₃, hθ₃, hsol₃, hnar₃, hspec₃, huniq₃⟩
  have hstar₃ : VNAURDerivStar A R Δ st₂ st₃ := vnaurStar_of_vnauStar_emptyP hP₂ hstar₃_v
  have hX_st₃ : PlanR.WellTyped p (entries.map fun e ↦ (ρ₃ (f₂ e.var), w₃ (f₂ e.var))) ∧
      st₃.subst.hvarMap X =
        PlanR.buildHedge p (entries.map fun e ↦ (ρ₃ (f₂ e.var), w₃ (f₂ e.var))) := by
    have h1 := (PlanR.buildHedge_apply_susp hθ₃).1 p (entries.map fun e ↦ (1, f₂ e.var)) hX_st₂.1
    have hmap_eq : (entries.map fun e ↦ ((1 : AtomPerm Atom), f₂ e.var)).map
        (fun pr ↦ (pr.1 * ρ₃ pr.2, w₃ pr.2)) =
        entries.map fun e ↦ (ρ₃ (f₂ e.var), w₃ (f₂ e.var)) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap_eq] at h1
    refine ⟨h1.1, ?_⟩
    rw [hσ₃, Subst.comp_hvarMap, hX_st₂.2, h1.2]
  -- Step 6: Pick canonical representative `(repP k, repV k)` for every `LeafKeyR` in `items₃`.
  let repP : LeafKeyR IVar HVar → AtomPerm Atom := fun k ↦
    if h : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k then
      items₃[Classical.choose h]'(Classical.choose (Classical.choose_spec h)) |>.2.1
    else 1
  let repV : LeafKeyR IVar HVar → Var IVar HVar := fun k ↦
    if h : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k then
      items₃[Classical.choose h]'(Classical.choose (Classical.choose_spec h)) |>.2.2
    else .hvar X
  have hhas_key : ∀ k, (∃ idx, ∃ (hidx : idx < tags.length), tags[idx].1 = k) →
      ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k := by
    rintro k ⟨idx, hidx, hEq⟩
    have hidx₂ : idx < items₂.length := by simp [items₂]; omega
    have hidx₃ : idx < items₃.length := by rw [hlen₃]; exact hidx₂
    have hsp := (hspec₃ idx hidx₂).1
    refine ⟨idx, hidx₃, hsp.trans ?_⟩
    simpa [items₂] using hEq
  have hrep_spec : ∀ k (h : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k),
      AtomPerm.IsBasedOn A (repP k) ∧
      ∃ e ∈ st₃.S, e.var = repV k ∧
        AlphaEqHedge Δ (permActHedge (repP k) (baseL k)) e.lhs ∧
        AlphaEqHedge Δ (permActHedge (repP k) (baseR k)) e.rhs := by
    intro k h
    let idx := Classical.choose h
    have hidx : idx < items₃.length := Classical.choose (Classical.choose_spec h)
    have hEq : items₃[idx].1 = k := Classical.choose_spec (Classical.choose_spec h)
    have hidx₂ : idx < items₂.length := by rw [← hlen₃]; exact hidx
    rcases hspec₃ idx hidx₂ with ⟨_, _, _, hπA, e, heS, hev, hL, hR⟩
    simp only [repP, repV, h, ↓reduceDIte]
    exact ⟨hπA, e, heS, hev, by rwa [hEq] at hL, by rwa [hEq] at hR⟩
  have hrep_ivar : ∀ k (h : ∃ idx, ∃ (hidx : idx < items₃.length), items₃[idx].1 = k),
      (∃ t₁, baseL k = [.term t₁]) → (∃ t₂, baseR k = [.term t₂]) →
      ∃ x, repV k = .ivar x := by
    intro k h ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    rcases hrep_spec k h with ⟨_, e, heS, hev, hL, hR⟩
    rw [ht₁] at hL; rw [ht₂] at hR
    have heL : ∃ u₁, e.lhs = [.term u₁] := by
      rcases he_eq : e.lhs with _ | ⟨r₁, rs₁⟩
      · rw [he_eq] at hL; simp at hL
      · rw [he_eq, permActHedge_cons, permActHedge_nil, permActElem_term,
          alphaEqHedge_cons_cons] at hL
        have hrs : rs₁ = [] := by simpa using (alphaEqHedge_length hL.2).symm
        subst hrs
        cases r₁ with | hvar _ _ => simp at hL | term u₁ => exact ⟨u₁, rfl⟩
    have heR : ∃ u₂, e.rhs = [.term u₂] := by
      rcases he_eq : e.rhs with _ | ⟨r₂, rs₂⟩
      · rw [he_eq] at hR; simp at hR
      · rw [he_eq, permActHedge_cons, permActHedge_nil, permActElem_term,
          alphaEqHedge_cons_cons] at hR
        have hrs : rs₂ = [] := by simpa using (alphaEqHedge_length hR.2).symm
        subst hrs
        cases r₂ with | hvar _ _ => simp at hR | term u₂ => exact ⟨u₂, rfl⟩
    rw [← hev]; exact hnar₃ e heS heL heR
  -- Step 7: Construct matching substitution `γ : G ⪯ ⟨st₃.ctx, st₃.subst.hvarMap X⟩`.
  have hIV_term : ∀ x, Var.ivar x ∈ varsHedge G.term →
      PlanR.WellTyped (pIV x) ((List.finRange (lsIV x).length).map fun k ↦
        ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))) ∧
      ∃ t, PlanR.buildHedge (pIV x) ((List.finRange (lsIV x).length).map fun k ↦
        ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))) = [.term t] := by
    intro x hx
    have hwt := PlanR.valid_wellTyped_and_term (hvIV x) (vs := (List.finRange (lsIV x).length).map
      fun k ↦ ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))) (by simp)
      (fun k hk ht₁ ht₂ ↦ by
        have hhas := hhas_key (Sum.inl (x, k)) (hcovIV x hx k hk)
        have hb := hbaseIV x k hk
        simpa using hrep_ivar _ hhas (by simpa [hb.1] using ht₁) (by simpa [hb.2] using ht₂))
    exact ⟨hwt.1, hwt.2 ⟨_, rfl⟩ ⟨_, rfl⟩⟩
  have hHV_wt : ∀ W, Var.hvar W ∈ varsHedge G.term →
      PlanR.WellTyped (pHV W) ((List.finRange (lsHV W).length).map fun k ↦
        ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1)))) := by
    intro W hW
    exact (PlanR.valid_wellTyped_and_term (hvHV W) (vs := (List.finRange (lsHV W).length).map
      fun k ↦ ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1)))) (by simp)
      (fun k hk ht₁ ht₂ ↦ by
        have hhas := hhas_key (Sum.inr (W, k)) (hcovHV W hW k hk)
        have hb := hbaseHV W k hk
        simpa using hrep_ivar _ hhas (by simpa [hb.1] using ht₁) (by simpa [hb.2] using ht₂))).1
  let activeVars : Finset (Var IVar HVar) := varsHedge G.term ∪ FreshCtx.vars G.ctx
  let γ : Subst Atom Func IVar HVar :=
    { ivarMap := fun x ↦
        if hx : Var.ivar x ∈ varsHedge G.term then Classical.choose (hIV_term x hx).2
        else if hne : G.ctx.Nonempty then
          if Var.ivar x ∈ FreshCtx.vars G.ctx then
            Term.abs (Classical.choose hne).1 (.atom (Classical.choose hne).1)
          else .ivar 1 x
        else .ivar 1 x
      hvarMap := fun W ↦
        if Var.hvar W ∈ varsHedge G.term then
          PlanR.buildHedge (pHV W) ((List.finRange (lsHV W).length).map fun k ↦
            ((repP (Sum.inr (W, k.1)))⁻¹, repV (Sum.inr (W, k.1))))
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
  have hγ_hedge : PlanR.buildHedge p (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) =
      γ.applyHedge G.term :=
    hrec γ repP repV
      (fun x hx ↦ ⟨(hIV_term x hx).1, by
        simp only [γ, hx, ↓reduceDIte]
        exact (Classical.choose_spec (hIV_term x hx).2).symm⟩)
      (fun W hW ↦ ⟨hHV_wt W hW, by simp [γ, hW]⟩)
  have hwt_γ : PlanR.WellTyped p (tags.map fun tg ↦ (tg.2 * (repP tg.1)⁻¹, repV tg.1)) := by
    refine (PlanR.valid_wellTyped_and_term hv_p (by simp [htags])
      (fun k hk ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_)).1
    have hk_tg : k < tags.length := by omega
    have hhas := hhas_key tags[k].1 ⟨k, hk_tg, rfl⟩
    rcases hleaf k hk with ⟨_, hL, hR⟩
    have hbL : ∃ s₁, baseL tags[k].1 = [.term s₁] := by
      rcases hbl : baseL tags[k].1 with _ | ⟨r₁, rs₁⟩
      · rw [hbl, permActHedge_nil, hu₁] at hL; simp at hL
      · rw [hbl, permActHedge_cons, hu₁, alphaEqHedge_cons_cons] at hL
        have hrs : rs₁ = [] := by simpa using alphaEqHedge_length hL.2
        subst hrs
        cases r₁ with | hvar _ _ => simp at hL | term s₁ => exact ⟨s₁, rfl⟩
    have hbR : ∃ s₂, baseR tags[k].1 = [.term s₂] := by
      rcases hbr : baseR tags[k].1 with _ | ⟨r₂, rs₂⟩
      · rw [hbr, permActHedge_nil, hu₂] at hR; simp at hR
      · rw [hbr, permActHedge_cons, hu₂, alphaEqHedge_cons_cons] at hR
        have hrs : rs₂ = [] := by simpa using alphaEqHedge_length hR.2
        subst hrs
        cases r₂ with | hvar _ _ => simp at hR | term s₂ => exact ⟨s₂, rfl⟩
    simpa [List.getElem_map] using hrep_ivar tags[k].1 hhas hbL hbR
  -- Step 8: Prove `MoreGeneral G ⟨st₃.ctx, st₃.subst.hvarMap X⟩` via `γ`.
  have hmg_mid : MoreGeneral G ⟨st₃.ctx, st₃.subst.hvarMap X⟩ := by
    rw [moreGeneral_iff]
    refine ⟨γ, ?_, ?_⟩
    · intro ⟨a, v⟩ hp
      have haA : a ∈ A := (FreshCtx.isBasedOn_iff.mp hΓG_A) (a, v) hp
      have hfr1_v : FreshHedge Δ a (σ₁.applyVar v) := hfr1 (a, v) hp
      have hfr2_v : FreshHedge Δ a (σ₂.applyVar v) := hfr2 (a, v) hp
      have hleaf_ctx : ∀ (k : LeafKeyR IVar HVar)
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
        · have hγx : [HedgeElem.term (γ.ivarMap x)] = PlanR.buildHedge (pIV x)
              ((List.finRange (lsIV x).length).map fun k ↦
                ((repP (Sum.inl (x, k.1)))⁻¹, repV (Sum.inl (x, k.1)))) := by
            simp only [γ, hx, ↓reduceDIte]
            exact (Classical.choose_spec (hIV_term x hx).2).symm
          rw [hγx]
          apply PlanR.valid_fresh (hvIV x) (by simp) (hIV_term x hx).1 _ a haA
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
          apply PlanR.valid_fresh (hvHV W) (by simp) (hHV_wt W hW) _ a haA
            (by simpa using hfr1_v) (by simpa using hfr2_v)
          intro k hk b hbA hfL hfR
          have hhas := hhas_key (Sum.inr (W, k)) (hcovHV W hW k hk)
          have hb := hbaseHV W k hk
          simpa using hleaf_ctx _ hhas b hbA (by simpa [hb.1] using hfL) (by simpa [hb.2] using hfR)
        · have hWC : Var.hvar W ∈ FreshCtx.vars G.ctx :=
            FreshCtx.mem_vars_iff.mpr ⟨(a, .hvar W), hp, rfl⟩
          simp [γ, hW, hWC]
    · rw [← hγ_hedge, hX_st₃.2]
      apply PlanR.buildHedge_alphaEq.1 p _ _ (by rw [List.length_map, htags, hv_p.length_eq])
        (by rw [List.length_map, hlen_ent, hv_p.length_eq]) hwt_γ hX_st₃.1
      intro k hk
      have hk_ls : k < ls.length := by rw [hv_p.length_eq]; exact hk
      have hk_tg : k < tags.length := by omega
      have hk_ent : k < entries.length := by omega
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
  -- Step 9: Phase 3 — reach a final `VNAU_R` state from `st₃` while preserving `⪯`.
  rcases vnau_reach_final_from_empty_P (X := X) st₃ hP₃ with
    ⟨st_fin, hstar_fin_v, hP_fin, hfin_v, hmg_fin⟩
  have hstar_fin : VNAURDerivStar A R Δ st₃ st_fin :=
    vnaurStar_of_vnauStar_emptyP hP₃ hstar_fin_v
  have hfin : IsFinalStateR A R Δ st_fin :=
    (isFinalStateR_iff_isFinalState_of_emptyP hP_fin).mpr hfin_v
  have hstar_all : VNAURDerivStar A R Δ (State.init X l r) st_fin := by
    rw [hinit_eq]
    exact ((hstar₁.trans hstar₂).trans hstar₃).trans hstar_fin
  have hplus : VNAURDerivPlus A R Δ (State.init X l r) st_fin := by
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

/-- **Completeness of `VNAU_R` for `rlcs`** (Section 5): specialization of `vnaur_completeness`
to the longest-common-subsequence rigidity function `rlcs`. -/
public theorem vnaur_completeness_rlcs [DecidableEq Atom] [DecidableEq Func]
    [DecidableEq IVar] [DecidableEq HVar] [Infinite IVar] [Infinite HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {X : HVar} {l r : Hedge Atom Func IVar HVar} {G : TermInCtx Atom Func IVar HVar}
    (hl : Hedge.IsBasedOn A l) (hr : Hedge.IsBasedOn A r)
    (hXl : Var.hvar X ∉ varsHedge l) (hXr : Var.hvar X ∉ varsHedge r)
    (hgen : IsRGeneralization A rlcs ⟨Δ, l⟩ ⟨Δ, r⟩ G) :
    ∃ (S : Finset (AUP Atom Func IVar HVar)) (Γ : FreshCtx Atom IVar HVar)
      (σ : Subst Atom Func IVar HVar),
      VNAURDerivPlus A rlcs Δ (State.init X l r) ⟨∅, S, Γ, σ⟩ ∧
      IsFinalStateR A rlcs Δ ⟨∅, S, Γ, σ⟩ ∧
      MoreGeneral G ⟨Γ, σ.hvarMap X⟩ :=
  vnaur_completeness rlcs_isEquivariant hl hr hXl hXr hgen

end RigidCompleteness

end Papers.arxiv_2509_25023
