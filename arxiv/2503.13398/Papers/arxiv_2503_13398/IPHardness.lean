module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.IPBackwardStep1

/-!
# NP-Hardness Reduction for the Interesting Path Problem (Section 2)

Formalizes Step 2 of the backward direction (`ipReduction Φ ∈ ipLanguage → Φ.IsSatisfiable`) and
the main iff-equivalence (`ipReduction_mem_ipLanguage_iff`) of Theorem 1 / Claim (`\label{thm:ip}`,
`main.tex:256-406`, illustrated in `figs/pic2.pdf`) of De Carufel,
Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, "Deciding if a DAG is Interesting
is Hard"):

1. **Step 2 (`bwd_satisfiable_of_score`)**: using Step 1 (`bwd_step1_all_typeT_at_pos5`), the `3m`
   6-edge paths force each variable gadget `i` to take a consistent truth assignment `τ i` and
   force all `m` clause gadgets to extend to `4`-edge paths ending with satisfied type-U edges.
2. **Main equivalence (`ipReduction_mem_ipLanguage_iff`)**:
   `ipReduction Φ ∈ ipLanguage ↔ Φ.IsSatisfiable` for every `IsIPReadyThreeSAT Φ`.

## Main declarations

- `Papers.arxiv_2503_13398.bwd_satisfiable_of_score`
- `Papers.arxiv_2503_13398.ipReduction_mem_ipLanguage_iff`

## Source correspondence

- `main.tex` (`\label{thm:ip}`, lines 256–406; `figs/pic2.pdf`):
  `bwd_satisfiable_of_score`, `ipReduction_mem_ipLanguage_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

private lemma mem_len6_arc_u_t {Φ : ThreeSATInstance}
    {i i' : Fin Φ.numVars} {r r₁ : Fin (ipVarOccCount Φ i)}
    {r' : Fin (ipVarOccCount Φ i')} {mid : IPVert Φ}
    (h : (IPVert.u i' r', IPVert.t i') ∈
      Digraph.listArcs [IPVert.s i, .t1 i r, .t2 i r, .v i r, mid, .u i r₁, .t i]) :
    (⟨i', r'⟩ : Σ k, Fin (ipVarOccCount Φ k)) = ⟨i, r₁⟩ := by
  simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
    List.not_mem_nil, Prod.mk.injEq, IPVert.u.injEq, IPVert.t.injEq, reduceCtorEq,
    false_and, and_false, false_or, or_false] at h
  obtain ⟨⟨rfl, hr⟩, _⟩ := h
  cases hr
  rfl

private lemma mem_len6_v_ybar {Φ : ThreeSATInstance}
    {i : Fin Φ.numVars} {r : Fin (ipVarOccCount Φ i)} {P : List (IPVert Φ)}
    (h6 : ∃ (i₁ : Fin Φ.numVars) (r₁ : Fin (ipVarOccCount Φ i₁)),
      P = [.s i₁, .t1 i₁ r₁, .t2 i₁ r₁, .v i₁ r₁, .y i₁ r₁, .u i₁ r₁, .t i₁] ∨
      P = [.s i₁, .t1 i₁ r₁, .t2 i₁ r₁, .v i₁ r₁, .ybar i₁ r₁, .u i₁ (nextOcc r₁), .t i₁])
    (hmem : (IPVert.v i r, IPVert.ybar i r) ∈ Digraph.listArcs P) :
    P = [.s i, .t1 i r, .t2 i r, .v i r, .ybar i r, .u i (nextOcc r), .t i] := by
  obtain ⟨i₁, r₁, rfl | rfl⟩ := h6
  · simp at hmem
  · simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
      List.not_mem_nil, Prod.mk.injEq, IPVert.v.injEq, IPVert.ybar.injEq, reduceCtorEq,
      and_false, false_or, or_false] at hmem
    obtain ⟨⟨rfl, hr⟩, _⟩ := hmem
    cases hr
    rfl

private lemma length_filter_or_of_disjoint {α : Type*} (L : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ L, !(p x && q x) = true) :
    (L.filter p).length + (L.filter q).length = (L.filter fun x ↦ p x || q x).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := hdisj x List.mem_cons_self
    have ih' := ih fun y hy ↦ hdisj y (List.mem_cons_of_mem x hy)
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

private lemma length_filter_and_split {α : Type*} (L : List α) (p q : α → Bool) :
    (L.filter p).length =
      (L.filter fun x ↦ p x && !q x).length + (L.filter fun x ↦ p x && q x).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

/-- Backward direction of the Section 2 Claim (`main.tex:345-403`): any edge-disjoint path
partition of `ipReductionGraph Φ` with interestingness score at least
`Real.logb 2 (ipReductionTarget Φ : ℝ)` yields a satisfying assignment for `Φ`. -/
theorem bwd_satisfiable_of_score {Φ : ThreeSATInstance} (hΦ : IsIPReadyThreeSAT Φ)
    (pathsV : List (List (Fin (ipReductionGraph Φ).numVerts)))
    (hpart : IsPathPartition (ipReductionGraph Φ) pathsV)
    (hscore : Real.logb 2 (ipReductionTarget Φ : ℝ) ≤ collectionScore (ipReductionGraph Φ) pathsV) :
    Φ.IsSatisfiable := by
  let m := Φ.clauses.length
  have hm : 1 ≤ m := hΦ.one_le_numClauses
  let paths := pathsV.map (List.map (ipVertEquivVert Φ).symm)
  have hperm := paths_flatMap_arcs_perm hpart
  have hnd_all : (paths.flatMap Digraph.listArcs).Nodup :=
    hperm.nodup_iff.mpr (ipAllArcs_nodup Φ)
  have hch_all : ∀ P ∈ paths, P.IsChain (ipAdj Φ) := by
    intro P hP; obtain ⟨PV, hPV, rfl⟩ := List.mem_map.mp hP
    rw [List.isChain_map]; exact (hpart.1 PV hPV).1.2.2.imp fun u v hadj ↦ hadj
  have hlen_pos : ∀ P ∈ paths, 1 ≤ (Digraph.listArcs P).length := by
    intro P hP; obtain ⟨PV, hPV, rfl⟩ := List.mem_map.mp hP
    have h2 := (hpart.1 PV hPV).2
    cases PV with
    | nil => simp at h2
    | cons a rest =>
      cases rest with
      | nil => simp at h2
      | cons _ _ => simp
  have hstep1 := bwd_step1_all_typeT_at_pos5 hΦ hpart hscore
  let paths6 := paths.filter fun P ↦ decide ((Digraph.listArcs P).length = 6)
  let pathsRest := paths.filter fun P ↦ !decide ((Digraph.listArcs P).length = 6)
  have hpaths_perm : paths.Perm (paths6 ++ pathsRest) := by
    simpa [paths6, pathsRest] using
      (List.filter_append_perm (fun P ↦ decide ((Digraph.listArcs P).length = 6)) paths).symm
  have harcs_perm : (paths.flatMap Digraph.listArcs).Perm
      (paths6.flatMap Digraph.listArcs ++ pathsRest.flatMap Digraph.listArcs) := by
    rw [← List.flatMap_append]; exact hpaths_perm.flatMap fun _ _ ↦ List.Perm.refl _
  have hnd6 : (paths6.flatMap Digraph.listArcs).Nodup :=
    (List.nodup_append.mp (harcs_perm.nodup_iff.mp hnd_all)).1
  have hndRest : (pathsRest.flatMap Digraph.listArcs).Nodup :=
    (List.nodup_append.mp (harcs_perm.nodup_iff.mp hnd_all)).2.1
  have hdisj6Rest : List.Disjoint (paths6.flatMap Digraph.listArcs)
      (pathsRest.flatMap Digraph.listArcs) :=
    fun _ ha hb ↦ (List.nodup_append.mp (harcs_perm.nodup_iff.mp hnd_all)).2.2 _ ha _ hb rfl
  have h6_form : ∀ P ∈ paths6, ∃ (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)),
      P = [.s i, .t1 i r, .t2 i r, .v i r, .y i r, .u i r, .t i] ∨
      P = [.s i, .t1 i r, .t2 i r, .v i r, .ybar i r, .u i (nextOcc r), .t i] := by
    intro P hP; simp only [paths6, List.mem_filter, decide_eq_true_eq] at hP
    exact ipChain_len6_eq (hch_all P hP.1) hP.2
  have hRest_lt5 : ∀ P ∈ pathsRest, ∀ e ∈ Digraph.listArcs P, ipRank e.1 < 5 := by
    intro P hP e he
    simp only [pathsRest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hP
    rcases hstep1 P hP.1 with h6 | hlt
    · exact absurd h6 hP.2
    · exact hlt e he
  have htypeT_in6 : ∀ (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)),
      (IPVert.u i r, IPVert.t i) ∈ paths6.flatMap Digraph.listArcs := by
    intro i r
    have hmem : (IPVert.u i r, IPVert.t i) ∈ paths.flatMap Digraph.listArcs :=
      hperm.mem_iff.mpr ((mem_ipAllArcs_iff _).mpr rfl)
    rw [harcs_perm.mem_iff, List.mem_append] at hmem
    rcases hmem with h6 | hrest
    · exact h6
    · obtain ⟨P, hP, heP⟩ := List.mem_flatMap.mp hrest
      have hlt := hRest_lt5 P hP _ heP; simp at hlt
  have h6_arcs_len : (paths6.flatMap Digraph.listArcs).length = 6 * paths6.length := by
    rw [List.length_flatMap]
    have hconst : ∀ P ∈ paths6, (Digraph.listArcs P).length = 6 := by
      intro P hP; simp only [paths6, List.mem_filter, decide_eq_true_eq] at hP; exact hP.2
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  have h6_len : paths6.length = 3 * m := by
    let f6 : List (IPVert Φ) → IPVert Φ × IPVert Φ :=
      fun P ↦ (Digraph.listArcs P)[5]?.getD (.t ⟨0, hΦ.1⟩, .t ⟨0, hΦ.1⟩)
    have hf6_inj : ∀ P₁ ∈ paths6, ∀ P₂ ∈ paths6, f6 P₁ = f6 P₂ → P₁ = P₂ := by
      intro P₁ hP₁ P₂ hP₂ hgeq
      have hm1 : f6 P₁ ∈ Digraph.listArcs P₁ := by
        obtain ⟨i, r, rfl | rfl⟩ := h6_form P₁ hP₁ <;> simp [f6]
      have hm2 : f6 P₂ ∈ Digraph.listArcs P₂ := by
        obtain ⟨i, r, rfl | rfl⟩ := h6_form P₂ hP₂ <;> simp [f6]
      rw [hgeq] at hm1
      exact eq_of_mem_listArcs_of_nodup Digraph.listArcs hnd6 hP₁ hP₂ hm1 hm2
    have hnd_p6 : paths6.Nodup :=
      nodup_of_nodup_flatMap_ne_nil Digraph.listArcs hnd6 fun P hP hnil ↦ by
        obtain ⟨i, r, rfl | rfl⟩ := h6_form P hP <;> simp at hnil
    have hsub : paths6.map f6 ⊆ (ipAllArcs Φ).filter fun e ↦ decide (¬ ipRank e.1 < 5) := by
      intro e he; obtain ⟨P, hP, rfl⟩ := List.mem_map.mp he
      obtain ⟨i, r, rfl | rfl⟩ := h6_form P hP <;>
        simp [f6, mem_ipAllArcs_iff, ipAdj_apply]
    have hle1 : paths6.length ≤ 3 * m := by
      have hc := Finset.card_le_card (fun x hx ↦
        List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
      rw [List.toFinset_card_of_nodup (hnd_p6.map_on hf6_inj), List.length_map] at hc
      exact hc.trans ((List.toFinset_card_le _).trans (by rw [(ipAllArcs_filter_counts Φ).2.1]))
    have hge1 : 3 * m ≤ paths6.length := by
      let gT : (Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i)) → List (IPVert Φ) :=
        fun p ↦ Classical.choose (List.mem_flatMap.mp (htypeT_in6 p.1 p.2))
      have hgT_mem :
          ∀ p, gT p ∈ paths6 ∧ (IPVert.u p.1 p.2, IPVert.t p.1) ∈ Digraph.listArcs (gT p) :=
        fun p ↦ Classical.choose_spec (List.mem_flatMap.mp (htypeT_in6 p.1 p.2))
      have hgT_inj : Function.Injective gT := by
        intro p₁ p₂ hgeq
        have hm1 := (hgT_mem p₁).2
        have hm2 := (hgT_mem p₂).2
        rw [hgeq] at hm1
        obtain ⟨i, r, hP | hP⟩ := h6_form (gT p₂) (hgT_mem p₂).1 <;> rw [hP] at hm1 hm2
        · exact (mem_len6_arc_u_t hm1).trans (mem_len6_arc_u_t hm2).symm
        · exact (mem_len6_arc_u_t hm1).trans (mem_len6_arc_u_t hm2).symm
      have hc := Finset.card_le_card (s := ((allOccPairs Φ).map gT).toFinset)
        (t := paths6.toFinset) (fun x hx ↦ List.mem_toFinset.mpr (by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
          exact (hgT_mem p).1))
      rw [List.toFinset_card_of_nodup ((allOccPairs_nodup Φ).map hgT_inj), List.length_map,
        allOccPairs_length] at hc
      exact hc.trans (List.toFinset_card_le _)
    omega
  have hocc_in6 : ∀ (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)),
      ∃ P ∈ paths6,
        P = [.s i, .t1 i r, .t2 i r, .v i r, .y i r, .u i r, .t i] ∨
        P = [.s i, .t1 i r, .t2 i r, .v i r, .ybar i r, .u i (nextOcc r), .t i] := by
    intro i r
    let f3 : List (IPVert Φ) → Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i) :=
      fun P ↦ match P with
        | _ :: _ :: IPVert.t2 i' r' :: _ => ⟨i', r'⟩
        | _ => ⟨i, r⟩
    have hf3_eq : ∀ P ∈ paths6,
        P = [.s (f3 P).1, .t1 (f3 P).1 (f3 P).2, .t2 (f3 P).1 (f3 P).2, .v (f3 P).1 (f3 P).2,
              .y (f3 P).1 (f3 P).2, .u (f3 P).1 (f3 P).2, .t (f3 P).1] ∨
        P = [.s (f3 P).1, .t1 (f3 P).1 (f3 P).2, .t2 (f3 P).1 (f3 P).2, .v (f3 P).1 (f3 P).2,
              .ybar (f3 P).1 (f3 P).2, .u (f3 P).1 (nextOcc (f3 P).2), .t (f3 P).1] := by
      intro P hP; obtain ⟨i', r', hP' | hP'⟩ := h6_form P hP <;> subst hP' <;> simp [f3]
    have hf3_inj : ∀ P₁ ∈ paths6, ∀ P₂ ∈ paths6, f3 P₁ = f3 P₂ → P₁ = P₂ := by
      intro P₁ hP₁ P₂ hP₂ hfeq
      have hm1 : (IPVert.t2 (f3 P₁).1 (f3 P₁).2, IPVert.v (f3 P₁).1 (f3 P₁).2) ∈
          Digraph.listArcs P₁ := by
        obtain ⟨i', r', rfl | rfl⟩ := h6_form P₁ hP₁ <;> simp [f3]
      have hm2 : (IPVert.t2 (f3 P₂).1 (f3 P₂).2, IPVert.v (f3 P₂).1 (f3 P₂).2) ∈
          Digraph.listArcs P₂ := by
        obtain ⟨i', r', rfl | rfl⟩ := h6_form P₂ hP₂ <;> simp [f3]
      rw [hfeq] at hm1
      exact eq_of_mem_listArcs_of_nodup Digraph.listArcs hnd6 hP₁ hP₂ hm1 hm2
    have hnd_p6 : paths6.Nodup :=
      nodup_of_nodup_flatMap_ne_nil Digraph.listArcs hnd6 fun P hP hnil ↦ by
        obtain ⟨i', r', rfl | rfl⟩ := h6_form P hP <;> simp at hnil
    have hset : (paths6.map f3).toFinset = (allOccPairs Φ).toFinset := by
      refine Finset.eq_of_subset_of_card_le
        (fun x _ ↦ List.mem_toFinset.mpr (mem_allOccPairs _)) ?_
      rw [List.toFinset_card_of_nodup (hnd_p6.map_on hf3_inj),
        List.toFinset_card_of_nodup (allOccPairs_nodup Φ), List.length_map, h6_len,
        allOccPairs_length]
    have hmem : (⟨i, r⟩ : Σ i : Fin Φ.numVars, Fin (ipVarOccCount Φ i)) ∈ paths6.map f3 :=
      List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr (mem_allOccPairs _))
    obtain ⟨P, hP, hfeq⟩ := List.mem_map.mp hmem
    refine ⟨P, hP, ?_⟩
    rcases hf3_eq P hP with h | h <;> rw [hfeq] at h <;> [exact Or.inl h; exact Or.inr h]
  let branchTrue : (i : Fin Φ.numVars) → Fin (ipVarOccCount Φ i) → Prop :=
    fun i r ↦ (IPVert.v i r, IPVert.ybar i r) ∈ paths6.flatMap Digraph.listArcs
  have hbranch_step : ∀ (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)),
      branchTrue i r → branchTrue i (nextOcc r) := by
    intro i r hbr
    obtain ⟨P₁, hP₁, he₁⟩ := List.mem_flatMap.mp hbr
    have hP₁' := mem_len6_v_ybar (h6_form P₁ hP₁) he₁
    have hu_in_P₁ : (IPVert.u i (nextOcc r), IPVert.t i) ∈ Digraph.listArcs P₁ := by
      rw [hP₁']; simp
    obtain ⟨P₂, hP₂, hP₂' | hP₂'⟩ := hocc_in6 i (nextOcc r)
    · have hu_in_P₂ : (IPVert.u i (nextOcc r), IPVert.t i) ∈ Digraph.listArcs P₂ := by
        rw [hP₂']; simp
      have hPeq := eq_of_mem_listArcs_of_nodup Digraph.listArcs hnd6 hP₁ hP₂ hu_in_P₁ hu_in_P₂
      rw [hP₁', hP₂'] at hPeq
      have hvy : (IPVert.v i r, IPVert.ybar i r) ∈
          Digraph.listArcs [.s i, .t1 i (nextOcc r), .t2 i (nextOcc r),
            .v i (nextOcc r), .y i (nextOcc r), .u i (nextOcc r), .t i] := by
        rw [← hPeq]; simp
      simp at hvy
    · refine List.mem_flatMap.mpr ⟨P₂, hP₂, ?_⟩
      rw [hP₂']; simp
  have hbranch_iff : ∀ (i : Fin Φ.numVars) (r₁ r₂ : Fin (ipVarOccCount Φ i)),
      branchTrue i r₁ ↔ branchTrue i r₂ := by
    suffices h : ∀ (i : Fin Φ.numVars) (r₁ r₂ : Fin (ipVarOccCount Φ i)),
        branchTrue i r₁ → branchTrue i r₂ from fun i r₁ r₂ ↦ ⟨h i r₁ r₂, h i r₂ r₁⟩
    intro i r₁ r₂ h1
    obtain ⟨k, rfl⟩ := nextOcc_iterate_surj i r₁ r₂
    induction k with
    | zero => exact h1
    | succ k ih => rw [Function.iterate_succ_apply']; exact hbranch_step i _ ih
  classical
  let τ : Fin Φ.numVars → Bool := fun i ↦ decide (∃ r, branchTrue i r)
  have hu_rest_iff : ∀ (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)),
      ((IPVert.y i r, IPVert.u i r) ∈ pathsRest.flatMap Digraph.listArcs ↔ τ i = true) ∧
      ((IPVert.ybar i r, IPVert.u i (nextOcc r)) ∈ pathsRest.flatMap Digraph.listArcs ↔
        τ i = false) := by
    intro i r
    have h6_mem : ∀ (P : List (IPVert Φ)), P ∈ paths6 →
        ((IPVert.y i r, IPVert.u i r) ∈ Digraph.listArcs P ↔
          P = [.s i, .t1 i r, .t2 i r, .v i r, .y i r, .u i r, .t i]) ∧
        ((IPVert.ybar i r, IPVert.u i (nextOcc r)) ∈ Digraph.listArcs P ↔
          P = [.s i, .t1 i r, .t2 i r, .v i r, .ybar i r, .u i (nextOcc r), .t i]) := by
      intro P hP; obtain ⟨i', r', hP' | hP'⟩ := h6_form P hP <;> subst hP'
      · constructor
        · simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
            List.not_mem_nil, Prod.mk.injEq, IPVert.y.injEq, IPVert.u.injEq, reduceCtorEq,
            and_false, false_or, or_false]
          constructor
          · rintro ⟨⟨rfl, h2⟩, _⟩; cases h2; rfl
          · intro h; cases h; simp
        · simp
      · constructor
        · simp
        · simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
            List.not_mem_nil, Prod.mk.injEq, IPVert.ybar.injEq, IPVert.u.injEq, reduceCtorEq,
            and_false, false_or, or_false]
          constructor
          · rintro ⟨⟨rfl, h2⟩, _⟩; cases h2; rfl
          · intro h; cases h; simp
    have hy_all : (IPVert.y i r, IPVert.u i r) ∈ paths.flatMap Digraph.listArcs :=
      hperm.mem_iff.mpr ((mem_ipAllArcs_iff _).mpr ⟨rfl, rfl⟩)
    have hyb_all : (IPVert.ybar i r, IPVert.u i (nextOcc r)) ∈ paths.flatMap Digraph.listArcs :=
      hperm.mem_iff.mpr ((mem_ipAllArcs_iff _).mpr ⟨rfl, rfl⟩)
    rw [harcs_perm.mem_iff, List.mem_append] at hy_all hyb_all
    obtain ⟨P₀, hP₀, hP₀_eq⟩ := hocc_in6 i r
    have hτ_iff : τ i = true ↔ branchTrue i r := by
      simp only [τ, decide_eq_true_eq]
      exact ⟨fun ⟨r', hr'⟩ ↦ (hbranch_iff i r' r).mp hr', fun hr ↦ ⟨r, hr⟩⟩
    constructor
    · constructor
      · intro hy_rest
        by_contra hnt
        have hnbr : ¬ branchTrue i r := fun hb ↦ hnt (hτ_iff.mpr hb)
        rcases hP₀_eq with hP₀' | hP₀'
        · have hy_in6 : (IPVert.y i r, IPVert.u i r) ∈ paths6.flatMap Digraph.listArcs :=
            List.mem_flatMap.mpr ⟨P₀, hP₀, (h6_mem P₀ hP₀).1.mpr hP₀'⟩
          exact hdisj6Rest hy_in6 hy_rest
        · exact hnbr (List.mem_flatMap.mpr ⟨P₀, hP₀, by rw [hP₀']; simp⟩)
      · intro hτt
        obtain ⟨P₁, hP₁, he₁⟩ := List.mem_flatMap.mp (hτ_iff.mp hτt)
        rcases hy_all with hy6 | hy_rest
        · obtain ⟨P₂, hP₂, he₂⟩ := List.mem_flatMap.mp hy6
          have hP₂' := (h6_mem P₂ hP₂).1.mp he₂
          have hP₁' := mem_len6_v_ybar (h6_form P₁ hP₁) he₁
          have hPeq := eq_of_mem_listArcs_of_nodup Digraph.listArcs hnd6 hP₁ hP₂
            (b := (IPVert.t2 i r, IPVert.v i r)) (by rw [hP₁']; simp) (by rw [hP₂']; simp)
          rw [hP₁', hP₂'] at hPeq; cases hPeq
        · exact hy_rest
    · constructor
      · intro hyb_rest
        by_contra hnt
        have hτt : τ i = true := by cases h : τ i <;> simp [h] at hnt ⊢
        obtain ⟨P₁, hP₁, he₁⟩ := List.mem_flatMap.mp (hτ_iff.mp hτt)
        have hP₁' := mem_len6_v_ybar (h6_form P₁ hP₁) he₁
        have hyb6 :
            (IPVert.ybar i r, IPVert.u i (nextOcc r)) ∈ paths6.flatMap Digraph.listArcs :=
          List.mem_flatMap.mpr ⟨P₁, hP₁, by rw [hP₁']; simp⟩
        exact hdisj6Rest hyb6 hyb_rest
      · intro hτf
        have hnbr : ¬ branchTrue i r := fun hb ↦ by rw [hτ_iff.mpr hb] at hτf; cases hτf
        rcases hyb_all with hyb6 | hyb_rest
        · obtain ⟨P₂, hP₂, he₂⟩ := List.mem_flatMap.mp hyb6
          have hP₂' := (h6_mem P₂ hP₂).2.mp he₂
          exact absurd (List.mem_flatMap.mpr ⟨P₂, hP₂, by rw [hP₂']; simp⟩) hnbr
        · exact hyb_rest
  have hRest_not_t1 :
      ∀ P ∈ pathsRest, ∀ i r, (IPVert.t1 i r, IPVert.t2 i r) ∉ Digraph.listArcs P := by
    intro P hP i r heP
    obtain ⟨P₆, hP₆, hP₆' | hP₆'⟩ := hocc_in6 i r <;>
      exact hdisj6Rest (List.mem_flatMap.mpr ⟨P₆, hP₆, by rw [hP₆']; simp⟩)
        (List.mem_flatMap.mpr ⟨P, hP, heP⟩)
  have hRest_not_t2 :
      ∀ P ∈ pathsRest, ∀ i r, (IPVert.t2 i r, IPVert.v i r) ∉ Digraph.listArcs P := by
    intro P hP i r heP
    obtain ⟨P₆, hP₆, hP₆' | hP₆'⟩ := hocc_in6 i r <;>
      exact hdisj6Rest (List.mem_flatMap.mpr ⟨P₆, hP₆, by rw [hP₆']; simp⟩)
        (List.mem_flatMap.mpr ⟨P, hP, heP⟩)
  have hRest_not_r0 : ∀ P ∈ pathsRest, ∀ e ∈ Digraph.listArcs P, ipRank e.1 ≠ 0 := by
    intro P hP e he hr0
    rcases e with ⟨a, b⟩
    have hadj := ipPath_arcs_adj (hch_all P (List.mem_filter.mp hP).1) he
    cases a <;> simp at hr0
    cases b <;> simp only [ipAdj_apply] at hadj
    subst hadj
    rename_i i r
    obtain ⟨P₆, hP₆, hP₆' | hP₆'⟩ := hocc_in6 i r <;>
      exact hdisj6Rest (List.mem_flatMap.mpr ⟨P₆, hP₆, by rw [hP₆']; simp⟩)
        (List.mem_flatMap.mpr ⟨P, hP, he⟩)
  have hRest_len_le4 : ∀ P ∈ pathsRest, (Digraph.listArcs P).length ≤ 4 := by
    intro P hP
    by_contra hgt; push Not at hgt
    cases P with
    | nil => simp at hgt
    | cons v₀ rest =>
      have hr0 :=
        (ipPath_rank_eq (hch_all _ (List.mem_filter.mp hP).1) v₀ rfl (k := 0) (by omega)).1
      have hr4 :=
        (ipPath_rank_eq (hch_all _ (List.mem_filter.mp hP).1) v₀ rfl (k := 4) (by omega)).1
      have hlt5 := hRest_lt5 _ hP _ (List.getElem_mem (n := 4) (by omega))
      have hne0 := hRest_not_r0 _ hP _ (List.getElem_mem (n := 0) (by omega))
      omega
  have hRest_score : ∀ P ∈ pathsRest,
      pathScore (ipReductionGraph Φ) (mapIPPath Φ P) =
        (if 0 < (Digraph.listArcs P).length then Real.logb 2 2 else 0) +
        (if 1 < (Digraph.listArcs P).length then Real.logb 2 3 else 0) +
        (if 2 < (Digraph.listArcs P).length then Real.logb 2 4 else 0) +
        (if 3 < (Digraph.listArcs P).length then Real.logb 2 5 else 0) := by
    intro P hP
    rw [pathScore_mapIPPath_eq]
    have hle4 := hRest_len_le4 P hP
    have hpos := hlen_pos P (List.mem_filter.mp hP).1
    have hw : ∀ k (hk : k < (Digraph.listArcs P).length),
        (ipWeight Φ (Digraph.listArcs P)[k].1 (Digraph.listArcs P)[k].2 : ℝ) = 1 := by
      intro k hk
      exact_mod_cast ipWeight_eq_one_of_ipRank_lt_five (hRest_lt5 P hP _ (List.getElem_mem hk))
    have hsum_eq : (∑ k : Fin (Digraph.listArcs P).length,
        (ipWeight Φ (Digraph.listArcs P)[k].1 (Digraph.listArcs P)[k].2 : ℝ) *
          Real.logb 2 ((k.1 : ℝ) + 2)) =
        ∑ k ∈ Finset.range (Digraph.listArcs P).length, Real.logb 2 ((k : ℝ) + 2) := by
      calc ∑ k : Fin (Digraph.listArcs P).length,
            (ipWeight Φ (Digraph.listArcs P)[k].1 (Digraph.listArcs P)[k].2 : ℝ) *
              Real.logb 2 ((k.1 : ℝ) + 2)
        _ = ∑ k : Fin (Digraph.listArcs P).length, Real.logb 2 ((k.1 : ℝ) + 2) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [Fin.getElem_fin, hw k.1 k.2, one_mul]
        _ = ∑ k ∈ Finset.range (Digraph.listArcs P).length, Real.logb 2 ((k : ℝ) + 2) :=
            Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.logb 2 ((k : ℝ) + 2)) _
    rw [hsum_eq]
    have hcases : (Digraph.listArcs P).length = 1 ∨ (Digraph.listArcs P).length = 2 ∨
        (Digraph.listArcs P).length = 3 ∨ (Digraph.listArcs P).length = 4 := by omega
    rcases hcases with hlen | hlen | hlen | hlen <;> rw [hlen] <;>
      norm_num [Finset.sum_range_succ]
  let d : ℕ → ℕ :=
    fun k ↦ (pathsRest.filter fun P ↦ decide (k < (Digraph.listArcs P).length)).length
  have hd_sum : d 0 + d 1 + d 2 + d 3 = 11 * m := by
    have htot : (pathsRest.flatMap Digraph.listArcs).length = 11 * m := by
      have h := harcs_perm.length_eq
      rw [List.length_append, hperm.length_eq, ipAllArcs_length, h6_arcs_len, h6_len] at h
      omega
    rw [← htot, List.length_flatMap]
    dsimp only [d]
    have hlen_sum : ∀ P ∈ pathsRest,
        (if 0 < (Digraph.listArcs P).length then 1 else 0) +
        (if 1 < (Digraph.listArcs P).length then 1 else 0) +
        (if 2 < (Digraph.listArcs P).length then 1 else 0) +
        (if 3 < (Digraph.listArcs P).length then 1 else 0) =
          (Digraph.listArcs P).length := by
      intro P hP
      have := hRest_len_le4 P hP
      have := hlen_pos P (List.mem_filter.mp hP).1
      split_ifs <;> omega
    have hcnt_ite : ∀ k : ℕ,
        (pathsRest.filter fun P ↦ decide (k < (Digraph.listArcs P).length)).length =
          (pathsRest.map fun P ↦ if k < (Digraph.listArcs P).length then 1 else 0).sum := by
      intro k
      induction pathsRest with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hkx : k < (Digraph.listArcs x).length <;> simp [hkx, ih]; omega
    rw [hcnt_ite 0, hcnt_ite 1, hcnt_ite 2, hcnt_ite 3,
      ← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left hlen_sum)
  have hnd_rest_paths : pathsRest.Nodup :=
    nodup_of_nodup_flatMap_ne_nil Digraph.listArcs hndRest fun P hP hnil ↦ by
      have := hlen_pos P (List.mem_filter.mp hP).1; rw [hnil] at this; simp at this
  let r := (pathsRest.filter fun P ↦
    decide (1 < (Digraph.listArcs P).length ∧ 3 ≤ ipRank (P.headD (.t ⟨0, hΦ.1⟩)))).length
  have hd3_r_le : d 3 + r ≤ 3 * m := by
    let P_both := pathsRest.filter fun P ↦
      decide (3 < (Digraph.listArcs P).length ∨
        (1 < (Digraph.listArcs P).length ∧ 3 ≤ ipRank (P.headD (.t ⟨0, hΦ.1⟩))))
    have hdisj_br : ∀ P ∈ pathsRest,
        ¬ (3 < (Digraph.listArcs P).length ∧
          (1 < (Digraph.listArcs P).length ∧ 3 ≤ ipRank (P.headD (.t ⟨0, hΦ.1⟩)))) := by
      intro P hP ⟨h3, _, hr3⟩
      cases P with
      | nil => simp at h3
      | cons v₀ rest =>
        have hr := (ipPath_rank_eq (hch_all _ (List.mem_filter.mp hP).1) v₀ rfl (k := 3) h3).1
        have hlt := hRest_lt5 _ hP _ (List.getElem_mem (n := 3) h3)
        simp only [List.headD_cons] at hr3; omega
    have hlen_both : d 3 + r = P_both.length := by
      have h1 := length_filter_or_of_disjoint pathsRest
        (fun P ↦ decide (3 < (Digraph.listArcs P).length))
        (fun P ↦ decide (1 < (Digraph.listArcs P).length ∧ 3 ≤ ipRank (P.headD (.t ⟨0, hΦ.1⟩))))
        fun P hP ↦ Bool.eq_true_of_not_eq_false fun hfalse ↦ by
          have hb : (decide (3 < (Digraph.listArcs P).length) &&
              decide (1 < (Digraph.listArcs P).length ∧
                3 ≤ ipRank (P.headD (.t ⟨0, hΦ.1⟩)))) = true := by
            simpa using hfalse
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
          exact hdisj_br P hP hb
      dsimp only [d, r, P_both]
      rw [h1]
      exact congrArg List.length (List.filter_congr fun P _ ↦ (Bool.decide_or _ _).symm)
    let g4 : List (IPVert Φ) → IPVert Φ × IPVert Φ :=
      fun P ↦ (Digraph.listArcs P)[(Digraph.listArcs P).length - 1]?.getD
        (.t ⟨0, hΦ.1⟩, .t ⟨0, hΦ.1⟩)
    have hg4_mem : ∀ P ∈ P_both,
        g4 P ∈ (pathsRest.flatMap Digraph.listArcs).filter fun e ↦ decide (ipRank e.1 = 4) := by
      intro P hP
      rcases P with _ | ⟨v₀, rest⟩
      · simp [P_both] at hP
      · simp only [P_both, List.mem_filter, decide_eq_true_eq] at hP
        have hpos := hlen_pos (v₀ :: rest) (List.mem_filter.mp hP.1).1
        have hle4 := hRest_len_le4 (v₀ :: rest) hP.1
        have hidx : (Digraph.listArcs (v₀ :: rest)).length - 1 <
            (Digraph.listArcs (v₀ :: rest)).length := by omega
        have hmem1 : g4 (v₀ :: rest) ∈ Digraph.listArcs (v₀ :: rest) := by
          simp only [g4, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact List.getElem_mem hidx
        refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨v₀ :: rest, hP.1, hmem1⟩, ?_⟩
        have hr0 :=
          (ipPath_rank_eq (hch_all _ (List.mem_filter.mp hP.1).1) v₀ rfl (k := 0) (by omega)).1
        have hne0 := hRest_not_r0 (v₀ :: rest) hP.1 _ (List.getElem_mem (n := 0) (by omega))
        have hr := (ipPath_rank_eq (hch_all _ (List.mem_filter.mp hP.1).1) v₀ rfl hidx).1
        have hlt := hRest_lt5 _ hP.1 _ (List.getElem_mem hidx)
        simp only [g4, List.getElem?_eq_getElem hidx, Option.getD_some, decide_eq_true_eq]
        rw [hr]
        rcases hP.2 with h3 | ⟨h1, hr3⟩
        · omega
        · simp only [List.headD_cons] at hr3; omega
    have hg4_inj : ∀ P₁ ∈ P_both, ∀ P₂ ∈ P_both, g4 P₁ = g4 P₂ → P₁ = P₂ := by
      intro P₁ hP₁ P₂ hP₂ hgeq
      have hP₁' := (List.mem_filter.mp hP₁).1; have hP₂' := (List.mem_filter.mp hP₂).1
      have hm1 : g4 P₁ ∈ Digraph.listArcs P₁ := by
        have hidx : (Digraph.listArcs P₁).length - 1 < (Digraph.listArcs P₁).length := by
          have := hlen_pos P₁ (List.mem_filter.mp hP₁').1; omega
        simp only [g4, List.getElem?_eq_getElem hidx, Option.getD_some]; exact List.getElem_mem hidx
      have hm2 : g4 P₂ ∈ Digraph.listArcs P₂ := by
        have hidx : (Digraph.listArcs P₂).length - 1 < (Digraph.listArcs P₂).length := by
          have := hlen_pos P₂ (List.mem_filter.mp hP₂').1; omega
        simp only [g4, List.getElem?_eq_getElem hidx, Option.getD_some]; exact List.getElem_mem hidx
      rw [hgeq] at hm1
      exact eq_of_mem_listArcs_of_nodup Digraph.listArcs hndRest hP₁' hP₂' hm1 hm2
    have hc : (P_both.map g4).toFinset.card ≤
        ((pathsRest.flatMap Digraph.listArcs).filter fun e ↦
          decide (ipRank e.1 = 4)).toFinset.card :=
      Finset.card_le_card fun x hx ↦ by
        obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact List.mem_toFinset.mpr (hg4_mem P hP)
    rw [List.toFinset_card_of_nodup ((hnd_rest_paths.filter _).map_on hg4_inj), List.length_map,
      ← hlen_both] at hc
    have hr4_cnt : ((pathsRest.flatMap Digraph.listArcs).filter fun e ↦
        decide (ipRank e.1 = 4)).length ≤ 3 * m := by
      have hsub4 : (pathsRest.flatMap Digraph.listArcs).filter (fun e ↦ decide (ipRank e.1 = 4)) ⊆
          (paths.flatMap Digraph.listArcs).filter fun e ↦ decide (ipRank e.1 = 4) := by
        intro e he; simp only [List.mem_filter] at he ⊢
        exact ⟨harcs_perm.mem_iff.mpr (List.mem_append_right _ he.1), he.2⟩
      have hc4 := Finset.card_le_card (fun x hx ↦
        List.mem_toFinset.mpr (hsub4 (List.mem_toFinset.mp hx)))
      rw [List.toFinset_card_of_nodup (hndRest.filter _),
        List.toFinset_card_of_nodup (hnd_all.filter _), (hperm.filter _).length_eq] at hc4
      have h6_r4 :
          ((paths6.flatMap Digraph.listArcs).filter fun e ↦ decide (ipRank e.1 = 4)).length =
            3 * m := by
        rw [List.filter_flatMap, List.length_flatMap]
        have h1 : ∀ P ∈ paths6,
            ((Digraph.listArcs P).filter fun e ↦ decide (ipRank e.1 = 4)).length = 1 := by
          intro P hP; obtain ⟨i, r, rfl | rfl⟩ := h6_form P hP <;> simp
        rw [List.map_congr_left h1, List.map_const', List.sum_replicate, smul_eq_mul,
          mul_one, h6_len]
      have htot4 := (harcs_perm.filter fun e ↦ decide (ipRank e.1 = 4)).length_eq
      rw [List.filter_append, List.length_append, h6_r4, (hperm.filter _).length_eq,
        ipAllArcs_filter_rank4_count] at htot4
      omega
    exact hc.trans ((List.toFinset_card_le _).trans hr4_cnt)
  have hd1_le : d 1 ≤ m + r := by
    let P_r1 := pathsRest.filter fun P ↦
      decide (1 < (Digraph.listArcs P).length ∧ ¬ (3 ≤ ipRank (P.headD (.t ⟨0, hΦ.1⟩))))
    have hsplit : d 1 = P_r1.length + r := by
      have h1 := length_filter_and_split pathsRest
        (fun P ↦ decide (1 < (Digraph.listArcs P).length))
        (fun P ↦ decide (3 ≤ ipRank (P.headD (.t ⟨0, hΦ.1⟩))))
      dsimp only [d, r, P_r1]
      rw [h1]
      have hf1 : (pathsRest.filter fun x ↦
          decide (1 < (Digraph.listArcs x).length) &&
            !decide (3 ≤ ipRank (x.headD (.t ⟨0, hΦ.1⟩)))) = P_r1 :=
        List.filter_congr fun P _ ↦ by
          rw [← decide_not, ← Bool.decide_and]
      have hf2 : (pathsRest.filter fun x ↦
          decide (1 < (Digraph.listArcs x).length) &&
            decide (3 ≤ ipRank (x.headD (.t ⟨0, hΦ.1⟩)))) =
          pathsRest.filter fun P ↦
            decide (1 < (Digraph.listArcs P).length ∧ 3 ≤ ipRank (P.headD (.t ⟨0, hΦ.1⟩))) :=
        List.filter_congr fun P _ ↦ (Bool.decide_and _ _).symm
      rw [hf1, hf2]
    have hhas_z1_r1 :
        ∀ P ∈ P_r1, ∃ j : Fin m, (IPVert.z1 j, IPVert.z2 j) ∈ Digraph.listArcs P := by
      intro P hP; simp only [P_r1, List.mem_filter, decide_eq_true_eq] at hP
      rcases P with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, tail⟩⟩⟩
      · simp at hP
      · simp at hP
      · simp at hP
      · have hne0 : ipRank v₀ ≠ 0 := hRest_not_r0 _ hP.1 (v₀, v₁) (by simp)
        have hch := hch_all _ (List.mem_filter.mp hP.1).1
        have hadj01 : ipAdj Φ v₀ v₁ := (List.isChain_cons_cons.mp hch).1
        have hadj12 : ipAdj Φ v₁ v₂ :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
        have hrlt3 : ¬ (3 ≤ ipRank v₀) := by simpa using hP.2.2
        cases v₀ <;> simp at hne0 hrlt3
        · rename_i i r_occ
          cases v₁ <;> simp only [ipAdj_apply] at hadj01
          rcases hadj01 with ⟨rfl, hr⟩; have hreq := Fin.ext hr; subst hreq
          exact absurd (by simp) (hRest_not_t1 _ hP.1 i r_occ)
        · rename_i i r_occ
          cases v₁ <;> simp only [ipAdj_apply] at hadj01
          rcases hadj01 with ⟨rfl, hr⟩; have hreq := Fin.ext hr; subst hreq
          exact absurd (by simp) (hRest_not_t2 _ hP.1 i r_occ)
        · rename_i j
          cases v₁ <;> simp only [ipAdj_apply] at hadj01; subst hadj01
          cases v₂ <;> simp only [ipAdj_apply] at hadj12; subst hadj12
          exact ⟨j, by simp⟩
        · rename_i j
          cases v₁ <;> simp only [ipAdj_apply] at hadj01; subst hadj01
          exact ⟨j, by simp⟩
    let gz1 : List (IPVert Φ) → Fin m := fun P ↦
      if h : ∃ j : Fin m, (IPVert.z1 j, IPVert.z2 j) ∈ Digraph.listArcs P then
        Classical.choose h
      else ⟨0, hm⟩
    have hgz1_mem : ∀ P ∈ P_r1, (IPVert.z1 (gz1 P), IPVert.z2 (gz1 P)) ∈ Digraph.listArcs P := by
      intro P hP
      have hex := hhas_z1_r1 P hP
      dsimp only [gz1]
      simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hgz1_inj : ∀ P₁ ∈ P_r1, ∀ P₂ ∈ P_r1, gz1 P₁ = gz1 P₂ → P₁ = P₂ := by
      intro P₁ hP₁ P₂ hP₂ hgeq
      have hm1 := hgz1_mem P₁ hP₁
      have hm2 := hgz1_mem P₂ hP₂
      rw [hgeq] at hm1
      exact eq_of_mem_listArcs_of_nodup Digraph.listArcs hndRest
        (List.mem_filter.mp hP₁).1 (List.mem_filter.mp hP₂).1 hm1 hm2
    have hc := Finset.card_le_card (s := (P_r1.map gz1).toFinset) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ x)
    rw [List.toFinset_card_of_nodup ((hnd_rest_paths.filter _).map_on hgz1_inj), List.length_map,
      Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hd2_le : d 2 ≤ m := by
    let P_ge3 := pathsRest.filter fun P ↦ decide (2 < (Digraph.listArcs P).length)
    have hhas_z1 : ∀ P ∈ P_ge3, ∃ j : Fin m, (IPVert.z1 j, IPVert.z2 j) ∈ Digraph.listArcs P := by
      intro P hP; simp only [P_ge3, List.mem_filter, decide_eq_true_eq] at hP
      cases P with
      | nil => simp at hP
      | cons v₀ rest =>
        have hr0 :=
          (ipPath_rank_eq (hch_all _ (List.mem_filter.mp hP.1).1) v₀ rfl (k := 0) (by omega)).1
        have hr2 :=
          (ipPath_rank_eq (hch_all _ (List.mem_filter.mp hP.1).1) v₀ rfl (k := 2) hP.2).1
        have hlt5 := hRest_lt5 _ hP.1 _ (List.getElem_mem (n := 2) hP.2)
        have hne0 := hRest_not_r0 _ hP.1 _ (List.getElem_mem (n := 0) (by omega))
        have hk_lt : 2 - ipRank v₀ < (Digraph.listArcs (v₀ :: rest)).length := by omega
        have hrk := (ipPath_rank_eq (hch_all _ (List.mem_filter.mp hP.1).1) v₀ rfl hk_lt).1
        have hrk_eq : ipRank (Digraph.listArcs (v₀ :: rest))[2 - ipRank v₀].1 = 2 := by omega
        have hmem_k := List.getElem_mem hk_lt
        rcases he_eq : (Digraph.listArcs (v₀ :: rest))[2 - ipRank v₀] with ⟨a, b⟩
        rw [he_eq] at hrk_eq hmem_k
        have hadj := ipPath_arcs_adj (hch_all _ (List.mem_filter.mp hP.1).1) hmem_k
        cases a <;> simp at hrk_eq
        · rename_i i r_occ
          cases b <;> simp only [ipAdj_apply] at hadj
          rcases hadj with ⟨rfl, hr_eq⟩; have hreq := Fin.ext hr_eq; subst hreq
          exact absurd hmem_k (hRest_not_t2 _ hP.1 i r_occ)
        · rename_i j
          cases b <;> simp only [ipAdj_apply] at hadj; subst hadj
          exact ⟨j, hmem_k⟩
    let fz1 : List (IPVert Φ) → Fin m := fun P ↦
      if h : ∃ j : Fin m, (IPVert.z1 j, IPVert.z2 j) ∈ Digraph.listArcs P then
        Classical.choose h
      else ⟨0, hm⟩
    have hfz1_mem : ∀ P ∈ P_ge3, (IPVert.z1 (fz1 P), IPVert.z2 (fz1 P)) ∈ Digraph.listArcs P := by
      intro P hP
      have hex := hhas_z1 P hP
      dsimp only [fz1]
      simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hfz1_inj : ∀ P₁ ∈ P_ge3, ∀ P₂ ∈ P_ge3, fz1 P₁ = fz1 P₂ → P₁ = P₂ := by
      intro P₁ hP₁ P₂ hP₂ hfeq
      have hm1 := hfz1_mem P₁ hP₁
      have hm2 := hfz1_mem P₂ hP₂
      rw [hfeq] at hm1
      exact eq_of_mem_listArcs_of_nodup Digraph.listArcs hndRest
        (List.mem_filter.mp hP₁).1 (List.mem_filter.mp hP₂).1 hm1 hm2
    have hc := Finset.card_le_card (s := (P_ge3.map fz1).toFinset) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ x)
    rw [List.toFinset_card_of_nodup ((hnd_rest_paths.filter _).map_on hfz1_inj), List.length_map,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  let P4 := pathsRest.filter fun P ↦ decide (3 < (Digraph.listArcs P).length)
  have hP4_form : ∀ P ∈ P4, ∃ (j : Fin m) (p : Fin 3),
      let occ := ipSlotOcc Φ j p
      P = [.z0 j, .z1 j, .z2 j,
        if (slotLit Φ (j, p)).2 then .y occ.1 occ.2 else .ybar occ.1 occ.2,
        if (slotLit Φ (j, p)).2 then .u occ.1 occ.2 else .u occ.1 (nextOcc occ.2)] := by
    intro P hP; simp only [P4, List.mem_filter, decide_eq_true_eq] at hP
    have hle4 := hRest_len_le4 P hP.1
    exact ipChain_len4_eq (hch_all _ (List.mem_filter.mp hP.1).1) (by omega)
      (hRest_lt5 P hP.1) (hRest_not_t1 P hP.1)
  let fz : List (IPVert Φ) → Fin m := fun P ↦
    match P with | .z0 j :: _ => j | _ => ⟨0, hm⟩
  have hfz_inj : ∀ P₁ ∈ P4, ∀ P₂ ∈ P4, fz P₁ = fz P₂ → P₁ = P₂ := by
    intro P₁ hP₁ P₂ hP₂ hfeq
    obtain ⟨j₁, p₁, h1⟩ := hP4_form P₁ hP₁
    obtain ⟨j₂, p₂, h2⟩ := hP4_form P₂ hP₂
    subst h1 h2; simp only [fz] at hfeq; subst hfeq
    exact eq_of_mem_listArcs_of_nodup Digraph.listArcs hndRest
      (List.mem_filter.mp hP₁).1 (List.mem_filter.mp hP₂).1
      (b := (IPVert.z0 j₁, IPVert.z1 j₁)) (by simp) (by simp)
  have hd3_le_m : d 3 ≤ m := by
    have hc := Finset.card_le_card (s := (P4.map fz).toFinset) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ x)
    rw [List.toFinset_card_of_nodup ((hnd_rest_paths.filter _).map_on hfz_inj), List.length_map,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hd3_eq : d 3 = m := by
    by_contra hne_m
    have hd3_le : d 3 ≤ m - 1 := by omega
    have hlog2 : (0 : ℝ) < Real.logb 2 2 := by norm_num
    have hlog3 : Real.logb 2 2 ≤ Real.logb 2 3 :=
      (Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    have hlog5 : Real.logb 2 3 < Real.logb 2 5 :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    have hlog4 : Real.logb 2 4 = 2 * Real.logb 2 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.logb_pow]; norm_num
    have hrest_sum : collectionScore (ipReductionGraph Φ) (pathsRest.map (mapIPPath Φ)) =
        (d 0 : ℝ) * Real.logb 2 2 + (d 1 : ℝ) * Real.logb 2 3 +
        (d 2 : ℝ) * Real.logb 2 4 + (d 3 : ℝ) * Real.logb 2 5 := by
      rw [collectionScore_def, List.map_map]
      simp only [Function.comp_def]
      rw [congrArg List.sum (List.map_congr_left hRest_score)]
      simp only [List.sum_map_add]
      have hmul : ∀ (k : ℕ) (c : ℝ),
          (pathsRest.map fun P ↦ if k < (Digraph.listArcs P).length then c else 0).sum =
            (d k : ℝ) * c := by
        intro k c; rw [sum_map_ite_zero]
      rw [hmul 0, hmul 1, hmul 2, hmul 3]
    have h6_sum : collectionScore (ipReductionGraph Φ) (paths6.map (mapIPPath Φ)) =
        (3 * (m : ℝ)) * (Real.logb 2 (Nat.factorial 6 : ℝ) + (29 * (m : ℝ)) * Real.logb 2 7) := by
      rw [collectionScore_def, List.map_map]
      have hconst : ∀ P ∈ paths6,
          (pathScore (ipReductionGraph Φ) ∘ mapIPPath Φ) P =
            Real.logb 2 (Nat.factorial 6 : ℝ) + (29 * (m : ℝ)) * Real.logb 2 7 := by
        intro P hP; obtain ⟨i, r, rfl | rfl⟩ := h6_form P hP
        · exact pathScore_mapIPPath_six i r r (.y i r) (Or.inl rfl)
        · exact pathScore_mapIPPath_six i r (nextOcc r) (.ybar i r) (Or.inr rfl)
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, h6_len, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat]
    have hcoll_eq : collectionScore (ipReductionGraph Φ) pathsV =
        collectionScore (ipReductionGraph Φ) (paths6.map (mapIPPath Φ)) +
        collectionScore (ipReductionGraph Φ) (pathsRest.map (mapIPPath Φ)) := by
      have hp_eq : paths.map (mapIPPath Φ) = pathsV := by
        dsimp only [paths]
        rw [List.map_map]
        exact List.map_id'' (fun PV ↦ by simp [Function.comp_apply, mapIPPath_def, List.map_map])
          pathsV
      rw [← hp_eq, ← collectionScore_append, ← List.map_append, collectionScore_def,
        collectionScore_def]
      exact ((hpaths_perm.map (mapIPPath Φ)).map (pathScore (ipReductionGraph Φ))).sum_eq
    have hd_sum_r : (d 0 : ℝ) + (d 1 : ℝ) + (d 2 : ℝ) + (d 3 : ℝ) = 11 * (m : ℝ) := by
      exact_mod_cast hd_sum
    have hd1_r : (d 1 : ℝ) ≤ 4 * (m : ℝ) - (d 3 : ℝ) := by
      have : d 1 + d 3 ≤ 4 * m := by omega
      have : ((d 1 + d 3 : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at this; linarith
    have hd2_r : (d 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hd2_le
    have hd3_r : (d 3 : ℝ) ≤ (m : ℝ) - 1 := by
      have : ((d 3 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hd3_le
      rw [Nat.cast_sub hm, Nat.cast_one] at this; exact this
    have hfact_id :
        8 * Real.logb 2 2 + 3 * Real.logb 2 3 + Real.logb 2 5 =
        5 * Real.logb 2 2 + 2 * Real.logb 2 3 + Real.logb 2 (Nat.factorial 5 : ℝ) := by
      have h5 : (Nat.factorial 5 : ℝ) = 2 ^ 3 * 3 * 5 := by norm_num [Nat.factorial]
      rw [h5, Real.logb_mul (by norm_num) (by norm_num),
        Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow]
      norm_num; ring
    have hrest_lt : collectionScore (ipReductionGraph Φ) (pathsRest.map (mapIPPath Φ)) <
        (m : ℝ) * (5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
          Real.logb 2 (Nat.factorial 5 : ℝ)) := by
      have hd0_r : (d 0 : ℝ) = 11 * (m : ℝ) - (d 1 : ℝ) - (d 2 : ℝ) - (d 3 : ℝ) := by linarith
      have hm_d1 := mul_le_mul_of_nonneg_right hd1_r (sub_nonneg.mpr hlog3)
      have hm_d2 := mul_le_mul_of_nonneg_right hd2_r (le_of_lt hlog2)
      have hm_d3 := mul_le_mul_of_nonneg_right hd3_r (le_of_lt (sub_pos.mpr hlog5))
      calc collectionScore (ipReductionGraph Φ) (pathsRest.map (mapIPPath Φ))
        _ = 11 * (m : ℝ) * Real.logb 2 2 + (d 1 : ℝ) * (Real.logb 2 3 - Real.logb 2 2) +
              (d 2 : ℝ) * Real.logb 2 2 + (d 3 : ℝ) * (Real.logb 2 5 - Real.logb 2 2) := by
            rw [hrest_sum, hd0_r, hlog4]; ring
        _ ≤ 11 * (m : ℝ) * Real.logb 2 2 +
              (4 * (m : ℝ) - (d 3 : ℝ)) * (Real.logb 2 3 - Real.logb 2 2) +
              (m : ℝ) * Real.logb 2 2 + (d 3 : ℝ) * (Real.logb 2 5 - Real.logb 2 2) := by
            linarith
        _ = 8 * (m : ℝ) * Real.logb 2 2 + 4 * (m : ℝ) * Real.logb 2 3 +
              (d 3 : ℝ) * (Real.logb 2 5 - Real.logb 2 3) := by
            ring
        _ ≤ 8 * (m : ℝ) * Real.logb 2 2 + 4 * (m : ℝ) * Real.logb 2 3 +
              ((m : ℝ) - 1) * (Real.logb 2 5 - Real.logb 2 3) := by
            linarith
        _ < (m : ℝ) * (8 * Real.logb 2 2 + 3 * Real.logb 2 3 + Real.logb 2 5) := by
            have : 0 < Real.logb 2 5 - Real.logb 2 3 := sub_pos.mpr hlog5
            linarith
        _ = (m : ℝ) * (5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
              Real.logb 2 (Nat.factorial 5 : ℝ)) := by
            rw [hfact_id]
    rw [hcoll_eq, h6_sum, logb_ipReductionTarget, Nat.cast_mul m m] at hscore
    have h6_eq :
        (3 * (m : ℝ)) * (Real.logb 2 (Nat.factorial 6 : ℝ) + (29 * (m : ℝ)) * Real.logb 2 7) =
          (m : ℝ) * (3 * Real.logb 2 (Nat.factorial 6 : ℝ)) +
            ((m : ℝ) * (m : ℝ)) * (87 * Real.logb 2 7) := by ring
    have htarget_split :
        (m : ℝ) * (5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
            Real.logb 2 (Nat.factorial 5 : ℝ) + 3 * Real.logb 2 (Nat.factorial 6 : ℝ)) =
          (m : ℝ) * (5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
            Real.logb 2 (Nat.factorial 5 : ℝ)) +
          (m : ℝ) * (3 * Real.logb 2 (Nat.factorial 6 : ℝ)) := by ring
    linarith
  have hset_z : (P4.map fz).toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup ((hnd_rest_paths.filter _).map_on hfz_inj), List.length_map,
      show P4.length = m from hd3_eq, Fintype.card_fin]
  refine ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have hj_mem : (⟨j, hj⟩ : Fin m) ∈ P4.map fz :=
    List.mem_toFinset.mp (hset_z ▸ Finset.mem_univ _)
  obtain ⟨P, hP, hfz_eq⟩ := List.mem_map.mp hj_mem
  obtain ⟨j', p, hP'⟩ := hP4_form P hP
  subst hP'; simp only [fz] at hfz_eq; subst hfz_eq
  let occ := ipSlotOcc Φ ⟨j, hj⟩ p
  have hu_mem :
      (if (slotLit Φ (⟨j, hj⟩, p)).2 then IPVert.y occ.1 occ.2
        else IPVert.ybar occ.1 occ.2,
       if (slotLit Φ (⟨j, hj⟩, p)).2 then IPVert.u occ.1 occ.2
        else IPVert.u occ.1 (nextOcc occ.2)) ∈ pathsRest.flatMap Digraph.listArcs := by
    refine List.mem_flatMap.mpr ⟨_, (List.mem_filter.mp hP).1, ?_⟩
    dsimp only [occ]
    split_ifs <;> simp
  have hsat_slot : τ (slotLit Φ (⟨j, hj⟩, p)).1 = (slotLit Φ (⟨j, hj⟩, p)).2 := by
    rw [← ipSlotOcc_fst]
    split_ifs at hu_mem with hb
    · rw [hb]; exact (hu_rest_iff occ.1 occ.2).1.mp hu_mem
    · have hbf : (slotLit Φ (⟨j, hj⟩, p)).2 = false := by
        cases h : (slotLit Φ (⟨j, hj⟩, p)).2 <;> simp [h] at hb ⊢
      rw [hbf]; exact (hu_rest_iff occ.1 occ.2).2.mp hu_mem
  rw [ThreeSATClause.satisfies_iff]
  fin_cases p
  · exact Or.inl hsat_slot
  · exact Or.inr (Or.inl hsat_slot)
  · exact Or.inr (Or.inr hsat_slot)

/-- For every IP-ready 3-SAT instance `Φ`, the reduced DAG instance `ipReduction Φ` belongs to
`ipLanguage` if and only if `Φ` is satisfiable. -/
theorem ipReduction_mem_ipLanguage_iff {Φ : ThreeSATInstance} (hΦ : IsIPReadyThreeSAT Φ) :
    ipReduction Φ ∈ ipLanguage ↔ Φ.IsSatisfiable := by
  rw [mem_ipLanguage_iff]
  refine ⟨fun ⟨_, _, pathsV, hpart, hscore⟩ ↦ bwd_satisfiable_of_score hΦ pathsV hpart hscore,
    fun ⟨τ, hτ⟩ ↦ ?_⟩
  obtain ⟨pathsV, hpart, hscore⟩ := fwd_paths_exists hτ
  exact ⟨ipReductionGraph_isDAG Φ, ipReductionTarget_pos Φ, pathsV, hpart, le_of_eq hscore.symm⟩

end Papers.arxiv_2503_13398
