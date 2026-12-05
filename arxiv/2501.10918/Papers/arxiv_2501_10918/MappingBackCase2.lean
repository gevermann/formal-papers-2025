module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Cornuéjols, Siyue Liu, R. Ravi,
   "A Min–Max Relation on Dicuts and Dijoins in Weighted Chordal Digraphs", arXiv:2501.10918,
   https://arxiv.org/abs/2501.10918, DOI: https://doi.org/10.1002/jgt.70076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10918.GreedyPacking

/-!
# Case 2 Correctness of `Algorithm 2` (`mappingBack`)

This module proves `mappingBack_case2_spec`, establishing correctness and the support-cardinality
bound `𝒥.card ≤ 𝒥'.card + (nbhdCard D v - 1)` for `mappingBack` (`Algorithm 2`, `alg:support`)
in Case 2 (`D.IsDicutOf {v}`) of Cornuéjols, Liu, and Ravi, *"Packing Dijoins in Weighted Chordal
Digraphs"* (`arXiv:2501.10918`).

## Source correspondence

- `main.tex`:
  - Algorithm 2 (`alg:support`) and Lemma 6 (`lemma:support`, Case 2 step bound):
    `mappingBack_case2_spec`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_10918

section MappingBackCase2Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem rerouteStep_card_le_of_usage_le {V : Type*} {e_old : V × V} {R_new : Set (V × V)}
    (hold_not : e_old ∉ R_new) :
    ∀ (L : List (Set (V × V))) (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) (rem : ℕ),
      (∀ S ∉ 𝒥, lam S = 0) →
      (∀ S ∈ 𝒥, 0 < lam S) →
      arcUsage 𝒥 lam e_old ≤ rem →
      (rerouteStep e_old R_new (𝒥, lam, rem) L).1.card ≤ 𝒥.card := by
  classical
  intro L
  induction L with
  | nil => intro 𝒥 _ _ _ _ _; exact le_rfl
  | cons J rest ih =>
    intro 𝒥 lam rem hzero hpos husage
    rw [rerouteStep_cons]
    by_cases hskip : rem = 0 ∨ e_old ∉ J ∨ J ∉ 𝒥
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hskip).elim]
      exact ih 𝒥 lam rem hzero hpos husage
    · push Not at hskip
      obtain ⟨hrem0, hold_J, hJ_mem⟩ := hskip
      have hJ_le_usage : lam J ≤ arcUsage 𝒥 lam e_old := by
        rw [arcUsage_def, ← Finset.add_sum_erase _ _ hJ_mem, Set.indicator_of_mem hold_J]
        omega
      have hJ_le_rem : lam J ≤ rem := hJ_le_usage.trans husage
      let δ := min (lam J) rem
      have hδ_eq : δ = lam J := min_eq_left hJ_le_rem
      let J_new := (J \ {e_old}) ∪ R_new
      let lam₁ : Set (V × V) → ℕ := fun S ↦
        (if S = J then lam J - δ else lam S) + (if S = J_new then δ else 0)
      let 𝒥₁ := (if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ (if 0 < δ then {J_new} else ∅)
      have hstep_eq :
          (if rem = 0 ∨ e_old ∉ J ∨ J ∉ 𝒥 then rerouteStep e_old R_new (𝒥, lam, rem) rest
           else rerouteStep e_old R_new (𝒥₁, lam₁, rem - δ) rest) =
          rerouteStep e_old R_new (𝒥₁, lam₁, rem - δ) rest :=
        ite_eq_right_iff.mpr (by tauto)
      rw [hstep_eq]
      have hδ_pos : 0 < δ := hδ_eq ▸ hpos J hJ_mem
      have hhold_not_new : e_old ∉ J_new := fun h ↦
        (Set.mem_union _ _ _).mp h |>.elim (fun h1 ↦ h1.2 rfl) hold_not
      have hJ_ne_new : J ≠ J_new := fun h ↦ hhold_not_new (h ▸ hold_J)
      have hsub_zero : lam J - δ = 0 := by omega
      have h𝒥₁_def : 𝒥₁ = 𝒥.erase J ∪ {J_new} := by
        simp [𝒥₁, hsub_zero, hδ_pos]
      have hcard₁ : 𝒥₁.card ≤ 𝒥.card := by
        rw [h𝒥₁_def]
        calc
          (𝒥.erase J ∪ {J_new}).card ≤
              (𝒥.erase J).card + ({J_new} : Finset (Set (V × V))).card :=
            Finset.card_union_le _ _
          _ = (𝒥.card - 1) + 1 := by rw [Finset.card_erase_of_mem hJ_mem, Finset.card_singleton]
          _ = 𝒥.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨J, hJ_mem⟩)
      have hzero₁ : ∀ S ∉ 𝒥₁, lam₁ S = 0 := by
        intro S hS
        rw [h𝒥₁_def, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, not_or] at hS
        obtain ⟨hS1, hSne_new⟩ := hS
        dsimp only [lam₁]
        rw [ite_eq_right_iff.mpr fun h ↦ (hSne_new h).elim, add_zero]
        by_cases hSJ : S = J
        · subst hSJ
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          exact hsub_zero
        · rw [ite_eq_right_iff.mpr fun h ↦ (hSJ h).elim]
          exact hzero S fun hS𝒥 ↦ hS1 ⟨hSJ, hS𝒥⟩
      have hpos₁ : ∀ S ∈ 𝒥₁, 0 < lam₁ S := by
        intro S hS
        rw [h𝒥₁_def, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hS
        dsimp only [lam₁]
        rcases hS with ⟨hSJ, hS𝒥⟩ | rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ (hSJ h).elim]
          have := hpos S hS𝒥
          omega
        · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          omega
      have husage₁ : arcUsage 𝒥₁ lam₁ e_old ≤ rem - δ := by
        have h𝒥₁_sub : 𝒥₁ ⊆ insert J_new 𝒥 := by
          intro S hS
          rw [h𝒥₁_def, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hS
          rcases hS with ⟨_, hS𝒥⟩ | rfl
          · exact Finset.mem_insert_of_mem hS𝒥
          · exact Finset.mem_insert_self _ _
        rw [arcUsage_eq_sum_sup h𝒥₁_sub hzero₁]
        rw [arcUsage_eq_sum_sup (Finset.subset_insert J_new 𝒥) hzero] at husage
        have hJ_sup : J ∈ insert J_new 𝒥 := Finset.mem_insert_of_mem hJ_mem
        rw [← Finset.add_sum_erase _ _ hJ_sup, Set.indicator_of_mem hold_J] at husage ⊢
        have hterm_J : lam₁ J = 0 := by
          dsimp only [lam₁]
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_right_iff.mpr fun h ↦ (hJ_ne_new h).elim]
          omega
        have herase_le : (∑ S ∈ (insert J_new 𝒥).erase J, Set.indicator S (fun _ ↦ lam₁ S) e_old) ≤
            ∑ S ∈ (insert J_new 𝒥).erase J, Set.indicator S (fun _ ↦ lam S) e_old := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hSJ := Finset.ne_of_mem_erase hS
          by_cases heS : e_old ∈ S
          · have hSne_new : S ≠ J_new := fun h ↦ hhold_not_new (h ▸ heS)
            rw [Set.indicator_of_mem heS, Set.indicator_of_mem heS]
            dsimp only [lam₁]
            rw [ite_eq_right_iff.mpr fun h ↦ (hSJ h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hSne_new h).elim, add_zero]
          · rw [Set.indicator_of_notMem heS, Set.indicator_of_notMem heS]
        rw [hterm_J, zero_add]
        omega
      exact (ih 𝒥₁ lam₁ (rem - δ) hzero₁ hpos₁ husage₁).trans hcard₁

private def Case2Loop1Inv {D : Digraph V} (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (hk0 : nbhdCard D v ≠ 0) (τ : ℕ)
    (𝒥_init : Finset (Set (V × V)))
    (done : Finset (Fin (nbhdCard D v)))
    (st : Finset (Set (V × V)) × (Set (V × V) → ℕ)) : Prop :=
  let i0 : Fin (nbhdCard D v) := ⟨0, Nat.pos_of_ne_zero hk0⟩
  (∀ S ∉ st.1, st.2 S = 0) ∧
  (∀ S ∈ st.1, 0 < st.2 S) ∧
  (∑ S ∈ st.1, st.2 S = τ) ∧
  (∀ S ∈ st.1, ValidCase2Set D hacyc hv S) ∧
  (∀ S ∈ st.1,
    (Disjoint S (incArcs v) ∧
      ∀ j1 j2 : Fin (nbhdCard D v),
        ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j1).1) ∈ S →
        ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j2).1) ∈ S → j1 = j2) ∨
    (∃ j ∈ done, S ∩ incArcs v = {(v, (nbhdOrder D hacyc hv j).1)} ∧
      ∀ j' : Fin (nbhdCard D v),
        ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j').1) ∉ S)) ∧
  (∀ j ∈ done,
    arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j).1) ≤
      w (v, (nbhdOrder D hacyc hv j).1)) ∧
  (∀ j ∉ done, arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j).1) = 0) ∧
  (∀ e' : DeletedVertex V v × DeletedVertex V v,
    arcUsage st.1 st.2 (liftArc v e') ≤
      if ∃ j ∈ done, liftArc v e' =
          ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1) then
        w (liftArc v e')
      else
        transferWeight D w hacyc hv e') ∧
  st.1.card ≤ 𝒥_init.card +
    #{j ∈ done | arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j).1) =
      w (v, (nbhdOrder D hacyc hv j).1)}

private def Case2Loop2Inv {D : Digraph V} (w : V × V → ℕ) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (τ : ℕ)
    (𝒥_init : Finset (Set (V × V)))
    (after1 : Finset (Set (V × V)) × (Set (V × V) → ℕ))
    (done2 : Finset (Fin (nbhdCard D v)))
    (st : Finset (Set (V × V)) × (Set (V × V) → ℕ)) : Prop :=
  (∀ S ∉ st.1, st.2 S = 0) ∧
  (∀ S ∈ st.1, 0 < st.2 S) ∧
  (∑ S ∈ st.1, st.2 S = τ) ∧
  (∀ S ∈ st.1, ValidCase2Set D hacyc hv S) ∧
  (∀ S ∈ st.1, Disjoint S (incArcs v) ∨
    ∃ j : Fin (nbhdCard D v), 0 < j.1 ∧ S ∩ incArcs v = {(v, (nbhdOrder D hacyc hv j).1)}) ∧
  (∀ j : Fin (nbhdCard D v), 0 < j.1 →
    arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j).1) ≤
      w (v, (nbhdOrder D hacyc hv j).1)) ∧
  (∀ j ∉ done2, 0 < j.1 →
    arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j).1) =
      arcUsage after1.1 after1.2 (v, (nbhdOrder D hacyc hv j).1)) ∧
  (∀ j ∈ done2,
    Finset.sum (@Finset.filter _ (fun S ↦ Disjoint S (incArcs v)) (Classical.decPred _) st.1)
      st.2 = 0 ∨
      arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j).1) =
        w (v, (nbhdOrder D hacyc hv j).1)) ∧
  (∀ e' : DeletedVertex V v × DeletedVertex V v,
    arcUsage st.1 st.2 (liftArc v e') ≤ w (liftArc v e')) ∧
  st.1.card ≤ 𝒥_init.card +
    #{j : Fin (nbhdCard D v) | 0 < j.1 ∧
      arcUsage after1.1 after1.2 (v, (nbhdOrder D hacyc hv j).1) =
        w (v, (nbhdOrder D hacyc hv j).1)} +
    #{j ∈ done2 |
      arcUsage after1.1 after1.2 (v, (nbhdOrder D hacyc hv j).1) <
        w (v, (nbhdOrder D hacyc hv j).1)}

private theorem mappingBack_case2_loop1 {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic}
    {v : V} {hv : D.toSimpleGraphInclusive.IsSimplicial v} (hdic : D.IsDicutOf {v})
    (hk0 : nbhdCard D v ≠ 0) {τ : ℕ}
    (𝒥_init : Finset (Set (V × V))) (lam_init : Set (V × V) → ℕ)
    (hinit : Case2Loop1Inv w hacyc hv hk0 τ 𝒥_init ∅ (𝒥_init, lam_init)) :
    let i0 : Fin (nbhdCard D v) := ⟨0, Nat.pos_of_ne_zero hk0⟩
    let step1Fn : Finset (Set (V × V)) × (Set (V × V) → ℕ) → Fin (nbhdCard D v) →
        Finset (Set (V × V)) × (Set (V × V) → ℕ) := fun st j ↦
      let e_old := ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1)
      let e_v := (v, (nbhdOrder D hacyc hv j).1)
      let rem1 := incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
      let st1 := rerouteStep e_old {e_v} (st.1, st.2, rem1) st.1.toList
      (st1.1, st1.2.1)
    ∀ (L : List (Fin (nbhdCard D v))), L.Nodup → (∀ j ∈ L, 0 < j.1) →
      Case2Loop1Inv w hacyc hv hk0 τ 𝒥_init L.toFinset (L.foldl step1Fn (𝒥_init, lam_init)) := by
  classical
  have hs0 : splitIndex D hacyc hv = 0 :=
    splitIndex_eq_zero_of_isDicutOf_singleton hacyc hv hdic
  set i0 : Fin (nbhdCard D v) := ⟨0, Nat.pos_of_ne_zero hk0⟩
  have htrans0 : ∀ j : Fin (nbhdCard D v), transferredIncWeight D w hacyc hv j = 0 := by
    intro j
    rw [transferredIncWeight_def]
    have hnot_lt : ¬ j.1 < splitIndex D hacyc hv := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot_lt h).elim]
    have hin0 : inWeightSum D w hacyc hv = 0 := by
      rw [inWeightSum_def]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have := (Finset.mem_filter.mp hi).2
      omega
    rw [hin0]
    simp
  have hinc_eq_w : ∀ j : Fin (nbhdCard D v),
      incWeight D w hacyc hv j = w (v, (nbhdOrder D hacyc hv j).1) := by
    intro j
    rw [incWeight_def]
    have hnot_lt : ¬ j.1 < splitIndex D hacyc hv := by omega
    exact ite_eq_right_iff.mpr fun h ↦ (hnot_lt h).elim
  intro i0' step1Fn L
  induction L using List.reverseRecOn with
  | nil => intro _ _; simpa using hinit
  | append_singleton L j ih =>
    intro hnodup hposL
    rw [List.nodup_append] at hnodup
    obtain ⟨hL_nodup, _, hdisjL⟩ := hnodup
    have hj_not_L : j ∉ L := fun hjL ↦ hdisjL j hjL j (List.mem_singleton.mpr rfl) rfl
    have hj_not_fin : j ∉ L.toFinset := by simpa [List.mem_toFinset] using hj_not_L
    have hj_pos : 0 < j.1 := hposL j (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ih hL_nodup (fun x hx ↦ hposL x (List.mem_append_left _ hx))
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := L.foldl step1Fn (𝒥_init, lam_init)
    set e_old := ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1)
    set e_v := (v, (nbhdOrder D hacyc hv j).1)
    set rem1 := incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
    have hrem1_eq : rem1 = w e_v := by
      dsimp only [rem1]
      rw [htrans0 j, Nat.sub_zero, hinc_eq_w j]
    set st1 := rerouteStep e_old {e_v} (st.1, st.2, rem1) st.1.toList
    have hold_not_ev : e_old ∉ ({e_v} : Set (V × V)) := fun h ↦
      (nbhdOrder D hacyc hv i0).2 (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ :=
      rerouteStep_spec hold_not_ev
        (P := ValidCase2Set D hacyc hv)
        (fun S hPS _ ↦ validCase2Set_reroute hacyc hv hdic hPS)
        st.1.toList st.1 st.2 rem1 (Finset.nodup_toList _) h1 h2 h4
        (fun S hS _ ↦ Finset.mem_toList.mpr hS)
    dsimp only [st1, rem1] at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    have hpart1_full : ∀ S ∈ st1.1,
        (Disjoint S (incArcs v) ∧
          ∀ j1 j2 : Fin (nbhdCard D v),
            ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j1).1) ∈ S →
            ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j2).1) ∈ S → j1 = j2) ∨
        (∃ j' ∈ insert j L.toFinset, S ∩ incArcs v = {(v, (nbhdOrder D hacyc hv j').1)} ∧
          ∀ j'' : Fin (nbhdCard D v),
            ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j'').1) ∉ S) := by
      intro S hS
      rcases r5 S hS with hS0 | ⟨K, hK0, holdK, rfl⟩
      · rcases h5 S hS0 with hd | ⟨j', hj', hcap, hno_old⟩
        · exact .inl hd
        · exact .inr ⟨j', Finset.mem_insert_of_mem hj', hcap, hno_old⟩
      · rcases h5 K hK0 with ⟨hdK, huniqK⟩ | ⟨_, _, _, hno_oldK⟩
        · right
          refine ⟨j, Finset.mem_insert_self _ _, ?_, ?_⟩
          · ext a
            simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
              incArcs_def, Set.mem_ofPred_eq]
            refine ⟨fun ⟨ha1, ha2⟩ ↦ ?_, fun ha ↦ ?_⟩
            · rcases ha1 with ⟨haK, _⟩ | rfl
              · exact False.elim (Set.disjoint_left.mp hdK haK ha2)
              · rfl
            · rw [ha]
              exact ⟨.inr rfl, .inl rfl⟩
          · intro j'' hj''
            rcases hj'' with ⟨hj''K, hne''⟩ | heq''
            · exact hne'' (congrArg (Prod.mk (nbhdOrder D hacyc hv i0).1)
                (congrArg Subtype.val (congrArg (nbhdOrder D hacyc hv)
                  (huniqK j'' j hj''K holdK))))
            · exact (nbhdOrder D hacyc hv i0).2 (Prod.mk.inj heq'').1
        · exact (hno_oldK j holdK).elim
    have hpart1 : ∀ S ∈ st1.1, Disjoint S (incArcs v) ∨
        ∃ j' ∈ insert j L.toFinset, S ∩ incArcs v = {(v, (nbhdOrder D hacyc hv j').1)} :=
      fun S hS ↦ (hpart1_full S hS).imp (fun h ↦ h.1) (fun ⟨j', hj', hc, _⟩ ↦ ⟨j', hj', hc⟩)
    have hpart0 : ∀ S ∈ st.1, Disjoint S (incArcs v) ∨
        ∃ j' ∈ L.toFinset, S ∩ incArcs v = {(v, (nbhdOrder D hacyc hv j').1)} :=
      fun S hS ↦ (h5 S hS).imp (fun h ↦ h.1) (fun ⟨j', hj', hc, _⟩ ↦ ⟨j', hj', hc⟩)
    have hev_usage_st : arcUsage st.1 st.2 e_v = 0 := h7 j hj_not_fin
    have hother_j' : ∀ j' ∈ L.toFinset,
        arcUsage st1.1 st1.2.1 (v, (nbhdOrder D hacyc hv j').1) =
          arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j').1) := by
      intro j' hj'
      have hj'_ne : j' ≠ j := fun heq ↦ hj_not_fin (heq ▸ hj')
      refine r10 _ (fun hmem ↦ hj'_ne ((nbhdOrder D hacyc hv).injective
        (Subtype.ext (Prod.mk.inj (Set.mem_singleton_iff.mp hmem)).2)))
        (fun heq ↦ (nbhdOrder D hacyc hv i0).2 (Prod.mk.inj heq).1.symm)
    have hev_usage_st1 : arcUsage st1.1 st1.2.1 e_v = rem1 - st1.2.2 := by
      have hle_ev := r9 e_v (Set.mem_singleton _)
      rw [hev_usage_st, zero_add] at hle_ev
      have hsum_eq1 :=
        sum_partition_incArcs (D := D) (hacyc := hacyc) (hv := hv) (lam := st1.2.1) hpart1
      have hsum_eq0 :=
        sum_partition_incArcs (D := D) (hacyc := hacyc) (hv := hv) (lam := st.2) hpart0
      rw [Finset.sum_insert hj_not_fin, Finset.sum_congr rfl hother_j'] at hsum_eq1
      have hintact : ∀ S ∈ st.1, Disjoint S (incArcs v) → e_old ∉ S →
          S ∈ st1.1 ∧ st1.2.1 S = st.2 S := by
        intro S hS hdS holdS
        have hno_touch : ∀ (L0 : List (Set (V × V)))
            (𝒥0 : Finset (Set (V × V))) (lam0 : Set (V × V) → ℕ) (rem0 : ℕ),
            S ∈ 𝒥0 → e_old ∉ S →
            (∀ K ∈ 𝒥0, (K \ {e_old}) ∪ {e_v} ≠ S) →
            let res0 := rerouteStep e_old {e_v} (𝒥0, lam0, rem0) L0
            S ∈ res0.1 ∧ res0.2.1 S = lam0 S := by
          intro L0
          induction L0 with
          | nil => intro 𝒥0 lam0 rem0 hS0 _ _; exact ⟨hS0, rfl⟩
          | cons K rest0 ih0 =>
            intro 𝒥0 lam0 rem0 hS0 holdS0 hnoK
            rw [rerouteStep_cons]
            by_cases hsk : rem0 = 0 ∨ e_old ∉ K ∨ K ∉ 𝒥0
            · rw [ite_eq_left_iff.mpr fun h ↦ (h hsk).elim]
              exact ih0 𝒥0 lam0 rem0 hS0 holdS0 hnoK
            · rw [ite_eq_right_iff.mpr fun h ↦ (hsk h).elim]
              push Not at hsk
              obtain ⟨_, holdK0, hK0⟩ := hsk
              have hSK : S ≠ K := fun h ↦ holdS0 (h ▸ holdK0)
              have hmem : S ∈ (if lam0 K - min (lam0 K) rem0 = 0 then 𝒥0.erase K else 𝒥0) ∪
                  if 0 < min (lam0 K) rem0 then {K \ {e_old} ∪ {e_v}} else ∅ := by
                rw [Finset.mem_union]
                left
                split_ifs
                · exact Finset.mem_erase.mpr ⟨hSK, hS0⟩
                · exact hS0
              have hnoK' : ∀ M ∈ (if lam0 K - min (lam0 K) rem0 = 0 then 𝒥0.erase K else 𝒥0) ∪
                  if 0 < min (lam0 K) rem0 then {K \ {e_old} ∪ {e_v}} else ∅,
                  M \ {e_old} ∪ {e_v} ≠ S := by
                intro M hM
                rw [Finset.mem_union] at hM
                rcases hM with hM1 | hM2
                · by_cases h0 : lam0 K - min (lam0 K) rem0 = 0
                  · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim] at hM1
                    exact hnoK M (Finset.mem_of_mem_erase hM1)
                  · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim] at hM1
                    exact hnoK M hM1
                · by_cases hp : 0 < min (lam0 K) rem0
                  · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, Finset.mem_singleton] at hM2
                    subst hM2
                    intro heq
                    have : e_v ∈ S := heq ▸ Set.mem_union_right _ (Set.mem_singleton _)
                    exact Set.disjoint_left.mp hdS this (.inl rfl)
                  · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim] at hM2
                    exact (Finset.notMem_empty _ hM2).elim
              obtain ⟨ih1, ih2⟩ := ih0
                ((if lam0 K - min (lam0 K) rem0 = 0 then 𝒥0.erase K else 𝒥0) ∪
                  if 0 < min (lam0 K) rem0 then {K \ {e_old} ∪ {e_v}} else ∅)
                (fun T ↦ (if T = K then lam0 K - min (lam0 K) rem0 else lam0 T) +
                  if T = K \ {e_old} ∪ {e_v} then min (lam0 K) rem0 else 0)
                (rem0 - min (lam0 K) rem0) hmem holdS0 hnoK'
              refine ⟨ih1, ih2.trans ?_⟩
              simp only [hSK, ↓reduceIte]
              split_ifs with heq
              · exact False.elim (hnoK K hK0 heq.symm)
              · exact add_zero _
        refine hno_touch st.1.toList st.1 st.2 rem1 hS holdS fun K _ heq ↦ ?_
        have : e_v ∈ S := heq ▸ Set.mem_union_right _ (Set.mem_singleton _)
        exact Set.disjoint_left.mp hdS this (.inl rfl)
      have hdisj_sub : ∀ S ∈ st1.1, Disjoint S (incArcs v) → S ∈ st.1 := by
        intro S hS hdS
        rcases r5 S hS with hS0 | ⟨_, _, _, rfl⟩
        · exact hS0
        · exact False.elim (Set.disjoint_left.mp hdS
            (Set.mem_union_right _ (Set.mem_singleton _)) (.inl rfl))
      have hsplit_st : (∑ S ∈ st.1 with Disjoint S (incArcs v), st.2 S) =
          (∑ S ∈ st.1 with Disjoint S (incArcs v) ∧ e_old ∉ S, st.2 S) +
          arcUsage st.1 st.2 e_old := by
        have hunion_f : (st.1.filter fun S ↦ Disjoint S (incArcs v)) =
            (st.1.filter fun S ↦ Disjoint S (incArcs v) ∧ e_old ∉ S) ∪
            (st.1.filter fun S ↦ e_old ∈ S) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_union]
          refine ⟨fun ⟨hS, hd⟩ ↦ ?_, ?_⟩
          · by_cases ho : e_old ∈ S
            · exact .inr ⟨hS, ho⟩
            · exact .inl ⟨hS, hd, ho⟩
          · rintro (⟨hS, hd, _⟩ | ⟨hS, ho⟩)
            · exact ⟨hS, hd⟩
            · refine ⟨hS, ?_⟩
              rcases h5 S hS with hd | ⟨_, _, _, hno⟩
              · exact hd.1
              · exact (hno j ho).elim
        have hdisj_f : Disjoint
            (st.1.filter fun S ↦ Disjoint S (incArcs v) ∧ e_old ∉ S)
            (st.1.filter fun S ↦ e_old ∈ S) := by
          rw [Finset.disjoint_left]
          intro S h1 h2
          exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
        rw [hunion_f, Finset.sum_union hdisj_f]
        congr 1
        rw [arcUsage_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp [Set.indicator_apply]
      have hsplit_st1 : (∑ S ∈ st1.1 with Disjoint S (incArcs v), st1.2.1 S) =
          (∑ S ∈ st.1 with Disjoint S (incArcs v) ∧ e_old ∉ S, st.2 S) +
          arcUsage st1.1 st1.2.1 e_old := by
        have hunion_f : (st1.1.filter fun S ↦ Disjoint S (incArcs v)) =
            (st.1.filter fun S ↦ Disjoint S (incArcs v) ∧ e_old ∉ S) ∪
            (st1.1.filter fun S ↦ e_old ∈ S) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_union]
          refine ⟨fun ⟨hS, hd⟩ ↦ ?_, ?_⟩
          · by_cases ho : e_old ∈ S
            · exact .inr ⟨hS, ho⟩
            · exact .inl ⟨hdisj_sub S hS hd, hd, ho⟩
          · rintro (⟨hS, hd, ho⟩ | ⟨hS, ho⟩)
            · exact ⟨(hintact S hS hd ho).1, hd⟩
            · refine ⟨hS, ?_⟩
              rcases hpart1_full S hS with hd | ⟨_, _, _, hno⟩
              · exact hd.1
              · exact (hno j ho).elim
        have hdisj_f : Disjoint
            (st.1.filter fun S ↦ Disjoint S (incArcs v) ∧ e_old ∉ S)
            (st1.1.filter fun S ↦ e_old ∈ S) := by
          rw [Finset.disjoint_left]
          intro S h1 h2
          exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
        rw [hunion_f, Finset.sum_union hdisj_f]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          obtain ⟨hS_st, hd, ho⟩ := Finset.mem_filter.mp hS
          exact (hintact S hS_st hd ho).2
        · rw [arcUsage_def, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          simp [Set.indicator_apply]
      rw [hsplit_st] at hsum_eq0
      rw [hsplit_st1] at hsum_eq1
      dsimp only [st1, rem1, e_v] at r3 r7 hsum_eq1 hsplit_st1 hle_ev ⊢
      omega
    have hcard_step1 : st1.1.card ≤ 𝒥_init.card +
        #{j' ∈ insert j L.toFinset |
          arcUsage st1.1 st1.2.1 (v, (nbhdOrder D hacyc hv j').1) =
            w (v, (nbhdOrder D hacyc hv j').1)} := by
      have hfilt_eq : ((insert j L.toFinset).filter fun j' ↦
            arcUsage st1.1 st1.2.1 (v, (nbhdOrder D hacyc hv j').1) =
              w (v, (nbhdOrder D hacyc hv j').1)) =
          (if arcUsage st1.1 st1.2.1 e_v = w e_v then {j} else ∅) ∪
          (L.toFinset.filter fun j' ↦
            arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j').1) =
              w (v, (nbhdOrder D hacyc hv j').1)) := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        by_cases hj'j : j' = j
        · subst hj'j
          split_ifs with hsat <;> simp [hj_not_fin, e_v, hsat]
        · split_ifs <;>
            simp only [hj'j, false_or, Finset.mem_singleton, Finset.notMem_empty,
              and_congr_right_iff]
          · intro hj'L
            rw [hother_j' j' hj'L]
          · intro hj'L
            rw [hother_j' j' hj'L]
      have hdisj_filt : Disjoint
          (if arcUsage st1.1 st1.2.1 e_v = w e_v then ({j} : Finset (Fin (nbhdCard D v))) else ∅)
          (L.toFinset.filter fun j' ↦
            arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j').1) =
              w (v, (nbhdOrder D hacyc hv j').1)) := by
        split_ifs
        · exact Finset.disjoint_singleton_left.mpr fun h ↦
            hj_not_fin (Finset.mem_filter.mp h).1
        · exact Finset.disjoint_empty_left _
      rw [hfilt_eq, Finset.card_union_of_disjoint hdisj_filt]
      by_cases hsat : arcUsage st1.1 st1.2.1 e_v = w e_v
      · simp only [hsat, ↓reduceIte, Finset.card_singleton]
        dsimp only [st1, rem1] at hsat ⊢
        split_ifs at r11 <;> omega
      · simp only [hsat, ↓reduceIte, Finset.card_empty, zero_add]
        dsimp only [st1, rem1] at hev_usage_st1 hsat ⊢
        have hrem1_pos : 0 < (rerouteStep e_old {e_v}
            (st.1, st.2, incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)
            st.1.toList).2.2 := by
          omega
        have hno_old_st1 :
            ∀ S ∈ (rerouteStep e_old {e_v}
              (st.1, st.2, incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)
              st.1.toList).1, e_old ∉ S :=
          r8.resolve_left (by omega)
        have h0_st1 : arcUsage (rerouteStep e_old {e_v}
              (st.1, st.2, incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)
              st.1.toList).1
            (rerouteStep e_old {e_v}
              (st.1, st.2, incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)
              st.1.toList).2.1 e_old = 0 := by
          rw [arcUsage_def]
          refine Finset.sum_eq_zero fun T hT ↦ ?_
          simp [hno_old_st1 T hT]
        have hst1_le :
            (rerouteStep e_old {e_v}
              (st.1, st.2, incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)
              st.1.toList).1.card ≤ st.1.card :=
          rerouteStep_card_le_of_usage_le hold_not_ev st.1.toList st.1 st.2 rem1 h1 h2
            (by omega)
        omega
    rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.union_comm, Finset.singleton_union]
    refine ⟨r1, r2, r3.trans h3, r4, hpart1_full, ?_, ?_, ?_, hcard_step1⟩
    · intro j' hj'
      rcases Finset.mem_insert.mp hj' with rfl | hj'L
      · have hinc_j' := hinc_eq_w j'
        have htr_j' := htrans0 j'
        dsimp only [step1Fn, st1, i0', rem1, e_old, e_v] at r6 r9 hev_usage_st1 hinc_j' htr_j' ⊢
        omega
      · rw [hother_j' j' hj'L]
        exact h6 j' hj'L
    · intro j' hj'
      simp only [Finset.mem_insert, not_or] at hj'
      have hev_ne : (v, (nbhdOrder D hacyc hv j').1) ≠ e_v := fun h ↦
        hj'.1 ((nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj h).2))
      have hold_ne : (v, (nbhdOrder D hacyc hv j').1) ≠ e_old := fun h ↦
        (nbhdOrder D hacyc hv i0).2 (Prod.mk.inj h).1.symm
      rw [r10 _ (fun hm ↦ hev_ne (Set.mem_singleton_iff.mp hm)) hold_ne]
      exact h7 j' hj'.2
    · intro e'
      have hcap_e' := h8 e'
      by_cases heq_e' : liftArc v e' = e_old
      · have hex_ins : ∃ j' ∈ insert j L.toFinset,
            liftArc v e' = ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j').1) :=
          ⟨j, Finset.mem_insert_self _ _, heq_e'⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hex_ins).elim]
        have htw : transferWeight D w hacyc hv e' = w e_old + rem1 := by
          have he'_eq : e' = (nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv j) :=
            liftArc_injective v heq_e'
          subst he'_eq
          rw [transferWeight_nbhdOrder]
          have hnot_lt : ¬ i0.1 < splitIndex D hacyc hv := by omega
          have hs_eq_i0 : i0.1 = splitIndex D hacyc hv := by dsimp only [i0]; omega
          have hs_lt_j : splitIndex D hacyc hv < j.1 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot_lt h.1).elim,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨hs_eq_i0, hs_lt_j⟩).elim]
          rfl
        have hnot_L : ¬ ∃ j' ∈ L.toFinset,
            liftArc v e' = ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j').1) := by
          rintro ⟨j', hj'L, heq'⟩
          have hj'j : j' = j := (nbhdOrder D hacyc hv).injective
            (Subtype.ext (Prod.mk.inj (heq'.symm.trans heq_e')).2)
          exact hj_not_fin (hj'j ▸ hj'L)
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot_L h).elim] at hcap_e'
        rw [heq_e'] at hcap_e' ⊢
        have hq_or : (rerouteStep e_old {e_v} (st.1, st.2, rem1) st.1.toList).2.2 = 0 ∨
            arcUsage (rerouteStep e_old {e_v} (st.1, st.2, rem1) st.1.toList).1
              (rerouteStep e_old {e_v} (st.1, st.2, rem1) st.1.toList).2.1 e_old = 0 :=
          r8.imp_right fun hno ↦ Finset.sum_eq_zero fun T hT ↦ by simp [hno T hT]
        dsimp only [step1Fn, st1, i0', rem1, e_old, e_v] at r6 r7 hcap_e' htw hev_usage_st1 hq_or ⊢
        omega
      · have hev_ne : liftArc v e' ≠ e_v := fun h ↦
          e'.1.2 (Prod.mk.inj h).1
        rw [r10 _ (fun hm ↦ hev_ne (Set.mem_singleton_iff.mp hm)) heq_e']
        have hiff_ex : (∃ j' ∈ insert j L.toFinset,
              liftArc v e' = ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j').1)) ↔
            (∃ j' ∈ L.toFinset,
              liftArc v e' = ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j').1)) := by
          refine ⟨?_, fun ⟨j', hj', h⟩ ↦ ⟨j', Finset.mem_insert_of_mem hj', h⟩⟩
          rintro ⟨j', hj', h⟩
          rcases Finset.mem_insert.mp hj' with rfl | hj'L
          · exact (heq_e' h).elim
          · exact ⟨j', hj'L, h⟩
        by_cases hexL : ∃ j' ∈ L.toFinset,
            liftArc v e' = ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j').1)
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff_ex.mpr hexL)).elim]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hexL).elim] at hcap_e'
          exact hcap_e'
        · rw [ite_eq_right_iff.mpr fun h ↦ (hexL (hiff_ex.mp h)).elim]
          rw [ite_eq_right_iff.mpr fun h ↦ (hexL h).elim] at hcap_e'
          exact hcap_e'

omit [DecidableEq V] in
private theorem mappingBack_case2_loop2
    {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic}
    {v : V} {hv : D.toSimpleGraphInclusive.IsSimplicial v} (hdic : D.IsDicutOf {v})
    {τ : ℕ} (𝒥_init : Finset (Set (V × V)))
    (after1 : Finset (Set (V × V)) × (Set (V × V) → ℕ))
    (hinit2 : Case2Loop2Inv w hacyc hv τ 𝒥_init after1 ∅ after1) :
    let step2Fn : Finset (Set (V × V)) × (Set (V × V) → ℕ) → Fin (nbhdCard D v) →
        Finset (Set (V × V)) × (Set (V × V) → ℕ) := fun st j ↦
      let e_v := (v, (nbhdOrder D hacyc hv j).1)
      let rem2 := w e_v - arcUsage st.1 st.2 e_v
      let st2 := augmentStep e_v (incArcs v) (st.1, st.2, rem2) st.1.toList
      (st2.1, st2.2.1)
    ∀ (L : List (Fin (nbhdCard D v))), L.Nodup → (∀ j ∈ L, 0 < j.1) →
      Case2Loop2Inv w hacyc hv τ 𝒥_init after1 L.toFinset (L.foldl step2Fn after1) := by
  classical
  intro step2Fn L
  induction L using List.reverseRecOn with
  | nil => intro _ _; simpa using hinit2
  | append_singleton L j ih =>
    intro hnodup hposL
    rw [List.nodup_append] at hnodup
    obtain ⟨hL_nodup, _, hdisjL⟩ := hnodup
    have hj_not_L : j ∉ L := fun hjL ↦ hdisjL j hjL j (List.mem_singleton.mpr rfl) rfl
    have hj_not_fin : j ∉ L.toFinset := by simpa [List.mem_toFinset] using hj_not_L
    have hj_pos : 0 < j.1 := hposL j (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      ih hL_nodup (fun x hx ↦ hposL x (List.mem_append_left _ hx))
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := L.foldl step2Fn after1
    set e_v := (v, (nbhdOrder D hacyc hv j).1)
    set rem2 := w e_v - arcUsage st.1 st.2 e_v
    set st2 := augmentStep e_v (incArcs v) (st.1, st.2, rem2) st.1.toList
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
      augmentStep_spec (e_add := e_v) (incV := incArcs v) (.inl rfl)
        (P := ValidCase2Set D hacyc hv)
        (fun S hPS ↦ validCase2Set_insert hacyc hv hdic j hPS)
        st.1.toList st.1 st.2 rem2 (Finset.nodup_toList _) h1 h2 h4
        (fun S hS _ ↦ Finset.mem_toList.mpr hS)
    have hev_unchanged : arcUsage st.1 st.2 e_v = arcUsage after1.1 after1.2 e_v :=
      h7 j hj_not_fin hj_pos
    have hcard_step2 : st2.1.card ≤
        𝒥_init.card +
          #{j' : Fin (nbhdCard D v) | 0 < j'.1 ∧
            arcUsage after1.1 after1.2 (v, (nbhdOrder D hacyc hv j').1) =
              w (v, (nbhdOrder D hacyc hv j').1)} +
          #{j' ∈ insert j L.toFinset |
            arcUsage after1.1 after1.2 (v, (nbhdOrder D hacyc hv j').1) <
              w (v, (nbhdOrder D hacyc hv j').1)} := by
      have hfilt_eq : ((insert j L.toFinset).filter fun j' ↦
            arcUsage after1.1 after1.2 (v, (nbhdOrder D hacyc hv j').1) <
              w (v, (nbhdOrder D hacyc hv j').1)) =
          (if arcUsage after1.1 after1.2 e_v < w e_v then {j} else ∅) ∪
          (L.toFinset.filter fun j' ↦
            arcUsage after1.1 after1.2 (v, (nbhdOrder D hacyc hv j').1) <
              w (v, (nbhdOrder D hacyc hv j').1)) := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        by_cases hj'j : j' = j
        · subst hj'j
          split_ifs with hlt <;> simp [hj_not_fin, e_v, hlt]
        · split_ifs <;> simp [hj'j]
      have hdisj_filt : Disjoint
          (if arcUsage after1.1 after1.2 e_v < w e_v then
            ({j} : Finset (Fin (nbhdCard D v))) else ∅)
          (L.toFinset.filter fun j' ↦
            arcUsage after1.1 after1.2 (v, (nbhdOrder D hacyc hv j').1) <
              w (v, (nbhdOrder D hacyc hv j').1)) := by
        split_ifs
        · exact Finset.disjoint_singleton_left.mpr fun h ↦
            hj_not_fin (Finset.mem_filter.mp h).1
        · exact Finset.disjoint_empty_left _
      rw [hfilt_eq, Finset.card_union_of_disjoint hdisj_filt]
      by_cases hlt_ev : arcUsage after1.1 after1.2 e_v < w e_v
      · simp only [hlt_ev, ↓reduceIte, Finset.card_singleton]
        dsimp only [st2]
        split_ifs at a10 <;> omega
      · have hrem2_0 : rem2 = 0 := by
          dsimp only [rem2]
          omega
        simp only [hlt_ev, ↓reduceIte, Finset.card_empty, zero_add]
        have ha10' : st2.1.card ≤ st.1.card + if rem2 = 0 then 0 else 1 := a10
        rw [ite_eq_left_iff.mpr fun h ↦ (h hrem2_0).elim] at ha10'
        omega
    rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.union_comm, Finset.singleton_union]
    refine ⟨a1, a2, a3.trans h3, a4, ?_, ?_, ?_, ?_, ?_, hcard_step2⟩
    · intro S hS
      rcases a5 S hS with hS0 | ⟨K, hK0, hdK, rfl⟩
      · exact h5 S hS0
      · right
        refine ⟨j, hj_pos, ?_⟩
        ext a
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, incArcs_def, Set.mem_ofPred_eq]
        refine ⟨fun ⟨ha1, ha2⟩ ↦ ?_, fun ha ↦ ?_⟩
        · rcases ha1 with rfl | haK
          · rfl
          · exact False.elim (Set.disjoint_left.mp hdK haK ha2)
        · rw [ha]
          exact ⟨.inl rfl, .inl rfl⟩
    · intro j' hj'pos
      by_cases hj'j : j' = j
      · subst hj'j
        have hle := h6 j' hj'pos
        dsimp only [step2Fn, st2, e_v, rem2] at a6 a7 ⊢
        omega
      · have hne : (v, (nbhdOrder D hacyc hv j').1) ≠ e_v := fun h ↦
          hj'j ((nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj h).2))
        rw [a9 _ hne]
        exact h6 j' hj'pos
    · intro j' hj' hj'pos
      simp only [Finset.mem_insert, not_or] at hj'
      have hne : (v, (nbhdOrder D hacyc hv j').1) ≠ e_v := fun h ↦
        hj'.1 ((nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj h).2))
      rw [a9 _ hne]
      exact h7 j' hj'.2 hj'pos
    · intro j' hj'
      rcases Finset.mem_insert.mp hj' with rfl | hj'L
      · rcases a8 with hrem0 | hno_disj
        · right
          dsimp only [step2Fn, st2, e_v, rem2] at a7 hrem0 ⊢
          have hle := h6 j' hj_pos
          omega
        · left
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          obtain ⟨hS2, hdS⟩ := Finset.mem_filter.mp hS
          exact (hno_disj S hS2 hdS).elim
      · have hne : (v, (nbhdOrder D hacyc hv j').1) ≠ e_v := fun h ↦
          hj_not_fin (by
            have : j' = j := (nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj h).2)
            rwa [← this])
        rw [a9 _ hne]
        rcases h8 j' hj'L with hdisj0 | hsat
        · left
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          obtain ⟨hS2, hdS⟩ := Finset.mem_filter.mp hS
          rcases a5 S hS2 with hS0 | ⟨_, _, _, rfl⟩
          · have hmem_f : S ∈ st.1.filter (fun T ↦ Disjoint T (incArcs v)) :=
              Finset.mem_filter.mpr ⟨hS0, hdS⟩
            have h0_st : st.2 S = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hdisj0 S hmem_f
            exact False.elim ((h2 S hS0).ne' h0_st)
          · exact False.elim (Set.disjoint_left.mp hdS (Set.mem_insert _ _) (.inl rfl))
        · exact .inr hsat
    · intro e'
      have hne : liftArc v e' ≠ e_v := fun h ↦ e'.1.2 (Prod.mk.inj h).1
      rw [a9 _ hne]
      exact h9 e'

omit [DecidableEq V] in
private theorem mappingBack_case2_cap
    {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v} (hdic : D.IsDicutOf {v})
    (hk0 : nbhdCard D v ≠ 0) {τ : ℕ} (hτ : (τ : ℕ∞) ≤ D.minDicutWeight w)
    (𝒥₂ : Finset (Set (V × V))) (lam₂ : Set (V × V) → ℕ)
    (l2_3 : ∑ S ∈ 𝒥₂, lam₂ S = τ)
    (l2_5 : ∀ S ∈ 𝒥₂, Disjoint S (incArcs v) ∨
      ∃ j : Fin (nbhdCard D v), 0 < j.1 ∧ S ∩ incArcs v = {(v, (nbhdOrder D hacyc hv j).1)})
    (l2_6 : ∀ j : Fin (nbhdCard D v), 0 < j.1 →
      arcUsage 𝒥₂ lam₂ (v, (nbhdOrder D hacyc hv j).1) ≤ w (v, (nbhdOrder D hacyc hv j).1))
    (l2_8 : ∀ j ∈ Finset.univ.filter (fun j : Fin (nbhdCard D v) ↦ 0 < j.1),
      Finset.sum (@Finset.filter _ (fun S ↦ Disjoint S (incArcs v)) (Classical.decPred _) 𝒥₂)
        lam₂ = 0 ∨
        arcUsage 𝒥₂ lam₂ (v, (nbhdOrder D hacyc hv j).1) = w (v, (nbhdOrder D hacyc hv j).1))
    (l2_9 : ∀ e' : DeletedVertex V v × DeletedVertex V v,
      arcUsage 𝒥₂ lam₂ (liftArc v e') ≤ w (liftArc v e')) :
    let e0 := (v, (nbhdOrder D hacyc hv ⟨0, Nat.pos_of_ne_zero hk0⟩).1)
    let fMap : Set (V × V) → Set (V × V) := fun S ↦
      @ite _ (Disjoint S (incArcs v)) (Classical.propDecidable _) (insert e0 S) S
    ∀ e ∈ D.arcSet,
      ∑ S ∈ 𝒥₂.image fMap,
        Set.indicator S (fun _ ↦ ∑ T ∈ 𝒥₂ with fMap T = S, lam₂ T) e ≤ w e := by
  classical
  have hs0 : splitIndex D hacyc hv = 0 :=
    splitIndex_eq_zero_of_isDicutOf_singleton hacyc hv hdic
  let i0 : Fin (nbhdCard D v) := ⟨0, Nat.pos_of_ne_zero hk0⟩
  let e0 := (v, (nbhdOrder D hacyc hv i0).1)
  let fMap : Set (V × V) → Set (V × V) := fun S ↦
    @ite _ (Disjoint S (incArcs v)) (Classical.propDecidable _) (insert e0 S) S
  intro e0' fMap' e he
  dsimp only [e0', fMap']
  have hsum_f : (∑ S ∈ 𝒥₂.image fMap,
        Set.indicator S (fun _ ↦ ∑ T ∈ 𝒥₂ with fMap T = S, lam₂ T) e) =
      ∑ T ∈ 𝒥₂, Set.indicator (fMap T) (fun _ ↦ lam₂ T) e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := 𝒥₂) (t := 𝒥₂.image fMap) (g := fMap)
      (fun T hT ↦ Finset.mem_image.mpr ⟨T, hT, rfl⟩)
      (f := fun T ↦ Set.indicator (fMap T) (fun _ ↦ lam₂ T) e)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases heS : e ∈ S
    · rw [Set.indicator_of_mem heS, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      split_ifs with heq
      · rw [Set.indicator_of_mem (heq ▸ heS)]
      · rfl
    · rw [Set.indicator_of_notMem heS]
      refine (Finset.sum_eq_zero fun T hT ↦ ?_).symm
      have heq := (Finset.mem_filter.mp hT).2
      rw [Set.indicator_of_notMem (heq ▸ heS)]
  rw [hsum_f]
  by_cases hev : e.1 = v ∨ e.2 = v
  · rcases hev with he1 | he2
    · have he2_ne : e.2 ≠ v := fun h ↦ by
        have : D.Adj v v := by simpa [he1, h] using he
        exact hacyc v (.single this)
      have hnb : D.toSimpleGraphInclusive.Adj v e.2 := by
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨he2_ne.symm, .inl (he1 ▸ he)⟩
      obtain ⟨j, hj⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
      have he_eq : e = (v, (nbhdOrder D hacyc hv j).1) := Prod.ext he1 hj.symm
      rw [he_eq]
      by_cases hj0 : j = i0
      · subst hj0
        have hcap_e0 : (∑ T ∈ 𝒥₂, Set.indicator (fMap T) (fun _ ↦ lam₂ T) e0) =
            ∑ T ∈ 𝒥₂ with Disjoint T (incArcs v), lam₂ T := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          dsimp only [fMap]
          split_ifs with hdT
          · exact Set.indicator_of_mem (Set.mem_insert _ _) _
          · have he0_not : e0 ∉ T := fun he0T ↦ by
              rcases l2_5 T hT with hdT' | ⟨j', hj'pos, hcap⟩
              · exact hdT hdT'
              · have hmem_inter : e0 ∈ T ∩ incArcs v := ⟨he0T, .inl rfl⟩
                rw [hcap, Set.mem_singleton_iff] at hmem_inter
                have : i0 = j' :=
                  (nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj hmem_inter).2)
                subst this
                exact Nat.lt_irrefl 0 hj'pos
            exact Set.indicator_of_notMem he0_not _
        dsimp only [e0] at hcap_e0
        rw [hcap_e0]
        by_cases hrem0 : (∑ T ∈ 𝒥₂ with Disjoint T (incArcs v), lam₂ T) = 0
        · rw [hrem0]; exact Nat.zero_le _
        · have hall_sat : ∀ j' : Fin (nbhdCard D v), 0 < j'.1 →
              arcUsage 𝒥₂ lam₂ (v, (nbhdOrder D hacyc hv j').1) =
                w (v, (nbhdOrder D hacyc hv j').1) := by
            intro j' hj'pos
            exact (l2_8 j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'pos⟩)).resolve_left
              hrem0
          have hpart2 : ∀ S ∈ 𝒥₂, Disjoint S (incArcs v) ∨
              ∃ j' ∈ Finset.univ.filter (fun j' : Fin (nbhdCard D v) ↦ 0 < j'.1),
                S ∩ incArcs v = {(v, (nbhdOrder D hacyc hv j').1)} := by
            intro S hS
            rcases l2_5 S hS with hd | ⟨j', hj'pos, hcap⟩
            · exact .inl hd
            · exact .inr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'pos⟩, hcap⟩
          have hsum_p :=
            sum_partition_incArcs (D := D) (hacyc := hacyc) (hv := hv) (lam := lam₂) hpart2
          rw [l2_3, Finset.sum_congr rfl fun j' hj' ↦
            hall_sat j' (Finset.mem_filter.mp hj').2] at hsum_p
          have hdic_w : D.dicutWeight w {v} =
              w e0 + ∑ j' : Fin (nbhdCard D v) with 0 < j'.1,
                w (v, (nbhdOrder D hacyc hv j').1) := by
            rw [Digraph.dicutWeight_eq_sum_outArcSet]
            have hbij : (∑ j' : Fin (nbhdCard D v), w (v, (nbhdOrder D hacyc hv j').1)) =
                ∑ a ∈ Finset.univ.filter (· ∈ D.outArcSet {v}), w a := by
              refine Finset.sum_bij (fun (j' : Fin (nbhdCard D v)) _ ↦
                  (v, (nbhdOrder D hacyc hv j').1)) ?_ ?_ ?_ ?_
              · intro j' _
                have hvj' : D.Adj v (nbhdOrder D hacyc hv j').1 :=
                  (splitIndex_le_iff hacyc hv j').mp (by omega)
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, ⟨hvj', rfl, (nbhdOrder D hacyc hv j').2⟩⟩
              · intro j₁ _ j₂ _ heq
                exact (nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj heq).2)
              · intro a ha
                obtain ⟨hadj, hav, hane⟩ := (Finset.mem_filter.mp ha).2
                rw [Set.mem_singleton_iff] at hav hane
                have hnb' : D.toSimpleGraphInclusive.Adj v a.2 := by
                  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
                  exact ⟨Ne.symm hane, .inl (hav ▸ hadj)⟩
                obtain ⟨j', hj'⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb'
                exact ⟨j', Finset.mem_univ _, Prod.ext hav.symm hj'⟩
              · intro _ _
                rfl
            rw [← hbij]
            have huniv_split : (Finset.univ : Finset (Fin (nbhdCard D v))) =
                insert i0 (Finset.univ.filter fun j' : Fin (nbhdCard D v) ↦ 0 < j'.1) := by
              ext j'
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
                true_iff, Fin.ext_iff]
              dsimp only [i0]
              omega
            have hi0_not :
                i0 ∉ (Finset.univ.filter fun j' : Fin (nbhdCard D v) ↦ 0 < j'.1) := by
              simp [i0]
            conv_lhs => rw [huniv_split, Finset.sum_insert hi0_not]
          have hτ_le : τ ≤ D.dicutWeight w {v} := by
            have hle := hτ.trans (Digraph.minDicutWeight_le_dicutWeight (w := w) hdic)
            exact_mod_cast hle
          dsimp only [e0] at hdic_w
          rw [Finset.sum_filter] at hsum_p ⊢
          omega
      · have hjpos : 0 < j.1 := by
          have hne : j.1 ≠ i0.1 := fun h ↦ hj0 (Fin.ext h)
          dsimp only [i0] at hne
          omega
        have hsame_j : (∑ T ∈ 𝒥₂,
              Set.indicator (fMap T) (fun _ ↦ lam₂ T) (v, (nbhdOrder D hacyc hv j).1)) =
            arcUsage 𝒥₂ lam₂ (v, (nbhdOrder D hacyc hv j).1) := by
          rw [arcUsage_def]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          have hiff : (v, (nbhdOrder D hacyc hv j).1) ∈ fMap T ↔
              (v, (nbhdOrder D hacyc hv j).1) ∈ T := by
            dsimp only [fMap]
            split_ifs
            · refine Set.mem_insert_iff.trans (or_iff_right fun h ↦ hj0 ?_)
              exact (nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj h).2)
            · rfl
          simp [Set.indicator_apply, hiff]
        rw [hsame_j]
        exact l2_6 j hjpos
    · exfalso
      exact hdic.not_adj_of_notMem_mem (by
        intro he1
        rw [Set.mem_singleton_iff] at he1
        have he' : D.Adj v v := by simpa [he1, he2] using he
        exact hacyc v (.single he')) (Set.mem_singleton_iff.mpr he2) he
  · push Not at hev
    let e' : DeletedVertex V v × DeletedVertex V v := (⟨e.1, hev.1⟩, ⟨e.2, hev.2⟩)
    have he_eq : e = liftArc v e' := rfl
    have hsame : (∑ T ∈ 𝒥₂, Set.indicator (fMap T) (fun _ ↦ lam₂ T) e) =
        arcUsage 𝒥₂ lam₂ e := by
      rw [arcUsage_def]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hiff : e ∈ fMap T ↔ e ∈ T := by
        dsimp only [fMap]
        split_ifs
        · refine Set.mem_insert_iff.trans (or_iff_right fun h ↦ hev.1 ?_)
          exact (Prod.mk.inj h).1
        · rfl
      simp [Set.indicator_apply, hiff]
    rw [hsame, he_eq]
    exact l2_9 e'

/-- Case 2 (`D.IsDicutOf {v}`) specification for `mappingBack`. -/
theorem mappingBack_case2_spec {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v} (hdic : D.IsDicutOf {v})
    {τ : ℕ} (hτ : (τ : ℕ∞) ≤ D.minDicutWeight w)
    {𝒥' : Finset (Set (DeletedVertex V v × DeletedVertex V v))}
    {lam' : Set (DeletedVertex V v × DeletedVertex V v) → ℕ}
    (hpack' : (deleteVertex D v).IsCompactDijoinPacking
      (transferWeight D w hacyc hv) τ 𝒥' lam') :
    let res := mappingBack D w hacyc hv 𝒥' lam'
    D.IsCompactDijoinPacking w τ res.1 res.2 ∧
    res.1.card ≤ 𝒥'.card + (nbhdCard D v - 1) := by
  classical
  rw [mappingBack_def]
  simp only [hdic, ↓reduceDIte]
  set s := splitIndex D hacyc hv
  set k := nbhdCard D v
  have hs0 : s = 0 := splitIndex_eq_zero_of_isDicutOf_singleton hacyc hv hdic
  by_cases hk0 : k = 0
  · simp only [k, hk0, ↓reduceDIte]
    have hd_w0 : D.dicutWeight w {v} = 0 := by
      rw [Digraph.dicutWeight_eq_sum_outArcSet]
      refine Finset.sum_eq_zero fun ⟨a, b⟩ he ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.mem_outArcSet_iff,
        Set.mem_singleton_iff] at he
      obtain ⟨hab, rfl, hbv⟩ := he
      have hnb : D.toSimpleGraphInclusive.Adj a b := by
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨fun h ↦ hbv h.symm, .inl hab⟩
      obtain ⟨i, _⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
      have : i.1 < k := i.2
      omega
    have hτ0 : τ = 0 := by
      have hle := hτ.trans (Digraph.minDicutWeight_le_dicutWeight (w := w) hdic)
      rw [hd_w0] at hle
      exact_mod_cast le_antisymm hle bot_le
    exact ⟨⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [hτ0], fun _ _ ↦ by simp⟩,
      by simp⟩
  · simp only [k, hk0, ↓reduceDIte]
    set i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
    set 𝒥'_pruned := 𝒥'.image (pruneCase2Dijoin hacyc hv hk0)
    set lam'_pruned : Set (DeletedVertex V v × DeletedVertex V v) → ℕ := fun J' ↦
      ∑ K' ∈ 𝒥' with pruneCase2Dijoin hacyc hv hk0 K' = J', lam' K'
    have hpack'_pruned : (deleteVertex D v).IsCompactDijoinPacking
        (transferWeight D w hacyc hv) τ 𝒥'_pruned lam'_pruned := by
      refine ⟨?_, ?_, ?_⟩
      · intro J' hJ'
        obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hJ'
        exact pruneCase2Dijoin_isDijoin hacyc hv hk0 (hpack'.1 K' hK')
      · dsimp only [𝒥'_pruned, lam'_pruned]
        rw [Finset.sum_fiberwise_of_maps_to
          (s := 𝒥') (t := 𝒥'.image (pruneCase2Dijoin hacyc hv hk0))
          (g := pruneCase2Dijoin hacyc hv hk0)
          (fun K' hK' ↦ Finset.mem_image.mpr ⟨K', hK', rfl⟩)
          (f := lam')]
        exact hpack'.2.1
      · intro e' he'
        dsimp only [𝒥'_pruned, lam'_pruned]
        have hsum_eq : (∑ J' ∈ 𝒥'.image (pruneCase2Dijoin hacyc hv hk0),
              Set.indicator J' (fun _ ↦ ∑ K' ∈ 𝒥' with
                pruneCase2Dijoin hacyc hv hk0 K' = J', lam' K') e') ≤
            ∑ K' ∈ 𝒥', Set.indicator K' (fun _ ↦ lam' K') e' := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := 𝒥') (t := 𝒥'.image (pruneCase2Dijoin hacyc hv hk0))
            (g := pruneCase2Dijoin hacyc hv hk0)
            (fun K' hK' ↦ Finset.mem_image.mpr ⟨K', hK', rfl⟩)
            (f := fun K' ↦ Set.indicator K' (fun _ ↦ lam' K') e')]
          refine Finset.sum_le_sum fun J' _ ↦ ?_
          by_cases he'J' : e' ∈ J'
          · rw [Set.indicator_of_mem he'J', Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_le_sum fun K' _ ↦ ?_
            split_ifs with heq
            · rw [Set.indicator_of_mem (heq ▸ he'J').1]
            · exact Nat.zero_le _
          · rw [Set.indicator_of_notMem he'J']
            exact Nat.zero_le _
        exact hsum_eq.trans (hpack'.2.2 e' he')
    obtain ⟨h0_zero, h0_pos, h0_sum, h0_dij, h0_cap, h0_inc, h0_card⟩ :=
      liftPacking_spec hpack'_pruned
    have h0_card_le : (liftPacking v 𝒥'_pruned lam'_pruned).1.card ≤ 𝒥'.card :=
      h0_card.trans Finset.card_image_le
    have hInv1_init : Case2Loop1Inv w hacyc hv hk0 τ
        (liftPacking v 𝒥'_pruned lam'_pruned).1 ∅ (liftPacking v 𝒥'_pruned lam'_pruned) := by
      refine ⟨h0_zero, h0_pos, h0_sum, ?_, ?_, ?_, ?_, ?_, by simp⟩
      · intro S hS
        obtain ⟨J', _, hJ', rfl⟩ := h0_dij S hS
        exact validCase2Set_of_lift hacyc hv hJ'
      · intro S hS
        obtain ⟨J', hJ'_mem, _, rfl⟩ := h0_dij S hS
        obtain ⟨K', _, rfl⟩ := Finset.mem_image.mp hJ'_mem
        refine .inl ⟨disjoint_liftArcSet_incArcs v _, fun j1 j2 h1 h2 ↦ ?_⟩
        have h1' : (nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv j1) ∈
            pruneCase2Dijoin hacyc hv hk0 K' := mem_liftArcSet_iff.mp h1
        have h2' : (nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv j2) ∈
            pruneCase2Dijoin hacyc hv hk0 K' := mem_liftArcSet_iff.mp h2
        exact pruneCase2Dijoin_unique hacyc hv hk0 K' h1' h2'
      · intro j hj
        exact (Finset.notMem_empty _ hj).elim
      · intro j _
        exact h0_inc _ (.inl rfl)
      · intro e'
        simp only [Finset.notMem_empty, false_and, exists_false, ↓reduceIte]
        exact h0_cap e'
    set jList : List (Fin k) := (Finset.univ.filter fun j : Fin k ↦ 0 < j.1).toList
    have hjList_toFinset : jList.toFinset = Finset.univ.filter fun j : Fin k ↦ 0 < j.1 := by
      ext j
      simp [jList]
    obtain ⟨l1_1, l1_2, l1_3, l1_4, l1_5, l1_6, l1_7, l1_8, l1_9⟩ :=
      mappingBack_case2_loop1 hdic hk0 (liftPacking v 𝒥'_pruned lam'_pruned).1
        (liftPacking v 𝒥'_pruned lam'_pruned).2 hInv1_init jList (Finset.nodup_toList _)
        (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2)
    rw [hjList_toFinset] at l1_5 l1_6 l1_7 l1_8 l1_9
    obtain ⟨𝒥₁, lam₁, hafter1⟩ : ∃ 𝒥₁ lam₁, (𝒥₁, lam₁) =
        jList.foldl (fun st j ↦
          let e_old := ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1)
          let e_v := (v, (nbhdOrder D hacyc hv j).1)
          let rem1 := incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
          let st1 := rerouteStep e_old {e_v} (st.1, st.2, rem1) st.1.toList
          (st1.1, st1.2.1)) (liftPacking v 𝒥'_pruned lam'_pruned) := ⟨_, _, rfl⟩
    rw [← hafter1] at l1_1 l1_2 l1_3 l1_4 l1_5 l1_6 l1_7 l1_8 l1_9
    have hInv2_init : Case2Loop2Inv w hacyc hv τ
        (liftPacking v 𝒥'_pruned lam'_pruned).1 (𝒥₁, lam₁) ∅ (𝒥₁, lam₁) := by
      refine ⟨l1_1, l1_2, l1_3, l1_4, ?_, ?_, fun _ _ _ ↦ rfl,
        fun j hj ↦ (Finset.notMem_empty _ hj).elim, ?_, ?_⟩
      · intro S hS
        rcases l1_5 S hS with ⟨hd, _⟩ | ⟨j, hj, hcap, _⟩
        · exact .inl hd
        · exact .inr ⟨j, (Finset.mem_filter.mp hj).2, hcap⟩
      · intro j hj
        exact l1_6 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      · intro e'
        have hcap := l1_8 e'
        by_cases hex : ∃ j ∈ Finset.univ.filter (fun j : Fin k ↦ 0 < j.1),
            liftArc v e' = ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1)
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim] at hcap
          exact hcap
        · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim] at hcap
          have htw_eq : transferWeight D w hacyc hv e' = w (liftArc v e') := by
            rw [transferWeight_def]
            have hsum0 : (∑ i : Fin k, ∑ j : Fin k,
                if e' = (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) then
                  if i.1 < splitIndex D hacyc hv ∧ splitIndex D hacyc hv ≤ j.1 then
                    matchingMult D w hacyc hv i j
                  else if i.1 = splitIndex D hacyc hv ∧ splitIndex D hacyc hv < j.1 then
                    incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
                  else 0
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
              have hnot1 : ¬ (i.1 < splitIndex D hacyc hv ∧ splitIndex D hacyc hv ≤ j.1) := by
                have : splitIndex D hacyc hv = 0 := hs0; omega
              have hnot2 : ¬ (e' = (nbhdOrder D hacyc hv i, nbhdOrder D hacyc hv j) ∧
                  i.1 = splitIndex D hacyc hv ∧ splitIndex D hacyc hv < j.1) := by
                rintro ⟨rfl, his, hsj⟩
                have hi0 : i = i0 := Fin.ext (by
                  dsimp only [i0]; have : splitIndex D hacyc hv = 0 := hs0; omega)
                apply hex
                refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have : splitIndex D hacyc hv = 0 := hs0; omega⟩, ?_⟩
                rw [hi0]
                rfl
              split_ifs <;> tauto
            rw [hsum0, add_zero]
            rfl
          omega
      · simpa [Finset.filter_filter] using l1_9
    obtain ⟨l2_1, l2_2, l2_3, l2_4, l2_5, l2_6, _, l2_8, l2_9, l2_10⟩ :=
      mappingBack_case2_loop2 hdic (liftPacking v 𝒥'_pruned lam'_pruned).1 (𝒥₁, lam₁)
        hInv2_init jList (Finset.nodup_toList _)
        (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2)
    rw [hjList_toFinset] at l2_8 l2_10
    obtain ⟨𝒥₂, lam₂, hafter2⟩ : ∃ 𝒥₂ lam₂, (𝒥₂, lam₂) =
        jList.foldl (fun st j ↦
          let e_v := (v, (nbhdOrder D hacyc hv j).1)
          let rem2 := w e_v - arcUsage st.1 st.2 e_v
          let st2 := augmentStep e_v (incArcs v) (st.1, st.2, rem2) st.1.toList
          (st2.1, st2.2.1)) (𝒥₁, lam₁) := ⟨_, _, rfl⟩
    rw [← hafter2] at l2_1 l2_2 l2_3 l2_4 l2_5 l2_6 l2_8 l2_9 l2_10
    have hgoal_eq : (jList.foldl (fun st j ↦
          let e_v := (v, (nbhdOrder D hacyc hv j).1)
          let rem2 := w e_v - arcUsage st.1 st.2 e_v
          let st2 := augmentStep e_v (incArcs v) (st.1, st.2, rem2) st.1.toList
          (st2.1, st2.2.1))
        (jList.foldl (fun st j ↦
          let e_old := ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1)
          let e_v := (v, (nbhdOrder D hacyc hv j).1)
          let rem1 := incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
          let st1 := rerouteStep e_old {e_v} (st.1, st.2, rem1) st.1.toList
          (st1.1, st1.2.1)) (liftPacking v 𝒥'_pruned lam'_pruned))) = (𝒥₂, lam₂) := by
      rw [← hafter1, ← hafter2]
    rw [hgoal_eq]
    set e0 := (v, (nbhdOrder D hacyc hv i0).1)
    let fMap : Set (V × V) → Set (V × V) := fun S ↦
      if Disjoint S (incArcs v) then insert e0 S else S
    set 𝒥_final := 𝒥₂.image fMap
    set lam_final : Set (V × V) → ℕ := fun S ↦
      ∑ T ∈ 𝒥₂ with fMap T = S, lam₂ T
    -- Card bound
    have hcard_pos_j : (#{j : Fin k | 0 < j.1}) = k - 1 := by
      rw [← Finset.card_range (k - 1)]
      refine Finset.card_bij (fun j _ ↦ j.1 - 1)
        (fun j hj ↦ Finset.mem_range.mpr (by
          have := (Finset.mem_filter.mp hj).2
          have := j.2
          omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := (Finset.mem_filter.mp hj₁).2
          have := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega))
        (fun a ha ↦ ⟨⟨a + 1, by have := Finset.mem_range.mp ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by simp⟩)
    have hcard_split_j : #{j : Fin k | 0 < j.1 ∧
          arcUsage 𝒥₁ lam₁ (v, (nbhdOrder D hacyc hv j).1) =
            w (v, (nbhdOrder D hacyc hv j).1)} +
        #{j ∈ Finset.univ.filter (fun j : Fin k ↦ 0 < j.1) |
          arcUsage 𝒥₁ lam₁ (v, (nbhdOrder D hacyc hv j).1) <
            w (v, (nbhdOrder D hacyc hv j).1)} =
        k - 1 := by
      rw [← hcard_pos_j, ← Finset.card_union_of_disjoint]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ h1.1), fun hj ↦ ?_⟩
        have hle := l1_6 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact .inl ⟨hj, heq⟩
        · exact .inr ⟨hj, hlt⟩
      · rw [Finset.disjoint_left]
        intro j h1 h2
        have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2
        omega
    change 𝒥₂.card ≤ (liftPacking v 𝒥'_pruned lam'_pruned).1.card +
        #{j : Fin k | 0 < j.1 ∧
          arcUsage 𝒥₁ lam₁ (v, (nbhdOrder D hacyc hv j).1) =
            w (v, (nbhdOrder D hacyc hv j).1)} +
        #{j ∈ Finset.univ.filter (fun j : Fin k ↦ 0 < j.1) |
          arcUsage 𝒥₁ lam₁ (v, (nbhdOrder D hacyc hv j).1) <
            w (v, (nbhdOrder D hacyc hv j).1)} at l2_10
    have hcard_final : 𝒥_final.card ≤ 𝒥'.card + (k - 1) := by
      calc
        𝒥_final.card ≤ 𝒥₂.card := Finset.card_image_le
        _ ≤ (liftPacking v 𝒥'_pruned lam'_pruned).1.card + (k - 1) := by omega
        _ ≤ 𝒥'.card + (k - 1) := Nat.add_le_add_right h0_card_le _
    -- Packing validity
    refine ⟨⟨?_, ?_, ?_⟩, hcard_final⟩
    · intro S hS
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
      dsimp only [fMap]
      split_ifs with hdT
      · exact (validCase2Set_insert hacyc hv hdic i0 (l2_4 T hT)).isDijoin hdic (Set.mem_insert _ _)
      · rcases l2_5 T hT with hdT' | ⟨j, _, hcap⟩
        · exact (hdT hdT').elim
        · have hjT : (v, (nbhdOrder D hacyc hv j).1) ∈ T := by
            have : (v, (nbhdOrder D hacyc hv j).1) ∈ T ∩ incArcs v := by
              rw [hcap]; exact Set.mem_singleton _
            exact this.1
          exact (l2_4 T hT).isDijoin hdic hjT
    · dsimp only [𝒥_final, lam_final]
      rw [Finset.sum_fiberwise_of_maps_to (s := 𝒥₂) (t := 𝒥₂.image fMap) (g := fMap)
        (f := lam₂) (fun T hT ↦ Finset.mem_image.mpr ⟨T, hT, rfl⟩)]
      exact l2_3
    · exact mappingBack_case2_cap hdic hk0 hτ 𝒥₂ lam₂ l2_3 l2_5 l2_6 l2_8 l2_9

end MappingBackCase2Proofs

end Papers.arxiv_2501_10918
