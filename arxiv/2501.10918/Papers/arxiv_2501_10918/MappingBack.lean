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

public import Papers.arxiv_2501_10918.MappingBackCase2

/-!
# Correctness of `Algorithm 2` (`mappingBack`) and `Theorem 5` (`thm:map_back`)

This module proves Case 1 (`¬ D.IsDicutOf {v}`) correctness and the support-cardinality bound of
`mappingBack` (`Algorithm 2`, `alg:support`) and deduces **Theorem 5** (`thm:map_back`) of
Cornuéjols, Liu, and Ravi, *"Packing Dijoins in Weighted Chordal Digraphs"* (`arXiv:2501.10918`):

- `mappingBack_case1_spec`: correctness and `𝒥.card ≤ 𝒥'.card + (nbhdCard D v - 1)` in Case 1
  (`¬ D.IsDicutOf {v}`).
- `mappingBack_spec`: unified correctness and support bound for `mappingBack`.
- **Theorem 5 (`exists_isCompactDijoinPacking_of_transferWeight`,
  `exists_isDijoinPacking_of_transferWeight`, `thm:map_back`)**.

## Source correspondence

- `main.tex`:
  - Theorem 5 (`thm:map_back`): `exists_isCompactDijoinPacking_of_transferWeight`,
    `exists_isDijoinPacking_of_transferWeight`.
  - Algorithm 2 (`alg:support`) and Lemma 6 (`lemma:support`, step bound): `mappingBack_spec`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_10918

section MappingBackProofs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Case 1 (`¬ D.IsDicutOf {v}`) specification for `mappingBack`. -/
theorem mappingBack_case1_spec {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v} (hdic : ¬ D.IsDicutOf {v})
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv)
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
  by_cases hdic_c : D.IsDicutOf {v}ᶜ
  · simp only [hdic_c, ↓reduceDIte]
    have hd_w0 := dicutWeight_compl_singleton_eq_zero hsum hdic_c
    have hτ0 : τ = 0 := by
      have hle := hτ.trans (Digraph.minDicutWeight_le_dicutWeight (w := w) hdic_c)
      rw [hd_w0] at hle
      exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    exact ⟨⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [hτ0], fun _ _ ↦ by simp⟩,
      by simp⟩
  · simp only [hdic_c, ↓reduceDIte]
    set init1 := liftPacking v 𝒥' lam'
    obtain ⟨h0_zero, h0_pos, h0_sum, h0_dij, h0_cap, h0_inc, h0_card⟩ := liftPacking_spec hpack'
    let stepAmount : Fin k × Fin k → ℕ := fun p ↦
      if p.1.1 < s ∧ s ≤ p.2.1 then matchingMult D w hacyc hv p.1 p.2
      else if p.1.1 = s ∧ s < p.2.1 then
        incWeight D w hacyc hv p.2 - transferredIncWeight D w hacyc hv p.2
      else 0
    let InvP : Finset (Fin k × Fin k) → Finset (Set (V × V)) × (Set (V × V) → ℕ) → Prop :=
      fun done st ↦
        (∀ S ∉ st.1, st.2 S = 0) ∧
        (∀ S ∈ st.1, 0 < st.2 S) ∧
        (∑ S ∈ st.1, st.2 S = τ) ∧
        (∀ S ∈ st.1, ValidCase1Set D hacyc hv S) ∧
        (∀ i : Fin k, i.1 < s →
          arcUsage st.1 st.2 ((nbhdOrder D hacyc hv i).1, v) ≤
            ∑ j : Fin k with s ≤ j.1 ∧ (i, j) ∈ done, matchingMult D w hacyc hv i j) ∧
        (∀ j : Fin k, s ≤ j.1 →
          arcUsage st.1 st.2 (v, (nbhdOrder D hacyc hv j).1) ≤
            (∑ i : Fin k with i.1 < s ∧ (i, j) ∈ done, matchingMult D w hacyc hv i j) +
            (∑ i : Fin k with i.1 = s ∧ s < j.1 ∧ (i, j) ∈ done,
              (incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j))) ∧
        (∀ e' : DeletedVertex V v × DeletedVertex V v,
          arcUsage st.1 st.2 (liftArc v e') ≤
            transferWeight D w hacyc hv e' -
              ∑ p ∈ done,
                if liftArc v e' = ((nbhdOrder D hacyc hv p.1).1, (nbhdOrder D hacyc hv p.2).1) then
                  stepAmount p
                else 0) ∧
        st.1.card ≤ init1.1.card + #{p ∈ done | 0 < stepAmount p}
    have hInvP_init : InvP ∅ init1 := by
      refine ⟨h0_zero, h0_pos, h0_sum, ?_, ?_, ?_, ?_, by simp⟩
      · intro S hS
        obtain ⟨J', _, hJ', rfl⟩ := h0_dij S hS
        exact validCase1Set_of_lift hacyc hv hJ'
      · intro i _
        rw [h0_inc _ (.inr rfl)]
        exact Nat.zero_le _
      · intro j _
        rw [h0_inc _ (.inl rfl)]
        exact Nat.zero_le _
      · intro e'
        simpa using h0_cap e'
    let stepPFn : Finset (Set (V × V)) × (Set (V × V) → ℕ) → Fin k × Fin k →
        Finset (Set (V × V)) × (Set (V × V) → ℕ) := fun st p ↦
      let e_old := ((nbhdOrder D hacyc hv p.1).1, (nbhdOrder D hacyc hv p.2).1)
      if p.1.1 < s ∧ s ≤ p.2.1 then
        let R_new := {((nbhdOrder D hacyc hv p.1).1, v), (v, (nbhdOrder D hacyc hv p.2).1)}
        let rem := matchingMult D w hacyc hv p.1 p.2
        let res := rerouteStep e_old R_new (st.1, st.2, rem) st.1.toList
        (res.1, res.2.1)
      else if p.1.1 = s ∧ s < p.2.1 then
        let R_new := {(v, (nbhdOrder D hacyc hv p.2).1)}
        let rem := incWeight D w hacyc hv p.2 - transferredIncWeight D w hacyc hv p.2
        let res := rerouteStep e_old R_new (st.1, st.2, rem) st.1.toList
        (res.1, res.2.1)
      else
        st
    have hfoldP : ∀ (L : List (Fin k × Fin k)), L.Nodup →
        InvP L.toFinset (L.foldl stepPFn init1) := by
      intro L
      induction L using List.reverseRecOn with
      | nil => intro _; simpa using hInvP_init
      | append_singleton L p ih =>
        intro hnodup
        rw [List.nodup_append] at hnodup
        obtain ⟨hL_nodup, _, hdisjL⟩ := hnodup
        have hp_not_L : p ∉ L := fun hpL ↦ hdisjL p hpL p (List.mem_singleton.mpr rfl) rfl
        have hp_not_fin : p ∉ L.toFinset := by simpa [List.mem_toFinset] using hp_not_L
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hL_nodup
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [stepPFn]
        set st := L.foldl stepPFn init1
        set e_old := ((nbhdOrder D hacyc hv p.1).1, (nbhdOrder D hacyc hv p.2).1)
        have hfilt_card : #{q ∈ insert p L.toFinset | 0 < stepAmount q} =
            (if 0 < stepAmount p then 1 else 0) + #{q ∈ L.toFinset | 0 < stepAmount q} := by
          have hfeq : ((insert p L.toFinset).filter fun q ↦ 0 < stepAmount q) =
              (if 0 < stepAmount p then {p} else ∅) ∪
              (L.toFinset.filter fun q ↦ 0 < stepAmount q) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
            by_cases hqp : q = p
            · subst hqp
              by_cases hp0 : 0 < stepAmount q <;> simp [hp0, hp_not_fin]
            · by_cases hp0 : 0 < stepAmount p <;> simp [hqp, hp0]
          have hdisj : Disjoint
              (if 0 < stepAmount p then ({p} : Finset (Fin k × Fin k)) else ∅)
              (L.toFinset.filter fun q ↦ 0 < stepAmount q) := by
            split_ifs
            · exact Finset.disjoint_singleton_left.mpr fun h ↦
                hp_not_fin (Finset.mem_filter.mp h).1
            · exact Finset.disjoint_empty_left _
          rw [hfeq, Finset.card_union_of_disjoint hdisj]
          split_ifs <;> simp
        by_cases hc1 : p.1.1 < s ∧ s ≤ p.2.1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim]
          set R_new : Set (V × V) :=
            {((nbhdOrder D hacyc hv p.1).1, v), (v, (nbhdOrder D hacyc hv p.2).1)}
          set rem := matchingMult D w hacyc hv p.1 p.2
          have hold_not_R : e_old ∉ R_new := by
            rintro (heq | heq)
            · exact (nbhdOrder D hacyc hv p.2).2 (Prod.mk.inj heq).2
            · exact (nbhdOrder D hacyc hv p.1).2 (Prod.mk.inj heq).1
          obtain ⟨r1, r2, r3, r4, _, r6, r7, r8, r9, r10, r11⟩ :=
            rerouteStep_spec hold_not_R
              (P := ValidCase1Set D hacyc hv)
              (fun S hPS _ ↦ validCase1Set_reroute_pair hacyc hv hc1.1 hc1.2 hPS)
              st.1.toList st.1 st.2 rem (Finset.nodup_toList _) h1 h2 h4
              (fun S hS _ ↦ Finset.mem_toList.mpr hS)
          have hrem_eq : stepAmount p = rem := by
            dsimp only [stepAmount, rem]
            exact ite_eq_left_iff.mpr fun h ↦ (h hc1).elim
          rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, Finset.union_comm, Finset.singleton_union]
          refine ⟨r1, r2, r3.trans h3, r4, ?_, ?_, ?_, ?_⟩
          · intro i his
            by_cases hip1 : i = p.1
            · subst hip1
              have hle := r9 ((nbhdOrder D hacyc hv p.1).1, v) (.inl rfl)
              have h5i := h5 p.1 his
              have hsum_ins : (∑ j : Fin k with s ≤ j.1 ∧ (p.1, j) ∈ insert p L.toFinset,
                    matchingMult D w hacyc hv p.1 j) =
                  rem + ∑ j : Fin k with s ≤ j.1 ∧ (p.1, j) ∈ L.toFinset,
                    matchingMult D w hacyc hv p.1 j := by
                have hfeq : (Finset.univ.filter fun j : Fin k ↦
                      s ≤ j.1 ∧ (p.1, j) ∈ insert p L.toFinset) =
                    insert p.2 (Finset.univ.filter fun j : Fin k ↦
                      s ≤ j.1 ∧ (p.1, j) ∈ L.toFinset) := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  refine ⟨?_, ?_⟩
                  · rintro ⟨hsj, hmem⟩
                    rcases hmem with heq | hjL
                    · exact .inl (congrArg Prod.snd heq)
                    · exact .inr ⟨hsj, hjL⟩
                  · rintro (rfl | ⟨hsj, hjL⟩)
                    · exact ⟨hc1.2, .inl rfl⟩
                    · exact ⟨hsj, .inr hjL⟩
                have hp2_not : p.2 ∉ (Finset.univ.filter fun j : Fin k ↦
                    s ≤ j.1 ∧ (p.1, j) ∈ L.toFinset) := by
                  simp [hp_not_L]
                rw [hfeq, Finset.sum_insert hp2_not]
              dsimp only at hle ⊢
              omega
            · have hnotR : ((nbhdOrder D hacyc hv i).1, v) ∉ R_new := by
                rintro (heq | heq)
                · exact hip1 ((nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj heq).1))
                · exact (nbhdOrder D hacyc hv i).2 (Prod.mk.inj heq).1
              have hne_old : ((nbhdOrder D hacyc hv i).1, v) ≠ e_old := fun heq ↦
                (nbhdOrder D hacyc hv p.2).2 (Prod.mk.inj heq).2.symm
              rw [r10 _ hnotR hne_old]
              have hfeq : (Finset.univ.filter fun j : Fin k ↦
                    s ≤ j.1 ∧ (i, j) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun j : Fin k ↦ s ≤ j.1 ∧ (i, j) ∈ L.toFinset := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                exact ⟨fun ⟨hsj, hm⟩ ↦ ⟨hsj, hm.resolve_left fun h ↦ hip1 (congrArg Prod.fst h)⟩,
                  fun ⟨hsj, hm⟩ ↦ ⟨hsj, .inr hm⟩⟩
              rw [hfeq]
              exact h5 i his
          · intro j hsj
            by_cases hjp2 : j = p.2
            · subst hjp2
              have hle := r9 (v, (nbhdOrder D hacyc hv p.2).1)
                (Set.mem_insert_of_mem _ (Set.mem_singleton _))
              have h6j := h6 p.2 hsj
              have hsum1 : (∑ i : Fin k with i.1 < s ∧ (i, p.2) ∈ insert p L.toFinset,
                    matchingMult D w hacyc hv i p.2) =
                  rem + ∑ i : Fin k with i.1 < s ∧ (i, p.2) ∈ L.toFinset,
                    matchingMult D w hacyc hv i p.2 := by
                have hfeq : (Finset.univ.filter fun i : Fin k ↦
                      i.1 < s ∧ (i, p.2) ∈ insert p L.toFinset) =
                    insert p.1 (Finset.univ.filter fun i : Fin k ↦
                      i.1 < s ∧ (i, p.2) ∈ L.toFinset) := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  refine ⟨?_, ?_⟩
                  · rintro ⟨his, hmem⟩
                    rcases hmem with heq | hiL
                    · exact .inl (congrArg Prod.fst heq)
                    · exact .inr ⟨his, hiL⟩
                  · rintro (rfl | ⟨his, hiL⟩)
                    · exact ⟨hc1.1, .inl rfl⟩
                    · exact ⟨his, .inr hiL⟩
                have hp1_not : p.1 ∉ (Finset.univ.filter fun i : Fin k ↦
                    i.1 < s ∧ (i, p.2) ∈ L.toFinset) := by
                  simp [hp_not_L]
                rw [hfeq, Finset.sum_insert hp1_not]
              have hsum2 : (Finset.univ.filter fun i : Fin k ↦
                    i.1 = s ∧ s < p.2.1 ∧ (i, p.2) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun i : Fin k ↦
                    i.1 = s ∧ s < p.2.1 ∧ (i, p.2) ∈ L.toFinset := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                refine ⟨fun ⟨his, hsp, hmem⟩ ↦ ⟨his, hsp, hmem.resolve_left fun h ↦ by
                  have : i.1 = p.1.1 := congrArg Fin.val (Prod.mk.inj h).1; omega⟩,
                  fun ⟨his, hsp, hmem⟩ ↦ ⟨his, hsp, .inr hmem⟩⟩
              rw [hsum1, hsum2]
              dsimp only at hle ⊢
              omega
            · have hnotR : (v, (nbhdOrder D hacyc hv j).1) ∉ R_new := by
                rintro (heq | heq)
                · exact (nbhdOrder D hacyc hv j).2 (Prod.mk.inj heq).2
                · exact hjp2 ((nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj heq).2))
              have hne_old : (v, (nbhdOrder D hacyc hv j).1) ≠ e_old := fun heq ↦
                (nbhdOrder D hacyc hv p.1).2 (Prod.mk.inj heq).1.symm
              rw [r10 _ hnotR hne_old]
              have hf1 : (Finset.univ.filter fun i : Fin k ↦
                    i.1 < s ∧ (i, j) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun i : Fin k ↦ i.1 < s ∧ (i, j) ∈ L.toFinset := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                exact ⟨fun ⟨his, hm⟩ ↦ ⟨his, hm.resolve_left fun h ↦ hjp2 (congrArg Prod.snd h)⟩,
                  fun ⟨his, hm⟩ ↦ ⟨his, .inr hm⟩⟩
              have hf2 : (Finset.univ.filter fun i : Fin k ↦
                    i.1 = s ∧ s < j.1 ∧ (i, j) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun i : Fin k ↦ i.1 = s ∧ s < j.1 ∧ (i, j) ∈ L.toFinset := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                exact ⟨fun ⟨his, hsj', hm⟩ ↦
                    ⟨his, hsj', hm.resolve_left fun h ↦ hjp2 (congrArg Prod.snd h)⟩,
                  fun ⟨his, hsj', hm⟩ ↦ ⟨his, hsj', .inr hm⟩⟩
              rw [hf1, hf2]
              exact h6 j hsj
          · intro e'
            rw [Finset.sum_insert hp_not_fin]
            have h7e := h7 e'
            by_cases heq : liftArc v e' = e_old
            · have h7e' : arcUsage st.1 st.2 e_old ≤
                  transferWeight D w hacyc hv e' -
                    ∑ x ∈ L.toFinset,
                      if e_old = ((nbhdOrder D hacyc hv x.1).1, (nbhdOrder D hacyc hv x.2).1) then
                        stepAmount x
                      else 0 := by
                rwa [heq] at h7e
              rw [heq]
              have hif : (if e_old =
                  ((nbhdOrder D hacyc hv p.1).1, (nbhdOrder D hacyc hv p.2).1) then
                  stepAmount p else 0) = rem := by
                simp [e_old, hrem_eq]
              rw [hif]
              rcases r8 with hrem_zero | hnone_old
              · rw [hrem_zero, Nat.sub_zero] at r7
                dsimp only at h7e' ⊢
                omega
              · have h0_new : arcUsage
                    (rerouteStep e_old R_new (st.1, st.2, rem) st.1.toList).1
                    (rerouteStep e_old R_new (st.1, st.2, rem) st.1.toList).2.1 e_old = 0 :=
                  Finset.sum_eq_zero fun S hS ↦ Set.indicator_of_notMem (hnone_old S hS) _
                dsimp only at h0_new ⊢
                omega
            · have hnotR : liftArc v e' ∉ R_new := by
                rintro (h | h)
                · exact e'.2.2 (Prod.mk.inj h).2
                · exact e'.1.2 (Prod.mk.inj h).1
              rw [r10 _ hnotR heq, ite_eq_right_iff.mpr fun h ↦ (heq h).elim, zero_add]
              exact h7e
          · rw [hfilt_card, hrem_eq]
            dsimp only at r11 ⊢
            split_ifs at r11 ⊢ <;> omega
        · by_cases hc2 : p.1.1 = s ∧ s < p.2.1
          · rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hc2).elim]
            set R_new : Set (V × V) := {(v, (nbhdOrder D hacyc hv p.2).1)}
            set rem := incWeight D w hacyc hv p.2 - transferredIncWeight D w hacyc hv p.2
            have hold_not_R : e_old ∉ R_new := fun heq ↦
              (nbhdOrder D hacyc hv p.1).2 (Prod.mk.inj (Set.mem_singleton_iff.mp heq)).1
            obtain ⟨r1, r2, r3, r4, _, r6, r7, r8, r9, r10, r11⟩ :=
              rerouteStep_spec hold_not_R
                (P := ValidCase1Set D hacyc hv)
                (fun S hPS _ ↦ validCase1Set_reroute_excess hacyc hv hc2.1 hc2.2 hPS)
                st.1.toList st.1 st.2 rem (Finset.nodup_toList _) h1 h2 h4
                (fun S hS _ ↦ Finset.mem_toList.mpr hS)
            have hrem_eq : stepAmount p = rem := by
              dsimp only [stepAmount, rem]
              rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim,
                ite_eq_left_iff.mpr fun h ↦ (h hc2).elim]
            rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              insert_empty_eq, Finset.union_comm, Finset.singleton_union]
            refine ⟨r1, r2, r3.trans h3, r4, ?_, ?_, ?_, ?_⟩
            · intro i his
              have hnotR : ((nbhdOrder D hacyc hv i).1, v) ∉ R_new := fun heq ↦
                (nbhdOrder D hacyc hv i).2 (Prod.mk.inj (Set.mem_singleton_iff.mp heq)).1
              have hne_old : ((nbhdOrder D hacyc hv i).1, v) ≠ e_old := fun heq ↦
                (nbhdOrder D hacyc hv p.2).2 (Prod.mk.inj heq).2.symm
              rw [r10 _ hnotR hne_old]
              have hfeq : (Finset.univ.filter fun j : Fin k ↦
                    s ≤ j.1 ∧ (i, j) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun j : Fin k ↦ s ≤ j.1 ∧ (i, j) ∈ L.toFinset := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                refine ⟨fun ⟨hsj, hmem⟩ ↦ ⟨hsj, hmem.resolve_left fun h ↦ by
                  have : i.1 = p.1.1 := congrArg Fin.val (Prod.mk.inj h).1; omega⟩,
                  fun ⟨hsj, hmem⟩ ↦ ⟨hsj, .inr hmem⟩⟩
              rw [hfeq]
              exact h5 i his
            · intro j hsj
              by_cases hjp2 : j = p.2
              · subst hjp2
                have hle := r9 (v, (nbhdOrder D hacyc hv p.2).1) (Set.mem_singleton _)
                have h6j := h6 p.2 hsj
                have hf1 : (Finset.univ.filter fun i : Fin k ↦
                      i.1 < s ∧ (i, p.2) ∈ insert p L.toFinset) =
                    Finset.univ.filter fun i : Fin k ↦ i.1 < s ∧ (i, p.2) ∈ L.toFinset := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  refine ⟨fun ⟨his, hmem⟩ ↦ ⟨his, hmem.resolve_left fun hi ↦ by
                    have : i.1 = p.1.1 := congrArg Fin.val (Prod.mk.inj hi).1; omega⟩,
                    fun ⟨his, hmem⟩ ↦ ⟨his, .inr hmem⟩⟩
                have hf2 : (Finset.univ.filter fun i : Fin k ↦
                      i.1 = s ∧ s < p.2.1 ∧ (i, p.2) ∈ insert p L.toFinset) =
                    insert p.1 (Finset.univ.filter fun i : Fin k ↦
                      i.1 = s ∧ s < p.2.1 ∧ (i, p.2) ∈ L.toFinset) := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  refine ⟨?_, ?_⟩
                  · rintro ⟨his, hsp, hmem⟩
                    rcases hmem with heq | hiL
                    · exact .inl (congrArg Prod.fst heq)
                    · exact .inr ⟨his, hsp, hiL⟩
                  · rintro (rfl | ⟨his, hsp, hiL⟩)
                    · exact ⟨hc2.1, hc2.2, .inl rfl⟩
                    · exact ⟨his, hsp, .inr hiL⟩
                have hp1_not : p.1 ∉ (Finset.univ.filter fun i : Fin k ↦
                    i.1 = s ∧ s < p.2.1 ∧ (i, p.2) ∈ L.toFinset) := by
                  simp [hp_not_L]
                rw [hf1, hf2, Finset.sum_insert hp1_not]
                dsimp only at hle ⊢
                omega
              · have hnotR : (v, (nbhdOrder D hacyc hv j).1) ∉ R_new := fun heq ↦
                  hjp2 ((nbhdOrder D hacyc hv).injective
                    (Subtype.ext (Prod.mk.inj (Set.mem_singleton_iff.mp heq)).2))
                have hne_old : (v, (nbhdOrder D hacyc hv j).1) ≠ e_old := fun heq ↦
                  (nbhdOrder D hacyc hv p.1).2 (Prod.mk.inj heq).1.symm
                rw [r10 _ hnotR hne_old]
                have hf1 : (Finset.univ.filter fun i : Fin k ↦
                      i.1 < s ∧ (i, j) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun i : Fin k ↦ i.1 < s ∧ (i, j) ∈ L.toFinset := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  exact ⟨fun ⟨his, hm⟩ ↦ ⟨his, hm.resolve_left fun h ↦ hjp2 (congrArg Prod.snd h)⟩,
                    fun ⟨his, hm⟩ ↦ ⟨his, .inr hm⟩⟩
                have hf2 : (Finset.univ.filter fun i : Fin k ↦
                      i.1 = s ∧ s < j.1 ∧ (i, j) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun i : Fin k ↦ i.1 = s ∧ s < j.1 ∧ (i, j) ∈ L.toFinset := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  exact ⟨fun ⟨his, hsj', hm⟩ ↦
                      ⟨his, hsj', hm.resolve_left fun h ↦ hjp2 (congrArg Prod.snd h)⟩,
                    fun ⟨his, hsj', hm⟩ ↦ ⟨his, hsj', .inr hm⟩⟩
                rw [hf1, hf2]
                exact h6 j hsj
            · intro e'
              rw [Finset.sum_insert hp_not_fin]
              have h7e := h7 e'
              by_cases heq : liftArc v e' = e_old
              · have h7e' : arcUsage st.1 st.2 e_old ≤
                    transferWeight D w hacyc hv e' -
                      ∑ x ∈ L.toFinset,
                        if e_old = ((nbhdOrder D hacyc hv x.1).1, (nbhdOrder D hacyc hv x.2).1) then
                          stepAmount x
                        else 0 := by
                  rwa [heq] at h7e
                rw [heq]
                have hif : (if e_old =
                    ((nbhdOrder D hacyc hv p.1).1, (nbhdOrder D hacyc hv p.2).1) then
                    stepAmount p else 0) = rem := by
                  simp [e_old, hrem_eq]
                rw [hif]
                rcases r8 with hrem_zero | hnone_old
                · rw [hrem_zero, Nat.sub_zero] at r7
                  dsimp only at h7e' ⊢
                  omega
                · have h0_new : arcUsage
                      (rerouteStep e_old R_new (st.1, st.2, rem) st.1.toList).1
                      (rerouteStep e_old R_new (st.1, st.2, rem) st.1.toList).2.1 e_old = 0 :=
                    Finset.sum_eq_zero fun S hS ↦ Set.indicator_of_notMem (hnone_old S hS) _
                  dsimp only at h0_new ⊢
                  omega
              · have hnotR : liftArc v e' ∉ R_new := fun h ↦
                  e'.1.2 (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1
                rw [r10 _ hnotR heq, ite_eq_right_iff.mpr fun h ↦ (heq h).elim, zero_add]
                exact h7e
            · rw [hfilt_card, hrem_eq]
              dsimp only at r11 ⊢
              split_ifs at r11 ⊢ <;> omega
          · simp only [hc1, hc2, ↓reduceIte]
            have hrem0 : stepAmount p = 0 := by
              dsimp only [stepAmount]
              rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim]
            rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              insert_empty_eq, Finset.union_comm, Finset.singleton_union]
            refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
            · intro i his
              have hfeq : (Finset.univ.filter fun j : Fin k ↦
                    s ≤ j.1 ∧ (i, j) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun j : Fin k ↦ s ≤ j.1 ∧ (i, j) ∈ L.toFinset := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                refine ⟨fun ⟨hsj, hmem⟩ ↦ ⟨hsj, hmem.resolve_left fun h ↦ by
                  have h1' : i.1 = p.1.1 := congrArg Fin.val (Prod.mk.inj h).1
                  have h2' : j.1 = p.2.1 := congrArg Fin.val (Prod.mk.inj h).2
                  exact hc1 ⟨h1' ▸ his, h2' ▸ hsj⟩⟩,
                  fun ⟨hsj, hmem⟩ ↦ ⟨hsj, .inr hmem⟩⟩
              rw [hfeq]
              exact h5 i his
            · intro j hsj
              have hf1 : (Finset.univ.filter fun i : Fin k ↦
                    i.1 < s ∧ (i, j) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun i : Fin k ↦ i.1 < s ∧ (i, j) ∈ L.toFinset := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                refine ⟨fun ⟨his, hmem⟩ ↦ ⟨his, hmem.resolve_left fun h ↦ by
                  have h1' : i.1 = p.1.1 := congrArg Fin.val (Prod.mk.inj h).1
                  have h2' : j.1 = p.2.1 := congrArg Fin.val (Prod.mk.inj h).2
                  exact hc1 ⟨h1' ▸ his, h2' ▸ hsj⟩⟩,
                  fun ⟨his, hmem⟩ ↦ ⟨his, .inr hmem⟩⟩
              have hf2 : (Finset.univ.filter fun i : Fin k ↦
                    i.1 = s ∧ s < j.1 ∧ (i, j) ∈ insert p L.toFinset) =
                  Finset.univ.filter fun i : Fin k ↦ i.1 = s ∧ s < j.1 ∧ (i, j) ∈ L.toFinset := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                refine ⟨fun ⟨his, hsp, hmem⟩ ↦ ⟨his, hsp, hmem.resolve_left fun h ↦ by
                  have h1' : i.1 = p.1.1 := congrArg Fin.val (Prod.mk.inj h).1
                  have h2' : j.1 = p.2.1 := congrArg Fin.val (Prod.mk.inj h).2
                  exact hc2 ⟨h1' ▸ his, h2' ▸ hsp⟩⟩,
                  fun ⟨his, hsp, hmem⟩ ↦ ⟨his, hsp, .inr hmem⟩⟩
              rw [hf1, hf2]
              exact h6 j hsj
            · intro e'
              rw [Finset.sum_insert hp_not_fin, hrem0]
              simp only [ite_self, zero_add]
              exact h7 e'
            · rw [hfilt_card, hrem0]
              simp only [lt_self_iff_false, ↓reduceIte, zero_add]
              exact h8
    set pairs : List (Fin k × Fin k) :=
      ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).toList
    have hpairs_toFinset : pairs.toFinset = (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ := by
      ext p
      simp [pairs]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hfoldP pairs (Finset.nodup_toList _)
    rw [hpairs_toFinset] at f5 f6 f7 f8
    set afterPairs := pairs.foldl stepPFn init1
    have hcount_le : #{p ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ | 0 < stepAmount p} ≤
        k - 1 := by
      have hsub : ((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter
            (fun p ↦ 0 < stepAmount p) =
          (((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦
            p.1.1 < splitIndex D hacyc hv ∧ splitIndex D hacyc hv ≤ p.2.1 ∧
              0 < matchingMult D w hacyc hv p.1 p.2) ∪
          (((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦
            p.1.1 = splitIndex D hacyc hv ∧ splitIndex D hacyc hv < p.2.1 ∧
              0 < incWeight D w hacyc hv p.2 - transferredIncWeight D w hacyc hv p.2) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_union, stepAmount]
        split_ifs with h1 h2
        · exact ⟨fun hp ↦ .inl ⟨h1.1, h1.2, hp⟩, fun h ↦ by
            rcases h with ⟨_, _, hp⟩ | ⟨h2a, _, _⟩
            · exact hp
            · omega⟩
        · exact ⟨fun hp ↦ .inr ⟨h2.1, h2.2, hp⟩, fun h ↦ by
            rcases h with ⟨h1a, _, _⟩ | ⟨_, _, hp⟩
            · omega
            · exact hp⟩
        · exact ⟨by simp, fun h ↦ by
            rcases h with ⟨h1a, h1b, _⟩ | ⟨h2a, h2b, _⟩
            · exact False.elim (h1 ⟨h1a, h1b⟩)
            · exact False.elim (h2 ⟨h2a, h2b⟩)⟩
      rw [hsub]
      refine (Finset.card_union_le _ _).trans ?_
      have hle1 : (((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦
            p.1.1 < splitIndex D hacyc hv ∧ splitIndex D hacyc hv ≤ p.2.1 ∧
              0 < matchingMult D w hacyc hv p.1 p.2).card ≤
          (Finset.univ.filter fun p : Fin k × Fin k ↦
            0 < matchingMult D w hacyc hv p.1 p.2).card := by
        refine Finset.card_le_card fun p hp ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2.2
      have hle2 : (((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦
            p.1.1 = splitIndex D hacyc hv ∧ splitIndex D hacyc hv < p.2.1 ∧
              0 < incWeight D w hacyc hv p.2 - transferredIncWeight D w hacyc hv p.2).card ≤
          (Finset.univ.filter fun j : Fin k ↦
            splitIndex D hacyc hv < j.1 ∧
              0 < incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j).card := by
        refine Finset.card_le_card_of_injOn Prod.snd
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hp ⊢
          exact hp.2
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hp₁ hp₂
          exact Prod.ext (Fin.ext (hp₁.1.trans hp₂.1.symm)) heq
      have hbound := transfer_pair_count_le D w hacyc hv
      dsimp only [k] at hbound ⊢
      have hcard_eq1 : (Finset.univ.filter fun p : Fin (nbhdCard D v) × Fin (nbhdCard D v) ↦
            0 < matchingMult D w hacyc hv p.1 p.2).card =
          (Finset.univ.filter fun p : Fin (nbhdCard D v) × Fin (nbhdCard D v) ↦
            0 < matchingMult D w hacyc hv p.1 p.2).card := by
        congr 1
      have hcard_eq2 : (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦
            splitIndex D hacyc hv < j.1 ∧
              0 < incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j).card =
          (Finset.univ.filter fun j : Fin (nbhdCard D v) ↦
            splitIndex D hacyc hv < j.1 ∧
              0 < incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j).card := by
        congr 1
      refine (Nat.add_le_add hle1 hle2).trans ?_
      convert hbound using 2
    refine ⟨⟨fun S hS ↦ (f4 S hS).isDijoin hdic hdic_c, f3, fun e he ↦ ?_⟩, ?_⟩
    · by_cases hev : e.1 = v ∨ e.2 = v
      · rcases hev with he1 | he2
        · have he2_ne : e.2 ≠ v := fun h ↦ by
            have hadj : D.Adj e.1 e.2 := he
            rw [he1, h] at hadj
            exact hacyc v (.single hadj)
          have hnb : D.toSimpleGraphInclusive.Adj v e.2 := by
            simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
            exact ⟨he2_ne.symm, .inl (he1 ▸ he)⟩
          obtain ⟨j, hj⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
          have hsj : s ≤ j.1 := by
            rw [splitIndex_le_iff]
            exact hj ▸ (he1 ▸ he)
          have h6j := f6 j hsj
          have hsum1 : (∑ i : Fin k with i.1 < s ∧
                (i, j) ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ,
                matchingMult D w hacyc hv i j) =
              transferredIncWeight D w hacyc hv j := by
            have hfeq : (Finset.univ.filter fun i : Fin k ↦
                  i.1 < s ∧ (i, j) ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ) =
                Finset.univ.filter fun i : Fin k ↦ i.1 < s := by
              ext i; simp
            rw [hfeq]
            exact sum_matchingMult_left hsum hsj
          have hsum2 : (∑ i : Fin k with i.1 = s ∧ s < j.1 ∧
                (i, j) ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ,
                (incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)) =
              if s < j.1 then
                incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j
              else 0 := by
            by_cases hsp : s < j.1
            · rw [ite_eq_left_iff.mpr fun h ↦ (h hsp).elim]
              have hs_lt : s < k := lt_trans hsp j.2
              let is : Fin k := ⟨s, hs_lt⟩
              rw [Finset.sum_eq_single is]
              · intro i hi hne
                exact False.elim (hne (Fin.ext (Finset.mem_filter.mp hi).2.1))
              · intro hnot
                exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hsp,
                  Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩))
            · rw [ite_eq_right_iff.mpr fun h ↦ (hsp h).elim]
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have := (Finset.mem_filter.mp hi).2.2.1
              omega
          have hinc_w : incWeight D w hacyc hv j = w e := by
            rw [incWeight_def,
              ite_eq_right_iff.mpr fun (h : j.1 < splitIndex D hacyc hv) ↦ by omega, hj, ← he1]
          have htr_le := transferredIncWeight_le D w hacyc hv j
          have he_eq : (v, (nbhdOrder D hacyc hv j).1) = e := Prod.ext he1.symm hj
          rw [he_eq] at h6j
          change arcUsage afterPairs.1 afterPairs.2 e ≤ w e
          split_ifs at hsum2 <;> omega
        · have he1_ne : e.1 ≠ v := fun h ↦ by
            have hadj : D.Adj e.1 e.2 := he
            rw [h, he2] at hadj
            exact hacyc v (.single hadj)
          have hnb : D.toSimpleGraphInclusive.Adj v e.1 := by
            simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
            exact ⟨he1_ne.symm, .inr (he2 ▸ he)⟩
          obtain ⟨i, hi⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
          have his : i.1 < s := by
            rw [lt_splitIndex_iff]
            exact hi ▸ (he2 ▸ he)
          have h5i := f5 i his
          have hsum_i : (∑ j : Fin k with s ≤ j.1 ∧
                (i, j) ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ,
                matchingMult D w hacyc hv i j) =
              transferredIncWeight D w hacyc hv i := by
            have hfeq : (Finset.univ.filter fun j : Fin k ↦
                  s ≤ j.1 ∧ (i, j) ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ) =
                Finset.univ.filter fun j : Fin k ↦ s ≤ j.1 := by
              ext j; simp
            rw [hfeq]
            exact sum_matchingMult_right hsum his
          have htr_eq : transferredIncWeight D w hacyc hv i = w e := by
            rw [transferredIncWeight_of_lt his, incWeight_def,
              ite_eq_left_iff.mpr fun h ↦ (h his).elim, hi, ← he2]
          have he_eq : ((nbhdOrder D hacyc hv i).1, v) = e := Prod.ext hi he2.symm
          rw [he_eq] at h5i
          change arcUsage afterPairs.1 afterPairs.2 e ≤ w e
          omega
      · push Not at hev
        let e' : DeletedVertex V v × DeletedVertex V v := (⟨e.1, hev.1⟩, ⟨e.2, hev.2⟩)
        have h7e := f7 e'
        have htw_sub : transferWeight D w hacyc hv e' -
            (∑ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ Finset.univ,
              if liftArc v e' = ((nbhdOrder D hacyc hv p.1).1, (nbhdOrder D hacyc hv p.2).1) then
                stepAmount p
              else 0) = w e := by
          rw [transferWeight_def, Finset.sum_product]
          have heq_sum : (∑ x : Fin k, ∑ y : Fin k,
              if e' = (nbhdOrder D hacyc hv x, nbhdOrder D hacyc hv y) then
                if x.1 < splitIndex D hacyc hv ∧ splitIndex D hacyc hv ≤ y.1 then
                  matchingMult D w hacyc hv x y
                else if x.1 = splitIndex D hacyc hv ∧ splitIndex D hacyc hv < y.1 then
                  incWeight D w hacyc hv y - transferredIncWeight D w hacyc hv y
                else 0
              else 0) =
              ∑ x : Fin k, ∑ y : Fin k,
                if liftArc v e' = ((nbhdOrder D hacyc hv x).1, (nbhdOrder D hacyc hv y).1) then
                  stepAmount (x, y)
                else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            have hiff : e' = (nbhdOrder D hacyc hv x, nbhdOrder D hacyc hv y) ↔
                liftArc v e' = ((nbhdOrder D hacyc hv x).1, (nbhdOrder D hacyc hv y).1) :=
              ⟨fun h ↦ congrArg (liftArc v) h, fun h ↦ liftArc_injective v h⟩
            by_cases heq' : e' = (nbhdOrder D hacyc hv x, nbhdOrder D hacyc hv y)
            · rw [ite_eq_left_iff.mpr fun h ↦ (h heq').elim,
                ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp heq')).elim]
            · rw [ite_eq_right_iff.mpr fun h ↦ (heq' h).elim,
                ite_eq_right_iff.mpr fun h ↦ (heq' (hiff.mpr h)).elim]
          rw [heq_sum]
          exact Nat.add_sub_cancel _ _
        have he_eq : liftArc v e' = e := rfl
        rw [htw_sub, he_eq] at h7e
        exact h7e
    · dsimp only [afterPairs, init1, k] at f8 hcount_le h0_card ⊢
      omega

/-- **Algorithm 2 & Lemma 6 (step bound) (`arXiv:2501.10918`, `alg:support`, `lemma:support`)**:
unified correctness and support-cardinality bound for `mappingBack`. -/
theorem mappingBack_spec {D : Digraph V} {w : V × V → ℕ} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv)
    {τ : ℕ} (hτ : (τ : ℕ∞) ≤ D.minDicutWeight w)
    {𝒥' : Finset (Set (DeletedVertex V v × DeletedVertex V v))}
    {lam' : Set (DeletedVertex V v × DeletedVertex V v) → ℕ}
    (hpack' : (deleteVertex D v).IsCompactDijoinPacking
      (transferWeight D w hacyc hv) τ 𝒥' lam') :
    let res := mappingBack D w hacyc hv 𝒥' lam'
    D.IsCompactDijoinPacking w τ res.1 res.2 ∧
    res.1.card ≤ 𝒥'.card + (nbhdCard D v - 1) := by
  by_cases hdic : D.IsDicutOf {v}
  · exact mappingBack_case2_spec hdic hτ hpack'
  · exact mappingBack_case1_spec hdic hsum hτ hpack'

/-- **Theorem 5 (compact form, `arXiv:2501.10918`, `thm:map_back`)**: if there exists a compact
dijoin packing of total multiplicity `τ` in `D' = deleteVertex D v` under `transferWeight`, then
there exists a compact dijoin packing of total multiplicity `τ` in `D` under `w`. -/
theorem exists_isCompactDijoinPacking_of_transferWeight {D : Digraph V} {w : V × V → ℕ}
    {hacyc : D.IsAcyclic} {v : V} {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv)
    {τ : ℕ} (hτ : (τ : ℕ∞) ≤ D.minDicutWeight w)
    (hex' : ∃ (𝒥' : Finset (Set (DeletedVertex V v × DeletedVertex V v)))
      (lam' : Set (DeletedVertex V v × DeletedVertex V v) → ℕ),
      (deleteVertex D v).IsCompactDijoinPacking
        (transferWeight D w hacyc hv) τ 𝒥' lam') :
    ∃ (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ),
      D.IsCompactDijoinPacking w τ 𝒥 lam := by
  obtain ⟨𝒥', lam', hpack'⟩ := hex'
  exact ⟨_, _, (mappingBack_spec hsum hτ hpack').1⟩

/-- **Theorem 5 (`arXiv:2501.10918`, `thm:map_back`)**: if there exists a packing of `τ` dijoins
in `D' = deleteVertex D v` under `transferWeight`, then there exists a packing of `τ` dijoins in
`D` under `w`. -/
theorem exists_isDijoinPacking_of_transferWeight {D : Digraph V} {w : V × V → ℕ}
    {hacyc : D.IsAcyclic} {v : V} {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv)
    {τ : ℕ} (hτ : (τ : ℕ∞) ≤ D.minDicutWeight w)
    (hex' : ∃ J' : Fin τ → Set (DeletedVertex V v × DeletedVertex V v),
      (deleteVertex D v).IsDijoinPacking (transferWeight D w hacyc hv) τ J') :
    ∃ J : Fin τ → Set (V × V), D.IsDijoinPacking w τ J := by
  obtain ⟨J', hJ'⟩ := hex'
  obtain ⟨𝒥', lam', hpack', -⟩ := hJ'.exists_isCompactDijoinPacking
  obtain ⟨𝒥, lam, hpack⟩ :=
    exists_isCompactDijoinPacking_of_transferWeight hsum hτ ⟨𝒥', lam', hpack'⟩
  exact hpack.exists_isDijoinPacking

end MappingBackProofs

end Papers.arxiv_2501_10918
