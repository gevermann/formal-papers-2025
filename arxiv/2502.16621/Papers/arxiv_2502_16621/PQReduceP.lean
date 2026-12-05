module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.PQReduceDefs

import Mathlib.Tactic.Linarith

/-!
# Correctness of Single-Pass Booth–Lueker Consecutivity Reduction (`pqReduce`)

This module proves the exact soundness, completeness, canonicality preservation, and leaf
preservation of `pqReduce` (`PQReduceDefs.lean`):

* `pqReduce_represents_iff`: for every canonical PQ-tree `T` and predicate `p : α → Bool`,
  `(pqReduce p T).Represents l ↔ T.Represents l ∧ ConsecIn p l`.
* `pqReduce_isCanonical`: `pqReduce p T` is canonical whenever `T` is canonical.
* `pqReduce_leavesList_perm`: whenever `pqReduce p T ≠ .null`, its leaf list is a permutation of
  `T.leavesList`.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Local Combinatorial Helpers -/

/-- Extract a matching right element from `List.Forall₂`. -/
theorem exists_of_forall₂_mem_left {α β : Type*} {R : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs) {a : α} (ha : a ∈ as) :
    ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons h1 _ ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, hab⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- Rearrange five appended lists `(a ++ b ++ c ++ d ++ e) ~ ((a ++ e) ++ (b ++ d) ++ c)`. -/
theorem perm_five_rearrange {α : Type*} (a b c d e : List α) :
    (a ++ b ++ c ++ d ++ e).Perm ((a ++ e) ++ (b ++ d) ++ c) := by
  have h1 : (a ++ b ++ c ++ d ++ e).Perm (a ++ (b ++ (c ++ (d ++ e)))) := by
    simp only [List.append_assoc]; exact List.Perm.refl _
  have h2 : (c ++ (d ++ e)).Perm (e ++ (d ++ c)) := by
    have ha : (c ++ (d ++ e)).Perm ((d ++ e) ++ c) := List.perm_append_comm
    have hb : ((d ++ e) ++ c).Perm ((e ++ d) ++ c) := List.perm_append_comm.append_right c
    simpa only [List.append_assoc] using ha.trans hb
  have h3 : (b ++ (e ++ (d ++ c))).Perm (e ++ (b ++ (d ++ c))) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := b) (l₂ := e)).append_right _
  have h4 : (a ++ (e ++ (b ++ (d ++ c)))).Perm ((a ++ e) ++ (b ++ d) ++ c) := by
    simp only [List.append_assoc]; exact List.Perm.refl _
  exact h1.trans (((List.Perm.refl a).append ((List.Perm.refl b).append h2)).trans
    (((List.Perm.refl a).append h3).trans h4))

/-- Extract a matching left element from `List.Forall₂`. -/
theorem exists_of_forall₂_mem_right {α β : Type*} {R : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs) {b : β} (hb : b ∈ bs) :
    ∃ a ∈ as, R a b := by
  induction h with
  | nil => cases hb
  | cons h1 _ ih =>
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨a, ha, hab⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

/-- Every list in `ls` represented by canonical subtrees `cs` is nonempty. -/
theorem ne_nil_of_forall₂_rep {α : Type*} {cs : List (PQTree α)} {ls : List (List α)}
    (hcan : ∀ c ∈ cs, c.IsCanonicalSubtree) (hfr : List.Forall₂ PQTree.Represents cs ls) :
    ∀ b ∈ ls, b ≠ [] := by
  intro b hb
  obtain ⟨c, hc, hcb⟩ := exists_of_forall₂_mem_right hfr hb
  exact hcb.ne_nil (hcan c hc).isNonNullSubtree

/-- Reverse both sides of `List.Forall₂ PQTree.Represents`. -/
theorem forall₂_reverse_rep {α : Type*} {cs : List (PQTree α)} {ls : List (List α)}
    (h : List.Forall₂ PQTree.Represents cs ls) :
    List.Forall₂ PQTree.Represents cs.reverse (ls.reverse.map List.reverse) := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact forall₂_append_of ih (.cons h1.reverse .nil)

/-- Reverse `Forall₂` on arbitrary relation `R`. -/
theorem forall₂_reverse_iff {α β : Type*} {R : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs) :
    List.Forall₂ R as.reverse bs.reverse := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
    simp only [List.reverse_cons]
    exact forall₂_append_of ih (.cons h1 .nil)

/-- Any element of `rs` with `ReduceRes.isDone r = true` is `.done t` for some `t`. -/
theorem exists_done_of_any_isDone {α : Type*} {rs : List (ReduceRes α)}
    (h : rs.any ReduceRes.isDone = true) : ∃ r ∈ rs, ∃ t, r = .done t := by
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hd⟩ := h
  exact ⟨r, hr, (ReduceRes.isDone_eq_true_iff r).mp hd⟩

/-! ### P-Node Correctness Step -/

/-- Exact specification of the P-node step `pqReduceAuxPNode`. -/
theorem pqReduceAuxPNode_spec {α : Type*} (p : α → Bool) (totalS : ℕ)
    {cs : List (PQTree α)} {rs : List (ReduceRes α)}
    (hcs_len : 2 ≤ cs.length) (hcs_can : ∀ c ∈ cs, c.IsCanonicalSubtree)
    (hspec : List.Forall₂ (ReduceSpec p totalS) cs rs)
    (hle : ((PQTree.pNode cs).leavesList.filter p).length ≤ totalS) :
    ReduceSpec p totalS (.pNode cs)
      (pqReduceAuxPNode cs ((PQTree.pNode cs).leavesList.filter p).length
        (PQTree.pNode cs).leavesList.length totalS rs) := by
  have hT_can : (PQTree.pNode cs).IsCanonicalSubtree :=
    (PQTree.isCanonicalSubtree_pNode cs).mpr ⟨hcs_len, hcs_can⟩
  have hcntAll_pos : 0 < (PQTree.pNode cs).leavesList.length :=
    PQTree.length_leavesList_pos_of_isNonNullSubtree _ hT_can.isNonNullSubtree
  have hcntS_le_all : ((PQTree.pNode cs).leavesList.filter p).length ≤
      (PQTree.pNode cs).leavesList.length := List.length_filter_le p _
  rw [pqReduceAuxPNode_eq]
  dsimp only
  split_ifs with h0 ha hlt hdone hnull
  · -- `cntS = 0`
    have hc0 : ((PQTree.pNode cs).leavesList.filter p).length = 0 := beq_iff_eq.mp h0
    exact ⟨hc0, rfl, hT_can, (filter_length_eq_zero_iff p _).mp hc0⟩
  · -- `cntS = cntAll`
    have h0' : ((PQTree.pNode cs).leavesList.filter p).length ≠ 0 :=
      fun heq ↦ h0 (beq_iff_eq.mpr heq)
    have ha' : ((PQTree.pNode cs).leavesList.filter p).length =
        (PQTree.pNode cs).leavesList.length := beq_iff_eq.mp ha
    exact ⟨ha', by omega, rfl, hT_can, (filter_length_eq_length_iff p _).mp ha'⟩
  · -- `0 < cntS < cntAll`, `cntS < totalS`: partial P-node
    have hpos : 0 < ((PQTree.pNode cs).leavesList.filter p).length := by
      have h0' : ((PQTree.pNode cs).leavesList.filter p).length ≠ 0 :=
        fun heq ↦ h0 (beq_iff_eq.mpr heq)
      omega
    have hlt_all : ((PQTree.pNode cs).leavesList.filter p).length <
        (PQTree.pNode cs).leavesList.length := by
      have ha' : ((PQTree.pNode cs).leavesList.filter p).length ≠
          (PQTree.pNode cs).leavesList.length := fun heq ↦ ha (beq_iff_eq.mpr heq)
      omega
    cases hsp : splitReduceRes rs with
    | none =>
      refine Or.inl ⟨hlt, fun l hrep hend ↦ ?_⟩
      obtain ⟨r, hr_mem, hbad⟩ := (splitReduceRes_eq_none_iff rs).mp hsp
      obtain ⟨c, hc_mem, hcr⟩ := exists_of_forall₂_mem_right hspec hr_mem
      have hclt : (c.leavesList.filter p).length < totalS := by
        have hsub : (c.leavesList.filter p).length ≤
            ((PQTree.pNode cs).leavesList.filter p).length := by
          rw [PQTree.leavesList_pNode, List.filter_flatMap, List.length_flatMap]
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc_mem, rfl⟩)
        omega
      rcases hbad with ⟨t, rfl⟩ | rfl
      · rcases hcr with ⟨heq, _⟩; omega
      · rcases hcr with ⟨_, hno⟩ | ⟨heq, _⟩
        · cases hrep with
          | @pNode _ cs' ls hp hfr =>
            have hc' : c ∈ cs' := hp.symm.subset hc_mem
            obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hc'
            obtain ⟨ls₁, ls_r, rfl, _, hr2⟩ := forall₂_append_left_inv hfr
            cases hr2 with
            | @cons _ lc _ ls₂ hcl _ =>
              simp only [List.flatten_append, List.flatten_cons] at hend
              exact hno lc hcl (endsWithS_append_inv (endsWithS_append_inv hend).2.1).1
        · omega
    | some v =>
      rcases v with ⟨es, fs, ps⟩
      obtain ⟨csP, hperm, hE, hF, hP⟩ := splitReduceRes_spec p totalS hspec hsp
      have hleaves_perm : ((es ++ fs ++ csP).flatMap PQTree.leavesList).Perm
          (PQTree.pNode cs).leavesList := by
        rw [PQTree.leavesList_pNode]
        simpa only [List.flatMap_def] using (hperm.map PQTree.leavesList).flatten
      cases ps with
      | nil =>
        cases hP
        have hes_ne : es ≠ [] := by
          intro hnil; subst hnil
          have hall : AllIn p (PQTree.pNode cs).leavesList := by
            refine AllIn.perm hleaves_perm.symm (allIn_iff.mpr fun x hx ↦ ?_)
            simp only [List.nil_append, List.append_nil, List.mem_flatMap] at hx
            obtain ⟨c, hc, hxc⟩ := hx
            exact allIn_iff.mp (hF c hc).2.2.2 x hxc
          have := (filter_length_eq_length_iff p _).mpr hall; omega
        have hfs_ne : fs ≠ [] := by
          intro hnil; subst hnil
          have hnone : NoneIn p (PQTree.pNode cs).leavesList := by
            refine NoneIn.perm hleaves_perm.symm (noneIn_iff.mpr fun x hx ↦ ?_)
            simp only [List.append_nil, List.mem_flatMap] at hx
            obtain ⟨c, hc, hxc⟩ := hx
            exact noneIn_iff.mp (hE c hc).2.2 x hxc
          have := (filter_length_eq_zero_iff p _).mpr hnone; omega
        refine ⟨hpos, hlt_all, hlt, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append]
          have h1 := optMkP_length_pos hes_ne
          have h2 := optMkP_length_pos hfs_ne; omega
        · intro t ht; rw [List.mem_append] at ht
          rcases ht with ht | ht
          · exact isCanonicalSubtree_of_mem_optMkP (fun c hc ↦ (hE c hc).2.1) t ht
          · exact isCanonicalSubtree_of_mem_optMkP (fun c hc ↦ (hF c hc).2.2.1) t ht
        · simp only [List.flatMap_append, flatMap_leavesList_optMkP]
          simpa only [List.flatMap_append, List.append_nil] using hleaves_perm
        · intro l
          constructor
          · rintro ⟨ls, hr, rfl⟩
            obtain ⟨lsE, lsF, rfl, hrE, hrF⟩ := forall₂_append_left_inv hr
            obtain ⟨es', lsE', hpE, hrE', hflE⟩ :=
              (exists_forall₂_optMkP_iff es lsE.flatten).mp ⟨lsE, hrE, rfl⟩
            obtain ⟨fs', lsF', hpF, hrF', hflF⟩ :=
              (exists_forall₂_optMkP_iff fs lsF.flatten).mp ⟨lsF, hrF, rfl⟩
            rw [List.flatten_append, hflE, hflF]
            refine ⟨?_, endsWithS_append_of_none_left
              (noneIn_flatten_of_forall₂_rep (fun c hc ↦ (hE c (hpE.subset hc)).2.2) hrE')
              (allIn_flatten_of_forall₂_rep
                (fun c hc ↦ (hF c (hpF.subset hc)).2.2.2) hrF').endsWithS⟩
            rw [← List.flatten_append]
            exact .pNode ((hpE.append hpF).trans (by simpa using hperm))
              (forall₂_append_of hrE' hrF')
          · rintro ⟨hrep, hend⟩
            cases hrep with
            | @pNode _ cs' ls hp hfr =>
              obtain ⟨lsE, lsM, lsF, hls_eq, hlE, hlM, hlF⟩ := endsWithS_flatten_decomp p
                (ne_nil_of_forall₂_rep (fun c hc ↦ hcs_can c (hp.subset hc)) hfr) hend
              rw [hls_eq] at hfr
              obtain ⟨csEM, csF', hcs1, hrEM, hrF⟩ := forall₂_append_right_inv hfr
              obtain ⟨csE', csM', hcs2, hrE, hrM⟩ := forall₂_append_right_inv hrEM
              have hpm := perm_partition_by_class ((hcs2 ▸ hcs1 ▸ hp).trans hperm.symm)
                (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩)
                (fun _ h ↦ absurd h List.not_mem_nil) hrE hrM hrF hlE
                (fun b hb ↦ by
                  rcases hlM with rfl | ⟨m, rfl, hm, _⟩
                  · cases hb
                  · simp only [List.mem_singleton] at hb; subst hb; exact hm) hlF
              have hcsM_nil : csM' = [] := hpm.2.1.symm.nil_eq.symm
              subst hcsM_nil; cases hrM
              obtain ⟨ksE, hksE, hflE⟩ :=
                (exists_forall₂_optMkP_iff es lsE.flatten).mpr ⟨csE', lsE, hpm.1, hrE, rfl⟩
              obtain ⟨ksF, hksF, hflF⟩ :=
                (exists_forall₂_optMkP_iff fs lsF.flatten).mpr ⟨csF', lsF, hpm.2.2, hrF, rfl⟩
              exact ⟨ksE ++ ksF, forall₂_append_of hksE hksF, by rw [hls_eq]; simp [hflE, hflF]⟩
      | cons pcs ps' =>
        cases ps' with
        | nil =>
          cases hP with
          | @cons cP _ _ _ hcP hnil =>
            cases hnil
            rcases hcP with ⟨hPpos, hPlt, _, hPlen, hPcan, hPperm, hPrep⟩
            refine ⟨hpos, hlt_all, hlt, by simp only [List.length_append]; omega, ?_, ?_, ?_⟩
            · intro t ht; simp only [List.mem_append] at ht
              rcases ht with (ht | ht) | ht
              · exact isCanonicalSubtree_of_mem_optMkP (fun c hc ↦ (hE c hc).2.1) t ht
              · exact hPcan t ht
              · exact isCanonicalSubtree_of_mem_optMkP (fun c hc ↦ (hF c hc).2.2.1) t ht
            · simp only [List.flatMap_append, flatMap_leavesList_optMkP]
              have hmid : (pcs.flatMap PQTree.leavesList ++ fs.flatMap PQTree.leavesList).Perm
                  (fs.flatMap PQTree.leavesList ++ cP.leavesList) :=
                (hPperm.append_right _).trans List.perm_append_comm
              have h1 : (es.flatMap PQTree.leavesList ++ pcs.flatMap PQTree.leavesList ++
                  fs.flatMap PQTree.leavesList).Perm
                  (es.flatMap PQTree.leavesList ++ fs.flatMap PQTree.leavesList ++
                    cP.leavesList) := by
                simpa only [List.append_assoc] using (List.Perm.refl _).append hmid
              exact h1.trans (by simpa [List.flatMap_append] using hleaves_perm)
            · intro l
              constructor
              · rintro ⟨ls, hr, rfl⟩
                obtain ⟨lsEP, lsF, rfl, hrEP, hrF⟩ := forall₂_append_left_inv hr
                obtain ⟨lsE, lsP, rfl, hrE, hrP⟩ := forall₂_append_left_inv hrEP
                obtain ⟨es', lsE', hpE, hrE', hflE⟩ :=
                  (exists_forall₂_optMkP_iff es lsE.flatten).mp ⟨lsE, hrE, rfl⟩
                obtain ⟨fs', lsF', hpF, hrF', hflF⟩ :=
                  (exists_forall₂_optMkP_iff fs lsF.flatten).mp ⟨lsF, hrF, rfl⟩
                obtain ⟨hcP_rep, hcP_end⟩ := (hPrep lsP.flatten).mp ⟨lsP, hrP, rfl⟩
                rw [List.flatten_append, List.flatten_append, hflE, hflF]
                refine ⟨?_, endsWithS_append_of_all_right (endsWithS_append_of_none_left
                  (noneIn_flatten_of_forall₂_rep (fun c hc ↦ (hE c (hpE.subset hc)).2.2) hrE')
                  hcP_end)
                  (allIn_flatten_of_forall₂_rep (fun c hc ↦ (hF c (hpF.subset hc)).2.2.2) hrF')⟩
                have hpm1 : (es' ++ [cP] ++ fs').Perm cs := by
                  have ha : (es' ++ ([cP] ++ fs')).Perm (es ++ (fs ++ [cP])) :=
                    hpE.append ((hpF.cons cP).trans (List.perm_append_singleton cP fs).symm)
                  exact (by simpa [List.append_assoc] using ha :
                    (es' ++ [cP] ++ fs').Perm (es ++ fs ++ [cP])).trans hperm
                simpa [List.flatten_append] using PQTree.Represents.pNode hpm1
                  (forall₂_append_of (forall₂_append_of hrE' (.cons hcP_rep .nil)) hrF')
              · rintro ⟨hrep, hend⟩
                cases hrep with
                | @pNode _ cs' ls hp hfr =>
                  obtain ⟨lsE, lsM, lsF, hls_eq, hlE, hlM, hlF⟩ := endsWithS_flatten_decomp p
                    (ne_nil_of_forall₂_rep (fun c hc ↦ hcs_can c (hp.subset hc)) hfr) hend
                  rw [hls_eq] at hfr
                  obtain ⟨csEM, csF', hcs1, hrEM, hrF⟩ := forall₂_append_right_inv hfr
                  obtain ⟨csE', csM', hcs2, hrE, hrM⟩ := forall₂_append_right_inv hrEM
                  have hpm := perm_partition_by_class ((hcs2 ▸ hcs1 ▸ hp).trans hperm.symm)
                    (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                    (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩)
                    (fun c hc ↦ by
                      simp only [List.mem_singleton] at hc; subst hc
                      exact mixedIn_of_counts hPpos hPlt) hrE hrM hrF hlE
                    (fun b hb ↦ by
                      rcases hlM with rfl | ⟨m, rfl, hm, _⟩
                      · cases hb
                      · simp only [List.mem_singleton] at hb; subst hb; exact hm) hlF
                  have hcsM_eq : csM' = [cP] := List.perm_singleton.mp hpm.2.1
                  subst hcsM_eq
                  cases hrM with
                  | @cons _ lP _ _ hcPlP hnilM =>
                    cases hnilM
                    have hlP_end : EndsWithS p lP := by
                      rcases hlM with hbad | ⟨m, hm, _, hendm⟩
                      · cases hbad
                      · cases hm; exact hendm
                    obtain ⟨ksP, hksP, hflP⟩ := (hPrep lP).mpr ⟨hcPlP, hlP_end⟩
                    obtain ⟨ksE, hksE, hflE⟩ :=
                      (exists_forall₂_optMkP_iff es lsE.flatten).mpr ⟨csE', lsE, hpm.1, hrE, rfl⟩
                    obtain ⟨ksF, hksF, hflF⟩ :=
                      (exists_forall₂_optMkP_iff fs lsF.flatten).mpr ⟨csF', lsF, hpm.2.2, hrF, rfl⟩
                    exact ⟨ksE ++ ksP ++ ksF,
                      forall₂_append_of (forall₂_append_of hksE hksP) hksF, by
                        rw [hls_eq]; simp [hflE, hflP, hflF]⟩
        | cons pcs₂ ps'' =>
          refine Or.inl ⟨hlt, fun l hrep hend ↦ ?_⟩
          cases hrep with
          | @pNode _ cs' ls hp hfr =>
            obtain ⟨lsE, lsM, lsF, hls_eq, hlE, hlM, hlF⟩ := endsWithS_flatten_decomp p
              (ne_nil_of_forall₂_rep (fun c hc ↦ hcs_can c (hp.subset hc)) hfr) hend
            rw [hls_eq] at hfr
            obtain ⟨csEM, csF', hcs1, hrEM, hrF⟩ := forall₂_append_right_inv hfr
            obtain ⟨csE', csM', hcs2, hrE, hrM⟩ := forall₂_append_right_inv hrEM
            have hP_mix : ∀ c ∈ csP, MixedIn p c.leavesList := fun c hc ↦ by
              obtain ⟨_, _, h1⟩ := exists_of_forall₂_mem_left hP hc
              exact mixedIn_of_counts h1.1 h1.2.1
            have hpm := perm_partition_by_class ((hcs2 ▸ hcs1 ▸ hp).trans hperm.symm)
              (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
              (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩) hP_mix hrE hrM hrF hlE
              (fun b hb ↦ by
                rcases hlM with rfl | ⟨m, rfl, hm, _⟩
                · cases hb
                · simp only [List.mem_singleton] at hb; subst hb; exact hm) hlF
            have hlen1 := hpm.2.1.length_eq
            have hlen2 := hP.length_eq
            have hlen3 := hrM.length_eq
            have hlen4 : lsM.length ≤ 1 := by rcases hlM with rfl | ⟨_, rfl, _, _⟩ <;> simp
            simp only [List.length_cons] at hlen2
            omega
  · -- `cntS = totalS`, `rs.any isDone`, `newCs.any isNull` (impossible)
    have heq_tot : ((PQTree.pNode cs).leavesList.filter p).length = totalS := by omega
    have hdb := done_branch_spec hcs_can hspec
      (by simpa [PQTree.leavesList_pNode] using heq_tot) (exists_done_of_any_isDone hdone)
    have hfalse := any_isNull_eq_false hdb.1
    rw [hfalse] at hnull; exact absurd hnull (by decide)
  · -- `cntS = totalS`, `rs.any isDone`, `¬ newCs.any isNull`: `.done (mkP newCs)`
    have hpos : 0 < ((PQTree.pNode cs).leavesList.filter p).length := by
      have h0' : ((PQTree.pNode cs).leavesList.filter p).length ≠ 0 :=
        fun heq ↦ h0 (beq_iff_eq.mpr heq)
      omega
    have hlt_all : ((PQTree.pNode cs).leavesList.filter p).length <
        (PQTree.pNode cs).leavesList.length := by
      have ha' : ((PQTree.pNode cs).leavesList.filter p).length ≠
          (PQTree.pNode cs).leavesList.length := fun heq ↦ ha (beq_iff_eq.mpr heq)
      omega
    have heq_tot : ((PQTree.pNode cs).leavesList.filter p).length = totalS := by omega
    obtain ⟨_, hlen_new, hcan_new, hperm_new, cs₁, c₀, t₀, cs₂, hcs_eq, hnew_eq, hnone1, hnone2,
      hrep0⟩ := done_branch_spec hcs_can hspec
      (by simpa [PQTree.leavesList_pNode] using heq_tot) (exists_done_of_any_isDone hdone)
    refine ⟨heq_tot, hpos, hlt_all,
      isCanonicalSubtree_mkP (by intro h; rw [h] at hlen_new; simp at hlen_new; omega) hcan_new,
      by rw [leavesList_mkP, PQTree.leavesList_pNode]; exact hperm_new, ?_⟩
    intro l
    rw [represents_mkP_iff]
    constructor
    · rintro ⟨ds', ls, hdp, hfr, rfl⟩
      have ht0_mem : t₀ ∈ ds' := hdp.symm.subset (by rw [hnew_eq]; simp)
      obtain ⟨d₁, d₂, rfl⟩ := List.append_of_mem ht0_mem
      obtain ⟨ls₁, ls_r, rfl, hr1, hr_r⟩ := forall₂_append_left_inv hfr
      cases hr_r with
      | @cons _ l₀ _ ls₂ htl0 hr2 =>
        obtain ⟨hcl0, hcon0⟩ := (hrep0 l₀).mp htl0
        have hd_perm_rest : (d₁ ++ d₂).Perm (cs₁ ++ cs₂) := by
          have ha : (d₁ ++ t₀ :: d₂).Perm (cs₁ ++ t₀ :: cs₂) := by
            simpa [hnew_eq, List.append_assoc] using hdp
          exact (List.perm_cons t₀).mp (List.perm_middle.symm.trans (ha.trans List.perm_middle))
        have hcp : (d₁ ++ c₀ :: d₂).Perm cs := by
          rw [hcs_eq]
          have h1 : (d₁ ++ c₀ :: d₂).Perm (c₀ :: (d₁ ++ d₂)) := List.perm_middle
          have h2 : (c₀ :: (cs₁ ++ cs₂)).Perm (cs₁ ++ c₀ :: cs₂) := List.perm_middle.symm
          simpa [List.append_assoc] using (h1.trans (hd_perm_rest.cons c₀)).trans h2
        have hnone_rest : ∀ c ∈ d₁ ++ d₂, NoneIn p c.leavesList := by
          intro c hc; have hm := hd_perm_rest.subset hc
          rw [List.mem_append] at hm; exact hm.elim (hnone1 c) (hnone2 c)
        refine ⟨.pNode hcp (forall₂_append_of hr1 (.cons hcl0 hr2)), ?_⟩
        simp only [List.flatten_append, List.flatten_cons]; rw [← List.append_assoc]
        exact consecIn_sandwich
          (noneIn_flatten_of_forall₂_rep (fun c hc ↦ hnone_rest c (by simp [hc])) hr1) hcon0
          (noneIn_flatten_of_forall₂_rep (fun c hc ↦ hnone_rest c (by simp [hc])) hr2)
    · rintro ⟨hrep, hcon⟩
      cases hrep with
      | @pNode _ cs' ls hcp hfr =>
        have hc0_mem : c₀ ∈ cs' := hcp.symm.subset (by rw [hcs_eq]; simp)
        obtain ⟨d₁, d₂, rfl⟩ := List.append_of_mem hc0_mem
        obtain ⟨ls₁, ls_r, rfl, hr1, hr_r⟩ := forall₂_append_left_inv hfr
        cases hr_r with
        | @cons _ l₀ _ ls₂ hcl0 hr2 =>
          have hcon0 : ConsecIn p l₀ := by
            simp only [List.flatten_append, List.flatten_cons] at hcon
            exact consecIn_sublist_middle (by simpa [List.append_assoc] using hcon)
          have htl0 : t₀.Represents l₀ := (hrep0 l₀).mpr ⟨hcl0, hcon0⟩
          have hd_perm_rest : (d₁ ++ d₂).Perm (cs₁ ++ cs₂) := by
            have ha : (d₁ ++ c₀ :: d₂).Perm (cs₁ ++ c₀ :: cs₂) := by
              simpa [hcs_eq, List.append_assoc] using hcp
            exact (List.perm_cons c₀).mp (List.perm_middle.symm.trans (ha.trans List.perm_middle))
          have hdp : (d₁ ++ t₀ :: d₂).Perm (rs.map ReduceRes.extractTree) := by
            rw [hnew_eq]
            have h1 : (d₁ ++ t₀ :: d₂).Perm (t₀ :: (d₁ ++ d₂)) := List.perm_middle
            have h2 : (t₀ :: (cs₁ ++ cs₂)).Perm (cs₁ ++ t₀ :: cs₂) := List.perm_middle.symm
            simpa [List.append_assoc] using (h1.trans (hd_perm_rest.cons t₀)).trans h2
          exact ⟨d₁ ++ t₀ :: d₂, ls₁ ++ l₀ :: ls₂, hdp,
            forall₂_append_of hr1 (.cons htl0 hr2), rfl⟩
  · -- `cntS = totalS`, `¬ rs.any isDone`: pertinent root P-node!
    have hpos : 0 < ((PQTree.pNode cs).leavesList.filter p).length := by
      have h0' : ((PQTree.pNode cs).leavesList.filter p).length ≠ 0 :=
        fun heq ↦ h0 (beq_iff_eq.mpr heq)
      omega
    have hlt_all : ((PQTree.pNode cs).leavesList.filter p).length <
        (PQTree.pNode cs).leavesList.length := by
      have ha' : ((PQTree.pNode cs).leavesList.filter p).length ≠
          (PQTree.pNode cs).leavesList.length := fun heq ↦ ha (beq_iff_eq.mpr heq)
      omega
    have heq_tot : ((PQTree.pNode cs).leavesList.filter p).length = totalS := by omega
    have hno_done : ∀ r ∈ rs, ∀ t, r ≠ .done t := by
      intro r hr t heq; subst heq
      exact hdone (List.any_eq_true.mpr ⟨.done t, hr, rfl⟩)
    cases hsp : splitReduceRes rs with
    | none =>
      refine Or.inr ⟨heq_tot, fun l hrep hcon ↦ ?_⟩
      obtain ⟨r, hr_mem, hbad⟩ := (splitReduceRes_eq_none_iff rs).mp hsp
      obtain ⟨c, hc_mem, hcr⟩ := exists_of_forall₂_mem_right hspec hr_mem
      rcases hbad with ⟨t, rfl⟩ | rfl
      · exact hno_done _ hr_mem t rfl
      · cases hrep with
        | @pNode _ cs' ls hcp hfr =>
          have hc' : c ∈ cs' := hcp.symm.subset hc_mem
          obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hc'
          obtain ⟨ls₁, ls_r, rfl, hr1, hr_r⟩ := forall₂_append_left_inv hfr
          cases hr_r with
          | @cons _ lc _ ls₂ hcl hr2 =>
            rcases hcr with ⟨hclt, hno⟩ | ⟨_, hno⟩
            · have hc_pos : 0 < (c.leavesList.filter p).length := by
                by_contra hc0; push Not at hc0
                have hn : NoneIn p c.leavesList :=
                  (filter_length_eq_zero_iff p _).mp (Nat.eq_zero_of_le_zero hc0)
                exact hno c.leavesList
                  (PQTree.represents_leavesList (Or.inr (hcs_can c hc_mem).isNonNullSubtree))
                  hn.endsWithS
              have hlc_len : (lc.filter p).length = (c.leavesList.filter p).length :=
                (hcl.perm_leavesList.filter p).length_eq
              have hlc_true := exists_true_of_filter_pos (by omega : 0 < (lc.filter p).length)
              have htot_eq : ((ls₁.flatten ++ lc ++ ls₂.flatten).filter p).length = totalS := by
                have hpm : (ls₁.flatten ++ lc ++ ls₂.flatten).Perm
                    (PQTree.pNode cs).leavesList := by
                  have := (PQTree.Represents.pNode hcp hfr).perm_leavesList
                  simpa [List.flatten_append, List.flatten_cons, List.append_assoc] using this
                rw [(hpm.filter p).length_eq]; exact heq_tot
              simp only [List.filter_append, List.length_append] at htot_eq
              simp only [List.flatten_append, List.flatten_cons] at hcon
              by_cases h1pos : 0 < (ls₁.flatten.filter p).length
              · have hboth := consecIn_append_both_true
                  (consecIn_sublist_middle (l₁ := []) (l₂ := ls₁.flatten ++ lc) (l₃ := ls₂.flatten)
                    (by simpa [List.append_assoc] using hcon))
                  (exists_true_of_filter_pos h1pos) hlc_true
                exact hno lc.reverse hcl.reverse hboth.2
              · have hboth := consecIn_append_both_true
                  (consecIn_sublist_middle (l₁ := ls₁.flatten) (l₂ := lc ++ ls₂.flatten) (l₃ := [])
                    (by simpa [List.append_assoc] using hcon))
                  hlc_true (exists_true_of_filter_pos
                    (by omega : 0 < (ls₂.flatten.filter p).length))
                exact hno lc hcl hboth.1
            · simp only [List.flatten_append, List.flatten_cons] at hcon
              exact hno lc hcl (consecIn_sublist_middle (by simpa [List.append_assoc] using hcon))
    | some v =>
      rcases v with ⟨es, fs, ps⟩
      obtain ⟨csP, hperm, hE, hF, hP⟩ := splitReduceRes_spec p totalS hspec hsp
      have hleaves_perm : ((es ++ fs ++ csP).flatMap PQTree.leavesList).Perm
          (PQTree.pNode cs).leavesList := by
        rw [PQTree.leavesList_pNode]
        simpa only [List.flatMap_def] using (hperm.map PQTree.leavesList).flatten
      have hsum_split :
          ((fs.flatMap PQTree.leavesList).filter p).length +
          ((csP.flatMap PQTree.leavesList).filter p).length = totalS := by
        have h1 : (((es ++ fs ++ csP).flatMap PQTree.leavesList).filter p).length = totalS := by
          rw [(hleaves_perm.filter p).length_eq]; exact heq_tot
        have h0e : ((es.flatMap PQTree.leavesList).filter p).length = 0 := by
          rw [filter_length_eq_zero_iff, noneIn_iff]
          intro x hx; rw [List.mem_flatMap] at hx
          obtain ⟨c, hc, hxc⟩ := hx; exact noneIn_iff.mp (hE c hc).2.2 x hxc
        simp only [List.flatMap_append, List.filter_append, List.length_append] at h1; omega
      have hP_mix : ∀ c ∈ csP, MixedIn p c.leavesList := fun c hc ↦ by
        obtain ⟨_, _, h1⟩ := exists_of_forall₂_mem_left hP hc
        exact mixedIn_of_counts h1.1 h1.2.1
      cases ps with
      | nil =>
        cases hP
        have hfs_ne : fs ≠ [] := by intro h; subst h; simp at hsum_split; omega
        refine ⟨heq_tot, hpos, hlt_all, ?_, ?_, ?_⟩
        · refine isCanonicalSubtree_mkP (by simp) fun t ht ↦ ?_
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact isCanonicalSubtree_mkP hfs_ne fun c hc ↦ (hF c hc).2.2.1
          · exact (hE t ht).2.1
        · rw [leavesList_mkP, List.flatMap_cons, leavesList_mkP]
          have h1 : (fs.flatMap PQTree.leavesList ++ es.flatMap PQTree.leavesList).Perm
              (es.flatMap PQTree.leavesList ++ fs.flatMap PQTree.leavesList) :=
                List.perm_append_comm
          exact h1.trans (by simpa [List.flatMap_append] using hleaves_perm)
        · intro l
          rw [represents_mkP_iff]
          constructor
          · rintro ⟨ds', ls, hdp, hfr, rfl⟩
            have hmem : mkP fs ∈ ds' := hdp.symm.subset List.mem_cons_self
            obtain ⟨d₁, d₂, rfl⟩ := List.append_of_mem hmem
            obtain ⟨ls₁, ls_r, rfl, hr1, hr_r⟩ := forall₂_append_left_inv hfr
            cases hr_r with
            | @cons _ lf _ ls₂ hfl hr2 =>
              obtain ⟨fs', lsF, hpF, hrF, rfl⟩ := (represents_mkP_iff fs lf).mp hfl
              have hd_perm : (d₁ ++ d₂).Perm es :=
                (List.perm_cons (mkP fs)).mp (List.perm_middle.symm.trans hdp)
              have hcp : (d₁ ++ fs' ++ d₂).Perm cs := by
                have h1 : (d₁ ++ fs' ++ d₂).Perm (es ++ fs) := by
                  have ha : (d₁ ++ (fs' ++ d₂)).Perm (d₁ ++ (d₂ ++ fs')) :=
                    (List.Perm.refl _).append List.perm_append_comm
                  exact (by simpa [List.append_assoc] using ha :
                    (d₁ ++ fs' ++ d₂).Perm (d₁ ++ d₂ ++ fs')).trans (hd_perm.append hpF)
                exact h1.trans (by simpa using hperm)
              refine ⟨by
                have := PQTree.Represents.pNode hcp
                  (forall₂_append_of (forall₂_append_of hr1 hrF) hr2)
                simpa [List.flatten_append] using this, ?_⟩
              simp only [List.flatten_append, List.flatten_cons]; rw [← List.append_assoc]
              exact consecIn_sandwich
                (noneIn_flatten_of_forall₂_rep
                  (fun c hc ↦ (hE c (hd_perm.subset (by simp [hc]))).2.2) hr1)
                (allIn_flatten_of_forall₂_rep
                  (fun c hc ↦ (hF c (hpF.subset hc)).2.2.2) hrF).endsWithS.consecIn
                (noneIn_flatten_of_forall₂_rep
                  (fun c hc ↦ (hE c (hd_perm.subset (by simp [hc]))).2.2) hr2)
          · rintro ⟨hrep, hcon⟩
            cases hrep with
            | @pNode _ cs' ls hcp hfr =>
              have hne_ls := ne_nil_of_forall₂_rep (fun c hc ↦ hcs_can c (hcp.subset hc)) hfr
              -- Helper for splitting `ls = lsE₁ ++ lsF ++ lsE₂`.
              have hsplit_ef : ∃ lsE₁ lsF lsE₂, ls = lsE₁ ++ lsF ++ lsE₂ ∧
                  (∀ b ∈ lsE₁, NoneIn p b) ∧ (∀ b ∈ lsE₂, NoneIn p b) ∧ (∀ b ∈ lsF, AllIn p b) := by
                rcases consecIn_flatten_decomp p hne_ls hcon with
                  ⟨es₁, m, es₂, hls_eq, h1, h2, _⟩ |
                  ⟨es₁, m₁, fsL, m₂, es₂, hls_eq, h1, h2, h3, hm₁, hm₂⟩
                · -- Single block: `m` must be AllIn (since `csP = []` and `fs ≠ []`).
                  rcases noneIn_or_allIn_or_mixedIn p (l := m) with hm0 | hma | hmm
                  · exact ⟨es₁ ++ [m], [], es₂, by simp [hls_eq],
                      fun b hb ↦ by
                        simp only [List.mem_append, List.mem_singleton] at hb
                        rcases hb with hb | rfl
                        · exact h1 b hb
                        · exact hm0,
                      h2, fun _ h ↦ absurd h List.not_mem_nil⟩
                  · exact ⟨es₁, [m], es₂, hls_eq, h1, h2, fun b hb ↦ by
                      simp only [List.mem_singleton] at hb; subst hb; exact hma⟩
                  · -- Impossible: no mixed child exists in `es ++ fs`.
                    obtain ⟨c, hc_mem, hcm⟩ :=
                      exists_of_forall₂_mem_right hfr (b := m) (by rw [hls_eq]; simp)
                    have hc_ef : c ∈ es ++ fs := by
                      have := hperm.symm.subset (hcp.subset hc_mem); simpa using this
                    rw [List.mem_append] at hc_ef
                    rcases hc_ef with hcE | hcF
                    · obtain ⟨x, hx, hpx⟩ := hmm.2
                      have := noneIn_iff.mp ((hE c hcE).2.2.perm hcm.perm_leavesList) x hx
                      rw [hpx] at this; exact False.elim (Bool.false_ne_true this.symm)
                    · obtain ⟨x, hx, hpx⟩ := hmm.1
                      have := allIn_iff.mp ((hF c hcF).2.2.2.perm hcm.perm_leavesList) x hx
                      rw [hpx] at this; exact False.elim (Bool.false_ne_true this)
                · -- Multi block: both `m₁` and `m₂` must be `[]` since `csP = []`.
                  have hnomix : ∀ b ∈ ls, ¬ MixedIn p b := by
                    intro b hb hmix
                    obtain ⟨c, hc_mem, hcb⟩ := exists_of_forall₂_mem_right hfr hb
                    have hc_ef : c ∈ es ++ fs := by
                      have := hperm.symm.subset (hcp.subset hc_mem); simpa using this
                    rw [List.mem_append] at hc_ef
                    rcases hc_ef with hcE | hcF
                    · obtain ⟨x, hx, hpx⟩ := hmix.2
                      have := noneIn_iff.mp ((hE c hcE).2.2.perm hcb.perm_leavesList) x hx
                      rw [hpx] at this; exact Bool.false_ne_true this.symm
                    · obtain ⟨x, hx, hpx⟩ := hmix.1
                      have := allIn_iff.mp ((hF c hcF).2.2.2.perm hcb.perm_leavesList) x hx
                      rw [hpx] at this; exact Bool.false_ne_true this
                  have hm1_nil : m₁ = [] := by
                    rcases hm₁ with rfl | ⟨b, rfl, hmb, _⟩
                    · rfl
                    · exact False.elim (hnomix b (by rw [hls_eq]; simp) hmb)
                  have hm2_nil : m₂ = [] := by
                    rcases hm₂ with rfl | ⟨b, rfl, hmb, _⟩
                    · rfl
                    · exact False.elim (hnomix b (by rw [hls_eq]; simp) hmb)
                  subst hm1_nil; subst hm2_nil
                  exact ⟨es₁, fsL, es₂, by simpa using hls_eq, h1, h2, h3⟩
              obtain ⟨lsE₁, lsF, lsE₂, hls_eq, hlE1, hlE2, hlF⟩ := hsplit_ef
              rw [hls_eq] at hfr
              obtain ⟨csEF, csE₂, hcs1, hrEF, hrE2⟩ := forall₂_append_right_inv hfr
              obtain ⟨csE₁, csF', hcs2, hrE1, hrF⟩ := forall₂_append_right_inv hrEF
              have hpm_all : ((csE₁ ++ csE₂) ++ [] ++ csF').Perm (es ++ fs ++ []) := by
                have h1 : ((csE₁ ++ csE₂) ++ [] ++ csF').Perm cs' := by
                  rw [hcs1, hcs2]
                  have ha : (csE₁ ++ (csE₂ ++ csF')).Perm (csE₁ ++ (csF' ++ csE₂)) :=
                    (List.Perm.refl _).append List.perm_append_comm
                  simpa [List.append_assoc] using ha
                exact h1.trans (hcp.trans hperm.symm)
              have hpm := perm_partition_by_class hpm_all
                (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩)
                (fun _ h ↦ absurd h List.not_mem_nil)
                (forall₂_append_of hrE1 hrE2) .nil hrF
                (fun b hb ↦ by rw [List.mem_append] at hb; exact hb.elim (hlE1 b) (hlE2 b))
                (fun _ h ↦ absurd h List.not_mem_nil) hlF
              have hmkF : (mkP fs).Represents lsF.flatten :=
                (represents_mkP_iff fs _).mpr ⟨csF', lsF, hpm.2.2, hrF, rfl⟩
              have hdp : (csE₁ ++ mkP fs :: csE₂).Perm (mkP fs :: es) :=
                List.perm_middle.trans (hpm.1.cons (mkP fs))
              exact ⟨csE₁ ++ mkP fs :: csE₂, lsE₁ ++ lsF.flatten :: lsE₂, hdp,
                forall₂_append_of hrE1 (.cons hmkF hrE2), by rw [hls_eq]; simp⟩
      | cons pcs ps' =>
        cases ps' with
        | nil =>
          -- `ps = [pcs]`, `csP = [cP]`: since `cntS cP < totalS`, `fs ≠ []`!
          cases hP with
          | @cons cP _ _ _ hcP hnil =>
            cases hnil
            rcases hcP with ⟨hPpos, hPlt, hPlt_tot, hPlen, hPcan, hPperm, hPrep⟩
            have hfs_ne : fs ≠ [] := by
              intro h; subst h; simp only [List.flatMap_nil, List.filter_nil, List.length_nil,
                List.flatMap_cons, List.append_nil, Nat.zero_add] at hsum_split; omega
            let inner := mkQ (pcs ++ optMkP fs)
            have hinner_can : inner.IsCanonicalSubtree :=
              isCanonicalSubtree_mkQ (by
                  intro h; have := congrArg List.length h
                  simp only [List.length_append, List.length_nil] at this; omega)
                fun t ht ↦ by
                rw [List.mem_append] at ht
                rcases ht with ht | ht
                · exact hPcan t ht
                · exact isCanonicalSubtree_of_mem_optMkP (fun c hc ↦ (hF c hc).2.2.1) t ht
            refine ⟨heq_tot, hpos, hlt_all,
              isCanonicalSubtree_mkP (by simp) (fun t ht ↦ by
                simp only [List.mem_cons] at ht
                rcases ht with rfl | ht
                · exact hinner_can
                · exact (hE t ht).2.1), ?_, ?_⟩
            · rw [leavesList_mkP, List.flatMap_cons, leavesList_mkQ, List.flatMap_append,
                flatMap_leavesList_optMkP]
              have h1 : (pcs.flatMap PQTree.leavesList ++ fs.flatMap PQTree.leavesList ++
                  es.flatMap PQTree.leavesList).Perm
                  (es.flatMap PQTree.leavesList ++ fs.flatMap PQTree.leavesList ++
                    cP.leavesList) := by
                have ha : (pcs.flatMap PQTree.leavesList ++ fs.flatMap PQTree.leavesList).Perm
                    (fs.flatMap PQTree.leavesList ++ cP.leavesList) :=
                  (hPperm.append_right _).trans List.perm_append_comm
                have hb := (ha.append_right (es.flatMap PQTree.leavesList)).trans
                  List.perm_append_comm
                simpa [List.append_assoc] using hb
              exact h1.trans (by simpa [List.flatMap_append] using hleaves_perm)
            · intro l
              rw [represents_mkP_iff]
              constructor
              · rintro ⟨ds', ls, hdp, hfr, rfl⟩
                have hmem : inner ∈ ds' := hdp.symm.subset List.mem_cons_self
                obtain ⟨d₁, d₂, rfl⟩ := List.append_of_mem hmem
                obtain ⟨ls₁, ls_r, rfl, hr1, hr_r⟩ := forall₂_append_left_inv hfr
                cases hr_r with
                | @cons _ lin _ ls₂ hlin hr2 =>
                  have hd_perm : (d₁ ++ d₂).Perm es :=
                    (List.perm_cons inner).mp (List.perm_middle.symm.trans hdp)
                  -- Helper: `inner.Represents k → ∃ fs' lsF lP, fs'.Perm fs ∧ Forall₂ Rep fs' lsF ∧
                  -- ...`
                  have hlin_fwd : ∀ k, (∃ ks, List.Forall₂ PQTree.Represents (pcs ++ optMkP fs) ks ∧
                      k = ks.flatten) →
                      ∃ lP fs' lsF, cP.Represents lP ∧ fs'.Perm fs ∧
                        List.Forall₂ PQTree.Represents fs' lsF ∧
                        k = lP ++ lsF.flatten ∧ ConsecIn p k := by
                    rintro k ⟨ks, hks, rfl⟩
                    obtain ⟨ksP, ksF, rfl, hrP, hrF⟩ := forall₂_append_left_inv hks
                    obtain ⟨hcP_rep, hcP_end⟩ := (hPrep ksP.flatten).mp ⟨ksP, hrP, rfl⟩
                    obtain ⟨fs', lsF, hpF, hrF', hflF⟩ :=
                      (exists_forall₂_optMkP_iff fs ksF.flatten).mp ⟨ksF, hrF, rfl⟩
                    refine ⟨ksP.flatten, fs', lsF, hcP_rep, hpF, hrF', by simp [hflF],
                      by simpa only [List.flatten_append, hflF] using
                        (endsWithS_append_of_all_right hcP_end
                          (allIn_flatten_of_forall₂_rep
                            (fun c hc ↦ (hF c (hpF.subset hc)).2.2.2) hrF')).consecIn⟩
                  have hin_spec : ∃ (ms : List (PQTree α)) (mls : List (List α)),
                      ms.Perm (fs ++ [cP]) ∧ List.Forall₂ PQTree.Represents ms mls ∧
                      lin = mls.flatten ∧ ConsecIn p lin := by
                    obtain ⟨qs, ks, hdir, hks, rfl⟩ := (represents_mkQ_iff _ lin).mp hlin
                    rcases hdir with rfl | rfl
                    · obtain ⟨lP, fs', lsF, hcP_rep, hpF, hrF', heqk, hck⟩ :=
                        hlin_fwd ks.flatten ⟨ks, hks, rfl⟩
                      refine ⟨cP :: fs', lP :: lsF,
                        (hpF.cons cP).trans (List.perm_append_singleton cP fs).symm,
                        .cons hcP_rep hrF', by simpa using heqk, hck⟩
                    · have hrev_ks := forall₂_reverse_rep hks
                      rw [List.reverse_reverse] at hrev_ks
                      obtain ⟨lP, fs', lsF, hcP_rep, hpF, hrF', heqk, hck⟩ :=
                        hlin_fwd _ ⟨_, hrev_ks, rfl⟩
                      rw [flatten_map_reverse_eq_reverse_flatten] at heqk hck
                      have hlin_eq : ks.flatten = lsF.flatten.reverse ++ lP.reverse := by
                        have := congrArg List.reverse heqk
                        simpa [List.reverse_append] using this
                      refine ⟨fs'.reverse ++ [cP], (lsF.reverse.map List.reverse) ++ [lP.reverse],
                        ((List.reverse_perm fs').trans hpF).append_right [cP],
                        forall₂_append_of (forall₂_reverse_rep hrF') (.cons hcP_rep.reverse .nil),
                        ?_, consecIn_reverse.mp hck⟩
                      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
                        List.append_nil, flatten_map_reverse_eq_reverse_flatten, hlin_eq]
                  obtain ⟨ms, mls, hmp, hmr, hlin_eq, hcon_in⟩ := hin_spec
                  have hcp : (d₁ ++ ms ++ d₂).Perm cs := by
                    have h1 : (d₁ ++ ms ++ d₂).Perm (es ++ (fs ++ [cP])) := by
                      have ha : (d₁ ++ (ms ++ d₂)).Perm (d₁ ++ (d₂ ++ ms)) :=
                        (List.Perm.refl _).append List.perm_append_comm
                      exact (by simpa [List.append_assoc] using ha :
                        (d₁ ++ ms ++ d₂).Perm (d₁ ++ d₂ ++ ms)).trans (hd_perm.append hmp)
                    exact h1.trans (by simpa [List.append_assoc] using hperm)
                  refine ⟨by
                    have := PQTree.Represents.pNode hcp
                      (forall₂_append_of (forall₂_append_of hr1 hmr) hr2)
                    simpa [List.flatten_append, hlin_eq] using this, ?_⟩
                  simp only [List.flatten_append, List.flatten_cons]; rw [← List.append_assoc]
                  exact consecIn_sandwich
                    (noneIn_flatten_of_forall₂_rep
                      (fun c hc ↦ (hE c (hd_perm.subset (by simp [hc]))).2.2) hr1) hcon_in
                    (noneIn_flatten_of_forall₂_rep
                      (fun c hc ↦ (hE c (hd_perm.subset (by simp [hc]))).2.2) hr2)
              · rintro ⟨hrep, hcon⟩
                cases hrep with
                | @pNode _ cs' ls hcp hfr =>
                  have hne_ls := ne_nil_of_forall₂_rep (fun c hc ↦ hcs_can c (hcp.subset hc)) hfr
                  rcases consecIn_flatten_decomp p hne_ls hcon with
                    ⟨es₁, m, es₂, hls_eq, h1, h2, _⟩ |
                    ⟨es₁, m₁, fsL, m₂, es₂, hls_eq, hlE1, hlE2, hlF, hm₁, hm₂⟩
                  · -- Impossible: at least 2 children have `true` (`fs ≠ []` and `cP`).
                    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil fs hfs_ne
                    have hf₀_mem : f₀ ∈ cs' := hcp.symm.subset (hperm.subset (by simp [hf₀]))
                    have hcP_mem : cP ∈ cs' := hcp.symm.subset (hperm.subset (by simp))
                    -- In `ls = es₁ ++ [m] ++ es₂`, at most one element of `cs'` is non-`NoneIn`.
                    rw [hls_eq] at hfr
                    obtain ⟨c12, csE₂, hcs1, hr12, hrE2⟩ := forall₂_append_right_inv hfr
                    obtain ⟨csE₁, cM, hcs2, hrE1, hrM⟩ := forall₂_append_right_inv hr12
                    cases hrM with
                    | @cons cm _ _ _ hcm hnilM =>
                      cases hnilM
                      have hrest_none : ∀ c ∈ csE₁ ++ csE₂, NoneIn p c.leavesList := by
                        intro c hc
                        rw [List.mem_append] at hc
                        rcases hc with hc | hc
                        · obtain ⟨b, hb, hcb⟩ := exists_of_forall₂_mem_left hrE1 hc
                          exact (h1 b hb).perm hcb.perm_leavesList.symm
                        · obtain ⟨b, hb, hcb⟩ := exists_of_forall₂_mem_left hrE2 hc
                          exact (h2 b hb).perm hcb.perm_leavesList.symm
                      have hmem_m : ∀ c ∈ cs', (∃ x ∈ c.leavesList, p x = true) → c = cm := by
                        intro c hc ⟨x, hx, hpx⟩
                        rw [hcs1, hcs2] at hc
                        simp only [List.mem_append, List.mem_singleton] at hc
                        rcases hc with (hc | rfl) | hc
                        · have := noneIn_iff.mp (hrest_none c (by simp [hc])) x hx
                          rw [hpx] at this; exact False.elim (Bool.false_ne_true this.symm)
                        · rfl
                        · have := noneIn_iff.mp (hrest_none c (by simp [hc])) x hx
                          rw [hpx] at this; exact False.elim (Bool.false_ne_true this.symm)
                      have hcm1 : f₀ = cm :=
                        hmem_m f₀ hf₀_mem (exists_true_of_filter_pos (hF f₀ hf₀).2.1)
                      have hcm2 : cP = cm := hmem_m cP hcP_mem (exists_true_of_filter_pos hPpos)
                      have hfalse := exists_false_of_filter_lt hPlt
                      obtain ⟨x, hx, hpx⟩ := hfalse
                      rw [hcm2, ← hcm1] at hx
                      have := allIn_iff.mp (hF f₀ hf₀).2.2.2 x hx
                      rw [hpx] at this; exact False.elim (Bool.false_ne_true this)
                  · -- Multi block: `m₁ ++ m₂` has length 1 (`cP`)!
                    rw [hls_eq] at hfr
                    obtain ⟨c1234, csE₂, hcs1, hr1234, hrE2⟩ := forall₂_append_right_inv hfr
                    obtain ⟨c123, csM₂, hcs2, hr123, hrM2⟩ := forall₂_append_right_inv hr1234
                    obtain ⟨c12, csF', hcs3, hr12, hrF⟩ := forall₂_append_right_inv hr123
                    obtain ⟨csE₁, csM₁, hcs4, hrE1, hrM1⟩ := forall₂_append_right_inv hr12
                    have hpm_all :
                        ((csE₁ ++ csE₂) ++ (csM₁ ++ csM₂) ++ csF').Perm (es ++ fs ++ [cP]) := by
                      have h1 : ((csE₁ ++ csE₂) ++ (csM₁ ++ csM₂) ++ csF').Perm cs' := by
                        rw [hcs1, hcs2, hcs3, hcs4]
                        exact (perm_five_rearrange csE₁ csM₁ csF' csM₂ csE₂).symm
                      exact h1.trans (hcp.trans hperm.symm)
                    have hpm := perm_partition_by_class hpm_all
                      (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                      (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩)
                      (fun c hc ↦ by
                        simp only [List.mem_singleton] at hc; subst hc
                        exact mixedIn_of_counts hPpos hPlt)
                      (forall₂_append_of hrE1 hrE2) (forall₂_append_of hrM1 hrM2) hrF
                      (fun b hb ↦ by rw [List.mem_append] at hb; exact hb.elim (hlE1 b) (hlE2 b))
                      (fun b hb ↦ by
                        rw [List.mem_append] at hb
                        rcases hb with hb | hb
                        · rcases hm₁ with rfl | ⟨x, rfl, hmx, _⟩
                          · cases hb
                          · simp only [List.mem_singleton] at hb; subst hb; exact hmx
                        · rcases hm₂ with rfl | ⟨x, rfl, hmx, _⟩
                          · cases hb
                          · simp only [List.mem_singleton] at hb; subst hb; exact hmx) hlF
                    have hM_eq : csM₁ ++ csM₂ = [cP] := List.perm_singleton.mp hpm.2.1
                    obtain ⟨ksF, hksF, hflF⟩ :=
                      (exists_forall₂_optMkP_iff fs fsL.flatten).mpr ⟨csF', fsL, hpm.2.2, hrF, rfl⟩
                    have hdp : (csE₁ ++ inner :: csE₂).Perm (inner :: es) :=
                      List.perm_middle.trans (hpm.1.cons inner)
                    have hlin : inner.Represents (m₁ ++ fsL ++ m₂).flatten := by
                      cases csM₁ with
                      | nil =>
                        cases hrM1
                        simp only [List.nil_append] at hM_eq; subst hM_eq
                        cases hrM2 with
                        | @cons _ lP _ _ hcPlP hnil2 =>
                          cases hnil2
                          have hlP_rev : EndsWithS p lP.reverse := by
                            rcases hm₂ with hbad | ⟨b, hb, _, hrev⟩
                            · cases hbad
                            · cases hb; exact hrev
                          obtain ⟨ksP, hksP, hflP⟩ :=
                            (hPrep lP.reverse).mpr ⟨hcPlP.reverse, hlP_rev⟩
                          obtain ⟨ksFr, hksFr, hflFr⟩ :=
                            (exists_forall₂_optMkP_iff fs fsL.flatten.reverse).mpr
                              ⟨csF'.reverse, fsL.reverse.map List.reverse,
                                (List.reverse_perm csF').trans hpm.2.2,
                                forall₂_reverse_rep hrF,
                                (flatten_map_reverse_eq_reverse_flatten fsL).symm⟩
                          rw [← PQTree.represents_reverse_iff, represents_mkQ_iff]
                          refine ⟨pcs ++ optMkP fs, ksP ++ ksFr, Or.inl rfl,
                            forall₂_append_of hksP hksFr, by
                              simp [List.reverse_append, hflP, hflFr]⟩
                      | cons c1 rest1 =>
                        simp only [List.cons_append, List.cons.injEq] at hM_eq
                        rcases hM_eq with ⟨rfl, hnil12⟩
                        simp only [List.append_eq_nil_iff] at hnil12
                        rcases hnil12 with ⟨rfl, rfl⟩
                        cases hrM2
                        cases hrM1 with
                        | @cons _ lP _ _ hcPlP hnil1 =>
                          cases hnil1
                          have hlP_end : EndsWithS p lP := by
                            rcases hm₁ with hbad | ⟨b, hb, _, hend⟩
                            · cases hbad
                            · cases hb; exact hend
                          obtain ⟨ksP, hksP, hflP⟩ := (hPrep lP).mpr ⟨hcPlP, hlP_end⟩
                          rw [represents_mkQ_iff]
                          refine ⟨pcs ++ optMkP fs, ksP ++ ksF, Or.inl rfl,
                            forall₂_append_of hksP hksF, by simp [hflP, hflF]⟩
                    exact ⟨csE₁ ++ inner :: csE₂,
                      es₁ ++ (m₁ ++ fsL ++ m₂).flatten :: es₂, hdp,
                      forall₂_append_of hrE1 (.cons hlin hrE2),
                        by rw [hls_eq]; simp [List.append_assoc]⟩
        | cons p₂ ps'' =>
          cases ps'' with
          | nil =>
            -- `ps = [pcs, p₂]`, `csP = [c₁, c₂]`
            cases hP with
            | @cons c₁ _ _ _ hc₁ hP₂ =>
              cases hP₂ with
              | @cons c₂ _ _ _ hc₂ hnil =>
                cases hnil
                rcases hc₁ with ⟨h1pos, h1lt, _, h1len, h1can, h1perm, h1rep⟩
                rcases hc₂ with ⟨h2pos, h2lt, _, h2len, h2can, h2perm, h2rep⟩
                let inner := mkQ (pcs ++ optMkP fs ++ p₂.reverse)
                have hinner_can : inner.IsCanonicalSubtree :=
                  isCanonicalSubtree_mkQ (by
                      intro h; have := congrArg List.length h
                      simp only [List.length_append, List.length_reverse,
                        List.length_nil] at this; omega) fun t ht ↦ by
                    simp only [List.mem_append, List.mem_reverse] at ht
                    rcases ht with (ht | ht) | ht
                    · exact h1can t ht
                    · exact isCanonicalSubtree_of_mem_optMkP (fun c hc ↦ (hF c hc).2.2.1) t ht
                    · exact h2can t ht
                refine ⟨heq_tot, hpos, hlt_all,
                  isCanonicalSubtree_mkP (by simp) (fun t ht ↦ by
                    simp only [List.mem_cons] at ht
                    rcases ht with rfl | ht
                    · exact hinner_can
                    · exact (hE t ht).2.1), ?_, ?_⟩
                · rw [leavesList_mkP, List.flatMap_cons, leavesList_mkQ, List.flatMap_append,
                    List.flatMap_append, flatMap_leavesList_optMkP]
                  have hrev2 : (p₂.reverse.flatMap PQTree.leavesList).Perm c₂.leavesList := by
                    have hpm : (p₂.reverse.flatMap PQTree.leavesList).Perm
                        (p₂.flatMap PQTree.leavesList) := by
                      simpa only [List.flatMap_def] using
                        ((List.reverse_perm p₂).map PQTree.leavesList).flatten
                    exact hpm.trans h2perm
                  have h1 : (pcs.flatMap PQTree.leavesList ++ fs.flatMap PQTree.leavesList ++
                      p₂.reverse.flatMap PQTree.leavesList ++ es.flatMap PQTree.leavesList).Perm
                      (es.flatMap PQTree.leavesList ++ fs.flatMap PQTree.leavesList ++
                        (c₁.leavesList ++ c₂.leavesList)) := by
                    have ha : (pcs.flatMap PQTree.leavesList ++ fs.flatMap PQTree.leavesList ++
                        p₂.reverse.flatMap PQTree.leavesList).Perm
                        (c₁.leavesList ++ fs.flatMap PQTree.leavesList ++ c₂.leavesList) :=
                      (h1perm.append (List.Perm.refl _)).append hrev2
                    have hb : (c₁.leavesList ++ fs.flatMap PQTree.leavesList ++ c₂.leavesList).Perm
                        (fs.flatMap PQTree.leavesList ++ (c₁.leavesList ++ c₂.leavesList)) := by
                      have hcomm : (c₁.leavesList ++ fs.flatMap PQTree.leavesList).Perm
                          (fs.flatMap PQTree.leavesList ++ c₁.leavesList) := List.perm_append_comm
                      simpa [List.append_assoc] using hcomm.append_right c₂.leavesList
                    have hc := ((ha.trans hb).append_right (es.flatMap PQTree.leavesList)).trans
                      List.perm_append_comm
                    simpa [List.append_assoc] using hc
                  exact h1.trans (by simpa [List.flatMap_append,
                    List.append_assoc] using hleaves_perm)
                · intro l
                  rw [represents_mkP_iff]
                  constructor
                  · rintro ⟨ds', ls, hdp, hfr, rfl⟩
                    have hmem : inner ∈ ds' := hdp.symm.subset List.mem_cons_self
                    obtain ⟨d₁, d₂, rfl⟩ := List.append_of_mem hmem
                    obtain ⟨ls₁, ls_r, rfl, hr1, hr_r⟩ := forall₂_append_left_inv hfr
                    cases hr_r with
                    | @cons _ lin _ ls₂ hlin hr2 =>
                      have hd_perm : (d₁ ++ d₂).Perm es :=
                        (List.perm_cons inner).mp (List.perm_middle.symm.trans hdp)
                      have hlin_fwd : ∀ k,
                          (∃ ks,
                            List.Forall₂ PQTree.Represents (pcs ++ optMkP fs ++ p₂.reverse) ks ∧
                            k = ks.flatten) →
                          ∃ l₁ l₂ fs' lsF, c₁.Represents l₁ ∧ c₂.Represents l₂ ∧ fs'.Perm fs ∧
                            List.Forall₂ PQTree.Represents fs' lsF ∧
                            k = l₁ ++ lsF.flatten ++ l₂ ∧ ConsecIn p k := by
                        rintro k ⟨ks, hks, rfl⟩
                        obtain ⟨ks1F, ks2, rfl, hr1F, hr2p⟩ := forall₂_append_left_inv hks
                        obtain ⟨ks1, ksF, rfl, hr1p, hrF⟩ := forall₂_append_left_inv hr1F
                        obtain ⟨hc1_rep, hc1_end⟩ := (h1rep ks1.flatten).mp ⟨ks1, hr1p, rfl⟩
                        obtain ⟨hc2_rep, hc2_rev⟩ :=
                          (forall₂_reverse_partial_iff h2rep ks2.flatten).mp ⟨ks2, hr2p, rfl⟩
                        obtain ⟨fs', lsF, hpF, hrF', hflF⟩ :=
                          (exists_forall₂_optMkP_iff fs ksF.flatten).mp ⟨ksF, hrF, rfl⟩
                        refine ⟨ks1.flatten, ks2.flatten, fs', lsF, hc1_rep, hc2_rep, hpF, hrF',
                          by simp [hflF], (by
                            simpa only [List.flatten_append, hflF] using
                              consecIn_endsWithS_startsWithS
                                (endsWithS_append_of_all_right hc1_end
                                  (allIn_flatten_of_forall₂_rep
                                    (fun c hc ↦ (hF c (hpF.subset hc)).2.2.2) hrF')) hc2_rev)⟩
                      have hin_spec : ∃ (ms : List (PQTree α)) (mls : List (List α)),
                          ms.Perm (fs ++ [c₁, c₂]) ∧ List.Forall₂ PQTree.Represents ms mls ∧
                          lin = mls.flatten ∧ ConsecIn p lin := by
                        obtain ⟨qs, ks, hdir, hks, rfl⟩ := (represents_mkQ_iff _ lin).mp hlin
                        rcases hdir with rfl | rfl
                        · obtain ⟨l₁, l₂, fs', lsF, hc1_rep, hc2_rep, hpF, hrF', heqk, hck⟩ :=
                            hlin_fwd ks.flatten ⟨ks, hks, rfl⟩
                          have hmp : (c₁ :: fs' ++ [c₂]).Perm (fs ++ [c₁, c₂]) := by
                            have ha : (c₁ :: fs').Perm (fs ++ [c₁]) :=
                              (hpF.cons c₁).trans (List.perm_append_singleton c₁ fs).symm
                            simpa [List.append_assoc] using ha.append_right [c₂]
                          refine ⟨c₁ :: fs' ++ [c₂], l₁ :: lsF ++ [l₂], hmp,
                            forall₂_append_of (.cons hc1_rep hrF') (.cons hc2_rep .nil),
                            by simpa [List.append_assoc] using heqk, hck⟩
                        · have hrev_ks := forall₂_reverse_rep hks
                          rw [List.reverse_reverse] at hrev_ks
                          obtain ⟨l₁, l₂, fs', lsF, hc1_rep, hc2_rep, hpF, hrF', heqk, hck⟩ :=
                            hlin_fwd _ ⟨_, hrev_ks, rfl⟩
                          rw [flatten_map_reverse_eq_reverse_flatten] at heqk hck
                          have hlin_eq : ks.flatten =
                              l₂.reverse ++ lsF.flatten.reverse ++ l₁.reverse := by
                            have := congrArg List.reverse heqk
                            simpa [List.reverse_append, List.append_assoc] using this
                          have hmp : (c₂ :: fs'.reverse ++ [c₁]).Perm (fs ++ [c₁, c₂]) := by
                            have ha : (c₂ :: fs'.reverse).Perm (fs ++ [c₂]) :=
                              (((List.reverse_perm fs').trans hpF).cons c₂).trans
                                (List.perm_append_singleton c₂ fs).symm
                            have hb : ((fs ++ [c₂]) ++ [c₁]).Perm (fs ++ [c₁, c₂]) := by
                              simpa [List.append_assoc] using
                                (List.Perm.refl fs).append (List.Perm.swap c₁ c₂ [])
                            exact (ha.append_right [c₁]).trans hb
                          refine ⟨c₂ :: fs'.reverse ++ [c₁],
                            l₂.reverse :: (lsF.reverse.map List.reverse) ++ [l₁.reverse], hmp,
                            forall₂_append_of (.cons hc2_rep.reverse (forall₂_reverse_rep hrF'))
                              (.cons hc1_rep.reverse .nil),
                            ?_, consecIn_reverse.mp hck⟩
                          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
                            List.append_nil, flatten_map_reverse_eq_reverse_flatten, hlin_eq,
                            List.append_assoc]
                      obtain ⟨ms, mls, hmp, hmr, hlin_eq, hcon_in⟩ := hin_spec
                      have hcp : (d₁ ++ ms ++ d₂).Perm cs := by
                        have h1 : (d₁ ++ ms ++ d₂).Perm (es ++ (fs ++ [c₁, c₂])) := by
                          have ha : (d₁ ++ (ms ++ d₂)).Perm (d₁ ++ (d₂ ++ ms)) :=
                            (List.Perm.refl _).append List.perm_append_comm
                          exact (by simpa [List.append_assoc] using ha :
                            (d₁ ++ ms ++ d₂).Perm (d₁ ++ d₂ ++ ms)).trans (hd_perm.append hmp)
                        exact h1.trans (by simpa [List.append_assoc] using hperm)
                      refine ⟨by
                        have := PQTree.Represents.pNode hcp
                          (forall₂_append_of (forall₂_append_of hr1 hmr) hr2)
                        simpa [List.flatten_append, hlin_eq] using this, ?_⟩
                      simp only [List.flatten_append, List.flatten_cons]; rw [← List.append_assoc]
                      exact consecIn_sandwich
                        (noneIn_flatten_of_forall₂_rep
                          (fun c hc ↦ (hE c (hd_perm.subset (by simp [hc]))).2.2) hr1) hcon_in
                        (noneIn_flatten_of_forall₂_rep
                          (fun c hc ↦ (hE c (hd_perm.subset (by simp [hc]))).2.2) hr2)
                  · rintro ⟨hrep, hcon⟩
                    cases hrep with
                    | @pNode _ cs' ls hcp hfr =>
                      have hne_ls :=
                        ne_nil_of_forall₂_rep (fun c hc ↦ hcs_can c (hcp.subset hc)) hfr
                      rcases consecIn_flatten_decomp p hne_ls hcon with
                        ⟨es₁, m, es₂, hls_eq, h1, h2, _⟩ |
                        ⟨es₁, m₁, fsL, m₂, es₂, hls_eq, hlE1, hlE2, hlF, hm₁, hm₂⟩
                      · -- Impossible: `c₁` and `c₂` are two distinct (or duplicate) mixed children,
                        -- so filtering `cs'` by `MixedIn` has length `2` while `ls = es₁ ++ [m] ++
                        -- es₂`
                        -- has at most 1 non-`NoneIn` block!
                        rw [hls_eq] at hfr
                        obtain ⟨c12, csE₂, hcs1, hr12, hrE2⟩ := forall₂_append_right_inv hfr
                        obtain ⟨csE₁, cM, hcs2, hrE1, hrM⟩ := forall₂_append_right_inv hr12
                        cases hrM with
                        | @cons cm _ _ _ hcm hnilM =>
                          cases hnilM
                          have hpm_all : ((csE₁ ++ csE₂) ++ [cm] ++ []).Perm (es ++ fs ++ [c₁,
                            c₂]) := by
                            have ha : ((csE₁ ++ csE₂) ++ [cm] ++ []).Perm cs' := by
                              rw [hcs1, hcs2]
                              have hsub : (csE₁ ++ (csE₂ ++ [cm])).Perm (csE₁ ++ ([cm] ++ csE₂)) :=
                                (List.Perm.refl _).append List.perm_append_comm
                              simpa [List.append_assoc] using hsub
                            exact ha.trans (hcp.trans hperm.symm)
                          have hlen_m : ([cm] : List (PQTree α)).length = 1 := rfl
                          rcases noneIn_or_allIn_or_mixedIn p (l := m) with hm0 | hma | hmm
                          · have hpm := perm_partition_by_class
                              (by simpa using hpm_all :
                                ((csE₁ ++ csE₂ ++ [cm]) ++ [] ++ []).Perm (es ++ fs ++ [c₁, c₂]))
                              (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                              (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩) hP_mix
                              (forall₂_append_of (forall₂_append_of hrE1 hrE2) (.cons hcm .nil))
                              .nil .nil
                              (fun b hb ↦ by
                                simp only [List.mem_append, List.mem_singleton] at hb
                                rcases hb with (hb | hb) | rfl
                                · exact h1 b hb
                                · exact h2 b hb
                                · exact hm0)
                              (fun _ h ↦ absurd h List.not_mem_nil)
                              (fun _ h ↦ absurd h List.not_mem_nil)
                            have := hpm.2.1.length_eq; simp at this
                          · have hpm := perm_partition_by_class
                              (by simpa using hpm_all :
                                ((csE₁ ++ csE₂) ++ [] ++ [cm]).Perm (es ++ fs ++ [c₁, c₂]))
                              (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                              (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩) hP_mix
                              (forall₂_append_of hrE1 hrE2) .nil (.cons hcm .nil)
                              (fun b hb ↦ by
                                rw [List.mem_append] at hb; exact hb.elim (h1 b) (h2 b))
                              (fun _ h ↦ absurd h List.not_mem_nil)
                              (fun b hb ↦ by
                                simp only [List.mem_singleton] at hb; subst hb; exact hma)
                            have := hpm.2.1.length_eq; simp at this
                          · have hpm := perm_partition_by_class hpm_all
                              (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                              (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩) hP_mix
                              (forall₂_append_of hrE1 hrE2) (.cons hcm .nil) .nil
                              (fun b hb ↦ by
                                rw [List.mem_append] at hb; exact hb.elim (h1 b) (h2 b))
                              (fun b hb ↦ by
                                simp only [List.mem_singleton] at hb; subst hb; exact hmm)
                              (fun _ h ↦ absurd h List.not_mem_nil)
                            have := hpm.2.1.length_eq; simp at this
                      · -- Multi block: `csM₁ ++ csM₂` permutes `[c₁, c₂]`, and `csM₁.length ≤ 1`,
                        -- `csM₂.length ≤ 1`, so `csM₁ = [c₁], csM₂ = [c₂]` OR `csM₁ = [c₂], csM₂ =
                        -- [c₁]`!
                        rw [hls_eq] at hfr
                        obtain ⟨c1234, csE₂, hcs1, hr1234, hrE2⟩ := forall₂_append_right_inv hfr
                        obtain ⟨c123, csM₂, hcs2, hr123, hrM2⟩ := forall₂_append_right_inv hr1234
                        obtain ⟨c12, csF', hcs3, hr12, hrF⟩ := forall₂_append_right_inv hr123
                        obtain ⟨csE₁, csM₁, hcs4, hrE1, hrM1⟩ := forall₂_append_right_inv hr12
                        have hpm_all :
                            ((csE₁ ++ csE₂) ++ (csM₁ ++ csM₂) ++ csF').Perm (es ++ fs ++ [c₁,
                              c₂]) := by
                          have h1 : ((csE₁ ++ csE₂) ++ (csM₁ ++ csM₂) ++ csF').Perm cs' := by
                            rw [hcs1, hcs2, hcs3, hcs4]
                            exact (perm_five_rearrange csE₁ csM₁ csF' csM₂ csE₂).symm
                          exact h1.trans (hcp.trans hperm.symm)
                        have hpm := perm_partition_by_class hpm_all
                          (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                          (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩) hP_mix
                          (forall₂_append_of hrE1 hrE2) (forall₂_append_of hrM1 hrM2) hrF
                          (fun b hb ↦ by
                            rw [List.mem_append] at hb; exact hb.elim (hlE1 b) (hlE2 b))
                          (fun b hb ↦ by
                            rw [List.mem_append] at hb
                            rcases hb with hb | hb
                            · rcases hm₁ with rfl | ⟨x, rfl, hmx, _⟩
                              · cases hb
                              · simp only [List.mem_singleton] at hb; subst hb; exact hmx
                            · rcases hm₂ with rfl | ⟨x, rfl, hmx, _⟩
                              · cases hb
                              · simp only [List.mem_singleton] at hb; subst hb; exact hmx) hlF
                        have hlenM : csM₁.length + csM₂.length = 2 := by
                          simpa [List.length_append] using hpm.2.1.length_eq
                        have hm1_ne : m₁ ≠ [] := by
                          intro h; subst h; cases hrM1
                          have h2 := hrM2.length_eq
                          have h2b : m₂.length ≤ 1 := by
                            rcases hm₂ with rfl | ⟨_, rfl, _, _⟩ <;> simp
                          simp only [List.length_nil] at hlenM; omega
                        have hm2_ne : m₂ ≠ [] := by
                          intro h; subst h; cases hrM2
                          have h1 := hrM1.length_eq
                          have h1b : m₁.length ≤ 1 := by
                            rcases hm₁ with rfl | ⟨_, rfl, _, _⟩ <;> simp
                          simp only [List.length_nil] at hlenM; omega
                        obtain ⟨b₁, rfl, _, hb1_end⟩ : ∃ b, m₁ = [b] ∧ MixedIn p b ∧
                          EndsWithS p b :=
                          hm₁.elim (fun h ↦ absurd h hm1_ne) id
                        obtain ⟨b₂, rfl, _, hb2_rev⟩ :
                            ∃ b, m₂ = [b] ∧ MixedIn p b ∧ EndsWithS p b.reverse :=
                          hm₂.elim (fun h ↦ absurd h hm2_ne) id
                        cases hrM1 with
                        | @cons a₁ _ _ _ ha₁ hnil1 =>
                          cases hnil1
                          cases hrM2 with
                          | @cons a₂ _ _ _ ha₂ hnil2 =>
                            cases hnil2
                            have hp2 : [a₁, a₂].Perm [c₁, c₂] := by simpa using hpm.2.1
                            have hcases : (a₁ = c₁ ∧ a₂ = c₂) ∨ (a₁ = c₂ ∧ a₂ = c₁) := by
                              have hmem : a₁ ∈ [c₁, c₂] := hp2.subset List.mem_cons_self
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                              rcases hmem with rfl | rfl
                              · have h2 : [a₂].Perm [c₂] := (List.perm_cons a₁).mp hp2
                                exact Or.inl ⟨rfl, (List.cons.inj (List.perm_singleton.mp h2)).1⟩
                              · have h2 : [a₂].Perm [c₁] :=
                                  (List.perm_cons a₁).mp (hp2.trans (List.Perm.swap a₁ c₁ []))
                                exact Or.inr ⟨rfl, (List.cons.inj (List.perm_singleton.mp h2)).1⟩
                            have hdp : (csE₁ ++ inner :: csE₂).Perm (inner :: es) :=
                              List.perm_middle.trans (hpm.1.cons inner)
                            have hlin : inner.Represents ([b₁] ++ fsL ++ [b₂]).flatten := by
                              rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                              · obtain ⟨ks1, hks1, hfl1⟩ := (h1rep b₁).mpr ⟨ha₁, hb1_end⟩
                                obtain ⟨ks2, hks2, hfl2⟩ :=
                                  (forall₂_reverse_partial_iff h2rep b₂).mpr ⟨ha₂, hb2_rev⟩
                                obtain ⟨ksF, hksF, hflF⟩ :=
                                  (exists_forall₂_optMkP_iff fs fsL.flatten).mpr
                                    ⟨csF', fsL, hpm.2.2, hrF, rfl⟩
                                rw [represents_mkQ_iff]
                                refine ⟨pcs ++ optMkP fs ++ p₂.reverse, ks1 ++ ksF ++ ks2,
                                  Or.inl rfl,
                                  forall₂_append_of (forall₂_append_of hks1 hksF) hks2, by
                                    simp [hfl1, hflF, hfl2]⟩
                              · obtain ⟨ks1, hks1, hfl1⟩ :=
                                  (h1rep b₂.reverse).mpr ⟨ha₂.reverse, hb2_rev⟩
                                obtain ⟨ks2, hks2, hfl2⟩ :=
                                  (forall₂_reverse_partial_iff h2rep b₁.reverse).mpr
                                    ⟨ha₁.reverse, by simpa using hb1_end⟩
                                obtain ⟨ksFr, hksFr, hflFr⟩ :=
                                  (exists_forall₂_optMkP_iff fs fsL.flatten.reverse).mpr
                                    ⟨csF'.reverse, fsL.reverse.map List.reverse,
                                      (List.reverse_perm csF').trans hpm.2.2,
                                      forall₂_reverse_rep hrF,
                                      (flatten_map_reverse_eq_reverse_flatten fsL).symm⟩
                                rw [← PQTree.represents_reverse_iff, represents_mkQ_iff]
                                refine ⟨pcs ++ optMkP fs ++ p₂.reverse, ks1 ++ ksFr ++ ks2,
                                  Or.inl rfl,
                                  forall₂_append_of (forall₂_append_of hks1 hksFr) hks2, by
                                    simp [List.reverse_append, List.append_assoc, hfl1, hflFr,
                                      hfl2]⟩
                            exact ⟨csE₁ ++ inner :: csE₂,
                              es₁ ++ ([b₁] ++ fsL ++ [b₂]).flatten :: es₂, hdp,
                              forall₂_append_of hrE1 (.cons hlin hrE2), by
                                rw [hls_eq]; simp [List.append_assoc]⟩
          | cons p₃ ps''' =>
            -- `ps.length ≥ 3`: impossible to achieve `ConsecIn`!
            refine Or.inr ⟨heq_tot, fun l hrep hcon ↦ ?_⟩
            cases hrep with
            | @pNode _ cs' ls hcp hfr =>
              have hne_ls := ne_nil_of_forall₂_rep (fun c hc ↦ hcs_can c (hcp.subset hc)) hfr
              have hlen_csP : 3 ≤ csP.length := by have := hP.length_eq; simp at this; omega
              rcases consecIn_flatten_decomp p hne_ls hcon with
                ⟨es₁, m, es₂, hls_eq, h1, h2, _⟩ |
                ⟨es₁, m₁, fsL, m₂, es₂, hls_eq, hlE1, hlE2, hlF, hm₁, hm₂⟩
              · rw [hls_eq] at hfr
                obtain ⟨c12, csE₂, hcs1, hr12, hrE2⟩ := forall₂_append_right_inv hfr
                obtain ⟨csE₁, cM, hcs2, hrE1, hrM⟩ := forall₂_append_right_inv hr12
                cases hrM with
                | @cons cm _ _ _ hcm hnilM =>
                  cases hnilM
                  have hpm_all : ((csE₁ ++ csE₂) ++ [cm] ++ []).Perm (es ++ fs ++ csP) := by
                    have ha : ((csE₁ ++ csE₂) ++ [cm] ++ []).Perm cs' := by
                      rw [hcs1, hcs2]
                      simpa [List.append_assoc] using
                        (List.Perm.refl csE₁).append (List.perm_append_comm (l₁ := csE₂) (l₂ :=
                          [cm]))
                    exact ha.trans (hcp.trans hperm.symm)
                  rcases noneIn_or_allIn_or_mixedIn p (l := m) with hm0 | hma | hmm
                  · have hpm := perm_partition_by_class
                      (by simpa using hpm_all :
                        ((csE₁ ++ csE₂ ++ [cm]) ++ [] ++ []).Perm (es ++ fs ++ csP))
                      (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                      (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩) hP_mix
                      (forall₂_append_of (forall₂_append_of hrE1 hrE2) (.cons hcm .nil)) .nil .nil
                      (fun b hb ↦ by
                        simp only [List.mem_append, List.mem_singleton] at hb
                        rcases hb with (hb | hb) | rfl
                        · exact h1 b hb
                        · exact h2 b hb
                        · exact hm0)
                      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
                    have := hpm.2.1.length_eq; simp at this; omega
                  · have hpm := perm_partition_by_class
                      (by simpa using hpm_all :
                        ((csE₁ ++ csE₂) ++ [] ++ [cm]).Perm (es ++ fs ++ csP))
                      (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                      (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩) hP_mix
                      (forall₂_append_of hrE1 hrE2) .nil (.cons hcm .nil)
                      (fun b hb ↦ by rw [List.mem_append] at hb; exact hb.elim (h1 b) (h2 b))
                      (fun _ h ↦ absurd h List.not_mem_nil)
                      (fun b hb ↦ by simp only [List.mem_singleton] at hb; subst hb; exact hma)
                    have := hpm.2.1.length_eq; simp at this; omega
                  · have hpm := perm_partition_by_class hpm_all
                      (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                      (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩) hP_mix
                      (forall₂_append_of hrE1 hrE2) (.cons hcm .nil) .nil
                      (fun b hb ↦ by rw [List.mem_append] at hb; exact hb.elim (h1 b) (h2 b))
                      (fun b hb ↦ by simp only [List.mem_singleton] at hb; subst hb; exact hmm)
                      (fun _ h ↦ absurd h List.not_mem_nil)
                    have := hpm.2.1.length_eq; simp at this; omega
              · rw [hls_eq] at hfr
                obtain ⟨c1234, csE₂, hcs1, hr1234, hrE2⟩ := forall₂_append_right_inv hfr
                obtain ⟨c123, csM₂, hcs2, hr123, hrM2⟩ := forall₂_append_right_inv hr1234
                obtain ⟨c12, csF', hcs3, hr12, hrF⟩ := forall₂_append_right_inv hr123
                obtain ⟨csE₁, csM₁, hcs4, hrE1, hrM1⟩ := forall₂_append_right_inv hr12
                have hpm_all : ((csE₁ ++ csE₂) ++ (csM₁ ++ csM₂) ++ csF').Perm (es ++ fs ++ csP)
                  := by
                  have h1 : ((csE₁ ++ csE₂) ++ (csM₁ ++ csM₂) ++ csF').Perm cs' := by
                    rw [hcs1, hcs2, hcs3, hcs4]
                    exact (perm_five_rearrange csE₁ csM₁ csF' csM₂ csE₂).symm
                  exact h1.trans (hcp.trans hperm.symm)
                have hpm := perm_partition_by_class hpm_all
                  (fun c hc ↦ ⟨(hE c hc).2.2, (hE c hc).2.1⟩)
                  (fun c hc ↦ ⟨(hF c hc).2.2.2, (hF c hc).2.2.1⟩) hP_mix
                  (forall₂_append_of hrE1 hrE2) (forall₂_append_of hrM1 hrM2) hrF
                  (fun b hb ↦ by rw [List.mem_append] at hb; exact hb.elim (hlE1 b) (hlE2 b))
                  (fun b hb ↦ by
                    rw [List.mem_append] at hb
                    rcases hb with hb | hb
                    · rcases hm₁ with rfl | ⟨x, rfl, hmx, _⟩
                      · cases hb
                      · simp only [List.mem_singleton] at hb; subst hb; exact hmx
                    · rcases hm₂ with rfl | ⟨x, rfl, hmx, _⟩
                      · cases hb
                      · simp only [List.mem_singleton] at hb; subst hb; exact hmx) hlF
                have h1 := hpm.2.1.length_eq
                have h2 := hrM1.length_eq
                have h3 := hrM2.length_eq
                have h4 : m₁.length ≤ 1 := by rcases hm₁ with rfl | ⟨_, rfl, _, _⟩ <;> simp
                have h5 : m₂.length ≤ 1 := by rcases hm₂ with rfl | ⟨_, rfl, _, _⟩ <;> simp
                simp only [List.length_append] at h1; omega

end Papers.arxiv_2502_16621
