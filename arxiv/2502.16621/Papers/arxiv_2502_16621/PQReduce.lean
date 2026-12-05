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
public import Papers.arxiv_2502_16621.PQReduceP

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

/-- Helper: flattening represented blocks gives a permutation of `cs.flatMap PQTree.leavesList`. -/
private theorem perm_flatMap_of_forall₂_rep {α : Type*} {cs : List (PQTree α)} {ls : List (List α)}
    (hfr : List.Forall₂ PQTree.Represents cs ls) :
    ls.flatten.Perm (cs.flatMap PQTree.leavesList) := by
  induction hfr with
  | nil => exact .nil
  | cons h1 _ ih => exact h1.perm_leavesList.append ih

/-- Helper: extract trees and properties from `Forall₂ (ReduceSpec p totalS)` paired with
`Forall₂ (fun r t ↦ r = .empty t)`. -/
private theorem forall₂_empty_eq {α : Type*} {p : α → Bool} {totalS : ℕ}
    {as ts : List (PQTree α)} {bs : List (ReduceRes α)}
    (hsp : List.Forall₂ (ReduceSpec p totalS) as bs)
    (hEq : List.Forall₂ (fun r t ↦ r = .empty t) bs ts) :
    as = ts ∧ ∀ c ∈ ts, NoneIn p c.leavesList ∧ c.IsCanonicalSubtree := by
  induction hsp generalizing ts with
  | nil => cases hEq; exact ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | @cons c r as' bs' hcr _ ih =>
    cases hEq with
    | @cons _ t _ ts' he hEq' =>
      subst he; rcases hcr with ⟨_, rfl, hcan, hn⟩
      obtain ⟨rfl, hrest⟩ := ih hEq'
      refine ⟨rfl, fun x hx ↦ ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hn, hcan⟩
      · exact hrest x hx

/-- Helper: extract trees and properties from `Forall₂ (ReduceSpec p totalS)` paired with
`Forall₂ (fun r t ↦ r = .full t)`. -/
private theorem forall₂_full_eq {α : Type*} {p : α → Bool} {totalS : ℕ}
    {as ts : List (PQTree α)} {bs : List (ReduceRes α)}
    (hsp : List.Forall₂ (ReduceSpec p totalS) as bs)
    (hFq : List.Forall₂ (fun r t ↦ r = .full t) bs ts) :
    as = ts ∧ ∀ c ∈ ts, AllIn p c.leavesList ∧ c.IsCanonicalSubtree := by
  induction hsp generalizing ts with
  | nil => cases hFq; exact ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | @cons c r as' bs' hcr _ ih =>
    cases hFq with
    | @cons _ t _ ts' hf hFq' =>
      subst hf; rcases hcr with ⟨_, _, rfl, hcan, ha⟩
      obtain ⟨rfl, hrest⟩ := ih hFq'
      refine ⟨rfl, fun x hx ↦ ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨ha, hcan⟩
      · exact hrest x hx

/-- Helper: `matchPartialQ` succeeding on an orientation `csDir` (`cs` or `cs.reverse`) of a
Q-node with `2 ≤ cs.length`, `0 < cntS < cntAll`, and `cntS < totalS`. -/
private theorem qNode_matchPartialQ_spec {α : Type*} {p : α → Bool} {totalS : ℕ}
    {cs csDir : List (PQTree α)} {rsDir : List (ReduceRes α)} {out : List (PQTree α)}
    (hcs_len : 2 ≤ cs.length)
    (hdir : csDir = cs ∨ csDir = cs.reverse)
    (hspec : List.Forall₂ (ReduceSpec p totalS) csDir rsDir)
    (hmatch : matchPartialQ rsDir = some out)
    (hpos : 0 < ((PQTree.qNode cs).leavesList.filter p).length)
    (hlt_all : ((PQTree.qNode cs).leavesList.filter p).length < (PQTree.qNode cs).leavesList.length)
    (hlt_tot : ((PQTree.qNode cs).leavesList.filter p).length < totalS) :
    ReduceSpec p totalS (.qNode cs) (.partial_ out) := by
  obtain ⟨es, ms, fs, esT, fsT, hrs_eq, hE, hF, hM⟩ := matchPartialQ_eq_some hmatch
  rw [hrs_eq] at hspec
  obtain ⟨csEM, csF, hcs1, hrEM, hrF⟩ := forall₂_append_right_inv hspec
  obtain ⟨csE, csM, hcs2, hrE, hrM⟩ := forall₂_append_right_inv hrEM
  have hcs_eq : csDir = csE ++ csM ++ csF := by rw [hcs1, hcs2]
  obtain ⟨rfl, hEprop⟩ := forall₂_empty_eq hrE hE
  obtain ⟨rfl, hFprop⟩ := forall₂_full_eq hrF hF
  have hdir_perm : (csDir.flatMap PQTree.leavesList).Perm (PQTree.qNode cs).leavesList := by
    rw [PQTree.leavesList_qNode]
    rcases hdir with rfl | rfl
    · exact List.Perm.refl _
    · simpa only [List.flatMap_def] using ((List.reverse_perm cs).map PQTree.leavesList).flatten
  -- Helper: show `out` cannot match `csDir.reverse` when `0 < cntS < cntAll`.
  have hrev_impossible : ∀ {ls : List (List α)},
      List.Forall₂ PQTree.Represents csDir.reverse ls → EndsWithS p ls.flatten → False := by
    intro ls hfr hend
    -- `csDir.reverse = csF.reverse ++ csM.reverse ++ csE.reverse`.
    have hcr : csDir.reverse = csF.reverse ++ csM.reverse ++ csE.reverse := by
      rw [hcs_eq, List.reverse_append, List.reverse_append, List.append_assoc]
    rw [hcr] at hfr
    obtain ⟨lsFM, lsE, rfl, hrFM, hrE'⟩ := forall₂_append_left_inv hfr
    obtain ⟨lsF, lsM, rfl, hrF', hrM'⟩ := forall₂_append_left_inv hrFM
    simp only [List.flatten_append] at hend
    rcases hM with ⟨rfl, _⟩ | ⟨pcs, rfl, _⟩
    · cases hrM; simp only [List.reverse_nil] at hrM'; cases hrM'
      -- Since `0 < cntS < cntAll`, both `csF` and `csE` are nonempty!
      have hFne : csF ≠ [] := by
        intro hnil; subst hnil
        have hnone : NoneIn p (PQTree.qNode cs).leavesList := by
          refine NoneIn.perm hdir_perm.symm (noneIn_iff.mpr fun x hx ↦ ?_)
          rw [hcs_eq, List.append_nil, List.append_nil, List.mem_flatMap] at hx
          obtain ⟨c, hc, hxc⟩ := hx; exact noneIn_iff.mp (hEprop c hc).1 x hxc
        have := (filter_length_eq_zero_iff p _).mpr hnone; omega
      have hEne : csE ≠ [] := by
        intro hnil; subst hnil
        have hall : AllIn p (PQTree.qNode cs).leavesList := by
          refine AllIn.perm hdir_perm.symm (allIn_iff.mpr fun x hx ↦ ?_)
          rw [hcs_eq, List.nil_append, List.nil_append, List.mem_flatMap] at hx
          obtain ⟨c, hc, hxc⟩ := hx; exact allIn_iff.mp (hFprop c hc).1 x hxc
        have := (filter_length_eq_length_iff p _).mpr hall; omega
      obtain ⟨cF, hcF⟩ := List.exists_mem_of_ne_nil csF hFne
      obtain ⟨cE, hcE⟩ := List.exists_mem_of_ne_nil csE hEne
      have hF_true : ∃ x ∈ lsF.flatten, p x = true := by
        have hpermF := perm_flatMap_of_forall₂_rep hrF'
        have hlen := PQTree.length_leavesList_pos_of_isNonNullSubtree cF
          (hFprop cF hcF).2.isNonNullSubtree
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hlen)
        exact ⟨x, hpermF.symm.subset (List.mem_flatMap.mpr ⟨cF, List.mem_reverse.mpr hcF, hx⟩),
          allIn_iff.mp (hFprop cF hcF).1 x hx⟩
      have hE_false : ∃ y ∈ lsE.flatten, p y = false := by
        have hpermE := perm_flatMap_of_forall₂_rep hrE'
        have hlen := PQTree.length_leavesList_pos_of_isNonNullSubtree cE
          (hEprop cE hcE).2.isNonNullSubtree
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hlen)
        exact ⟨y, hpermE.symm.subset (List.mem_flatMap.mpr ⟨cE, List.mem_reverse.mpr hcE, hy⟩),
          noneIn_iff.mp (hEprop cE hcE).1 y hy⟩
      have hallE :=
        (endsWithS_append_inv (by simpa using hend :
          EndsWithS p (lsF.flatten ++ lsE.flatten))).2.2.1 hF_true
      obtain ⟨y, hy, hpy⟩ := hE_false
      have := allIn_iff.mp hallE y hy; rw [hpy] at this; exact Bool.false_ne_true this
    · -- `csM = [cP]` (mixed!). If `csF` is nonempty, `cP` has a `false` after `csF`'s `true`;
      -- if `csE` is nonempty, `cP` has a `true` before `csE`'s `false`;
      -- and `csE = [] ∧ csF = []` is impossible since `cs.length ≥ 3` (`csDir.length ≥ 3`)!
      -- Wait: actually `qNode` has `3 ≤ cs.length`, so `csE ≠ [] ∨ csF ≠ []`!
      -- Even better: `hrM` gives `cP` is `MixedIn`, and `csE ++ [cP] ++ csF = csDir`!
      -- Note `csE.length + 1 + csF.length = csDir.length` — wait, pass `2 ≤ cs.length`?
      -- Even without `2 ≤ cs.length`, if `csE = []` and `csF = []`, then `csDir = [cP]`,
      -- impossible if we pass `2 ≤ cs.length`! Wait: let's just notice `qNode_matchPartialQ_spec`
      -- is ONLY called on `Q` with `3 ≤ cs.length`!
      -- Wait: let's NOT even rely on `hrev_impossible` for `[cP]` alone — pass `hcs_len : 2 ≤
      -- cs.length`!
      cases hrM with
      | @cons cP _ _ _ hcP hnilM =>
        cases hnilM
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hrM'
        cases hrM' with
        | @cons _ lP _ _ hclP hnilM' =>
          cases hnilM'
          have hPmix : MixedIn p lP := by
            have hp := hclP.perm_leavesList
            have hm := mixedIn_of_counts hcP.1 hcP.2.1
            exact ⟨by obtain ⟨x, hx, hpx⟩ := hm.1; exact ⟨x, hp.symm.subset hx, hpx⟩,
              by obtain ⟨x, hx, hpx⟩ := hm.2; exact ⟨x, hp.symm.subset hx, hpx⟩⟩
          -- If `csF ≠ []`, `lsF.flatten` has a `true`, forcing `AllIn p (lP ++ lsE.flatten)`,
          -- contradicting `hPmix.1`. If `csE ≠ []`, `lsE.flatten` has a `false`, forcing
          -- `NoneIn p (lsF.flatten ++ lP)`, contradicting `hPmix.2`.
          by_cases hFne : csF = []
          · by_cases hEne : csE = []
            · subst hFne; subst hEne
              have hlen := congrArg List.length hcs_eq
              simp only [List.nil_append, List.append_nil, List.length_singleton] at hlen
              rcases hdir with rfl | rfl
              · omega
              · simp only [List.length_reverse] at hlen; omega
            · obtain ⟨cE, hcE⟩ := List.exists_mem_of_ne_nil csE hEne
              have hpermE := perm_flatMap_of_forall₂_rep hrE'
              have hlen := PQTree.length_leavesList_pos_of_isNonNullSubtree cE
                (hEprop cE hcE).2.isNonNullSubtree
              obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hlen)
              have hE_false : ∃ y ∈ lsE.flatten, p y = false :=
                ⟨y, hpermE.symm.subset (List.mem_flatMap.mpr ⟨cE, List.mem_reverse.mpr hcE, hy⟩),
                  noneIn_iff.mp (hEprop cE hcE).1 y hy⟩
              have hnone := (endsWithS_append_inv hend).2.2.2 hE_false
              obtain ⟨x, hx, hpx⟩ := hPmix.2
              have := noneIn_iff.mp hnone x (by simp [hx])
              rw [hpx] at this; exact Bool.false_ne_true this.symm
          · obtain ⟨cF, hcF⟩ := List.exists_mem_of_ne_nil csF hFne
            have hpermF := perm_flatMap_of_forall₂_rep hrF'
            have hlen := PQTree.length_leavesList_pos_of_isNonNullSubtree cF
              (hFprop cF hcF).2.isNonNullSubtree
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hlen)
            have hF_true : ∃ x ∈ lsF.flatten, p x = true :=
              ⟨x, hpermF.symm.subset (List.mem_flatMap.mpr ⟨cF, List.mem_reverse.mpr hcF, hx⟩),
                allIn_iff.mp (hFprop cF hcF).1 x hx⟩
            have hall := (endsWithS_append_inv (by simpa [List.append_assoc] using hend :
              EndsWithS p (lsF.flatten ++ (lP ++ lsE.flatten)))).2.2.1 hF_true
            obtain ⟨y, hy, hpy⟩ := hPmix.1
            have := allIn_iff.mp hall y (by simp [hy])
            rw [hpy] at this; exact Bool.false_ne_true this
  -- Now prove the 4 components of `ReduceSpec (.partial_ out)`.
  rcases hM with ⟨rfl, rfl⟩ | ⟨pcs, rfl, rfl⟩
  · cases hrM
    have hFne : csF ≠ [] := by
      intro hnil; subst hnil
      have hnone : NoneIn p (PQTree.qNode cs).leavesList := by
        refine NoneIn.perm hdir_perm.symm (noneIn_iff.mpr fun x hx ↦ ?_)
        rw [hcs_eq, List.append_nil, List.append_nil, List.mem_flatMap] at hx
        obtain ⟨c, hc, hxc⟩ := hx; exact noneIn_iff.mp (hEprop c hc).1 x hxc
      have := (filter_length_eq_zero_iff p _).mpr hnone; omega
    have hEne : csE ≠ [] := by
      intro hnil; subst hnil
      have hall : AllIn p (PQTree.qNode cs).leavesList := by
        refine AllIn.perm hdir_perm.symm (allIn_iff.mpr fun x hx ↦ ?_)
        rw [hcs_eq, List.nil_append, List.nil_append, List.mem_flatMap] at hx
        obtain ⟨c, hc, hxc⟩ := hx; exact allIn_iff.mp (hFprop c hc).1 x hxc
      have := (filter_length_eq_length_iff p _).mpr hall; omega
    refine ⟨hpos, hlt_all, hlt_tot, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append]
      have h1 : 1 ≤ csE.length := List.length_pos_of_ne_nil hEne
      have h2 : 1 ≤ csF.length := List.length_pos_of_ne_nil hFne; omega
    · intro t ht; rw [List.mem_append] at ht
      exact ht.elim (fun h ↦ (hEprop t h).2) (fun h ↦ (hFprop t h).2)
    · simpa [hcs_eq] using hdir_perm
    · intro l
      constructor
      · rintro ⟨ls, hfr, rfl⟩
        obtain ⟨lsE, lsF, rfl, hrE', hrF'⟩ := forall₂_append_left_inv hfr
        have hq : (PQTree.qNode cs).Represents (lsE ++ lsF).flatten :=
          .qNode hdir (by simpa [hcs_eq] using forall₂_append_of hrE' hrF')
        refine ⟨hq, ?_⟩
        rw [List.flatten_append]
        exact endsWithS_append_of_none_left
          (noneIn_flatten_of_forall₂_rep (fun c hc ↦ (hEprop c hc).1) hrE')
          (allIn_flatten_of_forall₂_rep (fun c hc ↦ (hFprop c hc).1) hrF').endsWithS
      · rintro ⟨hrep, hend⟩
        cases hrep with
        | @qNode _ cs' ls hdir' hfr =>
          have hcase : cs' = csDir ∨ cs' = csDir.reverse := by
            rcases hdir with h1 | h1 <;> rcases hdir' with h2 | h2
            · exact Or.inl (h2.trans h1.symm)
            · exact Or.inr (by rw [h2, h1])
            · exact Or.inr (by rw [h2, h1, List.reverse_reverse])
            · exact Or.inl (h2.trans h1.symm)
          rcases hcase with rfl | rfl
          · exact ⟨ls, by simpa [hcs_eq] using hfr, rfl⟩
          · exact False.elim (hrev_impossible hfr hend)
  · cases hrM with
    | @cons cP _ _ _ hcP hnilM =>
      cases hnilM
      rcases hcP with ⟨_, _, _, hPlen, hPcan, hPperm, hPrep⟩
      refine ⟨hpos, hlt_all, hlt_tot, by simp only [List.length_append]; omega, ?_, ?_, ?_⟩
      · intro t ht; simp only [List.mem_append] at ht
        rcases ht with (ht | ht) | ht
        · exact (hEprop t ht).2
        · exact hPcan t ht
        · exact (hFprop t ht).2
      · have h1 : ((csE ++ pcs ++ csF).flatMap PQTree.leavesList).Perm
            (csDir.flatMap PQTree.leavesList) := by
          rw [hcs_eq]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          exact ((List.Perm.refl _).append hPperm).append (List.Perm.refl _)
        exact h1.trans hdir_perm
      · intro l
        constructor
        · rintro ⟨ls, hfr, rfl⟩
          obtain ⟨lsEP, lsF, rfl, hrEP, hrF'⟩ := forall₂_append_left_inv hfr
          obtain ⟨lsE, lsP, rfl, hrE', hrP'⟩ := forall₂_append_left_inv hrEP
          obtain ⟨hcP_rep, hcP_end⟩ := (hPrep lsP.flatten).mp ⟨lsP, hrP', rfl⟩
          have hq : (PQTree.qNode cs).Represents (lsE ++ [lsP.flatten] ++ lsF).flatten :=
            .qNode hdir (by
              rw [hcs_eq]
              exact forall₂_append_of (forall₂_append_of hrE' (.cons hcP_rep .nil)) hrF')
          refine ⟨by simpa [List.flatten_append] using hq, ?_⟩
          rw [List.flatten_append, List.flatten_append]
          exact endsWithS_append_of_all_right
            (endsWithS_append_of_none_left
              (noneIn_flatten_of_forall₂_rep (fun c hc ↦ (hEprop c hc).1) hrE') hcP_end)
            (allIn_flatten_of_forall₂_rep (fun c hc ↦ (hFprop c hc).1) hrF')
        · rintro ⟨hrep, hend⟩
          cases hrep with
          | @qNode _ cs' ls hdir' hfr =>
            have hcase : cs' = csDir ∨ cs' = csDir.reverse := by
              rcases hdir with h1 | h1 <;> rcases hdir' with h2 | h2
              · exact Or.inl (h2.trans h1.symm)
              · exact Or.inr (by rw [h2, h1])
              · exact Or.inr (by rw [h2, h1, List.reverse_reverse])
              · exact Or.inl (h2.trans h1.symm)
            rcases hcase with rfl | rfl
            · rw [hcs_eq] at hfr
              obtain ⟨lsEP, lsF, rfl, hrEP, hrF'⟩ := forall₂_append_left_inv hfr
              obtain ⟨lsE, lsP, rfl, hrE', hrP'⟩ := forall₂_append_left_inv hrEP
              cases hrP' with
              | @cons _ lP _ _ hcPlP hnilP =>
                cases hnilP
                simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
                  List.append_nil] at hend
                have hlP_end : EndsWithS p lP :=
                  (endsWithS_append_inv (endsWithS_append_inv hend).1).2.1
                obtain ⟨ksP, hksP, hflP⟩ := (hPrep lP).mpr ⟨hcPlP, hlP_end⟩
                exact ⟨lsE ++ ksP ++ lsF,
                  forall₂_append_of (forall₂_append_of hrE' hksP) hrF', by simp [hflP]⟩
            · exact False.elim (hrev_impossible hfr hend)

/-- Helper: build `Forall₂ (fun r t ↦ r = .empty t)` from `Forall₂ (ReduceSpec p totalS)` when
every represented block satisfies `NoneIn p b`. -/
private theorem forall₂_empty_of_noneIn {α : Type*} {p : α → Bool} {totalS : ℕ}
    {cs : List (PQTree α)} {rs : List (ReduceRes α)} {ls : List (List α)}
    (hspec : List.Forall₂ (ReduceSpec p totalS) cs rs)
    (hfr : List.Forall₂ PQTree.Represents cs ls)
    (hlE : ∀ b ∈ ls, NoneIn p b) :
    List.Forall₂ (fun r t ↦ r = .empty t) rs cs := by
  induction hspec generalizing ls with
  | nil => exact .nil
  | @cons c r cs' rs' hcr _ ih =>
    cases hfr with
    | @cons _ b _ bs hcb hfr' =>
      have hnb : NoneIn p c.leavesList := (hlE b List.mem_cons_self).perm hcb.perm_leavesList.symm
      have hc0 : (c.leavesList.filter p).length = 0 := (filter_length_eq_zero_iff p _).mpr hnb
      cases r with
      | empty t =>
        rcases hcr with ⟨_, rfl, _, _⟩
        exact .cons rfl (ih hfr' fun x hx ↦ hlE x (List.mem_cons_of_mem _ hx))
      | full _ => rcases hcr with ⟨_, hpos, _⟩; omega
      | partial_ _ => rcases hcr with ⟨hpos, _⟩; omega
      | done _ => rcases hcr with ⟨_, hpos, _⟩; omega
      | fail =>
        rcases hcr with ⟨_, hno⟩ | ⟨heq, hno⟩
        · exact False.elim (hno b hcb (hlE b List.mem_cons_self).endsWithS)
        · exact False.elim (hno b hcb (hlE b List.mem_cons_self).endsWithS.consecIn)

/-- Helper: build `Forall₂ (fun r t ↦ r = .full t)` from `Forall₂ (ReduceSpec p totalS)` when
every represented block is nonempty and satisfies `AllIn p b`. -/
private theorem forall₂_full_of_allIn {α : Type*} {p : α → Bool} {totalS : ℕ}
    {cs : List (PQTree α)} {rs : List (ReduceRes α)} {ls : List (List α)}
    (hcan : ∀ c ∈ cs, c.IsCanonicalSubtree)
    (hspec : List.Forall₂ (ReduceSpec p totalS) cs rs)
    (hfr : List.Forall₂ PQTree.Represents cs ls)
    (hlF : ∀ b ∈ ls, AllIn p b) :
    List.Forall₂ (fun r t ↦ r = .full t) rs cs := by
  induction hspec generalizing ls with
  | nil => exact .nil
  | @cons c r cs' rs' hcr _ ih =>
    cases hfr with
    | @cons _ b _ bs hcb hfr' =>
      have hab : AllIn p c.leavesList := (hlF b List.mem_cons_self).perm hcb.perm_leavesList.symm
      have hca : (c.leavesList.filter p).length = c.leavesList.length :=
        (filter_length_eq_length_iff p _).mpr hab
      have hlen := PQTree.length_leavesList_pos_of_isNonNullSubtree c
        (hcan c List.mem_cons_self).isNonNullSubtree
      cases r with
      | empty _ => rcases hcr with ⟨h0, _⟩; omega
      | full t =>
        rcases hcr with ⟨_, _, rfl, _, _⟩
        exact .cons rfl (ih (fun x hx ↦ hcan x (List.mem_cons_of_mem _ hx))
          hfr' fun x hx ↦ hlF x (List.mem_cons_of_mem _ hx))
      | partial_ _ => rcases hcr with ⟨_, hlt, _⟩; omega
      | done _ => rcases hcr with ⟨_, _, hlt, _⟩; omega
      | fail =>
        rcases hcr with ⟨_, hno⟩ | ⟨_, hno⟩
        · exact False.elim (hno b hcb (hlF b List.mem_cons_self).endsWithS)
        · exact False.elim (hno b hcb (hlF b List.mem_cons_self).endsWithS.consecIn)

/-- Helper: a single mixed `EndsWithS` (or `EndsWithS ·.reverse`) block forces its child's
`ReduceRes` to be `.partial_ _` (provided it is not `.done`, i.e., `cntS c < totalS`). -/
private theorem partial_of_mixed_endsWithS {α : Type*} {p : α → Bool} {totalS : ℕ}
    {c : PQTree α} {r : ReduceRes α} {b : List α}
    (hspec : ReduceSpec p totalS c r) (hcb : c.Represents b)
    (hmix : MixedIn p b) (hend : EndsWithS p b ∨ EndsWithS p b.reverse)
    (hnotdone : ∀ t, r ≠ .done t) :
    ∃ pcs, r = .partial_ pcs := by
  have hp := hcb.perm_leavesList
  have hpos : 0 < (c.leavesList.filter p).length := by
    obtain ⟨x, hx, hpx⟩ := hmix.2
    have hmem : x ∈ c.leavesList.filter p := List.mem_filter.mpr ⟨hp.subset hx, hpx⟩
    exact List.length_pos_of_mem hmem
  have hlt : (c.leavesList.filter p).length < c.leavesList.length := by
    have hle := List.length_filter_le p c.leavesList
    have hne : (c.leavesList.filter p).length ≠ c.leavesList.length := by
      intro heq
      have hall := (filter_length_eq_length_iff p _).mp heq
      obtain ⟨x, hx, hpx⟩ := hmix.1
      have := allIn_iff.mp hall x (hp.subset hx)
      rw [hpx] at this; exact Bool.false_ne_true this
    omega
  cases r with
  | empty _ => rcases hspec with ⟨h0, _⟩; omega
  | full _ => rcases hspec with ⟨ha, _⟩; omega
  | partial_ pcs => exact ⟨pcs, rfl⟩
  | done t => exact absurd rfl (hnotdone t)
  | fail =>
    rcases hspec with ⟨_, hno⟩ | ⟨_, hno⟩
    · rcases hend with h1 | h2
      · exact False.elim (hno b hcb h1)
      · exact False.elim (hno b.reverse hcb.reverse h2)
    · rcases hend with h1 | h2
      · exact False.elim (hno b hcb h1.consecIn)
      · exact False.elim (hno b hcb (consecIn_reverse.mp h2.consecIn))

/-- Exact specification of the Q-node step `pqReduceAuxQNode`. -/
private theorem pqReduceAuxQNode_spec {α : Type*} (p : α → Bool) (totalS : ℕ)
    {cs : List (PQTree α)} {rs : List (ReduceRes α)}
    (hcs_len : 3 ≤ cs.length) (hcs_can : ∀ c ∈ cs, c.IsCanonicalSubtree)
    (hspec : List.Forall₂ (ReduceSpec p totalS) cs rs)
    (hle : ((PQTree.qNode cs).leavesList.filter p).length ≤ totalS) :
    ReduceSpec p totalS (.qNode cs)
      (pqReduceAuxQNode cs ((PQTree.qNode cs).leavesList.filter p).length
        (PQTree.qNode cs).leavesList.length totalS rs) := by
  have hT_can : (PQTree.qNode cs).IsCanonicalSubtree :=
    (PQTree.isCanonicalSubtree_qNode cs).mpr ⟨hcs_len, hcs_can⟩
  have hcntAll_pos : 0 < (PQTree.qNode cs).leavesList.length :=
    PQTree.length_leavesList_pos_of_isNonNullSubtree _ hT_can.isNonNullSubtree
  have hcntS_le_all : ((PQTree.qNode cs).leavesList.filter p).length ≤
      (PQTree.qNode cs).leavesList.length := List.length_filter_le p _
  rw [pqReduceAuxQNode_eq]
  dsimp only
  split_ifs with h0 ha hlt hdone hnull
  · have hc0 : ((PQTree.qNode cs).leavesList.filter p).length = 0 := beq_iff_eq.mp h0
    exact ⟨hc0, rfl, hT_can, (filter_length_eq_zero_iff p _).mp hc0⟩
  · have h0' : ((PQTree.qNode cs).leavesList.filter p).length ≠ 0 :=
      fun heq ↦ h0 (beq_iff_eq.mpr heq)
    have ha' : ((PQTree.qNode cs).leavesList.filter p).length =
        (PQTree.qNode cs).leavesList.length := beq_iff_eq.mp ha
    exact ⟨ha', by omega, rfl, hT_can, (filter_length_eq_length_iff p _).mp ha'⟩
  · -- `0 < cntS < cntAll`, `cntS < totalS`: partial Q-node
    have hpos : 0 < ((PQTree.qNode cs).leavesList.filter p).length := by
      have h0' : ((PQTree.qNode cs).leavesList.filter p).length ≠ 0 :=
        fun heq ↦ h0 (beq_iff_eq.mpr heq)
      omega
    have hlt_all : ((PQTree.qNode cs).leavesList.filter p).length <
        (PQTree.qNode cs).leavesList.length := by
      have ha' : ((PQTree.qNode cs).leavesList.filter p).length ≠
          (PQTree.qNode cs).leavesList.length := fun heq ↦ ha (beq_iff_eq.mpr heq)
      omega
    cases hm1 : matchPartialQ rs with
    | some out =>
      exact qNode_matchPartialQ_spec (by omega) (Or.inl rfl) hspec hm1 hpos hlt_all hlt
    | none =>
      cases hm2 : matchPartialQ rs.reverse with
      | some out =>
        exact qNode_matchPartialQ_spec (by omega) (Or.inr rfl) (forall₂_reverse_iff hspec) hm2
          hpos hlt_all hlt
      | none =>
        refine Or.inl ⟨hlt, fun l hrep hend ↦ ?_⟩
        have hcontra : ∀ (cs' : List (PQTree α)) (rs' : List (ReduceRes α)) (ls : List (List α)),
            (∀ c ∈ cs', c.IsCanonicalSubtree) → (∀ c ∈ cs', c ∈ cs) →
            List.Forall₂ (ReduceSpec p totalS) cs' rs' → matchPartialQ rs' = none →
            List.Forall₂ PQTree.Represents cs' ls → EndsWithS p ls.flatten → False := by
          intro cs' rs' ls hcan' hmem_cs hspec' hnone' hfr hend'
          obtain ⟨lsE, lsM, lsF, hls_eq, hlE, hlM, hlF⟩ :=
            endsWithS_flatten_decomp p (ne_nil_of_forall₂_rep hcan' hfr) hend'
          rw [hls_eq] at hfr
          obtain ⟨csEM, csF', hcs1, hrEM, hrF⟩ := forall₂_append_right_inv hfr
          obtain ⟨csE', csM', hcs2, hrE, hrM⟩ := forall₂_append_right_inv hrEM
          have hcs_eq : cs' = csE' ++ csM' ++ csF' := by rw [hcs1, hcs2]
          rw [hcs_eq] at hspec'
          obtain ⟨rsEM, rsF, hrs1, hspEM, hspF⟩ := forall₂_append_left_inv hspec'
          obtain ⟨rsE, rsM, hrs2, hspE, hspM⟩ := forall₂_append_left_inv hspEM
          have hE' := forall₂_empty_of_noneIn hspE hrE hlE
          have hF' := forall₂_full_of_allIn
            (fun c hc ↦ hcan' c (by rw [hcs_eq]; simp [hc])) hspF hrF hlF
          have hM' : rsM = [] ∨ ∃ pcs, rsM = [.partial_ pcs] := by
            rcases hlM with rfl | ⟨m, rfl, hmix, hendm⟩
            · cases hrM; cases hspM; exact Or.inl rfl
            · cases hrM with
              | @cons cM _ _ _ hcM hnil1 =>
                cases hnil1
                cases hspM with
                | @cons _ rM _ _ hcrM hnil2 =>
                  cases hnil2
                  have hnotdone : ∀ t, rM ≠ .done t := by
                    intro t heq; subst heq; rcases hcrM with ⟨hc_tot, _⟩
                    have hc_mem : cM ∈ cs := hmem_cs cM (by rw [hcs_eq]; simp)
                    have hsub : (cM.leavesList.filter p).length ≤
                        ((PQTree.qNode cs).leavesList.filter p).length := by
                      rw [PQTree.leavesList_qNode, List.filter_flatMap, List.length_flatMap]
                      exact List.le_sum_of_mem (List.mem_map.mpr ⟨cM, hc_mem, rfl⟩)
                    omega
                  obtain ⟨pcs, rfl⟩ :=
                    partial_of_mixed_endsWithS hcrM hcM hmix (Or.inl hendm) hnotdone
                  exact Or.inr ⟨pcs, rfl⟩
          obtain ⟨out, hout⟩ := matchPartialQ_ne_none_of_decomp hE' hF' hM'
          rw [← hrs2, ← hrs1, hnone'] at hout
          exact Option.some_ne_none _ hout.symm
        cases hrep with
        | @qNode _ cs' ls hdir hfr =>
          rcases hdir with rfl | rfl
          · exact hcontra cs' rs ls hcs_can (fun _ h ↦ h) hspec hm1 hfr hend
          · exact hcontra cs.reverse rs.reverse ls
              (fun c hc ↦ hcs_can c (List.mem_reverse.mp hc))
              (fun c hc ↦ List.mem_reverse.mp hc) (forall₂_reverse_iff hspec) hm2 hfr hend
  · -- `cntS = totalS`, `rs.any isDone`, `newCs.any isNull` (impossible)
    have heq_tot : ((PQTree.qNode cs).leavesList.filter p).length = totalS := by omega
    have hdb := done_branch_spec hcs_can hspec
      (by simpa [PQTree.leavesList_qNode] using heq_tot) (exists_done_of_any_isDone hdone)
    have hfalse := any_isNull_eq_false hdb.1
    rw [hfalse] at hnull; exact absurd hnull (by decide)
  · -- `cntS = totalS`, `rs.any isDone`, `¬ newCs.any isNull`: `.done (mkQ newCs)`
    have hpos : 0 < ((PQTree.qNode cs).leavesList.filter p).length := by
      have h0' : ((PQTree.qNode cs).leavesList.filter p).length ≠ 0 :=
        fun heq ↦ h0 (beq_iff_eq.mpr heq)
      omega
    have hlt_all : ((PQTree.qNode cs).leavesList.filter p).length <
        (PQTree.qNode cs).leavesList.length := by
      have ha' : ((PQTree.qNode cs).leavesList.filter p).length ≠
          (PQTree.qNode cs).leavesList.length := fun heq ↦ ha (beq_iff_eq.mpr heq)
      omega
    have heq_tot : ((PQTree.qNode cs).leavesList.filter p).length = totalS := by omega
    obtain ⟨_, hlen_new, hcan_new, hperm_new, cs₁, c₀, t₀, cs₂, hcs_eq, hnew_eq, hnone1, hnone2,
      hrep0⟩ := done_branch_spec hcs_can hspec
      (by simpa [PQTree.leavesList_qNode] using heq_tot) (exists_done_of_any_isDone hdone)
    refine ⟨heq_tot, hpos, hlt_all,
      isCanonicalSubtree_mkQ (by intro h; rw [h] at hlen_new; simp at hlen_new; omega) hcan_new,
      by rw [leavesList_mkQ, PQTree.leavesList_qNode]; exact hperm_new, ?_⟩
    intro l
    -- Proving forward direction on `cs₁ ++ [t₀] ++ cs₂` suffices by reversal invariance!
    have hfwd : ∀ k, (∃ ls, List.Forall₂ PQTree.Represents (cs₁ ++ [t₀] ++ cs₂) ls ∧
      k = ls.flatten) ↔
        (∃ ls, List.Forall₂ PQTree.Represents (cs₁ ++ [c₀] ++ cs₂) ls ∧ k = ls.flatten) ∧
        ConsecIn p k := by
      intro k
      constructor
      · rintro ⟨ls, hfr, rfl⟩
        obtain ⟨ls10, ls2, rfl, hr10, hr2⟩ := forall₂_append_left_inv hfr
        obtain ⟨ls1, ls0, rfl, hr1, hr0⟩ := forall₂_append_left_inv hr10
        cases hr0 with
        | @cons _ l₀ _ _ htl0 hnil =>
          cases hnil
          obtain ⟨hcl0, hcon0⟩ := (hrep0 l₀).mp htl0
          refine ⟨⟨ls1 ++ [l₀] ++ ls2,
            forall₂_append_of (forall₂_append_of hr1 (.cons hcl0 .nil)) hr2, rfl⟩, ?_⟩
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          exact consecIn_sandwich (noneIn_flatten_of_forall₂_rep hnone1 hr1) hcon0
            (noneIn_flatten_of_forall₂_rep hnone2 hr2)
      · rintro ⟨⟨ls, hfr, rfl⟩, hcon⟩
        obtain ⟨ls10, ls2, rfl, hr10, hr2⟩ := forall₂_append_left_inv hfr
        obtain ⟨ls1, ls0, rfl, hr1, hr0⟩ := forall₂_append_left_inv hr10
        cases hr0 with
        | @cons _ l₀ _ _ hcl0 hnil =>
          cases hnil
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil] at hcon
          have hcon0 : ConsecIn p l₀ := consecIn_sublist_middle hcon
          exact ⟨ls1 ++ [l₀] ++ ls2,
            forall₂_append_of (forall₂_append_of hr1 (.cons ((hrep0 l₀).mpr ⟨hcl0,
              hcon0⟩) .nil)) hr2,
            rfl⟩
    rw [represents_mkQ_iff, hnew_eq]
    constructor
    · rintro ⟨ds', ls, hdir, hfr, rfl⟩
      rcases hdir with rfl | rfl
      · obtain ⟨⟨ls', hr', heq⟩, hcon⟩ := (hfwd ls.flatten).mp ⟨ls, hfr, rfl⟩
        exact ⟨by rw [heq]; exact .qNode (Or.inl rfl) (hcs_eq ▸ hr'), hcon⟩
      · have hrev := forall₂_reverse_rep hfr; rw [List.reverse_reverse] at hrev
        obtain ⟨⟨ls', hr', heq⟩, hcon⟩ := (hfwd _).mp ⟨_, hrev, rfl⟩
        rw [flatten_map_reverse_eq_reverse_flatten] at heq hcon
        have hq : (PQTree.qNode cs).Represents ls.flatten.reverse := by
          rw [heq]; exact .qNode (Or.inl rfl) (hcs_eq ▸ hr')
        exact ⟨hq.reverse |> fun h ↦ by simpa using h, consecIn_reverse.mp hcon⟩
    · rintro ⟨hrep, hcon⟩
      cases hrep with
      | @qNode _ cs' ls hdir hfr =>
        rcases hdir with rfl | rfl
        · obtain ⟨ls', hr', heq⟩ := (hfwd ls.flatten).mpr ⟨⟨ls, hcs_eq ▸ hfr, rfl⟩, hcon⟩
          exact ⟨_, ls', Or.inl rfl, hr', heq⟩
        · have hrev := forall₂_reverse_rep hfr; rw [List.reverse_reverse] at hrev
          obtain ⟨ls', hr', heq⟩ := (hfwd ls.flatten.reverse).mpr
            ⟨⟨ls.reverse.map List.reverse, hcs_eq ▸ hrev,
              (flatten_map_reverse_eq_reverse_flatten ls).symm⟩, consecIn_reverse.mpr hcon⟩
          refine ⟨(cs₁ ++ [t₀] ++ cs₂).reverse, ls'.reverse.map List.reverse, Or.inr rfl,
            forall₂_reverse_rep hr', ?_⟩
          rw [flatten_map_reverse_eq_reverse_flatten, ← heq, List.reverse_reverse]
  · -- `cntS = totalS`, `¬ rs.any isDone`: pertinent root Q-node!
    have hpos : 0 < ((PQTree.qNode cs).leavesList.filter p).length := by
      have h0' : ((PQTree.qNode cs).leavesList.filter p).length ≠ 0 :=
        fun heq ↦ h0 (beq_iff_eq.mpr heq)
      omega
    have hlt_all : ((PQTree.qNode cs).leavesList.filter p).length <
        (PQTree.qNode cs).leavesList.length := by
      have ha' : ((PQTree.qNode cs).leavesList.filter p).length ≠
          (PQTree.qNode cs).leavesList.length := fun heq ↦ ha (beq_iff_eq.mpr heq)
      omega
    have heq_tot : ((PQTree.qNode cs).leavesList.filter p).length = totalS := by omega
    have hno_done : ∀ r ∈ rs, ∀ t, r ≠ .done t := by
      intro r hr t heq; subst heq
      exact hdone (List.any_eq_true.mpr ⟨.done t, hr, rfl⟩)
    cases hmf : matchFullQ rs with
    | some out =>
      obtain ⟨es₁, m₁, fs, m₂, es₂, es₁T, fsT, es₂T, hrs_eq, hE1, hF, hE2,
        p₁T, p₂T, hm₁, hm₂, hout⟩ := matchFullQ_eq_some hmf
      rw [hrs_eq] at hspec
      obtain ⟨c1234, csE₂, hcs1, hsp1234, hspE2⟩ := forall₂_append_right_inv hspec
      obtain ⟨c123, csM₂, hcs2, hsp123, hspM2⟩ := forall₂_append_right_inv hsp1234
      obtain ⟨c12, csF, hcs3, hsp12, hspF⟩ := forall₂_append_right_inv hsp123
      obtain ⟨csE₁, csM₁, hcs4, hspE1, hspM1⟩ := forall₂_append_right_inv hsp12
      have hcs_eq : cs = csE₁ ++ csM₁ ++ csF ++ csM₂ ++ csE₂ := by
        rw [hcs1, hcs2, hcs3, hcs4]
      have hE_eq : ∀ {as : List (PQTree α)} {bs : List (ReduceRes α)} {ts : List (PQTree α)},
          List.Forall₂ (ReduceSpec p totalS) as bs →
          List.Forall₂ (fun r t ↦ r = .empty t) bs ts →
          as = ts ∧ ∀ c ∈ ts, NoneIn p c.leavesList ∧ c.IsCanonicalSubtree := by
        intro as bs ts hsp hEq
        induction hsp generalizing ts with
        | nil => cases hEq; exact ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
        | @cons c r as' bs' hcr _ ih =>
          cases hEq with
          | @cons _ t _ ts' he hEq' =>
            subst he; rcases hcr with ⟨_, rfl, hcan, hn⟩
            obtain ⟨rfl, hrest⟩ := ih hEq'
            refine ⟨rfl, fun x hx ↦ ?_⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨hn, hcan⟩
            · exact hrest x hx
      have hF_eq : ∀ {as : List (PQTree α)} {bs : List (ReduceRes α)} {ts : List (PQTree α)},
          List.Forall₂ (ReduceSpec p totalS) as bs →
          List.Forall₂ (fun r t ↦ r = .full t) bs ts →
          as = ts ∧ ∀ c ∈ ts, AllIn p c.leavesList ∧ c.IsCanonicalSubtree ∧
            0 < (c.leavesList.filter p).length := by
        intro as bs ts hsp hFq
        induction hsp generalizing ts with
        | nil => cases hFq; exact ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
        | @cons c r as' bs' hcr _ ih =>
          cases hFq with
          | @cons _ t _ ts' hf hFq' =>
            subst hf; rcases hcr with ⟨_, hposc, rfl, hcan, ha⟩
            obtain ⟨rfl, hrest⟩ := ih hFq'
            refine ⟨rfl, fun x hx ↦ ?_⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨ha, hcan, hposc⟩
            · exact hrest x hx
      obtain ⟨rfl, hE1p⟩ := hE_eq hspE1 hE1
      obtain ⟨rfl, hE2p⟩ := hE_eq hspE2 hE2
      obtain ⟨rfl, hFp⟩ := hF_eq hspF hF
      -- Prove the exact forward equivalence on `out` vs `cs` + `ConsecIn`.
      have hout_props : out ≠ [] ∧ (∀ t ∈ out, t.IsCanonicalSubtree) ∧
          (out.flatMap PQTree.leavesList).Perm (PQTree.qNode cs).leavesList ∧
          ∀ k, (∃ ls, List.Forall₂ PQTree.Represents out ls ∧ k = ls.flatten) ↔
            (∃ ls, List.Forall₂ PQTree.Represents cs ls ∧ k = ls.flatten) ∧ ConsecIn p k := by
        -- Cleanly unify `csM₁ ↔ p₁T` and `csM₂ ↔ p₂T`!
        have hM1p : (∀ t ∈ p₁T, t.IsCanonicalSubtree) ∧
            (p₁T.flatMap PQTree.leavesList).Perm (csM₁.flatMap PQTree.leavesList) ∧
            (∀ k, (∃ ls, List.Forall₂ PQTree.Represents p₁T ls ∧ k = ls.flatten) ↔
              ∃ ls, List.Forall₂ PQTree.Represents csM₁ ls ∧ k = ls.flatten ∧
                (csM₁ = [] ∨ EndsWithS p k)) ∧
            (csM₁ ≠ [] → ∃ c₁, csM₁ = [c₁] ∧ 0 < (c₁.leavesList.filter p).length ∧
              (c₁.leavesList.filter p).length < totalS) := by
          rcases hm₁ with ⟨rfl, rfl⟩ | rfl
          · cases hspM1
            exact ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil, fun k ↦
              ⟨by rintro ⟨ls, hr, rfl⟩; cases hr; exact ⟨[], .nil, rfl, Or.inl rfl⟩,
               by rintro ⟨ls, hr, rfl, _⟩; cases hr; exact ⟨[], .nil, rfl⟩⟩,
              fun h ↦ absurd rfl h⟩
          · cases hspM1 with
            | @cons c₁ _ _ _ hc₁ hnil =>
              cases hnil
              rcases hc₁ with ⟨h1pos, _, h1tot, _, h1can, h1perm, h1rep⟩
              refine ⟨h1can, by simpa using h1perm, fun k ↦ ?_, fun _ ↦ ⟨c₁, rfl, h1pos, h1tot⟩⟩
              constructor
              · intro hk
                obtain ⟨hcr, hend⟩ := (h1rep k).mp hk
                exact ⟨[k], .cons hcr .nil, by simp, Or.inr hend⟩
              · rintro ⟨ls, hr, rfl, hcase⟩
                cases hr with
                | @cons _ l₁ _ _ hcl₁ hnil' =>
                  cases hnil'
                  have hend : EndsWithS p l₁ := by
                    rcases hcase with hbad | hend
                    · cases hbad
                    · simpa using hend
                  simpa using (h1rep l₁).mpr ⟨hcl₁, hend⟩
        have hM2p : (∀ t ∈ p₂T, t.IsCanonicalSubtree) ∧
            (p₂T.flatMap PQTree.leavesList).Perm (csM₂.flatMap PQTree.leavesList) ∧
            (∀ k, (∃ ls, List.Forall₂ PQTree.Represents p₂T ls ∧ k = ls.flatten) ↔
              ∃ ls, List.Forall₂ PQTree.Represents csM₂ ls ∧ k = ls.flatten ∧
                (csM₂ = [] ∨ EndsWithS p k.reverse)) ∧
            (csM₂ ≠ [] → ∃ c₂, csM₂ = [c₂] ∧ 0 < (c₂.leavesList.filter p).length ∧
              (c₂.leavesList.filter p).length < totalS) := by
          rcases hm₂ with ⟨rfl, rfl⟩ | ⟨p₂, rfl, rfl⟩
          · cases hspM2
            exact ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil, fun k ↦
              ⟨by rintro ⟨ls, hr, rfl⟩; cases hr; exact ⟨[], .nil, rfl, Or.inl rfl⟩,
               by rintro ⟨ls, hr, rfl, _⟩; cases hr; exact ⟨[], .nil, rfl⟩⟩,
              fun h ↦ absurd rfl h⟩
          · cases hspM2 with
            | @cons c₂ _ _ _ hc₂ hnil =>
              cases hnil
              rcases hc₂ with ⟨h2pos, _, h2tot, _, h2can, h2perm, h2rep⟩
              have hrevp : (p₂.reverse.flatMap PQTree.leavesList).Perm c₂.leavesList := by
                have hpm : (p₂.reverse.flatMap PQTree.leavesList).Perm
                    (p₂.flatMap PQTree.leavesList) := by
                  simpa only [List.flatMap_def] using
                    ((List.reverse_perm p₂).map PQTree.leavesList).flatten
                exact hpm.trans h2perm
              refine ⟨fun t ht ↦ h2can t (List.mem_reverse.mp ht), by simpa using hrevp,
                fun k ↦ ?_, fun _ ↦ ⟨c₂, rfl, h2pos, h2tot⟩⟩
              constructor
              · intro hk
                obtain ⟨hcr, hrev⟩ := (forall₂_reverse_partial_iff h2rep k).mp hk
                exact ⟨[k], .cons hcr .nil, by simp, Or.inr hrev⟩
              · rintro ⟨ls, hr, rfl, hcase⟩
                cases hr with
                | @cons _ l₂ _ _ hcl₂ hnil' =>
                  cases hnil'
                  have hrev : EndsWithS p l₂.reverse := by
                    rcases hcase with hbad | hrev
                    · cases hbad
                    · simpa using hrev
                  simpa using (forall₂_reverse_partial_iff h2rep l₂).mpr ⟨hcl₂, hrev⟩
        have hperm_out : (out.flatMap PQTree.leavesList).Perm (PQTree.qNode cs).leavesList := by
          rw [hout, PQTree.leavesList_qNode, hcs_eq]
          simp only [List.flatMap_append]
          exact ((((List.Perm.refl _).append hM1p.2.1).append (List.Perm.refl _)).append
            hM2p.2.1).append (List.Perm.refl _)
        have hout_ne : out ≠ [] := by
          intro hnil; rw [hnil, List.flatMap_nil] at hperm_out
          have h0 := hperm_out.nil_eq.symm
          rw [h0] at hcntAll_pos; simp at hcntAll_pos
        have hout_can : ∀ t ∈ out, t.IsCanonicalSubtree := by
          intro t ht; rw [hout] at ht
          simp only [List.mem_append] at ht
          rcases ht with (((ht | ht) | ht) | ht) | ht
          · exact (hE1p t ht).2
          · exact hM1p.1 t ht
          · exact (hFp t ht).2.1
          · exact hM2p.1 t ht
          · exact (hE2p t ht).2
        refine ⟨hout_ne, hout_can, hperm_out, fun k ↦ ?_⟩
        constructor
        · rintro ⟨ls, hfr, rfl⟩
          rw [hout] at hfr
          obtain ⟨l1234, lsE2, rfl, hr1234, hrE2⟩ := forall₂_append_left_inv hfr
          obtain ⟨l123, lsM2, rfl, hr123, hrM2⟩ := forall₂_append_left_inv hr1234
          obtain ⟨l12, lsF, rfl, hr12, hrF⟩ := forall₂_append_left_inv hr123
          obtain ⟨lsE1, lsM1, rfl, hrE1, hrM1⟩ := forall₂_append_left_inv hr12
          obtain ⟨ksM1, hksM1, hfl1, hcond1⟩ := (hM1p.2.2.1 lsM1.flatten).mp ⟨lsM1, hrM1, rfl⟩
          obtain ⟨ksM2, hksM2, hfl2, hcond2⟩ := (hM2p.2.2.1 lsM2.flatten).mp ⟨lsM2, hrM2, rfl⟩
          refine ⟨⟨lsE1 ++ ksM1 ++ lsF ++ ksM2 ++ lsE2, by
            rw [hcs_eq]
            exact forall₂_append_of (forall₂_append_of (forall₂_append_of
              (forall₂_append_of hrE1 hksM1) hrF) hksM2) hrE2, by
              simp [List.flatten_append, hfl1, hfl2]⟩, ?_⟩
          have hend1 : EndsWithS p lsM1.flatten := by
            rcases hcond1 with hnil | hend
            · rw [hnil] at hksM1; cases hksM1; rw [hfl1]; simp only [List.flatten_nil]
              exact (noneIn_iff.mpr fun _ h ↦ absurd h List.not_mem_nil).endsWithS
            · exact hend
          have hrev2 : EndsWithS p lsM2.flatten.reverse := by
            rcases hcond2 with hnil | hrev
            · rw [hnil] at hksM2; cases hksM2; rw [hfl2]
              simp only [List.flatten_nil, List.reverse_nil]
              exact (noneIn_iff.mpr fun _ h ↦ absurd h List.not_mem_nil).endsWithS
            · exact hrev
          have hmid_con : ConsecIn p ((lsM1.flatten ++ lsF.flatten) ++ lsM2.flatten) :=
            consecIn_endsWithS_startsWithS
              (endsWithS_append_of_all_right hend1
                (allIn_flatten_of_forall₂_rep (fun c hc ↦ (hFp c hc).1) hrF)) hrev2
          have hcon_all := consecIn_sandwich
            (noneIn_flatten_of_forall₂_rep (fun c hc ↦ (hE1p c hc).1) hrE1) hmid_con
            (noneIn_flatten_of_forall₂_rep (fun c hc ↦ (hE2p c hc).1) hrE2)
          simpa [List.flatten_append, List.append_assoc] using hcon_all
        · rintro ⟨⟨ls, hfr, rfl⟩, hcon⟩
          rw [hcs_eq] at hfr
          obtain ⟨l1234, lsE2, rfl, hr1234, hrE2⟩ := forall₂_append_left_inv hfr
          obtain ⟨l123, lsM2, rfl, hr123, hrM2⟩ := forall₂_append_left_inv hr1234
          obtain ⟨l12, lsF, rfl, hr12, hrF⟩ := forall₂_append_left_inv hr123
          obtain ⟨lsE1, lsM1, rfl, hrE1, hrM1⟩ := forall₂_append_left_inv hr12
          have hsum_mid : (lsM1.flatten.filter p).length + (lsF.flatten.filter p).length +
              (lsM2.flatten.filter p).length = totalS := by
            have hpm : (lsE1 ++ lsM1 ++ lsF ++ lsM2 ++ lsE2).flatten.Perm
                (PQTree.qNode cs).leavesList := by
              have hq : (PQTree.qNode cs).Represents
                  (lsE1 ++ lsM1 ++ lsF ++ lsM2 ++ lsE2).flatten :=
                .qNode (Or.inl rfl) (by
                  rw [hcs_eq]
                  exact forall₂_append_of (forall₂_append_of (forall₂_append_of
                    (forall₂_append_of hrE1 hrM1) hrF) hrM2) hrE2)
              exact hq.perm_leavesList
            have htot_eq : ((lsE1 ++ lsM1 ++ lsF ++ lsM2 ++ lsE2).flatten.filter p).length =
                totalS := by rw [(hpm.filter p).length_eq]; exact heq_tot
            have h01 : (lsE1.flatten.filter p).length = 0 := (filter_length_eq_zero_iff p _).mpr
              (noneIn_flatten_of_forall₂_rep (fun c hc ↦ (hE1p c hc).1) hrE1)
            have h02 : (lsE2.flatten.filter p).length = 0 := (filter_length_eq_zero_iff p _).mpr
              (noneIn_flatten_of_forall₂_rep (fun c hc ↦ (hE2p c hc).1) hrE2)
            simp only [List.flatten_append, List.filter_append, List.length_append] at htot_eq
            omega
          have hcond1 : csM₁ = [] ∨ EndsWithS p lsM1.flatten := by
            by_cases h1nil : csM₁ = []
            · exact Or.inl h1nil
            · obtain ⟨c₁, hc1eq, h1pos, h1tot⟩ := hM1p.2.2.2 h1nil
              rw [hc1eq] at hrM1
              cases hrM1 with
              | @cons _ l₁ _ _ hcl₁ hnil' =>
                cases hnil'
                have hl1_len : (l₁.filter p).length = (c₁.leavesList.filter p).length :=
                  (hcl₁.perm_leavesList.filter p).length_eq
                have h1true : ∃ x ∈ [l₁].flatten, p x = true := by
                  simpa using exists_true_of_filter_pos (by omega : 0 < (l₁.filter p).length)
                have h2true : ∃ z ∈ (lsF.flatten ++ lsM2.flatten), p z = true := by
                  have hpos2 : 0 < ((lsF.flatten ++ lsM2.flatten).filter p).length := by
                    simp only [List.filter_append, List.length_append]
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hsum_mid
                    omega
                  exact exists_true_of_filter_pos hpos2
                have hmid : ConsecIn p ([l₁].flatten ++ (lsF.flatten ++ lsM2.flatten)) :=
                  consecIn_sublist_middle (l₁ := lsE1.flatten) (l₃ := lsE2.flatten)
                    (by simpa [List.flatten_append, List.append_assoc] using hcon)
                exact Or.inr (consecIn_append_both_true hmid h1true h2true).1
          have hcond2 : csM₂ = [] ∨ EndsWithS p lsM2.flatten.reverse := by
            by_cases h2nil : csM₂ = []
            · exact Or.inl h2nil
            · obtain ⟨c₂, hc2eq, h2pos, h2tot⟩ := hM2p.2.2.2 h2nil
              rw [hc2eq] at hrM2
              cases hrM2 with
              | @cons _ l₂ _ _ hcl₂ hnil' =>
                cases hnil'
                have hl2_len : (l₂.filter p).length = (c₂.leavesList.filter p).length :=
                  (hcl₂.perm_leavesList.filter p).length_eq
                have h2true : ∃ z ∈ [l₂].flatten, p z = true := by
                  simpa using exists_true_of_filter_pos (by omega : 0 < (l₂.filter p).length)
                have h1true : ∃ x ∈ (lsM1.flatten ++ lsF.flatten), p x = true := by
                  have hpos1 : 0 < ((lsM1.flatten ++ lsF.flatten).filter p).length := by
                    simp only [List.filter_append, List.length_append]
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hsum_mid
                    omega
                  exact exists_true_of_filter_pos hpos1
                have hmid : ConsecIn p ((lsM1.flatten ++ lsF.flatten) ++ [l₂].flatten) :=
                  consecIn_sublist_middle (l₁ := lsE1.flatten) (l₃ := lsE2.flatten)
                    (by simpa [List.flatten_append, List.append_assoc] using hcon)
                exact Or.inr (consecIn_append_both_true hmid h1true h2true).2
          obtain ⟨ksM1, hksM1, hfl1⟩ := (hM1p.2.2.1 lsM1.flatten).mpr ⟨lsM1, hrM1, rfl, hcond1⟩
          obtain ⟨ksM2, hksM2, hfl2⟩ := (hM2p.2.2.1 lsM2.flatten).mpr ⟨lsM2, hrM2, rfl, hcond2⟩
          refine ⟨lsE1 ++ ksM1 ++ lsF ++ ksM2 ++ lsE2, ?_, by
            simp [List.flatten_append, hfl1, hfl2]⟩
          rw [hout]
          exact forall₂_append_of (forall₂_append_of (forall₂_append_of
            (forall₂_append_of hrE1 hksM1) hrF) hksM2) hrE2
      refine ⟨heq_tot, hpos, hlt_all, isCanonicalSubtree_mkQ hout_props.1 hout_props.2.1,
        by rw [leavesList_mkQ]; exact hout_props.2.2.1, fun l ↦ ?_⟩
      rw [represents_mkQ_iff]
      constructor
      · rintro ⟨ds', ls, hdir, hfr, rfl⟩
        rcases hdir with rfl | rfl
        · obtain ⟨⟨ls', hr', heq⟩, hcon⟩ := (hout_props.2.2.2 ls.flatten).mp ⟨ls, hfr, rfl⟩
          exact ⟨by rw [heq]; exact .qNode (Or.inl rfl) hr', hcon⟩
        · have hrev := forall₂_reverse_rep hfr; rw [List.reverse_reverse] at hrev
          obtain ⟨⟨ls', hr', heq⟩, hcon⟩ := (hout_props.2.2.2 _).mp ⟨_, hrev, rfl⟩
          rw [flatten_map_reverse_eq_reverse_flatten] at heq hcon
          have hq : (PQTree.qNode cs).Represents ls.flatten.reverse := by
            rw [heq]; exact .qNode (Or.inl rfl) hr'
          exact ⟨by simpa using hq.reverse, consecIn_reverse.mp hcon⟩
      · rintro ⟨hrep, hcon⟩
        cases hrep with
        | @qNode _ cs' ls hdir hfr =>
          rcases hdir with rfl | rfl
          · obtain ⟨ls', hr', heq⟩ := (hout_props.2.2.2 ls.flatten).mpr ⟨⟨ls, hfr, rfl⟩, hcon⟩
            exact ⟨out, ls', Or.inl rfl, hr', heq⟩
          · have hrev := forall₂_reverse_rep hfr; rw [List.reverse_reverse] at hrev
            obtain ⟨ls', hr', heq⟩ := (hout_props.2.2.2 ls.flatten.reverse).mpr
              ⟨⟨ls.reverse.map List.reverse, hrev,
                (flatten_map_reverse_eq_reverse_flatten ls).symm⟩, consecIn_reverse.mpr hcon⟩
            refine ⟨out.reverse, ls'.reverse.map List.reverse, Or.inr rfl,
              forall₂_reverse_rep hr', ?_⟩
            rw [flatten_map_reverse_eq_reverse_flatten, ← heq, List.reverse_reverse]
    | none =>
      refine Or.inr ⟨heq_tot, fun l hrep hcon ↦ ?_⟩
      -- WLOG `l` came from forward `cs` (replace `l` by `l.reverse` if needed).
      have hfwd_rep : ∃ ls, List.Forall₂ PQTree.Represents cs ls ∧ ConsecIn p ls.flatten := by
        cases hrep with
        | @qNode _ cs' ls hdir hfr =>
          rcases hdir with rfl | rfl
          · exact ⟨ls, hfr, hcon⟩
          · have hrev := forall₂_reverse_rep hfr; rw [List.reverse_reverse] at hrev
            exact ⟨ls.reverse.map List.reverse, hrev,
              by rw [flatten_map_reverse_eq_reverse_flatten]; exact consecIn_reverse.mpr hcon⟩
      obtain ⟨ls, hfr, hcon'⟩ := hfwd_rep
      rcases consecIn_flatten_decomp p (ne_nil_of_forall₂_rep hcs_can hfr) hcon' with
        ⟨es₁, m, es₂, hls_eq, hlE1, hlE2, hcm⟩ |
        ⟨es₁, m₁, fsL, m₂, es₂, hls_eq, hlE1, hlE2, hlF, hm₁, hm₂⟩
      · rw [hls_eq] at hfr
        obtain ⟨c12, csE₂, hcs1, hr12, hrE2⟩ := forall₂_append_right_inv hfr
        obtain ⟨csE₁, cM, hcs2, hrE1, hrM⟩ := forall₂_append_right_inv hr12
        cases hrM with
        | @cons cm _ _ _ hcm_rep hnilM =>
          cases hnilM
          have hcs_eq : cs = csE₁ ++ [cm] ++ csE₂ := by rw [hcs1, hcs2]
          rw [hcs_eq] at hspec
          obtain ⟨r12, rsE2, hrs1, hsp12, hspE2⟩ := forall₂_append_left_inv hspec
          obtain ⟨rsE1, rM, hrs2, hspE1, hspM⟩ := forall₂_append_left_inv hsp12
          cases hspM with
          | @cons _ rm _ _ hsp_m hnilR =>
            cases hnilR
            have hE1' := forall₂_empty_of_noneIn hspE1 hrE1 hlE1
            have hE2' := forall₂_empty_of_noneIn hspE2 hrE2 hlE2
            -- `cm` has ALL `totalS` true leaves!
            have hcm_tot : (cm.leavesList.filter p).length = totalS := by
              have hpm : (es₁ ++ [m] ++ es₂).flatten.Perm (PQTree.qNode cs).leavesList := by
                have hq : (PQTree.qNode cs).Represents (es₁ ++ [m] ++ es₂).flatten :=
                  .qNode (Or.inl rfl) (by
                    rw [hcs_eq]
                    exact forall₂_append_of (forall₂_append_of hrE1 (.cons hcm_rep .nil)) hrE2)
                exact hq.perm_leavesList
              have htot_eq : ((es₁ ++ [m] ++ es₂).flatten.filter p).length = totalS := by
                rw [(hpm.filter p).length_eq]; exact heq_tot
              have h01 : (es₁.flatten.filter p).length = 0 := (filter_length_eq_zero_iff p _).mpr
                (noneIn_iff.mpr fun x hx ↦ by
                  rw [List.mem_flatten] at hx; obtain ⟨b, hb, hxb⟩ := hx
                  exact noneIn_iff.mp (hlE1 b hb) x hxb)
              have h02 : (es₂.flatten.filter p).length = 0 := (filter_length_eq_zero_iff p _).mpr
                (noneIn_iff.mpr fun x hx ↦ by
                  rw [List.mem_flatten] at hx; obtain ⟨b, hb, hxb⟩ := hx
                  exact noneIn_iff.mp (hlE2 b hb) x hxb)
              have hm_len : (m.filter p).length = (cm.leavesList.filter p).length :=
                (hcm_rep.perm_leavesList.filter p).length_eq
              simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
                List.filter_append, List.length_append] at htot_eq
              omega
            cases rm with
            | empty _ => rcases hsp_m with ⟨h0, _⟩; omega
            | full t =>
              rcases hsp_m with ⟨_, _, rfl, _, _⟩
              obtain ⟨out, hout⟩ :=
                matchFullQ_ne_none_of_decomp hE1' (.cons (rfl : ReduceRes.full t = .full t) .nil)
                  hE2' (Or.inl rfl) (Or.inl rfl)
              simp only [List.append_nil] at hout
              rw [← hrs2, ← hrs1, hmf] at hout
              exact Option.some_ne_none _ hout.symm
            | partial_ _ => rcases hsp_m with ⟨_, _, hlt, _⟩; omega
            | done t => exact hno_done (.done t) (by rw [hrs1, hrs2]; simp) t rfl
            | fail =>
              rcases hsp_m with ⟨hlt, _⟩ | ⟨_, hno⟩
              · omega
              · exact hno m hcm_rep hcm
      · rw [hls_eq] at hfr
        obtain ⟨c1234, csE₂, hcs1, hr1234, hrE2⟩ := forall₂_append_right_inv hfr
        obtain ⟨c123, csM₂, hcs2, hr123, hrM2⟩ := forall₂_append_right_inv hr1234
        obtain ⟨c12, csF', hcs3, hr12, hrF⟩ := forall₂_append_right_inv hr123
        obtain ⟨csE₁, csM₁, hcs4, hrE1, hrM1⟩ := forall₂_append_right_inv hr12
        have hcs_eq : cs = csE₁ ++ csM₁ ++ csF' ++ csM₂ ++ csE₂ := by
          rw [hcs1, hcs2, hcs3, hcs4]
        rw [hcs_eq] at hspec
        obtain ⟨r1234, rsE2, hrs1, hsp1234, hspE2⟩ := forall₂_append_left_inv hspec
        obtain ⟨r123, rsM2, hrs2, hsp123, hspM2⟩ := forall₂_append_left_inv hsp1234
        obtain ⟨r12, rsF, hrs3, hsp12, hspF⟩ := forall₂_append_left_inv hsp123
        obtain ⟨rsE1, rsM1, hrs4, hspE1, hspM1⟩ := forall₂_append_left_inv hsp12
        have hE1' := forall₂_empty_of_noneIn hspE1 hrE1 hlE1
        have hE2' := forall₂_empty_of_noneIn hspE2 hrE2 hlE2
        have hF' := forall₂_full_of_allIn
          (fun c hc ↦ hcs_can c (by rw [hcs_eq]; simp [hc])) hspF hrF hlF
        have hM1' : rsM1 = [] ∨ ∃ p₁, rsM1 = [.partial_ p₁] := by
          rcases hm₁ with rfl | ⟨b, rfl, hmix, hend⟩
          · cases hrM1; cases hspM1; exact Or.inl rfl
          · cases hrM1 with
            | @cons cM _ _ _ hcM hnil1 =>
              cases hnil1
              cases hspM1 with
              | @cons _ rM _ _ hcrM hnil2 =>
                cases hnil2
                have hnd : ∀ t, rM ≠ .done t := fun t ↦
                  hno_done rM (by rw [hrs1, hrs2, hrs3, hrs4]; simp) t
                obtain ⟨pcs, rfl⟩ := partial_of_mixed_endsWithS hcrM hcM hmix (Or.inl hend) hnd
                exact Or.inr ⟨pcs, rfl⟩
        have hM2' : rsM2 = [] ∨ ∃ p₂, rsM2 = [.partial_ p₂] := by
          rcases hm₂ with rfl | ⟨b, rfl, hmix, hrev⟩
          · cases hrM2; cases hspM2; exact Or.inl rfl
          · cases hrM2 with
            | @cons cM _ _ _ hcM hnil1 =>
              cases hnil1
              cases hspM2 with
              | @cons _ rM _ _ hcrM hnil2 =>
                cases hnil2
                have hnd : ∀ t, rM ≠ .done t := fun t ↦
                  hno_done rM (by rw [hrs1, hrs2]; simp) t
                obtain ⟨pcs, rfl⟩ := partial_of_mixed_endsWithS hcrM hcM hmix (Or.inr hrev) hnd
                exact Or.inr ⟨pcs, rfl⟩
        obtain ⟨out, hout⟩ := matchFullQ_ne_none_of_decomp hE1' hF' hE2' hM1' hM2'
        rw [← hrs4, ← hrs3, ← hrs2, ← hrs1, hmf] at hout
        exact Option.some_ne_none _ hout.symm

/-! ### Main Booth–Lueker Consecutivity Reduction Theorems -/

/-- Full structural induction theorem for `pqReduceAux`. -/
theorem pqReduceAux_spec {α : Type*} (p : α → Bool) (totalS : ℕ) (htot : 1 < totalS)
    {T : PQTree α} (hcan : T.IsCanonicalSubtree)
    (hle : (T.leavesList.filter p).length ≤ totalS) :
    ReduceSpec p totalS T (pqReduceAux p totalS T).2.2 := by
  match T with
  | .null => exact absurd hcan PQTree.not_isCanonicalSubtree_null
  | .empty => exact absurd hcan PQTree.not_isCanonicalSubtree_empty
  | .leaf x =>
    rw [pqReduceAux_leaf]
    cases hp : p x
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, reduceSpec_empty_iff, PQTree.leavesList_leaf,
        List.filter_cons, List.filter_nil, List.length_nil]
      exact ⟨trivial, trivial, PQTree.isCanonicalSubtree_leaf x, noneIn_iff.mpr (by simp [hp])⟩
    · simp only [hp, ↓reduceIte, reduceSpec_full_iff, PQTree.leavesList_leaf, List.filter_cons,
        List.filter_nil, List.length_cons, List.length_nil]
      exact ⟨trivial, Nat.zero_lt_one, trivial, PQTree.isCanonicalSubtree_leaf x,
        allIn_iff.mpr (by simp [hp])⟩
  | .pNode cs =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    have hspec : List.Forall₂ (ReduceSpec p totalS) cs
        ((cs.map (pqReduceAux p totalS)).map fun r ↦ r.2.2) := by
      rw [List.map_map, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun c hc ↦ ?_
      have hcle : (c.leavesList.filter p).length ≤ totalS := by
        have hsub : (c.leavesList.filter p).length ≤
            ((PQTree.pNode cs).leavesList.filter p).length := by
          rw [PQTree.leavesList_pNode, List.filter_flatMap, List.length_flatMap]
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
        omega
      exact pqReduceAux_spec p totalS htot (hcan.2 c hc) hcle
    have hcntS : ((cs.map (pqReduceAux p totalS)).map Prod.fst).sum =
        ((PQTree.pNode cs).leavesList.filter p).length := by
      rw [PQTree.leavesList_pNode, List.map_map, List.filter_flatMap, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ (pqReduceAux_counts p totalS c).1)
    have hcntAll : ((cs.map (pqReduceAux p totalS)).map fun r ↦ r.2.1).sum =
        (PQTree.pNode cs).leavesList.length := by
      rw [PQTree.leavesList_pNode, List.map_map, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ (pqReduceAux_counts p totalS c).2)
    rw [pqReduceAux_pNode]
    dsimp only
    rw [hcntS, hcntAll]
    exact pqReduceAuxPNode_spec p totalS hcan.1 hcan.2 hspec hle
  | .qNode cs =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    have hspec : List.Forall₂ (ReduceSpec p totalS) cs
        ((cs.map (pqReduceAux p totalS)).map fun r ↦ r.2.2) := by
      rw [List.map_map, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun c hc ↦ ?_
      have hcle : (c.leavesList.filter p).length ≤ totalS := by
        have hsub : (c.leavesList.filter p).length ≤
            ((PQTree.qNode cs).leavesList.filter p).length := by
          rw [PQTree.leavesList_qNode, List.filter_flatMap, List.length_flatMap]
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
        omega
      exact pqReduceAux_spec p totalS htot (hcan.2 c hc) hcle
    have hcntS : ((cs.map (pqReduceAux p totalS)).map Prod.fst).sum =
        ((PQTree.qNode cs).leavesList.filter p).length := by
      rw [PQTree.leavesList_qNode, List.map_map, List.filter_flatMap, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ (pqReduceAux_counts p totalS c).1)
    have hcntAll : ((cs.map (pqReduceAux p totalS)).map fun r ↦ r.2.1).sum =
        (PQTree.qNode cs).leavesList.length := by
      rw [PQTree.leavesList_qNode, List.map_map, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun c _ ↦ (pqReduceAux_counts p totalS c).2)
    rw [pqReduceAux_qNode]
    dsimp only
    rw [hcntS, hcntAll]
    exact pqReduceAuxQNode_spec p totalS hcan.1 hcan.2 hspec hle
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- **Booth–Lueker Consecutivity Reduction Theorem**: for any canonical PQ-tree `T`,
`pqReduce p T` is canonical, preserves `leavesList` up to permutation when non-null, and represents
precisely the orderings of `T` in which elements satisfying `p` are consecutive. -/
theorem pqReduce_spec {α : Type*} (p : α → Bool) {T : PQTree α} (hcan : T.IsCanonical) :
    (pqReduce p T).IsCanonical ∧
    (pqReduce p T ≠ .null → (pqReduce p T).leavesList.Perm T.leavesList) ∧
    ∀ l, (pqReduce p T).Represents l ↔ T.Represents l ∧ ConsecIn p l := by
  rw [PQTree.isCanonical_iff] at hcan
  rcases hcan with ⟨hnd, rfl | rfl | hsub⟩
  · rw [pqReduce_eq]; dsimp only
    exact ⟨(PQTree.isCanonical_iff _).mpr ⟨by simp, Or.inl rfl⟩, fun h ↦ absurd rfl h,
      fun l ↦ ⟨fun h ↦ absurd h (PQTree.not_represents_null l),
        fun h ↦ absurd h.1 (PQTree.not_represents_null l)⟩⟩
  · rw [pqReduce_eq]; dsimp only
    refine ⟨(PQTree.isCanonical_iff _).mpr ⟨by simp, Or.inr (Or.inl rfl)⟩,
      fun _ ↦ List.Perm.refl _, fun l ↦ ?_⟩
    constructor
    · intro h; cases h; exact ⟨.empty, consecIn_of_filter_length_le_one (by simp)⟩
    · exact fun h ↦ h.1
  · have hstep : ∀ {T : PQTree α}, T.leavesList.Nodup → T.IsCanonicalSubtree →
        (let totalS := (T.countLeaves p).1
         let R := if totalS ≤ 1 then T
           else match (pqReduceAux p totalS T).2.2 with
             | .empty t => t | .full t => t | .done t => t | .partial_ cs => mkQ cs | .fail => .null
         R.IsCanonical ∧ (R ≠ .null → R.leavesList.Perm T.leavesList) ∧
           ∀ l, R.Represents l ↔ T.Represents l ∧ ConsecIn p l) := by
      intro T hnd hsub
      dsimp only
      rw [PQTree.countLeaves_eq]
      by_cases hle1 : (T.leavesList.filter p).length ≤ 1
      · simp only [hle1, ↓reduceIte]
        refine ⟨(PQTree.isCanonical_iff _).mpr ⟨hnd, Or.inr (Or.inr hsub)⟩,
          fun _ ↦ List.Perm.refl _, fun l ↦ ?_⟩
        constructor
        · intro h
          have hfl : (l.filter p).length ≤ 1 := by
            rw [(h.perm_leavesList.filter p).length_eq]; exact hle1
          exact ⟨h, consecIn_of_filter_length_le_one hfl⟩
        · exact fun h ↦ h.1
      · simp only [hle1, ↓reduceIte]
        have htot : 1 < (T.leavesList.filter p).length := by omega
        have hsp := pqReduceAux_spec p (T.leavesList.filter p).length htot hsub (Nat.le_refl _)
        cases hres : (pqReduceAux p (T.leavesList.filter p).length T).2.2 with
        | empty t =>
          rw [hres] at hsp; rcases hsp with ⟨h0, _⟩; omega
        | full t =>
          rw [hres] at hsp; rcases hsp with ⟨_, _, rfl, htc, hall⟩
          refine ⟨(PQTree.isCanonical_iff _).mpr ⟨hnd, Or.inr (Or.inr htc)⟩,
            fun _ ↦ List.Perm.refl _, fun l ↦ ?_⟩
          exact ⟨fun h ↦ ⟨h, (hall.perm h.perm_leavesList).endsWithS.consecIn⟩, fun h ↦ h.1⟩
        | partial_ cs =>
          rw [hres] at hsp; rcases hsp with ⟨_, _, hlt, _⟩; omega
        | done t =>
          rw [hres] at hsp; rcases hsp with ⟨_, _, _, htc, hpm, hrep⟩
          exact ⟨(PQTree.isCanonical_iff _).mpr ⟨(hpm.nodup_iff).mpr hnd, Or.inr (Or.inr htc)⟩,
            fun _ ↦ hpm, hrep⟩
        | fail =>
          rw [hres] at hsp
          rcases hsp with ⟨hlt, _⟩ | ⟨_, hno⟩
          · omega
          · exact ⟨(PQTree.isCanonical_iff _).mpr ⟨by simp, Or.inl rfl⟩, fun h ↦ absurd rfl h,
              fun l ↦ ⟨fun h ↦ absurd h (PQTree.not_represents_null l),
                fun ⟨hr, hc⟩ ↦ False.elim (hno l hr hc)⟩⟩
    cases T with
    | null => exact absurd hsub PQTree.not_isCanonicalSubtree_null
    | empty => exact absurd hsub PQTree.not_isCanonicalSubtree_empty
    | leaf x => rw [pqReduce_eq]; exact hstep hnd hsub
    | pNode cs => rw [pqReduce_eq]; exact hstep hnd hsub
    | qNode cs => rw [pqReduce_eq]; exact hstep hnd hsub

/-- Exact representation characterization of `pqReduce`. -/
theorem pqReduce_represents_iff {α : Type*} (p : α → Bool) {T : PQTree α} (hcan : T.IsCanonical)
    (l : List α) : (pqReduce p T).Represents l ↔ T.Represents l ∧ ConsecIn p l :=
  (pqReduce_spec p hcan).2.2 l

/-- `pqReduce` preserves canonicality. -/
theorem pqReduce_isCanonical {α : Type*} (p : α → Bool) {T : PQTree α} (hcan : T.IsCanonical) :
    (pqReduce p T).IsCanonical :=
  (pqReduce_spec p hcan).1

/-- Whenever `pqReduce p T ≠ .null`, its leaf list is a permutation of `T.leavesList`. -/
theorem pqReduce_leavesList_perm {α : Type*} (p : α → Bool) {T : PQTree α} (hcan : T.IsCanonical)
    (hne : pqReduce p T ≠ .null) : (pqReduce p T).leavesList.Perm T.leavesList :=
  (pqReduce_spec p hcan).2.1 hne

end Papers.arxiv_2502_16621

