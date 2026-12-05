module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.RegularThreeLinStage1

import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): Linearity, Completeness, and Soundness of Stage 1

This module proves pairwise intersection `≤ 1`, exact completeness, and expander-mixing soundness
for `expanderRegularize` (Stage 1 of Theorem 3.1 of Khot–Minzer–Safra, `toc-v021a010`).

## Main results

* `Papers.«toc-v021a010».inter_le_one_expanderRegularize`.
* `Papers.«toc-v021a010».expanderRegularize_completeness`.
* `Papers.«toc-v021a010».expanderRegularize_soundness`.
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.RotationMap
open scoped BigOperators

theorem inter_le_one_expanderRegularize (F : CSP Bool ℕ) :
    ∀ i j : Fin (expanderRegularize F).length, i ≠ j →
      (((expanderRegularize F).get i).scope.toFinset ∩
        ((expanderRegularize F).get j).scope.toFinset).card ≤ 1 := by
  -- Use a clean helper: for any `c₁, c₂` at distinct indices of `stage1Orig ++ stage1Cycles ++
  -- stage1Expanders`:
  -- Tag each list item with its origin `(section, v, u, d, slot)` and prove `get` uniqueness!
  let tagList : List (Constraint Bool ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
    (stage1Orig F).zipIdx.map (fun p => (p.1, (0, p.2, 0, 0, 0))) ++
    (F.distinctVars.flatMap fun v =>
      (List.range (varOccs F v).length).flatMap fun u =>
        expLabels.flatMap fun d =>
          let t := expLabelIdx d
          let t' := (t + 1) % expDegree
          (eqGadget (occVar v u t) (occVar v u t')
            (cycVar v u t 0) (cycVar v u t 1) (cycVar v u t 2)
            (cycVar v u t 3) (cycVar v u t 4)).zipIdx.map fun p => (p.1, (1, v, u, t, p.2))) ++
    (F.distinctVars.flatMap fun v =>
      let dv := (varOccs F v).length
      (List.range dv).flatMap fun u =>
        expLabels.flatMap fun d =>
          let t := expLabelIdx d
          let res := arithmeticExpanderRotate (dv, u, d)
          let u' := res.1
          let t' := expLabelIdx res.2
          (if decide (u < u' ∨ (u = u' ∧ t < t')) then
            eqGadget (occVar v u t) (occVar v u' t')
              (expVar v u t 0) (expVar v u t 1) (expVar v u t 2)
              (expVar v u t 3) (expVar v u t 4)
          else []).zipIdx.map fun p => (p.1, (2, v, u, t, p.2)))
  have hmap_fst : tagList.map Prod.fst = expanderRegularize F := by
    simp only [tagList, expanderRegularize_eq, stage1Cycles_eq, stage1Expanders_eq, List.map_append,
      List.map_flatMap, List.map_map, Function.comp_def]
    have hzip_fst {α : Type} (l : List α) : l.zipIdx.map Prod.fst = l := by
      have : ∀ (l : List α) (n : ℕ), (l.zipIdx n).map Prod.fst = l := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a t ih => intro n; simp [List.zipIdx_cons, ih]
      exact this l 0
    simp only [hzip_fst]
  have hnod_snd : (tagList.map Prod.snd).Nodup := by
    simp only [tagList, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.nodup_map_iff_inj_on (nodup_zipIdx _)]
      intro ⟨c₁, i₁⟩ h1 ⟨c₂, i₂⟩ h2 heq
      have hi : i₁ = i₂ := congrArg (fun x => x.2.1) heq
      subst hi
      obtain ⟨h1', rfl⟩ := mem_zipIdx_iff.1 h1
      obtain ⟨h2', rfl⟩ := mem_zipIdx_iff.1 h2
      rfl
    · rw [List.nodup_flatMap]
      refine ⟨fun v _ => ?_, (distinctVars_nodup F).imp fun {v₁ v₂} hne x h1 h2 => by
        simp only [List.mem_flatMap, List.mem_map] at h1 h2
        obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, heq⟩ := h2
        exact hne (congrArg (fun p => p.2.1) heq).symm⟩
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => ?_, List.nodup_range.imp fun {u₁ u₂} hne x h1 h2 => by
        simp only [List.mem_flatMap, List.mem_map] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, heq⟩ := h2
        exact hne (congrArg (fun p => p.2.2.1) heq).symm⟩
      rw [List.nodup_flatMap]
      refine ⟨fun d _ => ?_, expLabels_nodup.imp fun {d₁ d₂} hne x h1 h2 => by
        simp only [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
        exact hne (expLabelIdx_injective (congrArg (fun p => p.2.2.2.1) heq).symm)⟩
      rw [List.nodup_map_iff_inj_on (nodup_zipIdx _)]
      intro ⟨c₁, s₁⟩ h1 ⟨c₂, s₂⟩ h2 heq
      have hs : s₁ = s₂ := congrArg (fun p => p.2.2.2.2) heq
      subst hs
      obtain ⟨h1', rfl⟩ := mem_zipIdx_iff.1 h1; obtain ⟨h2', rfl⟩ := mem_zipIdx_iff.1 h2; rfl
    · intro x hx1 y hy1 hxy; subst hxy
      simp only [List.mem_map, List.mem_flatMap] at hx1 hy1
      obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := hy1
      cases congrArg Prod.fst heq
    · rw [List.nodup_flatMap]
      refine ⟨fun v _ => ?_, (distinctVars_nodup F).imp fun {v₁ v₂} hne x h1 h2 => by
        simp only [List.mem_flatMap, List.mem_map] at h1 h2
        obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, heq⟩ := h2
        exact hne (congrArg (fun p => p.2.1) heq).symm⟩
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => ?_, List.nodup_range.imp fun {u₁ u₂} hne x h1 h2 => by
        simp only [List.mem_flatMap, List.mem_map] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, heq⟩ := h2
        exact hne (congrArg (fun p => p.2.2.1) heq).symm⟩
      rw [List.nodup_flatMap]
      refine ⟨fun d _ => ?_, expLabels_nodup.imp fun {d₁ d₂} hne x h1 h2 => by
        simp only [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
        exact hne (expLabelIdx_injective (congrArg (fun p => p.2.2.2.1) heq).symm)⟩
      rw [List.nodup_map_iff_inj_on (nodup_zipIdx _)]
      intro ⟨c₁, s₁⟩ h1 ⟨c₂, s₂⟩ h2 heq
      have hs : s₁ = s₂ := congrArg (fun p => p.2.2.2.2) heq
      subst hs
      obtain ⟨h1', rfl⟩ := mem_zipIdx_iff.1 h1; obtain ⟨h2', rfl⟩ := mem_zipIdx_iff.1 h2; rfl
    · intro x hx1 y hy1 hxy; subst hxy
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx1 hy1
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hy1
      rcases hx1 with ⟨_, _, heq⟩ | ⟨_, _, _, _, _, _, _, _, heq⟩ <;> cases congrArg Prod.fst heq
  -- Helper: count of tag-0 vars in a cycle/expander gadget equation is `≤ 1`!
  have hcard_tag0_le_one (e : Constraint Bool ℕ) (sec v u t s : ℕ)
      (hm : (e, (sec, v, u, t, s)) ∈ tagList) (hsec : sec = 1 ∨ sec = 2) :
      (e.scope.toFinset.filter fun w => (Nat.unpair w).1 = 0).card ≤ 1 := by
    simp only [tagList, List.mem_append, List.mem_map, List.mem_flatMap] at hm
    rcases hm with (⟨_, _, heq⟩ | ⟨v', _, u', _, d', _, ⟨c', s'⟩, hcs, heq⟩) |
        ⟨v', _, u', _, d', _, ⟨c', s'⟩, hcs, heq⟩
    · have := congrArg (fun x => x.2.1) heq; dsimp only at this; omega
    · obtain ⟨rfl, -⟩ := Prod.mk.inj heq
      obtain ⟨hs', rfl⟩ := mem_zipIdx_iff.1 hcs
      have hs4 : s' < 4 := hs'
      interval_cases s' <;>
        simp [eqGadget_eq, occVar_eq, cycVar_eq, Finset.filter_insert, Finset.filter_singleton]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj heq
      obtain ⟨hs', hc'⟩ := mem_zipIdx_iff.1 hcs
      split_ifs at hs' hc' with hcond
      · subst hc'
        have hs4 : s' < 4 := hs'
        interval_cases s' <;>
          simp [eqGadget_eq, occVar_eq, expVar_eq, Finset.filter_insert, Finset.filter_singleton]
      · simp at hs'
  -- Helper: any non-tag-0 variable in `(e, (sec, v, u, t, s))` uniquely identifies `(sec, v, u,
  -- t)`!
  have hnon0_tag (e : Constraint Bool ℕ) (sec v u t s : ℕ)
      (hm : (e, (sec, v, u, t, s)) ∈ tagList) {w : ℕ} (hw : w ∈ e.scope)
      (htag : (Nat.unpair w).1 ≠ 0) :
      (Nat.unpair w).1 = sec ∧
        (Nat.unpair (Nat.unpair w).2).1 = v ∧
        (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).1 = u ∧
        (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).2).1 = t := by
    simp only [tagList, List.mem_append, List.mem_map, List.mem_flatMap] at hm
    rcases hm with (⟨⟨c, idx⟩, hc, heq⟩ | ⟨v', _, u', _, d', _, ⟨c', s'⟩, hcs, heq⟩) |
        ⟨v', _, u', _, d', _, ⟨c', s'⟩, hcs, heq⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj heq
      have hcm := (mem_zipIdx_iff.1 hc).2 ▸ List.getElem_mem (mem_zipIdx_iff.1 hc).1
      simp only [stage1Orig_eq, List.mem_map] at hcm
      obtain ⟨⟨c₀, i₀⟩, _, rfl⟩ := hcm
      simp only [List.mem_map] at hw
      obtain ⟨_, _, rfl⟩ := hw
      simp [occVar_eq] at htag
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
          1 = sec ∧ v' = v ∧ u' = u ∧ expLabelIdx d' = t ∧ s' = s := by
        simpa [Prod.mk.injEq] using h2
      obtain ⟨hs', rfl⟩ := mem_zipIdx_iff.1 hcs
      have hs4 : s' < 4 := hs'
      interval_cases s' <;>
        simp only [eqGadget_eq, List.getElem_cons_zero, List.getElem_cons_succ, List.mem_cons,
          List.not_mem_nil, or_false] at hw <;>
        rcases hw with rfl | rfl | rfl <;> simp [occVar_eq, cycVar_eq] at htag ⊢
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
          2 = sec ∧ v' = v ∧ u' = u ∧ expLabelIdx d' = t ∧ s' = s := by
        simpa [Prod.mk.injEq] using h2
      obtain ⟨hs', hc'⟩ := mem_zipIdx_iff.1 hcs
      split_ifs at hs' hc' with hcond
      · subst hc'
        have hs4 : s' < 4 := hs'
        interval_cases s' <;>
          simp only [eqGadget_eq, List.getElem_cons_zero, List.getElem_cons_succ, List.mem_cons,
            List.not_mem_nil, or_false] at hw <;>
          rcases hw with rfl | rfl | rfl <;> simp [occVar_eq, expVar_eq] at htag ⊢
      · simp at hs'
  -- Now prove intersection `≤ 1` for arbitrary `i ≠ j`!
  intro i j hij
  have hlen : tagList.length = (expanderRegularize F).length := by
    rw [← hmap_fst, List.length_map]
  set p₁ := tagList[i.1]'(hlen.symm ▸ i.2)
  set p₂ := tagList[j.1]'(hlen.symm ▸ j.2)
  have he1 : (expanderRegularize F).get i = p₁.1 := by
    have := List.getElem_map (f := Prod.fst) (l := tagList) (i := i.1) (h := by simp [hlen])
    simpa [hmap_fst] using this
  have he2 : (expanderRegularize F).get j = p₂.1 := by
    have := List.getElem_map (f := Prod.fst) (l := tagList) (i := j.1) (h := by simp [hlen])
    simpa [hmap_fst] using this
  rw [he1, he2]
  have hp1_mem : p₁ ∈ tagList := List.getElem_mem _
  have hp2_mem : p₂ ∈ tagList := List.getElem_mem _
  have htag_ne : p₁.2 ≠ p₂.2 := by
    intro h
    have hinj := List.nodup_iff_injective_getElem.1 hnod_snd
    have hidx : (⟨i.1, by simp [hlen]⟩ : Fin (tagList.map Prod.snd).length) =
        ⟨j.1, by simp [hlen]⟩ := hinj (by simpa [p₁, p₂] using h)
    exact hij (Fin.ext (Fin.mk.inj hidx))
  rcases p₁ with ⟨e₁, ⟨sec₁, v₁, u₁, t₁, s₁⟩⟩
  rcases p₂ with ⟨e₂, ⟨sec₂, v₂, u₂, t₂, s₂⟩⟩
  by_cases hsame_gad : sec₁ = sec₂ ∧ v₁ = v₂ ∧ u₁ = u₂ ∧ t₁ = t₂ ∧ (sec₁ = 1 ∨ sec₁ = 2)
  · -- Same gadget, distinct slots `s₁ ≠ s₂`!
    obtain ⟨rfl, rfl, rfl, rfl, hsec⟩ := hsame_gad
    have hsne : s₁ ≠ s₂ := fun h => htag_ne (by simp [h])
    simp only [tagList, List.mem_append, List.mem_map, List.mem_flatMap] at hp1_mem hp2_mem
    rcases hsec with rfl | rfl
    · -- Both in `stage1Cycles` gadget `(v₁, u₁, t₁)`.
      rcases hp1_mem with (⟨_, _, h⟩ | ⟨v', _, u', _, d', _, ⟨c₁, s₁'⟩, hcs1, heq1⟩) |
          ⟨_, _, _, _, _, _, _, _, h⟩
      · cases congrArg (fun x => x.2.1) h
      · rcases hp2_mem with (⟨_, _, h⟩ | ⟨v'', _, u'', _, d'', _, ⟨c₂, s₂'⟩, hcs2, heq2⟩) |
            ⟨_, _, _, _, _, _, _, _, h⟩
        · cases congrArg (fun x => x.2.1) h
        · obtain ⟨rfl, h1⟩ := Prod.mk.inj heq1
          obtain ⟨rfl, h2⟩ := Prod.mk.inj heq2
          obtain ⟨-, hv1, hu1, ht1, hs1'⟩ : 1 = 1 ∧ v' = v₁ ∧ u' = u₁ ∧ expLabelIdx d' = t₁ ∧
            s₁' = s₁ := by
            simpa [Prod.mk.injEq] using h1
          obtain ⟨-, hv2, hu2, ht2, hs2'⟩ : 1 = 1 ∧ v'' = v₁ ∧ u'' = u₁ ∧ expLabelIdx d'' = t₁ ∧
            s₂' = s₂ := by
            simpa [Prod.mk.injEq] using h2
          rw [hv1, hu1, hs1'] at hcs1
          rw [hv2, hu2, hs2'] at hcs2
          have hd_eq : d' = d'' := expLabelIdx_injective (ht1.trans ht2.symm)
          rw [← hd_eq] at hcs2
          obtain ⟨hs1, rfl⟩ := mem_zipIdx_iff.1 hcs1
          obtain ⟨hs2, rfl⟩ := mem_zipIdx_iff.1 hcs2
          have hne_t : expLabelIdx d' ≠ (expLabelIdx d' + 1) % expDegree := by
            have hlt := expLabelIdx_lt d'; have h2 := two_le_expDegree
            by_cases h : expLabelIdx d' + 1 < expDegree
            · rw [Nat.mod_eq_of_lt h]; omega
            · have : expLabelIdx d' + 1 = expDegree := by omega
              rw [this, Nat.mod_self]; omega
          exact eqGadget_inter_le_one
            (fun h => hne_t (occVar_inj h).2.2)
            ⟨occVar_ne_cycVar _ _ _ _ _ _ _, occVar_ne_cycVar _ _ _ _ _ _ _,
              occVar_ne_cycVar _ _ _ _ _ _ _, occVar_ne_cycVar _ _ _ _ _ _ _,
              occVar_ne_cycVar _ _ _ _ _ _ _⟩
            ⟨occVar_ne_cycVar _ _ _ _ _ _ _, occVar_ne_cycVar _ _ _ _ _ _ _,
              occVar_ne_cycVar _ _ _ _ _ _ _, occVar_ne_cycVar _ _ _ _ _ _ _,
              occVar_ne_cycVar _ _ _ _ _ _ _⟩
            ((List.nodup_map_iff fun a b h => (cycVar_inj h).2.2.2).2
              (by decide : [0, 1, 2, 3, 4].Nodup))
            ⟨s₁, hs1⟩ ⟨s₂, hs2⟩ (fun h => hsne (congrArg Fin.val h))
        · cases congrArg (fun x => x.2.1) h
      · cases congrArg (fun x => x.2.1) h
    · -- Both in `stage1Expanders` gadget `(v₁, u₁, t₁)`.
      rcases hp1_mem with (⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) |
          ⟨v', _, u', _, d', _, ⟨c₁, s₁'⟩, hcs1, heq1⟩
      · cases congrArg (fun x => x.2.1) h
      · cases congrArg (fun x => x.2.1) h
      · rcases hp2_mem with (⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) |
            ⟨v'', _, u'', _, d'', _, ⟨c₂, s₂'⟩, hcs2, heq2⟩
        · cases congrArg (fun x => x.2.1) h
        · cases congrArg (fun x => x.2.1) h
        · obtain ⟨rfl, h1⟩ := Prod.mk.inj heq1
          obtain ⟨rfl, h2⟩ := Prod.mk.inj heq2
          obtain ⟨-, hv1, hu1, ht1, hs1'⟩ : 2 = 2 ∧ v' = v₁ ∧ u' = u₁ ∧ expLabelIdx d' = t₁ ∧
            s₁' = s₁ := by
            simpa [Prod.mk.injEq] using h1
          obtain ⟨-, hv2, hu2, ht2, hs2'⟩ : 2 = 2 ∧ v'' = v₁ ∧ u'' = u₁ ∧ expLabelIdx d'' = t₁ ∧
            s₂' = s₂ := by
            simpa [Prod.mk.injEq] using h2
          rw [hv1, hu1, hs1'] at hcs1
          rw [hv2, hu2, hs2'] at hcs2
          have hd_eq : d' = d'' := expLabelIdx_injective (ht1.trans ht2.symm)
          rw [← hd_eq] at hcs2
          obtain ⟨hs1, hc1⟩ := mem_zipIdx_iff.1 hcs1
          obtain ⟨hs2, hc2⟩ := mem_zipIdx_iff.1 hcs2
          split_ifs at hs1 hs2 hc1 hc2 with hcond
          · subst hc1 hc2
            have hcond' := of_decide_eq_true hcond
            have hne_o : occVar v₁ u₁ (expLabelIdx d') ≠
                occVar v₁ (arithmeticExpanderRotate ((varOccs F v₁).length, u₁, d')).1
                  (expLabelIdx (arithmeticExpanderRotate ((varOccs F v₁).length, u₁, d')).2) := by
              intro h; obtain ⟨-, h1, h2⟩ := occVar_inj h; omega
            exact eqGadget_inter_le_one hne_o
              ⟨occVar_ne_expVar _ _ _ _ _ _ _, occVar_ne_expVar _ _ _ _ _ _ _,
                occVar_ne_expVar _ _ _ _ _ _ _, occVar_ne_expVar _ _ _ _ _ _ _,
                occVar_ne_expVar _ _ _ _ _ _ _⟩
              ⟨occVar_ne_expVar _ _ _ _ _ _ _, occVar_ne_expVar _ _ _ _ _ _ _,
                occVar_ne_expVar _ _ _ _ _ _ _, occVar_ne_expVar _ _ _ _ _ _ _,
                occVar_ne_expVar _ _ _ _ _ _ _⟩
              ((List.nodup_map_iff fun a b h => (expVar_inj h).2.2.2).2
                (by decide : [0, 1, 2, 3, 4].Nodup))
              ⟨s₁, hs1⟩ ⟨s₂, hs2⟩ (fun h => hsne (congrArg Fin.val h))
          · simp at hs1
  · -- Different gadgets or at least one in `stage1Orig`!
    by_cases hboth0 : sec₁ = 0 ∧ sec₂ = 0
    · -- Both in `stage1Orig`: their scopes are completely disjoint!
      obtain ⟨rfl, rfl⟩ := hboth0
      have hv_ne : v₁ ≠ v₂ := fun h => by
        simp only [tagList, List.mem_append, List.mem_map, List.mem_flatMap] at hp1_mem hp2_mem
        rcases hp1_mem with (⟨⟨c₁, i₁⟩, h1, heq1⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) | ⟨_, _, _, _, _,
          _, _, _, h⟩
        · rcases hp2_mem with (⟨⟨c₂, i₂⟩, h2, heq2⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) | ⟨_, _, _, _, _,
          _, _, _, h⟩
          · have hv1 : i₁ = v₁ := congrArg (fun x => x.2.2.1) heq1
            have hv2 : i₂ = v₂ := congrArg (fun x => x.2.2.1) heq2
            have htag1 : (0, v₁, 0, 0, 0) = (0, i₁, 0, 0, 0) := by simp [hv1]
            have htag2 : (0, v₂, 0, 0, 0) = (0, i₂, 0, 0, 0) := by simp [hv2]
            have h12 : (0, i₁, 0, 0, 0) = (0, i₂, 0, 0, 0) := by rw [← htag1, ← htag2, h]
            exact htag_ne (by
              have he1' := (Prod.mk.inj heq1).2
              have he2' := (Prod.mk.inj heq2).2
              rw [← he1', ← he2', h12])
          · cases congrArg (fun x => x.2.1) h
          · cases congrArg (fun x => x.2.1) h
        · cases congrArg (fun x => x.2.1) h
        · cases congrArg (fun x => x.2.1) h
      have hemp : e₁.scope.toFinset ∩ e₂.scope.toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hw1 := List.mem_toFinset.1 (Finset.mem_inter.1 hw).1
        have hw2 := List.mem_toFinset.1 (Finset.mem_inter.1 hw).2
        simp only [tagList, List.mem_append, List.mem_map, List.mem_flatMap] at hp1_mem hp2_mem
        rcases hp1_mem with (⟨⟨c₁, i₁⟩, h1, heq1⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) | ⟨_, _, _, _, _,
          _, _, _, h⟩
        · rcases hp2_mem with (⟨⟨c₂, i₂⟩, h2, heq2⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) | ⟨_, _, _, _, _,
          _, _, _, h⟩
          · obtain ⟨rfl, h1'⟩ := Prod.mk.inj heq1
            obtain ⟨rfl, h2'⟩ := Prod.mk.inj heq2
            have hv1 : i₁ = v₁ := congrArg (fun x => x.2.1) h1'
            have hv2 : i₂ = v₂ := congrArg (fun x => x.2.1) h2'
            obtain ⟨hi1, hc1⟩ := mem_zipIdx_iff.1 h1
            obtain ⟨hi2, hc2⟩ := mem_zipIdx_iff.1 h2
            rw [length_stage1Orig] at hi1 hi2
            have hc1' : c₁ =
              ⟨F[i₁].rel, F[i₁].scope.zipIdx.map fun q => occVar q.1 (occIndex F i₁ q.2 q.1) 0⟩
                := by
              rw [← hc1]; simp [stage1Orig_eq]
            have hc2' : c₂ =
              ⟨F[i₂].rel, F[i₂].scope.zipIdx.map fun q => occVar q.1 (occIndex F i₂ q.2 q.1) 0⟩
                := by
              rw [← hc2]; simp [stage1Orig_eq]
            rw [hc1'] at hw1; rw [hc2'] at hw2
            simp only [List.mem_map] at hw1 hw2
            obtain ⟨q₁, hj1, rfl⟩ := hw1
            obtain ⟨q₂, hj2, hvar⟩ := hw2
            obtain ⟨ha_eq, hidx, -⟩ := occVar_inj hvar
            obtain ⟨hj1', ha1⟩ := mem_zipIdx_iff.1 hj1
            obtain ⟨hj2', ha2⟩ := mem_zipIdx_iff.1 hj2
            rw [ha_eq] at hidx ha2
            have ho1 : (i₁, q₁.2, q₁.1) ∈ F.occurrences :=
              CSP.mem_occurrences.2 ⟨⟨⟨i₁, hi1⟩, ⟨q₁.2, hj1'⟩⟩, by simp [CSP.Occurrence.record,
                CSP.Occurrence.var, ha1]⟩
            have ho2 : (i₂, q₂.2, q₁.1) ∈ F.occurrences :=
              CSP.mem_occurrences.2 ⟨⟨⟨i₂, hi2⟩, ⟨q₂.2, hj2'⟩⟩, by simp [CSP.Occurrence.record,
                CSP.Occurrence.var, ha2]⟩
            have hi_eq := (occIndex_inj ho2 ho1 hidx).1
            exact hv_ne (hv1.symm.trans (hi_eq.symm.trans hv2))
          · cases congrArg (fun x => x.2.1) h
          · cases congrArg (fun x => x.2.1) h
        · cases congrArg (fun x => x.2.1) h
        · cases congrArg (fun x => x.2.1) h
      rw [hemp]; simp
    · -- At least one is in `stage1Cycles` or `stage1Expanders`, and NOT the same gadget!
      -- Hence every shared variable `w ∈ e₁.scope ∩ e₂.scope` must have tag `0`!
      have hall0 : ∀ w ∈ e₁.scope.toFinset ∩ e₂.scope.toFinset, (Nat.unpair w).1 = 0 := by
        intro w hw
        by_contra hne0
        have hw1 := List.mem_toFinset.1 (Finset.mem_inter.1 hw).1
        have hw2 := List.mem_toFinset.1 (Finset.mem_inter.1 hw).2
        have h1 := hnon0_tag e₁ sec₁ v₁ u₁ t₁ s₁ hp1_mem hw1 hne0
        have h2 := hnon0_tag e₂ sec₂ v₂ u₂ t₂ s₂ hp2_mem hw2 hne0
        have hsec12 : sec₁ = 1 ∨ sec₁ = 2 := by
          simp only [tagList, List.mem_append, List.mem_map, List.mem_flatMap] at hp1_mem
          rcases hp1_mem with (⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) | ⟨_, _, _, _, _, _, _, _,
            h⟩
          · have : sec₁ = 0 := (congrArg (fun x => x.2.1) h).symm
            exact absurd (h1.1.trans this) hne0
          · left; exact (congrArg (fun x => x.2.1) h).symm
          · right; exact (congrArg (fun x => x.2.1) h).symm
        exact hsame_gad ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1,
          h1.2.2.1.symm.trans h2.2.2.1, h1.2.2.2.symm.trans h2.2.2.2, hsec12⟩
      have hsec_one : (sec₁ = 1 ∨ sec₁ = 2) ∨ (sec₂ = 1 ∨ sec₂ = 2) := by
        have hmem_sec (e : Constraint Bool ℕ) (sec v u t s : ℕ)
            (hm : (e, (sec, v, u, t, s)) ∈ tagList) : sec = 0 ∨ sec = 1 ∨ sec = 2 := by
          simp only [tagList, List.mem_append, List.mem_map, List.mem_flatMap] at hm
          rcases hm with (⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩) | ⟨_, _, _, _, _, _, _, _, h⟩
          · left; exact (congrArg (fun x => x.2.1) h).symm
          · right; left; exact (congrArg (fun x => x.2.1) h).symm
          · right; right; exact (congrArg (fun x => x.2.1) h).symm
        rcases hmem_sec _ _ _ _ _ _ hp1_mem with h1 | h1
        · rcases hmem_sec _ _ _ _ _ _ hp2_mem with h2 | h2
          · exact absurd ⟨h1, h2⟩ hboth0
          · exact Or.inr h2
        · exact Or.inl h1
      rcases hsec_one with h1 | h2
      · calc (e₁.scope.toFinset ∩ e₂.scope.toFinset).card
            ≤ (e₁.scope.toFinset.filter fun w => (Nat.unpair w).1 = 0).card :=
              Finset.card_le_card fun w hw =>
                Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hw).1, hall0 w hw⟩
          _ ≤ 1 := hcard_tag0_le_one e₁ sec₁ v₁ u₁ t₁ s₁ hp1_mem h1
      · calc (e₁.scope.toFinset ∩ e₂.scope.toFinset).card
            ≤ (e₂.scope.toFinset.filter fun w => (Nat.unpair w).1 = 0).card :=
              Finset.card_le_card fun w hw =>
                Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hw).2, hall0 w hw⟩
          _ ≤ 1 := hcard_tag0_le_one e₂ sec₂ v₂ u₂ t₂ s₂ hp2_mem h2

/-! #### Stage 1 completeness and soundness -/

theorem expanderRegularize_completeness {F : CSP Bool ℕ} (σ : ℕ → Bool) :
    ∃ τ : ℕ → Bool,
      (expanderRegularize F).countP (fun e => !Constraint.eval CSP.paritySem τ e) =
        F.countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
  -- Set `occVar v u t ↦ σ v`, `cycVar/expVar ... 0/2 ↦ σ v`, `1/3/4 ↦ false`.
  let τ : ℕ → Bool := fun w =>
    let tag := (Nat.unpair w).1
    let v := (Nat.unpair (Nat.unpair w).2).1
    if tag = 0 then σ v
    else if tag = 1 ∨ tag = 2 then
      let slot := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).2).2
      if slot = 0 ∨ slot = 2 then σ v else false
    else false
  have hτ_occ (v u t : ℕ) : τ (occVar v u t) = σ v := by simp [τ, occVar_eq]
  have hτ_cyc (v u t s : ℕ) :
      τ (cycVar v u t s) = if s = 0 ∨ s = 2 then σ v else false := by
    simp [τ, cycVar_eq]
  have hτ_exp (v u t s : ℕ) :
      τ (expVar v u t s) = if s = 0 ∨ s = 2 then σ v else false := by
    simp [τ, expVar_eq]
  refine ⟨τ, ?_⟩
  simp only [expanderRegularize_eq, List.countP_append]
  have h1 : (stage1Orig F).countP (fun e => !Constraint.eval CSP.paritySem τ e) =
      F.countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
    rw [stage1Orig_eq]
    rw [List.countP_map]
    have hzip : ∀ (l : List (Constraint Bool ℕ)) (n : ℕ),
        (l.zipIdx n).countP (fun p => !Constraint.eval CSP.paritySem τ
          ⟨p.1.rel, p.1.scope.zipIdx.map fun q => occVar q.1 (occIndex F p.2 q.2 q.1) 0⟩) =
          l.countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons e t ih =>
        intro n
        simp only [List.zipIdx_cons, List.countP_cons, ih]
        have heval : Constraint.eval CSP.paritySem τ
            ⟨e.rel, e.scope.zipIdx.map fun q => occVar q.1 (occIndex F n q.2 q.1) 0⟩ =
            Constraint.eval CSP.paritySem σ e := by
          simp only [Constraint.eval, List.map_map, Function.comp_def, hτ_occ]
          congr 1
          have hmf : ∀ (s : List ℕ) (m : ℕ), (s.zipIdx m).map (fun q => σ q.1) = s.map σ := by
            intro s; induction s with
            | nil => intro _; rfl
            | cons a r ihr => intro m; simp [List.zipIdx_cons, ihr]
          exact hmf e.scope 0
        rw [heval]
    exact hzip F 0
  have h2 : (stage1Cycles F).countP (fun e => !Constraint.eval CSP.paritySem τ e) = 0 := by
    rw [stage1Cycles_eq]
    rw [List.countP_eq_zero]
    intro e he
    simp only [List.mem_flatMap] at he
    obtain ⟨v, _, u, _, d, _, he⟩ := he
    refine (List.countP_eq_zero.1 (eqGadget_countUnsat_eq_zero (σ := τ)
      (hxy := by rw [hτ_occ, hτ_occ])
      (ha₁ := by simp [hτ_cyc, hτ_occ]) (ha₂ := by simp [hτ_cyc])
      (hb₁ := by simp [hτ_cyc, hτ_occ]) (hb₂ := by simp [hτ_cyc])
      (hc := by simp [hτ_cyc]))) e he
  have h3 : (stage1Expanders F).countP (fun e => !Constraint.eval CSP.paritySem τ e) = 0 := by
    rw [stage1Expanders_eq]
    rw [List.countP_eq_zero]
    intro e he
    simp only [List.mem_flatMap] at he
    obtain ⟨v, _, u, _, d, _, he⟩ := he
    split_ifs at he
    · refine (List.countP_eq_zero.1 (eqGadget_countUnsat_eq_zero (σ := τ)
        (hxy := by rw [hτ_occ, hτ_occ])
        (ha₁ := by simp [hτ_exp, hτ_occ]) (ha₂ := by simp [hτ_exp])
        (hb₁ := by simp [hτ_exp, hτ_occ]) (hb₂ := by simp [hτ_exp])
        (hc := by simp [hτ_exp]))) e he
    · cases he
  omega

/-- Spectral gap constant `1 - λ_max = 9 / (400 * 257 ^ 16)` of `arithmeticExpander`. -/
noncomputable def expSpectralGap : ℝ := 9 / (400 * (257 : ℝ) ^ 16)

theorem expSpectralGap_pos : 0 < expSpectralGap := by
  unfold expSpectralGap; positivity

theorem expSpectralGap_le_one : expSpectralGap ≤ 1 := by
  unfold expSpectralGap; norm_num

theorem countP_flatMap {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.countP_append, ih]

theorem expanderRegularize_soundness {F : CSP Bool ℕ} (σ : ℕ → Bool) :
    ∃ τ : ℕ → Bool,
      (expSpectralGap / 2) * (F.countP (fun e => !Constraint.eval CSP.paritySem τ e) : ℝ) ≤
        ((expanderRegularize F).countP (fun e => !Constraint.eval CSP.paritySem σ e) : ℝ) := by
  classical
  -- For each variable `v`, let `f_v (u : Fin dv) := σ (occVar v u 0)` and `τ v` be its majority
  -- bit.
  let dv (v : ℕ) : ℕ := (varOccs F v).length
  let fv (v : ℕ) (u : Fin (dv v)) : Bool := σ (occVar v u.1 0)
  let maj (v : ℕ) : Bool :=
    decide ((Finset.univ.filter fun u : Fin (dv v) => fv v u = false).card ≤
      (Finset.univ.filter fun u : Fin (dv v) => fv v u = true).card)
  have hmaj_max (v : ℕ) (a : Bool) :
      (Finset.univ.filter fun u : Fin (dv v) => fv v u = a).card ≤
        (Finset.univ.filter fun u : Fin (dv v) => fv v u = maj v).card := by
    by_cases hle : (Finset.univ.filter fun u : Fin (dv v) => fv v u = false).card ≤
        (Finset.univ.filter fun u : Fin (dv v) => fv v u = true).card
    · have hm : maj v = true := decide_eq_true hle
      rw [hm]; cases a <;> [exact hle; exact le_rfl]
    · have hm : maj v = false := decide_eq_false hle
      rw [hm]; cases a <;> [exact le_rfl; omega]
  refine ⟨maj, ?_⟩
  let uOrig := (stage1Orig F).countP (fun e => !Constraint.eval CSP.paritySem σ e)
  let uCyc (v : ℕ) :=
    ((List.range (dv v)).flatMap fun u =>
      expLabels.flatMap fun d =>
        let t := expLabelIdx d
        eqGadget (occVar v u t) (occVar v u ((t + 1) % expDegree))
          (cycVar v u t 0) (cycVar v u t 1) (cycVar v u t 2)
          (cycVar v u t 3) (cycVar v u t 4)).countP (fun e => !Constraint.eval CSP.paritySem σ e)
  let uExp (v : ℕ) :=
    ((List.range (dv v)).flatMap fun u =>
      expLabels.flatMap fun d =>
        let t := expLabelIdx d
        let res := arithmeticExpanderRotate (dv v, u, d)
        let u' := res.1
        let t' := expLabelIdx res.2
        if decide (u < u' ∨ (u = u' ∧ t < t')) then
          eqGadget (occVar v u t) (occVar v u' t')
            (expVar v u t 0) (expVar v u t 1) (expVar v u t 2)
            (expVar v u t 3) (expVar v u t 4)
        else []).countP (fun e => !Constraint.eval CSP.paritySem σ e)
  have htotal :
      (expanderRegularize F).countP (fun e => !Constraint.eval CSP.paritySem σ e) =
        uOrig + ∑ v ∈ F.distinctVars.toFinset, uCyc v +
          ∑ v ∈ F.distinctVars.toFinset, uExp v := by
    simp only [expanderRegularize_eq, stage1Cycles_eq, stage1Expanders_eq, uOrig, uCyc, uExp, dv,
      List.countP_append, countP_flatMap, List.sum_toFinset _ (distinctVars_nodup F)]
  -- Per-variable expander bound: `(expSpectralGap / 2) * #{u | fv v u ≠ maj v} ≤ uCyc v + uExp v`.
  have hvar_bound (v : ℕ) :
      (expSpectralGap / 2) * ((Finset.univ.filter fun u : Fin (dv v) => fv v u ≠ maj v).card : ℝ) ≤
        (uCyc v : ℝ) + (uExp v : ℝ) := by
    have hexp := (arithmeticExpander (dv v)).mul_card_filter_ne_le_card_filter_ne_neighbor
      (fv v) (hmaj_max v)
    have hgap : expSpectralGap ≤ 1 - (arithmeticExpander (dv v)).spectralExpansion := by
      have hspec := spectralExpansion_arithmeticExpander_le (dv v)
      unfold expSpectralGap; linarith
    have hcardD : Fintype.card ExpLabel = expDegree := card_expLabel_eq_expDegree
    have hD_pos : (0 : ℝ) < expDegree := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) two_le_expDegree)
    -- Step A: If `σ (occVar v u t) ≠ σ (occVar v u 0)` then at least 1 cycle gadget of `(v, u)`
    -- fails.
    have hcyc_broken (u : Fin (dv v)) (t : ℕ) (ht : t < expDegree)
        (hne : σ (occVar v u.1 t) ≠ σ (occVar v u.1 0)) :
        1 ≤ (expLabels.flatMap fun d =>
          let s := expLabelIdx d
          eqGadget (occVar v u.1 s) (occVar v u.1 ((s + 1) % expDegree))
            (cycVar v u.1 s 0) (cycVar v u.1 s 1) (cycVar v u.1 s 2)
            (cycVar v u.1 s 3) (cycVar v u.1 s 4)).countP
              (fun e => !Constraint.eval CSP.paritySem σ e) := by
      -- Walk `0, 1, ..., t`: some step `s < t` has `σ(v, u, s) ≠ σ(v, u, s + 1)`.
      have hex_step : ∃ s < t, σ (occVar v u.1 s) ≠ σ (occVar v u.1 (s + 1)) := by
        by_contra hall
        push Not at hall
        have hconst : ∀ k ≤ t, σ (occVar v u.1 k) = σ (occVar v u.1 0) := by
          intro k hk
          induction k with
          | zero => rfl
          | succ m ih => rw [← hall m (by omega), ih (by omega)]
        exact hne (hconst t le_rfl)
      obtain ⟨s, hs, hstep⟩ := hex_step
      let d_s : ExpLabel := expLabelEquiv.symm ⟨s, by omega⟩
      have hd_mem : d_s ∈ expLabels := mem_expLabels d_s
      have hidx_s : expLabelIdx d_s = s := expLabelIdx_symm ⟨s, by omega⟩
      have hmod_s : (s + 1) % expDegree = s + 1 := Nat.mod_eq_of_lt (by omega)
      rw [countP_flatMap]
      have hle_sum :
          (eqGadget (occVar v u.1 (expLabelIdx d_s))
              (occVar v u.1 ((expLabelIdx d_s + 1) % expDegree))
              (cycVar v u.1 (expLabelIdx d_s) 0) (cycVar v u.1 (expLabelIdx d_s) 1)
              (cycVar v u.1 (expLabelIdx d_s) 2) (cycVar v u.1 (expLabelIdx d_s) 3)
              (cycVar v u.1 (expLabelIdx d_s) 4)).countP
            (fun e => !Constraint.eval CSP.paritySem σ e) ≤
          (expLabels.map fun d =>
            (eqGadget (occVar v u.1 (expLabelIdx d))
              (occVar v u.1 ((expLabelIdx d + 1) % expDegree))
              (cycVar v u.1 (expLabelIdx d) 0) (cycVar v u.1 (expLabelIdx d) 1)
              (cycVar v u.1 (expLabelIdx d) 2) (cycVar v u.1 (expLabelIdx d) 3)
              (cycVar v u.1 (expLabelIdx d) 4)).countP
              (fun e => !Constraint.eval CSP.paritySem σ e)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hd_mem)
      refine le_trans ?_ hle_sum
      rw [hidx_s, hmod_s]
      exact eqGadget_one_le_countUnsat_of_ne hstep
    -- Step B: Count disagreeing darts `(u, d)` with `fv v u ≠ fv v (neighbor u d)`:
    -- each falls into (i) `u`'s cycle broken, (ii) `u'`'s cycle broken, or (iii) expander edge
    -- broken!
    let badCyc : Finset (Fin (dv v)) := Finset.univ.filter fun u =>
      ∃ t < expDegree, σ (occVar v u.1 t) ≠ σ (occVar v u.1 0)
    let badExp : Finset (Fin (dv v) × ExpLabel) := Finset.univ.filter fun p =>
      σ (occVar v p.1.1 (expLabelIdx p.2)) ≠
        σ (occVar v ((arithmeticExpander (dv v)).rot p).1.1
          (expLabelIdx ((arithmeticExpander (dv v)).rot p).2))
    have hdarts_le :
        (Finset.univ.filter fun p : Fin (dv v) × ExpLabel =>
          fv v p.1 ≠ fv v ((arithmeticExpander (dv v)).neighbor p.1 p.2)).card ≤
          expDegree * badCyc.card + expDegree * badCyc.card + badExp.card := by
      let S₁ : Finset (Fin (dv v) × ExpLabel) := Finset.univ.filter fun p => p.1 ∈ badCyc
      let S₂ : Finset (Fin (dv v) × ExpLabel) :=
        Finset.univ.filter fun p => ((arithmeticExpander (dv v)).rot p).1 ∈ badCyc
      have hsub : (Finset.univ.filter fun p : Fin (dv v) × ExpLabel =>
          fv v p.1 ≠ fv v ((arithmeticExpander (dv v)).neighbor p.1 p.2)) ⊆
          (S₁ ∪ S₂) ∪ badExp := by
        intro p hp
        have hne : fv v p.1 ≠ fv v ((arithmeticExpander (dv v)).rot p).1 :=
          (Finset.mem_filter.1 hp).2
        by_cases h1 : σ (occVar v p.1.1 (expLabelIdx p.2)) ≠ σ (occVar v p.1.1 0)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2
              ⟨Finset.mem_univ _, expLabelIdx p.2, expLabelIdx_lt p.2, h1⟩⟩))
        · by_cases h2 : σ (occVar v ((arithmeticExpander (dv v)).rot p).1.1
              (expLabelIdx ((arithmeticExpander (dv v)).rot p).2)) ≠
              σ (occVar v ((arithmeticExpander (dv v)).rot p).1.1 0)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2
                ⟨Finset.mem_univ _, _, expLabelIdx_lt _, h2⟩⟩))
          · push Not at h1 h2
            refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
            rw [h1, h2]; exact hne
      have hS1 : S₁.card = expDegree * badCyc.card := by
        have : S₁ = badCyc ×ˢ (Finset.univ : Finset ExpLabel) := by
          ext ⟨u, d⟩; simp [S₁]
        rw [this, Finset.card_product, Finset.card_univ, hcardD, Nat.mul_comm]
      have hS2 : S₂.card = S₁.card := by
        refine Finset.card_bij (fun p _ => (arithmeticExpander (dv v)).rot p) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
        · intro p₁ _ p₂ _ heq
          have := congrArg (arithmeticExpander (dv v)).rot heq
          simpa only [Cslib.RotationMap.rot_rot] using this
        · intro q hq
          refine ⟨(arithmeticExpander (dv v)).rot q,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Cslib.RotationMap.rot_rot _ _⟩
          simpa only [Cslib.RotationMap.rot_rot] using (Finset.mem_filter.1 hq).2
      calc _ ≤ ((S₁ ∪ S₂) ∪ badExp).card := Finset.card_le_card hsub
        _ ≤ (S₁ ∪ S₂).card + badExp.card := Finset.card_union_le _ _
        _ ≤ S₁.card + S₂.card + badExp.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = expDegree * badCyc.card + expDegree * badCyc.card + badExp.card := by rw [hS2, hS1]
    have hbadCyc_le : badCyc.card ≤ uCyc v := by
      have huCyc_eq : uCyc v = ∑ u : Fin (dv v),
          (expLabels.flatMap fun d =>
            let s := expLabelIdx d
            eqGadget (occVar v u.1 s) (occVar v u.1 ((s + 1) % expDegree))
              (cycVar v u.1 s 0) (cycVar v u.1 s 1) (cycVar v u.1 s 2)
              (cycVar v u.1 s 3) (cycVar v u.1 s 4)).countP
                (fun e => !Constraint.eval CSP.paritySem σ e) := by
        simp only [uCyc, countP_flatMap]
        rw [Fin.sum_univ_def]
        exact congrArg List.sum (List.ext_getElem (by simp) fun k hk1 hk2 => by simp)
      rw [huCyc_eq]
      calc badCyc.card = ∑ _u ∈ badCyc, 1 := by simp
        _ ≤ ∑ u ∈ badCyc, (expLabels.flatMap fun d =>
              let s := expLabelIdx d
              eqGadget (occVar v u.1 s) (occVar v u.1 ((s + 1) % expDegree))
                (cycVar v u.1 s 0) (cycVar v u.1 s 1) (cycVar v u.1 s 2)
                (cycVar v u.1 s 3) (cycVar v u.1 s 4)).countP
                  (fun e => !Constraint.eval CSP.paritySem σ e) := by
            refine Finset.sum_le_sum fun u hu => ?_
            obtain ⟨t, ht, hne⟩ := (Finset.mem_filter.1 hu).2
            exact hcyc_broken u t ht hne
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hbadExp_le : badExp.card ≤ 2 * uExp v := by
      -- Partition `badExp` into `badExpLt` (`p < rot p`) and `badExpGt` (`rot p < p`), equal size
      -- via `rot`.
      let ltOrd (p : Fin (dv v) × ExpLabel) : Prop :=
        let q := (arithmeticExpander (dv v)).rot p
        p.1.1 < q.1.1 ∨ (p.1.1 = q.1.1 ∧ expLabelIdx p.2 < expLabelIdx q.2)
      let badLt := badExp.filter ltOrd
      let badGt := badExp.filter fun p => ltOrd ((arithmeticExpander (dv v)).rot p)
      have hcov : badExp ⊆ badLt ∪ badGt := by
        intro p hp
        have hne_val := (Finset.mem_filter.1 hp).2
        have hne_p : p ≠ (arithmeticExpander (dv v)).rot p := fun h => hne_val (by rw [← h])
        set q := (arithmeticExpander (dv v)).rot p
        have hq_rot : (arithmeticExpander (dv v)).rot q = p := by
          simp [q]
        have htri : ltOrd p ∨ ltOrd q := by
          simp only [ltOrd, hq_rot]
          by_cases h1 : p.1.1 < q.1.1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : q.1.1 < p.1.1
            · exact Or.inr (Or.inl h2)
            · have heq1 : p.1.1 = q.1.1 := by omega
              have hne2 : expLabelIdx p.2 ≠ expLabelIdx q.2 := fun h =>
                hne_p (Prod.ext (Fin.ext heq1) (expLabelIdx_injective h))
              by_cases h3 : expLabelIdx p.2 < expLabelIdx q.2
              · exact Or.inl (Or.inr ⟨heq1, h3⟩)
              · exact Or.inr (Or.inr ⟨heq1.symm, by omega⟩)
        rcases htri with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
      have hGt_eq : badGt.card = badLt.card := by
        refine Finset.card_bij (fun p _ => (arithmeticExpander (dv v)).rot p) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpb, hlt⟩ := Finset.mem_filter.1 hp
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hlt⟩
          have hne := (Finset.mem_filter.1 hpb).2
          simpa only [Cslib.RotationMap.rot_rot] using hne.symm
        · intro p₁ _ p₂ _ heq
          have := congrArg (arithmeticExpander (dv v)).rot heq
          simpa only [Cslib.RotationMap.rot_rot] using this
        · intro q hq
          obtain ⟨hqb, hlt⟩ := Finset.mem_filter.1 hq
          refine ⟨(arithmeticExpander (dv v)).rot q, Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_univ _, ?_⟩, ?_⟩, Cslib.RotationMap.rot_rot _ _⟩
          · have hne := (Finset.mem_filter.1 hqb).2
            simpa only [Cslib.RotationMap.rot_rot] using hne.symm
          · simpa only [Cslib.RotationMap.rot_rot] using hlt
      have hLt_le : badLt.card ≤ uExp v := by
        have huExp_eq : uExp v = ∑ p : Fin (dv v) × ExpLabel,
            (if decide (ltOrd p) then
              eqGadget (occVar v p.1.1 (expLabelIdx p.2))
                (occVar v ((arithmeticExpander (dv v)).rot p).1.1
                  (expLabelIdx ((arithmeticExpander (dv v)).rot p).2))
                (expVar v p.1.1 (expLabelIdx p.2) 0) (expVar v p.1.1 (expLabelIdx p.2) 1)
                (expVar v p.1.1 (expLabelIdx p.2) 2) (expVar v p.1.1 (expLabelIdx p.2) 3)
                (expVar v p.1.1 (expLabelIdx p.2) 4)
            else []).countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
          simp only [uExp, countP_flatMap, Fintype.sum_prod_type]
          rw [Fin.sum_univ_def]
          have hinner (u : Fin (dv v)) :
              (expLabels.map fun d =>
                (if decide (u.1 < (arithmeticExpanderRotate (dv v, u.1, d)).1 ∨
                  (u.1 = (arithmeticExpanderRotate (dv v, u.1, d)).1 ∧
                    expLabelIdx d < expLabelIdx (arithmeticExpanderRotate (dv v, u.1, d)).2)) then
                  eqGadget (occVar v u.1 (expLabelIdx d))
                    (occVar v (arithmeticExpanderRotate (dv v, u.1, d)).1
                      (expLabelIdx (arithmeticExpanderRotate (dv v, u.1, d)).2))
                    (expVar v u.1 (expLabelIdx d) 0) (expVar v u.1 (expLabelIdx d) 1)
                    (expVar v u.1 (expLabelIdx d) 2) (expVar v u.1 (expLabelIdx d) 3)
                    (expVar v u.1 (expLabelIdx d) 4)
                else []).countP (fun e => !Constraint.eval CSP.paritySem σ e)).sum =
              ∑ d : ExpLabel,
                (if decide (ltOrd (u, d)) then
                  eqGadget (occVar v u.1 (expLabelIdx d))
                    (occVar v ((arithmeticExpander (dv v)).rot (u, d)).1.1
                      (expLabelIdx ((arithmeticExpander (dv v)).rot (u, d)).2))
                    (expVar v u.1 (expLabelIdx d) 0) (expVar v u.1 (expLabelIdx d) 1)
                    (expVar v u.1 (expLabelIdx d) 2) (expVar v u.1 (expLabelIdx d) 3)
                    (expVar v u.1 (expLabelIdx d) 4)
                else []).countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
            rw [← List.sum_toFinset _ expLabels_nodup]
            have hto : expLabels.toFinset = Finset.univ := by
              ext d; simp [mem_expLabels]
            rw [hto]
            refine Finset.sum_congr rfl fun d _ => ?_
            simp only [ltOrd, arithmeticExpanderRotate_eq]
          exact congrArg List.sum <| List.ext_getElem (by simp) fun k hk1 hk2 => by
            simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
            exact hinner ⟨k, by simpa using hk1⟩
        rw [huExp_eq]
        calc badLt.card = ∑ _p ∈ badLt, 1 := by simp
          _ ≤ ∑ p ∈ badLt, _ := Finset.sum_le_sum fun p hp => by
              obtain ⟨hpb, hlt⟩ := Finset.mem_filter.1 hp
              rw [ite_eq_left (decide_eq_true hlt)]
              exact eqGadget_one_le_countUnsat_of_ne (Finset.mem_filter.1 hpb).2
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      calc badExp.card ≤ (badLt ∪ badGt).card := Finset.card_le_card hcov
        _ ≤ badLt.card + badGt.card := Finset.card_union_le _ _
        _ = 2 * badLt.card := by rw [hGt_eq]; omega
        _ ≤ 2 * uExp v := by omega
    -- Combine: `expSpectralGap * D * #{fv ≠ maj} ≤ 2 D * uCyc + 2 * uExp ≤ 2 D * (uCyc + uExp)`!
    have hD_ge1 : (1 : ℝ) ≤ (expDegree : ℝ) := by
      exact_mod_cast le_trans (by norm_num : 1 ≤ 2) two_le_expDegree
    have h1 : expSpectralGap * (expDegree : ℝ) *
        ((Finset.univ.filter fun u : Fin (dv v) => fv v u ≠ maj v).card : ℝ) ≤
        ((Finset.univ.filter fun p : Fin (dv v) × ExpLabel =>
          fv v p.1 ≠ fv v ((arithmeticExpander (dv v)).neighbor p.1 p.2)).card : ℝ) := by
      rw [hcardD] at hexp
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)).trans hexp
    have h2 : ((Finset.univ.filter fun p : Fin (dv v) × ExpLabel =>
          fv v p.1 ≠ fv v ((arithmeticExpander (dv v)).neighbor p.1 p.2)).card : ℝ) ≤
        2 * (expDegree : ℝ) * ((uCyc v : ℝ) + (uExp v : ℝ)) := by
      have hcast : ((Finset.univ.filter fun p : Fin (dv v) × ExpLabel =>
            fv v p.1 ≠ fv v ((arithmeticExpander (dv v)).neighbor p.1 p.2)).card : ℝ) ≤
          (expDegree : ℝ) * (badCyc.card : ℝ) + (expDegree : ℝ) * (badCyc.card : ℝ) +
            (badExp.card : ℝ) := by exact_mod_cast hdarts_le
      have hc1 : (badCyc.card : ℝ) ≤ (uCyc v : ℝ) := by exact_mod_cast hbadCyc_le
      have hc2 : (badExp.card : ℝ) ≤ 2 * (uExp v : ℝ) := by exact_mod_cast hbadExp_le
      nlinarith
    have h3 : expSpectralGap * (expDegree : ℝ) *
        ((Finset.univ.filter fun u : Fin (dv v) => fv v u ≠ maj v).card : ℝ) ≤
        2 * (expDegree : ℝ) * ((uCyc v : ℝ) + (uExp v : ℝ)) := h1.trans h2
    have h4 : 2 * (expDegree : ℝ) * ((expSpectralGap / 2) *
        ((Finset.univ.filter fun u : Fin (dv v) => fv v u ≠ maj v).card : ℝ)) ≤
        2 * (expDegree : ℝ) * ((uCyc v : ℝ) + (uExp v : ℝ)) := by linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  -- Step C: Every equation `i` unsatisfied by `maj` is either unsatisfied in `stage1Orig` by `σ`
  -- or has some scope occurrence `(i, j, v)` where `fv v (occIndex F i j v) ≠ maj v`.
  have hdisagree_cov :
      F.countP (fun e => !Constraint.eval CSP.paritySem maj e) ≤
        uOrig + ∑ v ∈ F.distinctVars.toFinset,
          (Finset.univ.filter fun u : Fin (dv v) => fv v u ≠ maj v).card := by
    -- Count unsatisfied indices `i : Fin F.length`!
    let U : Finset (Fin F.length) := Finset.univ.filter fun i =>
      !Constraint.eval CSP.paritySem maj F[i.1]
    let U₁ : Finset (Fin F.length) := Finset.univ.filter fun i =>
      !Constraint.eval CSP.paritySem σ ((stage1Orig F)[i.1]'(by rw [length_stage1Orig]; exact i.2))
    have hcountP_fin (l : List (Constraint Bool ℕ)) (p : Constraint Bool ℕ → Bool) :
        l.countP p = (Finset.univ.filter fun i : Fin l.length => p l[i.1]).card := by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.countP_cons, ih, Finset.card_filter, Finset.card_filter]
        change _ = ∑ i : Fin (t.length + 1), if p (a :: t)[i.1] = true then 1 else 0
        rw [Fin.sum_univ_succ]
        simp [Nat.add_comm]
    have hU_eq : F.countP (fun e => !Constraint.eval CSP.paritySem maj e) = U.card :=
      hcountP_fin F (fun e => !Constraint.eval CSP.paritySem maj e)
    have hU1_eq : uOrig = U₁.card := by
      rw [show uOrig = (stage1Orig F).countP (fun e => !Constraint.eval CSP.paritySem σ e) from rfl,
        hcountP_fin]
      refine Finset.card_bij (fun i _ => ⟨i.1, by rw [← length_stage1Orig F]; exact i.2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i _ j _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i hi
        exact ⟨⟨i.1, by rw [length_stage1Orig]; exact i.2⟩,
          by simpa [U₁] using hi, Fin.ext rfl⟩
    -- Map each `i ∈ U \ U₁` to a witness `(v, u)` in `Σ v ∈ F.distinctVars.toFinset, {u | fv v u ≠
    -- maj v}`!
    let badPairs : Finset (Σ v : ℕ, Fin (dv v)) :=
      F.distinctVars.toFinset.sigma fun v => Finset.univ.filter fun u : Fin (dv v) => fv v u ≠ maj v
    have hbadPairs_card :
        badPairs.card = ∑ v ∈ F.distinctVars.toFinset,
          (Finset.univ.filter fun u : Fin (dv v) => fv v u ≠ maj v).card :=
      Finset.card_sigma _ _
    have hex_wit : ∀ i ∈ U \ U₁, ∃ p ∈ badPairs,
        ∃ j : Fin F[i.1].scope.length,
          F[i.1].scope[j.1] = p.1 ∧ occIndex F i.1 j.1 p.1 = p.2.1 := by
      intro i hi
      have hiU := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2
      have hiU1 : Constraint.eval CSP.paritySem σ
          ((stage1Orig F)[i.1]'(by rw [length_stage1Orig]; exact i.2)) = true := by
        have := (Finset.mem_sdiff.1 hi).2
        simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at this
        simpa using this
      have hne_eval : Constraint.eval CSP.paritySem σ
          ((stage1Orig F)[i.1]'(by rw [length_stage1Orig]; exact i.2)) ≠
          Constraint.eval CSP.paritySem maj F[i.1] := by
        simp only [Bool.not_eq_true'] at hiU; rw [hiU1, hiU]; decide
      -- Therefore their mapped bit lists differ at some position `j < F[i.1].scope.length`!
      have hget : (stage1Orig F)[i.1]'(by rw [length_stage1Orig]; exact i.2) =
          ⟨F[i.1].rel, F[i.1].scope.zipIdx.map fun q => occVar q.1 (occIndex F i.1 q.2 q.1) 0⟩ := by
        simp [stage1Orig_eq]
      rw [hget] at hne_eval
      have hne_map : (F[i.1].scope.zipIdx.map fun q => σ (occVar q.1 (occIndex F i.1 q.2 q.1) 0)) ≠
          F[i.1].scope.map maj := by
        intro h; apply hne_eval; simp [Constraint.eval, List.map_map, Function.comp_def, h]
      by_contra hno
      apply hne_map
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      have hj : j < F[i.1].scope.length := by simpa using hj2
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      set v := F[i.1].scope[j]'hj
      have hv_mem : v ∈ F.distinctVars.toFinset := by
        rw [List.mem_toFinset, CSP.mem_distinctVars]
        exact List.mem_flatMap.2 ⟨F[i.1], List.getElem_mem i.2, List.getElem_mem hj⟩
      have ho_mem : (i.1, j, v) ∈ F.occurrences :=
        CSP.mem_occurrences.2 ⟨⟨i, ⟨j, hj⟩⟩, by simp [CSP.Occurrence.record, CSP.Occurrence.var, v]⟩
      have hu_lt : occIndex F i.1 j v < dv v :=
        List.idxOf_lt_length_of_mem (List.mem_filter.2 ⟨ho_mem, by simp⟩)
      by_contra hne_bit
      exact hno ⟨⟨v, ⟨occIndex F i.1 j v, hu_lt⟩⟩,
        Finset.mem_sigma.2 ⟨hv_mem, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne_bit⟩⟩,
        ⟨j, hj⟩, rfl, rfl⟩
    have hcard_sdiff : (U \ U₁).card ≤ badPairs.card := by
      let fWit : {i // i ∈ U \ U₁} → Σ v : ℕ, Fin (dv v) := fun x => (hex_wit x.1 x.2).choose
      have hf_mem : ∀ x, fWit x ∈ badPairs := fun x => (hex_wit x.1 x.2).choose_spec.1
      have hf_inj : Function.Injective fWit := by
        intro x y hxy
        obtain ⟨-, j₁, hv₁, hidx₁⟩ := (hex_wit x.1 x.2).choose_spec
        obtain ⟨-, j₂, hv₂, hidx₂⟩ := (hex_wit y.1 y.2).choose_spec
        change F[x.1.1].scope[j₁.1] = (fWit x).1 at hv₁
        change occIndex F x.1.1 j₁.1 (fWit x).1 = (fWit x).2.1 at hidx₁
        change F[y.1.1].scope[j₂.1] = (fWit y).1 at hv₂
        change occIndex F y.1.1 j₂.1 (fWit y).1 = (fWit y).2.1 at hidx₂
        have hp1 : (fWit x).1 = (fWit y).1 := congrArg Sigma.fst hxy
        have hp2 : (fWit x).2.1 = (fWit y).2.1 :=
          congrArg (fun p : Σ v : ℕ, Fin (dv v) => p.2.1) hxy
        have ho1 : (x.1.1, j₁.1, (fWit x).1) ∈ F.occurrences :=
          CSP.mem_occurrences.2 ⟨⟨x.1, j₁⟩, by
            simp [CSP.Occurrence.record, CSP.Occurrence.var, hv₁]⟩
        have ho2 : (y.1.1, j₂.1, (fWit x).1) ∈ F.occurrences :=
          CSP.mem_occurrences.2 ⟨⟨y.1, j₂⟩, by
            simp [CSP.Occurrence.record, CSP.Occurrence.var, hv₂, hp1]⟩
        have hidx_eq : occIndex F x.1.1 j₁.1 (fWit x).1 = occIndex F y.1.1 j₂.1 (fWit x).1 := by
          rw [hidx₁, hp2, ← hidx₂, hp1]
        exact Subtype.ext (Fin.ext (occIndex_inj ho1 ho2 hidx_eq).1)
      calc (U \ U₁).card = ((U \ U₁).attach).card := Finset.card_attach.symm
        _ = ((U \ U₁).attach.image fWit).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ badPairs.card := Finset.card_le_card (Finset.image_subset_iff.2 fun x _ => hf_mem x)
    rw [hU_eq, hU1_eq, ← hbadPairs_card]
    calc U.card ≤ (U₁ ∪ (U \ U₁)).card := Finset.card_le_card (by
            intro i hi; by_cases h : i ∈ U₁
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hi, h⟩))
      _ ≤ U₁.card + (U \ U₁).card := Finset.card_union_le _ _
      _ ≤ U₁.card + badPairs.card := Nat.add_le_add_left hcard_sdiff _
  have h1 : (expSpectralGap / 2) * (F.countP (fun e => !Constraint.eval CSP.paritySem maj e) : ℝ) ≤
      (expSpectralGap / 2) * (uOrig : ℝ) +
        ∑ v ∈ F.distinctVars.toFinset,
          (expSpectralGap / 2) *
            ((Finset.univ.filter fun u : Fin (dv v) => fv v u ≠ maj v).card : ℝ) := by
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdisagree_cov)
      (by linarith [expSpectralGap_pos])
  have h2 : (expSpectralGap / 2) * (uOrig : ℝ) ≤ (uOrig : ℝ) := by
    have := expSpectralGap_le_one
    nlinarith [Nat.cast_nonneg (α := ℝ) uOrig]
  have h3 : ∑ v ∈ F.distinctVars.toFinset,
        (expSpectralGap / 2) *
          ((Finset.univ.filter fun u : Fin (dv v) => fv v u ≠ maj v).card : ℝ) ≤
      ∑ v ∈ F.distinctVars.toFinset, ((uCyc v : ℝ) + (uExp v : ℝ)) :=
    Finset.sum_le_sum fun v _ => hvar_bound v
  rw [htotal]
  push_cast
  rw [Finset.sum_add_distrib] at h3
  linarith

end Papers.toc_v021a010

