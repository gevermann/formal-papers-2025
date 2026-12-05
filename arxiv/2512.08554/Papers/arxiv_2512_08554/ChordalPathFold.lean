module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalPathOpt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Child-Fold Specifications for the Induced-Path Dynamic Program

This module proves the exact specifications `pathFoldSingle_spec` and `pathFoldPair_spec` for the
child-combining folds `pathFoldSingle` and `pathFoldPair` used in the bottom-up Path DP
(Corollary 2.18, `main.tex:910-912`).
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph Cslib.Complexity

/-- Exact specification of `pathFoldSingle` across all children of `j`. -/
theorem pathFoldSingle_spec (inst : WeightedGraphInstance)
    (hpeo : IsIdentityPEO inst.g.graph) {k : ℕ} (hk : k < inst.g.n)
    {st : PathDPState} (hinv : PathDPInv inst k st)
    (x : Fin inst.g.n) (hx : x ∈ insert ⟨k, hk⟩ (rightN inst.g.graph ⟨k, hk⟩)) :
    let j : Fin inst.g.n := ⟨k, hk⟩
    let res := pathFoldSingle inst.adjBits inst.g.n st.1.1.2 st.1.2 k x.val
    OptSpec (fun S : Finset (Fin inst.g.n) ↦
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) ∧
        IsInducedPath inst.g.graph (insert x S) ∧ degIn inst.g.graph S x = 1)
      (fun S ↦ netWeight inst S {x}) res.1 ∧
    OptSpec (fun S : Finset (Fin inst.g.n) ↦
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) ∧
        IsInducedPath inst.g.graph (insert x S) ∧ degIn inst.g.graph S x = 2)
      (fun S ↦ netWeight inst S {x}) res.2 := by
  classical
  let j : Fin inst.g.n := ⟨k, hk⟩
  have hxj : j ≤ x := by
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · exact le_rfl
    · exact le_of_lt ((mem_rightN_iff inst.g.graph).mp hxR).1
  have hspec := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Prove invariant by list induction over any `Nodup` sublist of `childrenList`.
  let stepFn : Option ℤ × Option ℤ → ℕ → Option ℤ × Option ℤ := fun acc c ↦
    if adjAt inst.adjBits inst.g.n c x.val then
      let c1 := optRowEntry st.1.1.2 c x.val
      let c2 := optRowEntry st.1.2 c x.val
      (optMax acc.1 c1, optMax acc.2 (optMax (optAdd acc.1 c1) c2))
    else acc
  have hfold : ∀ (ls : List ℕ), ls.Nodup → (∀ c ∈ ls, c ∈ childrenList inst.adjBits inst.g.n k) →
      let L : Finset (Fin inst.g.n) := Finset.univ.filter fun c ↦ c.val ∈ ls
      let res := ls.foldl stepFn (none, none)
      OptSpec (fun S : Finset (Fin inst.g.n) ↦
          S ⊆ L.biUnion (elimSub inst.g.graph) ∧
          IsInducedPath inst.g.graph (insert x S) ∧ degIn inst.g.graph S x = 1)
        (fun S ↦ netWeight inst S {x}) res.1 ∧
      OptSpec (fun S : Finset (Fin inst.g.n) ↦
          S ⊆ L.biUnion (elimSub inst.g.graph) ∧
          IsInducedPath inst.g.graph (insert x S) ∧ degIn inst.g.graph S x = 2)
        (fun S ↦ netWeight inst S {x}) res.2 := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil =>
      intro _ _
      have hL : (Finset.univ.filter fun c : Fin inst.g.n ↦ c.val ∈ ([] : List ℕ)) = ∅ := by
        ext c; simp
      constructor
      · refine optSpec_congr (fun S ↦ ?_) (fun _ h ↦ h.elim)
          (optSpec_none (fun S ↦ netWeight inst S {x}))
        simp only [hL, Finset.biUnion_empty, Finset.subset_empty, false_iff, not_and]
        rintro rfl _ h1; rw [degIn_empty] at h1; omega
      · refine optSpec_congr (fun S ↦ ?_) (fun _ h ↦ h.elim)
          (optSpec_none (fun S ↦ netWeight inst S {x}))
        simp only [hL, Finset.biUnion_empty, Finset.subset_empty, false_iff, not_and]
        rintro rfl _ h2; rw [degIn_empty] at h2; omega
    | append_singleton ls c ih =>
      intro hnd hmem
      have hnd_ls : ls.Nodup := (List.nodup_append.mp hnd).1
      have hc_not_ls : c ∉ ls := fun h ↦ (List.nodup_append.mp hnd).2.2 c h c (by simp) rfl
      have hmem_ls : ∀ a ∈ ls, a ∈ childrenList inst.adjBits inst.g.n k :=
        fun a ha ↦ hmem a (List.mem_append_left _ ha)
      obtain ⟨hcn, hc_child⟩ := (mem_childrenList_iff inst j c).mp (hmem c (by simp))
      let cf : Fin inst.g.n := ⟨c, hcn⟩
      let L : Finset (Fin inst.g.n) := Finset.univ.filter fun a ↦ a.val ∈ ls
      let L' : Finset (Fin inst.g.n) := Finset.univ.filter fun a ↦ a.val ∈ ls ++ [c]
      have hL_sub : L ⊆ elimChildren inst.g.graph j := fun a ha ↦ by
        obtain ⟨_, ha'⟩ := (mem_childrenList_iff inst j a.val).mp
          (hmem_ls a.val (Finset.mem_filter.mp ha).2)
        exact ha'
      have hL'_eq : L' = insert cf L := by
        ext a; simp only [L', L, cf, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | h)
          · exact Or.inr rfl
          · exact Or.inl h
      have hcf_notL : cf ∉ L := fun h ↦ hc_not_ls (Finset.mem_filter.mp h).2
      have hL'_sub : L' ⊆ elimChildren inst.g.graph j := by
        rw [hL'_eq]; exact Finset.insert_subset_iff.mpr ⟨hc_child, hL_sub⟩
      have hsub_L : L.biUnion (elimSub inst.g.graph) ⊆ L'.biUnion (elimSub inst.g.graph) := by
        rw [hL'_eq, Finset.biUnion_insert]; exact Finset.subset_union_right
      have hsub_cf : elimSub inst.g.graph cf ⊆ L'.biUnion (elimSub inst.g.graph) := by
        rw [hL'_eq, Finset.biUnion_insert]; exact Finset.subset_union_left
      have hdisj_sub : Disjoint (L.biUnion (elimSub inst.g.graph)) (elimSub inst.g.graph cf) := by
        rw [Finset.disjoint_biUnion_left]
        intro a ha
        exact elimSub_disjoint_children inst.g.graph (hL_sub ha) hc_child
          (fun h ↦ hcf_notL (h ▸ ha))
      obtain ⟨ih1, ih2⟩ := ih hnd_ls hmem_ls
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := ls.foldl stepFn (none, none)
      have hcx : cf < x := lt_of_lt_of_le (mem_elimChildren_lt inst.g.graph hc_child) hxj
      have hiff_x : adjAt inst.adjBits inst.g.n c x.val = true ↔ x ∈ rightN inst.g.graph cf := by
        change adjAt inst.adjBits inst.g.n cf.val x.val = true ↔ _
        rw [adjAt_fin, mem_rightN_iff]; exact ⟨fun h ↦ ⟨hcx, h⟩, fun h ↦ h.2⟩
      have hnet_add : ∀ S₁ S₂ : Finset (Fin inst.g.n),
          S₁ ⊆ L.biUnion (elimSub inst.g.graph) → S₂ ⊆ elimSub inst.g.graph cf →
          netWeight inst (S₁ ∪ S₂) {x} = netWeight inst S₁ {x} + netWeight inst S₂ {x} := by
        intro S₁ S₂ h1 h2
        have hS1_all : S₁ ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) :=
          Subset.trans h1 (Finset.biUnion_subset_biUnion_of_subset_left _ hL_sub)
        have hS2_all : S₂ ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) :=
          fun u hu ↦ Finset.mem_biUnion.mpr ⟨cf, hc_child, h2 hu⟩
        have hU_all : S₁ ∪ S₂ ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) :=
          Finset.union_subset hS1_all hS2_all
        have hJsub : ({x} : Finset (Fin inst.g.n)) ⊆ insert j (rightN inst.g.graph j) :=
          Finset.singleton_subset_iff.mpr hx
        rw [netWeight_biUnion_children inst hpeo j hJsub hU_all,
          netWeight_biUnion_children inst hpeo j hJsub hS1_all,
          netWeight_biUnion_children inst hpeo j hJsub hS2_all, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        by_cases hac : a = cf
        · subst hac
          have h1e : S₁ ∩ elimSub inst.g.graph cf = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1 hdisj_sub)
          rw [Finset.union_inter_distrib_right, h1e, Finset.empty_union, netWeight_empty_left,
            zero_add]
        · have h2e : S₂ ∩ elimSub inst.g.graph a = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp
              (Disjoint.mono_left h2 (elimSub_disjoint_children inst.g.graph hc_child ha
                (Ne.symm hac)))
          rw [Finset.union_inter_distrib_right, h2e, Finset.union_empty, netWeight_empty_left,
            add_zero]
      -- Decompose `S ⊆ L'.biUnion elimSub` into `S₁` (on `L`) and `S₂` (on `cf`).
      have hdecomp : ∀ S : Finset (Fin inst.g.n), S ⊆ L'.biUnion (elimSub inst.g.graph) →
          S = (S ∩ L.biUnion (elimSub inst.g.graph)) ∪ (S ∩ elimSub inst.g.graph cf) := by
        intro S hS; ext u; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hu
          have h' := hS hu
          rw [hL'_eq, Finset.biUnion_insert, Finset.mem_union] at h'
          exact h'.elim (fun h ↦ Or.inr ⟨hu, h⟩) (fun h ↦ Or.inl ⟨hu, h⟩)
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hpath_split : ∀ S₁ S₂ : Finset (Fin inst.g.n),
          S₁ ⊆ L.biUnion (elimSub inst.g.graph) → S₂ ⊆ elimSub inst.g.graph cf →
          (IsInducedPath inst.g.graph (insert x (S₁ ∪ S₂)) ↔
            degIn inst.g.graph S₁ x + degIn inst.g.graph S₂ x ≤ 2 ∧
            IsInducedPath inst.g.graph (insert x S₁) ∧
            (if x ∈ rightN inst.g.graph cf then IsInducedPath inst.g.graph (insert x S₂)
             else S₂ = ∅)) := by
        intro S₁ S₂ h1 h2
        have hdisj12 : Disjoint S₁ S₂ := Disjoint.mono h1 h2 hdisj_sub
        have hUsub : S₁ ∪ S₂ ⊆ L'.biUnion (elimSub inst.g.graph) := by
          rw [hL'_eq, Finset.biUnion_insert]
          exact Finset.union_subset (Subset.trans h1 Finset.subset_union_right)
            (Subset.trans h2 Finset.subset_union_left)
        have hI1 : ∀ a ∈ L, (S₁ ∪ S₂) ∩ elimSub inst.g.graph a = S₁ ∩ elimSub inst.g.graph a := by
          intro a ha
          have h2e : S₂ ∩ elimSub inst.g.graph a = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2
              (elimSub_disjoint_children inst.g.graph hc_child (hL_sub ha)
                (fun h ↦ hcf_notL (h ▸ ha))))
          rw [Finset.union_inter_distrib_right, h2e, Finset.union_empty]
        have hI2 : (S₁ ∪ S₂) ∩ elimSub inst.g.graph cf = S₂ := by
          have h1e : S₁ ∩ elimSub inst.g.graph cf = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1 hdisj_sub)
          rw [Finset.union_inter_distrib_right, h1e, Finset.empty_union,
            Finset.inter_eq_left.mpr h2]
        rw [isInducedPath_single_children_iff inst.g.graph hpeo j hx hL'_sub hUsub,
          isInducedPath_single_children_iff inst.g.graph hpeo j hx hL_sub h1,
          degIn_union_disjoint inst.g.graph hdisj12, hL'_eq]
        constructor
        · rintro ⟨hd, hall⟩
          refine ⟨hd, ⟨by omega, fun a ha ↦ ?_⟩, ?_⟩
          · have h := hall a (Finset.mem_insert_of_mem ha); rwa [hI1 a ha] at h
          · have h := hall cf (Finset.mem_insert_self cf L); rwa [hI2] at h
        · rintro ⟨hd, ⟨_, hall1⟩, h2p⟩
          refine ⟨hd, fun a ha ↦ ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | haL
          · rwa [hI2]
          · rw [hI1 a haL]; exact hall1 a haL
      by_cases hxc : x ∈ rightN inst.g.graph cf
      · -- Case `x ∈ rightN cf`: `stepFn` folds `c1` and `c2`.
        have hstep_eq : stepFn acc c =
            (optMax acc.1 (optRowEntry st.1.1.2 c x.val),
             optMax acc.2 (optMax (optAdd acc.1 (optRowEntry st.1.1.2 c x.val))
               (optRowEntry st.1.2 c x.val))) := by
          simp [stepFn, hiff_x.mpr hxc]
        rw [hstep_eq]
        obtain ⟨hc1, hc2⟩ := (hspec cf (mem_elimChildren_lt inst.g.graph hc_child)).2.2.1 x hxc
        have hS_emp_of_d0 : ∀ S₀ : Finset (Fin inst.g.n), S₀ ⊆ L'.biUnion (elimSub inst.g.graph) →
            IsInducedPath inst.g.graph (insert x S₀) → degIn inst.g.graph S₀ x = 0 → S₀ = ∅ := by
          intro S₀ hS₀ hP₀ hd0
          have hdisj : Disjoint ({x} : Finset (Fin inst.g.n)) S₀ := by
            rw [Finset.disjoint_singleton_left]
            intro hxS
            obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp (hS₀ hxS)
            have hlt : x < j := lt_of_le_of_lt (mem_elimSub_le inst.g.graph hxa)
              (mem_elimChildren_lt inst.g.graph (hL'_sub ha))
            rcases Finset.mem_insert.mp hx with rfl | hR
            · exact lt_irrefl _ hlt
            · exact lt_asymm hlt ((mem_rightN_iff inst.g.graph).mp hR).1
          exact eq_empty_of_isInducedTree_of_degIn_zero inst.g.graph
            (by simpa [Finset.singleton_union] using hP₀.isInducedTree)
            ⟨x, Finset.mem_singleton_self x⟩ hdisj (fun z hz ↦ by
              rw [Finset.mem_singleton.mp hz]; exact hd0)
        constructor
        · refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ rfl) (optSpec_optMax ih1 hc1)
          constructor
          · rintro (⟨h1, hP, hd⟩ | ⟨h2, hP, hd⟩)
            · exact ⟨Subset.trans h1 hsub_L, hP, hd⟩
            · exact ⟨Subset.trans h2 hsub_cf, hP, hd⟩
          · rintro ⟨hSsub, hP, hd1⟩
            let S₁ := S ∩ L.biUnion (elimSub inst.g.graph)
            let S₂ := S ∩ elimSub inst.g.graph cf
            have h1 : S₁ ⊆ L.biUnion (elimSub inst.g.graph) := Finset.inter_subset_right
            have h2 : S₂ ⊆ elimSub inst.g.graph cf := Finset.inter_subset_right
            have hSeq : S = S₁ ∪ S₂ := hdecomp S hSsub
            have hdisj12 : Disjoint S₁ S₂ := Disjoint.mono h1 h2 hdisj_sub
            have hsp := (hpath_split S₁ S₂ h1 h2).mp (hSeq ▸ hP)
            rw [ite_eq_left hxc] at hsp
            have hsumd : degIn inst.g.graph S₁ x + degIn inst.g.graph S₂ x = 1 := by
              rw [← degIn_union_disjoint inst.g.graph hdisj12, ← hSeq]; exact hd1
            by_cases hd2 : degIn inst.g.graph S₂ x = 0
            · have hS2e : S₂ = ∅ := hS_emp_of_d0 S₂ (Subset.trans h2 hsub_cf) hsp.2.2 hd2
              have hS_eq1 : S = S₁ := by rw [hSeq, hS2e, Finset.union_empty]
              left; exact ⟨hS_eq1 ▸ h1, hP, hd1⟩
            · have hd1z : degIn inst.g.graph S₁ x = 0 := by omega
              have hS1e : S₁ = ∅ := hS_emp_of_d0 S₁ (Subset.trans h1 hsub_L) hsp.2.1 hd1z
              have hS_eq2 : S = S₂ := by rw [hSeq, hS1e, Finset.empty_union]
              right; exact ⟨hS_eq2 ▸ h2, hP, hd1⟩
        · have hpair_spec := optSpec_image
            (fun p : Finset (Fin inst.g.n) × Finset (Fin inst.g.n) ↦ p.1 ∪ p.2)
            (Q := fun S ↦ ∃ S₁ S₂,
              (S₁ ⊆ L.biUnion (elimSub inst.g.graph) ∧ IsInducedPath inst.g.graph (insert x S₁) ∧
                degIn inst.g.graph S₁ x = 1) ∧
              (S₂ ⊆ elimSub inst.g.graph cf ∧ IsInducedPath inst.g.graph (insert x S₂) ∧
                degIn inst.g.graph S₂ x = 1) ∧ S₁ ∪ S₂ = S)
            (g := fun S ↦ netWeight inst S {x})
            (by intro S; exact ⟨fun ⟨S₁, S₂, h1, h2, hU⟩ ↦ ⟨(S₁, S₂), ⟨h1, h2⟩, hU⟩,
              fun ⟨⟨S₁, S₂⟩, ⟨h1, h2⟩, hU⟩ ↦ ⟨S₁, S₂, h1, h2, hU⟩⟩)
            (by rintro ⟨S₁, S₂⟩ ⟨h1, h2⟩; exact hnet_add S₁ S₂ h1.1 h2.1)
            (optSpec_optAdd ih1 hc1)
          refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ rfl)
            (optSpec_optMax ih2 (optSpec_optMax hpair_spec hc2))
          constructor
          · rintro (⟨h1, hP, hd⟩ | (⟨S₁, S₂, h1, h2, rfl⟩ | ⟨h2, hP, hd⟩))
            · exact ⟨Subset.trans h1 hsub_L, hP, hd⟩
            · refine ⟨Finset.union_subset (Subset.trans h1.1 hsub_L) (Subset.trans h2.1 hsub_cf),
                ?_, ?_⟩
              · rw [hpath_split S₁ S₂ h1.1 h2.1, ite_eq_left hxc]
                exact ⟨by omega, h1.2.1, h2.2.1⟩
              · rw [degIn_union_disjoint inst.g.graph (Disjoint.mono h1.1 h2.1 hdisj_sub)]; omega
            · exact ⟨Subset.trans h2 hsub_cf, hP, hd⟩
          · rintro ⟨hSsub, hP, hd2⟩
            let S₁ := S ∩ L.biUnion (elimSub inst.g.graph)
            let S₂ := S ∩ elimSub inst.g.graph cf
            have h1 : S₁ ⊆ L.biUnion (elimSub inst.g.graph) := Finset.inter_subset_right
            have h2 : S₂ ⊆ elimSub inst.g.graph cf := Finset.inter_subset_right
            have hSeq : S = S₁ ∪ S₂ := hdecomp S hSsub
            have hdisj12 : Disjoint S₁ S₂ := Disjoint.mono h1 h2 hdisj_sub
            have hsp := (hpath_split S₁ S₂ h1 h2).mp (hSeq ▸ hP)
            rw [ite_eq_left hxc] at hsp
            have hsumd : degIn inst.g.graph S₁ x + degIn inst.g.graph S₂ x = 2 := by
              rw [← degIn_union_disjoint inst.g.graph hdisj12, ← hSeq]; exact hd2
            have hcases : degIn inst.g.graph S₂ x = 0 ∨
                (degIn inst.g.graph S₁ x = 1 ∧ degIn inst.g.graph S₂ x = 1) ∨
                degIn inst.g.graph S₁ x = 0 := by omega
            rcases hcases with hd2z | ⟨ha, hb⟩ | hd1z
            · have hS2e : S₂ = ∅ := hS_emp_of_d0 S₂ (Subset.trans h2 hsub_cf) hsp.2.2 hd2z
              have hS_eq1 : S = S₁ := by rw [hSeq, hS2e, Finset.union_empty]
              left; exact ⟨hS_eq1 ▸ h1, hP, hd2⟩
            · right; left; exact ⟨S₁, S₂, ⟨h1, hsp.2.1, ha⟩, ⟨h2, hsp.2.2, hb⟩, hSeq.symm⟩
            · have hS1e : S₁ = ∅ := hS_emp_of_d0 S₁ (Subset.trans h1 hsub_L) hsp.2.1 hd1z
              have hS_eq2 : S = S₂ := by rw [hSeq, hS1e, Finset.empty_union]
              right; right; exact ⟨hS_eq2 ▸ h2, hP, hd2⟩
      · -- Case `x ∉ rightN cf`: `S₂ = ∅` necessarily, so `stepFn` is identity.
        have hstep_eq : stepFn acc c = acc := by
          simp [stepFn, Bool.eq_false_iff.mpr (mt hiff_x.mp hxc)]
        rw [hstep_eq]
        have hiff_P : ∀ d : ℕ, ∀ S : Finset (Fin inst.g.n),
            (S ⊆ L.biUnion (elimSub inst.g.graph) ∧ IsInducedPath inst.g.graph (insert x S) ∧
              degIn inst.g.graph S x = d) ↔
            (S ⊆ L'.biUnion (elimSub inst.g.graph) ∧ IsInducedPath inst.g.graph (insert x S) ∧
              degIn inst.g.graph S x = d) := by
          intro d S
          constructor
          · rintro ⟨h1, hP, hd⟩
            exact ⟨Subset.trans h1 hsub_L, hP, hd⟩
          · rintro ⟨hSsub, hP, hd⟩
            let S₁ := S ∩ L.biUnion (elimSub inst.g.graph)
            let S₂ := S ∩ elimSub inst.g.graph cf
            have h1 : S₁ ⊆ L.biUnion (elimSub inst.g.graph) := Finset.inter_subset_right
            have h2 : S₂ ⊆ elimSub inst.g.graph cf := Finset.inter_subset_right
            have hSeq : S = S₁ ∪ S₂ := hdecomp S hSsub
            have hsp := (hpath_split S₁ S₂ h1 h2).mp (hSeq ▸ hP)
            rw [ite_eq_right hxc] at hsp
            have hS_eq1 : S = S₁ := by rw [hSeq, hsp.2.2, Finset.union_empty]
            exact ⟨hS_eq1 ▸ h1, hP, hd⟩
        exact ⟨optSpec_congr (hiff_P 1) (fun _ _ ↦ rfl) ih1,
          optSpec_congr (hiff_P 2) (fun _ _ ↦ rfl) ih2⟩
  have hfull := hfold (childrenList inst.adjBits inst.g.n k) (List.nodup_range.filter _)
    (fun _ h ↦ h)
  have hL_eq : (Finset.univ.filter fun c : Fin inst.g.n ↦
      c.val ∈ childrenList inst.adjBits inst.g.n k) = elimChildren inst.g.graph j := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ((mem_childrenList_iff inst j c.val).mp h).2,
      fun h ↦ (mem_childrenList_iff inst j c.val).mpr ⟨c.isLt, h⟩⟩
  simpa only [pathFoldSingle_formula, stepFn, hL_eq] using hfull

/-- Exact specification of `pathFoldPair` across all children of `j`. -/
theorem pathFoldPair_spec (inst : WeightedGraphInstance)
    (hpeo : IsIdentityPEO inst.g.graph) {k : ℕ} (hk : k < inst.g.n)
    {st : PathDPState} (hinv : PathDPInv inst k st)
    (x y : Fin inst.g.n) (hx : x ∈ insert ⟨k, hk⟩ (rightN inst.g.graph ⟨k, hk⟩))
    (hy : y ∈ insert ⟨k, hk⟩ (rightN inst.g.graph ⟨k, hk⟩)) (hxy : x ≠ y) :
    let j : Fin inst.g.n := ⟨k, hk⟩
    let res := pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k x.val y.val
    OptSpec (fun S : Finset (Fin inst.g.n) ↦
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) ∧
        IsInducedPath inst.g.graph ({x, y} ∪ S) ∧
        degIn inst.g.graph S x = 1 ∧ degIn inst.g.graph S y = 0)
      (fun S ↦ netWeight inst S {x, y}) res.1.1 ∧
    OptSpec (fun S : Finset (Fin inst.g.n) ↦
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) ∧
        IsInducedPath inst.g.graph ({x, y} ∪ S) ∧
        degIn inst.g.graph S x = 0 ∧ degIn inst.g.graph S y = 1)
      (fun S ↦ netWeight inst S {x, y}) res.1.2 ∧
    OptSpec (fun S : Finset (Fin inst.g.n) ↦
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) ∧
        IsInducedPath inst.g.graph ({x, y} ∪ S) ∧
        degIn inst.g.graph S x = 1 ∧ degIn inst.g.graph S y = 1)
      (fun S ↦ netWeight inst S {x, y}) res.2 := by
  classical
  let j : Fin inst.g.n := ⟨k, hk⟩
  have hxj : j ≤ x := by
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · exact le_rfl
    · exact le_of_lt ((mem_rightN_iff inst.g.graph).mp hxR).1
  have hyj : j ≤ y := by
    rcases Finset.mem_insert.mp hy with rfl | hyR
    · exact le_rfl
    · exact le_of_lt ((mem_rightN_iff inst.g.graph).mp hyR).1
  have hspec := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hJsub : ({x, y} : Finset (Fin inst.g.n)) ⊆ insert j (rightN inst.g.graph j) := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · rw [Finset.mem_singleton.mp hz']; exact hy
  let stepFn : ((Option ℤ × Option ℤ) × Option ℤ) → ℕ → ((Option ℤ × Option ℤ) × Option ℤ) :=
    fun acc c ↦
      let hxB := adjAt inst.adjBits inst.g.n c x.val
      let hyB := adjAt inst.adjBits inst.g.n c y.val
      let c10 := if hxB && hyB then optRowEntry (st.2.1.getD c []) x.val y.val
                 else if hxB then optRowEntry st.1.1.2 c x.val else none
      let c01 := if hxB && hyB then optRowEntry (st.2.1.getD c []) y.val x.val
                 else if hyB then optRowEntry st.1.1.2 c y.val else none
      let c11 := if hxB && hyB then optRowEntry (st.2.2.getD c []) x.val y.val else none
      ((optMax acc.1.1 c10, optMax acc.1.2 c01),
       optMax acc.2 (optMax c11 (optMax (optAdd acc.1.1 c01) (optAdd acc.1.2 c10))))
  have hfold : ∀ (ls : List ℕ), ls.Nodup → (∀ c ∈ ls, c ∈ childrenList inst.adjBits inst.g.n k) →
      let L : Finset (Fin inst.g.n) := Finset.univ.filter fun c ↦ c.val ∈ ls
      let res := ls.foldl stepFn ((none, none), none)
      OptSpec (fun S : Finset (Fin inst.g.n) ↦
          S ⊆ L.biUnion (elimSub inst.g.graph) ∧ IsInducedPath inst.g.graph ({x, y} ∪ S) ∧
          degIn inst.g.graph S x = 1 ∧ degIn inst.g.graph S y = 0)
        (fun S ↦ netWeight inst S {x, y}) res.1.1 ∧
      OptSpec (fun S : Finset (Fin inst.g.n) ↦
          S ⊆ L.biUnion (elimSub inst.g.graph) ∧ IsInducedPath inst.g.graph ({x, y} ∪ S) ∧
          degIn inst.g.graph S x = 0 ∧ degIn inst.g.graph S y = 1)
        (fun S ↦ netWeight inst S {x, y}) res.1.2 ∧
      OptSpec (fun S : Finset (Fin inst.g.n) ↦
          S ⊆ L.biUnion (elimSub inst.g.graph) ∧ IsInducedPath inst.g.graph ({x, y} ∪ S) ∧
          degIn inst.g.graph S x = 1 ∧ degIn inst.g.graph S y = 1)
        (fun S ↦ netWeight inst S {x, y}) res.2 := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil =>
      intro _ _
      have hL : (Finset.univ.filter fun c : Fin inst.g.n ↦ c.val ∈ ([] : List ℕ)) = ∅ := by
        ext c; simp
      refine ⟨?_, ?_, ?_⟩
      · refine optSpec_congr (fun S ↦ ?_) (fun _ h ↦ h.elim)
          (optSpec_none (fun S ↦ netWeight inst S {x, y}))
        simp only [hL, Finset.biUnion_empty, Finset.subset_empty, false_iff, not_and]
        rintro rfl _ h1 _; rw [degIn_empty] at h1; omega
      · refine optSpec_congr (fun S ↦ ?_) (fun _ h ↦ h.elim)
          (optSpec_none (fun S ↦ netWeight inst S {x, y}))
        simp only [hL, Finset.biUnion_empty, Finset.subset_empty, false_iff, not_and]
        rintro rfl _ _ h1; rw [degIn_empty] at h1; omega
      · refine optSpec_congr (fun S ↦ ?_) (fun _ h ↦ h.elim)
          (optSpec_none (fun S ↦ netWeight inst S {x, y}))
        simp only [hL, Finset.biUnion_empty, Finset.subset_empty, false_iff, not_and]
        rintro rfl _ h1 _; rw [degIn_empty] at h1; omega
    | append_singleton ls c ih =>
      intro hnd hmem
      have hnd_ls : ls.Nodup := (List.nodup_append.mp hnd).1
      have hc_not_ls : c ∉ ls := fun h ↦ (List.nodup_append.mp hnd).2.2 c h c (by simp) rfl
      have hmem_ls : ∀ a ∈ ls, a ∈ childrenList inst.adjBits inst.g.n k :=
        fun a ha ↦ hmem a (List.mem_append_left _ ha)
      obtain ⟨hcn, hc_child⟩ := (mem_childrenList_iff inst j c).mp (hmem c (by simp))
      let cf : Fin inst.g.n := ⟨c, hcn⟩
      let L : Finset (Fin inst.g.n) := Finset.univ.filter fun a ↦ a.val ∈ ls
      let L' : Finset (Fin inst.g.n) := Finset.univ.filter fun a ↦ a.val ∈ ls ++ [c]
      have hL_sub : L ⊆ elimChildren inst.g.graph j := fun a ha ↦
        ((mem_childrenList_iff inst j a.val).mp (hmem_ls a.val (Finset.mem_filter.mp ha).2)).2
      have hL'_eq : L' = insert cf L := by
        ext a; simp only [L', L, cf, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, List.mem_append, List.mem_singleton]
        exact ⟨fun h ↦ h.elim Or.inr (fun he ↦ Or.inl (Fin.ext he)),
          fun h ↦ h.elim (fun he ↦ Or.inr (congrArg Fin.val he)) Or.inl⟩
      have hcf_notL : cf ∉ L := fun h ↦ hc_not_ls (Finset.mem_filter.mp h).2
      have hL'_sub : L' ⊆ elimChildren inst.g.graph j := by
        rw [hL'_eq]; exact Finset.insert_subset_iff.mpr ⟨hc_child, hL_sub⟩
      have hsub_L : L.biUnion (elimSub inst.g.graph) ⊆ L'.biUnion (elimSub inst.g.graph) := by
        rw [hL'_eq, Finset.biUnion_insert]; exact Finset.subset_union_right
      have hsub_cf : elimSub inst.g.graph cf ⊆ L'.biUnion (elimSub inst.g.graph) := by
        rw [hL'_eq, Finset.biUnion_insert]; exact Finset.subset_union_left
      have hdisj_sub : Disjoint (L.biUnion (elimSub inst.g.graph)) (elimSub inst.g.graph cf) := by
        rw [Finset.disjoint_biUnion_left]
        intro a ha
        exact elimSub_disjoint_children inst.g.graph (hL_sub ha) hc_child
          (fun h ↦ hcf_notL (h ▸ ha))
      obtain ⟨ih10, ih01, ih11⟩ := ih hnd_ls hmem_ls
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := ls.foldl stepFn ((none, none), none)
      have hcx : cf < x := lt_of_lt_of_le (mem_elimChildren_lt inst.g.graph hc_child) hxj
      have hcy : cf < y := lt_of_lt_of_le (mem_elimChildren_lt inst.g.graph hc_child) hyj
      have hix : adjAt inst.adjBits inst.g.n c x.val = true ↔ x ∈ rightN inst.g.graph cf := by
        change adjAt inst.adjBits inst.g.n cf.val x.val = true ↔ _
        rw [adjAt_fin, mem_rightN_iff]; exact ⟨fun h ↦ ⟨hcx, h⟩, fun h ↦ h.2⟩
      have hiy : adjAt inst.adjBits inst.g.n c y.val = true ↔ y ∈ rightN inst.g.graph cf := by
        change adjAt inst.adjBits inst.g.n cf.val y.val = true ↔ _
        rw [adjAt_fin, mem_rightN_iff]; exact ⟨fun h ↦ ⟨hcy, h⟩, fun h ↦ h.2⟩
      -- Characterize the 3 child contributions `c10`, `c01`, `c11` in terms of `elimSub cf`.
      set hxB := adjAt inst.adjBits inst.g.n c x.val
      set hyB := adjAt inst.adjBits inst.g.n c y.val
      set c10 := if hxB && hyB then optRowEntry (st.2.1.getD c []) x.val y.val
                 else if hxB then optRowEntry st.1.1.2 c x.val else none
      set c01 := if hxB && hyB then optRowEntry (st.2.1.getD c []) y.val x.val
                 else if hyB then optRowEntry st.1.1.2 c y.val else none
      set c11 := if hxB && hyB then optRowEntry (st.2.2.getD c []) x.val y.val else none
      have hcf_sub_L' : ({cf} : Finset (Fin inst.g.n)) ⊆ elimChildren inst.g.graph j :=
        Finset.singleton_subset_iff.mpr hc_child
      have hcf_single_iff : ∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph cf →
          (IsInducedPath inst.g.graph ({x, y} ∪ S) ↔
            degIn inst.g.graph S x ≤ 1 ∧ degIn inst.g.graph S y ≤ 1 ∧
            if x ∈ rightN inst.g.graph cf ∧ y ∈ rightN inst.g.graph cf then
              IsInducedPath inst.g.graph ({x, y} ∪ S)
            else if x ∈ rightN inst.g.graph cf then
              IsInducedPath inst.g.graph (insert x S) ∧ degIn inst.g.graph S x ≤ 1
            else if y ∈ rightN inst.g.graph cf then
              IsInducedPath inst.g.graph (insert y S) ∧ degIn inst.g.graph S y ≤ 1
            else S = ∅) := by
        intro S hS
        have hS' : S ⊆ ({cf} : Finset (Fin inst.g.n)).biUnion (elimSub inst.g.graph) := by
          simpa using hS
        have h := isInducedPath_pair_children_iff inst.g.graph hpeo j hx hy hxy hcf_sub_L' hS'
        simpa [Finset.inter_eq_left.mpr hS] using h
      have hc_net_eq_x : ∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph cf →
          y ∉ rightN inst.g.graph cf → netWeight inst S {x, y} = netWeight inst S {x} := by
        intro S hS hyc
        rw [netWeight_eq, netWeight_eq]; congr 1
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        congr 1; ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hax | hay, hadj⟩
          · exact ⟨hax, hadj⟩
          · exfalso
            rw [hay] at hadj
            have hy_notc : y ∉ elimSub inst.g.graph cf := by
              intro hyin
              have hlt : y < j := lt_of_le_of_lt (mem_elimSub_le inst.g.graph hyin)
                (mem_elimChildren_lt inst.g.graph hc_child)
              rcases Finset.mem_insert.mp hy with rfl | hR
              · exact lt_irrefl _ hlt
              · exact lt_asymm hlt ((mem_rightN_iff inst.g.graph).mp hR).1
            exact hyc (adj_mem_rightN_of_mem_elimSub inst.g.graph hpeo (hS hu) hy_notc hadj)
        · rintro ⟨rfl, hadj⟩; exact ⟨Or.inl rfl, hadj⟩
      have hc_net_eq_y : ∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph cf →
          x ∉ rightN inst.g.graph cf → netWeight inst S {x, y} = netWeight inst S {y} := by
        intro S hS hxc
        rw [netWeight_eq, netWeight_eq]; congr 1
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        congr 1; ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hax | hay, hadj⟩
          · exfalso
            rw [hax] at hadj
            have hx_notc : x ∉ elimSub inst.g.graph cf := by
              intro hxin
              have hlt : x < j := lt_of_le_of_lt (mem_elimSub_le inst.g.graph hxin)
                (mem_elimChildren_lt inst.g.graph hc_child)
              rcases Finset.mem_insert.mp hx with rfl | hR
              · exact lt_irrefl _ hlt
              · exact lt_asymm hlt ((mem_rightN_iff inst.g.graph).mp hR).1
            exact hxc (adj_mem_rightN_of_mem_elimSub inst.g.graph hpeo (hS hu) hx_notc hadj)
          · exact ⟨hay, hadj⟩
        · rintro ⟨rfl, hadj⟩; exact ⟨Or.inr rfl, hadj⟩
      have hc10_spec : OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph cf ∧
          IsInducedPath inst.g.graph ({x, y} ∪ S) ∧
          degIn inst.g.graph S x = 1 ∧ degIn inst.g.graph S y = 0)
          (fun S ↦ netWeight inst S {x, y}) c10 := by
        by_cases hxc : x ∈ rightN inst.g.graph cf <;> by_cases hyc : y ∈ rightN inst.g.graph cf
        · have hc10e : c10 = optRowEntry (st.2.1.getD c []) x.val y.val := by
            simp [c10, hxB, hyB, hix.mpr hxc, hiy.mpr hyc]
          rw [hc10e]
          exact (hspec cf (mem_elimChildren_lt inst.g.graph hc_child)).2.2.2 x hxc y hyc hxy |>.1
        · have hc10e : c10 = optRowEntry st.1.1.2 c x.val := by
            simp [c10, hxB, hyB, hix.mpr hxc, Bool.eq_false_iff.mpr (mt hiy.mp hyc)]
          rw [hc10e]
          have h1 := (hspec cf (mem_elimChildren_lt inst.g.graph hc_child)).2.2.1 x hxc |>.1
          refine optSpec_congr (fun S ↦ ?_) (fun S hS ↦ (hc_net_eq_x S hS.1 hyc).symm) h1
          constructor
          · rintro ⟨hS, hP, hdx⟩
            have hdy : degIn inst.g.graph S y = 0 := by
              have h0 := degIn_eq_zero_of_notMem_rightN inst.g.graph hpeo hc_child hy hyc S
              rwa [Finset.inter_eq_left.mpr hS] at h0
            refine ⟨hS, (hcf_single_iff S hS).mpr ?_, hdx, hdy⟩
            rw [ite_eq_right (by tauto), ite_eq_left hxc]; exact ⟨by omega, by omega, hP, by omega⟩
          · rintro ⟨hS, hP, hdx, _⟩
            have h := (hcf_single_iff S hS).mp hP
            rw [ite_eq_right (by tauto), ite_eq_left hxc] at h
            exact ⟨hS, h.2.2.1, hdx⟩
        · have hc10e : c10 = none := by
            simp [c10, hxB, hyB, Bool.eq_false_iff.mpr (mt hix.mp hxc)]
          rw [hc10e]
          rintro S ⟨hS, _, hdx, _⟩
          have h0 := degIn_eq_zero_of_notMem_rightN inst.g.graph hpeo hc_child hx hxc S
          rw [Finset.inter_eq_left.mpr hS] at h0; omega
        · have hc10e : c10 = none := by
            simp [c10, hxB, hyB, Bool.eq_false_iff.mpr (mt hix.mp hxc)]
          rw [hc10e]
          rintro S ⟨hS, _, hdx, _⟩
          have h0 := degIn_eq_zero_of_notMem_rightN inst.g.graph hpeo hc_child hx hxc S
          rw [Finset.inter_eq_left.mpr hS] at h0; omega
      have hc01_spec : OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph cf ∧
          IsInducedPath inst.g.graph ({x, y} ∪ S) ∧
          degIn inst.g.graph S x = 0 ∧ degIn inst.g.graph S y = 1)
          (fun S ↦ netWeight inst S {x, y}) c01 := by
        by_cases hxc : x ∈ rightN inst.g.graph cf <;> by_cases hyc : y ∈ rightN inst.g.graph cf
        · have hc01e : c01 = optRowEntry (st.2.1.getD c []) y.val x.val := by
            simp [c01, hxB, hyB, hix.mpr hxc, hiy.mpr hyc]
          rw [hc01e]
          have h1 := (hspec cf (mem_elimChildren_lt inst.g.graph hc_child)).2.2.2
            y hyc x hxc hxy.symm |>.1
          have hcomm : ({y, x} : Finset (Fin inst.g.n)) = {x, y} := Finset.pair_comm y x
          refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ by rw [hcomm]) h1
          rw [hcomm]; tauto
        · have hc01e : c01 = none := by
            simp [c01, hxB, hyB, Bool.eq_false_iff.mpr (mt hiy.mp hyc)]
          rw [hc01e]
          rintro S ⟨hS, _, _, hdy⟩
          have h0 := degIn_eq_zero_of_notMem_rightN inst.g.graph hpeo hc_child hy hyc S
          rw [Finset.inter_eq_left.mpr hS] at h0; omega
        · have hc01e : c01 = optRowEntry st.1.1.2 c y.val := by
            simp [c01, hxB, hyB, Bool.eq_false_iff.mpr (mt hix.mp hxc), hiy.mpr hyc]
          rw [hc01e]
          have h1 := (hspec cf (mem_elimChildren_lt inst.g.graph hc_child)).2.2.1 y hyc |>.1
          refine optSpec_congr (fun S ↦ ?_) (fun S hS ↦ (hc_net_eq_y S hS.1 hxc).symm) h1
          constructor
          · rintro ⟨hS, hP, hdy⟩
            have hdx : degIn inst.g.graph S x = 0 := by
              have h0 := degIn_eq_zero_of_notMem_rightN inst.g.graph hpeo hc_child hx hxc S
              rwa [Finset.inter_eq_left.mpr hS] at h0
            refine ⟨hS, (hcf_single_iff S hS).mpr ?_, hdx, hdy⟩
            rw [ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_left hyc]
            exact ⟨by omega, by omega, hP, by omega⟩
          · rintro ⟨hS, hP, _, hdy⟩
            have h := (hcf_single_iff S hS).mp hP
            rw [ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_left hyc] at h
            exact ⟨hS, h.2.2.1, hdy⟩
        · have hc01e : c01 = none := by
            simp [c01, hxB, hyB, Bool.eq_false_iff.mpr (mt hiy.mp hyc)]
          rw [hc01e]
          rintro S ⟨hS, _, _, hdy⟩
          have h0 := degIn_eq_zero_of_notMem_rightN inst.g.graph hpeo hc_child hy hyc S
          rw [Finset.inter_eq_left.mpr hS] at h0; omega
      have hc11_spec : OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph cf ∧
          IsInducedPath inst.g.graph ({x, y} ∪ S) ∧
          degIn inst.g.graph S x = 1 ∧ degIn inst.g.graph S y = 1)
          (fun S ↦ netWeight inst S {x, y}) c11 := by
        by_cases hxc : x ∈ rightN inst.g.graph cf <;> by_cases hyc : y ∈ rightN inst.g.graph cf
        · have hc11e : c11 = optRowEntry (st.2.2.getD c []) x.val y.val := by
            simp [c11, hxB, hyB, hix.mpr hxc, hiy.mpr hyc]
          rw [hc11e]
          exact (hspec cf (mem_elimChildren_lt inst.g.graph hc_child)).2.2.2 x hxc y hyc hxy |>.2
        · have hc11e : c11 = none := by
            simp [c11, hxB, hyB, Bool.eq_false_iff.mpr (mt hiy.mp hyc)]
          rw [hc11e]
          rintro S ⟨hS, _, _, hdy⟩
          have h0 := degIn_eq_zero_of_notMem_rightN inst.g.graph hpeo hc_child hy hyc S
          rw [Finset.inter_eq_left.mpr hS] at h0; omega
        · have hc11e : c11 = none := by
            simp [c11, hxB, hyB, Bool.eq_false_iff.mpr (mt hix.mp hxc)]
          rw [hc11e]
          rintro S ⟨hS, _, hdx, _⟩
          have h0 := degIn_eq_zero_of_notMem_rightN inst.g.graph hpeo hc_child hx hxc S
          rw [Finset.inter_eq_left.mpr hS] at h0; omega
        · have hc11e : c11 = none := by
            simp [c11, hxB, hyB, Bool.eq_false_iff.mpr (mt hix.mp hxc)]
          rw [hc11e]
          rintro S ⟨hS, _, hdx, _⟩
          have h0 := degIn_eq_zero_of_notMem_rightN inst.g.graph hpeo hc_child hx hxc S
          rw [Finset.inter_eq_left.mpr hS] at h0; omega
      -- Net-weight additivity and path-splitting between `L` and `cf`.
      have hnet_add : ∀ S₁ S₂ : Finset (Fin inst.g.n),
          S₁ ⊆ L.biUnion (elimSub inst.g.graph) → S₂ ⊆ elimSub inst.g.graph cf →
          netWeight inst (S₁ ∪ S₂) {x, y} =
            netWeight inst S₁ {x, y} + netWeight inst S₂ {x, y} := by
        intro S₁ S₂ h1 h2
        have hS1_all : S₁ ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) :=
          Subset.trans h1 (Finset.biUnion_subset_biUnion_of_subset_left _ hL_sub)
        have hS2_all : S₂ ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) :=
          fun u hu ↦ Finset.mem_biUnion.mpr ⟨cf, hc_child, h2 hu⟩
        have hU_all : S₁ ∪ S₂ ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) :=
          Finset.union_subset hS1_all hS2_all
        rw [netWeight_biUnion_children inst hpeo j hJsub hU_all,
          netWeight_biUnion_children inst hpeo j hJsub hS1_all,
          netWeight_biUnion_children inst hpeo j hJsub hS2_all, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        by_cases hac : a = cf
        · subst hac
          have h1e : S₁ ∩ elimSub inst.g.graph cf = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1 hdisj_sub)
          rw [Finset.union_inter_distrib_right, h1e, Finset.empty_union, netWeight_empty_left,
            zero_add]
        · have h2e : S₂ ∩ elimSub inst.g.graph a = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2
              (elimSub_disjoint_children inst.g.graph hc_child ha (Ne.symm hac)))
          rw [Finset.union_inter_distrib_right, h2e, Finset.union_empty, netWeight_empty_left,
            add_zero]
      have hdecomp : ∀ S : Finset (Fin inst.g.n), S ⊆ L'.biUnion (elimSub inst.g.graph) →
          S = (S ∩ L.biUnion (elimSub inst.g.graph)) ∪ (S ∩ elimSub inst.g.graph cf) := by
        intro S hS; ext u; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hu; have h' := hS hu
          rw [hL'_eq, Finset.biUnion_insert, Finset.mem_union] at h'
          exact h'.elim (fun h ↦ Or.inr ⟨hu, h⟩) (fun h ↦ Or.inl ⟨hu, h⟩)
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hpath_split : ∀ S₁ S₂ : Finset (Fin inst.g.n),
          S₁ ⊆ L.biUnion (elimSub inst.g.graph) → S₂ ⊆ elimSub inst.g.graph cf →
          (IsInducedPath inst.g.graph ({x, y} ∪ (S₁ ∪ S₂)) ↔
            degIn inst.g.graph S₁ x + degIn inst.g.graph S₂ x ≤ 1 ∧
            degIn inst.g.graph S₁ y + degIn inst.g.graph S₂ y ≤ 1 ∧
            IsInducedPath inst.g.graph ({x, y} ∪ S₁) ∧
            IsInducedPath inst.g.graph ({x, y} ∪ S₂)) := by
        intro S₁ S₂ h1 h2
        have hdisj12 : Disjoint S₁ S₂ := Disjoint.mono h1 h2 hdisj_sub
        have hUsub : S₁ ∪ S₂ ⊆ L'.biUnion (elimSub inst.g.graph) := by
          rw [hL'_eq, Finset.biUnion_insert]
          exact Finset.union_subset (Subset.trans h1 Finset.subset_union_right)
            (Subset.trans h2 Finset.subset_union_left)
        have hI1 : ∀ a ∈ L, (S₁ ∪ S₂) ∩ elimSub inst.g.graph a = S₁ ∩ elimSub inst.g.graph a := by
          intro a ha
          have h2e : S₂ ∩ elimSub inst.g.graph a = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2
              (elimSub_disjoint_children inst.g.graph hc_child (hL_sub ha)
                (fun h ↦ hcf_notL (h ▸ ha))))
          rw [Finset.union_inter_distrib_right, h2e, Finset.union_empty]
        have hI2 : (S₁ ∪ S₂) ∩ elimSub inst.g.graph cf = S₂ := by
          have h1e : S₁ ∩ elimSub inst.g.graph cf = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h1 hdisj_sub)
          rw [Finset.union_inter_distrib_right, h1e, Finset.empty_union,
            Finset.inter_eq_left.mpr h2]
        rw [isInducedPath_pair_children_iff inst.g.graph hpeo j hx hy hxy hL'_sub hUsub,
          isInducedPath_pair_children_iff inst.g.graph hpeo j hx hy hxy hL_sub h1,
          hcf_single_iff S₂ h2, degIn_union_disjoint inst.g.graph hdisj12,
          degIn_union_disjoint inst.g.graph hdisj12, hL'_eq]
        constructor
        · rintro ⟨hdx, hdy, hall⟩
          refine ⟨hdx, hdy, ⟨by omega, by omega, fun a ha ↦ ?_⟩, ⟨by omega, by omega, ?_⟩⟩
          · have h := hall a (Finset.mem_insert_of_mem ha); rwa [hI1 a ha] at h
          · have h := hall cf (Finset.mem_insert_self cf L); rwa [hI2] at h
        · rintro ⟨hdx, hdy, ⟨_, _, hall1⟩, ⟨_, _, h2p⟩⟩
          refine ⟨hdx, hdy, fun a ha ↦ ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | haL
          · rwa [hI2]
          · rw [hI1 a haL]; exact hall1 a haL
      have hS_emp_of_d00 : ∀ S₀ : Finset (Fin inst.g.n), S₀ ⊆ L'.biUnion (elimSub inst.g.graph) →
          IsInducedPath inst.g.graph ({x, y} ∪ S₀) →
          degIn inst.g.graph S₀ x = 0 → degIn inst.g.graph S₀ y = 0 → S₀ = ∅ := by
        intro S₀ hS₀ hP₀ hdx0 hdy0
        have hdisj : Disjoint ({x, y} : Finset (Fin inst.g.n)) S₀ := by
          rw [Finset.disjoint_left]
          intro z hzJ hzS
          obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp (hS₀ hzS)
          have hlt : z < j := lt_of_le_of_lt (mem_elimSub_le inst.g.graph hza)
            (mem_elimChildren_lt inst.g.graph (hL'_sub ha))
          rcases Finset.mem_insert.mp (hJsub hzJ) with rfl | hR
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt ((mem_rightN_iff inst.g.graph).mp hR).1
        exact eq_empty_of_isInducedTree_of_degIn_zero inst.g.graph hP₀.isInducedTree
          ⟨x, by simp⟩ hdisj (fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hzy
            · exact hdx0
            · rw [Finset.mem_singleton.mp hzy]; exact hdy0)
      change OptSpec _ _ (optMax acc.1.1 c10) ∧ OptSpec _ _ (optMax acc.1.2 c01) ∧
        OptSpec _ _ (optMax acc.2 (optMax c11 (optMax (optAdd acc.1.1 c01) (optAdd acc.1.2 c10))))
      refine ⟨?_, ?_, ?_⟩
      · -- `(1, 0)` component
        refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ rfl) (optSpec_optMax ih10 hc10_spec)
        constructor
        · rintro (⟨h1, hP, hdx, hdy⟩ | ⟨h2, hP, hdx, hdy⟩)
          · exact ⟨Subset.trans h1 hsub_L, hP, hdx, hdy⟩
          · exact ⟨Subset.trans h2 hsub_cf, hP, hdx, hdy⟩
        · rintro ⟨hSsub, hP, hdx, hdy⟩
          let S₁ := S ∩ L.biUnion (elimSub inst.g.graph)
          let S₂ := S ∩ elimSub inst.g.graph cf
          have h1 : S₁ ⊆ L.biUnion (elimSub inst.g.graph) := Finset.inter_subset_right
          have h2 : S₂ ⊆ elimSub inst.g.graph cf := Finset.inter_subset_right
          have hSeq : S = S₁ ∪ S₂ := hdecomp S hSsub
          have hdisj12 : Disjoint S₁ S₂ := Disjoint.mono h1 h2 hdisj_sub
          have hsp := (hpath_split S₁ S₂ h1 h2).mp (hSeq ▸ hP)
          have hsx : degIn inst.g.graph S₁ x + degIn inst.g.graph S₂ x = 1 := by
            rw [← degIn_union_disjoint inst.g.graph hdisj12, ← hSeq]; exact hdx
          have hsy : degIn inst.g.graph S₁ y + degIn inst.g.graph S₂ y = 0 := by
            rw [← degIn_union_disjoint inst.g.graph hdisj12, ← hSeq]; exact hdy
          by_cases hd2 : degIn inst.g.graph S₂ x = 0
          · have hS2e : S₂ = ∅ :=
              hS_emp_of_d00 S₂ (Subset.trans h2 hsub_cf) hsp.2.2.2 hd2 (by omega)
            left; exact ⟨by rw [hSeq, hS2e, Finset.union_empty]; exact h1, hP, hdx, hdy⟩
          · have hS1e : S₁ = ∅ :=
              hS_emp_of_d00 S₁ (Subset.trans h1 hsub_L) hsp.2.2.1 (by omega) (by omega)
            right; exact ⟨by rw [hSeq, hS1e, Finset.empty_union]; exact h2, hP, hdx, hdy⟩
      · -- `(0, 1)` component
        refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ rfl) (optSpec_optMax ih01 hc01_spec)
        constructor
        · rintro (⟨h1, hP, hdx, hdy⟩ | ⟨h2, hP, hdx, hdy⟩)
          · exact ⟨Subset.trans h1 hsub_L, hP, hdx, hdy⟩
          · exact ⟨Subset.trans h2 hsub_cf, hP, hdx, hdy⟩
        · rintro ⟨hSsub, hP, hdx, hdy⟩
          let S₁ := S ∩ L.biUnion (elimSub inst.g.graph)
          let S₂ := S ∩ elimSub inst.g.graph cf
          have h1 : S₁ ⊆ L.biUnion (elimSub inst.g.graph) := Finset.inter_subset_right
          have h2 : S₂ ⊆ elimSub inst.g.graph cf := Finset.inter_subset_right
          have hSeq : S = S₁ ∪ S₂ := hdecomp S hSsub
          have hdisj12 : Disjoint S₁ S₂ := Disjoint.mono h1 h2 hdisj_sub
          have hsp := (hpath_split S₁ S₂ h1 h2).mp (hSeq ▸ hP)
          have hsx : degIn inst.g.graph S₁ x + degIn inst.g.graph S₂ x = 0 := by
            rw [← degIn_union_disjoint inst.g.graph hdisj12, ← hSeq]; exact hdx
          have hsy : degIn inst.g.graph S₁ y + degIn inst.g.graph S₂ y = 1 := by
            rw [← degIn_union_disjoint inst.g.graph hdisj12, ← hSeq]; exact hdy
          by_cases hd2 : degIn inst.g.graph S₂ y = 0
          · have hS2e : S₂ = ∅ :=
              hS_emp_of_d00 S₂ (Subset.trans h2 hsub_cf) hsp.2.2.2 (by omega) hd2
            left; exact ⟨by rw [hSeq, hS2e, Finset.union_empty]; exact h1, hP, hdx, hdy⟩
          · have hS1e : S₁ = ∅ :=
              hS_emp_of_d00 S₁ (Subset.trans h1 hsub_L) hsp.2.2.1 (by omega) (by omega)
            right; exact ⟨by rw [hSeq, hS1e, Finset.empty_union]; exact h2, hP, hdx, hdy⟩
      · -- `(1, 1)` component
        have hcross1 := optSpec_image
          (fun p : Finset (Fin inst.g.n) × Finset (Fin inst.g.n) ↦ p.1 ∪ p.2)
          (Q := fun S ↦ ∃ S₁ S₂,
            (S₁ ⊆ L.biUnion (elimSub inst.g.graph) ∧ IsInducedPath inst.g.graph ({x, y} ∪ S₁) ∧
              degIn inst.g.graph S₁ x = 1 ∧ degIn inst.g.graph S₁ y = 0) ∧
            (S₂ ⊆ elimSub inst.g.graph cf ∧ IsInducedPath inst.g.graph ({x, y} ∪ S₂) ∧
              degIn inst.g.graph S₂ x = 0 ∧ degIn inst.g.graph S₂ y = 1) ∧ S₁ ∪ S₂ = S)
          (g := fun S ↦ netWeight inst S {x, y})
          (by intro S; exact ⟨fun ⟨S₁, S₂, h1, h2, hU⟩ ↦ ⟨(S₁, S₂), ⟨h1, h2⟩, hU⟩,
            fun ⟨⟨S₁, S₂⟩, ⟨h1, h2⟩, hU⟩ ↦ ⟨S₁, S₂, h1, h2, hU⟩⟩)
          (by rintro ⟨S₁, S₂⟩ ⟨h1, h2⟩; exact hnet_add S₁ S₂ h1.1 h2.1)
          (optSpec_optAdd ih10 hc01_spec)
        have hcross2 := optSpec_image
          (fun p : Finset (Fin inst.g.n) × Finset (Fin inst.g.n) ↦ p.1 ∪ p.2)
          (Q := fun S ↦ ∃ S₁ S₂,
            (S₁ ⊆ L.biUnion (elimSub inst.g.graph) ∧ IsInducedPath inst.g.graph ({x, y} ∪ S₁) ∧
              degIn inst.g.graph S₁ x = 0 ∧ degIn inst.g.graph S₁ y = 1) ∧
            (S₂ ⊆ elimSub inst.g.graph cf ∧ IsInducedPath inst.g.graph ({x, y} ∪ S₂) ∧
              degIn inst.g.graph S₂ x = 1 ∧ degIn inst.g.graph S₂ y = 0) ∧ S₁ ∪ S₂ = S)
          (g := fun S ↦ netWeight inst S {x, y})
          (by intro S; exact ⟨fun ⟨S₁, S₂, h1, h2, hU⟩ ↦ ⟨(S₁, S₂), ⟨h1, h2⟩, hU⟩,
            fun ⟨⟨S₁, S₂⟩, ⟨h1, h2⟩, hU⟩ ↦ ⟨S₁, S₂, h1, h2, hU⟩⟩)
          (by rintro ⟨S₁, S₂⟩ ⟨h1, h2⟩; exact hnet_add S₁ S₂ h1.1 h2.1)
          (optSpec_optAdd ih01 hc10_spec)
        refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ rfl)
          (optSpec_optMax ih11 (optSpec_optMax hc11_spec (optSpec_optMax hcross1 hcross2)))
        constructor
        · rintro (⟨h1, hP, hdx, hdy⟩ | (⟨h2, hP, hdx, hdy⟩ |
            (⟨S₁, S₂, h1, h2, rfl⟩ | ⟨S₁, S₂, h1, h2, rfl⟩)))
          · exact ⟨Subset.trans h1 hsub_L, hP, hdx, hdy⟩
          · exact ⟨Subset.trans h2 hsub_cf, hP, hdx, hdy⟩
          · have hd := Disjoint.mono h1.1 h2.1 hdisj_sub
            refine ⟨Finset.union_subset (Subset.trans h1.1 hsub_L) (Subset.trans h2.1 hsub_cf),
              (hpath_split S₁ S₂ h1.1 h2.1).mpr ⟨by omega, by omega, h1.2.1, h2.2.1⟩,
              by rw [degIn_union_disjoint inst.g.graph hd]; omega,
              by rw [degIn_union_disjoint inst.g.graph hd]; omega⟩
          · have hd := Disjoint.mono h1.1 h2.1 hdisj_sub
            refine ⟨Finset.union_subset (Subset.trans h1.1 hsub_L) (Subset.trans h2.1 hsub_cf),
              (hpath_split S₁ S₂ h1.1 h2.1).mpr ⟨by omega, by omega, h1.2.1, h2.2.1⟩,
              by rw [degIn_union_disjoint inst.g.graph hd]; omega,
              by rw [degIn_union_disjoint inst.g.graph hd]; omega⟩
        · rintro ⟨hSsub, hP, hdx, hdy⟩
          let S₁ := S ∩ L.biUnion (elimSub inst.g.graph)
          let S₂ := S ∩ elimSub inst.g.graph cf
          have h1 : S₁ ⊆ L.biUnion (elimSub inst.g.graph) := Finset.inter_subset_right
          have h2 : S₂ ⊆ elimSub inst.g.graph cf := Finset.inter_subset_right
          have hSeq : S = S₁ ∪ S₂ := hdecomp S hSsub
          have hdisj12 : Disjoint S₁ S₂ := Disjoint.mono h1 h2 hdisj_sub
          have hsp := (hpath_split S₁ S₂ h1 h2).mp (hSeq ▸ hP)
          have hsx : degIn inst.g.graph S₁ x + degIn inst.g.graph S₂ x = 1 := by
            rw [← degIn_union_disjoint inst.g.graph hdisj12, ← hSeq]; exact hdx
          have hsy : degIn inst.g.graph S₁ y + degIn inst.g.graph S₂ y = 1 := by
            rw [← degIn_union_disjoint inst.g.graph hdisj12, ← hSeq]; exact hdy
          have h4 : (degIn inst.g.graph S₂ x = 0 ∧ degIn inst.g.graph S₂ y = 0) ∨
              (degIn inst.g.graph S₁ x = 0 ∧ degIn inst.g.graph S₁ y = 0) ∨
              (degIn inst.g.graph S₁ x = 1 ∧ degIn inst.g.graph S₁ y = 0 ∧
                degIn inst.g.graph S₂ x = 0 ∧ degIn inst.g.graph S₂ y = 1) ∨
              (degIn inst.g.graph S₁ x = 0 ∧ degIn inst.g.graph S₁ y = 1 ∧
                degIn inst.g.graph S₂ x = 1 ∧ degIn inst.g.graph S₂ y = 0) := by omega
          rcases h4 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c', d⟩ | ⟨a, b, c', d⟩
          · have hS2e : S₂ = ∅ := hS_emp_of_d00 S₂ (Subset.trans h2 hsub_cf) hsp.2.2.2 a b
            left; exact ⟨by rw [hSeq, hS2e, Finset.union_empty]; exact h1, hP, hdx, hdy⟩
          · have hS1e : S₁ = ∅ := hS_emp_of_d00 S₁ (Subset.trans h1 hsub_L) hsp.2.2.1 a b
            right; left; exact ⟨by rw [hSeq, hS1e, Finset.empty_union]; exact h2, hP, hdx, hdy⟩
          · right; right; left
            exact ⟨S₁, S₂, ⟨h1, hsp.2.2.1, a, b⟩, ⟨h2, hsp.2.2.2, c', d⟩, hSeq.symm⟩
          · right; right; right
            exact ⟨S₁, S₂, ⟨h1, hsp.2.2.1, a, b⟩, ⟨h2, hsp.2.2.2, c', d⟩, hSeq.symm⟩
  have hfull := hfold (childrenList inst.adjBits inst.g.n k) (List.nodup_range.filter _)
    (fun _ h ↦ h)
  have hL_eq : (Finset.univ.filter fun c : Fin inst.g.n ↦
      c.val ∈ childrenList inst.adjBits inst.g.n k) = elimChildren inst.g.graph j := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ((mem_childrenList_iff inst j c.val).mp h).2,
      fun h ↦ (mem_childrenList_iff inst j c.val).mpr ⟨c.isLt, h⟩⟩
  simpa only [pathFoldPair_formula, stepFn, hL_eq] using hfull


end Papers.arxiv_2512_08554
