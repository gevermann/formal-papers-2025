module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.QPTASComplete2
public import Papers.arxiv_2504_17887.QPTASComplete3

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Decomposition Completeness of the QPTAS Dynamic Program

Proves **`dpRootM_complete`**: for any valid decision tree `D` on `T[S]` with integer cost
`D.natCost w ≤ W < K * Δ` (with `1 ≤ K`, `1 ≤ Δ`, `∀ v, 1 ≤ w v`) and any valid `RootCluster`
`CT` of `(T, S)`, the bottom-up dynamic program `dpRootM w K W Δ hΔ CT` returns `some D'`.

Combined with `dpRootM_sound` and `dpRootM_time_le` from `QPTASDP.lean`, this establishes the
exact correctness and running time of the discretized DP core of the QPTAS.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section ClusterAndRootCompleteness

universe u

variable {V : Type u}

private theorem tabulateAllM_complete_init_exists {α β γ : Type*} [Fintype α] [DecidableEq β]
    (stepCost : ℕ) (f : α → Option (β × γ)) (init : β → Option γ) {b : β}
    (h : ∃ g, init b = some g) :
    ∃ g', (tabulateAllM stepCost f init).ret b = some g' :=
  let ⟨_, hg⟩ := h; tabulateAllM_complete_init stepCost f init hg

/-- Joint Completeness Theorem for `dpCluster1M` and `dpCluster2M`:
for any valid decision tree `D` of cost `≤ W < K * Δ`, every valid `Cluster1` / `Cluster2` node
produces a table entry matching the exact profile induced by `D`! -/
theorem dpCluster_complete [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {w : V → ℕ} (hw : ∀ v, 1 ≤ w v)
    {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    {D : SearchTree V} (hD : IsDecisionTree T S D) (hcost : D.natCost w ≤ W) :
    (∀ (t : Cluster1 V) (a : V), t.Valid T S a →
      ∃ π p, (dpCluster1M w K W Δ hΔ t).ret π = some p ∧ Profile1Matches D w hK t.verts a π) ∧
    (∀ (t : Cluster2 V) (a b : V), t.Valid T S a b →
      ∃ vF ∈ treePathVerts T hT a b,
        (∀ x ∈ treePathVerts T hT a b, x ≠ vF → vF ∈ D.strictAncestors x) ∧
        ∃ π p, (dpCluster2M w K W Δ hΔ t).ret π = some p ∧
          Profile2Matches D w hK t.verts a b vF π) := by
  have hnd := hD.nodupVerts
  -- Uniqueness of the earliest vertex on a tree path `P(a, b)`.
  have huniq : ∀ {a b v₁ v₂ : V}, v₁ ∈ treePathVerts T hT a b → v₂ ∈ treePathVerts T hT a b →
      (∀ x ∈ treePathVerts T hT a b, x ≠ v₁ → v₁ ∈ D.strictAncestors x) →
      (∀ x ∈ treePathVerts T hT a b, x ≠ v₂ → v₂ ∈ D.strictAncestors x) → v₁ = v₂ := by
    intro a b v₁ v₂ h1 h2 ha1 ha2
    by_contra hne
    exact SearchTree.strictAncestors_asymm hnd (ha1 v₂ h2 (Ne.symm hne)) (ha2 v₁ h1 hne)
  have hmut : ∀ (n : ℕ),
      (∀ (t : Cluster1 V), t.nodeCount ≤ n → ∀ a, t.Valid T S a →
        ∃ π p, (dpCluster1M w K W Δ hΔ t).ret π = some p ∧ Profile1Matches D w hK t.verts a π) ∧
      (∀ (t : Cluster2 V), t.nodeCount ≤ n → ∀ a b, t.Valid T S a b →
        ∃ vF ∈ treePathVerts T hT a b,
          (∀ x ∈ treePathVerts T hT a b, x ≠ vF → vF ∈ D.strictAncestors x) ∧
          ∃ π p, (dpCluster2M w K W Δ hΔ t).ret π = some p ∧
            Profile2Matches D w hK t.verts a b vF π) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun t h ↦ by
          cases t with
          | leaf _ _ => rw [Cluster1.nodeCount_leaf] at h; omega
          | merge _ _ _ => rw [Cluster1.nodeCount_merge] at h; omega
          | split _ _ _ _ => rw [Cluster1.nodeCount_split] at h; omega,
        fun t h ↦ by
          cases t with
          | leaf _ _ _ => rw [Cluster2.nodeCount_leaf] at h; omega
          | split _ _ _ _ _ _ => rw [Cluster2.nodeCount_split] at h; omega⟩
    | succ n ih =>
      constructor
      · intro t hle a hV
        cases t with
        | leaf u a' =>
          rw [Cluster1.valid_leaf_iff] at hV
          obtain ⟨ha', hC⟩ := hV; subst a'
          exact dpLeaf1M_complete hT hS hD hK hΔ hW hcost hC
        | merge a' t₁ t₂ =>
          rw [Cluster1.valid_merge_iff] at hV
          obtain ⟨ha', hV₁, hV₂, hdisj, _⟩ := hV; subst a'
          rw [Cluster1.nodeCount_merge] at hle
          obtain ⟨π₁, p₁, hp₁, hM₁⟩ := ih.1 t₁ (by omega) a hV₁
          obtain ⟨π₂, p₂, hp₂, hM₂⟩ := ih.1 t₂ (by omega) a hV₂
          obtain ⟨π, p, hcand, hM⟩ := candMerge1_complete hnd hw hK hΔ hW hcost hdisj
            hp₁ hp₂ hM₁ hM₂
          rw [dpCluster1M_merge, Cluster1.verts_merge]
          simp only [TimeM.ret_bind]
          obtain ⟨p', hp'⟩ := tabulateAllM_complete (K + 1) _ (fun _ ↦ none) hcand
          exact ⟨π, p', hp', hM⟩
        | split a' b mid rest =>
          rw [Cluster1.valid_split_iff] at hV
          obtain ⟨ha', hC, hb_in, hM_v, hR_v, hdisj⟩ := hV; subst a'
          rw [Cluster1.nodeCount_split] at hle
          have haS : a ∈ S := (isCluster1_iff.mp hC).1
          have hbS : b ∈ S := Finset.erase_subset a S hb_in
          have hab : a ≠ b := (Finset.mem_erase.mp hb_in).1.symm
          have hC_sub := (isCluster1_iff.mp hC).2.2.1
          rw [Cluster1.verts_split] at hC_sub
          set M := match mid with | none => ∅ | some tM => tM.verts
          set R := match rest with | none => ∅ | some tR => tR.verts
          have hT_M : IsSubtreeSet T (insert a (insert b M)) := by
            cases mid with
            | none => exact isSubtreeSet_pair hM_v
            | some tM => exact (Cluster2.Valid.isCluster2 hM_v.1).isSubtreeSet_insert2
          have hT_R : IsSubtreeSet T (insert b R) := by
            cases rest with
            | none => exact isSubtreeSet_singleton T b
            | some tR => exact (Cluster1.Valid.isCluster1 hR_v.1).isSubtreeSet_insert hS
          have haM : a ∉ M := fun hx ↦ (Finset.mem_erase.mp (hC_sub
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))).1 rfl
          have hbM : b ∉ M := by cases mid with | none => simp [M] | some tM => exact hM_v.2
          have haR : a ∉ R := fun hx ↦ (Finset.mem_erase.mp (hC_sub
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))).1 rfl
          have hbR : b ∉ R := by cases rest with | none => simp [R] | some tR => exact hR_v.2
          obtain ⟨vF, hvP, hvall, hinter⟩ := exists_path_split hT hS hD haS hbS
          have hmid_ex : ∃ πM pM,
              (match mid with
                | none => dpEmpty2M w K W Δ hΔ a b
                | some tM => dpCluster2M w K W Δ hΔ tM).ret πM = some pM ∧
              Profile2Matches D w hK M a b vF πM := by
            cases mid with
            | none => exact dpEmpty2M_complete hT hS hD hK hΔ hW hcost haS hbS hM_v hvP hvall
            | some tM =>
              dsimp only at hle ⊢
              obtain ⟨v', hv'P, hv'all, πM, pM, hpM, hMM⟩ := ih.2 tM (by omega) a b hM_v.1
              have heq : v' = vF := huniq hv'P hvP hv'all hvall
              subst heq; exact ⟨πM, pM, hpM, hMM⟩
          have hrest_ex : ∃ πR pR,
              (match rest with
                | none => dpEmpty1M w K W Δ hΔ b
                | some tR => dpCluster1M w K W Δ hΔ tR).ret πR = some pR ∧
              Profile1Matches D w hK R b πR := by
            cases rest with
            | none => exact dpEmpty1M_complete hnd hK hΔ hW hcost (hD.verts_eq.symm ▸ hbS)
            | some tR => dsimp only at hle ⊢; exact ih.1 tR (by omega) b hR_v.1
          obtain ⟨πM, pM, hpM, hMM⟩ := hmid_ex
          obtain ⟨πR, pR, hpR, hMR⟩ := hrest_ex
          obtain ⟨π, p, hcand, hM_out⟩ := candSplit1_complete hT hS hD hw hK hΔ hW hcost
            haS hbS hab hT_M hT_R haM hbM haR hbR hdisj hvP hvall hinter hpM hpR hMM hMR
          rw [dpCluster1M_split, Cluster1.verts_split]
          simp only [TimeM.ret_bind]
          obtain ⟨p', hp'⟩ := tabulateAllM_complete (K * K + 1) _ (fun _ ↦ none) hcand
          exact ⟨π, p', hp', hM_out⟩
      · intro t hle a b hV
        cases t with
        | leaf u a' b' =>
          rw [Cluster2.valid_leaf_iff] at hV
          obtain ⟨ha', hb', hC⟩ := hV; subst a'; subst b'
          have haS : a ∈ S := (isCluster2_iff.mp hC).1
          have hbS : b ∈ S := (isCluster2_iff.mp hC).2.1
          obtain ⟨vF, hvP, hvall, _⟩ := exists_path_split hT hS hD haS hbS
          obtain ⟨π, p, hp, hM⟩ := dpLeaf2M_complete hT hS hD hK hΔ hW hcost hC hvP hvall
          exact ⟨vF, hvP, hvall, π, p, hp, hM⟩
        | split a' b' m left right side =>
          have hV' := hV
          rw [Cluster2.valid_split_iff] at hV'
          obtain ⟨ha', hb', hC, hm_in, hL_v, hR_v, hS_v, hdisjLR, hdisjLM, hdisjRM⟩ := hV'
          subst a'; subst b'
          rw [Cluster2.nodeCount_split] at hle
          have haS : a ∈ S := (isCluster2_iff.mp hC).1
          have hbS : b ∈ S := (isCluster2_iff.mp hC).2.1
          have hab : a ≠ b := (isCluster2_iff.mp hC).2.2.1
          have hmS : m ∈ S := Finset.erase_subset a S (Finset.erase_subset b (S.erase a) hm_in)
          have hmb : m ≠ b := (Finset.mem_erase.mp hm_in).1
          have hma : m ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm_in)).1
          have hCsub := (isCluster2_iff.mp hC).2.2.2.2.1
          rw [Cluster2.verts_split] at hCsub
          set L := match left with | none => ∅ | some tL => tL.verts
          set R := match right with | none => ∅ | some tR => tR.verts
          set M := match side with | none => ∅ | some tS => tS.verts
          have hT_L : IsSubtreeSet T (insert a (insert m L)) := by
            cases left with
            | none => exact isSubtreeSet_pair hL_v
            | some tL => exact (Cluster2.Valid.isCluster2 hL_v.1).isSubtreeSet_insert2
          have hT_R : IsSubtreeSet T (insert m (insert b R)) := by
            cases right with
            | none => exact isSubtreeSet_pair hR_v
            | some tR => exact (Cluster2.Valid.isCluster2 hR_v.1).isSubtreeSet_insert2
          have hT_M : IsSubtreeSet T (insert m M) := by
            cases side with
            | none => exact isSubtreeSet_singleton T m
            | some tS => exact (Cluster1.Valid.isCluster1 hS_v.1).isSubtreeSet_insert hS
          have haL : a ∉ L := fun hx ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hCsub
            (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_union_left _ hx)))))).1 rfl
          have hbL : b ∉ L := fun hx ↦ (Finset.mem_erase.mp (hCsub
            (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_union_left _ hx))))).1 rfl
          have haR : a ∉ R := fun hx ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hCsub
            (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_union_right _ hx)))))).1 rfl
          have hbR : b ∉ R := fun hx ↦ (Finset.mem_erase.mp (hCsub
            (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_union_right _ hx))))).1 rfl
          have haM : a ∉ M := fun hx ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hCsub
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))))).1 rfl
          have hbM : b ∉ M := fun hx ↦ (Finset.mem_erase.mp (hCsub
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))).1 rfl
          have hmL : m ∉ L := by cases left with | none => simp [L] | some tL => exact hL_v.2
          have hmR : m ∉ R := by cases right with | none => simp [R] | some tR => exact hR_v.2
          have hmM : m ∉ M := by cases side with | none => simp [M] | some tS => exact hS_v.2
          obtain ⟨vFL, hvFL_P, hvFL_all_L, _⟩ := exists_path_split hT hS hD haS hmS
          obtain ⟨vFR, hvFR_P, hvFR_all_R, _⟩ := exists_path_split hT hS hD hmS hbS
          obtain ⟨vF, hvP, hvall, _⟩ := exists_path_split hT hS hD haS hbS
          have hPab_eq : treePathVerts T hT a b = treePathVerts T hT a m ∪ treePathVerts T hT m b :=
            treePathVerts_union_of_inter_singleton hT hT_L hT_R
              (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              (fun x hx1 hx2 ↦ by
                rcases Finset.mem_insert.mp hx2 with rfl | hx2'
                · rfl
                · rcases Finset.mem_insert.mp hx2' with rfl | hxR
                  · rcases Finset.mem_insert.mp hx1 with h1 | h1
                    · exact absurd h1.symm hab
                    · rcases Finset.mem_insert.mp h1 with h2 | h2
                      · exact h2
                      · exact absurd h2 hbL
                  · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
                    · exact absurd hxR haR
                    · rcases Finset.mem_insert.mp hx1' with rfl | hxL
                      · rfl
                      · exact absurd hxR (Finset.disjoint_left.mp hdisjLR hxL))
          -- Child table witnesses for `left`, `right`, `side`:
          have hleft_ex : ∃ πL pL,
              (match left with
                | none => dpEmpty2M w K W Δ hΔ a m
                | some tL => dpCluster2M w K W Δ hΔ tL).ret πL = some pL ∧
              Profile2Matches D w hK L a m vFL πL := by
            cases left with
            | none =>
              exact dpEmpty2M_complete hT hS hD hK hΔ hW hcost haS hmS hL_v hvFL_P hvFL_all_L
            | some tL =>
              dsimp only at hle ⊢
              obtain ⟨v', hv'P, hv'all, πL, pL, hpL, hML⟩ := ih.2 tL (by omega) a m hL_v.1
              have heq := huniq hv'P hvFL_P hv'all hvFL_all_L
              subst heq; exact ⟨πL, pL, hpL, hML⟩
          have hright_ex : ∃ πR pR,
              (match right with
                | none => dpEmpty2M w K W Δ hΔ m b
                | some tR => dpCluster2M w K W Δ hΔ tR).ret πR = some pR ∧
              Profile2Matches D w hK R m b vFR πR := by
            cases right with
            | none =>
              exact dpEmpty2M_complete hT hS hD hK hΔ hW hcost hmS hbS hR_v hvFR_P hvFR_all_R
            | some tR =>
              dsimp only at hle ⊢
              obtain ⟨v', hv'P, hv'all, πR, pR, hpR, hMR⟩ := ih.2 tR (by omega) m b hR_v.1
              have heq := huniq hv'P hvFR_P hv'all hvFR_all_R
              subst heq; exact ⟨πR, pR, hpR, hMR⟩
          have hside_ex : ∃ πS pS,
              (match side with
                | none => dpEmpty1M w K W Δ hΔ m
                | some tS => dpCluster1M w K W Δ hΔ tS).ret πS = some pS ∧
              Profile1Matches D w hK M m πS := by
            cases side with
            | none => exact dpEmpty1M_complete hnd hK hΔ hW hcost (hD.verts_eq.symm ▸ hmS)
            | some tS => dsimp only at hle ⊢; exact ih.1 tS (by omega) m hS_v.1
          obtain ⟨πL, pL, hpL, hML⟩ := hleft_ex
          obtain ⟨πR, pR, hpR, hMR⟩ := hright_ex
          obtain ⟨πS, pS, hpS, hMS⟩ := hside_ex
          refine ⟨vF, hvP, hvall, ?_⟩
          rw [Cluster2.verts_split]
          by_cases hvm : vF = m
          · -- Case A: `vF = m` → `candSplit2MFork`
            subst hvm
            have hvFL_eq : vFL = vF := huniq hvFL_P (right_mem_treePathVerts hT a vF) hvFL_all_L
              (fun x hx hne ↦ hvall x (hPab_eq ▸ Finset.mem_union_left _ hx) hne)
            have hvFR_eq : vFR = vF := huniq hvFR_P (left_mem_treePathVerts hT vF b) hvFR_all_R
              (fun x hx hne ↦ hvall x (hPab_eq ▸ Finset.mem_union_right _ hx) hne)
            subst hvFL_eq; subst hvFR_eq
            have hma_anc := hvall a (left_mem_treePathVerts hT a b) hma.symm
            have hmb_anc := hvall b (right_mem_treePathVerts hT a b) hmb.symm
            obtain ⟨π, p, hcand, hM_out⟩ := candSplit2MFork_complete hT hD hw hK hΔ hW hcost
              hmS hab hma.symm hmb.symm hmL hmR hmM hdisjLR hdisjLM hdisjRM
              hT_L hT_R hT_M haR haM hbL hbM hma_anc hmb_anc hpL hpR hpS hML hMR hMS
            have ⟨p3, hp3⟩ :
                ∃ p3, (dpCluster2M w K W Δ hΔ (.split a b vFR left right side)).ret π =
                  some p3 := by
              rw [dpCluster2M_split]; simp only [TimeM.ret_bind]
              refine tabulateAllM_complete_init_exists _ _ _ ?_
              refine tabulateAllM_complete_init_exists _ _ _ ?_
              exact tabulateAllM_complete _ _ _ hcand
            exact ⟨π, p3, hp3, hM_out⟩
          · rw [hPab_eq, Finset.mem_union] at hvP
            rcases hvP with hvL_in | hvR_in
            · -- Case B: `vF ∈ P(a, m) \ {m}` → `candSplit2LeftFirst`
              have hvFL_eq : vFL = vF := huniq hvFL_P hvL_in hvFL_all_L
                (fun x hx hne ↦ hvall x (hPab_eq ▸ Finset.mem_union_left _ hx) hne)
              subst hvFL_eq
              obtain ⟨π, p, hcand, hM_out⟩ := candSplit2LeftFirst_complete hT hS hD hw hK hΔ hW
                hcost haS hbS hmS hab hma.symm hmb.symm hT_L hT_R hT_M haL hmL hbL haR hmR hbR
                haM hmM hbM hdisjLR hdisjLM hdisjRM hvL_in hvm hvall hvFR_P hvFR_all_R
                hpL hpR hpS hML hMR hMS
              have ⟨p3, hp3⟩ :
                  ∃ p3, (dpCluster2M w K W Δ hΔ (.split a b m left right side)).ret π =
                    some p3 := by
                rw [dpCluster2M_split]; simp only [TimeM.ret_bind]
                refine tabulateAllM_complete_init_exists _ _ _ ?_
                exact tabulateAllM_complete _ _ _ hcand
              exact ⟨π, p3, hp3, hM_out⟩
            · -- Case C: `vF ∈ P(m, b) \ {m}` → `candSplit2RightFirst` via `swap`!
              have hvFR_eq : vFR = vF := huniq hvFR_P hvR_in hvFR_all_R
                (fun x hx hne ↦ hvall x (hPab_eq ▸ Finset.mem_union_right _ hx) hne)
              subst hvFR_eq
              have hpR_sw : (match right with
                  | none => dpEmpty2M w K W Δ hΔ m b
                  | some tR => dpCluster2M w K W Δ hΔ tR).ret.swap πR.swap = some pR.swap := by
                rw [DPTable2.swap_apply, Profile2.swap_swap, hpR]; rfl
              have hpL_sw : (match left with
                  | none => dpEmpty2M w K W Δ hΔ a m
                  | some tL => dpCluster2M w K W Δ hΔ tL).ret.swap πL.swap = some pL.swap := by
                rw [DPTable2.swap_apply, Profile2.swap_swap, hpL]; rfl
              have hT_R_sw : IsSubtreeSet T (insert b (insert m R)) := by rwa [Finset.insert_comm]
              have hT_L_sw : IsSubtreeSet T (insert m (insert a L)) := by rwa [Finset.insert_comm]
              have hvR_bm : vFR ∈ treePathVerts T hT b m := by
                rw [treePathVerts_symm hT]; exact hvR_in
              have hvFL_ma : vFL ∈ treePathVerts T hT m a := by
                rw [treePathVerts_symm hT]; exact hvFL_P
              have hvall_ba : ∀ x ∈ treePathVerts T hT b a, x ≠ vFR → vFR ∈ D.strictAncestors x :=
                fun x hx hne ↦ hvall x (by rw [treePathVerts_symm hT]; exact hx) hne
              have hvFL_all_ma :
                  ∀ x ∈ treePathVerts T hT m a, x ≠ vFL → vFL ∈ D.strictAncestors x :=
                fun x hx hne ↦ hvFL_all_L x (by rw [treePathVerts_symm hT]; exact hx) hne
              obtain ⟨π', p', hcand_lf, hM_sw⟩ := candSplit2LeftFirst_complete hT hS hD hw hK hΔ hW
                hcost hbS haS hmS hab.symm hmb.symm hma.symm hT_R_sw hT_L_sw hT_M
                hbR hmR haR hbL hmL haL hbM hmM haM hdisjLR.symm hdisjRM hdisjLM
                hvR_bm hvm hvall_ba hvFL_ma hvFL_all_ma hpR_sw hpL_sw hpS
                (profile2Matches_swap hmb hMR) (profile2Matches_swap hma.symm hML) hMS
              have hcand_rf : candSplit2RightFirst w a b m
                  (match left with
                    | none => dpEmpty2M w K W Δ hΔ a m
                    | some tL => dpCluster2M w K W Δ hΔ tL).ret
                  (match right with
                    | none => dpEmpty2M w K W Δ hΔ m b
                    | some tR => dpCluster2M w K W Δ hΔ tR).ret
                  (match side with
                    | none => dpEmpty1M w K W Δ hΔ m
                    | some tS => dpCluster1M w K W Δ hΔ tS).ret
                  (πR.swap, πL.swap, πS) = some (π'.swap, p'.swap) := by
                rw [candSplit2RightFirst_apply, hcand_lf]; rfl
              have ⟨p3, hp3⟩ :
                  ∃ p3, (dpCluster2M w K W Δ hΔ (.split a b m left right side)).ret π'.swap =
                    some p3 := by
                rw [dpCluster2M_split]; simp only [TimeM.ret_bind]
                exact tabulateAllM_complete _ _ _ hcand_rf
              have hU : insert m (R ∪ L ∪ M) = insert m (L ∪ R ∪ M) := by rw [Finset.union_comm R L]
              exact ⟨π'.swap, p3, hp3, hU ▸ profile2Matches_swap hab.symm hM_sw⟩
  exact ⟨fun t a hV ↦ (hmut t.nodeCount).1 t le_rfl a hV,
    fun t a b hV ↦ (hmut t.nodeCount).2 t le_rfl a b hV⟩

/-- **Root Zero-Decomposition Completeness Theorem (`dpRootM_complete`)**:
if there exists any valid decision tree `D` on `T[S]` with `D.natCost w ≤ W < K * Δ` (for
`1 ≤ K`, `1 ≤ Δ`, `∀ v, 1 ≤ w v`), then `dpRootM w K W Δ hΔ CT` succeeds and returns `some D'`! -/
theorem dpRootM_complete [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {w : V → ℕ} (hw : ∀ v, 1 ≤ w v)
    {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    {CT : RootCluster V} (hCT : CT.Valid T S)
    {D : SearchTree V} (hD : IsDecisionTree T S D) (hcost : D.natCost w ≤ W) :
    (dpRootM w K W Δ hΔ CT).ret.isSome := by
  have hnd := hD.nodupVerts
  obtain ⟨hrootS, _, hrest⟩ := hCT
  have hrootV : CT.root ∈ D.verts := hD.verts_eq.symm ▸ hrootS
  have htbl_ex : ∃ π p,
      (match CT.rest with
        | none => dpEmpty1M w K W Δ hΔ CT.root
        | some tR => dpCluster1M w K W Δ hΔ tR).ret π = some p ∧
      Profile1Matches D w hK (S.erase CT.root) CT.root π := by
    cases hr : CT.rest with
    | none =>
      simp only [hr] at hrest ⊢
      have hE : S.erase CT.root = ∅ := by rw [hrest]; simp
      rw [hE]
      exact dpEmpty1M_complete hnd hK hΔ hW hcost hrootV
    | some tR =>
      simp only [hr] at hrest ⊢
      rw [← hrest.2]
      exact (dpCluster_complete hT hS hw hK hΔ hW hD hcost).1 tR CT.root hrest.1
  obtain ⟨π, p, hp, hrA, hs, hb⟩ := htbl_ex
  have hpref : ∀ r : Fin K, r.1 ≤ π.rA.1 →
      (0 < (π.s r).1 ∨ 0 < (π.b r).1 ∨ r = π.rA) →
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 < r.1),
        ((π.s j).1 + (π.b j).1)) < (r.1 + 1) * Δ := fun r _ hact ↦
    dtPrefix_bound_root hnd hw hK hΔ hW hcost hrootV Finset.inter_subset_right hs hb
      (by rwa [← hrA])
  have ⟨D', hD'⟩ : ∃ D', (dpRootM w K W Δ hΔ CT).ret = some D' := by
    rw [dpRootM_eq]
    rw [TimeM.ret_bind]
    refine findFirstAllM_complete _ _ (x := π) (y := Plan1.compile CT.root p) ?_
    cases hr : CT.rest <;> simp only [hr] at hp ⊢ <;> rw [hp] <;> (dsimp only; split_ifs; rfl)
  rw [hD']; rfl

end ClusterAndRootCompleteness

end Papers.arxiv_2504_17887
