module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18584.BoundedDegreeForward

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Backward Direction of the Section 3 Degree-10 Reduction (Claims 3–4, Lemma 2)

This module proves **Claim 3** (`main.tex:874-884`), **Claim 4**, and **Lemma 2**
(`lem:small-td-small-vs`, `main.tex:841-909`): for `k + 2 ≤ 2 ^ d` (i.e. `k < n - 1`), any
treedepth decomposition of `degGadgetGraph G` with weighted depth at most `degTarget d k` yields a
vertex cover of `G` of size at most `k` (and hence of exact size `k`). Combined with Lemma 1 from
`BoundedDegreeForward`, this establishes the full equivalence `degGadget_wtd_le_iff`.

## Main results

* `Papers.arxiv_2510_18584.exists_unique_tree_min`,
  `Papers.arxiv_2510_18584.claim_roots_incomparable`: **Claim 3** (`main.tex:874-884`).
* `Papers.arxiv_2510_18584.lemma_small_td_small_vs_le`,
  `Papers.arxiv_2510_18584.lemma_small_td_small_vs`: **Claim 4 & Lemma 2**
  (`main.tex:841-909`).
* `Papers.arxiv_2510_18584.degGadget_wtd_le_iff`: two-way equivalence of Lemmas 1 and 2.

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph

/-! ### Claim 3 (`main.tex:874-884`): Tree minima `t_1, t_2, t_3` are pairwise incomparable -/

/-- Each tree `T_j` (`j : Fin 3`) has a unique `≤_T`-minimal element in any treedepth
decomposition `T` of `degGadgetGraph G`. -/
theorem exists_unique_tree_min {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {T : ForestOrder (DegGadgetVertex d)}
    (hT : IsTreedepthDecomposition (degGadgetGraph G) T) (j : Fin 3) :
    ∃! t : DegGadgetVertex d, t ∈ treeSet j ∧ ∀ y ∈ treeSet j, T.le t y :=
  obs_conn_decomposition hT (treeSet_connected G j)

/-- **Claim 3** (`main.tex:874-884`): In any treedepth decomposition `T` of `degGadgetGraph G`
with weighted depth `≤ degTarget d k`, the unique `≤_T`-minimal vertices `t₁, t₂, t₃` of
`T₁, T₂, T₃` are pairwise `≤_T`-incomparable. -/
theorem claim_roots_incomparable {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {T : ForestOrder (DegGadgetVertex d)}
    (hT : IsTreedepthDecomposition (degGadgetGraph G) T)
    (hdep : weightedDepth T (degGadgetWeight d k) ≤ degTarget d k)
    {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂)
    {t₁ t₂ : DegGadgetVertex d}
    (ht₁ : t₁ ∈ treeSet j₁ ∧ ∀ y ∈ treeSet j₁, T.le t₁ y)
    (ht₂ : t₂ ∈ treeSet j₂ ∧ ∀ y ∈ treeSet j₂, T.le t₂ y) :
    ¬ T.le t₁ t₂ := by
  classical
  intro hle
  obtain ⟨u₁, hu₁⟩ := ht₁.1
  have ht₁_not_in_j₂ : t₁ ∉ treeSet j₂ := by
    rintro ⟨u₂, hu₂⟩; rw [hu₁] at hu₂; exact hj (DegGadgetVertex.tree.inj hu₂).1
  set subEmb : {x : DegGadgetVertex d // x ∈ treeSet j₂} ↪ DegGadgetVertex d :=
    Function.Embedding.subtype (· ∈ treeSet j₂)
  have hsub_ge : degAlpha d k ≤
      weightedDepth (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) := by
    rw [← weightedTreedepth_treeSet (k := k) G j₂]
    exact weightedTreedepth_le_of_decomp (IsTreedepthDecomposition.induce (treeSet j₂) hT)
  have : Nonempty {x : DegGadgetVertex d // x ∈ treeSet j₂} := ⟨⟨.tree j₂ .root, .root, rfl⟩⟩
  obtain ⟨y, -, hymax⟩ := Finset.exists_max_image
    (Finset.univ : Finset {x : DegGadgetVertex d // x ∈ treeSet j₂})
    (pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val)) Finset.univ_nonempty
  have hsup : weightedDepth (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) ≤
      pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) y :=
    weightedDepth_le_iff.mpr fun z => hymax z (Finset.mem_univ z)
  have ht₁_le_y : T.le t₁ y.1 := T.le_trans t₁ t₂ y.1 hle (ht₂.2 y.1 y.2)
  have ht₁_not_img : t₁ ∉ ((T.comap subEmb).closedAncestors y).image Subtype.val := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro z _ hz; exact ht₁_not_in_j₂ (hz ▸ z.2)
  have hpw : degGadgetWeight d k t₁ +
      pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) y ≤
      pathWeight T (degGadgetWeight d k) y.1 := by
    rw [pathWeight_eq_sum, pathWeight_eq_sum]
    calc degGadgetWeight d k t₁ +
          ∑ z ∈ (T.comap subEmb).closedAncestors y, (degGadgetWeight d k ∘ Subtype.val) z
        = degGadgetWeight d k t₁ +
          ∑ z ∈ ((T.comap subEmb).closedAncestors y).image Subtype.val, degGadgetWeight d k z := by
          congr 1
          exact (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
      _ = ∑ z ∈ insert t₁ (((T.comap subEmb).closedAncestors y).image Subtype.val),
            degGadgetWeight d k z := (Finset.sum_insert ht₁_not_img).symm
      _ ≤ ∑ z ∈ T.closedAncestors y.1, degGadgetWeight d k z := by
          apply Finset.sum_le_sum_of_subset
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ForestOrder.mem_closedAncestors.mpr ht₁_le_y
          · rcases Finset.mem_image.mp hz' with ⟨z', hz'', rfl⟩
            exact ForestOrder.mem_closedAncestors.mpr
              ((ForestOrder.comap_le T subEmb).mp (ForestOrder.mem_closedAncestors.mp hz''))
  have hw_t₁ : degBeta d k ≤ degGadgetWeight d k t₁ := by
    rw [hu₁, degGadgetWeight_tree, binWeight_apply]; omega
  have htot : degBeta d k + degAlpha d k ≤ degTarget d k := by
    calc degBeta d k + degAlpha d k
        ≤ degGadgetWeight d k t₁ +
            pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) y :=
          Nat.add_le_add hw_t₁ (hsub_ge.trans hsup)
      _ ≤ pathWeight T (degGadgetWeight d k) y.1 := hpw
      _ ≤ weightedDepth T (degGadgetWeight d k) := pathWeight_le_weightedDepth T _ y.1
      _ ≤ degTarget d k := hdep
  rw [degBeta_eq, degTarget_eq] at htot
  omega

/-! ### LCA separation & Claim 4 / Lemma 2 (`lem:small-td-small-vs`, `main.tex:841-909`) -/

private theorem degGadgetGraph_connected {d : ℕ} (G : SimpleGraph (Fin (2 ^ d))) :
    (degGadgetGraph G).Connected := by
  have h0 : 0 < 2 ^ d := Nat.two_pow_pos d
  let v0 : Fin (2 ^ d) := ⟨0, h0⟩
  have : Nonempty (DegGadgetVertex d) := ⟨.copy1 v0⟩
  have htree_to_leaf : ∀ (j : Fin 3) (u : BinNode d) (v : Fin (2 ^ d)),
      (degGadgetGraph G).Reachable (.tree j u) (.tree j (binLeaf v)) := by
    intro j u v
    obtain ⟨p⟩ := binTreeGraph_connected d u (binLeaf v)
    let f : binTreeGraph d →g degGadgetGraph G :=
      ⟨DegGadgetVertex.tree j, fun hadj => ⟨rfl, hadj⟩⟩
    exact ⟨p.map f⟩
  have hmid_to_copy1 : ∀ (j : Fin 3) (v : Fin (2 ^ d)),
      (degGadgetGraph G).Reachable (.mid j v) (.copy1 v) := fun j v =>
    SimpleGraph.Adj.reachable (show (degGadgetGraph G).Adj (.mid j v) (.copy1 v) from rfl)
  have hcopy2_to_copy1 : ∀ v : Fin (2 ^ d),
      (degGadgetGraph G).Reachable (.copy2 v) (.copy1 v) := fun v =>
    (SimpleGraph.Adj.reachable (show (degGadgetGraph G).Adj (.copy2 v) (.mid 0 v) from rfl)).trans
      (hmid_to_copy1 0 v)
  have hcopy1_to_root0 : ∀ v : Fin (2 ^ d),
      (degGadgetGraph G).Reachable (.copy1 v) (.tree 0 .root) := fun v =>
    (SimpleGraph.Adj.reachable
      (show (degGadgetGraph G).Adj (.copy1 v) (.tree 0 (binLeaf v)) from ⟨rfl, rfl⟩)).trans
      (htree_to_leaf 0 (binLeaf v) v0 |>.trans (htree_to_leaf 0 .root v0).symm)
  have hto_root0 : ∀ x : DegGadgetVertex d,
      (degGadgetGraph G).Reachable x (.tree 0 .root) := by
    intro x
    cases x with
    | copy1 v => exact hcopy1_to_root0 v
    | copy2 v => exact (hcopy2_to_copy1 v).trans (hcopy1_to_root0 v)
    | mid j v => exact (hmid_to_copy1 j v).trans (hcopy1_to_root0 v)
    | tree j u =>
      exact (htree_to_leaf j u v0).trans
        ((SimpleGraph.Adj.reachable
          (show (degGadgetGraph G).Adj (.tree j (binLeaf v0)) (.mid j v0) from ⟨rfl, rfl⟩)).trans
          ((hmid_to_copy1 j v0).trans (hcopy1_to_root0 v0)))
  exact SimpleGraph.Connected.mk fun x y => (hto_root0 x).trans (hto_root0 y).symm

/-- Every walk in `G` has a unique `≤_T`-minimal vertex on its support. -/
private theorem exists_walk_min {V : Type*} [Finite V] {H : SimpleGraph V} {T : ForestOrder V}
    (hT : IsTreedepthDecomposition H T) {u v : V} (p : H.Walk u v) :
    ∃ z ∈ p.support, ∀ x ∈ p.support, T.le z x := by
  classical
  let S : Set V := {x | x ∈ p.support}
  have hconn : (H.induce S).Connected := by
    have : Nonempty S := ⟨⟨u, p.start_mem_support⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hto_u : ∀ x : S, (H.induce S).Reachable ⟨u, p.start_mem_support⟩ x := by
      intro ⟨x, hx⟩
      have hreach_walk : ∀ {a b : V} (q : H.Walk a b) (hq : ∀ y ∈ q.support, y ∈ S)
          (ha : a ∈ S) (hb : b ∈ S), (H.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons a b c hadj q ih =>
          intro hq ha hc
          have hb : b ∈ S := hq b (List.mem_cons_of_mem a q.start_mem_support)
          have hstep : (H.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hadj
          exact hstep.reachable.trans (ih (fun y hy => hq y (List.mem_cons_of_mem a hy)) hb hc)
      exact hreach_walk (p.takeUntil x hx)
        (fun y hy => p.support_takeUntil_subset_support hx hy) p.start_mem_support hx
    exact (hto_u a).symm.trans (hto_u b)
  obtain ⟨z, ⟨hz, hmin⟩, -⟩ := obs_conn_decomposition hT hconn
  exact ⟨z, hz, hmin⟩

/-- Lower bound on `weightedDepth` from a downward-closed ancestor prefix `T.closedAncestors b`
sitting strictly above `T_j`. -/
private theorem sum_closedAncestors_add_alpha_le {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {T : ForestOrder (DegGadgetVertex d)}
    (hT : IsTreedepthDecomposition (degGadgetGraph G) T)
    {j : Fin 3} {t b : DegGadgetVertex d}
    (ht : t ∈ treeSet j ∧ ∀ y ∈ treeSet j, T.le t y)
    (hb_le_t : T.le b t) (hb_not_tree : ∀ u, ¬ T.le (.tree j u) b) :
    (∑ a ∈ T.closedAncestors b, degGadgetWeight d k a) + degAlpha d k ≤
      weightedDepth T (degGadgetWeight d k) := by
  classical
  set subEmb : {x : DegGadgetVertex d // x ∈ treeSet j} ↪ DegGadgetVertex d :=
    Function.Embedding.subtype (· ∈ treeSet j)
  have hsub_ge : degAlpha d k ≤
      weightedDepth (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) := by
    rw [← weightedTreedepth_treeSet (k := k) G j]
    exact weightedTreedepth_le_of_decomp (IsTreedepthDecomposition.induce (treeSet j) hT)
  have : Nonempty {x : DegGadgetVertex d // x ∈ treeSet j} := ⟨⟨.tree j .root, .root, rfl⟩⟩
  obtain ⟨y, -, hymax⟩ := Finset.exists_max_image
    (Finset.univ : Finset {x : DegGadgetVertex d // x ∈ treeSet j})
    (pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val)) Finset.univ_nonempty
  have hsup : weightedDepth (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) ≤
      pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) y :=
    weightedDepth_le_iff.mpr fun z => hymax z (Finset.mem_univ z)
  have hdisj : Disjoint (T.closedAncestors b)
      (((T.comap subEmb).closedAncestors y).image Subtype.val) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz2 with ⟨⟨_, u, rfl⟩, _, rfl⟩
    exact hb_not_tree u (ForestOrder.mem_closedAncestors.mp hz1)
  have hsub : T.closedAncestors b ∪ (((T.comap subEmb).closedAncestors y).image Subtype.val) ⊆
      T.closedAncestors y.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · exact ForestOrder.mem_closedAncestors.mpr
        (T.le_trans z b y.1 (ForestOrder.mem_closedAncestors.mp hz1)
          (T.le_trans b t y.1 hb_le_t (ht.2 y.1 y.2)))
    · rcases Finset.mem_image.mp hz2 with ⟨z', hz', rfl⟩
      exact ForestOrder.mem_closedAncestors.mpr
        ((ForestOrder.comap_le T subEmb).mp (ForestOrder.mem_closedAncestors.mp hz'))
  calc (∑ a ∈ T.closedAncestors b, degGadgetWeight d k a) + degAlpha d k
      ≤ (∑ a ∈ T.closedAncestors b, degGadgetWeight d k a) +
          pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) y :=
        Nat.add_le_add_left (hsub_ge.trans hsup) _
    _ = (∑ a ∈ T.closedAncestors b, degGadgetWeight d k a) +
          ∑ z ∈ ((T.comap subEmb).closedAncestors y).image Subtype.val, degGadgetWeight d k z := by
        rw [pathWeight_eq_sum, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]; rfl
    _ = ∑ z ∈ T.closedAncestors b ∪ (((T.comap subEmb).closedAncestors y).image Subtype.val),
          degGadgetWeight d k z := (Finset.sum_union hdisj).symm
    _ ≤ pathWeight T (degGadgetWeight d k) y.1 := by
        rw [pathWeight_eq_sum]; exact Finset.sum_le_sum_of_subset hsub
    _ ≤ weightedDepth T (degGadgetWeight d k) := pathWeight_le_weightedDepth T _ y.1

/-- Lower bound on `weightedDepth` when a dangling vertex `dng ∉ T.closedAncestors b` is adjacent
to leaf `tree j (binLeaf v)` of a tree `T_j` lying strictly below `b`. -/
private theorem sum_closedAncestors_add_alpha_add_weight_le {d k : ℕ}
    {G : SimpleGraph (Fin (2 ^ d))} {T : ForestOrder (DegGadgetVertex d)}
    (hT : IsTreedepthDecomposition (degGadgetGraph G) T)
    {j : Fin 3} {t b dng : DegGadgetVertex d} {v : Fin (2 ^ d)}
    (ht : t ∈ treeSet j ∧ ∀ y ∈ treeSet j, T.le t y)
    (hb_le_t : T.le b t) (hb_not_tree : ∀ u, ¬ T.le (.tree j u) b)
    (hdng_not_tree : dng ∉ treeSet j) (hdng_not_anc : ¬ T.le dng b)
    (hdng_adj : (degGadgetGraph G).Adj dng (.tree j (binLeaf v)))
    (hdng_w : degGadgetWeight d k dng ≤ 2) :
    (∑ a ∈ T.closedAncestors b, degGadgetWeight d k a) +
        degAlpha d k + degGadgetWeight d k dng ≤
      weightedDepth T (degGadgetWeight d k) := by
  classical
  have hb_le_dng : T.le b dng := by
    have hb_le_leaf : T.le b (.tree j (binLeaf v)) :=
      T.le_trans b t (.tree j (binLeaf v)) hb_le_t (ht.2 _ ⟨binLeaf v, rfl⟩)
    rcases (isTreedepthDecomposition_iff.mp hT) hdng_adj with h1 | h2
    · rcases T.le_total_of_le h1 hb_le_leaf with h | h
      · exact False.elim (hdng_not_anc h)
      · exact h
    · exact T.le_trans b (.tree j (binLeaf v)) dng hb_le_leaf h2
  set A : Set (DegGadgetVertex d) := treeSet j ∪ {dng}
  set subEmb : {x : DegGadgetVertex d // x ∈ A} ↪ DegGadgetVertex d :=
    Function.Embedding.subtype (· ∈ A)
  -- `danglingTreeGraph d (fun _ : Unit => v) ⊥` embeds into `(degGadgetGraph G).induce A`
  let dEmb : danglingTreeGraph d (fun _ : Unit => v) ⊥ ↪g (degGadgetGraph G).induce A :=
    { toFun
        | .inl u => ⟨.tree j u, Or.inl ⟨u, rfl⟩⟩
        | .inr () => ⟨dng, Or.inr rfl⟩
      inj' := fun a b h => by
        have hval := congrArg Subtype.val h
        cases a with
        | inl u₁ =>
          cases b with
          | inl u₂ => exact congrArg Sum.inl (by cases hval; rfl)
          | inr _ => exact False.elim (hdng_not_tree ⟨u₁, hval.symm⟩)
        | inr _ =>
          cases b with
          | inl u₂ => exact False.elim (hdng_not_tree ⟨u₂, hval⟩)
          | inr _ => rfl
      map_rel_iff' {a b} := by
        cases a with
        | inl u₁ =>
          cases b with
          | inl u₂ =>
            change (j = j ∧ (binTreeGraph d).Adj u₁ u₂) ↔ (binTreeGraph d).Adj u₁ u₂
            simp
          | inr _ =>
            change (degGadgetGraph G).Adj (.tree j u₁) dng ↔ u₁ = binLeaf v
            constructor
            · intro hadj'
              have hleaf_eq : u₁ = binLeaf v := by
                cases hdng_def : dng with
                | copy1 v' =>
                  rw [hdng_def] at hdng_adj hadj'
                  rcases hdng_adj with ⟨rfl, h1⟩; rcases hadj' with ⟨_, h2⟩
                  exact h2.trans h1.symm
                | copy2 v' =>
                  rw [hdng_def] at hdng_adj hadj'
                  rcases hdng_adj with ⟨rfl, h1⟩; rcases hadj' with ⟨_, h2⟩
                  exact h2.trans h1.symm
                | mid j' v' =>
                  rw [hdng_def] at hdng_adj hadj'
                  rcases hdng_adj with ⟨rfl, h1⟩; rcases hadj' with ⟨_, h2⟩
                  exact h2.trans h1.symm
                | tree j' u' =>
                  rw [hdng_def] at hdng_adj
                  exact False.elim (hdng_not_tree ⟨u', by rw [hdng_def, hdng_adj.1]⟩)
              exact hleaf_eq
            · intro h; subst h; exact SimpleGraph.Adj.symm hdng_adj
        | inr _ =>
          cases b with
          | inl u₂ =>
            change (degGadgetGraph G).Adj dng (.tree j u₂) ↔ u₂ = binLeaf v
            constructor
            · intro hadj'
              cases hdng_def : dng with
              | copy1 v' =>
                rw [hdng_def] at hdng_adj hadj'
                rcases hdng_adj with ⟨rfl, h1⟩; rcases hadj' with ⟨_, h2⟩
                exact h2.trans h1.symm
              | copy2 v' =>
                rw [hdng_def] at hdng_adj hadj'
                rcases hdng_adj with ⟨rfl, h1⟩; rcases hadj' with ⟨_, h2⟩
                exact h2.trans h1.symm
              | mid j' v' =>
                rw [hdng_def] at hdng_adj hadj'
                rcases hdng_adj with ⟨rfl, h1⟩; rcases hadj' with ⟨_, h2⟩
                exact h2.trans h1.symm
              | tree j' u' =>
                rw [hdng_def] at hdng_adj
                exact False.elim (hdng_not_tree ⟨u', by rw [hdng_def, hdng_adj.1]⟩)
            · intro h; subst h; exact hdng_adj
          | inr _ =>
            change (degGadgetGraph G).Adj dng dng ↔ False
            simp }
  have hwt_d : (degGadgetWeight d k ∘ Subtype.val) ∘ dEmb =
      danglingWeight (degBeta d k) (fun _ : Unit => degGadgetWeight d k dng) := by
    funext z; cases z <;> rfl
  have hsub_ge : degAlpha d k + degGadgetWeight d k dng ≤
      weightedDepth (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) := by
    have h1 := weightedTreedepth_danglingTree_unit_ge (degBeta d k) d v hdng_w
    have h2 := weightedTreedepth_le_of_embedding dEmb (degGadgetWeight d k ∘ Subtype.val)
    rw [hwt_d] at h2
    exact h1.trans (h2.trans
      (weightedTreedepth_le_of_decomp (IsTreedepthDecomposition.induce A hT)))
  have : Nonempty {x : DegGadgetVertex d // x ∈ A} := ⟨⟨dng, Or.inr rfl⟩⟩
  obtain ⟨y, -, hymax⟩ := Finset.exists_max_image
    (Finset.univ : Finset {x : DegGadgetVertex d // x ∈ A})
    (pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val)) Finset.univ_nonempty
  have hsup : weightedDepth (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) ≤
      pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) y :=
    weightedDepth_le_iff.mpr fun z => hymax z (Finset.mem_univ z)
  have hb_le_y : T.le b y.1 := by
    rcases y.2 with hy_tree | hy_dng
    · exact T.le_trans b t y.1 hb_le_t (ht.2 y.1 hy_tree)
    · rw [Set.mem_singleton_iff.mp hy_dng]; exact hb_le_dng
  have hdisj : Disjoint (T.closedAncestors b)
      (((T.comap subEmb).closedAncestors y).image Subtype.val) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz2 with ⟨⟨z', hzA⟩, _, rfl⟩
    have hle_b : T.le z' b := ForestOrder.mem_closedAncestors.mp hz1
    rcases hzA with ⟨u, rfl⟩ | hz_dng
    · exact hb_not_tree u hle_b
    · rw [Set.mem_singleton_iff.mp hz_dng] at hle_b; exact hdng_not_anc hle_b
  have hsub : T.closedAncestors b ∪ (((T.comap subEmb).closedAncestors y).image Subtype.val) ⊆
      T.closedAncestors y.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · exact ForestOrder.mem_closedAncestors.mpr
        (T.le_trans z b y.1 (ForestOrder.mem_closedAncestors.mp hz1) hb_le_y)
    · rcases Finset.mem_image.mp hz2 with ⟨z', hz', rfl⟩
      exact ForestOrder.mem_closedAncestors.mpr
        ((ForestOrder.comap_le T subEmb).mp (ForestOrder.mem_closedAncestors.mp hz'))
  have htot : (∑ a ∈ T.closedAncestors b, degGadgetWeight d k a) +
      (degAlpha d k + degGadgetWeight d k dng) ≤ weightedDepth T (degGadgetWeight d k) := by
    calc (∑ a ∈ T.closedAncestors b, degGadgetWeight d k a) +
          (degAlpha d k + degGadgetWeight d k dng)
        ≤ (∑ a ∈ T.closedAncestors b, degGadgetWeight d k a) +
            pathWeight (T.comap subEmb) (degGadgetWeight d k ∘ Subtype.val) y :=
          Nat.add_le_add_left (hsub_ge.trans hsup) _
      _ = (∑ a ∈ T.closedAncestors b, degGadgetWeight d k a) +
            ∑ z ∈ ((T.comap subEmb).closedAncestors y).image Subtype.val,
              degGadgetWeight d k z := by
          rw [pathWeight_eq_sum, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]; rfl
      _ = ∑ z ∈ T.closedAncestors b ∪ (((T.comap subEmb).closedAncestors y).image Subtype.val),
            degGadgetWeight d k z := (Finset.sum_union hdisj).symm
      _ ≤ pathWeight T (degGadgetWeight d k) y.1 := by
          rw [pathWeight_eq_sum]; exact Finset.sum_le_sum_of_subset hsub
      _ ≤ weightedDepth T (degGadgetWeight d k) := pathWeight_le_weightedDepth T _ y.1
  omega

/-- Existence of a unique LCA `c` for two incomparable tree roots `t₁, t₂`, such that every walk
between `T_{j₁}` and `T_{j₂}` passes through `T.closedAncestors c`. -/
private theorem exists_lca_sep {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {T : ForestOrder (DegGadgetVertex d)}
    (hT : IsTreedepthDecomposition (degGadgetGraph G) T)
    (hdep : weightedDepth T (degGadgetWeight d k) ≤ degTarget d k)
    (t : Fin 3 → DegGadgetVertex d)
    (ht : ∀ j, t j ∈ treeSet j ∧ ∀ y ∈ treeSet j, T.le (t j) y)
    {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) :
    ∃ c : DegGadgetVertex d,
      T.le c (t j₁) ∧ T.le c (t j₂) ∧
      (∀ z, T.le z (t j₁) → T.le z (t j₂) → T.le z c) ∧
      (∀ u ∈ treeSet j₁, ∀ v ∈ treeSet j₂, ∀ p : (degGadgetGraph G).Walk u v,
        ∃ z ∈ p.support, z ∈ T.closedAncestors c) := by
  classical
  have hincomp : ∀ a b : Fin 3, a ≠ b → ¬ T.le (t a) (t b) := fun a b hab =>
    claim_roots_incomparable hT hdep hab (ht a) (ht b)
  let comm : Finset (DegGadgetVertex d) :=
    Finset.univ.filter fun z => T.le z (t j₁) ∧ T.le z (t j₂)
  have hcomm_ne : comm.Nonempty := by
    obtain ⟨p⟩ := degGadgetGraph_connected G (t j₁) (t j₂)
    obtain ⟨z, _, hzmin⟩ := exists_walk_min hT p
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      hzmin (t j₁) p.start_mem_support, hzmin (t j₂) p.end_mem_support⟩⟩
  -- `comm` is totally ordered by `T.le`, hence has a maximum element `c`
  have hmax_ex : ∃ c ∈ comm, ∀ z ∈ comm, T.le z c := by
    induction hcard : comm.card generalizing comm with
    | zero => exact False.elim (Finset.card_ne_zero.mpr hcomm_ne hcard)
    | succ n ih =>
      -- Direct argument via maximum of `(T.closedAncestors z).card` on `comm`
      obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image comm
        (fun z => (T.closedAncestors z).card) hcomm_ne
      refine ⟨c, hc, fun z hz => ?_⟩
      have hc1 := (Finset.mem_filter.mp hc).2.1
      have hz1 := (Finset.mem_filter.mp hz).2.1
      rcases T.le_total_of_le hz1 hc1 with hzc | hcz
      · exact hzc
      · have hsub : T.closedAncestors c ⊆ T.closedAncestors z := fun w hw =>
          ForestOrder.mem_closedAncestors.mpr
            (T.le_trans w c z (ForestOrder.mem_closedAncestors.mp hw) hcz)
        have hle_card := hmax z hz
        have heq_set : T.closedAncestors c = T.closedAncestors z :=
          Finset.eq_of_subset_of_card_le hsub hle_card
        have hz_in : z ∈ T.closedAncestors c := by
          rw [heq_set]; exact ForestOrder.mem_closedAncestors.mpr (T.le_refl z)
        exact ForestOrder.mem_closedAncestors.mp hz_in
  obtain ⟨c, hc, hcmax⟩ := hmax_ex
  have hc1 := (Finset.mem_filter.mp hc).2.1
  have hc2 := (Finset.mem_filter.mp hc).2.2
  refine ⟨c, hc1, hc2, fun z hz1 hz2 =>
      hcmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz1, hz2⟩),
    fun u hu v hv p => ?_⟩
  obtain ⟨z, hz_mem, hzmin⟩ := exists_walk_min hT p
  have hzu : T.le z u := hzmin u p.start_mem_support
  have hzv : T.le z v := hzmin v p.end_mem_support
  have hz1 : T.le z (t j₁) := by
    rcases T.le_total_of_le hzu ((ht j₁).2 u hu) with h | h
    · exact h
    · have ht1v : T.le (t j₁) v := T.le_trans _ z v h hzv
      rcases T.le_total_of_le ht1v ((ht j₂).2 v hv) with h' | h'
      · exact False.elim (hincomp j₁ j₂ hj h')
      · exact False.elim (hincomp j₂ j₁ hj.symm h')
  have hz2 : T.le z (t j₂) := by
    rcases T.le_total_of_le hzv ((ht j₂).2 v hv) with h | h
    · exact h
    · have ht2u : T.le (t j₂) u := T.le_trans _ z u h hzu
      rcases T.le_total_of_le ht2u ((ht j₁).2 u hu) with h' | h'
      · exact False.elim (hincomp j₂ j₁ hj.symm h')
      · exact False.elim (hincomp j₁ j₂ hj h')
  exact ⟨z, hz_mem, ForestOrder.mem_closedAncestors.mpr
    (hcmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz1, hz2⟩))⟩

/-- No vertex of any `T_j` (`j : Fin 3`) lies in `T.closedAncestors c` when `c` is a common
ancestor of two distinct tree minima `t j₁, t j₂`. -/
private theorem not_tree_le_common_anc {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {T : ForestOrder (DegGadgetVertex d)}
    (hT : IsTreedepthDecomposition (degGadgetGraph G) T)
    (hdep : weightedDepth T (degGadgetWeight d k) ≤ degTarget d k)
    (t : Fin 3 → DegGadgetVertex d)
    (ht : ∀ j, t j ∈ treeSet j ∧ ∀ y ∈ treeSet j, T.le (t j) y)
    {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) {c : DegGadgetVertex d}
    (hc1 : T.le c (t j₁)) (hc2 : T.le c (t j₂)) :
    ∀ (j : Fin 3) (u : BinNode d), ¬ T.le (.tree j u) c := by
  intro j u hle
  have htj : T.le (t j) c := T.le_trans _ (.tree j u) c ((ht j).2 _ ⟨u, rfl⟩) hle
  by_cases hjj1 : j = j₁
  · subst hjj1
    exact claim_roots_incomparable hT hdep hj (ht j) (ht j₂) (T.le_trans _ c _ htj hc2)
  · exact claim_roots_incomparable hT hdep hjj1 (ht j) (ht j₁) (T.le_trans _ c _ htj hc1)

/-- Helper: a 3-edge path `tree j₁ (binLeaf v) — a — b — tree j₂ (binLeaf v)` forces
`a ∈ S' ∨ b ∈ S'` whenever `S'` separates `treeSet j₁` from `treeSet j₂` and contains no tree
vertices. -/
private theorem sep_of_three_hop {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {S' : Finset (DegGadgetVertex d)} {j₁ j₂ : Fin 3} {u v : Fin (2 ^ d)}
    {a b : DegGadgetVertex d}
    (hsep : ∀ x ∈ treeSet j₁, ∀ y ∈ treeSet j₂, ∀ p : (degGadgetGraph G).Walk x y,
      ∃ z ∈ p.support, z ∈ S')
    (hnoTree : ∀ j w, DegGadgetVertex.tree j w ∉ S')
    (h1 : (degGadgetGraph G).Adj (.tree j₁ (binLeaf u)) a)
    (h2 : (degGadgetGraph G).Adj a b)
    (h3 : (degGadgetGraph G).Adj b (.tree j₂ (binLeaf v))) :
    a ∈ S' ∨ b ∈ S' := by
  let p : (degGadgetGraph G).Walk (.tree j₁ (binLeaf u)) (.tree j₂ (binLeaf v)) :=
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))
  obtain ⟨z, hz_mem, hzS⟩ := hsep _ ⟨binLeaf u, rfl⟩ _ ⟨binLeaf v, rfl⟩ p
  simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hz_mem
  rcases hz_mem with rfl | rfl | rfl | rfl
  · exact False.elim (hnoTree j₁ _ hzS)
  · exact Or.inl hzS
  · exact Or.inr hzS
  · exact False.elim (hnoTree j₂ _ hzS)

/-- Weight block of vertex `v` in `G'`: `{copy1 v, copy2 v, mid 0 v, mid 1 v, mid 2 v}`. -/
private def vBlock {d : ℕ} (v : Fin (2 ^ d)) : Finset (DegGadgetVertex d) :=
  {.copy1 v, .copy2 v, .mid 0 v, .mid 1 v, .mid 2 v}

private theorem sum_vBlock_inter_le {d k : ℕ} (S' : Finset (DegGadgetVertex d)) :
    ∑ v : Fin (2 ^ d), ∑ x ∈ S' ∩ vBlock v, degGadgetWeight d k x ≤
      ∑ x ∈ S', degGadgetWeight d k x := by
  classical
  have hdisj : ((Finset.univ : Finset (Fin (2 ^ d))) : Set (Fin (2 ^ d))).PairwiseDisjoint
      fun v => S' ∩ vBlock v := by
    intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_inter.mp hx1).2
    have h2 := (Finset.mem_inter.mp hx2).2
    simp only [vBlock, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 with h | h | h | h | h <;> cases h <;> exact huv rfl
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset fun x hx => by
    rcases Finset.mem_biUnion.mp hx with ⟨v, _, hxv⟩
    exact (Finset.mem_inter.mp hxv).1

private theorem sum_vBlock_inter_eq {d k : ℕ} (S' : Finset (DegGadgetVertex d)) (v : Fin (2 ^ d)) :
    ∑ x ∈ S' ∩ vBlock v, degGadgetWeight d k x =
      (if .copy1 v ∈ S' then 2 else 0) + (if .copy2 v ∈ S' then 2 else 0) +
      (if .mid 0 v ∈ S' then 1 else 0) + (if .mid 1 v ∈ S' then 1 else 0) +
      (if .mid 2 v ∈ S' then 1 else 0) := by
  classical
  have hstep : ∀ (x : DegGadgetVertex d) (T : Finset (DegGadgetVertex d)), x ∉ T →
      ∑ y ∈ S' ∩ insert x T, degGadgetWeight d k y =
        (if x ∈ S' then degGadgetWeight d k x else 0) +
          ∑ y ∈ S' ∩ T, degGadgetWeight d k y := by
    intro x T hx
    by_cases hxs : x ∈ S'
    · have heq : S' ∩ insert x T = insert x (S' ∩ T) := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hyS, rfl | hyT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyS, hyT⟩
        · rintro (rfl | ⟨hyS, hyT⟩)
          · exact ⟨hxs, Or.inl rfl⟩
          · exact ⟨hyS, Or.inr hyT⟩
      rw [heq, Finset.sum_insert (fun h => hx (Finset.mem_inter.mp h).2)]
      simp only [hxs, ↓reduceIte]
    · have heq : S' ∩ insert x T = S' ∩ T := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hyS, rfl | hyT⟩
          · exact False.elim (hxs hyS)
          · exact ⟨hyS, hyT⟩
        · rintro ⟨hyS, hyT⟩; exact ⟨hyS, Or.inr hyT⟩
      rw [heq]; simp only [hxs, ↓reduceIte, Nat.zero_add]
  unfold vBlock
  rw [hstep (.copy1 v) _ (by simp), hstep (.copy2 v) _ (by simp),
    hstep (.mid 0 v) _ (by simp), hstep (.mid 1 v) _ (by simp)]
  have hlast : ∑ y ∈ S' ∩ {.mid 2 v}, degGadgetWeight d k y =
      if .mid 2 v ∈ S' then 1 else 0 := by
    by_cases h : .mid 2 v ∈ S'
    · have : S' ∩ {.mid 2 v} = {.mid 2 v} := by ext y; simp [h]
      rw [this, Finset.sum_singleton, degGadgetWeight_mid]; simp only [h, ↓reduceIte]
    · have : S' ∩ {.mid 2 v} = ∅ := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro hy rfl; exact h hy
      rw [this, Finset.sum_empty]; simp only [h, ↓reduceIte]
  rw [hlast, degGadgetWeight_copy1, degGadgetWeight_copy2, degGadgetWeight_mid,
    degGadgetWeight_mid]
  omega

/-- Core case analysis for Claim 4 when `b = c02` (separating `T_0, T_1, T_2`) and `x = c01 = c12`
satisfies `T.le x b` and `T.le x (t 1)`. -/
private theorem sum_S'_le_case_02 {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {T : ForestOrder (DegGadgetVertex d)}
    (hT : IsTreedepthDecomposition (degGadgetGraph G) T)
    (hdep : weightedDepth T (degGadgetWeight d k) ≤ degTarget d k)
    (hk : k + 2 ≤ 2 ^ d)
    (t : Fin 3 → DegGadgetVertex d)
    (ht : ∀ j, t j ∈ treeSet j ∧ ∀ y ∈ treeSet j, T.le (t j) y)
    {b x : DegGadgetVertex d}
    (hb0 : T.le b (t 0)) (hb_noTree : ∀ j u, ¬ T.le (.tree j u) b)
    (hx_le_b : T.le x b) (hx1 : T.le x (t 1))
    (hx_noTree : ∀ j u, ¬ T.le (.tree j u) x)
    (hb_sep : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → ∀ u ∈ treeSet j₁, ∀ v ∈ treeSet j₂,
      ∀ p : (degGadgetGraph G).Walk u v, ∃ z ∈ p.support, z ∈ T.closedAncestors b)
    (hx_sep01 : ∀ u ∈ treeSet 0, ∀ v ∈ treeSet 1,
      ∀ p : (degGadgetGraph G).Walk u v, ∃ z ∈ p.support, z ∈ T.closedAncestors x)
    (hx_sep12 : ∀ u ∈ treeSet 1, ∀ v ∈ treeSet 2,
      ∀ p : (degGadgetGraph G).Walk u v, ∃ z ∈ p.support, z ∈ T.closedAncestors x) :
    ∑ a ∈ T.closedAncestors b, degGadgetWeight d k a ≤ 3 * 2 ^ d + k := by
  classical
  set S' := T.closedAncestors b
  have hS'_noTree : ∀ j u, DegGadgetVertex.tree j u ∉ S' := fun j u h =>
    hb_noTree j u (ForestOrder.mem_closedAncestors.mp h)
  by_cases hall1 : ∀ v : Fin (2 ^ d), DegGadgetVertex.copy1 v ∈ S'
  · -- Contradiction: `w(S') ≥ 4 * 2^d` forces `copy2 v ∉ S'`, `mid 1 v ∉ S'`, `w(S_x) ≥ 4 * 2^d`
    exfalso
    have hblk_ge4 : ∀ v : Fin (2 ^ d), 4 ≤ ∑ y ∈ S' ∩ vBlock v, degGadgetWeight d k y := by
      intro v
      rw [sum_vBlock_inter_eq]
      have hc1 : DegGadgetVertex.copy1 v ∈ S' := hall1 v
      by_cases hc2 : DegGadgetVertex.copy2 v ∈ S'
      · simp only [hc1, hc2, ↓reduceIte]; omega
      · have hm0 : DegGadgetVertex.mid 0 v ∈ S' := by
          rcases sep_of_three_hop (hb_sep 1 0 (by decide)) hS'_noTree
            (show (degGadgetGraph G).Adj (.tree 1 (binLeaf v)) (.copy2 v) from ⟨rfl, rfl⟩)
            (show (degGadgetGraph G).Adj (.copy2 v) (.mid 0 v) from rfl)
            (show (degGadgetGraph G).Adj (.mid 0 v) (.tree 0 (binLeaf v)) from ⟨rfl, rfl⟩) with
            h | h
          · exact False.elim (hc2 h)
          · exact h
        have hm2 : DegGadgetVertex.mid 2 v ∈ S' := by
          rcases sep_of_three_hop (hb_sep 1 2 (by decide)) hS'_noTree
            (show (degGadgetGraph G).Adj (.tree 1 (binLeaf v)) (.copy2 v) from ⟨rfl, rfl⟩)
            (show (degGadgetGraph G).Adj (.copy2 v) (.mid 2 v) from rfl)
            (show (degGadgetGraph G).Adj (.mid 2 v) (.tree 2 (binLeaf v)) from ⟨rfl, rfl⟩) with
            h | h
          · exact False.elim (hc2 h)
          · exact h
        simp only [hc1, hc2, hm0, hm2, ↓reduceIte]; omega
    have hw_ge4n : 4 * 2 ^ d ≤ ∑ a ∈ S', degGadgetWeight d k a := by
      calc 4 * 2 ^ d
          = ∑ _v : Fin (2 ^ d), 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ v : Fin (2 ^ d), ∑ y ∈ S' ∩ vBlock v, degGadgetWeight d k y :=
            Finset.sum_le_sum fun v _ => hblk_ge4 v
        _ ≤ ∑ a ∈ S', degGadgetWeight d k a := sum_vBlock_inter_le S'
    have hw_le : (∑ a ∈ S', degGadgetWeight d k a) + degAlpha d k ≤ degTarget d k :=
      (sum_closedAncestors_add_alpha_le hT (ht 0) hb0 (hb_noTree 0)).trans hdep
    have hw_eq4n : ∑ a ∈ S', degGadgetWeight d k a = 4 * 2 ^ d := by
      rw [degTarget_eq] at hw_le; omega
    have hall_m0 : ∀ v : Fin (2 ^ d), DegGadgetVertex.mid 0 v ∈ S' := by
      intro v
      by_contra hnot
      have hge := sum_closedAncestors_add_alpha_add_weight_le (k := k) hT (ht 0) hb0 (hb_noTree 0)
        (by rintro ⟨u, hu⟩; cases hu)
        (fun h => hnot (ForestOrder.mem_closedAncestors.mpr h))
        (show (degGadgetGraph G).Adj (.mid 0 v) (.tree 0 (binLeaf v)) from ⟨rfl, rfl⟩)
        (by rw [degGadgetWeight_mid]; omega)
      have htot := hge.trans hdep
      rw [degGadgetWeight_mid, degTarget_eq] at htot
      dsimp only [S'] at hw_eq4n
      omega
    have hblk_eq4 : ∀ v : Fin (2 ^ d), ∑ y ∈ S' ∩ vBlock v, degGadgetWeight d k y = 4 := by
      have hsum_eq : ∑ v : Fin (2 ^ d), ∑ y ∈ S' ∩ vBlock v, degGadgetWeight d k y =
          ∑ _v : Fin (2 ^ d), 4 := by
        apply le_antisymm
        · exact (sum_vBlock_inter_le S').trans (by rw [hw_eq4n]; simp [Nat.mul_comm])
        · exact Finset.sum_le_sum fun v _ => hblk_ge4 v
      intro v
      by_contra hne
      have hgt : 4 < ∑ y ∈ S' ∩ vBlock v, degGadgetWeight d k y :=
        lt_of_le_of_ne (hblk_ge4 v) (Ne.symm hne)
      have hlt : ∑ _u : Fin (2 ^ d), 4 <
          ∑ u : Fin (2 ^ d), ∑ y ∈ S' ∩ vBlock u, degGadgetWeight d k y :=
        Finset.sum_lt_sum (fun u _ => hblk_ge4 u) ⟨v, Finset.mem_univ v, hgt⟩
      omega
    have hno_c2 : ∀ v : Fin (2 ^ d), DegGadgetVertex.copy2 v ∉ S' := by
      intro v hc2
      have h4 := hblk_eq4 v
      rw [sum_vBlock_inter_eq] at h4
      have hc1 := hall1 v
      have hm0 := hall_m0 v
      simp only [hc1, hc2, hm0, ↓reduceIte] at h4
      omega
    have hno_m1 : ∀ v : Fin (2 ^ d), DegGadgetVertex.mid 1 v ∉ S' := by
      intro v hm1
      have hm2 : DegGadgetVertex.mid 2 v ∈ S' := by
        rcases sep_of_three_hop (hb_sep 1 2 (by decide)) hS'_noTree
          (show (degGadgetGraph G).Adj (.tree 1 (binLeaf v)) (.copy2 v) from ⟨rfl, rfl⟩)
          (show (degGadgetGraph G).Adj (.copy2 v) (.mid 2 v) from rfl)
          (show (degGadgetGraph G).Adj (.mid 2 v) (.tree 2 (binLeaf v)) from ⟨rfl, rfl⟩) with
          h | h
        · exact False.elim (hno_c2 v h)
        · exact h
      have h4 := hblk_eq4 v
      rw [sum_vBlock_inter_eq] at h4
      have hc1 := hall1 v
      have hm0 := hall_m0 v
      simp only [hc1, hm0, hm1, hm2, ↓reduceIte] at h4
      omega
    -- Now every `v` must put `copy1 v, mid 0 v, mid 2 v` into `S_x = T.closedAncestors x ⊆ S'`
    set Sx := T.closedAncestors x
    have hSx_sub : Sx ⊆ S' := fun z hz =>
      ForestOrder.mem_closedAncestors.mpr
        (T.le_trans z x b (ForestOrder.mem_closedAncestors.mp hz) hx_le_b)
    have hSx_noTree : ∀ j u, DegGadgetVertex.tree j u ∉ Sx := fun j u h =>
      hx_noTree j u (ForestOrder.mem_closedAncestors.mp h)
    have hSx_blk : ∀ v : Fin (2 ^ d), 4 ≤ ∑ y ∈ Sx ∩ vBlock v, degGadgetWeight d k y := by
      intro v
      have hc1x : DegGadgetVertex.copy1 v ∈ Sx := by
        rcases sep_of_three_hop (fun a ha b hb p =>
            hx_sep01 b hb a ha p.reverse |> fun ⟨z, hz, hzS⟩ => ⟨z, by simpa using hz, hzS⟩)
            hSx_noTree
          (show (degGadgetGraph G).Adj (.tree 1 (binLeaf v)) (.mid 1 v) from ⟨rfl, rfl⟩)
          (show (degGadgetGraph G).Adj (.mid 1 v) (.copy1 v) from rfl)
          (show (degGadgetGraph G).Adj (.copy1 v) (.tree 0 (binLeaf v)) from ⟨rfl, rfl⟩) with
          h | h
        · exact False.elim (hno_m1 v (hSx_sub h))
        · exact h
      have hm0x : DegGadgetVertex.mid 0 v ∈ Sx := by
        rcases sep_of_three_hop (fun a ha b hb p =>
            hx_sep01 b hb a ha p.reverse |> fun ⟨z, hz, hzS⟩ => ⟨z, by simpa using hz, hzS⟩)
            hSx_noTree
          (show (degGadgetGraph G).Adj (.tree 1 (binLeaf v)) (.copy2 v) from ⟨rfl, rfl⟩)
          (show (degGadgetGraph G).Adj (.copy2 v) (.mid 0 v) from rfl)
          (show (degGadgetGraph G).Adj (.mid 0 v) (.tree 0 (binLeaf v)) from ⟨rfl, rfl⟩) with
          h | h
        · exact False.elim (hno_c2 v (hSx_sub h))
        · exact h
      have hm2x : DegGadgetVertex.mid 2 v ∈ Sx := by
        rcases sep_of_three_hop hx_sep12 hSx_noTree
          (show (degGadgetGraph G).Adj (.tree 1 (binLeaf v)) (.copy2 v) from ⟨rfl, rfl⟩)
          (show (degGadgetGraph G).Adj (.copy2 v) (.mid 2 v) from rfl)
          (show (degGadgetGraph G).Adj (.mid 2 v) (.tree 2 (binLeaf v)) from ⟨rfl, rfl⟩) with
          h | h
        · exact False.elim (hno_c2 v (hSx_sub h))
        · exact h
      rw [sum_vBlock_inter_eq]
      simp only [hc1x, hm0x, hm2x, ↓reduceIte]; omega
    have hSx_ge4n : 4 * 2 ^ d ≤ ∑ a ∈ Sx, degGadgetWeight d k a := by
      calc 4 * 2 ^ d
          = ∑ _v : Fin (2 ^ d), 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ v : Fin (2 ^ d), ∑ y ∈ Sx ∩ vBlock v, degGadgetWeight d k y :=
            Finset.sum_le_sum fun v _ => hSx_blk v
        _ ≤ ∑ a ∈ Sx, degGadgetWeight d k a := sum_vBlock_inter_le Sx
    let v0 : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩
    have hc2_not_x : ¬ T.le (.copy2 v0) x := fun h =>
      hno_c2 v0 (hSx_sub (ForestOrder.mem_closedAncestors.mpr h))
    have hge := sum_closedAncestors_add_alpha_add_weight_le (k := k) hT (ht 1) hx1 (hx_noTree 1)
      (by rintro ⟨u, hu⟩; cases hu) hc2_not_x
      (show (degGadgetGraph G).Adj (.copy2 v0) (.tree 1 (binLeaf v0)) from ⟨rfl, rfl⟩)
      (by rw [degGadgetWeight_copy2])
    have htot := hge.trans hdep
    rw [degGadgetWeight_copy2, degTarget_eq] at htot
    dsimp only [Sx] at hSx_ge4n
    omega
  · push Not at hall1
    obtain ⟨v, hv⟩ := hall1
    have hge := sum_closedAncestors_add_alpha_add_weight_le (k := k) hT (ht 0) hb0 (hb_noTree 0)
      (by rintro ⟨u, hu⟩; cases hu)
      (fun h => hv (ForestOrder.mem_closedAncestors.mpr h))
      (show (degGadgetGraph G).Adj (.copy1 v) (.tree 0 (binLeaf v)) from ⟨rfl, rfl⟩)
      (by rw [degGadgetWeight_copy1])
    have htot := hge.trans hdep
    rw [degGadgetWeight_copy1, degTarget_eq] at htot
    dsimp only [S']
    omega

/-- **Claim 4 & Lemma 2 (inequality form, `lem:small-td-small-vs`, `main.tex:841-909`)**:
For `k + 2 ≤ 2 ^ d` (i.e. `k < n - 1`), if `wtd(degGadgetGraph G, degGadgetWeight d k) ≤ k'`,
then `G` admits a vertex cover of size at most `k`. -/
theorem lemma_small_td_small_vs_le {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    (hk : k + 2 ≤ 2 ^ d)
    (hwtd : weightedTreedepth (degGadgetGraph G) (degGadgetWeight d k) ≤ degTarget d k) :
    ∃ S : Finset (Fin (2 ^ d)),
      (∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card ≤ k := by
  classical
  obtain ⟨T, hT, hdep⟩ := hasWeightedTreedepthLe_iff.mp
    (hasWeightedTreedepthLe_weightedTreedepth (degGadgetGraph G) (degGadgetWeight d k))
  have hdep' : weightedDepth T (degGadgetWeight d k) ≤ degTarget d k := hdep.trans hwtd
  -- Extract unique tree minima `t 0, t 1, t 2` and pairwise LCAs `c01, c02, c12`
  choose t ht _ using fun j : Fin 3 => exists_unique_tree_min hT j
  obtain ⟨c01, hc01_0, hc01_1, hc01_max, hc01_sep⟩ :=
    exists_lca_sep hT hdep' t ht (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨c02, hc02_0, hc02_2, hc02_max, hc02_sep⟩ :=
    exists_lca_sep hT hdep' t ht (by decide : (0 : Fin 3) ≠ 2)
  obtain ⟨c12, hc12_1, hc12_2, hc12_max, hc12_sep⟩ :=
    exists_lca_sep hT hdep' t ht (by decide : (1 : Fin 3) ≠ 2)
  -- Helper: from ANY `b` above all three LCAs with `w(T.closedAncestors b) ≤ 3n + k`, extract `S`
  have extract_vc : ∀ (b : DegGadgetVertex d),
      T.le c01 b → T.le c02 b → T.le c12 b →
      (∀ j u, ¬ T.le (.tree j u) b) →
      ∑ a ∈ T.closedAncestors b, degGadgetWeight d k a ≤ 3 * 2 ^ d + k →
      ∃ S : Finset (Fin (2 ^ d)), (∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card ≤ k := by
    intro b h01b h02b h12b hnoTree hw_le
    set S' := T.closedAncestors b
    have hS'_noTree : ∀ j u, DegGadgetVertex.tree j u ∉ S' := fun j u h =>
      hnoTree j u (ForestOrder.mem_closedAncestors.mp h)
    have hsep : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → ∀ u ∈ treeSet j₁, ∀ v ∈ treeSet j₂,
        ∀ p : (degGadgetGraph G).Walk u v, ∃ z ∈ p.support, z ∈ S' := by
      intro j₁ j₂ hj u hu v hv p
      have lift : ∀ {c : DegGadgetVertex d}, T.le c b →
          (∃ z ∈ p.support, z ∈ T.closedAncestors c) → ∃ z ∈ p.support, z ∈ S' :=
        fun {c} hcb ⟨z, hzm, hzc⟩ => ⟨z, hzm, ForestOrder.mem_closedAncestors.mpr
          (T.le_trans z c b (ForestOrder.mem_closedAncestors.mp hzc) hcb)⟩
      fin_cases j₁ <;> fin_cases j₂
      · exact False.elim (hj rfl)
      · exact lift h01b (hc01_sep u hu v hv p)
      · exact lift h02b (hc02_sep u hu v hv p)
      · obtain ⟨z, hzm, hzc⟩ := hc01_sep v hv u hu p.reverse
        exact lift h01b ⟨z, by simpa using hzm, hzc⟩
      · exact False.elim (hj rfl)
      · exact lift h12b (hc12_sep u hu v hv p)
      · obtain ⟨z, hzm, hzc⟩ := hc02_sep v hv u hu p.reverse
        exact lift h02b ⟨z, by simpa using hzm, hzc⟩
      · obtain ⟨z, hzm, hzc⟩ := hc12_sep v hv u hu p.reverse
        exact lift h12b ⟨z, by simpa using hzm, hzc⟩
      · exact False.elim (hj rfl)
    let S : Finset (Fin (2 ^ d)) := Finset.univ.filter fun v =>
      DegGadgetVertex.copy1 v ∈ S' ∨ DegGadgetVertex.copy2 v ∈ S'
    refine ⟨S, fun u v huv => ?_, ?_⟩
    · rcases sep_of_three_hop (hsep 0 1 (by decide)) hS'_noTree
        (show (degGadgetGraph G).Adj (.tree 0 (binLeaf u)) (.copy1 u) from ⟨rfl, rfl⟩)
        (show (degGadgetGraph G).Adj (.copy1 u) (.copy2 v) from huv)
        (show (degGadgetGraph G).Adj (.copy2 v) (.tree 1 (binLeaf v)) from ⟨rfl, rfl⟩) with
        h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr h⟩)
    · have hblk_lb : ∀ v : Fin (2 ^ d),
          (if v ∈ S then 4 else 3) ≤ ∑ x ∈ S' ∩ vBlock v, degGadgetWeight d k x := by
        intro v
        rw [sum_vBlock_inter_eq]
        by_cases hc1 : DegGadgetVertex.copy1 v ∈ S'
        · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl hc1⟩
          by_cases hc2 : DegGadgetVertex.copy2 v ∈ S'
          · simp only [hvS, hc1, hc2, ↓reduceIte]; omega
          · have hm0 : DegGadgetVertex.mid 0 v ∈ S' := by
              rcases sep_of_three_hop (hsep 1 0 (by decide)) hS'_noTree
                (show (degGadgetGraph G).Adj (.tree 1 (binLeaf v)) (.copy2 v) from ⟨rfl, rfl⟩)
                (show (degGadgetGraph G).Adj (.copy2 v) (.mid 0 v) from rfl)
                (show (degGadgetGraph G).Adj (.mid 0 v) (.tree 0 (binLeaf v)) from ⟨rfl, rfl⟩) with
                h | h
              · exact False.elim (hc2 h)
              · exact h
            have hm2 : DegGadgetVertex.mid 2 v ∈ S' := by
              rcases sep_of_three_hop (hsep 1 2 (by decide)) hS'_noTree
                (show (degGadgetGraph G).Adj (.tree 1 (binLeaf v)) (.copy2 v) from ⟨rfl, rfl⟩)
                (show (degGadgetGraph G).Adj (.copy2 v) (.mid 2 v) from rfl)
                (show (degGadgetGraph G).Adj (.mid 2 v) (.tree 2 (binLeaf v)) from ⟨rfl, rfl⟩) with
                h | h
              · exact False.elim (hc2 h)
              · exact h
            simp only [hvS, hc1, hc2, hm0, hm2, ↓reduceIte]; omega
        · by_cases hc2 : DegGadgetVertex.copy2 v ∈ S'
          · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr hc2⟩
            have hm1 : DegGadgetVertex.mid 1 v ∈ S' := by
              rcases sep_of_three_hop (hsep 0 1 (by decide)) hS'_noTree
                (show (degGadgetGraph G).Adj (.tree 0 (binLeaf v)) (.copy1 v) from ⟨rfl, rfl⟩)
                (show (degGadgetGraph G).Adj (.copy1 v) (.mid 1 v) from rfl)
                (show (degGadgetGraph G).Adj (.mid 1 v) (.tree 1 (binLeaf v)) from ⟨rfl, rfl⟩) with
                h | h
              · exact False.elim (hc1 h)
              · exact h
            have hm2 : DegGadgetVertex.mid 2 v ∈ S' := by
              rcases sep_of_three_hop (hsep 0 2 (by decide)) hS'_noTree
                (show (degGadgetGraph G).Adj (.tree 0 (binLeaf v)) (.copy1 v) from ⟨rfl, rfl⟩)
                (show (degGadgetGraph G).Adj (.copy1 v) (.mid 2 v) from rfl)
                (show (degGadgetGraph G).Adj (.mid 2 v) (.tree 2 (binLeaf v)) from ⟨rfl, rfl⟩) with
                h | h
              · exact False.elim (hc1 h)
              · exact h
            simp only [hvS, hc1, hc2, hm1, hm2, ↓reduceIte]; omega
          · have hvS : v ∉ S := by simp [S, hc1, hc2]
            have hm0 : DegGadgetVertex.mid 0 v ∈ S' := by
              rcases sep_of_three_hop (hsep 1 0 (by decide)) hS'_noTree
                (show (degGadgetGraph G).Adj (.tree 1 (binLeaf v)) (.copy2 v) from ⟨rfl, rfl⟩)
                (show (degGadgetGraph G).Adj (.copy2 v) (.mid 0 v) from rfl)
                (show (degGadgetGraph G).Adj (.mid 0 v) (.tree 0 (binLeaf v)) from ⟨rfl, rfl⟩) with
                h | h
              · exact False.elim (hc2 h)
              · exact h
            have hm1 : DegGadgetVertex.mid 1 v ∈ S' := by
              rcases sep_of_three_hop (hsep 0 1 (by decide)) hS'_noTree
                (show (degGadgetGraph G).Adj (.tree 0 (binLeaf v)) (.copy1 v) from ⟨rfl, rfl⟩)
                (show (degGadgetGraph G).Adj (.copy1 v) (.mid 1 v) from rfl)
                (show (degGadgetGraph G).Adj (.mid 1 v) (.tree 1 (binLeaf v)) from ⟨rfl, rfl⟩) with
                h | h
              · exact False.elim (hc1 h)
              · exact h
            have hm2 : DegGadgetVertex.mid 2 v ∈ S' := by
              rcases sep_of_three_hop (hsep 0 2 (by decide)) hS'_noTree
                (show (degGadgetGraph G).Adj (.tree 0 (binLeaf v)) (.copy1 v) from ⟨rfl, rfl⟩)
                (show (degGadgetGraph G).Adj (.copy1 v) (.mid 2 v) from rfl)
                (show (degGadgetGraph G).Adj (.mid 2 v) (.tree 2 (binLeaf v)) from ⟨rfl, rfl⟩) with
                h | h
              · exact False.elim (hc1 h)
              · exact h
            simp only [hvS, hc1, hc2, hm0, hm1, hm2, ↓reduceIte]; omega
      have hsum_S : ∑ v : Fin (2 ^ d), (if v ∈ S then 4 else 3) = 3 * 2 ^ d + S.card := by
        have hrew : ∀ v : Fin (2 ^ d), (if v ∈ S then 4 else 3) = 3 + if v ∈ S then 1 else 0 := by
          intro v; by_cases hv : v ∈ S <;> simp [hv]
        simp only [hrew, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        omega
      have hge := (hsum_S ▸ Finset.sum_le_sum fun v _ => hblk_lb v).trans (sum_vBlock_inter_le S')
      omega
  -- Split into the 3 cases for the maximal LCA among `c01, c02, c12`
  have hcomp_01_02 : T.le c01 c02 ∨ T.le c02 c01 := T.le_total_of_le hc01_0 hc02_0
  have hcomp_01_12 : T.le c01 c12 ∨ T.le c12 c01 := T.le_total_of_le hc01_1 hc12_1
  have hcomp_02_12 : T.le c02 c12 ∨ T.le c12 c02 := T.le_total_of_le hc02_2 hc12_2
  -- Case 1: `c01` is maximal (`c02 ≤ c01` and `c12 ≤ c01`)
  by_cases hcase1 : T.le c02 c01 ∧ T.le c12 c01
  · have hnoTree : ∀ j u, ¬ T.le (.tree j u) c01 :=
      not_tree_le_common_anc hT hdep' t ht (by decide) hc01_0 hc01_1
    refine extract_vc c01 (T.le_refl c01) hcase1.1 hcase1.2 hnoTree ?_
    set S' := T.closedAncestors c01
    by_cases h1 : ∀ v : Fin (2 ^ d), DegGadgetVertex.copy1 v ∈ S'
    · by_cases h2 : ∀ v : Fin (2 ^ d), DegGadgetVertex.copy2 v ∈ S'
      · exfalso
        have hw_ge4n : 4 * 2 ^ d ≤ ∑ a ∈ S', degGadgetWeight d k a := by
          calc 4 * 2 ^ d
              = ∑ _v : Fin (2 ^ d), 4 := by simp [Nat.mul_comm]
            _ ≤ ∑ v : Fin (2 ^ d), ∑ y ∈ S' ∩ vBlock v, degGadgetWeight d k y := by
                refine Finset.sum_le_sum fun v _ => ?_
                rw [sum_vBlock_inter_eq]
                have hc1 := h1 v; have hc2 := h2 v
                simp only [hc1, hc2, ↓reduceIte]; omega
            _ ≤ ∑ a ∈ S', degGadgetWeight d k a := sum_vBlock_inter_le S'
        let v0 : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩
        by_cases hm0 : DegGadgetVertex.mid 0 v0 ∈ S'
        · have hw_ge4n1 : 4 * 2 ^ d + 1 ≤ ∑ a ∈ S', degGadgetWeight d k a := by
            have hge4 : ∀ v : Fin (2 ^ d), 4 ≤ ∑ y ∈ S' ∩ vBlock v, degGadgetWeight d k y := by
              intro v; rw [sum_vBlock_inter_eq]
              have hc1 := h1 v; have hc2 := h2 v
              simp only [hc1, hc2, ↓reduceIte]; omega
            have hge5 : 5 ≤ ∑ y ∈ S' ∩ vBlock v0, degGadgetWeight d k y := by
              rw [sum_vBlock_inter_eq]
              have hc1 := h1 v0; have hc2 := h2 v0
              simp only [hc1, hc2, hm0, ↓reduceIte]; omega
            have hlt : ∑ _v : Fin (2 ^ d), 4 <
                ∑ v : Fin (2 ^ d), ∑ y ∈ S' ∩ vBlock v, degGadgetWeight d k y :=
              Finset.sum_lt_sum (fun v _ => hge4 v) ⟨v0, Finset.mem_univ v0, by omega⟩
            have hle := sum_vBlock_inter_le (k := k) S'
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
            omega
          have htot := (sum_closedAncestors_add_alpha_le hT (ht 0) hc01_0 (hnoTree 0)).trans hdep'
          rw [degTarget_eq] at htot; dsimp only [S'] at hw_ge4n1; omega
        · have htot := (sum_closedAncestors_add_alpha_add_weight_le (k := k) hT (ht 0) hc01_0
            (hnoTree 0) (by rintro ⟨u, hu⟩; cases hu)
            (fun h => hm0 (ForestOrder.mem_closedAncestors.mpr h))
            (show (degGadgetGraph G).Adj (.mid 0 v0) (.tree 0 (binLeaf v0)) from ⟨rfl, rfl⟩)
            (by rw [degGadgetWeight_mid]; omega)).trans hdep'
          rw [degGadgetWeight_mid, degTarget_eq] at htot; dsimp only [S'] at hw_ge4n; omega
      · push Not at h2
        obtain ⟨v, hv⟩ := h2
        have htot := (sum_closedAncestors_add_alpha_add_weight_le (k := k) hT (ht 1) hc01_1
          (hnoTree 1) (by rintro ⟨u, hu⟩; cases hu)
          (fun h => hv (ForestOrder.mem_closedAncestors.mpr h))
          (show (degGadgetGraph G).Adj (.copy2 v) (.tree 1 (binLeaf v)) from ⟨rfl, rfl⟩)
          (by rw [degGadgetWeight_copy2])).trans hdep'
        rw [degGadgetWeight_copy2, degTarget_eq] at htot; dsimp only [S']; omega
    · push Not at h1
      obtain ⟨v, hv⟩ := h1
      have htot := (sum_closedAncestors_add_alpha_add_weight_le (k := k) hT (ht 0) hc01_0
        (hnoTree 0) (by rintro ⟨u, hu⟩; cases hu)
        (fun h => hv (ForestOrder.mem_closedAncestors.mpr h))
        (show (degGadgetGraph G).Adj (.copy1 v) (.tree 0 (binLeaf v)) from ⟨rfl, rfl⟩)
        (by rw [degGadgetWeight_copy1])).trans hdep'
      rw [degGadgetWeight_copy1, degTarget_eq] at htot; dsimp only [S']; omega
  -- Otherwise either `c02` is maximal (`c01 = c12 ≤ c02`) or `c12` is maximal (`c01 = c02 ≤ c12`)
  · rcases hcomp_02_12 with h02_le_12 | h12_le_02
    · -- Case 3: `c12` is maximal (`c01 = c02 ≤ c12`); transport along `degGadgetSwap12 G`.
      have hc01_le_12 : T.le c01 c12 := by
        rcases hcomp_01_12 with h | h
        · exact h
        · exfalso; exact hcase1 ⟨T.le_trans c02 c12 c01 h02_le_12 h, h⟩
      have hc01_eq_02 : c01 = c02 := by
        apply T.le_antisymm
        · exact hc02_max c01 hc01_0 (T.le_trans c01 c12 (t 2) hc01_le_12 hc12_2)
        · exact hc01_max c02 hc02_0 (T.le_trans c02 c12 (t 1) h02_le_12 hc12_1)
      let φ := degGadgetSwap12 G
      let T' : ForestOrder (DegGadgetVertex d) := T.comap φ.toEquiv.toEmbedding
      have hT' : IsTreedepthDecomposition (degGadgetGraph G) T' := by
        rw [isTreedepthDecomposition_iff]
        intro a b hab
        simp only [T', ForestOrder.comap_le]
        exact (isTreedepthDecomposition_iff.mp hT) (φ.map_rel_iff.mpr hab)
      have hdep_T' : weightedDepth T' (degGadgetWeight d k) ≤ degTarget d k := by
        have hwt : degGadgetWeight d k ∘ φ.toEquiv = degGadgetWeight d k := by
          funext z; exact degGadgetWeight_swap12 G z
        have heq := weightedDepth_comap_eq T (degGadgetWeight d k) φ.toEquiv
        rw [hwt] at heq
        exact heq ▸ hdep'
      let t' : Fin 3 → DegGadgetVertex d := fun j => φ.symm (t (swapFin3 j))
      have ht' : ∀ j, t' j ∈ treeSet j ∧ ∀ y ∈ treeSet j, T'.le (t' j) y := by
        intro j
        constructor
        · obtain ⟨u, hu⟩ := (ht (swapFin3 j)).1
          refine ⟨u, ?_⟩
          have hphi : φ (.tree j u) = t (swapFin3 j) := by
            rw [hu]; rfl
          exact (φ.symm_apply_eq).mpr hphi.symm
        · intro y ⟨u, hu⟩
          simp only [T', ForestOrder.comap_le, Equiv.coe_toEmbedding]
          have h1 : φ.toEquiv (t' j) = t (swapFin3 j) := φ.apply_symm_apply _
          rw [h1]
          apply (ht (swapFin3 j)).2
          rw [hu]; exact ⟨u, rfl⟩
      have hb'_0 : T'.le (φ.symm c12) (t' 0) := by
        simp only [T', ForestOrder.comap_le, Equiv.coe_toEmbedding]
        have h1 : φ.toEquiv (φ.symm c12) = c12 := φ.apply_symm_apply _
        have h2 : φ.toEquiv (t' 0) = t 1 := φ.apply_symm_apply _
        rw [h1, h2]; exact hc12_1
      have hx'_le_b' : T'.le (φ.symm c01) (φ.symm c12) := by
        simp only [T', ForestOrder.comap_le, Equiv.coe_toEmbedding]
        have h1 : φ.toEquiv (φ.symm c01) = c01 := φ.apply_symm_apply _
        have h2 : φ.toEquiv (φ.symm c12) = c12 := φ.apply_symm_apply _
        rw [h1, h2]; exact hc01_le_12
      have hx'_1 : T'.le (φ.symm c01) (t' 1) := by
        simp only [T', ForestOrder.comap_le, Equiv.coe_toEmbedding]
        have h1 : φ.toEquiv (φ.symm c01) = c01 := φ.apply_symm_apply _
        have h2 : φ.toEquiv (t' 1) = t 0 := φ.apply_symm_apply _
        rw [h1, h2]; exact hc01_0
      have hb'_noTree : ∀ j u, ¬ T'.le (.tree j u) (φ.symm c12) := by
        intro j u hle
        simp only [T', ForestOrder.comap_le, Equiv.coe_toEmbedding] at hle
        have h1 : φ.toEquiv (φ.symm c12) = c12 := φ.apply_symm_apply _
        rw [h1] at hle
        exact not_tree_le_common_anc hT hdep' t ht (by decide) hc12_1 hc12_2 (swapFin3 j) u hle
      have hx'_noTree : ∀ j u, ¬ T'.le (.tree j u) (φ.symm c01) := by
        intro j u hle
        simp only [T', ForestOrder.comap_le, Equiv.coe_toEmbedding] at hle
        have h1 : φ.toEquiv (φ.symm c01) = c01 := φ.apply_symm_apply _
        rw [h1] at hle
        exact not_tree_le_common_anc hT hdep' t ht (by decide) hc01_0 hc01_1 (swapFin3 j) u hle
      have lift_sep' : ∀ {j₁ j₂ : Fin 3} {c : DegGadgetVertex d},
          (∀ u ∈ treeSet (swapFin3 j₁), ∀ v ∈ treeSet (swapFin3 j₂),
            ∀ p : (degGadgetGraph G).Walk u v, ∃ z ∈ p.support, z ∈ T.closedAncestors c) →
          ∀ u ∈ treeSet j₁, ∀ v ∈ treeSet j₂,
            ∀ p : (degGadgetGraph G).Walk u v,
              ∃ z ∈ p.support, z ∈ T'.closedAncestors (φ.symm c) := by
        intro j₁ j₂ c hsp u ⟨u₁, hu⟩ v ⟨u₂, hv⟩ p
        have hu' : φ u ∈ treeSet (swapFin3 j₁) := by rw [hu]; exact ⟨u₁, rfl⟩
        have hv' : φ v ∈ treeSet (swapFin3 j₂) := by rw [hv]; exact ⟨u₂, rfl⟩
        obtain ⟨z, hz_mem, hz_anc⟩ := hsp (φ u) hu' (φ v) hv' (p.map φ.toHom)
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hz_mem
        rcases hz_mem with ⟨z0, hz0_mem, rfl⟩
        refine ⟨z0, hz0_mem, ForestOrder.mem_closedAncestors.mpr ?_⟩
        simp only [T', ForestOrder.comap_le, Equiv.coe_toEmbedding]
        have h1 : φ.toEquiv (φ.symm c) = c := φ.apply_symm_apply _
        rw [h1]
        exact ForestOrder.mem_closedAncestors.mp hz_anc
      have hb'_sep : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → ∀ u ∈ treeSet j₁, ∀ v ∈ treeSet j₂,
          ∀ p : (degGadgetGraph G).Walk u v,
            ∃ z ∈ p.support, z ∈ T'.closedAncestors (φ.symm c12) := by
        intro j₁ j₂ hj
        refine lift_sep' (fun u hu v hv p => ?_)
        have lift : ∀ {c : DegGadgetVertex d}, T.le c c12 →
            (∃ z ∈ p.support, z ∈ T.closedAncestors c) →
            ∃ z ∈ p.support, z ∈ T.closedAncestors c12 :=
          fun {c} hcb ⟨z, hzm, hzc⟩ => ⟨z, hzm, ForestOrder.mem_closedAncestors.mpr
            (T.le_trans z c c12 (ForestOrder.mem_closedAncestors.mp hzc) hcb)⟩
        fin_cases j₁ <;> fin_cases j₂
        · exact False.elim (hj rfl)
        · obtain ⟨z, hzm, hzc⟩ := hc01_sep v hv u hu p.reverse
          exact lift hc01_le_12 ⟨z, by simpa using hzm, hzc⟩
        · exact lift (T.le_refl c12) (hc12_sep u hu v hv p)
        · exact lift hc01_le_12 (hc01_sep u hu v hv p)
        · exact False.elim (hj rfl)
        · exact lift h02_le_12 (hc02_sep u hu v hv p)
        · obtain ⟨z, hzm, hzc⟩ := hc12_sep v hv u hu p.reverse
          exact lift (T.le_refl c12) ⟨z, by simpa using hzm, hzc⟩
        · obtain ⟨z, hzm, hzc⟩ := hc02_sep v hv u hu p.reverse
          exact lift h02_le_12 ⟨z, by simpa using hzm, hzc⟩
        · exact False.elim (hj rfl)
      have hx'_sep01 : ∀ u ∈ treeSet 0, ∀ v ∈ treeSet 1,
          ∀ p : (degGadgetGraph G).Walk u v,
            ∃ z ∈ p.support, z ∈ T'.closedAncestors (φ.symm c01) :=
        lift_sep' (fun u hu v hv p => by
          obtain ⟨z, hzm, hzc⟩ := hc01_sep v hv u hu p.reverse
          exact ⟨z, by simpa using hzm, hzc⟩)
      have hx'_sep12 : ∀ u ∈ treeSet 1, ∀ v ∈ treeSet 2,
          ∀ p : (degGadgetGraph G).Walk u v,
            ∃ z ∈ p.support, z ∈ T'.closedAncestors (φ.symm c01) :=
        lift_sep' (fun u hu v hv p => by
          rw [hc01_eq_02]; exact hc02_sep u hu v hv p)
      have hw_T' := sum_S'_le_case_02 hT' hdep_T' hk t' ht' hb'_0 hb'_noTree hx'_le_b' hx'_1
        hx'_noTree hb'_sep hx'_sep01 hx'_sep12
      -- Transport `∑ a ∈ T'.closedAncestors (φ.symm c12)` back to `T.closedAncestors c12`
      have hw_eq : ∑ a ∈ T.closedAncestors c12, degGadgetWeight d k a =
          ∑ a ∈ T'.closedAncestors (φ.symm c12), degGadgetWeight d k a := by
        have hwt : degGadgetWeight d k ∘ φ.toEquiv = degGadgetWeight d k := by
          funext z; exact degGadgetWeight_swap12 G z
        have hpw := pathWeight_comap_eq T (degGadgetWeight d k) φ.toEquiv (φ.symm c12)
        have h1 : φ.toEquiv (φ.symm c12) = c12 := φ.apply_symm_apply _
        rw [hwt, h1, pathWeight_eq_sum, pathWeight_eq_sum] at hpw
        exact hpw.symm
      exact extract_vc c12 hc01_le_12 h02_le_12 (T.le_refl c12)
        (not_tree_le_common_anc hT hdep' t ht (by decide) hc12_1 hc12_2)
        (hw_eq ▸ hw_T')
    · -- Case 2: `c02` is maximal (`c01 = c12 ≤ c02`)
      have hc01_le_02 : T.le c01 c02 := by
        rcases hcomp_01_02 with h | h
        · exact h
        · exfalso; exact hcase1 ⟨h, T.le_trans c12 c02 c01 h12_le_02 h⟩
      have hc01_eq_12 : c01 = c12 := by
        apply T.le_antisymm
        · exact hc12_max c01 hc01_1 (T.le_trans c01 c02 (t 2) hc01_le_02 hc02_2)
        · exact hc01_max c12 (T.le_trans c12 c02 (t 0) h12_le_02 hc02_0) hc12_1
      have hb_noTree : ∀ j u, ¬ T.le (.tree j u) c02 :=
        not_tree_le_common_anc hT hdep' t ht (by decide) hc02_0 hc02_2
      have hx_noTree : ∀ j u, ¬ T.le (.tree j u) c01 :=
        not_tree_le_common_anc hT hdep' t ht (by decide) hc01_0 hc01_1
      have hb_sep : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → ∀ u ∈ treeSet j₁, ∀ v ∈ treeSet j₂,
          ∀ p : (degGadgetGraph G).Walk u v,
            ∃ z ∈ p.support, z ∈ T.closedAncestors c02 := by
        intro j₁ j₂ hj u hu v hv p
        have lift : ∀ {c : DegGadgetVertex d}, T.le c c02 →
            (∃ z ∈ p.support, z ∈ T.closedAncestors c) →
            ∃ z ∈ p.support, z ∈ T.closedAncestors c02 :=
          fun {c} hcb ⟨z, hzm, hzc⟩ => ⟨z, hzm, ForestOrder.mem_closedAncestors.mpr
            (T.le_trans z c c02 (ForestOrder.mem_closedAncestors.mp hzc) hcb)⟩
        fin_cases j₁ <;> fin_cases j₂
        · exact False.elim (hj rfl)
        · exact lift hc01_le_02 (hc01_sep u hu v hv p)
        · exact lift (T.le_refl c02) (hc02_sep u hu v hv p)
        · obtain ⟨z, hzm, hzc⟩ := hc01_sep v hv u hu p.reverse
          exact lift hc01_le_02 ⟨z, by simpa using hzm, hzc⟩
        · exact False.elim (hj rfl)
        · exact lift h12_le_02 (hc12_sep u hu v hv p)
        · obtain ⟨z, hzm, hzc⟩ := hc02_sep v hv u hu p.reverse
          exact lift (T.le_refl c02) ⟨z, by simpa using hzm, hzc⟩
        · obtain ⟨z, hzm, hzc⟩ := hc12_sep v hv u hu p.reverse
          exact lift h12_le_02 ⟨z, by simpa using hzm, hzc⟩
        · exact False.elim (hj rfl)
      have hx_sep12 : ∀ u ∈ treeSet 1, ∀ v ∈ treeSet 2,
          ∀ p : (degGadgetGraph G).Walk u v,
            ∃ z ∈ p.support, z ∈ T.closedAncestors c01 := by
        rw [hc01_eq_12]; exact hc12_sep
      have hw_le := sum_S'_le_case_02 hT hdep' hk t ht hc02_0 hb_noTree hc01_le_02 hc01_1
        hx_noTree hb_sep hc01_sep hx_sep12
      exact extract_vc c02 hc01_le_02 (T.le_refl c02) h12_le_02 hb_noTree hw_le

/-- **Lemma 2 (`lem:small-td-small-vs`, `main.tex:841-909`)**: For `k + 2 ≤ 2 ^ d`
(i.e. `k < n - 1`), if `degGadgetGraph G` has a treedepth decomposition of weighted depth
`degTarget d k` (or `≤`), then `G` has a vertex cover of size `k`. -/
theorem lemma_small_td_small_vs {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    (hk : k + 2 ≤ 2 ^ d)
    (hwtd : weightedTreedepth (degGadgetGraph G) (degGadgetWeight d k) ≤ degTarget d k) :
    ∃ S : Finset (Fin (2 ^ d)),
      (∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card = k := by
  classical
  obtain ⟨S, hcov, hcard⟩ := lemma_small_td_small_vs_le hk hwtd
  -- Pad `S` to exact cardinality `k` using vertices from `Finset.univ \ S`
  have hle_univ : k - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hle_univ
  have hdisj : Disjoint S E := Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
  refine ⟨S ∪ E, fun u v huv => ?_, ?_⟩
  · rcases hcov u v huv with hu | hv
    · exact Or.inl (Finset.mem_union_left E hu)
    · exact Or.inr (Finset.mem_union_left E hv)
  · rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega

/-- Combined equivalence of **Lemmas 1 and 2**: for `k + 2 ≤ 2 ^ d`, `G` admits a vertex cover of
size at most `k` if and only if `wtd(degGadgetGraph G, degGadgetWeight d k) ≤ degTarget d k`. -/
theorem degGadget_wtd_le_iff {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))} (hk : k + 2 ≤ 2 ^ d) :
    weightedTreedepth (degGadgetGraph G) (degGadgetWeight d k) ≤ degTarget d k ↔
      ∃ S : Finset (Fin (2 ^ d)), (∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card ≤ k :=
  ⟨lemma_small_td_small_vs_le hk, fun ⟨S, hcov, hcard⟩ => lemma_small_vc_small_td_le S hcov hcard⟩

end Papers.arxiv_2510_18584
