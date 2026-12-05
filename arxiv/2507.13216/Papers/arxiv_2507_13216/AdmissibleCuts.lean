module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.TreePosets

/-!
# Admissible Cuts, Pruned and Remainder Forests, and Cut Multiplicities

This module formalizes admissible cuts `AdmCut` of $\mathcal{N}$-forests, the pruned forest
$P^c(F)$ and remainder forest $R^c(F)$, trivial cuts, grafting decomposition for non-root
cuts of $n \triangleleft G$, additivity of weights, sizes, and $|\cdot|$ weights, cut
multiplicities $k(F_1, F_2, F)$, and finiteness of cut preimages.

## Main declarations

- `NForest.AdmCut`: antichain cuts on `NForest.Vertex F`, with `Fintype` and `DecidableEq`.
- `NForest.prunedForest`, `NForest.remainderForest`: pruned and remainder forests $P^c(F)$ and
  $R^c(F)$.
- `NForest.emptyCut`, `NForest.rootsCut`, `NForest.singletonCut`, `NForest.minimalCut`,
  `NForest.restrictAttachCut`: standard cut constructors and grafting restriction.
- `NForest.weight_add_remainderForest`, `NForest.size_add_remainderForest`,
  `NForest.absWeight_add_remainderForest`: additivity laws.
- `NForest.cutPairs`, `NForest.cutMult`, `NForest.pos_cutMult_self`,
  `NForest.finite_cut_source_forests`: cut multiplicities and finiteness.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §5.2: `NForest.AdmCut`, `NForest.prunedForest`,
  `NForest.remainderForest`, `NForest.emptyCut`, `NForest.rootsCut`, `NForest.singletonCut`,
  `NForest.cutPairs`, `NForest.cutMult`, `NForest.finite_cut_source_forests`.
- §5.3: `NForest.restrictAttachCut`,
  `NForest.prunedForest_singleton_attach`, `NForest.remainderForest_singleton_attach`.
- §6.1: `NForest.minimalCut`, `NForest.prunedForest_weight_eq_sum`,
  `NForest.weight_add_remainderForest`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

namespace NForest

@[expose] public section

/-- Admissible cut of an `𝒩`-forest `F`: a vertex subset forming an antichain. -/
@[ext]
structure AdmCut {ν : ℕ} (F : NForest ν) : Type where
  /-- Underlying vertex subset of the cut. -/
  support : Finset (Vertex F)
  /-- Antichain condition: no vertex in `support` is a proper ancestor of another. -/
  antichain : ∀ u ∈ support, ∀ v ∈ support, u ≤ v → u = v

end

public section

private lemma option_get_congr' {α : Type*} {o₁ o₂ : Option α} (h : o₁ = o₂)
    (h₁ : o₁.isSome) (h₂ : o₂.isSome) : o₁.get h₁ = o₂.get h₂ := by
  subst h; rfl

instance instDecidableEqAdmCut {ν : ℕ} (F : NForest ν) : DecidableEq (AdmCut F) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.support = c₂.support) AdmCut.ext_iff.symm

noncomputable instance instFintypeAdmCut {ν : ℕ} (F : NForest ν) : Fintype (AdmCut F) :=
  Fintype.ofEquiv
    { s : Finset (Vertex F) // ∀ u ∈ s, ∀ v ∈ s, u ≤ v → u = v }
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun c ↦ ⟨c.support, c.antichain⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem admCut_isAntichain {ν : ℕ} {F : NForest ν} (c : AdmCut F) :
    IsAntichain (· ≤ ·) (c.support : Set (Vertex F)) :=
  fun _ hu _ hv hne hle ↦ hne (c.antichain _ hu _ hv hle)

/-- Pruned forest `P^c(F)` obtained as the product of subtrees rooted at vertices in `c`. -/
noncomputable def prunedForest {ν : ℕ} (F : NForest ν) (c : AdmCut F) : NForest ν :=
  ⟨c.support.val.map vertexSubtree⟩

theorem prunedForest_def {ν : ℕ} (F : NForest ν) (c : AdmCut F) :
    prunedForest F c = ⟨c.support.val.map vertexSubtree⟩ := by rfl

private def shiftPaths (i : ℕ) (S : Finset (List ℕ)) : Finset (List ℕ) :=
  S.biUnion fun p ↦ match p with
    | j :: ps => if j = i then {ps} else ∅
    | [] => ∅

private lemma mem_shiftPaths_iff {i : ℕ} {S : Finset (List ℕ)} {p : List ℕ} :
    p ∈ shiftPaths i S ↔ i :: p ∈ S := by
  simp only [shiftPaths, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hmem⟩
    cases q with
    | nil => simp at hmem
    | cons j ps =>
      dsimp only at hmem
      split_ifs at hmem with hj
      · subst hj; rw [Finset.mem_singleton] at hmem; simpa [hmem] using hq
      · simp at hmem
  · intro hi
    exact ⟨i :: p, hi, by simp⟩

private noncomputable def prunedTreeAux {ν : ℕ} (T : NTree ν) (S : Finset (List ℕ)) :
    NForest ν :=
  ⟨S.val.bind fun p ↦ match T.subtreeAt? p with
    | some U => {U}
    | none => 0⟩

private noncomputable def remainderTreeAux {ν : ℕ} (T : NTree ν) (S : Finset (List ℕ)) :
    NForest ν :=
  if [] ∈ S then 1
  else
    singleton
      (NTree.attach T.rootLabel
        (∏ i : Fin T.children.sortedTrees.length,
          remainderTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 S)))
termination_by T.size
decreasing_by exact NTree.size_sortedChild_lt T i

/-- Remainder forest `R^c(F)` obtained by removing all subtrees rooted in `c`. -/
noncomputable def remainderForest {ν : ℕ} (F : NForest ν) (c : AdmCut F) : NForest ν :=
  let S := c.support.image Vertex.path
  ∏ i : Fin F.sortedTrees.length, remainderTreeAux (F.sortedTrees[i]) (shiftPaths i.1 S)

private lemma remainderForest_def {ν : ℕ} (F : NForest ν) (c : AdmCut F) :
    remainderForest F c =
      ∏ i : Fin F.sortedTrees.length,
        remainderTreeAux (F.sortedTrees[i]) (shiftPaths i.1 (c.support.image Vertex.path)) := by
  rfl

private lemma remainderTreeAux_empty {ν : ℕ} (T : NTree ν) :
    remainderTreeAux T ∅ = singleton T := by
  rw [remainderTreeAux, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_empty []))]
  have hshift : ∀ i : ℕ, shiftPaths i ∅ = ∅ := fun i ↦ by
    ext p; simp [mem_shiftPaths_iff]
  have hprod : (∏ i : Fin T.children.sortedTrees.length,
      remainderTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 ∅)) = T.children := by
    have hcongr : (∏ i : Fin T.children.sortedTrees.length,
        remainderTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 ∅)) =
        ∏ i : Fin T.children.sortedTrees.length, singleton (T.children.sortedTrees[i]) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hshift]
      have : T.children.sortedTrees[i].size < T.size := NTree.size_sortedChild_lt T i
      exact remainderTreeAux_empty (T.children.sortedTrees[i])
    rw [hcongr, prod_singleton_sortedTrees]
  rw [hprod, NTree.attach_rootLabel_children]
termination_by T.size
decreasing_by exact NTree.size_sortedChild_lt T i

private lemma trees_prod_finset {ν : ℕ} {ι : Type*} (l : Finset ι)
    (f : ι → NForest ν) : (∏ i ∈ l, f i).trees = ∑ i ∈ l, (f i).trees := by
  classical
  induction l using Finset.induction with
  | empty => simp
  | insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, trees_mul, ih]

private lemma weight_prod_finset {ν : ℕ} {ι : Type*} (l : Finset ι) (f : ι → NForest ν) :
    (∏ i ∈ l, f i).weight = ∑ i ∈ l, (f i).weight := by
  classical
  induction l using Finset.induction with
  | empty => simp
  | insert a s has ih => simp [Finset.prod_insert has, Finset.sum_insert has, ih]

private lemma size_prod_finset {ν : ℕ} {ι : Type*} (l : Finset ι) (f : ι → NForest ν) :
    (∏ i ∈ l, f i).size = ∑ i ∈ l, (f i).size := by
  classical
  induction l using Finset.induction with
  | empty => simp
  | insert a s has ih => simp [Finset.prod_insert has, Finset.sum_insert has, ih]

private lemma finset_biUnion_val_eq_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (hdisj : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ≠ b → Disjoint (f a) (f b)) :
    (s.biUnion f).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hdisj_at : Disjoint (f a) (t.biUnion f) := by
      rw [Finset.disjoint_left]
      intro x hxa hxt
      rcases Finset.mem_biUnion.mp hxt with ⟨b, hb, hxb⟩
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
          (fun h ↦ hat (h ▸ hb)))
        hxa hxb
    rw [Finset.biUnion_insert, Finset.sum_insert hat, ← Finset.disjUnion_eq_union _ _ hdisj_at,
      Finset.disjUnion_val, ih fun ⦃x y⦄ hx hy ↦
        hdisj (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)]

private lemma multiset_sum_bind {α β γ : Type*} (s : Finset α) (f : α → Multiset β)
    (g : β → Multiset γ) :
    (∑ i ∈ s, f i).bind g = ∑ i ∈ s, (f i).bind g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, Multiset.add_bind, ih]

private lemma prunedTreeAux_eq_prod {ν : ℕ} (T : NTree ν) (S : Finset (List ℕ))
    (hvalid : ∀ p ∈ S, (T.subtreeAt? p).isSome) (hnil : [] ∉ S) :
    prunedTreeAux T S =
      ∏ i : Fin T.children.sortedTrees.length,
        prunedTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 S) := by
  have hpart : S = Finset.univ.biUnion
      fun i : Fin T.children.sortedTrees.length ↦ (shiftPaths i.1 S).image (i.1 :: ·) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, mem_shiftPaths_iff]
    constructor
    · intro hp
      cases p with
      | nil => exact absurd hp hnil
      | cons k q =>
        have hk : k < T.children.sortedTrees.length :=
          ((NTree.valid_cons_iff T k q).mp (hvalid (k :: q) hp)).1
        exact ⟨⟨k, hk⟩, q, hp, rfl⟩
    · rintro ⟨i, q, hq, rfl⟩
      exact hq
  have hdisj : ∀ ⦃i j : Fin T.children.sortedTrees.length⦄,
      i ∈ Finset.univ → j ∈ Finset.univ → i ≠ j →
      Disjoint ((shiftPaths i.1 S).image (i.1 :: ·))
        ((shiftPaths j.1 S).image (j.1 :: ·)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro p hi hj
    rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨_, _, hEq⟩
    exact hij (Fin.ext (List.cons.inj hEq).1.symm)
  have hbind := trees_prod_finset Finset.univ fun i : Fin T.children.sortedTrees.length ↦
    prunedTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 S)
  ext1
  rw [prunedTreeAux, hbind]
  have hSval : S.val = ∑ i : Fin T.children.sortedTrees.length,
      ((shiftPaths i.1 S).image (i.1 :: ·)).val := by
    conv_lhs => rw [hpart]
    exact finset_biUnion_val_eq_sum Finset.univ _ hdisj
  rw [hSval, multiset_sum_bind]
  dsimp only
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.image_val, Multiset.dedup_eq_self.mpr
    ((shiftPaths i.1 S).nodup.map List.cons_injective), prunedTreeAux]
  clear hpart hdisj hbind hSval
  induction (shiftPaths i.1 S).val using Multiset.induction with
  | empty => simp
  | cons q s ih =>
    simp only [Multiset.map_cons, Multiset.cons_bind, ih]
    congr 1
    have hsub : T.subtreeAt? (i.1 :: q) = (T.children.sortedTrees[i]).subtreeAt? q := by
      rw [NTree.subtreeAt?_cons, List.getElem?_eq_getElem i.2, Option.bind_some]; rfl
    rw [hsub]

private lemma pruned_add_remainder_treeAux {ν : ℕ} (T : NTree ν) (S : Finset (List ℕ))
    (hvalid : ∀ p ∈ S, (T.subtreeAt? p).isSome)
    (hanti : ∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) :
    (prunedTreeAux T S).weight + (remainderTreeAux T S).weight = T.weight ∧
      (prunedTreeAux T S).size + (remainderTreeAux T S).size = T.size := by
  by_cases hnil : [] ∈ S
  · have hS : S = {[]} := by
      ext p
      refine ⟨fun hp ↦ Finset.mem_singleton.mpr (hanti [] hnil p hp List.nil_prefix).symm,
        fun hp ↦ (Finset.mem_singleton.mp hp) ▸ hnil⟩
    subst hS
    have hp : prunedTreeAux T {[]} = singleton T := by
      ext1; simp [prunedTreeAux, trees_singleton]
    have hr : remainderTreeAux T {[]} = 1 := by
      rw [remainderTreeAux, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_singleton_self []) h]
    rw [hp, hr, weight_singleton, weight_one, add_zero, size_singleton, size_one, add_zero]
    exact ⟨rfl, rfl⟩
  · have hp_eq := prunedTreeAux_eq_prod T S hvalid hnil
    have hr_eq : remainderTreeAux T S =
        singleton (NTree.attach T.rootLabel
          (∏ i : Fin T.children.sortedTrees.length,
            remainderTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 S))) := by
      rw [remainderTreeAux, ite_eq_right_iff.mpr fun h ↦ absurd h hnil]
    have hih : ∀ i : Fin T.children.sortedTrees.length,
        (prunedTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 S)).weight +
          (remainderTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 S)).weight =
            (T.children.sortedTrees[i]).weight ∧
        (prunedTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 S)).size +
          (remainderTreeAux (T.children.sortedTrees[i]) (shiftPaths i.1 S)).size =
            (T.children.sortedTrees[i]).size := by
      intro i
      have : T.children.sortedTrees[i].size < T.size := NTree.size_sortedChild_lt T i
      refine pruned_add_remainder_treeAux (T.children.sortedTrees[i]) (shiftPaths i.1 S) ?_ ?_
      · intro p hp
        rw [mem_shiftPaths_iff] at hp
        have hv := hvalid (i.1 :: p) hp
        rw [NTree.subtreeAt?_cons, List.getElem?_eq_getElem i.2, Option.bind_some] at hv
        exact hv
      · intro p hp q hq hpq
        rw [mem_shiftPaths_iff] at hp hq
        exact (List.cons.inj (hanti (i.1 :: p) hp (i.1 :: q) hq
          (List.cons_prefix_cons.mpr ⟨rfl, hpq⟩))).2
    rw [hp_eq, hr_eq, weight_singleton, weight_attach, size_singleton, size_attach]
    rw [weight_prod_finset, weight_prod_finset, size_prod_finset, size_prod_finset]
    constructor
    · rw [NTree.weight_eq T, add_left_comm, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (hih i).1
    · rw [NTree.size_eq T, add_left_comm, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (hih i).2
termination_by T.size
decreasing_by exact NTree.size_sortedChild_lt T i

private lemma prunedForest_eq_prod_prunedTreeAux {ν : ℕ} (F : NForest ν) (c : AdmCut F) :
    prunedForest F c =
      ∏ i : Fin F.sortedTrees.length,
        prunedTreeAux (F.sortedTrees[i]) (shiftPaths i.1 (c.support.image Vertex.path)) := by
  let S := c.support.image Vertex.path
  have hpart : S = Finset.univ.biUnion
      fun i : Fin F.sortedTrees.length ↦ (shiftPaths i.1 S).image (i.1 :: ·) := by
    ext p
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      mem_shiftPaths_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      rcases hp' : σ.path with _ | ⟨k, q⟩
      · exact absurd hp' (vertex_path_ne_nil σ)
      · have hk : k < F.sortedTrees.length := ((valid_cons_iff F k q).mp (hp' ▸ σ.valid)).1
        exact ⟨⟨k, hk⟩, q, ⟨σ, hσ, hp'⟩, rfl⟩
    · rintro ⟨i, q, hq, rfl⟩
      exact hq
  have hdisj : ∀ ⦃i j : Fin F.sortedTrees.length⦄,
      i ∈ Finset.univ → j ∈ Finset.univ → i ≠ j →
      Disjoint ((shiftPaths i.1 S).image (i.1 :: ·))
        ((shiftPaths j.1 S).image (j.1 :: ·)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro p hi hj
    rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨_, _, hEq⟩
    exact hij (Fin.ext (List.cons.inj hEq).1.symm)
  have hbind := trees_prod_finset Finset.univ fun i : Fin F.sortedTrees.length ↦
    prunedTreeAux (F.sortedTrees[i]) (shiftPaths i.1 S)
  ext1
  rw [prunedForest_def, hbind]
  have hpruned_S : c.support.val.map vertexSubtree =
      S.val.bind fun p ↦ match F.subtreeAt? p with
        | some U => {U}
        | none => 0 := by
    have hmap : S.val = c.support.val.map Vertex.path := by
      simp only [S, Finset.image_val]
      exact Multiset.dedup_eq_self.mpr (c.support.nodup.map (fun _ _ h ↦ Vertex.ext h))
    rw [hmap, Multiset.bind_map]
    clear hmap
    induction c.support.val using Multiset.induction with
    | empty => simp
    | cons σ s ih =>
      simp only [Multiset.map_cons, Multiset.cons_bind, ih]
      have hget : F.subtreeAt? σ.path = some (vertexSubtree σ) := by
        rw [vertexSubtree_def]; exact (Option.some_get σ.valid).symm
      rw [hget]; simp
  rw [hpruned_S]
  have hSval : S.val = ∑ i : Fin F.sortedTrees.length,
      ((shiftPaths i.1 S).image (i.1 :: ·)).val := by
    conv_lhs => rw [hpart]
    exact finset_biUnion_val_eq_sum Finset.univ _ hdisj
  rw [hSval, multiset_sum_bind]
  dsimp only
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.image_val, Multiset.dedup_eq_self.mpr
    ((shiftPaths i.1 S).nodup.map List.cons_injective), prunedTreeAux]
  clear hpart hdisj hbind hpruned_S hSval
  induction (shiftPaths i.1 S).val using Multiset.induction with
  | empty => simp
  | cons q s ih =>
    simp only [Multiset.map_cons, Multiset.cons_bind, ih]
    congr 1
    have hsub : F.subtreeAt? (i.1 :: q) = (F.sortedTrees[i]).subtreeAt? q := by
      rw [subtreeAt?_cons, List.getElem?_eq_getElem i.2, Option.bind_some]; rfl
    rw [hsub]

/-- Empty admissible cut `∅`. -/
def emptyCut {ν : ℕ} (F : NForest ν) : AdmCut F where
  support := ∅
  antichain _ h := absurd h (Finset.notMem_empty _)

/-- Root admissible cut `m_F = R_F` consisting of all minimal elements of `F`. -/
noncomputable def rootsCut {ν : ℕ} (F : NForest ν) : AdmCut F where
  support := F.roots
  antichain _ _ _ hv huv := le_antisymm huv ((mem_roots_iff_isMin.mp hv) huv)

/-- Singleton admissible cut `{σ}`. -/
def singletonCut {ν : ℕ} (F : NForest ν) (σ : Vertex F) : AdmCut F where
  support := {σ}
  antichain u hu v hv _ := by
    rw [Finset.mem_singleton] at hu hv
    rw [hu, hv]

/-- Admissible cut formed by the minimal elements of a vertex subset `S`. -/
noncomputable def minimalCut {ν : ℕ} (F : NForest ν) (S : Finset (Vertex F)) : AdmCut F where
  support := S.filter fun σ ↦ ∀ μ ∈ S, μ ≤ σ → μ = σ
  antichain u hu v hv huv := by
    rw [Finset.mem_filter] at hu hv
    exact hv.2 u hu.1 huv

theorem minimalCut_subset {ν : ℕ} {F : NForest ν} (S : Finset (Vertex F)) :
    (minimalCut F S).support ⊆ S :=
  Finset.filter_subset _ _

theorem exists_le_mem_minimalCut {ν : ℕ} {F : NForest ν} {S : Finset (Vertex F)} {μ : Vertex F}
    (hμ : μ ∈ S) : ∃ σ ∈ (minimalCut F S).support, σ ≤ μ := by
  induction hlen : μ.path.length using Nat.strong_induction_on generalizing μ with
  | ind k ih =>
    by_cases hmin : ∀ τ ∈ S, τ ≤ μ → τ = μ
    · exact ⟨μ, Finset.mem_filter.mpr ⟨hμ, hmin⟩, le_rfl⟩
    · push Not at hmin
      rcases hmin with ⟨τ, hτ, hτμ, hne⟩
      have hlt : τ.path.length < k := by
        rw [← hlen]
        rcases vertex_le_iff.mp hτμ with ⟨t, ht⟩
        cases t with
        | nil => rw [List.append_nil] at ht; exact absurd (Vertex.ext ht) hne
        | cons _ _ => simp [← ht]
      rcases ih τ.path.length hlt hτ rfl with ⟨σ, hσ, hστ⟩
      exact ⟨σ, hσ, hστ.trans hτμ⟩

@[simp]
theorem prunedForest_emptyCut {ν : ℕ} (F : NForest ν) :
    prunedForest F (emptyCut F) = 1 := by
  ext1; simp [prunedForest_def, emptyCut, trees_one]

@[simp]
theorem remainderForest_emptyCut {ν : ℕ} (F : NForest ν) :
    remainderForest F (emptyCut F) = F := by
  have hS : (emptyCut F).support.image Vertex.path = ∅ := by simp [emptyCut]
  rw [remainderForest_def, hS]
  have hcongr : (∏ i : Fin F.sortedTrees.length,
      remainderTreeAux (F.sortedTrees[i]) (shiftPaths i.1 ∅)) =
      ∏ i : Fin F.sortedTrees.length, singleton (F.sortedTrees[i]) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hshift : shiftPaths i.1 ∅ = ∅ := by ext p; simp [mem_shiftPaths_iff]
    rw [hshift, remainderTreeAux_empty]
  rw [hcongr, prod_singleton_sortedTrees]

@[simp]
theorem prunedForest_rootsCut {ν : ℕ} (F : NForest ν) :
    prunedForest F (rootsCut F) = F := by
  ext1
  have hsup : (rootsCut F).support = F.roots := rfl
  rw [prunedForest_def, hsup, roots_eq_image_rootVertex,
    Finset.image_val_of_injOn (fun a _ b _ h ↦ rootVertex_injective F h), Multiset.map_map]
  have hmap : Multiset.map (vertexSubtree ∘ rootVertex F)
      (Finset.univ : Finset (Fin F.sortedTrees.length)).val =
      Multiset.map (fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i]) Finset.univ.val :=
    Multiset.map_congr rfl fun i _ ↦ by simp
  rw [hmap]
  have hof : (Finset.univ : Finset (Fin F.sortedTrees.length)).val.map
      (fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i]) = Multiset.ofList F.sortedTrees := by
    have hlist : List.map (fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i])
        (List.finRange F.sortedTrees.length) = F.sortedTrees := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp
    change Multiset.map _ (Multiset.ofList (List.finRange F.sortedTrees.length)) = _
    rw [Multiset.map_coe, hlist]
  rw [hof, F.multiset_sortedTrees]

@[simp]
theorem remainderForest_rootsCut {ν : ℕ} (F : NForest ν) :
    remainderForest F (rootsCut F) = 1 := by
  rw [remainderForest_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hmem : [] ∈ shiftPaths i.1 ((rootsCut F).support.image Vertex.path) := by
    rw [mem_shiftPaths_iff, Finset.mem_image]
    refine ⟨rootVertex F i, ?_, by simp⟩
    change rootVertex F i ∈ F.roots
    rw [roots_eq_image_rootVertex]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [remainderTreeAux, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]

@[simp]
theorem prunedForest_singletonCut {ν : ℕ} (F : NForest ν) (σ : Vertex F) :
    prunedForest F (singletonCut F σ) = singleton (vertexSubtree σ) := by
  ext1; simp [prunedForest_def, singletonCut, trees_singleton]

@[simp]
theorem remainderForest_singletonCut_root {ν : ℕ} (T : NTree ν) :
    remainderForest (singleton T) (singletonCut (singleton T) (singletonRoot T)) = 1 := by
  have h : singletonCut (singleton T) (singletonRoot T) = rootsCut (singleton T) := by
    ext1; simp [singletonCut, rootsCut]
  rw [h, remainderForest_rootsCut]

private lemma singleton_tail_eq {ν : ℕ} {T : NTree ν} (σ : Vertex (singleton T)) :
    0 :: σ.path.tail = σ.path := by
  rcases hp : σ.path with _ | ⟨k, q⟩
  · exact absurd hp (vertex_path_ne_nil σ)
  · have hk := ((valid_cons_iff (singleton T) k q).mp (hp ▸ σ.valid)).1
    have hlen : (singleton T).sortedTrees.length = 1 := by simp
    have : k = 0 := by omega
    subst this; rfl

theorem singletonRoot_le {ν : ℕ} {T : NTree ν} (σ : Vertex (singleton T)) :
    singletonRoot T ≤ σ := by
  rw [vertex_le_iff, path_singletonRoot, ← singleton_tail_eq σ]
  exact ⟨σ.path.tail, rfl⟩

@[simp]
theorem prunedForest_one {ν : ℕ} (c : AdmCut (1 : NForest ν)) :
    prunedForest 1 c = 1 := by
  have hc : c = emptyCut 1 := by
    ext σ
    simp only [emptyCut, Finset.notMem_empty, iff_false]
    intro _
    rcases hp : σ.path with _ | ⟨k, q⟩
    · exact absurd hp (vertex_path_ne_nil σ)
    · have hk := ((valid_cons_iff (1 : NForest ν) k q).mp (hp ▸ σ.valid)).1
      simp at hk
  rw [hc, prunedForest_emptyCut]

@[simp]
theorem remainderForest_one {ν : ℕ} (c : AdmCut (1 : NForest ν)) :
    remainderForest 1 c = 1 := by
  have hc : c = emptyCut 1 := by
    ext σ
    simp only [emptyCut, Finset.notMem_empty, iff_false]
    intro _
    rcases hp : σ.path with _ | ⟨k, q⟩
    · exact absurd hp (vertex_path_ne_nil σ)
    · have hk := ((valid_cons_iff (1 : NForest ν) k q).mp (hp ▸ σ.valid)).1
      simp at hk
  rw [hc, remainderForest_emptyCut]

theorem admCut_singleton_eq_rootsCut {ν : ℕ} {T : NTree ν} {c : AdmCut (singleton T)}
    (h : singletonRoot T ∈ c.support) : c = rootsCut (singleton T) := by
  ext σ
  simp only [rootsCut, roots_singleton, Finset.mem_singleton]
  exact ⟨fun hσ ↦ (c.antichain (singletonRoot T) h σ hσ (singletonRoot_le σ)).symm,
    fun hσ ↦ hσ ▸ h⟩

theorem prunedForest_singleton_of_root_mem {ν : ℕ} {T : NTree ν} {c : AdmCut (singleton T)}
    (h : singletonRoot T ∈ c.support) : prunedForest (singleton T) c = singleton T := by
  rw [admCut_singleton_eq_rootsCut h, prunedForest_rootsCut]

theorem remainderForest_singleton_of_root_mem {ν : ℕ} {T : NTree ν} {c : AdmCut (singleton T)}
    (h : singletonRoot T ∈ c.support) : remainderForest (singleton T) c = 1 := by
  rw [admCut_singleton_eq_rootsCut h, remainderForest_rootsCut]

private def restrictAttachPath {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (σ : Vertex (singleton (NTree.attach n G)))
    (hne : σ ≠ singletonRoot (NTree.attach n G)) : Vertex G :=
  ⟨σ.path.tail, by
    have h0 := singleton_tail_eq σ
    have hv := σ.valid
    rw [← h0, subtreeAt?_singleton_zero] at hv
    cases htail : σ.path.tail with
    | nil =>
      rw [htail] at h0
      exact absurd (Vertex.ext (h0.symm.trans (path_singletonRoot _).symm)) hne
    | cons j rest =>
      rw [htail, subtreeAt?_attach_cons] at hv
      exact hv⟩

/-- Restrict a non-root admissible cut of `singleton (attach n G)` to `G`. -/
noncomputable def restrictAttachCut {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    (c : AdmCut (singleton (NTree.attach n G)))
    (hroot : singletonRoot (NTree.attach n G) ∉ c.support) : AdmCut G where
  support := c.support.attach.image fun ⟨σ, hσ⟩ ↦
    restrictAttachPath n G σ fun h ↦ hroot (h ▸ hσ)
  antichain u hu v hv huv := by
    rcases Finset.mem_image.mp hu with ⟨⟨σ₁, hσ₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨⟨σ₂, hσ₂⟩, _, rfl⟩
    have hle : σ₁ ≤ σ₂ := by
      rw [vertex_le_iff, ← singleton_tail_eq σ₁, ← singleton_tail_eq σ₂, List.cons_prefix_cons]
      exact ⟨rfl, huv⟩
    have heq := c.antichain σ₁ hσ₁ σ₂ hσ₂ hle
    ext; simp [restrictAttachPath, heq]

theorem card_restrictAttachCut {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    (c : AdmCut (singleton (NTree.attach n G)))
    (hroot : singletonRoot (NTree.attach n G) ∉ c.support) :
    (restrictAttachCut c hroot).support.card = c.support.card := by
  rw [restrictAttachCut, Finset.card_image_of_injective]
  · simp
  · rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ hEq
    have htail : σ₁.path.tail = σ₂.path.tail := congrArg Vertex.path hEq
    exact Subtype.ext (Vertex.ext (by rw [← singleton_tail_eq σ₁, ← singleton_tail_eq σ₂, htail]))

theorem prunedForest_singleton_attach {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    (c : AdmCut (singleton (NTree.attach n G)))
    (hroot : singletonRoot (NTree.attach n G) ∉ c.support) :
    prunedForest (singleton (NTree.attach n G)) c =
      prunedForest G (restrictAttachCut c hroot) := by
  ext1
  rw [prunedForest_def, prunedForest_def, restrictAttachCut, Finset.image_val,
    Multiset.dedup_eq_self.mpr]
  · rw [Multiset.map_map, Finset.attach_val]
    have hmap : Multiset.map
        (vertexSubtree ∘ fun x : { x // x ∈ c.support } ↦
          restrictAttachPath n G x.1 (fun h ↦ hroot (h ▸ x.2)))
        c.support.val.attach =
        Multiset.map (vertexSubtree ∘ Subtype.val) c.support.val.attach := by
      refine Multiset.map_congr rfl fun ⟨σ, hσ⟩ _ ↦ ?_
      have h0 := singleton_tail_eq σ
      have hEq : (singleton (NTree.attach n G)).subtreeAt? σ.path = G.subtreeAt? σ.path.tail := by
        cases htail : σ.path.tail with
        | nil =>
          rw [htail] at h0
          have hroot_eq : σ = singletonRoot (NTree.attach n G) :=
            Vertex.ext (h0.symm.trans (path_singletonRoot _).symm)
          exact absurd (hroot_eq ▸ hσ) hroot
        | cons j rest =>
          rw [← h0, htail, subtreeAt?_singleton_zero, subtreeAt?_attach_cons]
      simp only [Function.comp_def, vertexSubtree_def]
      exact (option_get_congr' hEq _ _).symm
    rw [hmap, ← Multiset.map_map, Multiset.attach_map_val]
  · refine c.support.attach.nodup.map ?_
    rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ hEq
    have htail : σ₁.path.tail = σ₂.path.tail := congrArg Vertex.path hEq
    exact Subtype.ext (Vertex.ext (by rw [← singleton_tail_eq σ₁, ← singleton_tail_eq σ₂, htail]))

theorem remainderForest_singleton_attach {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    (c : AdmCut (singleton (NTree.attach n G)))
    (hroot : singletonRoot (NTree.attach n G) ∉ c.support) :
    remainderForest (singleton (NTree.attach n G)) c =
      singleton (NTree.attach n (remainderForest G (restrictAttachCut c hroot))) := by
  rw [remainderForest_def, remainderForest_def]
  have h1 : (singleton (NTree.attach n G)).sortedTrees.length = 1 := by simp
  rw [Fintype.prod_equiv (finCongr h1)
    (fun i ↦ remainderTreeAux ((singleton (NTree.attach n G)).sortedTrees[i])
      (shiftPaths i.1 (c.support.image Vertex.path)))
    (fun j ↦ remainderTreeAux ((singleton (NTree.attach n G)).sortedTrees[(finCongr h1).symm j])
      (shiftPaths ((finCongr h1).symm j).1 (c.support.image Vertex.path)))
    (fun i ↦ by simp), Fin.prod_univ_one]
  simp only [finCongr_symm]
  have hnot : [] ∉ shiftPaths 0 (c.support.image Vertex.path) := by
    rw [mem_shiftPaths_iff, Finset.mem_image]
    rintro ⟨σ, hσ, hp⟩
    exact hroot ((Vertex.ext (hp.trans (path_singletonRoot _).symm)) ▸ hσ)
  have hcast : (singleton (NTree.attach n G)).sortedTrees[0] = NTree.attach n G := by simp
  change remainderTreeAux ((singleton (NTree.attach n G)).sortedTrees[0])
      (shiftPaths 0 (c.support.image Vertex.path)) = _
  rw [hcast, remainderTreeAux, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, NTree.rootLabel_attach]
  congr 2
  have hchild : (NTree.attach n G).children = G := NTree.children_attach n G
  have heq : (∏ i : Fin (NTree.attach n G).children.sortedTrees.length,
      remainderTreeAux ((NTree.attach n G).children.sortedTrees[i])
        (shiftPaths i.1 (shiftPaths 0 (c.support.image Vertex.path)))) =
      ∏ i : Fin G.sortedTrees.length,
        remainderTreeAux (G.sortedTrees[i])
          (shiftPaths i.1 ((restrictAttachCut c hroot).support.image Vertex.path)) := by
    have hlhs : (∏ i : Fin (NTree.attach n G).children.sortedTrees.length,
        remainderTreeAux ((NTree.attach n G).children.sortedTrees[i])
          (shiftPaths i.1 (shiftPaths 0 (c.support.image Vertex.path)))) =
        ∏ i : Fin G.sortedTrees.length,
          remainderTreeAux (G.sortedTrees[i])
            (shiftPaths i.1 (shiftPaths 0 (c.support.image Vertex.path))) :=
      congrArg (fun F : NForest ν ↦ ∏ i : Fin F.sortedTrees.length,
        remainderTreeAux (F.sortedTrees[i])
          (shiftPaths i.1 (shiftPaths 0 (c.support.image Vertex.path)))) hchild
    rw [hlhs]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    ext p
    rw [mem_shiftPaths_iff, mem_shiftPaths_iff, mem_shiftPaths_iff,
      Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ, hp⟩
      refine ⟨restrictAttachPath n G σ (fun h ↦ hroot (h ▸ hσ)), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩
      · simp [restrictAttachPath, hp]
    · rintro ⟨τ, hτ, hp⟩
      rw [restrictAttachCut, Finset.mem_image] at hτ
      rcases hτ with ⟨⟨σ, hσ⟩, _, rfl⟩
      refine ⟨σ, hσ, ?_⟩
      have hp' : σ.path.tail = i.1 :: p := hp
      rw [← singleton_tail_eq σ, hp']
  exact heq

theorem prunedForest_weight_eq_sum {ν : ℕ} (F : NForest ν) (c : AdmCut F) :
    (prunedForest F c).weight = ∑ σ ∈ c.support, subtreeWeight σ := by
  have hmem : ∀ s : Multiset (Vertex F),
      (⟨s.map vertexSubtree⟩ : NForest ν).weight =
        (s.map fun σ ↦ (vertexSubtree σ).weight).sum := by
    intro s
    induction s using Multiset.induction with
    | empty =>
      have h1 : (⟨0⟩ : NForest ν) = 1 := rfl
      simp [h1]
    | cons σ s ih =>
      have h : (⟨(σ ::ₘ s).map vertexSubtree⟩ : NForest ν) =
          singleton (vertexSubtree σ) * ⟨s.map vertexSubtree⟩ := by
        ext1; simp [trees_mul, trees_singleton]
      rw [h, weight_mul, weight_singleton, ih]; simp
  rw [prunedForest_def, hmem]
  simp only [subtreeWeight_def]
  rfl

theorem weight_add_remainderForest {ν : ℕ} (F : NForest ν) (c : AdmCut F) :
    (prunedForest F c).weight + (remainderForest F c).weight = F.weight := by
  rw [prunedForest_eq_prod_prunedTreeAux, remainderForest_def]
  rw [weight_prod_finset, weight_prod_finset, weight_eq_sum_sortedTrees F, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (pruned_add_remainder_treeAux (F.sortedTrees[i])
    (shiftPaths i.1 (c.support.image Vertex.path)) ?_ ?_).1
  · intro p hp
    rw [mem_shiftPaths_iff, Finset.mem_image] at hp
    rcases hp with ⟨σ, _, hσ⟩
    have hv := σ.valid
    rw [hσ, subtreeAt?_cons, List.getElem?_eq_getElem i.2, Option.bind_some] at hv
    exact hv
  · intro p hp q hq hpq
    rw [mem_shiftPaths_iff, Finset.mem_image] at hp hq
    rcases hp with ⟨σ₁, hσ₁, h₁⟩
    rcases hq with ⟨σ₂, hσ₂, h₂⟩
    have hle : σ₁ ≤ σ₂ := by
      rw [vertex_le_iff, h₁, h₂, List.cons_prefix_cons]
      exact ⟨rfl, hpq⟩
    have heq := c.antichain σ₁ hσ₁ σ₂ hσ₂ hle
    have hpq' : i.1 :: p = i.1 :: q := by rw [← h₁, ← h₂, heq]
    exact (List.cons.inj hpq').2

theorem size_add_remainderForest {ν : ℕ} (F : NForest ν) (c : AdmCut F) :
    (prunedForest F c).size + (remainderForest F c).size = F.size := by
  rw [prunedForest_eq_prod_prunedTreeAux, remainderForest_def]
  rw [size_prod_finset, size_prod_finset, size_eq_sum_sortedTrees F, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (pruned_add_remainder_treeAux (F.sortedTrees[i])
    (shiftPaths i.1 (c.support.image Vertex.path)) ?_ ?_).2
  · intro p hp
    rw [mem_shiftPaths_iff, Finset.mem_image] at hp
    rcases hp with ⟨σ, _, hσ⟩
    have hv := σ.valid
    rw [hσ, subtreeAt?_cons, List.getElem?_eq_getElem i.2, Option.bind_some] at hv
    exact hv
  · intro p hp q hq hpq
    rw [mem_shiftPaths_iff, Finset.mem_image] at hp hq
    rcases hp with ⟨σ₁, hσ₁, h₁⟩
    rcases hq with ⟨σ₂, hσ₂, h₂⟩
    have hle : σ₁ ≤ σ₂ := by
      rw [vertex_le_iff, h₁, h₂, List.cons_prefix_cons]
      exact ⟨rfl, hpq⟩
    have heq := c.antichain σ₁ hσ₁ σ₂ hσ₂ hle
    have hpq' : i.1 :: p = i.1 :: q := by rw [← h₁, ← h₂, heq]
    exact (List.cons.inj hpq').2

theorem absWeight_add_remainderForest {ν : ℕ} (F : NForest ν) (c : AdmCut F) :
    (prunedForest F c).absWeight + (remainderForest F c).absWeight = F.absWeight := by
  apply Int.ofNat.inj
  change (((prunedForest F c).absWeight + (remainderForest F c).absWeight : ℕ) : ℤ) =
    (F.absWeight : ℤ)
  rw [Nat.cast_add, natCast_absWeight, natCast_absWeight, natCast_absWeight, ← vecSum_add,
    weight_add_remainderForest]

/-- Set of admissible cuts `c` of `F` decomposing `F` into `P^c(F) = F₁` and `R^c(F) = F₂`. -/
noncomputable def cutPairs {ν : ℕ} (F₁ F₂ F : NForest ν) : Finset (AdmCut F) :=
  Finset.univ.filter fun c ↦ prunedForest F c = F₁ ∧ remainderForest F c = F₂

/-- Cut multiplicity `k(F₁, F₂, F)` in the coarmould product rule (`eqdefprodrule`). -/
noncomputable def cutMult {ν : ℕ} (F₁ F₂ F : NForest ν) : ℕ :=
  (cutPairs F₁ F₂ F).card

theorem mem_cutPairs_iff {ν : ℕ} {F₁ F₂ F : NForest ν} {c : AdmCut F} :
    c ∈ cutPairs F₁ F₂ F ↔ prunedForest F c = F₁ ∧ remainderForest F c = F₂ := by
  simp [cutPairs]

theorem pos_cutMult_self {ν : ℕ} (F : NForest ν) (c : AdmCut F) :
    1 ≤ cutMult (prunedForest F c) (remainderForest F c) F :=
  Finset.card_pos.mpr ⟨c, mem_cutPairs_iff.mpr ⟨rfl, rfl⟩⟩

theorem eq_zero_cutMult_of_absWeight_ne {ν : ℕ} {F₁ F₂ F : NForest ν}
    (h : F.absWeight ≠ F₁.absWeight + F₂.absWeight) : cutMult F₁ F₂ F = 0 := by
  rw [cutMult, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rcases mem_cutPairs_iff.mp hc with ⟨h₁, h₂⟩
  have hadd := absWeight_add_remainderForest F c
  rw [h₁, h₂] at hadd
  exact h hadd.symm

theorem eq_zero_cutMult_of_size_ne {ν : ℕ} {F₁ F₂ F : NForest ν}
    (h : F.size ≠ F₁.size + F₂.size) : cutMult F₁ F₂ F = 0 := by
  rw [cutMult, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rcases mem_cutPairs_iff.mp hc with ⟨h₁, h₂⟩
  have hadd := size_add_remainderForest F c
  rw [h₁, h₂] at hadd
  exact h hadd.symm

theorem finite_nIndex_absWeight_le {ν : ℕ} (W : ℕ) :
    Set.Finite { n : NIndex ν | n.absWeight ≤ W } := by
  let S : Set (Fin ν → ℤ) :=
    Set.range fun p : (Fin ν → Fin (W + 2)) × Fin ν ↦
      (fun j ↦ (p.1 j : ℤ)) - basisVec ν p.2
  have hS : S.Finite := Set.finite_range _
  have hsub : (NIndex.toFun '' { n : NIndex ν | n.absWeight ≤ W }) ⊆ S := by
    rintro _ ⟨n, hn, rfl⟩
    rcases n.prop with ⟨m, i, _, hmEq⟩
    have hdeg : (m.degree : ℤ) = (n.absWeight : ℤ) + 1 := by
      have hvec : vecSum (n : Fin ν → ℤ) = (m.degree : ℤ) - 1 := by
        rw [hmEq, vecSum_sub, vecSum_natToIntVec, vecSum_basisVec]
      rw [← n.natCast_absWeight] at hvec
      omega
    have hmle : ∀ j : Fin ν, m j < W + 2 := by
      intro j
      have hj : m j ≤ m.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hleW : n.absWeight ≤ W := hn
      omega
    refine ⟨(fun j ↦ ⟨m j, hmle j⟩, i), ?_⟩
    ext j
    simp [hmEq, natToIntVec_apply]
  exact (hS.subset hsub).of_finite_image (fun _ _ _ _ h ↦ NIndex.ext h)

theorem finite_nForest_absWeight_le {ν : ℕ} (W : ℕ) :
    Set.Finite { F : NForest ν | F.absWeight ≤ W } := by
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    by_cases hW : W = 0
    · subst hW
      have hsub : { F : NForest ν | F.absWeight ≤ 0 } ⊆ {1} := by
        intro F hF
        exact Set.mem_singleton_iff.mpr (absWeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hF))
      exact (Set.finite_singleton 1).subset hsub
    · have hWpos : 1 ≤ W := Nat.pos_of_ne_zero hW
      have htrees : Set.Finite { T : NTree ν | (singleton T).absWeight ≤ W } := by
        have hdom : (({ n : NIndex ν | n.absWeight ≤ W } ×ˢ
            { G : NForest ν | G.absWeight ≤ W - 1 })).Finite :=
          (finite_nIndex_absWeight_le W).prod (ih (W - 1) (Nat.sub_lt hWpos Nat.one_pos))
        refine (hdom.image fun p ↦ NTree.attach p.1 p.2).subset ?_
        intro T hT
        have hT' : (singleton (NTree.attach T.rootLabel T.children)).absWeight ≤ W := by
          simpa [NTree.attach_rootLabel_children] using hT
        rw [absWeight_attach] at hT'
        have hn : 1 ≤ T.rootLabel.absWeight := T.rootLabel.one_le_absWeight
        refine ⟨(T.rootLabel, T.children),
          ⟨show T.rootLabel.absWeight ≤ W by omega,
            show T.children.absWeight ≤ W - 1 by omega⟩,
          NTree.attach_rootLabel_children T⟩
      have hdeg_set : Set.Finite (⋃ d ≤ W,
          (fun f : Fin d → NTree ν ↦ (⟨Multiset.ofList (List.ofFn f)⟩ : NForest ν)) ''
            { f : Fin d → NTree ν |
              ∀ i, f i ∈ { T : NTree ν | (singleton T).absWeight ≤ W } }) :=
        (Set.finite_le_nat W).biUnion fun d _ ↦ ((Set.Finite.pi' fun _ ↦ htrees).image _)
      refine hdeg_set.subset ?_
      intro F hF
      have hdeg : F.sortedTrees.length ≤ W := by
        rw [sortedTrees_length]
        exact le_trans F.deg_le_size (le_trans F.size_le_absWeight hF)
      refine Set.mem_iUnion₂.mpr
        ⟨F.sortedTrees.length, hdeg, ⟨fun i ↦ F.sortedTrees[i], fun i ↦ ?_, ?_⟩⟩
      · exact le_trans (absWeight_mem_le (F.mem_sortedTrees_iff.mp (List.getElem_mem i.2))) hF
      · ext1
        dsimp only
        have hlist : List.ofFn (fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i]) =
            F.sortedTrees := List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp
        rw [hlist, F.multiset_sortedTrees]

theorem finite_cut_source_forests {ν : ℕ} (F₁ F₂ : NForest ν) :
    Set.Finite
      { F : NForest ν | ∃ c : AdmCut F, prunedForest F c = F₁ ∧ remainderForest F c = F₂ } := by
  refine (finite_nForest_absWeight_le (F₁.absWeight + F₂.absWeight)).subset ?_
  rintro F ⟨c, rfl, rfl⟩
  change F.absWeight ≤ (prunedForest F c).absWeight + (remainderForest F c).absWeight
  rw [absWeight_add_remainderForest F c]

end

end NForest

end Papers.arxiv_2507_13216
