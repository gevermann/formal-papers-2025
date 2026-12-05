module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Raphael Steiner, "Proof of
   the KAMAK tree conjecture", arXiv:2505.21367, https://arxiv.org/abs/2505.21367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2505_21367.HighInDegreeCleanup

import Mathlib.Tactic

/-!
# Embedding Grounded and Max-Grounded Trees into Broom Digraphs (Section 3)

This module formalizes Section 3 (`\label{sec:proof}`, `main.tex` L254–L298) of `arXiv:2505.21367`:

1. **Source and max-height vertex sets**: `sourceSet` ($Z(T)$) and `maxHeightSet`
   ($\{x \in V(T) \mid h(x) = \max_{y \in V(T)} h(y)\}$).
2. **Observation 3.1** (`\label{obs:obvious}`, `main.tex` L257–L262):
   `isDeltaPlusEnforcible_of_isGroundedTree_of_forall_maxGrounded` reduces proving
   $\delta^+$-enforcibility of all finite grounded trees to proving it for all finite max-grounded
   trees.
3. **Broom root-to-vertex paths and proper copies** (`main.tex` L263–L267):
   `broomPathVerts` ($V(P_D(u))$) and `IsProperCopy`.
4. **Lemma 3.2** (`\label{lem:keyfortheorem}`, `main.tex` L269–L293):
   `exists_isProperCopy_of_isMaxGroundedTree` embeds every finite max-grounded tree `T` on at most
   `k` vertices properly into any finite `(k, d)`-broom digraph `(D, R)` with
   `10 ^ (13 * k ^ 3 * (8 * k) ^ Fintype.card U) ≤ d`.

## Main declarations

- `Papers.arxiv_2505_21367.sourceSet`
- `Papers.arxiv_2505_21367.maxHeightSet`
- `Papers.arxiv_2505_21367.isDeltaPlusEnforcible_of_isGroundedTree_of_forall_maxGrounded`
- `Papers.arxiv_2505_21367.broomPathVerts`
- `Papers.arxiv_2505_21367.IsProperCopy`
- `Papers.arxiv_2505_21367.exists_isProperCopy_of_isMaxGroundedTree`

## Source correspondence

- `main.tex` (`arXiv:2505.21367`):
  - Section `\label{sec:proof}`: $Z(T)$ notation (L255), Observation `\label{obs:obvious}`
    (L257–L262), proper copy definition (L263–L267), Lemma `\label{lem:keyfortheorem}`
    (L269–L293).

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2505_21367

section SourcesMaxHeightAndObs

/-- The set `Z(D)` of source vertices (`inDegree = 0`) of a digraph `D` (`main.tex` L255). -/
def sourceSet {U : Type*} (D : Digraph U) : Set U :=
  {x : U | D.IsSource x}

/-- Definitional unfolding of `sourceSet`. -/
lemma sourceSet_def {U : Type*} (D : Digraph U) :
    sourceSet D = {x : U | D.IsSource x} := by rfl

/-- Membership characterization of `sourceSet`. -/
@[simp, grind =]
theorem mem_sourceSet_iff {U : Type*} {D : Digraph U} {x : U} :
    x ∈ sourceSet D ↔ D.IsSource x := by rfl

/-- The set of vertices attaining the maximum value of some (equivalently, every) height function on
`T` (`main.tex` L263–L265). -/
def maxHeightSet {U : Type*} (T : Digraph U) : Set U :=
  {x : U | ∃ h : U → ℤ, IsHeightFunction T h ∧ ∀ y : U, h y ≤ h x}

/-- Definitional unfolding of `maxHeightSet`. -/
lemma maxHeightSet_def {U : Type*} (T : Digraph U) :
    maxHeightSet T = {x : U | ∃ h : U → ℤ, IsHeightFunction T h ∧ ∀ y : U, h y ≤ h x} := by rfl

/-- Membership characterization of `maxHeightSet`. -/
@[simp, grind =]
theorem mem_maxHeightSet_iff {U : Type*} {T : Digraph U} {x : U} :
    x ∈ maxHeightSet T ↔ ∃ h : U → ℤ, IsHeightFunction T h ∧ ∀ y : U, h y ≤ h x := by rfl

/-- On an oriented tree `T`, membership in `maxHeightSet T` is independent of the choice of height
function `h`. -/
theorem mem_maxHeightSet_iff_of_isHeightFunction {U : Type*} {T : Digraph U}
    (hT : T.IsOrientedTree) {h : U → ℤ} (hh : IsHeightFunction T h) {x : U} :
    x ∈ maxHeightSet T ↔ ∀ y : U, h y ≤ h x := by
  constructor
  · rintro ⟨h₀, hh₀, hmax₀⟩ y
    have hdiff := isHeightFunction_eq_add_const_of_isOrientedTree hT hh₀ hh x y
    linarith [hmax₀ y]
  · exact fun hmax ↦ ⟨h, hh, hmax⟩

/-- Isomorphism between `(T.induce S).toSimpleGraphInclusive` and
`T.toSimpleGraphInclusive.induce S`. -/
private def toSimpleGraphInclusiveInduceIso {U : Type*} (T : Digraph U) (S : Set U) :
    (T.induce S).toSimpleGraphInclusive ≃g T.toSimpleGraphInclusive.induce S where
  toEquiv := Equiv.refl S
  map_rel_iff' := by
    intro a b
    simp only [Equiv.refl_apply, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq, Subtype.ext_iff,
      Digraph.induce_adj]

/-- Deleting a degree-`1` leaf `v` of `T.toSimpleGraphInclusive` preserves `IsOrientedTree`. -/
private theorem isOrientedTree_induce_compl_singleton {U : Type*} {T : Digraph U}
    (hT : T.IsOrientedTree) {v : U} [Fintype (T.toSimpleGraphInclusive.neighborSet v)]
    (hdeg : T.toSimpleGraphInclusive.degree v = 1) :
    (T.induce ({v}ᶜ : Set U)).IsOrientedTree := by
  let S : Set U := {v}ᶜ
  have hConn_ind : (T.toSimpleGraphInclusive.induce S).Connected :=
    hT.2.1.induce_compl_singleton_of_degree_eq_one hdeg
  have hAcyc_ind : (T.toSimpleGraphInclusive.induce S).IsAcyclic :=
    hT.2.2.comap ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective
  let ψ := toSimpleGraphInclusiveInduceIso T S
  exact ⟨hT.1.induce S, ψ.connected_iff.mpr hConn_ind, ψ.isAcyclic_iff.mpr hAcyc_ind⟩

/-- **Observation 3.1** (`\label{obs:obvious}`, `main.tex` L257–L262): If every finite max-grounded
tree is $\delta^+$-enforcible, then every finite grounded tree is $\delta^+$-enforcible. -/
theorem isDeltaPlusEnforcible_of_isGroundedTree_of_forall_maxGrounded
    (hmax : ∀ (n : ℕ) (S : Digraph (Fin n)), IsMaxGroundedTree S → IsDeltaPlusEnforcible S) :
    ∀ {U : Type*} [Finite U] {T : Digraph U},
      IsGroundedTree T → IsDeltaPlusEnforcible T := by
  intro U _
  generalize hcard : Nat.card U = n
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    intro T hT
    classical
    let _ : Fintype U := Fintype.ofFinite U
    by_cases hMax : IsMaxGroundedTree T
    · let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
      let T_fin : Digraph (Fin (Fintype.card U)) := T.mapEquiv e
      have φ : T.Iso T_fin := T.isoMapEquiv e
      exact (isDeltaPlusEnforcible_iff_of_iso φ).mpr
        (hmax _ T_fin ((isMaxGroundedTree_iff_of_iso φ).mp hMax))
    · obtain ⟨hTr, h, hh, hconst⟩ := hT
      have hne_U : Nonempty U := hTr.2.1.nonempty
      obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
      have hex_gt : ∃ x₀ ∈ highInDegSet T, h x₀ < h v := by
        by_contra hall
        push Not at hall
        apply hMax
        refine ⟨hTr, h, hh, fun x y hx ↦ ?_⟩
        have hxv : h x = h v := le_antisymm (hv_max x (Finset.mem_univ x)) (hall x hx)
        linarith [hv_max y (Finset.mem_univ y)]
      obtain ⟨x₀, hx₀_high, hx₀_lt⟩ := hex_gt
      have hv_not_high : v ∉ highInDegSet T := fun hv_high ↦ by
        have heq := hconst hv_high hx₀_high
        omega
      have hv_sink : T.IsSink v := by
        intro w hvw
        have hstep := hh hvw
        have hw_le := hv_max w (Finset.mem_univ w)
        omega
      -- `v` has a unique neighbor `p` in `T.toSimpleGraphInclusive` (`T.Adj p v`, `degree v = 1`)!
      have hx₀_ne_v : x₀ ≠ v := fun heq ↦ by subst heq; omega
      obtain ⟨q_vx, hq_vx⟩ := hTr.2.1.exists_isPath v x₀
      have hdeg_v : T.toSimpleGraphInclusive.degree v = 1 := by
        cases q_vx with
        | nil => exact (hx₀_ne_v rfl).elim
        | @cons _ p _ hvp _ =>
          have hpv_dir : T.Adj p v := by
            rcases hvp.2 with hdir | hrev
            · exact (hv_sink p hdir).elim
            · exact hrev
          rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
          refine ⟨p, hvp, fun w hw ↦ ?_⟩
          have hwv_dir : T.Adj w v := by
            rcases hw.2 with hdir | hrev
            · exact (hv_sink w hdir).elim
            · exact hrev
          by_contra hne_wp
          exact hv_not_high (mem_highInDegSet_iff.mpr ⟨w, p, hne_wp, hwv_dir, hpv_dir⟩)
      obtain ⟨p, hvp_sg, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg_v
      have hp_ne_v : p ≠ v := hvp_sg.symm.ne
      have hpv_dir : T.Adj p v := hvp_sg.2.resolve_left (hv_sink p)
      let S : Set U := {v}ᶜ
      let T' : Digraph S := T.induce S
      have hT'_tree : T'.IsOrientedTree := isOrientedTree_induce_compl_singleton hTr hdeg_v
      have hT'_grounded : IsGroundedTree T' := by
        refine ⟨hT'_tree, fun u ↦ h u.1, fun a b hab ↦ hh (Digraph.induce_adj.mp hab),
          fun a b ha hb ↦ hconst ?_ ?_⟩
        · obtain ⟨u₁, u₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp ha
          exact mem_highInDegSet_iff.mpr ⟨u₁.1, u₂.1, Subtype.coe_ne_coe.mpr hne,
            Digraph.induce_adj.mp h₁, Digraph.induce_adj.mp h₂⟩
        · obtain ⟨u₁, u₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp hb
          exact mem_highInDegSet_iff.mpr ⟨u₁.1, u₂.1, Subtype.coe_ne_coe.mpr hne,
            Digraph.induce_adj.mp h₁, Digraph.induce_adj.mp h₂⟩
      have hcard_fin : Fintype.card U = n := by rwa [← Nat.card_eq_fintype_card]
      have hS_fin : Fintype.card S = n - 1 := by
        have h1 := Fintype.card_subtype_compl (fun u : U ↦ u = v)
        have h2 : Fintype.card {u : U // u = v} = 1 := Fintype.card_unique
        have h3 : Fintype.card S = Fintype.card {u : U // ¬ u = v} :=
          Fintype.card_congr (Equiv.refl _)
        omega
      have hS_card : Nat.card S = n - 1 := Nat.card_eq_fintype_card.trans hS_fin
      have hn_pos : 1 ≤ n := by rw [← hcard_fin]; exact Fintype.card_pos_iff.mpr hne_U
      obtain ⟨d₀, hd₀_pos, hd₀⟩ := ih (n - 1) (by omega) hS_card hT'_grounded
      refine ⟨max d₀ (Fintype.card U), lt_of_lt_of_le hd₀_pos (le_max_left _ _),
        fun m D hloop hmin ↦ ?_⟩
      obtain ⟨f'⟩ := hd₀ m D hloop ((le_max_left d₀ (Fintype.card U)).trans hmin)
      let p' : S := ⟨p, hp_ne_v⟩
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        have hbot : D = ⊥ := by ext x; exact x.elim0
        rw [hbot, Digraph.minOutDegree_bot] at hmin
        have hd_pos : 0 < max d₀ (Fintype.card U) := lt_of_lt_of_le hd₀_pos (le_max_left _ _)
        omega
      let _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      have hout_ge : Fintype.card U ≤ (D.outNeighborSet (f' p')).toFinset.card := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Digraph.outDegree_def]
        exact ((le_max_right d₀ (Fintype.card U)).trans hmin).trans (D.minOutDegree_le (f' p'))
      have himg_lt : (Finset.univ.image f').card < Fintype.card U := by
        have hle := Finset.card_image_le (f := f') (s := Finset.univ)
        rw [Finset.card_univ, hS_fin] at hle
        omega
      have hsdiff_pos : 0 < ((D.outNeighborSet (f' p')).toFinset \ Finset.univ.image f').card := by
        have hs := Finset.le_card_sdiff (Finset.univ.image f') (D.outNeighborSet (f' p')).toFinset
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff_pos
      obtain ⟨hw_out, hw_not_img⟩ := Finset.mem_sdiff.mp hw
      have hw_adj : D.Adj (f' p') w := Set.mem_toFinset.mp hw_out
      let f_fun : U → Fin m := fun u ↦ if hu : u = v then w else f' ⟨u, hu⟩
      have hf_inj : Function.Injective f_fun := by
        intro a b hab
        by_cases ha : a = v <;> by_cases hb : b = v
        · exact ha.trans hb.symm
        · subst ha
          simp only [f_fun, ↓reduceDIte, hb] at hab
          exact (hw_not_img (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, hab.symm⟩)).elim
        · subst hb
          simp only [f_fun, ↓reduceDIte, ha] at hab
          exact (hw_not_img (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, hab⟩)).elim
        · simp only [f_fun, ha, hb, ↓reduceDIte] at hab
          exact congrArg Subtype.val (f'.injective hab)
      refine ⟨⟨⟨f_fun, ?_⟩, hf_inj⟩⟩
      intro a b hab
      have ha : a ≠ v := fun heq ↦ hv_sink b (heq ▸ hab)
      by_cases hb : b = v
      · subst hb
        have hap : a = p := hp_uniq a ⟨ha.symm, .inr hab⟩
        subst hap
        simpa [f_fun, hp_ne_v] using hw_adj
      · simp only [f_fun, ha, hb, ↓reduceDIte]
        exact f'.map_adj (Digraph.induce_adj.mpr hab)

/-- Type-quantified form of **Observation 3.1** (`\label{obs:obvious}`, `main.tex` L257–L262). -/
theorem isDeltaPlusEnforcible_of_isGroundedTree_of_forall_type_maxGrounded
    (hmax : ∀ (W : Type) [Fintype W] (S : Digraph W),
      IsMaxGroundedTree S → IsDeltaPlusEnforcible S)
    {U : Type*} [Finite U] {T : Digraph U} (hT : IsGroundedTree T) :
    IsDeltaPlusEnforcible T :=
  isDeltaPlusEnforcible_of_isGroundedTree_of_forall_maxGrounded
    (fun n S hS ↦ hmax (Fin n) S hS) hT

end SourcesMaxHeightAndObs

section BroomPathsAndProperCopies

/-- The vertex set $V(P_D(u))$ of the unique shortest directed path in `(D, R)` from `R` to `u`
(`main.tex` L263): `{u}` if `u ∈ R`, and the set of vertices reaching `u` via arcs whose heads avoid
`R` otherwise. -/
def broomPathVerts {V : Type*} (D : Digraph V) (R : Set V) (u : V) : Set V :=
  {w : V | ReflTransGen (fun x y ↦ D.Adj x y ∧ y ∉ R) w u}

/-- Definitional unfolding of `broomPathVerts`. -/
lemma broomPathVerts_def {V : Type*} (D : Digraph V) (R : Set V) (u : V) :
    broomPathVerts D R u = {w : V | ReflTransGen (fun x y ↦ D.Adj x y ∧ y ∉ R) w u} := by rfl

/-- Membership characterization of `broomPathVerts`. -/
@[simp, grind =]
theorem mem_broomPathVerts_iff {V : Type*} {D : Digraph V} {R : Set V} {u w : V} :
    w ∈ broomPathVerts D R u ↔ ReflTransGen (fun x y ↦ D.Adj x y ∧ y ∉ R) w u := by rfl

/-- Every vertex `u` belongs to `broomPathVerts D R u`. -/
theorem self_mem_broomPathVerts {V : Type*} (D : Digraph V) (R : Set V) (u : V) :
    u ∈ broomPathVerts D R u :=
  ReflTransGen.refl

/-- For any root `u ∈ R`, `broomPathVerts D R u = {u}`. -/
theorem broomPathVerts_eq_singleton_of_mem {V : Type*} {D : Digraph V} {R : Set V} {u : V}
    (hu : u ∈ R) : broomPathVerts D R u = {u} := by
  ext w
  simp only [mem_broomPathVerts_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  rcases ReflTransGen.cases_tail h with rfl | ⟨_, _, _, hu'⟩
  · rfl
  · exact (hu' hu).elim

/-- A copy `f : T.Copy D` is a **proper copy** (`main.tex` L263–L267) in `(D, R)` if:
1. every vertex `x ∈ maxHeightSet T` maps into `R`, and
2. the paths `(broomPathVerts D R (f x))_{x ∈ sourceSet T}` are pairwise disjoint and disjoint from
   `{f y | y ∉ sourceSet T}`. -/
def IsProperCopy {U V : Type*} (D : Digraph V) (R : Set V) {T : Digraph U}
    (f : T.Copy D) : Prop :=
  (∀ x ∈ maxHeightSet T, f x ∈ R) ∧
  (sourceSet T).PairwiseDisjoint (fun x ↦ broomPathVerts D R (f x)) ∧
  (∀ x ∈ sourceSet T, ∀ y : U, y ∉ sourceSet T → f y ∉ broomPathVerts D R (f x))

/-- Definitional unfolding of `IsProperCopy`. -/
lemma isProperCopy_def {U V : Type*} (D : Digraph V) (R : Set V) {T : Digraph U}
    (f : T.Copy D) :
    IsProperCopy D R f =
      ((∀ x ∈ maxHeightSet T, f x ∈ R) ∧
       (sourceSet T).PairwiseDisjoint (fun x ↦ broomPathVerts D R (f x)) ∧
       (∀ x ∈ sourceSet T, ∀ y : U, y ∉ sourceSet T → f y ∉ broomPathVerts D R (f x))) := by rfl

/-- Characterization of `IsProperCopy`. -/
@[simp, grind =]
theorem isProperCopy_iff {U V : Type*} {D : Digraph V} {R : Set V} {T : Digraph U}
    {f : T.Copy D} :
    IsProperCopy D R f ↔
      (∀ x ∈ maxHeightSet T, f x ∈ R) ∧
      (sourceSet T).PairwiseDisjoint (fun x ↦ broomPathVerts D R (f x)) ∧
      (∀ x ∈ sourceSet T, ∀ y : U, y ∉ sourceSet T → f y ∉ broomPathVerts D R (f x)) := by rfl

/-- In a proper copy `f`, for any `x ∈ sourceSet T` and `y ≠ x`,
`f y ∉ broomPathVerts D R (f x)`. -/
theorem IsProperCopy.notMem_broomPathVerts_of_ne {U V : Type*} {D : Digraph V} {R : Set V}
    {T : Digraph U} {f : T.Copy D} (hf : IsProperCopy D R f) {x y : U}
    (hx : x ∈ sourceSet T) (hne : y ≠ x) : f y ∉ broomPathVerts D R (f x) := by
  by_cases hy : y ∈ sourceSet T
  · intro hmem
    exact Set.disjoint_left.mp (hf.2.1 hy hx hne) (self_mem_broomPathVerts D R (f y)) hmem
  · exact hf.2.2 x hx y hy

/-- In a broom digraph `(D, R)`, every vertex `b ∉ R` has a unique in-neighbor in `D`. -/
private theorem exists_unique_inNeighbor_of_notMem {V : Type*} {D : Digraph V} {R : Set V}
    {k d : ℕ} (hBD : IsBroomDigraph D R k d) {b : V} (hb : b ∉ R) :
    ∃ z : V, D.Adj z b ∧ ∀ z' : V, D.Adj z' b → z' = z := by
  obtain ⟨_, T_D, _, hcov, hbroom, _⟩ := isBroomDigraph_iff.mp hBD
  obtain ⟨r, hbr⟩ := hcov b
  have hne_br : b ≠ r.1 := fun heq ↦ hb (heq ▸ r.2)
  have hArb := (hbroom r).choose_spec.1.2.1
  rcases ReflTransGen.cases_tail (hArb.reflTransGen ⟨b, hbr⟩) with heq | ⟨z, _, hzb⟩
  · exact (hne_br (Subtype.ext_iff.mp heq)).elim
  · refine ⟨z.1, (T_D r).adj_sub hzb, fun z' hz' ↦ ?_⟩
    exact hBD.inNeighborSet_subsingleton_of_notMem hb hz' ((T_D r).adj_sub hzb)

/-- If `(D'.coe, R'_sub)` is a broom subdigraph of a broom digraph `(D, R)` with `R' ⊆ R`, then
`broomPathVerts D R x.1 ⊆ Subtype.val '' broomPathVerts D'.coe R'_sub x` for all `x : D'.verts`. -/
private theorem broomPathVerts_sub_of_broomDigraph_subgraph {V : Type*} {D : Digraph V}
    {R R' : Set V} {k d k' d' : ℕ} (hBD : IsBroomDigraph D R k d)
    {D' : D.Subgraph} (hR' : R' ⊆ R)
    (hBD' : IsBroomDigraph D'.coe {x : D'.verts | x.1 ∈ R'} k' d') (x : D'.verts) :
    broomPathVerts D R x.1 ⊆
      Subtype.val '' broomPathVerts D'.coe {z : D'.verts | z.1 ∈ R'} x := by
  have hind : ∀ w y : V, ReflTransGen (fun a b ↦ D.Adj a b ∧ b ∉ R) w y →
      ∀ hy : y ∈ D'.verts,
      ∃ hw : w ∈ D'.verts,
        ⟨w, hw⟩ ∈ broomPathVerts D'.coe {z : D'.verts | z.1 ∈ R'} ⟨y, hy⟩ := by
    intro w y hwy
    induction hwy using ReflTransGen.head_induction_on with
    | refl =>
      intro hy
      exact ⟨hy, self_mem_broomPathVerts _ _ _⟩
    | @head a b hab _ ih =>
      intro hy
      obtain ⟨hb, hbx⟩ := ih hy
      have hb_notR' : (⟨b, hb⟩ : D'.verts) ∉ {z : D'.verts | z.1 ∈ R'} :=
        fun hbR' ↦ hab.2 (hR' hbR')
      obtain ⟨a', ha'b, _⟩ := exists_unique_inNeighbor_of_notMem hBD' hb_notR'
      have ha_eq : a = a'.1 :=
        hBD.inNeighborSet_subsingleton_of_notMem hab.2 hab.1 (D'.adj_sub ha'b)
      have ha_D' : a ∈ D'.verts := ha_eq ▸ a'.2
      have hab_D' : D'.coe.Adj ⟨a, ha_D'⟩ ⟨b, hb⟩ := by
        have hsub : (⟨a, ha_D'⟩ : D'.verts) = a' := Subtype.ext ha_eq
        rwa [hsub]
      exact ⟨ha_D', ReflTransGen.head ⟨hab_D', hb_notR'⟩ hbx⟩
  intro w hw
  obtain ⟨hwD', hmem⟩ := hind w x.1 hw x.2
  exact ⟨⟨w, hwD'⟩, hmem, rfl⟩

/-- In a broom digraph `(D, R)`, if `u ∉ R` and `z` is the unique in-neighbor of `u`, then
`broomPathVerts D R u = insert u (broomPathVerts D R z)` and `u ∉ broomPathVerts D R z`. -/
private theorem broomPathVerts_of_notMem {V : Type*} {D : Digraph V} {R : Set V} {k d : ℕ}
    (hBD : IsBroomDigraph D R k d) {u z : V} (hu : u ∉ R) (hzu : D.Adj z u) :
    broomPathVerts D R u = insert u (broomPathVerts D R z) ∧ u ∉ broomPathVerts D R z := by
  obtain ⟨_, T_D, hadj_D, hcov, hbroom, hdisj⟩ := isBroomDigraph_iff.mp hBD
  have huniq : ∀ z' : V, D.Adj z' u → z' = z :=
    fun z' hz' ↦ hBD.inNeighborSet_subsingleton_of_notMem hu hz' hzu
  have heq_set : broomPathVerts D R u = insert u (broomPathVerts D R z) := by
    ext w
    simp only [mem_broomPathVerts_iff, Set.mem_insert_iff]
    constructor
    · intro hwu
      rcases ReflTransGen.cases_tail hwu with rfl | ⟨z', hwz', hz'u, _⟩
      · exact .inl rfl
      · rw [huniq z' hz'u] at hwz'
        exact .inr hwz'
    · rintro (rfl | hwz)
      · exact .refl
      · exact hwz.tail ⟨hzu, hu⟩
  refine ⟨heq_set, fun hu_mem ↦ ?_⟩
  -- Every step of `broomPathVerts D R z` and `(z, u)` stays inside the unique broom `T_D r`!
  obtain ⟨r, hzu_r⟩ := (hadj_D z u).mp hzu
  have hwalk_Tr : ∀ a b : V, ReflTransGen (fun x y ↦ D.Adj x y ∧ y ∉ R) a b →
      ∀ (hb : b ∈ (T_D r).verts), ∃ ha : a ∈ (T_D r).verts,
        ReflTransGen (T_D r).coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab using ReflTransGen.head_induction_on with
    | refl => intro hb; exact ⟨hb, .refl⟩
    | @head p q hpq _ ih =>
      intro hb
      obtain ⟨hq, hqb⟩ := ih hb
      obtain ⟨r', hpq_r'⟩ := (hadj_D p q).mp hpq.1
      have heqr : r' = r := by
        by_contra hne
        exact hpq.2 (hdisj r' r hne ⟨(T_D r').tail_vert hpq_r', hq⟩)
      subst heqr
      have hp : p ∈ (T_D r').verts := (T_D r').head_vert hpq_r'
      have hpq_coe : (T_D r').coe.Adj ⟨p, hp⟩ ⟨q, hq⟩ := hpq_r'
      exact ⟨hp, ReflTransGen.head hpq_coe hqb⟩
  have hz_r : z ∈ (T_D r).verts := (T_D r).head_vert hzu_r
  have hu_r : u ∈ (T_D r).verts := (T_D r).tail_vert hzu_r
  obtain ⟨hu_r', huz_coe⟩ := hwalk_Tr u z hu_mem hz_r
  have hsub_eq : (⟨u, hu_r'⟩ : (T_D r).verts) = ⟨u, hu_r⟩ := rfl
  rw [hsub_eq] at huz_coe
  exact (hbroom r).choose_spec.1.2.1.isRootedTree.isAcyclic ⟨u, hu_r⟩
    (TransGen.tail' huz_coe hzu_r)

/-- In a broom digraph `(D, R)`, if `x ∈ (T_D r).verts` satisfies `x ∈ R → x = r.1`, then every
`w ∈ broomPathVerts D R x` belongs to `(T_D r).verts`, reaches `x` in `(T_D r).coe`, and satisfies
`w ∈ R → w = r.1`. -/
private lemma broomPathVerts_contained_in_broom {V : Type*} {D : Digraph V} {R : Set V}
    {T_D : R → D.Subgraph}
    (hadj_D : ∀ a b : V, D.Adj a b ↔ ∃ r : R, (T_D r).Adj a b)
    (hnonroot : ∀ r : R, ∀ z : V, ∀ hz : z ∈ (T_D r).verts,
      z ≠ r.1 → ¬ (T_D r).coe.IsSink ⟨z, hz⟩ → z ∉ R)
    (hdisj : ∀ r₁ r₂ : R, r₁ ≠ r₂ → (T_D r₁).verts ∩ (T_D r₂).verts ⊆ R)
    (r : R) {x : V} (hx : x ∈ (T_D r).verts) (hx_root : x ∈ R → x = r.1) :
    ∀ w ∈ broomPathVerts D R x,
      ∃ hw : w ∈ (T_D r).verts,
        ReflTransGen (T_D r).coe.Adj ⟨w, hw⟩ ⟨x, hx⟩ ∧ (w ∈ R → w = r.1) := by
  have hmain : ∀ w y : V, ReflTransGen (fun a b ↦ D.Adj a b ∧ b ∉ R) w y →
      ∀ (hy : y ∈ (T_D r).verts), (y ∈ R → y = r.1) →
      ∃ hw : w ∈ (T_D r).verts,
        ReflTransGen (T_D r).coe.Adj ⟨w, hw⟩ ⟨y, hy⟩ ∧ (w ∈ R → w = r.1) := by
    intro w y hwy
    induction hwy using ReflTransGen.head_induction_on with
    | refl =>
      intro hy hyr
      exact ⟨hy, .refl, hyr⟩
    | @head a b hab _ ih =>
      intro hy hyr
      obtain ⟨hb, hby, _⟩ := ih hy hyr
      obtain ⟨r', hab_r'⟩ := (hadj_D a b).mp hab.1
      have heqr : r' = r := by
        by_contra hne
        exact hab.2 (hdisj r' r hne ⟨(T_D r').tail_vert hab_r', hb⟩)
      subst heqr
      have ha : a ∈ (T_D r').verts := (T_D r').head_vert hab_r'
      have hab_coe : (T_D r').coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab_r'
      refine ⟨ha, ReflTransGen.head hab_coe hby, fun haR ↦ ?_⟩
      by_contra hne_ar
      have hnsink : ¬ (T_D r').coe.IsSink ⟨a, ha⟩ := fun hs ↦ hs ⟨b, hb⟩ hab_r'
      exact hnonroot r' a ha hne_ar hnsink haR
  intro w hw
  exact hmain w x hw hx hx_root

/-- In a broom digraph `(D, R)`, for any `u_D, x : V`, at most one in-neighbor `z` of `u_D` has
`broomPathVerts D R z` intersecting `broomPathVerts D R x`. -/
private theorem inNeighbor_broomPathVerts_inter_subsingleton {V : Type*} {D : Digraph V}
    {R : Set V} {k d : ℕ} (hBD : IsBroomDigraph D R k d) (u_D x : V) :
    {z : V | D.Adj z u_D ∧
      (broomPathVerts D R z ∩ broomPathVerts D R x).Nonempty}.Subsingleton := by
  obtain ⟨_, T_D, hadj_D, hcov, hbroom, hdisj⟩ := isBroomDigraph_iff.mp hBD
  have hnonroot : ∀ r : R, ∀ z : V, ∀ hz : z ∈ (T_D r).verts,
      z ≠ r.1 → ¬ (T_D r).coe.IsSink ⟨z, hz⟩ → z ∉ R :=
    fun r ↦ (hbroom r).choose_spec.2.2
  obtain ⟨r_x, hx_r, hx_root⟩ : ∃ r_x : R, x ∈ (T_D r_x).verts ∧ (x ∈ R → x = r_x.1) := by
    by_cases hxR : x ∈ R
    · exact ⟨⟨x, hxR⟩, (hbroom ⟨x, hxR⟩).choose, fun _ ↦ rfl⟩
    · obtain ⟨r_x, hx_r⟩ := hcov x
      exact ⟨r_x, hx_r, fun hxR' ↦ (hxR hxR').elim⟩
  have hmem_rx : ∀ z : V, D.Adj z u_D →
      (broomPathVerts D R z ∩ broomPathVerts D R x).Nonempty → (T_D r_x).Adj z u_D := by
    intro z hzu ⟨w, hwz, hwx⟩
    obtain ⟨r_z, hzu_rz⟩ := (hadj_D z u_D).mp hzu
    have hz_rz : z ∈ (T_D r_z).verts := (T_D r_z).head_vert hzu_rz
    have hz_root : z ∈ R → z = r_z.1 := by
      intro hzR
      by_contra hne_zr
      have hnsink : ¬ (T_D r_z).coe.IsSink ⟨z, hz_rz⟩ :=
        fun hs ↦ hs ⟨u_D, (T_D r_z).tail_vert hzu_rz⟩ hzu_rz
      exact hnonroot r_z z hz_rz hne_zr hnsink hzR
    obtain ⟨hw_rz, -, hw_root_z⟩ :=
      broomPathVerts_contained_in_broom hadj_D hnonroot hdisj r_z hz_rz hz_root w hwz
    obtain ⟨hw_rx, -, hw_root_x⟩ :=
      broomPathVerts_contained_in_broom hadj_D hnonroot hdisj r_x hx_r hx_root w hwx
    have heqr : r_z = r_x := by
      by_contra hne
      have hwR : w ∈ R := hdisj r_z r_x hne ⟨hw_rz, hw_rx⟩
      exact hne (Subtype.ext ((hw_root_z hwR).symm.trans (hw_root_x hwR)))
    exact heqr ▸ hzu_rz
  intro z₁ ⟨hz₁, hinter₁⟩ z₂ ⟨hz₂, hinter₂⟩
  have h₁ := hmem_rx z₁ hz₁ hinter₁
  have h₂ := hmem_rx z₂ hz₂ hinter₂
  have hFor := (hbroom r_x).choose_spec.1.2.1.isOutForest
  have heq := hFor.eq_of_adj_right
    (u₁ := ⟨z₁, (T_D r_x).head_vert h₁⟩) (u₂ := ⟨z₂, (T_D r_x).head_vert h₂⟩)
    (v := ⟨u_D, (T_D r_x).tail_vert h₁⟩) h₁ h₂
  exact congrArg Subtype.val heq

/-- In an out-forest, two ancestors of a common vertex are comparable under `ReflTransGen`. -/
private lemma reflTransGen_comparable_of_eq_of_adj_right {W : Type*} {Rel : W → W → Prop}
    (huniq : ∀ u₁ u₂ v : W, Rel u₁ v → Rel u₂ v → u₁ = u₂) {a b x : W}
    (hax : ReflTransGen Rel a x) (hbx : ReflTransGen Rel b x) :
    ReflTransGen Rel a b ∨ ReflTransGen Rel b a := by
  induction hax with
  | refl => exact .inr hbx
  | @tail c d hac hcd ih =>
    rcases ReflTransGen.cases_tail hbx with rfl | ⟨c', hbc', hc'd⟩
    · exact .inl (hac.tail hcd)
    · rw [huniq c' c d hc'd hcd] at hbc'
      exact ih hbc'

/-- In a broom digraph `(D, R)`, for any `u_D, x : V`, at most one out-neighbor of `u_D` lies on
`broomPathVerts D R x`. -/
private theorem outNeighbor_inter_broomPathVerts_subsingleton {V : Type*} {D : Digraph V}
    {R : Set V} {k d : ℕ} (hBD : IsBroomDigraph D R k d) (u_D x : V) :
    (D.outNeighborSet u_D ∩ broomPathVerts D R x).Subsingleton := by
  obtain ⟨_, T_D, hadj_D, hcov, hbroom, hdisj⟩ := isBroomDigraph_iff.mp hBD
  have hnonroot : ∀ r : R, ∀ z : V, ∀ hz : z ∈ (T_D r).verts,
      z ≠ r.1 → ¬ (T_D r).coe.IsSink ⟨z, hz⟩ → z ∉ R :=
    fun r ↦ (hbroom r).choose_spec.2.2
  obtain ⟨r_x, hx_r, hx_root⟩ : ∃ r_x : R, x ∈ (T_D r_x).verts ∧ (x ∈ R → x = r_x.1) := by
    by_cases hxR : x ∈ R
    · exact ⟨⟨x, hxR⟩, (hbroom ⟨x, hxR⟩).choose, fun _ ↦ rfl⟩
    · obtain ⟨r_x, hx_r⟩ := hcov x
      exact ⟨r_x, hx_r, fun hxR' ↦ (hxR hxR').elim⟩
  have hnot_adj_rx_if_child : ∀ z : V, D.Adj u_D z → z ∈ (T_D r_x).verts → z ∉ R →
      (T_D r_x).Adj u_D z ∧ ¬ D.Adj u_D r_x.1 := by
    intro z huz hz_rx hz_notR
    obtain ⟨r', huz_r'⟩ := (hadj_D u_D z).mp huz
    have heqr : r' = r_x := by
      by_contra hne
      exact hz_notR (hdisj r' r_x hne ⟨(T_D r').tail_vert huz_r', hz_rx⟩)
    subst heqr
    refine ⟨huz_r', fun hur ↦ ?_⟩
    have hu_rx : u_D ∈ (T_D r').verts := (T_D r').head_vert huz_r'
    by_cases hu_eq : u_D = r'.1
    · exact hBD.isLoopless r'.1 (hu_eq ▸ hur)
    · have hnsink : ¬ (T_D r').coe.IsSink ⟨u_D, hu_rx⟩ := fun hs ↦ hs ⟨z, hz_rx⟩ huz_r'
      have hu_notR : u_D ∉ R := hnonroot r' u_D hu_rx hu_eq hnsink
      obtain ⟨r'', hur_r''⟩ := (hadj_D u_D r'.1).mp hur
      have heqr'' : r'' = r' := by
        by_contra hne''
        exact hu_notR (hdisj r'' r' hne'' ⟨(T_D r'').head_vert hur_r'', hu_rx⟩)
      subst heqr''
      exact (hbroom r'').choose_spec.1.2.1.isSource ⟨u_D, hu_rx⟩ hur_r''
  intro z₁ ⟨hz₁_out, hz₁_path⟩ z₂ ⟨hz₂_out, hz₂_path⟩
  obtain ⟨hz₁_rx, hz₁x, hz₁_root⟩ :=
    broomPathVerts_contained_in_broom hadj_D hnonroot hdisj r_x hx_r hx_root z₁ hz₁_path
  obtain ⟨hz₂_rx, hz₂x, hz₂_root⟩ :=
    broomPathVerts_contained_in_broom hadj_D hnonroot hdisj r_x hx_r hx_root z₂ hz₂_path
  by_cases hz₁R : z₁ ∈ R <;> by_cases hz₂R : z₂ ∈ R
  · exact (hz₁_root hz₁R).trans (hz₂_root hz₂R).symm
  · exfalso
    exact (hnot_adj_rx_if_child z₂ hz₂_out hz₂_rx hz₂R).2 (hz₁_root hz₁R ▸ hz₁_out)
  · exfalso
    exact (hnot_adj_rx_if_child z₁ hz₁_out hz₁_rx hz₁R).2 (hz₂_root hz₂R ▸ hz₂_out)
  · have huz₁ := (hnot_adj_rx_if_child z₁ hz₁_out hz₁_rx hz₁R).1
    have huz₂ := (hnot_adj_rx_if_child z₂ hz₂_out hz₂_rx hz₂R).1
    have hArb := (hbroom r_x).choose_spec.1.2.1
    have hFor := hArb.isOutForest
    have hcomp := reflTransGen_comparable_of_eq_of_adj_right (Rel := (T_D r_x).coe.Adj)
      (fun a b c h₁ h₂ ↦ hFor.eq_of_adj_right h₁ h₂) hz₁x hz₂x
    let u₀ : (T_D r_x).verts := ⟨u_D, (T_D r_x).head_vert huz₁⟩
    have huz₁_coe : (T_D r_x).coe.Adj u₀ ⟨z₁, hz₁_rx⟩ := huz₁
    have huz₂_coe : (T_D r_x).coe.Adj u₀ ⟨z₂, hz₂_rx⟩ := huz₂
    rcases hcomp with h12 | h21
    · rcases ReflTransGen.cases_tail h12 with heq | ⟨y, hz₁y, hyz₂⟩
      · exact (Subtype.ext_iff.mp heq).symm
      · have hyu : y = u₀ := hFor.eq_of_adj_right hyz₂ huz₂_coe
        rw [hyu] at hz₁y
        exact (hArb.1.isAcyclic u₀ (TransGen.head' huz₁_coe hz₁y)).elim
    · rcases ReflTransGen.cases_tail h21 with heq | ⟨y, hz₂y, hyz₁⟩
      · exact Subtype.ext_iff.mp heq
      · have hyu : y = u₀ := hFor.eq_of_adj_right hyz₁ huz₁_coe
        rw [hyu] at hz₂y
        exact (hArb.1.isAcyclic u₀ (TransGen.head' huz₂_coe hz₂y)).elim

end BroomPathsAndProperCopies

section KeyEmbeddingLemma

/-- Concatenation of two `ArrowWalk`s in a digraph. -/
private def appendArrowWalk {W : Type*} {D : Digraph W} {a b c : W}
    (p₁ : TauCeti.ArrowWalk D.AdjHom a b)
    (p₂ : TauCeti.ArrowWalk D.AdjHom b c) : TauCeti.ArrowWalk D.AdjHom a c := by
  induction p₂ with
  | nil => exact p₁
  | cons p₂ e ih => exact TauCeti.ArrowWalk.cons ih e

private lemma length_appendArrowWalk {W : Type*} {D : Digraph W} {a b c : W}
    (p₁ : TauCeti.ArrowWalk D.AdjHom a b) (p₂ : TauCeti.ArrowWalk D.AdjHom b c) :
    TauCeti.ArrowWalk.length (appendArrowWalk p₁ p₂) =
      TauCeti.ArrowWalk.length p₁ + TauCeti.ArrowWalk.length p₂ := by
  induction p₂ with
  | nil =>
    change TauCeti.ArrowWalk.length p₁ = TauCeti.ArrowWalk.length p₁ + 0
    omega
  | cons p₂ e ih =>
    change TauCeti.ArrowWalk.length (appendArrowWalk p₁ p₂) + 1 =
      TauCeti.ArrowWalk.length p₁ + (TauCeti.ArrowWalk.length p₂ + 1)
    omega

/-- Mapping an `ArrowWalk` along a digraph copy `f : T.Copy D`. -/
private def mapArrowWalkCopy {U V : Type*} {T : Digraph U} {D : Digraph V} (f : T.Copy D)
    {a b : U} (p : TauCeti.ArrowWalk T.AdjHom a b) :
    TauCeti.ArrowWalk D.AdjHom (f a) (f b) := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.nil (f a)
  | cons p e ih => exact TauCeti.ArrowWalk.cons ih ⟨f.map_adj e.down⟩

private lemma length_mapArrowWalkCopy {U V : Type*} {T : Digraph U} {D : Digraph V}
    (f : T.Copy D) {a b : U} (p : TauCeti.ArrowWalk T.AdjHom a b) :
    TauCeti.ArrowWalk.length (mapArrowWalkCopy f p) = TauCeti.ArrowWalk.length p := by
  induction p with
  | nil => rfl
  | cons p _ ih =>
    change TauCeti.ArrowWalk.length (mapArrowWalkCopy f p) + 1 =
      TauCeti.ArrowWalk.length p + 1
    exact congrArg Nat.succ ih

/-- Splitting off a prefix of prescribed length `m ≤ Q.length` from an `ArrowWalk`. -/
private lemma arrowWalk_split_prefix {W : Type*} {D : Digraph W} {a b : W}
    (Q : TauCeti.ArrowWalk D.AdjHom a b) :
    ∀ {m : ℕ}, m ≤ TauCeti.ArrowWalk.length Q →
      ∃ (x : W) (Q_pre : TauCeti.ArrowWalk D.AdjHom a x),
        TauCeti.ArrowWalk.length Q_pre = m := by
  induction Q with
  | nil =>
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    exact ⟨a, TauCeti.ArrowWalk.nil a, hm0.symm⟩
  | @cons y z Q' e ih =>
    intro m hm
    change m ≤ TauCeti.ArrowWalk.length Q' + 1 at hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact ⟨z, TauCeti.ArrowWalk.cons Q' e, rfl⟩
    · exact ih (Nat.lt_succ_iff.mp hlt)

/-- Valley decomposition (`main.tex` L273, L288): if a simple path `q : a ↝ b` in
`T.toSimpleGraphInclusive` has no vertex in `highInDegSet T` other than possibly `b`, then there
exist `s` on `q` and directed walks `p₁ : s →* b`, `p₂ : s →* a` in `T` with
`p₁.length + p₂.length = q.length`. -/
private lemma exists_valley_arrowWalks_of_isPath {W : Type*} {T : Digraph W} {a b : W}
    (q : T.toSimpleGraphInclusive.Walk a b) (hq : q.IsPath)
    (hlow : ∀ z ∈ q.support, z ≠ b → z ∉ highInDegSet T) :
    ∃ (s : W) (p₁ : TauCeti.ArrowWalk T.AdjHom s b) (p₂ : TauCeti.ArrowWalk T.AdjHom s a),
      TauCeti.ArrowWalk.length p₁ + TauCeti.ArrowWalk.length p₂ = q.length := by
  suffices hstrong : ∃ (s : W) (p₁ : TauCeti.ArrowWalk T.AdjHom s b)
      (p₂ : TauCeti.ArrowWalk T.AdjHom s a),
      TauCeti.ArrowWalk.length p₁ + TauCeti.ArrowWalk.length p₂ = q.length ∧
      (TauCeti.ArrowWalk.length p₂ = 0 ∨
        ∃ (x₀ : W) (hx₀ : T.Adj x₀ a),
          x₀ ∈ q.support ∧ 1 ≤ TauCeti.ArrowWalk.length p₂) by
    obtain ⟨s, p₁, p₂, hlen, _⟩ := hstrong
    exact ⟨s, p₁, p₂, hlen⟩
  induction q with
  | @nil u₀ =>
    refine ⟨u₀, TauCeti.ArrowWalk.nil u₀, TauCeti.ArrowWalk.nil u₀, ?_, .inl ?_⟩ <;> rfl
  | @cons u w b h_uw p ih =>
    have hp : p.IsPath := hq.of_cons
    have hu_notMem : u ∉ p.support := ((SimpleGraph.Walk.cons_isPath_iff h_uw p).mp hq).2
    have hlow_p : ∀ z ∈ p.support, z ≠ b → z ∉ highInDegSet T :=
      fun z hz hzb ↦ hlow z (List.mem_cons_of_mem u hz) hzb
    obtain ⟨s₀, p₁₀, p₂₀, hlen₀, hcases₀⟩ := ih hp hlow_p
    rcases h_uw.2 with h_uw_dir | h_wu_dir
    · rcases hcases₀ with hp₂_zero | ⟨x₀, hx₀w, hx₀_mem, hp₂_pos⟩
      · cases p₂₀ with
        | nil =>
          let e_uw : TauCeti.ArrowWalk T.AdjHom u w :=
            TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil u) ⟨h_uw_dir⟩
          let p₁ : TauCeti.ArrowWalk T.AdjHom u b := appendArrowWalk e_uw p₁₀
          refine ⟨u, p₁, TauCeti.ArrowWalk.nil u, ?_, .inl ?_⟩
          · have hlen₁ : TauCeti.ArrowWalk.length p₁ = 1 + TauCeti.ArrowWalk.length p₁₀ :=
              length_appendArrowWalk e_uw p₁₀
            change TauCeti.ArrowWalk.length p₁ + 0 = p.length + 1
            change TauCeti.ArrowWalk.length p₁₀ + 0 = p.length at hlen₀
            omega
          · rfl
        | cons q' _ =>
          change TauCeti.ArrowWalk.length q' + 1 = 0 at hp₂_zero
          omega
      · exfalso
        have hux₀ : u ≠ x₀ := fun heq ↦ hu_notMem (heq ▸ hx₀_mem)
        have hw_high : w ∈ highInDegSet T :=
          mem_highInDegSet_iff.mpr ⟨u, x₀, hux₀, h_uw_dir, hx₀w⟩
        have hwb : w ≠ b := by
          intro hwb; subst hwb
          cases p with
          | nil =>
            change TauCeti.ArrowWalk.length p₁₀ + TauCeti.ArrowWalk.length p₂₀ = 0 at hlen₀
            omega
          | cons h_step q_rest =>
            exact ((SimpleGraph.Walk.cons_isPath_iff h_step q_rest).mp hp).2
              q_rest.end_mem_support
        exact hlow_p w p.start_mem_support hwb hw_high
    · refine ⟨s₀, p₁₀, TauCeti.ArrowWalk.cons p₂₀ ⟨h_wu_dir⟩, ?_,
        .inr ⟨w, h_wu_dir, List.mem_cons_of_mem u p.start_mem_support,
          Nat.succ_le_succ (Nat.zero_le _)⟩⟩
      change TauCeti.ArrowWalk.length p₁₀ + (TauCeti.ArrowWalk.length p₂₀ + 1) = p.length + 1
      omega

/-- Lifting a walk avoiding `l` from `T.toSimpleGraphInclusive` to
`(T.induce {l}ᶜ).toSimpleGraphInclusive`. -/
private def liftWalkInduce {U : Type*} {T : Digraph U} {l : U} :
    ∀ {a b : U} (q : T.toSimpleGraphInclusive.Walk a b)
      (ha : a ≠ l) (hb : b ≠ l),
      (∀ z ∈ q.support, z ≠ l) →
      (T.induce ({l}ᶜ : Set U)).toSimpleGraphInclusive.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, ha, _, _ => .nil
  | _, _, @SimpleGraph.Walk.cons _ _ a c b h_ac p, ha, hb, hall =>
    have hc : c ≠ l := hall c (List.mem_cons_of_mem a p.start_mem_support)
    have hadj' : (T.induce ({l}ᶜ : Set U)).toSimpleGraphInclusive.Adj ⟨a, ha⟩ ⟨c, hc⟩ :=
      ⟨Subtype.coe_ne_coe.mp h_ac.1, by
        rcases h_ac.2 with h1 | h2
        · exact .inl (Digraph.induce_adj.mpr h1)
        · exact .inr (Digraph.induce_adj.mpr h2)⟩
    SimpleGraph.Walk.cons hadj'
      (liftWalkInduce p hc hb fun z hz ↦ hall z (List.mem_cons_of_mem a hz))

private lemma support_map_liftWalkInduce {U : Type*} {T : Digraph U} {l : U} :
    ∀ {a b : U} (q : T.toSimpleGraphInclusive.Walk a b) (ha : a ≠ l) (hb : b ≠ l)
      (hall : ∀ z ∈ q.support, z ≠ l),
      (liftWalkInduce q ha hb hall).support.map Subtype.val = q.support
  | _, _, .nil, _, _, _ => rfl
  | _, _, @SimpleGraph.Walk.cons _ _ a c b _ p, ha, hb, hall => by
    simp only [liftWalkInduce, SimpleGraph.Walk.support_cons]
    exact congrArg (a :: ·)
      (support_map_liftWalkInduce p _ hb fun z hz ↦ hall z (List.mem_cons_of_mem a hz))

/-- Numerical step bound for **Lemma 3.2**: if `1 ≤ k`, `2 ≤ n`, and
`10 ^ (13 * k ^ 3 * (8 * k) ^ n) ≤ d`, then `10 ^ (13 * k ^ 3) ≤ d`,
`10 ^ (13 * k ^ 3 * (8 * k) ^ (n - 1)) ≤ ⌈(d : ℝ) ^ (1 / (8 * k : ℝ))⌉₊`,
and `(k : ℝ) ≤ (d : ℝ) ^ (1 / 10 : ℝ)`. -/
private lemma key_lemma_numeric_bounds {k n d : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hd : 10 ^ (13 * k ^ 3 * (8 * k) ^ n) ≤ d) :
    10 ^ (13 * k ^ 3) ≤ d ∧
    10 ^ (13 * k ^ 3 * (8 * k) ^ (n - 1)) ≤ ⌈(d : ℝ) ^ (1 / (8 * k : ℝ))⌉₊ ∧
    (k : ℝ) ≤ (d : ℝ) ^ (1 / 10 : ℝ) := by
  have h8k_pos : 1 ≤ 8 * k := by omega
  have hpow_pos : 1 ≤ (8 * k) ^ n := Nat.one_le_pow n (8 * k) h8k_pos
  have hd_clean : 10 ^ (13 * k ^ 3) ≤ d := by
    have hmul : 13 * k ^ 3 ≤ 13 * k ^ 3 * (8 * k) ^ n :=
      Nat.le_mul_of_pos_right _ hpow_pos
    exact (Nat.pow_le_pow_right (by norm_num : 1 ≤ 10) hmul).trans hd
  let M : ℕ := 10 ^ (13 * k ^ 3 * (8 * k) ^ (n - 1))
  have hM_pow : M ^ (8 * k) ≤ d := by
    have hn_eq : n - 1 + 1 = n := by omega
    have hexp : 13 * k ^ 3 * (8 * k) ^ (n - 1) * (8 * k) = 13 * k ^ 3 * (8 * k) ^ n := by
      rw [mul_assoc, ← pow_succ, hn_eq]
    calc M ^ (8 * k)
        = 10 ^ (13 * k ^ 3 * (8 * k) ^ (n - 1) * (8 * k)) := (pow_mul 10 _ _).symm
      _ = 10 ^ (13 * k ^ 3 * (8 * k) ^ n) := by rw [hexp]
      _ ≤ d := hd
  have hM_le_d' : M ≤ ⌈(d : ℝ) ^ (1 / (8 * k : ℝ))⌉₊ := by
    have h8k_real_pos : (0 : ℝ) < (8 * k : ℝ) := by positivity
    have hM_rpow : ((M : ℝ) ^ (8 * k)) ^ (1 / (8 * k : ℝ)) = (M : ℝ) := by
      rw [← Real.rpow_natCast (M : ℝ) (8 * k),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M : ℝ))]
      push_cast
      rw [mul_one_div_cancel (ne_of_gt h8k_real_pos), Real.rpow_one]
    have hle_real : (M : ℝ) ≤ (d : ℝ) ^ (1 / (8 * k : ℝ)) := by
      rw [← hM_rpow]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM_pow) (by positivity)
    exact_mod_cast hle_real.trans (Nat.le_ceil _)
  have hk_le_d10 : (k : ℝ) ≤ (d : ℝ) ^ (1 / 10 : ℝ) := by
    have hk10 : k ≤ 10 ^ k := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 10))
    have hk_mul10 : k * 10 ≤ 13 * k ^ 3 := by
      have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
      calc k * 10
          ≤ 13 * k * 1 := by omega
        _ ≤ 13 * k * k ^ 2 := Nat.mul_le_mul_left (13 * k) hk2
        _ = 13 * k ^ 3 := by ring
    have hk_pow10 : k ^ 10 ≤ d := by
      calc k ^ 10
          ≤ (10 ^ k) ^ 10 := Nat.pow_le_pow_left hk10 10
        _ = 10 ^ (k * 10) := (pow_mul 10 k 10).symm
        _ ≤ 10 ^ (13 * k ^ 3) :=
          Nat.pow_le_pow_right (by norm_num : 1 ≤ 10) hk_mul10
        _ ≤ d := hd_clean
    have hk_rpow : ((k : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_natCast (k : ℝ) 10,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ))]
      norm_num
    rw [← hk_rpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk_pow10) (by positivity)
  exact ⟨hd_clean, hM_le_d', hk_le_d10⟩

/-- **Lemma 3.2** (`\label{lem:keyfortheorem}`, `main.tex` L269–L293): Let `T` be a finite
max-grounded tree on `U`, let `Fintype.card U ≤ k`, and let
`10 ^ (13 * k ^ 3 * (8 * k) ^ Fintype.card U) ≤ d`. Then every finite `(k, d)`-broom digraph
`(D, R)` contains a proper copy of `T`. -/
theorem exists_isProperCopy_of_isMaxGroundedTree {U : Type*} [Fintype U] {T : Digraph U}
    (hT : IsMaxGroundedTree T) :
    ∀ {V : Type*} [Finite V] {D : Digraph V} {R : Set V} {k d : ℕ},
      Fintype.card U ≤ k →
      10 ^ (13 * k ^ 3 * (8 * k) ^ Fintype.card U) ≤ d →
      IsBroomDigraph D R k d →
      ∃ f : T.Copy D, IsProperCopy D R f := by
  generalize hcard : Fintype.card U = n
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    intro V _ D R k d hk_card hd hBD
    classical
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨hTr, h₀, hh₀, hmax₀⟩ := hT
    have hne_U : Nonempty U := hTr.2.1.nonempty
    have hn_pos : 1 ≤ n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr hne_U
    have hk_pos : 1 ≤ k := hn_pos.trans hk_card
    have hT_loop : T.IsLoopless := fun x hxx ↦ hTr.1 hxx hxx
    -- Base case `n = 1` (`main.tex` L273)!
    rcases eq_or_lt_of_le hn_pos with rfl | hn_gt1
    · obtain ⟨r₀, hr₀⟩ := hBD.1
      have hsub_U : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let f : T.Copy D :=
        ⟨⟨fun _ ↦ r₀, @fun a b hab ↦ (hT_loop a (Subsingleton.elim b a ▸ hab)).elim⟩,
         fun a b _ ↦ Subsingleton.elim a b⟩
      refine ⟨f, fun _ _ ↦ hr₀, fun a _ b _ hne ↦ (hne (Subsingleton.elim a b)).elim,
        fun x hx y hy ↦ (hy (Subsingleton.elim x y ▸ hx)).elim⟩
    · -- Inductive step `2 ≤ n` (`main.tex` L273–L292)!
      have hn_ge2 : 2 ≤ n := hn_gt1
      -- Normalize height function `h : U → ℤ` with `max_y h(y) = 0`!
      obtain ⟨y_max, -, hy_max⟩ := Finset.exists_max_image Finset.univ h₀ Finset.univ_nonempty
      let h : U → ℤ := fun x ↦ h₀ x - h₀ y_max
      have hh : IsHeightFunction T h := fun a b hab ↦ by
        dsimp only [h]; have := hh₀ hab; omega
      have hh_nonpos : ∀ y : U, h y ≤ 0 := fun y ↦ by
        dsimp only [h]; have := hy_max y (Finset.mem_univ y); omega
      have hy_max_zero : h y_max = 0 := by simp [h]
      have hmaxH_iff : ∀ x : U, x ∈ maxHeightSet T ↔ h x = 0 := by
        intro x
        rw [mem_maxHeightSet_iff_of_isHeightFunction hTr hh]
        refine ⟨fun hall ↦ le_antisymm (hh_nonpos x) (hy_max_zero ▸ hall y_max),
          fun hx0 y ↦ hx0 ▸ hh_nonpos y⟩
      have hhigh_zero : ∀ x ∈ highInDegSet T, h x = 0 := fun x hx ↦ by
        have hge : h₀ y_max ≤ h₀ x := hmax₀ (y := y_max) hx
        have hle := hh_nonpos x
        dsimp only [h] at hle ⊢
        omega
      -- Pick a leaf `l` of `G_T := T.toSimpleGraphInclusive` minimizing `h(l)` (`main.tex` L273)!
      let G_T := T.toSimpleGraphInclusive
      have _ : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l₁, l₂, hl₁₂_ne, hl₁_deg, hl₂_deg⟩ := hTr.2.exists_ne_and_degree_eq_one
      let leaves : Finset U := Finset.univ.filter fun x ↦ G_T.degree x = 1
      have hl₁_mem : l₁ ∈ leaves := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₁_deg⟩
      have hl₂_mem : l₂ ∈ leaves := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₂_deg⟩
      obtain ⟨l, hl_mem, hl_min⟩ := Finset.exists_min_image leaves h ⟨l₁, hl₁_mem⟩
      have hdeg_l : G_T.degree l = 1 := (Finset.mem_filter.mp hl_mem).2
      -- Show `B := {x : U | x ≠ l ∧ h x = 0}` is nonempty (`main.tex` L273)!
      let B : Set U := {x : U | x ≠ l ∧ h x = 0}
      have hB_ne : B.Nonempty := by
        by_cases hy_ne : y_max ≠ l
        · exact ⟨y_max, hy_ne, hy_max_zero⟩
        · push Not at hy_ne
          have hl_zero : h l = 0 := hy_ne ▸ hy_max_zero
          by_cases hll₁ : l = l₁
          · refine ⟨l₂, hll₁ ▸ hl₁₂_ne.symm, le_antisymm (hh_nonpos l₂) ?_⟩
            rw [← hl_zero]; exact hl_min l₂ hl₂_mem
          · refine ⟨l₁, Ne.symm hll₁, le_antisymm (hh_nonpos l₁) ?_⟩
            rw [← hl_zero]; exact hl_min l₁ hl₁_mem
      -- Unique neighbor `u` of `l` in `G_T`, and smaller tree `T' := T - l`!
      obtain ⟨u, hlu_sg, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg_l
      have hu_ne_l : u ≠ l := hlu_sg.symm.ne
      let S : Set U := {l}ᶜ
      let T' : Digraph S := T.induce S
      let u' : S := ⟨u, hu_ne_l⟩
      have hS_card : Fintype.card S = n - 1 := by
        have h1 := Fintype.card_subtype_compl (fun x : U ↦ x = l)
        have h2 : Fintype.card {x : U // x = l} = 1 := Fintype.card_unique
        have h3 : Fintype.card S = Fintype.card {x : U // ¬ x = l} :=
          Fintype.card_congr (Equiv.refl _)
        omega
      have hT'_tree : T'.IsOrientedTree := isOrientedTree_induce_compl_singleton hTr hdeg_l
      have hh' : IsHeightFunction T' (fun x : S ↦ h x.1) :=
        fun a b hab ↦ hh (Digraph.induce_adj.mp hab)
      obtain ⟨b₀, hb₀_ne, hb₀_zero⟩ := hB_ne
      let b₀' : S := ⟨b₀, hb₀_ne⟩
      have hmaxH'_iff : ∀ x : S, x ∈ maxHeightSet T' ↔ h x.1 = 0 := by
        intro x
        rw [mem_maxHeightSet_iff_of_isHeightFunction hT'_tree hh']
        refine ⟨fun hall ↦ le_antisymm (hh_nonpos x.1) (hb₀_zero ▸ hall b₀'),
          fun hx0 y ↦ hx0 ▸ hh_nonpos y.1⟩
      have hhigh'_sub : ∀ x ∈ highInDegSet T', x.1 ∈ highInDegSet T := by
        intro x hx
        obtain ⟨a₁, a₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp hx
        exact mem_highInDegSet_iff.mpr
          ⟨a₁.1, a₂.1, Subtype.coe_ne_coe.mpr hne,
            Digraph.induce_adj.mp h₁, Digraph.induce_adj.mp h₂⟩
      have hT'_max : IsMaxGroundedTree T' :=
        ⟨hT'_tree, fun x ↦ h x.1, hh', fun x y hx ↦ by
          dsimp only
          rw [hhigh_zero x.1 (hhigh'_sub x hx)]
          exact hh_nonpos y.1⟩
      -- Apply Clean-up Lemma 2.11 (`main.tex` L275) and induction hypothesis (`main.tex` L277)!
      obtain ⟨hd_clean, hd'_bound, hk_le_d10⟩ := key_lemma_numeric_bounds hk_pos hn_ge2 hd
      obtain ⟨D', R', hR'_R, _, hBD', hTyp', hhigh⟩ :=
        exists_typed_highInDegree_broomDigraph_subgraph hk_pos hd_clean hBD
      let R'_sub : Set D'.verts := {x : D'.verts | x.1 ∈ R'}
      let d' : ℕ := ⌈(d : ℝ) ^ (1 / (8 * k : ℝ))⌉₊
      obtain ⟨f', hf'_prop⟩ := ih (n - 1) (by omega) hT'_max hS_card
        (by omega : n - 1 ≤ k) hd'_bound hBD'
      have hpath_sub : ∀ w' : D'.verts,
          broomPathVerts D R w'.1 ⊆ Subtype.val '' broomPathVerts D'.coe R'_sub w' :=
        broomPathVerts_sub_of_broomDigraph_subgraph hBD hR'_R hBD'
      have mkCopyInj : ∀ z₀ : V, (∀ y' : S, z₀ ≠ (f' y').1) →
          Function.Injective (fun x : U ↦ if hx : x = l then z₀ else (f' ⟨x, hx⟩).1) := by
        intro z₀ hz₀ a b hab
        by_cases ha : a = l <;> by_cases hb : b = l
        · exact ha.trans hb.symm
        · subst ha; simp only [↓reduceDIte, hb] at hab; exact (hz₀ ⟨b, hb⟩ hab).elim
        · subst hb; simp only [↓reduceDIte, ha] at hab; exact (hz₀ ⟨a, ha⟩ hab.symm).elim
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact congrArg Subtype.val (f'.injective (Subtype.ext hab))
      have disj_pull : ∀ a' b' : D'.verts,
          Disjoint (broomPathVerts D'.coe R'_sub a') (broomPathVerts D'.coe R'_sub b') →
          Disjoint (broomPathVerts D R a'.1) (broomPathVerts D R b'.1) := fun a' b' hd' ↦
        Set.disjoint_left.mpr fun w hwa hwb ↦ by
          obtain ⟨w₁, hw₁, rfl⟩ := hpath_sub a' hwa
          obtain ⟨w₂, hw₂, heq⟩ := hpath_sub b' hwb
          exact Set.disjoint_left.mp hd' hw₁ (Subtype.val_injective heq ▸ hw₂)
      -- Split into `l → u` (Cases 1 & 2) vs `u → l` (Case 3) (`main.tex` L279–L292)!
      rcases hlu_sg.2 with hlu_dir | hul_dir
      · -- `T.Adj l u`: `l` is an in-neighbor of `u`, `h(l) ≤ -1`, `l ∈ sourceSet T`!
        have hl_neg : h l ≤ -1 := by have := hh hlu_dir; have := hh_nonpos u; omega
        have hl_not_max : l ∉ maxHeightSet T := by rw [hmaxH_iff]; omega
        have hl_src : l ∈ sourceSet T := by
          intro w hwl
          have hwu : w = u := hu_uniq w ⟨fun heq : l = w ↦ hT_loop l (heq ▸ hwl), .inr hwl⟩
          exact hTr.1 hlu_dir (hwu ▸ hwl)
        have hu_not_src : u ∉ sourceSet T := fun hs ↦ hs l hlu_dir
        have hsrc_other : ∀ x' : S, x' ≠ u' → (x' ∈ sourceSet T' ↔ x'.1 ∈ sourceSet T) := by
          intro x' hne_xu
          refine ⟨fun hs' w hwx ↦ ?_, fun hs w' hw'x ↦ hs w'.1 (Digraph.induce_adj.mp hw'x)⟩
          by_cases hwl : w = l
          · subst w
            have hx_eq_u : x'.1 = u :=
              hu_uniq x'.1 ⟨fun heq : l = x'.1 ↦ x'.2 heq.symm, .inl hwx⟩
            exact hne_xu (Subtype.ext hx_eq_u)
          · exact hs' ⟨w, hwl⟩ (Digraph.induce_adj.mpr hwx)
        have src_ne_u' : ∀ (a : U) (ha : a ∈ sourceSet T) (hal : a ≠ l),
            (⟨a, hal⟩ : S) ≠ u' := fun a ha hal heq ↦ by
          have hau : a = u := Subtype.ext_iff.mp heq
          exact hu_not_src (hau ▸ ha)
        by_cases hfu'_R' : f' u' ∈ R'_sub
        · -- **Case 2** (`main.tex` L283–L285): `T.Adj l u` and `f' u' ∈ R'_sub`!
          have hin_ge_k : k ≤ D.inDegree (f' u').1 := by
            have h1 := hhigh (f' u').1 hfu'_R'
            exact_mod_cast hk_le_d10.trans h1
          have hcardS_lt_in : Fintype.card S < (D.inNeighborSet (f' u').1).toFinset.card := by
            rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Digraph.inDegree_def]
            omega
          let badIn : S → Finset V := fun y' ↦
            {z : V | D.Adj z (f' u').1 ∧
              (broomPathVerts D R z ∩ broomPathVerts D R (f' y').1).Nonempty}.toFinset
          have hbadIn_le : (Finset.univ.biUnion badIn).card ≤ Fintype.card S := by
            calc (Finset.univ.biUnion badIn).card
                ≤ ∑ y' : S, (badIn y').card := Finset.card_biUnion_le
              _ ≤ ∑ _ : S, 1 := Finset.sum_le_sum fun y' _ ↦
                Finset.card_le_one.mpr fun a ha b hb ↦
                  inNeighbor_broomPathVerts_inter_subsingleton hBD (f' u').1 (f' y').1
                    (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
              _ = Fintype.card S := by simp
          have hsdiff_pos :
              0 < ((D.inNeighborSet (f' u').1).toFinset \ Finset.univ.biUnion badIn).card := by
            have hs := Finset.le_card_sdiff (Finset.univ.biUnion badIn)
              (D.inNeighborSet (f' u').1).toFinset
            omega
          obtain ⟨z, hz_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
          obtain ⟨hz_in, hz_not_bad⟩ := Finset.mem_sdiff.mp hz_sdiff
          have hzu_D : D.Adj z (f' u').1 := Set.mem_toFinset.mp hz_in
          have hz_disj : ∀ y' : S,
              Disjoint (broomPathVerts D R z) (broomPathVerts D R (f' y').1) := by
            intro y'
            rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
            intro hne_inter
            exact hz_not_bad (Finset.mem_biUnion.mpr
              ⟨y', Finset.mem_univ y', Set.mem_toFinset.mpr ⟨hzu_D, hne_inter⟩⟩)
          have hz_ne_f' : ∀ y' : S, z ≠ (f' y').1 := fun y' heq ↦
            Set.disjoint_left.mp (hz_disj y') (self_mem_broomPathVerts D R z)
              (heq ▸ self_mem_broomPathVerts D R (f' y').1)
          let f_fun : U → V := fun x ↦ if hx : x = l then z else (f' ⟨x, hx⟩).1
          let f : T.Copy D :=
            ⟨⟨f_fun, @fun a b hab ↦ by
                have hb : b ≠ l := fun heq ↦ hl_src a (heq ▸ hab)
                by_cases ha : a = l
                · subst ha
                  have hbu : b = u := hu_uniq b ⟨hb.symm, .inl hab⟩
                  subst hbu; simpa [f_fun, hu_ne_l] using hzu_D
                · simp only [f_fun, ha, hb, ↓reduceDIte]
                  exact D'.adj_sub (f'.map_adj (Digraph.induce_adj.mpr hab))⟩,
             mkCopyInj z hz_ne_f'⟩
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx_max
            have hx_ne : x ≠ l := fun heq ↦ hl_not_max (heq ▸ hx_max)
            have hx'_max : (⟨x, hx_ne⟩ : S) ∈ maxHeightSet T' :=
              (hmaxH'_iff ⟨x, hx_ne⟩).mpr ((hmaxH_iff x).mp hx_max)
            change f_fun x ∈ R; simp only [f_fun, hx_ne, ↓reduceDIte]
            exact hR'_R (hf'_prop.1 ⟨x, hx_ne⟩ hx'_max)
          · intro a ha b hb hab
            change Disjoint (broomPathVerts D R (f_fun a)) (broomPathVerts D R (f_fun b))
            by_cases hal : a = l <;> by_cases hbl : b = l
            · exact (hab (hal.trans hbl.symm)).elim
            · subst hal; simp only [f_fun, ↓reduceDIte, hbl]; exact hz_disj ⟨b, hbl⟩
            · subst hbl; simp only [f_fun, ↓reduceDIte, hal]; exact (hz_disj ⟨a, hal⟩).symm
            · simp only [f_fun, hal, hbl, ↓reduceDIte]
              have ha' := (hsrc_other ⟨a, hal⟩ (src_ne_u' a ha hal)).mpr ha
              have hb' := (hsrc_other ⟨b, hbl⟩ (src_ne_u' b hb hbl)).mpr hb
              exact disj_pull _ _ (hf'_prop.2.1 ha' hb' (Subtype.coe_ne_coe.mp hab))
          · intro x hx y hy
            have hy_ne_l : y ≠ l := fun heq ↦ hy (heq ▸ hl_src)
            change f_fun y ∉ broomPathVerts D R (f_fun x)
            by_cases hxl : x = l
            · subst hxl; simp only [f_fun, ↓reduceDIte, hy_ne_l]; intro hmem
              exact Set.disjoint_left.mp (hz_disj ⟨y, hy_ne_l⟩) hmem
                (self_mem_broomPathVerts D R (f' ⟨y, hy_ne_l⟩).1)
            · simp only [f_fun, hxl, hy_ne_l, ↓reduceDIte]
              have hx' := (hsrc_other ⟨x, hxl⟩ (src_ne_u' x hx hxl)).mpr hx
              have hyx_ne : (⟨y, hy_ne_l⟩ : S) ≠ ⟨x, hxl⟩ := fun heq ↦ by
                have hyx : y = x := Subtype.ext_iff.mp heq
                exact hy (hyx ▸ hx)
              intro hmem
              obtain ⟨w, hw, heq_w⟩ := hpath_sub (f' ⟨x, hxl⟩) hmem
              exact hf'_prop.notMem_broomPathVerts_of_ne hx' hyx_ne (Subtype.ext heq_w ▸ hw)
        · -- **Case 1** (`main.tex` L280–L282): `T.Adj l u` and `f' u' ∉ R'_sub`!
          have hu'_not_max : u' ∉ maxHeightSet T' :=
            fun hu'_max ↦ hfu'_R' (hf'_prop.1 u' hu'_max)
          have hu_not_high : u ∉ highInDegSet T := fun hu_high ↦
            hu'_not_max ((hmaxH'_iff u').mpr (hhigh_zero u hu_high))
          have hu'_src : u' ∈ sourceSet T' := fun w' hw'u ↦
            hu_not_high (mem_highInDegSet_iff.mpr
              ⟨w'.1, l, w'.2, Digraph.induce_adj.mp hw'u, hlu_dir⟩)
          obtain ⟨z', hzu', _⟩ := exists_unique_inNeighbor_of_notMem hBD' hfu'_R'
          obtain ⟨hpath_fu', hfu'_not_z'⟩ := broomPathVerts_of_notMem hBD' hfu'_R' hzu'
          have hz'_in_fu' : z' ∈ broomPathVerts D'.coe R'_sub (f' u') := by
            rw [hpath_fu']; exact Set.mem_insert_of_mem _ (self_mem_broomPathVerts _ _ z')
          have hz'_sub_fu' :
              broomPathVerts D'.coe R'_sub z' ⊆ broomPathVerts D'.coe R'_sub (f' u') := by
            rw [hpath_fu']; exact Set.subset_insert _ _
          have hz'_ne_f' : ∀ y' : S, z'.1 ≠ (f' y').1 := by
            intro y' heq_val
            have heq : z' = f' y' := Subtype.ext heq_val
            by_cases hyu : y' = u'
            · subst hyu; exact hBD'.isLoopless (f' u') (heq ▸ hzu')
            · exact hf'_prop.notMem_broomPathVerts_of_ne hu'_src hyu (heq ▸ hz'_in_fu')
          let f_fun : U → V := fun x ↦ if hx : x = l then z'.1 else (f' ⟨x, hx⟩).1
          let f : T.Copy D :=
            ⟨⟨f_fun, @fun a b hab ↦ by
                have hb : b ≠ l := fun heq ↦ hl_src a (heq ▸ hab)
                by_cases ha : a = l
                · subst ha
                  have hbu : b = u := hu_uniq b ⟨hb.symm, .inl hab⟩
                  subst hbu; simpa [f_fun, hu_ne_l] using D'.adj_sub hzu'
                · simp only [f_fun, ha, hb, ↓reduceDIte]
                  exact D'.adj_sub (f'.map_adj (Digraph.induce_adj.mpr hab))⟩,
             mkCopyInj z'.1 hz'_ne_f'⟩
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx_max
            have hx_ne : x ≠ l := fun heq ↦ hl_not_max (heq ▸ hx_max)
            have hx'_max : (⟨x, hx_ne⟩ : S) ∈ maxHeightSet T' :=
              (hmaxH'_iff ⟨x, hx_ne⟩).mpr ((hmaxH_iff x).mp hx_max)
            change f_fun x ∈ R; simp only [f_fun, hx_ne, ↓reduceDIte]
            exact hR'_R (hf'_prop.1 ⟨x, hx_ne⟩ hx'_max)
          · intro a ha b hb hab
            change Disjoint (broomPathVerts D R (f_fun a)) (broomPathVerts D R (f_fun b))
            by_cases hal : a = l <;> by_cases hbl : b = l
            · exact (hab (hal.trans hbl.symm)).elim
            · subst hal; simp only [f_fun, ↓reduceDIte, hbl]
              have hb_ne_u := src_ne_u' b hb hbl
              have hb' := (hsrc_other ⟨b, hbl⟩ hb_ne_u).mpr hb
              exact disj_pull z' (f' ⟨b, hbl⟩)
                ((hf'_prop.2.1 hu'_src hb' hb_ne_u.symm).mono_left hz'_sub_fu')
            · subst hbl; simp only [f_fun, ↓reduceDIte, hal]
              have ha_ne_u := src_ne_u' a ha hal
              have ha' := (hsrc_other ⟨a, hal⟩ ha_ne_u).mpr ha
              exact disj_pull (f' ⟨a, hal⟩) z'
                ((hf'_prop.2.1 ha' hu'_src ha_ne_u).mono_right hz'_sub_fu')
            · simp only [f_fun, hal, hbl, ↓reduceDIte]
              have ha' := (hsrc_other ⟨a, hal⟩ (src_ne_u' a ha hal)).mpr ha
              have hb' := (hsrc_other ⟨b, hbl⟩ (src_ne_u' b hb hbl)).mpr hb
              exact disj_pull _ _ (hf'_prop.2.1 ha' hb' (Subtype.coe_ne_coe.mp hab))
          · intro x hx y hy
            have hy_ne_l : y ≠ l := fun heq ↦ hy (heq ▸ hl_src)
            change f_fun y ∉ broomPathVerts D R (f_fun x)
            by_cases hxl : x = l
            · subst hxl; simp only [f_fun, ↓reduceDIte, hy_ne_l]; intro hmem
              obtain ⟨w, hw, heq_w⟩ := hpath_sub z' hmem
              have hwy : w = f' ⟨y, hy_ne_l⟩ := Subtype.ext heq_w
              rw [hwy] at hw
              by_cases hyu : (⟨y, hy_ne_l⟩ : S) = u'
              · rw [hyu] at hw; exact hfu'_not_z' hw
              · exact hf'_prop.notMem_broomPathVerts_of_ne hu'_src hyu (hz'_sub_fu' hw)
            · simp only [f_fun, hxl, hy_ne_l, ↓reduceDIte]
              have hx' := (hsrc_other ⟨x, hxl⟩ (src_ne_u' x hx hxl)).mpr hx
              have hyx_ne : (⟨y, hy_ne_l⟩ : S) ≠ ⟨x, hxl⟩ := fun heq ↦ by
                have hyx : y = x := Subtype.ext_iff.mp heq
                exact hy (hyx ▸ hx)
              intro hmem
              obtain ⟨w, hw, heq_w⟩ := hpath_sub (f' ⟨x, hxl⟩) hmem
              exact hf'_prop.notMem_broomPathVerts_of_ne hx' hyx_ne (Subtype.ext heq_w ▸ hw)
      · -- **Case 3** (`main.tex` L286–L291): `T.Adj u l` (`l` is an out-neighbor of `u`)!
        have hl_sink : T.IsSink l := by
          intro w hlw
          have hwu : w = u := hu_uniq w ⟨fun heq : l = w ↦ hT_loop l (heq ▸ hlw), .inl hlw⟩
          exact hTr.1 hul_dir (hwu ▸ hlw)
        have hl_not_src : l ∉ sourceSet T := fun hs ↦ hs u hul_dir
        have hsrc_eq : ∀ x' : S, x' ∈ sourceSet T' ↔ x'.1 ∈ sourceSet T := by
          intro x'
          refine ⟨fun hs' w hwx ↦ ?_, fun hs w' hw'x ↦ hs w'.1 (Digraph.induce_adj.mp hw'x)⟩
          have hwl : w ≠ l := fun heq ↦ hl_sink x'.1 (heq ▸ hwx)
          exact hs' ⟨w, hwl⟩ (Digraph.induce_adj.mpr hwx)
        -- Pick `v ∈ B` minimizing distance from `l` in `G_T` (`main.tex` L273)!
        let distFromL : U → ℕ := fun b ↦ (hTr.2.existsUnique_path l b).choose.length
        have hB_fin_ne : B.toFinset.Nonempty := ⟨b₀, Set.mem_toFinset.mpr ⟨hb₀_ne, hb₀_zero⟩⟩
        obtain ⟨v, hv_fin, hv_min⟩ := Finset.exists_min_image B.toFinset distFromL hB_fin_ne
        obtain ⟨hv_ne_l, hv_zero⟩ : v ≠ l ∧ h v = 0 := Set.mem_toFinset.mp hv_fin
        let q : G_T.Walk l v := (hTr.2.existsUnique_path l v).choose
        have hq : q.IsPath := (hTr.2.existsUnique_path l v).choose_spec.1
        have hq_internal : ∀ z ∈ q.support, z ≠ l → z ≠ v → z ∉ highInDegSet T := by
          intro z hz hzl hzv hz_high
          have hzB : z ∈ B.toFinset := Set.mem_toFinset.mpr ⟨hzl, hhigh_zero z hz_high⟩
          let p_lz : G_T.Walk l z := q.takeUntil z hz
          have hp_eq : p_lz = (hTr.2.existsUnique_path l z).choose :=
            (hTr.2.existsUnique_path l z).choose_spec.2 p_lz (hq.takeUntil hz)
          have hmin_z : q.length ≤ p_lz.length := by
            have := hv_min z hzB
            dsimp only [distFromL, q] at this ⊢
            rwa [← hp_eq] at this
          have hlen_sum : p_lz.length + (q.dropUntil z hz).length = q.length := by
            rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec q hz]
          have hdrop_pos : 0 < (q.dropUntil z hz).length := by
            cases q.dropUntil z hz with
            | nil => exact (hzv rfl).elim
            | cons _ _ => simp
          omega
        -- Strip `l` from the start of `q` to obtain `q' : u' ↝ v'` in `T'`!
        cases hq_cases : q with
        | nil => exact (hv_ne_l rfl).elim
        | @cons _ w _ h_lw q₀ =>
          have hwu : w = u := hu_uniq w h_lw
          subst w
          have hq_cons : (SimpleGraph.Walk.cons h_lw q₀).IsPath := hq_cases ▸ hq
          have hq₀ : q₀.IsPath := hq_cons.of_cons
          have hl_not_q₀ : l ∉ q₀.support :=
            ((SimpleGraph.Walk.cons_isPath_iff h_lw q₀).mp hq_cons).2
          have hall_q₀ : ∀ z ∈ q₀.support, z ≠ l := fun z hz heq ↦ hl_not_q₀ (heq ▸ hz)
          let v' : S := ⟨v, hv_ne_l⟩
          let q' := liftWalkInduce q₀ hu_ne_l hv_ne_l hall_q₀
          have hq'_map : q'.support.map Subtype.val = q₀.support :=
            support_map_liftWalkInduce q₀ hu_ne_l hv_ne_l hall_q₀
          have hq' : q'.IsPath := SimpleGraph.Walk.IsPath.mk'
            (List.Nodup.of_map Subtype.val (hq'_map ▸ hq₀.support_nodup))
          have hlow_q' : ∀ z' ∈ q'.support, z' ≠ v' → z' ∉ highInDegSet T' := by
            intro z' hz' hzv' hz'_high
            have hz'_in_q₀ : z'.1 ∈ q₀.support := hq'_map ▸ List.mem_map_of_mem hz'
            have hz'_in_q : z'.1 ∈ q.support :=
              hq_cases ▸ List.mem_cons_of_mem l hz'_in_q₀
            exact hq_internal z'.1 hz'_in_q z'.2 (Subtype.coe_ne_coe.mpr hzv')
              (hhigh'_sub z' hz'_high)
          obtain ⟨s', p₁, p₂', hlen_p⟩ := exists_valley_arrowWalks_of_isPath q' hq' hlow_q'
          have hhv_eq : h v'.1 = h s'.1 + (TauCeti.ArrowWalk.length p₁ : ℤ) := hh'.arrowWalk p₁
          have hhu_eq : h u'.1 = h s'.1 + (TauCeti.ArrowWalk.length p₂' : ℤ) := hh'.arrowWalk p₂'
          have hhl_eq : h l = h u'.1 + 1 := hh hul_dir
          have hl_nonpos : h l ≤ 0 := hh_nonpos l
          have hp₂_lt_p₁ : TauCeti.ArrowWalk.length p₂' + 1 ≤ TauCeti.ArrowWalk.length p₁ := by
            change h v = h s'.1 + (TauCeti.ArrowWalk.length p₁ : ℤ) at hhv_eq; omega
          have hq'_len_lt : q'.length < Fintype.card S := by
            have hcard_le : q'.support.toFinset.card ≤ Fintype.card S := Finset.card_le_univ _
            rw [List.toFinset_card_of_nodup hq'.support_nodup,
              SimpleGraph.Walk.length_support] at hcard_le
            omega
          have hp₁_pos : 1 ≤ TauCeti.ArrowWalk.length p₁ := by omega
          have hp₁_le_k : TauCeti.ArrowWalk.length p₁ ≤ k := by omega
          -- Push `p₁` and `p₂'` to `D'.coe` and use `k`-typedness (`main.tex` L288)!
          let Q₁ := mapArrowWalkCopy f' p₁
          let Q₂ := mapArrowWalkCopy f' p₂'
          have hQ₁_len : TauCeti.ArrowWalk.length Q₁ = TauCeti.ArrowWalk.length p₁ :=
            length_mapArrowWalkCopy f' p₁
          have hQ₂_len : TauCeti.ArrowWalk.length Q₂ = TauCeti.ArrowWalk.length p₂' :=
            length_mapArrowWalkCopy f' p₂'
          have hfv'_R' : f' v' ∈ R'_sub := hf'_prop.1 v' ((hmaxH'_iff v').mpr hv_zero)
          obtain ⟨a_typ, ha_typ⟩ := hTyp' (f' s')
          let idx : Fin k := ⟨TauCeti.ArrowWalk.length p₁ - 1, by omega⟩
          have hidx_succ : idx.1 + 1 = TauCeti.ArrowWalk.length p₁ := by dsimp [idx]; omega
          have ha_idx_true : a_typ idx = true :=
            (ha_typ idx (f' v') Q₁ (hQ₁_len.trans hidx_succ.symm)).mp hfv'_R'
          have hall_len_p₁_mem : ∀ (x_D : D'.verts)
              (W : TauCeti.ArrowWalk D'.coe.AdjHom (f' s') x_D),
              TauCeti.ArrowWalk.length W = TauCeti.ArrowWalk.length p₁ →
              x_D ∈ R'_sub := fun x_D W hW ↦
            (ha_typ idx x_D W (hW.trans hidx_succ.symm)).mpr ha_idx_true
          -- Show `f' u'` reaches `R'_sub` in `D'.coe` in length `≤ k` (`main.tex` L288)!
          let lenSet : Set ℕ :=
            {m : ℕ | ∃ r₀ ∈ R'_sub,
              ∃ Q : TauCeti.ArrowWalk D'.coe.AdjHom (f' u') r₀,
                TauCeti.ArrowWalk.length Q = m}
          have hlenSet_ne : lenSet.Nonempty := by
            obtain ⟨r₀, hr₀, ⟨Q₀⟩⟩ := hBD'.exists_arrowWalk_mem (f' u')
            exact ⟨TauCeti.ArrowWalk.length Q₀, r₀, hr₀, Q₀, rfl⟩
          obtain ⟨r₀, hr₀_R', Q, hQ_min⟩ := Nat.sInf_mem hlenSet_ne
          have hQ_le_k : TauCeti.ArrowWalk.length Q ≤ k := by
            by_contra hgt_k
            have hm_rem_le :
                TauCeti.ArrowWalk.length p₁ - TauCeti.ArrowWalk.length p₂' ≤
                  TauCeti.ArrowWalk.length Q := by omega
            obtain ⟨x_mid, Q_pre, hQ_pre_len⟩ := arrowWalk_split_prefix Q hm_rem_le
            let W_pre := appendArrowWalk Q₂ Q_pre
            have hW_pre_len : TauCeti.ArrowWalk.length W_pre = TauCeti.ArrowWalk.length p₁ := by
              rw [length_appendArrowWalk, hQ₂_len, hQ_pre_len]; omega
            have hx_mid_R' : x_mid ∈ R'_sub := hall_len_p₁_mem x_mid W_pre hW_pre_len
            have hle_sInf : sInf lenSet ≤ TauCeti.ArrowWalk.length Q_pre :=
              Nat.sInf_le ⟨x_mid, hx_mid_R', Q_pre, rfl⟩
            omega
          -- Apply Lemma 2.3 (`main.tex` L290) to get `D'.coe.outDegree (f' u') = d'`!
          have hout_fu' : D'.coe.outDegree (f' u') = d' :=
            hBD'.outDegree_eq_of_arrowWalk_le hr₀_R' Q hQ_le_k
          have hcardS_lt_d' : Fintype.card S < (D'.coe.outNeighborSet (f' u')).toFinset.card := by
            rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Digraph.outDegree_def, hout_fu']
            have hpow_ge1 : 1 ≤ (8 * k) ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
            have hk_lt_10 : k < 10 ^ (13 * k ^ 3 * (8 * k) ^ (n - 1)) := by
              have hmul : k ≤ 13 * k ^ 3 * (8 * k) ^ (n - 1) := by
                have hk_le_13 : k ≤ 13 * k ^ 3 := by
                  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk_pos
                  calc k ≤ 13 * k * 1 := by omega
                    _ ≤ 13 * k * k ^ 2 := Nat.mul_le_mul_left (13 * k) hk2
                    _ = 13 * k ^ 3 := by ring
                exact hk_le_13.trans (Nat.le_mul_of_pos_right _ hpow_ge1)
              exact (Nat.lt_pow_self (by norm_num : 1 < 10)).trans_le
                (Nat.pow_le_pow_right (by norm_num : 1 ≤ 10) hmul)
            omega
          let badOut : S → Finset D'.verts := fun y' ↦
            (D'.coe.outNeighborSet (f' u') ∩ broomPathVerts D'.coe R'_sub (f' y')).toFinset
          have hbadOut_le : (Finset.univ.biUnion badOut).card ≤ Fintype.card S := by
            calc (Finset.univ.biUnion badOut).card
                ≤ ∑ y' : S, (badOut y').card := Finset.card_biUnion_le
              _ ≤ ∑ _ : S, 1 := Finset.sum_le_sum fun y' _ ↦
                Finset.card_le_one.mpr fun a ha b hb ↦
                  outNeighbor_inter_broomPathVerts_subsingleton hBD' (f' u') (f' y')
                    (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
              _ = Fintype.card S := by simp
          have hsdiff_pos :
              0 < ((D'.coe.outNeighborSet (f' u')).toFinset \ Finset.univ.biUnion badOut).card := by
            have hs := Finset.le_card_sdiff (Finset.univ.biUnion badOut)
              (D'.coe.outNeighborSet (f' u')).toFinset
            omega
          obtain ⟨z', hz'_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
          obtain ⟨hz'_out, hz'_not_bad⟩ := Finset.mem_sdiff.mp hz'_sdiff
          have hfu'_z' : D'.coe.Adj (f' u') z' := Set.mem_toFinset.mp hz'_out
          have hz'_avoid : ∀ y' : S, z' ∉ broomPathVerts D'.coe R'_sub (f' y') := fun y' hmem ↦
            hz'_not_bad (Finset.mem_biUnion.mpr
              ⟨y', Finset.mem_univ y', Set.mem_toFinset.mpr ⟨hfu'_z', hmem⟩⟩)
          have hz'_ne_f' : ∀ y' : S, z'.1 ≠ (f' y').1 := fun y' heq_val ↦ by
            have heq : z' = f' y' := Subtype.ext heq_val
            subst heq
            exact hz'_avoid y' (self_mem_broomPathVerts _ _ _)
          let f_fun : U → V := fun x ↦ if hx : x = l then z'.1 else (f' ⟨x, hx⟩).1
          let f : T.Copy D :=
            ⟨⟨f_fun, @fun a b hab ↦ by
                have ha : a ≠ l := fun heq ↦ hl_sink b (heq ▸ hab)
                by_cases hb : b = l
                · subst hb
                  have hau : a = u := hu_uniq a ⟨ha.symm, .inr hab⟩
                  subst hau; simpa [f_fun, hu_ne_l] using D'.adj_sub hfu'_z'
                · simp only [f_fun, ha, hb, ↓reduceDIte]
                  exact D'.adj_sub (f'.map_adj (Digraph.induce_adj.mpr hab))⟩,
             mkCopyInj z'.1 hz'_ne_f'⟩
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx_max
            have hx0 : h x = 0 := (hmaxH_iff x).mp hx_max
            by_cases hxl : x = l
            · subst hxl
              have hp₂_succ_eq :
                  TauCeti.ArrowWalk.length p₂' + 1 = TauCeti.ArrowWalk.length p₁ := by
                change h v = h s'.1 + (TauCeti.ArrowWalk.length p₁ : ℤ) at hhv_eq; omega
              let W_z' : TauCeti.ArrowWalk D'.coe.AdjHom (f' s') z' :=
                TauCeti.ArrowWalk.cons Q₂ ⟨hfu'_z'⟩
              have hW_z'_len : TauCeti.ArrowWalk.length W_z' = TauCeti.ArrowWalk.length p₁ := by
                change TauCeti.ArrowWalk.length Q₂ + 1 = TauCeti.ArrowWalk.length p₁
                rw [hQ₂_len]; exact hp₂_succ_eq
              change f_fun x ∈ R; simp only [f_fun, ↓reduceDIte]
              exact hR'_R (hall_len_p₁_mem z' W_z' hW_z'_len)
            · have hx'_max : (⟨x, hxl⟩ : S) ∈ maxHeightSet T' := (hmaxH'_iff ⟨x, hxl⟩).mpr hx0
              change f_fun x ∈ R; simp only [f_fun, hxl, ↓reduceDIte]
              exact hR'_R (hf'_prop.1 ⟨x, hxl⟩ hx'_max)
          · intro a ha b hb hab
            have hal : a ≠ l := fun heq ↦ hl_not_src (heq ▸ ha)
            have hbl : b ≠ l := fun heq ↦ hl_not_src (heq ▸ hb)
            change Disjoint (broomPathVerts D R (f_fun a)) (broomPathVerts D R (f_fun b))
            simp only [f_fun, hal, hbl, ↓reduceDIte]
            exact disj_pull _ _ (hf'_prop.2.1 ((hsrc_eq ⟨a, hal⟩).mpr ha)
              ((hsrc_eq ⟨b, hbl⟩).mpr hb) (Subtype.coe_ne_coe.mp hab))
          · intro x hx y hy
            have hxl : x ≠ l := fun heq ↦ hl_not_src (heq ▸ hx)
            have hx' : (⟨x, hxl⟩ : S) ∈ sourceSet T' := (hsrc_eq ⟨x, hxl⟩).mpr hx
            change f_fun y ∉ broomPathVerts D R (f_fun x)
            by_cases hyl : y = l
            · subst hyl; simp only [f_fun, ↓reduceDIte, hxl]; intro hmem
              obtain ⟨w, hw, heq_w⟩ := hpath_sub (f' ⟨x, hxl⟩) hmem
              exact hz'_avoid ⟨x, hxl⟩ (Subtype.ext heq_w ▸ hw)
            · simp only [f_fun, hxl, hyl, ↓reduceDIte]
              have hyx_ne : (⟨y, hyl⟩ : S) ≠ ⟨x, hxl⟩ := fun heq ↦ by
                have hyx : y = x := Subtype.ext_iff.mp heq
                exact hy (hyx ▸ hx)
              intro hmem
              obtain ⟨w, hw, heq_w⟩ := hpath_sub (f' ⟨x, hxl⟩) hmem
              exact hf'_prop.notMem_broomPathVerts_of_ne hx' hyx_ne (Subtype.ext heq_w ▸ hw)

end KeyEmbeddingLemma

end Papers.arxiv_2505_21367
