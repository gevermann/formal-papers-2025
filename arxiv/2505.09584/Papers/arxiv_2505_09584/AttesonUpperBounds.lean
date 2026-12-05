module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09584.PhylogeneticTrees

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parent-Pointer Tree Constructions and Atteson's Safety-Radius Upper Bounds

This module provides a reusable parent-pointer tree engine (`parentGraph`, `isTree_parentGraph`,
`potWeight`, `parentGraph_pathDist_root`) and proves Atteson's safety-radius upper bounds on
rooted and unrooted binary phylogenetic trees (`tree_safety_radius_le_zero`,
`exists_binary_rootedPhyloTree_eq_treeMetric_not_sameTopology`, `tree_safety_radius_le_half`,
`unrooted_tree_safety_radius_le_half`, `equidistant_heightGap_safety_radius_le_half`,
`equidistant_branch_safety_radius_le_one`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_09584.parentGraph`, `Papers.arxiv_2505_09584.isTree_parentGraph`,
  `Papers.arxiv_2505_09584.potWeight`, `Papers.arxiv_2505_09584.parentGraph_pathDist_root`:
  parent-pointer tree graph construction and potential-weight path distances.
- `Papers.arxiv_2505_09584.exists_binary_rootedPhyloTree_eq_treeMetric_not_sameTopology`,
  `Papers.arxiv_2505_09584.tree_safety_radius_le_zero`,
  `Papers.arxiv_2505_09584.tree_safety_radius_le_half`: unrestricted binary rooted-tree
  non-identifiability and safety-radius upper bound `s ≤ 0`.
- `Papers.arxiv_2505_09584.unrooted_tree_safety_radius_le_half`: Atteson's `s ≤ 1 / 2` upper
  bound on binary unrooted phylogenetic trees for `4 ≤ p`.
- `Papers.arxiv_2505_09584.equidistant_heightGap_safety_radius_le_half`,
  `Papers.arxiv_2505_09584.equidistant_branch_safety_radius_le_one`: Atteson's upper bounds on
  equidistant binary rooted phylogenetic trees for `3 ≤ p`.

## Source correspondence

- Section 2.1 (`prototype.tex`, lines 223–244):
  `tree_safety_radius_le_half`, `unrooted_tree_safety_radius_le_half`,
  `equidistant_heightGap_safety_radius_le_half`, `equidistant_branch_safety_radius_le_one`.

## Formalization Notes

- Over unrestricted binary rooted trees ($p \ge 3$), distinct rooted topologies can induce the
  same leaf-to-leaf path metric (`exists_binary_rootedPhyloTree_eq_treeMetric_not_sameTopology`),
  forcing $s \le 0$ (`tree_safety_radius_le_zero`). Atteson's $1/2$ bound holds sharply on
  unrooted binary trees for $p \ge 4$ (`unrooted_tree_safety_radius_le_half`) and on equidistant
  binary rooted trees for $p \ge 3$ in cluster-gap units
  (`equidistant_heightGap_safety_radius_le_half`).
-/

public section

namespace Papers.arxiv_2505_09584

section ParentPointerEngine
variable {α : Type*}

/-- Undirected graph induced by a parent-pointer map `par` with root `r`. -/
def parentGraph (r : α) (par : α → α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ((u ≠ r ∧ par u = v) ∨ (v ≠ r ∧ par v = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `parentGraph r par` when `par` strictly decreases `rk`. -/
lemma parentGraph_adj_iff {r : α} {par : α → α} {rk : α → ℕ}
    (hrk : ∀ v : α, v ≠ r → rk (par v) < rk v) {u v : α} :
    (parentGraph r par).Adj u v ↔ (u ≠ r ∧ par u = v) ∨ (v ≠ r ∧ par v = u) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl; rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩ <;> · have hlt := hrk u hu; rw [hp] at hlt; omega

/-- Canonical path from the root `r` to any vertex `v` in `parentGraph r par`. -/
noncomputable def parentCanonWalk (r : α) (par : α → α) (rk : α → ℕ)
    (hrk : ∀ v : α, v ≠ r → rk (par v) < rk v) (v : α) :
    {w : (parentGraph r par).Walk r v // w.IsPath ∧ ∀ z ∈ w.support, rk z ≤ rk v} :=
  WellFounded.fix (C := fun x ↦
      {w : (parentGraph r par).Walk r x // w.IsPath ∧ ∀ z ∈ w.support, rk z ≤ rk x})
    (InvImage.wf rk wellFounded_lt)
    (fun x ih ↦ by
      classical
      exact if hx : x = r then
        ⟨hx ▸ .nil, by subst hx; simp, fun z hz ↦ by
          subst hx; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz; exact le_rfl⟩
      else
        let prev := ih (par x) (hrk x hx)
        have hadj : (parentGraph r par).Adj (par x) x :=
          (parentGraph_adj_iff hrk).mpr (Or.inr ⟨hx, rfl⟩)
        have hnot : x ∉ prev.1.support := fun hmem ↦
          Nat.lt_irrefl (rk (par x)) ((hrk x hx).trans_le (prev.2.2 x hmem))
        ⟨prev.1.concat hadj, prev.2.1.concat hnot hadj, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          exact hz.elim (fun hz' ↦ (prev.2.2 z hz').trans (hrk x hx).le) fun h ↦ h ▸ le_rfl⟩) v

/-- At the root `r`, `parentCanonWalk` is the empty walk. -/
lemma parentCanonWalk_eq_nil (r : α) (par : α → α) (rk : α → ℕ)
    (hrk : ∀ v : α, v ≠ r → rk (par v) < rk v) :
    (parentCanonWalk r par rk hrk r).1 = .nil := by
  rw [parentCanonWalk, WellFounded.fix_eq]; simp

/-- For `v ≠ r`, `parentCanonWalk` extends the canonical walk to `par v` by one step. -/
lemma parentCanonWalk_eq_concat (r : α) (par : α → α) (rk : α → ℕ)
    (hrk : ∀ v : α, v ≠ r → rk (par v) < rk v) {v : α} (hv : v ≠ r) :
    (parentCanonWalk r par rk hrk v).1 = (parentCanonWalk r par rk hrk (par v)).1.concat
      ((parentGraph_adj_iff hrk).mpr (Or.inr ⟨hv, rfl⟩)) := by
  rw [parentCanonWalk, WellFounded.fix_eq]; simp [hv, parentCanonWalk]

/-- Any `parentGraph` whose parent map strictly decreases a `ℕ`-valued rank is a tree. -/
lemma isTree_parentGraph (r : α) (par : α → α) (rk : α → ℕ)
    (hrk : ∀ v : α, v ≠ r → rk (par v) < rk v) : (parentGraph r par).IsTree := by
  classical
  have : Nonempty α := ⟨r⟩
  refine ⟨SimpleGraph.Connected.mk fun u v ↦
    ((parentCanonWalk r par rk hrk u).1.reverse.append
      (parentCanonWalk r par rk hrk v).1).reachable, fun u c hc ↦ ?_⟩
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image c.support.toFinset rk
    ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  have hm : m ∈ c.support := List.mem_toFinset.mp hmS
  let c' := c.rotate m hm; have hc' : c'.IsCycle := hc.rotate hm
  cases hc'_eq : c' with
  | nil => exact hc'.ne_nil hc'_eq
  | @cons _ x₁ _ hadj₁ q =>
    cases hq_rev : q.reverse with
    | nil => exact absurd rfl hadj₁.ne
    | @cons _ x₂ _ hadj₂ t =>
      have hx₁_supp : x₁ ∈ c.support := (c.mem_support_rotate_iff m hm).mp
        (by change x₁ ∈ c'.support; rw [hc'_eq]; simp)
      have hx₂_supp : x₂ ∈ c.support := (c.mem_support_rotate_iff m hm).mp (by
        change x₂ ∈ c'.support; rw [hc'_eq]; refine List.mem_cons_of_mem m ?_
        rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hq_rev]; simp)
      have hrk₁ := hmax x₁ (List.mem_toFinset.mpr hx₁_supp)
      have hrk₂ := hmax x₂ (List.mem_toFinset.mpr hx₂_supp)
      have hpar₁ : m ≠ r ∧ par m = x₁ :=
        ((parentGraph_adj_iff hrk).mp hadj₁).resolve_right fun ⟨hx₁, hp₁⟩ ↦ by
          have hlt := hrk x₁ hx₁; rw [hp₁] at hlt; omega
      have hpar₂ : m ≠ r ∧ par m = x₂ :=
        ((parentGraph_adj_iff hrk).mp hadj₂).resolve_right fun ⟨hx₂, hp₂⟩ ↦ by
          have hlt := hrk x₂ hx₂; rw [hp₂] at hlt; omega
      have hnod := hc'.edges_nodup
      rw [hc'_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnod
      have hx₂_edge : s(m, x₂) ∈ q.edges := by
        rw [← List.mem_reverse, ← SimpleGraph.Walk.edges_reverse, hq_rev]; simp
      have heq_edge : s(m, x₁) = s(m, x₂) := by rw [← hpar₁.2, ← hpar₂.2]
      exact hnod.1 (heq_edge ▸ hx₂_edge)

/-- Neighbor set of the root `r` in `parentGraph r par`. -/
lemma parentGraph_neighborSet_root {r : α} {par : α → α} {rk : α → ℕ}
    (hrk : ∀ v : α, v ≠ r → rk (par v) < rk v) :
    (parentGraph r par).neighborSet r = {v : α | v ≠ r ∧ par v = r} := by
  ext v; simp [SimpleGraph.mem_neighborSet, parentGraph_adj_iff hrk]

/-- Neighbor cardinality of a non-root vertex `u` in `parentGraph r par`. -/
lemma parentGraph_ncard_neighborSet_of_ne [Finite α] {r : α} {par : α → α} {rk : α → ℕ}
    (hrk : ∀ v : α, v ≠ r → rk (par v) < rk v) {u : α} (hu : u ≠ r) :
    ((parentGraph r par).neighborSet u).ncard = 1 + {v : α | v ≠ r ∧ par v = u}.ncard := by
  have hset : (parentGraph r par).neighborSet u = insert (par u) {v : α | v ≠ r ∧ par v = u} := by
    ext v; simp only [SimpleGraph.mem_neighborSet, parentGraph_adj_iff hrk, Set.mem_insert_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun ⟨_, h1⟩ ↦ Or.inl h1.symm) Or.inr,
      fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨hu, h1.symm⟩) Or.inr⟩
  rw [hset, Set.ncard_insert_of_notMem, add_comm]
  rintro ⟨hpar_ne, hpar_par⟩; have h1 := hrk u hu; have h2 := hrk (par u) hpar_ne
  rw [hpar_par] at h2; omega

/-- Edge weight `|d u - d v|` induced by a vertex potential `d : α → ℝ`. -/
def potWeight (d : α → ℝ) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun u v ↦ |d u - d v|, fun _ _ ↦ abs_sub_comm _ _⟩

/-- Evaluation of `potWeight` on a pair `s(u, v)`. -/
lemma potWeight_mk (d : α → ℝ) (u v : α) : potWeight d s(u, v) = |d u - d v| := by
  dsimp [potWeight]

/-- Non-negativity of potential edge weights. -/
lemma potWeight_nonneg (d : α → ℝ) (e : Sym2 α) : 0 ≤ potWeight d e := by
  induction e using Sym2.ind with | _ u v => exact abs_nonneg _

/-- Root-to-vertex path distance under a monotone vertex potential `d` equals `d v`. -/
lemma parentGraph_pathDist_root {r : α} {par : α → α} {rk : α → ℕ}
    (hrk : ∀ v : α, v ≠ r → rk (par v) < rk v) {d : α → ℝ} (hdr : d r = 0)
    (hd : ∀ v : α, v ≠ r → d (par v) ≤ d v) (v : α) :
    treePathDist (isTree_parentGraph r par rk hrk) (potWeight d) r v = d v := by
  let hT := isTree_parentGraph r par rk hrk
  have hmain : ∀ n : ℕ, ∀ x : α, rk x = n → treePathDist hT (potWeight d) r x = d x := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxn; by_cases hx : x = r
      · subst hx; simp [treePathDist_self, hdr]
      · have heq := (hT.uniquePath_eq_of_isPath (parentCanonWalk r par rk hrk x).2.1).symm
        have hmem_par : par x ∈ (hT.uniquePath r x).support := by
          rw [heq, parentCanonWalk_eq_concat r par rk hrk hx, SimpleGraph.Walk.support_concat,
            List.mem_append, List.mem_singleton]
          exact Or.inl (parentCanonWalk r par rk hrk (par x)).1.end_mem_support
        have hadj : (parentGraph r par).Adj (par x) x :=
          (parentGraph_adj_iff hrk).mpr (Or.inr ⟨hx, rfl⟩)
        have hstep : treePathDist hT (potWeight d) r x =
            treePathDist hT (potWeight d) r (par x) + |d (par x) - d x| := by
          rw [← treePathDist_add_of_mem_support hT (potWeight d) hmem_par,
            treePathDist_adj hT (potWeight d) hadj, potWeight_mk]
        have hprev := ih (rk (par x)) (hxn ▸ hrk x hx) (par x) rfl
        have hle := hd x hx; rw [hstep, hprev, abs_of_nonpos (by linarith)]; linarith
  exact hmain (rk v) v rfl

/-- Ancestor characterization in `parentGraph r par` via `parentCanonWalk`. -/
lemma parentGraph_isAncestor_iff {r : α} {par : α → α} {rk : α → ℕ}
    (hrk : ∀ v : α, v ≠ r → rk (par v) < rk v) (z v : α) :
    (isTree_parentGraph r par rk hrk).IsAncestor r z v ↔
      z ∈ (parentCanonWalk r par rk hrk v).1.support := by
  let hT := isTree_parentGraph r par rk hrk
  rw [SimpleGraph.IsTree.isAncestor_def,
    ← hT.uniquePath_eq_of_isPath (parentCanonWalk r par rk hrk v).2.1]

private lemma ncard_pair {a b : α} (hne : a ≠ b) : ({a, b} : Set α).ncard = 2 := by
  rw [Set.ncard_insert_of_notMem (by simpa using hne), Set.ncard_singleton]

end ParentPointerEngine

section SpineLeafEngine

private def slParNat (s : ℕ) (att : ℕ → ℕ) (v : ℕ) : ℕ := if v < s then v - 1 else att (v - s)
private def slRkNat (s v : ℕ) : ℕ := if v < s then v else s
private def slPar {s p : ℕ} (att : ℕ → ℕ) (hatt : ∀ i < p, att i < s) (v : Fin (s + p)) :
    Fin (s + p) :=
  ⟨slParNat s att v.1, by
    dsimp [slParNat]; split_ifs with h; · omega
    have := hatt (v.1 - s) (by omega); omega⟩
@[simp] private lemma slPar_val {s p : ℕ} (att : ℕ → ℕ) (hatt : ∀ i < p, att i < s)
    (v : Fin (s + p)) : (slPar att hatt v).1 = slParNat s att v.1 := rfl
private def slRk (s p : ℕ) (v : Fin (s + p)) : ℕ := slRkNat s v.1

private lemma sl_hrk {s p : ℕ} (hs : 1 ≤ s) {att : ℕ → ℕ} (hatt : ∀ i < p, att i < s)
    (v : Fin (s + p)) (hv : v ≠ ⟨0, by omega⟩) :
    slRk s p (slPar att hatt v) < slRk s p v := by
  have hv0 : v.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
  change slRkNat s (slParNat s att v.1) < slRkNat s v.1
  dsimp [slParNat, slRkNat]; split_ifs with h1 h2 h3
  · omega
  · omega
  · exact hatt (v.1 - s) (by omega)
  · exfalso; exact h3 (hatt (v.1 - s) (by omega))

private lemma sl_adj_leaf_iff {s p : ℕ} (hs : 1 ≤ s) {att : ℕ → ℕ}
    (hatt : ∀ i < p, att i < s) (i : Fin p) (w : Fin (s + p)) :
    (parentGraph ⟨0, by omega⟩ (slPar att hatt)).Adj ⟨s + i.1, by omega⟩ w ↔ w.1 = att i.1 := by
  rw [parentGraph_adj_iff (sl_hrk hs hatt)]
  have hne : (⟨s + i.1, by omega⟩ : Fin (s + p)) ≠ ⟨0, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  constructor
  · rintro (⟨_, hpar⟩ | ⟨_, hpar⟩)
    · have hval : slParNat s att (s + i.1) = w.1 := congrArg Fin.val hpar
      dsimp [slParNat] at hval; split_ifs at hval with h
      · omega
      · rw [Nat.add_sub_cancel_left] at hval; exact hval.symm
    · exfalso; have hval : slParNat s att w.1 = s + i.1 := congrArg Fin.val hpar
      dsimp [slParNat] at hval; split_ifs at hval with h
      · omega
      · have := hatt (w.1 - s) (by omega); omega
  · intro hw; refine Or.inl ⟨hne, Fin.ext ?_⟩
    change slParNat s att (s + i.1) = w.1; dsimp [slParNat]; split_ifs with h
    · omega
    · rw [Nat.add_sub_cancel_left]; exact hw.symm

private lemma sl_spine_adj_zero_one {s p : ℕ} (hs : 2 ≤ s) {att : ℕ → ℕ}
    (hatt : ∀ i < p, att i < s) :
    (parentGraph ⟨0, by omega⟩ (slPar att hatt)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      ∀ i : Fin p, (⟨s + i.1, by omega⟩ : Fin (s + p)) ∉
        (s((⟨0, by omega⟩ : Fin (s + p)), ⟨1, by omega⟩) : Sym2 (Fin (s + p))) := by
  refine ⟨(parentGraph_adj_iff (sl_hrk (by omega) hatt)).mpr (Or.inr
    ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
      Fin.ext (by change slParNat s att 1 = 0; dsimp [slParNat]; split_ifs <;> omega)⟩),
    fun i hmem ↦ ?_⟩
  rw [Sym2.mem_iff] at hmem; rcases hmem with h | h <;>
  · have := congrArg Fin.val h; dsimp at this; omega

private lemma sl_spine_edge_eq {s p : ℕ} (hs : 2 ≤ s) {att : ℕ → ℕ}
    (hatt : ∀ i < p, att i < s) {u v : Fin (s + p)}
    (hadj : (parentGraph ⟨0, by omega⟩ (slPar att hatt)).Adj u v)
    (hnoleaf : ∀ i : Fin p, (⟨s + i.1, by omega⟩ : Fin (s + p)) ∉ s(u, v)) :
    u.1 < s ∧ v.1 < s ∧ (u.1 = v.1 + 1 ∨ v.1 = u.1 + 1) := by
  have hu_lt : u.1 < s := by
    by_contra hge; exact hnoleaf ⟨u.1 - s, by omega⟩
      (by rw [Sym2.mem_iff]; left; exact Fin.ext (by dsimp; omega))
  have hv_lt : v.1 < s := by
    by_contra hge; exact hnoleaf ⟨v.1 - s, by omega⟩
      (by rw [Sym2.mem_iff]; right; exact Fin.ext (by dsimp; omega))
  refine ⟨hu_lt, hv_lt, ?_⟩
  rcases (parentGraph_adj_iff (sl_hrk (by omega) hatt)).mp hadj with ⟨hu0, hpu⟩ | ⟨hv0, hpv⟩
  · have hu0' : u.1 ≠ 0 := fun h ↦ hu0 (Fin.ext h)
    have hval : slParNat s att u.1 = v.1 := congrArg Fin.val hpu
    dsimp [slParNat] at hval; split_ifs at hval; omega
  · have hv0' : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
    have hval : slParNat s att v.1 = u.1 := congrArg Fin.val hpv
    dsimp [slParNat] at hval; split_ifs at hval; omega

private lemma sl_potWeight_spine_eq_one {s p : ℕ} (hs : 2 ≤ s) {att : ℕ → ℕ}
    (hatt : ∀ i < p, att i < s) {dNat : ℕ → ℝ} (hd_spine : ∀ k < s, dNat k = k)
    {e : Sym2 (Fin (s + p))} (hedg : e ∈ (parentGraph ⟨0, by omega⟩ (slPar att hatt)).edgeSet)
    (hnoleaf : ∀ i : Fin p, (⟨s + i.1, by omega⟩ : Fin (s + p)) ∉ e) :
    potWeight (fun x : Fin (s + p) ↦ dNat x.1) e = 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at hedg
    obtain ⟨hu_lt, hv_lt, hstep⟩ := sl_spine_edge_eq hs hatt hedg hnoleaf
    rw [potWeight_mk, hd_spine u.1 hu_lt, hd_spine v.1 hv_lt]
    rcases hstep with huv | hvu
    · rw [show (u.1 : ℝ) = (v.1 : ℝ) + 1 by exact_mod_cast huv]; ring_nf; exact abs_one
    · rw [show (v.1 : ℝ) = (u.1 : ℝ) + 1 by exact_mod_cast hvu,
        show (u.1 : ℝ) - ((u.1 : ℝ) + 1) = -1 by ring, abs_neg, abs_one]

private lemma sl_not_iso_of_att {s p : ℕ} (hs : 1 ≤ s) {att : ℕ → ℕ}
    (hatt : ∀ i < p, att i < s) {σ : Fin p ≃ Fin p} {a b : Fin p}
    (hab : att a.1 = att b.1) (hσ : att (σ a).1 ≠ att (σ b).1)
    (φ : parentGraph ⟨0, by omega⟩ (slPar att hatt) ≃g
      parentGraph ⟨0, by omega⟩ (slPar att hatt))
    (hφ : ∀ i : Fin p, φ ⟨s + i.1, by omega⟩ = ⟨s + (σ i).1, by omega⟩) : False := by
  let w : Fin (s + p) := ⟨att a.1, hatt a.1 a.2 |>.trans_le (Nat.le_add_right _ _)⟩
  have hadj_a := (sl_adj_leaf_iff hs hatt a w).mpr rfl
  have hadj_b := (sl_adj_leaf_iff hs hatt b w).mpr hab
  have h1 := φ.map_rel_iff.mpr hadj_a; rw [hφ a] at h1
  have h2 := φ.map_rel_iff.mpr hadj_b; rw [hφ b] at h2
  exact hσ (((sl_adj_leaf_iff hs hatt (σ a) (φ w)).mp h1).symm.trans
    ((sl_adj_leaf_iff hs hatt (σ b) (φ w)).mp h2))

private lemma sl_leaf_ncard {s p : ℕ} (hs : 1 ≤ s) {att : ℕ → ℕ} (hatt : ∀ i < p, att i < s)
    (i : Fin p) :
    ((parentGraph ⟨0, by omega⟩ (slPar att hatt)).neighborSet ⟨s + i.1, by omega⟩).ncard = 1 := by
  have hset : (parentGraph ⟨0, by omega⟩ (slPar att hatt)).neighborSet ⟨s + i.1, by omega⟩ =
      {⟨att i.1, by have := hatt i.1 i.2; omega⟩} := by
    ext w; simp [SimpleGraph.mem_neighborSet, sl_adj_leaf_iff hs hatt, Fin.ext_iff]
  rw [hset, Set.ncard_singleton]

private lemma sl_isAncestor_spine_iff {s p : ℕ} (hs : 1 ≤ s) {att : ℕ → ℕ}
    (hatt : ∀ i < p, att i < s) (z : Fin (s + p)) {k : ℕ} (hk : k < s) :
    (isTree_parentGraph ⟨0, by omega⟩ (slPar att hatt) (slRk s p)
      (sl_hrk hs hatt)).IsAncestor ⟨0, by omega⟩ z ⟨k, by omega⟩ ↔ z.1 ≤ k := by
  induction k with
  | zero =>
    rw [parentGraph_isAncestor_iff (sl_hrk hs hatt), parentCanonWalk_eq_nil]
    simp [Fin.ext_iff]
  | succ m ih =>
    have hne : (⟨m + 1, by omega⟩ : Fin (s + p)) ≠ ⟨0, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hpar : slPar att hatt ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ :=
      Fin.ext (by change slParNat s att (m + 1) = m; dsimp [slParNat]; split_ifs; omega)
    rw [parentGraph_isAncestor_iff (sl_hrk hs hatt),
      parentCanonWalk_eq_concat _ _ _ (sl_hrk hs hatt) hne,
      SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hpar,
      ← parentGraph_isAncestor_iff (sl_hrk hs hatt), ih (by omega), Fin.ext_iff]
    dsimp; omega

private lemma sl_pathDist_leaf_of_ne {s p : ℕ} (hs : 1 ≤ s) {att : ℕ → ℕ}
    (hatt : ∀ i < p, att i < s) {dNat : ℕ → ℝ} (hd0 : dNat 0 = 0)
    (hd : ∀ v : Fin (s + p), dNat (slParNat s att v.1) ≤ dNat v.1)
    {i j : Fin p} (hij : i ≠ j) :
    treePathDist (isTree_parentGraph ⟨0, by omega⟩ (slPar att hatt) (slRk s p) (sl_hrk hs hatt))
      (potWeight (fun x : Fin (s + p) ↦ dNat x.1)) ⟨s + i.1, by omega⟩ ⟨s + j.1, by omega⟩ =
      dNat (s + i.1) + dNat (s + j.1) - 2 * dNat (min (att i.1) (att j.1)) := by
  let hT := isTree_parentGraph ⟨0, by omega⟩ (slPar att hatt) (slRk s p) (sl_hrk hs hatt)
  let r : Fin (s + p) := ⟨0, by omega⟩
  let li : Fin (s + p) := ⟨s + i.1, by omega⟩
  let lj : Fin (s + p) := ⟨s + j.1, by omega⟩
  have hleaf_anc : ∀ (a : Fin p) (z : Fin (s + p)),
      hT.IsAncestor r z ⟨s + a.1, by omega⟩ ↔
        z = ⟨s + a.1, by omega⟩ ∨ z.1 ≤ att a.1 := fun a z ↦ by
    have hne : (⟨s + a.1, by omega⟩ : Fin (s + p)) ≠ r :=
      fun h ↦ by have := congrArg Fin.val h; dsimp [r] at this; omega
    have hpar : slPar att hatt ⟨s + a.1, by omega⟩ =
        ⟨att a.1, by have := hatt a.1 a.2; omega⟩ := by
      refine Fin.ext ?_; change slParNat s att (s + a.1) = att a.1
      dsimp [slParNat]; split_ifs with h
      · omega
      · rw [Nat.add_sub_cancel_left]
    rw [parentGraph_isAncestor_iff (sl_hrk hs hatt),
      parentCanonWalk_eq_concat _ _ _ (sl_hrk hs hatt) hne,
      SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hpar,
      ← parentGraph_isAncestor_iff (sl_hrk hs hatt),
      sl_isAncestor_spine_iff hs hatt z (hatt a.1 a.2), or_comm]
  have hk_lt : min (att i.1) (att j.1) < s := (min_le_left _ _).trans_lt (hatt i.1 i.2)
  have hlca_eq : treeLca hT r li lj = ⟨min (att i.1) (att j.1), by omega⟩ := by
    set m : Fin (s + p) := ⟨min (att i.1) (att j.1), by omega⟩
    have hm_lca : hT.IsAncestor r m (treeLca hT r li lj) :=
      (isAncestor_treeLca_iff hT r li lj m).mpr
        ⟨(hleaf_anc i m).mpr (Or.inr (min_le_left _ _)),
         (hleaf_anc j m).mpr (Or.inr (min_le_right _ _))⟩
    have hlca_m : hT.IsAncestor r (treeLca hT r li lj) m := by
      set l := treeLca hT r li lj
      have hli := (hleaf_anc i l).mp (treeLca_isAncestor_left hT r li lj)
      have hlj := (hleaf_anc j l).mp (treeLca_isAncestor_right hT r li lj)
      have hle : l.1 ≤ m.1 := by
        rcases hli with heq_i | hi'
        · rcases hlj with heq_j | hj'
          · exfalso; apply hij; ext
            have hval := congrArg Fin.val (heq_i.symm.trans heq_j)
            dsimp [li, lj] at hval; omega
          · have hval := congrArg Fin.val heq_i; dsimp [li] at hval
            have := hatt j.1 j.2; omega
        · rcases hlj with heq_j | hj'
          · have hval := congrArg Fin.val heq_j; dsimp [lj] at hval
            have := hatt i.1 i.2; omega
          · exact le_min hi' hj'
      exact (sl_isAncestor_spine_iff hs hatt l hk_lt).mpr hle
    exact hT.isAncestor_antisymm hlca_m hm_lca
  have hd_fin : ∀ v : Fin (s + p), v ≠ r → dNat (slPar att hatt v).1 ≤ dNat v.1 := fun v _ ↦ hd v
  rw [treePathDist_eq_add_sub_two_mul_treeLca hT _ r li lj, hlca_eq,
    parentGraph_pathDist_root (sl_hrk hs hatt) hd0 hd_fin,
    parentGraph_pathDist_root (sl_hrk hs hatt) hd0 hd_fin,
    parentGraph_pathDist_root (sl_hrk hs hatt) hd0 hd_fin]

end SpineLeafEngine

section CaterpillarConstructions
variable {p : ℕ}

private def eqAtt (p i : ℕ) : ℕ := min (p - 2) (p - 1 - i)
private lemma eqAtt_lt (hp : 3 ≤ p) : ∀ i < p, eqAtt p i < p - 1 :=
  fun _ _ ↦ by dsimp [eqAtt]; omega
private def eqDistNat (p v : ℕ) : ℝ := if v < p - 1 then (v : ℝ) else ((p - 1 : ℕ) : ℝ)
private lemma eqDistNat_mono (hp : 3 ≤ p) (v : Fin ((p - 1) + p)) :
    eqDistNat p (slParNat (p - 1) (eqAtt p) v.1) ≤ eqDistNat p v.1 := by
  dsimp [slParNat, eqDistNat, eqAtt]; split_ifs
  · exact Nat.cast_le.mpr (Nat.sub_le _ _)
  · omega
  · exact Nat.cast_le.mpr (by omega)
  · omega

private lemma eqCat_children_ncard (hp : 3 ≤ p) {v : Fin ((p - 1) + p)}
    (hv_lt : v.1 < p - 1) :
    {u : Fin ((p - 1) + p) | u ≠ ⟨0, by omega⟩ ∧
      slPar (eqAtt p) (eqAtt_lt hp) u = v}.ncard = 2 := by
  by_cases hlast : v.1 = p - 2
  · have hset : {u : Fin ((p - 1) + p) | u ≠ ⟨0, by omega⟩ ∧
        slPar (eqAtt p) (eqAtt_lt hp) u = v} = {⟨p - 1, by omega⟩, ⟨p, by omega⟩} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
        Fin.ext_iff, slPar_val]
      dsimp [slParNat, eqAtt]; split_ifs <;> omega
    rw [hset, ncard_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  · have hset : {u : Fin ((p - 1) + p) | u ≠ ⟨0, by omega⟩ ∧
        slPar (eqAtt p) (eqAtt_lt hp) u = v} =
        {⟨v.1 + 1, by omega⟩, ⟨2 * p - 2 - v.1, by omega⟩} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
        Fin.ext_iff, slPar_val]
      dsimp [slParNat, eqAtt]; split_ifs <;> omega
    rw [hset, ncard_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]

private noncomputable abbrev equidistantCaterpillar (hp : 3 ≤ p) : RootedPhyloTree p :=
  { numVertices := (p - 1) + p
    graph := parentGraph ⟨0, by omega⟩ (slPar (eqAtt p) (eqAtt_lt hp))
    isTree := isTree_parentGraph ⟨0, by omega⟩ (slPar (eqAtt p) (eqAtt_lt hp))
      (slRk (p - 1) p) (sl_hrk (by omega) (eqAtt_lt hp))
    root := ⟨0, by omega⟩
    leaf := ⟨fun i ↦ ⟨(p - 1) + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
    root_not_leaf := by
      rintro ⟨i, hi⟩
      have hval : (⟨(p - 1) + i.1, by omega⟩ : Fin ((p - 1) + p)).1 =
          (⟨0, by omega⟩ : Fin ((p - 1) + p)).1 := congrArg Fin.val hi
      dsimp at hval; omega
    ncard_neighborSet_leaf := fun i ↦ sl_leaf_ncard (by omega) (eqAtt_lt hp) i
    two_le_ncard_neighborSet_root := fun _ ↦ by
      rw [parentGraph_neighborSet_root (sl_hrk (by omega) (eqAtt_lt hp)),
        eqCat_children_ncard hp (v := ⟨0, by omega⟩) (by dsimp; omega)]
    three_le_ncard_neighborSet_internal := fun v hv hleaf ↦ by
      have hv_lt : v.1 < p - 1 := by
        by_contra hge
        have hv_isLt : v.1 < (p - 1) + p := v.isLt
        exact hleaf ⟨⟨v.1 - (p - 1), by omega⟩, Fin.ext (by
          change (p - 1) + (v.1 - (p - 1)) = v.1; omega)⟩
      rw [parentGraph_ncard_neighborSet_of_ne (sl_hrk (by omega) (eqAtt_lt hp)) hv,
        eqCat_children_ncard hp hv_lt]
    edgeWeight := potWeight (fun x ↦ eqDistNat p x.1)
    edgeWeight_nonneg := fun e _ ↦ potWeight_nonneg _ e }

private lemma equidistantCaterpillar_isBinary (hp : 3 ≤ p) :
    (equidistantCaterpillar hp).IsBinary := by
  refine ⟨?_, fun v hv hleaf ↦ ?_⟩
  · rw [parentGraph_neighborSet_root (sl_hrk (by omega) (eqAtt_lt hp)),
      eqCat_children_ncard hp (v := ⟨0, by omega⟩) (by dsimp; omega)]
  · have hv_lt : v.1 < p - 1 := by
      by_contra hge
      have hv_isLt : v.1 < (p - 1) + p := v.isLt
      exact hleaf ⟨⟨v.1 - (p - 1), by omega⟩, Fin.ext (by
        change (p - 1) + (v.1 - (p - 1)) = v.1; omega)⟩
    rw [parentGraph_ncard_neighborSet_of_ne (sl_hrk (by omega) (eqAtt_lt hp)) hv,
      eqCat_children_ncard hp hv_lt]

private lemma equidistantCaterpillar_isEquidistant (hp : 3 ≤ p) :
    (equidistantCaterpillar hp).IsEquidistant := by
  refine ⟨((p - 1 : ℕ) : ℝ), fun i ↦ ?_⟩
  have hd0 : eqDistNat p 0 = 0 := by dsimp [eqDistNat]; split_ifs <;> [simp; omega]
  change treePathDist _ (potWeight (fun x : Fin ((p - 1) + p) ↦ eqDistNat p x.1))
    ⟨0, by omega⟩ ⟨(p - 1) + i.1, by omega⟩ = _
  rw [parentGraph_pathDist_root (sl_hrk (by omega) (eqAtt_lt hp)) hd0
    (fun v _ ↦ eqDistNat_mono hp v)]
  dsimp [eqDistNat]; split_ifs with h
  · exfalso; exact absurd h (by omega)
  · rfl

private lemma equidistantCaterpillar_minInternalEdgeWeight (hp : 3 ≤ p) :
    (equidistantCaterpillar hp).minInternalEdgeWeight = 1 := by
  have he₀ : s((⟨0, by omega⟩ : Fin ((p - 1) + p)), ⟨1, by omega⟩) ∈
      (equidistantCaterpillar hp).internalEdges := sl_spine_adj_zero_one (by omega) (eqAtt_lt hp)
  obtain ⟨e, ⟨hedg, hnoleaf⟩, heq⟩ :=
    (equidistantCaterpillar hp).exists_mem_internalEdges_eq_minInternalEdgeWeight ⟨_, he₀⟩
  rw [← heq]
  exact sl_potWeight_spine_eq_one (by omega) (eqAtt_lt hp)
    (fun k hk ↦ by dsimp [eqDistNat]; split_ifs; rfl) hedg hnoleaf

private lemma equidistantCaterpillar_treeMetric_of_ne (hp : 3 ≤ p) {i j : Fin p} (hij : i ≠ j) :
    (equidistantCaterpillar hp).treeMetric i j = 2 * (max 1 (max i.1 j.1) : ℕ) := by
  have hd0 : eqDistNat p 0 = 0 := by dsimp [eqDistNat]; split_ifs <;> [simp; omega]
  change treePathDist _ (potWeight (fun x : Fin ((p - 1) + p) ↦ eqDistNat p x.1))
    ⟨(p - 1) + i.1, by omega⟩ ⟨(p - 1) + j.1, by omega⟩ = _
  rw [sl_pathDist_leaf_of_ne (by omega) (eqAtt_lt hp) hd0 (eqDistNat_mono hp) hij]
  have hm_lt : min (eqAtt p i.1) (eqAtt p j.1) < p - 1 := by dsimp [eqAtt]; omega
  dsimp [eqDistNat]; split_ifs with h1 h2 h3
  · exfalso; exact absurd h1 (by omega)
  · exfalso; exact absurd h2 (by omega)
  · exfalso; exact absurd h3 (by omega)
  · have hnat : (p - 1) - min (eqAtt p i.1) (eqAtt p j.1) = max 1 (max i.1 j.1) := by
      dsimp [eqAtt]; omega
    have hcast : ((p - 1 : ℕ) : ℝ) - ((min (eqAtt p i.1) (eqAtt p j.1) : ℕ) : ℝ) =
        ((max 1 (max i.1 j.1) : ℕ) : ℝ) := by rw [← Nat.cast_sub (by omega), hnat]
    linarith

private noncomputable abbrev relabelRootedPhyloTree (T : RootedPhyloTree p) (σ : Fin p ≃ Fin p)
    (w : Sym2 (Fin T.numVertices) → ℝ) (hw : ∀ e ∈ T.graph.edgeSet, 0 ≤ w e) :
    RootedPhyloTree p :=
  { numVertices := T.numVertices
    graph := T.graph
    isTree := T.isTree
    root := T.root
    leaf := σ.toEmbedding.trans T.leaf
    root_not_leaf := by rintro ⟨i, hi⟩; exact T.root_not_leaf ⟨σ i, hi⟩
    ncard_neighborSet_leaf := fun i ↦ T.ncard_neighborSet_leaf (σ i)
    two_le_ncard_neighborSet_root := T.two_le_ncard_neighborSet_root
    three_le_ncard_neighborSet_internal := fun v hv hleaf ↦
      T.three_le_ncard_neighborSet_internal v hv fun ⟨i, hi⟩ ↦
        hleaf ⟨σ.symm i, by change T.leaf (σ (σ.symm i)) = v; rw [σ.apply_symm_apply]; exact hi⟩
    edgeWeight := w
    edgeWeight_nonneg := hw }

private lemma relabelRootedPhyloTree_internalEdges (T : RootedPhyloTree p) (σ : Fin p ≃ Fin p)
    (w hw) : (relabelRootedPhyloTree T σ w hw).internalEdges = T.internalEdges := by
  ext e; change (e ∈ T.graph.edgeSet ∧ ∀ i, T.leaf (σ i) ∉ e) ↔
    e ∈ T.graph.edgeSet ∧ ∀ i, T.leaf i ∉ e
  exact ⟨fun ⟨he, h⟩ ↦ ⟨he, fun i ↦ by simpa using h (σ.symm i)⟩,
    fun ⟨he, h⟩ ↦ ⟨he, fun i ↦ h (σ i)⟩⟩

private lemma relabelRootedPhyloTree_isBinary {T : RootedPhyloTree p} (hT : T.IsBinary)
    (σ : Fin p ≃ Fin p) (w hw) : (relabelRootedPhyloTree T σ w hw).IsBinary :=
  ⟨hT.1, fun v hv hleaf ↦ hT.2 v hv fun ⟨i, hi⟩ ↦
    hleaf ⟨σ.symm i, by change T.leaf (σ (σ.symm i)) = v; rw [σ.apply_symm_apply]; exact hi⟩⟩

private noncomputable def midpointMatrix (D₁ D₂ : DissimilarityMatrix p) :
    DissimilarityMatrix p where
  entry i j := (D₁ i j + D₂ i j) / 2
  nonneg i j := by linarith [D₁.apply_nonneg i j, D₂.apply_nonneg i j]
  diag_zero i := by simp
  symm i j := by rw [D₁.apply_symm i j, D₂.apply_symm i j]

private lemma linfDist_midpointMatrix_left (D₁ D₂ : DissimilarityMatrix p) :
    linfDist D₁ (midpointMatrix D₁ D₂) ≤ linfDist D₁ D₂ / 2 := by
  rw [linfDist_le_iff (div_nonneg (linfDist_nonneg D₁ D₂) (by norm_num))]; intro i j
  have h : D₁ i j - (midpointMatrix D₁ D₂) i j = (D₁ i j - D₂ i j) / 2 := by
    change D₁ i j - (D₁ i j + D₂ i j) / 2 = _; ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_sub_le_linfDist D₁ D₂ i j) (by norm_num)

private lemma linfDist_midpointMatrix_right (D₁ D₂ : DissimilarityMatrix p) :
    linfDist D₂ (midpointMatrix D₁ D₂) ≤ linfDist D₁ D₂ / 2 := by
  have heq : midpointMatrix D₁ D₂ = midpointMatrix D₂ D₁ := by
    ext i j; change (D₁ i j + D₂ i j) / 2 = (D₂ i j + D₁ i j) / 2; ring
  rw [heq, linfDist_comm D₁ D₂]; exact linfDist_midpointMatrix_left D₂ D₁

private lemma swap_one_two_cases (hp : 3 ≤ p) (a : Fin p) :
    (a.1 = 1 ∧ ((Equiv.swap (⟨1, by omega⟩ : Fin p) ⟨2, by omega⟩) a).1 = 2) ∨
    (a.1 = 2 ∧ ((Equiv.swap (⟨1, by omega⟩ : Fin p) ⟨2, by omega⟩) a).1 = 1) ∨
    (a.1 ≠ 1 ∧ a.1 ≠ 2 ∧ ((Equiv.swap (⟨1, by omega⟩ : Fin p) ⟨2, by omega⟩) a).1 = a.1) := by
  by_cases ha1 : a = ⟨1, by omega⟩; · subst ha1; exact Or.inl ⟨rfl, by simp⟩
  by_cases ha2 : a = ⟨2, by omega⟩; · subst ha2; exact Or.inr (Or.inl ⟨rfl, by simp⟩)
  exact Or.inr (Or.inr ⟨fun h ↦ ha1 (Fin.ext h), fun h ↦ ha2 (Fin.ext h),
    by rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]⟩)

private lemma not_sameTopology_equidistantCaterpillar_swap (hp : 3 ≤ p) :
    ¬ SameTopology (equidistantCaterpillar hp)
      (relabelRootedPhyloTree (equidistantCaterpillar hp) (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩)
        (equidistantCaterpillar hp).edgeWeight (equidistantCaterpillar hp).edgeWeight_nonneg) := by
  rintro ⟨φ, hφ⟩
  let σ : Fin p ≃ Fin p := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hs0 : (σ ⟨0, by omega⟩).1 = 0 := by
    rw [Equiv.swap_apply_of_ne_of_ne (by intro hc; simp [Fin.ext_iff] at hc)
      (by intro hc; simp [Fin.ext_iff] at hc)]
  have hs1 : (σ ⟨1, by omega⟩).1 = 2 := by
    have h := Equiv.swap_apply_left (⟨1, by omega⟩ : Fin p) ⟨2, by omega⟩; exact congrArg Fin.val h
  exact sl_not_iso_of_att (by omega) (eqAtt_lt hp) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (by dsimp [eqAtt]; omega) (by rw [hs0, hs1]; dsimp [eqAtt]; omega) φ hφ

private lemma linfDist_equidistantCaterpillar_swap (hp : 3 ≤ p) :
    linfDist (equidistantCaterpillar hp).treeMetric
      (relabelRootedPhyloTree (equidistantCaterpillar hp) (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩)
        (equidistantCaterpillar hp).edgeWeight
        (equidistantCaterpillar hp).edgeWeight_nonneg).treeMetric ≤ 2 := by
  let σ : Fin p ≃ Fin p := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  rw [linfDist_le_iff (by norm_num)]; intro i j
  change |(equidistantCaterpillar hp).treeMetric i j -
    (equidistantCaterpillar hp).treeMetric (σ i) (σ j)| ≤ 2
  by_cases hij : i = j; · subst hij; simp
  rw [equidistantCaterpillar_treeMetric_of_ne hp hij,
    equidistantCaterpillar_treeMetric_of_ne hp (fun h ↦ hij (σ.injective h))]
  have hdiff : ((max 1 (max i.1 j.1) : ℕ) : ℤ) - ((max 1 (max (σ i).1 (σ j).1) : ℕ) : ℤ) ∈
      Set.Icc (-1 : ℤ) 1 := by
    rcases swap_one_two_cases hp i with ⟨hi, hsi⟩ | ⟨hi, hsi⟩ | ⟨hi1, hi2, hsi⟩ <;>
      rcases swap_one_two_cases hp j with ⟨hj, hsj⟩ | ⟨hj, hsj⟩ | ⟨hj1, hj2, hsj⟩ <;>
      (change (σ i).1 = _ at hsi; change (σ j).1 = _ at hsj; rw [hsi, hsj];
       simp only [Set.mem_Icc]; omega)
  have h1 : (-1 : ℝ) ≤ ((max 1 (max i.1 j.1) : ℕ) : ℝ) -
      ((max 1 (max (σ i).1 (σ j).1) : ℕ) : ℝ) := by exact_mod_cast hdiff.1
  have h2 : ((max 1 (max i.1 j.1) : ℕ) : ℝ) -
      ((max 1 (max (σ i).1 (σ j).1) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hdiff.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def altDistNat (p v : ℕ) : ℝ :=
  if v = 0 then 0
  else if v < p - 1 then (v : ℝ) - 1 / 2
  else if v = 2 * p - 2 then ((max 1 (p - 2) : ℕ) : ℝ) - 1 / 2
  else if v = 2 * p - 3 then (p : ℝ) + 1 / 2
  else ((p - 1 : ℕ) : ℝ) - 1 / 2

private lemma altDistNat_mono (hp : 3 ≤ p) (v : Fin ((p - 1) + p)) :
    altDistNat p (slParNat (p - 1) (eqAtt p) v.1) ≤ altDistNat p v.1 := by
  by_cases hv0 : v.1 = 0
  · rw [hv0]; dsimp [slParNat, altDistNat]; split_ifs <;> first | exact le_rfl | omega
  by_cases hv_lt : v.1 < p - 1
  · rw [show slParNat (p - 1) (eqAtt p) v.1 = v.1 - 1 by dsimp [slParNat]; split_ifs; rfl]
    have hsub_lt : v.1 - 1 < p - 1 := by omega
    have hrhs : altDistNat p v.1 = (v.1 : ℝ) - 1 / 2 := by
      dsimp [altDistNat]; split_ifs; rfl
    rw [hrhs]
    by_cases hv1 : v.1 - 1 = 0
    · have hlhs : altDistNat p (v.1 - 1) = 0 := by
        dsimp [altDistNat]; split_ifs; rfl
      have hc1 : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ v.1)
      rw [hlhs]; linarith
    · have hlhs : altDistNat p (v.1 - 1) = ((v.1 - 1 : ℕ) : ℝ) - 1 / 2 := by
        dsimp [altDistNat]; split_ifs; rfl
      have hc2 : ((v.1 - 1 : ℕ) : ℝ) ≤ (v.1 : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      rw [hlhs]; linarith
  · have hpar : slParNat (p - 1) (eqAtt p) v.1 = eqAtt p (v.1 - (p - 1)) := by
      dsimp [slParNat]; split_ifs; rfl
    rw [hpar]
    by_cases hv_top : v.1 = 2 * p - 2
    · rw [show eqAtt p (v.1 - (p - 1)) = 0 by dsimp [eqAtt]; omega]
      have hc : (1 : ℝ) ≤ ((max 1 (p - 2) : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 (p - 2)
      dsimp [altDistNat]; split_ifs; linarith
    · by_cases hv_sec : v.1 = 2 * p - 3
      · rw [show eqAtt p (v.1 - (p - 1)) = 1 by dsimp [eqAtt]; omega]
        have hc : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        dsimp [altDistNat]; split_ifs <;> first | omega | linarith
      · have hatt_lt : eqAtt p (v.1 - (p - 1)) < p - 1 := by dsimp [eqAtt]; omega
        have hc := Nat.cast_le (α := ℝ).mpr hatt_lt.le
        have hc0 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
        dsimp [altDistNat]; split_ifs <;> first | omega | linarith

private noncomputable abbrev nonEquidistantDuplicate (hp : 3 ≤ p) : RootedPhyloTree p :=
  relabelRootedPhyloTree (equidistantCaterpillar hp)
    (Equiv.swap ⟨p - 1, by omega⟩ ⟨p - 2, by omega⟩)
    (potWeight (fun x ↦ altDistNat p x.1)) (fun e _ ↦ potWeight_nonneg _ e)

private lemma nonEquidistantDuplicate_minInternalEdgeWeight_pos (hp : 3 ≤ p) :
    0 < (nonEquidistantDuplicate hp).minInternalEdgeWeight := by
  have hint := relabelRootedPhyloTree_internalEdges (equidistantCaterpillar hp)
    (Equiv.swap ⟨p - 1, by omega⟩ ⟨p - 2, by omega⟩)
    (potWeight (fun x ↦ altDistNat p x.1)) (fun e _ ↦ potWeight_nonneg _ e)
  have he₀ : s((⟨0, by omega⟩ : Fin ((p - 1) + p)), ⟨1, by omega⟩) ∈
      (nonEquidistantDuplicate hp).internalEdges := by
    rw [hint]; exact sl_spine_adj_zero_one (by omega) (eqAtt_lt hp)
  obtain ⟨e, he, heq⟩ :=
    (nonEquidistantDuplicate hp).exists_mem_internalEdges_eq_minInternalEdgeWeight ⟨_, he₀⟩
  rw [← heq]; rw [hint] at he; rcases he with ⟨hedg, hnoleaf⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at hedg
    obtain ⟨hu_lt, hv_lt, _⟩ := sl_spine_edge_eq (by omega) (eqAtt_lt hp) hedg hnoleaf
    change 0 < potWeight (fun x : Fin ((p - 1) + p) ↦ altDistNat p x.1) s(u, v)
    rw [potWeight_mk, abs_pos, sub_ne_zero]; intro hd_eq
    have huv_ne : u.1 ≠ v.1 := fun h ↦ hedg.ne (Fin.ext h)
    dsimp [altDistNat] at hd_eq; split_ifs at hd_eq with hu0 hv0 hv0'
    · omega
    · have : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ v.1)
      linarith
    · have : (1 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ u.1)
      linarith
    · have : (u.1 : ℝ) ≠ (v.1 : ℝ) := fun hc ↦ huv_ne (Nat.cast_injective hc)
      exact this (by linarith)

private lemma nonEquidistantDuplicate_treeMetric_eq (hp : 3 ≤ p) :
    (nonEquidistantDuplicate hp).treeMetric = (equidistantCaterpillar hp).treeMetric := by
  have hlt_eq : ∀ i j : Fin p, i.1 < j.1 →
      (nonEquidistantDuplicate hp).treeMetric i j =
        (equidistantCaterpillar hp).treeMetric i j := fun i j hij_lt ↦ by
    have hij : i ≠ j := fun h ↦ by rw [h] at hij_lt; exact Nat.lt_irrefl _ hij_lt
    rw [equidistantCaterpillar_treeMetric_of_ne hp hij]
    let σ : Fin p ≃ Fin p := Equiv.swap ⟨p - 1, by omega⟩ ⟨p - 2, by omega⟩
    change treePathDist _ (potWeight (fun x : Fin ((p - 1) + p) ↦ altDistNat p x.1))
      ⟨(p - 1) + (σ i).1, by omega⟩ ⟨(p - 1) + (σ j).1, by omega⟩ = _
    rw [sl_pathDist_leaf_of_ne (by omega) (eqAtt_lt hp) (by simp [altDistNat])
      (altDistNat_mono hp) (fun h ↦ hij (σ.injective h))]
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm2_eval : ∀ q : ℕ, 4 ≤ q → ((max 1 (q - 2) : ℕ) : ℝ) = (q : ℝ) - 2 := fun q hq ↦ by
      rw [show max 1 (q - 2) = q - 2 by omega, Nat.cast_sub (by omega)]; norm_num
    by_cases hj_top : j.1 = p - 1
    · have hj' : j = ⟨p - 1, by omega⟩ := Fin.ext hj_top
      have hsj : (σ j).1 = p - 2 := by rw [hj']; simp [σ]
      by_cases hi_sec : i.1 = p - 2
      · have hi' : i = ⟨p - 2, by omega⟩ := Fin.ext hi_sec
        have hsi : (σ i).1 = p - 1 := by rw [hi']; simp [σ]
        rw [hsi, hsj, show min (eqAtt p (p - 1)) (eqAtt p (p - 2)) = 0 by dsimp [eqAtt]; omega,
          show max 1 (max i.1 j.1) = p - 1 by omega, hp1]
        by_cases hp3 : p = 3; · subst hp3; norm_num [altDistNat]
        have h4 : 4 ≤ p := by omega
        dsimp [altDistNat]; split_ifs <;> first | omega | (rw [hm2_eval p h4]; linarith)
      · have hsi : (σ i).1 = i.1 := by
          rw [Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h ↦ hi_sec (congrArg Fin.val h))]
        rw [hsi, hsj, show min (eqAtt p i.1) (eqAtt p (p - 2)) = 1 by dsimp [eqAtt]; omega,
          show max 1 (max i.1 j.1) = p - 1 by omega, hp1]
        dsimp [altDistNat]; split_ifs <;> first | omega | (norm_num; linarith)
    · have hsi : (σ i).1 = i.1 := by
        rw [Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      by_cases hj_sec : j.1 = p - 2
      · have hj' : j = ⟨p - 2, by omega⟩ := Fin.ext hj_sec
        have hsj : (σ j).1 = p - 1 := by rw [hj']; simp [σ]
        rw [hsi, hsj, show min (eqAtt p i.1) (eqAtt p (p - 1)) = 0 by dsimp [eqAtt]; omega,
          show max 1 (max i.1 j.1) = max 1 (p - 2) by omega]
        by_cases hp3 : p = 3; · subst hp3; rw [show i.1 = 0 by omega]; norm_num [altDistNat]
        have h4 : 4 ≤ p := by omega
        have hm2 := hm2_eval p h4
        dsimp [altDistNat]
        split_ifs <;> first | omega | (rw [hm2, hp1]; linarith)
      · have hsj : (σ j).1 = j.1 := by
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hj_top (congrArg Fin.val h))
            (fun h ↦ hj_sec (congrArg Fin.val h))]
        rw [hsi, hsj]; set m := min (eqAtt p i.1) (eqAtt p j.1)
        have hm_pos : 1 ≤ m := by dsimp [m, eqAtt]; omega
        have hm_lt : m < p - 1 := by dsimp [m, eqAtt]; omega
        have hcast : ((p - 1 : ℕ) : ℝ) - (m : ℝ) = ((max 1 (max i.1 j.1) : ℕ) : ℝ) := by
          rw [← Nat.cast_sub hm_lt.le, show (p - 1) - m = max 1 (max i.1 j.1) by
            dsimp [m, eqAtt]; omega]
        dsimp [altDistNat]; split_ifs <;> first | omega | linarith
  ext i j; rcases lt_trichotomy i.1 j.1 with hij | heq | hji
  · exact hlt_eq i j hij
  · rw [Fin.ext heq]; simp
  · rw [(nonEquidistantDuplicate hp).treeMetric.apply_symm i j,
      (equidistantCaterpillar hp).treeMetric.apply_symm i j, hlt_eq j i hji]

private lemma not_sameTopology_equidistant_nonEquidistantDuplicate (hp : 3 ≤ p) :
    ¬ SameTopology (equidistantCaterpillar hp) (nonEquidistantDuplicate hp) := by
  rintro ⟨φ, hφ⟩
  let T₁ := equidistantCaterpillar hp; let T₂ := nonEquidistantDuplicate hp
  let σ : Fin p ≃ Fin p := Equiv.swap ⟨p - 1, by omega⟩ ⟨p - 2, by omega⟩
  have hroot : φ T₁.root = T₂.root :=
    SameTopology.map_root_of_isBinary (equidistantCaterpillar_isBinary hp)
      (relabelRootedPhyloTree_isBinary (equidistantCaterpillar_isBinary hp) _ _ _) φ
  have hadj₁ : T₁.graph.Adj (T₁.leaf ⟨p - 1, by omega⟩) T₁.root :=
    (sl_adj_leaf_iff (by omega) (eqAtt_lt hp) ⟨p - 1, by omega⟩ T₁.root).mpr
      (by dsimp [eqAtt, T₁]; omega)
  have hadj₂ : T₂.graph.Adj (T₂.leaf ⟨p - 1, by omega⟩) T₂.root := by
    have h := φ.map_rel_iff.mpr hadj₁; rwa [hroot, hφ] at h
  have hswap : σ ⟨p - 1, by omega⟩ = ⟨p - 2, by omega⟩ := Equiv.swap_apply_left _ _
  change T₁.graph.Adj (T₁.leaf (σ ⟨p - 1, by omega⟩)) T₁.root at hadj₂; rw [hswap] at hadj₂
  have h := (sl_adj_leaf_iff (by omega) (eqAtt_lt hp) ⟨p - 2, by omega⟩ T₁.root).mp hadj₂
  dsimp [eqAtt, T₁] at h; omega

private def unrootAtt (p i : ℕ) : ℕ := min (p - 3) (i - 1)
private lemma unrootAtt_lt (hp : 4 ≤ p) : ∀ i < p, unrootAtt p i < p - 2 :=
  fun _ _ ↦ by dsimp [unrootAtt]; omega
private def unrootDistNat (p v : ℕ) : ℝ :=
  if v < p - 2 then (v : ℝ) else ((unrootAtt p (v - (p - 2)) + 1 : ℕ) : ℝ)
private lemma unrootDistNat_mono (hp : 4 ≤ p) (v : Fin ((p - 2) + p)) :
    unrootDistNat p (slParNat (p - 2) (unrootAtt p) v.1) ≤ unrootDistNat p v.1 := by
  dsimp [slParNat, unrootDistNat, unrootAtt]; split_ifs
  · exact Nat.cast_le.mpr (Nat.sub_le _ _)
  · omega
  · exact Nat.cast_le.mpr (Nat.le_succ _)
  · omega

private lemma unrootCat_neighborSet_ncard (hp : 4 ≤ p) {v : Fin ((p - 2) + p)}
    (hv_lt : v.1 < p - 2) :
    ((parentGraph ⟨0, by omega⟩ (slPar (unrootAtt p) (unrootAtt_lt hp))).neighborSet v).ncard =
      3 := by
  by_cases hv0 : v.1 = 0
  · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
    rw [hv_eq, parentGraph_neighborSet_root (sl_hrk (by omega) (unrootAtt_lt hp))]
    have hset : {u : Fin ((p - 2) + p) | u ≠ ⟨0, by omega⟩ ∧
        slPar (unrootAtt p) (unrootAtt_lt hp) u = ⟨0, by omega⟩} =
        {⟨1, by omega⟩, ⟨p - 2, by omega⟩, ⟨p - 1, by omega⟩} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
        Fin.ext_iff, slPar_val]
      dsimp [slParNat, unrootAtt]; split_ifs <;> omega
    rw [hset, Set.ncard_insert_of_notMem, ncard_pair]
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega
  · rw [parentGraph_ncard_neighborSet_of_ne (sl_hrk (by omega) (unrootAtt_lt hp))
      (fun h ↦ hv0 (congrArg Fin.val h))]
    by_cases hlast : v.1 = p - 3
    · have hset : {u : Fin ((p - 2) + p) | u ≠ ⟨0, by omega⟩ ∧
          slPar (unrootAtt p) (unrootAtt_lt hp) u = v} =
          {⟨2 * p - 4, by omega⟩, ⟨2 * p - 3, by omega⟩} := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
          Fin.ext_iff, slPar_val]
        dsimp [slParNat, unrootAtt]; split_ifs <;> omega
      rw [hset, ncard_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    · have hset : {u : Fin ((p - 2) + p) | u ≠ ⟨0, by omega⟩ ∧
          slPar (unrootAtt p) (unrootAtt_lt hp) u = v} =
          {⟨v.1 + 1, by omega⟩, ⟨p - 1 + v.1, by omega⟩} := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
          Fin.ext_iff, slPar_val]
        dsimp [slParNat, unrootAtt]; split_ifs <;> omega
      rw [hset, ncard_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]

private noncomputable abbrev unrootedCaterpillar (hp : 4 ≤ p) : UnrootedPhyloTree p :=
  { numVertices := (p - 2) + p
    graph := parentGraph ⟨0, by omega⟩ (slPar (unrootAtt p) (unrootAtt_lt hp))
    isTree := isTree_parentGraph ⟨0, by omega⟩ (slPar (unrootAtt p) (unrootAtt_lt hp))
      (slRk (p - 2) p) (sl_hrk (by omega) (unrootAtt_lt hp))
    leaf := ⟨fun i ↦ ⟨(p - 2) + i.1, by omega⟩, fun i j h ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
    ncard_neighborSet_leaf := fun i ↦ sl_leaf_ncard (by omega) (unrootAtt_lt hp) i
    three_le_ncard_neighborSet_internal := fun v hleaf ↦ by
      have hv_lt : v.1 < p - 2 := by
        by_contra hge
        have hv_isLt : v.1 < (p - 2) + p := v.isLt
        exact hleaf ⟨⟨v.1 - (p - 2), by omega⟩, Fin.ext (by
          change (p - 2) + (v.1 - (p - 2)) = v.1; omega)⟩
      rw [unrootCat_neighborSet_ncard hp hv_lt]
    edgeWeight := potWeight (fun x ↦ unrootDistNat p x.1)
    edgeWeight_nonneg := fun e _ ↦ potWeight_nonneg _ e }

private lemma unrootedCaterpillar_isBinary (hp : 4 ≤ p) :
    (unrootedCaterpillar hp).IsBinary := fun v hleaf ↦ by
  have hv_lt : v.1 < p - 2 := by
    by_contra hge
    have hv_isLt : v.1 < (p - 2) + p := v.isLt
    exact hleaf ⟨⟨v.1 - (p - 2), by omega⟩, Fin.ext (by
      change (p - 2) + (v.1 - (p - 2)) = v.1; omega)⟩
  exact unrootCat_neighborSet_ncard hp hv_lt

private lemma unrootedCaterpillar_minInternalEdgeWeight (hp : 4 ≤ p) :
    (unrootedCaterpillar hp).minInternalEdgeWeight = 1 := by
  have he₀ : s((⟨0, by omega⟩ : Fin ((p - 2) + p)), ⟨1, by omega⟩) ∈
      (unrootedCaterpillar hp).internalEdges := sl_spine_adj_zero_one (by omega) (unrootAtt_lt hp)
  have hne : (unrootedCaterpillar hp).internalEdges.Nonempty := ⟨_, he₀⟩
  rw [(unrootedCaterpillar hp).minInternalEdgeWeight_eq_sInf hne]
  obtain ⟨e, ⟨hedg, hnoleaf⟩, heq⟩ := Set.Nonempty.csInf_mem
    (hne.image (unrootedCaterpillar hp).edgeWeight)
    ((unrootedCaterpillar hp).internalEdges.toFinite.image (unrootedCaterpillar hp).edgeWeight)
  rw [← heq]
  exact sl_potWeight_spine_eq_one (by omega) (unrootAtt_lt hp)
    (fun k hk ↦ by dsimp [unrootDistNat]; split_ifs; rfl) hedg hnoleaf

private lemma unrootedCaterpillar_treeMetric_of_ne (hp : 4 ≤ p) {i j : Fin p} (hij : i ≠ j) :
    (unrootedCaterpillar hp).treeMetric i j =
      ((unrootAtt p i.1 : ℕ) : ℝ) + ((unrootAtt p j.1 : ℕ) : ℝ) -
        2 * ((min (unrootAtt p i.1) (unrootAtt p j.1) : ℕ) : ℝ) + 2 := by
  have hd0 : unrootDistNat p 0 = 0 := by dsimp [unrootDistNat]; split_ifs <;> [simp; omega]
  change treePathDist _ (potWeight (fun x : Fin ((p - 2) + p) ↦ unrootDistNat p x.1))
    ⟨(p - 2) + i.1, by omega⟩ ⟨(p - 2) + j.1, by omega⟩ = _
  rw [sl_pathDist_leaf_of_ne (by omega) (unrootAtt_lt hp) hd0 (unrootDistNat_mono hp) hij]
  have hm_lt : min (unrootAtt p i.1) (unrootAtt p j.1) < p - 2 := by dsimp [unrootAtt]; omega
  dsimp [unrootDistNat]; split_ifs with h1 h2 h3
  · exfalso; exact absurd h1 (by omega)
  · exfalso; exact absurd h2 (by omega)
  · exfalso; exact absurd h3 (by omega)
  · rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; push_cast; ring

private noncomputable abbrev relabelUnrootedPhyloTree (T : UnrootedPhyloTree p)
    (σ : Fin p ≃ Fin p) : UnrootedPhyloTree p :=
  { numVertices := T.numVertices
    graph := T.graph
    isTree := T.isTree
    leaf := σ.toEmbedding.trans T.leaf
    ncard_neighborSet_leaf := fun i ↦ T.ncard_neighborSet_leaf (σ i)
    three_le_ncard_neighborSet_internal := fun v hleaf ↦
      T.three_le_ncard_neighborSet_internal v fun ⟨i, hi⟩ ↦
        hleaf ⟨σ.symm i, by change T.leaf (σ (σ.symm i)) = v; rw [σ.apply_symm_apply]; exact hi⟩
    edgeWeight := T.edgeWeight
    edgeWeight_nonneg := T.edgeWeight_nonneg }

private lemma relabelUnrootedPhyloTree_isBinary {T : UnrootedPhyloTree p} (hT : T.IsBinary)
    (σ : Fin p ≃ Fin p) : (relabelUnrootedPhyloTree T σ).IsBinary :=
  fun v hleaf ↦ hT v fun ⟨i, hi⟩ ↦
    hleaf ⟨σ.symm i, by change T.leaf (σ (σ.symm i)) = v; rw [σ.apply_symm_apply]; exact hi⟩

private lemma relabelUnrootedPhyloTree_minInternalEdgeWeight (T : UnrootedPhyloTree p)
    (σ : Fin p ≃ Fin p) :
    (relabelUnrootedPhyloTree T σ).minInternalEdgeWeight = T.minInternalEdgeWeight := by
  have hint : (relabelUnrootedPhyloTree T σ).internalEdges = T.internalEdges := by
    ext e; change (e ∈ T.graph.edgeSet ∧ ∀ i, T.leaf (σ i) ∉ e) ↔
      e ∈ T.graph.edgeSet ∧ ∀ i, T.leaf i ∉ e
    exact ⟨fun ⟨he, h⟩ ↦ ⟨he, fun i ↦ by simpa using h (σ.symm i)⟩,
      fun ⟨he, h⟩ ↦ ⟨he, fun i ↦ h (σ i)⟩⟩
  rw [UnrootedPhyloTree.minInternalEdgeWeight_def, UnrootedPhyloTree.minInternalEdgeWeight_def]
  change @ite ℝ (relabelUnrootedPhyloTree T σ).internalEdges.Nonempty (Classical.propDecidable _)
    (sInf (T.edgeWeight '' (relabelUnrootedPhyloTree T σ).internalEdges)) 0 = _
  rw [hint]

private lemma not_sameUnrootedTopology_unrootedCaterpillar_swap (hp : 4 ≤ p) :
    ¬ SameUnrootedTopology (unrootedCaterpillar hp)
      (relabelUnrootedPhyloTree (unrootedCaterpillar hp)
        (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩)) := by
  rintro ⟨φ, hφ⟩
  let σ : Fin p ≃ Fin p := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hs0 : (σ ⟨0, by omega⟩).1 = 0 := by
    rw [Equiv.swap_apply_of_ne_of_ne (by intro hc; simp [Fin.ext_iff] at hc)
      (by intro hc; simp [Fin.ext_iff] at hc)]
  have hs1 : (σ ⟨1, by omega⟩).1 = 2 := by
    have h := Equiv.swap_apply_left (⟨1, by omega⟩ : Fin p) ⟨2, by omega⟩; exact congrArg Fin.val h
  exact sl_not_iso_of_att (by omega) (unrootAtt_lt hp) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (by dsimp [unrootAtt]) (by rw [hs0, hs1]; dsimp [unrootAtt]; omega) φ hφ

private lemma linfDist_unrootedCaterpillar_swap (hp : 4 ≤ p) :
    linfDist (unrootedCaterpillar hp).treeMetric
      (relabelUnrootedPhyloTree (unrootedCaterpillar hp)
        (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩)).treeMetric ≤ 1 := by
  let σ : Fin p ≃ Fin p := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  rw [linfDist_le_iff (by norm_num)]; intro i j
  change |(unrootedCaterpillar hp).treeMetric i j -
    (unrootedCaterpillar hp).treeMetric (σ i) (σ j)| ≤ 1
  by_cases hij : i = j; · subst hij; simp
  rw [unrootedCaterpillar_treeMetric_of_ne hp hij,
    unrootedCaterpillar_treeMetric_of_ne hp (fun h ↦ hij (σ.injective h))]
  set ai : ℤ := ((unrootAtt p i.1 : ℕ) : ℤ)
  set aj : ℤ := ((unrootAtt p j.1 : ℕ) : ℤ)
  set bi : ℤ := ((unrootAtt p (σ i).1 : ℕ) : ℤ)
  set bj : ℤ := ((unrootAtt p (σ j).1 : ℕ) : ℤ)
  have hdiff : (ai + aj - 2 * min ai aj) - (bi + bj - 2 * min bi bj) ∈ Set.Icc (-1 : ℤ) 1 := by
    rcases swap_one_two_cases (by omega) i with ⟨hi, hsi⟩ | ⟨hi, hsi⟩ | ⟨hi1, hi2, hsi⟩ <;>
      rcases swap_one_two_cases (by omega) j with ⟨hj, hsj⟩ | ⟨hj, hsj⟩ | ⟨hj1, hj2, hsj⟩ <;>
      (change (σ i).1 = _ at hsi; change (σ j).1 = _ at hsj;
       simp only [Set.mem_Icc, ai, aj, bi, bj, hsi, hsj, unrootAtt]; omega)
  have heq_diff : (((unrootAtt p i.1 : ℕ) : ℝ) + ((unrootAtt p j.1 : ℕ) : ℝ) -
      2 * ((min (unrootAtt p i.1) (unrootAtt p j.1) : ℕ) : ℝ) + 2) -
      (((unrootAtt p (σ i).1 : ℕ) : ℝ) + ((unrootAtt p (σ j).1 : ℕ) : ℝ) -
      2 * ((min (unrootAtt p (σ i).1) (unrootAtt p (σ j).1) : ℕ) : ℝ) + 2) =
      (((ai + aj - 2 * min ai aj) - (bi + bj - 2 * min bi bj) : ℤ) : ℝ) := by
    push_cast [ai, aj, bi, bj, Nat.cast_min]; ring
  rw [heq_diff]; exact abs_le.mpr ⟨by exact_mod_cast hdiff.1, by exact_mod_cast hdiff.2⟩

end CaterpillarConstructions

/-- For every $p \ge 3$, there exist two non-isomorphic binary rooted phylogenetic trees $T_1, T_2$
with strictly positive internal edge weights (and $T_1$ equidistant) whose leaf-to-leaf tree
metrics are identical. -/
theorem exists_binary_rootedPhyloTree_eq_treeMetric_not_sameTopology {p : ℕ} (hp : 3 ≤ p) :
    ∃ T₁ T₂ : RootedPhyloTree p,
      T₁.IsBinary ∧ T₂.IsBinary ∧ T₁.IsEquidistant ∧
      0 < T₁.minInternalEdgeWeight ∧ 0 < T₂.minInternalEdgeWeight ∧
      T₁.treeMetric = T₂.treeMetric ∧ ¬ SameTopology T₁ T₂ :=
  ⟨equidistantCaterpillar hp, nonEquidistantDuplicate hp,
    equidistantCaterpillar_isBinary hp,
    relabelRootedPhyloTree_isBinary (equidistantCaterpillar_isBinary hp) _ _ _,
    equidistantCaterpillar_isEquidistant hp,
    by rw [equidistantCaterpillar_minInternalEdgeWeight hp]; norm_num,
    nonEquidistantDuplicate_minInternalEdgeWeight_pos hp,
    (nonEquidistantDuplicate_treeMetric_eq hp).symm,
    not_sameTopology_equidistant_nonEquidistantDuplicate hp⟩

/-- Over unrestricted binary rooted phylogenetic trees ($p \ge 3$), any distance-based
reconstruction method has safety radius at most $0$. -/
theorem tree_safety_radius_le_zero {p : ℕ} (hp : 3 ≤ p)
    {φ : DissimilarityMatrix p → RootedPhyloTree p} {s : ℝ}
    (h : HasTreeSafetyRadius φ s) : s ≤ 0 := by
  by_contra hs; push Not at hs
  obtain ⟨T₁, T₂, hbin₁, hbin₂, -, hpos₁, hpos₂, heq, hnot⟩ :=
    exists_binary_rootedPhyloTree_eq_treeMetric_not_sameTopology hp
  have h₁ := h T₁ hbin₁ T₁.treeMetric (by rw [linfDist_self]; exact mul_pos hs hpos₁)
  have h₂ := h T₂ hbin₂ T₁.treeMetric (by rw [← heq, linfDist_self]; exact mul_pos hs hpos₂)
  exact hnot (h₁.symm.trans h₂)

/-- Upper bound for the safety radius of any rooted phylogenetic reconstruction method ($p \ge 3$).
-/
theorem tree_safety_radius_le_half {p : ℕ} (hp : 3 ≤ p)
    {φ : DissimilarityMatrix p → RootedPhyloTree p} {s : ℝ}
    (h : HasTreeSafetyRadius φ s) : s ≤ 1 / 2 := by
  linarith [tree_safety_radius_le_zero hp h]

/-- Atteson's upper bound: for $p \ge 4$, any unrooted phylogenetic reconstruction method has
safety radius at most $1/2$. -/
theorem unrooted_tree_safety_radius_le_half {p : ℕ} (hp : 4 ≤ p)
    {φ : DissimilarityMatrix p → UnrootedPhyloTree p} {s : ℝ}
    (h : HasUnrootedTreeSafetyRadius φ s) : s ≤ 1 / 2 := by
  by_contra hs; push Not at hs
  let U₁ := unrootedCaterpillar hp
  let σ : Fin p ≃ Fin p := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  let U₂ := relabelUnrootedPhyloTree U₁ σ
  let D := midpointMatrix U₁.treeMetric U₂.treeMetric
  have hbin₁ : U₁.IsBinary := unrootedCaterpillar_isBinary hp
  have hbin₂ : U₂.IsBinary := relabelUnrootedPhyloTree_isBinary hbin₁ σ
  have hmin₁ : U₁.minInternalEdgeWeight = 1 := unrootedCaterpillar_minInternalEdgeWeight hp
  have hmin₂ : U₂.minInternalEdgeWeight = 1 :=
    (relabelUnrootedPhyloTree_minInternalEdgeWeight U₁ σ).trans hmin₁
  have hdist : linfDist U₁.treeMetric U₂.treeMetric ≤ 1 := linfDist_unrootedCaterpillar_swap hp
  have hd₁ : linfDist U₁.treeMetric D < s * U₁.minInternalEdgeWeight := by
    have hle := linfDist_midpointMatrix_left U₁.treeMetric U₂.treeMetric; rw [hmin₁]; linarith
  have hd₂ : linfDist U₂.treeMetric D < s * U₂.minInternalEdgeWeight := by
    have hle := linfDist_midpointMatrix_right U₁.treeMetric U₂.treeMetric; rw [hmin₂]; linarith
  exact not_sameUnrootedTopology_unrootedCaterpillar_swap hp
    ((h U₁ hbin₁ D hd₁).symm.trans (h U₂ hbin₂ D hd₂))

/-- Even restricted to equidistant binary rooted trees ($p \ge 3$), in Gascuel–McKenzie
cluster-gap units $2 \min_{e \in E^\circ(T)} l(e)$, any reconstruction method has safety radius at
most $1/2$. -/
theorem equidistant_heightGap_safety_radius_le_half {p : ℕ} (hp : 3 ≤ p)
    {φ : DissimilarityMatrix p → RootedPhyloTree p} {s : ℝ}
    (h : HasEquidistantHeightGapSafetyRadius φ s) : s ≤ 1 / 2 := by
  by_contra hs; push Not at hs
  let T₁ := equidistantCaterpillar hp
  let σ : Fin p ≃ Fin p := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  let T₂ := relabelRootedPhyloTree T₁ σ T₁.edgeWeight T₁.edgeWeight_nonneg
  let D := midpointMatrix T₁.treeMetric T₂.treeMetric
  have hmin₁ : T₁.minInternalEdgeWeight = 1 := equidistantCaterpillar_minInternalEdgeWeight hp
  have hmin₂ : T₂.minInternalEdgeWeight = 1 := by
    have hint := relabelRootedPhyloTree_internalEdges T₁ σ T₁.edgeWeight T₁.edgeWeight_nonneg
    rw [RootedPhyloTree.minInternalEdgeWeight_def]
    change @ite ℝ T₂.internalEdges.Nonempty (Classical.propDecidable _)
      (sInf (T₁.edgeWeight '' T₂.internalEdges)) 0 = 1
    rw [hint, ← T₁.minInternalEdgeWeight_def, hmin₁]
  have heq₂ : T₂.IsEquidistant := by
    obtain ⟨h₀, hh₀⟩ := equidistantCaterpillar_isEquidistant hp; exact ⟨h₀, fun i ↦ hh₀ (σ i)⟩
  have hdist : linfDist T₁.treeMetric T₂.treeMetric ≤ 2 := linfDist_equidistantCaterpillar_swap hp
  have hd₁ : linfDist T₁.treeMetric D < s * (2 * T₁.minInternalEdgeWeight) := by
    have hle := linfDist_midpointMatrix_left T₁.treeMetric T₂.treeMetric; rw [hmin₁]; linarith
  have hd₂ : linfDist T₂.treeMetric D < s * (2 * T₂.minInternalEdgeWeight) := by
    have hle := linfDist_midpointMatrix_right T₁.treeMetric T₂.treeMetric; rw [hmin₂]; linarith
  exact not_sameTopology_equidistantCaterpillar_swap hp
    ((h T₁ (equidistantCaterpillar_isBinary hp) (equidistantCaterpillar_isEquidistant hp)
        D hd₁).symm.trans
      (h T₂ (relabelRootedPhyloTree_isBinary (equidistantCaterpillar_isBinary hp) σ _ _)
        heq₂ D hd₂))

/-- Restricted to equidistant binary rooted trees ($p \ge 3$), in branch-length units
$\min_{e \in E^\circ(T)} l(e)$, any reconstruction method has safety radius at most $1$. -/
theorem equidistant_branch_safety_radius_le_one {p : ℕ} (hp : 3 ≤ p)
    {φ : DissimilarityMatrix p → RootedPhyloTree p} {s : ℝ}
    (h : HasEquidistantBranchSafetyRadius φ s) : s ≤ 1 := by
  have hgap : HasEquidistantHeightGapSafetyRadius φ (s / 2) := fun T hbin heq D hd ↦
    h T hbin heq D (by linarith)
  linarith [equidistant_heightGap_safety_radius_le_half hp hgap]

end Papers.arxiv_2505_09584
