module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.EulerGenus
public import Papers.arxiv_2507_04960.FlagMapTriangulate
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# Layered Treewidth of Bounded Euler Genus Graphs

This module proves that every connected finite graph `G` of Euler genus at most `g` has layered
treewidth at most `2 * g + 3` (`hasTreewidth_bfsStrip_le`): for any BFS root `v₀` and any
width-`w` BFS layer strip `{v | a ≤ G.dist v₀ v ∧ G.dist v₀ v < a + w}`, the induced subgraph
admits a `RootedTreeDecomposition` whose every bag has cardinality at most `(2 * g + 3) * w`.
-/

namespace Papers.arxiv_2507_04960

open CombinatorialMap CombinatorialMap.FlagMap SimpleGraph

public section

/-! ### 1. BFS spanning tree and layer strips -/

/-- The BFS layer strip `[a, a + w)` from root `v₀` in `G`. -/
def bfsStrip {V : Type*} (G : SimpleGraph V) (v₀ : V) (a w : ℕ) : Set V :=
  {v : V | a ≤ G.dist v₀ v ∧ G.dist v₀ v < a + w}

private lemma exists_bfsParent {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ v : V) (hv : v ≠ v₀) :
    ∃ u : V, G.Adj u v ∧ G.dist v₀ u + 1 = G.dist v₀ v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ v
  have hrev : p.reverse.length = G.dist v₀ v := by simpa using hp
  cases hq : p.reverse with
  | nil => exact absurd rfl hv
  | @cons _ u _ hadj q' =>
    have hlen : q'.length + 1 = G.dist v₀ v := by
      have := congrArg Walk.length hq
      simpa [hrev] using this.symm
    have hdu : G.dist v₀ u ≤ q'.length := by
      rw [G.dist_comm]
      exact G.dist_le q'
    have htri : G.dist v₀ v ≤ G.dist v₀ u + 1 := by
      have h1 : G.dist u v ≤ 1 := G.dist_le (Walk.cons hadj.symm Walk.nil)
      have h2 := hconn.dist_triangle (u := v₀) (v := u) (w := v)
      omega
    exact ⟨u, hadj.symm, by omega⟩

private noncomputable def bfsParent {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ v : V) : V :=
  let _ := Classical.propDecidable
  if hv : v = v₀ then v₀ else Classical.choose (exists_bfsParent hconn v₀ v hv)

private lemma bfsParent_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {v₀ v : V} (hv : v ≠ v₀) :
    G.Adj (bfsParent hconn v₀ v) v := by
  classical
  unfold bfsParent; rw [dite_eq_right_of_eq_false (eq_false hv)]
  exact (Classical.choose_spec (exists_bfsParent hconn v₀ v hv)).1

private lemma bfsParent_dist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {v₀ v : V} (hv : v ≠ v₀) :
    G.dist v₀ (bfsParent hconn v₀ v) + 1 = G.dist v₀ v := by
  classical
  unfold bfsParent; rw [dite_eq_right_of_eq_false (eq_false hv)]
  exact (Classical.choose_spec (exists_bfsParent hconn v₀ v hv)).2

private lemma bfsParent_iterate_dist {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ v : V) :
    ∀ k ≤ G.dist v₀ v, G.dist v₀ ((bfsParent hconn v₀)^[k] v) + k = G.dist v₀ v := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hne : (bfsParent hconn v₀)^[k] v ≠ v₀ := by
      intro heq
      rw [heq, G.dist_self] at hprev
      omega
    rw [Function.iterate_succ_apply']
    have hstep := bfsParent_dist hconn hne
    omega

private lemma bfsParent_iterate_eq_root {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ v : V) :
    (bfsParent hconn v₀)^[G.dist v₀ v] v = v₀ := by
  have h := bfsParent_iterate_dist hconn v₀ v (G.dist v₀ v) le_rfl
  exact ((hconn.dist_eq_zero_iff (u := v₀)).mp (by omega)).symm

private noncomputable def bfsTree {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ : V) : SimpleGraph V where
  Adj u v := (u ≠ v₀ ∧ bfsParent hconn v₀ u = v) ∨ (v ≠ v₀ ∧ bfsParent hconn v₀ v = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with ⟨hv, heq⟩ | ⟨hv, heq⟩
    · have ha := bfsParent_adj hconn hv; rw [heq] at ha; exact G.irrefl ha
    · have ha := bfsParent_adj hconn hv; rw [heq] at ha; exact G.irrefl ha⟩

private lemma bfsTree_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (v₀ : V) :
    bfsTree hconn v₀ ≤ G := by
  rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
  · exact (bfsParent_adj hconn hu).symm
  · exact bfsParent_adj hconn hv

private lemma bfsTree_reachable_root {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (v₀ : V) : ∀ (d : ℕ) (v : V), G.dist v₀ v = d → (bfsTree hconn v₀).Reachable v v₀ := by
  intro d
  induction d with
  | zero =>
    intro v hv
    have : v = v₀ := ((hconn.dist_eq_zero_iff (u := v₀)).mp hv).symm
    subst this; exact Reachable.refl _
  | succ d ih =>
    intro v hv
    have hne : v ≠ v₀ := by intro h; subst h; rw [G.dist_self] at hv; omega
    have hadj : (bfsTree hconn v₀).Adj v (bfsParent hconn v₀ v) := Or.inl ⟨hne, rfl⟩
    have hdist : G.dist v₀ (bfsParent hconn v₀ v) = d := by
      have := bfsParent_dist hconn hne; omega
    exact hadj.reachable.trans (ih _ hdist)

private lemma bfsTree_isTree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (v₀ : V) :
    (bfsTree hconn v₀).IsTree := by
  classical
  cases nonempty_fintype V
  have hTconn : (bfsTree hconn v₀).Connected :=
    @Connected.mk _ _ (fun u v =>
      (bfsTree_reachable_root hconn v₀ (G.dist v₀ u) u rfl).trans
        (bfsTree_reachable_root hconn v₀ (G.dist v₀ v) v rfl).symm) ⟨v₀⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hTconn, ?_⟩
  have hge := hTconn.card_vert_le_card_edgeSet_add_one
  have hsub : (bfsTree hconn v₀).edgeFinset ⊆
      (Finset.univ.erase v₀).image (fun v => s(v, bfsParent hconn v₀ v)) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      rw [Finset.mem_image]
      rcases he with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩
      · exact ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, Sym2.eq_swap⟩
  have hle : (bfsTree hconn v₀).edgeFinset.card ≤ Fintype.card V - 1 := by
    calc (bfsTree hconn v₀).edgeFinset.card
        ≤ ((Finset.univ.erase v₀).image (fun v => s(v, bfsParent hconn v₀ v))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase v₀).card := Finset.card_image_le
      _ = Fintype.card V - 1 := by simp [Finset.card_erase_of_mem]
  have hcard_edge : Nat.card (bfsTree hconn v₀).edgeSet = (bfsTree hconn v₀).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
  have hcard_V : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

/-- The unique path from `v` up to `v₀` in `bfsTree hconn v₀`. -/
private noncomputable def bfsPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (v₀ v : V) : Finset V :=
  (Finset.range (G.dist v₀ v + 1)).image (fun k => (bfsParent hconn v₀)^[k] v)

private lemma self_mem_bfsPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (v₀ v : V) : v ∈ bfsPath hconn v₀ v :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩

private lemma root_mem_bfsPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (v₀ v : V) : v₀ ∈ bfsPath hconn v₀ v :=
  Finset.mem_image.mpr ⟨G.dist v₀ v, Finset.mem_range.mpr (Nat.lt_succ_self _),
    bfsParent_iterate_eq_root hconn v₀ v⟩

private lemma bfsPath_parent_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {v₀ v z : V} (hz : z ∈ bfsPath hconn v₀ v) (hne : v ≠ z) :
    z ∈ bfsPath hconn v₀ (bfsParent hconn v₀ v) := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_range] at hk
  cases k with
  | zero => exact absurd rfl hne
  | succ k =>
    have hv0 : v ≠ v₀ := by intro h; subst h; rw [G.dist_self] at hk; omega
    have hd := bfsParent_dist hconn hv0
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Function.iterate_succ_apply]

private lemma bfsPath_mem_of_parent_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {v₀ v z : V} (hv : v ≠ v₀)
    (hz : z ∈ bfsPath hconn v₀ (bfsParent hconn v₀ v)) :
    z ∈ bfsPath hconn v₀ v := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_range] at hk
  have hd := bfsParent_dist hconn hv
  refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Function.iterate_succ_apply]

private lemma bfsPath_filter_strip_card_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (v₀ v : V) (a w : ℕ) :
    ((bfsPath hconn v₀ v).filter (fun u => a ≤ G.dist v₀ u ∧ G.dist v₀ u < a + w)).card ≤ w := by
  have hinj : Set.InjOn (fun u => G.dist v₀ u)
      (((bfsPath hconn v₀ v).filter (fun u => a ≤ G.dist v₀ u ∧ G.dist v₀ u < a + w) : Finset V) :
        Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := (Finset.mem_filter.mp hu₁).1
    have h2 := (Finset.mem_filter.mp hu₂).1
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_range] at hk₁ hk₂
    have hd1 := bfsParent_iterate_dist hconn v₀ v k₁ (by omega)
    have hd2 := bfsParent_iterate_dist hconn v₀ v k₂ (by omega)
    dsimp only at heq
    have hk : k₁ = k₂ := by omega
    subst hk; rfl
  have himg : ((bfsPath hconn v₀ v).filter
      (fun u => a ≤ G.dist v₀ u ∧ G.dist v₀ u < a + w)).image (fun u => G.dist v₀ u) ⊆
      Finset.Ico a (a + w) := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2
  calc ((bfsPath hconn v₀ v).filter (fun u => a ≤ G.dist v₀ u ∧ G.dist v₀ u < a + w)).card
      = (((bfsPath hconn v₀ v).filter
          (fun u => a ≤ G.dist v₀ u ∧ G.dist v₀ u < a + w)).image (fun u => G.dist v₀ u)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico a (a + w)).card := Finset.card_le_card himg
    _ = w := by simp

private noncomputable def bfsSubtree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (v₀ z : V) : Finset V :=
  Finset.univ.filter fun u => z ∈ bfsPath hconn v₀ u

private lemma bfsSubtree_isTree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (v₀ z : V) :
    ((bfsTree hconn v₀).induce (bfsSubtree hconn v₀ z : Set V)).IsTree := by
  let S := bfsSubtree hconn v₀ z
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, self_mem_bfsPath hconn v₀ z⟩
  have hreach_z : ∀ (d : ℕ) (u : V) (hu : u ∈ S), G.dist v₀ u = d →
      ((bfsTree hconn v₀).induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨z, hzS⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hu hdu
      by_cases huz : u = z
      · subst huz; exact Reachable.refl _
      · have hpu_mem : bfsParent hconn v₀ u ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact bfsPath_parent_mem hconn (Finset.mem_filter.mp hu).2 huz
        have hu0 : u ≠ v₀ := by
          intro h; subst h
          have hz0 := (Finset.mem_filter.mp hu).2
          obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hz0
          rw [Finset.mem_range, G.dist_self] at hk
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [Function.iterate_zero, id_eq] at heq
          exact huz heq
        have hadj : ((bfsTree hconn v₀).induce (S : Set V)).Adj ⟨u, hu⟩ ⟨bfsParent hconn v₀ u,
            hpu_mem⟩ := Or.inl ⟨hu0, rfl⟩
        have hlt : G.dist v₀ (bfsParent hconn v₀ u) < d := by
          have := bfsParent_dist hconn hu0; omega
        exact hadj.reachable.trans (ih _ hlt _ hpu_mem rfl)
  have hconnS : ((bfsTree hconn v₀).induce (S : Set V)).Connected :=
    @Connected.mk _ _ (fun a b =>
      (hreach_z _ a.1 a.2 rfl).trans (hreach_z _ b.1 b.2 rfl).symm) ⟨⟨z, hzS⟩⟩
  exact ⟨hconnS, (bfsTree_isTree hconn v₀).isAcyclic.induce _⟩

private lemma bfsSubtree_boundary_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {v₀ z u v : V}
    (huv : (bfsTree hconn v₀).Adj u v)
    (hu : u ∈ bfsSubtree hconn v₀ z) (hv : v ∉ bfsSubtree hconn v₀ z) :
    u = z ∧ v = bfsParent hconn v₀ z := by
  have hu' : z ∈ bfsPath hconn v₀ u := (Finset.mem_filter.mp hu).2
  have hv' : z ∉ bfsPath hconn v₀ v := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rcases huv with ⟨_, rfl⟩ | ⟨hv0, rfl⟩
  · by_cases huz : u = z
    · exact ⟨huz, by rw [huz]⟩
    · exact absurd (bfsPath_parent_mem hconn hu' huz) hv'
  · exact absurd (bfsPath_mem_of_parent_mem hconn hv0 hu') hv'

/-! ### 2. Vertex-cycle connectivity helper and dual-complement connectivity -/

private lemma vertPerm_pow_apply_eq_iterate (M : FlagMap.{0}) (x : M.Fl) (k : ℕ) :
    ((M.vertPerm ^ k) x) = (M.vertPerm^[k]) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

private lemma vertPerm_pow_minimalPeriod (M : FlagMap.{0}) (x : M.Fl) :
    (M.vertPerm ^ M.vertexDegree (M.vertexOf x)) x = x := by
  rw [vertPerm_pow_apply_eq_iterate, M.vertexDegree_vertexOf_eq_minimalPeriod]
  exact Function.iterate_minimalPeriod

private lemma sameCycle_vertPerm_iff_exists_lt (M : FlagMap.{0}) (x y : M.Fl) :
    M.vertPerm.SameCycle x y ↔ ∃ k < M.vertexDegree (M.vertexOf x), (M.vertPerm ^ k) x = y := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    have hd : 0 < M.vertexDegree (M.vertexOf x) := M.vertexDegree_pos _
    refine ⟨m % M.vertexDegree (M.vertexOf x), Nat.mod_lt m hd, ?_⟩
    rw [vertPerm_pow_apply_eq_iterate, ← hm, vertPerm_pow_apply_eq_iterate,
      M.vertexDegree_vertexOf_eq_minimalPeriod]
    exact Function.iterate_mod_minimalPeriod_eq (f := M.vertPerm) (x := x) (n := m)
  · rintro ⟨k, _, rfl⟩
    exact ⟨(k : ℤ), by simp⟩

/-- **Single-vertex cycle connectivity**: around any vertex `u : M.Vertex` with at most one
blocked non-loop edge `e_block` (so every other incident edge lies in `E_ok`), any relation `R`
that is an equivalence relation on `{x | M.vertexOf x = u}` and closed under `τ₁` and `τ₂` across
`E_ok` connects ALL flags at `u`. -/
private lemma flagVertex_cycle_connected (M : FlagMap.{0}) (u : M.Vertex)
    (E_ok : Finset M.Edge) (e_block : M.Edge)
    (hnonloop : ∀ x : M.Fl, M.edgeOf x = e_block → M.vertexOf x ≠ M.vertexOf (M.τ₀ x))
    (hcov : ∀ x : M.Fl, M.vertexOf x = u → M.edgeOf x ∈ E_ok ∨ M.edgeOf x = e_block)
    (R : M.Fl → M.Fl → Prop)
    (hR_refl : ∀ x, M.vertexOf x = u → R x x)
    (hR_symm : ∀ x y, M.vertexOf x = u → M.vertexOf y = u → R x y → R y x)
    (hR_trans : ∀ x y z, M.vertexOf x = u → M.vertexOf y = u → M.vertexOf z = u →
      R x y → R y z → R x z)
    (hR_τ₁ : ∀ x, M.vertexOf x = u → R x (M.τ₁ x))
    (hR_τ₂ : ∀ x, M.vertexOf x = u → M.edgeOf x ∈ E_ok → R x (M.τ₂ x)) :
    ∀ x y : M.Fl, M.vertexOf x = u → M.vertexOf y = u → R x y := by
  have ha_ex : ∃ a : M.Fl, M.vertexOf a = u ∧
      (∀ z : M.Fl, M.vertexOf z = u → M.edgeOf z = e_block → M.edgeOf a = e_block) := by
    by_cases hex : ∃ a : M.Fl, M.vertexOf a = u ∧ M.edgeOf a = e_block
    · obtain ⟨a, hau, hae⟩ := hex
      exact ⟨a, hau, fun _ _ _ => hae⟩
    · obtain ⟨a, hau⟩ := M.vertexOf_surjective u
      exact ⟨a, hau, fun z hzu hze => absurd ⟨z, hzu, hze⟩ hex⟩
  obtain ⟨a, hau, hablock⟩ := ha_ex
  set d := M.vertexDegree (M.vertexOf a)
  have hd_pos : 0 < d := M.vertexDegree_pos _
  have hvk_vert : ∀ k : ℕ, M.vertexOf ((M.vertPerm ^ k) a) = u := by
    intro k
    have hsc : M.vertPerm.SameCycle a ((M.vertPerm ^ k) a) := ⟨(k : ℤ), by simp⟩
    exact (M.vertexOf_eq_vertexOf_iff.mpr (Or.inl hsc)).symm.trans hau
  have hva_vert : M.vertexOf (M.vertPerm a) = u := by
    simpa [pow_one] using hvk_vert 1
  have hvk_ok : ∀ k : ℕ, 1 ≤ k → k < d → M.edgeOf ((M.vertPerm ^ k) a) ∈ E_ok := by
    intro k hk1 hkd
    rcases hcov ((M.vertPerm ^ k) a) (hvk_vert k) with hok | hbl
    · exact hok
    · exfalso
      have hae : M.edgeOf a = e_block := hablock _ (hvk_vert k) hbl
      rcases M.edgeOf_eq_edgeOf_iff.mp (hbl.trans hae.symm) with h | h | h | h
      · have h0k : k = 0 := by
          rw [vertPerm_pow_apply_eq_iterate] at h
          have hklt : k < Function.minimalPeriod M.vertPerm a := by
            rwa [← M.vertexDegree_vertexOf_eq_minimalPeriod]
          have h0lt : 0 < Function.minimalPeriod M.vertPerm a := by
            rwa [← M.vertexDegree_vertexOf_eq_minimalPeriod]
          exact Function.iterate_injOn_Iio_minimalPeriod hklt h0lt h.symm
        omega
      · have hv := congrArg M.vertexOf h
        exact hnonloop ((M.vertPerm ^ k) a) hbl (by rw [hvk_vert k, ← hau, hv])
      · have hτ2 : (M.vertPerm ^ k) a = M.τ₂ a :=
          (M.τ₂_apply_apply _).symm.trans (congrArg M.τ₂ h).symm
        exact M.not_sameCycle_vertPerm_τ₂ a ⟨(k : ℤ), by simpa using hτ2⟩
      · have hv := congrArg M.vertexOf h
        rw [M.τ₀_τ₂_apply, M.vertexOf_τ₂] at hv
        exact hnonloop ((M.vertPerm ^ k) a) hbl (by rw [hvk_vert k, ← hau, hv])
  have hstep : ∀ k : ℕ, 1 ≤ k → k < d →
      R ((M.vertPerm ^ k) a) ((M.vertPerm ^ (k + 1)) a) := by
    intro k hk1 hkd
    have h1 := hR_τ₂ ((M.vertPerm ^ k) a) (hvk_vert k) (hvk_ok k hk1 hkd)
    have h2 := hR_τ₁ (M.τ₂ ((M.vertPerm ^ k) a)) (by rw [M.vertexOf_τ₂, hvk_vert k])
    have heq : M.τ₁ (M.τ₂ ((M.vertPerm ^ k) a)) = (M.vertPerm ^ (k + 1)) a := by
      rw [pow_succ', Equiv.Perm.mul_apply]; rfl
    rw [heq] at h2
    exact hR_trans _ _ _ (hvk_vert k) (by rw [M.vertexOf_τ₂, hvk_vert k]) (hvk_vert (k + 1)) h1 h2
  have hchain : ∀ k : ℕ, 1 ≤ k → k ≤ d → R (M.vertPerm a) ((M.vertPerm ^ k) a) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkd
      by_cases hk0 : k = 0
      · subst hk0; simpa using hR_refl (M.vertPerm a) hva_vert
      · exact hR_trans _ _ _ hva_vert (hvk_vert k) (hvk_vert (k + 1))
          (ih (by omega) (by omega)) (hstep k (by omega) (by omega))
  have hall_to_va : ∀ x : M.Fl, M.vertexOf x = u → R (M.vertPerm a) x := by
    intro x hxu
    have hax : M.vertexOf a = M.vertexOf x := hau.trans hxu.symm
    rcases M.vertexOf_eq_vertexOf_iff.mp hax with hsc | hsc
    · obtain ⟨k, hkd, rfl⟩ := (sameCycle_vertPerm_iff_exists_lt M a x).mp hsc
      by_cases hk0 : k = 0
      · subst hk0
        have := hchain d hd_pos le_rfl
        rwa [vertPerm_pow_minimalPeriod] at this
      · exact hchain k (by omega) (by omega)
    · have hsc' : M.vertPerm.SameCycle a (M.τ₂ x) :=
        M.sameCycle_vertPerm_τ₂_iff.mp (by rwa [M.τ₂_apply_apply])
      obtain ⟨k, hkd, hk_eq⟩ := (sameCycle_vertPerm_iff_exists_lt M a (M.τ₂ x)).mp hsc'
      have hx_eq : x = M.τ₂ ((M.vertPerm ^ k) a) := by rw [hk_eq, M.τ₂_apply_apply]
      rw [hx_eq]
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : R (M.τ₂ a) (M.τ₁ (M.τ₂ a)) := hR_τ₁ (M.τ₂ a) (by rw [M.vertexOf_τ₂, hau])
        have h2 : M.τ₁ (M.τ₂ a) = M.vertPerm a := rfl
        rw [h2] at h1
        simpa using hR_symm _ _ (by rw [M.vertexOf_τ₂, hau]) hva_vert h1
      · exact hR_trans _ _ _ hva_vert (hvk_vert k) (by rw [M.vertexOf_τ₂, hvk_vert k])
          (hchain k (by omega) (by omega)) (hR_τ₂ _ (hvk_vert k) (hvk_ok k (by omega) hkd))
  intro x y hxu hyu
  exact hR_trans _ _ _ hxu hva_vert hyu (hR_symm _ _ hva_vert hxu (hall_to_va x hxu))
    (hall_to_va y hyu)

/-- Dual adjacency graph on `M.Face` using only edges in `A ⊆ M.Edge`. -/
private def flagDualGraph (M : FlagMap.{0}) (A : Finset M.Edge) : SimpleGraph M.Face where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ x : M.Fl, M.edgeOf x ∈ A ∧ M.faceOf x = f₁ ∧ M.faceOf (M.τ₂ x) = f₂
  symm := ⟨by
    rintro f₁ f₂ ⟨hne, x, hA, h1, h2⟩
    exact ⟨hne.symm, M.τ₂ x, by rwa [M.edgeOf_τ₂], h2, by rwa [M.τ₂_apply_apply]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Dual-complement connectivity**: for a connected `FlagMap.{0}` `M` and any acyclic simple
graph `F` on `M.Vertex` realized by an edge map `eMap : F.edgeFinset → M.Edge`, the dual graph
`flagDualGraph M (E_Fᶜ)` on `M.Face` is connected. -/
private lemma flagDualCompl_connected (M : FlagMap.{0}) (hconn : flagIsConnected M)
    (F : SimpleGraph M.Vertex) [DecidableRel F.Adj] (hacyc : F.IsAcyclic)
    (eMap : F.edgeFinset → M.Edge)
    (heMap : ∀ (e : F.edgeFinset) (x : M.Fl), M.edgeOf x = eMap e →
      s(M.vertexOf x, M.vertexOf (M.τ₀ x)) = e.1) :
    (flagDualGraph M (Finset.univ \ Finset.univ.image eMap)).Connected := by
  classical
  suffices h : ∀ m : ℕ, ∀ (F : SimpleGraph M.Vertex) [DecidableRel F.Adj],
      F.edgeFinset.card = m → F.IsAcyclic →
      ∀ (eMap : F.edgeFinset → M.Edge),
      (∀ (e : F.edgeFinset) (x : M.Fl), M.edgeOf x = eMap e →
        s(M.vertexOf x, M.vertexOf (M.τ₀ x)) = e.1) →
      (flagDualGraph M (Finset.univ \ Finset.univ.image eMap)).Connected from
    h F.edgeFinset.card F rfl hacyc eMap heMap
  intro m
  induction m with
  | zero =>
    intro F _ hcard _ eMap _
    have hempty : Finset.univ.image eMap = ∅ := by
      rw [Finset.image_eq_empty, Finset.univ_eq_empty_iff]
      exact Fintype.card_eq_zero_iff.mp (by rw [Fintype.card_coe]; exact hcard)
    have hA : Finset.univ \ Finset.univ.image eMap = Finset.univ := by
      rw [hempty, Finset.sdiff_empty]
    rw [hA]
    obtain ⟨⟨x₀⟩, hMc⟩ := (flagIsConnected_iff M).mp hconn
    refine @Connected.mk _ _ (fun f₁ f₂ => ?_) ⟨M.faceOf x₀⟩
    obtain ⟨a, rfl⟩ := M.faceOf_surjective f₁
    obtain ⟨b, rfl⟩ := M.faceOf_surjective f₂
    obtain ⟨p⟩ := hMc.preconnected a b
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      refine Reachable.trans ?_ ih
      rcases (flagGraph_adj M).mp hxy with rfl | rfl | rfl
      · rw [M.faceOf_τ₀]
      · rw [M.faceOf_τ₁]
      · by_cases hfeq : M.faceOf x = M.faceOf (M.τ₂ x)
        · rw [hfeq]
        · exact Adj.reachable ⟨hfeq, x, Finset.mem_univ _, rfl, rfl⟩
  | succ m ih =>
    intro F _ hcard hacyc eMap heMap
    have hneE : F.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀⟩ := hneE
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      have huv₀ : F.Adj u₀ v₀ := F.mem_edgeFinset.mp he₀
      let C := F.connectedComponentMk u₀
      have hC_tree : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
      have hu₀C : u₀ ∈ C.supp := rfl
      have hv₀C : v₀ ∈ C.supp := ConnectedComponent.eq.mpr huv₀.reachable.symm
      have hnt : Nontrivial C.supp := ⟨⟨⟨u₀, hu₀C⟩, ⟨v₀, hv₀C⟩, fun h =>
        huv₀.ne (congrArg Subtype.val h)⟩⟩
      obtain ⟨⟨u, huC⟩, hdeg1⟩ := @IsTree.exists_vert_degree_one_of_nontrivial _ _ _ hnt _ hC_tree
      have hFdeg1 : F.degree u = 1 := by
        have hbij : (F.neighborFinset u).card =
            (C.toSimpleGraph.neighborFinset ⟨u, huC⟩).card := by
          refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
          · exact ConnectedComponent.eq.mpr
              (((mem_neighborFinset F u w).mp hw).symm.reachable.trans
                (ConnectedComponent.exact huC))
          · intro w hw; exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset F u w).mp hw)
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro ⟨w, hwC⟩ hw
            exact ⟨w, (mem_neighborFinset F u w).mpr
              ((mem_neighborFinset C.toSimpleGraph ⟨u, huC⟩ ⟨w, hwC⟩).mp hw), rfl⟩
        rw [← F.card_neighborFinset_eq_degree, hbij, C.toSimpleGraph.card_neighborFinset_eq_degree]
        exact hdeg1
      obtain ⟨w, hwu⟩ := Finset.card_eq_one.mp
        (by rw [F.card_neighborFinset_eq_degree]; exact hFdeg1)
      have huw : F.Adj u w := (mem_neighborFinset F u w).mp (by rw [hwu]; simp)
      have hw_uniq : ∀ z, F.Adj u z → z = w := fun z hz =>
        Finset.mem_singleton.mp (by rw [← hwu]; exact (mem_neighborFinset F u z).mpr hz)
      let e_u_sym : Sym2 M.Vertex := s(u, w)
      have he_u_mem : e_u_sym ∈ F.edgeFinset := F.mem_edgeFinset.mpr huw
      let e_u : M.Edge := eMap ⟨e_u_sym, he_u_mem⟩
      let F' : SimpleGraph M.Vertex := F.deleteEdges {e_u_sym}
      have hF'le : F' ≤ F := F.deleteEdges_le {e_u_sym}
      have hF'acyc : F'.IsAcyclic := hacyc.anti hF'le
      have hF'card : F'.edgeFinset.card = m := by
        have heq : F'.edgeFinset = F.edgeFinset.erase e_u_sym := by
          ext e; simp [F', SimpleGraph.edgeSet_deleteEdges, and_comm]
        rw [heq, Finset.card_erase_of_mem he_u_mem, hcard]; omega
      let eMap' : F'.edgeFinset → M.Edge := fun e => eMap ⟨e.1, F.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono hF'le (F'.mem_edgeFinset.mp e.2))⟩
      have hconn' := ih F' hF'card hF'acyc eMap' (fun e x hx => heMap ⟨e.1, _⟩ x hx)
      set A := Finset.univ \ Finset.univ.image eMap
      set A' := Finset.univ \ Finset.univ.image eMap'
      have hdiff : ∀ e ∈ A', e ∈ A ∨ e = e_u := by
        intro e he
        by_cases hA : e ∈ A
        · exact Or.inl hA
        · right
          have hmem : e ∈ Finset.univ.image eMap := by
            by_contra hnot
            exact hA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
          obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hmem
          by_cases h1 : e₁ = e_u_sym
          · subst h1; rfl
          · exfalso
            have he₁' : e₁ ∈ F'.edgeFinset := by
              rw [F'.mem_edgeFinset, edgeSet_deleteEdges]
              exact ⟨F.mem_edgeFinset.mp he₁, h1⟩
            exact (Finset.mem_sdiff.mp he).2
              (Finset.mem_image.mpr ⟨⟨e₁, he₁'⟩, Finset.mem_univ _, rfl⟩)
      have hu_cov : ∀ x : M.Fl, M.vertexOf x = u → M.edgeOf x ∈ A ∨ M.edgeOf x = e_u := by
        intro x hxu
        by_cases hA : M.edgeOf x ∈ A
        · exact Or.inl hA
        · right
          have hmem : M.edgeOf x ∈ Finset.univ.image eMap := by
            by_contra hnot
            exact hA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
          obtain ⟨⟨e₁, he₁⟩, _, heq⟩ := Finset.mem_image.mp hmem
          have hpair : s(u, M.vertexOf (M.τ₀ x)) = e₁ := by
            simpa [hxu] using heMap ⟨e₁, he₁⟩ x heq.symm
          have hFu : F.Adj u (M.vertexOf (M.τ₀ x)) := by
            have := F.mem_edgeFinset.mp he₁; rwa [← hpair] at this
          have hzw : M.vertexOf (M.τ₀ x) = w := hw_uniq _ hFu
          have he₁_eq : e₁ = e_u_sym := by rw [← hpair, hzw]
          rw [← heq]; congr 1; exact Subtype.ext he₁_eq
      have hnonloop : ∀ x : M.Fl, M.edgeOf x = e_u → M.vertexOf x ≠ M.vertexOf (M.τ₀ x) := by
        intro x hx heq
        have hpair := heMap ⟨e_u_sym, he_u_mem⟩ x hx
        rw [heq] at hpair
        have hu1 : u = M.vertexOf (M.τ₀ x) := by
          have : u ∈ s(M.vertexOf (M.τ₀ x), M.vertexOf (M.τ₀ x)) := by
            rw [hpair]; exact Sym2.mem_mk_left u w
          simpa using this
        have hw1 : w = M.vertexOf (M.τ₀ x) := by
          have : w ∈ s(M.vertexOf (M.τ₀ x), M.vertexOf (M.τ₀ x)) := by
            rw [hpair]; exact Sym2.mem_mk_right u w
          simpa using this
        exact huw.ne (hu1.trans hw1.symm)
      have hreroute : ∀ x : M.Fl, M.edgeOf x = e_u →
          (flagDualGraph M A).Reachable (M.faceOf x) (M.faceOf (M.τ₂ x)) := by
        intro x hx
        have hpair := heMap ⟨e_u_sym, he_u_mem⟩ x hx
        have hu_mem : u ∈ s(M.vertexOf x, M.vertexOf (M.τ₀ x)) := by
          rw [hpair]; exact Sym2.mem_mk_left u w
        obtain ⟨y, hyu, hfy1, hfy2⟩ :
            ∃ y : M.Fl, M.vertexOf y = u ∧ M.faceOf y = M.faceOf x ∧
              M.faceOf (M.τ₂ y) = M.faceOf (M.τ₂ x) := by
          rcases Sym2.mem_iff.mp hu_mem with h1 | h1
          · exact ⟨x, h1.symm, rfl, rfl⟩
          · exact ⟨M.τ₀ x, h1.symm, M.faceOf_τ₀ x, by rw [← M.τ₀_τ₂_apply, M.faceOf_τ₀]⟩
        rw [← hfy1, ← hfy2]
        exact flagVertex_cycle_connected M u A e_u hnonloop hu_cov
          (fun a b => (flagDualGraph M A).Reachable (M.faceOf a) (M.faceOf b))
          (fun _ _ => Reachable.refl _) (fun _ _ _ _ h => h.symm)
          (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
          (fun a _ => by rw [M.faceOf_τ₁])
          (fun a _ hA => by
            by_cases hfeq : M.faceOf a = M.faceOf (M.τ₂ a)
            · rw [hfeq]
            · exact Adj.reachable ⟨hfeq, a, hA, rfl, rfl⟩)
          y (M.τ₂ y) hyu (by rw [M.vertexOf_τ₂, hyu])
      refine @Connected.mk _ _ (fun f₁ f₂ => ?_) hconn'.nonempty
      obtain ⟨p⟩ := hconn'.preconnected f₁ f₂
      induction p with
      | nil => exact Reachable.refl _
      | @cons g₁ g₂ g₃ hg12 _ ihp =>
        refine Reachable.trans ?_ ihp
        obtain ⟨hne, x, hxA', rfl, rfl⟩ := hg12
        rcases hdiff _ hxA' with hxA | hxeu
        · exact Adj.reachable ⟨hne, x, hxA, rfl, rfl⟩
        · exact hreroute x hxeu

/-! ### 3. Subtree flag connectivity (running intersection engine) -/

/-- Flag reachability graph on `{x : M.Fl // M.vertexOf x ∈ S}` allowing `τ₁`, `τ₀` along `E_in`,
and `τ₂` across `E_cross`. -/
private def flagSubtreeRel (M : FlagMap.{0}) (S : Finset M.Vertex)
    (E_in E_cross : Finset M.Edge) :
    SimpleGraph {x : M.Fl // M.vertexOf x ∈ S} where
  Adj a b := a ≠ b ∧
    (b.1 = M.τ₁ a.1 ∨
      (M.edgeOf a.1 ∈ E_in ∧ b.1 = M.τ₀ a.1) ∨
      (M.edgeOf a.1 ∈ E_cross ∧ b.1 = M.τ₂ a.1))
  symm := ⟨by
    rintro a b ⟨hne, h1 | ⟨hin, h0⟩ | ⟨hcr, h2⟩⟩
    · exact ⟨hne.symm, Or.inl (by rw [h1, M.τ₁_apply_apply])⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨by rw [h0, M.edgeOf_τ₀]; exact hin,
        by rw [h0, M.τ₀_apply_apply]⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨by rw [h2, M.edgeOf_τ₂]; exact hcr,
        by rw [h2, M.τ₂_apply_apply]⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma walk_eq_cons_of_ne {V : Type*} {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (q : G.Walk x y) : ∃ (v : V) (h : G.Adj x v) (q' : G.Walk v y), q = Walk.cons h q' := by
  cases q with
  | nil => exact absurd rfl hxy
  | cons h q' => exact ⟨_, h, q', rfl⟩

/-- Deleting a degree-`1` leaf from a finite tree preserves the tree property. -/
private lemma isTree_induce_erase_leaf {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {S : Finset V}
    (hStree : (T.induce (S : Set V)).IsTree)
    {u : V} (hu : u ∈ S) (hdeg1 : (T.induce (S : Set V)).degree ⟨u, hu⟩ = 1)
    {z : V} (hz : z ∈ S) (huz : u ≠ z) :
    (T.induce ((S.erase u : Finset V) : Set V)).IsTree := by
  have hz' : z ∈ S.erase u := Finset.mem_erase.mpr ⟨huz.symm, hz⟩
  have hconn : (T.induce ((S.erase u : Finset V) : Set V)).Connected := by
    refine @Connected.mk _ _ (fun a b => ?_) ⟨⟨z, hz'⟩⟩
    have haS : a.1 ∈ S := Finset.mem_of_mem_erase a.2
    have hbS : b.1 ∈ S := Finset.mem_of_mem_erase b.2
    obtain ⟨p, hp⟩ := hStree.connected.exists_path_of_dist ⟨a.1, haS⟩ ⟨b.1, hbS⟩
    have hnotu : (⟨u, hu⟩ : (S : Set V)) ∉ p.support := by
      intro hu_mem
      have hne_a : (⟨u, hu⟩ : (S : Set V)) ≠ ⟨a.1, haS⟩ := fun h =>
        (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h).symm
      have hne_b : (⟨u, hu⟩ : (S : Set V)) ≠ ⟨b.1, hbS⟩ := fun h =>
        (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h).symm
      let p1 := p.takeUntil ⟨u, hu⟩ hu_mem
      let p2 := p.dropUntil ⟨u, hu⟩ hu_mem
      have hp_eq : p1.append p2 = p := Walk.take_spec p hu_mem
      have hp_nd : p.support.Nodup := hp.1.support_nodup
      obtain ⟨v₁, h1, q1', hq1⟩ := walk_eq_cons_of_ne hne_a p1.reverse
      obtain ⟨v₂, h2, q2', hq2⟩ := walk_eq_cons_of_ne hne_b p2
      have hv12 : v₁ ≠ v₂ := by
        intro heq; subst heq
        have hmem1 : v₁ ∈ p1.support := by
          have hrev_supp : p1.reverse.support = p1.support.reverse := Walk.support_reverse p1
          rw [hq1] at hrev_supp
          exact List.mem_reverse.mp (by rw [← hrev_supp]; simp)
        have hmem2 : v₁ ∈ p2.support.tail := by rw [hq2]; simp
        have hsupp_app : p.support = p1.support ++ p2.support.tail := by
          rw [← hp_eq, Walk.support_append]
        rw [hsupp_app] at hp_nd
        exact List.disjoint_of_nodup_append hp_nd hmem1 hmem2
      have hcard2 : 2 ≤ ((T.induce (S : Set V)).neighborFinset ⟨u, hu⟩).card := by
        have hsub : ({v₁, v₂} : Finset (S : Set V)) ⊆
            (T.induce (S : Set V)).neighborFinset ⟨u, hu⟩ := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [mem_neighborFinset]
          rcases hw with rfl | rfl
          · exact h1
          · exact h2
        calc 2 = ({v₁, v₂} : Finset (S : Set V)).card := (Finset.card_pair hv12).symm
          _ ≤ ((T.induce (S : Set V)).neighborFinset ⟨u, hu⟩).card := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hcard2
      omega
    suffices hlift : ∀ {x y : (S : Set V)} (q : (T.induce (S : Set V)).Walk x y)
        (hx : x.1 ∈ S.erase u) (hy : y.1 ∈ S.erase u),
        (⟨u, hu⟩ : (S : Set V)) ∉ q.support →
        (T.induce ((S.erase u : Finset V) : Set V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ from
      hlift p a.2 b.2 hnotu
    intro x y q
    induction q with
    | nil => intro hx hy _; exact Reachable.refl _
    | @cons x₁ x₂ x₃ h12 q' ih =>
      intro hx1 hx3 hnu
      have hx2_ne : x₂.1 ≠ u := by
        intro h
        have hx2_eq : x₂ = ⟨u, hu⟩ := Subtype.ext h
        exact hnu (List.mem_cons_of_mem _ (hx2_eq ▸ q'.start_mem_support))
      have hx2 : x₂.1 ∈ S.erase u := Finset.mem_erase.mpr ⟨hx2_ne, x₂.2⟩
      have hadj : (T.induce ((S.erase u : Finset V) : Set V)).Adj ⟨x₁.1, hx1⟩ ⟨x₂.1, hx2⟩ := h12
      exact hadj.reachable.trans (ih hx2 hx3 (fun h => hnu (List.mem_cons_of_mem _ h)))
  have hacyc : (T.induce ((S.erase u : Finset V) : Set V)).IsAcyclic := by
    let emb : T.induce ((S.erase u : Finset V) : Set V) ↪g T.induce (S : Set V) :=
      { toFun := fun v => ⟨v.1, Finset.mem_of_mem_erase v.2⟩
        inj' := fun a b h => Subtype.ext (congrArg (fun x : (S : Set V) => x.1) h)
        map_rel_iff' := Iff.rfl }
    exact hStree.isAcyclic.embedding emb
  exact ⟨hconn, hacyc⟩

/-- **Subtree flag connectivity**: if `S ⊆ M.Vertex` induces a tree in `T` with `z ∈ S`,
`E_in(S)` are the `T`-edges with both endpoints in `S`, `e_out` is a non-loop edge at `z`, and
every flag at `S` belongs to `E_in(S) ∪ E_cross` or is an `e_out`-flag at `z`, then
`flagSubtreeRel M S (E_in S) E_cross` is preconnected. -/
private lemma flagSubtree_preconnected (M : FlagMap.{0}) (T : SimpleGraph M.Vertex)
    [DecidableRel T.Adj] (eT : T.edgeFinset → M.Edge)
    (heT : ∀ (e : T.edgeFinset) (x : M.Fl), M.edgeOf x = eT e →
      s(M.vertexOf x, M.vertexOf (M.τ₀ x)) = e.1)
    (z : M.Vertex) (e_out : M.Edge)
    (hnonloop_out : ∀ x : M.Fl, M.edgeOf x = e_out → M.vertexOf x ≠ M.vertexOf (M.τ₀ x))
    (S : Finset M.Vertex) (hzS : z ∈ S) (hStree : (T.induce (S : Set M.Vertex)).IsTree)
    (E_cross : Finset M.Edge)
    (hcov : ∀ x : M.Fl, M.vertexOf x ∈ S →
      M.edgeOf x ∈ ((Finset.univ.filter fun e : T.edgeFinset => ∀ v ∈ e.1, v ∈ S).image eT) ∨
      M.edgeOf x ∈ E_cross ∨ (M.vertexOf x = z ∧ M.edgeOf x = e_out)) :
    (flagSubtreeRel M S
      ((Finset.univ.filter fun e : T.edgeFinset => ∀ v ∈ e.1, v ∈ S).image eT)
      E_cross).Preconnected := by
  classical
  let E_in_fn : Finset M.Vertex → Finset M.Edge := fun U =>
    (Finset.univ.filter fun e : T.edgeFinset => ∀ v ∈ e.1, v ∈ U).image eT
  suffices h : ∀ n : ℕ, ∀ (S : Finset M.Vertex), S.card = n → z ∈ S →
      (T.induce (S : Set M.Vertex)).IsTree →
      ∀ (E_cross : Finset M.Edge),
      (∀ x : M.Fl, M.vertexOf x ∈ S →
        M.edgeOf x ∈ E_in_fn S ∨ M.edgeOf x ∈ E_cross ∨
          (M.vertexOf x = z ∧ M.edgeOf x = e_out)) →
      (flagSubtreeRel M S (E_in_fn S) E_cross).Preconnected from
    h S.card S rfl hzS hStree E_cross hcov
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard hzS hStree E_cross hcov
    -- Reusable single-vertex connectivity helper inside `flagSubtreeRel M S (E_in_fn S) E_cross`:
    have hvert_conn : ∀ (u : M.Vertex) (hu : u ∈ S) (e_b : M.Edge)
        (hnl : ∀ x : M.Fl, M.edgeOf x = e_b → M.vertexOf x ≠ M.vertexOf (M.τ₀ x))
        (hcu : ∀ x : M.Fl, M.vertexOf x = u → M.edgeOf x ∈ E_cross ∨ M.edgeOf x = e_b)
        (x y : M.Fl) (hx : M.vertexOf x = u) (hy : M.vertexOf y = u),
        (flagSubtreeRel M S (E_in_fn S) E_cross).Reachable ⟨x, hx ▸ hu⟩ ⟨y, hy ▸ hu⟩ := by
      intro u hu e_b hnl hcu x y hx hy
      let R : M.Fl → M.Fl → Prop := fun a b =>
        ∀ (ha : M.vertexOf a ∈ S) (hb : M.vertexOf b ∈ S),
          (flagSubtreeRel M S (E_in_fn S) E_cross).Reachable ⟨a, ha⟩ ⟨b, hb⟩
      have hR := flagVertex_cycle_connected M u E_cross e_b hnl hcu R
        (fun a _ ha _ => Reachable.refl (⟨a, ha⟩ : {x : M.Fl // M.vertexOf x ∈ S}))
        (fun a b _ _ hab hb ha => (hab ha hb).symm)
        (fun a b c _ hbu _ hab hbc ha hc => (hab ha (hbu ▸ hu)).trans (hbc (hbu ▸ hu) hc))
        (fun a _ ha h1 => Adj.reachable ⟨fun heq => M.τ₁_ne a (congrArg Subtype.val heq).symm,
          Or.inl rfl⟩)
        (fun a _ hcr ha h2 => Adj.reachable ⟨fun heq => M.τ₂_ne a (congrArg Subtype.val heq).symm,
          Or.inr (Or.inr ⟨hcr, rfl⟩)⟩)
        x y hx hy
      exact hR (hx ▸ hu) (hy ▸ hu)
    by_cases h1 : S.card ≤ 1
    · -- Base case: `S = {z}`, so `E_in_fn S = ∅`!
      have hSz : ∀ v ∈ S, v = z := by
        intro v hv
        have := Finset.card_le_one_iff.mp h1 hv hzS
        exact this
      have hcu : ∀ x : M.Fl, M.vertexOf x = z → M.edgeOf x ∈ E_cross ∨ M.edgeOf x = e_out := by
        intro x hxz
        rcases hcov x (hxz ▸ hzS) with hin | hcr | ⟨_, hout⟩
        · exfalso
          obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hin
          have hall := (Finset.mem_filter.mp he).2
          have hpair := heT e x heq.symm
          have hv1 : M.vertexOf x = z := hxz
          have hv2 : M.vertexOf (M.τ₀ x) = z :=
            hSz _ (hall _ (by rw [← hpair]; exact Sym2.mem_mk_right _ _))
          have hadj := T.mem_edgeFinset.mp e.2
          rw [← hpair, hv1, hv2] at hadj
          exact T.irrefl hadj
        · exact Or.inl hcr
        · exact Or.inr hout
      intro ⟨x, hx⟩ ⟨y, hy⟩
      exact hvert_conn z hzS e_out hnonloop_out hcu x y (hSz _ hx) (hSz _ hy)
    · -- Inductive step: `2 ≤ S.card`, pick a leaf `u ∈ S \ {z}` of `T.induce S`!
      have hnt : Nontrivial (S : Set M.Vertex) := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
      obtain ⟨u₁, u₂, hu12, hdeg1, hdeg2⟩ :=
        @IsTree.exists_ne_and_degree_eq_one _ _ hnt _ _ hStree
      obtain ⟨⟨u, huS⟩, huz, hdegu⟩ :
          ∃ u : (S : Set M.Vertex), u.1 ≠ z ∧ (T.induce (S : Set M.Vertex)).degree u = 1 := by
        by_cases h : u₁.1 = z
        · exact ⟨u₂, fun h2 => hu12 (Subtype.ext (h.trans h2.symm)), hdeg2⟩
        · exact ⟨u₁, h, hdeg1⟩
      -- Unique neighbor `p` of `u` in `T.induce S`:
      obtain ⟨⟨p, hpS⟩, hpu_set⟩ := Finset.card_eq_one.mp
        (by rw [(T.induce (S : Set M.Vertex)).card_neighborFinset_eq_degree]; exact hdegu)
      have hTup : T.Adj u p :=
        (mem_neighborFinset (T.induce (S : Set M.Vertex)) ⟨u, huS⟩ ⟨p, hpS⟩).mp
          (by rw [hpu_set]; simp)
      have hp_uniq : ∀ v : M.Vertex, v ∈ S → T.Adj u v → v = p := fun v hv huv =>
        congrArg Subtype.val (Finset.mem_singleton.mp
          (by
            rw [← hpu_set]
            exact (mem_neighborFinset (T.induce (S : Set M.Vertex)) ⟨u, huS⟩ ⟨v, hv⟩).mpr huv))
      let e_u_sym : T.edgeFinset := ⟨s(u, p), T.mem_edgeFinset.mpr hTup⟩
      let e_u : M.Edge := eT e_u_sym
      have he_u_in : e_u ∈ E_in_fn S := Finset.mem_image.mpr
        ⟨e_u_sym, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact huS
          · exact hpS⟩, rfl⟩
      have hnl_eu : ∀ x : M.Fl, M.edgeOf x = e_u → M.vertexOf x ≠ M.vertexOf (M.τ₀ x) := by
        intro x hx heq
        have hpair := heT e_u_sym x hx
        rw [heq] at hpair
        have hu1 : u = M.vertexOf (M.τ₀ x) := by
          have : u ∈ s(M.vertexOf (M.τ₀ x), M.vertexOf (M.τ₀ x)) := by
            rw [hpair]; exact Sym2.mem_mk_left u p
          simpa using this
        have hp1 : p = M.vertexOf (M.τ₀ x) := by
          have : p ∈ s(M.vertexOf (M.τ₀ x), M.vertexOf (M.τ₀ x)) := by
            rw [hpair]; exact Sym2.mem_mk_right u p
          simpa using this
        exact hTup.ne (hu1.trans hp1.symm)
      -- At leaf `u`, every incident flag has edge in `E_cross ∪ {e_u}`!
      have hcu : ∀ x : M.Fl, M.vertexOf x = u → M.edgeOf x ∈ E_cross ∨ M.edgeOf x = e_u := by
        intro x hxu
        rcases hcov x (hxu ▸ huS) with hin | hcr | ⟨hxz, _⟩
        · right
          obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hin
          have hall := (Finset.mem_filter.mp he).2
          have hpair := heT e x heq.symm
          rw [hxu] at hpair
          have hTu : T.Adj u (M.vertexOf (M.τ₀ x)) := by
            have := T.mem_edgeFinset.mp e.2; rwa [← hpair] at this
          have hvS : M.vertexOf (M.τ₀ x) ∈ S :=
            hall _ (by rw [← hpair]; exact Sym2.mem_mk_right _ _)
          have hvp : M.vertexOf (M.τ₀ x) = p := hp_uniq _ hvS hTu
          rw [← heq]; congr 1; exact Subtype.ext (by rw [← hpair, hvp])
        · exact Or.inl hcr
        · exact absurd (hxu.symm.trans hxz) huz
      -- Apply IH to `S' := S.erase u` and `E_cross' := insert e_u E_cross`!
      let S' := S.erase u
      have hS'card : S'.card < n := by rw [← hScard]; exact Finset.card_erase_lt_of_mem huS
      have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨huz.symm, hzS⟩
      have hS'tree : (T.induce (S' : Set M.Vertex)).IsTree :=
        isTree_induce_erase_leaf hStree huS hdegu hzS huz
      have hcov' : ∀ x : M.Fl, M.vertexOf x ∈ S' →
          M.edgeOf x ∈ E_in_fn S' ∨ M.edgeOf x ∈ insert e_u E_cross ∨
            (M.vertexOf x = z ∧ M.edgeOf x = e_out) := by
        intro x hxS'
        have hxS : M.vertexOf x ∈ S := Finset.mem_of_mem_erase hxS'
        rcases hcov x hxS with hin | hcr | hout
        · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hin
          have hall := (Finset.mem_filter.mp he).2
          by_cases hu_in : u ∈ e.1
          · right; left; apply Finset.mem_insert.mpr; left
            -- Any `T`-edge in `S` containing `u` must be `e_u_sym`!
            have hpair := heT e x heq.symm
            have hxu_ne : M.vertexOf x ≠ u := (Finset.mem_erase.mp hxS').1
            have hτ₀_u : M.vertexOf (M.τ₀ x) = u := by
              rw [← hpair] at hu_in
              rcases Sym2.mem_iff.mp hu_in with h | h
              · exact absurd h.symm hxu_ne
              · exact h.symm
            have hTu : T.Adj u (M.vertexOf x) := by
              have := T.mem_edgeFinset.mp e.2
              rw [← hpair, hτ₀_u, Sym2.eq_swap] at this; exact this
            have hxp : M.vertexOf x = p := hp_uniq _ hxS hTu
            rw [← heq]; congr 1
            exact Subtype.ext (by rw [← hpair, hτ₀_u, hxp, Sym2.eq_swap])
          · left
            refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
            intro v hv
            exact Finset.mem_erase.mpr ⟨fun hvu => hu_in (hvu ▸ hv), hall v hv⟩
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hcr))
        · exact Or.inr (Or.inr hout)
      have hIH := ih S'.card hS'card S' rfl hzS' hS'tree (insert e_u E_cross) hcov'
      -- Lift any reachability in `flagSubtreeRel M S' (E_in_fn S') (insert e_u E_cross)` to `S`:
      have hEin_sub : E_in_fn S' ⊆ E_in_fn S := by
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun v hv => Finset.mem_of_mem_erase ((Finset.mem_filter.mp he').2 v hv)⟩, rfl⟩
      have hlift : ∀ a b : {x : M.Fl // M.vertexOf x ∈ S'},
          (flagSubtreeRel M S (E_in_fn S) E_cross).Reachable
            ⟨a.1, Finset.mem_of_mem_erase a.2⟩ ⟨b.1, Finset.mem_of_mem_erase b.2⟩ := by
        intro a b
        obtain ⟨q⟩ := hIH a b
        induction q with
        | nil => exact Reachable.refl _
        | @cons a₁ a₂ a₃ h12 _ ihq =>
          refine Reachable.trans ?_ ihq
          obtain ⟨hne, h1 | ⟨hin, h0⟩ | ⟨hcr, h2⟩⟩ := h12
          · exact Adj.reachable ⟨fun h => hne (Subtype.ext
                (congrArg (Subtype.val : {x : M.Fl // M.vertexOf x ∈ S} → M.Fl) h)), Or.inl h1⟩
          · exact Adj.reachable ⟨fun h => hne (Subtype.ext
                (congrArg (Subtype.val : {x : M.Fl // M.vertexOf x ∈ S} → M.Fl) h)),
              Or.inr (Or.inl ⟨hEin_sub hin, h0⟩)⟩
          · rcases Finset.mem_insert.mp hcr with heq_eu | hcr'
            · -- Reroute `a₁ --τ₂--> a₂` across `e_u` via leaf `u`!
              have hpair := heT e_u_sym a₁.1 heq_eu
              have ha1_ne : M.vertexOf a₁.1 ≠ u := (Finset.mem_erase.mp a₁.2).1
              have hτ0_u : M.vertexOf (M.τ₀ a₁.1) = u := by
                have hu_in : u ∈ s(M.vertexOf a₁.1, M.vertexOf (M.τ₀ a₁.1)) := by
                  rw [hpair]; exact Sym2.mem_mk_left u p
                rcases Sym2.mem_iff.mp hu_in with h | h
                · exact absurd h.symm ha1_ne
                · exact h.symm
              have hτ0_a2_u : M.vertexOf (M.τ₀ a₂.1) = u := by
                rw [h2, M.τ₀_τ₂_apply, M.vertexOf_τ₂, hτ0_u]
              have r1 : (flagSubtreeRel M S (E_in_fn S) E_cross).Reachable
                  ⟨a₁.1, Finset.mem_of_mem_erase a₁.2⟩ ⟨M.τ₀ a₁.1, hτ0_u ▸ huS⟩ :=
                Adj.reachable ⟨fun h => M.τ₀_ne a₁.1 (congrArg Subtype.val h).symm,
                  Or.inr (Or.inl ⟨heq_eu ▸ he_u_in, rfl⟩)⟩
              have r2 : (flagSubtreeRel M S (E_in_fn S) E_cross).Reachable
                  ⟨M.τ₀ a₁.1, hτ0_u ▸ huS⟩ ⟨M.τ₀ a₂.1, hτ0_a2_u ▸ huS⟩ :=
                hvert_conn u huS e_u hnl_eu hcu (M.τ₀ a₁.1) (M.τ₀ a₂.1) hτ0_u hτ0_a2_u
              have r3 : (flagSubtreeRel M S (E_in_fn S) E_cross).Reachable
                  ⟨M.τ₀ a₂.1, hτ0_a2_u ▸ huS⟩ ⟨a₂.1, Finset.mem_of_mem_erase a₂.2⟩ :=
                Adj.reachable ⟨fun h => M.τ₀_ne a₂.1 (congrArg Subtype.val h),
                  Or.inr (Or.inl ⟨by rw [M.edgeOf_τ₀, h2, M.edgeOf_τ₂, heq_eu]; exact he_u_in,
                    (M.τ₀_apply_apply a₂.1).symm⟩)⟩
              exact (r1.trans r2).trans r3
            · exact Adj.reachable ⟨fun h => hne (Subtype.ext
                  (congrArg (Subtype.val : {x : M.Fl // M.vertexOf x ∈ S} → M.Fl) h)),
                Or.inr (Or.inr ⟨hcr', h2⟩)⟩
      -- Pick a bridge flag `a_u` of `e_u` at `u` connecting `u` to `p ∈ S'`:
      obtain ⟨x₀, hx₀⟩ := M.edgeOf_surjective e_u
      have hpair0 := heT e_u_sym x₀ hx₀
      have hu_in0 : u ∈ s(M.vertexOf x₀, M.vertexOf (M.τ₀ x₀)) := by
        rw [hpair0]; exact Sym2.mem_mk_left u p
      obtain ⟨a_u, hau_e, hau_v⟩ : ∃ a_u : M.Fl, M.edgeOf a_u = e_u ∧ M.vertexOf a_u = u := by
        rcases Sym2.mem_iff.mp hu_in0 with h | h
        · exact ⟨x₀, hx₀, h.symm⟩
        · exact ⟨M.τ₀ x₀, by rw [M.edgeOf_τ₀, hx₀], h.symm⟩
      have hτ0_au_p : M.vertexOf (M.τ₀ a_u) = p := by
        have hp_in : p ∈ s(M.vertexOf a_u, M.vertexOf (M.τ₀ a_u)) := by
          rw [heT e_u_sym a_u hau_e]; exact Sym2.mem_mk_right u p
        rcases Sym2.mem_iff.mp hp_in with h | h
        · exact absurd (h.trans hau_v) hTup.ne.symm
        · exact h.symm
      have hpS' : p ∈ S' := Finset.mem_erase.mpr ⟨hTup.ne.symm, hpS⟩
      have hto_base : ∀ a : {x : M.Fl // M.vertexOf x ∈ S},
          (flagSubtreeRel M S (E_in_fn S) E_cross).Reachable a ⟨M.τ₀ a_u, hτ0_au_p ▸ hpS⟩ := by
        intro a
        by_cases ha : M.vertexOf a.1 = u
        · have r1 := hvert_conn u huS e_u hnl_eu hcu a.1 a_u ha hau_v
          have r2 : (flagSubtreeRel M S (E_in_fn S) E_cross).Reachable
              ⟨a_u, hau_v ▸ huS⟩ ⟨M.τ₀ a_u, hτ0_au_p ▸ hpS⟩ :=
            Adj.reachable ⟨fun h => M.τ₀_ne a_u (congrArg Subtype.val h).symm,
              Or.inr (Or.inl ⟨hau_e ▸ he_u_in, rfl⟩)⟩
          exact r1.trans r2
        · have ha' : M.vertexOf a.1 ∈ S' := Finset.mem_erase.mpr ⟨ha, a.2⟩
          exact hlift ⟨a.1, ha'⟩ ⟨M.τ₀ a_u, hτ0_au_p ▸ hpS'⟩
      intro a b
      exact (hto_base a).trans (hto_base b).symm

/-! ### 4. Face/edge vertex counts and layered treewidth theorem -/

private def faceVerts (M : FlagMap.{0}) (f : M.Face) : Finset M.Vertex :=
  (Finset.univ.filter fun x : M.Fl => M.faceOf x = f).image M.vertexOf

private lemma card_faceVerts_le_faceDegree (M : FlagMap.{0}) (f : M.Face) :
    (faceVerts M f).card ≤ M.faceDegree f := by
  -- Factor `M.vertexOf` through `M.cornerOf`: `M.vertexOf (M.τ₁ x) = M.vertexOf x`!
  let cornersOnF : Finset M.Corner :=
    (Finset.univ.filter fun x : M.Fl => M.faceOf x = f).image M.cornerOf
  have hcard_c : 2 * cornersOnF.card = 2 * M.faceDegree f := by
    rw [← M.card_face_fiber f]
    have hsum : (Finset.univ.filter fun x : M.Fl => M.faceOf x = f).card =
        ∑ c ∈ cornersOnF,
          ((Finset.univ.filter fun x : M.Fl => M.faceOf x = f).filter
            fun x => M.cornerOf x = c).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, cornersOnF]
        exact ⟨fun hx => ⟨M.cornerOf x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro c₁ _ c₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfib2 : ∀ c ∈ cornersOnF,
        ((Finset.univ.filter fun x : M.Fl => M.faceOf x = f).filter
          fun x => M.cornerOf x = c).card = 2 := by
      intro c hc
      obtain ⟨x₀, hx₀f, rfl⟩ := Finset.mem_image.mp hc
      have hx₀ : M.faceOf x₀ = f := (Finset.mem_filter.mp hx₀f).2
      have hset : ((Finset.univ.filter fun x : M.Fl => M.faceOf x = f).filter
          fun x => M.cornerOf x = M.cornerOf x₀) =
          (Finset.univ.filter fun x : M.Fl => M.cornerOf x = M.cornerOf x₀) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hyc
        rcases M.cornerOf_eq_cornerOf_iff.mp hyc with rfl | rfl
        · exact hx₀
        · rw [M.faceOf_τ₁, hx₀]
      rw [hset, M.card_corner_fiber]
    rw [hsum, Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub : faceVerts M f ⊆ cornersOnF.image M.cornerVertex := by
    intro v hv
    obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨M.cornerOf x, Finset.mem_image.mpr ⟨x, hxf, rfl⟩,
      M.cornerVertex_cornerOf x⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

private def edgeVerts (M : FlagMap.{0}) (e : M.Edge) : Finset M.Vertex :=
  (Finset.univ.filter fun x : M.Fl => M.edgeOf x = e).image M.vertexOf

private lemma card_edgeVerts_le_two (M : FlagMap.{0}) (e : M.Edge) :
    (edgeVerts M e).card ≤ 2 := by
  obtain ⟨x, rfl⟩ := M.edgeOf_surjective e
  have hsub : edgeVerts M (M.edgeOf x) ⊆ {M.vertexOf x, M.vertexOf (M.τ₀ x)} := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hye : M.edgeOf y = M.edgeOf x := (Finset.mem_filter.mp hy).2
    rcases M.edgeOf_eq_edgeOf_iff.mp hye with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp [M.vertexOf_τ₂]
    · simp [M.τ₀_τ₂_apply, M.vertexOf_τ₂]
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- Helper: running-intersection preconnectedness for the cotree decomposition on a triangulated
connected flag map `M`. -/
private lemma cotreeBag_preconnected (M : FlagMap.{0})
    (GM : SimpleGraph M.Vertex) (hGM_conn : GM.Connected)
    (r₀ : M.Vertex)
    (T : SimpleGraph M.Vertex) [DecidableRel T.Adj]
    (hT_eq : T = bfsTree hGM_conn r₀)
    (eT : T.edgeFinset → M.Edge)
    (heT : ∀ (e : T.edgeFinset) (x : M.Fl), M.edgeOf x = eT e →
      s(M.vertexOf x, M.vertexOf (M.τ₀ x)) = e.1)
    (T_dual : SimpleGraph M.Face) [DecidableRel T_dual.Adj]
    (hTdual_tree : T_dual.IsTree)
    (eC : T_dual.edgeFinset → M.Edge)
    (heC_faces : ∀ (e : T_dual.edgeFinset) (x : M.Fl), M.edgeOf x = eC e →
      s(M.faceOf x, M.faceOf (M.τ₂ x)) = e.1)
    (cotreeVerts cotreeSpine : Finset M.Vertex)
    (bagFn : M.Face → Finset M.Vertex)
    (hcotreeVerts : cotreeVerts =
      (Finset.univ \ (Finset.univ.image eT ∪ Finset.univ.image eC)).biUnion (edgeVerts M))
    (hcotreeSpine : cotreeSpine = cotreeVerts.biUnion (bfsPath hGM_conn r₀))
    (hbagFn : ∀ f, bagFn f = cotreeSpine ∪ (faceVerts M f).biUnion (bfsPath hGM_conn r₀))
    (z : M.Vertex) :
    (T_dual.induce {f : M.Face | z ∈ bagFn f}).Preconnected := by
  classical
  have hlift_all : (∀ f : M.Face, z ∈ bagFn f) →
      (T_dual.induce {f : M.Face | z ∈ bagFn f}).Preconnected := by
    intro hall ⟨f₁, _⟩ ⟨f₂, _⟩
    obtain ⟨p⟩ := hTdual_tree.connected f₁ f₂
    suffices hlift : ∀ {a b : M.Face} (q : T_dual.Walk a b),
        (T_dual.induce {f : M.Face | z ∈ bagFn f}).Reachable ⟨a, hall a⟩ ⟨b, hall b⟩ from hlift p
    intro a b q
    induction q with
    | nil => exact Reachable.refl _
    | @cons a₁ a₂ a₃ h12 _ ihq =>
      have hadj : (T_dual.induce {f : M.Face | z ∈ bagFn f}).Adj ⟨a₁, hall a₁⟩ ⟨a₂, hall a₂⟩ := h12
      exact hadj.reachable.trans ihq
  by_cases hspine : z ∈ cotreeSpine
  · exact hlift_all fun f => by rw [hbagFn]; exact Finset.mem_union_left _ hspine
  by_cases hz0 : z = r₀
  · refine hlift_all fun f => ?_
    rw [hbagFn]
    obtain ⟨x, rfl⟩ := M.faceOf_surjective f
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨M.vertexOf x,
      Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩)
    rw [hz0]
    exact root_mem_bfsPath hGM_conn r₀ (M.vertexOf x)
  let ET : Finset M.Edge := Finset.univ.image eT
  let EC : Finset M.Edge := Finset.univ.image eC
  let X : Finset M.Edge := Finset.univ \ (ET ∪ EC)
  let S := bfsSubtree hGM_conn r₀ z
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, self_mem_bfsPath hGM_conn r₀ z⟩
  have hStree : (T.induce (S : Set M.Vertex)).IsTree := by
    rw [hT_eq]; exact bfsSubtree_isTree hGM_conn r₀ z
  have hT_z_par : T.Adj z (bfsParent hGM_conn r₀ z) := by
    rw [hT_eq]; exact Or.inl ⟨hz0, rfl⟩
  let e_out_sym : T.edgeFinset := ⟨s(z, bfsParent hGM_conn r₀ z), T.mem_edgeFinset.mpr hT_z_par⟩
  let e_out : M.Edge := eT e_out_sym
  have hnl_out : ∀ x : M.Fl, M.edgeOf x = e_out → M.vertexOf x ≠ M.vertexOf (M.τ₀ x) := by
    intro x hx heq
    have hpair := heT e_out_sym x hx
    rw [heq] at hpair
    have h1 : z = M.vertexOf (M.τ₀ x) := by
      have : z ∈ s(M.vertexOf (M.τ₀ x), M.vertexOf (M.τ₀ x)) := by
        rw [hpair]; exact Sym2.mem_mk_left _ _
      simpa using this
    have h2 : bfsParent hGM_conn r₀ z = M.vertexOf (M.τ₀ x) := by
      have : bfsParent hGM_conn r₀ z ∈ s(M.vertexOf (M.τ₀ x), M.vertexOf (M.τ₀ x)) := by
        rw [hpair]; exact Sym2.mem_mk_right _ _
      simpa using this
    exact hT_z_par.ne (h1.trans h2.symm)
  have hcov : ∀ x : M.Fl, M.vertexOf x ∈ S →
      M.edgeOf x ∈ ((Finset.univ.filter fun e : T.edgeFinset => ∀ v ∈ e.1, v ∈ S).image eT) ∨
      M.edgeOf x ∈ EC ∨ (M.vertexOf x = z ∧ M.edgeOf x = e_out) := by
    intro x hxS
    by_cases hETx : M.edgeOf x ∈ ET
    · obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hETx
      have hpair := heT e x heq.symm
      by_cases hτS : M.vertexOf (M.τ₀ x) ∈ S
      · left
        refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
        intro v hv
        rw [← hpair] at hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hxS
        · exact hτS
      · right; right
        have hTadj : (bfsTree hGM_conn r₀).Adj (M.vertexOf x) (M.vertexOf (M.τ₀ x)) := by
          have := T.mem_edgeFinset.mp e.2
          rw [← hpair, hT_eq] at this; exact this
        obtain ⟨hxz, hτp⟩ := bfsSubtree_boundary_edge hGM_conn hTadj hxS hτS
        refine ⟨hxz, ?_⟩
        rw [← heq]; congr 1
        exact Subtype.ext (by rw [← hpair, hxz, hτp])
    · by_cases hECx : M.edgeOf x ∈ EC
      · exact Or.inr (Or.inl hECx)
      · exfalso
        have hXx : M.edgeOf x ∈ X := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, by simp [hETx, hECx]⟩
        have hv_cotree : M.vertexOf x ∈ cotreeVerts := by
          rw [hcotreeVerts]
          exact Finset.mem_biUnion.mpr ⟨M.edgeOf x, hXx, Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
        have hmem_spine : z ∈ cotreeSpine := by
          rw [hcotreeSpine]
          exact Finset.mem_biUnion.mpr ⟨M.vertexOf x, hv_cotree, (Finset.mem_filter.mp hxS).2⟩
        exact hspine hmem_spine
  have hFpre := flagSubtree_preconnected M T eT heT z e_out hnl_out S hzS hStree EC hcov
  have hface_flag : ∀ f : M.Face, z ∈ bagFn f →
    ∃ x : M.Fl, M.vertexOf x ∈ S ∧ M.faceOf x = f := by
    intro f hf
    rw [hbagFn] at hf
    have hf' : z ∈ (faceVerts M f).biUnion (bfsPath hGM_conn r₀) :=
      (Finset.mem_union.mp hf).resolve_left hspine
    obtain ⟨v, hv_f, hz_path⟩ := Finset.mem_biUnion.mp hf'
    obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hv_f
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_path⟩, (Finset.mem_filter.mp hxf).2⟩
  have hflag_face : ∀ x : M.Fl, M.vertexOf x ∈ S → z ∈ bagFn (M.faceOf x) := by
    intro x hxS
    rw [hbagFn]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨M.vertexOf x,
      Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩,
      (Finset.mem_filter.mp hxS).2⟩)
  intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
  obtain ⟨x₁, hx₁S, rfl⟩ := hface_flag f₁ hf₁
  obtain ⟨x₂, hx₂S, rfl⟩ := hface_flag f₂ hf₂
  obtain ⟨p⟩ := hFpre ⟨x₁, hx₁S⟩ ⟨x₂, hx₂S⟩
  suffices hwalk : ∀ {a b : {x : M.Fl // M.vertexOf x ∈ S}}
      (q : (flagSubtreeRel M S
        ((Finset.univ.filter fun e : T.edgeFinset => ∀ v ∈ e.1, v ∈ S).image eT) EC).Walk a b),
      (T_dual.induce {f : M.Face | z ∈ bagFn f}).Reachable
        ⟨M.faceOf a.1, hflag_face a.1 a.2⟩ ⟨M.faceOf b.1, hflag_face b.1 b.2⟩ from hwalk p
  intro a b q
  induction q with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ihp =>
    refine Reachable.trans ?_ ihp
    obtain ⟨_, h1 | ⟨_, h0⟩ | ⟨hcr, h2⟩⟩ := hab
    · have hfeq : M.faceOf b.1 = M.faceOf a.1 := by rw [h1, M.faceOf_τ₁]
      exact (by congr 1; exact hfeq.symm :
        (⟨M.faceOf a.1, hflag_face a.1 a.2⟩ : {f | z ∈ bagFn f}) =
          ⟨M.faceOf b.1, hflag_face b.1 b.2⟩) ▸ Reachable.refl _
    · have hfeq : M.faceOf b.1 = M.faceOf a.1 := by rw [h0, M.faceOf_τ₀]
      exact (by congr 1; exact hfeq.symm :
        (⟨M.faceOf a.1, hflag_face a.1 a.2⟩ : {f | z ∈ bagFn f}) =
          ⟨M.faceOf b.1, hflag_face b.1 b.2⟩) ▸ Reachable.refl _
    · by_cases hfeq : M.faceOf a.1 = M.faceOf b.1
      · exact (by congr 1 :
          (⟨M.faceOf a.1, hflag_face a.1 a.2⟩ : {f | z ∈ bagFn f}) =
            ⟨M.faceOf b.1, hflag_face b.1 b.2⟩) ▸ Reachable.refl _
      · obtain ⟨ec, _, hec⟩ := Finset.mem_image.mp hcr
        have hfpair := heC_faces ec a.1 hec.symm
        have hadj : T_dual.Adj (M.faceOf a.1) (M.faceOf b.1) := by
          rw [h2]
          have := T_dual.mem_edgeFinset.mp ec.2
          rwa [← hfpair] at this
        exact Adj.reachable hadj

/-- **Layered treewidth of bounded Euler genus graphs**: for any connected finite graph `G` with
`HasEulerGenusLe G g`, any BFS root `v₀`, and any strip `bfsStrip G v₀ a w`, the induced subgraph
admits a `RootedTreeDecomposition` whose every bag has cardinality at most `(2 * g + 3) * w`. -/
theorem hasTreewidth_bfsStrip_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {g : ℕ} (hconn : G.Connected) (hG : HasEulerGenusLe G g)
    (v₀ : V) (a w : ℕ) :
    ∃ (n : ℕ) (R : (G.induce (bfsStrip G v₀ a w)).RootedTreeDecomposition n),
      ∀ i, (R.bag i).card ≤ (2 * g + 3) * w := by
  classical
  have := Fintype.ofFinite V
  -- Degenerate cases: `w = 0` or `Fintype.card V ≤ 1`.
  by_cases hw0 : w = 0
  · subst hw0
    have hempty : IsEmpty (bfsStrip G v₀ a 0) := ⟨fun ⟨_, h⟩ => by dsimp [bfsStrip] at h; omega⟩
    let D := TreeDecomposition.singleBag (G.induce (bfsStrip G v₀ a 0))
    obtain ⟨n, R, e, hbag, _⟩ := D.exists_rooted
    refine ⟨n, R, fun i => ?_⟩
    rw [hbag]
    have h0 : (D.bag (e i)).card ≤ Fintype.card (bfsStrip G v₀ a 0) := Finset.card_le_univ _
    rw [Fintype.card_eq_zero] at h0
    omega
  by_cases hcard1 : Fintype.card V ≤ 1
  · let D := TreeDecomposition.singleBag (G.induce (bfsStrip G v₀ a w))
    obtain ⟨n, R, e, hbag, _⟩ := D.exists_rooted
    refine ⟨n, R, fun i => ?_⟩
    rw [hbag]
    have hle : (D.bag (e i)).card ≤ Fintype.card V :=
      (Finset.card_le_univ _).trans (Fintype.card_subtype_le _)
    have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
    have hmul : 1 ≤ (2 * g + 3) * w := by nlinarith
    omega
  -- Main case: `2 ≤ Fintype.card V` and `1 ≤ w`.
  have hcard2 : 2 ≤ Fintype.card V := by omega
  obtain ⟨M₀, φ, hM₀conn, h2chi₀, _, _⟩ :=
    exists_connected_flagMap_of_hasEulerGenusLe hconn hcard2 hG
  obtain ⟨M, eV, hMconn, hchi_eq, htri, hM₀_le_M⟩ :=
    exists_triangulated_flagMap M₀ hM₀conn
  have h2chi : 2 - flagEulerChar M ≤ (g : ℤ) := by omega
  -- Transport `G` onto `M.Vertex` via `ψ := φ.toEquiv.trans eV : V ≃ M.Vertex`.
  let ψ : V ≃ M.Vertex := φ.toEquiv.trans eV
  let GM : SimpleGraph M.Vertex := G.map ψ.toEmbedding
  let isoG : G ≃g GM :=
    { toEquiv := ψ
      map_rel_iff' := by
        intro u v
        simp only [GM, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, a, b, hab, ha, hb⟩
          rw [← ψ.injective ha, ← ψ.injective hb]
          exact hab
        · intro h
          exact ⟨fun heq => h.ne (ψ.injective heq), u, v, h, rfl, rfl⟩ }
  have hGM_conn : GM.Connected := isoG.connected_iff.mp hconn
  have hGM_le : GM ≤ flagUnderlyingGraph M := by
    intro u v huv
    have hGuv : G.Adj (ψ.symm u) (ψ.symm v) := by
      rw [← isoG.map_rel_iff]; simpa [isoG] using huv
    have hM₀uv : (flagUnderlyingGraph M₀).Adj (φ (ψ.symm u)) (φ (ψ.symm v)) :=
      φ.map_rel_iff.mpr hGuv
    have h1 := hM₀_le_M (φ (ψ.symm u)) (φ (ψ.symm v)) hM₀uv
    have hu : eV (φ (ψ.symm u)) = u := ψ.apply_symm_apply u
    have hv : eV (φ (ψ.symm v)) = v := ψ.apply_symm_apply v
    rwa [hu, hv] at h1
  let r₀ : M.Vertex := ψ v₀
  let T : SimpleGraph M.Vertex := bfsTree hGM_conn r₀
  have hT_le : T ≤ GM := bfsTree_le hGM_conn r₀
  have hT_tree : T.IsTree := bfsTree_isTree hGM_conn r₀
  -- Map each edge of `T` to a witnessing `M.Edge`.
  have hex_eT : ∀ e : T.edgeFinset, ∃ em : M.Edge, ∀ x : M.Fl, M.edgeOf x = em →
      s(M.vertexOf x, M.vertexOf (M.τ₀ x)) = e.1 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (flagUnderlyingGraph M).Adj u v := hGM_le (hT_le (T.mem_edgeFinset.mp he))
      obtain ⟨_, x, hxu, hxv⟩ := (flagUnderlyingGraph_adj M).mp huv
      refine ⟨M.edgeOf x, fun y hy => ?_⟩
      rcases M.edgeOf_eq_edgeOf_iff.mp hy.symm with rfl | rfl | rfl | rfl
      · rw [hxu, hxv]
      · rw [M.τ₀_apply_apply, hxu, hxv, Sym2.eq_swap]
      · rw [M.vertexOf_τ₂, M.τ₀_τ₂_apply, M.vertexOf_τ₂, hxu, hxv]
      · rw [M.τ₀_apply_apply, M.τ₀_τ₂_apply, M.vertexOf_τ₂, M.vertexOf_τ₂, hxu, hxv, Sym2.eq_swap]
  let eT : T.edgeFinset → M.Edge := fun e => Classical.choose (hex_eT e)
  have heT : ∀ (e : T.edgeFinset) (x : M.Fl), M.edgeOf x = eT e →
      s(M.vertexOf x, M.vertexOf (M.τ₀ x)) = e.1 := fun e => Classical.choose_spec (hex_eT e)
  have heT_inj : Function.Injective eT := by
    intro e₁ e₂ h
    obtain ⟨x, hx⟩ := M.edgeOf_surjective (eT e₁)
    exact Subtype.ext ((heT e₁ x hx).symm.trans (heT e₂ x (hx.trans h)))
  let ET : Finset M.Edge := Finset.univ.image eT
  have hET_card : ET.card = M.vertexCount - 1 := by
    rw [Finset.card_image_of_injective _ heT_inj, Finset.card_univ, Fintype.card_coe]
    have htree_c := (isTree_iff_connected_and_card (G := T)).mp hT_tree |>.2
    have hce : Nat.card T.edgeSet = T.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    have hcv : Nat.card M.Vertex = M.vertexCount := by
      rw [Nat.card_eq_fintype_card, FlagMap.vertexCount_def]
    omega
  -- Dual spanning tree `T_dual` on `M.Face` inside `flagDualGraph M (ETᶜ)`.
  have hDualConn : (flagDualGraph M (Finset.univ \ ET)).Connected :=
    flagDualCompl_connected M hMconn T hT_tree.isAcyclic eT heT
  obtain ⟨T_dual, hTdual_le, hTdual_tree⟩ := hDualConn.exists_isTree_le
  have hex_eC : ∀ e : T_dual.edgeFinset, ∃ em : M.Edge, em ∈ Finset.univ \ ET ∧
      ∀ x : M.Fl, M.edgeOf x = em → s(M.faceOf x, M.faceOf (M.τ₂ x)) = e.1 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ f₁ f₂ =>
      obtain ⟨_, x, hxA, hf1, hf2⟩ := hTdual_le (T_dual.mem_edgeFinset.mp he)
      refine ⟨M.edgeOf x, hxA, fun y hy => ?_⟩
      rcases M.edgeOf_eq_edgeOf_iff.mp hy.symm with rfl | rfl | rfl | rfl
      · rw [hf1, hf2]
      · rw [M.faceOf_τ₀, ← M.τ₀_τ₂_apply, M.faceOf_τ₀, hf1, hf2]
      · rw [M.τ₂_apply_apply, hf1, hf2, Sym2.eq_swap]
      · rw [M.faceOf_τ₀, M.τ₀_τ₂_apply, M.τ₂_apply_apply, M.faceOf_τ₀, hf1, hf2, Sym2.eq_swap]
  let eC : T_dual.edgeFinset → M.Edge := fun e => Classical.choose (hex_eC e)
  have heC_mem : ∀ e : T_dual.edgeFinset, eC e ∈ Finset.univ \ ET :=
    fun e => (Classical.choose_spec (hex_eC e)).1
  have heC_faces : ∀ (e : T_dual.edgeFinset) (x : M.Fl), M.edgeOf x = eC e →
      s(M.faceOf x, M.faceOf (M.τ₂ x)) = e.1 :=
    fun e => (Classical.choose_spec (hex_eC e)).2
  have heC_inj : Function.Injective eC := by
    intro e₁ e₂ h
    obtain ⟨x, hx⟩ := M.edgeOf_surjective (eC e₁)
    exact Subtype.ext ((heC_faces e₁ x hx).symm.trans (heC_faces e₂ x (hx.trans h)))
  let EC : Finset M.Edge := Finset.univ.image eC
  have hEC_card : EC.card = M.faceCount - 1 := by
    rw [Finset.card_image_of_injective _ heC_inj, Finset.card_univ, Fintype.card_coe]
    have htree_c := (isTree_iff_connected_and_card (G := T_dual)).mp hTdual_tree |>.2
    have hce : Nat.card T_dual.edgeSet = T_dual.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    have hcf : Nat.card M.Face = M.faceCount := by
      rw [Nat.card_eq_fintype_card, FlagMap.faceCount_def]
    omega
  have hdisj_TC : Disjoint ET EC := by
    rw [Finset.disjoint_right]
    intro e heC heT'
    obtain ⟨ec, _, rfl⟩ := Finset.mem_image.mp heC
    exact (Finset.mem_sdiff.mp (heC_mem ec)).2 heT'
  -- Cotree edge set `X = univ \ (ET ∪ EC)` has `X.card ≤ g`!
  let X : Finset M.Edge := Finset.univ \ (ET ∪ EC)
  have hX_card : X.card ≤ g := by
    have hVpos : 1 ≤ M.vertexCount := by
      rw [FlagMap.vertexCount_def]
      have : Fintype.card M.Vertex = Fintype.card V := Fintype.card_congr ψ.symm
      omega
    have hFpos : 1 ≤ M.faceCount := by
      rw [FlagMap.faceCount_def]
      exact Fintype.card_pos_iff.mpr hDualConn.nonempty
    have hsub : ET ∪ EC ⊆ (Finset.univ : Finset M.Edge) := Finset.subset_univ _
    have hcard_u : (ET ∪ EC).card = ET.card + EC.card := Finset.card_union_of_disjoint hdisj_TC
    have hXeq : X.card = M.edgeCount - (ET.card + EC.card) := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, ← FlagMap.edgeCount_def, hcard_u]
    have hchi := flagEulerChar_eq M
    omega
  -- Cotree tree decomposition of `GM` on `M.Face` with tree `T_dual`!
  let cotreeVerts : Finset M.Vertex := X.biUnion (edgeVerts M)
  let cotreeSpine : Finset M.Vertex := cotreeVerts.biUnion (bfsPath hGM_conn r₀)
  let bagFn : M.Face → Finset M.Vertex := fun f =>
    cotreeSpine ∪ (faceVerts M f).biUnion (bfsPath hGM_conn r₀)
  have hD_exists_mem : ∀ v : M.Vertex, ∃ f : M.Face, v ∈ bagFn f := by
    intro v
    obtain ⟨x, rfl⟩ := M.vertexOf_surjective v
    refine ⟨M.faceOf x, Finset.mem_union_right _ ?_⟩
    exact Finset.mem_biUnion.mpr ⟨M.vertexOf x, Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩,
      self_mem_bfsPath hGM_conn r₀ _⟩
  have hD_exists_adj : ∀ ⦃u v : M.Vertex⦄, GM.Adj u v →
    ∃ f : M.Face, u ∈ bagFn f ∧ v ∈ bagFn f := by
    intro u v huv
    obtain ⟨_, x, hxu, hxv⟩ := (flagUnderlyingGraph_adj M).mp (hGM_le huv)
    refine ⟨M.faceOf x, Finset.mem_union_right _ ?_, Finset.mem_union_right _ ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hxu⟩, self_mem_bfsPath hGM_conn r₀ u⟩
    · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_image.mpr
        ⟨M.τ₀ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.faceOf_τ₀ x⟩, hxv⟩,
        self_mem_bfsPath hGM_conn r₀ v⟩
  have hD_preconn : ∀ z : M.Vertex, (T_dual.induce {f : M.Face | z ∈ bagFn f}).Preconnected :=
    fun z => cotreeBag_preconnected M GM hGM_conn r₀ T rfl eT heT T_dual hTdual_tree eC heC_faces
      cotreeVerts cotreeSpine bagFn rfl rfl (fun _ => rfl) z
  -- Assemble `D_GM : GM.TreeDecomposition M.Face` and pull back to `G.induce (bfsStrip G v₀ a w)`!
  let D_GM : GM.TreeDecomposition M.Face :=
    { tree := T_dual
      isTree := hTdual_tree
      bag := bagFn
      exists_mem_bag := hD_exists_mem
      exists_adj_mem_bag := hD_exists_adj
      preconnected_bag := hD_preconn }
  let inclHom : G.induce (bfsStrip G v₀ a w) →g GM :=
    { toFun := fun v => ψ v.1
      map_rel' := fun h => isoG.map_rel_iff.mpr h }
  have hincl_inj : Function.Injective inclHom := fun u v h => Subtype.ext (ψ.injective h)
  let D_strip : (G.induce (bfsStrip G v₀ a w)).TreeDecomposition M.Face :=
    D_GM.comap inclHom hincl_inj
  obtain ⟨n, R, eR, hRbag, _⟩ := D_strip.exists_rooted
  refine ⟨n, R, fun i => ?_⟩
  rw [hRbag]
  -- Bound `(D_strip.bag f).card ≤ (2 * g + 3) * w`:
  set f := eR i
  have hcard_eq : (D_strip.bag f).card =
      ((bagFn f).filter (fun u => a ≤ GM.dist r₀ u ∧ GM.dist r₀ u < a + w)).card := by
    refine Finset.card_bij (fun v _ => ψ v.1) ?_ ?_ ?_
    · intro v hv
      have hmem : ψ v.1 ∈ bagFn f := (D_GM.mem_comap_bag inclHom hincl_inj).mp hv
      have hdist : GM.dist r₀ (ψ v.1) = G.dist v₀ v.1 := isoG.dist_eq v₀ v.1
      exact Finset.mem_filter.mpr ⟨hmem, hdist ▸ v.2⟩
    · intro u _ v _ h; exact Subtype.ext (ψ.injective h)
    · intro u hu
      obtain ⟨hu_bag, hu_strip⟩ := Finset.mem_filter.mp hu
      have hdist : G.dist v₀ (ψ.symm u) = GM.dist r₀ u := by
        simpa [isoG, r₀] using (isoG.dist_eq v₀ (ψ.symm u)).symm
      refine ⟨⟨ψ.symm u, by dsimp [bfsStrip]; rw [hdist]; exact hu_strip⟩, ?_,
        ψ.apply_symm_apply u⟩
      exact (D_GM.mem_comap_bag inclHom hincl_inj).mpr (by simpa [inclHom] using hu_bag)
  rw [hcard_eq]
  -- Decompose `(bagFn f).filter P` as a union over `cotreeVerts ∪ faceVerts M f`!
  let P : M.Vertex → Prop := fun u => a ≤ GM.dist r₀ u ∧ GM.dist r₀ u < a + w
  have hsub_bag : (bagFn f).filter P ⊆
      (cotreeVerts ∪ faceVerts M f).biUnion (fun v => (bfsPath hGM_conn r₀ v).filter P) := by
    intro u hu
    obtain ⟨hu_bag, huP⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp hu_bag with h1 | h2
    · obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp h1
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_left _ hv,
        Finset.mem_filter.mpr ⟨huv, huP⟩⟩
    · obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp h2
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hv,
        Finset.mem_filter.mpr ⟨huv, huP⟩⟩
  have hcotree_card : cotreeVerts.card ≤ 2 * g := by
    calc cotreeVerts.card
        ≤ ∑ e ∈ X, (edgeVerts M e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ X, 2 := Finset.sum_le_sum (fun e _ => card_edgeVerts_le_two M e)
      _ = X.card * 2 := by simp
      _ ≤ g * 2 := Nat.mul_le_mul_right 2 hX_card
      _ = 2 * g := Nat.mul_comm _ _
  have hface_card : (faceVerts M f).card ≤ 3 :=
    (card_faceVerts_le_faceDegree M f).trans (htri f)
  calc ((bagFn f).filter P).card
      ≤ ((cotreeVerts ∪ faceVerts M f).biUnion
          (fun v => (bfsPath hGM_conn r₀ v).filter P)).card := Finset.card_le_card hsub_bag
    _ ≤ ∑ v ∈ cotreeVerts ∪ faceVerts M f, ((bfsPath hGM_conn r₀ v).filter P).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ cotreeVerts ∪ faceVerts M f, w :=
        Finset.sum_le_sum (fun v _ => bfsPath_filter_strip_card_le hGM_conn r₀ v a w)
    _ = (cotreeVerts ∪ faceVerts M f).card * w := by simp
    _ ≤ (cotreeVerts.card + (faceVerts M f).card) * w :=
        Nat.mul_le_mul_right w (Finset.card_union_le _ _)
    _ ≤ (2 * g + 3) * w := Nat.mul_le_mul_right w (by omega)

end

end Papers.arxiv_2507_04960
