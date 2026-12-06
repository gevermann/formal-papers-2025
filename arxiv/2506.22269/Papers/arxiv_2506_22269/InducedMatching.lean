module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Dvořák, Dušan Knop, Michal Opler,
   Jan Pokorný, Ondřej Suchý, Krisztina Szilágyi, "Density of Traceable Graphs",
   arXiv:2506.22269v1, https://arxiv.org/abs/2506.22269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.SimpleGraph.InducedMatchingNum

import Papers.arxiv_2506_22269.Preliminaries
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Edge Density of Traceable Graphs with Bounded Induced Matching Number

This module formalizes Theorems 5 and 6 of *Density of Traceable Graphs* (`arXiv:2506.22269v1`,
Section 3):

1. `lower_bound_maximum_induced_matching` (`thm:lower_bound_maximum_induced_matching`):
   Every traceable graph on `n ≥ 2` vertices with maximum induced matching size
   `p = G.inducedMatchingNum` has at least `n^2 / (8 * p)` edges. (For `n ≤ 1`, `mim(G) = 0`.)
2. `upper_bound_maximum_induced_matching` (`thm:upper_bound_maximum_induced_matching`):
   For every `p ≥ 1` and infinitely many `n`, there exists a traceable graph on `n` vertices with
   `mim(G) = p` and at most `n^2 / (2 * p)` edges.

## Main declarations

- `Papers.arxiv_2506_22269.lower_bound_maximum_induced_matching`
- `Papers.arxiv_2506_22269.upper_bound_maximum_induced_matching`

## Source correspondence

- `main.tex`:
  - `thm:lower_bound_maximum_induced_matching` (L264–280, Theorem 5):
    `lower_bound_maximum_induced_matching` (plus the `P_5` counterexample
    `not_compl_edge_gap_bound_pathGraph_five` to the unguarded `(n - 2)` intermediate step in
    L273–279; the full proof subtracts both consecutive and gap-1 pairs along `P` and still yields
    `n^2 / (8 * p)`).
  - `thm:upper_bound_maximum_induced_matching` (L282–287, Theorem 6):
    `upper_bound_maximum_induced_matching`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the intermediate
proof-step note on Theorem 5 (`thm:lower_bound_maximum_induced_matching`, `main.tex:273-279`,
witnessed by `pathGraph 5`).
-/

public section

namespace Papers.arxiv_2506_22269

open Finset SimpleGraph

/-! ### 1. Lower Bound via Turán on the Induced-Matching Auxiliary Graph -/

section LowerBound

private lemma one_le_inducedMatchingNum_of_hasHamiltonianPath {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V) (hG : G.HasHamiltonianPath) :
    1 ≤ G.inducedMatchingNum := by
  obtain ⟨u, v, p, hp⟩ := hG
  have hlen : 1 ≤ p.length := by rw [hp.length_eq]; omega
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj _ =>
    have him : G.IsInducedMatching (({s(u, w)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
      simpa using isInducedMatching_singleton_iff.mpr ((G.mem_edgeSet).mpr hadj)
    have hle := him.card_le_inducedMatchingNum
    simpa using hle

private def auxEdgeGraph {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : SimpleGraph (Fin p.length) where
  Adj i j := i ≠ j ∧
    G.IsInducedMatching ({s(p.getVert i.val, p.getVert (i.val + 1)),
      s(p.getVert j.val, p.getVert (j.val + 1))} : Set (Sym2 V))
  symm.symm _ _ h := ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

private lemma auxEdgeGraph_cliqueFree {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) :
    (auxEdgeGraph p).CliqueFree (G.inducedMatchingNum + 1) := by
  intro S hS
  have hpath := hp.isPath
  let f : Fin p.length → Sym2 V := fun i ↦ s(p.getVert i.val, p.getVert (i.val + 1))
  have hinj : Function.Injective f := by
    intro i j hij
    have hget : p.edges[i.val]'(by simp) = p.edges[j.val]'(by simp) := by
      simp only [Walk.getElem_edges]
      exact hij
    exact Fin.ext (hpath.isTrail.edges_nodup.getElem_inj_iff.mp hget)
  let M : Finset (Sym2 V) := S.image f
  have hcardM : M.card = G.inducedMatchingNum + 1 := by
    rw [Finset.card_image_of_injective S hinj, hS.card_eq]
  have himM : G.IsInducedMatching (M : Set (Sym2 V)) := by
    rw [isInducedMatching_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_image] at he
      obtain ⟨i, _, rfl⟩ := he
      exact p.adj_getVert_succ i.isLt
    · intro e₁ he₁ e₂ he₂ hne x hx y hy
      rw [Finset.mem_coe, Finset.mem_image] at he₁ he₂
      obtain ⟨i, hiS, rfl⟩ := he₁
      obtain ⟨j, hjS, rfl⟩ := he₂
      have hij : i ≠ j := fun h ↦ hne (congrArg f h)
      have hadj : (auxEdgeGraph p).Adj i j := hS.isClique hiS hjS hij
      exact hadj.2.2 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        hne hx hy
  have hle := himM.card_le_inducedMatchingNum
  omega

private lemma auxEdge_not_mem_path_of_gap_ge_three {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : Fin p.length} (hij : i.val + 3 ≤ j.val)
    {a b : V} (ha : a ∈ s(p.getVert i.val, p.getVert (i.val + 1)))
    (hb : b ∈ s(p.getVert j.val, p.getVert (j.val + 1))) :
    s(a, b) ∉ p.edges := by
  intro hmem
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
  have hklen : k < p.length := by simpa using hk
  rw [Walk.getElem_edges] at hkeq
  have ha_idx :
      ∃ ia : ℕ, ia ≤ p.length ∧ (ia = i.val ∨ ia = i.val + 1) ∧ p.getVert ia = a := by
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact ⟨i.val, i.isLt.le, Or.inl rfl, rfl⟩
    · exact ⟨i.val + 1, i.isLt, Or.inr rfl, rfl⟩
  have hb_idx :
      ∃ ib : ℕ, ib ≤ p.length ∧ (ib = j.val ∨ ib = j.val + 1) ∧ p.getVert ib = b := by
    rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact ⟨j.val, j.isLt.le, Or.inl rfl, rfl⟩
    · exact ⟨j.val + 1, j.isLt, Or.inr rfl, rfl⟩
  obtain ⟨ia, hia_le, hia, rfl⟩ := ha_idx
  obtain ⟨ib, hib_le, hib, rfl⟩ := hb_idx
  have hk_le : k ≤ p.length := hklen.le
  have hk1_le : k + 1 ≤ p.length := hklen
  rcases Sym2.eq_iff.mp hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hkia : k = ia := hp.getVert_injOn hk_le hia_le h1
    have hkib : k + 1 = ib := hp.getVert_injOn hk1_le hib_le h2
    omega
  · have hkib : k = ib := hp.getVert_injOn hk_le hib_le h1
    have hkia : k + 1 = ia := hp.getVert_injOn hk1_le hia_le h2
    omega

private lemma walk_getVert_eq_getElem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {k : ℕ} (hk : k < p.support.length),
      p.support[k] = p.getVert k
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ q, 0, _ => rfl
  | _, _, .cons _ q, k + 1, hk => by
    simpa [Walk.support_cons, Walk.getVert_cons] using
      walk_getVert_eq_getElem_support q (by simpa using hk)

private lemma exists_getVert_eq_of_isHamiltonian {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (x : V) :
    ∃ k ≤ p.length, p.getVert k = x := by
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (hp.mem_support x)
  have hle : k ≤ p.length := by
    have hlen := hk
    rw [Walk.length_support] at hlen
    omega
  exact ⟨k, hle, (walk_getVert_eq_getElem_support p hk).symm.trans hkx⟩

private lemma farEdges_fiber_card_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) (hlen : 0 < p.length)
    (farEdges : Finset (Sym2 (Fin p.length)))
    (witI witJ : Sym2 (Fin p.length) → Fin p.length)
    (witA witB : Sym2 (Fin p.length) → V)
    (witE : Sym2 (Fin p.length) → Sym2 V)
    (hw_eq : ∀ e ∈ farEdges, e = s(witI e, witJ e))
    (hw_gap : ∀ e ∈ farEdges, (witI e).val + 3 ≤ (witJ e).val)
    (hw_a : ∀ e ∈ farEdges, witA e ∈ s(p.getVert (witI e).val, p.getVert ((witI e).val + 1)))
    (hw_b : ∀ e ∈ farEdges, witB e ∈ s(p.getVert (witJ e).val, p.getVert ((witJ e).val + 1)))
    (hw_e : ∀ e ∈ farEdges, witE e = s(witA e, witB e))
    (x y : V) :
    (farEdges.filter fun e ↦ witE e = s(x, y)).card ≤ 4 := by
  classical
  obtain ⟨kx, hkx_le, hkx_eq⟩ := exists_getVert_eq_of_isHamiltonian hp x
  obtain ⟨ky, hky_le, hky_eq⟩ := exists_getVert_eq_of_isHamiltonian hp y
  let m₁ := min kx ky
  let m₂ := max kx ky
  let mkIdx : ℕ → Fin p.length := fun t ↦ ⟨min t (p.length - 1), by omega⟩
  let f4 : Bool × Bool → Sym2 (Fin p.length) := fun (b₁, b₂) ↦
    s(mkIdx (if b₁ then m₁ else m₁ - 1), mkIdx (if b₂ then m₂ else m₂ - 1))
  have hsub : (farEdges.filter fun e ↦ witE e = s(x, y)) ⊆
      (Finset.univ : Finset (Bool × Bool)).image f4 := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨he_far, hwe_eq⟩ := he
    have he_eq := hw_eq e he_far
    have hgap := hw_gap e he_far
    let i := witI e
    let j := witJ e
    let a := witA e
    let b := witB e
    have hsab : s(a, b) = s(x, y) := (hw_e e he_far).symm.trans hwe_eq
    have hget_ia : ∃ ia ≤ p.length, (ia = i.val ∨ ia = i.val + 1) ∧ p.getVert ia = a := by
      rcases Sym2.mem_iff.mp (hw_a e he_far) with h | h
      · exact ⟨i.val, i.isLt.le, Or.inl rfl, h.symm⟩
      · exact ⟨i.val + 1, i.isLt, Or.inr rfl, h.symm⟩
    have hget_ib : ∃ ib ≤ p.length, (ib = j.val ∨ ib = j.val + 1) ∧ p.getVert ib = b := by
      rcases Sym2.mem_iff.mp (hw_b e he_far) with h | h
      · exact ⟨j.val, j.isLt.le, Or.inl rfl, h.symm⟩
      · exact ⟨j.val + 1, j.isLt, Or.inr rfl, h.symm⟩
    obtain ⟨ia, hia_le, hia, ha_eq⟩ := hget_ia
    obtain ⟨ib, hib_le, hib, hb_eq⟩ := hget_ib
    have hlt_ab : ia < ib := by omega
    have hm12 : m₁ = ia ∧ m₂ = ib := by
      rcases Sym2.eq_iff.mp hsab with ⟨hax, hby⟩ | ⟨hay, hbx⟩
      · have h1 : ia = kx :=
          hp.isPath.getVert_injOn hia_le hkx_le (ha_eq.trans (hax.trans hkx_eq.symm))
        have h2 : ib = ky :=
          hp.isPath.getVert_injOn hib_le hky_le (hb_eq.trans (hby.trans hky_eq.symm))
        subst h1 h2
        exact ⟨min_eq_left hlt_ab.le, max_eq_right hlt_ab.le⟩
      · have h1 : ia = ky :=
          hp.isPath.getVert_injOn hia_le hky_le (ha_eq.trans (hay.trans hky_eq.symm))
        have h2 : ib = kx :=
          hp.isPath.getVert_injOn hib_le hkx_le (hb_eq.trans (hbx.trans hkx_eq.symm))
        subst h1 h2
        exact ⟨min_eq_right hlt_ab.le, max_eq_left hlt_ab.le⟩
    have hi_mk : ∃ b₁ : Bool, mkIdx (if b₁ then m₁ else m₁ - 1) = i := by
      rcases hia with h1 | h1
      · refine ⟨true, Fin.ext ?_⟩
        dsimp [mkIdx]; omega
      · refine ⟨false, Fin.ext ?_⟩
        dsimp [mkIdx]; omega
    have hj_mk : ∃ b₂ : Bool, mkIdx (if b₂ then m₂ else m₂ - 1) = j := by
      rcases hib with h2 | h2
      · refine ⟨true, Fin.ext ?_⟩
        dsimp [mkIdx]; omega
      · refine ⟨false, Fin.ext ?_⟩
        dsimp [mkIdx]; omega
    obtain ⟨b₁, hb₁⟩ := hi_mk
    obtain ⟨b₂, hb₂⟩ := hj_mk
    refine Finset.mem_image.mpr ⟨(b₁, b₂), Finset.mem_univ _, ?_⟩
    dsimp only [f4]
    rw [hb₁, hb₂, ← he_eq]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma closeEdges_card_le (m : ℕ) (S : Finset (Sym2 (Fin m)))
    (hS : ∀ e ∈ S, Sym2.lift ⟨fun i j : Fin m ↦
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ i.val + 2 = j.val ∨ j.val + 2 = i.val,
      by intro i j; simp only [or_comm, or_left_comm]⟩ e) :
    S.card ≤ (m - 1) + (m - 2) := by
  let g1 : Fin (m - 1) → Sym2 (Fin m) := fun k ↦
    s(⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩,
      ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)
  let g2 : Fin (m - 2) → Sym2 (Fin m) := fun k ↦
    s(⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 2)⟩,
      ⟨k.val + 2, Nat.add_lt_of_lt_sub k.isLt⟩)
  have hsub : S ⊆ (Finset.univ.image g1) ∪ (Finset.univ.image g2) := by
    intro e he
    have hspec := hS e he
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk] at hspec
      rcases hspec with h | h | h | h
      · have hi : i.val < m - 1 := by have := j.isLt; omega
        refine Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩)
        exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext h)
      · have hj : j.val < m - 1 := by have := i.isLt; omega
        refine Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, ?_⟩)
        rw [Sym2.eq_swap]
        exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext h)
      · have hi : i.val < m - 2 := by have := j.isLt; omega
        refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩)
        exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext h)
      · have hj : j.val < m - 2 := by have := i.isLt; omega
        refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, ?_⟩)
        rw [Sym2.eq_swap]
        exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext h)
  have hc1 : (Finset.univ.image g1).card ≤ m - 1 :=
    (Finset.card_image_le).trans (by simp)
  have hc2 : (Finset.univ.image g2).card ≤ m - 2 :=
    (Finset.card_image_le).trans (by simp)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Theorem 5** (`thm:lower_bound_maximum_induced_matching`, `arXiv:2506.22269v1`, Section 3):
Every traceable finite simple graph `G` on `n ≥ 2` vertices with maximum induced matching size
`p = G.inducedMatchingNum` has at least `n^2 / (8 * p)` edges. -/
theorem lower_bound_maximum_induced_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hG : G.HasHamiltonianPath) :
    (Fintype.card V : ℝ) ^ 2 / (8 * (G.inducedMatchingNum : ℝ)) ≤ (G.edgeFinset.card : ℝ) := by
  classical
  obtain ⟨u, v, p, hp⟩ := hG
  have hp_mim : 1 ≤ G.inducedMatchingNum :=
    one_le_inducedMatchingNum_of_hasHamiltonianPath hn ⟨u, v, p, hp⟩
  by_cases hn2 : Fintype.card V = 2
  · have hedge1 : 1 ≤ G.edgeFinset.card := by
      have h := card_sub_one_le_card_edgeFinset_of_hasHamiltonianPath ⟨u, v, p, hp⟩
      omega
    have hmim1 : (1 : ℝ) ≤ (G.inducedMatchingNum : ℝ) := by exact_mod_cast hp_mim
    have hedgeR : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge1
    have hdiv : (2 : ℝ) ^ 2 / (8 * (G.inducedMatchingNum : ℝ)) ≤ (1 : ℝ) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [hn2]
    norm_num at hdiv ⊢
    linarith
  have hn3 : 3 ≤ Fintype.card V := by omega
  let H := auxEdgeGraph p
  have hcf : H.CliqueFree (G.inducedMatchingNum + 1) := auxEdgeGraph_cliqueFree hp
  have hturan := turan_edge_bound hp_mim hcf
  have hcardH : Fintype.card (Fin p.length) = Fintype.card V - 1 := by
    rw [Fintype.card_fin, hp.length_eq]
  rw [hcardH] at hturan
  -- Complement edge count in Hᶜ
  have hcompl_sum : H.edgeFinset.card + Hᶜ.edgeFinset.card = (Fintype.card V - 1).choose 2 := by
    have htot := card_edgeFinset_top_eq_card_choose_two (V := Fin p.length)
    rw [hcardH] at htot
    have hdisj : Disjoint H.edgeFinset Hᶜ.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, compl_adj] at he1 he2
        exact he2.2 he1
    have hunion : H.edgeFinset ∪ Hᶜ.edgeFinset = (⊤ : SimpleGraph (Fin p.length)).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
        have : H.Adj a b → a ≠ b := H.ne_of_adj
        tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, htot]
  -- Partition edges of Hᶜ into close pairs (|i - j| ≤ 2) and far pairs (|i - j| ≥ 3).
  let closeEdges : Finset (Sym2 (Fin p.length)) :=
    Hᶜ.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        i.val + 2 = j.val ∨ j.val + 2 = i.val, by
        intro i j; simp only [or_comm, or_left_comm]⟩ e
  let farEdges : Finset (Sym2 (Fin p.length)) := Hᶜ.edgeFinset \ closeEdges
  -- Bound closeEdges.card ≤ (n - 2) + (n - 3)
  have hclose_card : closeEdges.card ≤ (Fintype.card V - 2) + (Fintype.card V - 3) := by
    have h := closeEdges_card_le p.length closeEdges fun e he ↦ (Finset.mem_filter.mp he).2
    have hlen : p.length = Fintype.card V - 1 := hp.length_eq
    omega
  -- For each far edge s(i, j), pick an edge in E(G) \ E(P) between {v_i, v_{i+1}} and
  -- {v_j, v_{j+1}}.
  let extraEdges : Finset (Sym2 V) := G.edgeFinset \ p.edges.toFinset
  have hextra_card : extraEdges.card = G.edgeFinset.card - (Fintype.card V - 1) := by
    have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
      intro e he
      rw [List.mem_toFinset] at he
      rw [mem_edgeFinset]
      exact p.edges_subset_edgeSet he
    rw [Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hp.isPath.isTrail.edges_nodup,
      Walk.length_edges, hp.length_eq]
  have hfar_exists : ∀ e ∈ farEdges, ∃ e' ∈ extraEdges,
      ∃ i j : Fin p.length, e = s(i, j) ∧ i.val + 3 ≤ j.val ∧
        (∃ a ∈ s(p.getVert i.val, p.getVert (i.val + 1)),
         ∃ b ∈ s(p.getVert j.val, p.getVert (j.val + 1)), e' = s(a, b)) := by
    intro e he
    rw [Finset.mem_sdiff, Finset.mem_filter] at he
    obtain ⟨heHc, hnotclose⟩ := he
    induction e using Sym2.ind with
    | _ i₀ j₀ =>
      have hadj : Hᶜ.Adj i₀ j₀ := (Hᶜ.mem_edgeSet).mp ((mem_edgeFinset).mp heHc)
      have hne : i₀ ≠ j₀ := hadj.1
      have hnotH : ¬ H.Adj i₀ j₀ := hadj.2
      have hclose_not : ¬ (i₀.val + 1 = j₀.val ∨ j₀.val + 1 = i₀.val ∨
          i₀.val + 2 = j₀.val ∨ j₀.val + 2 = i₀.val) := fun h ↦ hnotclose ⟨heHc, h⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hgap : i₀.val + 3 ≤ j₀.val := by omega
        have hnotim : ¬ G.IsInducedMatching
            ({s(p.getVert i₀.val, p.getVert (i₀.val + 1)),
              s(p.getVert j₀.val, p.getVert (j₀.val + 1))} : Set (Sym2 V)) :=
          fun him ↦ hnotH ⟨hne, him⟩
        rw [isInducedMatching_iff, not_and_or] at hnotim
        push Not at hnotim
        rcases hnotim with ⟨e₁, he₁, hne1⟩ | ⟨e₁, he₁, e₂, he₂, hne12, a, ha, b, hb, hbad⟩
        · rcases he₁ with rfl | rfl
          · exact absurd (p.adj_getVert_succ i₀.isLt) hne1
          · exact absurd (p.adj_getVert_succ j₀.isLt) hne1
        · have hdisj : ∀ x ∈ s(p.getVert i₀.val, p.getVert (i₀.val + 1)),
              ∀ y ∈ s(p.getVert j₀.val, p.getVert (j₀.val + 1)), x ≠ y := by
            intro x hx y hy hxy
            have hx_idx :
                ∃ ix ≤ p.length, (ix = i₀.val ∨ ix = i₀.val + 1) ∧ p.getVert ix = x := by
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact ⟨i₀.val, i₀.isLt.le, Or.inl rfl, rfl⟩
              · exact ⟨i₀.val + 1, i₀.isLt, Or.inr rfl, rfl⟩
            have hy_idx :
                ∃ iy ≤ p.length, (iy = j₀.val ∨ iy = j₀.val + 1) ∧ p.getVert iy = y := by
              rcases Sym2.mem_iff.mp hy with rfl | rfl
              · exact ⟨j₀.val, j₀.isLt.le, Or.inl rfl, rfl⟩
              · exact ⟨j₀.val + 1, j₀.isLt, Or.inr rfl, rfl⟩
            obtain ⟨ix, hix_le, hix, rfl⟩ := hx_idx
            obtain ⟨iy, hiy_le, hiy, rfl⟩ := hy_idx
            have := hp.isPath.getVert_injOn hix_le hiy_le hxy
            omega
          rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
          · exact absurd rfl hne12
          · have hab_adj : G.Adj a b := hbad (hdisj a ha b hb)
            have hnotp : s(a, b) ∉ p.edges :=
              auxEdge_not_mem_path_of_gap_ge_three hp.isPath hgap ha hb
            exact ⟨s(a, b),
              Finset.mem_sdiff.mpr ⟨(mem_edgeFinset).mpr ((G.mem_edgeSet).mpr hab_adj),
                by simpa using hnotp⟩,
              i₀, j₀, rfl, hgap, a, ha, b, hb, rfl⟩
          · have hba_adj : G.Adj b a := (hbad (hdisj b hb a ha).symm).symm
            have hnotp : s(b, a) ∉ p.edges :=
              auxEdge_not_mem_path_of_gap_ge_three hp.isPath hgap hb ha
            exact ⟨s(b, a),
              Finset.mem_sdiff.mpr ⟨(mem_edgeFinset).mpr ((G.mem_edgeSet).mpr hba_adj),
                by simpa using hnotp⟩,
              i₀, j₀, rfl, hgap, b, hb, a, ha, rfl⟩
          · exact absurd rfl hne12
      · have hgap : j₀.val + 3 ≤ i₀.val := by omega
        have hnotim : ¬ G.IsInducedMatching
            ({s(p.getVert j₀.val, p.getVert (j₀.val + 1)),
              s(p.getVert i₀.val, p.getVert (i₀.val + 1))} : Set (Sym2 V)) :=
          fun him ↦ hnotH ⟨hne, by rw [Set.pair_comm]; exact him⟩
        rw [isInducedMatching_iff, not_and_or] at hnotim
        push Not at hnotim
        rcases hnotim with ⟨e₁, he₁, hne1⟩ | ⟨e₁, he₁, e₂, he₂, hne12, a, ha, b, hb, hbad⟩
        · rcases he₁ with rfl | rfl
          · exact absurd (p.adj_getVert_succ j₀.isLt) hne1
          · exact absurd (p.adj_getVert_succ i₀.isLt) hne1
        · have hdisj : ∀ x ∈ s(p.getVert j₀.val, p.getVert (j₀.val + 1)),
              ∀ y ∈ s(p.getVert i₀.val, p.getVert (i₀.val + 1)), x ≠ y := by
            intro x hx y hy hxy
            have hx_idx :
                ∃ ix ≤ p.length, (ix = j₀.val ∨ ix = j₀.val + 1) ∧ p.getVert ix = x := by
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact ⟨j₀.val, j₀.isLt.le, Or.inl rfl, rfl⟩
              · exact ⟨j₀.val + 1, j₀.isLt, Or.inr rfl, rfl⟩
            have hy_idx :
                ∃ iy ≤ p.length, (iy = i₀.val ∨ iy = i₀.val + 1) ∧ p.getVert iy = y := by
              rcases Sym2.mem_iff.mp hy with rfl | rfl
              · exact ⟨i₀.val, i₀.isLt.le, Or.inl rfl, rfl⟩
              · exact ⟨i₀.val + 1, i₀.isLt, Or.inr rfl, rfl⟩
            obtain ⟨ix, hix_le, hix, rfl⟩ := hx_idx
            obtain ⟨iy, hiy_le, hiy, rfl⟩ := hy_idx
            have := hp.isPath.getVert_injOn hix_le hiy_le hxy
            omega
          rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
          · exact absurd rfl hne12
          · have hab_adj : G.Adj a b := hbad (hdisj a ha b hb)
            have hnotp : s(a, b) ∉ p.edges :=
              auxEdge_not_mem_path_of_gap_ge_three hp.isPath hgap ha hb
            exact ⟨s(a, b),
              Finset.mem_sdiff.mpr ⟨(mem_edgeFinset).mpr ((G.mem_edgeSet).mpr hab_adj),
                by simpa using hnotp⟩,
              j₀, i₀, Sym2.eq_swap, hgap, a, ha, b, hb, rfl⟩
          · have hba_adj : G.Adj b a := (hbad (hdisj b hb a ha).symm).symm
            have hnotp : s(b, a) ∉ p.edges :=
              auxEdge_not_mem_path_of_gap_ge_three hp.isPath hgap hb ha
            exact ⟨s(b, a),
              Finset.mem_sdiff.mpr ⟨(mem_edgeFinset).mpr ((G.mem_edgeSet).mpr hba_adj),
                by simpa using hnotp⟩,
              j₀, i₀, Sym2.eq_swap, hgap, b, hb, a, ha, rfl⟩
          · exact absurd rfl hne12
  -- Show farEdges.card ≤ 4 * extraEdges.card by fiber cardinality ≤ 4.
  choose witness hwit_mem hwit_i hwit_j hwit_eq hwit_gap hwit_a hwit_ha hwit_b hwit_hb hwit_e using
    fun e : farEdges ↦ hfar_exists e.1 e.2
  let witI : Sym2 (Fin p.length) → Fin p.length := fun e ↦
    if h : e ∈ farEdges then hwit_i ⟨e, h⟩ else ⟨0, by rw [hp.length_eq]; omega⟩
  let witJ : Sym2 (Fin p.length) → Fin p.length := fun e ↦
    if h : e ∈ farEdges then hwit_j ⟨e, h⟩ else ⟨0, by rw [hp.length_eq]; omega⟩
  let witA : Sym2 (Fin p.length) → V := fun e ↦
    if h : e ∈ farEdges then hwit_a ⟨e, h⟩ else u
  let witB : Sym2 (Fin p.length) → V := fun e ↦
    if h : e ∈ farEdges then hwit_b ⟨e, h⟩ else u
  let witE : Sym2 (Fin p.length) → Sym2 V := fun e ↦
    if h : e ∈ farEdges then witness ⟨e, h⟩ else s(u, u)
  have hwit_mem' : ∀ e ∈ farEdges, witE e ∈ extraEdges := fun e he ↦ by
    dsimp only [witE]; split_ifs; exact hwit_mem ⟨e, he⟩
  have hwit_eq' : ∀ e ∈ farEdges, e = s(witI e, witJ e) := fun e he ↦ by
    dsimp only [witI, witJ]; split_ifs; exact hwit_eq ⟨e, he⟩
  have hwit_gap' : ∀ e ∈ farEdges, (witI e).val + 3 ≤ (witJ e).val := fun e he ↦ by
    dsimp only [witI, witJ]; split_ifs; exact hwit_gap ⟨e, he⟩
  have hwit_a' : ∀ e ∈ farEdges,
      witA e ∈ s(p.getVert (witI e).val, p.getVert ((witI e).val + 1)) := fun e he ↦ by
    dsimp only [witA, witI]; split_ifs; exact hwit_ha ⟨e, he⟩
  have hwit_b' : ∀ e ∈ farEdges,
      witB e ∈ s(p.getVert (witJ e).val, p.getVert ((witJ e).val + 1)) := fun e he ↦ by
    dsimp only [witB, witJ]; split_ifs; exact hwit_hb ⟨e, he⟩
  have hwit_e' : ∀ e ∈ farEdges, witE e = s(witA e, witB e) := fun e he ↦ by
    dsimp only [witE, witA, witB]; split_ifs; exact hwit_e ⟨e, he⟩
  have hlen_pos : 0 < p.length := by rw [hp.length_eq]; omega
  have hfar_le : farEdges.card ≤ 4 * extraEdges.card := by
    have hsum : farEdges.card =
        ∑ e' ∈ extraEdges, (farEdges.filter fun e ↦ witE e = e').card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun he ↦ ⟨witE e, hwit_mem' e he, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
      · intro x _ y _ hxy
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        rintro e h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hxy (h1.2.symm.trans h2.2)
    have hfiber : ∀ e' ∈ extraEdges, (farEdges.filter fun e ↦ witE e = e').card ≤ 4 := by
      intro e' _
      induction e' using Sym2.ind with
      | _ x y =>
        exact farEdges_fiber_card_le hp hlen_pos farEdges witI witJ witA witB witE
          hwit_eq' hwit_gap' hwit_a' hwit_b' hwit_e' x y
    calc
      farEdges.card = _ := hsum
      _ ≤ ∑ _e' ∈ extraEdges, 4 := Finset.sum_le_sum hfiber
      _ = 4 * extraEdges.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Combine Turán, complement count, close/far split, and far ≤ 4 * extraEdges
  have hHc_split : Hᶜ.edgeFinset.card ≤ closeEdges.card + farEdges.card := by
    have hsub : Hᶜ.edgeFinset ⊆ closeEdges ∪ farEdges := by
      intro e he
      by_cases hc : e ∈ closeEdges
      · exact Finset.mem_union_left _ hc
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hc⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hnat_chain :
      Hᶜ.edgeFinset.card ≤ (Fintype.card V - 2) + (Fintype.card V - 3) + 4 * extraEdges.card := by
    omega
  have hpath_le : Fintype.card V - 1 ≤ G.edgeFinset.card :=
    card_sub_one_le_card_edgeFinset_of_hasHamiltonianPath ⟨u, v, p, hp⟩
  have hreal_chain :
      (Hᶜ.edgeFinset.card : ℝ) ≤
        ((Fintype.card V : ℝ) - 2) + ((Fintype.card V : ℝ) - 3) +
          4 * ((G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1)) := by
    have hle_R :
        ((Hᶜ.edgeFinset.card : ℕ) : ℝ) ≤
          (((Fintype.card V - 2) + (Fintype.card V - 3) + 4 * extraEdges.card : ℕ) : ℝ) := by
      exact_mod_cast hnat_chain
    have h1 : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
      rw [Nat.cast_sub hn]; norm_num
    have h2 : (extraEdges.card : ℝ) = (G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) := by
      rw [hextra_card, Nat.cast_sub hpath_le, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
      norm_num
    push_cast at hle_R
    rw [h1, h2, Nat.cast_sub hn3] at hle_R
    norm_num at hle_R ⊢
    linarith
  have hchoose : ((Fintype.card V - 1).choose 2 : ℝ) =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) / 2 := by
    have h := Nat.choose_two_right (Fintype.card V - 1)
    have hev : 2 ∣ (Fintype.card V - 1) * (Fintype.card V - 2) := by
      simpa [show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega] using
        (Nat.even_mul_pred_self (Fintype.card V - 1)).two_dvd
    have hcast : ((Fintype.card V - 1).choose 2 : ℝ) =
        (((Fintype.card V - 1) * (Fintype.card V - 2) : ℕ) : ℝ) / 2 := by
      rw [h, show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega]
      rw [Nat.cast_div hev (by norm_num)]
      norm_num
    rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_sub hn]
    norm_num
  have hcompl_R : (H.edgeFinset.card : ℝ) + (Hᶜ.edgeFinset.card : ℝ) =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) / 2 := by
    rw [← hchoose]
    exact_mod_cast hcompl_sum
  have hHc_lb :
      ((Fintype.card V : ℝ) - 1) ^ 2 / (2 * (G.inducedMatchingNum : ℝ)) -
        ((Fintype.card V : ℝ) - 1) / 2 ≤ (Hᶜ.edgeFinset.card : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at hturan
    push_cast at hturan
    have hring : ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) / 2 -
        (1 - 1 / (G.inducedMatchingNum : ℝ)) * ((Fintype.card V : ℝ) - 1) ^ 2 / 2 =
        ((Fintype.card V : ℝ) - 1) ^ 2 / (2 * (G.inducedMatchingNum : ℝ)) -
          ((Fintype.card V : ℝ) - 1) / 2 := by
      ring
    linarith
  have hnR : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ (G.inducedMatchingNum : ℝ) := by exact_mod_cast hp_mim
  have hkey : (Fintype.card V : ℝ) ^ 2 / (2 * (G.inducedMatchingNum : ℝ)) ≤
      4 * (G.edgeFinset.card : ℝ) := by
    have hcomb : ((Fintype.card V : ℝ) - 1) ^ 2 / (2 * (G.inducedMatchingNum : ℝ)) -
        ((Fintype.card V : ℝ) - 1) / 2 ≤
        ((Fintype.card V : ℝ) - 2) + ((Fintype.card V : ℝ) - 3) +
          4 * ((G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1)) :=
      hHc_lb.trans hreal_chain
    have hdiff : (Fintype.card V : ℝ) ^ 2 / (2 * (G.inducedMatchingNum : ℝ)) -
        ((Fintype.card V : ℝ) - 1) ^ 2 / (2 * (G.inducedMatchingNum : ℝ)) =
        (2 * (Fintype.card V : ℝ) - 1) / (2 * (G.inducedMatchingNum : ℝ)) := by
      ring
    have hbound_p : (2 * (Fintype.card V : ℝ) - 1) / (2 * (G.inducedMatchingNum : ℝ)) ≤
        (2 * (Fintype.card V : ℝ) - 1) / 2 := by
      gcongr <;> linarith
    linarith
  rw [show (8 : ℝ) * (G.inducedMatchingNum : ℝ) =
      (2 * (G.inducedMatchingNum : ℝ)) * 4 by ring, ← div_div]
  linarith

private def path5Walk : (pathGraph 5).Walk 0 4 :=
  Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
    (Walk.cons (v := 3) (by decide) (Walk.cons (v := 4) (by decide) .nil)))

private def path5Aux : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧
    (pathGraph 5).IsInducedMatching
      ({s(path5Walk.getVert i.val, path5Walk.getVert (i.val + 1)),
        s(path5Walk.getVert j.val, path5Walk.getVert (j.val + 1))} : Set (Sym2 (Fin 5)))
  symm.symm _ _ h := ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

private lemma path5Aux_not_adj {i j : Fin 4} (hne : i ≠ j)
    {x y : Fin 5}
    (hx : x ∈ s(path5Walk.getVert i.val, path5Walk.getVert (i.val + 1)))
    (hy : y ∈ s(path5Walk.getVert j.val, path5Walk.getVert (j.val + 1)))
    (hbad : x = y ∨ (pathGraph 5).Adj x y) :
    ¬ path5Aux.Adj i j := by
  intro ⟨_, him⟩
  have hne_e : s(path5Walk.getVert i.val, path5Walk.getVert (i.val + 1)) ≠
      s(path5Walk.getVert j.val, path5Walk.getVert (j.val + 1)) := by
    intro heq
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hne <;>
      revert heq <;> decide
  have h2 := him.2 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    hne_e hx hy
  rcases hbad with rfl | hadj
  · exact h2.1 rfl
  · exact h2.2 hadj

private lemma path5_not_bound [DecidableRel path5Auxᶜ.Adj] :
    ¬ (path5Auxᶜ.edgeFinset.card - (5 - 2) ≤ 4 * ((pathGraph 5).edgeFinset.card - (5 - 1))) := by
  have h01 : ¬ path5Aux.Adj (0 : Fin 4) (1 : Fin 4) :=
    path5Aux_not_adj (by decide) (x := 1) (by decide) (y := 1) (by decide) (Or.inl rfl)
  have h12 : ¬ path5Aux.Adj (1 : Fin 4) (2 : Fin 4) :=
    path5Aux_not_adj (by decide) (x := 2) (by decide) (y := 2) (by decide) (Or.inl rfl)
  have h23 : ¬ path5Aux.Adj (2 : Fin 4) (3 : Fin 4) :=
    path5Aux_not_adj (by decide) (x := 3) (by decide) (y := 3) (by decide) (Or.inl rfl)
  have h02 : ¬ path5Aux.Adj (0 : Fin 4) (2 : Fin 4) :=
    path5Aux_not_adj (by decide) (x := 1) (by decide) (y := 2) (by decide) (Or.inr (by decide))
  have h13 : ¬ path5Aux.Adj (1 : Fin 4) (3 : Fin 4) :=
    path5Aux_not_adj (by decide) (x := 2) (by decide) (y := 3) (by decide) (Or.inr (by decide))
  let S5 : Finset (Sym2 (Fin 4)) :=
    {s(0, 1), s(1, 2), s(2, 3), s(0, 2), s(1, 3)}
  have hS5_sub : S5 ⊆ path5Auxᶜ.edgeFinset := by
    intro e he
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      rw [mem_edgeFinset, mem_edgeSet, compl_adj]
    · exact ⟨by decide, h01⟩
    · exact ⟨by decide, h12⟩
    · exact ⟨by decide, h23⟩
    · exact ⟨by decide, h02⟩
    · exact ⟨by decide, h13⟩
  have hS5_card : S5.card = 5 := by decide
  have hHc_ge : 5 ≤ path5Auxᶜ.edgeFinset.card := hS5_card ▸ Finset.card_le_card hS5_sub
  have hG4 : (pathGraph 5).edgeFinset.card = 4 := by decide
  omega

/-- Witness showing that the intermediate inequality `|E(Hᶜ)| - (n - 2) ≤ 4(|E(G)| - (n - 1))`
in the proof of `thm:lower_bound_maximum_induced_matching` (`main.tex:273-279`) fails on
`pathGraph 5`: `Hᶜ` has `5` edges, `n - 2 = 3`, so `|E(Hᶜ)| - (n - 2) = 2 > 0 = 4(|E(P₅)| - 4)`.
Subtracting both consecutive and gap-1 pairs along `P` (`(n - 2) + (n - 3)`) repairs the proof. -/
theorem not_compl_edge_gap_bound_pathGraph_five :
    let G := pathGraph 5
    let p : G.Walk 0 4 :=
      Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
        (Walk.cons (v := 3) (by decide) (Walk.cons (v := 4) (by decide) .nil)))
    let H : SimpleGraph (Fin p.length) :=
      { Adj := fun i j ↦ i ≠ j ∧
          G.IsInducedMatching ({s(p.getVert i.val, p.getVert (i.val + 1)),
            s(p.getVert j.val, p.getVert (j.val + 1))} : Set (Sym2 (Fin 5)))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    ∀ (inst : DecidableRel Hᶜ.Adj),
      let _ : DecidableRel Hᶜ.Adj := inst
      ¬ (Hᶜ.edgeFinset.card - (5 - 2) ≤ 4 * (G.edgeFinset.card - (5 - 1))) := by
  intro G p H instH
  let _ : DecidableRel path5Auxᶜ.Adj := instH
  change ¬ (path5Auxᶜ.edgeFinset.card - (5 - 2) ≤ 4 * ((pathGraph 5).edgeFinset.card - (5 - 1)))
  exact path5_not_bound

end LowerBound

/-! ### 2. Upper Bound via Chained Cliques -/

section UpperBound

private def chainedCliquesGraph (p k : ℕ) : SimpleGraph (Fin p × Fin k) where
  Adj a b :=
    (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
    (a.1.val + 1 = b.1.val ∧ a.2.val = 1 ∧ b.2.val = 0) ∨
    (b.1.val + 1 = a.1.val ∧ b.2.val = 1 ∧ a.2.val = 0)
  symm.symm _ _ h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  loopless.irrefl a h := by
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega

private instance instDecidableRelChainedCliques (p k : ℕ) :
    DecidableRel (chainedCliquesGraph p k).Adj := fun a b ↦
  inferInstanceAs (Decidable ((a.1 = b.1 ∧ a.2 ≠ b.2) ∨
    (a.1.val + 1 = b.1.val ∧ a.2.val = 1 ∧ b.2.val = 0) ∨
    (b.1.val + 1 = a.1.val ∧ b.2.val = 1 ∧ a.2.val = 0)))

private def walkStep (k : ℕ) (hk : 4 ≤ k) : Fin k ≃ Fin k where
  toFun j :=
    if hj0 : j.val = 0 then ⟨0, by omega⟩
    else if hj1 : j.val + 1 = k then ⟨1, by omega⟩
    else ⟨j.val + 1, by have := j.isLt; omega⟩
  invFun j :=
    if hj0 : j.val = 0 then ⟨0, by omega⟩
    else if hj1 : j.val = 1 then ⟨k - 1, by omega⟩
    else ⟨j.val - 1, by have := j.isLt; omega⟩
  left_inv j := by
    ext
    dsimp only
    by_cases h0 : j.val = 0
    · simp [h0]
    · by_cases h1 : j.val + 1 = k
      · simp [h0, h1]
        omega
      · have h2 : j.val + 1 < k := by have := j.isLt; omega
        simp [h0, h1]
  right_inv j := by
    ext
    dsimp only
    by_cases h0 : j.val = 0
    · simp [h0]
    · by_cases h1 : j.val = 1
      · simp [h1, show ¬ k - 1 = 0 by omega, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      · have h2 : j.val - 1 < k := by have := j.isLt; omega
        simp [h0, h1, show ¬ j.val - 1 = 0 by omega, show ¬ (j.val - 1) + 1 = k by omega]
        omega

private lemma chainedCliquesGraph_hasHamiltonianPath {p k : ℕ} (hp : 1 ≤ p) (hk : 4 ≤ k) :
    (chainedCliquesGraph p k).HasHamiltonianPath := by
  let G := chainedCliquesGraph p k
  let e : Fin (p * k) ≃ Fin p × Fin k :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin p)) (walkStep k hk))
  let l : List (Fin p × Fin k) := (List.finRange (p * k)).map e
  have hne : l ≠ [] := by
    intro h
    have hm := congrArg List.length h
    simp only [l, List.length_map, List.length_finRange, List.length_nil] at hm
    have : 0 < p * k := Nat.mul_pos hp (by omega)
    omega
  have hnd : l.Nodup := (List.nodup_finRange (p * k)).map e.injective
  have hchain : l.IsChain G.Adj := by
    rw [List.isChain_map, List.isChain_iff_getElem]
    intro idx hidx
    simp only [List.length_finRange] at hidx
    simp only [List.getElem_finRange]
    let a : Fin (p * k) := ⟨idx, by omega⟩
    let b : Fin (p * k) := ⟨idx + 1, hidx⟩
    change G.Adj (e a) (e b)
    have hmod_lt : a.val % k < k := Nat.mod_lt _ (by omega)
    have hea1 :
        (e a).1 = ⟨a.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (mul_comm p k))⟩ :=
      rfl
    have hea2 : (e a).2 = walkStep k hk ⟨a.val % k, hmod_lt⟩ := rfl
    have heb1 :
        (e b).1 = ⟨b.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq b.isLt (mul_comm p k))⟩ :=
      rfl
    have heb2 : (e b).2 = walkStep k hk ⟨b.val % k, Nat.mod_lt _ (by omega)⟩ := rfl
    by_cases hrem : a.val % k + 1 < k
    · have hdecomp := Nat.div_add_mod idx k
      have hdiv : b.val / k = a.val / k := by
        dsimp [a, b]
        exact Nat.div_eq_of_lt_le ((Nat.div_mul_le_self idx k).trans (Nat.le_succ _)) (by nlinarith)
      have hmod_eq : b.val % k = a.val % k + 1 := by
        dsimp [a, b]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
        exact Nat.mod_eq_of_lt hrem
      refine Or.inl ⟨Fin.ext hdiv.symm, fun h ↦ ?_⟩
      have harg := (walkStep k hk).injective (hea2.symm.trans (h.trans heb2))
      have h2 := congrArg Fin.val harg
      simp [hmod_eq] at h2
    · have hrem_eq : a.val % k = k - 1 := by omega
      have hdiv_eq : a.val / k + 1 = b.val / k := by
        have hdecomp := Nat.div_add_mod idx k
        have hidx1 : idx + 1 = (idx / k + 1) * k := by
          nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        change idx / k + 1 = (idx + 1) / k
        rw [hidx1, Nat.mul_div_left _ (by omega)]
      have hmod_b : b.val % k = 0 := by
        have hdecomp := Nat.div_add_mod idx k
        have hidx1 : idx + 1 = (idx / k + 1) * k := by
          nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        change (idx + 1) % k = 0
        rw [hidx1, Nat.mul_mod_left]
      have ha_snd : (e a).2.val = 1 := by
        rw [hea2]
        simp [walkStep, hrem_eq, show k - 1 ≠ 0 by omega, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hb_snd : (e b).2.val = 0 := by
        rw [heb2]
        simp [walkStep, hmod_b]
      exact Or.inr (Or.inl ⟨hdiv_eq, ha_snd, hb_snd⟩)
  let w := Walk.ofSupport l hne hchain
  have hpath : w.IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hnd
  refine ⟨l.head hne, l.getLast hne, w, hpath.isHamiltonian_of_mem fun v ↦ ?_⟩
  rw [Walk.support_ofSupport]
  exact List.mem_map.mpr ⟨e.symm v, List.mem_finRange _, e.apply_symm_apply v⟩

private lemma chainedCliquesGraph_inducedMatchingNum {p k : ℕ} (_hp : 1 ≤ p) (hk : 4 ≤ k) :
    (chainedCliquesGraph p k).inducedMatchingNum = p := by
  let G := chainedCliquesGraph p k
  apply le_antisymm
  · obtain ⟨M, hM⟩ := G.exists_isNInducedMatching_inducedMatchingNum
    rw [← hM.card_eq]
    have hM' := hM.isInducedMatching
    let f : M → Fin p := fun e ↦ e.1.out.1.1
    have hinj : Function.Injective f := by
      intro e₁ e₂ hf
      by_contra hne
      have hne' : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
      have h1 : e₁.1.out.1 ∈ e₁.1 := Sym2.out_fst_mem e₁.1
      have h2 : e₂.1.out.1 ∈ e₂.1 := Sym2.out_fst_mem e₂.1
      have hv_ne : e₁.1.out.1 ≠ e₂.1.out.1 := fun h ↦
        hM'.not_mem_of_ne (Finset.mem_coe.mpr e₁.2) (Finset.mem_coe.mpr e₂.2) hne' h1 (h ▸ h2)
      have h1_fst : e₁.1.out.1.1 = e₂.1.out.1.1 := hf
      have hadj : G.Adj e₁.1.out.1 e₂.1.out.1 := Or.inl ⟨h1_fst, fun h2_snd ↦
        hv_ne (Prod.ext h1_fst h2_snd)⟩
      exact hM'.not_adj (Finset.mem_coe.mpr e₁.2) (Finset.mem_coe.mpr e₂.2) hne' h1 h2 hadj
    have hle := Fintype.card_le_of_injective f hinj
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  · let e_of : Fin p → Sym2 (Fin p × Fin k) := fun i ↦
      s((i, ⟨2, by omega⟩), (i, ⟨3, by omega⟩))
    let Mfin : Finset (Sym2 (Fin p × Fin k)) := Finset.univ.image e_of
    let M : Set (Sym2 (Fin p × Fin k)) := (Mfin : Set (Sym2 (Fin p × Fin k)))
    have hM : G.IsInducedMatching M := by
      rw [isInducedMatching_iff]
      refine ⟨?_, ?_⟩
      · intro e he
        rw [Finset.mem_coe, Finset.mem_image] at he
        obtain ⟨i, _, rfl⟩ := he
        exact Or.inl ⟨rfl, by simp [Fin.ext_iff]⟩
      · intro e₁ he₁ e₂ he₂ hne u hu v hv
        rw [Finset.mem_coe, Finset.mem_image] at he₁ he₂
        obtain ⟨i₁, _, rfl⟩ := he₁
        obtain ⟨i₂, _, rfl⟩ := he₂
        have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg e_of h)
        have hu1 : u.1 = i₁ ∧ (u.2.val = 2 ∨ u.2.val = 3) := by
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp
        have hv1 : v.1 = i₂ ∧ (v.2.val = 2 ∨ v.2.val = 3) := by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
        refine ⟨fun h ↦ hi_ne (hu1.1.symm.trans ((congrArg Prod.fst h).trans hv1.1)), ?_⟩
        intro hadj
        rcases hadj with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
        · exact hi_ne (hu1.1.symm.trans (h1.trans hv1.1))
        · omega
        · omega
    have hinj : Function.Injective e_of := by
      intro i₁ i₂ h
      have hmem : (i₁, (⟨2, by omega⟩ : Fin k)) ∈ e_of i₂ := h ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hmem with heq | heq <;> exact (Prod.mk.inj heq).1
    have hcard : Mfin.card = p := by
      dsimp [Mfin]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hle := hM.card_le_inducedMatchingNum
    rw [hcard] at hle
    exact hle

private lemma chainedCliquesGraph_card_edgeFinset_le {p k : ℕ} (hk : 4 ≤ k) :
    (chainedCliquesGraph p k).edgeFinset.card ≤ p * k.choose 2 + (p - 1) := by
  let G := chainedCliquesGraph p k
  let cliquePart : Fin p → Finset (Sym2 (Fin p × Fin k)) := fun i ↦
    ((⊤ : SimpleGraph (Fin k)).edgeFinset).map
      ⟨Sym2.map (fun j ↦ (i, j)), Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let bridgePart : Finset (Sym2 (Fin p × Fin k)) :=
    (Finset.univ : Finset (Fin (p - 1))).image fun i ↦
      s((⟨i.val, by omega⟩, ⟨1, by omega⟩), (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩))
  have hsub : G.edgeFinset ⊆ (Finset.univ.biUnion cliquePart) ∪ bridgePart := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := (G.mem_edgeSet).mp ((mem_edgeFinset).mp he)
      rcases hadj with ⟨hab1, hab2⟩ | ⟨h1, ha2, hb2⟩ | ⟨h1, hb2, ha2⟩
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ _, ?_⟩)
        refine Finset.mem_map.mpr ⟨s(a.2, b.2),
          by rw [mem_edgeFinset, mem_edgeSet]; exact hab2, ?_⟩
        dsimp only [Function.Embedding.coeFn_mk]
        rw [Sym2.map_mk]
        exact congrArg₂ (fun x y ↦ s(x, y)) rfl (Prod.ext hab1 rfl)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨a.1.val, by omega⟩, Finset.mem_univ _, ?_⟩)
        have hEq1 : (⟨a.1.val, by omega⟩ : Fin p) = a.1 := Fin.ext rfl
        have hEq2 : (⟨1, by omega⟩ : Fin k) = a.2 := Fin.ext ha2.symm
        have hEq3 : (⟨a.1.val + 1, by omega⟩ : Fin p) = b.1 := Fin.ext h1
        have hEq4 : (⟨0, by omega⟩ : Fin k) = b.2 := Fin.ext hb2.symm
        simp [hEq1, hEq2, hEq3, hEq4]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨b.1.val, by omega⟩, Finset.mem_univ _, ?_⟩)
        have hEq1 : (⟨b.1.val, by omega⟩ : Fin p) = b.1 := Fin.ext rfl
        have hEq2 : (⟨1, by omega⟩ : Fin k) = b.2 := Fin.ext hb2.symm
        have hEq3 : (⟨b.1.val + 1, by omega⟩ : Fin p) = a.1 := Fin.ext h1
        have hEq4 : (⟨0, by omega⟩ : Fin k) = a.2 := Fin.ext ha2.symm
        rw [Sym2.eq_swap]
        simp [hEq1, hEq2, hEq3, hEq4]
  have hc_clique : ∀ i : Fin p, (cliquePart i).card = k.choose 2 := fun i ↦ by
    dsimp only [cliquePart]
    rw [Finset.card_map, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hc_union : (Finset.univ.biUnion cliquePart).card ≤ p * k.choose 2 := by
    calc
      (Finset.univ.biUnion cliquePart).card ≤ ∑ i : Fin p, (cliquePart i).card :=
        Finset.card_biUnion_le
      _ = ∑ _i : Fin p, k.choose 2 := Finset.sum_congr rfl fun i _ ↦ hc_clique i
      _ = p * k.choose 2 := by simp
  have hc_bridge : bridgePart.card ≤ p - 1 :=
    (Finset.card_image_le).trans (by simp)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Theorem 6** (`thm:upper_bound_maximum_induced_matching`, `arXiv:2506.22269v1`, Section 3):
For every `p ≥ 1` and infinitely many `n`, there exists a traceable graph `G` on `n` vertices
with `mim(G) = p` and at most `n^2 / (2 * p)` edges. -/
theorem upper_bound_maximum_induced_matching (p : ℕ) (hp : 1 ≤ p) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ G.HasHamiltonianPath ∧ G.inducedMatchingNum = p ∧
        (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / (2 * (p : ℝ)) := by
  let k := max 4 N
  have hk4 : 4 ≤ k := le_max_left 4 N
  have hkN : N ≤ k := le_max_right 4 N
  let eEquiv : Fin p × Fin k ≃ Fin (p * k) := finProdFinEquiv
  let G₀ := chainedCliquesGraph p k
  let G : SimpleGraph (Fin (p * k)) := G₀.comap eEquiv.symm
  let instDecG : DecidableRel G.Adj := fun a b ↦
    inferInstanceAs (Decidable (G₀.Adj (eEquiv.symm a) (eEquiv.symm b)))
  let eIso : G₀ ≃g G :=
    { toFun := eEquiv
      invFun := eEquiv.symm
      left_inv := eEquiv.symm_apply_apply
      right_inv := eEquiv.apply_symm_apply
      map_rel_iff' := by simp [G] }
  have hn_ge : N ≤ p * k := hkN.trans (Nat.le_mul_of_pos_left k hp)
  have hham : G.HasHamiltonianPath :=
    eIso.hasHamiltonianPath_iff.mp (chainedCliquesGraph_hasHamiltonianPath hp hk4)
  have hmim : G.inducedMatchingNum = p :=
    eIso.inducedMatchingNum_eq.symm.trans (chainedCliquesGraph_inducedMatchingNum hp hk4)
  have hedge_eq : G.edgeFinset.card = G₀.edgeFinset.card := by
    let fSym : Sym2 (Fin p × Fin k) ≃ Sym2 (Fin (p * k)) :=
      { toFun := Sym2.map eEquiv
        invFun := Sym2.map eEquiv.symm
        left_inv := fun e ↦ by induction e using Sym2.ind with | _ x y => simp
        right_inv := fun e ↦ by induction e using Sym2.ind with | _ x y => simp }
    refine Finset.card_bij (fun e _ ↦ fSym.symm e) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ fSym.symm.injective h)
      (fun e he ↦ ⟨fSym e, ?_, fSym.symm_apply_apply e⟩)
    · induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset] at he ⊢
        simpa [fSym, G] using he
    · induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset] at he ⊢
        simpa [fSym, G] using he
  have hedge_nat : G.edgeFinset.card ≤ p * k.choose 2 + (p - 1) := by
    rw [hedge_eq]
    exact chainedCliquesGraph_card_edgeFinset_le hk4
  have hedge_R : (G.edgeFinset.card : ℝ) ≤ (p * k : ℝ) ^ 2 / (2 * (p : ℝ)) := by
    have hle1 : (G.edgeFinset.card : ℝ) ≤ (p : ℝ) * (k.choose 2 : ℝ) + ((p : ℝ) - 1) := by
      have hcast :
          ((G.edgeFinset.card : ℕ) : ℝ) ≤ ((p * k.choose 2 + (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast hedge_nat
      simpa [Nat.cast_sub hp] using hcast
    have hchoose : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have h := Nat.choose_two_right k
      have hev : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
      have hcast : (k.choose 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
        rw [h, Nat.cast_div hev (by norm_num)]
        norm_num
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
      norm_num
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hbound : (p : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) / 2) + ((p : ℝ) - 1) ≤
        ((p : ℝ) * (k : ℝ)) ^ 2 / (2 * (p : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [hchoose] at hle1
    exact hle1.trans (by simpa [mul_comm] using hbound)
  refine ⟨p * k, G, instDecG, hn_ge, hham, hmim, ?_⟩
  simpa [Nat.cast_mul] using hedge_R

end UpperBound

end Papers.arxiv_2506_22269
