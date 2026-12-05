module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Alejandro-Soto, Joel Antonio
   Trejo-Sanchez, Carlos Segura, "A Practical Linear Time Algorithm for Optimal Tree
   Decomposition of Halin Graphs", arXiv:2506.02346, https://arxiv.org/abs/2506.02346. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02346.Algorithm
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import Mathlib.Tactic.FinCases

/-!
# Concrete Halin Graph Witnesses and Formalization Note Counterexamples

This module constructs two concrete, non-degenerate `HalinGraph` witnesses on standard Lean axioms:

1. `k4Halin : HalinGraph (Fin 4)`: the complete graph `K_4` realized from the star skeleton
   `K_{1, 3}` (one internal vertex `0` of degree `3`, three leaves `1, 2, 3`).
2. `prismHalin : HalinGraph (Fin 6)`: the triangular prism graph `K_3 □ K_2` realized from a
   double-star skeleton with two adjacent internal vertices `0, 1` (each of degree `3`) and four
   leaves `2, 3, 4, 5` (non-complete, exercising all three branches of `Ah-Td`: 2-dependency,
   1-dependency, and base case).

It also provides two public counterexample theorems on `k4Halin` backing the two entries in
`## Formalization Notes` in `Papers/arxiv_2506_02346/README.md`:

- `exists_wellDefined_ahTd_width_ne_three`: `Ah-Td` returns width `2` (for `AH_1`) and width `1`
  (for `AH_2`) on a leaf child, refuting the literal statement "width three" in Proposition 3
  (`main.tex:447`) and justifying our sharp repair `width ≤ 3`.
- `exists_recursive_call_not_strictlySmaller`: on `AH_2(0, 2, 3)` in `k4Halin`, the recursive call
  `AH_1(0, 2, 2)` has the exact same vertex set as `AH_2(0, 2, 3)`, refuting the literal claim
  that every recursive call is "strictly smaller" under Definition 8
  (`main.tex:374, 378, 431, 469`), while our skeleton-block measure `ahMeasure` strictly decreases.

## Main definitions

- `Papers.arxiv_2506_02346.k4Halin`: Concrete `HalinGraph (Fin 4)` witness (`K_4`).
- `Papers.arxiv_2506_02346.prismHalin`: Concrete `HalinGraph (Fin 6)` witness (triangular prism).

## Main results

- `Papers.arxiv_2506_02346.k4Halin_graph_eq_top`: `k4Halin.graph = ⊤` (so `K_4` is Halin and
  has treewidth `3`).
- `Papers.arxiv_2506_02346.prismHalin_joint_witness`: Joint non-vacuity witness on `prismHalin`
  exercising all three branches of `Ah-Td`, Proposition 1, Appendix A, Corollary 1, Propositions
  2–4, and `treewidth = 3`.
- `Papers.arxiv_2506_02346.exists_wellDefined_ahTd_width_ne_three`: Formalization Note 1
  witness.
- `Papers.arxiv_2506_02346.exists_recursive_call_not_strictlySmaller`: Formalization Note 2
  witness.
-/

public section

namespace Papers.arxiv_2506_02346

open SimpleGraph

/-! ### Helper: Genus-Zero `PlanarRotation` for Finite Trees -/

/-- Build a `PlanarRotation` on any finite tree `T` with `|V| ≥ 2` from a vertex-cyclic dart
permutation `rot` whose induced face permutation `dartRev T * rot` acts transitively as a single
cycle on all darts. -/
private def planarRotationOfTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (h2 : 2 ≤ Fintype.card V)
    (rot : Equiv.Perm T.Dart)
    (hfst : ∀ d : T.Dart, (rot d).fst = d.fst)
    (hsame : ∀ d₁ d₂ : T.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂)
    (hface_one : ∀ d₁ d₂ : T.Dart, (dartRev T * rot).SameCycle d₁ d₂) :
    PlanarRotation T where
  rot := rot
  fst_rot := hfst
  sameCycle_of_fst_eq := hsame
  euler_eq_two := by
    classical
    have hnoiso : ∀ v : V, ∃ w : V, T.Adj v w := by
      intro v
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, huv⟩ := exists_ne v
      obtain ⟨p⟩ := hT.connected.preconnected v u
      have hnn := Walk.not_nil_of_ne huv.symm (p := p)
      exact ⟨p.snd, p.adj_snd hnn⟩
    have hfst_inv : ∀ d : T.Dart, (rot⁻¹ d).fst = d.fst := fun d ↦ by
      have h := hfst (rot⁻¹ d)
      rw [Equiv.Perm.inv_def, rot.apply_symm_apply] at h
      exact h.symm
    have hfst_zpow : ∀ (k : ℤ) (d : T.Dart), ((rot ^ k) d).fst = d.fst := by
      intro k d
      induction k using Int.induction_on generalizing d with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hfst]
      | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hfst_inv]
    have hsc : ∀ d₁ d₂ : T.Dart, rot.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := fun d₁ d₂ ↦
      ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, hfst_zpow], hsame d₁ d₂⟩
    let eV : Quotient (Equiv.Perm.SameCycle.setoid rot) ≃ V :=
      { toFun := Quotient.lift (fun d : T.Dart ↦ d.fst) fun _ _ h ↦ (hsc _ _).mp h
        invFun := fun v ↦ ⟦⟨(v, (hnoiso v).choose), (hnoiso v).choose_spec⟩⟧
        left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc _ _).mpr rfl)
        right_inv := fun _ ↦ rfl }
    have hrot_cnt : TauCeti.orbitCount rot = Fintype.card V := by
      rw [TauCeti.orbitCount_def, Nat.card_congr eV, Nat.card_eq_fintype_card]
    have hpm : 2 * TauCeti.orbitCount (dartRev T) = Nat.card T.Dart :=
      (dartRev_isPerfectMatching T).two_mul_orbitCount
    have hdart : Nat.card T.Dart = 2 * T.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, T.dart_card_eq_twice_card_edges]
    have hE_ncard : T.edgeSet.ncard = T.edgeFinset.card := by
      rw [← T.coe_edgeFinset, Set.ncard_coe_finset]
    have htree := hT.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at htree
    have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne_V
    obtain ⟨w₀, hw₀⟩ := hnoiso v₀
    have hne_dart : Nonempty T.Dart := ⟨⟨(v₀, w₀), hw₀⟩⟩
    have hface_le : TauCeti.orbitCount (dartRev T * rot) ≤ 1 :=
      TauCeti.orbitCount_le_one_iff.mpr hface_one
    have hface_pos : 0 < TauCeti.orbitCount (dartRev T * rot) := by
      rw [TauCeti.orbitCount_def]
      have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid (dartRev T * rot))) :=
        ⟨⟦hne_dart.some⟧⟩
      exact Nat.card_pos
    have hface_eq : TauCeti.orbitCount (dartRev T * rot) = 1 := by omega
    omega

private theorem sameCycle_step {α : Type*} {f : Equiv.Perm α} {x y : α} (h : f x = y) :
    f.SameCycle x y :=
  ⟨1, by simpa using h⟩

private theorem ncard_neighborSet_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]

/-! ### Witness 1: `K_4` (`k4Halin : HalinGraph (Fin 4)`) -/

/-- Star skeleton `K_{1, 3}` on `Fin 4` centered at `0`. -/
def k4Skeleton : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private instance instDecidableRelK4Skeleton : DecidableRel k4Skeleton.Adj := by
  intro a b
  unfold k4Skeleton
  dsimp only
  infer_instance

private theorem k4Skeleton_isTree : k4Skeleton.IsTree := by
  let p : Fin 4 → Fin 4 := fun _ ↦ 0
  have hlt : ∀ i : Fin 4, i ≠ 0 → p i < i := fun i hi ↦ by
    fin_cases i <;> simp [p] at hi ⊢
  have heq : k4Skeleton = parentTree p := by
    ext a b
    rw [parentTree_adj hlt]
    fin_cases a <;> fin_cases b <;> decide
  rw [heq]
  exact parentTree_isTree hlt

private def k4RotFun (d : k4Skeleton.Dart) : k4Skeleton.Dart :=
  if d.fst = 0 then
    match d.snd with
    | 1 => ⟨(0, 2), by decide⟩
    | 2 => ⟨(0, 3), by decide⟩
    | _ => ⟨(0, 1), by decide⟩
  else d

private def k4RotInv (d : k4Skeleton.Dart) : k4Skeleton.Dart :=
  if d.fst = 0 then
    match d.snd with
    | 2 => ⟨(0, 1), by decide⟩
    | 3 => ⟨(0, 2), by decide⟩
    | _ => ⟨(0, 3), by decide⟩
  else d

private def k4Rot : Equiv.Perm k4Skeleton.Dart where
  toFun := k4RotFun
  invFun := k4RotInv
  left_inv d := by
    rcases d with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
  right_inv d := by
    rcases d with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl

private theorem k4Face_sameCycle (d₁ d₂ : k4Skeleton.Dart) :
    (dartRev k4Skeleton * k4Rot).SameCycle d₁ d₂ := by
  let f : Equiv.Perm k4Skeleton.Dart := dartRev k4Skeleton * k4Rot
  let e01 : k4Skeleton.Dart := ⟨(0, 1), by decide⟩
  let e20 : k4Skeleton.Dart := ⟨(2, 0), by decide⟩
  let e02 : k4Skeleton.Dart := ⟨(0, 2), by decide⟩
  let e30 : k4Skeleton.Dart := ⟨(3, 0), by decide⟩
  let e03 : k4Skeleton.Dart := ⟨(0, 3), by decide⟩
  let e10 : k4Skeleton.Dart := ⟨(1, 0), by decide⟩
  have s01 : f.SameCycle e01 e20 := sameCycle_step rfl
  have s20 : f.SameCycle e20 e02 := sameCycle_step rfl
  have s02 : f.SameCycle e02 e30 := sameCycle_step rfl
  have s30 : f.SameCycle e30 e03 := sameCycle_step rfl
  have s03 : f.SameCycle e03 e10 := sameCycle_step rfl
  have hreach : ∀ d : k4Skeleton.Dart, f.SameCycle e01 d := by
    rintro ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact Equiv.Perm.SameCycle.rfl
    · exact s01.trans s20
    · exact ((s01.trans s20).trans s02).trans s30
    · exact (((s01.trans s20).trans s02).trans s30).trans s03
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact s01
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact (s01.trans s20).trans s02
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  exact (hreach d₁).symm.trans (hreach d₂)

/-- Concrete `HalinGraph (Fin 4)` witness realizing the complete graph `K_4` from the star
skeleton `K_{1, 3}`. -/
def k4Halin : HalinGraph (Fin 4) where
  skeleton := k4Skeleton
  isTree := k4Skeleton_isTree
  no_degree_two := by
    intro v
    rw [ncard_neighborSet_eq_degree]
    fin_cases v <;> decide
  four_le_card := by simp
  embedding := planarRotationOfTree k4Skeleton_isTree (by decide) k4Rot
    (fun d ↦ by
      rcases d with ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl)
    (fun d₁ d₂ hfst ↦ by
      rcases d₁ with ⟨⟨a₁, b₁⟩, h₁⟩
      rcases d₂ with ⟨⟨a₂, b₂⟩, h₂⟩
      dsimp only at hfst
      subst hfst
      let e01 : k4Skeleton.Dart := ⟨(0, 1), by decide⟩
      let e02 : k4Skeleton.Dart := ⟨(0, 2), by decide⟩
      let e03 : k4Skeleton.Dart := ⟨(0, 3), by decide⟩
      have s12 : k4Rot.SameCycle e01 e02 := sameCycle_step rfl
      have s23 : k4Rot.SameCycle e02 e03 := sameCycle_step rfl
      have h0 : ∀ b (hb : k4Skeleton.Adj 0 b), k4Rot.SameCycle e01 ⟨(0, b), hb⟩ := fun b hb ↦ by
        fin_cases b
        · exact absurd hb (by decide)
        · exact Equiv.Perm.SameCycle.rfl
        · exact s12
        · exact s12.trans s23
      fin_cases a₁
      · exact (h0 b₁ h₁).symm.trans (h0 b₂ h₂)
      · fin_cases b₁ <;> fin_cases b₂ <;> first
          | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
          | exact Equiv.Perm.SameCycle.rfl
      · fin_cases b₁ <;> fin_cases b₂ <;> first
          | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
          | exact Equiv.Perm.SameCycle.rfl
      · fin_cases b₁ <;> fin_cases b₂ <;> first
          | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
          | exact Equiv.Perm.SameCycle.rfl)
    k4Face_sameCycle

private theorem k4Halin_skeleton_eq : k4Halin.skeleton = k4Skeleton := rfl

private theorem k4Halin_degree_zero [DecidableRel k4Halin.skeleton.Adj] :
    k4Halin.skeleton.degree 0 = 3 := by
  rw [← ncard_neighborSet_eq_degree, k4Halin_skeleton_eq, ncard_neighborSet_eq_degree]
  decide

private theorem k4Halin_degree_ne_zero [DecidableRel k4Halin.skeleton.Adj] {v : Fin 4}
    (hv : v ≠ 0) : k4Halin.skeleton.degree v = 1 := by
  rw [← ncard_neighborSet_eq_degree, k4Halin_skeleton_eq, ncard_neighborSet_eq_degree]
  fin_cases v <;> first | exact absurd rfl hv | decide

/-- The underlying graph of `k4Halin` is the complete graph `K_4 = ⊤` on `Fin 4`. -/
theorem k4Halin_graph_eq_top : k4Halin.graph = ⊤ := by
  classical
  ext u w
  rw [HalinGraph.graph_adj_iff, top_adj]
  constructor
  · rintro (h | h)
    · exact h.ne
    · exact h.ne
  · intro hne
    have hleaf_ne0 : ∀ x : Fin 4, x ≠ 0 → IsLeaf k4Halin.skeleton x := fun x hx ↦
      isLeaf_iff_degree_eq_one.mpr (k4Halin_degree_ne_zero hx)
    by_cases hu : u = 0
    · left; rw [k4Halin_skeleton_eq]; subst hu
      fin_cases w <;> first | exact absurd rfl hne | decide
    · by_cases hw : w = 0
      · left; rw [k4Halin_skeleton_eq]; subst hw
        fin_cases u <;> first | exact absurd rfl hne | decide
      · right
        have hdeg : k4Halin.leafCycle.degree u = 2 :=
          k4Halin.degree_leafCycle_of_isLeaf (hleaf_ne0 u hu)
        have hsub : k4Halin.leafCycle.neighborFinset u ⊆
            (Finset.univ.erase (0 : Fin 4)).erase u := by
          intro x hx
          rw [mem_neighborFinset] at hx
          have hx_ne_u : x ≠ u := hx.ne.symm
          have hx_leaf : IsLeaf k4Halin.skeleton x := (k4Halin.isLeaf_of_leafCycle_adj hx).2
          have hx_ne_0 : x ≠ 0 := by
            intro h0; subst h0
            have h1 := isLeaf_iff_degree_eq_one.mp hx_leaf
            have h3 := k4Halin_degree_zero
            omega
          simp [hx_ne_u, hx_ne_0]
        have hcard_rhs : ((Finset.univ.erase (0 : Fin 4)).erase u).card = 2 := by
          fin_cases u <;> first | exact absurd rfl hu | decide
        have hcard_lhs : (k4Halin.leafCycle.neighborFinset u).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
        have heq : k4Halin.leafCycle.neighborFinset u =
            (Finset.univ.erase (0 : Fin 4)).erase u :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [← mem_neighborFinset, heq]
        simp [hw, hne.symm]

/-- `K_4` is a Halin graph and has treewidth `3`. -/
theorem k4_isHalin_and_treewidth :
    IsHalinGraph (⊤ : SimpleGraph (Fin 4)) ∧ (⊤ : SimpleGraph (Fin 4)).treewidth = 3 := by
  have hH : IsHalinGraph (⊤ : SimpleGraph (Fin 4)) :=
    isHalinGraph_iff.mpr ⟨k4Halin, k4Halin_graph_eq_top⟩
  exact ⟨hH, hH.treewidth_eq_three⟩

/-! ### Formalization Notes 1 & 2: Compiling Counterexamples on `k4Halin` -/

private theorem k4Halin_root_eq_zero : k4Halin.hTdOrder.root = 0 := by
  classical
  have hr_int := k4Halin.hTdOrder.root_internal
  rw [isInternal_iff_degree_ne_one] at hr_int
  by_contra hne
  exact hr_int (k4Halin_degree_ne_zero hne)

private theorem k4Halin_childCount_root :
    childCount k4Halin.isTree k4Halin.hTdOrder.root k4Halin.hTdOrder.root = 3 := by
  classical
  rw [← degree_root_eq_childCount, k4Halin_root_eq_zero]
  exact k4Halin_degree_zero

private theorem k4Halin_child_isLeaf (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ childCount k4Halin.isTree k4Halin.hTdOrder.root k4Halin.hTdOrder.root) :
    IsLeaf k4Halin.skeleton (k4Halin.hTdOrder.childAt k4Halin.hTdOrder.root k hk1 hk2) := by
  classical
  have hne : k4Halin.hTdOrder.childAt k4Halin.hTdOrder.root k hk1 hk2 ≠ 0 := by
    rw [← k4Halin_root_eq_zero]
    exact (k4Halin.hTdOrder.isChild_childAt k4Halin.hTdOrder.root k hk1 hk2).ne_root
  exact isLeaf_iff_degree_eq_one.mpr (k4Halin_degree_ne_zero hne)

/-- **Formalization Note 1 witness (Proposition 3, `main.tex:447`)**: on `k4Halin`, `Ah-Td` produces
a valid tree decomposition of exact width `2` (`≠ 3`) on `AH_1(0, 1, 1)` and exact width `1`
(`≠ 3`) on `AH_2(0, 1, 1)`, refuting the literal claim that every call returns width `3` and
verifying our sharp repair `width ≤ 3`. -/
theorem exists_wellDefined_ahTd_width_ne_three :
    ∃ (O : AdjacencyOrder k4Halin) (c₁ c₂ : O.AHCall),
      c₁.t = .type1 ∧ c₂.t = .type2 ∧
      (O.ahTdDecomp c₁).width = 2 ∧ (O.ahTdDecomp c₁).width ≠ 3 ∧
      (O.ahTdDecomp c₂).width = 1 ∧ (O.ahTdDecomp c₂).width ≠ 3 := by
  set O := k4Halin.hTdOrder
  have h3 : childCount k4Halin.isTree O.root O.root = 3 := k4Halin_childCount_root
  let c₁ : O.AHCall :=
    ⟨.type1, O.root, 1, 1, ⟨le_rfl, le_rfl, by omega, fun h ↦ by have := h.2.2.2; omega⟩⟩
  let c₂ : O.AHCall :=
    ⟨.type2, O.root, 1, 1, ⟨le_rfl, le_rfl, by omega, fun h ↦ by cases h.1⟩⟩
  have hl : IsLeaf k4Halin.skeleton (O.childAt O.root 1 le_rfl (by omega)) :=
    k4Halin_child_isLeaf 1 le_rfl (by rw [k4Halin_childCount_root]; decide)
  have h1 : (O.ahTdDecomp c₁).width = 2 := (O.appendixB_baseCase c₁ rfl hl).2
  have h2 : (O.ahTdDecomp c₂).width = 1 := (O.appendixB_baseCase c₂ rfl hl).2
  exact ⟨O, c₁, c₂, rfl, rfl, h1, by omega, h2, by omega⟩

/-- **Formalization Note 2 witness (Definition 8 & Proposition 2, `main.tex:374, 378, 431, 469`)**:
on `k4Halin`, the call `c₁ = AH_2(0, 2, 3)` directly invokes `c₂ = AH_1(0, 2, 2)`, whose vertex
set equals that of `c₁` (hence `¬ StrictlySmallerAH`), while the skeleton-block measure
`ahMeasure` strictly decreases (`O.ahMeasure c₂ < O.ahMeasure c₁`). -/
theorem exists_recursive_call_not_strictlySmaller :
    ∃ (O : AdjacencyOrder k4Halin) (c₁ c₂ : O.AHCall),
      O.ahCallEdge c₁ c₂ ∧
      O.ahMeasure c₂ < O.ahMeasure c₁ ∧
      O.ahVerts c₂.t c₂.v c₂.i c₂.j c₂.hwf.hi1 c₂.hwf.hij c₂.hwf.hj =
        O.ahVerts c₁.t c₁.v c₁.i c₁.j c₁.hwf.hi1 c₁.hwf.hij c₁.hwf.hj ∧
      ¬ O.StrictlySmallerAH c₂.t c₂.v c₂.i c₂.j c₂.hwf.hi1 c₂.hwf.hij c₂.hwf.hj
        c₁.t c₁.v c₁.i c₁.j c₁.hwf.hi1 c₁.hwf.hij c₁.hwf.hj := by
  set O := k4Halin.hTdOrder
  have h3 : childCount k4Halin.isTree O.root O.root = 3 := k4Halin_childCount_root
  let c₁ : O.AHCall :=
    ⟨.type2, O.root, 2, 3, ⟨by omega, by omega, by omega, fun h ↦ by cases h.1⟩⟩
  let c₂ : O.AHCall := O.twoDepLeftCall c₁ (Nat.lt_succ_self 2)
  have hedge : O.ahCallEdge c₁ c₂ := O.ahCallEdge_twoDepLeft c₁ (Nat.lt_succ_self 2)
  have hlt : O.ahMeasure c₂ < O.ahMeasure c₁ := O.ahMeasure_lt_of_ahCallEdge hedge
  have hleaf3 : IsLeaf k4Halin.skeleton (O.childAt O.root 3 (by omega) (by omega)) :=
    k4Halin_child_isLeaf 3 (by decide) (by rw [k4Halin_childCount_root])
  have hveq : O.ahVerts c₂.t c₂.v c₂.i c₂.j c₂.hwf.hi1 c₂.hwf.hij c₂.hwf.hj =
      O.ahVerts c₁.t c₁.v c₁.i c₁.j c₁.hwf.hi1 c₁.hwf.hij c₁.hwf.hj :=
    O.ahVerts_twoDepLeftCall_eq_of_leaf_next c₁ rfl rfl hleaf3
  refine ⟨O, c₁, c₂, hedge, hlt, hveq, ?_⟩
  rw [O.strictlySmallerAH_iff, hveq]
  exact lt_irrefl _

/-! ### Witness 2: Triangular Prism (`prismHalin : HalinGraph (Fin 6)`) -/

/-- Double-star skeleton tree on `Fin 6`: internal vertices `0, 1` joined by edge `(0, 1)`,
leaves `2, 3` attached to `0`, and leaves `4, 5` attached to `1`. -/
def prismSkeleton : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
    (a = 1 ∧ (b = 4 ∨ b = 5)) ∨ (b = 1 ∧ (a = 4 ∨ a = 5))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

private instance instDecidableRelPrismSkeleton : DecidableRel prismSkeleton.Adj := by
  intro a b
  unfold prismSkeleton
  dsimp only
  infer_instance

private theorem prismSkeleton_isTree : prismSkeleton.IsTree := by
  let p : Fin 6 → Fin 6
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1
  have hlt : ∀ i : Fin 6, i ≠ 0 → p i < i := fun i hi ↦ by
    fin_cases i <;> simp [p] at hi ⊢
  have heq : prismSkeleton = parentTree p := by
    ext a b
    rw [parentTree_adj hlt]
    fin_cases a <;> fin_cases b <;> decide
  rw [heq]
  exact parentTree_isTree hlt

private def prismRotFun (d : prismSkeleton.Dart) : prismSkeleton.Dart :=
  if d.fst = 0 then
    match d.snd with
    | 1 => ⟨(0, 2), by decide⟩
    | 2 => ⟨(0, 3), by decide⟩
    | _ => ⟨(0, 1), by decide⟩
  else if d.fst = 1 then
    match d.snd with
    | 0 => ⟨(1, 4), by decide⟩
    | 4 => ⟨(1, 5), by decide⟩
    | _ => ⟨(1, 0), by decide⟩
  else d

private def prismRotInv (d : prismSkeleton.Dart) : prismSkeleton.Dart :=
  if d.fst = 0 then
    match d.snd with
    | 2 => ⟨(0, 1), by decide⟩
    | 3 => ⟨(0, 2), by decide⟩
    | _ => ⟨(0, 3), by decide⟩
  else if d.fst = 1 then
    match d.snd with
    | 4 => ⟨(1, 0), by decide⟩
    | 5 => ⟨(1, 4), by decide⟩
    | _ => ⟨(1, 5), by decide⟩
  else d

private def prismRot : Equiv.Perm prismSkeleton.Dart where
  toFun := prismRotFun
  invFun := prismRotInv
  left_inv d := by
    rcases d with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
  right_inv d := by
    rcases d with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl

private theorem prismFace_sameCycle (d₁ d₂ : prismSkeleton.Dart) :
    (dartRev prismSkeleton * prismRot).SameCycle d₁ d₂ := by
  let f : Equiv.Perm prismSkeleton.Dart := dartRev prismSkeleton * prismRot
  let e01 : prismSkeleton.Dart := ⟨(0, 1), by decide⟩
  let e20 : prismSkeleton.Dart := ⟨(2, 0), by decide⟩
  let e02 : prismSkeleton.Dart := ⟨(0, 2), by decide⟩
  let e30 : prismSkeleton.Dart := ⟨(3, 0), by decide⟩
  let e03 : prismSkeleton.Dart := ⟨(0, 3), by decide⟩
  let e10 : prismSkeleton.Dart := ⟨(1, 0), by decide⟩
  let e41 : prismSkeleton.Dart := ⟨(4, 1), by decide⟩
  let e14 : prismSkeleton.Dart := ⟨(1, 4), by decide⟩
  let e51 : prismSkeleton.Dart := ⟨(5, 1), by decide⟩
  let e15 : prismSkeleton.Dart := ⟨(1, 5), by decide⟩
  have r20 : f.SameCycle e01 e20 := sameCycle_step rfl
  have r02 : f.SameCycle e01 e02 := r20.trans (sameCycle_step rfl)
  have r30 : f.SameCycle e01 e30 := r02.trans (sameCycle_step rfl)
  have r03 : f.SameCycle e01 e03 := r30.trans (sameCycle_step rfl)
  have r10 : f.SameCycle e01 e10 := r03.trans (sameCycle_step rfl)
  have r41 : f.SameCycle e01 e41 := r10.trans (sameCycle_step rfl)
  have r14 : f.SameCycle e01 e14 := r41.trans (sameCycle_step rfl)
  have r51 : f.SameCycle e01 e51 := r14.trans (sameCycle_step rfl)
  have r15 : f.SameCycle e01 e15 := r51.trans (sameCycle_step rfl)
  have hreach : ∀ d : prismSkeleton.Dart, f.SameCycle e01 d := by
    rintro ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | exact Equiv.Perm.SameCycle.rfl
      | exact r20 | exact r02 | exact r30 | exact r03
      | exact r10 | exact r41 | exact r14 | exact r51 | exact r15
  exact (hreach d₁).symm.trans (hreach d₂)

/-- Concrete non-complete `HalinGraph (Fin 6)` witness (triangular prism) with `2` internal
vertices (`0, 1`) and `4` leaves (`2, 3, 4, 5`). -/
def prismHalin : HalinGraph (Fin 6) where
  skeleton := prismSkeleton
  isTree := prismSkeleton_isTree
  no_degree_two := by
    intro v
    rw [ncard_neighborSet_eq_degree]
    fin_cases v <;> decide
  four_le_card := by simp
  embedding := planarRotationOfTree prismSkeleton_isTree (by decide) prismRot
    (fun d ↦ by
      rcases d with ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl)
    (fun d₁ d₂ hfst ↦ by
      rcases d₁ with ⟨⟨a₁, b₁⟩, h₁⟩
      rcases d₂ with ⟨⟨a₂, b₂⟩, h₂⟩
      dsimp only at hfst
      subst hfst
      let e01 : prismSkeleton.Dart := ⟨(0, 1), by decide⟩
      let e02 : prismSkeleton.Dart := ⟨(0, 2), by decide⟩
      let e03 : prismSkeleton.Dart := ⟨(0, 3), by decide⟩
      let e10 : prismSkeleton.Dart := ⟨(1, 0), by decide⟩
      let e14 : prismSkeleton.Dart := ⟨(1, 4), by decide⟩
      let e15 : prismSkeleton.Dart := ⟨(1, 5), by decide⟩
      have s012 : prismRot.SameCycle e01 e02 := sameCycle_step rfl
      have s013 : prismRot.SameCycle e01 e03 := s012.trans (sameCycle_step rfl)
      have s104 : prismRot.SameCycle e10 e14 := sameCycle_step rfl
      have s105 : prismRot.SameCycle e10 e15 := s104.trans (sameCycle_step rfl)
      have h0 : ∀ b (hb : prismSkeleton.Adj 0 b), prismRot.SameCycle e01 ⟨(0, b), hb⟩ :=
        fun b hb ↦ by
          fin_cases b <;> first
            | exact absurd hb (by decide) | exact Equiv.Perm.SameCycle.rfl
            | exact s012 | exact s013
      have h1 : ∀ b (hb : prismSkeleton.Adj 1 b), prismRot.SameCycle e10 ⟨(1, b), hb⟩ :=
        fun b hb ↦ by
          fin_cases b <;> first
            | exact absurd hb (by decide) | exact Equiv.Perm.SameCycle.rfl
            | exact s104 | exact s105
      fin_cases a₁
      · exact (h0 b₁ h₁).symm.trans (h0 b₂ h₂)
      · exact (h1 b₁ h₁).symm.trans (h1 b₂ h₂)
      · fin_cases b₁ <;> fin_cases b₂ <;> first
          | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
          | exact Equiv.Perm.SameCycle.rfl
      · fin_cases b₁ <;> fin_cases b₂ <;> first
          | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
          | exact Equiv.Perm.SameCycle.rfl
      · fin_cases b₁ <;> fin_cases b₂ <;> first
          | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
          | exact Equiv.Perm.SameCycle.rfl
      · fin_cases b₁ <;> fin_cases b₂ <;> first
          | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
          | exact Equiv.Perm.SameCycle.rfl)
    prismFace_sameCycle

private theorem prismHalin_skeleton_eq : prismHalin.skeleton = prismSkeleton := rfl

private theorem prismHalin_degree_01 [DecidableRel prismHalin.skeleton.Adj] {v : Fin 6}
    (hv : v = 0 ∨ v = 1) : prismHalin.skeleton.degree v = 3 := by
  rw [← ncard_neighborSet_eq_degree, prismHalin_skeleton_eq, ncard_neighborSet_eq_degree]
  rcases hv with rfl | rfl <;> decide

private theorem prismHalin_degree_leaf [DecidableRel prismHalin.skeleton.Adj] {v : Fin 6}
    (hv0 : v ≠ 0) (hv1 : v ≠ 1) : prismHalin.skeleton.degree v = 1 := by
  rw [← ncard_neighborSet_eq_degree, prismHalin_skeleton_eq, ncard_neighborSet_eq_degree]
  fin_cases v <;> first | exact absurd rfl hv0 | exact absurd rfl hv1 | decide

/-- `prismHalin.graph` is genuinely non-complete (`¬ Adj 0 4`). -/
theorem prismHalin_not_adj_0_4 : ¬ prismHalin.graph.Adj 0 4 := by
  classical
  rw [HalinGraph.graph_adj_iff]
  rintro (hsk | hlc)
  · rw [prismHalin_skeleton_eq] at hsk
    exact absurd hsk (by decide)
  · have h0_leaf := (prismHalin.isLeaf_of_leafCycle_adj hlc).1
    have h1 := isLeaf_iff_degree_eq_one.mp h0_leaf
    have h3 := prismHalin_degree_01 (Or.inl rfl)
    omega

/-- Joint non-vacuity witness on `prismHalin`: verifies `prismHalin.graph` is a non-complete Halin
graph with exact treewidth `3`, `H-Td` returns exact width `3` within the linear step/call/node
bounds, and `Ah-Td` genuinely invokes a 1-dependency call (descending into the second internal
vertex), a 2-dependency call, and a base-case call. -/
theorem prismHalin_joint_witness :
    IsHalinGraph prismHalin.graph ∧
    ¬ prismHalin.graph.Adj 0 4 ∧
    prismHalin.graph.treewidth = 3 ∧
    prismHalin.hTdDecomp.width = 3 ∧
    prismHalin.hTdOrder.climbAssignX.steps ≤ 12 ∧
    prismHalin.hTdOrder.climbBuildChildren.steps ≤ 12 ∧
    prismHalin.hTdOrder.ahCallCount prismHalin.hTdCall ≤ 12 ∧
    (prismHalin.hTdOrder.ahTd prismHalin.hTdCall).numNodes ≤ 24 ∧
    (∃ c_one c_child : prismHalin.hTdOrder.AHCall,
      c_one.i = c_one.j ∧ prismHalin.hTdOrder.ahCallEdge c_one c_child) := by
  classical
  have hH : IsHalinGraph prismHalin.graph := isHalinGraph_iff.mpr ⟨prismHalin, rfl⟩
  have hprop4 := prismHalin.proposition_hTd_optimal_linear
  have hcard6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
  refine ⟨hH, prismHalin_not_adj_0_4, prismHalin.treewidth_eq_three, hprop4.1,
    by omega, by omega, by omega, by omega, ?_⟩
  let O := prismHalin.hTdOrder
  have hr01 : O.root = 0 ∨ O.root = 1 := by
    have hint := O.root_internal
    rw [isInternal_iff_degree_ne_one] at hint
    by_contra hnot
    push Not at hnot
    exact hint (prismHalin_degree_leaf hnot.1 hnot.2)
  have hchild_iff : ∀ r c : Fin 6,
      prismHalin.isTree.IsChild r r c ↔ prismHalin.skeleton.Adj r c := fun r c ↦ by
    have hset := Set.ext_iff.mp (neighborSet_root_eq_children prismHalin.isTree r) c
    exact hset.symm
  have hother : ∃ c_int : Fin 6, prismHalin.isTree.IsChild O.root O.root c_int ∧
      IsInternal prismHalin.skeleton c_int := by
    rcases hr01 with hr0 | hr1
    · refine ⟨1, ?_, ?_⟩
      · rw [hr0, hchild_iff, prismHalin_skeleton_eq]; decide
      · rw [isInternal_iff_degree_ne_one]; have := prismHalin_degree_01 (Or.inr rfl); omega
    · refine ⟨0, ?_, ?_⟩
      · rw [hr1, hchild_iff, prismHalin_skeleton_eq]; decide
      · rw [isInternal_iff_degree_ne_one]; have := prismHalin_degree_01 (Or.inl rfl); omega
  obtain ⟨c_int, hchild, hint⟩ := hother
  obtain ⟨k, hk1, hk2, hck⟩ := O.exists_childAt_of_isChild hchild
  have hdeg3 : childCount prismHalin.isTree O.root O.root = 3 := by
    rw [← degree_root_eq_childCount]
    exact prismHalin_degree_01 hr01
  let c_one : O.AHCall :=
    ⟨.type1, O.root, k, k, ⟨hk1, le_rfl, hk2, fun h ↦ by have := h.2.2.1; have := h.2.2.2; omega⟩⟩
  have hint' : IsInternal prismHalin.skeleton (O.childAt c_one.v c_one.i c_one.hwf.hi1
      (by have := c_one.hwf.hij; have := c_one.hwf.hj; omega)) := by
    simpa [c_one, hck] using hint
  exact ⟨c_one, O.oneDepCall c_one hint', rfl, O.ahCallEdge_oneDep c_one rfl hint'⟩

end Papers.arxiv_2506_02346
