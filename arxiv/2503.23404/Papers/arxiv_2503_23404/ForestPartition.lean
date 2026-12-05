module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.MatchingCounting
public import Papers.arxiv_2503_23404.PartitionRestriction
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Acyclic Constraints as Partition Subspaces and Commutative-Diagram Fourier Lift

This module formalizes the geometric representation of acyclic edge-sign constraints `L(z)` as
partition subspaces `V^{B, b}` and the Fourier lift along the commutative diagram from Section 3.3
of *Multi-Pass Streaming Lower Bounds for Approximating Max-Cut* (`arXiv:2503.23404`,
`global_rectangle.tex:479-567`):

* Every acyclic constraint `z` gives a connected-component partition `forestPartition z` into
  `k = |U| - |supp(z)|` blocks with `nonSingletonMass ≤ 2 |supp(z)|`
  (`card_connectedComponent_add_supp`, `nonSingletonMass_forestPartition_le`).
* A single path-parity shift `forestShift z : U → Bool` simultaneously realizes
  `L(z') = V^{forestPartition z', forestShift z}` for EVERY `z'` subsumed by `z`
  (`affineSubspace_eq_partitionSubspace_forest`), giving `|L(z')| = 2^{|U| - |supp(z')|}`
  (`card_affineSubspace_of_isAcyclic`).
* When `z'` is a restriction (matching support of size `t`), pulling back a function `f` on
  `𝔽₂^{U \ N(supp z')}` along the projection `π ∘ id : L(z') → 𝔽₂^{U \ N(supp z')}` preserves
  Fourier magnitudes on free-coordinate subsets, vanishes elsewhere, preserves every level weight
  `W^d`, and converts `(w, 0, 2)`-decay on `n - 2t` coordinates into `(w, 0, 1)`-decay on `n - t`
  coordinates (`partFourierCoeff_lift_matching`, `isDecaying_lift_matching`).
-/

public section

namespace Papers.arxiv_2503_23404

open Finset SimpleGraph
open scoped BigOperators

section GraphAcyclic

variable {U : Type*}

private theorem toSimpleGraph_mono {S₁ S₂ : Finset (Edge U)} (h : S₁ ⊆ S₂) :
    toSimpleGraph S₁ ≤ toSimpleGraph S₂ :=
  fun _ _ ⟨hd, hm⟩ => ⟨hd, h hm⟩

/-- The edge set of `toSimpleGraph S` has cardinality equal to `S.card`. -/
theorem toSimpleGraph_edgeSet_ncard (S : Finset (Edge U)) :
    (toSimpleGraph S).edgeSet.ncard = S.card := by
  let emb : Edge U ↪ Sym2 U := ⟨Subtype.val, Subtype.val_injective⟩
  have heq : (toSimpleGraph S).edgeSet = ((S.map emb : Finset (Sym2 U)) : Set (Sym2 U)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, toSimpleGraph_adj]
      constructor
      · rintro ⟨hd, hm⟩
        exact ⟨⟨s(u, v), hd⟩, hm, rfl⟩
      · rintro ⟨⟨e', hd⟩, hm, rfl⟩
        exact ⟨hd, hm⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_map]

/-- Every matching support is acyclic (a union of isolated vertices and disjoint edges). -/
theorem isAcyclic_of_isMatching {S : Finset (Edge U)} (hM : IsMatching S) :
    (toSimpleGraph S).IsAcyclic := by
  intro v c hc
  have hnotnil : ¬c.Nil := hc.not_nil
  have hadj1 : (toSimpleGraph S).Adj v c.snd := c.adj_snd hnotnil
  have hadj2 : (toSimpleGraph S).Adj c.penultimate v := c.adj_penultimate hnotnil
  have hne : c.snd ≠ c.penultimate := hc.snd_ne_penultimate
  rcases hadj1 with ⟨h1, hm1⟩
  rcases hadj2 with ⟨h2, hm2⟩
  have he_ne : (⟨s(v, c.snd), h1⟩ : Edge U) ≠ ⟨s(c.penultimate, v), h2⟩ := by
    intro heq
    have hs := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨hv, _⟩ | ⟨_, hsp⟩
    · exact h2 (hv ▸ Sym2.mk_isDiag_iff.mpr rfl)
    · exact hne hsp
  exact hM _ hm1 _ hm2 he_ne v (by simp) (by simp)

end GraphAcyclic

section ForestSubspaces

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- For an acyclic constraint `z`, the number of connected components plus `|supp(z)|` equals
`|U|` (`global_rectangle.tex:110,481`). -/
theorem card_connectedComponent_add_supp {z : SignedGraph U}
    (hAcyc : (toSimpleGraph (supp z)).IsAcyclic) :
    Nat.card (toSimpleGraph (supp z)).ConnectedComponent + (supp z).card = Fintype.card U := by
  classical
  set G := toSimpleGraph (supp z)
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have htree (c : G.ConnectedComponent) :
      c.toSimpleGraph.edgeSet.ncard + 1 = c.supp.ncard := by
    have h := (hAcyc.isTree_connectedComponent c).ncard_edgeSet_add_one
    rwa [ConnectedComponent.ncard_supp]
  have hsum :
      ∑ c : G.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 1) =
        ∑ c : G.ConnectedComponent, c.supp.ncard :=
    sum_congr rfl fun c _ => htree c
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one,
    G.sum_connectedComponent_ncard_edgeSet, G.sum_connectedComponent_ncard_supp,
    toSimpleGraph_edgeSet_ncard, Nat.card_eq_fintype_card] at hsum
  rw [Nat.card_eq_fintype_card]
  omega

/-- Number of connected components of the support graph `toSimpleGraph (supp z)`. -/
noncomputable def forestNumBlocks (z : SignedGraph U) : ℕ :=
  Nat.card (toSimpleGraph (supp z)).ConnectedComponent

private noncomputable def forestEquiv (z : SignedGraph U) :
    (toSimpleGraph (supp z)).ConnectedComponent ≃ Fin (forestNumBlocks z) :=
  let _ : Fintype (toSimpleGraph (supp z)).ConnectedComponent := Fintype.ofFinite _
  (Fintype.equivFin (toSimpleGraph (supp z)).ConnectedComponent).trans
    (finCongr (Nat.card_eq_fintype_card.symm))

/-- The connected-component partition of `U` induced by `toSimpleGraph (supp z)`
(`global_rectangle.tex:480-486`). -/
noncomputable def forestPartition (z : SignedGraph U) :
    VertexPartition U (forestNumBlocks z) where
  blockOf u := forestEquiv z ((toSimpleGraph (supp z)).connectedComponentMk u)
  surjective ℓ := by
    obtain ⟨u, hu⟩ := ((forestEquiv z).symm ℓ).nonempty_supp
    rw [ConnectedComponent.mem_supp_iff] at hu
    exact ⟨u, by dsimp only; rw [hu, (forestEquiv z).apply_symm_apply]⟩

theorem forestNumBlocks_add_supp {z : SignedGraph U}
    (hAcyc : (toSimpleGraph (supp z)).IsAcyclic) :
    forestNumBlocks z + (supp z).card = Fintype.card U :=
  card_connectedComponent_add_supp hAcyc

theorem forestPartition_blockOf_eq_iff (z : SignedGraph U) (u v : U) :
    (forestPartition z).blockOf u = (forestPartition z).blockOf v ↔
      (toSimpleGraph (supp z)).Reachable u v := by
  simp only [forestPartition, Equiv.apply_eq_iff_eq, ConnectedComponent.eq]

/-- If `z` subsumes `z'`, then `forestPartition z'` refines `forestPartition z`
(`global_rectangle.tex:485`). -/
theorem forestPartition_refines_of_subsumes {z z' : SignedGraph U} (hSub : Subsumes z z') :
    (forestPartition z').Refines (forestPartition z) := by
  rw [VertexPartition.refines_iff]
  intro u v huv
  rw [forestPartition_blockOf_eq_iff] at huv ⊢
  exact huv.mono (toSimpleGraph_mono hSub.supp_subset)

/-- For an acyclic constraint `z`, the total number of vertices in non-singleton connected
components is at most `2 |supp(z)|`. -/
theorem nonSingletonMass_forestPartition_le {z : SignedGraph U}
    (hAcyc : (toSimpleGraph (supp z)).IsAcyclic) :
    nonSingletonMass (forestPartition z) ≤ 2 * (supp z).card := by
  classical
  set G := toSimpleGraph (supp z)
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let e : G.ConnectedComponent ≃ Fin (forestNumBlocks z) := forestEquiv z
  have hblk_card (ℓ : Fin (forestNumBlocks z)) :
      ((forestPartition z).block ℓ).card = (e.symm ℓ).supp.ncard := by
    have hset : (((forestPartition z).block ℓ : Finset U) : Set U) = (e.symm ℓ).supp := by
      ext u
      simp only [Finset.mem_coe, VertexPartition.mem_block, ConnectedComponent.mem_supp_iff]
      exact e.eq_symm_apply.symm
    rw [← hset, Set.ncard_coe_finset]
  have hle_term (ℓ : Fin (forestNumBlocks z)) (hℓ : ℓ ∈ nonSingletonSet (forestPartition z)) :
      ((forestPartition z).block ℓ).card ≤ 2 * (e.symm ℓ).toSimpleGraph.edgeSet.ncard := by
    have h2 : 2 ≤ ((forestPartition z).block ℓ).card := mem_nonSingletonSet.mp hℓ
    have htree := (hAcyc.isTree_connectedComponent (e.symm ℓ)).ncard_edgeSet_add_one
    rw [← ConnectedComponent.ncard_supp, ← hblk_card ℓ] at htree
    omega
  calc nonSingletonMass (forestPartition z)
      = ∑ ℓ ∈ nonSingletonSet (forestPartition z), ((forestPartition z).block ℓ).card :=
        nonSingletonMass_eq _
    _ ≤ ∑ ℓ ∈ nonSingletonSet (forestPartition z),
          2 * (e.symm ℓ).toSimpleGraph.edgeSet.ncard := sum_le_sum hle_term
    _ ≤ ∑ ℓ : Fin (forestNumBlocks z), 2 * (e.symm ℓ).toSimpleGraph.edgeSet.ncard :=
        Finset.sum_le_sum_of_subset (subset_univ _)
    _ = 2 * ∑ ℓ : Fin (forestNumBlocks z), (e.symm ℓ).toSimpleGraph.edgeSet.ncard :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard := by
        congr 1
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    _ = 2 * (supp z).card := by
        rw [G.sum_connectedComponent_ncard_edgeSet, toSimpleGraph_edgeSet_ncard]

/-- Parity of the number of `-1`-labeled edges along a walk in `toSimpleGraph (supp z)`. -/
def walkParity (z : SignedGraph U) :
    {u v : U} → (toSimpleGraph (supp z)).Walk u v → Bool
  | _, _, .nil => false
  | u, _, .cons h p => xor (z ⟨s(u, _), Sym2.mk_isDiag_iff.not.mpr h.ne⟩ == .neg) (walkParity z p)

theorem walkParity_append (z : SignedGraph U) {u v w : U}
    (p : (toSimpleGraph (supp z)).Walk u v) (q : (toSimpleGraph (supp z)).Walk v w) :
    walkParity z (p.append q) = xor (walkParity z p) (walkParity z q) := by
  induction p with
  | nil => simp [walkParity]
  | cons h p ih =>
    simp only [Walk.cons_append, walkParity, ih, Bool.xor_assoc]

/-- Canonical path-parity shift `b : U → Bool` for an acyclic constraint `z`, obtained by summing
edge parities along the unique path from each vertex to its component representative
(`global_rectangle.tex:481-483`). -/
noncomputable def forestShift (z : SignedGraph U) (u : U) : Bool :=
  let G := toSimpleGraph (supp z)
  let c := G.connectedComponentMk u
  let hr : G.Reachable u c.out := ConnectedComponent.exact c.out_eq.symm
  walkParity z (hr.exists_isPath.choose)

private theorem forestShift_eq_walkParity {z : SignedGraph U}
    (hAcyc : (toSimpleGraph (supp z)).IsAcyclic) {u : U}
    {c : (toSimpleGraph (supp z)).ConnectedComponent}
    (hc : (toSimpleGraph (supp z)).connectedComponentMk u = c)
    (p : (toSimpleGraph (supp z)).Walk u c.out) (hp : p.IsPath) :
    forestShift z u = walkParity z p := by
  subst hc
  simp only [forestShift]
  congr 1
  let hr : (toSimpleGraph (supp z)).Reachable u
      ((toSimpleGraph (supp z)).connectedComponentMk u).out :=
    ConnectedComponent.exact ((toSimpleGraph (supp z)).connectedComponentMk u).out_eq.symm
  exact congrArg Subtype.val
    ((hAcyc.subsingleton_path u _).elim ⟨hr.exists_isPath.choose, hr.exists_isPath.choose_spec⟩
      ⟨p, hp⟩)

/-- For every edge `e = {u, v} ∈ supp(z)` of an acyclic constraint `z`,
`forestShift z u ⊕ forestShift z v = (z e == .neg)`. -/
theorem forestShift_edge_xor {z : SignedGraph U}
    (hAcyc : (toSimpleGraph (supp z)).IsAcyclic) {e : Edge U} (he : e ∈ supp z)
    {u v : U} (huv : e.1 = s(u, v)) :
    xor (forestShift z u) (forestShift z v) = (z e == .neg) := by
  classical
  set G := toSimpleGraph (supp z)
  have hnd : ¬(s(u, v)).IsDiag := huv ▸ e.2
  have he_eq : e = ⟨s(u, v), hnd⟩ := Subtype.ext huv
  have hadj : G.Adj u v := ⟨hnd, he_eq ▸ he⟩
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.connectedComponentMk_eq_of_adj hadj
  set c := G.connectedComponentMk u
  set r := c.out
  have hru : G.Reachable u r := ConnectedComponent.exact c.out_eq.symm
  have hrv : G.Reachable v r := ConnectedComponent.exact (hcomp ▸ c.out_eq.symm)
  set pu : G.Walk u r := hru.exists_isPath.choose
  have hpu : pu.IsPath := hru.exists_isPath.choose_spec
  set pv : G.Walk v r := hrv.exists_isPath.choose
  have hpv : pv.IsPath := hrv.exists_isPath.choose_spec
  have hbu : forestShift z u = walkParity z pu := forestShift_eq_walkParity hAcyc rfl pu hpu
  have hbv : forestShift z v = walkParity z pv :=
    forestShift_eq_walkParity hAcyc hcomp.symm pv hpv
  rw [hbu, hbv]
  by_cases hv : v ∈ pu.support
  · have htake_eq : pu.takeUntil v hv = Walk.cons hadj Walk.nil :=
      congrArg Subtype.val
        ((hAcyc.subsingleton_path u v).elim ⟨pu.takeUntil v hv, hpu.takeUntil hv⟩
          ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])⟩)
    have hdrop_eq : pu.dropUntil v hv = pv :=
      congrArg Subtype.val
        ((hAcyc.subsingleton_path v r).elim ⟨pu.dropUntil v hv, hpu.dropUntil hv⟩ ⟨pv, hpv⟩)
    have hpu_eq : pu = (Walk.cons hadj Walk.nil).append pv := by
      rw [← htake_eq, ← hdrop_eq, Walk.take_spec]
    rw [hpu_eq, walkParity_append]
    simp only [walkParity, Bool.xor_false, he_eq]
    cases z ⟨s(u, v), hnd⟩ <;> cases walkParity z pv <;> rfl
  · have hcons_path : (Walk.cons hadj.symm pu).IsPath :=
      (Walk.cons_isPath_iff hadj.symm pu).mpr ⟨hpu, hv⟩
    have hpv_eq : pv = Walk.cons hadj.symm pu :=
      congrArg Subtype.val
        ((hAcyc.subsingleton_path v r).elim ⟨pv, hpv⟩ ⟨Walk.cons hadj.symm pu, hcons_path⟩)
    rw [hpv_eq]
    have hswap : (⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hadj.symm.ne⟩ : Edge U) = e :=
      Subtype.ext (Sym2.eq_swap.trans huv.symm)
    simp only [walkParity, hswap]
    cases z e <;> cases walkParity z pu <;> rfl

/-- Simultaneous realization of `L(z')` as `V^{forestPartition z', forestShift z}` for EVERY
constraint `z'` subsumed by an acyclic constraint `z` (`global_rectangle.tex:483-486`). -/
theorem affineSubspace_eq_partitionSubspace_forest {z z' : SignedGraph U}
    (hAcyc : (toSimpleGraph (supp z)).IsAcyclic) (hSub : Subsumes z z') :
    affineSubspace z' = partitionSubspace (forestPartition z') (forestShift z) := by
  ext x
  rw [mem_affineSubspace, mem_partitionSubspace]
  constructor
  · intro hx u v huv
    rw [forestPartition_blockOf_eq_iff] at huv
    obtain ⟨p⟩ := huv
    induction p with
    | nil => rfl
    | @cons a b w hab _ ih =>
      rcases hab with ⟨hnd, hmem⟩
      have hez : (⟨s(a, b), hnd⟩ : Edge U) ∈ supp z := hSub.supp_subset hmem
      have hzeq : z ⟨s(a, b), hnd⟩ = z' ⟨s(a, b), hnd⟩ := hSub _ (mem_supp.mp hmem)
      have hbx := forestShift_edge_xor hAcyc hez (u := a) (v := b) rfl
      rw [hzeq] at hbx
      have hcons := hx ⟨s(a, b), hnd⟩ a b rfl
      have hne0 : z' ⟨s(a, b), hnd⟩ ≠ .zero := mem_supp.mp hmem
      have hab_eq : (x a ^^ forestShift z a) = (x b ^^ forestShift z b) := by
        cases hlbl : z' ⟨s(a, b), hnd⟩
        · have hne := hcons.2 hlbl
          rw [hlbl] at hbx
          cases hxa : x a <;> cases hxb : x b <;> cases hba : forestShift z a <;>
            cases hbb : forestShift z b <;> simp_all
        · exact absurd hlbl hne0
        · have heq := hcons.1 hlbl
          rw [hlbl] at hbx
          cases hxa : x a <;> cases hxb : x b <;> cases hba : forestShift z a <;>
            cases hbb : forestShift z b <;> simp_all
      exact hab_eq.trans ih
  · intro hx e u v huv
    by_cases he : z' e = .zero
    · simp [he]
    · have he_mem : e ∈ supp z' := mem_supp.mpr he
      have hnd : ¬(s(u, v)).IsDiag := huv ▸ e.2
      have he_eq : e = ⟨s(u, v), hnd⟩ := Subtype.ext huv
      have hadj : (toSimpleGraph (supp z')).Adj u v := ⟨hnd, he_eq ▸ he_mem⟩
      have hblk : (forestPartition z').blockOf u = (forestPartition z').blockOf v :=
        (forestPartition_blockOf_eq_iff z' u v).mpr hadj.reachable
      have hxuv := hx u v hblk
      have hbx := forestShift_edge_xor hAcyc (hSub.supp_subset he_mem) huv
      rw [hSub e he] at hbx
      cases hlbl : z' e
      · rw [hlbl] at hbx
        refine ⟨fun h => absurd h (by decide), fun _ hxy => ?_⟩
        cases hxu : x u <;> cases hxv : x v <;> cases hbu : forestShift z u <;>
          cases hbv : forestShift z v <;> simp_all
      · exact absurd hlbl he
      · rw [hlbl] at hbx
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        cases hxu : x u <;> cases hxv : x v <;> cases hbu : forestShift z u <;>
          cases hbv : forestShift z v <;> simp_all

/-- Exact size of any partition subspace: `|V^{B, b}| = 2^k`. -/
theorem card_partitionSubspace {k : ℕ} (B : VertexPartition U k) (b : U → Bool) :
    (partitionSubspace B b).card = 2 ^ k := by
  have hbij : (partitionSubspace B b).card = Fintype.card (Fin k → Bool) := by
    refine Finset.card_bij (fun x _ => toCube B b x) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [← fromCube_toCube B b hx₁, ← fromCube_toCube B b hx₂, heq]
    · intro w _
      exact ⟨fromCube B b w, fromCube_mem_partitionSubspace B b w, toCube_fromCube B b w⟩
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact size of `L(z)` for any acyclic constraint `z`: `|L(z)| = 2^{|U| - |supp(z)|}`
(`global_rectangle.tex:110`). -/
theorem card_affineSubspace_of_isAcyclic {z : SignedGraph U}
    (hAcyc : (toSimpleGraph (supp z)).IsAcyclic) :
    (affineSubspace z).card = 2 ^ (Fintype.card U - (supp z).card) := by
  rw [affineSubspace_eq_partitionSubspace_forest hAcyc (Subsumes.refl z), card_partitionSubspace]
  congr 1
  have := forestNumBlocks_add_supp hAcyc
  omega

/-! ### Commutative-Diagram Fourier Lift for Restrictions (`global_rectangle.tex:530-566`) -/

/-- Embedding of free vertices `U' = U \ N(supp z')` into block indices of `forestPartition z'`. -/
noncomputable def freeToBlock (z' : SignedGraph U) :
    {u : U // u ∉ incidentVertices (supp z')} → Fin (forestNumBlocks z') :=
  fun u => (forestPartition z').blockOf u.1

/-- `freeToBlock z'` is injective because vertices outside `N(supp z')` are isolated in
`toSimpleGraph (supp z')`. -/
theorem freeToBlock_injective (z' : SignedGraph U) : Function.Injective (freeToBlock z') := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  have hreach : (toSimpleGraph (supp z')).Reachable u v :=
    (forestPartition_blockOf_eq_iff z' u v).mp huv
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => rfl
  | @cons _ b _ hab _ =>
    rcases hab with ⟨hnd, hmem⟩
    exact absurd (mem_incidentVertices.mpr ⟨⟨s(u, b), hnd⟩, hmem, by simp⟩) hu

/-- The image of free vertices inside `Fin (forestNumBlocks z')`. -/
noncomputable def freeBlockSet (z' : SignedGraph U) : Finset (Fin (forestNumBlocks z')) :=
  univ.image (freeToBlock z')

theorem mem_freeBlockSet {z' : SignedGraph U} {j : Fin (forestNumBlocks z')} :
    j ∈ freeBlockSet z' ↔ ∃ u : {u : U // u ∉ incidentVertices (supp z')},
      freeToBlock z' u = j := by
  simp [freeBlockSet]

/-- Pullback of `T ⊆ Fin (forestNumBlocks z')` to free vertices `U \ N(supp z')`. -/
noncomputable def pullbackFree (z' : SignedGraph U) (T : Finset (Fin (forestNumBlocks z'))) :
    Finset {u : U // u ∉ incidentVertices (supp z')} :=
  univ.filter fun u => freeToBlock z' u ∈ T

theorem image_pullbackFree {z' : SignedGraph U} {T : Finset (Fin (forestNumBlocks z'))}
    (hT : T ⊆ freeBlockSet z') :
    (pullbackFree z' T).image (freeToBlock z') = T := by
  ext j
  simp only [mem_image, pullbackFree, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro hj
    obtain ⟨u, rfl⟩ := mem_freeBlockSet.mp (hT hj)
    exact ⟨u, hj, rfl⟩

theorem card_pullbackFree {z' : SignedGraph U} {T : Finset (Fin (forestNumBlocks z'))}
    (hT : T ⊆ freeBlockSet z') : (pullbackFree z' T).card = T.card := by
  rw [← Finset.card_image_of_injective (pullbackFree z' T) (freeToBlock_injective z'),
    image_pullbackFree hT]

/-- Exact Fourier-coefficient lift (`global_rectangle.tex:542-556`):
if `g : (U → Bool) → ℝ` agrees on `V^{forestPartition z', b}` with `f ∘ restrict_{U'}`, then for
every `T ⊆ Fin (forestNumBlocks z')`:
* if `T ⊆ freeBlockSet z'`,
  `ĝ(T) = (∏ u ∈ pullbackFree z' T, signVal (b u.1)) * f̂(pullbackFree z' T)`;
* otherwise `ĝ(T) = 0`. -/
theorem partFourierCoeff_lift_matching (z' : SignedGraph U) (b : U → Bool)
    (g : (U → Bool) → ℝ) (f : ({u : U // u ∉ incidentVertices (supp z')} → Bool) → ℝ)
    (hgf : ∀ x ∈ partitionSubspace (forestPartition z') b, g x = f (fun u => x u.1))
    (T : Finset (Fin (forestNumBlocks z'))) :
    partFourierCoeff (forestPartition z') b g T =
      if T ⊆ freeBlockSet z' then
        (∏ u ∈ pullbackFree z' T, Cslib.BitString.signVal (b u.1)) *
          Cslib.BitString.fourierCoeff f (pullbackFree z' T)
      else 0 := by
  classical
  let B' := forestPartition z'
  let k' := forestNumBlocks z'
  let U' := {u : U // u ∉ incidentVertices (supp z')}
  have hcomp (w : Fin k' → Bool) :
      g (fromCube B' b w) = f (fun u : U' => xor (w (freeToBlock z' u)) (b u.1)) := by
    rw [hgf (fromCube B' b w) (fromCube_mem_partitionSubspace B' b w)]
    congr 1
    funext u
    exact fromCube_apply B' b w u.1
  rw [partFourierCoeff_eq, Cslib.BitString.fourierCoeff]
  have hcomp_fun :
      (fun w : Fin (forestNumBlocks z') → Bool => g (fromCube (forestPartition z') b w)) =
      fun w => f (fun u : U' => xor (w (freeToBlock z' u)) (b u.1)) := funext hcomp
  simp_rw [congrFun hcomp_fun]
  by_cases hT : T ⊆ freeBlockSet z'
  · simp only [hT, ↓reduceIte]
    -- Split `Fin k' → Bool` into `(freeBlockSet z' → Bool) × ((freeBlockSet z')ᶜ → Bool)`
    set F := freeBlockSet z'
    let eSplit : (Fin k' → Bool) ≃ (F → Bool) × ({j : Fin k' // j ∉ F} → Bool) :=
      Equiv.piEquivPiSubtypeProd (fun j => j ∈ F) (fun _ => Bool)
    -- Bijection `(F → Bool) ≃ (U' → Bool)` via `w₁ ↦ (fun u => xor (w₁ ⟨freeToBlock z' u, _⟩) (b
    -- u.1))`
    let eU : U' ≃ F :=
      Equiv.ofBijective
        (fun u => ⟨freeToBlock z' u, mem_freeBlockSet.mpr ⟨u, rfl⟩⟩)
        ⟨fun u₁ u₂ h => freeToBlock_injective z' (congrArg Subtype.val h),
         fun ⟨j, hj⟩ => by
           obtain ⟨u, rfl⟩ := mem_freeBlockSet.mp hj
           exact ⟨u, rfl⟩⟩
    let eF : (F → Bool) ≃ (U' → Bool) :=
      { toFun := fun w₁ u => xor (w₁ (eU u)) (b u.1)
        invFun := fun ξ j => xor (ξ (eU.symm j)) (b (eU.symm j).1)
        left_inv := fun w₁ => by
          funext j
          simp only [Equiv.apply_symm_apply]
          cases w₁ j <;> cases b (eU.symm j).1 <;> rfl
        right_inv := fun ξ => by
          funext u
          simp only [Equiv.symm_apply_apply]
          cases ξ u <;> cases b u.1 <;> rfl }
    have hchi_eq (w : Fin k' → Bool) :
        Cslib.BitString.chi ℝ T w =
          (∏ u ∈ pullbackFree z' T, Cslib.BitString.signVal (b u.1)) *
            Cslib.BitString.chi ℝ (pullbackFree z' T) (eF (eSplit w).1) := by
      rw [Cslib.BitString.chi_eq_prod_signVal, Cslib.BitString.chi_eq_prod_signVal,
        ← prod_mul_distrib]
      conv_lhs => rw [← image_pullbackFree hT]
      rw [Finset.prod_image (fun a _ b _ h => freeToBlock_injective z' h)]
      refine prod_congr rfl fun u _ => ?_
      change Cslib.BitString.signVal (w (freeToBlock z' u)) =
        Cslib.BitString.signVal (b u.1) *
          Cslib.BitString.signVal (xor (w (freeToBlock z' u)) (b u.1))
      cases w (freeToBlock z' u) <;> cases b u.1 <;> norm_num [Cslib.BitString.signVal]
    have hpi_eq (w : Fin k' → Bool) :
        (fun u : U' => xor (w (freeToBlock z' u)) (b u.1)) = eF (eSplit w).1 := rfl
    simp_rw [hchi_eq, hpi_eq]
    have hrew := Fintype.expect_equiv eSplit
      (fun w => f (eF (eSplit w).1) *
        ((∏ u ∈ pullbackFree z' T, Cslib.BitString.signVal (b u.1)) *
          Cslib.BitString.chi ℝ (pullbackFree z' T) (eF (eSplit w).1)))
      (fun p => f (eF p.1) *
        ((∏ u ∈ pullbackFree z' T, Cslib.BitString.signVal (b u.1)) *
          Cslib.BitString.chi ℝ (pullbackFree z' T) (eF p.1)))
      fun _ => rfl
    rw [hrew, Fintype.expect_prod_type]
    simp_rw [Fintype.expect_const]
    rw [Fintype.expect_equiv eF _
      (fun ξ => f ξ * ((∏ u ∈ pullbackFree z' T, Cslib.BitString.signVal (b u.1)) *
        Cslib.BitString.chi ℝ (pullbackFree z' T) ξ)) fun _ => rfl]
    rw [Cslib.BitString.fourierCoeff, Finset.mul_expect]
    refine expect_congr rfl fun ξ _ => by ring
  · simp only [hT, ↓reduceIte]
    rw [Finset.not_subset] at hT
    obtain ⟨j₀, hj₀T, hj₀F⟩ := hT
    let flip : (Fin k' → Bool) ≃ (Fin k' → Bool) :=
      Equiv.ofBijective (fun w j => if j = j₀ then !w j else w j)
        (Function.Involutive.bijective fun w => by funext j; by_cases h : j = j₀ <;> simp [h])
    have hpres (w : Fin k' → Bool) :
        (fun u : U' => xor (flip w (freeToBlock z' u)) (b u.1)) =
          fun u : U' => xor (w (freeToBlock z' u)) (b u.1) := by
      funext u
      have hne : freeToBlock z' u ≠ j₀ := fun h => hj₀F (mem_freeBlockSet.mpr ⟨u, h⟩)
      change xor (if freeToBlock z' u = j₀ then !w (freeToBlock z' u) else w (freeToBlock z' u))
        (b u.1) = _
      simp [hne]
    have hneg (w : Fin k' → Bool) :
        Cslib.BitString.chi ℝ T (flip w) = -Cslib.BitString.chi ℝ T w := by
      simp only [Cslib.BitString.chi_eq_prod_signVal]
      rw [← mul_prod_erase T _ hj₀T,
        ← mul_prod_erase T (fun j => Cslib.BitString.signVal (w j)) hj₀T]
      have h0 : Cslib.BitString.signVal (flip w j₀) = -Cslib.BitString.signVal (w j₀) := by
        change Cslib.BitString.signVal (if j₀ = j₀ then !w j₀ else w j₀) = _
        simp only [↓reduceIte]
        cases w j₀ <;> norm_num [Cslib.BitString.signVal]
      have hrest : ∏ j ∈ T.erase j₀, Cslib.BitString.signVal (flip w j) =
          ∏ j ∈ T.erase j₀, Cslib.BitString.signVal (w j) := by
        refine prod_congr rfl fun j hj => ?_
        change Cslib.BitString.signVal (if j = j₀ then !w j else w j) = _
        simp [ne_of_mem_erase hj]
      rw [h0, hrest]; ring
    have hsum : (𝔼 w : Fin k' → Bool,
          f (fun u : U' => xor (w (freeToBlock z' u)) (b u.1)) * Cslib.BitString.chi ℝ T w) =
        𝔼 w : Fin k' → Bool,
          -(f (fun u : U' => xor (w (freeToBlock z' u)) (b u.1)) * Cslib.BitString.chi ℝ T w) := by
      calc _ = 𝔼 w : Fin k' → Bool,
            f (fun u : U' => xor (flip w (freeToBlock z' u)) (b u.1)) *
              Cslib.BitString.chi ℝ T (flip w) :=
            (Fintype.expect_equiv flip _ _ fun _ => rfl).symm
        _ = _ := expect_congr rfl fun w _ => by rw [hpres w, hneg w]; ring
    rw [expect_neg_distrib] at hsum
    linarith

/-- Level weights are preserved identically under the matching-restriction lift
(`global_rectangle.tex:557`). -/
theorem levelWeight_lift_matching (z' : SignedGraph U) (b : U → Bool)
    (g : (U → Bool) → ℝ) (f : ({u : U // u ∉ incidentVertices (supp z')} → Bool) → ℝ)
    (hgf : ∀ x ∈ partitionSubspace (forestPartition z') b, g x = f (fun u => x u.1)) (d : ℕ) :
    Cslib.BitString.levelWeight d (fun w => g (fromCube (forestPartition z') b w)) =
      Cslib.BitString.levelWeight d f := by
  classical
  let B' := forestPartition z'
  let U' := {u : U // u ∉ incidentVertices (supp z')}
  have hsign_sq (S : Finset U') :
      (∏ u ∈ S, Cslib.BitString.signVal (b u.1)) ^ 2 = 1 := by
    rw [← prod_pow]
    refine prod_eq_one fun u _ => ?_
    cases b u.1 <;> norm_num [Cslib.BitString.signVal]
  rw [Cslib.BitString.levelWeight, Cslib.BitString.levelWeight]
  rw [← Finset.sum_filter_of_ne (p := fun T => T ⊆ freeBlockSet z') fun T _ hne => by
    by_contra hnot
    apply hne
    have hc := partFourierCoeff_lift_matching z' b g f hgf T
    rw [partFourierCoeff_eq] at hc
    rw [hc, ite_eq_right_iff.mpr fun h => absurd h hnot, zero_pow two_ne_zero]]
  refine Finset.sum_bij (fun T _ => pullbackFree z' T) ?_ ?_ ?_ ?_
  · intro T hT
    rcases mem_filter.mp hT with ⟨h1, h2⟩
    exact mem_filter.mpr ⟨mem_univ _, (card_pullbackFree h2).trans (mem_filter.mp h1).2⟩
  · intro T₁ h1 T₂ h2 heq
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    rw [← image_pullbackFree h1', ← image_pullbackFree h2', heq]
  · intro S hS
    refine ⟨S.image (freeToBlock z'), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ (freeToBlock_injective z')]
      exact (mem_filter.mp hS).2
    · intro j hj
      rcases mem_image.mp hj with ⟨u, _, rfl⟩
      exact mem_freeBlockSet.mpr ⟨u, rfl⟩
    · ext u
      simp only [pullbackFree, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun ⟨v, hv, heq⟩ => freeToBlock_injective z' heq ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
  · intro T hT
    have hsub := (mem_filter.mp hT).2
    have hc := partFourierCoeff_lift_matching z' b g f hgf T
    rw [partFourierCoeff_eq] at hc
    simp only [hc, hsub, ↓reduceIte, mul_pow]
    rw [hsign_sq, one_mul]

/-- Fourier decay transfer across the commutative diagram (`global_rectangle.tex:558-566`):
if `z'` is a matching restriction with `3 |supp(z')| ≤ |U|` and `f` on `U \ N(supp z')` is
`(w, 0, 2)`-decaying (`w ≥ 0`), then `g ∘ fromCube (forestPartition z') b` is `(w, 0, 1)`-decaying
on `Fin (forestNumBlocks z')`. -/
theorem isDecaying_lift_matching {z' : SignedGraph U} (hzm : IsMatching (supp z'))
    (h3t : 3 * (supp z').card ≤ Fintype.card U) (b : U → Bool)
    (g : (U → Bool) → ℝ) (f : ({u : U // u ∉ incidentVertices (supp z')} → Bool) → ℝ)
    (hgf : ∀ x ∈ partitionSubspace (forestPartition z') b, g x = f (fun u => x u.1))
    {w : ℝ} (hw0 : 0 ≤ w) (hf : IsDecaying w 0 2 f) :
    IsDecaying w 0 1 (fun x => g (fromCube (forestPartition z') b x)) := by
  classical
  let B' := forestPartition z'
  let k' := forestNumBlocks z'
  let U' := {u : U // u ∉ incidentVertices (supp z')}
  have hAcyc : (toSimpleGraph (supp z')).IsAcyclic := isAcyclic_of_isMatching hzm
  have hk'_eq : k' + (supp z').card = Fintype.card U := forestNumBlocks_add_supp hAcyc
  have hU'_card : Fintype.card U' = Fintype.card U - 2 * (supp z').card :=
    card_compl_incidentVertices hzm
  rcases isDecaying_iff.mp hf with ⟨hf0, hfodd, hfeven⟩
  rw [isDecaying_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `ĝ(∅)² ≤ 0`
    have hc := partFourierCoeff_lift_matching z' b g f hgf ∅
    rw [partFourierCoeff_eq] at hc
    have hpb : pullbackFree z' ∅ = ∅ := by ext; simp [pullbackFree]
    simp only [empty_subset, ↓reduceIte, hpb, prod_empty, one_mul] at hc
    rwa [hc]
  · -- (2) odd levels vanish
    intro d hd
    have hW0 : Cslib.BitString.levelWeight (2 * d - 1) (fun x => g (fromCube B' b x)) = 0 := by
      rw [levelWeight_lift_matching z' b g f hgf (2 * d - 1),
        ← Cslib.BitString.expect_levelPart_sq, hfodd d hd]
      simp
    have hsq0 : 𝔼 x : Fin k' → Bool,
        Cslib.BitString.levelPart (2 * d - 1) (fun y => g (fromCube B' b y)) x ^ 2 = 0 := by
      rwa [Cslib.BitString.expect_levelPart_sq]
    funext x
    have hsum0 : ∑ y : Fin k' → Bool,
        Cslib.BitString.levelPart (2 * d - 1) (fun z => g (fromCube B' b z)) y ^ 2 = 0 := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hsq0
      exact hsq0.resolve_right (by positivity)
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).mp hsum0 x (mem_univ x)
    exact sq_eq_zero_iff.mp hmem
  · -- (3) even levels `W^{2d}[g'] ≤ F(k', d, w)`
    intro d hd1 _
    rw [Fintype.card_fin, inv_one, one_pow, one_mul,
      levelWeight_lift_matching z' b g f hgf (2 * d)]
    by_cases h2d : 2 * d ≤ Fintype.card U'
    · have hW := hfeven d hd1 h2d
      refine hW.trans ?_
      have hle2 : k' ≤ 2 * Fintype.card U' := by omega
      have hU'_pos : (0 : ℝ) < (Fintype.card U' : ℝ) := by
        exact_mod_cast (show 0 < Fintype.card U' by omega)
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (show 0 < k' by omega)
      have h2leR : (k' : ℝ) ≤ 2 * (Fintype.card U' : ℝ) := by exact_mod_cast hle2
      by_cases hdw : (d : ℝ) ≤ w
      · rw [decayBoundF_of_le hdw, decayBoundF_of_le hdw, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        rw [show (2 : ℝ)⁻¹ * (w / (Fintype.card U' : ℝ)) = w / (2 * (Fintype.card U' : ℝ)) by ring]
        exact div_le_div_of_nonneg_left hw0 hk'_pos h2leR
      · push Not at hdw
        rw [decayBoundF_of_gt hdw (by omega), decayBoundF_of_gt hdw (by omega), ← mul_assoc,
          ← mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
        rw [show (2 : ℝ)⁻¹ * ((d : ℝ) / (4 * (Fintype.card U' : ℝ))) =
          (d : ℝ) / (4 * (2 * (Fintype.card U' : ℝ))) by ring]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) (by linarith)
    · rw [Cslib.BitString.levelWeight_eq_zero_of_card_lt (not_le.mp h2d)]
      exact decayBoundF_nonneg hw0

end ForestSubspaces

end Papers.arxiv_2503_23404
