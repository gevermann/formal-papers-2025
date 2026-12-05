module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Papers.arxiv_2506_10758.Defs
public import TauCeti.Analysis.Convex.StdSimplex

import PaperLib.Algebra.Tropical.JointNewtonPolytope
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Vertices and Facets of `STSP(n)` and `EL(n)` for Primes and Prime Squares

This module formalizes the polyhedral and combinatorial structure of `STSP(n)` and `EL(n)` for
primes and prime squares in Section 3.1 of Samuel C. Gutekunst, *"Circulant TSP: Vertices of the
Edge-Length Polytope and Superpolynomial Lower Bounds"* (`arXiv:2506.10758v1`), proved under
standard Lean axioms.

## Main declarations

* `extremePoints_stspPolytope`, `ncard_stspCycleGenerators`,
  `ncard_extremePoints_stspPolytope`: extreme points of `STSP(n)` and their exact count
  `(n - 1)! / 2` for `3 ≤ n`.
* `edgeLengthPolytope_eq_smul_stdSimplex_of_prime`, `extremePoints_edgeLengthPolytope_of_prime`,
  `ncard_extremePoints_edgeLengthPolytope_of_prime`, `ncard_facets_edgeLengthPolytope_of_prime`:
  scaled-simplex structure, vertex set, vertex count `p / 2`, and facet count `p / 2` of `EL(p)`
  for odd primes `p` (with `5 ≤ p` for facets, alongside boundary evaluations at `p = 2` and
  `p = 3`).
* `primeSqType1Generators`, `primeSqType2Generators`,
  `extremePoints_edgeLengthPolytope_of_prime_sq`,
  `ncard_extremePoints_edgeLengthPolytope_of_prime_sq`: explicit vertex classification and exact
  vertex count `(p ^ 3 - p) / 4` of `EL(p ^ 2)` for primes `p ≥ 3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10758v1`):

* Section 3.1 (`\label{sec:el}`, line 474): `extremePoints_stspPolytope`,
  `ncard_stspCycleGenerators`, `ncard_extremePoints_stspPolytope`.
* Section 3.1 (`\label{sec:el}`, lines 536–538, Proposition 3.1):
  `edgeLengthPolytope_eq_smul_stdSimplex_of_prime`, `extremePoints_edgeLengthPolytope_of_prime`,
  `ncard_extremePoints_edgeLengthPolytope_of_prime`, `ncard_facets_edgeLengthPolytope_of_prime`.
* Section 3.1 (`\label{sec:el}`, lines 544–567, Proposition 3.2): `primeSqType1Generators`,
  `primeSqType2Generators`, `extremePoints_edgeLengthPolytope_of_prime_sq`,
  `ncard_extremePoints_edgeLengthPolytope_of_prime_sq`.
-/

public section

open Finset SimpleGraph Convexity
open scoped Pointwise

namespace Papers.arxiv_2506_10758

/-! ### 1. Permutation Cycles and Vertices of `STSP(n)` -/

section STSPVertices

private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 :=
  Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)

private lemma getVert_succ_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {i : ℕ} (hi : i < w.length) :
    s(w.getVert i, w.getVert (i + 1)) ∈ w.edges := by
  induction w generalizing i with
  | nil => cases hi
  | cons _ _ ih =>
    cases i
    · simp
    · exact List.mem_cons_of_mem _ (ih (Nat.succ_lt_succ_iff.mp hi))

private lemma fin_add_two_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 + 1 ≠ i := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    have := congrArg (· - i) h
    simpa [add_assoc, add_sub_cancel_left] using this
  have hv := congrArg Fin.val h2
  have h1 : (1 : Fin n).val = 1 := fin_val_one (by omega)
  have h0 : (0 : Fin n).val = 0 := rfl
  rw [Fin.val_add, h1, h0, Nat.mod_eq_of_lt (show 2 < n by omega)] at hv
  omega

private lemma edges_cycleGraph_cycle_perm (m : ℕ) :
    (cycleGraph.cycle m).edges.Perm (List.ofFn fun j : Fin (m + 3) ↦ s(j, j + 1)) := by
  have hnd1 : (cycleGraph.cycle m).edges.Nodup := cycleGraph.isCycle_cycle.edges_nodup
  have hnd2 : (List.ofFn fun j : Fin (m + 3) ↦ s(j, j + 1)).Nodup := by
    rw [List.nodup_ofFn]; intro i j hij; rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨rfl, h2⟩
    · exact h1
    · exact False.elim (fin_add_two_ne (by omega) j h2)
  refine List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2 (Finset.eq_of_subset_of_card_le ?_ ?_)
  · intro e he; rw [List.mem_toFinset] at he ⊢
    have hedge := Walk.edges_subset_edgeSet (cycleGraph.cycle m) he
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_edgeSet, cycleGraph_adj'] at hedge; rw [List.mem_ofFn]
      have hon : (1 : Fin (m + 3)).val = 1 := fin_val_one (by omega)
      rcases hedge with huv | hvu
      · exact ⟨v, by rw [sub_eq_iff_eq_add'.mp (Fin.ext (huv.trans hon.symm)), Sym2.eq_swap]⟩
      · exact ⟨u, by rw [sub_eq_iff_eq_add'.mp (Fin.ext (hvu.trans hon.symm))]⟩
  · rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
      Walk.length_edges, cycleGraph.length_cycle, List.length_ofFn]

private def permCycleWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).Walk (σ 0) (σ 0) :=
  let e : Fin (n - 3 + 3) ≃ Fin n := (finCongr (by omega)).trans σ
  let f : cycleGraph (n - 3 + 3) →g (⊤ : SimpleGraph (Fin n)) := ⟨e, fun h ↦ e.injective.ne h.ne⟩
  have h0 : f 0 = σ 0 := congrArg σ (Fin.ext (by simp))
  ((cycleGraph.cycle (n - 3)).map f).copy h0 h0

private lemma isHamiltonianCycle_permCycleWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) : (permCycleWalk hn σ).IsHamiltonianCycle := by
  dsimp only [permCycleWalk]
  exact Walk.IsHamiltonianCycle.copy _ <|
    (Walk.IsHamiltonianCycle.cycleGraph_cycle (n - 3)).map
      ((finCongr (show n - 3 + 3 = n by omega)).trans σ).bijective

private lemma sym2_map_pair_apply {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma edges_permCycleWalk_perm {n : ℕ} [NeZero n] (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (permCycleWalk hn σ).edges.Perm (List.ofFn fun i : Fin n ↦ s(σ i, σ (i + 1))) := by
  have hm : n - 3 + 3 = n := by omega
  let e : Fin (n - 3 + 3) ≃ Fin n := (finCongr hm).trans σ
  have hp1 : (permCycleWalk hn σ).edges = (cycleGraph.cycle (n - 3)).edges.map (Sym2.map e) := by
    dsimp [permCycleWalk, e]; rw [Walk.edges_copy, Walk.edges_map]; rfl
  rw [hp1]
  refine ((edges_cycleGraph_cycle_perm (n - 3)).map (Sym2.map e)).trans ?_
  rw [List.map_ofFn]
  have hsucc (j : Fin (n - 3 + 3)) : finCongr hm (j + 1) = finCongr hm j + 1 := by
    ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_add]
    have h1 : (1 : Fin (n - 3 + 3)).val = 1 := fin_val_one (by omega)
    have h2 : (1 : Fin n).val = 1 := fin_val_one (by omega)
    rw [h1, h2]
    exact congrArg ((j.val + 1) % ·) hm
  have hsucc_symm (i : Fin n) : finCongr hm ((finCongr hm).symm i + 1) = i + 1 := by
    rw [hsucc, Equiv.apply_symm_apply]
  have hfn : ((Sym2.map e) ∘ fun j : Fin (n - 3 + 3) ↦ s(j, j + 1)) =
      fun j ↦ s(σ (finCongr hm j), σ (finCongr hm j + 1)) := by
    funext j; simp only [Function.comp_apply, sym2_map_pair_apply, e, Equiv.trans_apply, hsucc]
  rw [hfn]
  have hnd2 : (List.ofFn fun i : Fin n ↦ s(σ i, σ (i + 1))).Nodup := by
    rw [List.nodup_ofFn]; intro i j hij; rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact σ.injective h1
    · exact False.elim (fin_add_two_ne hn j (σ.injective h1 ▸ σ.injective h2))
  have hnd1 : (List.ofFn fun j : Fin (n - 3 + 3) ↦
      s(σ (finCongr hm j), σ (finCongr hm j + 1))).Nodup := by
    rw [List.nodup_ofFn]; intro i j hij
    exact (finCongr hm).injective (List.nodup_ofFn.mp hnd2 hij)
  refine List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2 ?_
  ext x; simp only [List.mem_toFinset, List.mem_ofFn]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨finCongr hm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨(finCongr hm).symm i, by
    have heq : finCongr hm ((finCongr hm).symm i) = i := Equiv.apply_symm_apply _ i
    have hgoal : s(σ ((finCongr hm) ((finCongr hm).symm i)),
        σ ((finCongr hm) ((finCongr hm).symm i) + 1)) = s(σ i, σ (i + 1)) := by
      rw [heq]
    exact hgoal ▸ hi⟩⟩

private def tupleCycleEdgeVec {n : ℕ} [NeZero n] (v : Fin n → Fin n) : Fin (n / 2) → ℕ :=
  fun k ↦ (Finset.univ.filter fun i : Fin n ↦ cycleDist n (v i) (v (i + 1)) = k.val + 1).card

private lemma edgeLengthVec_permCycleWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) : (permCycleWalk hn σ).edgeLengthVec = tupleCycleEdgeVec σ := by
  ext k
  rw [Walk.edgeLengthVec_apply, Walk.edgeLengthCount_def, tupleCycleEdgeVec,
    ((edges_permCycleWalk_perm hn σ).filter _).length_eq, List.ofFn_eq_map, List.filter_map,
    List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp [cycleEdgeLength_mk]

private lemma mem_elCycleGenerators_of_injective_tuple {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (v : Fin n → Fin n) (hv : Function.Injective v) :
    (fun k ↦ (tupleCycleEdgeVec v k : ℝ)) ∈ elCycleGenerators n := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
  change (fun k ↦ (tupleCycleEdgeVec σ k : ℝ)) ∈ elCycleGenerators n
  rw [← edgeLengthVec_permCycleWalk hn σ]
  exact mem_elCycleGenerators_of_isHamiltonianCycle (isHamiltonianCycle_permCycleWalk hn σ)

private lemma exists_perm_of_isHamiltonianCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk u u} (hp : p.IsHamiltonianCycle) :
    ∃ σ : Equiv.Perm (Fin n), p.edges.Perm (List.ofFn fun i : Fin n ↦ s(σ i, σ (i + 1))) := by
  have hlen : p.length = n := by simpa [Fintype.card_fin] using hp.length_eq
  let g : Fin n → Fin n := fun i ↦ p.getVert i.val
  have hginj : Function.Injective g := fun i j hij ↦ Fin.ext <|
    hp.isCycle.getVert_injOn' (by rw [hlen]; exact Nat.le_sub_one_of_lt i.isLt)
      (by rw [hlen]; exact Nat.le_sub_one_of_lt j.isLt) hij
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hnd1 : p.edges.Nodup := hp.isCycle.edges_nodup
  have hnd2 : (List.ofFn fun i : Fin n ↦ s(σ i, σ (i + 1))).Nodup :=
    (edges_permCycleWalk_perm hn σ).nodup_iff.mp
      (isHamiltonianCycle_permCycleWalk hn σ).isCycle.edges_nodup
  refine ⟨σ, List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2
    (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro e he; rw [List.mem_toFinset, List.mem_ofFn] at he; rw [List.mem_toFinset]
    obtain ⟨i, rfl⟩ := he
    change s(p.getVert i.val, p.getVert (i + 1).val) ∈ p.edges
    have h1 : (1 : Fin n).val = 1 := fin_val_one (by omega)
    by_cases hi : i.val + 1 < n
    · rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi]
      exact getVert_succ_mem_edges p (by omega)
    · have hi_eq : i.val = p.length - 1 := by have := i.isLt; omega
      rw [Fin.val_add, h1, show i.val + 1 = n by have := i.isLt; omega,
        Nat.mod_self, Walk.getVert_zero, hi_eq]
      have hlast : p.getVert (p.length - 1 + 1) = u := by
        rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length]
      simpa [hlast] using getVert_succ_mem_edges p (i := p.length - 1) (by omega)
  · rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
      Walk.length_edges, hlen, List.length_ofFn]

/-- For `3 ≤ n`, the extreme points of `STSP(n)` are precisely the edge-incidence vectors of
Hamiltonian cycles on `K_n`. -/
theorem extremePoints_stspPolytope {n : ℕ} (hn : 3 ≤ n) :
    (stspPolytope n).extremePoints ℝ = stspCycleGenerators n := by
  classical
  have hn_pos : 0 < n := by omega
  refine Set.Subset.antisymm (stspPolytope_def n ▸ extremePoints_convexHull_subset) fun x hx ↦ ?_
  rw [mem_stspCycleGenerators_iff] at hx
  obtain ⟨u, p, hp, rfl⟩ := hx
  have hlen : p.edges.length = n := by
    rw [Walk.length_edges]; simpa [Fintype.card_fin] using hp.length_eq
  have hnd : p.edges.Nodup := hp.isCycle.edges_nodup
  rw [stspPolytope_def]
  let c : KnEdge n → ℝ := fun e ↦ if e.1 ∈ p.edges then 0 else 1
  let L : (KnEdge n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ -(∑ e : KnEdge n, c e * y e)
      map_add' := fun y z ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hm : (∑ e : KnEdge n, c e * (r * y e)) = r * ∑ e : KnEdge n, c e * y e := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring
        rw [hm, neg_mul_eq_mul_neg] }
  refine MvPolynomial.mem_extremePoints_convexHull_of_strict_max L
    (mem_stspCycleGenerators_iff.mpr ⟨u, p, hp, rfl⟩) fun y hy hne ↦ ?_
  rw [mem_stspCycleGenerators_iff] at hy
  obtain ⟨v, q, hq, rfl⟩ := hy
  have hLp : ∑ e : KnEdge n, c e * walkEdgeIncidence p e = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      simp only [c, walkEdgeIncidence_apply]
      split_ifs with he
      · ring
      · simp [List.count_eq_zero_of_not_mem he]
  dsimp [L]; rw [hLp, neg_zero, Left.neg_neg_iff]
  by_contra hle; push Not at hle
  have hnonneg (e : KnEdge n) : 0 ≤ c e * walkEdgeIncidence q e := by
    rw [walkEdgeIncidence_apply]
    refine mul_nonneg ?_ (Nat.cast_nonneg _)
    dsimp [c]; split_ifs <;> norm_num
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hnonneg e).mp
    (le_antisymm hle (Finset.sum_nonneg fun e _ ↦ hnonneg e))
  have hqnd : q.edges.Nodup := hq.isCycle.edges_nodup
  have hqlen : q.edges.length = n := by
    rw [Walk.length_edges]; simpa [Fintype.card_fin] using hq.length_eq
  have hfeq : q.edges.toFinset = p.edges.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun e₀ he₀ ↦ ?_) (by
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hqnd, hlen, hqlen])
    rw [List.mem_toFinset] at he₀ ⊢
    by_contra hnot
    have hz := hall ⟨e₀, Walk.edges_subset_edgeSet q he₀⟩ (Finset.mem_univ _)
    simp only [c, hnot, ↓reduceIte, one_mul, walkEdgeIncidence_apply, Nat.cast_eq_zero] at hz
    exact (List.count_pos_iff.mpr he₀).ne' hz
  apply hne; ext e; simp only [walkEdgeIncidence_apply, Nat.cast_inj]
  by_cases he : e.1 ∈ p.edges
  · rw [List.count_eq_one_of_mem hnd he,
      List.count_eq_one_of_mem hqnd (List.mem_toFinset.mp (hfeq ▸ List.mem_toFinset.mpr he))]
  · rw [List.count_eq_zero_of_not_mem he, List.count_eq_zero_of_not_mem fun h ↦
      he (List.mem_toFinset.mp (hfeq ▸ List.mem_toFinset.mpr h))]

private def permEdgeSet {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image fun i : Fin n ↦ s(σ i, σ (i + 1))

private lemma walkEdgeIncidence_permCycleWalk_eq_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (σ τ : Equiv.Perm (Fin n)) :
    walkEdgeIncidence (permCycleWalk hn σ) = walkEdgeIncidence (permCycleWalk hn τ) ↔
      permEdgeSet σ = permEdgeSet τ := by
  have hset (π : Equiv.Perm (Fin n)) : (permCycleWalk hn π).edges.toFinset = permEdgeSet π := by
    ext x; rw [List.mem_toFinset, (edges_permCycleWalk_perm hn π).mem_iff, List.mem_ofFn,
      permEdgeSet, Finset.mem_image]; simp
  have hndσ := (isHamiltonianCycle_permCycleWalk hn σ).isCycle.edges_nodup
  have hndτ := (isHamiltonianCycle_permCycleWalk hn τ).isCycle.edges_nodup
  constructor
  · intro heq; rw [← hset σ, ← hset τ]; ext x; rw [List.mem_toFinset, List.mem_toFinset]
    by_cases hx : x ∈ (⊤ : SimpleGraph (Fin n)).edgeSet
    · have hc := congrFun heq ⟨x, hx⟩
      simp only [walkEdgeIncidence_apply, Nat.cast_inj] at hc
      rw [← List.count_pos_iff, ← List.count_pos_iff, hc]
    · exact ⟨fun h ↦ False.elim (hx (Walk.edges_subset_edgeSet _ h)),
        fun h ↦ False.elim (hx (Walk.edges_subset_edgeSet _ h))⟩
  · intro hpeq
    have htf : (permCycleWalk hn σ).edges.toFinset = (permCycleWalk hn τ).edges.toFinset := by
      rw [hset σ, hset τ, hpeq]
    ext e; simp only [walkEdgeIncidence_apply, Nat.cast_inj]
    by_cases he : e.1 ∈ (permCycleWalk hn σ).edges
    · rw [List.count_eq_one_of_mem hndσ he, List.count_eq_one_of_mem hndτ
        (List.mem_toFinset.mp (htf ▸ List.mem_toFinset.mpr he))]
    · rw [List.count_eq_zero_of_not_mem he, List.count_eq_zero_of_not_mem fun h ↦
        he (List.mem_toFinset.mp (htf.symm ▸ List.mem_toFinset.mpr h))]

private def dihAct {n : ℕ} [NeZero n] (a : Fin n) (dir : Bool) : Equiv.Perm (Fin n) :=
  if dir then Equiv.addLeft a else (Equiv.neg (Fin n)).trans (Equiv.addLeft a)

private lemma eq_add_of_step_pos {n : ℕ} [NeZero n] (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (hstep : ∀ i : Fin n, π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1)
    (h0 : π 1 = π 0 + 1) : ∀ x : Fin n, π x = π 0 + x := by
  have hm : ∀ m : ℕ, (∀ k < m, ∀ (hk : k < n), π ⟨k, hk⟩ = π 0 + ⟨k, hk⟩) →
      (hm : m < n) → π ⟨m, hm⟩ = π 0 + ⟨m, hm⟩ := by
    intro m ih hm
    rcases m with _ | m
    · change π 0 = π 0 + 0; rw [add_zero]
    · have hm' : m < n := by omega
      have hadd : (⟨m, hm'⟩ : Fin n) + 1 = ⟨m + 1, hm⟩ := Fin.ext <| by
        rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt hm]
      rcases eq_or_ne m 0 with rfl | hm0
      · have h1 : (⟨1, hm⟩ : Fin n) = 1 := Fin.ext (fin_val_one (by omega)).symm
        simpa [h1] using h0
      · rcases hstep ⟨m, hm'⟩ with hs | hs
        · rw [← hadd, hs, ih m (Nat.lt_succ_self m) hm', add_assoc]
        · exfalso
          have hm'' : m - 1 < n := by omega
          have hsub : (⟨m - 1, hm''⟩ : Fin n) + 1 = ⟨m, hm'⟩ := Fin.ext <| by
            rw [Fin.val_add, fin_val_one (by omega),
              show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt hm']
          have hprev : π ⟨m, hm'⟩ - 1 = π ⟨m - 1, hm''⟩ := by
            rw [ih m (Nat.lt_succ_self m) hm', ih (m - 1) (by omega) hm'', ← hsub, ← add_assoc,
              add_sub_cancel_right]
          have hinj : (⟨m + 1, hm⟩ : Fin n) = ⟨m - 1, hm''⟩ :=
            π.injective (by rw [← hadd, hs, hprev])
          have hv := congrArg Fin.val hinj; dsimp at hv; omega
  exact fun x ↦ Nat.strongRecOn (motive := fun m ↦ ∀ hm : m < n, π ⟨m, hm⟩ = π 0 + ⟨m, hm⟩)
    x.val hm x.isLt

private lemma dihAct_eq_of_permEdgeSet_eq_id {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (τ : Equiv.Perm (Fin n)) (h : permEdgeSet τ = permEdgeSet (Equiv.refl (Fin n))) :
    ∃ (a : Fin n) (dir : Bool), τ = dihAct a dir := by
  have hstep (i : Fin n) : τ (i + 1) = τ i + 1 ∨ τ (i + 1) = τ i - 1 := by
    have hmem : s(τ i, τ (i + 1)) ∈ permEdgeSet τ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [h, permEdgeSet, Finset.mem_image] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    rw [Equiv.refl_apply, Equiv.refl_apply, Sym2.eq_iff] at hj
    rcases hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact Or.inl h2.symm
    · exact Or.inr (eq_sub_of_add_eq h2)
  rcases hstep 0 with h0 | h0
  · rw [zero_add] at h0
    refine ⟨τ 0, true, Equiv.ext fun x ↦ ?_⟩
    simpa [dihAct] using eq_add_of_step_pos hn τ hstep h0 x
  · rw [zero_add] at h0
    let τ' : Equiv.Perm (Fin n) := (Equiv.neg (Fin n)).trans τ
    have hstep' (i : Fin n) : τ' (i + 1) = τ' i + 1 ∨ τ' (i + 1) = τ' i - 1 := by
      have hs := hstep (-(i + 1))
      have heq : -(i + 1) + 1 = -i := by abel
      rw [heq] at hs
      rcases hs with hs | hs
      · exact Or.inr (eq_sub_of_add_eq hs.symm)
      · exact Or.inl (sub_eq_iff_eq_add.mp hs.symm)
    have h0' : τ' 1 = τ' 0 + 1 := by
      have hs := hstep (-1)
      rw [neg_add_cancel] at hs
      rcases hs with hs | hs
      · have hτ : τ' 1 = τ (-1) := rfl
        have hτ0 : τ' 0 = τ 0 := by simp [τ']
        exfalso
        have h1 : τ (-1) = τ 1 := by
          rw [h0]
          exact eq_sub_of_add_eq hs.symm
        exact fin_add_two_ne hn (-1) (by simpa [add_assoc] using (τ.injective h1).symm)
      · have hτ : τ' 1 = τ (-1) := rfl
        have hτ0 : τ' 0 = τ 0 := by simp [τ']
        rw [hτ, hτ0, hs]
        abel
    refine ⟨τ 0, false, Equiv.ext fun x ↦ ?_⟩
    have hx := eq_add_of_step_pos hn τ' hstep' h0' (-x)
    simpa [τ', dihAct] using hx

/-- For `3 ≤ n`, there are `(n - 1)! / 2` Hamiltonian cycle edge-incidence vectors on `K_n`,
established via the `2 * n`-to-`1` map from `Equiv.Perm (Fin n)` onto `stspCycleGenerators n`. -/
theorem ncard_stspCycleGenerators {n : ℕ} (hn : 3 ≤ n) :
    (stspCycleGenerators n).ncard = (n - 1).factorial / 2 := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let Φ : Equiv.Perm (Fin n) → (KnEdge n → ℝ) := fun σ ↦ walkEdgeIncidence (permCycleWalk hn σ)
  have hrange : Set.range Φ = stspCycleGenerators n := by
    ext x; simp only [Set.mem_range, mem_stspCycleGenerators_iff, Φ]
    refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨_, _, isHamiltonianCycle_permCycleWalk hn σ, rfl⟩, ?_⟩
    rintro ⟨u, p, hp, rfl⟩
    obtain ⟨σ, hpσ⟩ := exists_perm_of_isHamiltonianCycle hn hp
    refine ⟨σ, funext fun e ↦ ?_⟩
    simp only [walkEdgeIncidence_apply, Nat.cast_inj]
    exact ((edges_permCycleWalk_perm hn σ).trans hpσ.symm).count_eq e.1
  let imgFin : Finset (KnEdge n → ℝ) := Finset.univ.image Φ
  have himg_coe : (imgFin : Set (KnEdge n → ℝ)) = stspCycleGenerators n := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange]
  have hfiber (y : KnEdge n → ℝ) (hy : y ∈ imgFin) :
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ Φ τ = y).card = 2 * n := by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hy
    let ψ : Fin n × Bool → Equiv.Perm (Fin n) := fun p ↦ (dihAct p.1 p.2).trans σ
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      have hd : dihAct a₁ b₁ = dihAct a₂ b₂ :=
        Equiv.ext fun x ↦ σ.injective (Equiv.congr_fun heq x)
      have h0 := Equiv.congr_fun hd 0
      have ha : a₁ = a₂ := by cases b₁ <;> cases b₂ <;> simpa [dihAct] using h0
      subst ha
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have h1 := Equiv.congr_fun hd 1
        simp only [dihAct, ↓reduceIte, Bool.false_eq_true, Equiv.trans_apply, Equiv.neg_apply,
          Equiv.coe_addLeft] at h1
        exact fin_add_two_ne hn (-1) (by
          have : a₁ + 1 - a₁ = a₁ + -1 - a₁ := congrArg (· - a₁) h1.symm
          abel_nf at this ⊢; exact this)
      · exfalso
        have h1 := Equiv.congr_fun hd 1
        simp only [dihAct, ↓reduceIte, Bool.false_eq_true, Equiv.trans_apply, Equiv.neg_apply,
          Equiv.coe_addLeft] at h1
        exact fin_add_two_ne hn (-1) (by
          have : a₁ + 1 - a₁ = a₁ + -1 - a₁ := congrArg (· - a₁) h1
          abel_nf at this ⊢; exact this)
      · rfl
    have hfilt : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ Φ τ = Φ σ) =
        Finset.univ.image ψ := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists, Φ,
        walkEdgeIncidence_permCycleWalk_eq_iff hn]
      have hinj_map : Function.Injective (Sym2.map σ) := fun x y hxy ↦ by
        induction x using Sym2.ind with | h a b =>
        induction y using Sym2.ind with | h c d =>
        change s(σ a, σ b) = s(σ c, σ d) at hxy
        rw [Sym2.eq_iff] at hxy ⊢
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨σ.injective h1, σ.injective h2⟩
        · exact Or.inr ⟨σ.injective h1, σ.injective h2⟩
      constructor
      · intro hpeq
        let ρ : Equiv.Perm (Fin n) := τ.trans σ.symm
        have hρ : permEdgeSet ρ = permEdgeSet (Equiv.refl (Fin n)) := by
          ext e; simp only [permEdgeSet, Finset.mem_image, Finset.mem_univ, true_and,
            Equiv.refl_apply]
          have he := Finset.ext_iff.mp hpeq (e.map σ)
          simp only [permEdgeSet, Finset.mem_image, Finset.mem_univ, true_and] at he
          constructor
          · rintro ⟨i, hi⟩
            obtain ⟨j, hj⟩ := he.mp ⟨i, by rw [← hi, sym2_map_pair_apply]; simp [ρ]⟩
            refine ⟨j, hinj_map ?_⟩
            rw [sym2_map_pair_apply, hj]
          · rintro ⟨j, hj⟩
            obtain ⟨i, hi⟩ := he.mpr ⟨j, by rw [← hj, sym2_map_pair_apply]⟩
            refine ⟨i, hinj_map ?_⟩
            have hσρ : ∀ x : Fin n, σ (ρ x) = τ x := fun x ↦ by simp [ρ]
            rw [sym2_map_pair_apply, hσρ, hσρ, hi]
        obtain ⟨a, dir, hρ_eq⟩ := dihAct_eq_of_permEdgeSet_eq_id hn ρ hρ
        exact ⟨a, dir, Equiv.ext fun x ↦ by
          simpa [ψ, ρ] using congrArg σ (Equiv.congr_fun hρ_eq x).symm⟩
      · rintro ⟨a, dir, rfl⟩
        ext e; simp only [permEdgeSet, Finset.mem_image, Finset.mem_univ, true_and, ψ,
          Equiv.trans_apply]
        cases dir
        · refine ⟨fun ⟨i, hi⟩ ↦ ⟨a - (i + 1), ?_⟩, fun ⟨j, hj⟩ ↦ ⟨a - (j + 1), ?_⟩⟩
          · rw [← hi]; simp only [dihAct, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
              Equiv.neg_apply, Equiv.coe_addLeft]
            have h1 : a - (i + 1) + 1 = a + -i := by abel
            have h2 : a - (i + 1) = a + -(i + 1) := by abel
            rw [h1, h2, Sym2.eq_swap]
          · rw [← hj]; simp only [dihAct, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
              Equiv.neg_apply, Equiv.coe_addLeft]
            have h1 : a + -(a - (j + 1)) = j + 1 := by abel
            have h2 : a + -(a - (j + 1) + 1) = j := by abel
            rw [h1, h2, Sym2.eq_swap]
        · exact ⟨fun ⟨i, hi⟩ ↦ ⟨a + i, by simpa [dihAct, add_assoc] using hi⟩,
            fun ⟨j, hj⟩ ↦ ⟨j - a, by simpa [dihAct, sub_add_eq_add_sub, add_sub_cancel] using hj⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ y ∈ imgFin, (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ Φ τ = y).card :=
    Finset.card_eq_sum_card_fiberwise fun τ _ ↦ Finset.mem_image_of_mem Φ (Finset.mem_univ τ)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.sum_congr rfl hfiber,
    Finset.sum_const, smul_eq_mul] at hsum
  have hnfac : n.factorial = 2 * n * ((n - 1).factorial / 2) := by
    have hsucc : n = n - 1 + 1 := by omega
    conv_lhs => rw [hsucc, Nat.factorial_succ]
    have hm := Nat.div_mul_cancel (Nat.dvd_factorial (by omega) (show 2 ≤ n - 1 by omega))
    rw [← hsucc, show 2 * n * ((n - 1).factorial / 2) = n * (((n - 1).factorial / 2) * 2) by ring,
      hm]
  rw [← himg_coe, Set.ncard_coe_finset]
  have hn_pos : 0 < n := by omega
  nlinarith

/-- For `3 ≤ n`, `STSP(n)` has `(n - 1)! / 2` vertices. -/
theorem ncard_extremePoints_stspPolytope {n : ℕ} (hn : 3 ≤ n) :
    ((stspPolytope n).extremePoints ℝ).ncard = (n - 1).factorial / 2 := by
  rw [extremePoints_stspPolytope hn, ncard_stspCycleGenerators hn]

end STSPVertices

/-! ### 2. Proposition 3.1: `EL(p)` for Prime `p` -/

section PrimePolytope

private lemma fin_val_nsmul {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    (k • x).val = (k * x.val) % n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod]; congr 1; ring

private lemma coprime_step_mem_elCycleGenerators {n : ℕ} (hn : 3 ≤ n) (l : Fin (n / 2))
    (hcop : Nat.Coprime (l.val + 1) n) :
    (n : ℝ) • Pi.single l (1 : ℝ) ∈ elCycleGenerators n := by
  let _ : NeZero n := ⟨by omega⟩
  let L : Fin n := ⟨l.val + 1, by omega⟩
  let v : Fin n → Fin n := fun i ↦ i.val • L
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    have hv1 : (i.val • L).val = (j.val • L).val := congrArg Fin.val hij
    rw [fin_val_nsmul, fin_val_nsmul] at hv1
    have hmod' := Nat.ModEq.cancel_right_of_coprime hcop.symm hv1
    exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod')
  have hdist (i : Fin n) : cycleDist n (v i) (v (i + 1)) = l.val + 1 := by
    have hstep : v (i + 1) - v i = L := by
      have h1 : (1 : Fin n).val = 1 := fin_val_one (by omega)
      by_cases hi : i.val + 1 < n
      · have hi_add : (i + 1).val = i.val + 1 := by
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi]
        simp [v, hi_add, succ_nsmul]
      · have hi_eq : i.val + 1 = n := by have := i.isLt; omega
        have hnL : n • L = 0 := Fin.ext (by simp [fin_val_nsmul])
        have h0 : v (i + 1) = n • L := by
          rw [hnL]; dsimp [v]
          have hv0 : (i + 1).val = 0 := by rw [Fin.val_add, h1, hi_eq, Nat.mod_self]
          simp [hv0]
        have hsum : n • L = (i.val + 1) • L := by rw [hi_eq]
        rw [h0, hsum, succ_nsmul, add_sub_cancel_left]
    have hsub2 : (v i - v (i + 1)).val = n - (l.val + 1) := by
      have hneg : v i - v (i + 1) = -L := by rw [← hstep]; abel
      have hLne : L ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [L] at this
      rw [hneg, Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ False.elim (hLne h)),
        show L.val = l.val + 1 from rfl]
    rw [cycleDist_def, hstep, hsub2]; dsimp [L]; omega
  have htup : (fun k ↦ (tupleCycleEdgeVec v k : ℝ)) = (n : ℝ) • Pi.single l 1 := by
    ext k; simp only [tupleCycleEdgeVec, hdist, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hne : l.val ≠ k.val := fun h ↦ hkl (Fin.ext h).symm
      rw [ite_eq_right_iff.mpr (fun hk ↦ False.elim (hkl hk)), mul_zero, Nat.cast_eq_zero,
        Finset.card_eq_zero]
      ext t; simp [hne]
  rw [← htup]
  exact mem_elCycleGenerators_of_injective_tuple hn v hv_inj

/-- On `K_2`, there are no simple Hamiltonian cycles, so `edgeLengthPolytope 2 = ∅`. -/
theorem edgeLengthPolytope_two_eq_empty : edgeLengthPolytope 2 = ∅ := by
  have hempty : elCycleGenerators 2 = ∅ := by
    ext x; simp only [mem_elCycleGenerators_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, p, hp, _⟩
    exact SimpleGraph.not_isHamiltonian_of_card_eq_two (Fintype.card_fin 2) hp.isHamiltonian
  rw [edgeLengthPolytope_eq_convexHull, hempty, convexHull_empty]

private lemma convexHull_range_single_eq_weights (d : ℕ) :
    convexHull ℝ (Set.range fun i : Fin d ↦ Pi.single i (1 : ℝ)) =
      Set.range fun t : StdSimplex ℝ (Fin d) ↦ ⇑t.weights := by
  refine Set.Subset.antisymm ?_ ?_
  · simpa [Set.image_univ] using
      TauCeti.convexHull_pi_single_subset_range_toFun_comp_weights (Set.univ : Set (Fin d))
  · intro x hx
    obtain ⟨hnn, hsum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
    have hcm := Finset.univ.centerMass_mem_convexHull
      (s := Set.range fun i : Fin d ↦ Pi.single i (1 : ℝ))
      (fun i _ ↦ hnn i) (by rw [hsum]; norm_num) (fun i _ ↦ ⟨i, rfl⟩)
    have heq : Finset.univ.centerMass x (fun i : Fin d ↦ Pi.single i (1 : ℝ)) = x := by
      rw [Finset.centerMass, hsum, inv_one, one_smul]
      ext j; simp [Pi.single_apply]
    rwa [← heq]

/-- For an odd prime `p`, `EL(p)` equals the scaled standard simplex
`(p : ℝ) • Set.range (fun t : StdSimplex ℝ (Fin (p / 2)) ↦ ⇑t.weights)`. -/
theorem edgeLengthPolytope_eq_smul_stdSimplex_of_prime {p : ℕ} (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) :
    edgeLengthPolytope p =
      (p : ℝ) • Set.range fun t : StdSimplex ℝ (Fin (p / 2)) ↦ ⇑t.weights := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨hnn, hsum⟩ := nonneg_and_sum_eq_of_mem_edgeLengthPolytope hx
    refine ⟨(p : ℝ)⁻¹ • x, StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨?_, ?_⟩,
      smul_inv_smul₀ hp_pos.ne' x⟩
    · exact fun i ↦ mul_nonneg (inv_nonneg.mpr hp_pos.le) (hnn i)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, inv_mul_cancel₀ hp_pos.ne']
  · rw [← convexHull_range_single_eq_weights, MvPolynomial.convexHull_smul_eq,
      edgeLengthPolytope_eq_convexHull]
    refine convexHull_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact coprime_step_mem_elCycleGenerators hp3 i
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm

/-- Explicit coordinate description of `EL(p)` for an odd prime `p`: nonnegative vectors in
`ℝ^{⌊p / 2⌋}` whose coordinates sum to `p`. -/
theorem edgeLengthPolytope_eq_nonneg_sum_of_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    edgeLengthPolytope p =
      {x : Fin (p / 2) → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (p : ℝ)} := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [edgeLengthPolytope_eq_smul_stdSimplex_of_prime hp hp3]
  ext x
  simp only [Set.mem_smul_set, StdSimplex.mem_range_toFun_comp_weights_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    refine ⟨fun i ↦ mul_nonneg hp_pos.le (hy0 i), ?_⟩
    simp [← Finset.mul_sum, hy1]
  · rintro ⟨hx0, hx1⟩
    refine ⟨(p : ℝ)⁻¹ • x, ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hp_pos.le) (hx0 i), ?_⟩,
      smul_inv_smul₀ hp_pos.ne' x⟩
    simp [← Finset.mul_sum, hx1, inv_mul_cancel₀ hp_pos.ne']

/-- For an odd prime `p`, the extreme points of `EL(p)` are the `p / 2` scaled coordinate vectors
`(p : ℝ) • Pi.single i 1`. -/
theorem extremePoints_edgeLengthPolytope_of_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (edgeLengthPolytope p).extremePoints ℝ =
      Set.range fun i : Fin (p / 2) ↦ (p : ℝ) • Pi.single i 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hd : p / 2 - 1 + 1 = p / 2 := by omega
  let pts : Fin (p / 2 - 1 + 1) → Fin (p / 2) → ℝ := fun j ↦ Pi.single (finCongr hd j) 1
  have hli : LinearIndependent ℝ pts :=
    (Pi.linearIndependent_single_one (Fin (p / 2)) ℝ).comp (finCongr hd) (finCongr hd).injective
  let s : Affine.Simplex ℝ (Fin (p / 2) → ℝ) (p / 2 - 1) := ⟨pts, hli.affineIndependent⟩
  have hstd : (Set.range fun t : StdSimplex ℝ (Fin (p / 2)) ↦ ⇑t.weights) = s.closedSimplex := by
    rw [← convexHull_range_single_eq_weights, Affine.Simplex.closedSimplex_def]
    congr 1; ext x; simp only [Set.mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨(finCongr hd).symm i, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨finCongr hd j, hj⟩⟩
    simpa [s, pts] using hi
  rw [edgeLengthPolytope_eq_smul_stdSimplex_of_prime hp hp3,
    MvPolynomial.extremePoints_smul_of_ne_zero hp0, hstd, Convex.extremePoints_closedSimplex]
  ext x; simp only [Set.mem_smul_set, Set.mem_range]
  refine ⟨fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨finCongr hd j, h⟩,
    fun ⟨i, h⟩ ↦ ⟨pts ((finCongr hd).symm i), ⟨(finCongr hd).symm i, rfl⟩, ?_⟩⟩
  simpa [s, pts] using h

/-- For an odd prime `p`, `EL(p)` has `p / 2` vertices. -/
theorem ncard_extremePoints_edgeLengthPolytope_of_prime {p : ℕ} (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) :
    ((edgeLengthPolytope p).extremePoints ℝ).ncard = p / 2 := by
  rw [extremePoints_edgeLengthPolytope_of_prime hp hp3, Set.ncard_range_of_injective]
  · exact Nat.card_fin (p / 2)
  · intro i j hij
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    by_contra hne
    have h := congrFun hij i
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, ↓reduceIte, mul_one,
      ite_eq_right_iff.mpr fun h' ↦ False.elim (hne h'), mul_zero] at h
    exact hp0 h

/-- At `p = 3`, `EL(3)` is the singleton `{![3]}` of affine dimension `0`, hence has `0` facets. -/
theorem ncard_facets_edgeLengthPolytope_three :
    {F : Set (Fin (3 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 3) F}.ncard = 0 := by
  have hsing : edgeLengthPolytope 3 = {fun _ ↦ 3} := by
    rw [edgeLengthPolytope_eq_nonneg_sum_of_prime Nat.prime_three le_rfl]
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
    have hsum : (∑ i : Fin (3 / 2), x i) = x 0 := Fin.sum_univ_one x
    rw [hsum]; constructor
    · rintro ⟨_, h⟩ i
      have hi0 : i = (0 : Fin (3 / 2)) := Fin.ext (by omega)
      rw [hi0, h]; norm_num
    · intro h; refine ⟨fun i ↦ by rw [h i]; norm_num, ?_⟩; simpa using h 0
  have hempty : {F : Set (Fin (3 / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope 3) F} = ∅ := by
    ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hF; rw [hsing, Convex.isFacet_iff, Convex.affineDim_singleton] at hF; omega
  rw [hempty, Set.ncard_empty]

/-- For a prime `p` with `5 ≤ p`, `EL(p)` has `p / 2` facets. -/
theorem ncard_facets_edgeLengthPolytope_of_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    {F : Set (Fin (p / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope p) F}.ncard = p / 2 := by
  classical
  have hd2 : 2 ≤ p / 2 := by omega
  have hd : p / 2 - 1 + 1 = p / 2 := by omega
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let pts : Fin (p / 2 - 1 + 1) → Fin (p / 2) → ℝ :=
    fun j ↦ (p : ℝ) • Pi.single (finCongr hd j) (1 : ℝ)
  have hli : LinearIndependent ℝ pts := by
    have h1 := Pi.linearIndependent_single_of_ne_zero (R := ℝ)
      (v := fun _ : Fin (p / 2) ↦ (p : ℝ)) (fun _ ↦ hp0)
    have h2 : pts = (fun i : Fin (p / 2) ↦ Pi.single i (p : ℝ)) ∘ finCongr hd := by
      ext j k; simp [pts, Pi.single_apply]
    rw [h2]
    exact h1.comp (finCongr hd) (finCongr hd).injective
  let s : Affine.Simplex ℝ (Fin (p / 2) → ℝ) (p / 2 - 1) := ⟨pts, hli.affineIndependent⟩
  have hEL : edgeLengthPolytope p = s.closedSimplex := by
    rw [edgeLengthPolytope_eq_smul_stdSimplex_of_prime hp (by omega),
      ← convexHull_range_single_eq_weights, MvPolynomial.convexHull_smul_eq,
      Affine.Simplex.closedSimplex_def]
    congr 1; ext x; simp only [Set.mem_smul_set, Set.mem_range]
    refine ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨(finCongr hd).symm i, ?_⟩,
      fun ⟨j, h⟩ ↦ ⟨_, ⟨finCongr hd j, rfl⟩, h⟩⟩
    simpa [s, pts] using h
  rw [hEL]
  have hdimP : Module.finrank ℝ (vectorSpan ℝ s.closedSimplex) = p / 2 - 1 := by
    rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
    exact s.independent.finrank_vectorSpan (Fintype.card_fin _)
  let facetOf : Fin (p / 2 - 1 + 1) → Set (Fin (p / 2) → ℝ) :=
    fun j ↦ convexHull ℝ ((Finset.univ.erase j).image s.points : Set _)
  have hrange : {F : Set (Fin (p / 2) → ℝ) | Convex.IsFacet s.closedSimplex F} =
      Set.range facetOf := by
    ext F
    simp only [Set.mem_ofPred_eq, Convex.isFacet_iff_finrank_vectorSpan,
      Convex.isFace_closedSimplex_iff, hdimP, Set.mem_range, facetOf]
    constructor
    · rintro ⟨⟨I, rfl⟩, hne, hdimF⟩
      let J : Finset (Fin (p / 2 - 1 + 1)) := I.toFinite.toFinset
      have hJI : s.points '' I = (J.image s.points : Set _) := by
        rw [Finset.coe_image, Set.Finite.coe_toFinset]
      have hJne : J.Nonempty := by
        by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; simp [hJI, hem] at hne
      have hJpos : 0 < J.card := hJne.card_pos
      have hcardJ : J.card = p / 2 - 1 := by
        have hf := s.independent.finrank_vectorSpan_image_finset
          (Nat.sub_add_cancel hJpos).symm
        rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, hJI, hf] at hdimF
        omega
      have hc_compl : Jᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hcardJ]; omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc_compl
      have hJeq : J = Finset.univ.erase j := by
        simpa [Finset.compl_singleton] using congrArg Compl.compl hj
      exact ⟨j, by rw [hJI, hJeq]⟩
    · rintro ⟨j, rfl⟩
      have hcard : (Finset.univ.erase j).card = (p / 2 - 2) + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega
      refine ⟨⟨(Finset.univ.erase j : Set _), by rw [Finset.coe_image]⟩, ?_, ?_⟩
      · obtain ⟨k, hk⟩ : (Finset.univ.erase j).Nonempty := Finset.card_pos.mp (by omega)
        exact ⟨s.points k,
          subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk))⟩
      · rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
          s.independent.finrank_vectorSpan_image_finset hcard]; omega
  rw [hrange, Set.ncard_range_of_injective]
  · rw [Nat.card_fin, hd]
  · intro i j hij
    have hiF : Convex.IsFace s.closedSimplex (facetOf i) :=
      (Convex.isFace_closedSimplex_iff s).mpr ⟨(Finset.univ.erase i : Set _), by
        simp [facetOf, Finset.coe_image]⟩
    by_contra hne
    have hmem : s.points j ∈ facetOf i := subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)))
    have hnot : s.points j ∉ (facetOf j).extremePoints ℝ := fun hm ↦ by
      have hsub := extremePoints_convexHull_subset hm
      rw [Finset.coe_image, Set.mem_image] at hsub
      obtain ⟨k, hk, hkj⟩ := hsub
      exact (Finset.mem_erase.mp hk).1 (s.independent.injective hkj)
    apply hnot
    rw [← hij, hiF.extremePoints_eq, Convex.extremePoints_closedSimplex]
    exact ⟨⟨j, rfl⟩, hmem⟩

end PrimePolytope

/-! ### 3. Proposition 3.2: `EL(p ^ 2)` for Prime `p ≥ 3` -/

section PrimeSquarePolytope

/-- Type 1 generators of `EL(p ^ 2)`: single-length tours `(p ^ 2) • e_l` with
`gcd(l + 1, p ^ 2) = 1`. -/
def primeSqType1Generators (p : ℕ) : Set (Fin (p ^ 2 / 2) → ℝ) :=
  {x | ∃ l : Fin (p ^ 2 / 2), Nat.Coprime (l.val + 1) (p ^ 2) ∧
    x = (p ^ 2 : ℝ) • Pi.single l 1}

/-- Definitional unfolding of `primeSqType1Generators`. -/
theorem primeSqType1Generators_def (p : ℕ) :
    primeSqType1Generators p =
      {x | ∃ l : Fin (p ^ 2 / 2), Nat.Coprime (l.val + 1) (p ^ 2) ∧
        x = (p ^ 2 : ℝ) • Pi.single l 1} := by rfl

@[simp, grind =]
theorem mem_primeSqType1Generators_iff {p : ℕ} {x : Fin (p ^ 2 / 2) → ℝ} :
    x ∈ primeSqType1Generators p ↔
      ∃ l : Fin (p ^ 2 / 2), Nat.Coprime (l.val + 1) (p ^ 2) ∧
        x = (p ^ 2 : ℝ) • Pi.single l 1 := by rfl

/-- Type 2 generators of `EL(p ^ 2)`: two-length tours `(p ^ 2 - p) • e_s + p • e_l` with
`gcd(s + 1, p ^ 2) = p` and `gcd(l + 1, p ^ 2) = 1`. -/
def primeSqType2Generators (p : ℕ) : Set (Fin (p ^ 2 / 2) → ℝ) :=
  {x | ∃ s l : Fin (p ^ 2 / 2), Nat.gcd (s.val + 1) (p ^ 2) = p ∧
    Nat.Coprime (l.val + 1) (p ^ 2) ∧
    x = ((p ^ 2 - p : ℕ) : ℝ) • Pi.single s 1 + (p : ℝ) • Pi.single l 1}

/-- Definitional unfolding of `primeSqType2Generators`. -/
theorem primeSqType2Generators_def (p : ℕ) :
    primeSqType2Generators p =
      {x | ∃ s l : Fin (p ^ 2 / 2), Nat.gcd (s.val + 1) (p ^ 2) = p ∧
        Nat.Coprime (l.val + 1) (p ^ 2) ∧
        x = ((p ^ 2 - p : ℕ) : ℝ) • Pi.single s 1 + (p : ℝ) • Pi.single l 1} := by rfl

@[simp, grind =]
theorem mem_primeSqType2Generators_iff {p : ℕ} {x : Fin (p ^ 2 / 2) → ℝ} :
    x ∈ primeSqType2Generators p ↔
      ∃ s l : Fin (p ^ 2 / 2), Nat.gcd (s.val + 1) (p ^ 2) = p ∧
        Nat.Coprime (l.val + 1) (p ^ 2) ∧
        x = ((p ^ 2 - p : ℕ) : ℝ) • Pi.single s 1 + (p : ℝ) • Pi.single l 1 := by rfl

/-- Every Type 1 generator is realized by an explicit single-step Hamiltonian cycle on
`Fin (p ^ 2)`. -/
theorem primeSqType1Generators_subset_elCycleGenerators {p : ℕ} (hp3 : 3 ≤ p) :
    primeSqType1Generators p ⊆ elCycleGenerators (p ^ 2) := by
  intro x hx; rw [mem_primeSqType1Generators_iff] at hx
  obtain ⟨l, hcop, rfl⟩ := hx
  simpa [Nat.cast_pow] using coprime_step_mem_elCycleGenerators (by nlinarith) l hcop

/-- Every Type 2 generator is realized by an explicit `p`-block Hamiltonian cycle on
`Fin (p ^ 2)` consisting of `p` coset blocks of `p - 1` steps of length `s + 1` and `1` step of
length `l + 1`. -/
theorem primeSqType2Generators_subset_elCycleGenerators {p : ℕ} (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) :
    primeSqType2Generators p ⊆ elCycleGenerators (p ^ 2) := by
  intro x hx; rw [mem_primeSqType2Generators_iff] at hx
  obtain ⟨s, l, hgs, hcl, rfl⟩ := hx
  have hn3 : 3 ≤ p ^ 2 := by nlinarith
  let _ : NeZero (p ^ 2) := ⟨by positivity⟩
  have hsl_lt : s.val + 1 < p ^ 2 ∧ l.val + 1 < p ^ 2 := ⟨by omega, by omega⟩
  let u : ℕ := (s.val + 1) / p
  have hs_dvd : p ∣ s.val + 1 := by
    have hdvd : Nat.gcd (s.val + 1) (p ^ 2) ∣ s.val + 1 := Nat.gcd_dvd_left _ _
    rw [hgs] at hdvd; exact hdvd
  have hs_eq : s.val + 1 = p * u := (Nat.mul_div_cancel' hs_dvd).symm
  have hu_cop : Nat.Coprime u p := by
    have h1 : Nat.gcd (p * u) (p * p) = p * Nat.gcd u p := Nat.gcd_mul_left p u p
    rw [← hs_eq, ← sq, hgs] at h1
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  have h2u_cop : Nat.Coprime (2 * u) p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm.mul_left
      hu_cop
  have hexk : ∃ k < p, p ∣ 2 * u * k + (l.val + 1) := by
    let mul2u : Fin p → Fin p := fun i ↦ ⟨2 * u * i.val % p, Nat.mod_lt _ hp.pos⟩
    have hinj : Function.Injective mul2u := fun i j hij ↦ by
      have hm : 2 * u * i.val ≡ 2 * u * j.val [MOD p] := congrArg Fin.val hij
      have hm' := Nat.ModEq.cancel_left_of_coprime h2u_cop.symm hm
      exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hm')
    obtain ⟨k, hk⟩ := (Finite.injective_iff_bijective.mp hinj).2
      ⟨(p - (l.val + 1) % p) % p, Nat.mod_lt _ hp.pos⟩
    refine ⟨k.val, k.isLt, ?_⟩
    have hkv : 2 * u * k.val % p = (p - (l.val + 1) % p) % p := congrArg Fin.val hk
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hkv]
    have hlt := Nat.mod_lt (l.val + 1) hp.pos
    by_cases h0 : (l.val + 1) % p = 0
    · simp [h0]
    · have hm : (p - (l.val + 1) % p) % p = p - (l.val + 1) % p := Nat.mod_eq_of_lt (by omega)
      rw [hm, show p - (l.val + 1) % p + (l.val + 1) % p = p by omega, Nat.mod_self]
  obtain ⟨k, hkp, hkdvd⟩ := hexk
  let S : Fin (p ^ 2) := ⟨s.val + 1, hsl_lt.1⟩
  let L : Fin (p ^ 2) := ⟨l.val + 1, hsl_lt.2⟩
  have hpS : p • S = 0 := Fin.ext <| by
    simp only [fin_val_nsmul, S, hs_eq, Fin.val_zero]
    rw [show p * (p * u) = p ^ 2 * u by ring, Nat.mul_mod_right]
  let B : ℕ → Fin (p ^ 2) := fun q ↦ (min q k) • S - (q - min q k) • S + q • L
  have hB_succ (q : ℕ) : B (q + 1) = B q + (if q < k then S else -S) + L := by
    dsimp [B]
    by_cases hqk : q < k
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left hqk.le,
        ite_eq_left_iff.mpr fun h ↦ absurd hqk h]
      simp [add_nsmul]; abel
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (Nat.not_lt.mp hqk),
        ite_eq_right_iff.mpr fun h ↦ absurd h hqk, show q + 1 - k = (q - k) + 1 by omega]
      simp [add_nsmul]; abel
  have hBp : B p = 0 := by
    dsimp [B]; rw [Nat.min_eq_right hkp.le]
    have hpk : (p - k) • S = p • S - k • S := by
      have := add_nsmul S (p - k) k; rw [Nat.sub_add_cancel hkp.le] at this
      exact eq_sub_of_add_eq this.symm
    rw [hpk, hpS, zero_sub, sub_neg_eq_add, ← two_nsmul,
      show (2 : ℕ) • (k • S) = (2 * k) • S by rw [← mul_nsmul, Nat.mul_comm]]
    ext; simp only [Fin.val_add, fin_val_nsmul, S, L, hs_eq, Fin.val_zero]
    have hmod : ((2 * k) * (p * u)) % p ^ 2 + (p * (l.val + 1)) % p ^ 2 ≡
        p * (2 * u * k + (l.val + 1)) [MOD p ^ 2] := by
      simpa [show (2 * k) * (p * u) + p * (l.val + 1) = p * (2 * u * k + (l.val + 1)) by ring]
        using (Nat.mod_modEq ((2 * k) * (p * u)) (p ^ 2)).add
          (Nat.mod_modEq (p * (l.val + 1)) (p ^ 2))
    rw [hmod]; obtain ⟨m, hm⟩ := hkdvd
    rw [hm, show p * (p * m) = p ^ 2 * m by ring, Nat.mul_mod_right]
  let v : Fin (p ^ 2) → Fin (p ^ 2) := fun t ↦
    B (t.val / p) + if t.val / p < k then -((t.val % p) • S) else (t.val % p) • S
  have hcdS (x y : Fin (p ^ 2)) (h : y - x = S ∨ x - y = S) :
      cycleDist (p ^ 2) x y = s.val + 1 := by
    rw [cycleDist_def]
    rcases h with h1 | h1
    · have h2 : (x - y).val = p ^ 2 - (s.val + 1) := by
        rw [show x - y = -S by rw [← h1]; abel]
        simp only [S, Fin.neg_def]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; dsimp [S]; omega
    · have h2 : (y - x).val = p ^ 2 - (s.val + 1) := by
        rw [show y - x = -S by rw [← h1]; abel]
        simp only [S, Fin.neg_def]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; dsimp [S]; omega
  have hS_mod (x : Fin (p ^ 2)) : (x + S).val % p = x.val % p ∧ (x - S).val % p = x.val % p := by
    have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by omega)
    refine ⟨(mod_eq_of_dvd_cycleEdgeLength hdvd ?_).symm,
      (mod_eq_of_dvd_cycleEdgeLength hdvd ?_).symm⟩
    · rw [hcdS x (x + S) (Or.inl (add_sub_cancel_left x S)), hs_eq]; exact dvd_mul_right p u
    · rw [hcdS x (x - S) (Or.inr (sub_sub_cancel x S)), hs_eq]; exact dvd_mul_right p u
  have hB_mod (q : ℕ) : (B q).val % p = (q * (l.val + 1)) % p := by
    induction q with
    | zero => simp [B]
    | succ q ih =>
      rw [hB_succ, Fin.val_add, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), Nat.add_mod]
      have h1 : (B q + (if q < k then S else -S)).val % p = (B q).val % p := by
        split_ifs
        · exact (hS_mod (B q)).1
        · simpa [sub_eq_add_neg] using (hS_mod (B q)).2
      rw [h1, ih, show L.val = l.val + 1 from rfl, ← Nat.add_mod, add_one_mul]
  have hv_mod (t : Fin (p ^ 2)) : (v t).val % p = ((t.val / p) * (l.val + 1)) % p := by
    have hiter : ∀ r : ℕ, ∀ z : Fin (p ^ 2),
        (z + r • S).val % p = z.val % p ∧ (z - r • S).val % p = z.val % p := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        exact fun z ↦ by
          rw [succ_nsmul, ← add_assoc, sub_add_eq_sub_sub]
          exact ⟨(hS_mod _).1.trans (ih z).1, (hS_mod _).2.trans (ih z).2⟩
    dsimp [v]; split_ifs
    · rw [← sub_eq_add_neg, (hiter _ _).2, hB_mod]
    · rw [(hiter _ _).1, hB_mod]
  have hv_inj : Function.Injective v := fun t₁ t₂ h ↦ by
    have hm := (hv_mod t₁).symm.trans ((congrArg (·.val % p) h).trans (hv_mod t₂))
    have hcl_p : Nat.Coprime (l.val + 1) p := hcl.coprime_dvd_right (dvd_pow_self p (by omega))
    have hq_mod := Nat.ModEq.cancel_right_of_coprime hcl_p.symm hm
    have hq1 : t₁.val / p < p := Nat.div_lt_of_lt_mul (by rw [← sq]; exact t₁.isLt)
    have hq2 : t₂.val / p < p := Nat.div_lt_of_lt_mul (by rw [← sq]; exact t₂.isLt)
    have hq : t₁.val / p = t₂.val / p := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at hq_mod
    dsimp [v] at h; rw [hq] at h
    have hrS : (t₁.val % p) • S = (t₂.val % p) • S := by
      split_ifs at h
      · exact neg_injective (add_left_cancel h)
      · exact add_left_cancel h
    have hr1 : t₁.val % p < p := Nat.mod_lt _ hp.pos
    have hr2 : t₂.val % p < p := Nat.mod_lt _ hp.pos
    have heq_mod : (t₁.val % p) * u * p ≡ (t₂.val % p) * u * p [MOD p * p] := by
      have hv1 := congrArg Fin.val hrS
      simp only [fin_val_nsmul, S, hs_eq] at hv1
      rw [Nat.ModEq, ← pow_two, show t₁.val % p * u * p = t₁.val % p * (p * u) by ring,
        show t₂.val % p * u * p = t₂.val % p * (p * u) by ring]
      exact hv1
    have heq_r := Nat.ModEq.cancel_right_of_coprime hu_cop.symm
      (Nat.ModEq.mul_right_cancel' hp.ne_zero heq_mod)
    have hr : t₁.val % p = t₂.val % p := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at heq_r
    exact Fin.ext (by rw [← Nat.div_add_mod t₁.val p, ← Nat.div_add_mod t₂.val p, hq, hr])
  have hstep (t : Fin (p ^ 2)) :
      cycleDist (p ^ 2) (v t) (v (t + 1)) =
        if t.val % p = p - 1 then l.val + 1 else s.val + 1 := by
    have h1val : (1 : Fin (p ^ 2)).val = 1 := fin_val_one (by omega)
    have hq_lt : t.val / p < p := Nat.div_lt_of_lt_mul (by rw [← sq]; exact t.isLt)
    by_cases hr : t.val % p = p - 1
    · simp only [hr, ↓reduceIte]
      have hcdL (x y : Fin (p ^ 2)) (h : y - x = L) : cycleDist (p ^ 2) x y = l.val + 1 := by
        rw [cycleDist_def]
        have h2 : (x - y).val = p ^ 2 - (l.val + 1) := by
          rw [show x - y = -L by rw [← h]; abel]
          simp only [L, Fin.neg_def]; exact Nat.mod_eq_of_lt (by omega)
        rw [h, h2]; dsimp [L]; omega
      refine hcdL _ _ ?_
      have ht_val : t.val + 1 = (t.val / p + 1) * p := by
        have hdm : p * (t.val / p) + t.val % p = t.val := Nat.div_add_mod t.val p
        have hp1 : 1 ≤ p := hp.pos
        rw [hr] at hdm
        zify [hp1] at hdm ⊢
        linarith
      have hp1S : (p - 1) • S = -S := by
        have := add_nsmul S (p - 1) 1
        rw [show p - 1 + 1 = p by omega, hpS, one_nsmul] at this
        exact eq_neg_of_add_eq_zero_left this.symm
      by_cases hlast : t.val / p + 1 = p
      · have hnx : t + 1 = 0 := Fin.ext (by
          rw [Fin.val_add, h1val, ht_val, hlast, ← pow_two, Nat.mod_self, Fin.val_zero])
        have hv0 : v 0 = B p := by simp [v, B, hBp]
        have hBp' : B p = B (t.val / p + 1) := congrArg B hlast.symm
        rw [hnx, hv0, hBp', hB_succ]; dsimp [v]; rw [hr, hp1S]; split_ifs <;> abel
      · have hlt2 : t.val + 1 < p ^ 2 := by
          have hmul : (t.val / p + 1) * p < p * p :=
            Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
          have hp2eq : p ^ 2 = p * p := pow_two p
          omega
        have hnx_v : (t + 1).val = (t.val / p + 1) * p := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt2, ht_val]
        dsimp [v]; rw [hnx_v, Nat.mul_div_cancel _ hp.pos, Nat.mul_mod_left, hr, hp1S, hB_succ]
        simp only [zero_nsmul, neg_zero]; split_ifs <;> abel
    · simp only [hr, ↓reduceIte]
      have hr_lt : t.val % p < p - 1 := by have := Nat.mod_lt t.val hp.pos; omega
      have hlt2 : t.val + 1 < p ^ 2 := by
        have hdm := Nat.div_add_mod t.val p
        have hmul : p * (t.val / p) ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
        have hpow : p * (p - 1) + p = p ^ 2 := by
          zify [show 1 ≤ p by omega]; ring
        omega
      have hnx_v : (t + 1).val = p * (t.val / p) + (t.val % p + 1) := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt2]; linarith [Nat.div_add_mod t.val p]
      have hdiv : (t + 1).val / p = t.val / p := by
        rw [hnx_v, Nat.mul_add_div hp.pos,
          Nat.div_eq_zero_iff.mpr (Or.inr (show t.val % p + 1 < p by omega)), add_zero]
      have hmod : (t + 1).val % p = t.val % p + 1 := by
        rw [hnx_v, Nat.mul_add_mod, Nat.mod_eq_of_lt (show t.val % p + 1 < p by omega)]
      refine hcdS _ _ ?_; dsimp [v]; rw [hdiv, hmod, succ_nsmul]
      split_ifs
      · exact Or.inr (by abel)
      · exact Or.inl (by abel)
  have hsl_ne : s ≠ l := fun heq ↦ by rw [heq, hcl] at hgs; omega
  have hcard_l : (Finset.univ.filter fun t : Fin (p ^ 2) ↦ t.val % p = p - 1).card = p := by
    have hpow : (p - 1) * p + p = p ^ 2 := by zify [show 1 ≤ p by omega]; ring
    let f : Fin p → Fin (p ^ 2) := fun q ↦ ⟨q.val * p + (p - 1), by
      have hmul : q.val * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      omega⟩
    have hf : Finset.univ.image f =
        Finset.univ.filter fun t : Fin (p ^ 2) ↦ t.val % p = p - 1 := by
      ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
      exact ⟨fun ⟨q, hq⟩ ↦ by rw [← hq]; dsimp; rw [Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)],
        fun ht ↦ ⟨⟨t.val / p, Nat.div_lt_of_lt_mul (by rw [← sq]; exact t.isLt)⟩,
          Fin.ext (by dsimp; linarith [Nat.div_add_mod t.val p])⟩⟩
    rw [← hf, Finset.card_image_of_injective _ fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; dsimp [f] at this; nlinarith), Finset.card_univ,
      Fintype.card_fin]
  have htup : (fun j ↦ (tupleCycleEdgeVec v j : ℝ)) =
      ((p ^ 2 - p : ℕ) : ℝ) • Pi.single s 1 + (p : ℝ) • Pi.single l 1 := by
    ext j
    simp only [tupleCycleEdgeVec, hstep, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    have hsl_val : s.val ≠ l.val := fun e ↦ hsl_ne (Fin.ext e)
    by_cases hjl : j = l
    · subst hjl
      have hf : (Finset.univ.filter fun t : Fin (p ^ 2) ↦
          (if t.val % p = p - 1 then j.val + 1 else s.val + 1) = j.val + 1) =
          Finset.univ.filter fun t : Fin (p ^ 2) ↦ t.val % p = p - 1 := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ht : t.val % p = p - 1 <;> simp [ht, hsl_val]
      rw [hf, hcard_l]; simp [hsl_ne.symm]
    · by_cases hjs : j = s
      · subst hjs
        have hls_val : l.val ≠ j.val := hsl_val.symm
        have hf : (Finset.univ.filter fun t : Fin (p ^ 2) ↦
            (if t.val % p = p - 1 then l.val + 1 else j.val + 1) = j.val + 1) =
            (Finset.univ.filter fun t : Fin (p ^ 2) ↦ t.val % p = p - 1)ᶜ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
          by_cases ht : t.val % p = p - 1 <;> simp [ht, hls_val]
        rw [hf, Finset.card_compl, Fintype.card_fin, hcard_l]; simp [hsl_ne]
      · have hjl_val : l.val ≠ j.val := fun e ↦ hjl (Fin.ext e).symm
        have hjs_val : s.val ≠ j.val := fun e ↦ hjs (Fin.ext e).symm
        have hf : (Finset.univ.filter fun t : Fin (p ^ 2) ↦
            (if t.val % p = p - 1 then l.val + 1 else s.val + 1) = j.val + 1) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
          by_cases ht : t.val % p = p - 1 <;> simp [ht, hjl_val, hjs_val]
        rw [hf]; simp [hjl, hjs]
  rw [← htup]
  exact mem_elCycleGenerators_of_injective_tuple hn3 v hv_inj

private lemma dvd_iff_gcd_eq_p_of_prime_sq {p : ℕ} (hp : Nat.Prime p) (i : Fin (p ^ 2 / 2)) :
    p ∣ i.val + 1 ↔ Nat.gcd (i.val + 1) (p ^ 2) = p := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h2 : 2 * (i.val + 1) ≤ p ^ 2 := by have := i.isLt; omega
    have hm_lt : m < p := by nlinarith [hp.two_le]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm
    have hcop : Nat.Coprime m p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm_pos hm_lt)).symm
    rw [hm, sq, Nat.gcd_mul_left, hcop, mul_one]
  · have hdvd : Nat.gcd (i.val + 1) (p ^ 2) ∣ i.val + 1 := Nat.gcd_dvd_left _ _
    rw [h] at hdvd; exact hdvd

private lemma not_dvd_iff_coprime_prime_sq {p : ℕ} (hp : Nat.Prime p) (i : Fin (p ^ 2 / 2)) :
    ¬ p ∣ i.val + 1 ↔ Nat.Coprime (i.val + 1) (p ^ 2) :=
  ⟨fun h ↦ hp.coprime_pow_of_not_dvd h,
    fun h hdvd ↦ hp.not_dvd_one (by rw [← h]; exact Nat.dvd_gcd hdvd (dvd_pow_self p (by decide)))⟩

/-- Every cycle generator of `EL(p ^ 2)` is a convex combination of Type 1 and Type 2 generators. -/
theorem elCycleGenerators_prime_sq_subset_convexHull {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    elCycleGenerators (p ^ 2) ⊆
      convexHull ℝ (primeSqType1Generators p ∪ primeSqType2Generators p) := by
  classical
  intro x hx
  obtain ⟨hnn, hsum⟩ := nonneg_and_sum_eq_of_mem_elCycleGenerators hx
  let M : Finset (Fin (p ^ 2 / 2)) := Finset.univ.filter fun i ↦ p ∣ i.val + 1
  let C : Finset (Fin (p ^ 2 / 2)) := Finset.univ.filter fun i ↦ ¬ p ∣ i.val + 1
  let SM : ℝ := ∑ s ∈ M, x s
  let SC : ℝ := ∑ l ∈ C, x l
  have hSMC : SM + SC = ((p ^ 2 : ℕ) : ℝ) := by
    dsimp [SM, SC]
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p ^ 2 / 2) ↦ p ∣ i.val + 1),
      hsum]
  have hSM_le : SM ≤ ((p ^ 2 - p : ℕ) : ℝ) :=
    sum_dvd_le_of_mem_edgeLengthPolytope (by omega) (dvd_pow_self p (by decide))
      (elCycleGenerators_subset_edgeLengthPolytope (p ^ 2) hx)
  have hp2_ge : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp2p_pos : (0 : ℝ) < (p ^ 2 - p : ℕ) := by
    rw [Nat.cast_sub hp2_ge, Nat.cast_pow]; nlinarith
  have hSC_pos : 0 < SC := by
    have : (p : ℝ) ≤ SC := by rw [Nat.cast_sub hp2_ge] at hSM_le; linarith
    linarith
  let D : ℝ := ((p ^ 2 - p : ℕ) : ℝ)
  let β : ℝ := 1 - SM / D
  have hβ_nn : 0 ≤ β := sub_nonneg.mpr ((div_le_one hp2p_pos).mpr hSM_le)
  let idx := (Fin (p ^ 2 / 2) × Fin (p ^ 2 / 2)) ⊕ Fin (p ^ 2 / 2)
  let T : Finset idx := (M ×ˢ C).map Function.Embedding.inl ∪ C.map Function.Embedding.inr
  let w : idx → ℝ := Sum.elim (fun sl ↦ (x sl.1 / D) * (x sl.2 / SC)) (fun l ↦ β * (x l / SC))
  let z : idx → Fin (p ^ 2 / 2) → ℝ := Sum.elim
    (fun sl ↦ D • Pi.single sl.1 1 + (p : ℝ) • Pi.single sl.2 1)
    (fun l ↦ (p ^ 2 : ℝ) • Pi.single l 1)
  have hdisj : Disjoint ((M ×ˢ C).map Function.Embedding.inl) (C.map Function.Embedding.inr) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
  have hw_sum : ∑ t ∈ T, w t = 1 := by
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, w, Sum.elim_inl,
      Sum.elim_inr]
    have hs1 : (∑ sl ∈ M ×ˢ C, (x sl.1 / D) * (x sl.2 / SC)) = SM / D := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_div, show ∑ l ∈ C, x l = SC from rfl,
        div_self hSC_pos.ne', mul_one, ← Finset.sum_div, show ∑ s ∈ M, x s = SM from rfl]
    have hs2 : (∑ l ∈ C, β * (x l / SC)) = β := by
      rw [← Finset.mul_sum, ← Finset.sum_div, show ∑ l ∈ C, x l = SC from rfl,
        div_self hSC_pos.ne', mul_one]
    rw [hs1, hs2]; dsimp [β]; ring
  have hcm := T.centerMass_mem_convexHull (s := primeSqType1Generators p ∪ primeSqType2Generators p)
    (w := w) (z := z)
    (fun t _ ↦ by
      rcases t with ⟨s, l⟩ | l
      · exact mul_nonneg (div_nonneg (hnn s) hp2p_pos.le) (div_nonneg (hnn l) hSC_pos.le)
      · exact mul_nonneg hβ_nn (div_nonneg (hnn l) hSC_pos.le))
    (by rw [hw_sum]; norm_num)
    (fun t ht ↦ by
      rw [Finset.mem_union, Finset.mem_map, Finset.mem_map] at ht
      rcases ht with ⟨⟨s, l⟩, hsl, rfl⟩ | ⟨l, hl, rfl⟩
      · obtain ⟨hs, hl⟩ := Finset.mem_product.mp hsl
        exact Or.inr <| mem_primeSqType2Generators_iff.mpr
          ⟨s, l, (dvd_iff_gcd_eq_p_of_prime_sq hp s).mp (Finset.mem_filter.mp hs).2,
            (not_dvd_iff_coprime_prime_sq hp l).mp (Finset.mem_filter.mp hl).2, rfl⟩
      · exact Or.inl <| mem_primeSqType1Generators_iff.mpr
          ⟨l, (not_dvd_iff_coprime_prime_sq hp l).mp (Finset.mem_filter.mp hl).2, rfl⟩)
  have heq : T.centerMass w z = x := by
    rw [Finset.centerMass, hw_sum, inv_one, one_smul, Finset.sum_union hdisj, Finset.sum_map,
      Finset.sum_map]
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply, w, z, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    by_cases hi : p ∣ i.val + 1
    · have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have h2z : (∑ l ∈ C, β * (x l / SC) * ((p ^ 2 : ℝ) * if i = l then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hil : i ≠ l := fun h ↦ (Finset.mem_filter.mp hl).2 (h ▸ hi)
          simp [hil]
      rw [h2z, add_zero, Finset.sum_product]
      have h1 : ∀ s ∈ M, (∑ l ∈ C, (x s / D) * (x l / SC) *
          (D * (if i = s then 1 else 0) + (p : ℝ) * (if i = l then 1 else 0))) =
          if s = i then x i else 0 := fun s _ ↦ by
        have hinner : ∀ l ∈ C, (D * (if i = s then 1 else 0) + (p : ℝ) * (if i = l then 1 else 0)) =
            D * (if i = s then 1 else 0) := fun l hl ↦ by
          have hil : i ≠ l := fun h ↦ (Finset.mem_filter.mp hl).2 (h ▸ hi)
          simp [hil]
        rw [Finset.sum_congr rfl fun l hl ↦ by rw [hinner l hl]]
        by_cases hsi : s = i
        · subst hsi
          simp only [↓reduceIte, mul_one]
          rw [show (∑ l ∈ C, (x s / D) * (x l / SC) * D) =
              ((x s / D) * D) * (∑ l ∈ C, x l / SC) from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring]
          rw [← Finset.sum_div, show ∑ l ∈ C, x l = SC from rfl, div_self hSC_pos.ne', mul_one,
            div_mul_cancel₀ _ hp2p_pos.ne']
        · simp [Ne.symm hsi, hsi]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' M i,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hiM)]
    · have hiC : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have h2 : (∑ l ∈ C, β * (x l / SC) * ((p ^ 2 : ℝ) * if i = l then 1 else 0)) =
          β * (x i / SC) * (p ^ 2 : ℝ) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro hnot; exact False.elim (hnot hiC)
      rw [h2, Finset.sum_product]
      have h1 : ∀ s ∈ M, (∑ l ∈ C, (x s / D) * (x l / SC) *
          (D * (if i = s then 1 else 0) + (p : ℝ) * (if i = l then 1 else 0))) =
          (x s / D) * (x i / SC) * (p : ℝ) := fun s hs ↦ by
        have his : i ≠ s := fun h ↦ hi (h ▸ (Finset.mem_filter.mp hs).2)
        rw [Finset.sum_eq_single i]
        · simp [his]
        · intro l _ hli; simp [his, Ne.symm hli]
        · intro hnot; exact False.elim (hnot hiC)
      rw [Finset.sum_congr rfl h1]
      have hsumM : (∑ s ∈ M, (x s / D) * (x i / SC) * (p : ℝ)) =
          (SM / D) * (x i / SC) * (p : ℝ) := by
        have : (∑ s ∈ M, (x s / D) * (x i / SC) * (p : ℝ)) =
            ((x i / SC) * (p : ℝ)) * (∑ s ∈ M, x s / D) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
        rw [this, ← Finset.sum_div, show ∑ s ∈ M, x s = SM from rfl]; ring
      rw [hsumM]
      have hrew : (SM / D) * (x i / SC) * (p : ℝ) + β * (x i / SC) * (p : ℝ) ^ 2 =
          x i * (((SM / D) * (p : ℝ) + β * (p : ℝ) ^ 2) / SC) := by ring
      rw [hrew]
      have hp_sub : D = (p : ℝ) ^ 2 - (p : ℝ) := by
        dsimp [D]; rw [Nat.cast_sub hp2_ge, Nat.cast_pow]
      have hnum : (SM / D) * (p : ℝ) + β * (p : ℝ) ^ 2 = SC := by
        dsimp [β]; rw [hp_sub]; rw [Nat.cast_pow] at hSMC
        have hne : (p : ℝ) ^ 2 - (p : ℝ) ≠ 0 := by rw [← hp_sub]; exact hp2p_pos.ne'
        calc (SM / ((p : ℝ) ^ 2 - (p : ℝ))) * (p : ℝ) +
              (1 - SM / ((p : ℝ) ^ 2 - (p : ℝ))) * (p : ℝ) ^ 2
            = (p : ℝ) ^ 2 - SM * (((p : ℝ) ^ 2 - (p : ℝ)) / ((p : ℝ) ^ 2 - (p : ℝ))) := by
              field_simp [hne]; ring
          _ = (p : ℝ) ^ 2 - SM := by rw [div_self hne, mul_one]
          _ = SC := by linarith
      rw [hnum, div_self hSC_pos.ne', mul_one]
  rwa [← heq]

/-- For a prime `p ≥ 3`, `EL(p ^ 2)` is the convex hull of Type 1 and Type 2 generators. -/
theorem edgeLengthPolytope_prime_sq_eq_convexHull {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    edgeLengthPolytope (p ^ 2) =
      convexHull ℝ (primeSqType1Generators p ∪ primeSqType2Generators p) := by
  rw [edgeLengthPolytope_eq_convexHull]
  exact Set.Subset.antisymm
    (convexHull_min (elCycleGenerators_prime_sq_subset_convexHull hp hp3) (convex_convexHull ℝ _))
    (convexHull_mono (Set.union_subset (primeSqType1Generators_subset_elCycleGenerators hp3)
      (primeSqType2Generators_subset_elCycleGenerators hp hp3)))

/-- For a prime `p ≥ 3`, the extreme points of `EL(p ^ 2)` are precisely the union of Type 1 and
Type 2 generators. -/
theorem extremePoints_edgeLengthPolytope_of_prime_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (edgeLengthPolytope (p ^ 2)).extremePoints ℝ =
      primeSqType1Generators p ∪ primeSqType2Generators p := by
  classical
  refine Set.Subset.antisymm
    (edgeLengthPolytope_prime_sq_eq_convexHull hp hp3 ▸ extremePoints_convexHull_subset) ?_
  rintro v (hv1 | hv2)
  · have hv_gen := primeSqType1Generators_subset_elCycleGenerators hp3 hv1
    rw [mem_primeSqType1Generators_iff] at hv1
    obtain ⟨l, _, rfl⟩ := hv1
    refine mem_extremePoints_edgeLengthPolytope_of_strict_min hv_gen
      (fun i ↦ if i = l then 0 else 1) fun y hy hne ↦ ?_
    obtain ⟨hnn, hsum⟩ := nonneg_and_sum_eq_of_mem_elCycleGenerators hy
    have hv_cost : (∑ i : Fin (p ^ 2 / 2), (if i = l then (0 : ℝ) else 1) *
        (((p : ℝ) ^ 2) • Pi.single l (1 : ℝ)) i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by by_cases hil : i = l <;> simp [hil]
    have hy_cost : (∑ i : Fin (p ^ 2 / 2), (if i = l then (0 : ℝ) else 1) * y i) =
        ∑ i ∈ Finset.univ.erase l, y i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      simp only [↓reduceIte, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hv_cost, hy_cost]
    by_contra hle; push Not at hle
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp
      (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hnn i))
    have hyl : y l = (p : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), Finset.sum_eq_zero hall, add_zero,
        Nat.cast_pow] at hsum; exact hsum
    apply hne; ext i
    by_cases hil : i = l
    · subst hil; simp [hyl]
    · simp [hil, hall i (Finset.mem_erase.mpr ⟨hil, Finset.mem_univ i⟩)]
  · have hv_gen := primeSqType2Generators_subset_elCycleGenerators hp hp3 hv2
    rw [mem_primeSqType2Generators_iff] at hv2
    obtain ⟨s, l, hgs, hcl, rfl⟩ := hv2
    have hsl : s ≠ l := fun h ↦ by rw [h, hcl] at hgs; omega
    let v₀ : Fin (p ^ 2 / 2) → ℝ :=
      ((p ^ 2 - p : ℕ) : ℝ) • Pi.single s 1 + (p : ℝ) • Pi.single l 1
    let c : Fin (p ^ 2 / 2) → ℝ := fun i ↦ if i = s then 0 else if i = l then 1 else 2
    refine mem_extremePoints_edgeLengthPolytope_of_strict_min hv_gen c fun y hy hne ↦ ?_
    obtain ⟨hnn, hsum⟩ := nonneg_and_sum_eq_of_mem_elCycleGenerators hy
    have hp2_ge : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
    have hys_le : y s ≤ ((p ^ 2 - p : ℕ) : ℝ) :=
      le_trans (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ s, (dvd_iff_gcd_eq_p_of_prime_sq hp s).mpr hgs⟩))
        (sum_dvd_le_of_mem_edgeLengthPolytope (by omega) (dvd_pow_self p (by decide))
          (elCycleGenerators_subset_edgeLengthPolytope (p ^ 2) hy))
    let R : Finset (Fin (p ^ 2 / 2)) := (Finset.univ.erase s).erase l
    have hv_cost : (∑ i : Fin (p ^ 2 / 2), c i * v₀ i) = p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsl.symm, Finset.mem_univ l⟩)]
      have hz : ∑ i ∈ R, c i * v₀ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        obtain ⟨hil, his⟩ := Finset.mem_erase.mp hi
        obtain ⟨his, _⟩ := Finset.mem_erase.mp his
        simp [v₀, Ne.symm hil, Ne.symm his]
      rw [hz]; simp [c, v₀, hsl, hsl.symm]
    have hy_sum : y s + y l + ∑ i ∈ R, y i = ((p ^ 2 : ℕ) : ℝ) := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsl.symm, Finset.mem_univ l⟩)]; ring
    have hy_cost : (∑ i : Fin (p ^ 2 / 2), c i * y i) = y l + 2 * ∑ i ∈ R, y i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsl.symm, Finset.mem_univ l⟩)]
      have hR : ∑ i ∈ R, c i * y i = 2 * ∑ i ∈ R, y i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hil, his⟩ := Finset.mem_erase.mp hi
        obtain ⟨his, _⟩ := Finset.mem_erase.mp his
        simp [c, hil, his]
      rw [hR]; simp [c, hsl.symm]
    change ∑ i, c i * v₀ i < ∑ i, c i * y i
    rw [hv_cost, hy_cost]
    have hR_nn : 0 ≤ ∑ i ∈ R, y i := Finset.sum_nonneg fun i _ ↦ hnn i
    have hcast : ((p ^ 2 - p : ℕ) : ℝ) = ((p ^ 2 : ℕ) : ℝ) - (p : ℝ) := Nat.cast_sub hp2_ge
    by_contra hle; push Not at hle
    have hys_eq : y s = ((p ^ 2 - p : ℕ) : ℝ) := by linarith
    have hR_zero : ∑ i ∈ R, y i = 0 := by linarith
    have hyl_eq : y l = (p : ℝ) := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hR_zero
    apply hne; ext i
    by_cases his : i = s
    · subst his; simp [hys_eq, hsl]
    · by_cases hil : i = l
      · subst hil; simp [hyl_eq, hsl]
      · simp [Ne.symm his, Ne.symm hil,
          hall i (Finset.mem_erase.mpr ⟨hil, Finset.mem_erase.mpr ⟨his, Finset.mem_univ i⟩⟩)]

/-- For a prime `p ≥ 3`, `EL(p ^ 2)` has `(p ^ 3 - p) / 4` vertices. -/
theorem ncard_extremePoints_edgeLengthPolytope_of_prime_sq {p : ℕ} (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) :
    ((edgeLengthPolytope (p ^ 2)).extremePoints ℝ).ncard = (p ^ 3 - p) / 4 := by
  classical
  rw [extremePoints_edgeLengthPolytope_of_prime_sq hp hp3]
  let M : Finset (Fin (p ^ 2 / 2)) := Finset.univ.filter fun s ↦ p ∣ s.val + 1
  let C : Finset (Fin (p ^ 2 / 2)) := Finset.univ.filter fun l ↦ ¬ p ∣ l.val + 1
  let f1 : Fin (p ^ 2 / 2) → Fin (p ^ 2 / 2) → ℝ := fun l ↦ (p ^ 2 : ℝ) • Pi.single l 1
  let f2 : Fin (p ^ 2 / 2) × Fin (p ^ 2 / 2) → Fin (p ^ 2 / 2) → ℝ :=
    fun sl ↦ ((p ^ 2 - p : ℕ) : ℝ) • Pi.single sl.1 1 + (p : ℝ) • Pi.single sl.2 1
  have h1_eq : primeSqType1Generators p = (C.image f1 : Set _) := by
    ext x; simp only [mem_primeSqType1Generators_iff, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and,
      not_dvd_iff_coprime_prime_sq hp, f1]
    exact ⟨fun ⟨l, hc, hx⟩ ↦ ⟨l, hc, hx.symm⟩, fun ⟨l, hc, hx⟩ ↦ ⟨l, hc, hx.symm⟩⟩
  have h2_eq : primeSqType2Generators p = ((M ×ˢ C).image f2 : Set _) := by
    ext x; simp only [mem_primeSqType2Generators_iff, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, Finset.mem_product, M, C, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists, f2]
    exact ⟨fun ⟨s, l, hs, hl, hx⟩ ↦ ⟨s, l, ⟨(dvd_iff_gcd_eq_p_of_prime_sq hp s).mpr hs,
        (not_dvd_iff_coprime_prime_sq hp l).mpr hl⟩, hx.symm⟩,
      fun ⟨s, l, ⟨hs, hl⟩, hx⟩ ↦ ⟨s, l, (dvd_iff_gcd_eq_p_of_prime_sq hp s).mp hs,
        (not_dvd_iff_coprime_prime_sq hp l).mp hl, hx.symm⟩⟩
  rw [h1_eq, h2_eq, ← Finset.coe_union, Set.ncard_coe_finset]
  have hp_ge3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp2_gt : (p : ℝ) < ((p ^ 2 - p : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_self_pow (by decide) p), Nat.cast_pow]; nlinarith
  have hdisj : Disjoint (C.image f1) ((M ×ˢ C).image f2) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨l₀, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨⟨s, l⟩, hsl, heq⟩ := Finset.mem_image.mp hx2
      obtain ⟨hs, hl⟩ := Finset.mem_product.mp hsl
      have hsl_ne : s ≠ l := fun h ↦ (Finset.mem_filter.mp hl).2 (h ▸ (Finset.mem_filter.mp hs).2)
      have hval := congrFun heq l₀
      simp only [f1, f2, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ↓reduceIte,
        mul_one] at hval
      have hp2_cast : ((p ^ 2 - p : ℕ) : ℝ) < (p : ℝ) ^ 2 := by
        rw [Nat.cast_sub (Nat.le_self_pow (by decide) p), Nat.cast_pow]; linarith
      by_cases hs0 : l₀ = s
      · subst hs0; simp [hsl_ne] at hval; linarith
      · split_ifs at hval <;> nlinarith
  have hf1_inj : Set.InjOn f1 C := fun l₁ _ l₂ _ h ↦ by
    by_contra hne
    have hv := congrFun h l₁
    simp only [f1, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ↓reduceIte, mul_one,
      ite_eq_right_iff.mpr fun e ↦ False.elim (hne e), mul_zero] at hv
    nlinarith
  have hf2_inj : Set.InjOn f2 ↑(M ×ˢ C) := by
    rintro ⟨s₁, l₁⟩ h1 ⟨s₂, l₂⟩ h2 h
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe] at h1 h2
    obtain ⟨hs1, hl1⟩ := h1
    obtain ⟨hs2, hl2⟩ := h2
    have hne1 : s₁ ≠ l₁ := fun e ↦ (Finset.mem_filter.mp hl1).2 (e ▸ (Finset.mem_filter.mp hs1).2)
    have hs_eq : s₁ = s₂ := by
      by_contra hss
      have hv := congrFun h s₁
      simp only [f2, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ↓reduceIte,
        mul_one, ite_eq_right_iff.mpr fun e ↦ False.elim (hne1 e), mul_zero, add_zero,
        ite_eq_right_iff.mpr fun e ↦ False.elim (hss e), zero_add] at hv
      split_ifs at hv <;> linarith
    subst hs_eq
    have hl_eq : l₁ = l₂ := by
      by_contra hll
      have hv := congrFun h l₁
      have hne1' : l₁ ≠ s₁ := hne1.symm
      simp only [f2, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ↓reduceIte,
        mul_one, hne1', hll, mul_zero] at hv
      linarith
    subst hl_eq; rfl
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf1_inj,
    Finset.card_image_of_injOn hf2_inj, Finset.card_product]
  obtain ⟨m, rfl⟩ : Odd p := hp.odd_of_ne_two (by omega)
  have hsq : (2 * m + 1) ^ 2 / 2 = 2 * m ^ 2 + 2 * m := by
    have : (2 * m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by ring
    omega
  have hm1 : 1 ≤ m := by omega
  have hM_card : M.card = m := by
    let g : Fin m → Fin ((2 * m + 1) ^ 2 / 2) := fun j ↦
      ⟨(j.val + 1) * (2 * m + 1) - 1, by
        have hjle : j.val + 1 ≤ m := j.isLt
        have hmul : (j.val + 1) * (2 * m + 1) ≤ m * (2 * m + 1) :=
          Nat.mul_le_mul_right _ hjle
        have hle2 : m * (2 * m + 1) ≤ 2 * m ^ 2 + 2 * m := by nlinarith
        rw [hsq]; omega⟩
    have hg : Finset.univ.image g = M := by
      ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, M, Finset.mem_filter, g]
      refine ⟨fun ⟨j, hj⟩ ↦ by
        rw [← hj]; dsimp
        have h1 : 1 ≤ (j.val + 1) * (2 * m + 1) := Nat.mul_pos (by omega) (by omega)
        refine ⟨j.val + 1, ?_⟩
        rw [Nat.sub_add_cancel h1, Nat.mul_comm], ?_⟩
      rintro ⟨q, hq⟩
      have hs_lt : s.val < 2 * m ^ 2 + 2 * m := by rw [← hsq]; exact s.isLt
      have hq_pos : 1 ≤ q := by by_contra h0; simp [show q = 0 by omega] at hq
      have hq_le : q ≤ m := by nlinarith
      refine ⟨⟨q - 1, by omega⟩, Fin.ext ?_⟩
      dsimp; rw [show q - 1 + 1 = q by omega, mul_comm, ← hq, Nat.add_sub_cancel]
    rw [← hg, Finset.card_image_of_injective _ fun a b hab ↦ Fin.ext (by
      have hval := congrArg Fin.val hab; dsimp [g] at hval
      have ha1 : 1 ≤ (a.val + 1) * (2 * m + 1) := Nat.mul_pos (by omega) (by omega)
      have hb1 : 1 ≤ (b.val + 1) * (2 * m + 1) := Nat.mul_pos (by omega) (by omega)
      have hmul : (a.val + 1) * (2 * m + 1) = (b.val + 1) * (2 * m + 1) := by omega
      have hadd := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * m + 1) hmul
      omega), Finset.card_univ, Fintype.card_fin]
  have hMC : M.card + C.card = 2 * m ^ 2 + 2 * m := by
    rw [← hsq]
    simpa [M, C] using Finset.card_filter_add_card_filter_not
      (fun i : Fin ((2 * m + 1) ^ 2 / 2) ↦ (2 * m + 1) ∣ i.val + 1) (s := Finset.univ)
  have hcube : ((2 * m + 1) ^ 3 - (2 * m + 1)) / 4 = 2 * m ^ 3 + 3 * m ^ 2 + m := by
    have : (2 * m + 1) ^ 3 - (2 * m + 1) = 4 * (2 * m ^ 3 + 3 * m ^ 2 + m) := by
      zify [show 2 * m + 1 ≤ (2 * m + 1) ^ 3 by nlinarith]; ring
    omega
  have hC : C.card = 2 * m ^ 2 + m := by omega
  rw [hM_card, hC, hcube]; ring

end PrimeSquarePolytope

end Papers.arxiv_2506_10758
