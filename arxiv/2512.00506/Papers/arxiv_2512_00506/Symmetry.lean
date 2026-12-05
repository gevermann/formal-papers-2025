module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Expected Cost of Greedy Online Facility Assignment on Regular Polygons
   (v3)", arXiv:2512.00506, https://arxiv.org/abs/2512.00506. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2512_00506.Model
public import Papers.arxiv_2512_00506.Piecewise
public import Papers.arxiv_2512_00506.Process
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dihedral Symmetry Reduction, State Canonicalization, and Algorithm 1

This module formalizes Section 5 (`sec:symmetry`, `sec:dihedral`, `sec:canon`) and Algorithm 1
(`alg:small_dp` in Section 6.1) of Riad, Rahat, and Hasan,
*Expected Cost of Greedy Online Facility Assignment on Regular Polygons* (`arXiv:2512.00506`).

We realize the dihedral group action `DihedralGroup n →* (SimpleGraph.cycleGraph n).Aut` on
polygon vertices and occupancy states, prove Lemma 1 (`lem:dihedral_invariance`), formalize the
bitmask-minimizing orbit representative `canonState`, and prove exact correctness of the
symmetry-reduced dynamic program (`alg:small_dp`).

## Main definitions

- `dihedralCycleIso`, `dihedralActVertex`, `dihedralActState`: action of `DihedralGroup n` on
  `SimpleGraph.cycleGraph n`, vertices, and occupancy states.
- `edgeAction`, `orientPos`: induced action on edges `Fin n` and edge position `t ∈ [0, 1]`
  (preserving `t` under rotations and reversing `t ↦ 1 - t` under reflections).
- `bitmask`, `dihedralOrbit`, `canonState`, `canonicalStates`: bitmask encoding and canonical
  orbit representatives (`sec:canon`).
- `symmetryReducedDP`: symmetry-reduced bottom-up DP with exact deterministic integration
  (`alg:small_dp`).

## Main results

- `valueFn_dihedral_invariant`: Lemma 1 (`lem:dihedral_invariance`): `V(g(S)) = V(S)`.
- `bitmask_injective`: injectivity of binary subset encoding on `Finset (Fin n)`.
- `canonState_dihedralActState`, `canonState_eq_iff`, `valueFn_canonState`: orbit invariance of
  canonicalization and `V(S) = V(canon(S))`.
- `two_pow_le_two_mul_mul_card_canonicalStates`: orbit-count lower bound `2^n ≤ 2n |orbits|`.
- `symmetryReducedDP_eq_valueFn`, `symmetryReducedDP_empty_eq_valueFn`: exact correctness of
  Algorithm 1 (`alg:small_dp`).
-/

public section

namespace Papers.arxiv_2512_00506

open Finset MeasureTheory

/-! ### Dihedral group action on vertices, edges, and states (`sec:dihedral`) -/

private lemma fin_eq_of_zmod_eq {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (h : (u.val : ZMod n) = (v.val : ZMod n)) : u = v := by
  have : NeZero n := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] at hv
  exact Fin.ext hv

private lemma cycleGraph_adj_iff_zmod {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      (u.val : ZMod n) - (v.val : ZMod n) = 1 ∨ (v.val : ZMod n) - (u.val : ZMod n) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hsub : ∀ a b : Fin n, (a - b).val = 1 ↔ (a.val : ZMod n) - (b.val : ZMod n) = 1 := by
    intro a b
    have hcast : ((a - b).val : ZMod n) = (a.val : ZMod n) - (b.val : ZMod n) := by
      rw [Fin.val_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub b.isLt.le, ZMod.natCast_self]
      ring
    constructor
    · intro h
      rw [← hcast, h, Nat.cast_one]
    · intro h
      rw [← hcast] at h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (a - b).isLt] at hv
      have h1 : (1 : ZMod n).val = 1 := by
        have : ((1 : ℕ) : ZMod n).val = 1 := ZMod.val_natCast_of_lt (by omega)
        simpa using this
      rw [h1] at hv
      exact hv
  rw [SimpleGraph.cycleGraph_adj', hsub u v, hsub v u]

private def cycleRotAut {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n :=
  let _ : NeZero n := ⟨by omega⟩
  { toFun := fun v ↦ ⟨((v.val : ZMod n) - a).val, ZMod.val_lt _⟩
    invFun := fun v ↦ ⟨((v.val : ZMod n) + a).val, ZMod.val_lt _⟩
    left_inv := fun v ↦ by
      apply fin_eq_of_zmod_eq hn
      simp
    right_inv := fun v ↦ by
      apply fin_eq_of_zmod_eq hn
      simp
    map_rel_iff' := fun {u v} ↦ by
      simp only [Equiv.coe_fn_mk, cycleGraph_adj_iff_zmod hn, ZMod.natCast_zmod_val,
        sub_sub_sub_cancel_right] }

private def cycleReflAut {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n :=
  let _ : NeZero n := ⟨by omega⟩
  { toFun := fun v ↦ ⟨(a - (v.val : ZMod n)).val, ZMod.val_lt _⟩
    invFun := fun v ↦ ⟨(a - (v.val : ZMod n)).val, ZMod.val_lt _⟩
    left_inv := fun v ↦ by
      apply fin_eq_of_zmod_eq hn
      simp
    right_inv := fun v ↦ by
      apply fin_eq_of_zmod_eq hn
      simp
    map_rel_iff' := fun {u v} ↦ by
      simp only [Equiv.coe_fn_mk, cycleGraph_adj_iff_zmod hn, ZMod.natCast_zmod_val,
        sub_sub_sub_cancel_left]
      exact or_comm }

/-- Canonical cycle-graph automorphism realized by `g ∈ DihedralGroup n` (`3 ≤ n`): rotations
act by `x ↦ x - a` and reflections act by `x ↦ a - x` in `ZMod n` coordinates. -/
def dihedralCycleIso {n : ℕ} (hn : 3 ≤ n) :
    DihedralGroup n → (SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n)
  | .r a => cycleRotAut hn a
  | .sr a => cycleReflAut hn a

/-- Action of `g ∈ DihedralGroup n` on a vertex `v ∈ Fin n`. -/
def dihedralActVertex {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (v : Fin n) : Fin n :=
  dihedralCycleIso hn g v

/-- Action of `g ∈ DihedralGroup n` on an occupancy state `S ⊆ V` via `g(S) = {g(v) : v ∈ S}`. -/
def dihedralActState {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  S.image (dihedralActVertex hn g)

/-- Image characterization of `dihedralActState`. -/
theorem dihedralActState_eq_image {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (S : Finset (Fin n)) :
    dihedralActState hn g S = S.image (dihedralActVertex hn g) := by
  unfold dihedralActState; rfl

/-- `ZMod n` coordinate formula for rotations. -/
theorem coe_dihedralActVertex_r {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    ((dihedralActVertex hn (.r a) v).val : ZMod n) = (v.val : ZMod n) - a := by
  have : NeZero n := ⟨by omega⟩
  change (((v.val : ZMod n) - a).val : ZMod n) = (v.val : ZMod n) - a
  exact ZMod.natCast_zmod_val _

/-- `ZMod n` coordinate formula for reflections. -/
theorem coe_dihedralActVertex_sr {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    ((dihedralActVertex hn (.sr a) v).val : ZMod n) = a - (v.val : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  change ((a - (v.val : ZMod n)).val : ZMod n) = a - (v.val : ZMod n)
  exact ZMod.natCast_zmod_val _

/-- The identity element fixes every vertex. -/
@[simp]
theorem dihedralActVertex_one {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    dihedralActVertex hn 1 v = v := by
  apply fin_eq_of_zmod_eq hn
  rw [DihedralGroup.one_def, coe_dihedralActVertex_r, sub_zero]

/-- Multiplicativity of the dihedral vertex action. -/
theorem dihedralActVertex_mul {n : ℕ} (hn : 3 ≤ n) (g h : DihedralGroup n) (v : Fin n) :
    dihedralActVertex hn (g * h) v = dihedralActVertex hn g (dihedralActVertex hn h v) := by
  apply fin_eq_of_zmod_eq hn
  rcases g with a | a <;> rcases h with b | b
  · rw [DihedralGroup.r_mul_r, coe_dihedralActVertex_r, coe_dihedralActVertex_r,
      coe_dihedralActVertex_r]
    ring
  · rw [DihedralGroup.r_mul_sr, coe_dihedralActVertex_sr, coe_dihedralActVertex_r,
      coe_dihedralActVertex_sr]
    ring
  · rw [DihedralGroup.sr_mul_r, coe_dihedralActVertex_sr, coe_dihedralActVertex_sr,
      coe_dihedralActVertex_r]
    ring
  · rw [DihedralGroup.sr_mul_sr, coe_dihedralActVertex_r, coe_dihedralActVertex_sr,
      coe_dihedralActVertex_sr]
    ring

/-- `dihedralActVertex hn g` is bijective on `Fin n`. -/
theorem dihedralActVertex_bijective {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) :
    Function.Bijective (dihedralActVertex hn g) :=
  (dihedralCycleIso hn g).bijective

/-- `dihedralActVertex hn g` is injective on `Fin n`. -/
theorem dihedralActVertex_injective {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) :
    Function.Injective (dihedralActVertex hn g) :=
  (dihedralActVertex_bijective hn g).injective

/-- Left-inverse cancellation for `dihedralActVertex`. -/
@[simp]
theorem dihedralActVertex_inv_left {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (v : Fin n) :
    dihedralActVertex hn g⁻¹ (dihedralActVertex hn g v) = v := by
  rw [← dihedralActVertex_mul, inv_mul_cancel, dihedralActVertex_one]

/-- Right-inverse cancellation for `dihedralActVertex`. -/
@[simp]
theorem dihedralActVertex_inv_right {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (v : Fin n) :
    dihedralActVertex hn g (dihedralActVertex hn g⁻¹ v) = v := by
  rw [← dihedralActVertex_mul, mul_inv_cancel, dihedralActVertex_one]

/-- The identity element fixes every occupancy state. -/
@[simp]
theorem dihedralActState_one {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    dihedralActState hn 1 S = S := by
  ext v
  simp [dihedralActState]

/-- Multiplicativity of the dihedral state action. -/
theorem dihedralActState_mul {n : ℕ} (hn : 3 ≤ n) (g h : DihedralGroup n) (S : Finset (Fin n)) :
    dihedralActState hn (g * h) S = dihedralActState hn g (dihedralActState hn h S) := by
  unfold dihedralActState
  rw [Finset.image_image]
  refine Finset.image_congr fun v _ ↦ dihedralActVertex_mul hn g h v

/-- Dihedral symmetries preserve state cardinality. -/
@[simp]
theorem card_dihedralActState {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (S : Finset (Fin n)) :
    (dihedralActState hn g S).card = S.card :=
  Finset.card_image_of_injective S (dihedralActVertex_injective hn g)

/-- Dihedral symmetries commute with `insert`. -/
theorem dihedralActState_insert {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (v : Fin n)
    (S : Finset (Fin n)) :
    dihedralActState hn g (insert v S) =
      insert (dihedralActVertex hn g v) (dihedralActState hn g S) :=
  Finset.image_insert (dihedralActVertex hn g) v S

/-- Dihedral symmetries commute with complementation in `Fin n`. -/
theorem dihedralActState_compl {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (S : Finset (Fin n)) :
    (dihedralActState hn g S)ᶜ = dihedralActState hn g Sᶜ := by
  ext w
  simp only [Finset.mem_compl, dihedralActState, Finset.mem_image]
  constructor
  · intro hw
    refine ⟨dihedralActVertex hn g⁻¹ w, ?_, dihedralActVertex_inv_right hn g w⟩
    intro hmem
    exact hw ⟨dihedralActVertex hn g⁻¹ w, hmem, dihedralActVertex_inv_right hn g w⟩
  · rintro ⟨v, hvnot, rfl⟩ ⟨u, huS, huv⟩
    exact hvnot ((dihedralActVertex_injective hn g huv) ▸ huS)

/-- Dihedral symmetries fix `Finset.univ`. -/
@[simp]
theorem dihedralActState_univ {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) :
    dihedralActState hn g Finset.univ = Finset.univ := by
  ext w
  simp only [dihedralActState, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  exact ⟨dihedralActVertex hn g⁻¹ w, dihedralActVertex_inv_right hn g w⟩

/-- Dihedral symmetries fix `∅`. -/
@[simp]
theorem dihedralActState_empty {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) :
    dihedralActState hn g ∅ = ∅ := by
  simp [dihedralActState]

/-! ### Equivariance of distances and greedy assignment probabilities -/

/-- Every dihedral symmetry is an isometry of `cycleDist`. -/
theorem cycleDist_dihedralActVertex {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (u v : Fin n) :
    cycleDist (dihedralActVertex hn g u) (dihedralActVertex hn g v) = cycleDist u v := by
  rw [cycleDist_eq_simpleGraph_dist hn, cycleDist_eq_simpleGraph_dist hn]
  exact SimpleGraph.Iso.dist_eq (dihedralCycleIso hn g) u v

/-- Induced action of `g ∈ DihedralGroup n` on canonically oriented edges `Fin n`: rotations
send `(i, j) ↦ (g(i), g(j))` while reflections reverse orientation and send
`(i, j) ↦ (g(j), g(i))`. -/
def edgeAction {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (e : Fin n) : Fin n :=
  match g with
  | .r _ => dihedralActVertex hn g e
  | .sr _ => dihedralActVertex hn g (edgeEnd e)

/-- Orientation map on edge coordinates `t ∈ [0, 1]`: rotations preserve `t`, while reflections
send `t ↦ 1 - t`. -/
def orientPos {n : ℕ} (g : DihedralGroup n) (t : ℝ) : ℝ :=
  match g with
  | .r _ => t
  | .sr _ => 1 - t

/-- Rotations preserve the edge coordinate `t`. -/
@[simp]
theorem orientPos_r {n : ℕ} (a : ZMod n) (t : ℝ) : orientPos (.r a) t = t := by
  unfold orientPos; rfl

/-- Reflections reverse the edge coordinate `t ↦ 1 - t`. -/
@[simp]
theorem orientPos_sr {n : ℕ} (a : ZMod n) (t : ℝ) : orientPos (.sr a) t = 1 - t := by
  unfold orientPos; rfl

/-- `edgeAction hn g` is a bijection on `Fin n`. -/
theorem edgeAction_bijective {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) :
    Function.Bijective (edgeAction hn g) := by
  cases g with
  | r a => exact dihedralActVertex_bijective hn (.r a)
  | sr a => exact (dihedralActVertex_bijective hn (.sr a)).comp (edgeEnd_bijective n)

private lemma zmod_val_edgeEnd {n : ℕ} (hn : 3 ≤ n) (e : Fin n) :
    ((edgeEnd e).val : ZMod n) = (e.val : ZMod n) + 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [val_edgeEnd, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

/-- Under any dihedral symmetry `g`, the edge-walk distance satisfies
`dist(edgeAction g e, orientPos g t, g(v)) = dist(e, t, v)`. -/
theorem edgeWalkDist_dihedral {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (e : Fin n) (t : ℝ)
    (v : Fin n) :
    edgeWalkDist (edgeAction hn g e) (orientPos g t) (dihedralActVertex hn g v) =
      edgeWalkDist e t v := by
  cases g with
  | r a =>
    have hstart : edgeStart (edgeAction hn (.r a) e) =
        dihedralActVertex hn (.r a) (edgeStart e) := by
      simp only [edgeStart_eq]; rfl
    have hend : edgeEnd (edgeAction hn (.r a) e) = dihedralActVertex hn (.r a) (edgeEnd e) := by
      apply fin_eq_of_zmod_eq hn
      rw [zmod_val_edgeEnd hn]
      change ((dihedralActVertex hn (.r a) e).val : ZMod n) + 1 =
        ((dihedralActVertex hn (.r a) (edgeEnd e)).val : ZMod n)
      rw [coe_dihedralActVertex_r, coe_dihedralActVertex_r, zmod_val_edgeEnd hn]
      ring
    rw [edgeWalkDist_eq_min, edgeWalkDist_eq_min, hstart, hend,
      cycleDist_dihedralActVertex hn (.r a), cycleDist_dihedralActVertex hn (.r a)]
    rfl
  | sr a =>
    have hstart : edgeStart (edgeAction hn (.sr a) e) =
        dihedralActVertex hn (.sr a) (edgeEnd e) := by
      simp only [edgeStart_eq]; rfl
    have hend : edgeEnd (edgeAction hn (.sr a) e) = dihedralActVertex hn (.sr a) (edgeStart e) := by
      apply fin_eq_of_zmod_eq hn
      rw [zmod_val_edgeEnd hn]
      simp only [edgeStart_eq]
      change ((dihedralActVertex hn (.sr a) (edgeEnd e)).val : ZMod n) + 1 =
        ((dihedralActVertex hn (.sr a) e).val : ZMod n)
      rw [coe_dihedralActVertex_sr, coe_dihedralActVertex_sr, zmod_val_edgeEnd hn]
      ring
    rw [edgeWalkDist_eq_min, edgeWalkDist_eq_min, hstart, hend,
      cycleDist_dihedralActVertex hn (.sr a), cycleDist_dihedralActVertex hn (.sr a)]
    change min ((1 - t) + (cycleDist (edgeEnd e) v : ℝ))
        ((1 - (1 - t)) + (cycleDist (edgeStart e) v : ℝ)) =
      min (t + (cycleDist (edgeStart e) v : ℝ)) ((1 - t) + (cycleDist (edgeEnd e) v : ℝ))
    rw [min_comm]
    congr 1
    ring

/-- Dihedral equivariance of `immediateCost`. -/
theorem immediateCost_dihedral {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (S : Finset (Fin n))
    (e : Fin n) (t : ℝ) :
    immediateCost (dihedralActState hn g S) (edgeAction hn g e) (orientPos g t) =
      immediateCost S e t := by
  by_cases hS : S.card < n
  · have hgS : (dihedralActState hn g S).card < n := by rwa [card_dihedralActState]
    apply le_antisymm
    · obtain ⟨v, hv, hveq⟩ := exists_mem_compl_edgeWalkDist_eq hS e t
      have hgv : dihedralActVertex hn g v ∈ (dihedralActState hn g S)ᶜ := by
        rw [dihedralActState_compl]
        exact Finset.mem_image_of_mem _ hv
      calc
        immediateCost (dihedralActState hn g S) (edgeAction hn g e) (orientPos g t)
          ≤ edgeWalkDist (edgeAction hn g e) (orientPos g t) (dihedralActVertex hn g v) :=
            immediateCost_le hgv _ _
        _ = edgeWalkDist e t v := edgeWalkDist_dihedral hn g e t v
        _ = immediateCost S e t := hveq
    · rw [le_immediateCost_iff hgS]
      intro w hw
      rw [dihedralActState_compl, dihedralActState, Finset.mem_image] at hw
      rcases hw with ⟨v, hv, rfl⟩
      rw [edgeWalkDist_dihedral hn g e t v]
      exact immediateCost_le hv e t
  · have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this ⊢
      omega)
    subst hEq
    rw [dihedralActState_univ, immediateCost_univ, immediateCost_univ]

/-- Dihedral equivariance of `argminVertices`. -/
theorem argminVertices_dihedral {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (S : Finset (Fin n))
    (e : Fin n) (t : ℝ) :
    argminVertices (dihedralActState hn g S) (edgeAction hn g e) (orientPos g t) =
      (argminVertices S e t).image (dihedralActVertex hn g) := by
  ext w
  rw [mem_argminVertices_iff, Finset.mem_image, immediateCost_dihedral hn g S e t,
    dihedralActState_compl]
  constructor
  · rintro ⟨hw, hdist⟩
    rw [dihedralActState, Finset.mem_image] at hw
    rcases hw with ⟨v, hv, rfl⟩
    rw [edgeWalkDist_dihedral hn g e t v] at hdist
    exact ⟨v, mem_argminVertices_iff.mpr ⟨hv, hdist⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rcases mem_argminVertices_iff.mp hv with ⟨hvc, hdist⟩
    refine ⟨Finset.mem_image_of_mem _ hvc, ?_⟩
    rw [edgeWalkDist_dihedral hn g e t v]
    exact hdist

/-- Dihedral equivariance of `assignProb`. -/
theorem assignProb_dihedral {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) (S : Finset (Fin n))
    (e : Fin n) (t : ℝ) (v : Fin n) :
    assignProb (dihedralActState hn g S) (edgeAction hn g e) (orientPos g t)
        (dihedralActVertex hn g v) =
      assignProb S e t v := by
  have harg := argminVertices_dihedral hn g S e t
  have hmem_iff : dihedralActVertex hn g v ∈
      argminVertices (dihedralActState hn g S) (edgeAction hn g e) (orientPos g t) ↔
      v ∈ argminVertices S e t := by
    rw [harg, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, huv⟩
      exact (dihedralActVertex_injective hn g huv) ▸ hu
    · intro hv
      exact ⟨v, hv, rfl⟩
  by_cases hv : v ∈ argminVertices S e t
  · have hgv := hmem_iff.mpr hv
    rw [assignProb_of_mem_argmin hgv, assignProb_of_mem_argmin hv, harg,
      Finset.card_image_of_injective _ (dihedralActVertex_injective hn g)]
  · have hgv : dihedralActVertex hn g v ∉
        argminVertices (dihedralActState hn g S) (edgeAction hn g e) (orientPos g t) :=
      fun h ↦ hv (hmem_iff.mp h)
    rw [assignProb_of_not_mem_argmin hgv, assignProb_of_not_mem_argmin hv]

/-! ### Lemma 1: Dihedral invariance of the value function (`lem:dihedral_invariance`) -/

private lemma integral_orientPos {n : ℕ} (g : DihedralGroup n) (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f (orientPos g t) = ∫ t in (0 : ℝ)..1, f t := by
  cases g with
  | r _ => rfl
  | sr _ =>
    change ∫ t in (0 : ℝ)..1, f (1 - t) = ∫ t in (0 : ℝ)..1, f t
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num

/-- **Lemma 1 (`lem:dihedral_invariance`)**: For every polygon size `3 ≤ n`, every occupancy state
`S ⊆ V`, and every dihedral symmetry `g ∈ D_n`, `V(g(S)) = V(S)`. -/
theorem valueFn_dihedral_invariant {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (g : DihedralGroup n) : valueFn (dihedralActState hn g S) = valueFn S := by
  suffices h : ∀ (k : ℕ) (S : Finset (Fin n)), n - S.card = k →
      valueFn (dihedralActState hn g S) = valueFn S from h (n - S.card) S rfl
  intro k
  induction k with
  | zero =>
    intro S hS
    have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this ⊢
      omega)
    subst hEq
    rw [dihedralActState_univ]
  | succ k ih =>
    intro S hS
    have hSlt : S.card < n := by omega
    have hgSlt : (dihedralActState hn g S).card < n := by rwa [card_dihedralActState]
    rw [expected_cost_recurrence hn (dihedralActState hn g S) hgSlt,
      expected_cost_recurrence hn S hSlt]
    congr 1
    have hsum_reindex :
        ∑ e : Fin n, ∫ t in (0 : ℝ)..1,
          (immediateCost (dihedralActState hn g S) e t +
            ∑ w ∈ (dihedralActState hn g S)ᶜ,
              assignProb (dihedralActState hn g S) e t w *
                valueFn (insert w (dihedralActState hn g S))) =
        ∑ e : Fin n, ∫ t in (0 : ℝ)..1,
          (immediateCost (dihedralActState hn g S) (edgeAction hn g e) t +
            ∑ w ∈ (dihedralActState hn g S)ᶜ,
              assignProb (dihedralActState hn g S) (edgeAction hn g e) t w *
                valueFn (insert w (dihedralActState hn g S))) := by
      symm
      exact Fintype.sum_bijective (edgeAction hn g) (edgeAction_bijective hn g) _ _ (fun _ ↦ rfl)
    rw [hsum_reindex]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← integral_orientPos g]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [immediateCost_dihedral hn g S e t]
    congr 1
    rw [dihedralActState_compl, dihedralActState,
      Finset.sum_image (fun _ _ _ _ h ↦ dihedralActVertex_injective hn g h)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvnot : v ∉ S := Finset.mem_compl.mp hv
    have hcard : n - (insert v S).card = k := by
      rw [Finset.card_insert_of_notMem hvnot]; omega
    rw [assignProb_dihedral hn g S e t v, ← dihedralActState_insert hn g v S,
      ih (insert v S) hcard]

/-! ### Bitmask representation and state canonicalization (`sec:canon`) -/

/-- Integer bitmask representation `m(S) = ∑_{i ∈ S} 2^i` of an occupancy state `S ⊆ Fin n`
(`sec:canon`). -/
def bitmask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

/-- Upper bound `bitmask S < 2 ^ n`. -/
theorem bitmask_lt {n : ℕ} (S : Finset (Fin n)) : bitmask S < 2 ^ n := by
  have hle : bitmask S ≤ ∑ i : Fin n, 2 ^ i.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have hgeom : ∀ m : ℕ, ∑ i : Fin m, 2 ^ i.val + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
  have := hgeom n
  omega

private lemma sum_pow_two_lt {n : ℕ} (A : Finset (Fin n)) (m : Fin n)
    (hA : ∀ i ∈ A, i < m) : ∑ i ∈ A, 2 ^ i.val < 2 ^ m.val := by
  have hsub : A ⊆ Finset.univ.filter (fun i : Fin n ↦ i.val < m.val) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA i hi⟩
  have h1 : ∑ i ∈ A, 2 ^ i.val ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m.val),
      2 ^ i.val := Finset.sum_le_sum_of_subset hsub
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m.val), 2 ^ i.val =
      ∑ k ∈ Finset.range m.val, 2 ^ k := by
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      have hkm : k < m.val := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_trans hkm m.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
    · intro _ _; rfl
  have h3 : ∑ k ∈ Finset.range m.val, 2 ^ k + 1 = 2 ^ m.val := by
    induction m.val with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      omega
  omega

/-- The integer bitmask map `bitmask : Finset (Fin n) → ℕ` is injective. -/
theorem bitmask_injective (n : ℕ) : Function.Injective (@bitmask n) := by
  intro S₁ S₂ hEq
  by_contra hne
  have hsd : (symmDiff S₁ S₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne (symmDiff_eq_bot.mp h0)
  let m : Fin n := (symmDiff S₁ S₂).max' hsd
  have hm_mem : m ∈ symmDiff S₁ S₂ := Finset.max'_mem _ hsd
  have hm_ge : ∀ i ∈ symmDiff S₁ S₂, i ≤ m := fun i hi ↦ Finset.le_max' _ i hi
  have habove : ∀ i : Fin n, m < i → (i ∈ S₁ ↔ i ∈ S₂) := by
    intro i hi
    by_contra hiff
    have hmem : i ∈ symmDiff S₁ S₂ := by
      rw [Finset.mem_symmDiff]
      tauto
    exact absurd (hm_ge i hmem) (not_le.mpr hi)
  have hsplit : ∀ S : Finset (Fin n),
      bitmask S = (∑ i ∈ S.filter (· < m), 2 ^ i.val) +
        (if m ∈ S then 2 ^ m.val else 0) + (∑ i ∈ S.filter (m < ·), 2 ^ i.val) := by
    intro S
    unfold bitmask
    rw [← Finset.sum_filter_add_sum_filter_not S (· < m)]
    have hge_split : S.filter (fun i ↦ ¬ i < m) =
        (if m ∈ S then {m} else ∅) ∪ S.filter (m < ·) := by
      ext i
      split_ifs with hmS
      · simp only [Finset.mem_filter, not_lt, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hiS, him⟩
          rcases eq_or_lt_of_le him with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hiS, hlt⟩
        · rintro (rfl | ⟨hiS, hlt⟩)
          · exact ⟨hmS, le_rfl⟩
          · exact ⟨hiS, hlt.le⟩
      · simp only [Finset.mem_filter, not_lt, Finset.empty_union]
        constructor
        · rintro ⟨hiS, him⟩
          refine ⟨hiS, lt_of_le_of_ne him ?_⟩
          rintro rfl
          exact hmS hiS
        · rintro ⟨hiS, hlt⟩
          exact ⟨hiS, hlt.le⟩
    have hdisj : Disjoint (if m ∈ S then ({m} : Finset (Fin n)) else ∅) (S.filter (m < ·)) := by
      split_ifs <;> simp
    rw [hge_split, Finset.sum_union hdisj, add_assoc]
    congr 1
    split_ifs <;> simp
  have htop_eq : S₁.filter (m < ·) = S₂.filter (m < ·) := by
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_left fun hi ↦ habove i hi
  rw [hsplit S₁, hsplit S₂, htop_eq] at hEq
  have hlt1 : ∑ i ∈ S₁.filter (· < m), 2 ^ i.val < 2 ^ m.val :=
    sum_pow_two_lt _ m (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hlt2 : ∑ i ∈ S₂.filter (· < m), 2 ^ i.val < 2 ^ m.val :=
    sum_pow_two_lt _ m (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  rw [Finset.mem_symmDiff] at hm_mem
  rcases hm_mem with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · simp only [h1, h2, ↓reduceIte] at hEq; omega
  · simp only [h1, h2, ↓reduceIte] at hEq; omega

/-- The dihedral orbit `{g(S) : g ∈ D_n}` of an occupancy state `S`. -/
def dihedralOrbit {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  let _ : NeZero n := ⟨by omega⟩
  Finset.univ.image (fun g : DihedralGroup n ↦ dihedralActState hn g S)

/-- `S` belongs to its own dihedral orbit. -/
theorem mem_dihedralOrbit_self {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    S ∈ dihedralOrbit hn S := by
  let _ : NeZero n := ⟨by omega⟩
  unfold dihedralOrbit
  exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, dihedralActState_one hn S⟩

/-- Membership characterization for `dihedralOrbit`. -/
theorem mem_dihedralOrbit_iff {n : ℕ} (hn : 3 ≤ n) {S T : Finset (Fin n)} :
    T ∈ dihedralOrbit hn S ↔ ∃ g : DihedralGroup n, dihedralActState hn g S = T := by
  let _ : NeZero n := ⟨by omega⟩
  unfold dihedralOrbit
  simp

/-- Dihedral orbits are invariant under the dihedral action. -/
theorem dihedralOrbit_dihedralActState {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n)
    (S : Finset (Fin n)) : dihedralOrbit hn (dihedralActState hn g S) = dihedralOrbit hn S := by
  ext T
  rw [mem_dihedralOrbit_iff, mem_dihedralOrbit_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, dihedralActState_mul hn h g S⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h * g⁻¹, by rw [← dihedralActState_mul, mul_assoc, inv_mul_cancel, mul_one]⟩

/-- The canonical orbit representative `canon(S) = argmin_{g ∈ D_n} m(g(S))` (`sec:canon`). -/
noncomputable def canonState {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) : Finset (Fin n) :=
  Classical.choose
    (Finset.exists_min_image (dihedralOrbit hn S) bitmask ⟨S, mem_dihedralOrbit_self hn S⟩)

/-- `canonState hn S` lies in the dihedral orbit of `S`. -/
theorem canonState_mem_orbit {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    canonState hn S ∈ dihedralOrbit hn S :=
  (Classical.choose_spec
    (Finset.exists_min_image (dihedralOrbit hn S) bitmask ⟨S, mem_dihedralOrbit_self hn S⟩)).1

/-- There exists `g ∈ D_n` with `canonState hn S = g(S)`. -/
theorem exists_dihedral_eq_canonState {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    ∃ g : DihedralGroup n, dihedralActState hn g S = canonState hn S :=
  (mem_dihedralOrbit_iff hn).mp (canonState_mem_orbit hn S)

/-- `canonState hn S` minimizes `bitmask` over all dihedral images `g(S)`. -/
theorem bitmask_canonState_le {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (g : DihedralGroup n) :
    bitmask (canonState hn S) ≤ bitmask (dihedralActState hn g S) :=
  (Classical.choose_spec
    (Finset.exists_min_image (dihedralOrbit hn S) bitmask ⟨S, mem_dihedralOrbit_self hn S⟩)).2 _
    ((mem_dihedralOrbit_iff hn).mpr ⟨g, rfl⟩)

/-- Unique bitmask-minimality characterization of `canonState`. -/
theorem canonState_eq_iff_min {n : ℕ} (hn : 3 ≤ n) (S T : Finset (Fin n)) :
    canonState hn S = T ↔
      T ∈ dihedralOrbit hn S ∧ ∀ U ∈ dihedralOrbit hn S, bitmask T ≤ bitmask U := by
  constructor
  · rintro rfl
    refine ⟨canonState_mem_orbit hn S, fun U hU ↦ ?_⟩
    rcases (mem_dihedralOrbit_iff hn).mp hU with ⟨g, rfl⟩
    exact bitmask_canonState_le hn S g
  · rintro ⟨hT, hmin⟩
    apply bitmask_injective n
    apply le_antisymm
    · rcases (mem_dihedralOrbit_iff hn).mp hT with ⟨g, rfl⟩
      exact bitmask_canonState_le hn S g
    · exact hmin _ (canonState_mem_orbit hn S)

/-- `canonState` is invariant under the dihedral group action. -/
theorem canonState_dihedralActState {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n)
    (S : Finset (Fin n)) : canonState hn (dihedralActState hn g S) = canonState hn S := by
  rw [canonState_eq_iff_min, dihedralOrbit_dihedralActState]
  refine ⟨canonState_mem_orbit hn S, fun U hU ↦ ?_⟩
  rcases (mem_dihedralOrbit_iff hn).mp hU with ⟨h, rfl⟩
  exact bitmask_canonState_le hn S h

/-- Two states have the same canonical representative iff they lie in the same `D_n`-orbit. -/
theorem canonState_eq_iff {n : ℕ} (hn : 3 ≤ n) (S₁ S₂ : Finset (Fin n)) :
    canonState hn S₁ = canonState hn S₂ ↔ ∃ g : DihedralGroup n, dihedralActState hn g S₁ = S₂ := by
  constructor
  · intro h
    rcases exists_dihedral_eq_canonState hn S₁ with ⟨g₁, hg₁⟩
    rcases exists_dihedral_eq_canonState hn S₂ with ⟨g₂, hg₂⟩
    refine ⟨g₂⁻¹ * g₁, ?_⟩
    rw [dihedralActState_mul, hg₁, h, ← hg₂, ← dihedralActState_mul, inv_mul_cancel,
      dihedralActState_one]
  · rintro ⟨g, rfl⟩
    exact (canonState_dihedralActState hn g S₁).symm

/-- `canonState` is idempotent. -/
@[simp]
theorem canonState_idem {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    canonState hn (canonState hn S) = canonState hn S := by
  rcases exists_dihedral_eq_canonState hn S with ⟨g, hg⟩
  rw [← hg, canonState_dihedralActState]
  exact hg.symm

/-- Canonicalization preserves cardinality. -/
@[simp]
theorem card_canonState {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (canonState hn S).card = S.card := by
  rcases exists_dihedral_eq_canonState hn S with ⟨g, hg⟩
  rw [← hg, card_dihedralActState]

/-- Canonicalization of `∅` is `∅`. -/
@[simp]
theorem canonState_empty {n : ℕ} (hn : 3 ≤ n) : canonState hn (∅ : Finset (Fin n)) = ∅ := by
  rcases exists_dihedral_eq_canonState hn (∅ : Finset (Fin n)) with ⟨g, hg⟩
  rw [← hg, dihedralActState_empty]

/-- Canonicalization of `Finset.univ` is `Finset.univ`. -/
@[simp]
theorem canonState_univ {n : ℕ} (hn : 3 ≤ n) :
    canonState hn (Finset.univ : Finset (Fin n)) = Finset.univ := by
  rcases exists_dihedral_eq_canonState hn (Finset.univ : Finset (Fin n)) with ⟨g, hg⟩
  rw [← hg, dihedralActState_univ]

/-- Value-function invariance under canonicalization (`sec:canon`, `V(S) = V(canon(S))`). -/
theorem valueFn_canonState {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    valueFn S = valueFn (canonState hn S) := by
  rcases exists_dihedral_eq_canonState hn S with ⟨g, hg⟩
  rw [← hg, valueFn_dihedral_invariant hn S g]

/-- The set of all canonical occupancy states (distinct `D_n`-orbits). -/
noncomputable def canonicalStates {n : ℕ} (hn : 3 ≤ n) : Finset (Finset (Fin n)) :=
  Finset.univ.image (canonState hn)

/-- Every dihedral orbit has at most `2 * n` states. -/
theorem card_dihedralOrbit_le {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (dihedralOrbit hn S).card ≤ 2 * n := by
  let _ : NeZero n := ⟨by omega⟩
  unfold dihedralOrbit
  calc
    (Finset.univ.image (fun g : DihedralGroup n ↦ dihedralActState hn g S)).card
      ≤ (Finset.univ : Finset (DihedralGroup n)).card := Finset.card_image_le
    _ = 2 * n := by rw [Finset.card_univ, DihedralGroup.card]

/-- Orbit-size lower bound (`sec:canon`, `sec:complexity`):
`2 ^ n ≤ (2 * n) * |canonicalStates|`. -/
theorem two_pow_le_two_mul_mul_card_canonicalStates {n : ℕ} (hn : 3 ≤ n) :
    2 ^ n ≤ (2 * n) * (canonicalStates hn).card := by
  have hfib : (Finset.univ : Finset (Finset (Fin n))).card =
      ∑ C ∈ canonicalStates hn,
        (Finset.univ.filter fun S : Finset (Fin n) ↦ canonState hn S = C).card := by
    exact Finset.card_eq_sum_card_fiberwise
      (fun S _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ S))
  have hle_orbit : ∀ C ∈ canonicalStates hn,
      (Finset.univ.filter fun S : Finset (Fin n) ↦ canonState hn S = C).card ≤ 2 * n := by
    intro C hC
    have hsub : (Finset.univ.filter fun S : Finset (Fin n) ↦ canonState hn S = C) ⊆
        dihedralOrbit hn C := by
      intro S hS
      have hSC : canonState hn S = C := (Finset.mem_filter.mp hS).2
      rw [mem_dihedralOrbit_iff]
      rcases exists_dihedral_eq_canonState hn S with ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      rw [← hSC, ← hg, ← dihedralActState_mul, inv_mul_cancel, dihedralActState_one]
    exact le_trans (Finset.card_le_card hsub) (card_dihedralOrbit_le hn C)
  have hcard_univ : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by
    simp
  calc
    2 ^ n = ∑ C ∈ canonicalStates hn,
        (Finset.univ.filter fun S : Finset (Fin n) ↦ canonState hn S = C).card := by
          rw [← hcard_univ, hfib]
    _ ≤ ∑ _C ∈ canonicalStates hn, 2 * n := Finset.sum_le_sum hle_orbit
    _ = (2 * n) * (canonicalStates hn).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Algorithm 1: Symmetry-reduced DP with deterministic integration (`alg:small_dp`) -/

/-- Algorithm 1 (`alg:small_dp`): symmetry-reduced dynamic program computing `V(S)` in reverse
cardinality order by canonicalizing states and evaluating each edge integral exactly over the
piecewise-linear intervals `[0, 1/2]` and `[1/2, 1]`. -/
noncomputable def symmetryReducedDP {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) : ℝ :=
  let C := canonState hn S
  if hC : C.card < n then
    (n : ℝ)⁻¹ * ∑ e : Fin n,
      ((1 / 2 : ℝ) *
          (edgeWalkDist e (1 / 4) (leftWinner C e hC) +
            symmetryReducedDP hn (canonState hn (insert (leftWinner C e hC) C))) +
       (1 / 2 : ℝ) *
          (edgeWalkDist e (3 / 4) (rightWinner C e hC) +
            symmetryReducedDP hn (canonState hn (insert (rightWinner C e hC) C))))
  else
    0
termination_by n - S.card
decreasing_by
  · have hlt : S.card < n := by simpa [C] using hC
    have hnot : leftWinner C e hC ∉ C := Finset.mem_compl.mp (leftWinner_mem_compl C e hC)
    rw [card_canonState, Finset.card_insert_of_notMem hnot, card_canonState]
    omega
  · have hlt : S.card < n := by simpa [C] using hC
    have hnot : rightWinner C e hC ∉ C := Finset.mem_compl.mp (rightWinner_mem_compl C e hC)
    rw [card_canonState, Finset.card_insert_of_notMem hnot, card_canonState]
    omega

/-- Exact correctness of Algorithm 1 (`alg:small_dp`): for every state `S ⊆ V`,
`symmetryReducedDP hn S = valueFn S`. -/
theorem symmetryReducedDP_eq_valueFn {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    symmetryReducedDP hn S = valueFn S := by
  suffices h : ∀ (k : ℕ) (S : Finset (Fin n)), n - S.card = k →
      symmetryReducedDP hn S = valueFn S from h (n - S.card) S rfl
  intro k
  induction k with
  | zero =>
    intro S hS
    have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this ⊢
      omega)
    subst hEq
    rw [symmetryReducedDP, canonState_univ, valueFn_univ]
    simp only [Finset.card_univ, Fintype.card_fin, lt_self_iff_false, ↓reduceDIte]
  | succ k ih =>
    intro S hS
    have hSlt : S.card < n := by omega
    have hClt : (canonState hn S).card < n := by simpa using hSlt
    rw [symmetryReducedDP]
    simp only [hClt, ↓reduceDIte]
    rw [valueFn_canonState hn S, expected_cost_recurrence_exact hn (canonState hn S) hClt]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hLnot : leftWinner (canonState hn S) e hClt ∉ canonState hn S :=
      Finset.mem_compl.mp (leftWinner_mem_compl (canonState hn S) e hClt)
    have hRnot : rightWinner (canonState hn S) e hClt ∉ canonState hn S :=
      Finset.mem_compl.mp (rightWinner_mem_compl (canonState hn S) e hClt)
    have hLcard : n - (canonState hn (insert (leftWinner (canonState hn S) e hClt)
        (canonState hn S))).card = k := by
      rw [card_canonState, Finset.card_insert_of_notMem hLnot, card_canonState]; omega
    have hRcard : n - (canonState hn (insert (rightWinner (canonState hn S) e hClt)
        (canonState hn S))).card = k := by
      rw [card_canonState, Finset.card_insert_of_notMem hRnot, card_canonState]; omega
    rw [ih _ hLcard, ih _ hRcard, ← valueFn_canonState hn, ← valueFn_canonState hn]

/-- Algorithm 1 evaluated at `canon(∅)` returns the exact expected total assignment cost `V(∅)`. -/
theorem symmetryReducedDP_empty_eq_valueFn {n : ℕ} (hn : 3 ≤ n) :
    symmetryReducedDP hn (canonState hn (∅ : Finset (Fin n))) = valueFn (∅ : Finset (Fin n)) := by
  rw [symmetryReducedDP_eq_valueFn hn, ← valueFn_canonState hn]

end Papers.arxiv_2512_00506
