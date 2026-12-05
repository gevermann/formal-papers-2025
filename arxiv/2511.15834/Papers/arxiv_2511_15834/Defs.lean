module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finite.Perm

/-!
# Inscribed Polygons, Dihedral Action on `ZMod n`, and Vertex-Cycle Parametrizations

Combinatorial foundations for inscribed $n$-polygons on `ZMod n` as Hamiltonian cycle graphs, the
canonical dihedral action on `ZMod n`, cycle-graph automorphisms, vertex-cycle parametrizations
`ofEquiv`, directed edge steps `edgeStep`, and the rooted 2-to-1 fiber counting theorem.

## Main declarations

- **Dihedral action on `ZMod n` and cycle graph**: `instSMulZMod`, `smul_zmod_def`,
  `r_smul_zmod`, `sr_smul_zmod`, `instMulActionZMod`, `dihedralEquivZMod`, `zmodCycleGraph`,
  `zmodCycleGraph_adj_of_three_le`, `cycleGraphIsoZModCycleGraph`, `zmodCycleGraph_adj_smul_iff`,
  `zmodCycleGraph_automorphism_iff`.
- **Inscribed $n$-polygons ($C(n)$) and Hamiltonian cycles**: `InscribedPolygon`,
  `InscribedPolygon.neZero`, `InscribedPolygon.isEmpty_of_lt_three`,
  `InscribedPolygon.isHamiltonian`, `InscribedPolygon.degree_eq_two`,
  `InscribedPolygon.ncard_neighborSet`, `InscribedPolygon.ncard_edgeSet`,
  `InscribedPolygon.exists_isHamiltonianCycle_edgeSet`, `InscribedPolygon.ofIsHamiltonianCycle`,
  `InscribedPolygon.nonempty_iso_cycleGraph_iff_exists_isHamiltonianCycle`.
- **Vertex-cycle parametrizations, edge steps, and rooted double cover**:
  `InscribedPolygon.ofEquiv`, `InscribedPolygon.edgeStep`, `InscribedPolygon.edgeStep_ne_zero`,
  `InscribedPolygon.sum_edgeStep_eq_zero`, `InscribedPolygon.exists_ofEquiv_apply_zero`,
  `InscribedPolygon.ofEquiv_eq_iff`, `InscribedPolygon.ofEquiv_eq_iff_of_apply_zero`,
  `InscribedPolygon.neg_trans_ne_self`, `InscribedPolygon.two_mul_card_subtype`,
  `InscribedPolygon.two_mul_card_inscribedPolygon`, `InscribedPolygon.card_inscribedPolygon`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex`:
- Part I, Section 2: `zmodCycleGraph`,
  `InscribedPolygon`, `InscribedPolygon.exists_isHamiltonianCycle_edgeSet`,
  `InscribedPolygon.ofIsHamiltonianCycle`, `InscribedPolygon.ofEquiv`,
  `InscribedPolygon.edgeStep`, `InscribedPolygon.edgeStep_ne_zero`,
  `InscribedPolygon.two_mul_card_inscribedPolygon`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15834

/-! ### 1. Canonical Action of `DihedralGroup n` on `ZMod n` -/

section ZModAction

/-- Scoped left action of `DihedralGroup n` on `ZMod n` (`r i • x = x - i`, `sr i • x = i - x`). -/
scoped instance instSMulZMod (n : ℕ) : SMul (DihedralGroup n) (ZMod n) where
  smul g x := match g with | .r i => x - i | .sr i => i - x

theorem smul_zmod_def {n : ℕ} (g : DihedralGroup n) (x : ZMod n) :
    g • x = match g with | .r i => x - i | .sr i => i - x := by rfl

@[scoped simp] theorem r_smul_zmod {n : ℕ} (i x : ZMod n) :
    DihedralGroup.r i • x = x - i := by rfl

@[scoped simp] theorem sr_smul_zmod {n : ℕ} (i x : ZMod n) :
    DihedralGroup.sr i • x = i - x := by rfl

/-- Scoped left `MulAction` of `DihedralGroup n` on `ZMod n`. -/
scoped instance instMulActionZMod (n : ℕ) : MulAction (DihedralGroup n) (ZMod n) where
  one_smul x := sub_zero x
  mul_smul g h x := by rcases g with i | i <;> rcases h with j | j <;> simp <;> ring

variable {n : ℕ}

/-- Permutation of `ZMod n` induced by `g : DihedralGroup n`. -/
def dihedralEquivZMod (g : DihedralGroup n) : ZMod n ≃ ZMod n :=
  ⟨fun x ↦ g • x, fun x ↦ g⁻¹ • x, inv_smul_smul g, smul_inv_smul g⟩

theorem dihedralEquivZMod_def (g : DihedralGroup n) :
    dihedralEquivZMod g =
      ⟨fun x ↦ g • x, fun x ↦ g⁻¹ • x, inv_smul_smul g, smul_inv_smul g⟩ := by rfl

@[simp, grind =] theorem dihedralEquivZMod_apply (g : DihedralGroup n) (x : ZMod n) :
    dihedralEquivZMod g x = g • x := by rfl

@[simp, grind =] theorem dihedralEquivZMod_symm (g : DihedralGroup n) :
    (dihedralEquivZMod g).symm = dihedralEquivZMod g⁻¹ := by ext; rfl

@[simp, grind =] theorem dihedralEquivZMod_one :
    dihedralEquivZMod (1 : DihedralGroup n) = Equiv.refl (ZMod n) := by ext; simp

/-- Multiplication in `DihedralGroup n` maps to reversed `Equiv.trans` composition on `ZMod n`. -/
theorem dihedralEquivZMod_mul (g h : DihedralGroup n) :
    dihedralEquivZMod (g * h) = (dihedralEquivZMod h).trans (dihedralEquivZMod g) := by
  ext x; exact mul_smul g h x

/-- The reflection `sr 0` acts on `ZMod n` as negation `Equiv.neg (ZMod n)`. -/
theorem dihedralEquivZMod_sr_zero :
    dihedralEquivZMod (DihedralGroup.sr (0 : ZMod n)) = Equiv.neg (ZMod n) := by ext; simp

end ZModAction

/-! ### 2. Cycle Graph on `ZMod n` and Automorphism Classification (`3 ≤ n`) -/

section ZModCycleGraph

private lemma one_ne_zero_zmod {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  have : Fact (1 < n) := ⟨by omega⟩; exact one_ne_zero

private lemma two_ne_zero_zmod {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hval : ((2 : ℕ) : ZMod n).val = (0 : ZMod n).val := by simpa using congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : 2 < n), ZMod.val_zero] at hval; omega

/-- The standard cycle graph on `ZMod n`, in which two distinct vertices `a, b : ZMod n` are
adjacent if and only if `a - b = 1` or `b - a = 1`. -/
def zmodCycleGraph (n : ℕ) : SimpleGraph (ZMod n) where
  Adj a b := a ≠ b ∧ (a - b = 1 ∨ b - a = 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `zmodCycleGraph n`. -/
instance instDecidableRelZModCycleGraphAdj (n : ℕ) : DecidableRel (zmodCycleGraph n).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ (a - b = 1 ∨ b - a = 1)))

theorem zmodCycleGraph_def (n : ℕ) : zmodCycleGraph n =
    ⟨fun a b ↦ a ≠ b ∧ (a - b = 1 ∨ b - a = 1), ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩,
      ⟨fun _ h ↦ h.1 rfl⟩⟩ := by rfl

@[simp, grind =] theorem zmodCycleGraph_adj {n : ℕ} {a b : ZMod n} :
    (zmodCycleGraph n).Adj a b ↔ a ≠ b ∧ (a - b = 1 ∨ b - a = 1) := by rfl

/-- For `3 ≤ n`, adjacency in `zmodCycleGraph n` simplifies to `a - b = 1 ∨ b - a = 1`. -/
theorem zmodCycleGraph_adj_of_three_le {n : ℕ} (hn : 3 ≤ n) {a b : ZMod n} :
    (zmodCycleGraph n).Adj a b ↔ a - b = 1 ∨ b - a = 1 := by
  rw [zmodCycleGraph_adj, and_iff_right_of_imp]
  rintro (h | h) rfl <;> exact absurd (sub_self a ▸ h).symm (one_ne_zero_zmod (by omega))

/-- Canonical graph isomorphism `SimpleGraph.cycleGraph n ≃g zmodCycleGraph n` for `3 ≤ n`,
induced by `ZMod.finEquiv n`. -/
def cycleGraphIsoZModCycleGraph {n : ℕ} (hn : 3 ≤ n) :
    SimpleGraph.cycleGraph n ≃g zmodCycleGraph n :=
  have : NeZero n := ⟨by omega⟩
  { toEquiv := (ZMod.finEquiv n).toEquiv
    map_rel_iff' := @fun i j ↦ by
      rw [zmodCycleGraph_adj_of_three_le hn]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
      rw [SimpleGraph.cycleGraph_adj (n := m + 1)]
      constructor <;> rintro (h | h)
      · exact Or.inl ((ZMod.finEquiv (m + 3)).injective (by rw [map_sub, map_one, h]))
      · exact Or.inr ((ZMod.finEquiv (m + 3)).injective (by rw [map_sub, map_one, h]))
      · left; rw [← map_one (ZMod.finEquiv (m + 3)), ← map_sub, h]
      · right; rw [← map_one (ZMod.finEquiv (m + 3)), ← map_sub, h] }

theorem cycleGraphIsoZModCycleGraph_toEquiv {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraphIsoZModCycleGraph hn).toEquiv =
      (have : NeZero n := ⟨by omega⟩; (ZMod.finEquiv n).toEquiv) := by rfl

/-- Dihedral invariance of adjacency in `zmodCycleGraph n`. -/
@[grind =] theorem zmodCycleGraph_adj_smul_iff {n : ℕ} (g : DihedralGroup n) {a b : ZMod n} :
    (zmodCycleGraph n).Adj (g • a) (g • b) ↔ (zmodCycleGraph n).Adj a b := by
  rcases g with i | i
  · simp only [zmodCycleGraph_adj, r_smul_zmod, ne_eq, sub_left_inj, sub_sub_sub_cancel_right]
  · simp only [zmodCycleGraph_adj, sr_smul_zmod, ne_eq, sub_right_inj, sub_sub_sub_cancel_left,
      or_comm]

private lemma zmodCycleGraph_aut_natCast {n : ℕ} (hn : 3 ≤ n) (τ : ZMod n ≃ ZMod n)
    (hτ : ∀ a b : ZMod n, (zmodCycleGraph n).Adj a b → (zmodCycleGraph n).Adj (τ a) (τ b))
    {ε : ZMod n} (hε : ε = 1 ∨ ε = -1) (h1 : τ 1 = τ 0 + ε) :
    ∀ k : ℕ, τ (k : ZMod n) = τ 0 + ε * (k : ZMod n)
  | 0 => by simp
  | 1 => by simpa using h1
  | k + 2 => by
    have ih0 := zmodCycleGraph_aut_natCast hn τ hτ hε h1 k
    have ih1 := zmodCycleGraph_aut_natCast hn τ hτ hε h1 (k + 1)
    have hadj : (zmodCycleGraph n).Adj ((k + 2 : ℕ) : ZMod n) ((k + 1 : ℕ) : ZMod n) :=
      (zmodCycleGraph_adj_of_three_le hn).mpr (Or.inl (by push_cast; ring))
    have hstep : τ ((k + 2 : ℕ) : ZMod n) - τ ((k + 1 : ℕ) : ZMod n) = ε ∨
        τ ((k + 2 : ℕ) : ZMod n) - τ ((k + 1 : ℕ) : ZMod n) = -ε := by
      rcases (zmodCycleGraph_adj_of_three_le hn).mp (hτ _ _ hadj) with h | h <;>
        rcases hε with rfl | rfl
      exacts [Or.inl h, Or.inr (by rwa [neg_neg]), Or.inr (by rw [← neg_sub, h]),
        Or.inl (by rw [← neg_sub, h])]
    rcases hstep with hpos | hneg
    · rw [sub_eq_iff_eq_add.mp hpos, ih1]; push_cast; ring
    · have hk := τ.injective (show τ ((k + 2 : ℕ) : ZMod n) = τ (k : ZMod n) by
        rw [sub_eq_iff_eq_add.mp hneg, ih1, ih0]; push_cast; ring)
      exact False.elim <| two_ne_zero_zmod hn <|
        (show (2 : ZMod n) = ((k + 2 : ℕ) : ZMod n) - (k : ZMod n) by push_cast; ring).trans
          (by rw [hk, sub_self])

/-- **Automorphism classification of `zmodCycleGraph n` (`3 ≤ n`)**: a bijection
`τ : ZMod n ≃ ZMod n` preserves adjacency in `zmodCycleGraph n` iff it is given by the left action
of some dihedral group element `g : DihedralGroup n`. -/
theorem zmodCycleGraph_automorphism_iff {n : ℕ} (hn : 3 ≤ n) (τ : ZMod n ≃ ZMod n) :
    (∀ a b : ZMod n, (zmodCycleGraph n).Adj (τ a) (τ b) ↔ (zmodCycleGraph n).Adj a b) ↔
      ∃ g : DihedralGroup n, ∀ x : ZMod n, τ x = g • x := by
  refine ⟨fun hτ ↦ ?_, fun ⟨g, hg⟩ a b ↦ by simp_rw [hg, zmodCycleGraph_adj_smul_iff]⟩
  have : NeZero n := ⟨by omega⟩
  have hadj10 := (hτ 1 0).mpr ((zmodCycleGraph_adj_of_three_le hn).mpr (Or.inl (sub_zero 1)))
  rcases (zmodCycleGraph_adj_of_three_le hn).mp hadj10 with h1 | h1
  · refine ⟨DihedralGroup.r (-τ 0), fun x ↦ ?_⟩
    have hx := zmodCycleGraph_aut_natCast hn τ (fun a b h ↦ (hτ a b).mpr h) (Or.inl rfl)
      (by rw [sub_eq_iff_eq_add.mp h1]; ring) x.val
    rw [ZMod.natCast_zmod_val] at hx; rw [hx, r_smul_zmod]; ring
  · refine ⟨DihedralGroup.sr (τ 0), fun x ↦ ?_⟩
    have hx := zmodCycleGraph_aut_natCast hn τ (fun a b h ↦ (hτ a b).mpr h) (Or.inr rfl)
      (by rw [sub_eq_iff_eq_add.mp h1]; ring) x.val
    rw [ZMod.natCast_zmod_val] at hx; rw [hx, sr_smul_zmod]; ring

end ZModCycleGraph

/-! ### 3. Inscribed Polygons ($C(n)$) and Hamiltonian Cycle Equivalence -/

/-- An inscribed `n`-polygon ($C(n)$) on the vertex set `ZMod n`: a simple graph on `ZMod n` with
`3 ≤ n` that is isomorphic to `SimpleGraph.cycleGraph n`. -/
@[ext]
structure InscribedPolygon (n : ℕ) where
  /-- The underlying simple graph of the polygon on the `n` vertices `ZMod n`. -/
  graph : SimpleGraph (ZMod n)
  /-- Every polygon has at least `3` vertices. -/
  three_le : 3 ≤ n
  /-- The underlying graph is isomorphic to the `n`-vertex cycle graph. -/
  nonempty_iso_cycleGraph : Nonempty (SimpleGraph.cycleGraph n ≃g graph)

namespace InscribedPolygon
section Basic

/-- For `n < 3`, there are no inscribed `n`-polygons. -/
theorem isEmpty_of_lt_three {n : ℕ} (h : n < 3) : IsEmpty (InscribedPolygon n) :=
  ⟨fun P ↦ by have := P.three_le; omega⟩

/-- Classical `DecidableEq` instance on `InscribedPolygon n`. -/
noncomputable instance instDecidableEq (n : ℕ) : DecidableEq (InscribedPolygon n) := by
  classical infer_instance

/-- Finite enumeration of `InscribedPolygon n` for every `n : ℕ`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (InscribedPolygon n) := by
  classical
  by_cases hn : 3 ≤ n
  · have : NeZero n := ⟨by omega⟩
    exact Fintype.ofEquiv { G : SimpleGraph (ZMod n) // Nonempty (SimpleGraph.cycleGraph n ≃g G) }
      ⟨fun x ↦ ⟨x.1, hn, x.2⟩, fun P ↦ ⟨P.graph, P.nonempty_iso_cycleGraph⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have : IsEmpty (InscribedPolygon n) := isEmpty_of_lt_three (by omega); exact Fintype.ofIsEmpty

variable {n : ℕ}

/-- Two inscribed `n`-polygons are equal iff their underlying graphs have the same adjacencies. -/
theorem ext_adj {P Q : InscribedPolygon n} (h : ∀ u v : ZMod n, P.graph.Adj u v ↔ Q.graph.Adj u v) :
    P = Q := InscribedPolygon.ext (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext (h u v)))

/-- Every inscribed `n`-polygon witnesses `NeZero n`. -/
theorem neZero (P : InscribedPolygon n) : NeZero n := ⟨by have := P.three_le; omega⟩

private lemma card_edgeFinset_cycleGraph (m : ℕ) :
    (SimpleGraph.cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
  have hsum := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum; omega

private lemma edgeSet_cycleGraph_eq_edges_cycle (m : ℕ) :
    (SimpleGraph.cycleGraph (m + 3)).edgeSet =
      { e | e ∈ (SimpleGraph.cycleGraph.cycle m).edges } := by
  classical
  have hsub : (SimpleGraph.cycleGraph.cycle m).edges.toFinset ⊆
      (SimpleGraph.cycleGraph (m + 3)).edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
    ((SimpleGraph.cycleGraph.cycle m).edges_subset_edgeSet (List.mem_toFinset.mp he))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [List.toFinset_card_of_nodup SimpleGraph.cycleGraph.isCycle_cycle.edges_nodup,
      SimpleGraph.Walk.length_edges, SimpleGraph.cycleGraph.length_cycle,
      card_edgeFinset_cycleGraph])
  ext e; simpa [SimpleGraph.mem_edgeFinset] using congrArg (e ∈ ·) heq.symm

/-- Every inscribed `n`-polygon has a Hamiltonian underlying graph. -/
theorem isHamiltonian (P : InscribedPolygon n) [NeZero n] : P.graph.IsHamiltonian := fun _ ↦ by
  obtain ⟨φ⟩ := P.nonempty_iso_cycleGraph
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by have := P.three_le; omega⟩
  exact ⟨φ 0, (SimpleGraph.cycleGraph.cycle m).map φ.toHom,
    (SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle m).map φ.bijective⟩

/-- Every vertex of an inscribed `n`-polygon has neighbor set of cardinality `2`. -/
theorem ncard_neighborSet (P : InscribedPolygon n) (v : ZMod n) :
    (P.graph.neighborSet v).ncard = 2 := by
  obtain ⟨φ⟩ := P.nonempty_iso_cycleGraph
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by have := P.three_le; omega⟩
  have himg : φ '' (SimpleGraph.cycleGraph (m + 3)).neighborSet (φ.symm v) =
      P.graph.neighborSet v := by
    ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ φ.apply_symm_apply v ▸ φ.map_adj_iff.mpr ha,
      fun h ↦ ⟨φ.symm w, φ.symm.map_adj_iff.mpr h, φ.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ φ.injective, SimpleGraph.ncard_neighborSet,
    SimpleGraph.cycleGraph_degree_three_le]

/-- Every vertex of an inscribed `n`-polygon has `SimpleGraph.degree` equal to `2`. -/
theorem degree_eq_two (P : InscribedPolygon n) [NeZero n] [DecidableRel P.graph.Adj]
    (v : ZMod n) : P.graph.degree v = 2 := by
  rw [← P.graph.ncard_neighborSet v, P.ncard_neighborSet v]

/-- Every inscribed `n`-polygon has `n` edges. -/
theorem ncard_edgeSet (P : InscribedPolygon n) : P.graph.edgeSet.ncard = n := by
  classical
  obtain ⟨φ⟩ := P.nonempty_iso_cycleGraph
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by have := P.three_le; omega⟩
  have himg : Sym2.map φ '' (SimpleGraph.cycleGraph (m + 3)).edgeSet = P.graph.edgeSet := by
    ext e; induction e with | h u v =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
    refine ⟨?_, fun huv ↦ ⟨s(φ.symm u, φ.symm v), φ.symm.map_adj_iff.mpr huv, by simp⟩⟩
    rintro ⟨e', he', heq⟩; induction e' with | h a b =>
    change s(φ a, φ b) = s(u, v) at heq
    rw [← SimpleGraph.mem_edgeSet, ← heq, SimpleGraph.mem_edgeSet]; exact φ.map_adj_iff.mpr he'
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective),
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_cycleGraph]

/-- Every inscribed `n`-polygon admits a Hamiltonian cycle based at `0` whose edges are precisely
all edges of the polygon. -/
theorem exists_isHamiltonianCycle_edgeSet (P : InscribedPolygon n) :
    ∃ w : P.graph.Walk 0 0, w.IsHamiltonianCycle ∧ P.graph.edgeSet = { e | e ∈ w.edges } := by
  obtain ⟨φ⟩ := P.nonempty_iso_cycleGraph
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by have := P.three_le; omega⟩
  let w₀ : P.graph.Walk (φ 0) (φ 0) := (SimpleGraph.cycleGraph.cycle m).map φ.toHom
  have hw₀ : w₀.IsHamiltonianCycle :=
    (SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle m).map φ.bijective
  have hmem0 : (0 : ZMod (m + 3)) ∈ w₀.support := hw₀.mem_support 0
  refine ⟨w₀.rotate 0 hmem0, hw₀.rotate hmem0, ?_⟩
  ext e; simp only [Set.mem_ofPred_eq, (w₀.rotate_edges 0 hmem0).perm.mem_iff, w₀,
    SimpleGraph.Walk.edges_map, List.mem_map]
  induction e with | h u v =>
  simp only [SimpleGraph.mem_edgeSet]
  refine ⟨fun huv ↦ ?_, ?_⟩
  · have hc : s(φ.symm u, φ.symm v) ∈ (SimpleGraph.cycleGraph.cycle m).edges := by
      have : s(φ.symm u, φ.symm v) ∈ (SimpleGraph.cycleGraph (m + 3)).edgeSet :=
        φ.symm.map_adj_iff.mpr huv
      rwa [edgeSet_cycleGraph_eq_edges_cycle] at this
    exact ⟨s(φ.symm u, φ.symm v), hc, by simp⟩
  · rintro ⟨e', he', heq⟩; induction e' with | h a b =>
    have hc := (SimpleGraph.cycleGraph.cycle m).edges_subset_edgeSet he'
    change s(φ a, φ b) = s(u, v) at heq
    rw [← SimpleGraph.mem_edgeSet, ← heq, SimpleGraph.mem_edgeSet]; exact φ.map_adj_iff.mpr hc

/-- Converse constructor for `InscribedPolygon n`: any simple graph `G` on `ZMod n` (`3 ≤ n`)
whose edge set is the edge set of a Hamiltonian cycle is an inscribed `n`-polygon. -/
def ofIsHamiltonianCycle (hn : 3 ≤ n) {G : SimpleGraph (ZMod n)} {a : ZMod n}
    {w : G.Walk a a} (hw : w.IsHamiltonianCycle) (hedge : G.edgeSet = { e | e ∈ w.edges }) :
    InscribedPolygon n where
  graph := G
  three_le := hn
  nonempty_iso_cycleGraph := by
    classical
    have : NeZero n := ⟨by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hlen : w.length = m + 3 := by simpa [ZMod.card] using hw.length_eq
    obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff (n := m + 3) (by omega)).mpr
      ⟨a, w, hw.isCycle, hlen⟩
    let e : Fin (m + 3) ≃ ZMod (m + 3) := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [ZMod.card]⟩)
    let imgEdge := (SimpleGraph.cycleGraph (m + 3)).edgeFinset.map
      ⟨Sym2.map e, Sym2.map.injective e.injective⟩
    have himg_sub : imgEdge ⊆ G.edgeFinset := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; induction y with | h i j =>
      exact SimpleGraph.mem_edgeFinset.mpr (f.toHom.map_rel (SimpleGraph.mem_edgeFinset.mp hy))
    have hfin : G.edgeFinset = w.edges.toFinset := by
      ext x; simpa [SimpleGraph.mem_edgeFinset] using congrArg (x ∈ ·) hedge
    have himg_eq := Finset.eq_of_subset_of_card_le himg_sub (by
      rw [Finset.card_map, card_edgeFinset_cycleGraph, hfin,
        List.toFinset_card_of_nodup hw.isCycle.edges_nodup, SimpleGraph.Walk.length_edges, hlen])
    refine ⟨{ toEquiv := e, map_rel_iff' := @fun i j ↦ ⟨fun hij ↦ ?_, f.toHom.map_rel⟩ }⟩
    obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp
      (show s(e i, e j) ∈ imgEdge from himg_eq.symm ▸ SimpleGraph.mem_edgeFinset.mpr hij)
    exact SimpleGraph.mem_edgeFinset.mp
      ((show y = s(i, j) from Sym2.map.injective e.injective heq) ▸ hy)

@[simp, grind =] theorem graph_ofIsHamiltonianCycle (hn : 3 ≤ n) {G : SimpleGraph (ZMod n)}
    {a : ZMod n} {w : G.Walk a a} (hw : w.IsHamiltonianCycle)
    (hedge : G.edgeSet = { e | e ∈ w.edges }) :
    (ofIsHamiltonianCycle hn hw hedge).graph = G := by rfl

/-- For `3 ≤ n`, `G : SimpleGraph (ZMod n)` is isomorphic to `SimpleGraph.cycleGraph n` iff its
edge set is the edge set of a Hamiltonian cycle based at `0`. -/
theorem nonempty_iso_cycleGraph_iff_exists_isHamiltonianCycle (hn : 3 ≤ n)
    (G : SimpleGraph (ZMod n)) :
    Nonempty (SimpleGraph.cycleGraph n ≃g G) ↔
      ∃ w : G.Walk 0 0, w.IsHamiltonianCycle ∧ G.edgeSet = { e | e ∈ w.edges } :=
  ⟨fun h ↦ (⟨G, hn, h⟩ : InscribedPolygon n).exists_isHamiltonianCycle_edgeSet,
    fun ⟨_, hw, hedge⟩ ↦ (ofIsHamiltonianCycle hn hw hedge).nonempty_iso_cycleGraph⟩

end Basic

/-! ### 4. Vertex-Cycle Parametrization `ofEquiv`, Edge Steps, and Rooted Double-Cover -/

section Parametrization

variable {n : ℕ}

/-- The inscribed `n`-polygon (`3 ≤ n`) parametrized by `σ : ZMod n ≃ ZMod n`, with edges joining
`σ x` and `σ (x + 1)` for all `x : ZMod n`. -/
def ofEquiv (hn : 3 ≤ n) (σ : ZMod n ≃ ZMod n) : InscribedPolygon n where
  graph := ⟨fun u v ↦ (zmodCycleGraph n).Adj (σ.symm u) (σ.symm v), ⟨fun _ _ h ↦ h.symm⟩,
    ⟨fun _ h ↦ (zmodCycleGraph n).loopless.irrefl _ h⟩⟩
  three_le := hn
  nonempty_iso_cycleGraph :=
    ⟨(cycleGraphIsoZModCycleGraph hn).trans { toEquiv := σ, map_rel_iff' := @fun _ _ ↦ by simp }⟩

theorem ofEquiv_def (hn : 3 ≤ n) (σ : ZMod n ≃ ZMod n) : (ofEquiv hn σ).graph =
    ⟨fun u v ↦ (zmodCycleGraph n).Adj (σ.symm u) (σ.symm v), ⟨fun _ _ h ↦ h.symm⟩,
      ⟨fun _ h ↦ (zmodCycleGraph n).loopless.irrefl _ h⟩⟩ := by rfl

/-- Decidability of adjacency in `(ofEquiv hn σ).graph`. -/
instance instDecidableRelOfEquivAdj (hn : 3 ≤ n) (σ : ZMod n ≃ ZMod n) :
    DecidableRel (ofEquiv hn σ).graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((zmodCycleGraph n).Adj (σ.symm u) (σ.symm v)))

@[simp, grind =] theorem adj_ofEquiv_iff (hn : 3 ≤ n) (σ : ZMod n ≃ ZMod n) {u v : ZMod n} :
    (ofEquiv hn σ).graph.Adj u v ↔ (zmodCycleGraph n).Adj (σ.symm u) (σ.symm v) := by rfl

/-- Adjacency of `σ a` and `σ b` in `ofEquiv hn σ` reduces to `zmodCycleGraph n` adjacency. -/
@[grind =] theorem adj_ofEquiv_apply_iff (hn : 3 ≤ n) (σ : ZMod n ≃ ZMod n) {a b : ZMod n} :
    (ofEquiv hn σ).graph.Adj (σ a) (σ b) ↔ (zmodCycleGraph n).Adj a b := by simp

/-- Directed modular edge step (`σ (x + 1) - σ x`) along `σ : ZMod n ≃ ZMod n`. -/
def edgeStep (σ : ZMod n ≃ ZMod n) (x : ZMod n) : ZMod n := σ (x + 1) - σ x

theorem edgeStep_def (σ : ZMod n ≃ ZMod n) : edgeStep σ = fun x ↦ σ (x + 1) - σ x := by rfl

@[simp, grind =] theorem edgeStep_apply (σ : ZMod n ≃ ZMod n) (x : ZMod n) :
    edgeStep σ x = σ (x + 1) - σ x := by rfl

/-- For `2 ≤ n`, no edge step of a vertex bijection `σ : ZMod n ≃ ZMod n` vanishes. -/
theorem edgeStep_ne_zero (hn : 2 ≤ n) (σ : ZMod n ≃ ZMod n) (x : ZMod n) :
    edgeStep σ x ≠ 0 := by
  rw [edgeStep_apply, sub_ne_zero]
  exact σ.injective.ne fun h ↦ one_ne_zero_zmod hn (by simpa using congrArg (· - x) h)

/-- The sum of all directed modular edge steps around a finite `ZMod n` vertex cycle is `0`. -/
theorem sum_edgeStep_eq_zero [NeZero n] (σ : ZMod n ≃ ZMod n) :
    ∑ x : ZMod n, edgeStep σ x = 0 := by
  simp only [edgeStep_apply, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) σ]; exact sub_self _

/-- Knowing `σ 0` and all edge steps `edgeStep σ` uniquely determines `σ`. -/
theorem eq_of_edgeStep_eq {σ₁ σ₂ : ZMod n ≃ ZMod n} [NeZero n] (h0 : σ₁ 0 = σ₂ 0)
    (hstep : edgeStep σ₁ = edgeStep σ₂) : σ₁ = σ₂ := by
  have hnat : ∀ k : ℕ, σ₁ (k : ZMod n) = σ₂ (k : ZMod n) := by
    intro k; induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hk := congrFun hstep (k : ZMod n)
      simp only [edgeStep_apply] at hk
      have hsucc : ((k + 1 : ℕ) : ZMod n) = (k : ZMod n) + 1 := by push_cast; rfl
      rw [hsucc]
      have hsub : σ₁ ((k : ZMod n) + 1) - σ₂ (k : ZMod n) =
          σ₂ ((k : ZMod n) + 1) - σ₂ (k : ZMod n) := by
        calc
          σ₁ ((k : ZMod n) + 1) - σ₂ (k : ZMod n)
            = σ₁ ((k : ZMod n) + 1) - σ₁ (k : ZMod n) := by rw [ih]
          _ = σ₂ ((k : ZMod n) + 1) - σ₂ (k : ZMod n) := hk
      exact sub_left_inj.mp hsub
  ext x
  have hx := hnat x.val
  rwa [ZMod.natCast_zmod_val] at hx

/-- Every inscribed `n`-polygon admits a rooted parametrization `σ : ZMod n ≃ ZMod n` satisfying
`σ 0 = 0` and `ofEquiv P.three_le σ = P`. -/
theorem exists_ofEquiv_apply_zero (P : InscribedPolygon n) :
    ∃ σ : ZMod n ≃ ZMod n, σ 0 = 0 ∧ ofEquiv P.three_le σ = P := by
  obtain ⟨φ⟩ := P.nonempty_iso_cycleGraph
  let ψ : zmodCycleGraph n ≃g P.graph := (cycleGraphIsoZModCycleGraph P.three_le).symm.trans φ
  let σ := (dihedralEquivZMod (DihedralGroup.r (-ψ.symm 0))).trans ψ.toEquiv
  refine ⟨σ, by simp [σ], ext_adj fun u v ↦ ?_⟩
  simp only [adj_ofEquiv_iff, σ, Equiv.symm_trans_apply, dihedralEquivZMod_symm,
    dihedralEquivZMod_apply, zmodCycleGraph_adj_smul_iff]
  exact ψ.symm.map_adj_iff

/-- Two vertex bijections `σ₁, σ₂ : ZMod n ≃ ZMod n` (`3 ≤ n`) define the same inscribed
`n`-polygon iff they differ on the right by a dihedral action on `ZMod n`. -/
theorem ofEquiv_eq_iff (hn : 3 ≤ n) (σ₁ σ₂ : ZMod n ≃ ZMod n) :
    ofEquiv hn σ₁ = ofEquiv hn σ₂ ↔
      ∃ g : DihedralGroup n, ∀ x : ZMod n, σ₂ x = σ₁ (g • x) := by
  refine ⟨fun heq ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · have haut : ∀ a b : ZMod n,
        (zmodCycleGraph n).Adj ((σ₂.trans σ₁.symm) a) ((σ₂.trans σ₁.symm) b) ↔
          (zmodCycleGraph n).Adj a b := fun a b ↦ by
      have h : (ofEquiv hn σ₁).graph.Adj (σ₂ a) (σ₂ b) ↔
          (ofEquiv hn σ₂).graph.Adj (σ₂ a) (σ₂ b) := by rw [heq]
      simpa only [adj_ofEquiv_iff, Equiv.trans_apply, Equiv.symm_apply_apply] using h
    obtain ⟨g, hg⟩ := (zmodCycleGraph_automorphism_iff hn (σ₂.trans σ₁.symm)).mp haut
    exact ⟨g, fun x ↦ σ₁.symm.injective (by simpa using hg x)⟩
  · have hsymm : ∀ u : ZMod n, σ₁.symm u = g • σ₂.symm u := fun u ↦ by
      have h := hg (σ₂.symm u); rw [σ₂.apply_symm_apply] at h
      exact (congrArg σ₁.symm h).trans (σ₁.symm_apply_apply _)
    exact ext_adj fun u v ↦ by
      rw [adj_ofEquiv_iff, adj_ofEquiv_iff, hsymm u, hsymm v, zmodCycleGraph_adj_smul_iff]

/-- **Rooted double-cover characterization**: two parametrizations `σ₁, σ₂ : ZMod n ≃ ZMod n`
(`3 ≤ n`) fixing `0` define the same inscribed `n`-polygon iff `σ₂ = σ₁` or
`σ₂ = (Equiv.neg (ZMod n)).trans σ₁` (cycle reversal). -/
theorem ofEquiv_eq_iff_of_apply_zero (hn : 3 ≤ n) {σ₁ σ₂ : ZMod n ≃ ZMod n}
    (h₁ : σ₁ 0 = 0) (h₂ : σ₂ 0 = 0) :
    ofEquiv hn σ₁ = ofEquiv hn σ₂ ↔ σ₂ = σ₁ ∨ σ₂ = (Equiv.neg (ZMod n)).trans σ₁ := by
  rw [ofEquiv_eq_iff hn]
  refine ⟨?_, fun h ↦ h.elim (fun hr ↦ ⟨1, fun x ↦ by simp [hr]⟩)
    (fun hr ↦ ⟨DihedralGroup.sr 0, fun x ↦ by simp [hr]⟩)⟩
  rintro ⟨g, hg⟩
  have hg0 : g • (0 : ZMod n) = 0 := σ₁.injective (by rw [← hg 0, h₂, h₁])
  rcases g with i | i
  · simp only [r_smul_zmod, zero_sub, neg_eq_zero] at hg0
    subst hg0; left; ext x; simpa using hg x
  · simp only [sr_smul_zmod, sub_zero] at hg0
    subst hg0; right; ext x; simpa using hg x

/-- For `3 ≤ n`, reversing `σ : ZMod n ≃ ZMod n` via `Equiv.neg (ZMod n)` never fixes `σ`. -/
theorem neg_trans_ne_self (hn : 3 ≤ n) (σ : ZMod n ≃ ZMod n) :
    (Equiv.neg (ZMod n)).trans σ ≠ σ := fun h ↦
  have heq : (-1 : ZMod n) = 1 := σ.injective (congrArg (· 1) h)
  two_ne_zero_zmod hn ((show (2 : ZMod n) = 1 - (-1) by ring).trans (by rw [heq, sub_self]))

/-- **Master 2-to-1 rooted fiber counting**: for `3 ≤ n` and `Q : InscribedPolygon n → Prop`,
every polygon satisfying `Q` has two rooted parametrizations `σ : ZMod n ≃ ZMod n` (`σ 0 = 0`). -/
theorem two_mul_card_subtype (hn : 3 ≤ n) (Q : InscribedPolygon n → Prop) :
    2 * Nat.card { P : InscribedPolygon n // Q P } =
      Nat.card { σ : ZMod n ≃ ZMod n // σ 0 = 0 ∧ Q (ofEquiv hn σ) } := by
  classical
  let Y := { P : InscribedPolygon n // Q P }
  let X := { σ : ZMod n ≃ ZMod n // σ 0 = 0 ∧ Q (ofEquiv hn σ) }
  have hex : ∀ y : Y, ∃ σ : ZMod n ≃ ZMod n, σ 0 = 0 ∧ ofEquiv hn σ = y.1 := fun y ↦
    let ⟨σ, h0, heq⟩ := exists_ofEquiv_apply_zero y.1; ⟨σ, h0, heq⟩
  let rep : Y → ZMod n ≃ ZMod n := fun y ↦ (hex y).choose
  have hrep0 : ∀ y : Y, rep y 0 = 0 := fun y ↦ (hex y).choose_spec.1
  have hrep_eq : ∀ y : Y, ofEquiv hn (rep y) = y.1 := fun y ↦ (hex y).choose_spec.2
  have hneg_eq : ∀ y : Y, ofEquiv hn ((Equiv.neg (ZMod n)).trans (rep y)) = y.1 := fun y ↦
    ((ofEquiv_eq_iff_of_apply_zero hn (hrep0 y) (by simp [hrep0 y])).mpr (Or.inr rfl)).symm.trans
      (hrep_eq y)
  let Φ : Bool × Y → X
    | (false, y) => ⟨rep y, hrep0 y, (hrep_eq y).symm ▸ y.2⟩
    | (true, y) => ⟨(Equiv.neg (ZMod n)).trans (rep y), by simp [hrep0 y], (hneg_eq y).symm ▸ y.2⟩
  have hΦ_poly : ∀ b (y : Y), ofEquiv hn (Φ (b, y)).1 = y.1 := fun b y ↦ by
    cases b; exacts [hrep_eq y, hneg_eq y]
  have hinj : Function.Injective Φ := fun ⟨b₁, y₁⟩ ⟨b₂, y₂⟩ heq ↦ by
    have hy : y₁ = y₂ := Subtype.ext <| (hΦ_poly b₁ y₁).symm.trans
      ((congrArg (fun x : X ↦ ofEquiv hn x.1) heq).trans (hΦ_poly b₂ y₂))
    subst hy; have hval := congrArg Subtype.val heq; cases b₁ <;> cases b₂
    exacts [rfl, absurd hval.symm (neg_trans_ne_self hn (rep y₁)),
      absurd hval (neg_trans_ne_self hn (rep y₁)), rfl]
  have hsurj : Function.Surjective Φ := fun ⟨σ, hσ0, hQ⟩ ↦
    let y : Y := ⟨ofEquiv hn σ, hQ⟩
    ((ofEquiv_eq_iff_of_apply_zero hn (hrep0 y) hσ0).mp (hrep_eq y)).elim
      (fun h ↦ ⟨(false, y), Subtype.ext h.symm⟩) (fun h ↦ ⟨(true, y), Subtype.ext h.symm⟩)
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [← hbool, ← Nat.card_prod]; exact Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩)

private def rootedPermEquivComplZero (n : ℕ) :
    { σ : ZMod n ≃ ZMod n // σ 0 = 0 } ≃ Equiv.Perm { x : ZMod n // x ≠ 0 } where
  toFun σ := ⟨fun x ↦ ⟨σ.1 x.1, fun h ↦ x.2 (σ.1.injective (h.trans σ.2.symm))⟩,
    fun x ↦ ⟨σ.1.symm x.1, fun h ↦ x.2 (by rw [← σ.1.apply_symm_apply x.1, h, σ.2])⟩,
    fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1), fun x ↦ Subtype.ext (σ.1.apply_symm_apply x.1)⟩
  invFun τ := ⟨⟨fun x ↦ if hx : x = 0 then 0 else (τ ⟨x, hx⟩).1,
    fun x ↦ if hx : x = 0 then 0 else (τ.symm ⟨x, hx⟩).1,
    fun x ↦ by by_cases hx : x = 0 <;> simp [hx, (τ ⟨x, _⟩).2],
    fun x ↦ by by_cases hx : x = 0 <;> simp [hx, (τ.symm ⟨x, _⟩).2]⟩, by simp⟩
  left_inv σ := by ext x; by_cases hx : x = 0 <;> simp [hx, σ.2]
  right_inv τ := by ext ⟨x, hx⟩; simp [hx]

/-- Twice the number of inscribed `n`-polygons (`3 ≤ n`) equals `(n - 1)!`. -/
theorem two_mul_card_inscribedPolygon (hn : 3 ≤ n) :
    2 * Nat.card (InscribedPolygon n) = (n - 1).factorial := by
  have : NeZero n := ⟨by omega⟩
  have hcard_compl : Nat.card { x : ZMod n // x ≠ 0 } = n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial).symm,
    two_mul_card_subtype hn (fun _ ↦ True),
    Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ ⟨And.left, fun h ↦ ⟨h, trivial⟩⟩).trans
      (rootedPermEquivComplZero n)), Nat.card_perm, hcard_compl]

/-- For `3 ≤ n`, the number of inscribed `n`-polygons ($|C(n)|$) is `(n - 1)! / 2`. -/
theorem card_inscribedPolygon (hn : 3 ≤ n) :
    Nat.card (InscribedPolygon n) = (n - 1).factorial / 2 := by
  have h := two_mul_card_inscribedPolygon hn; omega

end Parametrization
end InscribedPolygon

end Papers.arxiv_2511_15834
