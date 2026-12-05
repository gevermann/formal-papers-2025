module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Martín Matamala,
   Juan Pablo Peña, "A characterization of locally ordered ternary relations in terms of
   digraphs", arXiv:2509.11956 (arXiv:2509.11956v1), https://arxiv.org/abs/2509.11956. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Order.Interval.Betweenness.Cyclic
public import PaperLib.Order.Interval.Betweenness.Quasimetric

import Mathlib.Data.ZMod.Basic

/-!
# Directed Cycles, Duplicated Cycle Digraphs, and Induced Subdigraph Realizations

This module formalizes the directed cycle digraph `cycleDigraph p` on `ZMod p`, the duplicated
cycle digraph `duplicatedCycleDigraph p` ($D_{p, p}$) on `ZMod p × Bool`, the shortest-path
quasimetric and Menger betweenness of $D_{p, p}$ and its strongly connected induced subdigraphs,
and a 5-vertex non-induced strongly connected subdigraph of $D_{3, 3}$ showing why inducedness is
needed for the unique-line and locally ordered postulates. Proved under standard Lean axioms.

## Main declarations

- `cycleDigraph`, `isStronglyConnected_cycleDigraph`, `dist_cycleDigraph`,
  `quasimetricBetweenness_cycleDigraph_eq_zmodCycleOrder`: directed $p$-cycle and identification of
  its quasimetric betweenness with `zmodCycleOrder p`.
- `vVertex`, `uVertex`, `duplicatedCycleDigraph`, `isStronglyConnected_duplicatedCycleDigraph`,
  `dist_duplicatedCycleDigraph`, `quasimetricBetweenness_duplicatedCycleDigraph_iff`,
  `quasimetricBetweenness_duplicatedCycleDigraph_set_eq`, `duplicatedCycleDigraph_three_u0_u1_v0`:
  vertex constructors and shortest-path quasimetric betweenness of $D_{p, p}$.
- `CoversAllFibers`, `standardSubdigraphSet`, `isStronglyConnected_induce_of_coversAllFibers`,
  `coversAllFibers_of_isStronglyConnected_induce`, `dist_induce_eq_of_coversAllFibers`,
  `quasimetricBetweenness_induce_iff_of_coversAllFibers`,
  `quasimetricBetweenness_induce_postulates`,
  `not_isSymmetricEnds_quasimetricBetweenness_induce`: strongly connected induced subdigraphs of
  $D_{p, p}$, their cardinality bounds, and their betweenness postulates.
- `nonInducedSubdigraphD33`, `nonInducedSubdigraphD33_le_induce`,
  `isStronglyConnected_nonInducedSubdigraphD33`,
  `not_hasUniqueLine_quasimetricBetweenness_nonInducedSubdigraphD33`,
  `exists_not_shift_or_symm_nonInducedSubdigraphD33`: non-induced strongly connected subdigraph of
  $D_{3, 3}$ failing **B'** and **F**.

## Source correspondence

- `arXiv:2509.11956v1` (`one_line.tex`, Section 2):
  - Line 295: `cycleDigraph`, `isStronglyConnected_cycleDigraph`, `dist_cycleDigraph`,
    `quasimetricBetweenness_cycleDigraph_iff`,
    `quasimetricBetweenness_cycleDigraph_eq_zmodCycleOrder`.
  - Lines 267--294: `vVertex`, `uVertex`, `eq_vVertex_or_eq_uVertex`, `duplicatedCycleDigraph`,
    `isStronglyConnected_duplicatedCycleDigraph`, `dist_duplicatedCycleDigraph`,
    `quasimetricBetweenness_duplicatedCycleDigraph_iff`,
    `quasimetricBetweenness_duplicatedCycleDigraph_set_eq`, `duplicatedCycleDigraph_three_u0_u1_v0`.
  - Lines 274, 297, 336--337: `CoversAllFibers`, `standardSubdigraphSet`,
    `standardSubdigraphSet_eq_range_union_image`, `coversAllFibers_standardSubdigraphSet`,
    `natCard_bounds_of_coversAllFibers`, `natCard_standardSubdigraphSet_bounds`,
    `isStronglyConnected_induce_of_coversAllFibers`,
    `coversAllFibers_of_isStronglyConnected_induce`,
    `dist_induce_eq_of_coversAllFibers`, `quasimetricBetweenness_induce_iff_of_coversAllFibers`,
    `hasUniqueLine_quasimetricBetweenness_induce`, `isTripleTotal_quasimetricBetweenness_induce`,
    `quasimetricBetweenness_induce_shift_or_symm`, `quasimetricBetweenness_induce_postulates`,
    `exists_cyclic_triple_quasimetricBetweenness_induce`,
    `not_isSymmetricEnds_quasimetricBetweenness_induce`.
  - Lines 274 and 302: `d33V`, `d33U0`, `d33U1`, `nonInducedSubdigraphD33`,
    `nonInducedSubdigraphD33_le_induce`, `nonInducedSubdigraphD33_ne_induce`,
    `isStronglyConnected_nonInducedSubdigraphD33`, `d33V_zero_notMem_line_nonInducedSubdigraphD33`,
    `not_hasUniqueLine_quasimetricBetweenness_nonInducedSubdigraphD33`,
    `quasimetricBetweenness_nonInducedSubdigraphD33_u0_u1_v0`,
    `exists_not_shift_or_symm_nonInducedSubdigraphD33`.

## Formalization Notes

1. In `arXiv:2509.11956v1` (`one_line.tex`, line 294), the displayed formula for $\mathcal{B}_d$ on
   $D_{p, p}$ repeats $v_i u_j u_i$ in place of $u_i u_j v_i$; repaired in
   `quasimetricBetweenness_duplicatedCycleDigraph_set_eq` and witnessed on $D_{3, 3}$ by
   `duplicatedCycleDigraph_three_u0_u1_v0`.
2. In `arXiv:2509.11956v1` (`one_line.tex`, lines 274 and 302), "strongly
   connected subdigraph of $D_{p, p}$" requires an *induced* subdigraph (as constructed on lines
   336--337); `nonInducedSubdigraphD33` witnesses failure of **B'** and **F** without inducedness.
-/

namespace Papers.arxiv_2509_11956

open Order.Betweenness Relation

@[expose] public section

section CycleDigraph

/-- The directed cycle digraph on `ZMod p`, with an arc $i \to j$ whenever $j = i + 1$. -/
def cycleDigraph (p : ℕ) : Digraph (ZMod p) where Adj i j := j = i + 1
lemma cycleDigraph_def (p : ℕ) : cycleDigraph p = ⟨fun i j ↦ j = i + 1⟩ := rfl
@[simp, grind =] theorem cycleDigraph_adj {p : ℕ} {i j : ZMod p} :
    (cycleDigraph p).Adj i j ↔ j = i + 1 := Iff.rfl

private lemma val_pos_of_ne_zero {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) : 0 < x.val :=
  Nat.pos_of_ne_zero fun h0 ↦ hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])

private lemma cycleDigraph_arrowWalk_of_eq_add {p : ℕ} :
    ∀ {k : ℕ} (i j : ZMod p), j = i + (k : ZMod p) →
      ∃ w : TauCeti.ArrowWalk (cycleDigraph p).AdjHom i j, w.length = k
  | 0, _, _, hj => by simp only [Nat.cast_zero, add_zero] at hj; cases hj; exact ⟨.nil _, rfl⟩
  | k + 1, i, j, hj => by
    obtain ⟨w, hw⟩ := cycleDigraph_arrowWalk_of_eq_add i (i + (k : ZMod p)) rfl
    exact ⟨w.cons ⟨by rw [cycleDigraph_adj, hj, Nat.cast_add, Nat.cast_one, add_assoc]⟩,
      by simpa using hw⟩

private lemma eq_add_length_of_cycleDigraph_arrowWalk {p : ℕ} {i j : ZMod p}
    (w : TauCeti.ArrowWalk (cycleDigraph p).AdjHom i j) : j = i + (w.length : ZMod p) := by
  induction w with
  | nil => simp
  | @cons x y q e ih =>
    calc y = x + 1 := e.down
      _ = (i + (TauCeti.ArrowWalk.length q : ZMod p)) + 1 := congrArg (· + 1) ih
      _ = i + ((TauCeti.ArrowWalk.length q + 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_add, Nat.cast_one, add_assoc]

/-- For every positive modulus $p$ (`[NeZero p]`), `cycleDigraph p` is strongly connected. -/
theorem isStronglyConnected_cycleDigraph (p : ℕ) [NeZero p] :
    (cycleDigraph p).IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun i j ↦ by
    obtain ⟨w, -⟩ := cycleDigraph_arrowWalk_of_eq_add (k := (j - i).val) i j
      (by rw [ZMod.natCast_zmod_val, add_sub_cancel])
    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨w⟩

/-- On `cycleDigraph p` (`[NeZero p]`), the directed distance from $i$ to $j$ is `(j - i).val`. -/
theorem dist_cycleDigraph (p : ℕ) [NeZero p] (i j : ZMod p) :
    (cycleDigraph p).dist i j = (j - i).val := by
  have hsc := isStronglyConnected_cycleDigraph p
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := cycleDigraph_arrowWalk_of_eq_add (k := (j - i).val) i j
      (by rw [ZMod.natCast_zmod_val, add_sub_cancel])
    exact (hsc.dist_le_length w).trans_eq hw
  · obtain ⟨w, -, hw⟩ := hsc.exists_isPath_length_eq_dist i j
    have hsub := sub_eq_iff_eq_add'.mpr (eq_add_length_of_cycleDigraph_arrowWalk w)
    exact (congrArg ZMod.val hsub).trans_le
      ((ZMod.val_natCast p w.length).trans_le ((Nat.mod_le _ _).trans_eq hw))

/-- Pointwise equivalence between `(cycleDigraph p).quasimetricBetweenness` and `zmodCycleOrder p`
for `[NeZero p]`. -/
theorem quasimetricBetweenness_cycleDigraph_iff {p : ℕ} [NeZero p] {i j k : ZMod p} :
    (cycleDigraph p).quasimetricBetweenness i j k ↔ zmodCycleOrder p i j k := by
  rw [Digraph.quasimetricBetweenness_iff, dist_cycleDigraph, dist_cycleDigraph, dist_cycleDigraph,
    zmodCycleOrder_iff]
  refine ⟨fun ⟨hij, hjk, hd⟩ ↦ ?_, fun ⟨l, t, s, hl, ht, hs, hsum, hj, hk, _⟩ ↦ ?_⟩
  · have hl_pos := val_pos_of_ne_zero (sub_ne_zero.mpr hij.symm)
    have ht_pos := val_pos_of_ne_zero (sub_ne_zero.mpr hjk.symm)
    have hki_lt : (k - i).val < p := ZMod.val_lt (k - i)
    refine ⟨(j - i).val, (k - j).val, p - (k - i).val, hl_pos, ht_pos, by omega, by omega,
      by rw [ZMod.natCast_zmod_val, add_sub_cancel],
      by rw [ZMod.natCast_zmod_val, add_sub_cancel], ?_⟩
    have hcast : (k - i) + (((p - (k - i).val : ℕ)) : ZMod p) = 0 := by
      conv_lhs => arg 1; rw [← ZMod.natCast_zmod_val (k - i)]
      rw [← Nat.cast_add, Nat.add_sub_of_le hki_lt.le, CharP.cast_eq_zero]
    calc i = k - ((k - i) + (((p - (k - i).val : ℕ)) : ZMod p)) +
          (((p - (k - i).val : ℕ)) : ZMod p) := by ring
      _ = k + (((p - (k - i).val : ℕ)) : ZMod p) := by rw [hcast, sub_zero]
  · have hji : (j - i).val = l := by
      rw [sub_eq_iff_eq_add'.mpr hj, ZMod.val_natCast p l, Nat.mod_eq_of_lt (by omega)]
    have hkj : (k - j).val = t := by
      rw [sub_eq_iff_eq_add'.mpr hk, ZMod.val_natCast p t, Nat.mod_eq_of_lt (by omega)]
    have hk' : k = i + ((l + t : ℕ) : ZMod p) := by rw [hk, hj, Nat.cast_add, add_assoc]
    have hki : (k - i).val = l + t := by
      rw [sub_eq_iff_eq_add'.mpr hk', ZMod.val_natCast p (l + t), Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_, by omega⟩
    · rintro rfl; simp only [sub_self, ZMod.val_zero] at hji; omega
    · rintro rfl; simp only [sub_self, ZMod.val_zero] at hkj; omega

/-- For `[NeZero p]`, `(cycleDigraph p).quasimetricBetweenness` equals `zmodCycleOrder p`. -/
theorem quasimetricBetweenness_cycleDigraph_eq_zmodCycleOrder (p : ℕ) [NeZero p] :
    (cycleDigraph p).quasimetricBetweenness = zmodCycleOrder p := by
  ext i j k; exact quasimetricBetweenness_cycleDigraph_iff

end CycleDigraph

section DuplicatedCycleDigraph

/-- The primary cycle vertex $v_i = (i, \mathrm{false})$ in `ZMod p × Bool`. -/
def vVertex (p : ℕ) (i : ZMod p) : ZMod p × Bool := (i, false)
lemma vVertex_def (p : ℕ) (i : ZMod p) : vVertex p i = (i, false) := rfl
@[simp, grind =] lemma vVertex_fst (p : ℕ) (i : ZMod p) : (vVertex p i).1 = i := rfl
@[simp, grind =] lemma vVertex_snd (p : ℕ) (i : ZMod p) : (vVertex p i).2 = false := rfl
@[simp] lemma vVertex_inj {p : ℕ} {i j : ZMod p} : vVertex p i = vVertex p j ↔ i = j := by
  simp [vVertex_def]

/-- The duplicated cycle vertex $u_i = (i, \mathrm{true})$ in `ZMod p × Bool`. -/
def uVertex (p : ℕ) (i : ZMod p) : ZMod p × Bool := (i, true)
lemma uVertex_def (p : ℕ) (i : ZMod p) : uVertex p i = (i, true) := rfl
@[simp, grind =] lemma uVertex_fst (p : ℕ) (i : ZMod p) : (uVertex p i).1 = i := rfl
@[simp, grind =] lemma uVertex_snd (p : ℕ) (i : ZMod p) : (uVertex p i).2 = true := rfl
@[simp] lemma uVertex_inj {p : ℕ} {i j : ZMod p} : uVertex p i = uVertex p j ↔ i = j := by
  simp [uVertex_def]
@[simp] lemma vVertex_ne_uVertex {p : ℕ} (i j : ZMod p) : vVertex p i ≠ uVertex p j := by
  simp [vVertex_def, uVertex_def]
@[simp] lemma uVertex_ne_vVertex {p : ℕ} (i j : ZMod p) : uVertex p i ≠ vVertex p j := by
  simp [vVertex_def, uVertex_def]

/-- Every vertex $x \in \mathbb{Z}_p \times \mathrm{Bool}$ is either $v_{x_1}$ or $u_{x_1}$. -/
theorem eq_vVertex_or_eq_uVertex {p : ℕ} (x : ZMod p × Bool) :
    x = vVertex p x.1 ∨ x = uVertex p x.1 := by
  rcases x with ⟨i, false | true⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- The duplicated cycle digraph $D_{p, p}$ on `ZMod p × Bool` ($x \to y \iff y_1 = x_1 + 1$). -/
def duplicatedCycleDigraph (p : ℕ) : Digraph (ZMod p × Bool) where Adj x y := y.1 = x.1 + 1
lemma duplicatedCycleDigraph_def (p : ℕ) :
    duplicatedCycleDigraph p = ⟨fun x y ↦ y.1 = x.1 + 1⟩ := rfl
@[simp, grind =] theorem duplicatedCycleDigraph_adj {p : ℕ} {x y : ZMod p × Bool} :
    (duplicatedCycleDigraph p).Adj x y ↔ y.1 = x.1 + 1 := Iff.rfl

/-- A subset $W \subseteq \mathbb{Z}_p \times \mathrm{Bool}$ covers all fibers if every residue
$i \in \mathbb{Z}_p$ occurs as the first coordinate of at least one vertex in $W$. -/
def CoversAllFibers {p : ℕ} (W : Set (ZMod p × Bool)) : Prop := ∀ i : ZMod p, ∃ x ∈ W, x.1 = i
lemma coversAllFibers_def {p : ℕ} (W : Set (ZMod p × Bool)) :
    CoversAllFibers W = ∀ i : ZMod p, ∃ x ∈ W, x.1 = i := rfl
@[simp, grind =] lemma coversAllFibers_iff {p : ℕ} {W : Set (ZMod p × Bool)} :
    CoversAllFibers W ↔ ∀ i : ZMod p, ∃ x ∈ W, x.1 = i := Iff.rfl

private lemma coversAllFibers_univ (p : ℕ) : CoversAllFibers (Set.univ : Set (ZMod p × Bool)) :=
  fun i ↦ ⟨vVertex p i, trivial, rfl⟩

private lemma induce_arrowWalk_of_coversAllFibers {p : ℕ} {W : Set (ZMod p × Bool)}
    (hW : CoversAllFibers W) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ (x y : W), y.1.1 = x.1.1 + (k : ZMod p) →
      ∃ w : TauCeti.ArrowWalk ((duplicatedCycleDigraph p).induce W).AdjHom x y, w.length = k
  | 0, hk => absurd hk (by omega)
  | 1, _ => fun x y hy ↦ ⟨(TauCeti.ArrowWalk.nil x).cons ⟨by simpa using hy⟩, rfl⟩
  | m + 2, _ => fun x y hy ↦ by
    obtain ⟨z, hzW, hz1⟩ := hW (x.1.1 + ((m + 1 : ℕ) : ZMod p))
    obtain ⟨q, hq⟩ := induce_arrowWalk_of_coversAllFibers hW (Nat.succ_pos m) x ⟨z, hzW⟩ hz1
    have hadj : ((duplicatedCycleDigraph p).induce W).Adj ⟨z, hzW⟩ y := by
      rw [Digraph.induce_adj, duplicatedCycleDigraph_adj]
      change y.1.1 = z.1 + 1; rw [hy, hz1]; push_cast; ring
    exact ⟨q.cons ⟨hadj⟩, by simpa using hq⟩

private lemma exists_induce_walk_length_eq {p : ℕ} (hp : 1 ≤ p) {W : Set (ZMod p × Bool)}
    (hW : CoversAllFibers W) (x y : W) :
    ∃ w : TauCeti.ArrowWalk ((duplicatedCycleDigraph p).induce W).AdjHom x y,
      w.length = if x.1 = y.1 then 0 else if x.1.1 = y.1.1 then p else (y.1.1 - x.1.1).val := by
  have : NeZero p := ⟨by omega⟩
  split_ifs with hxy h1
  · cases Subtype.ext hxy; exact ⟨.nil _, rfl⟩
  · exact induce_arrowWalk_of_coversAllFibers hW hp x y
      (by rw [← h1, CharP.cast_eq_zero, add_zero])
  · exact induce_arrowWalk_of_coversAllFibers hW
      (val_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1))) x y
      (by rw [ZMod.natCast_zmod_val, add_sub_cancel])

private lemma isStronglyConnected_induce_of_coversAllFibers_one_le {p : ℕ} (hp : 1 ≤ p)
    {W : Set (ZMod p × Bool)} (hW : CoversAllFibers W) :
    ((duplicatedCycleDigraph p).induce W).IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun x y ↦
    let ⟨w, _⟩ := exists_induce_walk_length_eq hp hW x y
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨w⟩

/-- For every `p ≥ 1`, `duplicatedCycleDigraph p` is strongly connected. -/
theorem isStronglyConnected_duplicatedCycleDigraph {p : ℕ} (hp : 1 ≤ p) :
    (duplicatedCycleDigraph p).IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun x y ↦ by
    obtain ⟨w, -⟩ := Digraph.reflTransGen_induce_iff.mp
      (isStronglyConnected_induce_of_coversAllFibers_one_le hp (coversAllFibers_univ p)
        ⟨x, trivial⟩ ⟨y, trivial⟩)
    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨w⟩

private lemma duplicatedCycleDigraph_walk_length_ge {p : ℕ} (hp : 1 ≤ p) {x y : ZMod p × Bool}
    (w : TauCeti.ArrowWalk (duplicatedCycleDigraph p).AdjHom x y) :
    (if x = y then 0 else if x.1 = y.1 then p else (y.1 - x.1).val) ≤ w.length := by
  have : NeZero p := ⟨by omega⟩
  let π : (duplicatedCycleDigraph p).Hom (cycleDigraph p) := ⟨Prod.fst, id⟩
  have hmod : y.1 = x.1 + (w.length : ZMod p) := by
    change π y = π x + (w.length : ZMod p); rw [← π.length_mapArrowWalk w]
    exact eq_add_length_of_cycleDigraph_arrowWalk (π.mapArrowWalk w)
  have hsub : y.1 - x.1 = (w.length : ZMod p) := sub_eq_iff_eq_add'.mpr hmod
  split_ifs with hxy h1
  · exact Nat.zero_le _
  · have hlen_pos : 0 < w.length := Nat.pos_of_ne_zero fun h0 ↦
      hxy (@Quiver.Path.eq_of_length_zero _ ⟨(duplicatedCycleDigraph p).AdjHom⟩ x y w h0)
    exact Nat.le_of_dvd hlen_pos ((ZMod.natCast_eq_zero_iff w.length p).mp
      (by simpa [h1] using hsub.symm))
  · exact (congrArg ZMod.val hsub).trans_le
      ((ZMod.val_natCast p w.length).trans_le (Nat.mod_le _ _))

/-- Exact shortest-path directed distance on `duplicatedCycleDigraph p` for `p ≥ 2`. -/
theorem dist_duplicatedCycleDigraph {p : ℕ} (hp : 2 ≤ p) (x y : ZMod p × Bool) :
    (duplicatedCycleDigraph p).dist x y =
      if x = y then 0 else if x.1 = y.1 then p else (y.1 - x.1).val := by
  have hsc := isStronglyConnected_duplicatedCycleDigraph (by omega : 1 ≤ p)
  let φ : ((duplicatedCycleDigraph p).induce Set.univ).Hom (duplicatedCycleDigraph p) :=
    ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_induce_walk_length_eq (by omega) (coversAllFibers_univ p)
      ⟨x, trivial⟩ ⟨y, trivial⟩
    exact (hsc.dist_le_length (φ.mapArrowWalk w)).trans_eq ((φ.length_mapArrowWalk w).trans hw)
  · obtain ⟨w, -, hw⟩ := hsc.exists_isPath_length_eq_dist x y
    exact (duplicatedCycleDigraph_walk_length_ge (by omega) w).trans_eq hw

private lemma dist_duplicatedCycleDigraph_of_ne_fst {p : ℕ} (hp : 2 ≤ p) {x y : ZMod p × Bool}
    (h1 : x.1 ≠ y.1) : (duplicatedCycleDigraph p).dist x y = (y.1 - x.1).val := by
  rw [dist_duplicatedCycleDigraph hp, ite_eq_right (fun h ↦ h1 (congrArg Prod.fst h)),
    ite_eq_right h1]

/-- Characterization of `(duplicatedCycleDigraph p).quasimetricBetweenness` for `2 ≤ p`: a triple
`(x, y, z)` lies in $\mathcal{B}_d$ iff either `(x.1, y.1, z.1)` lies in `zmodCycleOrder p`, or `x`
and `z` are distinct twins in the same fiber and `y` lies in a different fiber. -/
theorem quasimetricBetweenness_duplicatedCycleDigraph_iff {p : ℕ} (hp : 2 ≤ p)
    {x y z : ZMod p × Bool} :
    (duplicatedCycleDigraph p).quasimetricBetweenness x y z ↔
      zmodCycleOrder p x.1 y.1 z.1 ∨ (x ≠ z ∧ x.1 = z.1 ∧ y.1 ≠ x.1) := by
  have : NeZero p := ⟨by omega⟩
  have hsc := isStronglyConnected_duplicatedCycleDigraph (by omega : 1 ≤ p)
  rcases eq_or_ne x.1 z.1 with hxz1 | hxz1
  · have hnot_cyc := (isStrictCycleOrder_zmodCycleOrder p).isStrictTriple.not_self_ends
      (a := z.1) (b := y.1)
    rw [show (zmodCycleOrder p x.1 y.1 z.1 ∨ (x ≠ z ∧ x.1 = z.1 ∧ y.1 ≠ x.1)) ↔
        (x ≠ z ∧ y.1 ≠ z.1) by
      rw [hxz1]; exact ⟨fun h ↦ h.elim (fun hc ↦ (hnot_cyc hc).elim) fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
        fun ⟨h1, h3⟩ ↦ Or.inr ⟨h1, rfl, h3⟩⟩]
    refine ⟨fun h ↦ ?_, fun ⟨hxz, hyz1⟩ ↦ ?_⟩
    · have hxz : x ≠ z := (hsc.isStrictTriple_quasimetricBetweenness h).2.2
      refine ⟨hxz, fun hyz1 ↦ ?_⟩; rcases h with ⟨hxy, hyz, -⟩
      rcases x with ⟨ix, bx⟩; rcases y with ⟨iy, by_⟩; rcases z with ⟨iz, bz⟩
      simp only at hxz1 hyz1; subst hxz1 hyz1
      cases bx <;> cases by_ <;> cases bz <;> simp_all
    · have hxy1 : x.1 ≠ y.1 := fun h ↦ hyz1 (h.symm.trans hxz1)
      rw [Digraph.quasimetricBetweenness_iff, dist_duplicatedCycleDigraph_of_ne_fst hp hxy1,
        dist_duplicatedCycleDigraph_of_ne_fst hp hyz1, dist_duplicatedCycleDigraph hp,
        ite_eq_right hxz, ite_eq_left hxz1]
      refine ⟨fun h ↦ hxy1 (congrArg Prod.fst h), fun h ↦ hyz1 (congrArg Prod.fst h), ?_⟩
      rw [hxz1, show z.1 - y.1 = -(y.1 - z.1) by ring, ZMod.neg_val,
        ite_eq_right (sub_ne_zero.mpr hyz1)]
      have := ZMod.val_lt (y.1 - z.1); omega
  · rw [show (zmodCycleOrder p x.1 y.1 z.1 ∨ (x ≠ z ∧ x.1 = z.1 ∧ y.1 ≠ x.1)) ↔
        zmodCycleOrder p x.1 y.1 z.1 from
      ⟨fun h ↦ h.elim id fun ⟨_, h1, _⟩ ↦ (hxz1 h1).elim, Or.inl⟩,
      ← quasimetricBetweenness_cycleDigraph_iff, Digraph.quasimetricBetweenness_iff,
      Digraph.quasimetricBetweenness_iff, dist_duplicatedCycleDigraph_of_ne_fst hp hxz1,
      dist_cycleDigraph, dist_cycleDigraph, dist_cycleDigraph]
    have hzx_lt : (z.1 - x.1).val < p := ZMod.val_lt _
    refine ⟨fun ⟨hxy, hyz, hd⟩ ↦ ?_, fun ⟨hxy1, hyz1, hd⟩ ↦ ?_⟩
    · rw [dist_duplicatedCycleDigraph hp, dist_duplicatedCycleDigraph hp, ite_eq_right hxy,
        ite_eq_right hyz] at hd
      have hxy1 : x.1 ≠ y.1 := fun h1 ↦ by rw [ite_eq_left h1] at hd; omega
      have hyz1 : y.1 ≠ z.1 := fun h2 ↦ by rw [ite_eq_right hxy1, ite_eq_left h2] at hd; omega
      rw [ite_eq_right hxy1, ite_eq_right hyz1] at hd; exact ⟨hxy1, hyz1, hd⟩
    · rw [dist_duplicatedCycleDigraph_of_ne_fst hp hxy1,
        dist_duplicatedCycleDigraph_of_ne_fst hp hyz1]
      exact ⟨fun h ↦ hxy1 (congrArg Prod.fst h), fun h ↦ hyz1 (congrArg Prod.fst h), hd⟩

/-- Explicit set-union description of `(duplicatedCycleDigraph p).quasimetricBetweenness` (`2 ≤ p`)
into cyclic-fiber triples over `zmodCycleOrder p` and the four twin-endpoint patterns
$(v_i, v_j, u_i)$, $(v_i, u_j, u_i)$, $(u_i, v_j, v_i)$, and $(u_i, u_j, v_i)$ for $i \neq j$. -/
theorem quasimetricBetweenness_duplicatedCycleDigraph_set_eq {p : ℕ} (hp : 2 ≤ p) :
    {t : (ZMod p × Bool) × (ZMod p × Bool) × (ZMod p × Bool) |
        (duplicatedCycleDigraph p).quasimetricBetweenness t.1 t.2.1 t.2.2} =
      {t | ∃ i j k : ZMod p, zmodCycleOrder p i j k ∧ t.1 ∈ ({vVertex p i, uVertex p i} : Set _) ∧
          t.2.1 ∈ ({vVertex p j, uVertex p j} : Set _) ∧
          t.2.2 ∈ ({vVertex p k, uVertex p k} : Set _)} ∪
        {t | ∃ i j : ZMod p, i ≠ j ∧ t ∈ ({(vVertex p i, vVertex p j, uVertex p i),
          (vVertex p i, uVertex p j, uVertex p i), (uVertex p i, vVertex p j, vVertex p i),
          (uVertex p i, uVertex p j, vVertex p i)} : Set _)} := by
  ext ⟨x, y, z⟩; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, quasimetricBetweenness_duplicatedCycleDigraph_iff hp]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hcyc | ⟨hxz, hxz1, hyx1⟩
    · exact Or.inl ⟨x.1, y.1, z.1, hcyc, eq_vVertex_or_eq_uVertex x,
        eq_vVertex_or_eq_uVertex y, eq_vVertex_or_eq_uVertex z⟩
    · refine Or.inr ⟨x.1, y.1, hyx1.symm, ?_⟩
      rcases x with ⟨i, bx⟩; rcases y with ⟨j, by_⟩; rcases z with ⟨k, bz⟩
      simp only at hxz1; subst hxz1
      cases bx <;> cases by_ <;> cases bz <;> simp_all [vVertex_def, uVertex_def]
  · rcases h with ⟨i, j, k, hcyc, hx, hy, hz⟩ | ⟨i, j, hij, ht⟩
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        exact Or.inl hcyc
    · rcases ht with h | h | h | h <;> cases h <;>
        exact Or.inr (by simp [vVertex_def, uVertex_def, hij.symm])

/-- Statement-discrepancy witness on $D_{3, 3}$: $(u_0, u_1, v_0)$ satisfies
`(duplicatedCycleDigraph 3).quasimetricBetweenness`, whereas $(u_0, u_1, v_0)$ is absent from the
literal union where $(v_i, u_j, u_i)$ is repeated in place of $(u_i, u_j, v_i)$. -/
theorem duplicatedCycleDigraph_three_u0_u1_v0 :
    (duplicatedCycleDigraph 3).quasimetricBetweenness (uVertex 3 0) (uVertex 3 1) (vVertex 3 0) ∧
    (uVertex 3 0, uVertex 3 1, vVertex 3 0) ∉
      ({t | ∃ i j k : ZMod 3, zmodCycleOrder 3 i j k ∧ t.1 ∈ ({vVertex 3 i, uVertex 3 i} : Set _) ∧
          t.2.1 ∈ ({vVertex 3 j, uVertex 3 j} : Set _) ∧
          t.2.2 ∈ ({vVertex 3 k, uVertex 3 k} : Set _)} ∪
        {t | ∃ i j : ZMod 3, i ≠ j ∧ t ∈ ({(vVertex 3 i, vVertex 3 j, uVertex 3 i),
          (vVertex 3 i, uVertex 3 j, uVertex 3 i), (uVertex 3 i, vVertex 3 j, vVertex 3 i),
          (vVertex 3 i, uVertex 3 j, uVertex 3 i)} : Set _)}) := by
  refine ⟨(quasimetricBetweenness_duplicatedCycleDigraph_iff (by omega)).mpr
    (Or.inr ⟨uVertex_ne_vVertex 0 0, rfl, by decide⟩), ?_⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (⟨i, j, k, hcyc, h1, _, h3⟩ | ⟨i, j, _, h⟩)
  · have hi : (0 : ZMod 3) = i := h1.elim (congrArg Prod.fst) (congrArg Prod.fst)
    have hk : (0 : ZMod 3) = k := h3.elim (congrArg Prod.fst) (congrArg Prod.fst)
    exact (isStrictCycleOrder_zmodCycleOrder 3).isStrictTriple.ne_ends hcyc (hi.symm.trans hk)
  · rcases h with h | h | h | h <;> simp [vVertex_def, uVertex_def] at h

end DuplicatedCycleDigraph

section InducedSubdigraphs

/-- The canonical vertex subset $\{v_0, \ldots, v_{p-1}\} \cup \{u_i \mid i \in I\}$ of
`ZMod p × Bool` associated to $I \subseteq \mathbb{Z}_p$. -/
def standardSubdigraphSet (p : ℕ) (I : Set (ZMod p)) : Set (ZMod p × Bool) :=
  {x | x.2 = false ∨ x.1 ∈ I}
lemma standardSubdigraphSet_def (p : ℕ) (I : Set (ZMod p)) :
    standardSubdigraphSet p I = {x | x.2 = false ∨ x.1 ∈ I} := rfl
@[simp, grind =] lemma mem_standardSubdigraphSet_iff {p : ℕ} {I : Set (ZMod p)}
    {x : ZMod p × Bool} : x ∈ standardSubdigraphSet p I ↔ x.2 = false ∨ x.1 ∈ I := Iff.rfl
/-- Every primary vertex $v_i$ belongs to `standardSubdigraphSet p I`. -/
theorem vVertex_mem_standardSubdigraphSet (p : ℕ) (I : Set (ZMod p)) (i : ZMod p) :
    vVertex p i ∈ standardSubdigraphSet p I := Or.inl rfl
/-- A duplicated vertex $u_i$ belongs to `standardSubdigraphSet p I` if and only if $i \in I$. -/
theorem uVertex_mem_standardSubdigraphSet_iff {p : ℕ} {I : Set (ZMod p)} {i : ZMod p} :
    uVertex p i ∈ standardSubdigraphSet p I ↔ i ∈ I := by simp [uVertex_def]
/-- Set-union decomposition `standardSubdigraphSet p I = range (vVertex p) ∪ uVertex p '' I`. -/
theorem standardSubdigraphSet_eq_range_union_image (p : ℕ) (I : Set (ZMod p)) :
    standardSubdigraphSet p I = Set.range (vVertex p) ∪ uVertex p '' I := by
  ext ⟨i, false | true⟩ <;> simp [vVertex_def, uVertex_def]
/-- `standardSubdigraphSet p I` covers every fiber $i \in \mathbb{Z}_p$ via $v_i$. -/
theorem coversAllFibers_standardSubdigraphSet (p : ℕ) (I : Set (ZMod p)) :
    CoversAllFibers (standardSubdigraphSet p I) :=
  fun i ↦ ⟨vVertex p i, vVertex_mem_standardSubdigraphSet p I i, rfl⟩

/-- Any subset $W \subseteq \mathbb{Z}_p \times \mathrm{Bool}$ (`1 ≤ p`) covering all fibers
satisfies $p \le |W| \le 2p$. -/
theorem natCard_bounds_of_coversAllFibers {p : ℕ} (hp : 1 ≤ p) {W : Set (ZMod p × Bool)}
    (hW : CoversAllFibers W) : p ≤ Nat.card W ∧ Nat.card W ≤ 2 * p := by
  classical
  have : NeZero p := ⟨by omega⟩
  let : Fintype W := Fintype.ofFinite W
  have hsurj : Function.Surjective (fun x : W ↦ x.1.1) := fun i ↦
    let ⟨x, hxW, hx1⟩ := hW i; ⟨⟨x, hxW⟩, hx1⟩
  rw [Nat.card_eq_fintype_card]
  exact ⟨(ZMod.card p).symm.trans_le (Fintype.card_le_of_surjective _ hsurj),
    (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq
      (by simp [Fintype.card_prod, mul_comm])⟩

/-- For `1 ≤ p` and $I \subseteq \mathbb{Z}_p$, `standardSubdigraphSet p I` has size in $[p, 2p]$.
-/
theorem natCard_standardSubdigraphSet_bounds {p : ℕ} (hp : 1 ≤ p) (I : Set (ZMod p)) :
    p ≤ Nat.card (standardSubdigraphSet p I) ∧ Nat.card (standardSubdigraphSet p I) ≤ 2 * p :=
  natCard_bounds_of_coversAllFibers hp (coversAllFibers_standardSubdigraphSet p I)

section InducedFiberAPI
variable {p : ℕ} {W : Set (ZMod p × Bool)}

/-- For `2 ≤ p` and `CoversAllFibers W`, `(duplicatedCycleDigraph p).induce W` is strongly
connected. -/
theorem isStronglyConnected_induce_of_coversAllFibers (hp : 2 ≤ p) (hW : CoversAllFibers W) :
    ((duplicatedCycleDigraph p).induce W).IsStronglyConnected :=
  isStronglyConnected_induce_of_coversAllFibers_one_le (by omega) hW

/-- Conversely, for `2 ≤ p`, every nontrivial strongly connected induced subdigraph
`(duplicatedCycleDigraph p).induce W` covers all fibers of `ZMod p`. -/
theorem coversAllFibers_of_isStronglyConnected_induce (hp : 2 ≤ p) [Nontrivial W]
    (hsc : ((duplicatedCycleDigraph p).induce W).IsStronglyConnected) : CoversAllFibers W := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨x₀, -⟩ := exists_pair_ne W
  have hstep (w : W) : ∃ z : W, z.1.1 = w.1.1 + 1 := by
    obtain ⟨u, hu⟩ := exists_ne w
    have hwu : ReflTransGen ((duplicatedCycleDigraph p).induce W).Adj w u := hsc w u
    induction hwu using ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hu
    | @head a b hab _ _ =>
      rw [Digraph.induce_adj, duplicatedCycleDigraph_adj] at hab; exact ⟨b, hab⟩
  have hiter (n : ℕ) : ∃ z : W, z.1.1 = x₀.1.1 + (n : ZMod p) := by
    induction n with
    | zero => exact ⟨x₀, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih; obtain ⟨z', hz'⟩ := hstep z
      exact ⟨z', by rw [hz', hz, Nat.cast_add, Nat.cast_one, add_assoc]⟩
  intro i; obtain ⟨z, hz⟩ := hiter (i - x₀.1.1).val
  exact ⟨z.1, z.2, by rw [hz, ZMod.natCast_zmod_val, add_sub_cancel]⟩

/-- For `2 ≤ p` and `CoversAllFibers W`, `(duplicatedCycleDigraph p).induce W` is isometric in
`duplicatedCycleDigraph p`. -/
theorem dist_induce_eq_of_coversAllFibers (hp : 2 ≤ p) (hW : CoversAllFibers W) (x y : W) :
    ((duplicatedCycleDigraph p).induce W).dist x y = (duplicatedCycleDigraph p).dist x.1 y.1 := by
  have hscW := isStronglyConnected_induce_of_coversAllFibers hp hW
  have hscD := isStronglyConnected_duplicatedCycleDigraph (by omega : 1 ≤ p)
  let φ : ((duplicatedCycleDigraph p).induce W).Hom (duplicatedCycleDigraph p) :=
    ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_induce_walk_length_eq (by omega) hW x y
    rw [dist_duplicatedCycleDigraph hp]; exact (hscW.dist_le_length w).trans_eq hw
  · rw [← Nat.cast_le (α := ℕ∞), hscD.natCast_dist_eq_edist, hscW.natCast_dist_eq_edist]
    exact φ.edist_le x y

/-- For `2 ≤ p` and `CoversAllFibers W`, `((duplicatedCycleDigraph p).induce W)` restricts
`(duplicatedCycleDigraph p).quasimetricBetweenness` along `Subtype.val`. -/
theorem quasimetricBetweenness_induce_iff_of_coversAllFibers (hp : 2 ≤ p) (hW : CoversAllFibers W)
    {x y z : W} : ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness x y z ↔
      (duplicatedCycleDigraph p).quasimetricBetweenness x.1 y.1 z.1 := by
  rw [Digraph.quasimetricBetweenness_iff, Digraph.quasimetricBetweenness_iff,
    dist_induce_eq_of_coversAllFibers hp hW, dist_induce_eq_of_coversAllFibers hp hW,
    dist_induce_eq_of_coversAllFibers hp hW, ne_eq, Subtype.ext_iff, ne_eq, Subtype.ext_iff]

/-- Every strongly connected induced subdigraph of `duplicatedCycleDigraph p` (`2 ≤ p`) defines a
quasimetric betweenness with a unique Chen--Chvátal line (`HasUniqueLine`, Postulate **B'**). -/
theorem hasUniqueLine_quasimetricBetweenness_induce (hp : 2 ≤ p)
    (hsc : ((duplicatedCycleDigraph p).induce W).IsStronglyConnected) :
    HasUniqueLine ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness := by
  have : NeZero p := ⟨by omega⟩
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · exact fun a b hab ↦ absurd (Subsingleton.elim a b) hab
  · have hW : CoversAllFibers W := coversAllFibers_of_isStronglyConnected_induce hp hsc
    intro a b hab; ext x; simp only [Set.mem_univ, iff_true, mem_line_iff]
    rcases eq_or_ne x a with rfl | hxa; · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    rcases eq_or_ne x b with rfl | hxb; · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    simp only [quasimetricBetweenness_induce_iff_of_coversAllFibers hp hW,
      quasimetricBetweenness_duplicatedCycleDigraph_iff hp]
    have hab' : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    have hxa' : x.1 ≠ a.1 := Subtype.coe_ne_coe.mpr hxa
    have hxb' : x.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hxb
    rcases eq_or_ne a.1.1 b.1.1 with hab1 | hab1
    · have hxa1 : x.1.1 ≠ a.1.1 := fun hx1 ↦ by
        rcases a with ⟨⟨ia, ba⟩, _⟩; rcases b with ⟨⟨ib, bb⟩, _⟩; rcases x with ⟨⟨ix, bx⟩, _⟩
        simp only at hab1 hx1 hab' hxa' hxb'; subst hab1 hx1
        cases ba <;> cases bb <;> cases bx <;> simp_all
      exact Or.inr (Or.inl (Or.inr ⟨hab', hab1, hxa1⟩))
    · rcases eq_or_ne x.1.1 a.1.1 with hxa1 | hxa1
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hxa'.symm, hxa1.symm, hab1.symm⟩)))
      · rcases eq_or_ne x.1.1 b.1.1 with hxb1 | hxb1
        · exact Or.inl (Or.inr ⟨hxb', hxb1, fun hax1 ↦ hab1 (hax1.trans hxb1)⟩)
        · rcases mem_line_iff.mp
              ((isStrictCycleOrder_zmodCycleOrder p).hasUniqueLine.mem_line hab1 x.1.1) with
            h1 | h2 | h3 | h4 | h5
          exacts [Or.inl (Or.inl h1), Or.inr (Or.inl (Or.inl h2)),
            Or.inr (Or.inr (Or.inl (Or.inl h3))), absurd h4 hxa1, absurd h5 hxb1]

/-- Every strongly connected induced subdigraph of `duplicatedCycleDigraph p` (`2 ≤ p`) satisfies
Postulate **B** (`IsTripleTotal`). -/
theorem isTripleTotal_quasimetricBetweenness_induce (hp : 2 ≤ p)
    (hsc : ((duplicatedCycleDigraph p).induce W).IsStronglyConnected) :
    IsTripleTotal ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness :=
  (hasUniqueLine_quasimetricBetweenness_induce hp hsc).isTripleTotal

/-- Every strongly connected induced subdigraph of `duplicatedCycleDigraph p` (`2 ≤ p`) satisfies
the flip-or-shift Postulate **F**: `r a b c → r b c a ∨ r c b a`. -/
theorem quasimetricBetweenness_induce_shift_or_symm (hp : 2 ≤ p)
    (hsc : ((duplicatedCycleDigraph p).induce W).IsStronglyConnected) ⦃a b c : W⦄
    (habc : ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness a b c) :
    ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness b c a ∨
      ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness c b a := by
  obtain ⟨hab, hbc, hac⟩ := hsc.isStrictTriple_quasimetricBetweenness habc
  have hnbac := hsc.isLeftAsymm_quasimetricBetweenness habc
  rcases mem_line_iff.mp
      ((hasUniqueLine_quasimetricBetweenness_induce hp hsc).mem_line hab.symm c) with
    hcba | hbca | hbac | hcb | hca
  exacts [Or.inr hcba, Or.inl hbca, absurd hbac hnbac, absurd hcb.symm hbc, absurd hca.symm hac]

/-- Combined postulate theorem for strongly connected induced subdigraphs of
`duplicatedCycleDigraph p` (`2 ≤ p`): `quasimetricBetweenness` satisfies **B'**, **B**, **C**,
**C'**, **D**, **2**, and **F**. -/
theorem quasimetricBetweenness_induce_postulates (hp : 2 ≤ p)
    (hsc : ((duplicatedCycleDigraph p).induce W).IsStronglyConnected) :
    let r := ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness
    HasUniqueLine r ∧ IsTripleTotal r ∧ IsRightAsymm r ∧ IsLeftAsymm r ∧
      IsStrictTriple r ∧ IsInnerRightTrans r ∧ (∀ ⦃a b c : W⦄, r a b c → r b c a ∨ r c b a) :=
  ⟨hasUniqueLine_quasimetricBetweenness_induce hp hsc,
    isTripleTotal_quasimetricBetweenness_induce hp hsc,
    hsc.isRightAsymm_quasimetricBetweenness, hsc.isLeftAsymm_quasimetricBetweenness,
    hsc.isStrictTriple_quasimetricBetweenness, hsc.isInnerRightTrans_quasimetricBetweenness,
    quasimetricBetweenness_induce_shift_or_symm hp hsc⟩

/-- For `3 ≤ p` and `CoversAllFibers W`, `(duplicatedCycleDigraph p).induce W` contains a cyclic
triple $(a, b, c)$ satisfying `r a b c ∧ r b c a ∧ r c a b`. -/
theorem exists_cyclic_triple_quasimetricBetweenness_induce (hp : 3 ≤ p) (hW : CoversAllFibers W) :
    ∃ a b c : W, ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness a b c ∧
      ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness b c a ∧
      ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness c a b := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨x₀, hx₀W, hx₀⟩ := hW 0; obtain ⟨x₁, hx₁W, hx₁⟩ := hW 1; obtain ⟨x₂, hx₂W, hx₂⟩ := hW 2
  have h012 : zmodCycleOrder p 0 1 2 := by
    refine ⟨1, 1, p - 2, by omega, by omega, by omega, by omega, by simp, by norm_num, ?_⟩
    exact (by rw [← Nat.cast_ofNat, ← Nat.cast_add, show 2 + (p - 2) = p by omega,
      CharP.cast_eq_zero] : (2 : ZMod p) + ((p - 2 : ℕ) : ZMod p) = 0).symm
  have h120 := (isStrictCycleOrder_zmodCycleOrder p).isCyclicShift h012
  have h201 := (isStrictCycleOrder_zmodCycleOrder p).isCyclicShift h120
  have hlift {a b c : W} (h : zmodCycleOrder p a.1.1 b.1.1 c.1.1) :
      ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness a b c :=
    (quasimetricBetweenness_induce_iff_of_coversAllFibers (by omega) hW).mpr
      ((quasimetricBetweenness_duplicatedCycleDigraph_iff (by omega)).mpr (Or.inl h))
  exact ⟨⟨x₀, hx₀W⟩, ⟨x₁, hx₁W⟩, ⟨x₂, hx₂W⟩, hlift (by simpa [hx₀, hx₁, hx₂] using h012),
    hlift (by simpa [hx₁, hx₂, hx₀] using h120), hlift (by simpa [hx₂, hx₀, hx₁] using h201)⟩

/-- For `3 ≤ p` and `CoversAllFibers W`, `((duplicatedCycleDigraph p).induce W)` violates endpoint
symmetry **A** (`¬ IsSymmetricEnds`). -/
theorem not_isSymmetricEnds_quasimetricBetweenness_induce (hp : 3 ≤ p) (hW : CoversAllFibers W) :
    ¬ IsSymmetricEnds ((duplicatedCycleDigraph p).induce W).quasimetricBetweenness := fun hsymm ↦ by
  have hsc := isStronglyConnected_induce_of_coversAllFibers (by omega) hW
  obtain ⟨a, b, c, habc, hbca, -⟩ := exists_cyclic_triple_quasimetricBetweenness_induce hp hW
  exact hsc.isLeftAsymm_quasimetricBetweenness hbca (hsymm habc)

end InducedFiberAPI
end InducedSubdigraphs

section NonInducedCounterexample

private abbrev d33Set : Set (ZMod 3 × Bool) := standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3))

/-- The primary vertex $v_i$ (`i : ZMod 3`) inside `standardSubdigraphSet 3 {0, 1}`. -/
def d33V (i : ZMod 3) : standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3)) :=
  ⟨vVertex 3 i, vVertex_mem_standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3)) i⟩
lemma d33V_def (i : ZMod 3) :
    d33V i = ⟨vVertex 3 i, vVertex_mem_standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3)) i⟩ := rfl
@[simp, grind =] lemma coe_d33V (i : ZMod 3) : (d33V i : ZMod 3 × Bool) = vVertex 3 i := rfl

/-- The duplicated vertex $u_0$ inside `standardSubdigraphSet 3 {0, 1}`. -/
def d33U0 : standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3)) :=
  ⟨uVertex 3 0, uVertex_mem_standardSubdigraphSet_iff.mpr (Or.inl rfl)⟩
lemma d33U0_def :
    d33U0 = ⟨uVertex 3 0, uVertex_mem_standardSubdigraphSet_iff.mpr (Or.inl rfl)⟩ := rfl
@[simp, grind =] lemma coe_d33U0 : (d33U0 : ZMod 3 × Bool) = uVertex 3 0 := rfl

/-- The duplicated vertex $u_1$ inside `standardSubdigraphSet 3 {0, 1}`. -/
def d33U1 : standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3)) :=
  ⟨uVertex 3 1, uVertex_mem_standardSubdigraphSet_iff.mpr (Or.inr rfl)⟩
lemma d33U1_def :
    d33U1 = ⟨uVertex 3 1, uVertex_mem_standardSubdigraphSet_iff.mpr (Or.inr rfl)⟩ := rfl
@[simp, grind =] lemma coe_d33U1 : (d33U1 : ZMod 3 × Bool) = uVertex 3 1 := rfl

/-- Non-induced strongly connected subdigraph of $D_{3, 3}$ on `{v₀, v₁, v₂, u₀, u₁}` with the six
directed arcs `v₀ → v₁`, `v₁ → v₂`, `v₂ → u₀`, `u₀ → u₁`, `u₁ → v₂`, and `v₂ → v₀`. -/
def nonInducedSubdigraphD33 : Digraph (standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3))) where
  Adj x y :=
    (x = d33V 0 ∧ y = d33V 1) ∨ (x = d33V 1 ∧ y = d33V 2) ∨ (x = d33V 2 ∧ y = d33U0) ∨
    (x = d33U0 ∧ y = d33U1) ∨ (x = d33U1 ∧ y = d33V 2) ∨ (x = d33V 2 ∧ y = d33V 0)
lemma nonInducedSubdigraphD33_def :
    nonInducedSubdigraphD33 =
      ⟨fun x y ↦
        (x = d33V 0 ∧ y = d33V 1) ∨ (x = d33V 1 ∧ y = d33V 2) ∨ (x = d33V 2 ∧ y = d33U0) ∨
        (x = d33U0 ∧ y = d33U1) ∨ (x = d33U1 ∧ y = d33V 2) ∨ (x = d33V 2 ∧ y = d33V 0)⟩ := rfl
@[simp, grind =] theorem nonInducedSubdigraphD33_adj
    {x y : standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3))} :
    nonInducedSubdigraphD33.Adj x y ↔
      (x = d33V 0 ∧ y = d33V 1) ∨ (x = d33V 1 ∧ y = d33V 2) ∨ (x = d33V 2 ∧ y = d33U0) ∨
      (x = d33U0 ∧ y = d33U1) ∨ (x = d33U1 ∧ y = d33V 2) ∨ (x = d33V 2 ∧ y = d33V 0) := Iff.rfl

private instance instDecidableRelNonInducedSubdigraphD33 :
    DecidableRel nonInducedSubdigraphD33.Adj := fun x y ↦
  inferInstanceAs <| Decidable <|
    (x = d33V 0 ∧ y = d33V 1) ∨ (x = d33V 1 ∧ y = d33V 2) ∨ (x = d33V 2 ∧ y = d33U0) ∨
    (x = d33U0 ∧ y = d33U1) ∨ (x = d33U1 ∧ y = d33V 2) ∨ (x = d33V 2 ∧ y = d33V 0)

private def d33List : List d33Set := [d33V 0, d33V 1, d33V 2, d33U0, d33U1]

private lemma mem_d33List (x : d33Set) : x ∈ d33List := by
  rcases x with ⟨⟨i, false | true⟩, hx⟩
  · fin_cases i <;> [exact .head _; exact .tail _ (.head _); exact .tail _ (.tail _ (.head _))]
  · rcases (by simpa [mem_standardSubdigraphSet_iff] using hx : i = 0 ∨ i = 1) with rfl | rfl
    exacts [.tail _ (.tail _ (.tail _ (.head _))),
      .tail _ (.tail _ (.tail _ (.tail _ (.head _))))]

private def d33ReachIn : ℕ → d33Set → d33Set → Bool
  | 0, x, y => decide (y = x)
  | n + 1, x, y => d33List.any fun z ↦ d33ReachIn n x z && decide (nonInducedSubdigraphD33.Adj z y)

private lemma d33ReachIn_iff_exists_arrowWalk {x : d33Set} :
    ∀ (n : ℕ) (y : d33Set), d33ReachIn n x y = true ↔
      ∃ w : TauCeti.ArrowWalk nonInducedSubdigraphD33.AdjHom x y, w.length = n
  | 0, y => by
    simp only [d33ReachIn, decide_eq_true_eq]
    exact ⟨fun h ↦ by cases h; exact ⟨.nil _, rfl⟩, fun ⟨w, hw⟩ ↦
      (@Quiver.Path.eq_of_length_zero _ ⟨nonInducedSubdigraphD33.AdjHom⟩ x y w hw).symm⟩
  | n + 1, y => by
    simp only [d33ReachIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨z, _, hz, hadj⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · obtain ⟨q, hq⟩ := (d33ReachIn_iff_exists_arrowWalk n z).mp hz
      exact ⟨q.cons ⟨hadj⟩, by simpa using hq⟩
    · cases w with
      | nil => simp at hw
      | @cons z _ q e =>
        exact ⟨z, mem_d33List z, (d33ReachIn_iff_exists_arrowWalk n z).mpr ⟨q, by simpa using hw⟩,
          e.down⟩

/-- `nonInducedSubdigraphD33` is a spanning subdigraph of `(duplicatedCycleDigraph 3).induce` on
`standardSubdigraphSet 3 {0, 1}`. -/
theorem nonInducedSubdigraphD33_le_induce :
    nonInducedSubdigraphD33 ≤
      (duplicatedCycleDigraph 3).induce (standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3))) := by
  rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    simp only [Digraph.induce_adj, duplicatedCycleDigraph_adj, coe_d33V, coe_d33U0, coe_d33U1,
      vVertex_fst, uVertex_fst] <;> decide

/-- `nonInducedSubdigraphD33` is strictly smaller than `(duplicatedCycleDigraph 3).induce` on
`standardSubdigraphSet 3 {0, 1}` (omitting $v_0 \to u_1$). -/
theorem nonInducedSubdigraphD33_ne_induce :
    nonInducedSubdigraphD33 ≠
      (duplicatedCycleDigraph 3).induce (standardSubdigraphSet 3 ({0, 1} : Set (ZMod 3))) := by
  intro h
  have hadj : ((duplicatedCycleDigraph 3).induce d33Set).Adj (d33V 0) d33U1 := by
    rw [Digraph.induce_adj, duplicatedCycleDigraph_adj]; decide
  exact (by decide : ¬ nonInducedSubdigraphD33.Adj (d33V 0) d33U1) (h ▸ hadj)

/-- `nonInducedSubdigraphD33` is strongly connected. -/
theorem isStronglyConnected_nonInducedSubdigraphD33 :
    nonInducedSubdigraphD33.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have hall : d33List.all (fun x ↦ d33List.all fun y ↦
      (List.range 5).any fun n ↦ d33ReachIn n x y) = true := by decide
  intro x y; simp only [List.all_eq_true, List.any_eq_true] at hall
  obtain ⟨n, -, hn⟩ := hall x (mem_d33List x) y (mem_d33List y)
  obtain ⟨w, -⟩ := (d33ReachIn_iff_exists_arrowWalk n y).mp hn
  exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨w⟩

private lemma dist_eq_of_d33ReachIn {x y : d33Set} {n : ℕ} (hreach : d33ReachIn n x y = true)
    (hmin : (List.range n).all (fun m ↦ !d33ReachIn m x y) = true) :
    nonInducedSubdigraphD33.dist x y = n := by
  have hsc := isStronglyConnected_nonInducedSubdigraphD33
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := (d33ReachIn_iff_exists_arrowWalk n y).mp hreach
    exact (hsc.dist_le_length w).trans_eq hw
  · obtain ⟨w, -, hw⟩ := hsc.exists_isPath_length_eq_dist x y
    by_contra! hlt; simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hmin
    have htrue := (d33ReachIn_iff_exists_arrowWalk w.length y).mpr ⟨w, rfl⟩
    exact Bool.false_ne_true ((hmin w.length (hw.trans_lt hlt)).symm.trans htrue)

private lemma d33_dists :
    nonInducedSubdigraphD33.dist d33U0 d33U1 = 1 ∧
    nonInducedSubdigraphD33.dist d33U1 (d33V 0) = 2 ∧
    nonInducedSubdigraphD33.dist d33U1 d33U0 = 2 ∧
    nonInducedSubdigraphD33.dist d33U0 (d33V 0) = 3 ∧
    nonInducedSubdigraphD33.dist (d33V 0) d33U0 = 3 ∧
    nonInducedSubdigraphD33.dist (d33V 0) d33U1 = 4 :=
  ⟨dist_eq_of_d33ReachIn (by decide) (by decide), dist_eq_of_d33ReachIn (by decide) (by decide),
    dist_eq_of_d33ReachIn (by decide) (by decide), dist_eq_of_d33ReachIn (by decide) (by decide),
    dist_eq_of_d33ReachIn (by decide) (by decide), dist_eq_of_d33ReachIn (by decide) (by decide)⟩

/-- On `nonInducedSubdigraphD33`, $v_0 \notin \overrightarrow{u_1 u_0}$. -/
theorem d33V_zero_notMem_line_nonInducedSubdigraphD33 :
    d33V 0 ∉ line nonInducedSubdigraphD33.quasimetricBetweenness d33U1 d33U0 := by
  obtain ⟨_, h2, h3, h4, h5, h6⟩ := d33_dists; rw [mem_line_iff]
  rintro (ha | hb | hc | hd | he)
  · rw [Digraph.quasimetricBetweenness_iff, h5, h6, h3] at ha; omega
  · rw [Digraph.quasimetricBetweenness_iff, h3, h2, h5] at hb; omega
  · rw [Digraph.quasimetricBetweenness_iff, h2, h3, h4] at hc; omega
  · exact absurd hd (by decide)
  · exact absurd he (by decide)

/-- `nonInducedSubdigraphD33.quasimetricBetweenness` violates **B'** (`¬ HasUniqueLine`). -/
theorem not_hasUniqueLine_quasimetricBetweenness_nonInducedSubdigraphD33 :
    ¬ HasUniqueLine nonInducedSubdigraphD33.quasimetricBetweenness := fun hline ↦
  d33V_zero_notMem_line_nonInducedSubdigraphD33
    (hline.mem_line (by decide : d33U1 ≠ d33U0) (d33V 0))

/-- Explicit violation of **F** on `nonInducedSubdigraphD33`: `(u₀, u₁, v₀)` lies in
`quasimetricBetweenness`, while neither `(u₁, v₀, u₀)` nor `(v₀, u₁, u₀)` does. -/
theorem quasimetricBetweenness_nonInducedSubdigraphD33_u0_u1_v0 :
    nonInducedSubdigraphD33.quasimetricBetweenness d33U0 d33U1 (d33V 0) ∧
    ¬ nonInducedSubdigraphD33.quasimetricBetweenness d33U1 (d33V 0) d33U0 ∧
    ¬ nonInducedSubdigraphD33.quasimetricBetweenness (d33V 0) d33U1 d33U0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := d33_dists; refine ⟨?_, ?_, ?_⟩
  · rw [Digraph.quasimetricBetweenness_iff, h4, h1, h2]; exact ⟨by decide, by decide, rfl⟩
  · rw [Digraph.quasimetricBetweenness_iff, h3, h2, h5]; omega
  · rw [Digraph.quasimetricBetweenness_iff, h5, h6, h3]; omega

/-- Existential witness that `nonInducedSubdigraphD33.quasimetricBetweenness` violates **F**. -/
theorem exists_not_shift_or_symm_nonInducedSubdigraphD33 :
    ∃ a b c, nonInducedSubdigraphD33.quasimetricBetweenness a b c ∧
      ¬ nonInducedSubdigraphD33.quasimetricBetweenness b c a ∧
      ¬ nonInducedSubdigraphD33.quasimetricBetweenness c b a :=
  ⟨d33U0, d33U1, d33V 0, quasimetricBetweenness_nonInducedSubdigraphD33_u0_u1_v0⟩

end NonInducedCounterexample

end
end Papers.arxiv_2509_11956
