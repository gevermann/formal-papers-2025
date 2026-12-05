module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Schicho, Ayush Kumar Tewari, Audie
   Warren, "Positivity sets of hinge functions", arXiv:2503.13512 (v1),
   https://arxiv.org/abs/2503.13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13512.Defs
public import Papers.arxiv_2503_13512.Converse2D
public import Mathlib.Topology.Connected.Clopen

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Centrally Symmetric 2m-Fan and Bounded Connected Components

This module formalizes `Example \ref{eg:n_fan}` (`hinges.tex`,
lines 287–291) and the accompanying construction of a hinge function whose positivity set has
$k = 2m$ bounded connected components (including $k > 1$ for $m \ge 1$), contrasting with
one-layer ReLU networks without skip connections and hidden width $n + 1$, formalized under standard
Lean axioms.

## Main declarations

* `symFanPosWedge`, `symFanNegWedge`, `symFanWedge`, `symFanCone`: concrete centrally symmetric
  $2m$-fan open polytopal cone in $\mathbb{R}^2$ partitioned into $2m$ pairwise disjoint open
  wedges, with `isPolytopalCone_symFanCone`, `symFanCone_neg_iff`, `asymSet_symFanCone`, and
  `pairwise_disjoint_symFanWedge`.
* `symFanTent`, `symFanHinge`: explicit homogeneous hinge function realizing `symFanCone m`, with
  `isHingeFunction_symFanHinge`, `positivitySet_symFanHinge`, `isPositivitySet_symFanCone`,
  and `isPositivitySet_symFanCone_of_main`.
* `boundedFanHinge`: box-truncated shift of `symFanHinge m` realizing $2m$ bounded connected
  components, with `isHingeFunction_boundedFanHinge`, `positivitySet_boundedFanHinge_subset_cone`,
  `positivitySet_boundedFanHinge_isBounded`, `boundedFanHinge_connectedComponents`, and
  `isBounded_connectedComponent_boundedFanHinge`.

## Source correspondence

Read against `hinges.tex` (`arXiv:2503.13512v1`):

* `\label{eg:n_fan}` (§4, lines 287–288): `symFanCone`, `isPolytopalCone_symFanCone`,
  `symFanCone_neg_iff`, `asymSet_symFanCone`, `symFanHinge`, `isHingeFunction_symFanHinge`,
  `positivitySet_symFanHinge`, `isPositivitySet_symFanCone`, `isPositivitySet_symFanCone_of_main`.
* §4 (lines 290–291, construction with $k = 2m$ bounded connected components):
  `boundedFanHinge`, `isHingeFunction_boundedFanHinge`,
  `positivitySet_boundedFanHinge_isBounded`, `boundedFanHinge_connectedComponents`,
  `isBounded_connectedComponent_boundedFanHinge`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2503_13512

section Helpers

private noncomputable def lin2 (a b c : ℝ) : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  ((a • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 +
    b • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c

@[simp]
private theorem lin2_apply (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lin2 a b c p = a * p 0 + b * p 1 + c := by
  simp [lin2, smul_eq_mul]

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
private theorem pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := rfl

@[simp]
private theorem pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := by simp [pt2]

private theorem isHingeFunction_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, IsHingeFunction (f i)) :
    IsHingeFunction (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => convert (isHingeFunction_zero (E := E)) using 1; ext x; simp
  | insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) using 1
    ext x; simp [Finset.sum_insert ha]

end Helpers

section SymmetricFanCone

/-- The `i`-th upper half-plane open wedge
`{p : EuclideanSpace ℝ (Fin 2) | (2 * i) * p 1 < p 0 ∧ p 0 < (2 * i + 1) * p 1}`
of the symmetric `2 * m`-fan. -/
def symFanPosWedge {m : ℕ} (i : Fin m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (2 * ((i : ℕ) : ℝ)) * p 1 < p 0 ∧ p 0 < (2 * ((i : ℕ) : ℝ) + 1) * p 1}

/-- Definitional unfolding of `symFanPosWedge`. -/
theorem symFanPosWedge_def {m : ℕ} (i : Fin m) :
    symFanPosWedge i =
      {p : EuclideanSpace ℝ (Fin 2) |
        (2 * ((i : ℕ) : ℝ)) * p 1 < p 0 ∧ p 0 < (2 * ((i : ℕ) : ℝ) + 1) * p 1} := by
  rw [symFanPosWedge]

/-- Membership characterization for `symFanPosWedge`. -/
@[simp, grind =]
theorem mem_symFanPosWedge_iff {m : ℕ} (i : Fin m) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ symFanPosWedge i ↔
      (2 * ((i : ℕ) : ℝ)) * p 1 < p 0 ∧ p 0 < (2 * ((i : ℕ) : ℝ) + 1) * p 1 := by
  rw [symFanPosWedge]; rfl

/-- The `i`-th lower half-plane open wedge opposite to `symFanPosWedge i`. -/
def symFanNegWedge {m : ℕ} (i : Fin m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | -p ∈ symFanPosWedge i}

/-- Definitional unfolding of `symFanNegWedge`. -/
theorem symFanNegWedge_def {m : ℕ} (i : Fin m) :
    symFanNegWedge i = {p : EuclideanSpace ℝ (Fin 2) | -p ∈ symFanPosWedge i} := by
  rw [symFanNegWedge]

/-- Membership characterization for `symFanNegWedge`. -/
@[grind =]
theorem mem_symFanNegWedge_iff {m : ℕ} (i : Fin m) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ symFanNegWedge i ↔ -p ∈ symFanPosWedge i := by
  rw [symFanNegWedge]; rfl

/-- Negating an element of `symFanNegWedge i` lands in `symFanPosWedge i`. -/
theorem neg_mem_symFanNegWedge_iff {m : ℕ} (i : Fin m) (p : EuclideanSpace ℝ (Fin 2)) :
    -p ∈ symFanNegWedge i ↔ p ∈ symFanPosWedge i := by
  rw [mem_symFanNegWedge_iff, neg_neg]

/-- The concrete centrally symmetric `2 * m`-fan open polytopal cone in `ℝ²`. -/
def symFanCone (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ i : Fin m, symFanPosWedge i) ∪ (⋃ i : Fin m, symFanNegWedge i)

/-- Definitional unfolding of `symFanCone`. -/
theorem symFanCone_def (m : ℕ) :
    symFanCone m = (⋃ i : Fin m, symFanPosWedge i) ∪ (⋃ i : Fin m, symFanNegWedge i) := by
  rw [symFanCone]

/-- Membership characterization for `symFanCone`. -/
@[grind =]
theorem mem_symFanCone_iff (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ symFanCone m ↔
      (∃ i : Fin m, p ∈ symFanPosWedge i) ∨ (∃ i : Fin m, p ∈ symFanNegWedge i) := by
  rw [symFanCone]; simp

/-- Indexing all `2 * m` open wedges of `symFanCone m` by `Fin (2 * m)`. -/
def symFanWedge (m : ℕ) (k : Fin (2 * m)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if hk : (k : ℕ) < m then symFanPosWedge (m := m) ⟨k, hk⟩
  else symFanNegWedge (m := m) ⟨k - m, by have := k.isLt; omega⟩

/-- Definitional unfolding of `symFanWedge`. -/
theorem symFanWedge_def (m : ℕ) (k : Fin (2 * m)) :
    symFanWedge m k =
      if hk : (k : ℕ) < m then symFanPosWedge (m := m) ⟨k, hk⟩
      else symFanNegWedge (m := m) ⟨k - m, by have := k.isLt; omega⟩ := by
  rw [symFanWedge]

/-- For indices `k < m`, `symFanWedge m k` is an upper half-plane wedge. -/
@[simp]
theorem symFanWedge_of_lt {m : ℕ} {k : Fin (2 * m)} (hk : (k : ℕ) < m) :
    symFanWedge m k = symFanPosWedge (m := m) ⟨k, hk⟩ := by
  rw [symFanWedge]; split_ifs; rfl

/-- For indices `m ≤ k`, `symFanWedge m k` is a lower half-plane wedge. -/
@[simp]
theorem symFanWedge_of_not_lt {m : ℕ} {k : Fin (2 * m)} (hk : ¬ (k : ℕ) < m) :
    symFanWedge m k = symFanNegWedge (m := m) ⟨k - m, by have := k.isLt; omega⟩ := by
  rw [symFanWedge]; split_ifs; rfl

/-- `symFanCone m` is the union of the `2 * m` indexed wedges `symFanWedge m k`. -/
theorem symFanCone_eq_iUnion_symFanWedge (m : ℕ) :
    symFanCone m = ⋃ k : Fin (2 * m), symFanWedge m k := by
  ext p
  rw [mem_symFanCone_iff, Set.mem_iUnion]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · refine ⟨⟨i, by omega⟩, ?_⟩
      simpa [symFanWedge_of_lt (k := ⟨i, by omega⟩) i.isLt] using hi
    · refine ⟨⟨m + i, by omega⟩, ?_⟩
      have hnlt : ¬ ((⟨m + i, by omega⟩ : Fin (2 * m)) : ℕ) < m := by simp
      have heq : (⟨m + i - m, by omega⟩ : Fin m) = i := by ext; simp
      rwa [symFanWedge_of_not_lt hnlt, heq]
  · rintro ⟨k, hk⟩
    by_cases hlt : (k : ℕ) < m
    · rw [symFanWedge_of_lt hlt] at hk; exact Or.inl ⟨⟨k, hlt⟩, hk⟩
    · rw [symFanWedge_of_not_lt hlt] at hk
      exact Or.inr ⟨⟨k - m, by have := k.isLt; omega⟩, hk⟩

/-- Every point in `symFanPosWedge i` has strictly positive second coordinate. -/
theorem symFanPosWedge_snd_pos {m : ℕ} {i : Fin m} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ symFanPosWedge i) : 0 < p 1 := by
  rw [mem_symFanPosWedge_iff] at hp; linarith

/-- Every point in `symFanNegWedge i` has strictly negative second coordinate. -/
theorem symFanNegWedge_snd_neg {m : ℕ} {i : Fin m} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ symFanNegWedge i) : p 1 < 0 := by
  have hpos := symFanPosWedge_snd_pos ((mem_symFanNegWedge_iff i p).mp hp)
  simp only [PiLp.neg_apply] at hpos; linarith

/-- Every upper wedge `symFanPosWedge i` is an open polyhedron. -/
theorem isOpenPolyhedron_symFanPosWedge {m : ℕ} (i : Fin m) :
    IsOpenPolyhedron (symFanPosWedge i) := by
  rw [isOpenPolyhedron_def]
  refine ⟨2, ![lin2 (-1) (2 * ((i : ℕ) : ℝ)) 0, lin2 1 (-(2 * ((i : ℕ) : ℝ) + 1)) 0], ?_⟩
  ext p
  simp only [mem_symFanPosWedge_iff, Set.mem_ofPred_eq, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, lin2_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every lower wedge `symFanNegWedge i` is an open polyhedron. -/
theorem isOpenPolyhedron_symFanNegWedge {m : ℕ} (i : Fin m) :
    IsOpenPolyhedron (symFanNegWedge i) := by
  rw [isOpenPolyhedron_def]
  refine ⟨2, ![lin2 1 (-(2 * ((i : ℕ) : ℝ))) 0, lin2 (-1) (2 * ((i : ℕ) : ℝ) + 1) 0], ?_⟩
  ext p
  simp only [mem_symFanNegWedge_iff, mem_symFanPosWedge_iff, PiLp.neg_apply, Set.mem_ofPred_eq,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, lin2_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every wedge `symFanWedge m k` is an open polyhedron. -/
theorem isOpenPolyhedron_symFanWedge (m : ℕ) (k : Fin (2 * m)) :
    IsOpenPolyhedron (symFanWedge m k) := by
  by_cases hk : (k : ℕ) < m
  · rw [symFanWedge_of_lt hk]; exact isOpenPolyhedron_symFanPosWedge _
  · rw [symFanWedge_of_not_lt hk]; exact isOpenPolyhedron_symFanNegWedge _

/-- Every upper wedge `symFanPosWedge i` is open. -/
theorem isOpen_symFanPosWedge {m : ℕ} (i : Fin m) : IsOpen (symFanPosWedge i) :=
  (isOpenPolyhedron_symFanPosWedge i).isOpen

/-- Every lower wedge `symFanNegWedge i` is open. -/
theorem isOpen_symFanNegWedge {m : ℕ} (i : Fin m) : IsOpen (symFanNegWedge i) :=
  (isOpenPolyhedron_symFanNegWedge i).isOpen

/-- Every wedge `symFanWedge m k` is open. -/
theorem isOpen_symFanWedge (m : ℕ) (k : Fin (2 * m)) : IsOpen (symFanWedge m k) :=
  (isOpenPolyhedron_symFanWedge m k).isOpen

/-- Every upper wedge `symFanPosWedge i` is convex. -/
theorem convex_symFanPosWedge {m : ℕ} (i : Fin m) : Convex ℝ (symFanPosWedge i) :=
  (isOpenPolyhedron_symFanPosWedge i).convex

/-- Every lower wedge `symFanNegWedge i` is convex. -/
theorem convex_symFanNegWedge {m : ℕ} (i : Fin m) : Convex ℝ (symFanNegWedge i) :=
  (isOpenPolyhedron_symFanNegWedge i).convex

/-- Every upper wedge `symFanPosWedge i` is nonempty. -/
theorem nonempty_symFanPosWedge {m : ℕ} (i : Fin m) : (symFanPosWedge i).Nonempty := by
  refine ⟨pt2 (4 * ((i : ℕ) : ℝ) + 1) 2, ?_⟩
  simp only [mem_symFanPosWedge_iff, pt2_apply_zero, pt2_apply_one]
  constructor <;> linarith

/-- Every lower wedge `symFanNegWedge i` is nonempty. -/
theorem nonempty_symFanNegWedge {m : ℕ} (i : Fin m) : (symFanNegWedge i).Nonempty := by
  refine ⟨-pt2 (4 * ((i : ℕ) : ℝ) + 1) 2, ?_⟩
  simp only [mem_symFanNegWedge_iff, neg_neg, mem_symFanPosWedge_iff, pt2_apply_zero,
    pt2_apply_one]
  constructor <;> linarith

/-- Every upper wedge `symFanPosWedge i` is a cone. -/
theorem isCone_symFanPosWedge {m : ℕ} (i : Fin m) : IsCone (symFanPosWedge i) := by
  rw [isCone_iff]
  intro p hp r hr
  rw [mem_symFanPosWedge_iff] at hp ⊢
  simp only [PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

/-- Every lower wedge `symFanNegWedge i` is a cone. -/
theorem isCone_symFanNegWedge {m : ℕ} (i : Fin m) : IsCone (symFanNegWedge i) := by
  rw [isCone_iff]
  intro p hp r hr
  rw [mem_symFanNegWedge_iff, ← smul_neg]
  exact (isCone_symFanPosWedge i).smul ((mem_symFanNegWedge_iff i p).mp hp) hr

/-- `symFanCone m` is a polytopal cone for every `m : ℕ`. -/
theorem isPolytopalCone_symFanCone (m : ℕ) : IsPolytopalCone (symFanCone m) := by
  rw [isPolytopalCone_iff]
  refine ⟨?_, ?_⟩
  · rw [symFanCone_def]
    exact isPolytopalSet_union
      (isPolytopalSet_setOf_iUnion symFanPosWedge isOpenPolyhedron_symFanPosWedge)
      (isPolytopalSet_setOf_iUnion symFanNegWedge isOpenPolyhedron_symFanNegWedge)
  · rw [isCone_iff]
    intro p hp r hr
    rw [mem_symFanCone_iff] at hp ⊢
    rcases hp with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, (isCone_symFanPosWedge i).smul hi hr⟩
    · exact Or.inr ⟨i, (isCone_symFanNegWedge i).smul hi hr⟩

/-- `symFanCone m` is centrally symmetric. -/
theorem symFanCone_neg_iff (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    -p ∈ symFanCone m ↔ p ∈ symFanCone m := by
  simp only [mem_symFanCone_iff, mem_symFanNegWedge_iff, neg_neg]
  exact or_comm

/-- The asymmetric part of `symFanCone m` is empty. -/
theorem asymSet_symFanCone (m : ℕ) : asymSet (symFanCone m) = ∅ := by
  ext p
  simp only [mem_asymSet_iff, symFanCone_neg_iff, Set.mem_empty_iff_false, iff_false, not_and,
    not_not]
  exact fun hp => hp

/-- Distinct upper wedges `symFanPosWedge i` and `symFanPosWedge j` are disjoint. -/
theorem disjoint_symFanPosWedge {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    Disjoint (symFanPosWedge i) (symFanPosWedge j) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hp1 : 0 < p 1 := symFanPosWedge_snd_pos hpi
  rw [mem_symFanPosWedge_iff] at hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hnat : (i : ℕ) + 1 ≤ (j : ℕ) := Nat.succ_le_of_lt hlt
    have hreal : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith
  · have hnat : (j : ℕ) + 1 ≤ (i : ℕ) := Nat.succ_le_of_lt hlt
    have hreal : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith

/-- Distinct lower wedges `symFanNegWedge i` and `symFanNegWedge j` are disjoint. -/
theorem disjoint_symFanNegWedge {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    Disjoint (symFanNegWedge i) (symFanNegWedge j) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  exact Set.disjoint_left.mp (disjoint_symFanPosWedge hij) hpi hpj

/-- Every upper wedge `symFanPosWedge i` is disjoint from every lower wedge `symFanNegWedge j`. -/
theorem disjoint_symFanPosWedge_symFanNegWedge {m : ℕ} (i j : Fin m) :
    Disjoint (symFanPosWedge i) (symFanNegWedge j) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  have h1 : 0 < p 1 := symFanPosWedge_snd_pos hpi
  have h2 : p 1 < 0 := symFanNegWedge_snd_neg hpj
  linarith

/-- The `2 * m` wedges `symFanWedge m k` are pairwise disjoint. -/
theorem pairwise_disjoint_symFanWedge (m : ℕ) :
    Pairwise (Function.onFun Disjoint (symFanWedge m)) := by
  intro k₁ k₂ hne
  change Disjoint (symFanWedge m k₁) (symFanWedge m k₂)
  by_cases h1 : (k₁ : ℕ) < m <;> by_cases h2 : (k₂ : ℕ) < m
  · rw [symFanWedge_of_lt h1, symFanWedge_of_lt h2]
    exact disjoint_symFanPosWedge fun heq =>
      hne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
  · rw [symFanWedge_of_lt h1, symFanWedge_of_not_lt h2]
    exact disjoint_symFanPosWedge_symFanNegWedge _ _
  · rw [symFanWedge_of_not_lt h1, symFanWedge_of_lt h2]
    exact (disjoint_symFanPosWedge_symFanNegWedge _ _).symm
  · rw [symFanWedge_of_not_lt h1, symFanWedge_of_not_lt h2]
    refine disjoint_symFanNegWedge fun heq => hne (Fin.ext ?_)
    have hval := congrArg (Fin.val : Fin m → ℕ) heq
    have hk₁ := k₁.isLt; have hk₂ := k₂.isLt; dsimp at hval; omega

end SymmetricFanCone

section HomogeneousFanHinge

/-- The `i`-th tent function
`|x - 2iy| + |x - (2i + 1)y| - 2|x - (2i + 1/2)y|`, supported on the opposite wedges
`(2i)y < x < (2i + 1)y` and `(2i + 1)y < x < (2i)y`. -/
noncomputable def symFanTent (i : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |p 0 - (2 * (i : ℝ)) * p 1| + |p 0 - (2 * (i : ℝ) + 1) * p 1| -
    2 * |p 0 - (2 * (i : ℝ) + 1 / 2) * p 1|

/-- Definitional unfolding of `symFanTent`. -/
theorem symFanTent_def (i : ℕ) :
    symFanTent i = fun p =>
      |p 0 - (2 * (i : ℝ)) * p 1| + |p 0 - (2 * (i : ℝ) + 1) * p 1| -
        2 * |p 0 - (2 * (i : ℝ) + 1 / 2) * p 1| := by
  funext p; rw [symFanTent]

/-- Pointwise evaluation formula for `symFanTent`. -/
@[grind =]
theorem symFanTent_apply (i : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    symFanTent i p =
      |p 0 - (2 * (i : ℝ)) * p 1| + |p 0 - (2 * (i : ℝ) + 1) * p 1| -
        2 * |p 0 - (2 * (i : ℝ) + 1 / 2) * p 1| := by
  rw [symFanTent]

private theorem symFanTent_eq_abs_sub (i : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    symFanTent i p =
      |p 0 - (2 * (i : ℝ)) * p 1| + |p 0 - (2 * (i : ℝ) + 1) * p 1| -
        |(p 0 - (2 * (i : ℝ)) * p 1) + (p 0 - (2 * (i : ℝ) + 1) * p 1)| := by
  rw [symFanTent_apply, ← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
  congr 2; ring

/-- `symFanTent i` is centrally symmetric (even). -/
theorem symFanTent_neg (i : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    symFanTent i (-p) = symFanTent i p := by
  have habs : ∀ a : ℝ, |-p 0 - a * -p 1| = |p 0 - a * p 1| := fun a => by
    rw [← abs_neg]; congr 1; ring
  simp only [symFanTent_apply, PiLp.neg_apply, habs]

/-- `symFanTent i` is globally nonnegative. -/
theorem symFanTent_nonneg (i : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ symFanTent i p := by
  rw [symFanTent_eq_abs_sub]
  linarith [abs_add_le (p 0 - (2 * (i : ℝ)) * p 1) (p 0 - (2 * (i : ℝ) + 1) * p 1)]

/-- `symFanTent i` is globally bounded above by `|p 1|`. -/
theorem symFanTent_le_abs_snd (i : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    symFanTent i p ≤ |p 1| := by
  rw [symFanTent_eq_abs_sub]
  set u := p 0 - (2 * (i : ℝ)) * p 1
  set v := p 0 - (2 * (i : ℝ) + 1) * p 1
  have huv : u - v = p 1 := by simp only [u, v]; ring
  have h2abs : ∀ w : ℝ, 2 * |w| = |2 * w| := fun w => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu : 2 * |u| ≤ |u + v| + |u - v| := by
    rw [h2abs u, show 2 * u = (u + v) + (u - v) by ring]; exact abs_add_le _ _
  have hv : 2 * |v| ≤ |u + v| + |u - v| := by
    rw [h2abs v, show 2 * v = (u + v) - (u - v) by ring]; exact abs_sub _ _
  rw [← huv]; linarith

private theorem abs_add_abs_sub_abs_add_pos_iff (u v : ℝ) :
    0 < |u| + |v| - |u + v| ↔ (0 < u ∧ v < 0) ∨ (u < 0 ∧ 0 < v) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu <;> rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [abs_of_neg hu, abs_of_neg hv, abs_of_neg (by linarith)]
    constructor <;> [intro h; rintro (⟨h1, _⟩ | ⟨_, h2⟩)] <;> linarith
  · simp
  · refine ⟨fun _ => Or.inr ⟨hu, hv⟩, fun _ => ?_⟩
    rw [abs_of_neg hu, abs_of_pos hv]
    rcases le_or_gt (u + v) 0 with huv | huv <;>
      [rw [abs_of_nonpos huv]; rw [abs_of_pos huv]] <;> linarith
  · simp
  · simp
  · simp
  · refine ⟨fun _ => Or.inl ⟨hu, hv⟩, fun _ => ?_⟩
    rw [abs_of_pos hu, abs_of_neg hv]
    rcases le_or_gt (u + v) 0 with huv | huv <;>
      [rw [abs_of_nonpos huv]; rw [abs_of_pos huv]] <;> linarith
  · simp
  · rw [abs_of_pos hu, abs_of_pos hv, abs_of_pos (by linarith)]
    constructor <;> [intro h; rintro (⟨_, h2⟩ | ⟨h1, _⟩)] <;> linarith

/-- `symFanTent i` is strictly positive precisely on `symFanPosWedge i ∪ symFanNegWedge i`. -/
theorem symFanTent_pos_iff {m : ℕ} (i : Fin m) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < symFanTent i p ↔ p ∈ symFanPosWedge i ∨ p ∈ symFanNegWedge i := by
  rw [symFanTent_eq_abs_sub, abs_add_abs_sub_abs_add_pos_iff]
  simp only [mem_symFanPosWedge_iff, mem_symFanNegWedge_iff, PiLp.neg_apply]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    [exact Or.inl ⟨by linarith, by linarith⟩; exact Or.inr ⟨by linarith, by linarith⟩;
     exact Or.inl ⟨by linarith, by linarith⟩; exact Or.inr ⟨by linarith, by linarith⟩]

/-- Outside `symFanPosWedge i` and `symFanNegWedge i`, `symFanTent i` vanishes. -/
theorem symFanTent_eq_zero_of_notMem {m : ℕ} (i : Fin m) {p : EuclideanSpace ℝ (Fin 2)}
    (hpos : p ∉ symFanPosWedge i) (hneg : p ∉ symFanNegWedge i) : symFanTent i p = 0 := by
  have hn := mt (symFanTent_pos_iff i p).mp (not_or.mpr ⟨hpos, hneg⟩)
  exact le_antisymm (not_lt.mp hn) (symFanTent_nonneg i p)

/-- Explicit formula for `symFanTent i` on `symFanPosWedge i`. -/
theorem symFanTent_eq_on_posWedge {m : ℕ} {i : Fin m} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ symFanPosWedge i) :
    symFanTent i p = p 1 - 2 * |p 0 - (2 * ((i : ℕ) : ℝ) + 1 / 2) * p 1| := by
  rw [mem_symFanPosWedge_iff] at hp
  rw [symFanTent_apply, abs_of_pos (by linarith : 0 < p 0 - (2 * ((i : ℕ) : ℝ)) * p 1),
    abs_of_neg (by linarith : p 0 - (2 * ((i : ℕ) : ℝ) + 1) * p 1 < 0)]
  ring

/-- Explicit formula for `symFanTent i` on `symFanNegWedge i`. -/
theorem symFanTent_eq_on_negWedge {m : ℕ} {i : Fin m} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ symFanNegWedge i) :
    symFanTent i p = -p 1 - 2 * |p 0 - (2 * ((i : ℕ) : ℝ) + 1 / 2) * p 1| := by
  rw [← symFanTent_neg, symFanTent_eq_on_posWedge ((mem_symFanNegWedge_iff i p).mp hp)]
  simp only [PiLp.neg_apply]
  have habs : |-p 0 - (2 * ((i : ℕ) : ℝ) + 1 / 2) * -p 1| =
      |p 0 - (2 * ((i : ℕ) : ℝ) + 1 / 2) * p 1| := by rw [← abs_neg]; congr 1; ring
  rw [habs]

/-- Each tent function `symFanTent i` is a hinge function. -/
theorem isHingeFunction_symFanTent (i : ℕ) : IsHingeFunction (symFanTent i) := by
  have h1 := isHingeFunction_abs_continuousAffineMap (lin2 1 (-(2 * (i : ℝ))) 0)
  have h2 := isHingeFunction_abs_continuousAffineMap (lin2 1 (-(2 * (i : ℝ) + 1)) 0)
  have h3 := isHingeFunction_abs_continuousAffineMap (lin2 1 (-(2 * (i : ℝ) + 1 / 2)) 0)
  convert (h1.add h2).sub (h3.smul 2) using 1
  ext p
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lin2_apply, symFanTent_apply]
  ring_nf

/-- The homogeneous hinge function realizing `symFanCone m`. -/
noncomputable def symFanHinge (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin m, symFanTent i p

/-- Definitional unfolding of `symFanHinge`. -/
theorem symFanHinge_def (m : ℕ) :
    symFanHinge m = fun p => ∑ i : Fin m, symFanTent i p := by
  funext p; rw [symFanHinge]

/-- Pointwise evaluation formula for `symFanHinge`. -/
@[grind =]
theorem symFanHinge_apply (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    symFanHinge m p = ∑ i : Fin m, symFanTent i p := by
  rw [symFanHinge]

/-- `symFanHinge m` is centrally symmetric. -/
theorem symFanHinge_neg (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    symFanHinge m (-p) = symFanHinge m p := by
  simp only [symFanHinge_apply, symFanTent_neg]

/-- `symFanHinge m` is globally nonnegative. -/
theorem symFanHinge_nonneg (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ symFanHinge m p := by
  rw [symFanHinge_apply]; exact Finset.sum_nonneg fun i _ => symFanTent_nonneg i p

/-- On `symFanPosWedge i`, only the `i`-th tent contributes to `symFanHinge m`. -/
theorem symFanHinge_eq_symFanTent_of_mem_posWedge {m : ℕ} {i : Fin m}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ symFanPosWedge i) :
    symFanHinge m p = symFanTent i p := by
  rw [symFanHinge_apply]
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun hi => (hi (Finset.mem_univ i)).elim)
  exact symFanTent_eq_zero_of_notMem j
    (Set.disjoint_left.mp (disjoint_symFanPosWedge hji.symm) hp)
    (Set.disjoint_left.mp (disjoint_symFanPosWedge_symFanNegWedge i j) hp)

/-- On `symFanNegWedge i`, only the `i`-th tent contributes to `symFanHinge m`. -/
theorem symFanHinge_eq_symFanTent_of_mem_negWedge {m : ℕ} {i : Fin m}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ symFanNegWedge i) :
    symFanHinge m p = symFanTent i p := by
  rw [← symFanHinge_neg, ← symFanTent_neg]
  exact symFanHinge_eq_symFanTent_of_mem_posWedge ((mem_symFanNegWedge_iff i p).mp hp)

/-- Outside `symFanCone m`, `symFanHinge m` vanishes. -/
theorem symFanHinge_eq_zero_of_notMem {m : ℕ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ symFanCone m) : symFanHinge m p = 0 := by
  rw [mem_symFanCone_iff, not_or] at hp
  rw [symFanHinge_apply]
  exact Finset.sum_eq_zero fun i _ =>
    symFanTent_eq_zero_of_notMem i (fun hi => hp.1 ⟨i, hi⟩) (fun hi => hp.2 ⟨i, hi⟩)

/-- Globally, `symFanHinge m p ≤ |p 1|` because the tent supports are pairwise disjoint. -/
theorem symFanHinge_le_abs_snd (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    symFanHinge m p ≤ |p 1| := by
  by_cases hp : p ∈ symFanCone m
  · rw [mem_symFanCone_iff] at hp
    rcases hp with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [symFanHinge_eq_symFanTent_of_mem_posWedge hi]; exact symFanTent_le_abs_snd i p
    · rw [symFanHinge_eq_symFanTent_of_mem_negWedge hi]; exact symFanTent_le_abs_snd i p
  · rw [symFanHinge_eq_zero_of_notMem hp]; exact abs_nonneg _

/-- `symFanHinge m` is a hinge function for every `m : ℕ`. -/
theorem isHingeFunction_symFanHinge (m : ℕ) : IsHingeFunction (symFanHinge m) := by
  rw [symFanHinge_def]
  exact isHingeFunction_sum Finset.univ (fun i : Fin m => symFanTent i)
    fun i _ => isHingeFunction_symFanTent i

/-- The positivity set of `symFanHinge m` is `symFanCone m`. -/
theorem positivitySet_symFanHinge (m : ℕ) : positivitySet (symFanHinge m) = symFanCone m := by
  ext p
  rw [mem_positivitySet_iff]
  constructor
  · intro hp; by_contra hnot; rw [symFanHinge_eq_zero_of_notMem hnot] at hp; exact lt_irrefl 0 hp
  · intro hp
    rw [mem_symFanCone_iff] at hp
    rcases hp with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [symFanHinge_eq_symFanTent_of_mem_posWedge hi, symFanTent_pos_iff]; exact Or.inl hi
    · rw [symFanHinge_eq_symFanTent_of_mem_negWedge hi, symFanTent_pos_iff]; exact Or.inr hi

/-- Every symmetric `2 * m`-fan `symFanCone m` is a positivity set of a hinge function. -/
theorem isPositivitySet_symFanCone (m : ℕ) : IsPositivitySet (symFanCone m) := by
  rw [isPositivitySet_iff]
  exact ⟨symFanHinge m, isHingeFunction_symFanHinge m, positivitySet_symFanHinge m⟩

/-- Deduction of `IsPositivitySet (symFanCone m)` directly from central symmetry via the 2D
polytopal-cone characterization (`isPositivitySet_of_symm_isPolytopalCone`), matching the paper's
argument for `\label{eg:n_fan}`. -/
theorem isPositivitySet_symFanCone_of_main (m : ℕ) : IsPositivitySet (symFanCone m) :=
  isPositivitySet_of_symm_isPolytopalCone (isPolytopalCone_symFanCone m)
    fun p => (symFanCone_neg_iff m p).symm

end HomogeneousFanHinge

section BoundedComponentsConstruction

/-- The box-truncated shift of `symFanHinge m` (with radius parameter `R = 4 * m + 2`), whose
positivity set has `2 * m` bounded connected components (one in each wedge of `symFanCone m`). -/
noncomputable def boundedFanHinge (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  symFanHinge m p - 1 -
    (|p 0 - (4 * (m : ℝ) + 2)| + |p 0 + (4 * (m : ℝ) + 2)| +
      |p 1 - (4 * (m : ℝ) + 2)| + |p 1 + (4 * (m : ℝ) + 2)| - 4 * (4 * (m : ℝ) + 2))

/-- Definitional unfolding of `boundedFanHinge`. -/
theorem boundedFanHinge_def (m : ℕ) :
    boundedFanHinge m = fun p =>
      symFanHinge m p - 1 -
        (|p 0 - (4 * (m : ℝ) + 2)| + |p 0 + (4 * (m : ℝ) + 2)| +
          |p 1 - (4 * (m : ℝ) + 2)| + |p 1 + (4 * (m : ℝ) + 2)| - 4 * (4 * (m : ℝ) + 2)) := by
  funext p; rw [boundedFanHinge]

/-- Pointwise evaluation formula for `boundedFanHinge`. -/
@[grind =]
theorem boundedFanHinge_apply (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    boundedFanHinge m p =
      symFanHinge m p - 1 -
        (|p 0 - (4 * (m : ℝ) + 2)| + |p 0 + (4 * (m : ℝ) + 2)| +
          |p 1 - (4 * (m : ℝ) + 2)| + |p 1 + (4 * (m : ℝ) + 2)| - 4 * (4 * (m : ℝ) + 2)) := by
  rw [boundedFanHinge]

/-- `boundedFanHinge m` is centrally symmetric. -/
theorem boundedFanHinge_neg (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    boundedFanHinge m (-p) = boundedFanHinge m p := by
  have hsub : ∀ u c : ℝ, |-u - c| = |u + c| := fun u c => by rw [← abs_neg]; congr 1; ring
  have hadd : ∀ u c : ℝ, |-u + c| = |u - c| := fun u c => by rw [← abs_neg]; congr 1; ring
  simp only [boundedFanHinge_apply, symFanHinge_neg, PiLp.neg_apply, hsub, hadd]
  ring

/-- `boundedFanHinge m` is a hinge function for every `m : ℕ`. -/
theorem isHingeFunction_boundedFanHinge (m : ℕ) : IsHingeFunction (boundedFanHinge m) := by
  let R : ℝ := 4 * (m : ℝ) + 2
  have hb1 := isHingeFunction_abs_continuousAffineMap (lin2 1 0 (-R))
  have hb2 := isHingeFunction_abs_continuousAffineMap (lin2 1 0 R)
  have hb3 := isHingeFunction_abs_continuousAffineMap (lin2 0 1 (-R))
  have hb4 := isHingeFunction_abs_continuousAffineMap (lin2 0 1 R)
  have hbox : IsHingeFunction (fun p : EuclideanSpace ℝ (Fin 2) =>
      |p 0 - R| + |p 0 + R| + |p 1 - R| + |p 1 + R| - 4 * R) := by
    convert (((hb1.add hb2).add hb3).add hb4).sub (isHingeFunction_const (4 * R)) using 1
    ext p; simp only [Pi.sub_apply, Pi.add_apply, lin2_apply, sub_eq_add_neg]; ring_nf
  convert ((isHingeFunction_symFanHinge m).sub (isHingeFunction_const 1)).sub hbox using 1
  ext p; simp only [Pi.sub_apply, boundedFanHinge_apply, R]

private theorem two_mul_le_abs_sub_add_abs_add {R : ℝ} (hR : 0 ≤ R) (u : ℝ) :
    2 * R ≤ |u - R| + |u + R| := by
  rw [← abs_of_nonneg (by linarith : 0 ≤ 2 * R),
    show 2 * R = (R - u) + (u + R) by ring, abs_sub_comm u R]
  exact abs_add_le _ _

private theorem two_mul_abs_le_abs_sub_add_abs_add (R u : ℝ) :
    2 * |u| ≤ |u - R| + |u + R| := by
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul,
    show 2 * u = (u - R) + (u + R) by ring]
  exact abs_add_le _ _

private theorem abs_sub_add_abs_add_eq_of_abs_le {R u : ℝ} (hu : |u| ≤ R) :
    |u - R| + |u + R| = 2 * R := by
  rw [abs_of_nonpos (by linarith [(abs_le.mp hu).2]),
    abs_of_nonneg (by linarith [(abs_le.mp hu).1])]
  ring

/-- The positivity set of `boundedFanHinge m` is contained in `symFanCone m`. -/
theorem positivitySet_boundedFanHinge_subset_cone (m : ℕ) :
    positivitySet (boundedFanHinge m) ⊆ symFanCone m := by
  intro p hp
  rw [mem_positivitySet_iff, boundedFanHinge_apply] at hp
  set R : ℝ := 4 * (m : ℝ) + 2
  have hx := two_mul_le_abs_sub_add_abs_add (by positivity : 0 ≤ R) (p 0)
  have hy := two_mul_le_abs_sub_add_abs_add (by positivity : 0 ≤ R) (p 1)
  rw [← positivitySet_symFanHinge, mem_positivitySet_iff]
  linarith

/-- Every point in `positivitySet (boundedFanHinge m)` satisfies `|p 0| < 3 * R` and
`|p 1| < 3 * R` (where `R = 4 * m + 2`). -/
theorem positivitySet_boundedFanHinge_abs_lt (m : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ positivitySet (boundedFanHinge m)) :
    |p 0| < 3 * (4 * (m : ℝ) + 2) ∧ |p 1| < 3 * (4 * (m : ℝ) + 2) := by
  rw [mem_positivitySet_iff, boundedFanHinge_apply] at hp
  set R : ℝ := 4 * (m : ℝ) + 2
  have hR : 0 < R := by positivity
  have hsym := symFanHinge_le_abs_snd m p
  have hxR := two_mul_le_abs_sub_add_abs_add hR.le (p 0)
  have hyR := two_mul_le_abs_sub_add_abs_add hR.le (p 1)
  have hxabs := two_mul_abs_le_abs_sub_add_abs_add R (p 0)
  have hyabs := two_mul_abs_le_abs_sub_add_abs_add R (p 1)
  have hp1 : |p 1| < 2 * R - 1 := by linarith
  have hp0 : |p 0| < 2 * R - 1 := by linarith
  exact ⟨by linarith, by linarith⟩

/-- The positivity set of `boundedFanHinge m` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem positivitySet_boundedFanHinge_isBounded (m : ℕ) :
    Bornology.IsBounded (positivitySet (boundedFanHinge m)) := by
  set R : ℝ := 4 * (m : ℝ) + 2
  have hR : 0 < R := by positivity
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 6 * R)).subset ?_
  intro p hp
  obtain ⟨hx, hy⟩ := positivitySet_boundedFanHinge_abs_lt m hp
  rw [Metric.mem_ball, dist_zero_right]
  have hxsq : p 0 ^ 2 < (3 * R) ^ 2 := by
    simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (p 0)]) hx
  have hysq : p 1 ^ 2 < (3 * R) ^ 2 := by
    simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (p 1)]) hy
  have hsq : ‖p‖ ^ 2 < (6 * R) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith
  exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2

/-- On each upper wedge `symFanPosWedge i`, `positivitySet (boundedFanHinge m) ∩ symFanPosWedge i`
is convex. -/
theorem convex_positivitySet_boundedFanHinge_inter_posWedge {m : ℕ} (i : Fin m) :
    Convex ℝ (positivitySet (boundedFanHinge m) ∩ symFanPosWedge i) := by
  intro p hp q hq a b ha hb hab
  have hzw : a • p + b • q ∈ symFanPosWedge i := convex_symFanPosWedge i hp.2 hq.2 ha hb hab
  refine ⟨?_, hzw⟩
  have hp1 : 0 < boundedFanHinge m p := (mem_positivitySet_iff _ _).mp hp.1
  have hq1 : 0 < boundedFanHinge m q := (mem_positivitySet_iff _ _).mp hq.1
  rw [mem_positivitySet_iff]
  set R : ℝ := 4 * (m : ℝ) + 2
  let c : ℝ := 2 * ((i : ℕ) : ℝ) + 1 / 2
  have hformula : ∀ x ∈ symFanPosWedge i,
      boundedFanHinge m x = x 1 - 2 * |x 0 - c * x 1| - 1 -
        (|x 0 - R| + |x 0 + R| + |x 1 - R| + |x 1 + R| - 4 * R) := fun x hx => by
    rw [boundedFanHinge_apply, symFanHinge_eq_symFanTent_of_mem_posWedge hx,
      symFanTent_eq_on_posWedge hx]
  have habs_tri : ∀ (α β γ : ℝ),
      |α * (a • p + b • q) 0 + β * (a • p + b • q) 1 + γ| ≤
        a * |α * p 0 + β * p 1 + γ| + b * |α * q 0 + β * q 1 + γ| := fun α β γ => by
    have hlin : α * (a • p + b • q) 0 + β * (a • p + b • q) 1 + γ =
        a * (α * p 0 + β * p 1 + γ) + b * (α * q 0 + β * q 1 + γ) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      conv_lhs => rw [← mul_one γ, ← hab]
      ring
    rw [hlin]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hc_tri : |(a • p + b • q) 0 - c * (a • p + b • q) 1| ≤
      a * |p 0 - c * p 1| + b * |q 0 - c * q 1| := by
    simpa [sub_eq_add_neg, neg_mul] using habs_tri 1 (-c) 0
  have hxR_tri : |(a • p + b • q) 0 - R| ≤ a * |p 0 - R| + b * |q 0 - R| := by
    simpa [sub_eq_add_neg] using habs_tri 1 0 (-R)
  have hxpR_tri : |(a • p + b • q) 0 + R| ≤ a * |p 0 + R| + b * |q 0 + R| := by
    simpa using habs_tri 1 0 R
  have hyR_tri : |(a • p + b • q) 1 - R| ≤ a * |p 1 - R| + b * |q 1 - R| := by
    simpa [sub_eq_add_neg] using habs_tri 0 1 (-R)
  have hypR_tri : |(a • p + b • q) 1 + R| ≤ a * |p 1 + R| + b * |q 1 + R| := by
    simpa using habs_tri 0 1 R
  have hz1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hconst : (-1 + 4 * R : ℝ) = a * (-1 + 4 * R) + b * (-1 + 4 * R) := by
    rw [← add_mul, hab, one_mul]
  have hcomb :
      a * boundedFanHinge m p + b * boundedFanHinge m q ≤ boundedFanHinge m (a • p + b • q) := by
    rw [hformula p hp.2, hformula q hq.2, hformula (a • p + b • q) hzw]; linarith
  have hpos_comb : 0 < a * boundedFanHinge m p + b * boundedFanHinge m q := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith, zero_mul, zero_add, one_mul]; exact hq1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp1) (mul_nonneg hb hq1.le)
  exact lt_of_lt_of_le hpos_comb hcomb

/-- On each lower wedge `symFanNegWedge i`, `positivitySet (boundedFanHinge m) ∩ symFanNegWedge i`
is convex. -/
theorem convex_positivitySet_boundedFanHinge_inter_negWedge {m : ℕ} (i : Fin m) :
    Convex ℝ (positivitySet (boundedFanHinge m) ∩ symFanNegWedge i) := by
  intro p hp q hq a b ha hb hab
  have hp1 : -p ∈ positivitySet (boundedFanHinge m) := by
    rw [mem_positivitySet_iff, boundedFanHinge_neg]; exact (mem_positivitySet_iff _ _).mp hp.1
  have hq1 : -q ∈ positivitySet (boundedFanHinge m) := by
    rw [mem_positivitySet_iff, boundedFanHinge_neg]; exact (mem_positivitySet_iff _ _).mp hq.1
  have hconv := convex_positivitySet_boundedFanHinge_inter_posWedge i
    ⟨hp1, (mem_symFanNegWedge_iff i p).mp hp.2⟩
    ⟨hq1, (mem_symFanNegWedge_iff i q).mp hq.2⟩ ha hb hab
  rw [show a • (-p) + b • (-q) = -(a • p + b • q) by simp only [smul_neg, neg_add]] at hconv
  refine ⟨?_, (mem_symFanNegWedge_iff i (a • p + b • q)).mpr hconv.2⟩
  rw [mem_positivitySet_iff, ← boundedFanHinge_neg]
  exact (mem_positivitySet_iff _ _).mp hconv.1

/-- On each wedge `symFanWedge m k`, `positivitySet (boundedFanHinge m) ∩ symFanWedge m k`
is convex. -/
theorem convex_positivitySet_boundedFanHinge_inter_wedge (m : ℕ) (k : Fin (2 * m)) :
    Convex ℝ (positivitySet (boundedFanHinge m) ∩ symFanWedge m k) := by
  by_cases hk : (k : ℕ) < m
  · rw [symFanWedge_of_lt hk]; exact convex_positivitySet_boundedFanHinge_inter_posWedge _
  · rw [symFanWedge_of_not_lt hk]; exact convex_positivitySet_boundedFanHinge_inter_negWedge _

/-- The explicit center witness `WithLp.toLp 2 ![4 * i + 1, 2]` lies in
`positivitySet (boundedFanHinge m) ∩ symFanPosWedge i`. -/
theorem mem_positivitySet_boundedFanHinge_witness {m : ℕ} (i : Fin m) :
    WithLp.toLp 2 ![4 * ((i : ℕ) : ℝ) + 1, 2] ∈
      positivitySet (boundedFanHinge m) ∩ symFanPosWedge i := by
  change pt2 (4 * ((i : ℕ) : ℝ) + 1) 2 ∈ positivitySet (boundedFanHinge m) ∩ symFanPosWedge i
  have hw : pt2 (4 * ((i : ℕ) : ℝ) + 1) 2 ∈ symFanPosWedge i := by
    simp only [mem_symFanPosWedge_iff, pt2_apply_zero, pt2_apply_one]; constructor <;> linarith
  refine ⟨?_, hw⟩
  rw [mem_positivitySet_iff, boundedFanHinge_apply,
    symFanHinge_eq_symFanTent_of_mem_posWedge hw, symFanTent_eq_on_posWedge hw]
  simp only [pt2_apply_zero, pt2_apply_one]
  set R : ℝ := 4 * (m : ℝ) + 2
  have hi_le : ((i : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
  have hx_le : |4 * ((i : ℕ) : ℝ) + 1| ≤ R := by
    rw [abs_of_nonneg (by positivity)]; dsimp [R]; linarith
  have hy_le : |(2 : ℝ)| ≤ R := by
    rw [abs_of_pos (by norm_num)]; dsimp [R]; linarith [(show (0 : ℝ) ≤ (m : ℝ) by positivity)]
  rw [show 4 * ((i : ℕ) : ℝ) + 1 - (2 * ((i : ℕ) : ℝ) + 1 / 2) * 2 = 0 by ring,
    abs_zero, mul_zero, sub_zero, abs_sub_add_abs_add_eq_of_abs_le hx_le,
    add_assoc (2 * R), abs_sub_add_abs_add_eq_of_abs_le hy_le]
  linarith

/-- Each upper wedge meets `positivitySet (boundedFanHinge m)`. -/
theorem nonempty_positivitySet_boundedFanHinge_inter_posWedge {m : ℕ} (i : Fin m) :
    (positivitySet (boundedFanHinge m) ∩ symFanPosWedge i).Nonempty :=
  ⟨pt2 (4 * ((i : ℕ) : ℝ) + 1) 2, mem_positivitySet_boundedFanHinge_witness i⟩

/-- Each lower wedge meets `positivitySet (boundedFanHinge m)`. -/
theorem nonempty_positivitySet_boundedFanHinge_inter_negWedge {m : ℕ} (i : Fin m) :
    (positivitySet (boundedFanHinge m) ∩ symFanNegWedge i).Nonempty := by
  have hw := mem_positivitySet_boundedFanHinge_witness i
  refine ⟨-pt2 (4 * ((i : ℕ) : ℝ) + 1) 2, ?_, ?_⟩
  · rw [mem_positivitySet_iff, boundedFanHinge_neg]; exact (mem_positivitySet_iff _ _).mp hw.1
  · rw [mem_symFanNegWedge_iff, neg_neg]; exact hw.2

/-- Each wedge `symFanWedge m k` meets `positivitySet (boundedFanHinge m)`. -/
theorem nonempty_positivitySet_boundedFanHinge_inter_wedge (m : ℕ) (k : Fin (2 * m)) :
    (positivitySet (boundedFanHinge m) ∩ symFanWedge m k).Nonempty := by
  by_cases hk : (k : ℕ) < m
  · rw [symFanWedge_of_lt hk]; exact nonempty_positivitySet_boundedFanHinge_inter_posWedge _
  · rw [symFanWedge_of_not_lt hk]; exact nonempty_positivitySet_boundedFanHinge_inter_negWedge _

/-- Each wedge slice `positivitySet (boundedFanHinge m) ∩ symFanWedge m k` is connected. -/
theorem isConnected_positivitySet_boundedFanHinge_inter_wedge (m : ℕ) (k : Fin (2 * m)) :
    IsConnected (positivitySet (boundedFanHinge m) ∩ symFanWedge m k) :=
  ⟨nonempty_positivitySet_boundedFanHinge_inter_wedge m k,
    (convex_positivitySet_boundedFanHinge_inter_wedge m k).isPreconnected⟩

/-- The connected components of `positivitySet (boundedFanHinge m)` are in bijection with
`Fin (2 * m)`. -/
theorem boundedFanHinge_connectedComponents (m : ℕ) :
    Nonempty (ConnectedComponents (positivitySet (boundedFanHinge m)) ≃ Fin (2 * m)) := by
  let P := positivitySet (boundedFanHinge m)
  let U : Fin (2 * m) → Set P := fun k => Subtype.val ⁻¹' symFanWedge m k
  have hU_open : ∀ k, IsOpen (U k) := fun k =>
    (isOpen_symFanWedge m k).preimage continuous_subtype_val
  have hU_disj : Pairwise (Function.onFun Disjoint U) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (pairwise_disjoint_symFanWedge m hne) hx₁ hx₂
  have hU_union : ⋃ k : Fin (2 * m), U k = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, U]
    have hxcone : x.1 ∈ symFanCone m := positivitySet_boundedFanHinge_subset_cone m x.2
    rwa [symFanCone_eq_iUnion_symFanWedge, Set.mem_iUnion] at hxcone
  have hU_closed : ∀ k, IsClosed (U k) := by
    intro k
    rw [← isOpen_compl_iff]
    have hcompl : (U k)ᶜ = ⋃ j ∈ ({k}ᶜ : Set (Fin (2 * m))), U j := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      constructor
      · intro hxk
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU_union ▸ Set.mem_univ x)
        exact ⟨j, fun hjk => hxk (hjk ▸ hj), hj⟩
      · rintro ⟨j, hjk, hxj⟩ hxk
        exact Set.disjoint_left.mp (hU_disj hjk) hxj hxk
    rw [hcompl]
    exact isOpen_biUnion fun j _ => hU_open j
  have hU_clopen : ∀ k, IsClopen (U k) := fun k => ⟨hU_closed k, hU_open k⟩
  have hU_conn : ∀ k, IsConnected (U k) := by
    intro k
    obtain ⟨p, hpP, hpW⟩ := nonempty_positivitySet_boundedFanHinge_inter_wedge m k
    have himg : Subtype.val '' U k = P ∩ symFanWedge m k := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right, Set.mem_inter_iff, U]
      exact exists_prop
    have hpre : IsPreconnected (U k) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
      exact (isConnected_positivitySet_boundedFanHinge_inter_wedge m k).isPreconnected
    exact ⟨⟨⟨p, hpP⟩, hpW⟩, hpre⟩
  exact ⟨ConnectedComponents.equivOfIsClopenOfIsConnected hU_clopen hU_disj hU_union hU_conn⟩

/-- Every connected component of `positivitySet (boundedFanHinge m)` is bounded in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_connectedComponent_boundedFanHinge (m : ℕ)
    (C : ConnectedComponents (positivitySet (boundedFanHinge m))) :
    Bornology.IsBounded (Subtype.val '' {x | ConnectedComponents.mk x = C}) := by
  refine (positivitySet_boundedFanHinge_isBounded m).subset ?_
  rintro p ⟨x, _, rfl⟩
  exact x.2

/-- For every `m : ℕ`, there exists a hinge function whose positivity set is bounded and has
`2 * m` bounded connected components. -/
theorem exists_hinge_positivitySet_two_mul_bounded_components (m : ℕ) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsHingeFunction h ∧
      Bornology.IsBounded (positivitySet h) ∧
      Nonempty (ConnectedComponents (positivitySet h) ≃ Fin (2 * m)) ∧
      ∀ C : ConnectedComponents (positivitySet h),
        Bornology.IsBounded (Subtype.val '' {x | ConnectedComponents.mk x = C}) :=
  ⟨boundedFanHinge m,
    isHingeFunction_boundedFanHinge m,
    positivitySet_boundedFanHinge_isBounded m,
    boundedFanHinge_connectedComponents m,
    isBounded_connectedComponent_boundedFanHinge m⟩

end BoundedComponentsConstruction

end Papers.arxiv_2503_13512
