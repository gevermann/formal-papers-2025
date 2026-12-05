module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate Rectangular Grid Partitions, Common Refinements, and Telescoping

This module develops one-dimensional monotone and strict interval partitions, multivariate
sub-grid and full rectangular grid partitions on axis-aligned hyperrectangles, partition mesh,
common strict refinements, parent-cell slicing, and exact cell/subcell telescoping identities for
coordinatewise and rectangular increments under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11110.Partition1D` and `Papers.arxiv_2511_11110.IsStrictPartition1D`:
  finite monotone and strict partitions of `[a, b]`, with mesh (`Partition1D.mesh`), common strict
  refinement (`Partition1D.refine`), parent interval lookup (`Partition1D.parentIdx`), subinterval
  slicing (`Partition1D.sliceBetween`), and 1D telescoping (`Partition1D.sum_coordDiff`).
* `Papers.arxiv_2511_11110.SubGridPartition` and
  `Papers.arxiv_2511_11110.IsStrictSubGridPartition`: coordinate-subset grid partitions along
  `v : Finset (Fin N)`, superset extension (`SubGridPartition.extendToSuperset`), and exact cell
  and subcell telescoping (`SubGridPartition.sum_subRectIncrement_cells`,
  `SubGridPartition.sum_subRectIncrement_subcells`).
* `Papers.arxiv_2511_11110.GridPartition` and `Papers.arxiv_2511_11110.IsStrictGridPartition`:
  full `N`-dimensional rectangular grid partitions of `[s, t]`, mesh (`GridPartition.mesh`),
  arbitrarily fine strict partitions (`GridPartition.exists_strict_mesh_lt`), common strict
  refinement (`GridPartition.refine`), and exact rectangular increment telescoping
  (`GridPartition.sum_rectIncrement_cells`, `GridPartition.sum_rectIncrement_subcells`,
  `GridPartition.sum_mul_rectIncrement_parentCell`).

## Source correspondence

* Section 2.2 rectangular partitions, refinements, and mesh (`versio6.tex`, lines 253–260):
  `Partition1D`, `IsStrictPartition1D`, `Partition1D.mesh`, `Partition1D.refine`,
  `SubGridPartition`, `GridPartition`, `GridPartition.mesh`, `GridPartition.refine`,
  `GridPartition.exists_strict_mesh_lt`, `GridPartition.sum_rectIncrement_cells`,
  `GridPartition.sum_rectIncrement_subcells`.
-/

public section

namespace Papers.arxiv_2511_11110

section Partitions

/-- A finite monotone partition `a = x_0 ≤ x_1 ≤ ⋯ ≤ x_n = b` of `[a, b]`. -/
structure Partition1D (a b : ℝ) where
  /-- Number of subintervals in the partition. -/
  n : ℕ
  /-- Partition grid points indexed by `Fin (n + 1)`. -/
  pts : Fin (n + 1) → ℝ
  /-- Left endpoint condition `x_0 = a`. -/
  first_eq : pts 0 = a
  /-- Right endpoint condition `x_n = b`. -/
  last_eq : pts (Fin.last n) = b
  /-- Monotonicity `x_0 ≤ x_1 ≤ ⋯ ≤ x_n`. -/
  mono : Monotone pts

/-- Strictness predicate `StrictMono P.pts` (`a = x_0 < x_1 < ⋯ < x_n = b`). -/
def IsStrictPartition1D {a b : ℝ} (P : Partition1D a b) : Prop := StrictMono P.pts

@[simp, grind =] theorem isStrictPartition1D_iff {a b : ℝ} {P : Partition1D a b} :
    IsStrictPartition1D P ↔ StrictMono P.pts := by rfl

namespace Partition1D

variable {a b : ℝ}

theorem le (P : Partition1D a b) : a ≤ b :=
  P.first_eq.symm.le.trans ((P.mono (Fin.zero_le (Fin.last P.n))).trans P.last_eq.le)
theorem pos_of_lt (P : Partition1D a b) (hab : a < b) : 0 < P.n :=
  Nat.pos_of_ne_zero fun h ↦ hab.ne <|
    P.first_eq.symm.trans ((congrArg P.pts (Fin.ext (by simp [h]))).trans P.last_eq)
theorem pts_mem_Icc (P : Partition1D a b) (i : Fin (P.n + 1)) : P.pts i ∈ Set.Icc a b :=
  ⟨P.first_eq.symm.le.trans (P.mono (Fin.zero_le i)), (P.mono (Fin.le_last i)).trans P.last_eq.le⟩

/-- Left endpoint `x_k` of the `k`-th subinterval. -/
def lower (P : Partition1D a b) (k : Fin P.n) : ℝ := P.pts k.castSucc
/-- Right endpoint `x_{k+1}` of the `k`-th subinterval. -/
def upper (P : Partition1D a b) (k : Fin P.n) : ℝ := P.pts k.succ

@[grind =] theorem lower_apply (P : Partition1D a b) (k : Fin P.n) :
    P.lower k = P.pts k.castSucc := by rfl
@[grind =] theorem upper_apply (P : Partition1D a b) (k : Fin P.n) :
    P.upper k = P.pts k.succ := by rfl
theorem lower_le_upper (P : Partition1D a b) (k : Fin P.n) : P.lower k ≤ P.upper k :=
  P.mono (Fin.castSucc_le_succ k)
theorem lower_lt_upper_of_strict {P : Partition1D a b} (hP : IsStrictPartition1D P) (k : Fin P.n) :
    P.lower k < P.upper k := by exact hP Fin.castSucc_lt_succ
theorem lower_mem_Icc (P : Partition1D a b) (k : Fin P.n) : P.lower k ∈ Set.Icc a b :=
  P.pts_mem_Icc k.castSucc
theorem upper_mem_Icc (P : Partition1D a b) (k : Fin P.n) : P.upper k ∈ Set.Icc a b :=
  P.pts_mem_Icc k.succ

/-- Single-cell partition `![a, b]` for `a ≤ b`. -/
def single (hab : a ≤ b) : Partition1D a b :=
  ⟨1, ![a, b], rfl, rfl, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Three-cell partition `![a, x, y, b]` for `a ≤ x ≤ y ≤ b`. -/
def threeCell {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) : Partition1D a b :=
  ⟨3, ![a, x, y, b], rfl, rfl, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith⟩

/-- Middle cell index of `threeCell hax hxy hyb` representing `[x, y]`. -/
def threeCellMid {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    Fin (threeCell hax hxy hyb).n :=
  ⟨1, by dsimp [threeCell]; omega⟩

@[simp, grind =] theorem threeCell_lower_mid {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    (threeCell hax hxy hyb).lower (threeCellMid hax hxy hyb) = x := by rfl

@[simp, grind =] theorem threeCell_upper_mid {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    (threeCell hax hxy hyb).upper (threeCellMid hax hxy hyb) = y := by rfl

/-- Uniform `k`-cell partition of `[a, b]` for `a ≤ b` and `0 < k`. -/
noncomputable def uniform (hab : a ≤ b) {k : ℕ} (hk : 0 < k) : Partition1D a b where
  n := k
  pts i := a + ((i.1 : ℝ) / (k : ℝ)) * (b - a)
  first_eq := by simp
  last_eq := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp [Fin.last, div_self hk_ne]
  mono i j hij := add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg k)) (sub_nonneg.mpr hab)) a

private theorem uniform_upper_sub_lower (hab : a ≤ b) {k : ℕ} (hk : 0 < k)
    (i : Fin (uniform hab hk).n) :
    (uniform hab hk).upper i - (uniform hab hk).lower i = (b - a) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rcases i with ⟨iv, _⟩
  change (a + (((iv + 1 : ℕ) : ℝ) / (k : ℝ)) * (b - a)) -
    (a + ((iv : ℝ) / (k : ℝ)) * (b - a)) = (b - a) / (k : ℝ)
  push_cast; field_simp; ring

/-- Mesh (norm) `‖P‖ = max_{1 ≤ k ≤ n} |x_k - x_{k-1}|` (`0` when `n = 0`). -/
noncomputable def mesh (P : Partition1D a b) : ℝ :=
  if h : (Finset.univ : Finset (Fin P.n)).Nonempty then
    Finset.univ.sup' h fun k ↦ |P.upper k - P.lower k|
  else 0

theorem mesh_nonneg (P : Partition1D a b) : 0 ≤ P.mesh := by
  rw [mesh]; split_ifs with h
  · obtain ⟨k, hk⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |P.upper j - P.lower j|) hk)
  · exact le_rfl

theorem abs_sub_le_mesh (P : Partition1D a b) (k : Fin P.n) : |P.upper k - P.lower k| ≤ P.mesh := by
  have hne : (Finset.univ : Finset (Fin P.n)).Nonempty := ⟨k, Finset.mem_univ k⟩
  simp only [mesh, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ |P.upper j - P.lower j|) (Finset.mem_univ k)

theorem mesh_le_iff (P : Partition1D a b) {B : ℝ} (hB : 0 ≤ B) :
    P.mesh ≤ B ↔ ∀ k : Fin P.n, |P.upper k - P.lower k| ≤ B := by
  refine ⟨fun h k ↦ (P.abs_sub_le_mesh k).trans h, fun h ↦ ?_⟩
  rw [mesh]; split_ifs with hne
  · exact Finset.sup'_le hne _ fun k _ ↦ h k
  · exact hB

theorem mesh_uniform (hab : a ≤ b) {k : ℕ} (hk : 0 < k) :
    (uniform hab hk).mesh = (b - a) / (k : ℝ) := by
  have hba : 0 ≤ (b - a) / (k : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg k)
  refine le_antisymm (((uniform hab hk).mesh_le_iff hba).mpr fun i ↦ ?_) ?_
  · rw [uniform_upper_sub_lower hab hk i, abs_of_nonneg hba]
  · let i0 : Fin (uniform hab hk).n := ⟨0, hk⟩
    have hle := (uniform hab hk).abs_sub_le_mesh i0
    rwa [uniform_upper_sub_lower hab hk i0, abs_of_nonneg hba] at hle

/-- Finite set of grid points of `P`. -/
noncomputable def pointSet (P : Partition1D a b) : Finset ℝ := Finset.univ.image P.pts

theorem mem_pointSet_iff (P : Partition1D a b) {x : ℝ} :
    x ∈ P.pointSet ↔ ∃ i : Fin (P.n + 1), P.pts i = x := by simp [pointSet]
theorem left_mem_pointSet (P : Partition1D a b) : a ∈ P.pointSet :=
  P.mem_pointSet_iff.mpr ⟨0, P.first_eq⟩
theorem right_mem_pointSet (P : Partition1D a b) : b ∈ P.pointSet :=
  P.mem_pointSet_iff.mpr ⟨Fin.last P.n, P.last_eq⟩
theorem lower_mem_pointSet (P : Partition1D a b) (k : Fin P.n) : P.lower k ∈ P.pointSet :=
  P.mem_pointSet_iff.mpr ⟨k.castSucc, rfl⟩
theorem upper_mem_pointSet (P : Partition1D a b) (k : Fin P.n) : P.upper k ∈ P.pointSet :=
  P.mem_pointSet_iff.mpr ⟨k.succ, rfl⟩
theorem pointSet_subset_Icc (P : Partition1D a b) {x : ℝ} (hx : x ∈ P.pointSet) :
    x ∈ Set.Icc a b := by obtain ⟨i, rfl⟩ := P.mem_pointSet_iff.mp hx; exact P.pts_mem_Icc i

/-- Canonical strict 1D partition obtained by sorting `S ⊆ [a, b]` containing `a` and `b`. -/
noncomputable def ofFinset (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hIcc : ∀ x ∈ S, x ∈ Set.Icc a b) : Partition1D a b :=
  let m : ℕ := S.card - 1
  let hm : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)).symm
  let e : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hm
  { n := m
    pts := fun i ↦ e i
    first_eq := by
      have ha_le : a ≤ e 0 := (hIcc _ (Finset.orderEmbOfFin_mem S hm 0)).1
      obtain ⟨j, hj⟩ : a ∈ Set.range e := (Finset.range_orderEmbOfFin S hm).symm ▸ ha
      exact le_antisymm (hj ▸ e.monotone (Fin.zero_le j)) ha_le
    last_eq := by
      have hle_b : e (Fin.last m) ≤ b := (hIcc _ (Finset.orderEmbOfFin_mem S hm (Fin.last m))).2
      obtain ⟨j, hj⟩ : b ∈ Set.range e := (Finset.range_orderEmbOfFin S hm).symm ▸ hb
      exact le_antisymm hle_b (hj ▸ e.monotone (Fin.le_last j))
    mono := e.strictMono.monotone }

theorem isStrictPartition1D_ofFinset (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hIcc : ∀ x ∈ S, x ∈ Set.Icc a b) : IsStrictPartition1D (ofFinset S ha hb hIcc) := by
  exact (S.orderEmbOfFin _).strictMono

@[simp] theorem pointSet_ofFinset (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hIcc : ∀ x ∈ S, x ∈ Set.Icc a b) : (ofFinset S ha hb hIcc).pointSet = S := by
  ext x; dsimp only [pointSet, ofFinset]; rw [Finset.mem_image]
  refine ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem S _ i, fun hx ↦ ?_⟩
  have hmem : x ∈ Set.range
      (S.orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, ha⟩)).symm) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := hmem; exact ⟨i, Finset.mem_univ i, hi⟩

/-- Common strict refinement of two 1D partitions `P` and `Q`. -/
noncomputable def refine (P Q : Partition1D a b) : Partition1D a b :=
  ofFinset (P.pointSet ∪ Q.pointSet)
    (Finset.mem_union_left _ P.left_mem_pointSet) (Finset.mem_union_left _ P.right_mem_pointSet)
    fun _ hx ↦ (Finset.mem_union.mp hx).elim P.pointSet_subset_Icc Q.pointSet_subset_Icc

theorem isStrictPartition1D_refine (P Q : Partition1D a b) :
    IsStrictPartition1D (P.refine Q) := by exact isStrictPartition1D_ofFinset _ _ _ _
@[simp] theorem pointSet_refine (P Q : Partition1D a b) :
    (P.refine Q).pointSet = P.pointSet ∪ Q.pointSet := by exact pointSet_ofFinset _ _ _ _
theorem pointSet_subset_refine_left (P Q : Partition1D a b) :
    P.pointSet ⊆ (P.refine Q).pointSet := by rw [pointSet_refine]; exact Finset.subset_union_left
theorem pointSet_subset_refine_right (P Q : Partition1D a b) :
    Q.pointSet ⊆ (P.refine Q).pointSet := by rw [pointSet_refine]; exact Finset.subset_union_right

private theorem existsUnique_parentIdx (P R : Partition1D a b)
    (hPR : P.pointSet ⊆ R.pointSet) (hR : IsStrictPartition1D R) (l : Fin R.n) :
    ∃! k : Fin P.n, P.lower k ≤ R.lower l ∧ R.upper l ≤ P.upper k := by
  classical
  have hlt : R.lower l < R.upper l := R.lower_lt_upper_of_strict hR l
  let A : Finset (Fin (P.n + 1)) := Finset.univ.filter fun i ↦ P.pts i ≤ R.lower l
  have hAne : A.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.first_eq.le.trans (R.lower_mem_Icc l).1⟩⟩
  let i0 : Fin (P.n + 1) := A.max' hAne
  have hi0_le : P.pts i0 ≤ R.lower l := (Finset.mem_filter.mp (A.max'_mem hAne)).2
  have hi0_ne : i0 ≠ Fin.last P.n := fun hlast ↦ by
    have hb_le : b ≤ R.lower l :=
      P.last_eq.symm.le.trans ((congrArg P.pts hlast.symm).le.trans hi0_le)
    linarith [(R.upper_mem_Icc l).2]
  let k : Fin P.n := ⟨i0.1, lt_of_le_of_ne (Nat.le_of_lt_succ i0.2) fun h ↦ hi0_ne (Fin.ext h)⟩
  have hk_low : P.lower k ≤ R.lower l := hi0_le
  have hk_up : R.upper l ≤ P.upper k := by
    have hnotA : k.succ ∉ A := fun hm ↦ by have : k.1 + 1 ≤ k.1 := A.le_max' k.succ hm; omega
    have hgt : R.lower l < P.pts k.succ :=
      not_le.mp fun hle ↦ hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    obtain ⟨j, hj⟩ := R.mem_pointSet_iff.mp (hPR (P.upper_mem_pointSet k))
    change R.pts j = P.pts k.succ at hj; rw [← hj] at hgt
    have hlj : l.succ ≤ j := hR.lt_iff_lt.mp hgt
    simpa [upper, hj] using R.mono hlj
  refine ⟨k, ⟨hk_low, hk_up⟩, fun k' hk' ↦ ?_⟩
  rcases lt_trichotomy k' k with hlt' | rfl | hgt'
  · have hmid : P.upper k' ≤ P.lower k := P.mono (hlt' : k'.succ ≤ k.castSucc)
    linarith [hk'.2, hk_low]
  · rfl
  · have hmid : P.upper k ≤ P.lower k' := P.mono (hgt' : k.succ ≤ k'.castSucc)
    linarith [hk_up, hk'.1]

/-- Unique parent cell index in `P` containing subinterval `l` of a strict refinement `R`. -/
noncomputable def parentIdx (P R : Partition1D a b)
    (hPR : P.pointSet ⊆ R.pointSet) (hR : IsStrictPartition1D R) (l : Fin R.n) : Fin P.n :=
  (existsUnique_parentIdx P R hPR hR l).choose

theorem parentIdx_spec (P R : Partition1D a b)
    (hPR : P.pointSet ⊆ R.pointSet) (hR : IsStrictPartition1D R) (l : Fin R.n) :
    P.lower (parentIdx P R hPR hR l) ≤ R.lower l ∧
      R.upper l ≤ P.upper (parentIdx P R hPR hR l) := by
  exact (existsUnique_parentIdx P R hPR hR l).choose_spec.1

theorem parentIdx_eq_iff (P R : Partition1D a b)
    (hPR : P.pointSet ⊆ R.pointSet) (hR : IsStrictPartition1D R) (l : Fin R.n) (k : Fin P.n) :
    parentIdx P R hPR hR l = k ↔ P.lower k ≤ R.lower l ∧ R.upper l ≤ P.upper k := by
  exact ⟨fun h ↦ h ▸ parentIdx_spec P R hPR hR l,
    fun hk ↦ ((existsUnique_parentIdx P R hPR hR l).choose_spec.2 k hk).symm⟩

theorem mesh_le_of_pointSet_subset {P R : Partition1D a b}
    (hPR : P.pointSet ⊆ R.pointSet) (hR : IsStrictPartition1D R) : R.mesh ≤ P.mesh := by
  rw [R.mesh_le_iff P.mesh_nonneg]; intro l
  obtain ⟨hlow, hup⟩ := parentIdx_spec P R hPR hR l
  rw [abs_of_nonneg (sub_nonneg.mpr (R.lower_le_upper l))]
  exact (by linarith : R.upper l - R.lower l ≤ _).trans
    ((le_abs_self _).trans (P.abs_sub_le_mesh _))

theorem mesh_refine_le_left (P Q : Partition1D a b) : (P.refine Q).mesh ≤ P.mesh :=
  mesh_le_of_pointSet_subset (pointSet_subset_refine_left P Q) (isStrictPartition1D_refine P Q)
theorem mesh_refine_le_right (P Q : Partition1D a b) : (P.refine Q).mesh ≤ Q.mesh :=
  mesh_le_of_pointSet_subset (pointSet_subset_refine_right P Q) (isStrictPartition1D_refine P Q)
theorem mesh_refine_le_min (P Q : Partition1D a b) : (P.refine Q).mesh ≤ min P.mesh Q.mesh :=
  le_min (mesh_refine_le_left P Q) (mesh_refine_le_right P Q)

private noncomputable def idxOfPoint (R : Partition1D a b) {c : ℝ}
    (hc : c ∈ R.pointSet) : Fin (R.n + 1) := (R.mem_pointSet_iff.mp hc).choose
private theorem pts_idxOfPoint (R : Partition1D a b) {c : ℝ} (hc : c ∈ R.pointSet) :
    R.pts (R.idxOfPoint hc) = c := (R.mem_pointSet_iff.mp hc).choose_spec

/-- Direct index-slice of a strict partition `R` between grid values `c < d` in `R.pointSet`. -/
noncomputable def sliceBetween {c d : ℝ} (R : Partition1D a b) (hR : IsStrictPartition1D R)
    (hc : c ∈ R.pointSet) (hd : d ∈ R.pointSet) (hcd : c < d) : Partition1D c d :=
  have hle : (R.idxOfPoint hc).1 ≤ (R.idxOfPoint hd).1 :=
    hR.le_iff_le.mp ((R.pts_idxOfPoint hc).symm ▸ (R.pts_idxOfPoint hd).symm ▸ hcd.le)
  have hi1 : (R.idxOfPoint hd).1 < R.n + 1 := (R.idxOfPoint hd).2
  { n := (R.idxOfPoint hd).1 - (R.idxOfPoint hc).1
    pts j := R.pts ⟨(R.idxOfPoint hc).1 + j.1, by have := j.2; omega⟩
    first_eq := by simpa using R.pts_idxOfPoint hc
    last_eq := by
      have hidx : (⟨(R.idxOfPoint hc).1 + ((R.idxOfPoint hd).1 - (R.idxOfPoint hc).1),
          by omega⟩ : Fin (R.n + 1)) = R.idxOfPoint hd := Fin.ext (by dsimp; omega)
      simpa [Fin.last, hidx] using R.pts_idxOfPoint hd
    mono x y hxy := R.mono (Fin.mk_le_mk.mpr (by have : x.1 ≤ y.1 := hxy; omega)) }

theorem isStrictPartition1D_sliceBetween {c d : ℝ} (R : Partition1D a b)
    (hR : IsStrictPartition1D R) (hc : c ∈ R.pointSet) (hd : d ∈ R.pointSet) (hcd : c < d) :
    IsStrictPartition1D (R.sliceBetween hR hc hd hcd) := by
  intro x y hxy; exact hR (Fin.mk_lt_mk.mpr (by have : x.1 < y.1 := hxy; omega))

theorem subset_pointSet_sliceBetween {c d : ℝ} (R : Partition1D a b)
    (hR : IsStrictPartition1D R) (hc : c ∈ R.pointSet) (hd : d ∈ R.pointSet) (hcd : c < d)
    {x : ℝ} (hxR : x ∈ R.pointSet) (hcx : c ≤ x) (hxd : x ≤ d) :
    x ∈ (R.sliceBetween hR hc hd hcd).pointSet := by
  obtain ⟨r, rfl⟩ := R.mem_pointSet_iff.mp hxR
  have hr0 : (R.idxOfPoint hc).1 ≤ r.1 := hR.le_iff_le.mp ((R.pts_idxOfPoint hc).symm ▸ hcx)
  have hr1 : r.1 ≤ (R.idxOfPoint hd).1 := hR.le_iff_le.mp ((R.pts_idxOfPoint hd).symm ▸ hxd)
  rw [mem_pointSet_iff]
  refine ⟨⟨r.1 - (R.idxOfPoint hc).1, by dsimp [sliceBetween]; omega⟩, ?_⟩
  dsimp [sliceBetween]; congr 1; exact Fin.ext (by dsimp; omega)

private theorem sliceCellEquiv {c d : ℝ} (P R : Partition1D a b)
    (hPR : P.pointSet ⊆ R.pointSet) (hR : IsStrictPartition1D R) (k : Fin P.n)
    (hc_eq : c = P.lower k) (hd_eq : d = P.upper k) (hcd : c < d) :
    let hc : c ∈ R.pointSet := hc_eq ▸ hPR (P.lower_mem_pointSet k)
    let hd : d ∈ R.pointSet := hd_eq ▸ hPR (P.upper_mem_pointSet k)
    ∃ e : Fin (R.sliceBetween hR hc hd hcd).n ≃ {l : Fin R.n // parentIdx P R hPR hR l = k},
      (∀ j, (R.sliceBetween hR hc hd hcd).lower j = R.lower (e j).1) ∧
      (∀ j, (R.sliceBetween hR hc hd hcd).upper j = R.upper (e j).1) := by
  intro hc hd
  have hi0 : R.pts (R.idxOfPoint hc) = P.lower k := (R.pts_idxOfPoint hc).trans hc_eq
  have hi1 : R.pts (R.idxOfPoint hd) = P.upper k := (R.pts_idxOfPoint hd).trans hd_eq
  have hi1_bound : (R.idxOfPoint hd).1 < R.n + 1 := (R.idxOfPoint hd).2
  refine ⟨{
    toFun := fun j ↦
      have hj : j.1 < (R.idxOfPoint hd).1 - (R.idxOfPoint hc).1 := j.2
      ⟨⟨(R.idxOfPoint hc).1 + j.1, by omega⟩, (parentIdx_eq_iff P R hPR hR _ k).mpr
        ⟨hi0 ▸ R.mono (show R.idxOfPoint hc ≤ (⟨(R.idxOfPoint hc).1 + j.1, _⟩ : Fin R.n).castSucc
           from Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc]; omega)),
         hi1 ▸ R.mono (show (⟨(R.idxOfPoint hc).1 + j.1, _⟩ : Fin R.n).succ ≤ R.idxOfPoint hd from
           Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ]; omega))⟩⟩
    invFun := fun l ↦ ⟨l.1.1 - (R.idxOfPoint hc).1, by
      obtain ⟨h1, h2⟩ := (parentIdx_eq_iff P R hPR hR l.1 k).mp l.2
      have : (R.idxOfPoint hc).1 ≤ l.1.1 := hR.le_iff_le.mp (hi0.symm ▸ h1)
      have : l.1.1 + 1 ≤ (R.idxOfPoint hd).1 := hR.le_iff_le.mp (hi1.symm ▸ h2)
      dsimp [sliceBetween]; omega⟩
    left_inv := fun j ↦ Fin.ext (by dsimp; omega)
    right_inv := fun l ↦ Subtype.ext <| Fin.ext (by
      obtain ⟨h1, _⟩ := (parentIdx_eq_iff P R hPR hR l.1 k).mp l.2
      have : (R.idxOfPoint hc).1 ≤ l.1.1 := hR.le_iff_le.mp (hi0.symm ▸ h1)
      dsimp; omega)
  }, fun _ ↦ rfl, fun _ ↦ by dsimp [sliceBetween, upper]; congr 1⟩

/-- One-dimensional telescoping of `coordDiff j a b g r` across any `Partition1D a b`. -/
theorem sum_coordDiff {N : ℕ} (P : Partition1D a b) (j : Fin N)
    (g : (Fin N → ℝ) → ℝ) (r : Fin N → ℝ) :
    (∑ k : Fin P.n, coordDiff j (P.lower k) (P.upper k) g r) = coordDiff j a b g r := by
  have hseq : ∀ (m : ℕ) (pts : Fin (m + 1) → ℝ),
      (∑ k : Fin m, (g (Function.update r j (pts k.succ)) -
        g (Function.update r j (pts k.castSucc)))) =
        g (Function.update r j (pts (Fin.last m))) - g (Function.update r j (pts 0)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        intro pts; rw [Fin.sum_univ_castSucc]
        have hprev := ih (fun i ↦ pts i.castSucc)
        simp only [Fin.castSucc_zero] at hprev
        have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
        simp only [hcs, hprev, hlast]; ring
  simpa only [coordDiff_apply, lower, upper, P.first_eq, P.last_eq] using hseq P.n P.pts

end Partition1D

/-- Rectangular grid partition along a coordinate subset `v : Finset (Fin N)`. -/
abbrev SubGridPartition {N : ℕ} (v : Finset (Fin N)) (s t : Fin N → ℝ) : Type :=
  ∀ m : v, Partition1D (s m.1) (t m.1)

/-- Full `N`-dimensional rectangular grid partition of `[s, t]`. -/
abbrev GridPartition {N : ℕ} (s t : Fin N → ℝ) : Type :=
  ∀ m : Fin N, Partition1D (s m) (t m)

/-- Coordinatewise strictness for a `SubGridPartition`. -/
def IsStrictSubGridPartition {N : ℕ} {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) : Prop := ∀ m : v, IsStrictPartition1D (P m)

/-- Coordinatewise strictness for a `GridPartition`. -/
def IsStrictGridPartition {N : ℕ} {s t : Fin N → ℝ} (P : GridPartition s t) : Prop :=
  ∀ m : Fin N, IsStrictPartition1D (P m)

@[simp, grind =] theorem isStrictSubGridPartition_iff {N : ℕ} {v : Finset (Fin N)}
    {s t : Fin N → ℝ} {P : SubGridPartition v s t} :
    IsStrictSubGridPartition P ↔ ∀ m : v, IsStrictPartition1D (P m) := by rfl

@[simp, grind =] theorem isStrictGridPartition_iff {N : ℕ} {s t : Fin N → ℝ}
    {P : GridPartition s t} :
    IsStrictGridPartition P ↔ ∀ m : Fin N, IsStrictPartition1D (P m) := by rfl

namespace SubGridPartition

variable {N : ℕ} {v : Finset (Fin N)} {s t : Fin N → ℝ}

/-- Cell index type `∏_{m ∈ v} Fin (P m).n`. -/
abbrev Idx (P : SubGridPartition v s t) : Type := ∀ m : v, Fin (P m).n

/-- Lower corner of cell `c` on `v`, completed outside `v` by `z`. -/
def cellLower (P : SubGridPartition v s t) (c : P.Idx) (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if hi : i ∈ v then (P ⟨i, hi⟩).lower (c ⟨i, hi⟩) else z i
/-- Upper corner of cell `c` on `v`, completed outside `v` by `z`. -/
def cellUpper (P : SubGridPartition v s t) (c : P.Idx) (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if hi : i ∈ v then (P ⟨i, hi⟩).upper (c ⟨i, hi⟩) else z i

@[simp, grind =] theorem cellLower_of_mem (P : SubGridPartition v s t) (c : P.Idx) (z : Fin N → ℝ)
    {i : Fin N} (hi : i ∈ v) : P.cellLower c z i = (P ⟨i, hi⟩).lower (c ⟨i, hi⟩) := by
  simp [cellLower, hi]
@[simp, grind =] theorem cellLower_of_notMem (P : SubGridPartition v s t) (c : P.Idx)
    (z : Fin N → ℝ) {i : Fin N} (hi : i ∉ v) : P.cellLower c z i = z i := by
  simp [cellLower, hi]
@[simp, grind =] theorem cellUpper_of_mem (P : SubGridPartition v s t) (c : P.Idx) (z : Fin N → ℝ)
    {i : Fin N} (hi : i ∈ v) : P.cellUpper c z i = (P ⟨i, hi⟩).upper (c ⟨i, hi⟩) := by
  simp [cellUpper, hi]
@[simp, grind =] theorem cellUpper_of_notMem (P : SubGridPartition v s t) (c : P.Idx)
    (z : Fin N → ℝ) {i : Fin N} (hi : i ∉ v) : P.cellUpper c z i = z i := by
  simp [cellUpper, hi]

theorem cellLower_le_cellUpper (P : SubGridPartition v s t) (c : P.Idx) (z : Fin N → ℝ)
    (i : Fin N) : P.cellLower c z i ≤ P.cellUpper c z i := by
  by_cases hi : i ∈ v <;> simp [hi, Partition1D.lower_le_upper]

/-- Single-cell sub-grid partition along `v`. -/
def single (hst : ∀ i ∈ v, s i ≤ t i) : SubGridPartition v s t :=
  fun m ↦ Partition1D.single (hst m.1 m.2)

/-- Unique cell index of `SubGridPartition.single hst`. -/
def singleIdx (hst : ∀ i ∈ v, s i ≤ t i) : (single hst).Idx :=
  fun _ ↦ ⟨0, by dsimp [single, Partition1D.single]; omega⟩

@[simp, grind =] theorem single_lower (hst : ∀ i ∈ v, s i ≤ t i) (m : v) :
    (single hst m).lower (singleIdx hst m) = s m.1 := by rfl

@[simp, grind =] theorem single_upper (hst : ∀ i ∈ v, s i ≤ t i) (m : v) :
    (single hst m).upper (singleIdx hst m) = t m.1 := by rfl

/-- Common strict refinement of two sub-grid partitions. -/
noncomputable def refine (P Q : SubGridPartition v s t) : SubGridPartition v s t :=
  fun m ↦ (P m).refine (Q m)

theorem isStrictSubGridPartition_refine (P Q : SubGridPartition v s t) :
    IsStrictSubGridPartition (P.refine Q) := by
  exact fun m ↦ Partition1D.isStrictPartition1D_refine (P m) (Q m)
theorem pointSet_subset_refine_left (P Q : SubGridPartition v s t) (m : v) :
    (P m).pointSet ⊆ ((P.refine Q) m).pointSet :=
  Partition1D.pointSet_subset_refine_left (P m) (Q m)
theorem pointSet_subset_refine_right (P Q : SubGridPartition v s t) (m : v) :
    (Q m).pointSet ⊆ ((P.refine Q) m).pointSet :=
  Partition1D.pointSet_subset_refine_right (P m) (Q m)

/-- Extension of `P : SubGridPartition v s t` to `w` via single-cell `[s_i, t_i]` factors on
`w \ v`. -/
def extendToSuperset {w : Finset (Fin N)} (hst : ∀ i ∈ w, s i ≤ t i)
    (P : SubGridPartition v s t) : SubGridPartition w s t :=
  fun m ↦ if hm : m.1 ∈ v then P ⟨m.1, hm⟩ else Partition1D.single (hst m.1 m.2)

/-- Bijection between `P.Idx` and `(P.extendToSuperset hst).Idx` when `v ⊆ w`. -/
def extendToSupersetIdxEquiv {w : Finset (Fin N)} (hvw : v ⊆ w) (hst : ∀ i ∈ w, s i ≤ t i)
    (P : SubGridPartition v s t) : P.Idx ≃ (P.extendToSuperset hst).Idx where
  toFun c m :=
    if hm : m.1 ∈ v then Fin.cast (by simp [extendToSuperset, hm]) (c ⟨m.1, hm⟩)
    else Fin.cast (by simp [extendToSuperset, hm, Partition1D.single]) (0 : Fin 1)
  invFun d m := Fin.cast (by simp [extendToSuperset, m.2]) (d ⟨m.1, hvw m.2⟩)
  left_inv c := by ext m; simp [m.2]
  right_inv d := by
    ext m; by_cases hm : m.1 ∈ v
    · simp [hm]
    · have hn1 : (P.extendToSuperset hst m).n = 1 := by
        simp [extendToSuperset, hm, Partition1D.single]
      have hlt : (d m).1 < 1 := hn1 ▸ (d m).2
      dsimp; split_ifs; simp; omega

private theorem lower_congr_eq {a b : ℝ} {Q Q' : Partition1D a b} (hQ : Q = Q')
    {k : Fin Q.n} {k' : Fin Q'.n} (hk : k.1 = k'.1) : Q.lower k = Q'.lower k' := by
  subst hQ; exact congrArg Q.pts (Fin.ext hk)

private theorem upper_congr_eq {a b : ℝ} {Q Q' : Partition1D a b} (hQ : Q = Q')
    {k : Fin Q.n} {k' : Fin Q'.n} (hk : k.1 = k'.1) : Q.upper k = Q'.upper k' := by
  subst hQ; exact congrArg Q.pts (Fin.ext (by simp [hk]))

theorem extendToSuperset_cellLower {w : Finset (Fin N)} (hvw : v ⊆ w) (hst : ∀ i ∈ w, s i ≤ t i)
    (P : SubGridPartition v s t) (c : P.Idx) (z : Fin N → ℝ) {i : Fin N} (hi : i ∈ w) :
    (P.extendToSuperset hst).cellLower (P.extendToSupersetIdxEquiv hvw hst c) z i =
      if hiv : i ∈ v then (P ⟨i, hiv⟩).lower (c ⟨i, hiv⟩) else s i := by
  rw [cellLower_of_mem _ _ z hi]
  by_cases hiv : i ∈ v
  · simp only [hiv, ↓reduceDIte]
    exact lower_congr_eq (by simp [extendToSuperset, hiv])
      (by simp [extendToSupersetIdxEquiv, hiv])
  · simp only [hiv, ↓reduceDIte]
    exact (lower_congr_eq (Q' := Partition1D.single (hst i hi))
      (by simp [extendToSuperset, hiv])
      (k' := (0 : Fin 1)) (by simp [extendToSupersetIdxEquiv, hiv])).trans
      (Partition1D.single (hst i hi)).first_eq

theorem extendToSuperset_cellUpper {w : Finset (Fin N)} (hvw : v ⊆ w) (hst : ∀ i ∈ w, s i ≤ t i)
    (P : SubGridPartition v s t) (c : P.Idx) (z : Fin N → ℝ) {i : Fin N} (hi : i ∈ w) :
    (P.extendToSuperset hst).cellUpper (P.extendToSupersetIdxEquiv hvw hst c) z i =
      if hiv : i ∈ v then (P ⟨i, hiv⟩).upper (c ⟨i, hiv⟩) else t i := by
  rw [cellUpper_of_mem _ _ z hi]
  by_cases hiv : i ∈ v
  · simp only [hiv, ↓reduceDIte]
    exact upper_congr_eq (by simp [extendToSuperset, hiv])
      (by simp [extendToSupersetIdxEquiv, hiv])
  · simp only [hiv, ↓reduceDIte]
    exact (upper_congr_eq (Q' := Partition1D.single (hst i hi))
      (by simp [extendToSuperset, hiv])
      (k' := (0 : Fin 1)) (by simp [extendToSupersetIdxEquiv, hiv])).trans
      (Partition1D.single (hst i hi)).last_eq

/-- Parent cell map from cells of a strict refinement `R` of `P` to cells of `P`. -/
noncomputable def parentCell (P R : SubGridPartition v s t)
    (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet)
    (hR : IsStrictSubGridPartition R) (d : R.Idx) : P.Idx :=
  fun m ↦ Partition1D.parentIdx (P m) (R m) (hPR m) (hR m) (d m)

theorem parentCell_eq_iff (P R : SubGridPartition v s t)
    (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet)
    (hR : IsStrictSubGridPartition R) (d : R.Idx) (c : P.Idx) :
    parentCell P R hPR hR d = c ↔
      ∀ m : v, (P m).lower (c m) ≤ (R m).lower (d m) ∧ (R m).upper (d m) ≤ (P m).upper (c m) := by
  exact funext_iff.trans <| forall_congr' fun m ↦
    Partition1D.parentIdx_eq_iff (P m) (R m) (hPR m) (hR m) (d m) (c m)

/-- Exact telescoping of `subRectIncrement v f` across all cells of a `SubGridPartition v s t`. -/
theorem sum_subRectIncrement_cells (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (P : SubGridPartition v s t) (z : Fin N → ℝ) :
    (∑ c : P.Idx, subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z) =
      subRectIncrement v f s t z := by
  induction v using Finset.induction_on generalizing z with
  | empty =>
      let _ : Unique P.Idx :=
        { default := fun m ↦ (Finset.notMem_empty m.1 m.2).elim
          uniq := fun _ ↦ funext fun m ↦ (Finset.notMem_empty m.1 m.2).elim }
      rw [Fintype.sum_unique]; simp
  | insert j u hj ih =>
      let jMem : ↥(insert j u) := ⟨j, Finset.mem_insert_self j u⟩
      let Pu : SubGridPartition u s t := fun m ↦ P ⟨m.1, Finset.mem_insert_of_mem m.2⟩
      let e : P.Idx ≃ Fin (P jMem).n × Pu.Idx :=
        { toFun := fun c ↦ (c jMem, fun m ↦ c ⟨m.1, Finset.mem_insert_of_mem m.2⟩)
          invFun := fun p m ↦
            if hmj : m.1 = j then
              Fin.cast (congrArg (fun x ↦ (P x).n) (Subtype.ext hmj.symm)) p.1
            else p.2 ⟨m.1, (Finset.mem_insert.mp m.2).resolve_left hmj⟩
          left_inv := fun c ↦ by
            ext m; by_cases hmj : m.1 = j
            · have hm : m = jMem := Subtype.ext hmj; subst hm; simp
            · simp [hmj]
          right_inv := fun ⟨k, c'⟩ ↦
            Prod.ext (by simp [jMem]) (funext fun m ↦ by
              have hne : m.1 ≠ j := fun h ↦ hj (h ▸ m.2); simp [hne]) }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hcell : ∀ (k : Fin (P jMem).n) (c' : Pu.Idx),
          subRectIncrement (insert j u) f
              (P.cellLower (e.symm (k, c')) z) (P.cellUpper (e.symm (k, c')) z) z =
            coordDiff j ((P jMem).lower k) ((P jMem).upper k)
              (subRectIncrement u f (Pu.cellLower c' z) (Pu.cellUpper c' z)) z := by
        intro k c'; rw [subRectIncrement_insert hj]
        have hlow_j : P.cellLower (e.symm (k, c')) z j = (P jMem).lower k := by
          simp [cellLower, e, jMem]
        have hup_j : P.cellUpper (e.symm (k, c')) z j = (P jMem).upper k := by
          simp [cellUpper, e, jMem]
        have hinc : subRectIncrement u f
              (P.cellLower (e.symm (k, c')) z) (P.cellUpper (e.symm (k, c')) z) =
            subRectIncrement u f (Pu.cellLower c' z) (Pu.cellUpper c' z) := by
          ext r
          refine subRectIncrement_congr (fun _ ↦ rfl) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
            (fun _ _ ↦ rfl) <;>
          · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simp [cellLower, cellUpper, Pu, e, Finset.mem_insert_of_mem hi, hi, hij]
        rw [hlow_j, hup_j, hinc]
      simp_rw [hcell]; rw [Finset.sum_comm]
      simp_rw [fun c' ↦ (P jMem).sum_coordDiff j _ z, coordDiff_apply, Finset.sum_sub_distrib]
      have hupd : ∀ (y : ℝ) (c' : Pu.Idx),
          subRectIncrement u f (Pu.cellLower c' z) (Pu.cellUpper c' z) (Function.update z j y) =
            subRectIncrement u f (Pu.cellLower c' (Function.update z j y))
              (Pu.cellUpper c' (Function.update z j y)) (Function.update z j y) := fun y c' ↦
        subRectIncrement_congr (fun _ ↦ rfl)
          (fun i hi ↦ by rw [Pu.cellLower_of_mem c' z hi, Pu.cellLower_of_mem c' _ hi])
          (fun i hi ↦ by rw [Pu.cellUpper_of_mem c' z hi, Pu.cellUpper_of_mem c' _ hi])
          (fun _ _ ↦ rfl)
      rw [Finset.sum_congr rfl fun c' _ ↦ hupd (t j) c',
        Finset.sum_congr rfl fun c' _ ↦ hupd (s j) c', ih Pu, ih Pu,
        ← coordDiff_apply, ← subRectIncrement_insert hj]

/-- Restriction of a strict refinement `R` of `P` to a non-degenerate cell `c : P.Idx`. -/
noncomputable def sliceCell (P R : SubGridPartition v s t)
    (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictSubGridPartition R)
    (c : P.Idx) (z : Fin N → ℝ) (hc : ∀ m : v, (P m).lower (c m) < (P m).upper (c m)) :
    SubGridPartition v (P.cellLower c z) (P.cellUpper c z) :=
  fun m ↦ (R m).sliceBetween (hR m)
    ((P.cellLower_of_mem c z m.2).symm ▸ hPR m ((P m).lower_mem_pointSet (c m)))
    ((P.cellUpper_of_mem c z m.2).symm ▸ hPR m ((P m).upper_mem_pointSet (c m)))
    (by simpa [m.2] using hc m)

theorem isStrictSubGridPartition_sliceCell (P R : SubGridPartition v s t)
    (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictSubGridPartition R)
    (c : P.Idx) (z : Fin N → ℝ) (hc : ∀ m : v, (P m).lower (c m) < (P m).upper (c m)) :
    IsStrictSubGridPartition (sliceCell P R hPR hR c z hc) :=
  fun m ↦ Partition1D.isStrictPartition1D_sliceBetween (R m) (hR m) _ _ _

theorem subset_pointSet_sliceCell (P R : SubGridPartition v s t)
    (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictSubGridPartition R)
    (c : P.Idx) (z : Fin N → ℝ) (hc : ∀ m : v, (P m).lower (c m) < (P m).upper (c m))
    (m : v) {x : ℝ} (hxR : x ∈ (R m).pointSet)
    (hxIcc : x ∈ Set.Icc (P.cellLower c z m.1) (P.cellUpper c z m.1)) :
    x ∈ (sliceCell P R hPR hR c z hc m).pointSet :=
  Partition1D.subset_pointSet_sliceBetween (R m) (hR m) _ _ _ hxR hxIcc.1 hxIcc.2

private theorem sliceCellIdxEquiv (P R : SubGridPartition v s t)
    (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictSubGridPartition R)
    (c : P.Idx) (z : Fin N → ℝ) (hc : ∀ m : v, (P m).lower (c m) < (P m).upper (c m)) :
    ∃ e : (sliceCell P R hPR hR c z hc).Idx ≃ {d : R.Idx // parentCell P R hPR hR d = c},
      (∀ q, (sliceCell P R hPR hR c z hc).cellLower q z = R.cellLower (e q).1 z) ∧
      (∀ q, (sliceCell P R hPR hR c z hc).cellUpper q z = R.cellUpper (e q).1 z) := by
  choose em hlow_m hup_m using fun m : v ↦
    Partition1D.sliceCellEquiv (P m) (R m) (hPR m) (hR m) (c m)
      (P.cellLower_of_mem c z m.2) (P.cellUpper_of_mem c z m.2) (by simpa [m.2] using hc m)
  let e : (sliceCell P R hPR hR c z hc).Idx ≃ {d : R.Idx // parentCell P R hPR hR d = c} :=
    { toFun := fun q ↦ ⟨fun m ↦ (em m (q m)).1, funext fun m ↦ (em m (q m)).2⟩
      invFun := fun d m ↦ (em m).symm ⟨d.1 m, congrFun d.2 m⟩
      left_inv := fun q ↦ funext fun m ↦ (em m).symm_apply_apply (q m)
      right_inv := fun d ↦ Subtype.ext <| funext fun m ↦
        congrArg Subtype.val ((em m).apply_symm_apply ⟨d.1 m, congrFun d.2 m⟩) }
  refine ⟨e, fun q ↦ ?_, fun q ↦ ?_⟩ <;> ext i <;> by_cases hi : i ∈ v
  · rw [SubGridPartition.cellLower_of_mem _ q z hi,
      SubGridPartition.cellLower_of_mem _ (e q).1 z hi]
    exact hlow_m ⟨i, hi⟩ (q ⟨i, hi⟩)
  · simp [hi]
  · rw [SubGridPartition.cellUpper_of_mem _ q z hi,
      SubGridPartition.cellUpper_of_mem _ (e q).1 z hi]
    exact hup_m ⟨i, hi⟩ (q ⟨i, hi⟩)
  · simp [hi]

theorem filter_parentCell_eq_empty_of_eq (P R : SubGridPartition v s t)
    (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictSubGridPartition R) (c : P.Idx)
    (hdeg : ∃ m : v, (P m).lower (c m) = (P m).upper (c m)) :
    (Finset.univ.filter fun d : R.Idx ↦ parentCell P R hPR hR d = c) = ∅ := by
  obtain ⟨m, hm⟩ := hdeg; rw [Finset.filter_eq_empty_iff]; intro d _ hd
  obtain ⟨h1, h2⟩ := (parentCell_eq_iff P R hPR hR d c).mp hd m
  linarith [(R m).lower_lt_upper_of_strict (hR m) (d m)]

theorem sum_parentCell_eq_sliceCell {M : Type*} [AddCommMonoid M]
    (Φ : (Fin N → ℝ) → (Fin N → ℝ) → M) (P R : SubGridPartition v s t)
    (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictSubGridPartition R)
    (c : P.Idx) (z : Fin N → ℝ) (hc : ∀ m : v, (P m).lower (c m) < (P m).upper (c m)) :
    (∑ d ∈ Finset.univ.filter (fun d : R.Idx ↦ parentCell P R hPR hR d = c),
        Φ (R.cellLower d z) (R.cellUpper d z)) =
      ∑ q : (sliceCell P R hPR hR c z hc).Idx,
        Φ ((sliceCell P R hPR hR c z hc).cellLower q z)
          ((sliceCell P R hPR hR c z hc).cellUpper q z) := by
  obtain ⟨e, hlow, hup⟩ := sliceCellIdxEquiv P R hPR hR c z hc
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun d : R.Idx ↦ parentCell P R hPR hR d = c)]
  let eFin : (sliceCell P R hPR hR c z hc).Idx ≃
      ↥(Finset.univ.filter fun d : R.Idx ↦ parentCell P R hPR hR d = c) :=
    e.trans (Equiv.subtypeEquivRight fun d ↦ by simp)
  rw [← Equiv.sum_comp eFin]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [eFin, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, ← hlow, ← hup]

/-- Exact telescoping of `subRectIncrement v f` over refinement subcells inside parent cell `c`. -/
theorem sum_subRectIncrement_subcells (f : (Fin N → ℝ) → ℝ) (P R : SubGridPartition v s t)
    (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictSubGridPartition R)
    (c : P.Idx) (z : Fin N → ℝ) :
    (∑ d ∈ Finset.univ.filter (fun d : R.Idx ↦ parentCell P R hPR hR d = c),
        subRectIncrement v f (R.cellLower d z) (R.cellUpper d z) z) =
      subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z := by
  by_cases hdeg : ∃ m : v, (P m).lower (c m) = (P m).upper (c m)
  · rw [filter_parentCell_eq_empty_of_eq P R hPR hR c hdeg, Finset.sum_empty]
    obtain ⟨m, hm⟩ := hdeg
    exact (subRectIncrement_eq_zero_of_eq f z ⟨m.1, m.2, by simpa [m.2] using hm⟩).symm
  · push Not at hdeg
    have hc : ∀ m : v, (P m).lower (c m) < (P m).upper (c m) :=
      fun m ↦ lt_of_le_of_ne ((P m).lower_le_upper (c m)) (hdeg m)
    rw [sum_parentCell_eq_sliceCell (fun a b ↦ subRectIncrement v f a b z) P R hPR hR c z hc]
    exact (sliceCell P R hPR hR c z hc).sum_subRectIncrement_cells v f z

end SubGridPartition

namespace GridPartition

variable {N : ℕ} {s t : Fin N → ℝ}

/-- Cell index type `∏_{m : Fin N} Fin (P m).n`. -/
abbrev Idx (P : GridPartition s t) : Type := ∀ m : Fin N, Fin (P m).n
/-- Restriction of a full `GridPartition s t` to `v : Finset (Fin N)`. -/
abbrev restrict (P : GridPartition s t) (v : Finset (Fin N)) : SubGridPartition v s t :=
  fun m ↦ P m.1
/-- Lower corner of cell `c`. -/
def cellLower (P : GridPartition s t) (c : P.Idx) : Fin N → ℝ := fun m ↦ (P m).lower (c m)
/-- Upper corner of cell `c`. -/
def cellUpper (P : GridPartition s t) (c : P.Idx) : Fin N → ℝ := fun m ↦ (P m).upper (c m)
/-- Closed hyperrectangle cell `I_c = [cellLower c, cellUpper c]`. -/
def cellBox (P : GridPartition s t) (c : P.Idx) : Set (Fin N → ℝ) :=
  hyperrect (P.cellLower c) (P.cellUpper c)

@[simp, grind =] theorem cellLower_apply (P : GridPartition s t) (c : P.Idx) (m : Fin N) :
    P.cellLower c m = (P m).lower (c m) := by rfl
@[simp, grind =] theorem cellUpper_apply (P : GridPartition s t) (c : P.Idx) (m : Fin N) :
    P.cellUpper c m = (P m).upper (c m) := by rfl
theorem cellBox_def (P : GridPartition s t) (c : P.Idx) :
    P.cellBox c = hyperrect (P.cellLower c) (P.cellUpper c) := by rfl

theorem cellLower_le_cellUpper (P : GridPartition s t) (c : P.Idx) (m : Fin N) :
    P.cellLower c m ≤ P.cellUpper c m := by exact (P m).lower_le_upper (c m)
theorem cellBox_nonempty (P : GridPartition s t) (c : P.Idx) : (P.cellBox c).Nonempty := by
  exact ⟨P.cellLower c, left_mem_hyperrect (P.cellLower_le_cellUpper c)⟩
theorem cellBox_subset_hyperrect (P : GridPartition s t) (c : P.Idx) :
    P.cellBox c ⊆ hyperrect s t := by
  intro _ hx; refine mem_hyperrect_iff.mpr fun m ↦
    ⟨((P m).lower_mem_Icc (c m)).1.trans (mem_hyperrect_iff.mp hx m).1,
     (mem_hyperrect_iff.mp hx m).2.trans ((P m).upper_mem_Icc (c m)).2⟩

/-- Mesh (norm) `‖P‖ = max_{1 ≤ m ≤ N} ‖P_m‖` (`0` when `N = 0`). -/
noncomputable def mesh (P : GridPartition s t) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.sup' h fun m ↦ (P m).mesh
  else 0

theorem mesh_nonneg (P : GridPartition s t) : 0 ≤ P.mesh := by
  rw [mesh]; split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact (P m).mesh_nonneg.trans (Finset.le_sup' (fun j ↦ (P j).mesh) hm)
  · exact le_rfl

theorem coord_mesh_le (P : GridPartition s t) (m : Fin N) : (P m).mesh ≤ P.mesh := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨m, Finset.mem_univ m⟩
  simp only [mesh, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ (P j).mesh) (Finset.mem_univ m)

theorem abs_cellUpper_sub_cellLower_le_mesh (P : GridPartition s t) (c : P.Idx) (m : Fin N) :
    |P.cellUpper c m - P.cellLower c m| ≤ P.mesh :=
  ((P m).abs_sub_le_mesh (c m)).trans (P.coord_mesh_le m)

theorem dist_le_mesh_of_mem_cellBox (P : GridPartition s t) {c : P.Idx} {x y : Fin N → ℝ}
    (hx : x ∈ P.cellBox c) (hy : y ∈ P.cellBox c) : dist x y ≤ P.mesh := by
  rw [dist_pi_le_iff P.mesh_nonneg]; intro m
  rw [cellBox, mem_hyperrect_iff] at hx hy; dsimp only [cellLower, cellUpper] at hx hy
  have hlen : (P m).upper (c m) - (P m).lower (c m) ≤ P.mesh :=
    ((le_abs_self _).trans ((P m).abs_sub_le_mesh (c m))).trans (P.coord_mesh_le m)
  exact (Real.dist_eq (x m) (y m)).le.trans <| (abs_le.mpr ⟨by linarith [(hx m).1, (hy m).2],
    by linarith [(hx m).2, (hy m).1]⟩).trans hlen

theorem mesh_le_iff (P : GridPartition s t) {B : ℝ} (hB : 0 ≤ B) :
    P.mesh ≤ B ↔ ∀ m : Fin N, (P m).mesh ≤ B := by
  refine ⟨fun h m ↦ (P.coord_mesh_le m).trans h, fun h ↦ ?_⟩
  rw [mesh]; split_ifs with hne
  · exact Finset.sup'_le hne _ fun m _ ↦ h m
  · exact hB

/-- Single-cell full grid partition for `s ≤ t`. -/
def single (hst : ∀ m, s m ≤ t m) : GridPartition s t := fun m ↦ Partition1D.single (hst m)
/-- Uniform `k`-cell full grid partition for `s ≤ t` and `0 < k`. -/
noncomputable def uniform (hst : ∀ m, s m ≤ t m) {k : ℕ} (hk : 0 < k) : GridPartition s t :=
  fun m ↦ Partition1D.uniform (hst m) hk

theorem exists_strict_mesh_lt (hst : ∀ m, s m ≤ t m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : GridPartition s t, IsStrictGridPartition P ∧ P.mesh < δ := by
  let L : ℝ := if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.sup' h fun m ↦ t m - s m else 0
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (L / δ)
  have hk'_pos : 0 < k + 1 := Nat.succ_pos k
  let Q := uniform hst hk'_pos
  refine ⟨fun m ↦ (Q m).refine (Q m), fun m ↦ Partition1D.isStrictPartition1D_refine (Q m) (Q m),
    ?_⟩
  have hP_le : (GridPartition.mesh fun m ↦ (Q m).refine (Q m)) ≤ Q.mesh :=
    (GridPartition.mesh_le_iff _ Q.mesh_nonneg).mpr fun m ↦
      (Partition1D.mesh_refine_le_left (Q m) (Q m)).trans (Q.coord_mesh_le m)
  refine hP_le.trans_lt ?_; rw [mesh]; split_ifs with hne
  · obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup' hne fun j ↦ (Q j).mesh
    have hQm : (Q m).mesh = (t m - s m) / ((k + 1 : ℕ) : ℝ) :=
      Partition1D.mesh_uniform (hst m) hk'_pos
    rw [hm_eq, hQm]
    have hts : t m - s m ≤ L := by
      simp only [L, hne, ↓reduceDIte]
      exact Finset.le_sup' (fun j ↦ t j - s j) (Finset.mem_univ m)
    have hk1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
    have hL_lt : L < ((k + 1 : ℕ) : ℝ) * δ := (div_lt_iff₀ hδ).mp (hk_gt.trans hk1)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hk'_pos)).mpr (hts.trans_lt (mul_comm _ δ ▸ hL_lt))
  · exact hδ

/-- Common strict refinement of two rectangular grid partitions `P` and `Q`. -/
noncomputable def refine (P Q : GridPartition s t) : GridPartition s t :=
  fun m ↦ (P m).refine (Q m)

theorem isStrictGridPartition_refine (P Q : GridPartition s t) :
    IsStrictGridPartition (P.refine Q) := by
  exact fun m ↦ Partition1D.isStrictPartition1D_refine (P m) (Q m)
theorem pointSet_subset_refine_left (P Q : GridPartition s t) (m : Fin N) :
    (P m).pointSet ⊆ ((P.refine Q) m).pointSet :=
  Partition1D.pointSet_subset_refine_left (P m) (Q m)
theorem pointSet_subset_refine_right (P Q : GridPartition s t) (m : Fin N) :
    (Q m).pointSet ⊆ ((P.refine Q) m).pointSet :=
  Partition1D.pointSet_subset_refine_right (P m) (Q m)
theorem mesh_refine_le_left (P Q : GridPartition s t) : (P.refine Q).mesh ≤ P.mesh :=
  ((P.refine Q).mesh_le_iff P.mesh_nonneg).mpr fun m ↦
    (Partition1D.mesh_refine_le_left (P m) (Q m)).trans (P.coord_mesh_le m)
theorem mesh_refine_le_right (P Q : GridPartition s t) : (P.refine Q).mesh ≤ Q.mesh :=
  ((P.refine Q).mesh_le_iff Q.mesh_nonneg).mpr fun m ↦
    (Partition1D.mesh_refine_le_right (P m) (Q m)).trans (Q.coord_mesh_le m)
theorem mesh_refine_le_min (P Q : GridPartition s t) :
    (P.refine Q).mesh ≤ min P.mesh Q.mesh :=
  le_min (mesh_refine_le_left P Q) (mesh_refine_le_right P Q)

/-- Parent cell map on `GridPartition s t` from any strict refinement `R` of `P`. -/
noncomputable def parentCell (P R : GridPartition s t)
    (hPR : ∀ m, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictGridPartition R)
    (d : R.Idx) : P.Idx :=
  fun m ↦ Partition1D.parentIdx (P m) (R m) (hPR m) (hR m) (d m)

theorem cellBox_subset_parentCell (P R : GridPartition s t)
    (hPR : ∀ m, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictGridPartition R) (d : R.Idx) :
    R.cellBox d ⊆ P.cellBox (parentCell P R hPR hR d) := by
  intro _ hx; refine mem_hyperrect_iff.mpr fun m ↦
    ⟨(Partition1D.parentIdx_spec (P m) (R m) (hPR m) (hR m) (d m)).1.trans
      (mem_hyperrect_iff.mp hx m).1,
     (mem_hyperrect_iff.mp hx m).2.trans
      (Partition1D.parentIdx_spec (P m) (R m) (hPR m) (hR m) (d m)).2⟩

private def idxEquivRestrictUniv (P : GridPartition s t) : P.Idx ≃ (P.restrict Finset.univ).Idx :=
  ⟨fun c m ↦ c m.1, fun c' m ↦ c' ⟨m, Finset.mem_univ m⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] private theorem restrictUniv_cellLower (P : GridPartition s t) (c : P.Idx) (z : Fin N → ℝ) :
    (P.restrict Finset.univ).cellLower (idxEquivRestrictUniv P c) z = P.cellLower c := by
  ext m; rw [SubGridPartition.cellLower_of_mem _ _ z (Finset.mem_univ m)]; rfl
@[simp] private theorem restrictUniv_cellUpper (P : GridPartition s t) (c : P.Idx) (z : Fin N → ℝ) :
    (P.restrict Finset.univ).cellUpper (idxEquivRestrictUniv P c) z = P.cellUpper c := by
  ext m; rw [SubGridPartition.cellUpper_of_mem _ _ z (Finset.mem_univ m)]; rfl

/-- Exact telescoping of `rectIncrement f` across all cells of any `GridPartition s t`. -/
theorem sum_rectIncrement_cells (f : (Fin N → ℝ) → ℝ) (P : GridPartition s t) :
    (∑ c : P.Idx, rectIncrement f (P.cellLower c) (P.cellUpper c)) = rectIncrement f s t := by
  rw [← subRectIncrement_univ f s t t,
    ← (P.restrict Finset.univ).sum_subRectIncrement_cells Finset.univ f t,
    ← Equiv.sum_comp (idxEquivRestrictUniv P)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Exact telescoping of `subRectIncrement v f` over `(P.restrict v).Idx`. -/
theorem sum_subRectIncrement_cells (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (P : GridPartition s t) (z : Fin N → ℝ) :
    (∑ c : (P.restrict v).Idx,
        subRectIncrement v f ((P.restrict v).cellLower c z) ((P.restrict v).cellUpper c z) z) =
      subRectIncrement v f s t z := by
  exact (P.restrict v).sum_subRectIncrement_cells v f z

/-- Exact telescoping of `rectIncrement f` over refinement subcells inside parent cell `c`. -/
theorem sum_rectIncrement_subcells (f : (Fin N → ℝ) → ℝ) (P R : GridPartition s t)
    (hPR : ∀ m, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictGridPartition R) (c : P.Idx) :
    (∑ d ∈ Finset.univ.filter (fun d : R.Idx ↦ parentCell P R hPR hR d = c),
        rectIncrement f (R.cellLower d) (R.cellUpper d)) =
      rectIncrement f (P.cellLower c) (P.cellUpper c) := by
  let PU := P.restrict Finset.univ; let RU := R.restrict Finset.univ
  have hsub := SubGridPartition.sum_subRectIncrement_subcells f PU RU
    (fun m ↦ hPR m.1) (fun m ↦ hR m.1) (idxEquivRestrictUniv P c) t
  simp only [PU, restrictUniv_cellLower, restrictUniv_cellUpper, subRectIncrement_univ] at hsub
  rw [← hsub]
  refine Finset.sum_bij (fun d _ ↦ idxEquivRestrictUniv R d) ?_ ?_ ?_ ?_
  · intro d hd; rw [Finset.mem_filter] at hd ⊢
    exact ⟨Finset.mem_univ _, funext fun m ↦ congrFun hd.2 m.1⟩
  · intro _ _ _ _ hEq; exact (idxEquivRestrictUniv R).injective hEq
  · intro d' hd'
    refine ⟨(idxEquivRestrictUniv R).symm d', ?_, (idxEquivRestrictUniv R).apply_symm_apply d'⟩
    rw [Finset.mem_filter] at hd' ⊢
    exact ⟨Finset.mem_univ _, funext fun m ↦ congrFun hd'.2 ⟨m, Finset.mem_univ m⟩⟩
  · intro _ _; simp [RU]

/-- Weighted sum identity over refinement subcells. -/
theorem sum_mul_rectIncrement_parentCell (f : (Fin N → ℝ) → ℝ) (P R : GridPartition s t)
    (hPR : ∀ m, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictGridPartition R) (w : P.Idx → ℝ) :
    (∑ d : R.Idx, w (parentCell P R hPR hR d) * rectIncrement f (R.cellLower d) (R.cellUpper d)) =
      ∑ c : P.Idx, w c * rectIncrement f (P.cellLower c) (P.cellUpper c) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := parentCell P R hPR hR) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]), ← Finset.mul_sum,
    sum_rectIncrement_subcells f P R hPR hR c]

end GridPartition

end Partitions

end Papers.arxiv_2511_11110

end
