module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Le, "Minkowski-Weyl theorem and
   Gordan's lemma up to symmetry", arXiv:2505.11786 (v1),
   https://arxiv.org/abs/2505.11786v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11786.ChainDefs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import PaperLib.Algebra.AffineMonoid.Gordan
public import PaperLib.Optimization.IntegerProgramming.IntegerHull.ConeDuality
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.Geometry.Convex.Cone.FiniteDuality
public import TauCeti.Geometry.Convex.Cone.LatticePoints
public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
public import TauCeti.LinearAlgebra.Matrix.Dual

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Geometry.Convex.Cone.DualFinite
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Ordered Cones, Coordinate Splicing, and Classical Polyhedral/Gordan Bridges

This module defines the ordered cones, step-vector sets, coordinate splicing maps, deletion and
zero-insertion maps, and classical Minkowski–Weyl / Gordan bridges used in
`Papers/arxiv-2505.11786`.

## Main declarations

- `orderedSet`, `nonIncreasingSet`, `orderedCone`, `orderedBox`, `binaryOrderedSet`, `stepVec`:
  ordered cones, boxes, and binary step vectors.
- `spliceLinear`, `spliceVec`, `orderedInsertSet`, `F_insertSet`, `dropCoord`, `insertZeroCoord`:
  coordinate splicing, deletion, and zero-insertion operators.
- `localDualCone_fg`, `localDualCone_dual`, `inter_orderedCone_fg`, `mem_hull_intCast_iff_rat`,
  `local_fg_latticePoints_of_finset_int`, `nsmulSaturation_eq_latticePoints_local`,
  `nsmulSaturation_eq_latticePoints_global`: classical polyhedral duality and Gordan bridges.

## Source correspondence

Corresponds to Sections 2.2–2.3 and Sections 3.1–3.2 of
`Minkowski-Weyl-and-Gordan_arXiv.tex` (`arXiv:2505.11786v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_11786

open scoped BigOperators Matrix Pointwise

/-! ### Ordered sets, cones, boxes, splicing, and coordinate deletion/insertion -/

section OrderedSplicing

/-- Non-decreasing vectors `OO(ℝ^n)` in `Fin n → ℝ`. -/
def orderedSet (n : ℕ) : Set (Fin n → ℝ) :=
  {u | Monotone u}

@[simp]
lemma mem_orderedSet_iff {n : ℕ} {u : Fin n → ℝ} : u ∈ orderedSet n ↔ Monotone u := by
  rfl

/-- Non-increasing vectors `OO^-(ℝ^n)` in `Fin n → ℝ`. -/
def nonIncreasingSet (n : ℕ) : Set (Fin n → ℝ) :=
  {u | Antitone u}

@[simp]
lemma mem_nonIncreasingSet_iff {n : ℕ} {u : Fin n → ℝ} : u ∈ nonIncreasingSet n ↔ Antitone u := by
  rfl

/-- The ordered cone `OO(ℝ^n)` in `Fin n → ℝ`. -/
def orderedCone (n : ℕ) : PointedCone ℝ (Fin n → ℝ) where
  carrier := orderedSet n
  zero_mem' _ _ _ := le_rfl
  add_mem' hx hy _ _ hij := add_le_add (hx hij) (hy hij)
  smul_mem' c _ hx _ _ hij := mul_le_mul_of_nonneg_left (hx hij) c.2

@[simp]
lemma mem_orderedCone_iff {n : ℕ} {u : Fin n → ℝ} : u ∈ orderedCone n ↔ Monotone u := by
  rfl

lemma exists_localSymAct_mem_orderedSet {n : ℕ} (x : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), localSymAct n σ x ∈ orderedSet n := by
  refine ⟨(Tuple.sort x)⁻¹, fun i j hij ↦ ?_⟩
  simp only [localSymAct_apply]
  exact Tuple.monotone_sort x hij

lemma exists_localSymAct_mem_nonIncreasingSet {n : ℕ} (x : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), localSymAct n σ x ∈ nonIncreasingSet n := by
  refine ⟨(Tuple.sortDesc x)⁻¹, fun i j hij ↦ ?_⟩
  simp only [localSymAct_apply]
  exact Tuple.antitone_sortDesc x hij

/-- The ordered box `OO([a, b]^n)`. -/
def orderedBox (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ ∀ i : Fin n, a ≤ x i ∧ x i ≤ b}

lemma mem_orderedBox_iff {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} :
    x ∈ orderedBox n a b ↔ Monotone x ∧ ∀ i : Fin n, a ≤ x i ∧ x i ≤ b := by
  rfl

/-- The binary step-vector set `I_n(a, b) = {x ∈ OO([a, b]^n) | ∀ i, x i = a ∨ x i = b}`. -/
def binaryOrderedSet (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ orderedBox n a b ∧ ∀ i : Fin n, x i = a ∨ x i = b}

lemma mem_binaryOrderedSet_iff {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} :
    x ∈ binaryOrderedSet n a b ↔ x ∈ orderedBox n a b ∧ ∀ i : Fin n, x i = a ∨ x i = b := by
  rfl

lemma mem_binaryOrderedSet_iff_of_le {n : ℕ} {a b : ℝ} (hab : a ≤ b) {x : Fin n → ℝ} :
    x ∈ binaryOrderedSet n a b ↔ Monotone x ∧ ∀ i : Fin n, x i = a ∨ x i = b := by
  rw [mem_binaryOrderedSet_iff, mem_orderedBox_iff]
  constructor
  · exact fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩
  · refine fun ⟨h1, h3⟩ ↦ ⟨⟨h1, fun i ↦ ?_⟩, h3⟩
    rcases h3 i with h | h <;> rw [h]
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩

/-- Explicit step vector `(a, ..., a, b, ..., b)` with `t` initial `a`'s. -/
def stepVec (n t : ℕ) (a b : ℝ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) < t then a else b

@[simp]
lemma stepVec_apply {n t : ℕ} (a b : ℝ) (i : Fin n) :
    stepVec n t a b i = if (i : ℕ) < t then a else b := by
  rfl

lemma stepVec_mem_binaryOrderedSet {n t : ℕ} {a b : ℝ} (hab : a ≤ b) :
    stepVec n t a b ∈ binaryOrderedSet n a b := by
  rw [mem_binaryOrderedSet_iff_of_le hab]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [stepVec]
    split_ifs with hi hj hj2
    · exact le_rfl
    · exact hab
    · exact False.elim (hi (lt_of_le_of_lt hij hj2))
    · exact le_rfl
  · dsimp only [stepVec]
    split_ifs <;> simp

/-- Linear splicing map inserting `w : Fin (m - n) → ℝ` after `k` coordinates of
`u : Fin n → ℝ`, for `k ≤ n` and `n ≤ m`. -/
def spliceLinear (k n m : ℕ) (hk : k ≤ n) (hm : n ≤ m) :
    (Fin n → ℝ) × (Fin (m - n) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun p j :=
    if hj1 : (j : ℕ) < k then
      p.1 ⟨j, lt_of_lt_of_le hj1 hk⟩
    else if hj2 : (j : ℕ) < k + (m - n) then
      p.2 ⟨(j : ℕ) - k, by omega⟩
    else
      p.1 ⟨(j : ℕ) - (m - n), by have := j.isLt; omega⟩
  map_add' p q := by
    ext j
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> rfl
  map_smul' c p := by
    ext j
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl

/-- Splicing `w : Fin (m - n) → ℝ` after `k` coordinates of `u : Fin n → ℝ`. -/
def spliceVec {k n m : ℕ} (hk : k ≤ n) (hm : n ≤ m) (u : Fin n → ℝ)
    (w : Fin (m - n) → ℝ) : Fin m → ℝ :=
  spliceLinear k n m hk hm (u, w)

lemma spliceVec_apply_lt {k n m : ℕ} (hk : k ≤ n) (hm : n ≤ m) (u : Fin n → ℝ)
    (w : Fin (m - n) → ℝ) {j : Fin m} (hj : (j : ℕ) < k) :
    spliceVec hk hm u w j = u ⟨j, lt_of_lt_of_le hj hk⟩ := by
  simp [spliceVec, spliceLinear, hj]

lemma spliceVec_apply_mid {k n m : ℕ} (hk : k ≤ n) (hm : n ≤ m) (u : Fin n → ℝ)
    (w : Fin (m - n) → ℝ) {j : Fin m} (hj1 : k ≤ (j : ℕ)) (hj2 : (j : ℕ) < k + (m - n)) :
    spliceVec hk hm u w j = w ⟨(j : ℕ) - k, by omega⟩ := by
  simp [spliceVec, spliceLinear, not_lt_of_ge hj1, hj2]

lemma spliceVec_apply_gt {k n m : ℕ} (hk : k ≤ n) (hm : n ≤ m) (u : Fin n → ℝ)
    (w : Fin (m - n) → ℝ) {j : Fin m} (hj : k + (m - n) ≤ (j : ℕ)) :
    spliceVec hk hm u w j = u ⟨(j : ℕ) - (m - n), by have := j.isLt; omega⟩ := by
  have h1 : ¬ (j : ℕ) < k := by omega
  have h2 : ¬ (j : ℕ) < k + (m - n) := not_lt_of_ge hj
  simp [spliceVec, spliceLinear, h1, h2]

lemma spliceVec_dotProduct {k n m : ℕ} (hk : k ≤ n) (hm : n ≤ m)
    (a b : Fin n → ℝ) (z w : Fin (m - n) → ℝ) :
    spliceVec hk hm a z ⬝ᵥ spliceVec hk hm b w = a ⬝ᵥ b + z ⬝ᵥ w := by
  let f : Fin n ⊕ Fin (m - n) → Fin m := fun s ↦ match s with
    | Sum.inl i =>
      if hi : (i : ℕ) < k then ⟨i, by omega⟩ else ⟨i + (m - n), by have := i.isLt; omega⟩
    | Sum.inr j => ⟨k + j, by have := j.isLt; omega⟩
  have hf_inj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · dsimp [f] at h
      split_ifs at h <;> simp only [Fin.ext_iff] at h
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · exact congrArg Sum.inl (Fin.ext (by omega))
    · dsimp [f] at h
      split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
    · dsimp [f] at h
      split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
    · dsimp [f] at h
      simp only [Fin.ext_iff] at h
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hf_surj : Function.Surjective f := by
    intro y
    by_cases hy1 : (y : ℕ) < k
    · refine ⟨Sum.inl ⟨y, lt_of_lt_of_le hy1 hk⟩, ?_⟩
      simp [f, hy1]
    · by_cases hy2 : (y : ℕ) < k + (m - n)
      · refine ⟨Sum.inr ⟨(y : ℕ) - k, by omega⟩, ?_⟩
        simp [f, Fin.ext_iff]
        omega
      · refine ⟨Sum.inl ⟨(y : ℕ) - (m - n), by have := y.isLt; omega⟩, ?_⟩
        have hnot : ¬ (y : ℕ) - (m - n) < k := by omega
        simp [f, hnot, Fin.ext_iff]
        omega
  let e : Fin n ⊕ Fin (m - n) ≃ Fin m := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hsum : (∑ y : Fin m, spliceVec hk hm a z y * spliceVec hk hm b w y) =
      ∑ s : Fin n ⊕ Fin (m - n), spliceVec hk hm a z (e s) * spliceVec hk hm b w (e s) :=
    (Equiv.sum_comp e fun y ↦ spliceVec hk hm a z y * spliceVec hk hm b w y).symm
  rw [dotProduct, hsum, Fintype.sum_sum_type, dotProduct, dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change spliceVec hk hm a z (f (Sum.inl i)) * spliceVec hk hm b w (f (Sum.inl i)) = a i * b i
    by_cases hi : (i : ℕ) < k
    · simp [f, hi, spliceVec_apply_lt hk hm]
    · have hj : k + (m - n) ≤ ((⟨(i : ℕ) + (m - n), by have := i.isLt; omega⟩ : Fin m) : ℕ) := by
        change k + (m - n) ≤ (i : ℕ) + (m - n)
        have := not_lt.mp hi
        omega
      have hsub : (⟨(i : ℕ) + (m - n) - (m - n), by have := i.isLt; omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_cancel _ _)
      simp only [f, hi, ↓reduceDIte]
      rw [spliceVec_apply_gt hk hm a z hj, spliceVec_apply_gt hk hm b w hj, hsub]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change spliceVec hk hm a z (f (Sum.inr j)) * spliceVec hk hm b w (f (Sum.inr j)) = z j * w j
    have hj1 : k ≤ ((f (Sum.inr j) : Fin m) : ℕ) := by simp [f]
    have hj2 : ((f (Sum.inr j) : Fin m) : ℕ) < k + (m - n) := by simp [f, j.isLt]
    simp [f, spliceVec_apply_mid hk hm _ _ hj1 hj2]

lemma spliceVec_monotone {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    {u : Fin n → ℝ} (hu : u ∈ orderedSet n)
    {w : Fin (m - n) → ℝ}
    (hw : w ∈ orderedBox (m - n) (u ⟨k - 1, by omega⟩) (u ⟨k, hkn⟩)) :
    spliceVec hkn.le hnm u w ∈ orderedSet m := by
  intro j₁ j₂ hj
  have hjle : (j₁ : ℕ) ≤ j₂ := hj
  by_cases h1a : (j₁ : ℕ) < k <;> by_cases h2a : (j₂ : ℕ) < k
  · rw [spliceVec_apply_lt hkn.le hnm u w h1a, spliceVec_apply_lt hkn.le hnm u w h2a]
    exact hu hjle
  · by_cases h2b : (j₂ : ℕ) < k + (m - n)
    · rw [spliceVec_apply_lt hkn.le hnm u w h1a,
        spliceVec_apply_mid hkn.le hnm u w (not_lt.mp h2a) h2b]
      have hu1 : u ⟨j₁, lt_of_lt_of_le h1a hkn.le⟩ ≤ u ⟨k - 1, by omega⟩ :=
        hu (show (j₁ : ℕ) ≤ k - 1 by omega)
      exact hu1.trans (hw.2 _).1
    · rw [spliceVec_apply_lt hkn.le hnm u w h1a,
        spliceVec_apply_gt hkn.le hnm u w (not_lt.mp h2b)]
      exact hu (show (j₁ : ℕ) ≤ (j₂ : ℕ) - (m - n) by omega)
  · exfalso; omega
  · by_cases h1b : (j₁ : ℕ) < k + (m - n) <;> by_cases h2b : (j₂ : ℕ) < k + (m - n)
    · rw [spliceVec_apply_mid hkn.le hnm u w (not_lt.mp h1a) h1b,
        spliceVec_apply_mid hkn.le hnm u w (not_lt.mp h2a) h2b]
      exact hw.1 (show (j₁ : ℕ) - k ≤ (j₂ : ℕ) - k by omega)
    · rw [spliceVec_apply_mid hkn.le hnm u w (not_lt.mp h1a) h1b,
        spliceVec_apply_gt hkn.le hnm u w (not_lt.mp h2b)]
      have hw1 : w ⟨(j₁ : ℕ) - k, by omega⟩ ≤ u ⟨k, hkn⟩ := (hw.2 _).2
      have hu2 : u ⟨k, hkn⟩ ≤ u ⟨(j₂ : ℕ) - (m - n), by have := j₂.isLt; omega⟩ :=
        hu (show k ≤ (j₂ : ℕ) - (m - n) by omega)
      exact hw1.trans hu2
    · exfalso; omega
    · rw [spliceVec_apply_gt hkn.le hnm u w (not_lt.mp h1b),
        spliceVec_apply_gt hkn.le hnm u w (not_lt.mp h2b)]
      exact hu (show (j₁ : ℕ) - (m - n) ≤ (j₂ : ℕ) - (m - n) by omega)

/-- The set `OO_{k, m}(u)` obtained by inserting `OO([u_{k-1}, u_k]^{m-n})` into `u`. -/
def orderedInsertSet {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    (u : Fin n → ℝ) : Set (Fin m → ℝ) :=
  spliceVec hkn.le hnm u '' orderedBox (m - n) (u ⟨k - 1, by omega⟩) (u ⟨k, hkn⟩)

lemma mem_orderedInsertSet_iff {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    {u : Fin n → ℝ} {d : Fin m → ℝ} :
    d ∈ orderedInsertSet hk1 hkn hnm u ↔
      ∃ w ∈ orderedBox (m - n) (u ⟨k - 1, by omega⟩) (u ⟨k, hkn⟩),
        spliceVec hkn.le hnm u w = d := by
  rfl

/-- The set `F_{k, m}(u)` obtained by inserting `I_{m-n}(u_{k-1}, u_k)` into `u`. -/
def F_insertSet {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    (u : Fin n → ℝ) : Set (Fin m → ℝ) :=
  spliceVec hkn.le hnm u '' binaryOrderedSet (m - n) (u ⟨k - 1, by omega⟩) (u ⟨k, hkn⟩)

lemma mem_F_insertSet_iff {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    {u : Fin n → ℝ} {d : Fin m → ℝ} :
    d ∈ F_insertSet hk1 hkn hnm u ↔
      ∃ w ∈ binaryOrderedSet (m - n) (u ⟨k - 1, by omega⟩) (u ⟨k, hkn⟩),
        spliceVec hkn.le hnm u w = d := by
  rfl

lemma F_insertSet_subset_orderedInsertSet {k n m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hnm : n ≤ m)
    {u : Fin n → ℝ} :
    F_insertSet hk1 hkn hnm u ⊆ orderedInsertSet hk1 hkn hnm u := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.1, rfl⟩

/-- Coordinate deletion map `(Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ)` dropping coordinate `i`. -/
def dropCoord {n : ℕ} (i : Fin (n + 1)) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v j := v (i.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma dropCoord_apply {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → ℝ) (j : Fin n) :
    dropCoord i v j = v (i.succAbove j) := by
  rfl

/-- Zero insertion map `(Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)` inserting `0` at coordinate `i`. -/
def insertZeroCoord {n : ℕ} (i : Fin (n + 1)) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun u := i.insertNth (0 : ℝ) u
  map_add' u v := by
    ext k
    by_cases hk : k = i
    · rw [hk]; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp
  map_smul' c u := by
    ext k
    by_cases hk : k = i
    · rw [hk]; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp

@[simp]
lemma insertZeroCoord_apply_same {n : ℕ} (i : Fin (n + 1)) (u : Fin n → ℝ) :
    insertZeroCoord i u i = 0 := by
  simp [insertZeroCoord]

@[simp]
lemma insertZeroCoord_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (u : Fin n → ℝ) (j : Fin n) :
    insertZeroCoord i u (i.succAbove j) = u j := by
  simp [insertZeroCoord]

lemma insertZeroCoord_dotProduct {n : ℕ} (i : Fin (n + 1)) (u : Fin n → ℝ)
    (v : Fin (n + 1) → ℝ) :
    insertZeroCoord i u ⬝ᵥ v = u ⬝ᵥ dropCoord i v := by
  simp only [dotProduct]
  rw [Fin.sum_univ_succAbove _ i, insertZeroCoord_apply_same, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [insertZeroCoord_apply_succAbove, dropCoord_apply]

lemma exists_localSymAct_padVecLinear_eq_insertZeroCoord {n : ℕ} (i : Fin (n + 1))
    (u : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      localSymAct (n + 1) σ (padVecLinear (Nat.le_succ n) u) = insertZeroCoord i u := by
  have hsucclast (j : Fin n) : (Fin.last n).succAbove j = j.castSucc := by
    have hj : j.castSucc < Fin.last n := j.isLt
    exact Fin.succAbove_of_castSucc_lt (Fin.last n) j hj
  let toF : Fin (n + 1) → Fin (n + 1) := i.insertNth (Fin.last n) Fin.castSucc
  let invF : Fin (n + 1) → Fin (n + 1) := (Fin.last n).insertNth i i.succAbove
  have hleft : ∀ k : Fin (n + 1), invF (toF k) = k := by
    intro k
    by_cases hk : k = i
    · rw [hk]; simp [toF, invF]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [toF, invF, Fin.insertNth_apply_succAbove]
      rw [← hsucclast j, Fin.insertNth_apply_succAbove]
  have hright : ∀ k : Fin (n + 1), toF (invF k) = k := by
    intro k
    by_cases hk : k = Fin.last n
    · rw [hk]; simp [toF, invF]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [toF, invF, Fin.insertNth_apply_succAbove]
      rw [hsucclast j]
  let π : Equiv.Perm (Fin (n + 1)) := ⟨toF, invF, hleft, hright⟩
  refine ⟨π.symm, ?_⟩
  ext k
  rw [localSymAct_apply, Equiv.symm_symm]
  by_cases hk : k = i
  · rw [hk]
    have hpi : π i = Fin.last n := by
      change toF i = Fin.last n
      exact Fin.insertNth_apply_same (α := fun _ ↦ Fin (n + 1)) i (Fin.last n) Fin.castSucc
    rw [hpi]
    simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    have hpi : π (i.succAbove j) = j.castSucc := by
      change toF (i.succAbove j) = j.castSucc
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (n + 1))
        i (Fin.last n) Fin.castSucc j
    rw [hpi]
    simp [j.isLt]

end OrderedSplicing

/-! ### Classical Minkowski–Weyl, ordered intersection, and Gordan bridges -/

section ClassicalBridges

/-- The dual cone of a finitely generated cone in `Fin n → ℝ` is finitely generated. -/
lemma localDualCone_fg {n : ℕ} {C_n : PointedCone ℝ (Fin n → ℝ)} (hC : C_n.FG) :
    (localDualCone n C_n).FG := by
  have heq : localDualCone n C_n =
      PointedCone.dual (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
        (C_n : Set (Fin n → ℝ)) := by
    ext v
    simp [mem_localDualCone_iff, PointedCone.mem_dual, dotProductBilin_apply_apply]
  rw [heq]
  exact (PointedCone.DualFG.dual_of_fg _ hC).fg

/-- Double dual of a finitely generated cone in `Fin n → ℝ` recovers the cone. -/
lemma localDualCone_dual {n : ℕ} {C_n : PointedCone ℝ (Fin n → ℝ)} (hC : C_n.FG) :
    localDualCone n (localDualCone n C_n) = C_n := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin n → ℝ) := dotProductEquiv ℝ (Fin n)
  let p := (LinearMap.id : Module.Dual ℝ (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin n → ℝ))
  have he : ∀ (w u : Fin n → ℝ), e w u = u ⬝ᵥ w := fun w u ↦ by
    simp [e, dotProduct_comm]
  have hdual : ∀ w : Fin n → ℝ, w ∈ localDualCone n C_n ↔ e w ∈ PointedCone.dual p.flip C_n := by
    intro w
    simp [mem_localDualCone_iff, PointedCone.mem_dual, he, p]
  have hbipolar := hC.cone_dual_dual_flip_id
  ext v
  have hv_mem : v ∈ PointedCone.dual p (PointedCone.dual p.flip C_n) ↔ v ∈ C_n := by
    rw [hbipolar]
  rw [mem_localDualCone_iff, ← hv_mem, PointedCone.mem_dual]
  constructor
  · intro hv φ hφ
    have h1 : 0 ≤ (e.symm φ) ⬝ᵥ v := hv (e.symm φ) ((hdual (e.symm φ)).mpr (by simpa using hφ))
    have h2 : p φ v = (e.symm φ) ⬝ᵥ v := by
      calc p φ v = φ v := rfl
        _ = (e (e.symm φ)) v := by simp
        _ = v ⬝ᵥ (e.symm φ) := he _ _
        _ = (e.symm φ) ⬝ᵥ v := dotProduct_comm _ _
    exact h2 ▸ h1
  · intro hv w hw
    have h1 : 0 ≤ p (e w) v := hv ((hdual w).mp hw)
    simpa [p, he, dotProduct_comm] using h1

private lemma fg_inf_iInf_dual_singleton {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : PointedCone ℝ V} (hD : D.FG) :
    ∀ (m : ℕ) (f : Fin m → (V →ₗ[ℝ] ℝ)),
      (D ⊓ ⨅ k : Fin m, PointedCone.dual LinearMap.id ({f k} : Set (V →ₗ[ℝ] ℝ))).FG := by
  intro m
  induction m with
  | zero =>
    intro f
    simpa using hD
  | succ m ih =>
    intro f
    let D' := D ⊓ ⨅ k : Fin m, PointedCone.dual LinearMap.id ({f k.castSucc} : Set (V →ₗ[ℝ] ℝ))
    have hD' : D'.FG := ih (fun k ↦ f k.castSucc)
    have heq : D ⊓ ⨅ k : Fin (m + 1), PointedCone.dual LinearMap.id ({f k} : Set (V →ₗ[ℝ] ℝ)) =
        D' ⊓ PointedCone.dual LinearMap.id ({f (Fin.last m)} : Set (V →ₗ[ℝ] ℝ)) := by
      ext x
      simp only [D', Submodule.mem_inf, Submodule.mem_iInf, Fin.forall_fin_succ']
      tauto
    rw [heq]
    exact hD'.inf_cone_dual_singleton (f (Fin.last m))

/-- Intersecting a finitely generated cone in `Fin n → ℝ` with `orderedCone n` preserves finite
generation. -/
lemma inter_orderedCone_fg {n : ℕ} {D : PointedCone ℝ (Fin n → ℝ)} (hD : D.FG) :
    (D ⊓ orderedCone n).FG := by
  let f : Fin (n - 1) → ((Fin n → ℝ) →ₗ[ℝ] ℝ) := fun k ↦
    { toFun := fun x ↦ x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun c x ↦ by simp; ring }
  have hord : orderedCone n = ⨅ k : Fin (n - 1), PointedCone.dual LinearMap.id ({f k} : Set _) := by
    ext x
    simp only [mem_orderedCone_iff, Submodule.mem_iInf, PointedCone.mem_dual,
      Set.mem_singleton_iff, forall_eq, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, f,
      sub_nonneg]
    constructor
    · intro hx k
      exact hx (Nat.le_succ k.1)
    · intro hx a b hab
      have hsteps : ∀ d : ℕ, ∀ i : Fin n, (hi : i.1 + d < n) →
          x i ≤ x ⟨i.1 + d, hi⟩ := by
        intro d
        induction d with
        | zero => intro i _; exact le_rfl
        | succ d ihd =>
          intro i hi
          have hid : i.1 + d < n := by omega
          have hstep := hx ⟨i.1 + d, by omega⟩
          exact (ihd i hid).trans hstep
      have hfin : (a : ℕ) ≤ b := hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hfin
      have hb : b = ⟨a.1 + d, by omega⟩ := Fin.ext hd
      rw [hb]
      exact hsteps d a (by omega)
  rw [hord]
  exact fg_inf_iInf_dual_singleton hD (n - 1) f

/-- Rational/real conic hull equivalence for finite integer vector sets via `ConeDuality`. -/
lemma mem_hull_intCast_iff_rat {n : ℕ} (G : Finset (Fin n → ℤ)) (u : Fin n → ℤ) :
    Pi.intCastAddMonoidHom (Fin n) u ∈
        PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (G : Set (Fin n → ℤ))) ↔
      (fun j : Fin n ↦ (u j : ℚ)) ∈
        PointedCone.hull ℚ ((fun g : Fin n → ℤ ↦ fun j ↦ (g j : ℚ)) '' (G : Set (Fin n → ℤ))) := by
  classical
  let castQ : (Fin n → ℤ) → (Fin n → ℚ) := fun g j ↦ (g j : ℚ)
  let G_Q : Finset (Fin n → ℚ) := G.image castQ
  obtain ⟨k, H, hH_rat, hH_real⟩ := exists_rat_matrix_pointedCone_hull_eq G_Q
  have himg_Q : (G_Q : Set (Fin n → ℚ)) = castQ '' (G : Set (Fin n → ℤ)) := Finset.coe_image
  have himg_R : (fun g : Fin n → ℚ ↦ fun j ↦ (g j : ℝ)) '' (G_Q : Set (Fin n → ℚ)) =
      Pi.intCastAddMonoidHom (Fin n) '' (G : Set (Fin n → ℤ)) := by
    ext x
    simp only [G_Q, Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, by ext j; simp [castQ]⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨castQ g, ⟨g, hg, rfl⟩, by ext j; simp [castQ]⟩
  have huR : Pi.intCastAddMonoidHom (Fin n) u ∈
      PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (G : Set (Fin n → ℤ))) ↔
      H.map (Rat.cast : ℚ → ℝ) *ᵥ (fun j ↦ (u j : ℝ)) ≤ 0 := by
    rw [← himg_R, ← SetLike.mem_coe, hH_real]
    rfl
  have huQ : castQ u ∈ PointedCone.hull ℚ (castQ '' (G : Set (Fin n → ℤ))) ↔ H *ᵥ castQ u ≤ 0 := by
    rw [← himg_Q, ← SetLike.mem_coe, hH_rat]
    rfl
  rw [huR, huQ]
  simp only [Pi.le_def, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine forall_congr' fun i ↦ ?_
  have hcast : (∑ j : Fin n, (H i j : ℝ) * (u j : ℝ)) =
      ((∑ j : Fin n, H i j * castQ u j : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, ← Rat.cast_zero (α := ℝ), Rat.cast_le]

/-- Classical Gordan's lemma: the integer lattice points of the conic hull of a finite set of
integer vectors in `Fin n → ℤ` form a finitely generated normal additive submonoid. -/
lemma local_fg_latticePoints_of_finset_int {n : ℕ} (G : Finset (Fin n → ℤ)) :
    let C_n := PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (G : Set (Fin n → ℤ)))
    (C_n.latticePoints (Pi.intCastAddMonoidHom (Fin n))).FG ∧
      (C_n.latticePoints (Pi.intCastAddMonoidHom (Fin n))).NSMulSaturated := by
  classical
  dsimp only
  let castQ : (Fin n → ℤ) →+ (Fin n → ℚ) := (Int.castAddHom ℚ).compLeft (Fin n)
  let G_Q : Finset (Fin n → ℚ) := G.image castQ
  let C_n := PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (G : Set (Fin n → ℤ)))
  let C_Q := PointedCone.hull ℚ (G_Q : Set (Fin n → ℚ))
  have hcast : ∀ x : Fin n → ℤ, castQ x = (fun j ↦ (x j : ℚ)) := fun _ ↦ rfl
  have heq : C_n.latticePoints (Pi.intCastAddMonoidHom (Fin n)) = C_Q.latticePoints castQ := by
    ext u
    rw [PointedCone.mem_latticePoints, PointedCone.mem_latticePoints]
    simpa [C_n, C_Q, G_Q, Finset.coe_image, hcast] using mem_hull_intCast_iff_rat G u
  refine ⟨?_, fun k u hku ↦ ?_⟩
  · rw [heq]
    exact PointedCone.fg_latticePoints_hull_finset G_Q castQ
  · by_cases hk : k = 0
    · exact Or.inl hk
    · exact Or.inr ((C_n.nsmul_mem_latticePoints_iff _ (Nat.pos_of_ne_zero hk) u).mp hku)

/-- The saturation of a local integer monoid equals the lattice points of its conic hull. -/
lemma nsmulSaturation_eq_latticePoints_local {n : ℕ} (M_n : AddSubmonoid (Fin n → ℤ)) :
    M_n.nsmulSaturation =
      (PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (M_n : Set (Fin n → ℤ)))).latticePoints
        (Pi.intCastAddMonoidHom (Fin n)) := by
  classical
  ext u
  rw [AddSubmonoid.mem_nsmulSaturation, PointedCone.mem_latticePoints]
  constructor
  · rintro ⟨k, hk, hku⟩
    have hmul : (k : ℝ) • Pi.intCastAddMonoidHom (Fin n) u ∈
        PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (M_n : Set (Fin n → ℤ))) := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
      exact PointedCone.subset_hull ⟨k • u, hku, rfl⟩
    exact (PointedCone.smul_mem_iff _ (Nat.cast_pos.mpr hk)).mp hmul
  · intro hu
    rw [PointedCone.mem_hull_set] at hu
    rcases hu with ⟨c, hc_supp, hc_nonneg, hc_sum⟩
    have hex : ∀ v ∈ c.support, ∃ g ∈ M_n, Pi.intCastAddMonoidHom (Fin n) g = v := by
      intro v hv
      exact hc_supp hv
    choose g hgM hgv using hex
    let G : Finset (Fin n → ℤ) := c.support.attach.image fun v ↦ g v.1 v.2
    have hG_sub : (G : Set (Fin n → ℤ)) ⊆ M_n := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      exact hgM v.1 v.2
    have huG : Pi.intCastAddMonoidHom (Fin n) u ∈
        PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (G : Set (Fin n → ℤ))) := by
      rw [← hc_sum, Finsupp.sum]
      refine Submodule.sum_mem _ fun v hv ↦ PointedCone.smul_mem _ (hc_nonneg v) ?_
      refine PointedCone.subset_hull ⟨g v hv, ?_, hgv v hv⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩)
    have huQ := (mem_hull_intCast_iff_rat G u).mp huG
    rw [PointedCone.mem_hull_set] at huQ
    rcases huQ with ⟨q, hq_supp, hq_nonneg, hq_sum⟩
    let D : ℕ := ∏ x ∈ q.support, (q x).den
    have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ (q x).den_pos
    have hexQ : ∀ x ∈ q.support, ∃ z ∈ G, ∃ k : ℕ,
        (fun j ↦ (z j : ℚ)) = x ∧ (D : ℚ) * q x = k := by
      intro x hx
      rcases hq_supp hx with ⟨z, hz, rfl⟩
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun y ↦ (q y).den) hx
      refine ⟨z, hz, (q (fun j ↦ (z j : ℚ))).num.toNat * m, rfl, ?_⟩
      have hnum : ((q (fun j ↦ (z j : ℚ))).num.toNat : ℚ) = (q (fun j ↦ (z j : ℚ))).num := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq_nonneg _))
      have hD_eq : (D : ℚ) = ((q (fun j ↦ (z j : ℚ))).den : ℚ) * m := by exact_mod_cast hm
      calc (D : ℚ) * q (fun j ↦ (z j : ℚ))
          = (((q (fun j ↦ (z j : ℚ))).den : ℚ) * m) * q (fun j ↦ (z j : ℚ)) := by rw [hD_eq]
        _ = (q (fun j ↦ (z j : ℚ)) * (q (fun j ↦ (z j : ℚ))).den) * m := by ring
        _ = (q (fun j ↦ (z j : ℚ))).num * m := by rw [Rat.mul_den_eq_num]
        _ = ((q (fun j ↦ (z j : ℚ))).num.toNat : ℚ) * m := by rw [hnum]
        _ = (((q (fun j ↦ (z j : ℚ))).num.toNat * m : ℕ) : ℚ) := by push_cast; rfl
    choose! z hzG k hzx hDk using hexQ
    let sSum : Fin n → ℤ := ∑ x ∈ q.support, k x • z x
    have hsSum : sSum ∈ M_n := M_n.sum_mem fun x hx ↦ M_n.nsmul_mem (hG_sub (hzG x hx)) (k x)
    have heq_u : D • u = sSum := by
      ext j
      have hq_j : (D : ℚ) * (u j : ℚ) = ((sSum j : ℤ) : ℚ) := by
        have hsum_q : (∑ x ∈ q.support, q x • x) j = (u j : ℚ) := by
          simpa [Finsupp.sum] using congr_fun hq_sum j
        rw [← hsum_q, Finset.sum_apply, Finset.mul_sum]
        dsimp only [sSum]
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hzx_j : (z x j : ℚ) = x j := congr_fun (hzx x hx) j
        rw [← hDk x hx, hzx_j]
        ring
      have hq_j' : ((D • u) j : ℚ) = ((sSum j : ℤ) : ℚ) := by
        simpa [Pi.smul_apply, nsmul_eq_mul] using hq_j
      exact Int.cast_injective hq_j'
    exact ⟨D, hD_pos, heq_u ▸ hsSum⟩

/-- Global version: the saturation of `M : AddSubmonoid (ℕ →₀ ℤ)` equals the lattice points of its
conic hull in `ℕ →₀ ℝ`. -/
lemma nsmulSaturation_eq_latticePoints_global (M : AddSubmonoid (ℕ →₀ ℤ)) :
    M.nsmulSaturation =
      (PointedCone.hull ℝ (intFinsuppHom '' (M : Set (ℕ →₀ ℤ)))).latticePoints intFinsuppHom := by
  classical
  ext u
  rw [AddSubmonoid.mem_nsmulSaturation, PointedCone.mem_latticePoints]
  constructor
  · rintro ⟨k, hk, hku⟩
    have hmul : (k : ℝ) • intFinsuppHom u ∈
        PointedCone.hull ℝ (intFinsuppHom '' (M : Set (ℕ →₀ ℤ))) := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
      exact PointedCone.subset_hull ⟨k • u, hku, rfl⟩
    exact (PointedCone.smul_mem_iff _ (Nat.cast_pos.mpr hk)).mp hmul
  · intro hu
    rw [PointedCone.mem_hull_set] at hu
    rcases hu with ⟨c, hc_supp, hc_nonneg, hc_sum⟩
    have hex : ∀ v ∈ c.support, ∃ g ∈ M, intFinsuppHom g = v := by
      intro v hv
      exact hc_supp hv
    choose g hgM hgv using hex
    let G_glob : Finset (ℕ →₀ ℤ) := c.support.attach.image fun v ↦ g v.1 v.2
    let N : ℕ :=
      max (u.support.sup Nat.succ) (G_glob.sup fun x ↦ x.support.sup Nat.succ)
    have huN : ∀ j, N ≤ j → u j = 0 := by
      intro j hj
      by_contra hnz
      have hmem : j ∈ u.support := Finsupp.mem_support_iff.mpr hnz
      have hlt : j + 1 ≤ N :=
        (Finset.le_sup (f := Nat.succ) hmem).trans (le_max_left _ _)
      omega
    have hGN : ∀ x ∈ G_glob, ∀ j, N ≤ j → x j = 0 := by
      intro x hx j hj
      by_contra hnz
      have hmem : j ∈ x.support := Finsupp.mem_support_iff.mpr hnz
      have hlt : j + 1 ≤ x.support.sup Nat.succ := Finset.le_sup hmem
      have hle : x.support.sup Nat.succ ≤ N :=
        (Finset.le_sup (f := fun y : ℕ →₀ ℤ ↦ y.support.sup Nat.succ) hx).trans
          (le_max_right _ _)
      omega
    let truncInt : (ℕ →₀ ℤ) →+ (Fin N → ℤ) :=
      { toFun := fun x i ↦ x i
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have htrunc_emb (x : ℕ →₀ ℤ) (hx : ∀ j, N ≤ j → x j = 0) :
        embedFinInt N (truncInt x) = x := by
      ext j
      by_cases hj : j < N
      · rw [embedFinInt_apply_lt _ hj]
        rfl
      · rw [embedFinInt_apply_ge _ (not_lt.mp hj), hx j (not_lt.mp hj)]
    let M_N : AddSubmonoid (Fin N → ℤ) := M.comap (embedFinInt N)
    let G_N : Finset (Fin N → ℤ) := G_glob.image truncInt
    have hhuG : Pi.intCastAddMonoidHom (Fin N) (truncInt u) ∈
        PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin N) '' (G_N : Set (Fin N → ℤ))) := by
      let π : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin N → ℝ) := truncFinsupp N
      have hπ_img : π (intFinsuppHom u) = Pi.intCastAddMonoidHom (Fin N) (truncInt u) := by
        ext j
        dsimp only [π]
        rw [truncFinsupp_apply, intFinsuppHom_apply, Pi.intCastAddMonoidHom_apply]
        rfl
      rw [← hπ_img, ← hc_sum, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun v hv ↦ ?_
      rw [map_smul]
      refine PointedCone.smul_mem _ (hc_nonneg v) ?_
      have hg_in : g v hv ∈ G_glob :=
        Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
      let g0 : ℕ →₀ ℤ := g v hv
      have hg0 : intFinsuppHom g0 = v := hgv v hv
      have hπv : π v = Pi.intCastAddMonoidHom (Fin N) (truncInt g0) := by
        ext j
        rw [← hg0]
        dsimp only [π]
        rw [truncFinsupp_apply, intFinsuppHom_apply, Pi.intCastAddMonoidHom_apply]
        rfl
      rw [hπv]
      exact PointedCone.subset_hull ⟨truncInt g0,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg_in), rfl⟩
    have hMN_sub : (G_N : Set (Fin N → ℤ)) ⊆ M_N := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_image.mp hx
      rcases hx' with ⟨v, _, rfl⟩
      change embedFinInt N (truncInt (g v.1 v.2)) ∈ M
      rw [htrunc_emb _ (hGN _ hx)]
      exact hgM v.1 v.2
    have hsat := nsmulSaturation_eq_latticePoints_local M_N
    have hu_sat : truncInt u ∈ M_N.nsmulSaturation := by
      rw [hsat, PointedCone.mem_latticePoints]
      exact (Submodule.span_mono (Set.image_mono hMN_sub)) hhuG
    obtain ⟨k, hk, hkuN⟩ := AddSubmonoid.mem_nsmulSaturation.mp hu_sat
    refine ⟨k, hk, ?_⟩
    have hku_emb : embedFinInt N (k • truncInt u) ∈ M := hkuN
    rw [map_nsmul, htrunc_emb u huN] at hku_emb
    exact hku_emb

end ClassicalBridges

end Papers.arxiv_2505_11786
