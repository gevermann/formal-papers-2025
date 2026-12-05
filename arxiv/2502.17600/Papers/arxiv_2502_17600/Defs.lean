module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Vertical Slab Closest Pair Queries (`arXiv:2502.17600`)

This module defines the geometric carriers, general-position assumptions, vertical slabs,
slab closest pairs `A(S, m)`, the extremal function `f_d(n, m)`, well-separated pair
decompositions (WSPD), and the box-packing sparsity lemma (Lemma `obs:constant-points`,
`main.tex:943-951`) from Biniaz et al., *Closest Pair Queries in Vertical Slabs and Tight
Bounds on the Number of Possible Answers* (`arXiv:2502.17600`).

## Main definitions

- `Point`: Euclidean space `ℝ^d` (`EuclideanSpace ℝ (Fin d)`).
- `firstCoord`, `verticalHyperplane`, `verticalSlab`, `verticalSlabOpen`, `slabPoints`:
  vertical hyperplanes `H_a` and slabs `⟦H_a, H_b⟧`.
- `DistinctFirstCoord`, `DistinctPairwiseDist`, `InGeneralPosition`: standing general-position
  assumptions on `S ⊆ ℝ^d` (`main.tex:210-212`).
- `IsClosestPair`, `IsUniqueClosestPair`, `closestPair?`, `slabClosestPair`: closest pair
  `CP(S, H_a, H_b)` (`none` representing `∞` when `|⟦H_a, H_b⟧ ∩ S| ≤ 1`).
- `IsSlabPartition`, `slabClosestPairs`, `maxClosestPairs`: balanced slab partitions
  `a_1 < ⋯ < a_{m+1}`, the answer set `A(S, m)`, and `f_d(n, m)`.
- `IsWellSeparated`, `WSPD`: well-separated pair decompositions (`main.tex:422-430`).

## Main results

- `slabClosestPairs_eq_with`: `A(S, m)` is independent of the choice of boundary coordinates
  realizing the balanced `m`-slab partition.
- `IsWellSeparated.dist_le_two_div`: Equation `(1)` (`eq:WSPD`, `main.tex:433-435`).
- `card_le_packing_box`: Lemma `obs:constant-points` (`main.tex:943-951`).
-/

public section

namespace Papers.arxiv_2502_17600

/-- Points in `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The first coordinate `x_1` of a point `p ∈ ℝ^d` (`d ≥ 1`). -/
@[expose] def firstCoord {d : ℕ} (hd : 0 < d) (p : Point d) : ℝ :=
  p ⟨0, hd⟩

theorem firstCoord_eq_coord {d : ℕ} (hd : 0 < d) (p : Point d) :
    firstCoord hd p = p ⟨0, hd⟩ := rfl

/-- The vertical hyperplane `H_a = { x ∈ ℝ^d : x_1 = a }`. -/
@[expose] def verticalHyperplane {d : ℕ} (hd : 0 < d) (a : ℝ) : Set (Point d) :=
  { p | firstCoord hd p = a }

/-- The closed vertical slab `⟦H_a, H_b⟧ = { x ∈ ℝ^d : a ≤ x_1 ≤ b }`. -/
@[expose] def verticalSlab {d : ℕ} (hd : 0 < d) (a b : ℝ) : Set (Point d) :=
  { p | a ≤ firstCoord hd p ∧ firstCoord hd p ≤ b }

theorem mem_verticalSlab_iff {d : ℕ} (hd : 0 < d) {a b : ℝ} {p : Point d} :
    p ∈ verticalSlab hd a b ↔ a ≤ firstCoord hd p ∧ firstCoord hd p ≤ b := Iff.rfl

/-- The open interior of the vertical slab `⟦H_a, H_b⟧`. -/
@[expose] def verticalSlabOpen {d : ℕ} (hd : 0 < d) (a b : ℝ) : Set (Point d) :=
  { p | a < firstCoord hd p ∧ firstCoord hd p < b }

/-- The points of a finite set `S ⊆ ℝ^d` lying in the closed vertical slab `⟦H_a, H_b⟧`. -/
noncomputable def slabPoints {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (a b : ℝ) :
    Finset (Point d) := by
  classical
  exact S.filter fun p ↦ a ≤ firstCoord hd p ∧ firstCoord hd p ≤ b

/-- The points of `S` strictly inside the open vertical slab `(a, b)`. -/
noncomputable def slabPointsOpen {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (a b : ℝ) :
    Finset (Point d) := by
  classical
  exact S.filter fun p ↦ a < firstCoord hd p ∧ firstCoord hd p < b

theorem mem_slabPoints {d : ℕ} (hd : 0 < d) {S : Finset (Point d)} {a b : ℝ} {p : Point d} :
    p ∈ slabPoints hd S a b ↔ p ∈ S ∧ a ≤ firstCoord hd p ∧ firstCoord hd p ≤ b := by
  classical
  simp [slabPoints]

theorem mem_slabPointsOpen {d : ℕ} (hd : 0 < d) {S : Finset (Point d)} {a b : ℝ} {p : Point d} :
    p ∈ slabPointsOpen hd S a b ↔ p ∈ S ∧ a < firstCoord hd p ∧ firstCoord hd p < b := by
  classical
  simp [slabPointsOpen]

theorem slabPoints_subset {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (a b : ℝ) :
    slabPoints hd S a b ⊆ S := by
  intro p hp
  exact ((mem_slabPoints hd).mp hp).1

theorem slabPointsOpen_subset_slabPoints {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (a b : ℝ) :
    slabPointsOpen hd S a b ⊆ slabPoints hd S a b := by
  intro p hp
  rcases (mem_slabPointsOpen hd).mp hp with ⟨hpS, h1, h2⟩
  exact (mem_slabPoints hd).mpr ⟨hpS, le_of_lt h1, le_of_lt h2⟩

/-! ### General-position assumptions -/

/-- No two distinct points of `S` share the same first coordinate (`main.tex:210-211`). -/
@[expose] def DistinctFirstCoord {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → firstCoord hd p ≠ firstCoord hd q

/-- All pairwise Euclidean distances between distinct points of `S` are distinct
(`main.tex:211-212`). -/
@[expose] def DistinctPairwiseDist {d : ℕ} (S : Finset (Point d)) : Prop :=
  ∀ p₁ ∈ S, ∀ q₁ ∈ S, ∀ p₂ ∈ S, ∀ q₂ ∈ S,
    p₁ ≠ q₁ → p₂ ≠ q₂ → dist p₁ q₁ = dist p₂ q₂ → s(p₁, q₁) = s(p₂, q₂)

/-- Standing general-position assumption of Section 1 (`main.tex:210-212`). -/
@[expose] def InGeneralPosition {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) : Prop :=
  DistinctFirstCoord hd S ∧ DistinctPairwiseDist S

theorem DistinctFirstCoord.subset {d : ℕ} {hd : 0 < d} {S T : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) (hTS : T ⊆ S) : DistinctFirstCoord hd T :=
  fun p hp q hq hpq ↦ hS p (hTS hp) q (hTS hq) hpq

theorem DistinctFirstCoord.injOn {d : ℕ} {hd : 0 < d} {S : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) : Set.InjOn (firstCoord hd) S := by
  intro p hp q hq heq
  by_contra hne
  exact hS p hp q hq hne heq

theorem DistinctPairwiseDist.subset {d : ℕ} {S T : Finset (Point d)}
    (hS : DistinctPairwiseDist S) (hTS : T ⊆ S) : DistinctPairwiseDist T :=
  fun p₁ hp₁ q₁ hq₁ p₂ hp₂ q₂ hq₂ h₁ h₂ hd' ↦
    hS p₁ (hTS hp₁) q₁ (hTS hq₁) p₂ (hTS hp₂) q₂ (hTS hq₂) h₁ h₂ hd'

theorem InGeneralPosition.subset {d : ℕ} {hd : 0 < d} {S T : Finset (Point d)}
    (hS : InGeneralPosition hd S) (hTS : T ⊆ S) : InGeneralPosition hd T :=
  ⟨hS.1.subset hTS, hS.2.subset hTS⟩

/-! ### Closest pairs in point sets and vertical slabs -/

/-- `e` is a closest pair of distinct points in `T`. -/
@[expose] def IsClosestPair {d : ℕ} (T : Finset (Point d)) (e : Sym2 (Point d)) : Prop :=
  ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ e = s(p, q) ∧
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → dist p q ≤ dist u v

/-- `e` is the strictly unique closest pair of distinct points in `T`. -/
@[expose] def IsUniqueClosestPair {d : ℕ} (T : Finset (Point d)) (e : Sym2 (Point d)) : Prop :=
  ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ e = s(p, q) ∧
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → s(u, v) ≠ s(p, q) → dist p q < dist u v

theorem IsUniqueClosestPair.isClosestPair {d : ℕ} {T : Finset (Point d)} {e : Sym2 (Point d)}
    (h : IsUniqueClosestPair T e) : IsClosestPair T e := by
  rcases h with ⟨p, hp, q, hq, hpq, rfl, hmin⟩
  refine ⟨p, hp, q, hq, hpq, rfl, fun u hu v hv huv ↦ ?_⟩
  by_cases heq : s(u, v) = s(p, q)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_rfl
    · rw [dist_comm]
  · exact le_of_lt (hmin u hu v hv huv heq)

theorem IsUniqueClosestPair.unique {d : ℕ} {T : Finset (Point d)} {e₁ e₂ : Sym2 (Point d)}
    (h₁ : IsUniqueClosestPair T e₁) (h₂ : IsClosestPair T e₂) : e₁ = e₂ := by
  rcases h₁ with ⟨p, hp, q, hq, hpq, rfl, hmin₁⟩
  rcases h₂ with ⟨u, hu, v, hv, huv, rfl, hmin₂⟩
  by_contra hne
  have hlt : dist p q < dist u v := hmin₁ u hu v hv huv (Ne.symm hne)
  have hle : dist u v ≤ dist p q := hmin₂ p hp q hq hpq
  linarith

theorem isUniqueClosestPair_iff_existsUnique {d : ℕ} {T : Finset (Point d)}
    {e : Sym2 (Point d)} :
    IsUniqueClosestPair T e ↔ IsClosestPair T e ∧ ∀ e', IsClosestPair T e' → e' = e := by
  constructor
  · intro h
    exact ⟨h.isClosestPair, fun e' he' ↦ (h.unique he').symm⟩
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl, hmin⟩, huniq⟩
    refine ⟨p, hp, q, hq, hpq, rfl, fun u hu v hv huv hne ↦ ?_⟩
    have hle : dist p q ≤ dist u v := hmin u hu v hv huv
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hcp : IsClosestPair T s(u, v) :=
        ⟨u, hu, v, hv, huv, rfl, fun a ha b hb hab ↦ heq ▸ hmin a ha b hb hab⟩
      exact hne (huniq s(u, v) hcp)

theorem exists_isClosestPair {d : ℕ} {T : Finset (Point d)} (hcard : 2 ≤ T.card) :
    ∃ e, IsClosestPair T e := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hP : T.offDiag.Nonempty := ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨p, q⟩, hpqP, hmin⟩ := T.offDiag.exists_min_image (fun x ↦ dist x.1 x.2) hP
  rw [Finset.mem_offDiag] at hpqP
  refine ⟨s(p, q), p, hpqP.1, q, hpqP.2.1, hpqP.2.2, rfl, fun u hu v hv huv ↦ ?_⟩
  exact hmin (u, v) (Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩)

theorem existsUnique_isClosestPair {d : ℕ} {T : Finset (Point d)}
    (hdist : DistinctPairwiseDist T) (hcard : 2 ≤ T.card) :
    ∃! e, IsClosestPair T e := by
  obtain ⟨e, he⟩ := exists_isClosestPair hcard
  refine ⟨e, he, fun e' he' ↦ ?_⟩
  rcases he with ⟨p, hp, q, hq, hpq, rfl, hmin⟩
  rcases he' with ⟨u, hu, v, hv, huv, rfl, hmin'⟩
  have heq : dist u v = dist p q := le_antisymm (hmin' p hp q hq hpq) (hmin u hu v hv huv)
  exact hdist u hu v hv p hp q hq huv hpq heq

/-- The unique closest pair in `T`, returning `none` (representing `∞`) if none exists or if
there is a distance tie. -/
noncomputable def closestPair? {d : ℕ} (T : Finset (Point d)) : Option (Sym2 (Point d)) := by
  classical
  exact if h : ∃! e, IsClosestPair T e then some h.choose else none

theorem closestPair?_eq_some_iff {d : ℕ} {T : Finset (Point d)} {e : Sym2 (Point d)} :
    closestPair? T = some e ↔ IsUniqueClosestPair T e := by
  classical
  rw [closestPair?]
  split_ifs with h
  · constructor
    · intro heq
      have he : h.choose = e := Option.some.inj heq
      rw [← he, isUniqueClosestPair_iff_existsUnique]
      exact h.choose_spec
    · intro hu
      have hspec := isUniqueClosestPair_iff_existsUnique.mp hu
      have he : h.choose = e := hspec.2 h.choose h.choose_spec.1
      rw [he]
  · constructor
    · intro hnone; cases hnone
    · intro hu
      exfalso
      exact h ⟨e, isUniqueClosestPair_iff_existsUnique.mp hu⟩

theorem closestPair?_eq_none_of_card_le_one {d : ℕ} {T : Finset (Point d)} (hcard : T.card ≤ 1) :
    closestPair? T = none := by
  cases hc : closestPair? T with
  | none => rfl
  | some e =>
    exfalso
    rcases closestPair?_eq_some_iff.mp hc with ⟨p, hp, q, hq, hpq, _, _⟩
    have h2 : 1 < T.card := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
    omega

theorem exists_closestPair?_eq_some {d : ℕ} {T : Finset (Point d)}
    (hdist : DistinctPairwiseDist T) (hcard : 2 ≤ T.card) :
    ∃ e, closestPair? T = some e := by
  obtain ⟨e, he, huniq⟩ := existsUnique_isClosestPair hdist hcard
  exact ⟨e, closestPair?_eq_some_iff.mpr (isUniqueClosestPair_iff_existsUnique.mpr ⟨he, huniq⟩)⟩

/-- `CP(S, H_a, H_b)`: the closest pair among points of `S` in `⟦H_a, H_b⟧`
(`none` representing `∞` when `|⟦H_a, H_b⟧ ∩ S| ≤ 1`). -/
noncomputable def slabClosestPair {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (a b : ℝ) :
    Option (Sym2 (Point d)) :=
  closestPair? (slabPoints hd S a b)

theorem slabClosestPair_eq_some_iff {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    {a b : ℝ} {e : Sym2 (Point d)} :
    slabClosestPair hd S a b = some e ↔ IsUniqueClosestPair (slabPoints hd S a b) e :=
  closestPair?_eq_some_iff

/-! ### Balanced vertical slab partitions and `A(S, m)`, `f_d(n, m)` -/

/-- The size of the `i`-th balanced block when partitioning `n` sorted points into `m` slabs.
When `m ∣ n`, this equals `n / m` for every `i < m`. -/
@[expose] def blockSize (n m i : ℕ) : ℕ :=
  ((i + 1) * n) / m - (i * n) / m

theorem blockSize_eq_sub (n m i : ℕ) :
    blockSize n m i = ((i + 1) * n) / m - (i * n) / m := rfl

theorem blockSize_eq_div_of_dvd {n m i : ℕ} (hm : 0 < m) (hdvd : m ∣ n) :
    blockSize n m i = n / m := by
  rcases hdvd with ⟨q, rfl⟩
  simp only [blockSize]
  have h1 : (i + 1) * (m * q) = m * ((i + 1) * q) := by ring
  have h2 : i * (m * q) = m * (i * q) := by ring
  rw [h1, h2, Nat.mul_div_right _ hm, Nat.mul_div_right _ hm, Nat.mul_div_right _ hm]
  have h3 : (i + 1) * q = i * q + q := by ring
  omega

theorem sum_blockSize (n m k : ℕ) :
    ∑ i ∈ Finset.range k, blockSize n m i = (k * n) / m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, blockSize]
    have hle : (k * n) / m ≤ ((k + 1) * n) / m :=
      Nat.div_le_div_right (by nlinarith)
    omega

theorem div_le_blockSize {n m i : ℕ} :
    n / m ≤ blockSize n m i := by
  simp only [blockSize]
  have h : (i * n) / m + n / m ≤ ((i + 1) * n) / m := by
    have hmul : (i + 1) * n = i * n + n := by ring
    rw [hmul]
    exact Nat.div_add_div_le_add_div
  omega

theorem blockSize_le_div_succ {n m i : ℕ} (hm : 0 < m) :
    blockSize n m i ≤ n / m + 1 := by
  simp only [blockSize]
  have h1 := Nat.div_add_mod (i * n) m
  have h2 := Nat.div_add_mod n m
  have h3 := Nat.div_add_mod ((i + 1) * n) m
  have h4 := Nat.mod_lt (i * n) hm
  have h5 := Nat.mod_lt n hm
  have hmul : (i + 1) * n = i * n + n := by ring
  have hle : ((i + 1) * n) / m ≤ n / m + 1 + i * n / m := by
    by_contra hgt
    push Not at hgt
    have hstep : m * (n / m + 1 + i * n / m + 1) ≤ m * (((i + 1) * n) / m) :=
      Nat.mul_le_mul_left m hgt
    have hexp : m * (n / m + 1 + i * n / m + 1) = m * (i * n / m) + m * (n / m) + m + m := by
      ring
    omega
  exact Nat.sub_le_of_le_add hle

/-- `a : Fin (m + 1) → ℝ` is a balanced `m`-slab partition of `S` if `a_0 < a_1 < ⋯ < a_m`
and each open slab `(a_i, a_{i+1})` contains exactly `blockSize S.card m i` points of `S`
(which equals `|S| / m` whenever `m ∣ |S|`). -/
@[expose] def IsSlabPartition {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (m : ℕ)
    (a : Fin (m + 1) → ℝ) : Prop :=
  StrictMono a ∧
    ∀ i : Fin m,
      (slabPointsOpen hd S (a i.castSucc) (a i.succ)).card = blockSize S.card m i.val

/-- The sorted list of first coordinates of `S`. -/
noncomputable def sortedCoords {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) : List ℝ := by
  classical
  exact (S.image (firstCoord hd)).sort (· ≤ ·)

theorem sortedCoords_length {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) :
    (sortedCoords hd S).length = S.card := by
  classical
  rw [sortedCoords, Finset.length_sort, Finset.card_image_of_injOn hS.injOn]

theorem mem_sortedCoords {d : ℕ} (hd : 0 < d) {S : Finset (Point d)} {x : ℝ} :
    x ∈ sortedCoords hd S ↔ ∃ p ∈ S, firstCoord hd p = x := by
  classical
  rw [sortedCoords, Finset.mem_sort, Finset.mem_image]

theorem sortedCoords_strictMono {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) :
    ∀ (i j : ℕ) (hi : i < (sortedCoords hd S).length) (hj : j < (sortedCoords hd S).length),
      i < j → (sortedCoords hd S)[i] < (sortedCoords hd S)[j] := by
  classical
  intro i j hi hj hij
  have hpair : (sortedCoords hd S).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort (S.image (firstCoord hd)) (· ≤ ·)
  have hnd : (sortedCoords hd S).Nodup :=
    Finset.sort_nodup (S.image (firstCoord hd)) (· ≤ ·)
  have hle : (sortedCoords hd S)[i] ≤ (sortedCoords hd S)[j] :=
    List.pairwise_iff_getElem.mp hpair i j hi hj hij
  have hne : (sortedCoords hd S)[i] ≠ (sortedCoords hd S)[j] := by
    intro heq
    have hfin : (⟨i, hi⟩ : Fin (sortedCoords hd S).length) = ⟨j, hj⟩ :=
      List.nodup_iff_injective_getElem.mp hnd heq
    simp only [Fin.mk.injEq] at hfin
    omega
  exact lt_of_le_of_ne hle hne

/-- Any finite set `S` with distinct first coordinates admits a balanced `m`-slab partition
for every `1 ≤ m`. -/
theorem exists_isSlabPartition {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) {m : ℕ} (hm : 1 ≤ m) :
    ∃ a : Fin (m + 1) → ℝ, IsSlabPartition hd S m a := by
  classical
  set xs := sortedCoords hd S
  have hlen : xs.length = S.card := sortedCoords_length hd hS
  by_cases h0 : S.card = 0
  · refine ⟨fun i ↦ (i.val : ℝ), fun i j hij ↦ Nat.cast_lt.mpr hij, fun i ↦ ?_⟩
    have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    simp [hSe, slabPointsOpen, blockSize]
  · have hpos : 0 < xs.length := by omega
    let idx (i : ℕ) : ℕ := (i * S.card) / m
    have hidx_mono : ∀ i j, i ≤ j → idx i ≤ idx j := fun i j hij ↦
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)
    have hidx_le : ∀ i ≤ m, idx i ≤ xs.length := fun i hi ↦ by
      have : idx i ≤ idx m := hidx_mono i m hi
      have htop : idx m = S.card := Nat.mul_div_right S.card (by omega)
      omega
    let xMin : ℝ := xs[0]
    let xMax : ℝ := xs[xs.length - 1]
    let gap : ℝ :=
      if h2 : 2 ≤ xs.length then
        ((Finset.range (xs.length - 1)).image fun k ↦
          if hk : k + 1 < xs.length then xs[k + 1] - xs[k] else 1).min'
          (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (by omega)⟩)
      else 1
    have hgap_pos : 0 < gap := by
      dsimp only [gap]
      split_ifs with h2
      · rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        have hk1 : k + 1 < xs.length := by omega
        have hk0 : k < xs.length := by omega
        rw [dite_eq_left hk1]
        have hlt := sortedCoords_strictMono hd S k (k + 1) hk0 hk1 (by omega)
        linarith
      · norm_num
    let base (k : ℕ) : ℝ :=
      if hk0 : k = 0 then xMin - 1
      else if hkL : k < xs.length then (xs[k - 1]'(by omega) + xs[k]) / 2
      else xMax + 1
    let δ : ℝ := min (gap / 4) (1 / 4) / (m + 2 : ℝ)
    have hδ_pos : 0 < δ := by positivity
    have hδ_small : (m + 1 : ℝ) * δ < min (gap / 4) (1 / 4) := by
      dsimp only [δ]
      have hmin_pos : 0 < min (gap / 4) (1 / 4) := by positivity
      have hm2 : (0 : ℝ) < m + 2 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hm2]
      nlinarith
    let a : Fin (m + 1) → ℝ := fun i ↦ base (idx i.val) + (i.val : ℝ) * δ
    have hmono_le : ∀ {r₁ r₂ : ℕ} (h1 : r₁ < xs.length) (h2 : r₂ < xs.length),
        r₁ ≤ r₂ → xs[r₁] ≤ xs[r₂] := by
      intro r₁ r₂ h1 h2 hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_of_lt (sortedCoords_strictMono hd S r₁ r₂ h1 h2 hlt)
      · exact le_rfl
    have ha_lt_coord : ∀ (i : Fin (m + 1)) (r : ℕ) (hr : r < xs.length),
        idx i.val ≤ r → a i < xs[r] := by
      intro i r hr hir
      dsimp only [a, base]
      have hi : (i.val : ℝ) ≤ m + 1 := by
        exact_mod_cast Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)
      have hid : (i.val : ℝ) * δ < min (gap / 4) (1 / 4) := by nlinarith
      have hδ14 : (i.val : ℝ) * δ < 1 / 4 := lt_of_lt_of_le hid (min_le_right _ _)
      have hδg4 : (i.val : ℝ) * δ < gap / 4 := lt_of_lt_of_le hid (min_le_left _ _)
      split_ifs with h0' hkL
      · have h0r : xMin ≤ xs[r] := hmono_le hpos hr (Nat.zero_le r)
        linarith
      · have hk_le : xs[idx i.val] ≤ xs[r] := hmono_le hkL hr hir
        have hgap_le : gap ≤ xs[idx i.val] - xs[idx i.val - 1] := by
          have h2 : 2 ≤ xs.length := by omega
          dsimp only [gap]
          rw [dite_eq_left h2]
          apply Finset.min'_le
          rw [Finset.mem_image]
          refine ⟨idx i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have hsub : idx i.val - 1 + 1 = idx i.val := by omega
          have hsub_lt : idx i.val - 1 + 1 < xs.length := by omega
          rw [dite_eq_left hsub_lt]
          simp [hsub]
        linarith
      · omega
    have hcoord_lt_a : ∀ (i : Fin (m + 1)) (r : ℕ) (hr : r < xs.length),
        r < idx i.val → xs[r] < a i := by
      intro i r hr hri
      dsimp only [a, base]
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) * δ := by positivity
      split_ifs with h0' hkL
      · omega
      · have hpred : idx i.val - 1 < xs.length := by omega
        have hr_le : xs[r] ≤ xs[idx i.val - 1] := hmono_le hr hpred (by omega)
        have hlt_mid : xs[idx i.val - 1] < xs[idx i.val] :=
          sortedCoords_strictMono hd S _ _ hpred hkL (by omega)
        linarith
      · have hr_le : xs[r] ≤ xMax := hmono_le hr (by omega) (Nat.le_sub_one_of_lt hr)
        linarith
    have hbase_mono : ∀ k₁ k₂, k₁ ≤ k₂ → base k₁ ≤ base k₂ := by
      intro k₁ k₂ hk
      rcases lt_or_eq_of_le hk with hlt | rfl
      · by_cases h1 : k₁ = 0
        · have h2 : k₂ ≠ 0 := by omega
          dsimp only [base]
          rw [dite_eq_left h1, dite_eq_right h2]
          by_cases h2L : k₂ < xs.length
          · rw [dite_eq_left h2L]
            have hx1 : xMin ≤ xs[k₂ - 1]'(by omega) := hmono_le hpos (by omega) (Nat.zero_le _)
            have hx2 : xMin ≤ xs[k₂]'h2L := hmono_le hpos h2L (Nat.zero_le _)
            linarith
          · rw [dite_eq_right h2L]
            have hx : xMin ≤ xMax := hmono_le hpos (by omega) (Nat.zero_le _)
            linarith
        · have h2 : k₂ ≠ 0 := by omega
          dsimp only [base]
          rw [dite_eq_right h1, dite_eq_right h2]
          by_cases h1L : k₁ < xs.length
          · rw [dite_eq_left h1L]
            by_cases h2L : k₂ < xs.length
            · rw [dite_eq_left h2L]
              have h1' := hmono_le (by omega : k₁ - 1 < xs.length) (by omega : k₂ - 1 < xs.length)
                (by omega)
              have h2' := hmono_le h1L h2L (le_of_lt hlt)
              linarith
            · rw [dite_eq_right h2L]
              have h1' := hmono_le (by omega : k₁ - 1 < xs.length)
                (by omega : xs.length - 1 < xs.length) (by omega)
              have h2' := hmono_le h1L (by omega : xs.length - 1 < xs.length) (by omega)
              linarith
          · have h2L : ¬ k₂ < xs.length := by omega
            rw [dite_eq_right h1L, dite_eq_right h2L]
      · exact le_rfl
    refine ⟨a, ?_, ?_⟩
    · intro i j hij
      dsimp only [a]
      have hb := hbase_mono (idx i.val) (idx j.val) (hidx_mono i.val j.val (le_of_lt hij))
      have hd' : (i.val : ℝ) * δ < (j.val : ℝ) * δ :=
        mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hδ_pos
      linarith
    · intro i
      have hcard_img :
          (slabPointsOpen hd S (a i.castSucc) (a i.succ)).card =
            ((slabPointsOpen hd S (a i.castSucc) (a i.succ)).image (firstCoord hd)).card :=
        (Finset.card_image_of_injOn (hS.injOn.mono fun p hp ↦
          ((mem_slabPointsOpen hd).mp hp).1)).symm
      rw [hcard_img]
      have himg_eq :
          (slabPointsOpen hd S (a i.castSucc) (a i.succ)).image (firstCoord hd) =
            (Finset.Ico (idx i.val) (idx (i.val + 1))).attach.image fun r ↦
              xs[r.val]'(by
                have hmem := Finset.mem_Ico.mp r.property
                have hle := hidx_le (i.val + 1) (by omega)
                omega) := by
        ext x
        rw [Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨p, hp, rfl⟩
          rcases (mem_slabPointsOpen hd).mp hp with ⟨hpS, h1, h2⟩
          obtain ⟨r, hr, hxr⟩ := List.mem_iff_getElem.mp
            ((mem_sortedCoords hd).mpr ⟨p, hpS, rfl⟩)
          have hr1 : idx i.val ≤ r := by
            by_contra hlt
            push Not at hlt
            have := hcoord_lt_a i.castSucc r hr hlt
            linarith
          have hr2 : r < idx (i.val + 1) := by
            by_contra hge
            push Not at hge
            have := ha_lt_coord i.succ r hr hge
            linarith
          exact ⟨⟨r, Finset.mem_Ico.mpr ⟨hr1, hr2⟩⟩, Finset.mem_attach _ _, hxr⟩
        · rintro ⟨⟨r, hr⟩, _, rfl⟩
          rw [Finset.mem_Ico] at hr
          have hle := hidx_le (i.val + 1) (by omega)
          have hrL : r < xs.length := by omega
          obtain ⟨p, hpS, hpx⟩ := (mem_sortedCoords hd).mp (List.getElem_mem hrL)
          refine ⟨p, (mem_slabPointsOpen hd).mpr ⟨hpS, ?_, ?_⟩, hpx⟩
          · rw [hpx]; exact ha_lt_coord i.castSucc r hrL hr.1
          · rw [hpx]; exact hcoord_lt_a i.succ r hrL hr.2
      rw [himg_eq, Finset.card_image_of_injective]
      · simp [Finset.card_attach, Nat.card_Ico, blockSize, idx]
      · intro r₁ r₂ heq
        have hnd : xs.Nodup := Finset.sort_nodup (S.image (firstCoord hd)) (· ≤ ·)
        have hle := hidx_le (i.val + 1) (by omega)
        have hr1 : r₁.val < xs.length := by have := (Finset.mem_Ico.mp r₁.property).2; omega
        have hr2 : r₂.val < xs.length := by have := (Finset.mem_Ico.mp r₂.property).2; omega
        have hfin : (⟨r₁.val, hr1⟩ : Fin xs.length) = ⟨r₂.val, hr2⟩ :=
          List.nodup_iff_injective_getElem.mp hnd heq
        exact Subtype.ext (Fin.mk.inj hfin)

/-- For any balanced `m`-slab partition `a` of `S`, a point `p ∈ S` lies in `⟦H_{a_i}, H_{a_j}⟧`
iff the rank of `firstCoord hd p` in `sortedCoords hd S` lies in `[i * |S| / m, j * |S| / m)`. -/
theorem slabPoints_eq_sorted_slice {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ}
    (ha : IsSlabPartition hd S m a) (i j : Fin (m + 1)) :
    ∀ p ∈ S,
      (a i ≤ firstCoord hd p ∧ firstCoord hd p ≤ a j) ↔
        ∃ (r : ℕ) (hr : r < (sortedCoords hd S).length),
          (i.val * S.card) / m ≤ r ∧ r < (j.val * S.card) / m ∧
            firstCoord hd p = (sortedCoords hd S)[r] := by
  classical
  set xs := sortedCoords hd S
  have hlen : xs.length = S.card := sortedCoords_length hd hS
  have hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      Disjoint (slabPointsOpen hd S (a k₁.castSucc) (a k₁.succ))
        (slabPointsOpen hd S (a k₂.castSucc) (a k₂.succ)) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases (mem_slabPointsOpen hd).mp hp₁ with ⟨_, h1l, h1r⟩
    rcases (mem_slabPointsOpen hd).mp hp₂ with ⟨_, h2l, h2r⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a k₁.succ ≤ a k₂.castSucc :=
        ha.1.monotone (show k₁.succ ≤ k₂.castSucc by rw [Fin.le_def]; simp; omega)
      linarith
    · have : a k₂.succ ≤ a k₁.castSucc :=
        ha.1.monotone (show k₂.succ ≤ k₁.castSucc by rw [Fin.le_def]; simp; omega)
      linarith
  have hunion_card : (Finset.univ.biUnion
      (fun k : Fin m ↦ slabPointsOpen hd S (a k.castSucc) (a k.succ))).card = S.card := by
    rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne)]
    simp_rw [ha.2]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ blockSize S.card m k) m, sum_blockSize]
    exact Nat.mul_div_right S.card (by omega)
  have hunion_sub : Finset.univ.biUnion
      (fun k : Fin m ↦ slabPointsOpen hd S (a k.castSucc) (a k.succ)) ⊆ S := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, _, hpk⟩
    exact ((mem_slabPointsOpen hd).mp hpk).1
  have hunion_eq : Finset.univ.biUnion
      (fun k : Fin m ↦ slabPointsOpen hd S (a k.castSucc) (a k.succ)) = S :=
    Finset.eq_of_subset_of_card_le hunion_sub (le_of_eq hunion_card.symm)
  have hno_bdry : ∀ k : Fin (m + 1), ∀ p ∈ S, firstCoord hd p ≠ a k := by
    intro k p hp heq
    rw [← hunion_eq, Finset.mem_biUnion] at hp
    rcases hp with ⟨t, _, hpt⟩
    rcases (mem_slabPointsOpen hd).mp hpt with ⟨_, h1, h2⟩
    rw [heq] at h1 h2
    have h1' : t.castSucc < k := ha.1.lt_iff_lt.mp h1
    have h2' : k < t.succ := ha.1.lt_iff_lt.mp h2
    rw [Fin.lt_def, Fin.val_castSucc] at h1'
    rw [Fin.lt_def, Fin.val_succ] at h2'
    omega
  have hleft_card : ∀ k : Fin (m + 1),
      (S.filter fun p ↦ firstCoord hd p < a k).card = (k.val * S.card) / m := by
    intro k
    have hfilt : (S.filter fun p ↦ firstCoord hd p < a k) =
        (Finset.univ.filter fun t : Fin m ↦ t.val < k.val).biUnion
          (fun t : Fin m ↦ slabPointsOpen hd S (a t.castSucc) (a t.succ)) := by
      ext p
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hpS, hlt⟩
        have hpU := hunion_eq.symm ▸ hpS
        rcases Finset.mem_biUnion.mp hpU with ⟨t, _, hpt⟩
        rcases (mem_slabPointsOpen hd).mp hpt with ⟨_, h1, _⟩
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpt⟩
        exact ha.1.lt_iff_lt.mp (lt_trans h1 hlt)
      · rintro ⟨t, ht, hpt⟩
        rw [Finset.mem_filter] at ht
        rcases (mem_slabPointsOpen hd).mp hpt with ⟨hpS, _, h2⟩
        have htk : a t.succ ≤ a k :=
          ha.1.monotone (show t.succ ≤ k by rw [Fin.le_def]; simp; omega)
        exact ⟨hpS, lt_of_lt_of_le h2 htk⟩
    rw [hfilt, Finset.card_biUnion (fun t₁ _ t₂ _ hne ↦ hdisj t₁ t₂ hne)]
    simp_rw [ha.2]
    have hsum : ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val < k.val),
        blockSize S.card m t.val = ∑ t ∈ Finset.range k.val, blockSize S.card m t := by
      apply Finset.sum_nbij (fun t : Fin m ↦ t.val)
      · intro t ht; rw [Finset.mem_filter] at ht; exact Finset.mem_range.mpr ht.2
      · intro t₁ _ t₂ _ heq; exact Fin.ext heq
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩), rfl⟩
      · intro _ _; rfl
    rw [hsum, sum_blockSize]
  have hlt_iff : ∀ (k : Fin (m + 1)) (r : ℕ) (hr : r < xs.length),
      xs[r] < a k ↔ r < (k.val * S.card) / m := by
    intro k r hr
    set c := (k.val * S.card) / m
    have hcard_c : ((S.filter fun p ↦ firstCoord hd p < a k).image (firstCoord hd)).card = c := by
      rw [Finset.card_image_of_injOn (hS.injOn.mono fun p hp ↦ (Finset.mem_filter.mp hp).1)]
      exact hleft_card k
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : ((Finset.range (r + 1)).attach.image fun t ↦
          xs[t.val]'(by have := Finset.mem_range.mp t.property; omega)) ⊆
            (S.filter fun p ↦ firstCoord hd p < a k).image (firstCoord hd) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨t, ht⟩, _, rfl⟩
        rw [Finset.mem_range] at ht
        have htL : t < xs.length := by omega
        obtain ⟨q, hqS, hqx⟩ := (mem_sortedCoords hd).mp (List.getElem_mem htL)
        refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqS, ?_⟩, hqx⟩
        rw [hqx]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with htr | rfl
        · exact lt_trans (sortedCoords_strictMono hd S t r htL hr htr) hlt
        · exact hlt
      have hcard_img : (((Finset.range (r + 1)).attach.image fun t ↦
          xs[t.val]'(by have := Finset.mem_range.mp t.property; omega))).card = r + 1 := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro t₁ t₂ heq
          have hnd : xs.Nodup := Finset.sort_nodup (S.image (firstCoord hd)) (· ≤ ·)
          have hfin : (⟨t₁.val, by have := Finset.mem_range.mp t₁.property; omega⟩ :
              Fin xs.length) =
              ⟨t₂.val, by have := Finset.mem_range.mp t₂.property; omega⟩ :=
            List.nodup_iff_injective_getElem.mp hnd heq
          exact Subtype.ext (Fin.mk.inj hfin)
      have hle := Finset.card_le_card hsub
      rw [hcard_img, hcard_c] at hle
      omega
    · intro hrc
      by_contra hge
      push Not at hge
      have hsub : (S.filter fun p ↦ firstCoord hd p < a k).image (firstCoord hd) ⊆
          ((Finset.range r).attach.image fun t ↦
            xs[t.val]'(by have := Finset.mem_range.mp t.property; omega)) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
        rw [Finset.mem_filter] at hq
        obtain ⟨t, ht, hxt⟩ := List.mem_iff_getElem.mp
          ((mem_sortedCoords hd).mpr ⟨q, hq.1, rfl⟩)
        have htr : t < r := by
          by_contra htr_ge
          push Not at htr_ge
          rcases lt_or_eq_of_le htr_ge with hrt | rfl
          · have := sortedCoords_strictMono hd S r t hr ht hrt
            linarith
          · linarith
        exact Finset.mem_image.mpr ⟨⟨t, Finset.mem_range.mpr htr⟩, Finset.mem_attach _ _, hxt⟩
      have hcard_img : (((Finset.range r).attach.image fun t ↦
          xs[t.val]'(by have := Finset.mem_range.mp t.property; omega))).card ≤ r := by
        calc _ ≤ (Finset.range r).attach.card := Finset.card_image_le
          _ = r := by simp
      have hle := Finset.card_le_card hsub
      rw [hcard_c] at hle
      omega
  intro p hpS
  obtain ⟨r, hr, hpx⟩ := List.mem_iff_getElem.mp ((mem_sortedCoords hd).mpr ⟨p, hpS, rfl⟩)
  have hni := hno_bdry i p hpS
  have hnj := hno_bdry j p hpS
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ¬ xs[r] < a i := not_lt.mpr (hpx ▸ h1)
    have h2' : xs[r] < a j := lt_of_le_of_ne (hpx ▸ h2) (hpx ▸ hnj)
    rw [hlt_iff i r hr] at h1'
    rw [hlt_iff j r hr] at h2'
    exact ⟨r, hr, Nat.not_lt.mp h1', h2', hpx.symm⟩
  · rintro ⟨r', hr', h1, h2, heq⟩
    have hnd : (sortedCoords hd S).Nodup := Finset.sort_nodup (S.image (firstCoord hd)) (· ≤ ·)
    have hfin : (⟨r, hr⟩ : Fin (sortedCoords hd S).length) = ⟨r', hr'⟩ :=
      List.nodup_iff_injective_getElem.mp hnd (hpx.trans heq)
    have hrr' : r = r' := Fin.mk.inj hfin
    subst hrr'
    have h1' : ¬ xs[r] < a i := by rw [hlt_iff i r hr]; omega
    have h2' : xs[r] < a j := (hlt_iff j r hr).mpr h2
    rw [← hpx]
    exact ⟨not_lt.mp h1', le_of_lt h2'⟩

/-- The points inside slab `⟦H_{a_i}, H_{a_j}⟧` depend only on `S`, `m`, `i`, `j`, not on the
specific boundary coordinates realizing a balanced `m`-slab partition. -/
theorem slabPoints_eq_of_isSlabPartition {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) {m : ℕ} (hm : 1 ≤ m) {a a' : Fin (m + 1) → ℝ}
    (ha : IsSlabPartition hd S m a) (ha' : IsSlabPartition hd S m a')
    (i j : Fin (m + 1)) :
    slabPoints hd S (a i) (a j) = slabPoints hd S (a' i) (a' j) := by
  ext p
  rw [mem_slabPoints, mem_slabPoints]
  constructor
  · rintro ⟨hpS, h1, h2⟩
    exact ⟨hpS, (slabPoints_eq_sorted_slice hd hS hm ha' i j p hpS).mpr
      ((slabPoints_eq_sorted_slice hd hS hm ha i j p hpS).mp ⟨h1, h2⟩)⟩
  · rintro ⟨hpS, h1, h2⟩
    exact ⟨hpS, (slabPoints_eq_sorted_slice hd hS hm ha i j p hpS).mpr
      ((slabPoints_eq_sorted_slice hd hS hm ha' i j p hpS).mp ⟨h1, h2⟩)⟩

/-- The set `A(S, m)` of distinct slab closest pairs generated by a specific sequence of
boundary coordinates `a : Fin (m + 1) → ℝ`. -/
noncomputable def slabClosestPairsWith {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (m : ℕ)
    (a : Fin (m + 1) → ℝ) : Finset (Sym2 (Point d)) := by
  classical
  exact (((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
    fun ij ↦ ij.1 < ij.2).biUnion fun ij ↦
      (slabClosestPair hd S (a ij.1) (a ij.2)).toFinset)

theorem mem_slabClosestPairsWith {d : ℕ} (hd : 0 < d) {S : Finset (Point d)} {m : ℕ}
    {a : Fin (m + 1) → ℝ} {e : Sym2 (Point d)} :
    e ∈ slabClosestPairsWith hd S m a ↔
      ∃ i j : Fin (m + 1), i < j ∧ slabClosestPair hd S (a i) (a j) = some e := by
  classical
  simp [slabClosestPairsWith]

theorem card_slabClosestPairsWith_le {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (m : ℕ)
    (a : Fin (m + 1) → ℝ) :
    (slabClosestPairsWith hd S m a).card ≤ (m + 1).choose 2 := by
  classical
  calc
    (slabClosestPairsWith hd S m a).card
      ≤ ∑ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2), (slabClosestPair hd S (a ij.1) (a ij.2)).toFinset.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2), 1 := by
        apply Finset.sum_le_sum
        intro ij _
        cases slabClosestPair hd S (a ij.1) (a ij.2) <;> simp
    _ = ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
          (fun ij ↦ ij.1 < ij.2)).card := by simp
    _ = (m + 1).choose 2 := by
        have hbij : ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
            (fun ij ↦ ij.1 < ij.2)).card =
              ((Finset.univ : Finset (Fin (m + 1))).powersetCard 2).card := by
          apply Finset.card_bij (fun ij _ ↦ ({ij.1, ij.2} : Finset (Fin (m + 1))))
          · intro ij hij
            rw [Finset.mem_filter] at hij
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hij.2)⟩
          · intro ij₁ h₁ ij₂ h₂ heq
            rw [Finset.mem_filter] at h₁ h₂
            have hmem1 : ij₁.1 ∈ ({ij₂.1, ij₂.2} : Finset (Fin (m + 1))) := by
              rw [← heq]; simp
            have hmem2 : ij₁.2 ∈ ({ij₂.1, ij₂.2} : Finset (Fin (m + 1))) := by
              rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
            rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
            · exfalso; exact ne_of_lt h₁.2 (h1.trans h2.symm)
            · exact Prod.ext h1 h2
            · exfalso; have := h₁.2; rw [h1, h2] at this; exact not_lt_of_gt h₂.2 this
            · exfalso; exact ne_of_lt h₁.2 (h1.trans h2.symm)
          · intro s hs
            rw [Finset.mem_powersetCard] at hs
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- The canonical set `A(S, m)` of distinct closest pairs over all `C(m+1, 2)` slabs bounded
by a balanced `m`-slab partition of `S` (`main.tex:246-248`). -/
noncomputable def slabClosestPairs {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (m : ℕ) :
    Finset (Sym2 (Point d)) := by
  classical
  exact if h : ∃ a : Fin (m + 1) → ℝ, IsSlabPartition hd S m a then
    slabClosestPairsWith hd S m h.choose
  else ∅

theorem slabClosestPairs_eq_with {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) {m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) → ℝ}
    (ha : IsSlabPartition hd S m a) :
    slabClosestPairs hd S m = slabClosestPairsWith hd S m a := by
  classical
  rw [slabClosestPairs, dite_eq_left ⟨a, ha⟩]
  have ha' := Exists.choose_spec (⟨a, ha⟩ : ∃ a', IsSlabPartition hd S m a')
  ext e
  rw [mem_slabClosestPairsWith, mem_slabClosestPairsWith]
  constructor
  · rintro ⟨i, j, hij, hcp⟩
    refine ⟨i, j, hij, ?_⟩
    rw [slabClosestPair, ← slabPoints_eq_of_isSlabPartition hd hS hm ha' ha i j]
    exact hcp
  · rintro ⟨i, j, hij, hcp⟩
    refine ⟨i, j, hij, ?_⟩
    rw [slabClosestPair, slabPoints_eq_of_isSlabPartition hd hS hm ha' ha i j]
    exact hcp

theorem card_slabClosestPairs_le_choose {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (m : ℕ) :
    (slabClosestPairs hd S m).card ≤ (m + 1).choose 2 := by
  classical
  rw [slabClosestPairs]
  split_ifs with h
  · exact card_slabClosestPairsWith_le hd S m h.choose
  · simp

/-- Every closest pair in any vertical slab `⟦H_x, H_y⟧` belongs to `A(S, n)` (where `n = |S|`). -/
theorem mem_slabClosestPairs_self_iff {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hS : DistinctFirstCoord hd S) (hne : S.Nonempty) {e : Sym2 (Point d)} :
    e ∈ slabClosestPairs hd S S.card ↔
      ∃ x y : ℝ, x < y ∧ slabClosestPair hd S x y = some e := by
  classical
  have hm : 1 ≤ S.card := Finset.card_pos.mpr hne
  obtain ⟨a, ha⟩ := exists_isSlabPartition hd hS hm
  rw [slabClosestPairs_eq_with hd hS hm ha, mem_slabClosestPairsWith]
  constructor
  · rintro ⟨i, j, hij, hcp⟩
    exact ⟨a i, a j, ha.1 hij, hcp⟩
  · rintro ⟨x, y, hxy, hcp⟩
    set xs := sortedCoords hd S
    have hlen : xs.length = S.card := sortedCoords_length hd hS
    rcases closestPair?_eq_some_iff.mp hcp with ⟨p, hp, _, _, _, _, _⟩
    let idxs : Finset ℕ := (Finset.range xs.length).filter fun r ↦
      ∃ hr : r < xs.length, x ≤ xs[r] ∧ xs[r] ≤ y
    have hidxs_ne : idxs.Nonempty := by
      rcases (mem_slabPoints hd).mp hp with ⟨hpS, hx, hy⟩
      obtain ⟨r, hr, hxr⟩ := List.mem_iff_getElem.mp ((mem_sortedCoords hd).mpr ⟨p, hpS, rfl⟩)
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hr, hxr ▸ hx, hxr ▸ hy⟩⟩
    let rMin := idxs.min' hidxs_ne
    let rMax := idxs.max' hidxs_ne
    have hrMin_mem := Finset.min'_mem idxs hidxs_ne
    have hrMax_mem := Finset.max'_mem idxs hidxs_ne
    rw [Finset.mem_filter, Finset.mem_range] at hrMin_mem hrMax_mem
    have hrMin_le_rMax : rMin ≤ rMax := Finset.min'_le idxs rMax (Finset.max'_mem idxs hidxs_ne)
    let i : Fin (S.card + 1) := ⟨rMin, by omega⟩
    let j : Fin (S.card + 1) := ⟨rMax + 1, by omega⟩
    have hij : i < j := by rw [Fin.lt_def]; dsimp [i, j]; omega
    refine ⟨i, j, hij, ?_⟩
    have hEq : slabPoints hd S (a i) (a j) = slabPoints hd S x y := by
      ext u
      rw [mem_slabPoints, mem_slabPoints]
      constructor
      · rintro ⟨huS, h1, h2⟩
        obtain ⟨r, hr, hr1, hr2, hux⟩ :=
          (slabPoints_eq_sorted_slice hd hS hm ha i j u huS).mp ⟨h1, h2⟩
        simp only [i, j, Nat.mul_div_left _ (by omega : 0 < S.card)] at hr1 hr2
        rcases hrMin_mem.2 with ⟨hrMinL, hMinX, _⟩
        rcases hrMax_mem.2 with ⟨hrMaxL, _, hMaxY⟩
        have hxL : x ≤ xs[r] := by
          rcases lt_or_eq_of_le hr1 with hlt | heq
          · exact le_trans hMinX (le_of_lt (sortedCoords_strictMono hd S rMin r hrMinL hr hlt))
          · subst heq; exact hMinX
        have hyL : xs[r] ≤ y := by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr2) with hlt | heq
          · exact le_trans (le_of_lt (sortedCoords_strictMono hd S r rMax hr hrMaxL hlt)) hMaxY
          · subst heq; exact hMaxY
        exact ⟨huS, hux ▸ hxL, hux ▸ hyL⟩
      · rintro ⟨huS, h1, h2⟩
        obtain ⟨r, hr, hux⟩ := List.mem_iff_getElem.mp ((mem_sortedCoords hd).mpr ⟨u, huS, rfl⟩)
        have hrmem : r ∈ idxs :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hr, hux ▸ h1, hux ▸ h2⟩
        have hr1 : rMin ≤ r := Finset.min'_le idxs r hrmem
        have hr2 : r ≤ rMax := Finset.le_max' idxs r hrmem
        refine ⟨huS, (slabPoints_eq_sorted_slice hd hS hm ha i j u huS).mpr ?_⟩
        refine ⟨r, hr, ?_, ?_, hux.symm⟩ <;>
          simp [i, j, Nat.mul_div_left _ (by omega : 0 < S.card)] <;> omega
    rw [slabClosestPair, hEq]
    exact hcp

/-- Every dimension `d ≥ 1` and cardinality `n` admits a point set of size `n` in general
position in `ℝ^d` (specifically points `(3^k, 0, …, 0)` for `k < n`). -/
theorem exists_inGeneralPosition {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∃ S : Finset (Point d), S.card = n ∧ InGeneralPosition hd S := by
  let f : Fin n → Point d := fun k ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ if j.val = 0 then (3 : ℝ) ^ k.val else 0
  have hf_first : ∀ k : Fin n, firstCoord hd (f k) = (3 : ℝ) ^ k.val := by
    intro k; simp [firstCoord, f]
  have hf_dist : ∀ a b : Fin n, dist (f a) (f b) = |(3 : ℝ) ^ a.val - (3 : ℝ) ^ b.val| := by
    intro a b
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ j : Fin d, dist (f a j) (f b j) ^ 2 =
        dist ((3 : ℝ) ^ a.val) ((3 : ℝ) ^ b.val) ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [f]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        simp [f, hj0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_sq dist_nonneg, Real.dist_eq]
  have hpow_inj : Function.Injective (fun k : ℕ ↦ (3 : ℝ) ^ k) := by
    intro a b hab
    have hcast : ((3 ^ a : ℕ) : ℝ) = ((3 ^ b : ℕ) : ℝ) := by simpa using hab
    exact Nat.pow_right_injective (by norm_num : 1 < 3) (Nat.cast_injective hcast)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : firstCoord hd (f a) = firstCoord hd (f b) := congrArg (firstCoord hd) hab
    rw [hf_first, hf_first] at h1
    exact Fin.ext (hpow_inj h1)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
    rw [hf_first, hf_first]
    intro heq
    exact hpq (congrArg f (Fin.ext (hpow_inj heq)))
  · intro p₁ hp₁ q₁ hq₁ p₂ hp₂ q₂ hq₂ h₁ h₂ hdist
    rcases Finset.mem_image.mp hp₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hq₁ with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨a₂, _, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨b₂, _, rfl⟩
    rw [hf_dist, hf_dist] at hdist
    have h3_diff : ∀ {u₁ v₁ u₂ v₂ : ℕ}, v₁ < u₁ → v₂ < u₂ →
        (3 : ℝ) ^ u₁ - (3 : ℝ) ^ v₁ = (3 : ℝ) ^ u₂ - (3 : ℝ) ^ v₂ →
        u₁ = u₂ ∧ v₁ = v₂ := by
      intro u₁ v₁ u₂ v₂ hlt₁ hlt₂ heq
      have hnat : 3 ^ u₁ + 3 ^ v₂ = 3 ^ u₂ + 3 ^ v₁ := by
        have : ((3 ^ u₁ + 3 ^ v₂ : ℕ) : ℝ) = ((3 ^ u₂ + 3 ^ v₁ : ℕ) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_injective this
      have hu : u₁ = u₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : 3 ^ u₁ ≤ 3 ^ (u₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 3 ^ v₂ ≤ 3 ^ (u₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : 3 ^ u₂ = 3 * 3 ^ (u₂ - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ u₂), pow_succ']
          have hpos : 0 < 3 ^ (u₂ - 1) := by positivity
          have hlt' : 3 ^ u₁ + 3 ^ v₂ < 3 ^ u₂ + 3 ^ v₁ := by
            calc 3 ^ u₁ + 3 ^ v₂ ≤ 3 ^ (u₂ - 1) + 3 ^ (u₂ - 1) := Nat.add_le_add h1 h2
              _ < 3 * 3 ^ (u₂ - 1) := by omega
              _ = 3 ^ u₂ := h3.symm
              _ ≤ 3 ^ u₂ + 3 ^ v₁ := Nat.le_add_right _ _
          exact ne_of_lt hlt' hnat
        · have h1 : 3 ^ u₂ ≤ 3 ^ (u₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 3 ^ v₁ ≤ 3 ^ (u₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : 3 ^ u₁ = 3 * 3 ^ (u₁ - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ u₁), pow_succ']
          have hpos : 0 < 3 ^ (u₁ - 1) := by positivity
          have hlt' : 3 ^ u₂ + 3 ^ v₁ < 3 ^ u₁ + 3 ^ v₂ := by
            calc 3 ^ u₂ + 3 ^ v₁ ≤ 3 ^ (u₁ - 1) + 3 ^ (u₁ - 1) := Nat.add_le_add h1 h2
              _ < 3 * 3 ^ (u₁ - 1) := by omega
              _ = 3 ^ u₁ := h3.symm
              _ ≤ 3 ^ u₁ + 3 ^ v₂ := Nat.le_add_right _ _
          exact ne_of_gt hlt' hnat
      subst hu
      have hv : 3 ^ v₂ = 3 ^ v₁ := by omega
      exact ⟨rfl, (Nat.pow_right_injective (by norm_num : 1 < 3) hv).symm⟩
    have ha1b1 : a₁.val ≠ b₁.val := fun h ↦ h₁ (congrArg f (Fin.ext h))
    have ha2b2 : a₂.val ≠ b₂.val := fun h ↦ h₂ (congrArg f (Fin.ext h))
    have hpow_lt : ∀ {u v : ℕ}, u < v → (3 : ℝ) ^ u < (3 : ℝ) ^ v := fun h ↦
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) h
    rcases lt_or_gt_of_ne ha1b1 with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne ha2b2 with hlt2 | hgt2
    · rw [abs_of_neg (sub_neg.mpr (hpow_lt hlt1)), neg_sub,
          abs_of_neg (sub_neg.mpr (hpow_lt hlt2)), neg_sub] at hdist
      obtain ⟨hb, ha⟩ := h3_diff hlt1 hlt2 hdist
      rw [Fin.ext ha, Fin.ext hb]
    · rw [abs_of_neg (sub_neg.mpr (hpow_lt hlt1)), neg_sub,
          abs_of_pos (sub_pos.mpr (hpow_lt hgt2))] at hdist
      obtain ⟨hba, hab⟩ := h3_diff hlt1 hgt2 hdist
      rw [Fin.ext hab, Fin.ext hba, Sym2.eq_swap]
    · rw [abs_of_pos (sub_pos.mpr (hpow_lt hgt1)),
          abs_of_neg (sub_neg.mpr (hpow_lt hlt2)), neg_sub] at hdist
      obtain ⟨hab, hba⟩ := h3_diff hgt1 hlt2 hdist
      rw [Fin.ext hab, Fin.ext hba, Sym2.eq_swap]
    · rw [abs_of_pos (sub_pos.mpr (hpow_lt hgt1)),
          abs_of_pos (sub_pos.mpr (hpow_lt hgt2))] at hdist
      obtain ⟨ha, hb⟩ := h3_diff hgt1 hgt2 hdist
      rw [Fin.ext ha, Fin.ext hb]

/-- The extremal function `f_d(n, m) = max { |A(S, m)| : |S| = n }` over general-position point
sets `S ⊆ ℝ^d` (`main.tex:254-256`). -/
noncomputable def maxClosestPairs (d : ℕ) (hd : 0 < d) (n m : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ S : Finset (Point d), S.card = n ∧ InGeneralPosition hd S ∧
    (slabClosestPairs hd S m).card = k }

theorem card_slabClosestPairs_le_maxClosestPairs {d : ℕ} (hd : 0 < d) {n m : ℕ}
    {S : Finset (Point d)} (hcard : S.card = n) (hgp : InGeneralPosition hd S) :
    (slabClosestPairs hd S m).card ≤ maxClosestPairs d hd n m := by
  apply le_csSup
  · refine ⟨(m + 1).choose 2, ?_⟩
    rintro k ⟨T, _, _, rfl⟩
    exact card_slabClosestPairs_le_choose hd T m
  · exact ⟨S, hcard, hgp, rfl⟩

theorem exists_inGeneralPosition_card_eq_maxClosestPairs {d : ℕ} (hd : 0 < d) (n m : ℕ) :
    ∃ S : Finset (Point d), S.card = n ∧ InGeneralPosition hd S ∧
      (slabClosestPairs hd S m).card = maxClosestPairs d hd n m := by
  let A : Set ℕ := { k : ℕ | ∃ S : Finset (Point d), S.card = n ∧ InGeneralPosition hd S ∧
    (slabClosestPairs hd S m).card = k }
  have hne : A.Nonempty := by
    obtain ⟨S, hcard, hgp⟩ := exists_inGeneralPosition hd n
    exact ⟨(slabClosestPairs hd S m).card, S, hcard, hgp, rfl⟩
  have hbdd : BddAbove A := by
    refine ⟨(m + 1).choose 2, ?_⟩
    rintro k ⟨T, _, _, rfl⟩
    exact card_slabClosestPairs_le_choose hd T m
  exact Nat.sSup_mem hne hbdd

theorem maxClosestPairs_le_choose (d : ℕ) (hd : 0 < d) (n m : ℕ) :
    maxClosestPairs d hd n m ≤ (m + 1).choose 2 := by
  obtain ⟨S, _, _, heq⟩ := exists_inGeneralPosition_card_eq_maxClosestPairs hd n m
  rw [← heq]
  exact card_slabClosestPairs_le_choose hd S m

/-! ### Well-Separated Pair Decomposition (WSPD) -/

/-- Two finite point sets `A, B ⊆ ℝ^d` are `s`-well-separated if they lie in two closed balls of
equal radius `ρ ≥ 0` whose centers have distance at least `(s + 2) * ρ` (`main.tex:427-428`). -/
@[expose] def IsWellSeparated {d : ℕ} (s : ℝ) (A B : Finset (Point d)) : Prop :=
  ∃ (c₁ c₂ : Point d) (ρ : ℝ), 0 ≤ ρ ∧
    (∀ p ∈ A, dist p c₁ ≤ ρ) ∧
    (∀ q ∈ B, dist q c₂ ≤ ρ) ∧
    (s + 2) * ρ ≤ dist c₁ c₂

/-- Equation `(1)` (`eq:WSPD`, `main.tex:432-435`): for an `s`-well-separated pair `(A, B)` with
`s > 0`, any `p, p' ∈ A` and `q ∈ B` satisfy `‖p - p'‖ ≤ (2 / s) * ‖p - q‖`. -/
theorem IsWellSeparated.dist_le_two_div {d : ℕ} {s : ℝ} (hs : 0 < s)
    {A B : Finset (Point d)} (hws : IsWellSeparated s A B)
    {p p' q : Point d} (hp : p ∈ A) (hp' : p' ∈ A) (hq : q ∈ B) :
    dist p p' ≤ (2 / s) * dist p q := by
  rcases hws with ⟨c₁, c₂, ρ, hρ, hA, hB, hsep⟩
  have hpp' : dist p p' ≤ 2 * ρ := by
    calc dist p p' ≤ dist p c₁ + dist c₁ p' := dist_triangle p c₁ p'
      _ = dist p c₁ + dist p' c₁ := by rw [dist_comm c₁ p']
      _ ≤ ρ + ρ := add_le_add (hA p hp) (hA p' hp')
      _ = 2 * ρ := by ring
  have hpq : s * ρ ≤ dist p q := by
    have htri : dist c₁ c₂ ≤ dist c₁ p + dist p q + dist q c₂ := by
      calc dist c₁ c₂ ≤ dist c₁ q + dist q c₂ := dist_triangle _ _ _
        _ ≤ dist c₁ p + dist p q + dist q c₂ := by linarith [dist_triangle c₁ p q]
    rw [dist_comm c₁ p] at htri
    have := hA p hp
    have := hB q hq
    linarith
  have hmul : s * dist p p' ≤ 2 * dist p q := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith

/-- Strict inequality from Equation `(1)` when `s > 2` (`main.tex:436`). -/
theorem IsWellSeparated.dist_lt_of_two_lt {d : ℕ} {s : ℝ} (hs : 2 < s)
    {A B : Finset (Point d)} (hws : IsWellSeparated s A B)
    {p p' q : Point d} (hp : p ∈ A) (hp' : p' ∈ A) (hq : q ∈ B) (hpq : p ≠ q) :
    dist p p' < dist p q := by
  have hs0 : 0 < s := by linarith
  have hle := hws.dist_le_two_div hs0 hp hp' hq
  have hpos : 0 < dist p q := dist_pos.mpr hpq
  have hfrac : 2 / s < 1 := (div_lt_one hs0).mpr hs
  calc dist p p' ≤ (2 / s) * dist p q := hle
    _ < 1 * dist p q := mul_lt_mul_of_pos_right hfrac hpos
    _ = dist p q := one_mul _

/-- A well-separated pair decomposition (WSPD) for `S ⊆ ℝ^d` with separation ratio `s`
(`main.tex:422-430`). -/
structure WSPD {d : ℕ} (S : Finset (Point d)) (s : ℝ) where
  /-- The finite sequence of pairs `(A_i, B_i)` in the decomposition. -/
  pairs : List (Finset (Point d) × Finset (Point d))
  /-- Condition 1a: each `A_i ⊆ S`. -/
  left_subset : ∀ ab ∈ pairs, ab.1 ⊆ S
  /-- Condition 1b: each `B_i ⊆ S`. -/
  right_subset : ∀ ab ∈ pairs, ab.2 ⊆ S
  /-- Condition 2: each pair `(A_i, B_i)` is `s`-well-separated. -/
  well_separated : ∀ ab ∈ pairs, IsWellSeparated s ab.1 ab.2
  /-- Condition 3: every unordered pair of distinct points in `S` is covered by a unique index. -/
  covers_unique : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    ∃! i : Fin pairs.length,
      (p ∈ (pairs.get i).1 ∧ q ∈ (pairs.get i).2) ∨
      (p ∈ (pairs.get i).2 ∧ q ∈ (pairs.get i).1)

/-! ### Packing sparsity lemma (Lemma `obs:constant-points`, `main.tex:943-951`) -/

/-- **Lemma `obs:constant-points`** (`main.tex:943-951`):
Let `r > 0`, and let `X ⊆ ℝ^d` (`d ≥ 1`) be a finite set of points contained in an
`r × 2r × ⋯ × 2r` axis-aligned box `B`. If every pair of distinct points in `X` has Euclidean
distance at least `r`, then `|X| ≤ 2^(d - 1) * c^d`, where `c = 1 + ⌈√d⌉`. -/
theorem card_le_packing_box {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (origin : Point d) (X : Finset (Point d))
    (hBox : ∀ p ∈ X,
      origin ⟨0, hd⟩ ≤ p ⟨0, hd⟩ ∧ p ⟨0, hd⟩ ≤ origin ⟨0, hd⟩ + r ∧
      ∀ j : Fin d, j.val ≠ 0 → origin j ≤ p j ∧ p j ≤ origin j + 2 * r)
    (hSep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → r ≤ dist p q) :
    X.card ≤ 2 ^ (d - 1) * (1 + Nat.ceil (Real.sqrt d)) ^ d := by
  classical
  set c : ℕ := 1 + Nat.ceil (Real.sqrt d)
  have hc_pos : 0 < c := by dsimp [c]; omega
  have hc_gt : Real.sqrt d < (c : ℝ) := by
    have hle : Real.sqrt d ≤ (Nat.ceil (Real.sqrt d) : ℝ) := Nat.le_ceil _
    have hc_eq : (c : ℝ) = 1 + (Nat.ceil (Real.sqrt d) : ℝ) := by push_cast [c]; rfl
    linarith
  have hd_lt_c2 : (d : ℝ) < (c : ℝ) ^ 2 := by
    have hsq : Real.sqrt d ^ 2 < (c : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hc_gt (Real.sqrt_nonneg _) (by norm_num)
    rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
  let bound (j : Fin d) : ℕ := if j.val = 0 then c else 2 * c
  have hbound_pos : ∀ j : Fin d, 0 < bound j := fun j ↦ by
    dsimp [bound]; split_ifs <;> omega
  let cell (p : Point d) (j : Fin d) : Fin (bound j) :=
    ⟨min (bound j - 1) (Nat.floor ((p j - origin j) * (c : ℝ) / r)), by
      have := hbound_pos j; omega⟩
  have hcell_dist : ∀ p ∈ X, ∀ q ∈ X, cell p = cell q →
      ∀ j : Fin d, |p j - q j| ≤ r / (c : ℝ) := by
    intro p hp q hq hcell j
    have hcj : (cell p j).val = (cell q j).val := congrArg (fun f ↦ (f j).val) hcell
    set k := (cell p j).val
    have hcoord_band : ∀ u ∈ X, (cell u j).val = k →
        (k : ℝ) * (r / (c : ℝ)) ≤ u j - origin j ∧
        u j - origin j ≤ ((k : ℝ) + 1) * (r / (c : ℝ)) := by
      intro u hu huk
      have hnonneg : 0 ≤ u j - origin j := by
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj
          subst hj0
          linarith [(hBox u hu).1]
        · linarith [((hBox u hu).2.2 j hj).1]
      have hupper : u j - origin j ≤ (bound j : ℝ) * (r / (c : ℝ)) := by
        have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj
          subst hj0
          have h1 : u ⟨0, hd⟩ - origin ⟨0, hd⟩ ≤ r := by linarith [(hBox u hu).2.1]
          have hb : (bound ⟨0, hd⟩ : ℝ) * (r / (c : ℝ)) = r := by
            simp [bound, mul_div_cancel₀ _ hc_ne]
          linarith
        · have h1 : u j - origin j ≤ 2 * r := by linarith [((hBox u hu).2.2 j hj).2]
          have hb : (bound j : ℝ) * (r / (c : ℝ)) = 2 * r := by
            simp only [bound, ite_eq_right hj, Nat.cast_mul, Nat.cast_ofNat]
            field_simp [hc_ne]
          linarith
      have hscaled_nonneg : 0 ≤ (u j - origin j) * (c : ℝ) / r := by positivity
      set fl := Nat.floor ((u j - origin j) * (c : ℝ) / r)
      have hmin_eq : min (bound j - 1) fl = k := huk
      have hfl_ge : k ≤ fl := by rw [← hmin_eq]; exact min_le_right _ _
      have h1 : (k : ℝ) * (r / (c : ℝ)) ≤ u j - origin j := by
        have hfl_le : (fl : ℝ) ≤ (u j - origin j) * (c : ℝ) / r := Nat.floor_le hscaled_nonneg
        have hk_le : (k : ℝ) ≤ (u j - origin j) * (c : ℝ) / r :=
          le_trans (Nat.cast_le.mpr hfl_ge) hfl_le
        have hc_posR : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
        rw [le_div_iff₀ hr] at hk_le
        rw [mul_div_assoc', div_le_iff₀ hc_posR]
        linarith
      have h2 : u j - origin j ≤ ((k : ℝ) + 1) * (r / (c : ℝ)) := by
        by_cases hlt : fl < bound j - 1
        · have hkeq : k = fl := by rw [← hmin_eq]; omega
          rw [hkeq]
          have hfl_lt : (u j - origin j) * (c : ℝ) / r < (fl : ℝ) + 1 := Nat.lt_floor_add_one _
          have hc_posR : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
          rw [div_lt_iff₀ hr] at hfl_lt
          rw [mul_div_assoc', le_div_iff₀ hc_posR]
          linarith
        · have hkeq : k = bound j - 1 := by rw [← hmin_eq]; omega
          have hk1 : ((k : ℝ) + 1) = (bound j : ℝ) := by
            rw [hkeq]
            have hbp := hbound_pos j
            rw [Nat.cast_sub hbp, Nat.cast_one]
            ring
          rw [hk1]
          exact hupper
      exact ⟨h1, h2⟩
    have hpB := hcoord_band p hp rfl
    have hqB := hcoord_band q hq hcj.symm
    rw [abs_le]
    constructor <;> linarith
  have hinj : Set.InjOn cell X := by
    intro p hp q hq hcell
    by_contra hpq
    have hsep := hSep p hp q hq hpq
    have hdist_sq : dist p q ^ 2 ≤ (d : ℝ) * (r / (c : ℝ)) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
      calc
        ∑ j : Fin d, dist (p j) (q j) ^ 2
          ≤ ∑ _j : Fin d, (r / (c : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            rw [Real.dist_eq, sq_abs]
            have hle := hcell_dist p hp q hq hcell j
            nlinarith [abs_nonneg (p j - q j), sq_abs (p j - q j)]
        _ = (d : ℝ) * (r / (c : ℝ)) ^ 2 := by simp
    have hr2_le : r ^ 2 ≤ dist p q ^ 2 := pow_le_pow_left₀ (le_of_lt hr) hsep 2
    have hlt_r2 : (d : ℝ) * (r / (c : ℝ)) ^ 2 < r ^ 2 := by
      have hc2_pos : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
      have hr2_pos : (0 : ℝ) < r ^ 2 := by positivity
      rw [div_pow, mul_div_assoc', div_lt_iff₀ hc2_pos]
      nlinarith
    linarith
  calc
    X.card = (X.image cell).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (∀ j : Fin d, Fin (bound j)) := Finset.card_le_univ _
    _ = ∏ j : Fin d, bound j := by simp [Fintype.card_pi]
    _ = 2 ^ (d - 1) * c ^ d := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
        have h0 : bound ⟨0, hd⟩ = c := by simp [bound]
        have hrest : ∏ j ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), bound j = (2 * c) ^ (d - 1) := by
          have hconst : ∀ j ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), bound j = 2 * c := by
            intro j hj
            have hj0 : j.val ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0')
            simp [bound, hj0]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ _), Finset.card_fin]
        rw [h0, hrest, mul_pow]
        have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
        calc c * (2 ^ (d - 1) * c ^ (d - 1)) = 2 ^ (d - 1) * (c ^ (d - 1) * c) := by ring
          _ = 2 ^ (d - 1) * c ^ (d - 1 + 1) := by rw [pow_succ]
          _ = 2 ^ (d - 1) * c ^ d := by rw [hd1]

end Papers.arxiv_2502_17600
