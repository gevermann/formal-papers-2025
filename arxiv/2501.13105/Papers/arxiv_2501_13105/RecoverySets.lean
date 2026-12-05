module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, V. Lalitha, "On
   the Service Rate Region of Reed-Muller Codes", arXiv:2501.13105,
   https://arxiv.org/abs/2501.13105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ServiceRate.Region
public import Papers.arxiv_2501_13105.Ordering

/-!
# Binary Reed–Muller Recovery Flats, Size Bounds, and Reed Decoding Partition

Formalization of Section IV (Properties of Recovery Sets in Reed–Muller Codes, up to
`thm:RecoverySetSize`) and `thm:ReedDecoding` of `RM-TIT.tex`,
together with an explicit counterexample and repair for the $\ell = r$ equality claim in
`thm:RecoverySetSize`.

## Main declarations

* `Papers.arxiv_2501_13105.rmRecoveryFlat`, `Papers.arxiv_2501_13105.rmSmallestSubmodule`,
  `Papers.arxiv_2501_13105.rmSmallestRecoverySet`: canonical $\ell$-dimensional recovery flat,
  linear direction submodule, and column-index recovery set $S$ of size $2^\ell$ for message
  symbol $j$, with `_def`, `@[simp, grind =]` membership characterizations,
  `Papers.arxiv_2501_13105.finrank_rmSmallestSubmodule`,
  `Papers.arxiv_2501_13105.card_rmSmallestRecoverySet`, and
  `Papers.arxiv_2501_13105.rmPointEquiv_image_rmSmallestRecoverySet`.
* `Papers.arxiv_2501_13105.ncard_coordOneFlat_inter_rmRecoveryFlat_eq_one`,
  `Papers.arxiv_2501_13105.ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_card_eq_ne`,
  `Papers.arxiv_2501_13105.ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_lt_card`,
  `Papers.arxiv_2501_13105.even_ncard_coordOneFlat_inter_rmRecoveryFlat_of_card_lt`: coordinate-flat
  intersection cardinalities and parity relations for `rmRecoveryFlat`.
* `Papers.arxiv_2501_13105.sum_col_rmSmallestRecoverySet`,
  `Papers.arxiv_2501_13105.rmSmallestRecoverySet_isRecoverySet`,
  `Papers.arxiv_2501_13105.rmSmallestRecoverySet_properties`,
  `Papers.arxiv_2501_13105.rmRecoverySet_exists`: unconditional existence and geometric
  characterization of the canonical $2^\ell$-element recovery set for every $r, m \in \mathbb{N}$
  and $j : \mathrm{Fin}\,(\mathrm{rmDim}\ r\ m)$.
* `Papers.arxiv_2501_13105.symmDiff_card_ge_of_sum_col_eq_ne`,
  `Papers.arxiv_2501_13105.rmSmallestRecoverySet_isMinimalRecoverySet`,
  `Papers.arxiv_2501_13105.recoverySet_card_bounds_lt_order`,
  `Papers.arxiv_2501_13105.recoverySet_card_ge_two_pow_of_order_eq`: dual-code minimum-weight
  symmetric-difference bounds, minimality of `rmSmallestRecoverySet`, uniqueness below $2^r$ and
  outside-element lower bound $2^{r+1} - 2^\ell \le |R \setminus S|$ for $\ell < r$, and the
  repaired $\ell = r$ lower bound $2^r \le |R|$.
* `Papers.arxiv_2501_13105.erratum_thm_RecoverySetSize_rmOneThree_ne`: explicit disproof of the
  $\ell = r$ equality claim in Theorem 5 via the minimal recovery set $R = \{1, 2, 4, 6\}$ of
  size $4 \ne 2^1$ for $j = 3$ in $\mathrm{RM}(1, 3)$.
* `Papers.arxiv_2501_13105.rmRecoveryCosetFlat`, `Papers.arxiv_2501_13105.rmRecoveryCoset`,
  `Papers.arxiv_2501_13105.reedDecoding_partition`: quotient-indexed coset partition of
  $\mathrm{Fin}\,(2^m)$ into $2^{m - r}$ pairwise disjoint minimal recovery sets of size $2^r$ for
  every order-$r$ message symbol when $r + 1 \le m$.

## Source correspondence

* `RM-TIT.tex` (Section IV):
  - Theorem 3: `Papers.arxiv_2501_13105.rmRecoveryCosetFlat`,
    `Papers.arxiv_2501_13105.rmRecoveryCoset`, `Papers.arxiv_2501_13105.reedDecoding_partition`.
  - Theorem 4: `Papers.arxiv_2501_13105.rmRecoveryFlat`,
    `Papers.arxiv_2501_13105.rmSmallestSubmodule`, `Papers.arxiv_2501_13105.rmSmallestRecoverySet`,
    `Papers.arxiv_2501_13105.sum_col_rmSmallestRecoverySet`,
    `Papers.arxiv_2501_13105.rmSmallestRecoverySet_properties`,
    `Papers.arxiv_2501_13105.rmRecoverySet_exists`.
  - Lemma 3: `Papers.arxiv_2501_13105.ncard_coordOneFlat_inter_rmRecoveryFlat_eq_one`,
    `Papers.arxiv_2501_13105.dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_one`.
  - Lemma 4: `ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_card_eq_ne`,
    `dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_zero_of_card_eq_ne`.
  - Lemma 5 and parity observation:
    `Papers.arxiv_2501_13105.ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_lt_card`,
    `Papers.arxiv_2501_13105.even_ncard_coordOneFlat_inter_rmRecoveryFlat_of_card_lt`.
  - Theorem 5 and Remark 2: `Papers.arxiv_2501_13105.symmDiff_card_ge_of_sum_col_eq_ne`,
    `Papers.arxiv_2501_13105.rmSmallestRecoverySet_isMinimalRecoverySet`,
    `Papers.arxiv_2501_13105.recoverySet_card_bounds_lt_order`,
    `Papers.arxiv_2501_13105.recoverySet_card_ge_two_pow_of_order_eq`,
    `Papers.arxiv_2501_13105.erratum_thm_RecoverySetSize_rmOneThree_ne`.

## Formalization notes

* Theorem 5 (`RM-TIT.tex`, Section IV; restated in Remark 2) asserts that when $\ell = r$, the
  canonical set $S$ of size $2^r$ matches the size of *all* other recovery sets for $a_{\sigma^r}$.
  In fact $2^r$ is only a lower bound (`recoverySet_card_ge_two_pow_of_order_eq`):
  in $\mathrm{RM}(1, 3)$ ($r = 1, m = 3$, satisfying $r + 1 \le m$), the message symbol $j = 3$
  ($\ell = 1$) admits the minimal recovery set $R = \{1, 2, 4, 6\}$ of cardinality $4 \ne 2^1$
  (`Papers.arxiv_2501_13105.erratum_thm_RecoverySetSize_rmOneThree_ne`).
-/

@[expose] public section

open Finset Matrix Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2501_13105

/-! ### 1. Canonical recovery flat, direction submodule, and smallest recovery set -/

section CanonicalRecoverySet

/-- The canonical affine subspace in `Fin m → ZMod 2` for message symbol `j : Fin (rmDim r m)`,
consisting of all points vanishing on coordinates outside `(rmRowSubset r m j).1`. -/
noncomputable def rmRecoveryFlat (r m : ℕ) (j : Fin (rmDim r m)) :
    AffineSubspace (ZMod 2) (Fin m → ZMod 2) :=
  coordZeroFlat (Finset.univ \ (rmRowSubset r m j).1)

/-- Definitional unfolding of `Papers.arxiv_2501_13105.rmRecoveryFlat`. -/
theorem rmRecoveryFlat_def (r m : ℕ) (j : Fin (rmDim r m)) :
    rmRecoveryFlat r m j = coordZeroFlat (Finset.univ \ (rmRowSubset r m j).1) := (rfl)

/-- Membership in `rmRecoveryFlat r m j`: every coordinate outside `(rmRowSubset r m j).1` is
zero. -/
@[simp, grind =]
theorem mem_rmRecoveryFlat_iff {r m : ℕ} {j : Fin (rmDim r m)} {x : Fin m → ZMod 2} :
    x ∈ rmRecoveryFlat r m j ↔ ∀ k : Fin m, k ∉ (rmRowSubset r m j).1 → x k = 0 := by
  rw [rmRecoveryFlat_def, mem_coordZeroFlat_iff]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]

/-- Coercion of `rmRecoveryFlat r m j` to a set of points in `Fin m → ZMod 2`. -/
theorem coe_rmRecoveryFlat (r m : ℕ) (j : Fin (rmDim r m)) :
    (rmRecoveryFlat r m j : Set (Fin m → ZMod 2)) =
      {x : Fin m → ZMod 2 | ∀ k : Fin m, k ∉ (rmRowSubset r m j).1 → x k = 0} := by
  ext x; exact mem_rmRecoveryFlat_iff

/-- The origin `0 : Fin m → ZMod 2` lies in `rmRecoveryFlat r m j`. -/
theorem zero_mem_rmRecoveryFlat (r m : ℕ) (j : Fin (rmDim r m)) :
    (0 : Fin m → ZMod 2) ∈ rmRecoveryFlat r m j := mem_rmRecoveryFlat_iff.mpr fun _ _ ↦ rfl

/-- `rmRecoveryFlat r m j` is nonempty. -/
theorem rmRecoveryFlat_nonempty (r m : ℕ) (j : Fin (rmDim r m)) :
    (rmRecoveryFlat r m j : Set (Fin m → ZMod 2)).Nonempty := ⟨0, zero_mem_rmRecoveryFlat r m j⟩

/-- The canonical linear subspace `(rmRecoveryFlat r m j).direction` in `Fin m → ZMod 2` for
message symbol `j : Fin (rmDim r m)`. -/
noncomputable def rmSmallestSubmodule (r m : ℕ) (j : Fin (rmDim r m)) :
    Submodule (ZMod 2) (Fin m → ZMod 2) := (rmRecoveryFlat r m j).direction

/-- Definitional unfolding of `Papers.arxiv_2501_13105.rmSmallestSubmodule`. -/
theorem rmSmallestSubmodule_def (r m : ℕ) (j : Fin (rmDim r m)) :
    rmSmallestSubmodule r m j = (rmRecoveryFlat r m j).direction := (rfl)

/-- Membership in `rmSmallestSubmodule r m j`: every coordinate outside `(rmRowSubset r m j).1` is
zero. -/
@[simp, grind =]
theorem mem_rmSmallestSubmodule_iff {r m : ℕ} {j : Fin (rmDim r m)} {v : Fin m → ZMod 2} :
    v ∈ rmSmallestSubmodule r m j ↔ ∀ k : Fin m, k ∉ (rmRowSubset r m j).1 → v k = 0 := by
  rw [rmSmallestSubmodule_def,
    ← AffineSubspace.vadd_mem_iff_mem_direction _ (zero_mem_rmRecoveryFlat r m j),
    vadd_eq_add, add_zero, mem_rmRecoveryFlat_iff]

/-- As sets of points in `Fin m → ZMod 2`, `rmRecoveryFlat r m j` and `rmSmallestSubmodule r m j`
coincide. -/
theorem coe_rmRecoveryFlat_eq_coe_rmSmallestSubmodule (r m : ℕ) (j : Fin (rmDim r m)) :
    (rmRecoveryFlat r m j : Set (Fin m → ZMod 2)) =
      (rmSmallestSubmodule r m j : Set (Fin m → ZMod 2)) := by
  ext x; rw [SetLike.mem_coe, SetLike.mem_coe, mem_rmRecoveryFlat_iff, mem_rmSmallestSubmodule_iff]

/-- The vector-space dimension of `rmSmallestSubmodule r m j` equals `rmObjectOrder r m j`. -/
theorem finrank_rmSmallestSubmodule (r m : ℕ) (j : Fin (rmDim r m)) :
    Module.finrank (ZMod 2) (rmSmallestSubmodule r m j) = rmObjectOrder r m j := by
  rw [rmSmallestSubmodule_def, rmRecoveryFlat_def, finrank_direction_coordZeroFlat,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    ← rmObjectOrder_def]
  have hle : rmObjectOrder r m j ≤ m := rmObjectOrder_le_dim r m j; omega

/-- The canonical column-index recovery set in `Fin (2 ^ m)` for message symbol
`j : Fin (rmDim r m)`, consisting of all columns corresponding to points of `rmRecoveryFlat r m j`.
-/
noncomputable def rmSmallestRecoverySet (r m : ℕ) (j : Fin (rmDim r m)) :
    Finset (Fin (2 ^ m)) :=
  rmColsOfSet ((rmRecoveryFlat r m j : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
    Set (Fin m → ZMod 2))

/-- Definitional unfolding of `Papers.arxiv_2501_13105.rmSmallestRecoverySet`. -/
theorem rmSmallestRecoverySet_def (r m : ℕ) (j : Fin (rmDim r m)) :
    rmSmallestRecoverySet r m j =
      rmColsOfSet ((rmRecoveryFlat r m j : AffineSubspace (ZMod 2) (Fin m → ZMod 2)) :
        Set (Fin m → ZMod 2)) := (rfl)

/-- Membership in `rmSmallestRecoverySet r m j` expressed directly via coordinates of
`rmPointEquiv m p`. -/
@[simp, grind =]
theorem mem_rmSmallestRecoverySet_iff {r m : ℕ} {j : Fin (rmDim r m)} {p : Fin (2 ^ m)} :
    p ∈ rmSmallestRecoverySet r m j ↔
      ∀ k : Fin m, k ∉ (rmRowSubset r m j).1 → rmPointEquiv m p k = 0 := by
  rw [rmSmallestRecoverySet_def, mem_rmColsOfSet_iff, SetLike.mem_coe, mem_rmRecoveryFlat_iff]

/-- Membership in `rmSmallestRecoverySet r m j` is equivalent to `rmPointEquiv m p` lying in
`rmRecoveryFlat r m j`. -/
theorem mem_rmSmallestRecoverySet_iff_mem_rmRecoveryFlat {r m : ℕ} {j : Fin (rmDim r m)}
    {p : Fin (2 ^ m)} :
    p ∈ rmSmallestRecoverySet r m j ↔ rmPointEquiv m p ∈ rmRecoveryFlat r m j := by
  rw [mem_rmSmallestRecoverySet_iff, mem_rmRecoveryFlat_iff]

/-- Column index `0` always belongs to `rmSmallestRecoverySet r m j`. -/
theorem zero_mem_rmSmallestRecoverySet (r m : ℕ) (j : Fin (rmDim r m)) :
    (0 : Fin (2 ^ m)) ∈ rmSmallestRecoverySet r m j := by
  rw [mem_rmSmallestRecoverySet_iff]; intro k _; simp [rmPointEquiv_apply]

/-- `rmSmallestRecoverySet r m j` is nonempty. -/
theorem rmSmallestRecoverySet_nonempty (r m : ℕ) (j : Fin (rmDim r m)) :
    (rmSmallestRecoverySet r m j).Nonempty := ⟨0, zero_mem_rmSmallestRecoverySet r m j⟩

/-- The image of `rmSmallestRecoverySet r m j` under `rmPointEquiv m` is the linear subspace
`rmSmallestSubmodule r m j`. -/
theorem rmPointEquiv_image_rmSmallestRecoverySet (r m : ℕ) (j : Fin (rmDim r m)) :
    rmPointEquiv m '' (rmSmallestRecoverySet r m j : Set (Fin (2 ^ m))) =
      (rmSmallestSubmodule r m j : Set (Fin m → ZMod 2)) := by
  rw [rmSmallestRecoverySet_def, rmPointEquiv_image_rmColsOfSet,
    coe_rmRecoveryFlat_eq_coe_rmSmallestSubmodule]

/-- Cardinality of `rmSmallestRecoverySet r m j` is `2 ^ rmObjectOrder r m j`. -/
theorem card_rmSmallestRecoverySet (r m : ℕ) (j : Fin (rmDim r m)) :
    #(rmSmallestRecoverySet r m j) = 2 ^ rmObjectOrder r m j := by
  rw [rmSmallestRecoverySet_def, card_rmColsOfSet,
    ncard_affineSubspace_eq_pow_finrank_direction (rmRecoveryFlat_nonempty r m j),
    ← rmSmallestSubmodule_def, finrank_rmSmallestSubmodule]

/-- For `ℓ ≤ r` and `ℓ ≤ m`, at the last index `j_last` of order `ℓ` (whose subset is
`{k | k.1 < ℓ}`), `rmSmallestRecoverySet r m j_last` consists of the initial block
`{p : Fin (2 ^ m) | p.1 < 2 ^ ℓ}`. -/
theorem rmSmallestRecoverySet_last_of_le {r m ℓ : ℕ} (hℓr : ℓ ≤ r) (hℓm : ℓ ≤ m) :
    rmSmallestRecoverySet r m ⟨rmOrderEnd m ℓ - 1,
        Nat.lt_of_lt_of_le (Nat.sub_lt (rmOrderEnd_pos m ℓ) Nat.one_pos)
          (rmOrderEnd_le_rmDim hℓr)⟩ =
      Finset.univ.filter fun p : Fin (2 ^ m) ↦ p.1 < 2 ^ ℓ := by
  rw [rmSmallestRecoverySet_def, rmRecoveryFlat_def, rmRowSubset_last_of_le hℓr hℓm]
  have hsdiff : Finset.univ \ (Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ) =
      Finset.univ.filter fun k : Fin m ↦ ℓ ≤ k.1 := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_lt]
  rw [hsdiff, rmColsOfSet_coordZeroFlat_lt hℓm]

end CanonicalRecoverySet

/-! ### 2. Supporting coordinate-flat intersection lemmas -/

section FlatIntersections

private lemma coordOneFlat_inter_rmRecoveryFlat_eq_empty_of_not_subset {r m : ℕ}
    {i j : Fin (rmDim r m)} (hnot : ¬ (rmRowSubset r m i).1 ⊆ (rmRowSubset r m j).1) :
    (coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ∩ rmRecoveryFlat r m j = ∅ := by
  rw [Finset.not_subset] at hnot
  rcases hnot with ⟨k, hki, hkj⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxi, hxj⟩
  rw [SetLike.mem_coe, mem_coordOneFlat_iff] at hxi
  rw [SetLike.mem_coe, mem_rmRecoveryFlat_iff] at hxj
  exact one_ne_zero ((hxi k hki).symm.trans (hxj k hkj))

private lemma dotProduct_flatIndicator_eq_zero_of_inter_empty {m : ℕ}
    {A B : Set (Fin m → ZMod 2)} (hemp : A ∩ B = ∅) :
    flatIndicator (ZMod 2) A ⬝ᵥ flatIndicator (ZMod 2) B = 0 := by
  rw [dotProduct_flatIndicator, hemp, Set.ncard_empty, Nat.cast_zero]

/-- Unique intersection (`ncard = 1`) of `coordOneFlat (rmRowSubset r m j).1` with
`rmRecoveryFlat r m j`. -/
theorem ncard_coordOneFlat_inter_rmRecoveryFlat_eq_one (r m : ℕ) (j : Fin (rmDim r m)) :
    ((coordOneFlat (rmRowSubset r m j).1 : Set (Fin m → ZMod 2)) ∩
      rmRecoveryFlat r m j).ncard = 1 := by
  rw [rmRecoveryFlat_def, ncard_coordOneFlat_inter_coordZeroFlat,
    ite_eq_left disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.sub_self, pow_zero]

/-- Over `ZMod 2`, the dot product of the indicators of `coordOneFlat (rmRowSubset r m j).1` and
`rmRecoveryFlat r m j` equals `1`. -/
theorem dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_one (r m : ℕ)
    (j : Fin (rmDim r m)) :
    flatIndicator (ZMod 2) (coordOneFlat (rmRowSubset r m j).1 : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (rmRecoveryFlat r m j : Set (Fin m → ZMod 2)) = 1 := by
  rw [dotProduct_flatIndicator, ncard_coordOneFlat_inter_rmRecoveryFlat_eq_one, Nat.cast_one]

/-- When `#(rmRowSubset r m i).1 = #(rmRowSubset r m j).1` and `i ≠ j`, the flats
`coordOneFlat (rmRowSubset r m i).1` and `rmRecoveryFlat r m j` are disjoint. -/
theorem coordOneFlat_inter_rmRecoveryFlat_eq_empty_of_card_eq_ne {r m : ℕ}
    {i j : Fin (rmDim r m)} (hcard : #(rmRowSubset r m i).1 = #(rmRowSubset r m j).1)
    (hne : i ≠ j) :
    (coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ∩ rmRecoveryFlat r m j = ∅ := by
  refine coordOneFlat_inter_rmRecoveryFlat_eq_empty_of_not_subset fun hsub ↦ hne ?_
  exact (rmRowSubset r m).injective (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.ge))

/-- Same-order distinct-index intersection cardinality is `0`. -/
theorem ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_card_eq_ne {r m : ℕ}
    {i j : Fin (rmDim r m)} (hcard : #(rmRowSubset r m i).1 = #(rmRowSubset r m j).1)
    (hne : i ≠ j) :
    ((coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ∩
      rmRecoveryFlat r m j).ncard = 0 := by
  rw [coordOneFlat_inter_rmRecoveryFlat_eq_empty_of_card_eq_ne hcard hne, Set.ncard_empty]

/-- Over `ZMod 2`, the dot product of the indicators of `coordOneFlat (rmRowSubset r m i).1` and
`rmRecoveryFlat r m j` vanishes when `#(rmRowSubset r m i).1 = #(rmRowSubset r m j).1` and
`i ≠ j`. -/
theorem dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_zero_of_card_eq_ne {r m : ℕ}
    {i j : Fin (rmDim r m)} (hcard : #(rmRowSubset r m i).1 = #(rmRowSubset r m j).1)
    (hne : i ≠ j) :
    flatIndicator (ZMod 2) (coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (rmRecoveryFlat r m j : Set (Fin m → ZMod 2)) = 0 :=
  dotProduct_flatIndicator_eq_zero_of_inter_empty
    (coordOneFlat_inter_rmRecoveryFlat_eq_empty_of_card_eq_ne hcard hne)

/-- When `#(rmRowSubset r m j).1 < #(rmRowSubset r m i).1`, the flats
`coordOneFlat (rmRowSubset r m i).1` and `rmRecoveryFlat r m j` are disjoint. -/
theorem coordOneFlat_inter_rmRecoveryFlat_eq_empty_of_lt_card {r m : ℕ}
    {i j : Fin (rmDim r m)} (hlt : #(rmRowSubset r m j).1 < #(rmRowSubset r m i).1) :
    (coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ∩ rmRecoveryFlat r m j = ∅ :=
  coordOneFlat_inter_rmRecoveryFlat_eq_empty_of_not_subset fun hsub ↦ by
    have hle : #(rmRowSubset r m i).1 ≤ #(rmRowSubset r m j).1 := Finset.card_le_card hsub; omega

/-- Higher-order `coordOneFlat` meets `rmRecoveryFlat` in `0` points. -/
theorem ncard_coordOneFlat_inter_rmRecoveryFlat_eq_zero_of_lt_card {r m : ℕ}
    {i j : Fin (rmDim r m)} (hlt : #(rmRowSubset r m j).1 < #(rmRowSubset r m i).1) :
    ((coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ∩
      rmRecoveryFlat r m j).ncard = 0 := by
  rw [coordOneFlat_inter_rmRecoveryFlat_eq_empty_of_lt_card hlt, Set.ncard_empty]

/-- Over `ZMod 2`, the dot product of the indicators of `coordOneFlat (rmRowSubset r m i).1` and
`rmRecoveryFlat r m j` vanishes when `#(rmRowSubset r m j).1 < #(rmRowSubset r m i).1`. -/
theorem dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_zero_of_lt_card {r m : ℕ}
    {i j : Fin (rmDim r m)} (hlt : #(rmRowSubset r m j).1 < #(rmRowSubset r m i).1) :
    flatIndicator (ZMod 2) (coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (rmRecoveryFlat r m j : Set (Fin m → ZMod 2)) = 0 :=
  dotProduct_flatIndicator_eq_zero_of_inter_empty
    (coordOneFlat_inter_rmRecoveryFlat_eq_empty_of_lt_card hlt)

/-- Parity observation: when `#(rmRowSubset r m i).1 < #(rmRowSubset r m j).1`, the intersection
`coordOneFlat (rmRowSubset r m i).1 ∩ rmRecoveryFlat r m j` has even cardinality. -/
theorem even_ncard_coordOneFlat_inter_rmRecoveryFlat_of_card_lt {r m : ℕ}
    {i j : Fin (rmDim r m)} (hlt : #(rmRowSubset r m i).1 < #(rmRowSubset r m j).1) :
    Even ((coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ∩
      rmRecoveryFlat r m j).ncard := by
  rw [rmRecoveryFlat_def, ncard_coordOneFlat_inter_coordZeroFlat]
  split_ifs with hdisj
  · have hle_u := Finset.card_union_le (rmRowSubset r m i).1 (Finset.univ \ (rmRowSubset r m j).1)
    have hsdiff : #(Finset.univ \ (rmRowSubset r m j).1) = m - #(rmRowSubset r m j).1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hj_le : #(rmRowSubset r m j).1 ≤ m := by
      simpa using Finset.card_le_univ (rmRowSubset r m j).1
    have hpos : 1 ≤ m - #((rmRowSubset r m i).1 ∪ (Finset.univ \ (rmRowSubset r m j).1)) := by omega
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  · exact Even.zero

/-- Over `ZMod 2`, the dot product of the indicators of `coordOneFlat (rmRowSubset r m i).1` and
`rmRecoveryFlat r m j` vanishes when `#(rmRowSubset r m i).1 < #(rmRowSubset r m j).1`. -/
theorem dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_zero_of_card_lt {r m : ℕ}
    {i j : Fin (rmDim r m)} (hlt : #(rmRowSubset r m i).1 < #(rmRowSubset r m j).1) :
    flatIndicator (ZMod 2) (coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (rmRecoveryFlat r m j : Set (Fin m → ZMod 2)) = 0 := by
  rw [dotProduct_flatIndicator, ZMod.natCast_eq_zero_iff_even]
  exact even_ncard_coordOneFlat_inter_rmRecoveryFlat_of_card_lt hlt

end FlatIntersections

/-! ### 3. Unconditional canonical recovery set theorem (`thm:RecoverySet`) -/

section RecoverySetTheorem

/-- The columns of `rmGenMatrix r m` indexed by `rmSmallestRecoverySet r m j` sum to the standard
basis vector `Pi.single j 1`, unconditionally for all `r, m : ℕ` and `j : Fin (rmDim r m)`. -/
theorem sum_col_rmSmallestRecoverySet (r m : ℕ) (j : Fin (rmDim r m)) :
    ∑ p ∈ rmSmallestRecoverySet r m j, (rmGenMatrix r m).col p = Pi.single j 1 := by
  rw [sum_col_rmGenMatrix_eq_piSingle_iff, rmPointEquiv_image_rmSmallestRecoverySet,
    ← coe_rmRecoveryFlat_eq_coe_rmSmallestSubmodule]
  intro i
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    exact dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_one r m i
  · rw [ite_eq_right hij]
    rcases lt_trichotomy #(rmRowSubset r m i).1 #(rmRowSubset r m j).1 with hlt | heq | hgt
    · exact dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_zero_of_card_lt hlt
    · exact dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_zero_of_card_eq_ne heq hij
    · exact dotProduct_flatIndicator_coordOneFlat_rmRecoveryFlat_eq_zero_of_lt_card hgt

/-- `rmSmallestRecoverySet r m j` is a recovery set for message symbol `j` in `rmGenMatrix r m`,
unconditionally for all `r, m : ℕ` and `j : Fin (rmDim r m)`. -/
theorem rmSmallestRecoverySet_isRecoverySet (r m : ℕ) (j : Fin (rmDim r m)) :
    IsRecoverySet (rmGenMatrix r m) j (rmSmallestRecoverySet r m j) :=
  isRecoverySet_of_sum_col_eq (sum_col_rmSmallestRecoverySet r m j)

/-- Complete geometric and algebraic properties of the canonical recovery set
`rmSmallestRecoverySet r m j`, unconditionally for all `r, m : ℕ` and `j : Fin (rmDim r m)`. -/
theorem rmSmallestRecoverySet_properties (r m : ℕ) (j : Fin (rmDim r m)) :
    (0 : Fin (2 ^ m)) ∈ rmSmallestRecoverySet r m j ∧
      #(rmSmallestRecoverySet r m j) = 2 ^ rmObjectOrder r m j ∧
      ∑ p ∈ rmSmallestRecoverySet r m j, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      IsRecoverySet (rmGenMatrix r m) j (rmSmallestRecoverySet r m j) ∧
      rmPointEquiv m '' (rmSmallestRecoverySet r m j : Set (Fin (2 ^ m))) =
        (rmSmallestSubmodule r m j : Set (Fin m → ZMod 2)) ∧
      Module.finrank (ZMod 2) (rmSmallestSubmodule r m j) = rmObjectOrder r m j :=
  ⟨zero_mem_rmSmallestRecoverySet r m j, card_rmSmallestRecoverySet r m j,
    sum_col_rmSmallestRecoverySet r m j, rmSmallestRecoverySet_isRecoverySet r m j,
    rmPointEquiv_image_rmSmallestRecoverySet r m j, finrank_rmSmallestSubmodule r m j⟩

/-- Existence of a canonical recovery set of size `2 ^ rmObjectOrder r m j` containing `0` whose
point image is an `(rmObjectOrder r m j)`-dimensional linear subspace of `Fin m → ZMod 2`,
unconditionally for all `r, m : ℕ` and `j : Fin (rmDim r m)`. -/
theorem rmRecoverySet_exists (r m : ℕ) (j : Fin (rmDim r m)) :
    ∃ S : Finset (Fin (2 ^ m)),
      (0 : Fin (2 ^ m)) ∈ S ∧
      #S = 2 ^ rmObjectOrder r m j ∧
      ∑ p ∈ S, (rmGenMatrix r m).col p = Pi.single j 1 ∧
      IsRecoverySet (rmGenMatrix r m) j S ∧
      ∃ V : Submodule (ZMod 2) (Fin m → ZMod 2),
        Module.finrank (ZMod 2) V = rmObjectOrder r m j ∧
        rmPointEquiv m '' (S : Set (Fin (2 ^ m))) = (V : Set (Fin m → ZMod 2)) :=
  ⟨rmSmallestRecoverySet r m j, zero_mem_rmSmallestRecoverySet r m j,
    card_rmSmallestRecoverySet r m j, sum_col_rmSmallestRecoverySet r m j,
    rmSmallestRecoverySet_isRecoverySet r m j, rmSmallestSubmodule r m j,
    finrank_rmSmallestSubmodule r m j, rmPointEquiv_image_rmSmallestRecoverySet r m j⟩

end RecoverySetTheorem

/-! ### 4. Recovery-set size bounds, minimality, and Formalization Note 1 (Theorem 5) -/

section RecoverySetSizeBounds

/-- For `r + 1 ≤ m`, any column subset `R ≠ rmSmallestRecoverySet r m j` whose columns sum to
`Pi.single j 1` satisfies the dual-code minimum-weight symmetric-difference bound
`2 ^ (r + 1) ≤ #(symmDiff (rmSmallestRecoverySet r m j) R)`, the outside-elements bound
`2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #(R \ rmSmallestRecoverySet r m j)`, the cardinality
bound `2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #R`, and disjointness whenever equality holds. -/
theorem symmDiff_card_ge_of_sum_col_eq_ne {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} {R : Finset (Fin (2 ^ m))}
    (hR : ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1)
    (hne : R ≠ rmSmallestRecoverySet r m j) :
    2 ^ (r + 1) ≤ #(symmDiff (rmSmallestRecoverySet r m j) R) ∧
      2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #(R \ rmSmallestRecoverySet r m j) ∧
      2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #R ∧
      (#R = 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j → Disjoint R (rmSmallestRecoverySet r m j)) := by
  set S := rmSmallestRecoverySet r m j
  have heq : ∑ p ∈ S, (rmGenMatrix r m).col p = ∑ p ∈ R, (rmGenMatrix r m).col p :=
    (sum_col_rmSmallestRecoverySet r m j).trans hR.symm
  have hmem := symmDiff_mem_dual_of_sum_col_eq hrm heq
  have hsd_ne : (symmDiff S R).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hSR : S = R := by
      ext p
      by_contra hneq
      exact Finset.notMem_empty p (hemp ▸ Finset.mem_symmDiff.mpr (by tauto))
    exact hne hSR.symm
  have hc0 : flatIndicator (ZMod 2)
      (rmPointEquiv m '' ((symmDiff S R : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m)))) ≠ 0 := by
    intro hz
    rcases hsd_ne with ⟨p₀, hp₀⟩
    have hval := congrFun hz (rmPointEquiv m p₀)
    have him : rmPointEquiv m p₀ ∈
        rmPointEquiv m '' ((symmDiff S R : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))) :=
      ⟨p₀, Finset.mem_coe.mpr hp₀, rfl⟩
    rw [flatIndicator_of_mem him] at hval
    exact one_ne_zero hval
  have hwt := le_hammingNorm_of_mem_reedMullerCode_zmod_two (r := m - r - 1) (m := m)
    (by omega) hmem hc0
  have hnorm : hammingNorm (flatIndicator (ZMod 2)
      (rmPointEquiv m '' ((symmDiff S R : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m))))) =
      #(symmDiff S R) := by
    rw [hammingNorm_flatIndicator, (rmPointEquiv m).injective.injOn.ncard_image,
      Set.ncard_coe_finset]
  have hpow : m - (m - r - 1) = r + 1 := by omega
  rw [hnorm, hpow] at hwt
  have hdisj_sd : Disjoint (S \ R) (R \ S) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have hsd_card : #(symmDiff S R) = #(S \ R) + #(R \ S) := by
    rw [symmDiff_def, Finset.card_union_of_disjoint hdisj_sd]
  have hS_split : #(S \ R) + #(S ∩ R) = #S := Finset.card_sdiff_add_card_inter S R
  have hR_split : #(R \ S) + #(S ∩ R) = #R := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter R S
  have hS_card : #S = 2 ^ rmObjectOrder r m j := card_rmSmallestRecoverySet r m j
  have hS_le : #S ≤ 2 ^ (r + 1) := hS_card ▸ Nat.pow_le_pow_right (by omega)
    ((rmObjectOrder_le r m j).trans (Nat.le_succ r))
  refine ⟨hwt, by omega, by omega, fun hReq ↦ ?_⟩
  have hinter0 : #(S ∩ R) = 0 := by omega
  rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]; exact Finset.card_eq_zero.mp hinter0

/-- For `r + 1 ≤ m`, `rmSmallestRecoverySet r m j` is a minimal recovery set for symbol `j` in
`rmGenMatrix r m`. -/
theorem rmSmallestRecoverySet_isMinimalRecoverySet {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) :
    IsMinimalRecoverySet (rmGenMatrix r m) j (rmSmallestRecoverySet r m j) := by
  refine ⟨rmSmallestRecoverySet_isRecoverySet r m j, fun R' hss hR' ↦ ?_⟩
  obtain ⟨R'', hsub, hsum⟩ := isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two.mp hR'
  have hss'' : R'' ⊂ rmSmallestRecoverySet r m j := hsub.trans_ssubset hss
  have hlt : #R'' < #(rmSmallestRecoverySet r m j) := Finset.card_lt_card hss''
  have hge := (symmDiff_card_ge_of_sum_col_eq_ne hrm hsum hss''.ne).2.2.1
  have hS_card : #(rmSmallestRecoverySet r m j) = 2 ^ rmObjectOrder r m j :=
    card_rmSmallestRecoverySet r m j
  have hord_pow : 2 ^ rmObjectOrder r m j ≤ 2 ^ r :=
    Nat.pow_le_pow_right (by omega) (rmObjectOrder_le r m j)
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
  omega

/-- For `r + 1 ≤ m` and `rmObjectOrder r m j < r`, any subset `R` whose columns sum to
`Pi.single j 1` and with `#R < 2 ^ r` must equal `rmSmallestRecoverySet r m j`. -/
theorem eq_rmSmallestRecoverySet_of_sum_col_eq_of_card_lt {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hlt : rmObjectOrder r m j < r) {R : Finset (Fin (2 ^ m))}
    (hR : ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1) (hcard : #R < 2 ^ r) :
    R = rmSmallestRecoverySet r m j := by
  by_contra hne
  have hge := (symmDiff_card_ge_of_sum_col_eq_ne hrm hR hne).2.2.1
  have hord_pow : 2 ^ rmObjectOrder r m j < 2 ^ r := Nat.pow_lt_pow_right (by omega) hlt
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
  omega

/-- For `r + 1 ≤ m` and `rmObjectOrder r m j < r`, any minimal recovery set `R` for symbol `j`
with `#R < 2 ^ r` equals `rmSmallestRecoverySet r m j`. -/
theorem eq_rmSmallestRecoverySet_of_isMinimalRecoverySet_of_card_lt {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hlt : rmObjectOrder r m j < r) {R : Finset (Fin (2 ^ m))}
    (hR : IsMinimalRecoverySet (rmGenMatrix r m) j R) (hcard : #R < 2 ^ r) :
    R = rmSmallestRecoverySet r m j :=
  eq_rmSmallestRecoverySet_of_sum_col_eq_of_card_lt hrm hlt hR.sum_col_eq hcard

/-- For `r + 1 ≤ m` and `rmObjectOrder r m j < r`, `rmSmallestRecoverySet r m j` is the unique
minimal recovery set for symbol `j` of cardinality strictly less than `2 ^ r`. -/
theorem existsUnique_isMinimalRecoverySet_of_card_lt {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hlt : rmObjectOrder r m j < r) :
    ∃! R : Finset (Fin (2 ^ m)), IsMinimalRecoverySet (rmGenMatrix r m) j R ∧ #R < 2 ^ r := by
  refine ⟨rmSmallestRecoverySet r m j, ⟨rmSmallestRecoverySet_isMinimalRecoverySet hrm j, ?_⟩,
    fun R ⟨hR, hcard⟩ ↦
      eq_rmSmallestRecoverySet_of_isMinimalRecoverySet_of_card_lt hrm hlt hR hcard⟩
  rw [card_rmSmallestRecoverySet]
  exact Nat.pow_lt_pow_right (by omega) hlt

/-- For `r + 1 ≤ m` and `rmObjectOrder r m j < r`, every arbitrary recovery set `R` for symbol `j`
of cardinality `< 2 ^ r` contains `rmSmallestRecoverySet r m j`. -/
theorem rmSmallestRecoverySet_subset_of_isRecoverySet_of_card_lt {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hlt : rmObjectOrder r m j < r) {R : Finset (Fin (2 ^ m))}
    (hR : IsRecoverySet (rmGenMatrix r m) j R) (hcard : #R < 2 ^ r) :
    rmSmallestRecoverySet r m j ⊆ R := by
  obtain ⟨R', hsub, hsum⟩ := isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two.mp hR
  have hcard' : #R' < 2 ^ r := (Finset.card_le_card hsub).trans_lt hcard
  rwa [← eq_rmSmallestRecoverySet_of_sum_col_eq_of_card_lt hrm hlt hsum hcard']

/-- For `r + 1 ≤ m`, any recovery set `R` for symbol `j` that does not contain
`rmSmallestRecoverySet r m j` has at least `2 ^ (r + 1) - 2 ^ rmObjectOrder r m j` elements
outside `rmSmallestRecoverySet r m j` (and hence at least that many total elements). -/
theorem card_sdiff_ge_of_isRecoverySet_not_subset {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} {R : Finset (Fin (2 ^ m))}
    (hR : IsRecoverySet (rmGenMatrix r m) j R) (hnsub : ¬ rmSmallestRecoverySet r m j ⊆ R) :
    2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #(R \ rmSmallestRecoverySet r m j) ∧
      2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #R := by
  obtain ⟨R', hsub, hsum⟩ := isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two.mp hR
  have hne : R' ≠ rmSmallestRecoverySet r m j := fun heq ↦ hnsub (heq ▸ hsub)
  have hsdiff_sub : R' \ rmSmallestRecoverySet r m j ⊆ R \ rmSmallestRecoverySet r m j :=
    Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl
  have hge := (symmDiff_card_ge_of_sum_col_eq_ne hrm hsum hne).2.1
  exact ⟨hge.trans (Finset.card_le_card hsdiff_sub),
    (hge.trans (Finset.card_le_card hsdiff_sub)).trans (Finset.card_le_card Finset.sdiff_subset)⟩

/-- Complete cardinality and uniqueness characterization for recovery sets of an object `j` with
`rmObjectOrder r m j < r` when `r + 1 ≤ m`. -/
theorem recoverySet_card_bounds_lt_order {r m : ℕ} (hrm : r + 1 ≤ m)
    (j : Fin (rmDim r m)) (hlt : rmObjectOrder r m j < r) :
    (∀ R : Finset (Fin (2 ^ m)),
      ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 → #R < 2 ^ r →
        R = rmSmallestRecoverySet r m j) ∧
    (∀ R : Finset (Fin (2 ^ m)),
      IsMinimalRecoverySet (rmGenMatrix r m) j R → #R < 2 ^ r →
        R = rmSmallestRecoverySet r m j) ∧
    (∀ R : Finset (Fin (2 ^ m)),
      ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 →
      R ≠ rmSmallestRecoverySet r m j →
        2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #(R \ rmSmallestRecoverySet r m j) ∧
        2 ^ r < 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ∧
        2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #R) ∧
    (∀ R : Finset (Fin (2 ^ m)),
      IsMinimalRecoverySet (rmGenMatrix r m) j R →
      R ≠ rmSmallestRecoverySet r m j →
        2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #(R \ rmSmallestRecoverySet r m j) ∧
        2 ^ r < 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ∧
        2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #R) ∧
    (∀ R : Finset (Fin (2 ^ m)),
      IsRecoverySet (rmGenMatrix r m) j R →
        (#R < 2 ^ r → rmSmallestRecoverySet r m j ⊆ R) ∧
        (¬ rmSmallestRecoverySet r m j ⊆ R →
          2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #(R \ rmSmallestRecoverySet r m j) ∧
          2 ^ (r + 1) - 2 ^ rmObjectOrder r m j ≤ #R)) := by
  have hpow_lt : 2 ^ r < 2 ^ (r + 1) - 2 ^ rmObjectOrder r m j := by
    have h1 : 2 ^ rmObjectOrder r m j < 2 ^ r := Nat.pow_lt_pow_right (by omega) hlt
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
    omega
  refine ⟨fun R hR hcard ↦ eq_rmSmallestRecoverySet_of_sum_col_eq_of_card_lt hrm hlt hR hcard,
    fun R hR hcard ↦ eq_rmSmallestRecoverySet_of_isMinimalRecoverySet_of_card_lt hrm hlt hR hcard,
    fun R hR hne ↦ let b := symmDiff_card_ge_of_sum_col_eq_ne hrm hR hne; ⟨b.2.1, hpow_lt, b.2.2.1⟩,
    fun R hR hne ↦
      let b := symmDiff_card_ge_of_sum_col_eq_ne hrm hR.sum_col_eq hne; ⟨b.2.1, hpow_lt, b.2.2.1⟩,
    fun R hR ↦
      ⟨fun hcard ↦ rmSmallestRecoverySet_subset_of_isRecoverySet_of_card_lt hrm hlt hR hcard,
        fun hnsub ↦ card_sdiff_ge_of_isRecoverySet_not_subset hrm hR hnsub⟩⟩

/-- Repaired $\ell = r$ bound: for `r + 1 ≤ m` and `rmObjectOrder r m j = r`, every recovery set
`R` for symbol `j` has cardinality at least `2 ^ r`. -/
theorem recoverySet_card_ge_two_pow_of_order_eq {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hord : rmObjectOrder r m j = r) {R : Finset (Fin (2 ^ m))}
    (hR : IsRecoverySet (rmGenMatrix r m) j R) :
    2 ^ r ≤ #R := by
  obtain ⟨R', hsub, hsum⟩ := isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two.mp hR
  have hle' : 2 ^ r ≤ #R' := by
    by_cases heq : R' = rmSmallestRecoverySet r m j
    · rw [heq, card_rmSmallestRecoverySet, hord]
    · have hge := (symmDiff_card_ge_of_sum_col_eq_ne hrm hsum heq).2.2.1
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
      rw [hord] at hge; omega
  exact hle'.trans (Finset.card_le_card hsub)

private lemma rmRowSubset_one_three_three : (rmRowSubset 1 3 ⟨3, by decide⟩).1 = {0} := by
  have hj_eq : (⟨3, by decide⟩ : Fin (rmDim 1 3)) =
      ⟨rmOrderEnd 3 1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (rmOrderEnd_pos 3 1) Nat.one_pos)
        (rmOrderEnd_le_rmDim (by omega : 1 ≤ 1))⟩ := Fin.ext (by decide)
  rw [hj_eq, rmRowSubset_last_of_le (by omega) (by omega)]
  decide

private lemma rmRowSubset_one_three_one_two :
    (rmRowSubset 1 3 ⟨1, by decide⟩).1 = {2} ∧ (rmRowSubset 1 3 ⟨2, by decide⟩).1 = {1} := by
  let j₁ : Fin (rmDim 1 3) := ⟨1, by decide⟩
  let j₂ : Fin (rmDim 1 3) := ⟨2, by decide⟩
  let j₃ : Fin (rmDim 1 3) := ⟨3, by decide⟩
  have hcard1 : #(rmRowSubset 1 3 j₁).1 = 1 := by
    rw [card_rmRowSubset_eq_iff (r := 1) (m := 3) (ℓ := 1) (by omega)]; decide
  have hcard2 : #(rmRowSubset 1 3 j₂).1 = 1 := by
    rw [card_rmRowSubset_eq_iff (r := 1) (m := 3) (ℓ := 1) (by omega)]; decide
  obtain ⟨k₁, hk₁⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨k₂, hk₂⟩ := Finset.card_eq_one.mp hcard2
  have hlt12 : j₁ < j₂ := by decide
  have hlt23 : j₂ < j₃ := by decide
  rw [rmRowSubset_lt_iff, hk₁, hk₂, Finset.card_singleton, Finset.card_singleton,
    Prod.Lex.lt_iff] at hlt12
  rw [rmRowSubset_lt_iff, hk₂, rmRowSubset_one_three_three, Finset.card_singleton,
    Finset.card_singleton, Prod.Lex.lt_iff] at hlt23
  have hbm12 : 2 ^ k₂.1 < 2 ^ k₁.1 := by
    rcases hlt12 with h | ⟨_, hbm⟩
    · exact absurd h (lt_irrefl 1)
    · have hbm' := OrderDual.toDual_lt_toDual.mp hbm
      rwa [finsetBitmask_def, finsetBitmask_def, Finset.sum_singleton, Finset.sum_singleton] at hbm'
  have hbm23 : (1 : ℕ) < 2 ^ k₂.1 := by
    rcases hlt23 with h | ⟨_, hbm⟩
    · exact absurd h (lt_irrefl 1)
    · have hbm' := OrderDual.toDual_lt_toDual.mp hbm
      rw [finsetBitmask_def, finsetBitmask_def, Finset.sum_singleton, Finset.sum_singleton] at hbm'
      simpa using hbm'
  have hk₁_eq : k₁ = 2 := by fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  have hk₂_eq : k₂ = 1 := by fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  exact ⟨hk₁.trans (by rw [hk₁_eq]), hk₂.trans (by rw [hk₂_eq])⟩

private lemma rmGenMatrix_one_three_col_eq (p : Fin (2 ^ 3)) :
    (rmGenMatrix 1 3).col p =
      fun j : Fin (rmDim 1 3) ↦
        if j.1 = 0 then (1 : ZMod 2) else (((p.1 / 2 ^ (3 - j.1)) % 2 : ℕ) : ZMod 2) := by
  ext j; rw [Matrix.col_apply, rmGenMatrix_apply_prod]
  have hdim : rmDim 1 3 = 4 := by decide
  have hj_cases : j = ⟨0, rmDim_pos 1 3⟩ ∨ j = ⟨1, by omega⟩ ∨
      j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ := by
    rcases j with ⟨jv, hjv⟩; have hjv' : jv < 4 := hjv.trans_eq hdim
    interval_cases jv
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
  rcases hj_cases with rfl | rfl | rfl | rfl
  · rw [rmRowSubset_zero 1 3, Finset.prod_empty]; simp
  · rw [rmRowSubset_one_three_one_two.1, Finset.prod_singleton, rmPointEquiv_apply]; simp
  · rw [rmRowSubset_one_three_one_two.2, Finset.prod_singleton, rmPointEquiv_apply]; simp
  · rw [rmRowSubset_one_three_three, Finset.prod_singleton, rmPointEquiv_apply]; simp

/-- Disproof of the order-$r$ size-equality claim in $\mathrm{RM}(1, 3)$ ($r = 1, m = 3$, satisfying
$r + 1 \le m$): message symbol `j = ⟨3, by decide⟩` has order `rmObjectOrder 1 3 j = 1 = r`, and
`R = {1, 2, 4, 6}` is a minimal recovery set for `j` of cardinality `4 ≠ 2 ^ 1`. -/
theorem erratum_thm_RecoverySetSize_rmOneThree_ne :
    rmObjectOrder 1 3 ⟨3, by decide⟩ = 1 ∧
      IsMinimalRecoverySet (rmGenMatrix 1 3) ⟨3, by decide⟩
        ({1, 2, 4, 6} : Finset (Fin (2 ^ 3))) ∧
      #({1, 2, 4, 6} : Finset (Fin (2 ^ 3))) = 4 ∧
      #({1, 2, 4, 6} : Finset (Fin (2 ^ 3))) ≠ 2 ^ 1 := by
  let j₃ : Fin (rmDim 1 3) := ⟨3, by decide⟩
  let R : Finset (Fin (2 ^ 3)) := {1, 2, 4, 6}
  have hord : rmObjectOrder 1 3 j₃ = 1 := by
    rw [rmObjectOrder_def, rmRowSubset_one_three_three]; decide
  have hsum : ∑ p ∈ R, (rmGenMatrix 1 3).col p = Pi.single j₃ 1 := by
    ext i; rw [Finset.sum_apply, Pi.single_apply]
    simp only [R, Finset.sum_insert (by decide : (1 : Fin (2 ^ 3)) ∉ ({2, 4, 6} : Finset _)),
      Finset.sum_insert (by decide : (2 : Fin (2 ^ 3)) ∉ ({4, 6} : Finset _)),
      Finset.sum_pair (by decide : (4 : Fin (2 ^ 3)) ≠ 6), rmGenMatrix_one_three_col_eq]
    have hdim : rmDim 1 3 = 4 := by decide
    rcases i with ⟨iv, hiv⟩; have hiv' : iv < 4 := hiv.trans_eq hdim
    interval_cases iv
    · rw [show (⟨0, hiv⟩ : Fin (rmDim 1 3)) = ⟨0, by decide⟩ from rfl]; decide
    · rw [show (⟨1, hiv⟩ : Fin (rmDim 1 3)) = ⟨1, by decide⟩ from rfl]; decide
    · rw [show (⟨2, hiv⟩ : Fin (rmDim 1 3)) = ⟨2, by decide⟩ from rfl]; decide
    · rw [show (⟨3, hiv⟩ : Fin (rmDim 1 3)) = ⟨3, by decide⟩ from rfl]; decide
  have hmin : IsMinimalRecoverySet (rmGenMatrix 1 3) j₃ R := by
    refine ⟨isRecoverySet_of_sum_col_eq hsum, fun R' hss hR' ↦ ?_⟩
    obtain ⟨c, hc⟩ := isRecoverySet_iff_exists_sum_smul.mp hR'
    let d : Fin (2 ^ 3) → ZMod 2 := fun p ↦ if p ∈ R' then c p else 0
    have hsumR : ∑ p ∈ R, d p • (rmGenMatrix 1 3).col p = Pi.single j₃ 1 := by
      have hsdiff : ∑ p ∈ R \ R', d p • (rmGenMatrix 1 3).col p = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by simp [d, (Finset.mem_sdiff.mp hp).2]
      have hR'sum : ∑ p ∈ R', d p • (rmGenMatrix 1 3).col p = Pi.single j₃ 1 := by
        rw [← hc]; exact Finset.sum_congr rfl fun p hp ↦ by simp [d, hp]
      rw [← Finset.sum_sdiff hss.subset, hsdiff, zero_add, hR'sum]
    have heval : ∀ (iv : ℕ) (hiv : iv < rmDim 1 3),
        d 1 * (rmGenMatrix 1 3).col 1 ⟨iv, hiv⟩ + d 2 * (rmGenMatrix 1 3).col 2 ⟨iv, hiv⟩ +
          d 4 * (rmGenMatrix 1 3).col 4 ⟨iv, hiv⟩ + d 6 * (rmGenMatrix 1 3).col 6 ⟨iv, hiv⟩ =
          if ⟨iv, hiv⟩ = j₃ then (1 : ZMod 2) else 0 := fun iv hiv ↦ by
      have h := congrFun hsumR ⟨iv, hiv⟩
      rw [Finset.sum_apply, Pi.single_apply] at h
      simpa [R, Finset.sum_insert (by decide : (1 : Fin (2 ^ 3)) ∉ ({2, 4, 6} : Finset _)),
        Finset.sum_insert (by decide : (2 : Fin (2 ^ 3)) ∉ ({4, 6} : Finset _)),
        Finset.sum_pair (by decide : (4 : Fin (2 ^ 3)) ≠ 6), smul_eq_mul, add_assoc] using h
    have hdim : rmDim 1 3 = 4 := by decide
    have hr0 := heval 0 (by omega); have hr1 := heval 1 (by omega)
    have hr2 := heval 2 (by omega); have hr3 := heval 3 (by omega)
    simp only [rmGenMatrix_one_three_col_eq, j₃, Fin.ext_iff] at hr0 hr1 hr2 hr3
    norm_num at hr0 hr1 hr2 hr3
    have hsolve : ∀ a b c e : ZMod 2, a + b + c + e = 0 → c + e = 0 → b + e = 0 → a = 1 →
        a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 1 := by decide
    obtain ⟨hd1, hd2, hd4, hd6⟩ := hsolve (d 1) (d 2) (d 4) (d 6)
      (by simpa using hr0) (by simpa using hr1) (by simpa using hr2) (by simpa using hr3)
    refine hss.not_subset fun p hp ↦ by_contra fun hp' ↦ ?_
    have hdp : d p = 0 := by simp [d, hp']
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact one_ne_zero (hd1.symm.trans hdp)
    · exact one_ne_zero (hd2.symm.trans hdp)
    · exact one_ne_zero (hd4.symm.trans hdp)
    · exact one_ne_zero (hd6.symm.trans hdp)
  exact ⟨hord, hmin, by decide, by decide⟩

end RecoverySetSizeBounds

/-! ### 5. Quotient coset partition for Reed decoding (`thm:ReedDecoding`) -/

section ReedDecodingPartition

/-- The affine coset flat in `Fin m → ZMod 2` indexed by `q : (Fin m → ZMod 2) ⧸
rmSmallestSubmodule r m j`, obtained by translating `rmRecoveryFlat r m j` by `Quotient.out q`.
-/
noncomputable def rmRecoveryCosetFlat (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    AffineSubspace (ZMod 2) (Fin m → ZMod 2) :=
  coordAffineSubspace (Finset.univ \ (rmRowSubset r m j).1) (Quotient.out q)

/-- Definitional unfolding of `Papers.arxiv_2501_13105.rmRecoveryCosetFlat`. -/
theorem rmRecoveryCosetFlat_def (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    rmRecoveryCosetFlat r m j q =
      coordAffineSubspace (Finset.univ \ (rmRowSubset r m j).1) (Quotient.out q) := (rfl)

/-- Membership in `rmRecoveryCosetFlat r m j q` characterizes the quotient fiber of `q`. -/
@[simp, grind =]
theorem mem_rmRecoveryCosetFlat_iff {r m : ℕ} {j : Fin (rmDim r m)}
    {q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j} {x : Fin m → ZMod 2} :
    x ∈ rmRecoveryCosetFlat r m j q ↔
      (Submodule.Quotient.mk x : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) = q := by
  rw [rmRecoveryCosetFlat_def, mem_coordAffineSubspace_iff]
  have hq :
      (Submodule.Quotient.mk (Quotient.out q) :
        (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) = q := Quotient.out_eq q
  conv_rhs => rw [← hq]
  rw [Submodule.Quotient.eq, mem_rmSmallestSubmodule_iff]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Pi.sub_apply, sub_eq_zero]

/-- Coercion of `rmRecoveryCosetFlat r m j q` to a set equals the quotient fiber `{x | mk x = q}`.
-/
theorem coe_rmRecoveryCosetFlat (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    (rmRecoveryCosetFlat r m j q : Set (Fin m → ZMod 2)) =
      {x : Fin m → ZMod 2 |
        (Submodule.Quotient.mk x : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) = q} := by
  ext x; exact mem_rmRecoveryCosetFlat_iff

/-- Every coset flat `rmRecoveryCosetFlat r m j q` is nonempty. -/
theorem rmRecoveryCosetFlat_nonempty (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    (rmRecoveryCosetFlat r m j q : Set (Fin m → ZMod 2)).Nonempty :=
  ⟨Quotient.out q, mem_rmRecoveryCosetFlat_iff.mpr (Quotient.out_eq q)⟩

/-- Every coset flat `rmRecoveryCosetFlat r m j q` is parallel to `rmSmallestSubmodule r m j`. -/
theorem direction_rmRecoveryCosetFlat (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    (rmRecoveryCosetFlat r m j q).direction = rmSmallestSubmodule r m j := by
  have hq :
      (Submodule.Quotient.mk (Quotient.out q) :
        (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) = q := Quotient.out_eq q
  have hmem : Quotient.out q ∈ rmRecoveryCosetFlat r m j q := mem_rmRecoveryCosetFlat_iff.mpr hq
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hmem, mem_rmRecoveryCosetFlat_iff,
    vadd_eq_add, Submodule.Quotient.mk_add, hq, add_eq_right, Submodule.Quotient.mk_eq_zero]

/-- The vector-space dimension of `(rmRecoveryCosetFlat r m j q).direction` equals
`rmObjectOrder r m j`. -/
theorem finrank_direction_rmRecoveryCosetFlat (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    Module.finrank (ZMod 2) (rmRecoveryCosetFlat r m j q).direction = rmObjectOrder r m j := by
  rw [direction_rmRecoveryCosetFlat, finrank_rmSmallestSubmodule]

/-- The column-index subset in `Fin (2 ^ m)` corresponding to the coset `q` of
`rmSmallestSubmodule r m j`. -/
noncomputable def rmRecoveryCoset (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) : Finset (Fin (2 ^ m)) :=
  rmColsOfSet {x : Fin m → ZMod 2 |
    (Submodule.Quotient.mk x : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) = q}

/-- Definitional unfolding of `Papers.arxiv_2501_13105.rmRecoveryCoset`. -/
theorem rmRecoveryCoset_def (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    rmRecoveryCoset r m j q =
      rmColsOfSet {x : Fin m → ZMod 2 |
        (Submodule.Quotient.mk x : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) = q} := (rfl)

/-- Equivalence between `rmRecoveryCoset r m j q` and `rmColsOfSet (rmRecoveryCosetFlat r m j q)`.
-/
theorem rmRecoveryCoset_eq_rmColsOfSet_flat (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    rmRecoveryCoset r m j q =
      rmColsOfSet (rmRecoveryCosetFlat r m j q : Set (Fin m → ZMod 2)) := by
  rw [rmRecoveryCoset_def, coe_rmRecoveryCosetFlat]

/-- Membership in `rmRecoveryCoset r m j q`: `rmPointEquiv m p` lies in coset `q`. -/
@[simp, grind =]
theorem mem_rmRecoveryCoset_iff {r m : ℕ} {j : Fin (rmDim r m)}
    {q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j} {p : Fin (2 ^ m)} :
    p ∈ rmRecoveryCoset r m j q ↔
      (Submodule.Quotient.mk (rmPointEquiv m p) :
        (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) = q := by
  rw [rmRecoveryCoset_def, mem_rmColsOfSet_iff, Set.mem_ofPred_eq]

/-- The zero coset `0` recovers `rmSmallestRecoverySet r m j`. -/
theorem rmRecoveryCoset_zero (r m : ℕ) (j : Fin (rmDim r m)) :
    rmRecoveryCoset r m j 0 = rmSmallestRecoverySet r m j := by
  ext p
  rw [mem_rmRecoveryCoset_iff, Submodule.Quotient.mk_eq_zero, mem_rmSmallestSubmodule_iff,
    mem_rmSmallestRecoverySet_iff]

/-- The point image of `rmRecoveryCoset r m j q` equals `(rmRecoveryCosetFlat r m j q : Set _)`.
-/
theorem rmPointEquiv_image_rmRecoveryCoset (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    rmPointEquiv m '' (rmRecoveryCoset r m j q : Set (Fin (2 ^ m))) =
      (rmRecoveryCosetFlat r m j q : Set (Fin m → ZMod 2)) := by
  rw [rmRecoveryCoset_eq_rmColsOfSet_flat, rmPointEquiv_image_rmColsOfSet]

/-- Every coset column set `rmRecoveryCoset r m j q` has cardinality `2 ^ rmObjectOrder r m j`. -/
theorem card_rmRecoveryCoset (r m : ℕ) (j : Fin (rmDim r m))
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    #(rmRecoveryCoset r m j q) = 2 ^ rmObjectOrder r m j := by
  rw [rmRecoveryCoset_eq_rmColsOfSet_flat, card_rmColsOfSet,
    ncard_affineSubspace_eq_pow_finrank_direction (rmRecoveryCosetFlat_nonempty r m j q),
    finrank_direction_rmRecoveryCosetFlat]

/-- Distinct cosets of `rmSmallestSubmodule r m j` yield disjoint column sets. -/
theorem disjoint_rmRecoveryCoset (r m : ℕ) (j : Fin (rmDim r m)) :
    Pairwise (fun q₁ q₂ : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j ↦
      Disjoint (rmRecoveryCoset r m j q₁) (rmRecoveryCoset r m j q₂)) := by
  intro q₁ q₂ hne; rw [Finset.disjoint_left]; intro p hp₁ hp₂
  rw [mem_rmRecoveryCoset_iff] at hp₁ hp₂; exact hne (hp₁.symm.trans hp₂)

/-- The coset column sets `rmRecoveryCoset r m j q` cover all `2 ^ m` column indices. -/
theorem biUnion_rmRecoveryCoset (r m : ℕ) (j : Fin (rmDim r m)) :
    (Finset.univ : Finset ((Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j)).biUnion
        (rmRecoveryCoset r m j) = Finset.univ := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_rmRecoveryCoset_iff, true_and, iff_true]
  exact ⟨Submodule.Quotient.mk (rmPointEquiv m p), rfl⟩

/-- Number of cosets of `rmSmallestSubmodule r m j` in `Fin m → ZMod 2` equals
`2 ^ (m - rmObjectOrder r m j)`. -/
theorem card_quotient_rmSmallestSubmodule (r m : ℕ) (j : Fin (rmDim r m)) :
    Fintype.card ((Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) =
      2 ^ (m - rmObjectOrder r m j) := by
  have hfin := Submodule.finrank_quotient_add_finrank (rmSmallestSubmodule r m j)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_rmSmallestSubmodule] at hfin
  have hq_dim :
      Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) =
        m - rmObjectOrder r m j := by omega
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hq_dim]

/-- When `rmObjectOrder r m j = r`, every coset column set `rmRecoveryCoset r m j q` has column
sum `Pi.single j 1` in `rmGenMatrix r m`. -/
theorem sum_col_rmRecoveryCoset_of_order_eq {r m : ℕ} {j : Fin (rmDim r m)}
    (hord : rmObjectOrder r m j = r)
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    ∑ p ∈ rmRecoveryCoset r m j q, (rmGenMatrix r m).col p = Pi.single j 1 := by
  rw [sum_col_rmGenMatrix_eq_piSingle_iff, rmPointEquiv_image_rmRecoveryCoset,
    rmRecoveryCosetFlat_def]
  intro i
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, dotProduct_flatIndicator_coordOneFlat_coordAffineSubspace_eq_one_iff]
    refine ⟨fun k hk ↦ ?_, Finset.union_sdiff_of_subset (Finset.subset_univ _)⟩
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hk
    exact absurd hk.1 hk.2
  · rw [ite_eq_right hij]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1)
        (flatIndicator (ZMod 2) (coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ⬝ᵥ
          flatIndicator (ZMod 2) (coordAffineSubspace (Finset.univ \ (rmRowSubset r m j).1)
            (Quotient.out q) : Set (Fin m → ZMod 2))) with h0 | h1
    · exact h0
    · rw [dotProduct_flatIndicator_coordOneFlat_coordAffineSubspace_eq_one_iff] at h1
      have hsub : (rmRowSubset r m j).1 ⊆ (rmRowSubset r m i).1 := fun k hk ↦ by
        have huniv : k ∈ (rmRowSubset r m i).1 ∪ (Finset.univ \ (rmRowSubset r m j).1) := by
          rw [h1.2]; exact Finset.mem_univ k
        rcases Finset.mem_union.mp huniv with hki | hkj
        · exact hki
        · exact absurd hk (Finset.mem_sdiff.mp hkj).2
      have hcard_i : #(rmRowSubset r m i).1 ≤ r := rmRowSubset_card_le i
      have hcard_j : #(rmRowSubset r m j).1 = r := (rmObjectOrder_def r m j).symm.trans hord
      have hset_eq : (rmRowSubset r m j).1 = (rmRowSubset r m i).1 :=
        Finset.eq_of_subset_of_card_le hsub (hcard_i.trans_eq hcard_j.symm)
      exact absurd ((rmRowSubset r m).injective (Subtype.ext hset_eq)).symm hij

/-- For `r + 1 ≤ m` and `rmObjectOrder r m j = r`, every coset column set
`rmRecoveryCoset r m j q` is a minimal recovery set for message symbol `j`. -/
theorem rmRecoveryCoset_isMinimalRecoverySet {r m : ℕ} (hrm : r + 1 ≤ m)
    {j : Fin (rmDim r m)} (hord : rmObjectOrder r m j = r)
    (q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) :
    IsMinimalRecoverySet (rmGenMatrix r m) j (rmRecoveryCoset r m j q) := by
  refine ⟨isRecoverySet_of_sum_col_eq (sum_col_rmRecoveryCoset_of_order_eq hord q),
    fun R' hss hR' ↦ ?_⟩
  have hlt : #R' < #(rmRecoveryCoset r m j q) := Finset.card_lt_card hss
  rw [card_rmRecoveryCoset, hord] at hlt
  have hge := recoverySet_card_ge_two_pow_of_order_eq hrm hord hR'
  omega

/-- **Reed decoding partition**: for `r + 1 ≤ m` and any order-`r` message symbol
`j : Fin (rmDim r m)`, the coset family `rmRecoveryCoset r m j` indexed by
`(Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j` partitions `Fin (2 ^ m)` into `2 ^ (m - r)`
pairwise disjoint minimal recovery sets of size `2 ^ r`, each projecting onto an `r`-flat parallel
to `rmSmallestSubmodule r m j`, with the `0`-coset equal to `rmSmallestRecoverySet r m j`. -/
theorem reedDecoding_partition {r m : ℕ} (hrm : r + 1 ≤ m) {j : Fin (rmDim r m)}
    (hord : rmObjectOrder r m j = r) :
    Fintype.card ((Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j) = 2 ^ (m - r) ∧
      (∀ q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j,
        (rmRecoveryCosetFlat r m j q : Set (Fin m → ZMod 2)).Nonempty ∧
          (rmRecoveryCosetFlat r m j q).direction = rmSmallestSubmodule r m j ∧
          Module.finrank (ZMod 2) (rmRecoveryCosetFlat r m j q).direction = r ∧
          rmPointEquiv m '' (rmRecoveryCoset r m j q : Set (Fin (2 ^ m))) =
            (rmRecoveryCosetFlat r m j q : Set (Fin m → ZMod 2))) ∧
      rmRecoveryCoset r m j 0 = rmSmallestRecoverySet r m j ∧
      (∀ q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j, #(rmRecoveryCoset r m j q) = 2 ^ r) ∧
      Pairwise (fun q₁ q₂ : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j ↦
        Disjoint (rmRecoveryCoset r m j q₁) (rmRecoveryCoset r m j q₂)) ∧
      (Finset.univ : Finset ((Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j)).biUnion
          (rmRecoveryCoset r m j) = Finset.univ ∧
      (∀ q : (Fin m → ZMod 2) ⧸ rmSmallestSubmodule r m j,
        ∑ p ∈ rmRecoveryCoset r m j q, (rmGenMatrix r m).col p = Pi.single j 1 ∧
          IsMinimalRecoverySet (rmGenMatrix r m) j (rmRecoveryCoset r m j q)) :=
  ⟨by rw [card_quotient_rmSmallestSubmodule, hord],
    fun q ↦ ⟨rmRecoveryCosetFlat_nonempty r m j q, direction_rmRecoveryCosetFlat r m j q,
      by rw [finrank_direction_rmRecoveryCosetFlat, hord],
      rmPointEquiv_image_rmRecoveryCoset r m j q⟩,
    rmRecoveryCoset_zero r m j, fun q ↦ by rw [card_rmRecoveryCoset, hord],
    disjoint_rmRecoveryCoset r m j, biUnion_rmRecoveryCoset r m j,
    fun q ↦ ⟨sum_col_rmRecoveryCoset_of_order_eq hord q,
      rmRecoveryCoset_isMinimalRecoverySet hrm hord q⟩⟩

end ReedDecodingPartition

/-! ### 6. Concrete `RM(2, 4)` recovery-set witnesses -/

section ConcreteWitnesses

/-- In $\mathrm{RM}(2, 4)$, object `4` ($a_1$, order `1`) has canonical smallest recovery set
`{0, 1}` (1-based `{1, 2}`) of size `2`, which is the unique minimal recovery set of size `< 4`.
-/
theorem rmTwoFour_smallestRecoverySet_four :
    rmSmallestRecoverySet 2 4 ⟨4, by rw [rmDim_two_four]; omega⟩ = {0, 1} ∧
      IsMinimalRecoverySet (rmGenMatrix 2 4) ⟨4, by rw [rmDim_two_four]; omega⟩ {0, 1} ∧
      ∀ R : Finset (Fin (2 ^ 4)),
        IsMinimalRecoverySet (rmGenMatrix 2 4) ⟨4, by rw [rmDim_two_four]; omega⟩ R →
          R ≠ {0, 1} → 6 ≤ #(R \ {0, 1}) ∧ 6 ≤ #R := by
  let j₄ : Fin (rmDim 2 4) := ⟨4, by rw [rmDim_two_four]; omega⟩
  have hS : rmSmallestRecoverySet 2 4 j₄ = {0, 1} := by
    have hj : j₄ = ⟨rmOrderEnd 4 1 - 1, Nat.lt_of_lt_of_le
        (Nat.sub_lt (rmOrderEnd_pos 4 1) Nat.one_pos) (rmOrderEnd_le_rmDim (by omega : 1 ≤ 2))⟩ :=
      Fin.ext (by decide)
    rw [hj, rmSmallestRecoverySet_last_of_le (by omega) (by omega)]; decide
  have hmin : IsMinimalRecoverySet (rmGenMatrix 2 4) j₄ {0, 1} :=
    hS ▸ rmSmallestRecoverySet_isMinimalRecoverySet (by omega) j₄
  have hord : rmObjectOrder 2 4 j₄ = 1 := rmObjectOrder_two_four_four
  have hbounds := (recoverySet_card_bounds_lt_order (r := 2) (m := 4) (by omega) j₄
    (by rw [hord]; omega)).2.2.2.1
  refine ⟨hS, hmin, fun R hR hne ↦ ?_⟩
  have hR' := hbounds R hR (hS ▸ hne); rw [hS, hord] at hR'
  simpa using ⟨hR'.1, hR'.2.2⟩

/-- In $\mathrm{RM}(2, 4)$, object `10` ($a_{12}$, order `2`) has canonical smallest recovery set
`{0, 1, 2, 3}` (1-based `{1, 2, 3, 4}`), and Reed decoding partitions `Fin 16` into `4` pairwise
disjoint minimal recovery sets of size `4`. -/
theorem rmTwoFour_reedDecoding_ten :
    rmSmallestRecoverySet 2 4 ⟨10, by rw [rmDim_two_four]; omega⟩ = {0, 1, 2, 3} ∧
      Fintype.card
        ((Fin 4 → ZMod 2) ⧸ rmSmallestSubmodule 2 4 ⟨10, by rw [rmDim_two_four]; omega⟩) = 4 ∧
      ∀ q : (Fin 4 → ZMod 2) ⧸ rmSmallestSubmodule 2 4 ⟨10, by rw [rmDim_two_four]; omega⟩,
        #(rmRecoveryCoset 2 4 ⟨10, by rw [rmDim_two_four]; omega⟩ q) = 4 ∧
          IsMinimalRecoverySet (rmGenMatrix 2 4) ⟨10, by rw [rmDim_two_four]; omega⟩
            (rmRecoveryCoset 2 4 ⟨10, by rw [rmDim_two_four]; omega⟩ q) := by
  let j₁₀ : Fin (rmDim 2 4) := ⟨10, by rw [rmDim_two_four]; omega⟩
  have hS : rmSmallestRecoverySet 2 4 j₁₀ = {0, 1, 2, 3} := by
    have hj : j₁₀ = ⟨rmOrderEnd 4 2 - 1, Nat.lt_of_lt_of_le
        (Nat.sub_lt (rmOrderEnd_pos 4 2) Nat.one_pos) (rmOrderEnd_le_rmDim (by omega : 2 ≤ 2))⟩ :=
      Fin.ext (by decide)
    rw [hj, rmSmallestRecoverySet_last_of_le (by omega) (by omega)]; decide
  have hpart := reedDecoding_partition (r := 2) (m := 4) (by omega) rmObjectOrder_two_four_ten
  refine ⟨hS, by simpa using hpart.1, fun q ↦ ?_⟩
  exact ⟨by simpa using hpart.2.2.2.1 q, (hpart.2.2.2.2.2.2 q).2⟩

end ConcreteWitnesses

end Papers.arxiv_2501_13105
