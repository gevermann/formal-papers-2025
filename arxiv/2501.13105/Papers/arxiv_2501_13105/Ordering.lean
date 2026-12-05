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

public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Reindex

import TauCeti.InformationTheory.Coding.Duality

/-!
# Binary Reed–Muller Coordinate Ordering, Row Subsets, and Generator Matrix

Canonical binary Euclidean-geometry point ordering $\mathrm{EG}(m, 2)$, degree-shell and bitmask
ordering of coordinate subsets indexing $\mathbf{G}_{\mathrm{RM}(r, m)}$, unconditional
generator-matrix properties for `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m`, and
dual/parity-check bridges.

## Main declarations

* `Papers.arxiv_2501_13105.rmPointEquiv`, `Papers.arxiv_2501_13105.rmPointEquiv_lt_two_pow_iff`,
  `Papers.arxiv_2501_13105.rmColsOfSet`, `Papers.arxiv_2501_13105.rmColsOfSet_coordZeroFlat_lt`.
* `Papers.arxiv_2501_13105.rmDim`, `Papers.arxiv_2501_13105.finrank_reedMullerCode_zmod_two`,
  `Papers.arxiv_2501_13105.rmOrderStart`, `Papers.arxiv_2501_13105.rmOrderEnd`,
  `Papers.arxiv_2501_13105.finsetBitmask`, `Papers.arxiv_2501_13105.rmRowSubset`,
  `card_rmRowSubset_eq_iff`, `rmRowSubset_last_of_le`,
  `Papers.arxiv_2501_13105.rmObjectOrder`, `Papers.arxiv_2501_13105.rmObjectOrder_eq_max_lt`.
* `rmGenMatrix`, `linearIndependent_rmGenMatrix_row`,
  `Papers.arxiv_2501_13105.generatedBy_rmGenMatrix`,
  `isGeneratorMatrix_rmGenMatrix`, `rmEncodingEquiv`,
  `Papers.arxiv_2501_13105.vecMul_rmGenMatrix_sum_col`,
  `Papers.arxiv_2501_13105.dotProduct_rmGenMatrix_row_flatIndicator`,
  `Papers.arxiv_2501_13105.sum_col_rmGenMatrix_eq_piSingle_iff`,
  `Papers.arxiv_2501_13105.mem_checkedBy_rmGenMatrix_iff_mem_dual`,
  `Papers.arxiv_2501_13105.symmDiff_mem_dual_of_sum_col_eq`,
  `Papers.arxiv_2501_13105.union_mem_dual_of_sum_col_eq`.
* `Papers.arxiv_2501_13105.rmDim_one_two`, `Papers.arxiv_2501_13105.rmDim_two_four`,
  `Papers.arxiv_2501_13105.rmGenMatrix_one_two`, `Papers.arxiv_2501_13105.rmPointEquiv_four_eight`,
  `Papers.arxiv_2501_13105.rmRowSubset_two_four_four`,
  `Papers.arxiv_2501_13105.rmRowSubset_two_four_ten`,
  `Papers.arxiv_2501_13105.rmObjectOrder_two_four_four`,
  `Papers.arxiv_2501_13105.rmObjectOrder_two_four_ten`.

## Source correspondence

* `RM-TIT.tex`: Definition 1, Table 1, `G_{RM(2,4)}`, Example 2, object-order range,
  Corollary 1, and concrete examples in Sections III–IV.
-/

public section

open Finset Matrix Submodule TauCeti
open scoped BigOperators Matrix

namespace Papers.arxiv_2501_13105

/-! ### 1. Euclidean geometry point enumeration -/

section PointEnumeration

private lemma sum_val_mul_two_pow_lt {m : ℕ} (v : Fin m → ZMod 2) :
    ∑ k : Fin m, (v k).val * 2 ^ k.1 < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt := ih fun k ↦ v k.castSucc
    have hlast : (v (Fin.last m)).val ≤ 1 := by have hv := ZMod.val_lt (v (Fin.last m)); omega
    simp only [Fin.val_castSucc, Fin.val_last]
    calc (∑ k : Fin m, (v k.castSucc).val * 2 ^ k.1) + (v (Fin.last m)).val * 2 ^ m
        < 2 ^ m + 1 * 2 ^ m := Nat.add_lt_add_of_lt_of_le hlt (Nat.mul_le_mul_right _ hlast)
      _ = 2 ^ (m + 1) := by ring

private lemma sum_div_two_pow_mod_two {m n : ℕ} (hn : n < 2 ^ m) :
    ∑ k : Fin m, ((n / 2 ^ k.1) % 2) * 2 ^ k.1 = n := by
  induction m generalizing n with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hn; simp [hn]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hdiv_lt : n / 2 < 2 ^ m := by rw [pow_succ'] at hn; omega
    have htail : (∑ k : Fin m, ((n / 2 ^ (k.succ : Fin (m + 1)).1) % 2) *
        2 ^ (k.succ : Fin (m + 1)).1) = 2 * ∑ k : Fin m, (((n / 2) / 2 ^ k.1) % 2) * 2 ^ k.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]; ring
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one]; rw [htail, ih hdiv_lt]; omega

private lemma sum_val_mul_two_pow_bit {m : ℕ} (v : Fin m → ZMod 2) (j : Fin m) :
    ((((∑ k : Fin m, (v k).val * 2 ^ k.1) / 2 ^ j.1) % 2 : ℕ) : ZMod 2) = v j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hv0 : (v 0).val < 2 := ZMod.val_lt (v 0)
    have htail : (∑ k : Fin m, (v k.succ).val * 2 ^ (k.succ : Fin (m + 1)).1) =
        2 * ∑ k : Fin m, (v k.succ).val * 2 ^ k.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']; ring
    rw [Fin.val_zero, pow_zero, mul_one, htail]
    refine Fin.cases (by simp [Nat.mod_eq_of_lt hv0]) (fun k ↦ ?_) j
    simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv2 : ((v 0).val + 2 * ∑ i : Fin m, (v i.succ).val * 2 ^ i.1) / 2 =
        ∑ i : Fin m, (v i.succ).val * 2 ^ i.1 := by omega
    rw [hdiv2]; exact ih (fun i ↦ v i.succ) k

private lemma sum_two_pow_fin (m : ℕ) : ∑ k : Fin m, 2 ^ k.1 = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc, ih]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [pow_succ']; omega

private lemma filter_lt_eq_image_castLE {n k : ℕ} (hk : k ≤ n) :
    Finset.univ.filter (fun j : Fin n ↦ j.1 < k) = Finset.univ.image (Fin.castLE hk) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter fun j : Fin n ↦ j.1 < k) = k := by
  rw [filter_lt_eq_image_castLE hk, Finset.card_image_of_injective _ (Fin.castLE_injective hk),
    Finset.card_univ, Fintype.card_fin]

/-- Canonical binary enumeration of $\mathrm{EG}(m, 2) \cong \mathbb{F}_2^m$, sending
$p \in \mathrm{Fin}(2^m)$ to $k \mapsto ((p / 2^k) \bmod 2 : \mathbb{F}_2)$. -/
def rmPointEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun p k := (((p.1 / 2 ^ k.1) % 2 : ℕ) : ZMod 2)
  invFun v := ⟨∑ k : Fin m, (v k).val * 2 ^ k.1, sum_val_mul_two_pow_lt v⟩
  left_inv p := Fin.ext <| by
    dsimp only
    have hcongr : (∑ k : Fin m, ((((p.1 / 2 ^ k.1) % 2 : ℕ) : ZMod 2)).val * 2 ^ k.1) =
        ∑ k : Fin m, ((p.1 / 2 ^ k.1) % 2) * 2 ^ k.1 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [ZMod.val_natCast, Nat.mod_mod]
    rw [hcongr, sum_div_two_pow_mod_two p.2]
  right_inv v := funext fun j ↦ sum_val_mul_two_pow_bit v j

/-- Definitional formula for the forward map of `Papers.arxiv_2501_13105.rmPointEquiv`. -/
theorem rmPointEquiv_def (m : ℕ) : (rmPointEquiv m : Fin (2 ^ m) → Fin m → ZMod 2) =
    fun p k ↦ (((p.1 / 2 ^ k.1) % 2 : ℕ) : ZMod 2) := (rfl)
/-- Coordinate evaluation of `Papers.arxiv_2501_13105.rmPointEquiv`. -/
@[simp, grind =] theorem rmPointEquiv_apply (m : ℕ) (p : Fin (2 ^ m)) (k : Fin m) :
    rmPointEquiv m p k = (((p.1 / 2 ^ k.1) % 2 : ℕ) : ZMod 2) := (rfl)
/-- Natural-number value of `(rmPointEquiv m).symm v`. -/
@[simp, grind =] theorem rmPointEquiv_symm_apply (m : ℕ) (v : Fin m → ZMod 2) :
    ((rmPointEquiv m).symm v).1 = ∑ k : Fin m, (v k).val * 2 ^ k.1 := (rfl)
/-- Index `0` maps to `0` under `rmPointEquiv m`. -/
@[simp] theorem rmPointEquiv_zero (m : ℕ) : rmPointEquiv m 0 = 0 := by ext k; simp
/-- The origin `0` maps to `0` under `(rmPointEquiv m).symm`. -/
@[simp] theorem rmPointEquiv_symm_zero (m : ℕ) : (rmPointEquiv m).symm 0 = 0 := by ext; simp
/-- The all-ones vector `1` maps to `2 ^ m - 1` under `(rmPointEquiv m).symm`. -/
theorem rmPointEquiv_symm_one (m : ℕ) :
    (rmPointEquiv m).symm 1 = ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩ := by
  ext; simp [ZMod.val_one, sum_two_pow_fin]
/-- The last index `2 ^ m - 1` maps to `fun _ ↦ 1` under `rmPointEquiv m`. -/
theorem rmPointEquiv_allOnes (m : ℕ) :
    rmPointEquiv m ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩ = fun _ ↦ 1 := by
  rw [← rmPointEquiv_symm_one, Equiv.apply_symm_apply]; rfl

/-- For `ℓ ≤ m`, `p.1 < 2 ^ ℓ` iff all bits of `rmPointEquiv m p` at `ℓ ≤ k.1` vanish. -/
theorem rmPointEquiv_lt_two_pow_iff {m ℓ : ℕ} (hℓ : ℓ ≤ m) (p : Fin (2 ^ m)) :
    p.1 < 2 ^ ℓ ↔ ∀ k : Fin m, ℓ ≤ k.1 → rmPointEquiv m p k = 0 := by
  refine ⟨fun hp k hk ↦ ?_, fun hzero ↦ ?_⟩
  · have hlt := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) hk)
    rw [rmPointEquiv_apply, Nat.div_eq_of_lt hlt]; simp
  · have hp_eq : p.1 = ∑ k : Fin m, (rmPointEquiv m p k).val * 2 ^ k.1 := by
      have h := (congrArg Fin.val ((rmPointEquiv m).symm_apply_apply p)).symm
      rw [rmPointEquiv_symm_apply] at h; exact h
    have hsplit : ∑ k : Fin m, (rmPointEquiv m p k).val * 2 ^ k.1 =
        ∑ k : Fin ℓ, (rmPointEquiv m p (Fin.castLE hℓ k)).val * 2 ^ k.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ k.1 < ℓ)]
      have hhi : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.1 < ℓ),
          (rmPointEquiv m p k).val * 2 ^ k.1 = 0 := Finset.sum_eq_zero fun k hk ↦ by
        simp [hzero k (Nat.le_of_not_lt (Finset.mem_filter.mp hk).2)]
      rw [hhi, add_zero, filter_lt_eq_image_castLE hℓ,
        Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hℓ hab)]; rfl
    rw [hp_eq, hsplit]; exact sum_val_mul_two_pow_lt fun k ↦ rmPointEquiv m p (Fin.castLE hℓ k)

/-- Column index set in `Fin (2 ^ m)` corresponding to `L : Set (Fin m → ZMod 2)`. -/
noncomputable def rmColsOfSet {m : ℕ} (L : Set (Fin m → ZMod 2)) : Finset (Fin (2 ^ m)) :=
  let _ := Classical.decPred (fun p ↦ rmPointEquiv m p ∈ L)
  Finset.univ.filter fun p ↦ rmPointEquiv m p ∈ L
/-- Definitional formula for `Papers.arxiv_2501_13105.rmColsOfSet`. -/
theorem rmColsOfSet_def {m : ℕ} (L : Set (Fin m → ZMod 2)) : rmColsOfSet L =
    @Finset.filter (Fin (2 ^ m)) (fun p ↦ rmPointEquiv m p ∈ L) (Classical.decPred _) Finset.univ :=
  (rfl)
/-- Membership criterion for `Papers.arxiv_2501_13105.rmColsOfSet`. -/
@[simp, grind =] theorem mem_rmColsOfSet_iff {m : ℕ} {L : Set (Fin m → ZMod 2)}
    {p : Fin (2 ^ m)} : p ∈ rmColsOfSet L ↔ rmPointEquiv m p ∈ L := by
  rw [rmColsOfSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp
/-- Image of `rmColsOfSet L` under `rmPointEquiv m` recovers `L`. -/
@[simp] theorem rmPointEquiv_image_rmColsOfSet {m : ℕ} (L : Set (Fin m → ZMod 2)) :
    rmPointEquiv m '' (rmColsOfSet L : Set (Fin (2 ^ m))) = L := by
  ext v; simp only [Set.mem_image, Finset.mem_coe, mem_rmColsOfSet_iff]
  exact ⟨fun ⟨_, hp, hvp⟩ ↦ hvp ▸ hp, fun hv ↦ ⟨(rmPointEquiv m).symm v, by simpa, by simp⟩⟩
/-- Cardinality of `rmColsOfSet L` equals `L.ncard`. -/
@[simp] theorem card_rmColsOfSet {m : ℕ} (L : Set (Fin m → ZMod 2)) :
    #(rmColsOfSet L) = L.ncard := by
  rw [← Set.ncard_coe_finset, ← (rmPointEquiv m).injective.injOn.ncard_image,
    rmPointEquiv_image_rmColsOfSet]
/-- `rmColsOfSet` is injective on `Set (Fin m → ZMod 2)`. -/
theorem rmColsOfSet_injective (m : ℕ) : Function.Injective (rmColsOfSet (m := m)) := by
  intro L₁ L₂ h
  simpa only [rmPointEquiv_image_rmColsOfSet] using
    congrArg (fun S : Finset (Fin (2 ^ m)) ↦ rmPointEquiv m '' (S : Set (Fin (2 ^ m)))) h
/-- Equality of `rmColsOfSet` is equivalent to equality of the underlying point sets. -/
@[simp] theorem rmColsOfSet_inj {m : ℕ} {L₁ L₂ : Set (Fin m → ZMod 2)} :
    rmColsOfSet L₁ = rmColsOfSet L₂ ↔ L₁ = L₂ := (rmColsOfSet_injective m).eq_iff
/-- Variant of `rmColsOfSet_inj`. -/
theorem rmColsOfSet_eq_iff {m : ℕ} {L₁ L₂ : Set (Fin m → ZMod 2)} :
    rmColsOfSet L₁ = rmColsOfSet L₂ ↔ L₁ = L₂ := rmColsOfSet_inj
/-- Subset inclusion on `rmColsOfSet` matches inclusion of the underlying point sets. -/
@[simp] theorem rmColsOfSet_subset_iff {m : ℕ} {L₁ L₂ : Set (Fin m → ZMod 2)} :
    rmColsOfSet L₁ ⊆ rmColsOfSet L₂ ↔ L₁ ⊆ L₂ := by
  refine ⟨fun h v hv ↦ ?_, fun h p hp ↦ mem_rmColsOfSet_iff.mpr (h (mem_rmColsOfSet_iff.mp hp))⟩
  have hp : (rmPointEquiv m).symm v ∈ rmColsOfSet L₁ := by
    rw [mem_rmColsOfSet_iff, Equiv.apply_symm_apply]; exact hv
  simpa [mem_rmColsOfSet_iff] using h hp
/-- Disjointness of `rmColsOfSet` matches disjointness of the underlying point sets. -/
theorem rmColsOfSet_disjoint_iff {m : ℕ} {L₁ L₂ : Set (Fin m → ZMod 2)} :
    Disjoint (rmColsOfSet L₁) (rmColsOfSet L₂) ↔ Disjoint L₁ L₂ := by
  rw [Finset.disjoint_left, Set.disjoint_left]
  refine ⟨fun h v hv₁ hv₂ ↦ ?_,
    fun h p hp₁ hp₂ ↦ h (mem_rmColsOfSet_iff.mp hp₁) (mem_rmColsOfSet_iff.mp hp₂)⟩
  have h₁ : (rmPointEquiv m).symm v ∈ rmColsOfSet L₁ := by
    rw [mem_rmColsOfSet_iff, Equiv.apply_symm_apply]; exact hv₁
  have h₂ : (rmPointEquiv m).symm v ∈ rmColsOfSet L₂ := by
    rw [mem_rmColsOfSet_iff, Equiv.apply_symm_apply]; exact hv₂
  exact h h₁ h₂
/-- `rmColsOfSet` commutes with set intersection. -/
@[simp] theorem rmColsOfSet_inter {m : ℕ} (L₁ L₂ : Set (Fin m → ZMod 2)) :
    rmColsOfSet (L₁ ∩ L₂) = rmColsOfSet L₁ ∩ rmColsOfSet L₂ := by ext p; simp
/-- `rmColsOfSet` commutes with set difference. -/
@[simp] theorem rmColsOfSet_sdiff {m : ℕ} (L₁ L₂ : Set (Fin m → ZMod 2)) :
    rmColsOfSet (L₁ \ L₂) = rmColsOfSet L₁ \ rmColsOfSet L₂ := by ext p; simp
/-- `rmColsOfSet` commutes with complementation. -/
@[simp] theorem rmColsOfSet_compl {m : ℕ} (L : Set (Fin m → ZMod 2)) :
    rmColsOfSet Lᶜ = (rmColsOfSet L)ᶜ := by ext p; simp
/-- `rmColsOfSet` commutes with symmetric difference. -/
@[simp] theorem rmColsOfSet_symmDiff {m : ℕ} (L₁ L₂ : Set (Fin m → ZMod 2)) :
    rmColsOfSet (symmDiff L₁ L₂) = symmDiff (rmColsOfSet L₁) (rmColsOfSet L₂) := by
  ext p; simp [Finset.mem_symmDiff, Set.mem_symmDiff]
/-- `rmColsOfSet` sends `∅` to `∅`. -/
@[simp] theorem rmColsOfSet_empty (m : ℕ) : rmColsOfSet (∅ : Set (Fin m → ZMod 2)) = ∅ := by
  ext p; simp
/-- `rmColsOfSet` sends `Set.univ` to `Finset.univ`. -/
@[simp] theorem rmColsOfSet_univ (m : ℕ) :
    rmColsOfSet (Set.univ : Set (Fin m → ZMod 2)) = Finset.univ := by ext p; simp
/-- The `ℓ`-dimensional coordinate-zero subspace where bits `ℓ ≤ k.1` vanish corresponds to
`{p | p.1 < 2^ℓ}`. -/
theorem rmColsOfSet_coordZeroFlat_lt {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    rmColsOfSet
        (coordZeroFlat (Finset.univ.filter fun k : Fin m ↦ ℓ ≤ k.1) : Set (Fin m → ZMod 2)) =
      Finset.univ.filter fun p : Fin (2 ^ m) ↦ p.1 < 2 ^ ℓ := by
  ext p; rw [mem_rmColsOfSet_iff, SetLike.mem_coe, mem_coordZeroFlat_iff, Finset.mem_filter]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (rmPointEquiv_lt_two_pow_iff hℓ p).symm

end PointEnumeration

/-! ### 2. Code dimension, shell bounds, and row-subset ordering -/

section DimensionAndRowOrder

/-- Dimension $\binom{m}{\le r} = \sum_{i = 0}^r \binom{m}{i}$ of $\mathrm{RM}(r, m)$. -/
@[expose] def rmDim (r m : ℕ) : ℕ := ∑ i ∈ Finset.range (r + 1), m.choose i
/-- Definitional formula for `Papers.arxiv_2501_13105.rmDim`. -/
theorem rmDim_def (r m : ℕ) : rmDim r m = ∑ i ∈ Finset.range (r + 1), m.choose i := (rfl)
/-- `rmDim r m` is always strictly positive. -/
@[simp] theorem rmDim_pos (r m : ℕ) : 0 < rmDim r m := by
  rw [rmDim_def, Finset.sum_range_succ']; simp
/-- `rmDim r m` is monotone in `r`. -/
theorem rmDim_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (m : ℕ) : rmDim r₁ m ≤ rmDim r₂ m := by
  rw [rmDim_def, rmDim_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hr 1))
/-- When `m ≤ r`, `rmDim r m = 2 ^ m`. -/
theorem rmDim_eq_two_pow_of_le {r m : ℕ} (hmr : m ≤ r) : rmDim r m = 2 ^ m := by
  rw [rmDim_def, ← Nat.sum_range_choose m]
  refine (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hmr 1))
    fun i hi hnot ↦ ?_).symm
  simp only [Finset.mem_range, not_lt] at hi hnot; exact Nat.choose_eq_zero_of_lt hnot

private def subsetToExp {m : ℕ} (S : Finset (Fin m)) : Fin m → ℕ :=
  fun k ↦ if k ∈ S then 1 else 0

private lemma subsetToExp_mem_reducedExponentsLE {r m : ℕ} {S : Finset (Fin m)} (hS : #S ≤ r) :
    subsetToExp S ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (r : ℤ) m := by
  rw [mem_reducedExponentsLE_iff, ZMod.card]
  refine ⟨fun k ↦ by by_cases hk : k ∈ S <;> simp [subsetToExp, hk], ?_⟩
  have hsum : (∑ k : Fin m, subsetToExp S k) = #S := by simp [subsetToExp]
  rw [← Nat.cast_sum, hsum]; exact Int.ofNat_le.mpr hS

private def expSubsetEquiv (r m : ℕ) :
    {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (r : ℤ) m} ≃
      {S : Finset (Fin m) // #S ≤ r} where
  toFun i := ⟨Finset.univ.filter fun k : Fin m ↦ i.1 k = 1, by
    have hlt2 (k : Fin m) : i.1 k < 2 :=
      lt_of_lt_of_eq ((mem_reducedExponentsLE_iff.mp i.2).1 k) (ZMod.card 2)
    have hsum := (mem_reducedExponentsLE_iff.mp i.2).2
    have hcard : #(Finset.univ.filter fun k : Fin m ↦ i.1 k = 1) = ∑ k : Fin m, i.1 k := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := hlt2 k; by_cases h1 : i.1 k = 1
      · simp [h1]
      · simp [h1]; omega
    rw [← Nat.cast_sum] at hsum; exact Int.ofNat_le.mp (hcard ▸ hsum)⟩
  invFun S := ⟨subsetToExp S.1, subsetToExp_mem_reducedExponentsLE S.2⟩
  left_inv i := Subtype.ext <| funext fun k ↦ by
    have hk : i.1 k < 2 := lt_of_lt_of_eq ((mem_reducedExponentsLE_iff.mp i.2).1 k) (ZMod.card 2)
    by_cases h1 : i.1 k = 1
    · simp [subsetToExp, h1]
    · simp [subsetToExp, h1]; omega
  right_inv S := Subtype.ext <| by ext k; by_cases hk : k ∈ S.1 <;> simp [subsetToExp, hk]

private lemma card_finset_card_le (r m : ℕ) :
    #(Finset.univ.filter fun S : Finset (Fin m) ↦ #S ≤ r) = rmDim r m := by
  have heq : (Finset.univ.filter fun S : Finset (Fin m) ↦ #S ≤ r) =
      (Finset.range (r + 1)).biUnion fun i ↦ (Finset.univ : Finset (Fin m)).powersetCard i := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨#S, h, rfl⟩, fun ⟨i, hi, hcard⟩ ↦ hcard ▸ hi⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ)
      fun i ↦ (Finset.univ : Finset (Fin m)).powersetCard i := fun _ _ _ _ hij ↦ by
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_powersetCard]
    intro S hSi hSj; exact hij (hSi.2.symm.trans hSj.2)
  rw [heq, Finset.card_biUnion hdisj, rmDim_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_subtype_card_le (r m : ℕ) :
    Fintype.card {S : Finset (Fin m) // #S ≤ r} = rmDim r m := by
  rw [Fintype.card_subtype, card_finset_card_le]

/-- Exact $\mathbb{F}_2$-dimension of `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem finrank_reedMullerCode_zmod_two (r m : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) = rmDim r m := by
  rw [finrank_reedMullerCode, ← reducedExponentsLE_def,
    ← Fintype.card_coe (reducedExponentsLE (Fintype.card (ZMod 2)) (r : ℤ) m),
    Fintype.card_congr (expSubsetEquiv r m), card_subtype_card_le]

/-- 0-based starting index $\sum_{i = 0}^{\ell - 1} \binom{m}{i}$ of the degree-$\ell$ shell. -/
@[expose] def rmOrderStart (m ℓ : ℕ) : ℕ := ∑ i ∈ Finset.range ℓ, m.choose i
/-- Definitional formula for `Papers.arxiv_2501_13105.rmOrderStart`. -/
theorem rmOrderStart_def (m ℓ : ℕ) : rmOrderStart m ℓ = ∑ i ∈ Finset.range ℓ, m.choose i := (rfl)
/-- 0-based exclusive ending index $\sum_{i = 0}^{\ell} \binom{m}{i}$ of the degree-$\ell$ shell. -/
@[expose] def rmOrderEnd (m ℓ : ℕ) : ℕ := ∑ i ∈ Finset.range (ℓ + 1), m.choose i
/-- Definitional formula for `Papers.arxiv_2501_13105.rmOrderEnd`. -/
theorem rmOrderEnd_def (m ℓ : ℕ) :
    rmOrderEnd m ℓ = ∑ i ∈ Finset.range (ℓ + 1), m.choose i := (rfl)
/-- `rmOrderEnd m ℓ` splits as `rmOrderStart m ℓ + m.choose ℓ`. -/
theorem rmOrderEnd_eq_add_choose (m ℓ : ℕ) :
    rmOrderEnd m ℓ = rmOrderStart m ℓ + m.choose ℓ := by
  rw [rmOrderEnd_def, Finset.sum_range_succ, rmOrderStart_def]
/-- `rmOrderEnd m ℓ` equals `rmDim ℓ m`. -/
theorem rmOrderEnd_eq_rmDim (m ℓ : ℕ) : rmOrderEnd m ℓ = rmDim ℓ m := (rfl)
/-- The starting index of shell `ℓ + 1` equals the ending index of shell `ℓ`. -/
theorem rmOrderStart_succ_eq_rmOrderEnd (m ℓ : ℕ) :
    rmOrderStart m (ℓ + 1) = rmOrderEnd m ℓ := (rfl)
/-- Shell `0` starts at index `0`. -/
@[simp] theorem rmOrderStart_zero (m : ℕ) : rmOrderStart m 0 = 0 := by simp [rmOrderStart]
/-- Shell `0` ends at index `1`. -/
@[simp] theorem rmOrderEnd_zero (m : ℕ) : rmOrderEnd m 0 = 1 := by simp [rmOrderEnd]
/-- `rmOrderEnd m ℓ` is always strictly positive. -/
theorem rmOrderEnd_pos (m ℓ : ℕ) : 0 < rmOrderEnd m ℓ := by
  rw [rmOrderEnd_eq_rmDim]; exact rmDim_pos ℓ m
/-- For `ℓ ≤ r`, `rmOrderEnd m ℓ ≤ rmDim r m`. -/
theorem rmOrderEnd_le_rmDim {r m ℓ : ℕ} (hℓ : ℓ ≤ r) : rmOrderEnd m ℓ ≤ rmDim r m := by
  rw [rmOrderEnd_eq_rmDim]; exact rmDim_mono hℓ m

/-- Integer bitmask $\sum_{k \in S} 2^{k}$ of a finite coordinate subset `S : Finset (Fin m)`. -/
@[expose] def finsetBitmask {m : ℕ} (S : Finset (Fin m)) : ℕ := ∑ k ∈ S, 2 ^ k.1
/-- Definitional formula for `Papers.arxiv_2501_13105.finsetBitmask`. -/
theorem finsetBitmask_def {m : ℕ} (S : Finset (Fin m)) :
    finsetBitmask S = ∑ k ∈ S, 2 ^ k.1 := (rfl)

private lemma finsetBitmask_eq_symm_val {m : ℕ} (S : Finset (Fin m)) :
    finsetBitmask S = ((rmPointEquiv m).symm fun k ↦ if k ∈ S then 1 else 0).1 := by
  classical
  rw [finsetBitmask_def, rmPointEquiv_symm_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hf : Finset.univ.filter (· ∈ S) = S := by ext k; simp
  have h1 : (∑ k ∈ S, ((if k ∈ S then (1 : ZMod 2) else 0)).val * 2 ^ k.1) = ∑ k ∈ S, 2 ^ k.1 :=
    Finset.sum_congr rfl fun k hk ↦ by simp [hk, ZMod.val_one]
  have h2 : (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k ∉ S),
      ((if k ∈ S then (1 : ZMod 2) else 0)).val * 2 ^ k.1) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
  rw [hf, h1, h2, add_zero]

/-- `finsetBitmask` is injective on `Finset (Fin m)`. -/
theorem finsetBitmask_injective (m : ℕ) : Function.Injective (finsetBitmask (m := m)) := by
  intro S₁ S₂ h
  have hsymm : ((rmPointEquiv m).symm fun k ↦ if k ∈ S₁ then 1 else 0) =
      ((rmPointEquiv m).symm fun k ↦ if k ∈ S₂ then 1 else 0) :=
    Fin.ext (by simpa only [← finsetBitmask_eq_symm_val] using h)
  have hv := (rmPointEquiv m).symm.injective hsymm
  ext k; have hk := congrFun hv k
  by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [h1, h2] at hk ⊢

/-- Every subset `S : Finset (Fin m)` satisfies `finsetBitmask S < 2 ^ m`. -/
theorem finsetBitmask_lt_two_pow {m : ℕ} (S : Finset (Fin m)) : finsetBitmask S < 2 ^ m := by
  rw [finsetBitmask_eq_symm_val]; exact ((rmPointEquiv m).symm _).2

private def rmRowKey {m : ℕ} (S : Finset (Fin m)) : ℕ ×ₗ OrderDual ℕ :=
  toLex (#S, OrderDual.toDual (finsetBitmask S))

private lemma rmRowKey_injective (m : ℕ) : Function.Injective (rmRowKey (m := m)) := by
  intro S₁ S₂ h; exact finsetBitmask_injective m
    (congrArg (fun x : ℕ ×ₗ OrderDual ℕ ↦ OrderDual.ofDual (ofLex x).2) h)

private lemma card_image_rmRowKey (r m : ℕ) :
    #(Finset.univ.image fun S : {S : Finset (Fin m) // #S ≤ r} ↦ rmRowKey S.1) = rmDim r m := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (rmRowKey_injective m h)),
    Finset.card_univ, card_subtype_card_le]

private lemma coe_image_rmRowKey (r m : ℕ) :
    ((Finset.univ.image fun S : {S : Finset (Fin m) // #S ≤ r} ↦ rmRowKey S.1 :
        Finset (ℕ ×ₗ OrderDual ℕ)) : Set (ℕ ×ₗ OrderDual ℕ)) =
      Set.range fun S : {S : Finset (Fin m) // #S ≤ r} ↦ rmRowKey S.1 := by ext x; simp

/-- Canonical enumeration of row subsets `S : Finset (Fin m)` with `#S ≤ r`, ordered by ascending
degree `#S` and within each shell by descending `finsetBitmask S`. -/
noncomputable def rmRowSubset (r m : ℕ) : Fin (rmDim r m) ≃ {S : Finset (Fin m) // #S ≤ r} :=
  let f : {S : Finset (Fin m) // #S ≤ r} → ℕ ×ₗ OrderDual ℕ := fun S ↦ rmRowKey S.1
  let hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (rmRowKey_injective m h)
  ((Finset.univ.image f).orderIsoOfFin (card_image_rmRowKey r m)).toEquiv.trans
    ((Set.equivOfEq (coe_image_rmRowKey r m)).trans (Equiv.ofInjective f hf).symm)

private lemma rmRowKey_rmRowSubset (r m : ℕ) (i : Fin (rmDim r m)) :
    rmRowKey (rmRowSubset r m i).1 =
      ((Finset.univ.image fun S : {S : Finset (Fin m) // #S ≤ r} ↦ rmRowKey S.1).orderIsoOfFin
        (card_image_rmRowKey r m) i).1 := by
  let f : {S : Finset (Fin m) // #S ≤ r} → ℕ ×ₗ OrderDual ℕ := fun S ↦ rmRowKey S.1
  let hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (rmRowKey_injective m h)
  let iso := (Finset.univ.image f).orderIsoOfFin (card_image_rmRowKey r m)
  have h1 : f (rmRowSubset r m i) = (Equiv.ofInjective f hf ((Equiv.ofInjective f hf).symm
      (Set.equivOfEq (coe_image_rmRowKey r m) (iso i)))).1 := rfl
  rw [Equiv.apply_symm_apply] at h1; exact h1

/-- Every row index `j : Fin (rmDim r m)` corresponds to a subset of cardinality at most `r`. -/
theorem rmRowSubset_card_le {r m : ℕ} (j : Fin (rmDim r m)) : #(rmRowSubset r m j).1 ≤ r :=
  (rmRowSubset r m j).2

/-- Strict order comparison under `rmRowSubset r m` matches `toLex (#S, toDual (finsetBitmask S))`
in `ℕ ×ₗ OrderDual ℕ`. -/
theorem rmRowSubset_lt_iff {r m : ℕ} (i j : Fin (rmDim r m)) :
    i < j ↔
      toLex (#(rmRowSubset r m i).1, OrderDual.toDual (finsetBitmask (rmRowSubset r m i).1)) <
        toLex (#(rmRowSubset r m j).1, OrderDual.toDual (finsetBitmask (rmRowSubset r m j).1)) := by
  let iso := (Finset.univ.image fun S : {S : Finset (Fin m) // #S ≤ r} ↦ rmRowKey S.1).orderIsoOfFin
    (card_image_rmRowKey r m)
  change i < j ↔ rmRowKey (rmRowSubset r m i).1 < rmRowKey (rmRowSubset r m j).1
  rw [rmRowKey_rmRowSubset, rmRowKey_rmRowSubset,
    show (iso i : ℕ ×ₗ OrderDual ℕ) < (iso j : ℕ ×ₗ OrderDual ℕ) ↔ iso i < iso j from
      Subtype.coe_lt_coe, iso.lt_iff_lt]

/-- Subset cardinality `#(rmRowSubset r m j).1` is monotone in the row index `j`. -/
theorem rmRowSubset_card_mono {r m : ℕ} {i j : Fin (rmDim r m)} (hij : i ≤ j) :
    #(rmRowSubset r m i).1 ≤ #(rmRowSubset r m j).1 := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [rmRowSubset_lt_iff, Prod.Lex.toLex_lt_toLex'] at hlt; exact hlt.1

private lemma downward_finset_eq_filter_lt {N K : ℕ} (A : Finset (Fin N)) (hK : K ≤ N)
    (hcard : #A = K) (hdown : ∀ {i j : Fin N}, i ≤ j → j ∈ A → i ∈ A) :
    A = Finset.univ.filter fun j : Fin N ↦ j.1 < K := by
  have hsub : A ⊆ Finset.univ.filter fun j : Fin N ↦ j.1 < K := fun j hj ↦ by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j, ?_⟩; by_contra hge; push Not at hge
    have hcard_le := Finset.card_le_card (s := Finset.univ.filter fun i : Fin N ↦ i.1 < j.1 + 1)
      fun i hi ↦ hdown (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ (Finset.mem_filter.mp hi).2)) hj
    rw [card_filter_lt_eq (Nat.succ_le_of_lt j.2), hcard] at hcard_le; omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_filter_lt_eq hK])

/-- Prefix characterization: `#(rmRowSubset r m j).1 ≤ ℓ` iff `j.1 < rmOrderEnd m ℓ` (`ℓ ≤ r`). -/
theorem card_rmRowSubset_le_iff {r m ℓ : ℕ} (hℓ : ℓ ≤ r) (j : Fin (rmDim r m)) :
    #(rmRowSubset r m j).1 ≤ ℓ ↔ j.1 < rmOrderEnd m ℓ := by
  let A := Finset.univ.filter fun i : Fin (rmDim r m) ↦ #(rmRowSubset r m i).1 ≤ ℓ
  have hcard : #A = rmOrderEnd m ℓ := by
    have hbij : #A = #(Finset.univ.filter fun S : Finset (Fin m) ↦ #S ≤ ℓ) :=
      Finset.card_bij (fun i _ ↦ (rmRowSubset r m i).1)
        (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ (rmRowSubset r m).injective (Subtype.ext h))
        (fun S hS ↦ ⟨(rmRowSubset r m).symm ⟨S, (Finset.mem_filter.mp hS).2.trans hℓ⟩,
          by simp [A, (Finset.mem_filter.mp hS).2], by simp⟩)
    rw [hbij, card_finset_card_le, ← rmOrderEnd_eq_rmDim]
  have hA := downward_finset_eq_filter_lt A (rmOrderEnd_le_rmDim hℓ) hcard fun hab hb ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (rmRowSubset_card_mono hab).trans (Finset.mem_filter.mp hb).2⟩
  simpa [A] using show j ∈ A ↔ j ∈ Finset.univ.filter fun i : Fin (rmDim r m) ↦ i.1 < rmOrderEnd m ℓ
    from hA ▸ Iff.rfl

/-- Exact shell characterization: `#(rmRowSubset r m j).1 = ℓ` iff `j.1` lies in
`[rmOrderStart m ℓ, rmOrderEnd m ℓ)`. -/
theorem card_rmRowSubset_eq_iff {r m ℓ : ℕ} (hℓ : ℓ ≤ r) (j : Fin (rmDim r m)) :
    #(rmRowSubset r m j).1 = ℓ ↔ rmOrderStart m ℓ ≤ j.1 ∧ j.1 < rmOrderEnd m ℓ := by
  cases ℓ with
  | zero => simpa [Nat.le_zero] using card_rmRowSubset_le_iff hℓ j
  | succ ℓ =>
    have h1 := card_rmRowSubset_le_iff hℓ j
    have h2 := card_rmRowSubset_le_iff (Nat.le_of_succ_le hℓ) j
    rw [rmOrderStart_succ_eq_rmOrderEnd]; omega

/-- Row `0` always corresponds to `∅` (constant row `1`). -/
theorem rmRowSubset_zero (r m : ℕ) : (rmRowSubset r m ⟨0, rmDim_pos r m⟩).1 = ∅ := by
  rw [← Finset.card_eq_zero, card_rmRowSubset_eq_iff (Nat.zero_le r)]; simp

private lemma finsetBitmask_split {m : ℕ} (A B : Finset (Fin m)) :
    finsetBitmask A = (∑ k ∈ A \ B, 2 ^ k.1) + ∑ k ∈ A ∩ B, 2 ^ k.1 := by
  have hs := Finset.sum_sdiff (f := fun k : Fin m ↦ 2 ^ k.1) (Finset.inter_subset_left : A ∩ B ⊆ A)
  have hdiff : A \ (A ∩ B) = A \ B := by ext k; simp
  rw [hdiff] at hs; exact hs.symm

private lemma finsetBitmask_filter_lt {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    finsetBitmask (Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ) = 2 ^ ℓ - 1 := by
  rw [finsetBitmask_def, filter_lt_eq_image_castLE hℓ,
    Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hℓ hab)]
  exact sum_two_pow_fin ℓ

private lemma finsetBitmask_filter_lt_lt {m ℓ : ℕ} (hℓ : ℓ ≤ m) {S : Finset (Fin m)}
    (hcard : #S = ℓ) (hne : S ≠ Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ) :
    finsetBitmask (Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ) < finsetBitmask S := by
  let S₀ : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ
  have hS₀_card : #S₀ = ℓ := card_filter_lt_eq hℓ
  have hnotsub : ¬ S ⊆ S₀ := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hS₀_card]))
  rw [Finset.not_subset] at hnotsub; rcases hnotsub with ⟨x, hxS, hxS₀⟩
  have hx_ge : ℓ ≤ x.1 := by
    by_contra hlt; exact hxS₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
  have hright : 2 ^ ℓ ≤ ∑ k ∈ S \ S₀, 2 ^ k.1 := calc
    2 ^ ℓ ≤ 2 ^ x.1 := Nat.pow_le_pow_right (by omega) hx_ge
    _ ≤ ∑ k ∈ S \ S₀, 2 ^ k.1 := Finset.single_le_sum (f := fun k : Fin m ↦ 2 ^ k.1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hxS, hxS₀⟩)
  have hleft : ∑ k ∈ S₀ \ S, 2 ^ k.1 < 2 ^ ℓ := by
    have hsub := Finset.sum_le_sum_of_subset (f := fun k : Fin m ↦ 2 ^ k.1)
      (Finset.sdiff_subset : S₀ \ S ⊆ S₀)
    have hbm := finsetBitmask_filter_lt hℓ
    change finsetBitmask S₀ = 2 ^ ℓ - 1 at hbm; rw [finsetBitmask_def] at hbm
    have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by omega)
    omega
  rw [finsetBitmask_split S₀ S, finsetBitmask_split S S₀, Finset.inter_comm S S₀]; omega

/-- The last row in degree shell `ℓ` (at index `rmOrderEnd m ℓ - 1`, for `ℓ ≤ r`, `ℓ ≤ m`)
corresponds to `{k : Fin m | k.1 < ℓ}` (`a_{12...ℓ}`). -/
theorem rmRowSubset_last_of_le {r m ℓ : ℕ} (hℓr : ℓ ≤ r) (hℓm : ℓ ≤ m) :
    (rmRowSubset r m ⟨rmOrderEnd m ℓ - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt (rmOrderEnd_pos m ℓ) Nat.one_pos)
        (rmOrderEnd_le_rmDim hℓr)⟩).1 = Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ := by
  let S₀ : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ
  have hS₀_card : #S₀ = ℓ := card_filter_lt_eq hℓm
  let j_last : Fin (rmDim r m) :=
    ⟨rmOrderEnd m ℓ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (rmOrderEnd_pos m ℓ) Nat.one_pos)
      (rmOrderEnd_le_rmDim hℓr)⟩
  let j₀ : Fin (rmDim r m) := (rmRowSubset r m).symm ⟨S₀, hS₀_card ▸ hℓr⟩
  have hj₀_le : j₀ ≤ j_last := Fin.mk_le_mk.mpr (Nat.le_pred_of_lt
    ((card_rmRowSubset_le_iff hℓr j₀).mp (by simp [j₀, hS₀_card])))
  have hj_last_le : j_last ≤ j₀ := by
    by_contra hlt; push Not at hlt
    have hj_last_card : #(rmRowSubset r m j_last).1 ≤ ℓ :=
      (card_rmRowSubset_le_iff hℓr j_last).mpr (Nat.sub_lt (rmOrderEnd_pos m ℓ) Nat.one_pos)
    rw [rmRowSubset_lt_iff, Prod.Lex.toLex_lt_toLex'] at hlt
    have hS₀_eq : (rmRowSubset r m j₀).1 = S₀ := by simp [j₀]
    dsimp only at hlt; rw [hS₀_eq, hS₀_card] at hlt
    have hcard_eq : #(rmRowSubset r m j_last).1 = ℓ := le_antisymm hj_last_card hlt.1
    have hne : (rmRowSubset r m j_last).1 ≠ S₀ := fun heq ↦ by
      have hlt2 := hlt.2 hcard_eq.symm; rw [heq] at hlt2; exact lt_irrefl _ hlt2
    exact absurd ((finsetBitmask_filter_lt_lt hℓm hcard_eq hne).trans (hlt.2 hcard_eq.symm))
      (lt_irrefl _)
  change (rmRowSubset r m j_last).1 = S₀; rw [le_antisymm hj_last_le hj₀_le]; simp [j₀]

/-- Degree order of row/object `j : Fin (rmDim r m)` in the canonical generator matrix. -/
noncomputable def rmObjectOrder (r m : ℕ) (j : Fin (rmDim r m)) : ℕ := #(rmRowSubset r m j).1
/-- Definitional formula for `Papers.arxiv_2501_13105.rmObjectOrder`. -/
theorem rmObjectOrder_def (r m : ℕ) (j : Fin (rmDim r m)) :
    rmObjectOrder r m j = #(rmRowSubset r m j).1 := (rfl)
/-- `rmObjectOrder r m j` is at most `r`. -/
theorem rmObjectOrder_le (r m : ℕ) (j : Fin (rmDim r m)) : rmObjectOrder r m j ≤ r :=
  rmRowSubset_card_le j
/-- `rmObjectOrder r m j` is at most the ambient geometry dimension `m`. -/
theorem rmObjectOrder_le_dim (r m : ℕ) (j : Fin (rmDim r m)) : rmObjectOrder r m j ≤ m := by
  simpa [rmObjectOrder_def] using (rmRowSubset r m j).1.card_le_univ
/-- Exact shell characterization of `rmObjectOrder r m j = ℓ`. -/
theorem rmObjectOrder_eq_iff {r m ℓ : ℕ} (hℓ : ℓ ≤ r) (j : Fin (rmDim r m)) :
    rmObjectOrder r m j = ℓ ↔ rmOrderStart m ℓ ≤ j.1 ∧ j.1 < rmOrderEnd m ℓ :=
  card_rmRowSubset_eq_iff hℓ j
/-- Prefix characterization of `rmObjectOrder r m j ≤ ℓ`. -/
theorem rmObjectOrder_le_iff {r m ℓ : ℕ} (hℓ : ℓ ≤ r) (j : Fin (rmDim r m)) :
    rmObjectOrder r m j ≤ ℓ ↔ j.1 < rmOrderEnd m ℓ :=
  card_rmRowSubset_le_iff hℓ j
/-- `rmObjectOrder r m j` is the greatest `ℓ ≤ r` with `rmOrderStart m ℓ ≤ j.1`. -/
theorem rmObjectOrder_eq_max_lt (r m : ℕ) (j : Fin (rmDim r m)) :
    IsGreatest {ℓ : ℕ | ℓ ≤ r ∧ rmOrderStart m ℓ ≤ j.1} (rmObjectOrder r m j) := by
  refine ⟨⟨rmObjectOrder_le r m j, ((rmObjectOrder_eq_iff (rmObjectOrder_le r m j) j).mp rfl).1⟩,
    fun ℓ ⟨_, hstart⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hlt_end := (rmObjectOrder_le_iff (rmObjectOrder_le r m j) j).mp le_rfl
  have hsucc : rmOrderEnd m (rmObjectOrder r m j) ≤ rmOrderStart m ℓ := by
    rw [← rmOrderStart_succ_eq_rmOrderEnd, rmOrderStart_def, rmOrderStart_def]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
  omega

end DimensionAndRowOrder

/-! ### 3. Canonical Reed–Muller generator matrix and duality bridges -/

section GeneratorMatrix

/-- Canonical generator matrix $\mathbf{G}_{\mathrm{RM}(r, m)}$ of $\mathrm{RM}(r, m)$. -/
noncomputable def rmGenMatrix (r m : ℕ) : Matrix (Fin (rmDim r m)) (Fin (2 ^ m)) (ZMod 2) :=
  Matrix.of fun j p ↦ flatIndicator (ZMod 2)
    (coordOneFlat (rmRowSubset r m j).1 : Set (Fin m → ZMod 2)) (rmPointEquiv m p)
/-- Definitional formula for `Papers.arxiv_2501_13105.rmGenMatrix`. -/
theorem rmGenMatrix_def (r m : ℕ) : rmGenMatrix r m = Matrix.of fun j p ↦ flatIndicator (ZMod 2)
    (coordOneFlat (rmRowSubset r m j).1 : Set (Fin m → ZMod 2)) (rmPointEquiv m p) := (rfl)
/-- Entry evaluation of `Papers.arxiv_2501_13105.rmGenMatrix`. -/
@[simp, grind =] theorem rmGenMatrix_apply (r m : ℕ) (j : Fin (rmDim r m)) (p : Fin (2 ^ m)) :
    rmGenMatrix r m j p = flatIndicator (ZMod 2)
      (coordOneFlat (rmRowSubset r m j).1 : Set (Fin m → ZMod 2)) (rmPointEquiv m p) := (rfl)
/-- Entry evaluation of `rmGenMatrix` via `monomialFun`. -/
theorem rmGenMatrix_apply_monomialFun (r m : ℕ) (j : Fin (rmDim r m)) (p : Fin (2 ^ m)) :
    rmGenMatrix r m j p = monomialFun (ZMod 2)
      (fun k ↦ if k ∈ (rmRowSubset r m j).1 then 1 else 0) (rmPointEquiv m p) := by
  rw [rmGenMatrix_apply, ← monomialFun_indicator_eq_flatIndicator_coordOneFlat]

/-- Entry evaluation of `rmGenMatrix` as $\prod_{k \in S_j} (\mathrm{rmPointEquiv}\, m\, p)_k$. -/
theorem rmGenMatrix_apply_prod (r m : ℕ) (j : Fin (rmDim r m)) (p : Fin (2 ^ m)) :
    rmGenMatrix r m j p = ∏ k ∈ (rmRowSubset r m j).1, rmPointEquiv m p k := by
  rw [rmGenMatrix_apply]; classical
  rw [flatIndicator_apply, coe_coordOneFlat, Set.mem_ofPred_eq]
  by_cases h : ∀ k ∈ (rmRowSubset r m j).1, rmPointEquiv m p k = 1
  · rw [ite_eq_left h]; exact (Finset.prod_eq_one h).symm
  · rw [ite_eq_right h]; push Not at h; rcases h with ⟨k₀, hk₀, hne⟩
    have hz : rmPointEquiv m p k₀ = 0 :=
      (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (rmPointEquiv m p k₀) |>.elim id (absurd · hne)
    exact (Finset.prod_eq_zero hk₀ hz).symm

/-- Each row of `rmGenMatrix r m` is the `rmPointEquiv m`-reindexed indicator of `coordOneFlat`. -/
theorem rmGenMatrix_row_eq_flatIndicator (r m : ℕ) (j : Fin (rmDim r m)) :
    (rmGenMatrix r m).row j = flatIndicator (ZMod 2)
      (coordOneFlat (rmRowSubset r m j).1 : Set (Fin m → ZMod 2)) ∘ rmPointEquiv m := by
  ext p; simp [rmGenMatrix_apply]

private lemma rmGenMatrix_row_eq_funCongrLeft_basis (r m : ℕ) (j : Fin (rmDim r m)) :
    (rmGenMatrix r m).row j = LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (rmPointEquiv m)
      ((reedMullerCodeBasis (ZMod 2) (r : ℤ) m ((expSubsetEquiv r m).symm (rmRowSubset r m j)) :
        reedMullerCode (ZMod 2) (r : ℤ) m) : (Fin m → ZMod 2) → ZMod 2) := by
  ext p; rw [rmGenMatrix_row_eq_flatIndicator, Function.comp_apply,
    LinearEquiv.funCongrLeft_apply, coe_reedMullerCodeBasis_apply]
  change flatIndicator (ZMod 2) (coordOneFlat (rmRowSubset r m j).1 : Set (Fin m → ZMod 2))
      (rmPointEquiv m p) =
    monomialFun (ZMod 2) (subsetToExp (rmRowSubset r m j).1) (rmPointEquiv m p)
  rw [← monomialFun_indicator_eq_flatIndicator_coordOneFlat]; rfl

/-- Unconditionally for all `r m : ℕ`, the rows of `rmGenMatrix r m` are linearly independent. -/
theorem linearIndependent_rmGenMatrix_row (r m : ℕ) :
    LinearIndependent (ZMod 2) (rmGenMatrix r m).row := by
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (rmPointEquiv m)
  let e := (rmRowSubset r m).trans (expSubsetEquiv r m).symm
  rw [show (rmGenMatrix r m).row = fun j ↦ φ ((reedMullerCodeBasis (ZMod 2) (r : ℤ) m (e j) :
      reedMullerCode (ZMod 2) (r : ℤ) m) : (Fin m → ZMod 2) → ZMod 2) from
    funext (rmGenMatrix_row_eq_funCongrLeft_basis r m)]
  have hli₀ := (reedMullerCodeBasis (ZMod 2) (r : ℤ) m).linearIndependent.map'
    (reedMullerCode (ZMod 2) (r : ℤ) m).subtype
    (LinearMap.ker_eq_bot.mpr (reedMullerCode (ZMod 2) (r : ℤ) m).subtype_injective)
  exact (hli₀.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)).comp e e.injective

/-- Unconditionally for all `r m : ℕ`, `rmGenMatrix r m` generates
`reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)`. -/
theorem generatedBy_rmGenMatrix (r m : ℕ) :
    (rmGenMatrix r m).generatedBy =
      reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) := by
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (rmPointEquiv m)
  let e := (rmRowSubset r m).trans (expSubsetEquiv r m).symm
  have hrange : Set.range (rmGenMatrix r m).row =
      φ.toLinearMap '' Set.range fun i ↦ ((reedMullerCodeBasis (ZMod 2) (r : ℤ) m i :
        reedMullerCode (ZMod 2) (r : ℤ) m) : (Fin m → ZMod 2) → ZMod 2) := by
    ext y; simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_coe]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨_, ⟨e j, rfl⟩, hj ▸ (rmGenMatrix_row_eq_funCongrLeft_basis r m j).symm⟩,
      fun ⟨_, ⟨i, rfl⟩, hy⟩ ↦ ⟨e.symm i, by
        simpa [e, φ, ← hy] using rmGenMatrix_row_eq_funCongrLeft_basis r m (e.symm i)⟩⟩
  have hspan : Submodule.span (ZMod 2) (Set.range fun i ↦
      ((reedMullerCodeBasis (ZMod 2) (r : ℤ) m i :
        reedMullerCode (ZMod 2) (r : ℤ) m) : (Fin m → ZMod 2) → ZMod 2)) =
      reedMullerCode (ZMod 2) (r : ℤ) m :=
    (Submodule.span_range_subtype_eq_top_iff _ fun i ↦ (reedMullerCodeBasis _ _ _ i).2).1
      (reedMullerCodeBasis (ZMod 2) (r : ℤ) m).span_eq
  rw [Matrix.generatedBy_eq_span_rows, hrange, ← Submodule.map_span, hspan, ← reindex_def]

/-- `rmGenMatrix r m` is a generator matrix for
`reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)`. -/
theorem isGeneratorMatrix_rmGenMatrix (r m : ℕ) :
    LinearCode.IsGeneratorMatrix
      (reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)) (rmGenMatrix r m) := by
  rw [LinearCode.isGeneratorMatrix_def, generatedBy_rmGenMatrix]

/-- Canonical linear encoding equivalence between `Fin (rmDim r m) → ZMod 2` and the reindexed
binary Reed–Muller code `reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m)`. -/
noncomputable def rmEncodingEquiv (r m : ℕ) :
    (Fin (rmDim r m) → ZMod 2) ≃ₗ[ZMod 2]
      reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (rmPointEquiv m) :=
  (isGeneratorMatrix_rmGenMatrix r m).encodingEquiv (linearIndependent_rmGenMatrix_row r m)

/-- Applying `rmEncodingEquiv r m` to `a` produces `a ᵥ* rmGenMatrix r m`. -/
@[simp] theorem rmEncodingEquiv_apply (r m : ℕ) (a : Fin (rmDim r m) → ZMod 2) :
    (rmEncodingEquiv r m a : Fin (2 ^ m) → ZMod 2) = a ᵥ* rmGenMatrix r m :=
  (isGeneratorMatrix_rmGenMatrix r m).coe_encodingEquiv_apply
    (linearIndependent_rmGenMatrix_row r m) a

/-- Summing `a ᵥ* rmGenMatrix r m` over `R` equals `a ⬝ᵥ ∑ p ∈ R, (rmGenMatrix r m).col p`. -/
theorem vecMul_rmGenMatrix_dotProduct_col {r m : ℕ} (a : Fin (rmDim r m) → ZMod 2)
    (R : Finset (Fin (2 ^ m))) :
    ∑ p ∈ R, (a ᵥ* rmGenMatrix r m) p = a ⬝ᵥ ∑ p ∈ R, (rmGenMatrix r m).col p := by
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.col_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- If `∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1`, summing over `R` recovers `a j`. -/
theorem vecMul_rmGenMatrix_sum_col {r m : ℕ} {R : Finset (Fin (2 ^ m))} {j : Fin (rmDim r m)}
    (hR : ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1) (a : Fin (rmDim r m) → ZMod 2) :
    ∑ p ∈ R, (a ᵥ* rmGenMatrix r m) p = a j := by
  rw [vecMul_rmGenMatrix_dotProduct_col, hR, dotProduct_single, mul_one]

/-- `∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1` iff `∑ p ∈ R, (a ᵥ* G) p = a j` for all
`a`. -/
theorem sum_col_rmGenMatrix_eq_piSingle_iff_forall_vecMul {r m : ℕ} (R : Finset (Fin (2 ^ m)))
    (j : Fin (rmDim r m)) :
    ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ↔
      ∀ a : Fin (rmDim r m) → ZMod 2, ∑ p ∈ R, (a ᵥ* rmGenMatrix r m) p = a j := by
  refine ⟨fun hR ↦ vecMul_rmGenMatrix_sum_col hR, fun hall ↦ funext fun i ↦ ?_⟩
  have hi := hall (Pi.single i 1)
  rw [vecMul_rmGenMatrix_dotProduct_col, single_dotProduct, one_mul] at hi
  rw [hi, Pi.single_apply, Pi.single_apply]
  by_cases hij : i = j <;> [simp [hij]; simp [hij, Ne.symm hij]]

/-- Left-multiplying `rmGenMatrix r m` by `flatIndicator (ZMod 2) (R : Set _)` yields
`∑ p ∈ R, (rmGenMatrix r m).col p`. -/
theorem rmGenMatrix_mulVec_flatIndicator (r m : ℕ) (R : Finset (Fin (2 ^ m))) :
    (rmGenMatrix r m) *ᵥ flatIndicator (ZMod 2) (R : Set (Fin (2 ^ m))) =
      ∑ p ∈ R, (rmGenMatrix r m).col p := by
  ext i; rw [Matrix.mulVec_apply, dotProduct, Finset.sum_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
  have h1 : ∑ p ∈ Finset.univ.filter (· ∈ R),
      (rmGenMatrix r m).row i p * flatIndicator (ZMod 2) (R : Set (Fin (2 ^ m))) p =
      ∑ p ∈ R, (rmGenMatrix r m).col p i := by
    rw [show Finset.univ.filter (· ∈ R) = R from by ext p; simp]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [Finset.mem_coe.mpr hp]
  have h2 : ∑ p ∈ Finset.univ.filter (fun p ↦ p ∉ R),
      (rmGenMatrix r m).row i p * flatIndicator (ZMod 2) (R : Set (Fin (2 ^ m))) p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
  rw [h1, h2, add_zero]

/-- The `i`-th entry of `(rmGenMatrix r m) *ᵥ flatIndicator (ZMod 2) (R : Set _)` equals the dot
product of the `i`-th row flat indicator against `rmPointEquiv m '' (R : Set _)`. -/
theorem dotProduct_rmGenMatrix_row_flatIndicator {r m : ℕ} (R : Finset (Fin (2 ^ m)))
    (i : Fin (rmDim r m)) :
    ((rmGenMatrix r m) *ᵥ flatIndicator (ZMod 2) (R : Set (Fin (2 ^ m)))) i =
      flatIndicator (ZMod 2) (coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ⬝ᵥ
        flatIndicator (ZMod 2) (rmPointEquiv m '' (R : Set (Fin (2 ^ m)))) := by
  rw [Matrix.mulVec_apply, dotProduct, dotProduct]
  refine Fintype.sum_equiv (rmPointEquiv m) _ _ fun p ↦ ?_
  rw [Matrix.row_apply, rmGenMatrix_apply]; congr 1
  by_cases hp : p ∈ R
  · have hmem : rmPointEquiv m p ∈ rmPointEquiv m '' (R : Set (Fin (2 ^ m))) :=
      ⟨p, Finset.mem_coe.mpr hp, rfl⟩
    exact (flatIndicator_of_mem (Finset.mem_coe.mpr hp)).trans (flatIndicator_of_mem hmem).symm
  · have hnot : rmPointEquiv m p ∉ rmPointEquiv m '' (R : Set (Fin (2 ^ m))) := by
      rintro ⟨q, hq, hqp⟩; exact hp ((rmPointEquiv m).injective hqp ▸ Finset.mem_coe.mp hq)
    exact (flatIndicator_of_notMem (Finset.mem_coe.mpr.mt hp)).trans
      (flatIndicator_of_notMem hnot).symm

/-- Column-sum recovery condition `∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1`
characterized via flat-indicator dot products against every row `coordOneFlat`. -/
theorem sum_col_rmGenMatrix_eq_piSingle_iff {r m : ℕ} (R : Finset (Fin (2 ^ m)))
    (j : Fin (rmDim r m)) :
    ∑ p ∈ R, (rmGenMatrix r m).col p = Pi.single j 1 ↔
      ∀ i : Fin (rmDim r m),
        flatIndicator (ZMod 2) (coordOneFlat (rmRowSubset r m i).1 : Set (Fin m → ZMod 2)) ⬝ᵥ
          flatIndicator (ZMod 2) (rmPointEquiv m '' (R : Set (Fin (2 ^ m)))) =
        if i = j then 1 else 0 := by
  rw [← rmGenMatrix_mulVec_flatIndicator, funext_iff]
  exact forall_congr' fun i ↦ by rw [dotProduct_rmGenMatrix_row_flatIndicator, Pi.single_apply]

/-- For `r + 1 ≤ m`, `x ∈ (rmGenMatrix r m).checkedBy` iff `x ∘ (rmPointEquiv m).symm` lies in
`reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m`. -/
theorem mem_checkedBy_rmGenMatrix_iff_mem_dual {r m : ℕ} (hrm : r + 1 ≤ m)
    (x : Fin (2 ^ m) → ZMod 2) :
    x ∈ (rmGenMatrix r m).checkedBy ↔
      x ∘ (rmPointEquiv m).symm ∈ reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, generatedBy_rmGenMatrix,
    euclideanDual_reindex, euclideanDual_reedMullerCode, ZMod.card]
  have hcast : (m : ℤ) * ((2 : ℕ) : ℤ) - (m : ℤ) - 1 - (r : ℤ) =
      ((m - r - 1 : ℕ) : ℤ) := by norm_num; omega
  rw [show (m : ℤ) * (((2 : ℕ) : ℤ) - 1) - 1 - (r : ℤ) = ((m - r - 1 : ℕ) : ℤ) from by
    rw [mul_sub, mul_one]; exact hcast, mem_reindex]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨x ∘ (rmPointEquiv m).symm, hx, fun p ↦ by simp⟩⟩
  rwa [show x ∘ (rmPointEquiv m).symm = y from funext fun v ↦ by
    rw [Function.comp_apply, ← hxy ((rmPointEquiv m).symm v), Equiv.apply_symm_apply]]

/-- Syndrome-vanishing formulation of `mem_checkedBy_rmGenMatrix_iff_mem_dual`. -/
theorem rmGenMatrix_mulVec_eq_zero_iff_mem_dual {r m : ℕ} (hrm : r + 1 ≤ m)
    (x : Fin (2 ^ m) → ZMod 2) :
    (rmGenMatrix r m) *ᵥ x = 0 ↔
      x ∘ (rmPointEquiv m).symm ∈ reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
  rw [← Matrix.mem_checkedBy_iff]; exact mem_checkedBy_rmGenMatrix_iff_mem_dual hrm x

private lemma flatIndicator_comp_symm_eq_image {m : ℕ} (S : Set (Fin (2 ^ m))) :
    flatIndicator (ZMod 2) S ∘ (rmPointEquiv m).symm =
      flatIndicator (ZMod 2) (rmPointEquiv m '' S) := by
  ext v; rw [Function.comp_apply]; by_cases hv : v ∈ rmPointEquiv m '' S
  · have hmem : (rmPointEquiv m).symm v ∈ S := by rcases hv with ⟨p, hp, rfl⟩; simpa using hp
    rw [flatIndicator_of_mem hmem, flatIndicator_of_mem hv]
  · have hnot : (rmPointEquiv m).symm v ∉ S := fun hmem ↦
      hv ⟨(rmPointEquiv m).symm v, hmem, (rmPointEquiv m).apply_symm_apply v⟩
    rw [flatIndicator_of_notMem hnot, flatIndicator_of_notMem hv]

/-- If `R₁` and `R₂` have equal column sums in `rmGenMatrix r m` (with `r + 1 ≤ m`), then the
point-image of `symmDiff R₁ R₂` lies in `reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m`. -/
theorem symmDiff_mem_dual_of_sum_col_eq {r m : ℕ} (hrm : r + 1 ≤ m)
    {R₁ R₂ : Finset (Fin (2 ^ m))}
    (heq : ∑ p ∈ R₁, (rmGenMatrix r m).col p = ∑ p ∈ R₂, (rmGenMatrix r m).col p) :
    flatIndicator (ZMod 2)
        (rmPointEquiv m '' ((symmDiff R₁ R₂ : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m)))) ∈
      reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
  rw [← flatIndicator_comp_symm_eq_image, ← rmGenMatrix_mulVec_eq_zero_iff_mem_dual hrm,
    Finset.coe_symmDiff, ← flatIndicator_add_zmod_two, Matrix.mulVec_add,
    rmGenMatrix_mulVec_flatIndicator, rmGenMatrix_mulVec_flatIndicator, heq]
  ext i; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _

/-- Disjoint-union variant of `symmDiff_mem_dual_of_sum_col_eq`. -/
theorem union_mem_dual_of_sum_col_eq {r m : ℕ} (hrm : r + 1 ≤ m)
    {R₁ R₂ : Finset (Fin (2 ^ m))} (hdisj : Disjoint R₁ R₂)
    (heq : ∑ p ∈ R₁, (rmGenMatrix r m).col p = ∑ p ∈ R₂, (rmGenMatrix r m).col p) :
    flatIndicator (ZMod 2)
        (rmPointEquiv m '' ((R₁ ∪ R₂ : Finset (Fin (2 ^ m))) : Set (Fin (2 ^ m)))) ∈
      reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
  have hsd : symmDiff R₁ R₂ = R₁ ∪ R₂ := by
    ext p; simp only [Finset.mem_symmDiff, Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun hp ↦ Or.inl hp.1) (fun hp ↦ Or.inr hp.1),
      fun h ↦ h.elim (fun hp ↦ Or.inl ⟨hp, Finset.disjoint_left.mp hdisj hp⟩)
        (fun hp ↦ Or.inr ⟨hp, Finset.disjoint_right.mp hdisj hp⟩)⟩
  rw [← hsd]; exact symmDiff_mem_dual_of_sum_col_eq hrm heq

end GeneratorMatrix

/-! ### 4. Concrete benchmarks from RM(1, 2) and RM(2, 4) -/

section ConcreteBenchmarks

/-- The first-order code $\mathrm{RM}(1, 2)$ has dimension $3$. -/
theorem rmDim_one_two : rmDim 1 2 = 3 := by decide
/-- The second-order code $\mathrm{RM}(2, 4)$ has dimension $11$. -/
theorem rmDim_two_four : rmDim 2 4 = 11 := by decide

private lemma rmRowSubset_last_idx (r m ℓ j : ℕ) (hℓr : ℓ ≤ r) (hℓm : ℓ ≤ m)
    (hj : j < rmDim r m) (hval : j = rmOrderEnd m ℓ - 1)
    {S : Finset (Fin m)} (hS : (Finset.univ.filter fun k : Fin m ↦ k.1 < ℓ) = S) :
    (rmRowSubset r m ⟨j, hj⟩).1 = S := by
  have hidx : (⟨j, hj⟩ : Fin (rmDim r m)) = ⟨rmOrderEnd m ℓ - 1, Nat.lt_of_lt_of_le
    (Nat.sub_lt (rmOrderEnd_pos m ℓ) Nat.one_pos) (rmOrderEnd_le_rmDim hℓr)⟩ := Fin.ext hval
  rw [hidx, rmRowSubset_last_of_le (r := r) (m := m) hℓr hℓm, hS]
private lemma rmRowSubset_one_two_two :
    (rmRowSubset 1 2 ⟨2, by rw [rmDim_one_two]; omega⟩).1 = {0} :=
  rmRowSubset_last_idx 1 2 1 2 (by omega) (by omega) _ (by decide) (by decide)
private lemma rmRowSubset_one_two_one :
    (rmRowSubset 1 2 ⟨1, by rw [rmDim_one_two]; omega⟩).1 = {1} := by
  let j₁ : Fin (rmDim 1 2) := ⟨1, by rw [rmDim_one_two]; omega⟩
  have hcard1 : #(rmRowSubset 1 2 j₁).1 = 1 := by
    rw [card_rmRowSubset_eq_iff (r := 1) (m := 2) (ℓ := 1) (by omega)]; decide
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard1
  fin_cases k
  · have hval := congrArg Fin.val ((rmRowSubset 1 2).injective
      (Subtype.ext (hk.trans rmRowSubset_one_two_two.symm))); simp [j₁] at hval
  · exact hk
/-- Concrete $3 \times 4$ generator matrix of $\mathrm{RM}(1, 2)$ matching `RM-TIT.tex`. -/
theorem rmGenMatrix_one_two :
    (rmGenMatrix 1 2).submatrix (Fin.cast rmDim_one_two.symm) id =
      Matrix.of ![ ![1, 1, 1, 1], ![0, 0, 1, 1], ![0, 1, 0, 1] ] := by
  ext i j; rw [Matrix.submatrix_apply, id_eq, Matrix.of_apply, rmGenMatrix_apply_prod]
  fin_cases i
  · rw [show Fin.cast rmDim_one_two.symm ⟨0, by omega⟩ = ⟨0, rmDim_pos 1 2⟩ from Fin.ext rfl,
      rmRowSubset_zero 1 2, Finset.prod_empty]; fin_cases j <;> rfl
  · rw [show Fin.cast rmDim_one_two.symm ⟨1, by omega⟩ = ⟨1, by rw [rmDim_one_two]; omega⟩ from
      Fin.ext rfl, rmRowSubset_one_two_one, Finset.prod_singleton, rmPointEquiv_apply]
    fin_cases j <;> decide
  · rw [show Fin.cast rmDim_one_two.symm ⟨2, by omega⟩ = ⟨2, by rw [rmDim_one_two]; omega⟩ from
      Fin.ext rfl, rmRowSubset_one_two_two, Finset.prod_singleton, rmPointEquiv_apply]
    fin_cases j <;> decide
/-- Point $P_9$ (0-indexed `8`) in $\mathrm{EG}(4, 2)$ has bit index `3` equal to `1`. -/
theorem rmPointEquiv_four_eight :
    rmPointEquiv 4 8 = fun k ↦ if k.1 = 3 then 1 else 0 := by ext k; fin_cases k <;> decide
/-- Row `4` (1-based `5`) of $\mathbf{G}_{\mathrm{RM}(2, 4)}$ corresponds to `{0}` ($a_1$). -/
theorem rmRowSubset_two_four_four :
    (rmRowSubset 2 4 ⟨4, by rw [rmDim_two_four]; omega⟩).1 = {0} :=
  rmRowSubset_last_idx 2 4 1 4 (by omega) (by omega) _ (by decide) (by decide)
/-- Row `10` (1-based `11`) of $\mathbf{G}_{\mathrm{RM}(2, 4)}$ is `{0, 1}` ($a_{12}$). -/
theorem rmRowSubset_two_four_ten :
    (rmRowSubset 2 4 ⟨10, by rw [rmDim_two_four]; omega⟩).1 = {0, 1} :=
  rmRowSubset_last_idx 2 4 2 10 (by omega) (by omega) _ (by decide) (by decide)
/-- Object `4` (1-based `5`, $a_1$) of $\mathrm{RM}(2, 4)$ has order `1`. -/
theorem rmObjectOrder_two_four_four :
    rmObjectOrder 2 4 ⟨4, by rw [rmDim_two_four]; omega⟩ = 1 := by
  rw [rmObjectOrder_def, rmRowSubset_two_four_four]; decide
/-- Object `10` (1-based `11`, $a_{12}$) of $\mathrm{RM}(2, 4)$ has order `2`. -/
theorem rmObjectOrder_two_four_ten :
    rmObjectOrder 2 4 ⟨10, by rw [rmDim_two_four]; omega⟩ = 2 := by
  rw [rmObjectOrder_def, rmRowSubset_two_four_ten]; decide

end ConcreteBenchmarks

end Papers.arxiv_2501_13105
