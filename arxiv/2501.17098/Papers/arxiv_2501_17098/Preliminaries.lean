module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Basic.Countable.Defs
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Group-Like Sets, Amalgamation Categories, and Fraïssé Chains

This module formalizes Section 2 (`\label{sect:prelim}`) of Doucha, Kwietniak, Malicki, and
Niemiec (`arXiv:2501.17098`):

1. **Group-like, $\mathbb{Q}$-like, and ring-like sets**: subsets `V ⊆ [0, 1]` that are countably
   infinite intersections `[0, 1] ∩ G` with an additive subgroup `G ≤ ℝ` (respectively a
   `ℚ`-submodule or subring of `ℝ`), density of group-like sets in `[0, 1]`, and the common
   refinement partition lemma (`\label{le:CommonPartition}`).
2. **Categories, amalgamation, and Fraïssé chains**: directedness, amalgamation, cofinal
   subcategories, cofinal amalgamation, weak amalgamation, chains, and the existence of a Fraïssé
   chain in every countable nonempty directed category with amalgamation.

## Main declarations

- `IsGroupLike`, `IsQLike`, `IsRingLike`: group-like, `ℚ`-like, and ring-like subsets of `[0, 1]`.
- `IsGroupLike.exists_mem_Ioo`: every group-like set is dense in `[0, 1]`.
- `IsGroupLike.exists_common_partition`: common partition refinement for equal-sum tuples in a
  group-like set (`\label{le:CommonPartition}`).
- `IsDirectedCat`, `HasAmalgamation`, `IsCofinalSubcat`, `HasCofinalAmalgamation`,
  `HasWeakAmalgamation`, `CatChain`, `IsFraisseChain`, `exists_isFraisseChain`.

## Source correspondence

- `paper-arXiv-2025-01-28.tex` (`arXiv:2501.17098`):
  - Section 2.1 (Group-like sets): `IsGroupLike`, `IsQLike`, `IsRingLike`,
    `IsGroupLike.exists_mem_Ioo`.
  - `\label{le:CommonPartition}`: `IsGroupLike.exists_common_partition`.
  - Section 2.2 (Categories & Fraïssé chains): `IsDirectedCat`, `HasAmalgamation`,
    `IsCofinalSubcat`, `HasCofinalAmalgamation`, `HasWeakAmalgamation`, `CatChain`,
    `IsFraisseChain`, `exists_isFraisseChain`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function Set

/-! ### 1. Group-like, `ℚ`-like, and ring-like sets -/

section GroupLike

/-- A subset `V ⊆ ℝ` is *group-like* if `{0, 1} ⊆ V ⊆ [0, 1]`, `V` is countably infinite, and
`V = [0, 1] ∩ G` for some additive subgroup `G ≤ ℝ`. -/
def IsGroupLike (V : Set ℝ) : Prop :=
  (0 : ℝ) ∈ V ∧ (1 : ℝ) ∈ V ∧ V ⊆ Icc 0 1 ∧ V.Countable ∧ V.Infinite ∧
    ∃ G : AddSubgroup ℝ, V = Icc 0 1 ∩ (G : Set ℝ)

/-- Definitional unfolding of `IsGroupLike`. -/
theorem isGroupLike_def (V : Set ℝ) :
    IsGroupLike V ↔
      (0 : ℝ) ∈ V ∧ (1 : ℝ) ∈ V ∧ V ⊆ Icc 0 1 ∧ V.Countable ∧ V.Infinite ∧
        ∃ G : AddSubgroup ℝ, V = Icc 0 1 ∩ (G : Set ℝ) :=
  Iff.rfl

/-- A subset `V ⊆ ℝ` is *`ℚ`-like* if it is group-like and `V = [0, 1] ∩ W` for some
`ℚ`-submodule `W` of `ℝ`. -/
def IsQLike (V : Set ℝ) : Prop :=
  IsGroupLike V ∧ ∃ W : Submodule ℚ ℝ, V = Icc 0 1 ∩ (W : Set ℝ)

/-- Definitional unfolding of `IsQLike`. -/
theorem isQLike_def (V : Set ℝ) :
    IsQLike V ↔ IsGroupLike V ∧ ∃ W : Submodule ℚ ℝ, V = Icc 0 1 ∩ (W : Set ℝ) :=
  Iff.rfl

/-- A subset `V ⊆ ℝ` is *ring-like* if it is group-like and `V = [0, 1] ∩ R` for some
subring `R` of `ℝ`. -/
def IsRingLike (V : Set ℝ) : Prop :=
  IsGroupLike V ∧ ∃ R : Subring ℝ, V = Icc 0 1 ∩ (R : Set ℝ)

/-- Definitional unfolding of `IsRingLike`. -/
theorem isRingLike_def (V : Set ℝ) :
    IsRingLike V ↔ IsGroupLike V ∧ ∃ R : Subring ℝ, V = Icc 0 1 ∩ (R : Set ℝ) :=
  Iff.rfl

theorem IsGroupLike.zero_mem {V : Set ℝ} (hV : IsGroupLike V) : (0 : ℝ) ∈ V := hV.1

theorem IsGroupLike.one_mem {V : Set ℝ} (hV : IsGroupLike V) : (1 : ℝ) ∈ V := hV.2.1

theorem IsGroupLike.subset_Icc {V : Set ℝ} (hV : IsGroupLike V) : V ⊆ Icc 0 1 := hV.2.2.1

theorem IsGroupLike.nonneg {V : Set ℝ} (hV : IsGroupLike V) {x : ℝ} (hx : x ∈ V) : 0 ≤ x :=
  (hV.subset_Icc hx).1

theorem IsGroupLike.le_one {V : Set ℝ} (hV : IsGroupLike V) {x : ℝ} (hx : x ∈ V) : x ≤ 1 :=
  (hV.subset_Icc hx).2

theorem IsGroupLike.countable {V : Set ℝ} (hV : IsGroupLike V) : V.Countable := hV.2.2.2.1

theorem IsGroupLike.infinite {V : Set ℝ} (hV : IsGroupLike V) : V.Infinite := hV.2.2.2.2.1

theorem IsGroupLike.one_sub_mem {V : Set ℝ} (hV : IsGroupLike V) {x : ℝ} (hx : x ∈ V) :
    1 - x ∈ V := by
  rcases hV.2.2.2.2.2 with ⟨G, rfl⟩
  rcases hx with ⟨hxI, hxG⟩
  refine ⟨⟨by linarith [hxI.2], by linarith [hxI.1]⟩, ?_⟩
  exact G.sub_mem (hV.one_mem.2) hxG

theorem IsGroupLike.sub_mem_of_le {V : Set ℝ} (hV : IsGroupLike V) {x y : ℝ}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≤ y) : y - x ∈ V := by
  rcases hV.2.2.2.2.2 with ⟨G, rfl⟩
  refine ⟨⟨by linarith, by linarith [hx.1.1, hy.1.2]⟩, G.sub_mem hy.2 hx.2⟩

theorem IsGroupLike.add_mem_of_le_one {V : Set ℝ} (hV : IsGroupLike V) {x y : ℝ}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x + y ≤ 1) : x + y ∈ V := by
  rcases hV.2.2.2.2.2 with ⟨G, rfl⟩
  refine ⟨⟨by linarith [hx.1.1, hy.1.1], hxy⟩, G.add_mem hx.2 hy.2⟩

theorem IsGroupLike.nsmul_mem_of_le_one {V : Set ℝ} (hV : IsGroupLike V) {n : ℕ} {x : ℝ}
    (hx : x ∈ V) (hnx : (n : ℝ) * x ≤ 1) : (n : ℝ) * x ∈ V := by
  induction n with
  | zero => simpa using hV.zero_mem
  | succ n ih =>
    have h1 : (n : ℝ) * x ≤ 1 := by
      have : 0 ≤ x := hV.nonneg hx
      push_cast at hnx
      linarith
    have heq : ((n + 1 : ℕ) : ℝ) * x = (n : ℝ) * x + x := by push_cast; ring
    rw [heq]
    exact hV.add_mem_of_le_one (ih h1) hx (heq ▸ hnx)

/-- Characterization of group-like sets via `[0, 1]` closure under complement, difference, and
bounded addition. -/
theorem isGroupLike_iff {V : Set ℝ} :
    IsGroupLike V ↔
      (0 : ℝ) ∈ V ∧ (1 : ℝ) ∈ V ∧ V ⊆ Icc 0 1 ∧ V.Countable ∧ V.Infinite ∧
        (∀ x ∈ V, 1 - x ∈ V) ∧
        (∀ x ∈ V, ∀ y ∈ V, x ≤ y → y - x ∈ V) ∧
        (∀ x ∈ V, ∀ y ∈ V, x + y ≤ 1 → x + y ∈ V) := by
  refine ⟨fun hV ↦ ⟨hV.zero_mem, hV.one_mem, hV.subset_Icc, hV.countable, hV.infinite,
      fun x hx ↦ hV.one_sub_mem hx, fun x hx y hy hxy ↦ hV.sub_mem_of_le hx hy hxy,
      fun x hx y hy hxy ↦ hV.add_mem_of_le_one hx hy hxy⟩, ?_⟩
  rintro ⟨h0, h1, hsub, hcnt, hinf, hcompl, hdiff, hadd⟩
  refine ⟨h0, h1, hsub, hcnt, hinf, AddSubgroup.closure V, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact ⟨hsub hx, AddSubgroup.subset_closure hx⟩
  · intro x ⟨hxI, hxG⟩
    have hcl : ∀ y ∈ AddSubgroup.closure V, ∃ (n : ℤ) (v : ℝ), v ∈ V ∧ y = (n : ℝ) + v := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem u hu => exact ⟨0, u, hu, by simp⟩
      | zero => exact ⟨0, 0, h0, by simp⟩
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨n₁, v₁, hv₁, rfl⟩
        rcases ih₂ with ⟨n₂, v₂, hv₂, rfl⟩
        by_cases hsum : v₁ + v₂ ≤ 1
        · refine ⟨n₁ + n₂, v₁ + v₂, hadd v₁ hv₁ v₂ hv₂ hsum, ?_⟩
          push_cast; ring
        · push Not at hsum
          have hv1_le : 1 - v₁ ≤ v₂ := by linarith
          refine ⟨n₁ + n₂ + 1, v₂ - (1 - v₁), hdiff (1 - v₁) (hcompl v₁ hv₁) v₂ hv₂ hv1_le, ?_⟩
          push_cast; ring
      | neg u _ ih =>
        rcases ih with ⟨n, v, hv, rfl⟩
        by_cases hv0 : v = 0
        · subst hv0
          refine ⟨-n, 0, h0, ?_⟩
          push_cast; ring
        · refine ⟨-n - 1, 1 - v, hcompl v hv, ?_⟩
          push_cast; ring
    rcases hcl x hxG with ⟨n, v, hv, rfl⟩
    have hvI := hsub hv
    have hn_le : (n : ℝ) ≤ 1 := by linarith [hxI.2, hvI.1]
    have hn_ge : (-1 : ℝ) ≤ (n : ℝ) := by linarith [hxI.1, hvI.2]
    have hn_int : n = -1 ∨ n = 0 ∨ n = 1 := by
      have : -1 ≤ n ∧ n ≤ 1 := ⟨by exact_mod_cast hn_ge, by exact_mod_cast hn_le⟩
      omega
    rcases hn_int with rfl | rfl | rfl
    · norm_num at hxI
      have : v = 1 := by linarith [hxI.1, hvI.2]
      subst this; simpa using h0
    · simpa using hv
    · norm_num at hxI
      have : v = 0 := by linarith [hxI.2, hvI.1]
      subst this; simpa using h1

/-- Every `ℚ`-like set is closed under rational scalar multiplication inside `[0, 1]`. -/
theorem IsQLike.rat_mul_mem {V : Set ℝ} (hV : IsQLike V) {q : ℚ} {v : ℝ}
    (hv : v ∈ V) (hqv : (q : ℝ) * v ∈ Icc 0 1) : (q : ℝ) * v ∈ V := by
  rcases hV with ⟨_, W, rfl⟩
  refine ⟨hqv, ?_⟩
  simpa [Rat.smul_def] using W.smul_mem q hv.2

/-- Every `ℚ`-like set is closed under division by positive natural numbers. -/
theorem IsQLike.div_nat_mem {V : Set ℝ} (hV : IsQLike V) {v : ℝ} (hv : v ∈ V)
    {n : ℕ} (hn : 0 < n) : v / (n : ℝ) ∈ V := by
  have hvI := hV.1.subset_Icc hv
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let q : ℚ := (n : ℚ)⁻¹
  have hq : (q : ℝ) = ((n : ℝ))⁻¹ := by simp [q]
  have hmem : (q : ℝ) * v ∈ Icc 0 1 := by
    rw [hq]
    refine ⟨mul_nonneg (inv_nonneg.mpr hn'.le) hvI.1, ?_⟩
    rw [inv_mul_eq_div, div_le_one hn']
    exact hvI.2.trans (by exact_mod_cast hn)
  have h := hV.rat_mul_mem hv hmem
  rwa [hq, inv_mul_eq_div] at h

/-- Every ring-like set is closed under multiplication. -/
theorem IsRingLike.mul_mem {V : Set ℝ} (hV : IsRingLike V) {v w : ℝ}
    (hv : v ∈ V) (hw : w ∈ V) : v * w ∈ V := by
  rcases hV with ⟨hG, R, rfl⟩
  refine ⟨⟨mul_nonneg hv.1.1 hw.1.1, ?_⟩, R.mul_mem hv.2 hw.2⟩
  nlinarith [hv.1.1, hv.1.2, hw.1.1, hw.1.2]

/-- Every group-like set is dense in `[0, 1]`: any nonempty open subinterval `(a, b) ⊆ [0, 1]`
contains an element of `V`. -/
theorem IsGroupLike.exists_mem_Ioo {V : Set ℝ} (hV : IsGroupLike V) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ v ∈ V, a < v ∧ v < b := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (b - a))
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    have : 0 < 1 / (b - a) := one_div_pos.mpr (sub_pos.mpr hab)
    linarith
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hinv_lt : 1 / (N : ℝ) < b - a := by
    rw [div_lt_iff₀ hN_real]
    have h1 : 1 < (N : ℝ) * (b - a) := by
      have := (div_lt_iff₀ (sub_pos.mpr hab)).mp hN
      linarith
    linarith
  -- By pigeonhole on `N` bins `[k / N, (k + 1) / N]`, find distinct `x < y` in `V` within `1 / N`
  let bin : V → Fin N := fun x ↦
    ⟨min (N - 1) ⌊x.1 * (N : ℝ)⌋₊,
      Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos zero_lt_one)⟩
  have hnot_inj : ¬ Function.Injective bin := by
    intro hinj
    have : Finite V := Finite.of_injective bin hinj
    exact hV.infinite (Set.toFinite V)
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨x, y, hbin, hne⟩ := hnot_inj
  have hxy_ne : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hne
  have hex_small : ∃ d ∈ V, 0 < d ∧ d < b - a := by
    wlog hlt : x.1 < y.1 generalizing x y
    · exact this y x hbin.symm hne.symm hxy_ne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hxy_ne.symm)
    refine ⟨y.1 - x.1, hV.sub_mem_of_le x.2 y.2 hlt.le, sub_pos.mpr hlt, ?_⟩
    have hbin_eq : min (N - 1) ⌊x.1 * (N : ℝ)⌋₊ = min (N - 1) ⌊y.1 * (N : ℝ)⌋₊ :=
      congrArg Fin.val hbin
    have hy_le1 : y.1 ≤ 1 := hV.le_one y.2
    have hx_ge0 : 0 ≤ x.1 := hV.nonneg x.2
    have hd_le : y.1 - x.1 ≤ 1 / (N : ℝ) := by
      by_cases hx_top : N - 1 ≤ ⌊x.1 * (N : ℝ)⌋₊
      · have hx_ge : (N - 1 : ℝ) ≤ x.1 * (N : ℝ) := by
          have hfl : ((N - 1 : ℕ) : ℝ) ≤ x.1 * (N : ℝ) :=
            (Nat.le_floor_iff (mul_nonneg hx_ge0 hN_real.le)).mp hx_top
          rwa [Nat.cast_sub (Nat.succ_le_of_lt hN_pos), Nat.cast_one] at hfl
        have hy_leN : y.1 * (N : ℝ) ≤ (N : ℝ) := mul_le_of_le_one_left hN_real.le hy_le1
        have : (y.1 - x.1) * (N : ℝ) ≤ 1 := by linarith
        exact (le_div_iff₀ hN_real).mpr this
      · push Not at hx_top
        have hfl_eq : ⌊x.1 * (N : ℝ)⌋₊ = ⌊y.1 * (N : ℝ)⌋₊ := by
          rw [min_eq_right hx_top.le] at hbin_eq
          by_cases hy_top : N - 1 ≤ ⌊y.1 * (N : ℝ)⌋₊
          · rw [min_eq_left hy_top] at hbin_eq; omega
          · push Not at hy_top; rwa [min_eq_right hy_top.le] at hbin_eq
        have hx_fl : (⌊x.1 * (N : ℝ)⌋₊ : ℝ) ≤ x.1 * (N : ℝ) :=
          Nat.floor_le (mul_nonneg hx_ge0 hN_real.le)
        have hy_fl : y.1 * (N : ℝ) < (⌊y.1 * (N : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [← hfl_eq] at hy_fl
        have : (y.1 - x.1) * (N : ℝ) ≤ 1 := by linarith
        exact (le_div_iff₀ hN_real).mpr this
    linarith
  obtain ⟨d, hdV, hd_pos, hd_lt⟩ := hex_small
  let k : ℕ := ⌊a / d⌋₊ + 1
  have hk_gt : a < (k : ℝ) * d := by
    have h1 : a / d < (k : ℝ) := by
      simp only [k, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hd_pos).mp h1
  have hk_lt : (k : ℝ) * d < b := by
    have h1 : (⌊a / d⌋₊ : ℝ) ≤ a / d := Nat.floor_le (div_nonneg ha hd_pos.le)
    have h2 : (⌊a / d⌋₊ : ℝ) * d ≤ a := (le_div_iff₀ hd_pos).mp h1
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨(k : ℝ) * d, hV.nsmul_mem_of_le_one hdV (hk_lt.le.trans hb), hk_gt, hk_lt⟩

/-- **Lemma 2.1 (`le:CommonPartition`)**: Given a group-like set `V` and two tuples
`x₀ : Fin k → ℝ` and `x₁ : Fin l → ℝ` of positive elements in `V` with the same sum, there exist
`m ≥ 1`, a tuple `z : Fin m → ℝ` of positive elements in `V`, and surjections `f₀ : Fin m → Fin k`
and `f₁ : Fin m → Fin l` (giving two partitions of `Fin m`) whose fiber sums recover `x₀` and
`x₁`. -/
theorem IsGroupLike.exists_common_partition {V : Set ℝ} (hV : IsGroupLike V) :
    ∀ {k l : ℕ}, 0 < k → 0 < l →
      ∀ (x₀ : Fin k → ℝ), (∀ i, x₀ i ∈ V ∧ 0 < x₀ i) →
      ∀ (x₁ : Fin l → ℝ), (∀ j, x₁ j ∈ V ∧ 0 < x₁ j) →
      (∑ i, x₀ i = ∑ j, x₁ j) →
      ∃ (m : ℕ) (_ : 0 < m) (z : Fin m → ℝ) (f₀ : Fin m → Fin k) (f₁ : Fin m → Fin l),
        (∀ s, z s ∈ V ∧ 0 < z s) ∧
        (∀ i, x₀ i = ∑ s ∈ Finset.univ.filter (fun s ↦ f₀ s = i), z s) ∧
        (∀ j, x₁ j = ∑ s ∈ Finset.univ.filter (fun s ↦ f₁ s = j), z s) := by
  suffices hmain : ∀ (N k l : ℕ), k + l = N → 0 < k → 0 < l →
      ∀ (x₀ : Fin k → ℝ), (∀ i, x₀ i ∈ V ∧ 0 < x₀ i) →
        ∀ (x₁ : Fin l → ℝ), (∀ j, x₁ j ∈ V ∧ 0 < x₁ j) →
        (∑ i, x₀ i = ∑ j, x₁ j) →
        ∃ (m : ℕ) (_ : 0 < m) (z : Fin m → ℝ) (f₀ : Fin m → Fin k) (f₁ : Fin m → Fin l),
          (∀ s, z s ∈ V ∧ 0 < z s) ∧
          (∀ i, x₀ i = ∑ s ∈ Finset.univ.filter (fun s ↦ f₀ s = i), z s) ∧
          (∀ j, x₁ j = ∑ s ∈ Finset.univ.filter (fun s ↦ f₁ s = j), z s) by
    intro k l hk hl x₀ hx₀ x₁ hx₁ hsum
    exact hmain (k + l) k l rfl hk hl x₀ hx₀ x₁ hx₁ hsum
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro k l hkl hk hl x₀ hx₀ x₁ hx₁ hsum
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
    · -- `k = 1`: take `m = l`, `z = x₁`, `f₀ = 0`, `f₁ = id`
      refine ⟨l, hl, x₁, fun _ ↦ ⟨0, zero_lt_one⟩, id, hx₁, ?_, ?_⟩
      · intro i
        have hi : i = ⟨0, zero_lt_one⟩ := Subsingleton.elim _ _
        subst hi
        have hfilt :
            Finset.univ.filter (fun _ : Fin l ↦ (⟨0, zero_lt_one⟩ : Fin 1) = ⟨0, zero_lt_one⟩) =
              Finset.univ := Finset.filter_true _
        rw [hfilt, ← hsum, Fin.sum_univ_one]
        rfl
      · intro j
        have hfilt : Finset.univ.filter (fun s : Fin l ↦ id s = j) = {j} := by
          ext s; simp
        rw [hfilt, Finset.sum_singleton]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with rfl | hl2
      · -- `l = 1`: take `m = k`, `z = x₀`, `f₀ = id`, `f₁ = 0`
        refine ⟨k, hk, x₀, id, fun _ ↦ ⟨0, zero_lt_one⟩, hx₀, ?_, ?_⟩
        · intro i
          have hfilt : Finset.univ.filter (fun s : Fin k ↦ id s = i) = {i} := by
            ext s; simp
          rw [hfilt, Finset.sum_singleton]
        · intro j
          have hj : j = ⟨0, zero_lt_one⟩ := Subsingleton.elim _ _
          subst hj
          have hfilt :
              Finset.univ.filter (fun _ : Fin k ↦ (⟨0, zero_lt_one⟩ : Fin 1) = ⟨0, zero_lt_one⟩) =
                Finset.univ := Finset.filter_true _
          rw [hfilt, hsum, Fin.sum_univ_one]
          rfl
      · -- `k ≥ 2` and `l ≥ 2`
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
        obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
        have hk'_pos : 0 < k' := by omega
        have hl'_pos : 0 < l' := by omega
        let iLast : Fin (k' + 1) := Fin.last k'
        let jLast : Fin (l' + 1) := Fin.last l'
        -- Symmetric helper when `x₁ jLast ≤ x₀ iLast`
        have hstep : ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
            (y₀ : Fin (a + 1) → ℝ) (hy₀ : ∀ i, y₀ i ∈ V ∧ 0 < y₀ i)
            (y₁ : Fin (b + 1) → ℝ) (hy₁ : ∀ j, y₁ j ∈ V ∧ 0 < y₁ j),
            a + 1 + (b + 1) = N →
            ∑ i, y₀ i = ∑ j, y₁ j →
            y₁ (Fin.last b) ≤ y₀ (Fin.last a) →
            ∃ (m : ℕ) (_ : 0 < m) (z : Fin m → ℝ) (f₀ : Fin m → Fin (a + 1))
              (f₁ : Fin m → Fin (b + 1)),
              (∀ s, z s ∈ V ∧ 0 < z s) ∧
              (∀ i, y₀ i = ∑ s ∈ Finset.univ.filter (fun s ↦ f₀ s = i), z s) ∧
              (∀ j, y₁ j = ∑ s ∈ Finset.univ.filter (fun s ↦ f₁ s = j), z s) := by
          intro a b ha hb y₀ hy₀ y₁ hy₁ habN hsum' hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · -- Equal last elements: strip both `Fin.last a` and `Fin.last b`
            let y₀' : Fin a → ℝ := fun i ↦ y₀ i.castSucc
            let y₁' : Fin b → ℝ := fun j ↦ y₁ j.castSucc
            have hsum_sub : ∑ i, y₀' i = ∑ j, y₁' j := by
              have h0 := Fin.sum_univ_castSucc y₀
              have h1 := Fin.sum_univ_castSucc y₁
              dsimp only [y₀', y₁']
              linarith
            obtain ⟨m', hm', z', f₀', f₁', hz', hf₀', hf₁'⟩ :=
              ih (a + b) (by omega) a b rfl ha hb y₀' (fun i ↦ hy₀ i.castSucc)
                y₁' (fun j ↦ hy₁ j.castSucc) hsum_sub
            let g₀ : Fin (m' + 1) → Fin (a + 1) :=
              Fin.snoc (α := fun _ ↦ Fin (a + 1)) (fun s ↦ (f₀' s).castSucc) (Fin.last a)
            let g₁ : Fin (m' + 1) → Fin (b + 1) :=
              Fin.snoc (α := fun _ ↦ Fin (b + 1)) (fun s ↦ (f₁' s).castSucc) (Fin.last b)
            refine ⟨m' + 1, Nat.succ_pos m', Fin.snoc z' (y₁ (Fin.last b)), g₀, g₁, ?_, ?_, ?_⟩
            · intro s
              refine Fin.lastCases ?_ ?_ s
              · simpa using hy₁ (Fin.last b)
              · intro s'; simpa using hz' s'
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · have hfilt : Finset.univ.filter (fun s : Fin (m' + 1) ↦ g₀ s = Fin.last a) =
                    {Fin.last m'} := by
                  ext s
                  refine Fin.lastCases ?_ ?_ s
                  · simp [g₀]
                  · intro s'
                    simp [g₀, Fin.castSucc_ne_last]
                rw [hfilt, Finset.sum_singleton, Fin.snoc_last, heq]
              · intro i'
                have hsum_split := Fin.sum_univ_castSucc
                  (fun s : Fin (m' + 1) ↦
                    if g₀ s = i'.castSucc then Fin.snoc z' (y₁ (Fin.last b)) s else 0)
                rw [← Finset.sum_filter] at hsum_split
                rw [hsum_split]
                simp only [g₀, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_inj,
                  (Fin.castSucc_ne_last i').symm, ↓reduceIte, add_zero]
                rw [← Finset.sum_filter]
                exact hf₀' i'
            · intro j
              refine Fin.lastCases ?_ ?_ j
              · have hfilt : Finset.univ.filter (fun s : Fin (m' + 1) ↦ g₁ s = Fin.last b) =
                    {Fin.last m'} := by
                  ext s
                  refine Fin.lastCases ?_ ?_ s
                  · simp [g₁]
                  · intro s'
                    simp [g₁, Fin.castSucc_ne_last]
                rw [hfilt, Finset.sum_singleton, Fin.snoc_last]
              · intro j'
                have hsum_split := Fin.sum_univ_castSucc
                  (fun s : Fin (m' + 1) ↦
                    if g₁ s = j'.castSucc then Fin.snoc z' (y₁ (Fin.last b)) s else 0)
                rw [← Finset.sum_filter] at hsum_split
                rw [hsum_split]
                simp only [g₁, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_inj,
                  (Fin.castSucc_ne_last j').symm, ↓reduceIte, add_zero]
                rw [← Finset.sum_filter]
                exact hf₁' j'
          · -- Strict inequality `y₁ (Fin.last b) < y₀ (Fin.last a)`: subtract `y₁ (Fin.last b)`
            let y₀' : Fin (a + 1) → ℝ :=
              Fin.snoc (fun i : Fin a ↦ y₀ i.castSucc) (y₀ (Fin.last a) - y₁ (Fin.last b))
            let y₁' : Fin b → ℝ := fun j ↦ y₁ j.castSucc
            have hy₀' : ∀ i, y₀' i ∈ V ∧ 0 < y₀' i := by
              intro i
              refine Fin.lastCases ?_ ?_ i
              · simp only [y₀', Fin.snoc_last]
                exact ⟨hV.sub_mem_of_le (hy₁ (Fin.last b)).1 (hy₀ (Fin.last a)).1 hlt.le,
                  sub_pos.mpr hlt⟩
              · intro i'
                simpa [y₀'] using hy₀ i'.castSucc
            have hsum_sub : ∑ i, y₀' i = ∑ j, y₁' j := by
              have h0 := Fin.sum_univ_castSucc y₀
              have h0' := Fin.sum_univ_castSucc y₀'
              have h1 := Fin.sum_univ_castSucc y₁
              simp only [y₀', Fin.snoc_last, Fin.snoc_castSucc] at h0'
              dsimp only [y₁']
              linarith
            obtain ⟨m', hm', z', f₀', f₁', hz', hf₀', hf₁'⟩ :=
              ih (a + 1 + b) (by omega) (a + 1) b rfl (Nat.succ_pos a) hb y₀' hy₀'
                y₁' (fun j ↦ hy₁ j.castSucc) hsum_sub
            let g₁ : Fin (m' + 1) → Fin (b + 1) :=
              Fin.snoc (α := fun _ ↦ Fin (b + 1)) (fun s ↦ (f₁' s).castSucc) (Fin.last b)
            refine ⟨m' + 1, Nat.succ_pos m', Fin.snoc z' (y₁ (Fin.last b)),
              Fin.snoc (α := fun _ ↦ Fin (a + 1)) f₀' (Fin.last a), g₁, ?_, ?_, ?_⟩
            · intro s
              refine Fin.lastCases ?_ ?_ s
              · simpa using hy₁ (Fin.last b)
              · intro s'; simpa using hz' s'
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · have hsum_split := Fin.sum_univ_castSucc
                  (fun s : Fin (m' + 1) ↦
                    if Fin.snoc (α := fun _ ↦ Fin (a + 1)) f₀' (Fin.last a) s = Fin.last a
                    then Fin.snoc z' (y₁ (Fin.last b)) s else 0)
                rw [← Finset.sum_filter] at hsum_split
                rw [hsum_split]
                simp only [Fin.snoc_last, ↓reduceIte, Fin.snoc_castSucc]
                rw [← Finset.sum_filter]
                have hlast := hf₀' (Fin.last a)
                simp only [y₀', Fin.snoc_last] at hlast
                linarith
              · intro i'
                have hsum_split := Fin.sum_univ_castSucc
                  (fun s : Fin (m' + 1) ↦
                    if Fin.snoc (α := fun _ ↦ Fin (a + 1)) f₀' (Fin.last a) s = i'.castSucc
                    then Fin.snoc z' (y₁ (Fin.last b)) s else 0)
                rw [← Finset.sum_filter] at hsum_split
                rw [hsum_split]
                simp only [Fin.snoc_last, (Fin.castSucc_ne_last i').symm, ↓reduceIte, add_zero,
                  Fin.snoc_castSucc]
                rw [← Finset.sum_filter]
                have hi' := hf₀' i'.castSucc
                simpa [y₀'] using hi'
            · intro j
              refine Fin.lastCases ?_ ?_ j
              · have hfilt : Finset.univ.filter (fun s : Fin (m' + 1) ↦ g₁ s = Fin.last b) =
                    {Fin.last m'} := by
                  ext s
                  refine Fin.lastCases ?_ ?_ s
                  · simp [g₁]
                  · intro s'
                    simp [g₁, Fin.castSucc_ne_last]
                rw [hfilt, Finset.sum_singleton, Fin.snoc_last]
              · intro j'
                have hsum_split := Fin.sum_univ_castSucc
                  (fun s : Fin (m' + 1) ↦
                    if g₁ s = j'.castSucc then Fin.snoc z' (y₁ (Fin.last b)) s else 0)
                rw [← Finset.sum_filter] at hsum_split
                rw [hsum_split]
                simp only [g₁, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_inj,
                  (Fin.castSucc_ne_last j').symm, ↓reduceIte, add_zero]
                rw [← Finset.sum_filter]
                exact hf₁' j'
        rcases le_total (x₁ jLast) (x₀ iLast) with hle | hge
        · exact hstep hk'_pos hl'_pos x₀ hx₀ x₁ hx₁ hkl hsum hle
        · obtain ⟨m, hm, z, f₁, f₀, hz, hf₁, hf₀⟩ :=
            hstep hl'_pos hk'_pos x₁ hx₁ x₀ hx₀ (by omega) hsum.symm hge
          exact ⟨m, hm, z, f₀, f₁, hz, hf₀, hf₁⟩

end GroupLike

/-! ### 2. Categories, amalgamation, and Fraïssé chains -/

section FraisseCategories

universe u v

/-- A category `C` is *directed* if every pair of objects admits a common lift. -/
def IsDirectedCat (C : Type u) [Category.{v} C] : Prop :=
  ∀ A₀ A₁ : C, ∃ B : C, Nonempty (B ⟶ A₀) ∧ Nonempty (B ⟶ A₁)

/-- A category `C` has *amalgamation* if every span `B₀ ⟶ A ← B₁` can be completed to a
commuting square `B₀ ← D ⟶ B₁`. -/
def HasAmalgamation (C : Type u) [Category.{v} C] : Prop :=
  ∀ {A B₀ B₁ : C} (r₀ : B₀ ⟶ A) (r₁ : B₁ ⟶ A),
    ∃ (D : C) (s₀ : D ⟶ B₀) (s₁ : D ⟶ B₁), s₀ ≫ r₀ = s₁ ≫ r₁

/-- A set of objects `S ⊆ C` is *cofinal* if every object of `C` admits a morphism from some
element of `S`. -/
def IsCofinalSubcat {C : Type u} [Category.{v} C] (S : Set C) : Prop :=
  ∀ A : C, ∃ B ∈ S, Nonempty (B ⟶ A)

/-- A category `C` has *cofinal amalgamation* if it contains a cofinal set of objects `S` closed
under amalgamation. -/
def HasCofinalAmalgamation (C : Type u) [Category.{v} C] : Prop :=
  ∃ S : Set C, IsCofinalSubcat S ∧
    ∀ {A B₀ B₁ : C}, A ∈ S → B₀ ∈ S → B₁ ∈ S → ∀ (r₀ : B₀ ⟶ A) (r₁ : B₁ ⟶ A),
      ∃ D ∈ S, ∃ (s₀ : D ⟶ B₀) (s₁ : D ⟶ B₁), s₀ ≫ r₀ = s₁ ≫ r₁

/-- A category `C` has *weak amalgamation* if every object `A` admits an amalgamation basis
`p : A' ⟶ A` such that any two morphisms `r₀ : B₀ ⟶ A'`, `r₁ : B₁ ⟶ A'` amalgamate after
composing with `p`. -/
def HasWeakAmalgamation (C : Type u) [Category.{v} C] : Prop :=
  ∀ A : C, ∃ (A' : C) (p : A' ⟶ A),
    ∀ {B₀ B₁ : C} (r₀ : B₀ ⟶ A') (r₁ : B₁ ⟶ A'),
      ∃ (D : C) (s₀ : D ⟶ B₀) (s₁ : D ⟶ B₁), s₀ ≫ r₀ ≫ p = s₁ ≫ r₁ ≫ p

/-- Cofinal amalgamation implies weak amalgamation. -/
theorem HasCofinalAmalgamation.hasWeakAmalgamation {C : Type u} [Category.{v} C]
    (h : HasCofinalAmalgamation C) : HasWeakAmalgamation C := by
  rcases h with ⟨S, hcof, hamalg⟩
  intro A
  obtain ⟨A', hA'S, ⟨p⟩⟩ := hcof A
  refine ⟨A', p, fun {B₀ B₁} r₀ r₁ ↦ ?_⟩
  obtain ⟨B₀', hB₀'S, ⟨q₀⟩⟩ := hcof B₀
  obtain ⟨B₁', hB₁'S, ⟨q₁⟩⟩ := hcof B₁
  obtain ⟨D, _, s₀, s₁, hcomm⟩ := hamalg hA'S hB₀'S hB₁'S (q₀ ≫ r₀) (q₁ ≫ r₁)
  refine ⟨D, s₀ ≫ q₀, s₁ ≫ q₁, ?_⟩
  calc
    (s₀ ≫ q₀) ≫ r₀ ≫ p = (s₀ ≫ (q₀ ≫ r₀)) ≫ p := by simp [Category.assoc]
    _ = (s₁ ≫ (q₁ ≫ r₁)) ≫ p := by rw [hcomm]
    _ = (s₁ ≫ q₁) ≫ r₁ ≫ p := by simp [Category.assoc]

/-- Directedness of a category reduces to any cofinal family of objects. -/
theorem IsCofinalSubcat.isDirectedCat_iff {C : Type u} [Category.{v} C] {S : Set C}
    (hcof : IsCofinalSubcat S) :
    IsDirectedCat C ↔
      ∀ A₀ ∈ S, ∀ A₁ ∈ S, ∃ B ∈ S, Nonempty (B ⟶ A₀) ∧ Nonempty (B ⟶ A₁) := by
  refine ⟨fun hdir A₀ _ A₁ _ ↦ ?_, fun hS A₀ A₁ ↦ ?_⟩
  · obtain ⟨B₀, ⟨r₀⟩, ⟨r₁⟩⟩ := hdir A₀ A₁
    obtain ⟨B, hBS, ⟨q⟩⟩ := hcof B₀
    exact ⟨B, hBS, ⟨q ≫ r₀⟩, ⟨q ≫ r₁⟩⟩
  · obtain ⟨A₀', hA₀', ⟨p₀⟩⟩ := hcof A₀
    obtain ⟨A₁', hA₁', ⟨p₁⟩⟩ := hcof A₁
    obtain ⟨B, _, ⟨q₀⟩, ⟨q₁⟩⟩ := hS A₀' hA₀' A₁' hA₁'
    exact ⟨B, ⟨q₀ ≫ p₀⟩, ⟨q₁ ≫ p₁⟩⟩

/-- An inverse chain `(A_n, p_n)_{n ∈ ℕ}` in a category `C`. -/
structure CatChain (C : Type u) [Category.{v} C] where
  /-- Objects of the chain. -/
  obj : ℕ → C
  /-- Bonding morphisms `obj (n + 1) ⟶ obj n`. -/
  step : ∀ n : ℕ, obj (n + 1) ⟶ obj n

/-- Composite bonding morphism `obj j ⟶ obj i` for `i ≤ j` in a `CatChain`. -/
def CatChain.proj {C : Type u} [Category.{v} C] (ch : CatChain C) :
    ∀ {i j : ℕ}, i ≤ j → (ch.obj j ⟶ ch.obj i)
  | _, 0, hij => by
    have : _ = 0 := Nat.eq_zero_of_le_zero hij
    subst this
    exact 𝟙 _
  | i, j + 1, hij =>
    if h : i = j + 1 then h ▸ 𝟙 _
    else ch.step j ≫ ch.proj (Nat.lt_succ_iff.mp (lt_of_le_of_ne hij h))

@[simp] theorem CatChain.proj_refl {C : Type u} [Category.{v} C] (ch : CatChain C) (i : ℕ) :
    ch.proj (le_refl i) = 𝟙 (ch.obj i) := by
  cases i <;> simp [CatChain.proj]

theorem CatChain.proj_succ {C : Type u} [Category.{v} C] (ch : CatChain C) {i j : ℕ}
    (hij : i ≤ j) :
    ch.proj (Nat.le_succ_of_le hij) = ch.step j ≫ ch.proj hij := by
  simp [CatChain.proj, Nat.ne_of_lt (Nat.lt_succ_of_le hij)]

theorem CatChain.proj_trans {C : Type u} [Category.{v} C] (ch : CatChain C) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    ch.proj (hij.trans hjk) = ch.proj hjk ≫ ch.proj hij := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
      rw [ch.proj_succ (hij.trans hjk'), ch.proj_succ hjk', ih hjk', Category.assoc]

/-- A chain `(A_n, p_n)` in `C` is *Fraïssé* if `{A_n}` is cofinal in `C` and every morphism
`π : A ⟶ A_i` factors through `p^j_i : A_j ⟶ A_i` for some `j ≥ i`. -/
def IsFraisseChain {C : Type u} [Category.{v} C] (ch : CatChain C) : Prop :=
  (∀ A : C, ∃ n : ℕ, Nonempty (ch.obj n ⟶ A)) ∧
    (∀ (i : ℕ) (A : C) (π : A ⟶ ch.obj i),
      ∃ (j : ℕ) (hij : i ≤ j) (r : ch.obj j ⟶ A), r ≫ π = ch.proj hij)

private def fraisseExtObj {C : Type u} (n : ℕ) (obj : ℕ → C) (X : C) (m : ℕ) : C :=
  if m ≤ n then obj m else X

private lemma fraisseExtObj_of_le {C : Type u} {n m : ℕ} (obj : ℕ → C) (X : C) (hm : m ≤ n) :
    fraisseExtObj n obj X m = obj m :=
  dite_eq_left_of_eq_true (eq_true hm)

private lemma fraisseExtObj_of_gt {C : Type u} {n m : ℕ} (obj : ℕ → C) (X : C) (hm : n < m) :
    fraisseExtObj n obj X m = X :=
  dite_eq_right_of_eq_false (eq_false (Nat.not_le_of_gt hm))

private def fraisseExtStep {C : Type u} [Category.{v} C] (n : ℕ) (obj : ℕ → C)
    (step : ∀ m : ℕ, obj (m + 1) ⟶ obj m) (X : C) (p : X ⟶ obj n) (m : ℕ) :
    fraisseExtObj n obj X (m + 1) ⟶ fraisseExtObj n obj X m :=
  if h1 : m + 1 ≤ n then
    eqToHom (fraisseExtObj_of_le obj X h1) ≫ step m ≫
      eqToHom (fraisseExtObj_of_le obj X (Nat.le_of_succ_le h1)).symm
  else if h2 : m ≤ n then
    have hmeq : m = n := by omega
    eqToHom (fraisseExtObj_of_gt obj X (Nat.lt_of_not_ge h1)) ≫ p ≫
      eqToHom (hmeq ▸ (fraisseExtObj_of_le obj X h2).symm)
  else
    eqToHom (fraisseExtObj_of_gt obj X (Nat.lt_of_not_ge h1)) ≫
      eqToHom (fraisseExtObj_of_gt obj X (Nat.lt_of_not_ge h2)).symm

private lemma fraisseExtStep_of_lt {C : Type u} [Category.{v} C] {n m : ℕ} (obj : ℕ → C)
    (step : ∀ m : ℕ, obj (m + 1) ⟶ obj m) (X : C) (p : X ⟶ obj n) (hm : m < n) :
    fraisseExtStep n obj step X p m =
      eqToHom (fraisseExtObj_of_le obj X (Nat.succ_le_of_lt hm)) ≫ step m ≫
        eqToHom (fraisseExtObj_of_le obj X (Nat.le_of_lt hm)).symm :=
  dite_eq_left_of_eq_true (eq_true (Nat.succ_le_of_lt hm))

private lemma fraisseExtStep_self {C : Type u} [Category.{v} C] (n : ℕ) (obj : ℕ → C)
    (step : ∀ m : ℕ, obj (m + 1) ⟶ obj m) (X : C) (p : X ⟶ obj n) :
    fraisseExtStep n obj step X p n =
      eqToHom (fraisseExtObj_of_gt obj X (Nat.lt_succ_self n)) ≫ p ≫
        eqToHom (fraisseExtObj_of_le obj X (le_refl n)).symm := by
  have h1 : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
  have h2 : n ≤ n := le_refl n
  simp only [fraisseExtStep, h1, ↓reduceDIte, h2]

/-- Every countable nonempty directed category with amalgamation admits a Fraïssé chain. -/
theorem exists_isFraisseChain {C : Type u} [Category.{v} C]
    [Countable C] [Nonempty C] [∀ X Y : C, Countable (X ⟶ Y)]
    (hdir : IsDirectedCat C) (hamalg : HasAmalgamation C) :
    ∃ ch : CatChain C, IsFraisseChain ch := by
  classical
  let encC : Encodable C := Encodable.ofCountable C
  let enumObj : ℕ → C := fun k ↦ (encC.decode k).getD (Classical.arbitrary C)
  have henumObj : ∀ A : C, ∃ k : ℕ, enumObj k = A := by
    intro A
    refine ⟨encC.encode A, ?_⟩
    simp [enumObj]
  let MorFrom (X : C) := Σ A : C, A ⟶ X
  have hcntMor : ∀ X : C, Countable (MorFrom X) := fun X ↦ inferInstance
  let encMor (X : C) : Encodable (MorFrom X) := @Encodable.ofCountable _ (hcntMor X)
  let enumMor (X : C) (k : ℕ) : Option (MorFrom X) := (encMor X).decode k
  have henumMor : ∀ (X A : C) (π : A ⟶ X), ∃ k : ℕ, enumMor X k = some ⟨A, π⟩ := by
    intro X A π
    refine ⟨(encMor X).encode ⟨A, π⟩, ?_⟩
    simp [enumMor]
  let nextPair (n : ℕ) (ch : CatChain C) : Σ X : C, X ⟶ ch.obj n :=
    if ht : n.unpair.1 = 0 then
      let h := hdir (ch.obj n) (enumObj n.unpair.2)
      let X := Classical.choose h
      ⟨X, Classical.choice (Classical.choose_spec h).1⟩
    else
      let i := n.unpair.2.unpair.1
      let k := n.unpair.2.unpair.2
      if hin : i ≤ n then
        (enumMor (ch.obj i) k).elim ⟨ch.obj n, 𝟙 (ch.obj n)⟩ fun m ↦
          let h := hamalg (ch.proj hin) m.2
          ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩
      else
        ⟨ch.obj n, 𝟙 (ch.obj n)⟩
  let stage : ℕ → CatChain C :=
    Nat.rec
      { obj := fun _ ↦ Classical.arbitrary C
        step := fun _ ↦ 𝟙 _ }
      fun n prev ↦
        let np := nextPair n prev
        { obj := fraisseExtObj n prev.obj np.1
          step := fraisseExtStep n prev.obj prev.step np.1 np.2 }
  have hobj_le : ∀ (n m : ℕ), m ≤ n → (stage n).obj m = (stage m).obj m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      rfl
    | succ n ih =>
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rfl
      · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
        change fraisseExtObj n (stage n).obj (nextPair n (stage n)).1 m = (stage m).obj m
        rw [fraisseExtObj_of_le _ _ hmn]
        exact ih m hmn
  let ch : CatChain C :=
    { obj := fun n ↦ (stage n).obj n
      step := fun n ↦
        (stage (n + 1)).step n ≫ eqToHom (hobj_le (n + 1) n (Nat.le_succ n)) }
  have hstep_le : ∀ (n m : ℕ) (hm : m < n),
      (stage n).step m =
        eqToHom (hobj_le n (m + 1) (Nat.succ_le_of_lt hm)) ≫ ch.step m ≫
          eqToHom (hobj_le n m (Nat.le_of_lt hm)).symm := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
    | succ n ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · change fraisseExtStep n (stage n).obj (stage n).step
            (nextPair n (stage n)).1 (nextPair n (stage n)).2 m = _
        rw [fraisseExtStep_of_lt _ _ _ _ hlt, ih m hlt]
        simp [ch, Category.assoc]
      · simp [ch, Category.assoc]
  have hproj_le : ∀ (n i j : ℕ) (hj : j ≤ n) (hij : i ≤ j),
      (stage n).proj hij =
        eqToHom (hobj_le n j hj) ≫ ch.proj hij ≫ eqToHom (hobj_le n i (hij.trans hj)).symm := by
    intro n i j
    induction j with
    | zero =>
      intro hj hij
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
      rw [CatChain.proj_refl (stage n) 0, CatChain.proj_refl ch 0,
        Category.id_comp, eqToHom_trans, eqToHom_refl]
    | succ j ihj =>
      intro hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · rw [CatChain.proj_refl (stage n) (j + 1), CatChain.proj_refl ch (j + 1),
          Category.id_comp, eqToHom_trans, eqToHom_refl]
      · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
        have hjn : j < n := Nat.lt_of_succ_le hj
        rw [(stage n).proj_succ hij', ch.proj_succ hij', hstep_le n j hjn,
          ihj (Nat.le_of_lt hjn) hij']
        simp [Category.assoc]
  refine ⟨ch, ?_, ?_⟩
  · intro A
    obtain ⟨k, rfl⟩ := henumObj A
    let n := Nat.pair 0 k
    have hunp1 : n.unpair.1 = 0 := by simp [n]
    have hX_eq : ch.obj (n + 1) = (nextPair n (stage n)).1 := by
      change fraisseExtObj n (stage n).obj (nextPair n (stage n)).1 (n + 1) = _
      exact fraisseExtObj_of_gt _ _ (Nat.lt_succ_self n)
    have hnp : nextPair n (stage n) =
        let h := hdir (ch.obj n) (enumObj n.unpair.2)
        ⟨Classical.choose h, Classical.choice (Classical.choose_spec h).1⟩ := by
      simp only [nextPair, hunp1, ↓reduceDIte]
    have hunp2 : n.unpair.2 = k := by simp [n]
    have hX_eq' : ch.obj (n + 1) = Classical.choose (hdir (ch.obj n) (enumObj k)) := by
      rw [hX_eq, hnp, hunp2]
    obtain ⟨_, ⟨r⟩⟩ := Classical.choose_spec (hdir (ch.obj n) (enumObj k))
    exact ⟨n + 1, ⟨eqToHom hX_eq' ≫ r⟩⟩
  · intro i A π
    obtain ⟨k, hk⟩ := henumMor (ch.obj i) A π
    let n := Nat.pair 1 (Nat.pair i k)
    have hi_le_n : i ≤ n := le_trans (Nat.left_le_pair i k) (Nat.right_le_pair 1 (Nat.pair i k))
    have hunp1 : n.unpair.1 = 1 := by simp [n]
    have hi_eq : n.unpair.2.unpair.1 = i := by simp [n]
    have hk_eq : n.unpair.2.unpair.2 = k := by simp [n]
    let π' : A ⟶ (stage n).obj i := π ≫ eqToHom (hobj_le n i hi_le_n).symm
    have hopt_eq : enumMor ((stage n).obj i) k = some ⟨A, π'⟩ := by
      have h0 : (stage n).obj i = ch.obj i := hobj_le n i hi_le_n
      have hcongr : ∀ (X Y : C) (hXY : X = Y) (f : A ⟶ Y),
          enumMor X k = some ⟨A, f ≫ eqToHom hXY.symm⟩ ↔ enumMor Y k = some ⟨A, f⟩ := by
        intro X Y hXY f
        subst hXY
        simp
      exact (hcongr ((stage n).obj i) (ch.obj i) h0 π).mpr hk
    have hnp : nextPair n (stage n) =
        let h := hamalg ((stage n).proj hi_le_n) π'
        ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩ := by
      dsimp only [nextPair]
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      generalize n.unpair.2.unpair.1 = i1 at hi_eq hi_le_n ⊢
      subst hi_eq
      rw [dite_eq_left_of_eq_true (eq_true hi_le_n), hk_eq, hopt_eq]
      rfl
    have hX_eq : ch.obj (n + 1) = (nextPair n (stage n)).1 := by
      change fraisseExtObj n (stage n).obj (nextPair n (stage n)).1 (n + 1) = _
      exact fraisseExtObj_of_gt _ _ (Nat.lt_succ_self n)
    have hstep_n : ch.step n =
        eqToHom hX_eq ≫ (nextPair n (stage n)).2 ≫ eqToHom (hobj_le n n (le_refl n)).symm := by
      change fraisseExtStep n (stage n).obj (stage n).step
        (nextPair n (stage n)).1 (nextPair n (stage n)).2 n ≫
        eqToHom (hobj_le (n + 1) n (Nat.le_succ n)) = _
      rw [fraisseExtStep_self]
      simp [Category.assoc]
    let h := hamalg ((stage n).proj hi_le_n) π'
    let s₀ := Classical.choose (Classical.choose_spec h)
    obtain ⟨s₁, hcomm⟩ := Classical.choose_spec (Classical.choose_spec h)
    have hX_eq' : ch.obj (n + 1) = Classical.choose h := by
      rw [hX_eq, hnp]
    have hstep_n' : ch.step n =
        eqToHom hX_eq' ≫ s₀ ≫ eqToHom (hobj_le n n (le_refl n)).symm := by
      have hsigma : ∀ (p q : Σ X : C, X ⟶ (stage n).obj n) (hpq : p = q),
          p.2 = eqToHom (congrArg Sigma.fst hpq) ≫ q.2 := by
        intro p q hpq
        cases hpq
        simp
      rw [hstep_n, hsigma (nextPair n (stage n)) _ hnp]
      simp [s₀]
    refine ⟨n + 1, Nat.le_succ_of_le hi_le_n, eqToHom hX_eq' ≫ s₁, ?_⟩
    rw [ch.proj_succ hi_le_n, hstep_n']
    have hproj_eq := hproj_le n i n (le_refl n) hi_le_n
    calc
      (eqToHom hX_eq' ≫ s₁) ≫ π
          = eqToHom hX_eq' ≫ (s₁ ≫ π') ≫ eqToHom (hobj_le n i hi_le_n) := by
            simp [π', Category.assoc]
      _ = eqToHom hX_eq' ≫ (s₀ ≫ (stage n).proj hi_le_n) ≫
            eqToHom (hobj_le n i hi_le_n) := by
            rw [hcomm]
      _ = eqToHom hX_eq' ≫
            (s₀ ≫ (eqToHom (hobj_le n n (le_refl n)) ≫ ch.proj hi_le_n ≫
              eqToHom (hobj_le n i hi_le_n).symm)) ≫
            eqToHom (hobj_le n i hi_le_n) := by
            congr 3
      _ = (eqToHom hX_eq' ≫ s₀ ≫ eqToHom (hobj_le n n (le_refl n)).symm) ≫
            ch.proj hi_le_n := by
            simp [Category.assoc]

end FraisseCategories

end Papers.arxiv_2501_17098
