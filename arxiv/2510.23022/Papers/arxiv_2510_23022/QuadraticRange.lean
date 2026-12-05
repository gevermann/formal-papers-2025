module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23022.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Range Realization via Filling Sets

Formalization of Section 4.1 (`Proposition lemmaQuadratic`) and Section 4.2 of Isaac Rajagopal,
*Possible Sizes of Sumsets* (`arXiv:2510.23022`, Discrete Analysis 2026), showing that every
cardinality in `[h * k - h + 1, k ^ h / 4 ^ (2 * h ^ 2)] \ Δ_{h, k}` belongs to
`Finset.sumsetSizeSet ℤ h k` whenever `k > 4 ^ h * h ^ 2`.

## Main declarations

* `Papers.arxiv_2510_23022.IsFilling`, `Papers.arxiv_2510_23022.isFilling_def`,
  `Papers.arxiv_2510_23022.isFilling_iff`, `Papers.arxiv_2510_23022.IsFilling.mono_h`,
  `Papers.arxiv_2510_23022.IsFilling.insert_mem`, `Papers.arxiv_2510_23022.isFilling_Icc`:
  `(h, d)`-filling finite subsets of `ℤ` and basic monotonicity/closure properties.
* `Papers.arxiv_2510_23022.lemmaauxilliary`: inductive construction of `(h, d)`-filling subsets
  of size `k` containing `[0, k / 8]` when `h ≥ 2`, `k ≥ 4 ^ (h + 1)`, and
  `k - 1 ≤ d ≤ k ^ h / 4 ^ ((h ^ 2 + h) / 2)`.
* `Papers.arxiv_2510_23022.lemmaQuadratic`: realization of
  `[h * k - h + 1, k ^ h / 4 ^ (2 * h ^ 2)]` outside `Finset.rajagopalMissingSet h k` inside
  `Finset.sumsetSizeSet ℤ h k` for `k > 4 ^ h * h ^ 2`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022):
* Section 4.1, Proposition `\label{lemmaQuadratic}` (L458-460): `lemmaQuadratic`.
* Section 4.2, Definition (L483-486): `IsFilling`, `IsFilling.mono_h`, `IsFilling.insert_mem`,
  `isFilling_Icc`.
* Section 4.2, Lemma `\label{lemmaauxilliary}` (L488-524): `lemmaauxilliary`.
* Section 4.2, Proof of Proposition `\label{lemmaQuadratic}` (L528-536): `lemmaQuadratic`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2510_23022

section Filling

/-- A finite set `A ⊆ Finset.Icc (0 : ℤ) (d : ℤ)` is `(h, d)`-filling if its `h`-fold sumset
`h • A` equals `Finset.Icc (0 : ℤ) ((h : ℤ) * d)`. -/
def IsFilling (h d : ℕ) (A : Finset ℤ) : Prop :=
  A ⊆ Finset.Icc (0 : ℤ) (d : ℤ) ∧ h • A = Finset.Icc (0 : ℤ) ((h : ℤ) * d)

/-- Definitional unfolding of `IsFilling`. -/
theorem isFilling_def (h d : ℕ) (A : Finset ℤ) :
    IsFilling h d A =
      (A ⊆ Finset.Icc (0 : ℤ) (d : ℤ) ∧ h • A = Finset.Icc (0 : ℤ) ((h : ℤ) * d)) := by
  rfl

/-- Logical characterization of `IsFilling`. -/
@[simp, grind =]
theorem isFilling_iff {h d : ℕ} {A : Finset ℤ} :
    IsFilling h d A ↔
      A ⊆ Finset.Icc (0 : ℤ) (d : ℤ) ∧ h • A = Finset.Icc (0 : ℤ) ((h : ℤ) * d) := by
  rfl

private lemma nsmul_subset_nsmul {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {A B : Finset X} (hAB : A ⊆ B) : ∀ n : ℕ, n • A ⊆ n • B
  | 0 => by rw [zero_nsmul, zero_nsmul]
  | n + 1 => by
    rw [succ_nsmul, succ_nsmul]
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    exact Finset.add_mem_add (nsmul_subset_nsmul hAB n hx) (hAB hy)

private lemma add_nsmul_finset {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (A : Finset X) (a b : ℕ) : (a + b) • A = a • A + b • A := by
  induction b with
  | zero => simp
  | succ n ih => rw [← add_assoc, succ_nsmul, succ_nsmul, ih, add_assoc]

private lemma nsmul_bounds {A : Finset ℤ} {d : ℕ} (hA : A ⊆ Finset.Icc (0 : ℤ) (d : ℤ)) :
    ∀ (n : ℕ) {x : ℤ}, x ∈ n • A → 0 ≤ x ∧ x ≤ (n : ℤ) * (d : ℤ)
  | 0, x, hx => by
    rw [zero_nsmul, Finset.mem_zero] at hx
    subst hx
    simp
  | n + 1, x, hx => by
    rw [succ_nsmul] at hx
    obtain ⟨y, hy, a, ha, rfl⟩ := Finset.mem_add.mp hx
    have hyb := nsmul_bounds hA n hy
    have hab := Finset.mem_Icc.mp (hA ha)
    push_cast
    exact ⟨by linarith, by linarith⟩

private lemma zero_mem_of_filling {h d : ℕ} {A : Finset ℤ}
    (hh : 1 ≤ h) (hA : IsFilling h d A) : (0 : ℤ) ∈ A := by
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  subst hm
  have h0 : (0 : ℤ) ∈ (m + 1) • A := by
    rw [hA.2, Finset.mem_Icc]
    exact ⟨le_rfl, by positivity⟩
  rw [succ_nsmul] at h0
  obtain ⟨y, hy, a, ha, hya⟩ := Finset.mem_add.mp h0
  have hyb := nsmul_bounds hA.1 m hy
  have hab := Finset.mem_Icc.mp (hA.1 ha)
  have ha0 : a = 0 := by linarith
  rwa [← ha0]

private lemma upper_mem_of_filling {h d : ℕ} {A : Finset ℤ}
    (hh : 1 ≤ h) (hA : IsFilling h d A) : (d : ℤ) ∈ A := by
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  subst hm
  have hd : ((m + 1 : ℕ) : ℤ) * (d : ℤ) ∈ (m + 1) • A := by
    rw [hA.2, Finset.mem_Icc]
    exact ⟨by positivity, le_rfl⟩
  rw [succ_nsmul] at hd
  obtain ⟨y, hy, a, ha, hya⟩ := Finset.mem_add.mp hd
  have hyb := nsmul_bounds hA.1 m hy
  have hab := Finset.mem_Icc.mp (hA.1 ha)
  push_cast at hya
  have had : a = (d : ℤ) := by linarith
  rwa [← had]

/-- If `A` is `(h, d)`-filling with `1 ≤ h`, then `A` is `(i, d)`-filling for every `i ≥ h`. -/
theorem IsFilling.mono_h {h i d : ℕ} {A : Finset ℤ}
    (hh : 1 ≤ h) (hi : h ≤ i) (hA : IsFilling h d A) : IsFilling i d A := by
  have h0 : (0 : ℤ) ∈ A := zero_mem_of_filling hh hA
  have hd : (d : ℤ) ∈ A := upper_mem_of_filling hh hA
  induction i, hi using Nat.le_induction with
  | base => exact hA
  | succ m hm ih =>
    refine ⟨hA.1, Finset.Subset.antisymm ?_ ?_⟩
    · intro z hz
      exact Finset.mem_Icc.mpr (nsmul_bounds hA.1 (m + 1) hz)
    · intro z hz
      rw [Finset.mem_Icc] at hz
      rw [succ_nsmul, ih.2]
      by_cases hle : z ≤ (m : ℤ) * (d : ℤ)
      · simpa [add_zero] using Finset.add_mem_add (Finset.mem_Icc.mpr ⟨hz.1, hle⟩) h0
      · have hm1 : 1 ≤ m := le_trans hh hm
        have hdm : (d : ℤ) ≤ (m : ℤ) * (d : ℤ) := by
          nlinarith [show (1 : ℤ) ≤ (m : ℤ) by exact_mod_cast hm1,
            show (0 : ℤ) ≤ (d : ℤ) by exact_mod_cast Nat.zero_le d]
        have hsub : z - (d : ℤ) ∈ Finset.Icc (0 : ℤ) ((m : ℤ) * (d : ℤ)) := by
          rw [Finset.mem_Icc]
          push_cast at hz
          constructor <;> linarith
        simpa [sub_add_cancel] using Finset.add_mem_add hsub hd

/-- Adding any element `a ∈ Finset.Icc (0 : ℤ) (d : ℤ)` to an `(h, d)`-filling set preserves
`(h, d)`-fillingness. -/
theorem IsFilling.insert_mem {h d : ℕ} {A : Finset ℤ} {a : ℤ}
    (hA : IsFilling h d A) (ha : a ∈ Finset.Icc (0 : ℤ) (d : ℤ)) : IsFilling h d (insert a A) := by
  have hsub : insert a A ⊆ Finset.Icc (0 : ℤ) (d : ℤ) := Finset.insert_subset ha hA.1
  refine ⟨hsub, Finset.Subset.antisymm ?_ ?_⟩
  · calc h • insert a A ⊆ h • Finset.Icc (0 : ℤ) (d : ℤ) := nsmul_subset_nsmul hsub h
      _ = Finset.Icc (0 : ℤ) ((h : ℤ) * d) := PaperLib.Finset.nsmul_Icc_int_zero_right h
  · rw [← hA.2]
    exact nsmul_subset_nsmul (Finset.subset_insert a A) h

/-- The full integer interval `Finset.Icc (0 : ℤ) (d : ℤ)` is `(h, d)`-filling for all `h, d`. -/
theorem isFilling_Icc (h d : ℕ) : IsFilling h d (Finset.Icc (0 : ℤ) (d : ℤ)) :=
  ⟨Finset.Subset.rfl, PaperLib.Finset.nsmul_Icc_int_zero_right h⟩

end Filling

section Helpers

private lemma extend_to_card_greedy {k d : ℕ} {A' : Finset ℤ}
    (hA'_sub : A' ⊆ Finset.Icc (0 : ℤ) (d : ℤ))
    (hkd : k ≤ d + 1)
    (hcard : A'.card + (k / 8 + 1) ≤ k) :
    ∃ A : Finset ℤ, A' ⊆ A ∧ A ⊆ Finset.Icc (0 : ℤ) (d : ℤ) ∧
      A.card = k ∧ Finset.Icc (0 : ℤ) ((k / 8 : ℕ) : ℤ) ⊆ A := by
  let R : Finset ℤ := Finset.Icc (0 : ℤ) (d : ℤ) \ A'
  let L : List ℤ := R.sort (· ≤ ·)
  let m : ℕ := k - A'.card
  let B : Finset ℤ := (L.take m).toFinset
  let A : Finset ℤ := A' ∪ B
  have hR_card : R.card = d + 1 - A'.card := by
    rw [Finset.card_sdiff_of_subset hA'_sub, Int.card_Icc]
    omega
  have hL_len : L.length = R.card := Finset.length_sort (· ≤ ·)
  have hm_le : m ≤ L.length := by omega
  have hL_nodup : L.Nodup := Finset.sort_nodup R (· ≤ ·)
  have hB_card : B.card = m := by
    rw [List.toFinset_card_of_nodup hL_nodup.take, List.length_take, min_eq_left hm_le]
  have hB_sub_R : B ⊆ R := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)
  have hdisj : Disjoint A' B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_sdiff.mp (hB_sub_R hxB)).2 hxA
  have hB_sub_Icc : B ⊆ Finset.Icc (0 : ℤ) (d : ℤ) := fun x hx ↦
    (Finset.mem_sdiff.mp (hB_sub_R hx)).1
  refine ⟨A, Finset.subset_union_left, Finset.union_subset hA'_sub hB_sub_Icc, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hB_card]
    omega
  · intro x hx
    have hx_bounds := Finset.mem_Icc.mp hx
    have hx_d : x ∈ Finset.Icc (0 : ℤ) (d : ℤ) := Finset.mem_Icc.mpr ⟨hx_bounds.1, by omega⟩
    by_contra hxA
    have hxA' : x ∉ A' := fun h ↦ hxA (Finset.mem_union_left B h)
    have hxB : x ∉ B := fun h ↦ hxA (Finset.mem_union_right A' h)
    have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mpr ⟨hx_d, hxA'⟩)
    have hx_not_take : x ∉ L.take m := fun h ↦ hxB (List.mem_toFinset.mpr h)
    have hx_drop : x ∈ L.drop m := by
      have hsplit : x ∈ L.take m ++ L.drop m := by rwa [List.take_append_drop]
      exact (List.mem_append.mp hsplit).resolve_left hx_not_take
    have hL_pair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort R (· ≤ ·)
    rw [← List.take_append_drop m L, List.pairwise_append] at hL_pair
    have hy_le_x : ∀ y ∈ B, y ≤ x := by
      intro y hy
      exact hL_pair.2.2 y (List.mem_toFinset.mp hy) x hx_drop
    have hins_sub : insert x B ⊆ Finset.Icc (0 : ℤ) ((k / 8 : ℕ) : ℤ) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact hx
      · have hyR := Finset.mem_sdiff.mp (hB_sub_R hyB)
        have hy0 := (Finset.mem_Icc.mp hyR.1).1
        exact Finset.mem_Icc.mpr ⟨hy0, le_trans (hy_le_x y hyB) hx_bounds.2⟩
    have hins_card := Finset.card_le_card hins_sub
    rw [Finset.card_insert_of_notMem hxB, hB_card, Int.card_Icc] at hins_card
    omega

private lemma nsmul_image_add_const (S : Finset ℤ) (c : ℤ) :
    ∀ j : ℕ, j • (S.image (fun x ↦ c + x)) = (j • S).image (fun x ↦ (j : ℤ) * c + x)
  | 0 => by
    ext x
    simp [Finset.mem_zero]
  | j + 1 => by
    rw [succ_nsmul, succ_nsmul, nsmul_image_add_const S c j]
    ext z
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨s, hs, rfl⟩, v, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨s + t, ⟨s, hs, t, ht, rfl⟩, ?_⟩
      push_cast
      ring
    · rintro ⟨w, ⟨s, hs, t, ht, rfl⟩, rfl⟩
      refine ⟨(j : ℤ) * c + s, ⟨s, hs, rfl⟩, c + t, ⟨t, ht, rfl⟩, ?_⟩
      push_cast
      ring

private lemma isFilling_succ_glue {h' d dtilde : ℕ} (hh' : 1 ≤ h')
    (hdtilde_pos : 1 ≤ dtilde) (hdtilde_lt : dtilde < d)
    {U : Finset ℤ} (hU : IsFilling h' dtilde U) :
    IsFilling (h' + 1) d
      (U ∪ ((Finset.range (d / dtilde + 1)).image (fun i : ℕ ↦ (i : ℤ) * (dtilde : ℤ))) ∪
        U.image (fun x ↦ ((d : ℤ) - (dtilde : ℤ)) + x)) := by
  let M : Finset ℤ :=
    (Finset.range (d / dtilde + 1)).image (fun i : ℕ ↦ (i : ℤ) * (dtilde : ℤ))
  let V : Finset ℤ := U.image (fun x ↦ ((d : ℤ) - (dtilde : ℤ)) + x)
  let A' : Finset ℤ := U ∪ M ∪ V
  have hU_sub : U ⊆ Finset.Icc (0 : ℤ) (d : ℤ) := fun x hx ↦ by
    have := Finset.mem_Icc.mp (hU.1 hx)
    exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 (by omega)⟩
  have hM_sub : M ⊆ Finset.Icc (0 : ℤ) (d : ℤ) := fun z hz ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hi
    have hi_mul : i * dtilde ≤ d := by
      calc i * dtilde ≤ (d / dtilde) * dtilde := Nat.mul_le_mul_right dtilde (by omega)
        _ ≤ d := Nat.div_mul_le_self d dtilde
    exact Finset.mem_Icc.mpr ⟨by positivity, by exact_mod_cast hi_mul⟩
  have hV_sub : V ⊆ Finset.Icc (0 : ℤ) (d : ℤ) := fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have := Finset.mem_Icc.mp (hU.1 hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA'_sub : A' ⊆ Finset.Icc (0 : ℤ) (d : ℤ) :=
    Finset.union_subset (Finset.union_subset hU_sub hM_sub) hV_sub
  refine ⟨hA'_sub, Finset.Subset.antisymm ?_ ?_⟩
  · calc (h' + 1) • A' ⊆ (h' + 1) • Finset.Icc (0 : ℤ) (d : ℤ) :=
          nsmul_subset_nsmul hA'_sub (h' + 1)
      _ = Finset.Icc (0 : ℤ) (((h' + 1 : ℕ) : ℤ) * d) :=
          PaperLib.Finset.nsmul_Icc_int_zero_right (h' + 1)
  · intro z hz
    rw [Finset.mem_Icc] at hz
    have hU_sub_A' : U ⊆ A' :=
      Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hM_sub_A' : M ⊆ A' :=
      Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    have hV_sub_A' : V ⊆ A' := Finset.subset_union_right
    by_cases htail : ((h' + 1 : ℕ) : ℤ) * ((d : ℤ) - (dtilde : ℤ)) ≤ z
    · have hfill_succ : IsFilling (h' + 1) dtilde U := hU.mono_h hh' (Nat.le_succ h')
      let w : ℤ := z - ((h' + 1 : ℕ) : ℤ) * ((d : ℤ) - (dtilde : ℤ))
      have hw_mem : w ∈ (h' + 1) • U := by
        rw [hfill_succ.2, Finset.mem_Icc]
        dsimp [w]
        push_cast at htail hz ⊢
        constructor <;> linarith
      have hz_mem_V : z ∈ (h' + 1) • V := by
        rw [nsmul_image_add_const U ((d : ℤ) - (dtilde : ℤ)) (h' + 1)]
        refine Finset.mem_image.mpr ⟨w, hw_mem, ?_⟩
        dsimp [w]
        ring
      exact nsmul_subset_nsmul hV_sub_A' (h' + 1) hz_mem_V
    · have hz_lt : z < ((h' + 1 : ℕ) : ℤ) * ((d : ℤ) - (dtilde : ℤ)) := by omega
      let step : ℕ := d - dtilde
      have hstep_pos : 0 < step := by omega
      have hstep_cast : (step : ℤ) = (d : ℤ) - (dtilde : ℤ) := by
        dsimp [step]
        omega
      have hz_nat_lt : z.toNat < step * (h' + 1) := by
        have h1 : (z.toNat : ℤ) < (step : ℤ) * ((h' + 1 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hz.1, hstep_cast, mul_comm]
          exact hz_lt
        exact_mod_cast h1
      let j : ℕ := z.toNat / step
      let rem : ℕ := z.toNat % step
      have hj_le : j ≤ h' := by
        have hj_lt : j < h' + 1 := Nat.div_lt_of_lt_mul hz_nat_lt
        omega
      have hrem_lt_step : rem < step := Nat.mod_lt _ hstep_pos
      have hz_decomp : z.toNat = j * step + rem := by
        simpa [j, rem, mul_comm] using (Nat.div_add_mod z.toNat step).symm
      have hdiv_lt : d < (d / dtilde + 1) * dtilde := by
        have h1 := Nat.lt_mul_div_succ d hdtilde_pos
        rwa [mul_comm] at h1
      have hstep_lt_mul : step < (d / dtilde) * dtilde := by
        rw [Nat.add_mul, one_mul] at hdiv_lt
        omega
      have hrem_lt_mul : rem < dtilde * (d / dtilde) := by
        rw [mul_comm]
        exact lt_trans hrem_lt_step hstep_lt_mul
      let i : ℕ := rem / dtilde
      let r : ℕ := rem % dtilde
      have hi_lt : i < d / dtilde := Nat.div_lt_of_lt_mul hrem_lt_mul
      have hr_lt : r < dtilde := Nat.mod_lt _ hdtilde_pos
      have hrem_decomp : rem = i * dtilde + r := by
        simpa [i, r, mul_comm] using (Nat.div_add_mod rem dtilde).symm
      have hr_mem_hU : (r : ℤ) ∈ h' • U := by
        rw [hU.2, Finset.mem_Icc]
        have hr_le : r ≤ h' * dtilde := by
          calc r ≤ dtilde := hr_lt.le
            _ = 1 * dtilde := (one_mul dtilde).symm
            _ ≤ h' * dtilde := Nat.mul_le_mul_right dtilde hh'
        exact ⟨Nat.cast_nonneg r, by exact_mod_cast hr_le⟩
      have hsplit_h : h' • U = j • U + (h' - j) • U := by
        rw [← add_nsmul_finset, Nat.add_sub_of_le hj_le]
      rw [hsplit_h] at hr_mem_hU
      obtain ⟨s₁, hs₁, s₂, hs₂, hrs⟩ := Finset.mem_add.mp hr_mem_hU
      have hs₁_V : (j : ℤ) * ((d : ℤ) - (dtilde : ℤ)) + s₁ ∈ j • V := by
        rw [nsmul_image_add_const U ((d : ℤ) - (dtilde : ℤ)) j]
        exact Finset.mem_image_of_mem _ hs₁
      have hi_M : (i : ℤ) * (dtilde : ℤ) ∈ M :=
        Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
      have hmem_sum :
          ((j : ℤ) * ((d : ℤ) - (dtilde : ℤ)) + s₁) + s₂ + (i : ℤ) * (dtilde : ℤ) ∈
            j • A' + (h' - j) • A' + 1 • A' := by
        refine Finset.add_mem_add (Finset.add_mem_add ?_ ?_) ?_
        · exact nsmul_subset_nsmul hV_sub_A' j hs₁_V
        · exact nsmul_subset_nsmul hU_sub_A' (h' - j) hs₂
        · rw [one_nsmul]
          exact hM_sub_A' hi_M
      have hsum_eq :
          ((j : ℤ) * ((d : ℤ) - (dtilde : ℤ)) + s₁) + s₂ + (i : ℤ) * (dtilde : ℤ) = z := by
        have h1 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.1
        have h2 : (z.toNat : ℤ) = (j : ℤ) * (step : ℤ) + (rem : ℤ) := by exact_mod_cast hz_decomp
        have h3 : (rem : ℤ) = (i : ℤ) * (dtilde : ℤ) + (r : ℤ) := by exact_mod_cast hrem_decomp
        rw [← h1, h2, hstep_cast, h3, ← hrs]
        ring
      have hns_eq : j • A' + (h' - j) • A' + 1 • A' = (h' + 1) • A' := by
        rw [← add_nsmul_finset, ← add_nsmul_finset, Nat.add_sub_of_le hj_le]
      rwa [hsum_eq, hns_eq] at hmem_sum

end Helpers

section MainLemmas

/-- Inductive filling-set lemma (`lemmaauxilliary` in `main.tex`): for `h ≥ 2`, `k ≥ 4 ^ (h + 1)`,
and `k - 1 ≤ d ≤ k ^ h / 4 ^ ((h ^ 2 + h) / 2)`, there exists an `(h, d)`-filling set `A` of
cardinality `k` containing `Finset.Icc (0 : ℤ) ((k / 8 : ℕ) : ℤ)`. -/
theorem lemmaauxilliary {h k d : ℕ} (hh : 2 ≤ h) (hk : 4 ^ (h + 1) ≤ k)
    (hd_lo : k - 1 ≤ d) (hd_hi : d * 4 ^ ((h ^ 2 + h) / 2) ≤ k ^ h) :
    ∃ A : Finset ℤ, IsFilling h d A ∧ A.card = k ∧
      Finset.Icc (0 : ℤ) ((k / 8 : ℕ) : ℤ) ⊆ A := by
  induction h, hh using Nat.le_induction generalizing k d with
  | base =>
    have hk64 : 64 ≤ k := by simpa using hk
    have hd_sq : 64 * d ≤ k ^ 2 := by
      have : (2 ^ 2 + 2) / 2 = 3 := by norm_num
      rw [this] at hd_hi
      linarith
    let dtilde : ℕ := Nat.sqrt d
    have hd_63 : 63 ≤ d := by omega
    have hdtilde_7 : 7 ≤ dtilde := by
      have : 7 ^ 2 ≤ d := by omega
      exact Nat.le_sqrt.mpr this
    have hdtilde_sq : dtilde ^ 2 ≤ d := by
      rw [sq]
      exact Nat.sqrt_le d
    have hdtilde_lt_d : dtilde < d := by
      have hsq : dtilde < dtilde * dtilde := by nlinarith
      exact lt_of_lt_of_le hsq (by simpa [sq] using hdtilde_sq)
    have hdtilde_le_k8 : dtilde ≤ k / 8 := by
      have h8_sq : (8 * dtilde) ^ 2 ≤ k ^ 2 := by
        calc (8 * dtilde) ^ 2 = 64 * dtilde ^ 2 := by ring
          _ ≤ 64 * d := Nat.mul_le_mul_left 64 hdtilde_sq
          _ ≤ k ^ 2 := hd_sq
      have h8 : 8 * dtilde ≤ k := (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp h8_sq
      omega
    have hd_lt_succ_sq : d < (dtilde + 1) ^ 2 := by
      have h1 := Nat.lt_succ_sqrt d
      simpa [dtilde, sq] using h1
    have hdiv_le : d / dtilde ≤ dtilde + 2 := by
      have hle : d ≤ dtilde * (dtilde + 2) := by
        have : (dtilde + 1) ^ 2 = dtilde * (dtilde + 2) + 1 := by ring
        omega
      exact Nat.div_le_of_le_mul hle
    let U : Finset ℤ := Finset.Icc (0 : ℤ) (dtilde : ℤ)
    let M : Finset ℤ :=
      (Finset.range (d / dtilde + 1)).image (fun i : ℕ ↦ (i : ℤ) * (dtilde : ℤ))
    let V : Finset ℤ := U.image (fun x ↦ ((d : ℤ) - (dtilde : ℤ)) + x)
    let A' : Finset ℤ := U ∪ M ∪ V
    have hfill' : IsFilling 2 d A' :=
      isFilling_succ_glue (by omega) (by omega) hdtilde_lt_d (isFilling_Icc 1 dtilde)
    have hA'_card : A'.card ≤ 3 * (k / 8) + 5 := by
      have hU_c : U.card = dtilde + 1 := by
        rw [Int.card_Icc]
        omega
      have hM_c : M.card ≤ d / dtilde + 1 :=
        le_trans Finset.card_image_le (by rw [Finset.card_range])
      have hV_c : V.card ≤ U.card := Finset.card_image_le
      have h1 : A'.card ≤ (U ∪ M).card + V.card := Finset.card_union_le _ _
      have h2 : (U ∪ M).card ≤ U.card + M.card := Finset.card_union_le _ _
      omega
    have hcard_le : A'.card + (k / 8 + 1) ≤ k := by omega
    obtain ⟨A, hAA', hA_sub, hA_card, hA_Icc⟩ :=
      extend_to_card_greedy hfill'.1 (by omega) hcard_le
    have hfill : IsFilling 2 d A := by
      refine ⟨hA_sub, Finset.Subset.antisymm ?_ ?_⟩
      · calc 2 • A ⊆ 2 • Finset.Icc (0 : ℤ) (d : ℤ) := nsmul_subset_nsmul hA_sub 2
          _ = Finset.Icc (0 : ℤ) ((2 : ℕ) * (d : ℤ)) :=
            PaperLib.Finset.nsmul_Icc_int_zero_right 2
      · rw [← hfill'.2]
        exact nsmul_subset_nsmul hAA' 2
    exact ⟨A, hfill, hA_card, hA_Icc⟩
  | succ m hm ih =>
    by_cases hsmall : d * 4 ^ ((m ^ 2 + m) / 2) ≤ k ^ m
    · have hk_m : 4 ^ (m + 1) ≤ k := by
        calc 4 ^ (m + 1) ≤ 4 ^ (m + 1 + 1) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
          _ ≤ k := hk
      obtain ⟨A, hA_fill, hA_card, hA_Icc⟩ := ih hk_m hd_lo hsmall
      exact ⟨A, hA_fill.mono_h (by omega) (Nat.le_succ m), hA_card, hA_Icc⟩
    · have hbig : k ^ m < d * 4 ^ ((m ^ 2 + m) / 2) := Nat.lt_of_not_ge hsmall
      have hexp : ((m + 1) ^ 2 + (m + 1)) / 2 = (m ^ 2 + m) / 2 + (m + 1) := by
        have hnum : (m + 1) ^ 2 + (m + 1) = (m ^ 2 + m) + 2 * (m + 1) := by ring
        rw [hnum, Nat.add_mul_div_left _ _ (by norm_num)]
      have hpow_step : 4 ^ (((m + 1) ^ 2 + (m + 1)) / 2) =
          4 ^ (m + 1) * 4 ^ ((m ^ 2 + m) / 2) := by
        rw [hexp, pow_add, mul_comm]
      have hk_256 : 256 ≤ k := by
        have h4 : 4 ≤ m + 2 := by omega
        have : 256 = 4 ^ 4 := by norm_num
        rw [this]
        exact le_trans (Nat.pow_le_pow_right (by norm_num) h4) hk
      have hk_pos : 0 < k := by omega
      let dtilde : ℕ := 4 * d / k
      let ktilde : ℕ := (k + 3) / 4
      have hktilde_ge : 4 ^ (m + 1) ≤ ktilde := by
        have h4mul : 4 * 4 ^ (m + 1) ≤ k := by
          simpa [pow_succ', mul_comm, mul_assoc] using hk
        dsimp [ktilde]
        omega
      have hktilde_hi : dtilde * 4 ^ ((m ^ 2 + m) / 2) ≤ ktilde ^ m := by
        have hkdtilde : k * dtilde ≤ 4 * d := Nat.mul_div_le (4 * d) k
        have h4ktilde : k ≤ 4 * ktilde := by
          dsimp [ktilde]
          omega
        have h4pow_pos : 0 < 4 ^ m := pow_pos (by norm_num) m
        have hmul_le :
            k * 4 ^ m * (dtilde * 4 ^ ((m ^ 2 + m) / 2)) ≤ k * 4 ^ m * ktilde ^ m := by
          calc k * 4 ^ m * (dtilde * 4 ^ ((m ^ 2 + m) / 2))
              = (k * dtilde) * (4 ^ m * 4 ^ ((m ^ 2 + m) / 2)) := by ring
            _ ≤ (4 * d) * (4 ^ m * 4 ^ ((m ^ 2 + m) / 2)) :=
                Nat.mul_le_mul_right _ hkdtilde
            _ = d * (4 ^ (m + 1) * 4 ^ ((m ^ 2 + m) / 2)) := by
                rw [pow_succ']
                ring
            _ = d * 4 ^ (((m + 1) ^ 2 + (m + 1)) / 2) := by rw [← hpow_step]
            _ ≤ k ^ (m + 1) := hd_hi
            _ = k * k ^ m := by rw [pow_succ']
            _ ≤ k * (4 * ktilde) ^ m := Nat.mul_le_mul_left k (Nat.pow_le_pow_left h4ktilde m)
            _ = k * 4 ^ m * ktilde ^ m := by rw [mul_pow]; ring
        exact Nat.le_of_mul_le_mul_left hmul_le (Nat.mul_pos hk_pos h4pow_pos)
      have hd_gt_4k : 4 * k < d := by
        let t : ℕ := (m ^ 2 + m) / 2
        have hm2m_even : Even (m ^ 2 + m) := by
          have : m ^ 2 + m = m * (m + 1) := by ring
          rw [this]
          exact Nat.even_mul_succ_self m
        have ht2 : 2 * t = m ^ 2 + m := by
          obtain ⟨q, hq⟩ := hm2m_even
          dsimp [t]
          omega
        have ht3 : 3 ≤ t := by
          have : 6 ≤ m ^ 2 + m := by nlinarith
          omega
        have hexp_le : t + 1 ≤ (m + 2) * (m - 1) := by
          have h2le : 2 ≤ m ^ 2 + m := by nlinarith
          have hmul : (m + 2) * (m - 1) = m ^ 2 + m - 2 := by
            zify [show 1 ≤ m by omega, h2le]
            ring
          rw [hmul, ← ht2]
          omega
        have h4pow_le : 4 * 4 ^ t ≤ k ^ (m - 1) := by
          calc 4 * 4 ^ t = 4 ^ (t + 1) := by rw [pow_succ']
            _ ≤ 4 ^ ((m + 2) * (m - 1)) := Nat.pow_le_pow_right (by norm_num) hexp_le
            _ = (4 ^ (m + 2)) ^ (m - 1) := by rw [pow_mul]
            _ ≤ k ^ (m - 1) := Nat.pow_le_pow_left hk (m - 1)
        have hkm : k * k ^ (m - 1) = k ^ m := by
          conv_rhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
        have hk_big : 4 * k * 4 ^ t < d * 4 ^ t := by
          calc 4 * k * 4 ^ t = k * (4 * 4 ^ t) := by ring
            _ ≤ k * k ^ (m - 1) := Nat.mul_le_mul_left k h4pow_le
            _ = k ^ m := hkm
            _ < d * 4 ^ t := hbig
        exact Nat.lt_of_mul_lt_mul_right hk_big
      have hdtilde_16 : 16 ≤ dtilde := by
        have : 16 * k ≤ 4 * d := by omega
        exact (Nat.le_div_iff_mul_le hk_pos).mpr this
      have hdtilde_lt_d : dtilde < d := by
        have h4 : 4 * d / k ≤ 4 * d / 256 := Nat.div_le_div_left hk_256 (by norm_num)
        dsimp [dtilde]
        omega
      have hexists_tilde :
          ∃ tildeA : Finset ℤ, IsFilling m dtilde tildeA ∧ tildeA.card ≤ ktilde := by
        by_cases hcond : ktilde - 1 ≤ dtilde
        · obtain ⟨tildeA, htf, htc, _⟩ := ih hktilde_ge hcond hktilde_hi
          exact ⟨tildeA, htf, le_of_eq htc⟩
        · have hdt_le : dtilde + 1 ≤ ktilde := by omega
          refine ⟨Finset.Icc (0 : ℤ) (dtilde : ℤ), isFilling_Icc m dtilde, ?_⟩
          rw [Int.card_Icc]
          omega
      obtain ⟨tildeA, htilde_fill, htilde_card⟩ := hexists_tilde
      let M : Finset ℤ :=
        (Finset.range (d / dtilde + 1)).image (fun i : ℕ ↦ (i : ℤ) * (dtilde : ℤ))
      let V : Finset ℤ := tildeA.image (fun x ↦ ((d : ℤ) - (dtilde : ℤ)) + x)
      let A' : Finset ℤ := tildeA ∪ M ∪ V
      have hfill' : IsFilling (m + 1) d A' :=
        isFilling_succ_glue (by omega) (by omega) hdtilde_lt_d htilde_fill
      have hdiv_bound : d / dtilde ≤ 17 * k / 64 := by
        have h4d_lt : 4 * d < k * (dtilde + 1) := by
          simpa [dtilde, mul_comm] using Nat.lt_mul_div_succ (4 * d) hk_pos
        have h16_le : 16 * (dtilde + 1) ≤ 17 * dtilde := by omega
        have h64_le : 64 * (d / dtilde) * dtilde ≤ 17 * k * dtilde := by
          calc 64 * (d / dtilde) * dtilde = 64 * (d / dtilde * dtilde) := by ring
            _ ≤ 64 * d := Nat.mul_le_mul_left 64 (Nat.div_mul_le_self d dtilde)
            _ = 16 * (4 * d) := by ring
            _ ≤ 16 * (k * (dtilde + 1)) := Nat.mul_le_mul_left 16 h4d_lt.le
            _ = k * (16 * (dtilde + 1)) := by ring
            _ ≤ k * (17 * dtilde) := Nat.mul_le_mul_left k h16_le
            _ = 17 * k * dtilde := by ring
        have h64_div : 64 * (d / dtilde) ≤ 17 * k :=
          Nat.le_of_mul_le_mul_right h64_le (by omega)
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      have hA'_card : A'.card ≤ 2 * ktilde + (17 * k / 64 + 1) := by
        have hM_c : M.card ≤ d / dtilde + 1 :=
          le_trans Finset.card_image_le (by rw [Finset.card_range])
        have hV_c : V.card ≤ tildeA.card := Finset.card_image_le
        have h1 : A'.card ≤ (tildeA ∪ M).card + V.card := Finset.card_union_le _ _
        have h2 : (tildeA ∪ M).card ≤ tildeA.card + M.card := Finset.card_union_le _ _
        omega
      have hcard_le : A'.card + (k / 8 + 1) ≤ k := by
        dsimp [ktilde] at hA'_card
        omega
      obtain ⟨A, hAA', hA_sub, hA_card, hA_Icc⟩ :=
        extend_to_card_greedy hfill'.1 (by omega) hcard_le
      have hfill : IsFilling (m + 1) d A := by
        refine ⟨hA_sub, Finset.Subset.antisymm ?_ ?_⟩
        · calc (m + 1) • A ⊆ (m + 1) • Finset.Icc (0 : ℤ) (d : ℤ) :=
                nsmul_subset_nsmul hA_sub (m + 1)
            _ = Finset.Icc (0 : ℤ) (((m + 1 : ℕ) : ℤ) * d) :=
                PaperLib.Finset.nsmul_Icc_int_zero_right (m + 1)
        · rw [← hfill'.2]
          exact nsmul_subset_nsmul hAA' (m + 1)
      exact ⟨A, hfill, hA_card, hA_Icc⟩

private lemma mem_nsmul_insert_zero {C : Finset ℤ} :
    ∀ (n : ℕ) {z : ℤ}, z ∈ n • insert (0 : ℤ) C →
      z = 0 ∨ ∃ s : ℕ, 1 ≤ s ∧ s ≤ n ∧ z ∈ s • C
  | 0, z, hz => by
    rw [zero_nsmul, Finset.mem_zero] at hz
    exact Or.inl hz
  | n + 1, z, hz => by
    rw [succ_nsmul] at hz
    obtain ⟨y, hy, a, ha, rfl⟩ := Finset.mem_add.mp hz
    rcases Finset.mem_insert.mp ha with rfl | haC
    · rw [add_zero]
      rcases mem_nsmul_insert_zero n hy with rfl | ⟨s, hs1, hsn, hys⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, hs1, Nat.le_succ_of_le hsn, hys⟩
    · rcases mem_nsmul_insert_zero n hy with rfl | ⟨s, hs1, hsn, hys⟩
      · exact Or.inr ⟨1, le_rfl, Nat.succ_pos n, by simpa [one_nsmul] using haC⟩
      · exact Or.inr ⟨s + 1, by omega, Nat.succ_le_succ hsn,
          by rw [succ_nsmul]; exact Finset.add_mem_add hys haC⟩

private lemma zero_mem_nsmul_of_mem {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) :
    ∀ n : ℕ, (0 : ℤ) ∈ n • A
  | 0 => by rw [zero_nsmul, Finset.mem_zero]
  | n + 1 => by
    rw [succ_nsmul]
    simpa only [add_zero] using Finset.add_mem_add (zero_mem_nsmul_of_mem h0 n) h0

private lemma lemmaQuadratic_aux (hn k t : ℕ) (hh2 : 2 ≤ hn) (hk : 4 ^ hn * hn ^ 2 < k)
    (ht_lo : hn * k - hn + 1 ≤ t) (ht_hi : t ≤ k ^ hn / 4 ^ (2 * hn ^ 2))
    (ht_not_miss : t ∉ Finset.rajagopalMissingSet hn k) :
    ∃ A : Finset ℤ, A.card = k ∧ (hn • A).card = t := by
  have hpos : 0 < hn := by omega
  have hk65 : 65 ≤ k := by
    have h16 : 16 * 4 ≤ 4 ^ hn * hn ^ 2 :=
      Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hh2))
        (Nat.pow_le_pow_left hh2 2)
    omega
  have hk_sub_ge : 4 ^ (hn + 1) ≤ k - 1 := by
    have hmul : 4 ^ (hn + 1) ≤ 4 ^ hn * hn ^ 2 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    omega
  have hh_sq_le : hn ^ 2 ≤ (k - 1) / 8 := by
    have h8 : 8 ≤ 4 ^ hn :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hh2)
    have hmul : 8 * hn ^ 2 ≤ k - 1 := by
      have := Nat.mul_le_mul_right (hn ^ 2) h8
      omega
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  let m : ℕ := hn * (k - 1) + 1
  have hm_eq : hn * k - hn + 1 = m := by
    dsimp [m]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hm_le_t : m ≤ t := by
    rw [← hm_eq]
    exact ht_lo
  let qdiv : ℕ := (t - m) / hn
  let r : ℕ := (t - m) % hn
  have hr_lt : r < hn := Nat.mod_lt _ hpos
  have htm_eq : t - m = qdiv * hn + r := by
    simpa [qdiv, r, mul_comm] using (Nat.div_add_mod (t - m) hn).symm
  have ht_eq : t = m + qdiv * hn + r := by
    have hadd : m + (t - m) = t := Nat.add_sub_of_le hm_le_t
    omega
  have hchoice : ∃ i d : ℕ, 1 ≤ i ∧ i ≤ hn ∧ k - 2 ≤ d ∧
      hn * d ≤ t ∧ hn * (i + d) - i + 2 = t := by
    by_cases hr0 : r = 0
    · refine ⟨1, k - 2 + qdiv, le_rfl, by omega, Nat.le_add_right _ _, ?_, ?_⟩
      · have hle : hn * (k - 2 + qdiv) ≤ m + qdiv * hn := by
          dsimp [m]
          have hle1 : hn * (k - 2) ≤ hn * (k - 1) := Nat.mul_le_mul_left _ (by omega)
          nlinarith
        omega
      · have h1d : 1 + (k - 2 + qdiv) = k - 1 + qdiv := by omega
        have hle1 : 1 ≤ hn * (k - 1) := Nat.mul_pos hpos (by omega)
        rw [h1d, Nat.mul_add, ht_eq, hr0, add_zero]
        dsimp [m]
        rw [mul_comm qdiv hn]
        omega
    · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hqdiv_r : hn - 1 ≤ qdiv + r := by
        by_contra hlt
        have hr_le : r ≤ hn - 2 - qdiv := by omega
        have hq_lt_min : qdiv < min hn k - 2 := by
          have hk_gt : hn < k := by
            have : hn < 4 ^ hn * hn ^ 2 := by nlinarith [pow_pos (by norm_num : 0 < 4) hn]
            omega
          rw [min_eq_left hk_gt.le]
          omega
        apply ht_not_miss
        rw [Finset.mem_rajagopalMissingSet_iff]
        refine ⟨qdiv, hq_lt_min, ?_, ?_⟩ <;> omega
      let i : ℕ := hn + 1 - r
      let d : ℕ := k + qdiv - i
      refine ⟨i, d, by omega, by omega, ?_, ?_, ?_⟩
      · dsimp [i, d]
        omega
      · have hle : hn * d ≤ m + qdiv * hn := by
          have hd_le : d ≤ k - 2 + qdiv := by
            dsimp [i, d]
            omega
          have := Nat.mul_le_mul_left hn hd_le
          dsimp [m]
          have hle2 : hn * (k - 2) ≤ hn * (k - 1) := Nat.mul_le_mul_left _ (by omega)
          nlinarith
        omega
      · have hid : i + d = k + qdiv := by
          dsimp [i, d]
          omega
        have hhk : hn ≤ hn * k := Nat.le_mul_of_pos_right _ (by omega)
        have hmul_sub : hn * (k - 1) = hn * k - hn := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hi_le : i ≤ hn * (k + qdiv) := by
          have : i ≤ hn := by dsimp [i]; omega
          have : hn ≤ hn * (k + qdiv) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        rw [hid, Nat.mul_add, ht_eq]
        dsimp [m, i]
        rw [hmul_sub, mul_comm qdiv hn]
        omega
  obtain ⟨i, d, hi1, hih, hd_lo, hhd_le, hcard_t⟩ := hchoice
  have hd_hi : d * 4 ^ ((hn ^ 2 + hn) / 2) ≤ (k - 1) ^ hn := by
    have hexp_le : (hn ^ 2 + hn) / 2 + hn ≤ 2 * hn ^ 2 := by
      have h1 : hn ^ 2 + hn ≤ 2 * hn ^ 2 := by nlinarith
      have h2 : (hn ^ 2 + hn) / 2 ≤ hn ^ 2 := Nat.div_le_of_le_mul h1
      have h3 : hn ≤ hn ^ 2 := by nlinarith
      omega
    have hpow_le : 4 ^ ((hn ^ 2 + hn) / 2) * 2 ^ hn ≤ 4 ^ (2 * hn ^ 2) := by
      calc 4 ^ ((hn ^ 2 + hn) / 2) * 2 ^ hn
          ≤ 4 ^ ((hn ^ 2 + hn) / 2) * 4 ^ hn :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
        _ = 4 ^ ((hn ^ 2 + hn) / 2 + hn) := (pow_add _ _ _).symm
        _ ≤ 4 ^ (2 * hn ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp_le
    have ht_mul : t * 4 ^ (2 * hn ^ 2) ≤ k ^ hn :=
      (Nat.le_div_iff_mul_le (pow_pos (by norm_num) _)).mp ht_hi
    have hk_double : k ≤ 2 * (k - 1) := by omega
    have hmul_2 : d * 4 ^ ((hn ^ 2 + hn) / 2) * 2 ^ hn ≤ (k - 1) ^ hn * 2 ^ hn := by
      calc d * 4 ^ ((hn ^ 2 + hn) / 2) * 2 ^ hn
          ≤ d * 4 ^ (2 * hn ^ 2) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left d hpow_le
        _ ≤ (hn * d) * 4 ^ (2 * hn ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left d hpos)
        _ ≤ t * 4 ^ (2 * hn ^ 2) := Nat.mul_le_mul_right _ hhd_le
        _ ≤ k ^ hn := ht_mul
        _ ≤ (2 * (k - 1)) ^ hn := Nat.pow_le_pow_left hk_double _
        _ = (k - 1) ^ hn * 2 ^ hn := by rw [mul_pow, mul_comm]
    exact Nat.le_of_mul_le_mul_right hmul_2 (pow_pos (by norm_num) _)
  obtain ⟨B, hB_fill, hB_card, hB_Icc⟩ :=
    lemmaauxilliary hh2 hk_sub_ge (by omega : (k - 1) - 1 ≤ d) hd_hi
  have hB_sq : Finset.Icc (0 : ℤ) ((hn ^ 2 : ℕ) : ℤ) ⊆ B := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    exact hB_Icc (Finset.mem_Icc.mpr ⟨hx.1, le_trans hx.2 (by exact_mod_cast hh_sq_le)⟩)
  let C : Finset ℤ := B.image (fun x ↦ x + (i : ℤ))
  let A : Finset ℤ := insert (0 : ℤ) C
  have h0_not_C : (0 : ℤ) ∉ C := by
    intro h0C
    obtain ⟨x, hxB, hx0⟩ := Finset.mem_image.mp h0C
    have := (Finset.mem_Icc.mp (hB_fill.1 hxB)).1
    omega
  have hA_card : A.card = k := by
    rw [Finset.card_insert_of_notMem h0_not_C,
      Finset.card_image_of_injective B (fun _ _ heq ↦ by omega), hB_card]
    omega
  have hC_sub : C ⊆ Finset.Icc (i : ℤ) ((i : ℤ) + (d : ℤ)) := by
    intro z hz
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hz
    have hx := Finset.mem_Icc.mp (hB_fill.1 hxB)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_eq : hn • A = insert (0 : ℤ) (Finset.Icc (i : ℤ) ((hn : ℤ) * ((i : ℤ) + d))) := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro z hz
      rcases mem_nsmul_insert_zero hn hz with rfl | ⟨s, hs1, hsh, hzs⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        have hs_sub : s • C ⊆ Finset.Icc ((s : ℤ) * (i : ℤ)) ((s : ℤ) * ((i : ℤ) + d)) := by
          calc s • C ⊆ s • Finset.Icc (i : ℤ) ((i : ℤ) + d) := nsmul_subset_nsmul hC_sub s
            _ = Finset.Icc ((s : ℤ) * (i : ℤ)) ((s : ℤ) * ((i : ℤ) + d)) :=
                PaperLib.Finset.nsmul_Icc_int (by omega) s
        have hzs_b := Finset.mem_Icc.mp (hs_sub hzs)
        have hsi : (i : ℤ) ≤ (s : ℤ) * (i : ℤ) :=
          le_mul_of_one_le_left (by positivity) (by exact_mod_cast hs1)
        have hsid : (s : ℤ) * ((i : ℤ) + d) ≤ (hn : ℤ) * ((i : ℤ) + d) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsh) (by positivity)
        exact Finset.mem_Icc.mpr ⟨le_trans hsi hzs_b.1, le_trans hzs_b.2 hsid⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzI
      · exact zero_mem_nsmul_of_mem (Finset.mem_insert_self 0 C) hn
      · rw [Finset.mem_Icc] at hzI
        by_cases hlow : z ≤ (hn : ℤ) * (i : ℤ)
        · have hz_sub : z - (i : ℤ) ∈ Finset.Icc (0 : ℤ) ((hn ^ 2 : ℕ) : ℤ) := by
            rw [Finset.mem_Icc]
            have hhi_sq : (hn : ℤ) * (i : ℤ) - (i : ℤ) ≤ ((hn ^ 2 : ℕ) : ℤ) := by
              have h1 : ((hn - 1 : ℕ) : ℤ) * (i : ℤ) ≤ (hn : ℤ) * (hn : ℤ) := by
                apply mul_le_mul
                · exact_mod_cast (by omega : hn - 1 ≤ hn)
                · exact_mod_cast hih
                · positivity
                · positivity
              have h2 : ((hn - 1 : ℕ) : ℤ) = (hn : ℤ) - 1 := by
                have : 1 ≤ hn := by omega
                omega
              rw [h2] at h1
              push_cast
              linarith
            exact ⟨by linarith [hzI.1], le_trans (by linarith) hhi_sq⟩
          have hzC : z ∈ C := Finset.mem_image.mpr ⟨z - (i : ℤ), hB_sq hz_sub, by ring⟩
          have hzA : z ∈ A := Finset.mem_insert_of_mem hzC
          have h1_eq : hn • A = (hn - 1) • A + A := by
            obtain ⟨m', hm'⟩ : ∃ m', hn = m' + 1 := ⟨hn - 1, by omega⟩
            rw [hm', succ_nsmul]
            simp
          rw [h1_eq]
          simpa using Finset.add_mem_add
            (zero_mem_nsmul_of_mem (Finset.mem_insert_self 0 C) (hn - 1)) hzA
        · have hw_mem : z - (hn : ℤ) * (i : ℤ) ∈ hn • B := by
            rw [hB_fill.2, Finset.mem_Icc]
            constructor <;> linarith [hzI.2]
          have hC_eq : C = B.image (fun x ↦ (i : ℤ) + x) := by
            ext y
            simp [C, add_comm]
          have hz_hC : z ∈ hn • C := by
            rw [hC_eq, nsmul_image_add_const B (i : ℤ) hn]
            exact Finset.mem_image.mpr ⟨z - (hn : ℤ) * (i : ℤ), hw_mem, by ring⟩
          exact nsmul_subset_nsmul (Finset.subset_insert 0 C) hn hz_hC
  have h0_not_Icc : (0 : ℤ) ∉ Finset.Icc (i : ℤ) ((hn : ℤ) * ((i : ℤ) + d)) := by
    rw [Finset.mem_Icc]
    rintro ⟨hi0, _⟩
    have : (0 : ℤ) < (i : ℤ) := by exact_mod_cast hi1
    linarith
  have hsum_card : (hn • A).card = t := by
    rw [hsum_eq, Finset.card_insert_of_notMem h0_not_Icc, Int.card_Icc]
    have hile : i ≤ hn * (i + d) := by
      calc i = 1 * i := (one_mul i).symm
        _ ≤ hn * i := Nat.mul_le_mul_right i (by omega)
        _ ≤ hn * (i + d) := Nat.mul_le_mul_left hn (Nat.le_add_right i d)
    have hcast : ((hn : ℤ) * ((i : ℤ) + d) + 1 - (i : ℤ)) =
        (((hn * (i + d) - i + 1 : ℕ)) : ℤ) := by
      zify [hile]
      ring
    rw [hcast, Int.toNat_natCast]
    omega
  exact ⟨A, hA_card, hsum_card⟩

/-- Proposition `lemmaQuadratic` from Section 4.1 (`main.tex`): for `k > 4 ^ h * h ^ 2`, every
integer in `[h * k - h + 1, k ^ h / 4 ^ (2 * h ^ 2)]` outside `Finset.rajagopalMissingSet h k` lies
in `Finset.sumsetSizeSet ℤ h k`. -/
theorem lemmaQuadratic (h : ℕ+) {k : ℕ} (hk : 4 ^ (h : ℕ) * (h : ℕ) ^ 2 < k) :
    Set.Icc ((h : ℕ) * k - (h : ℕ) + 1) (k ^ (h : ℕ) / 4 ^ (2 * (h : ℕ) ^ 2)) \
      (Finset.rajagopalMissingSet h k : Set ℕ) ⊆ Finset.sumsetSizeSet ℤ h k := by
  intro t ht
  obtain ⟨⟨ht_lo, ht_hi⟩, ht_not_miss⟩ := ht
  rcases Nat.lt_or_ge (h : ℕ) 2 with hh1 | hh2
  · have h1 : (h : ℕ) = 1 := by have := h.pos; omega
    simp only [h1, one_mul, pow_one, one_pow, mul_one] at ht_lo ht_hi hk
    have hlo_k : k ≤ t := by omega
    have hhi_lt : k / 4 ^ 2 < k := Nat.div_lt_self (by omega) (by norm_num)
    omega
  · have ht_not_miss' : t ∉ Finset.rajagopalMissingSet (h : ℕ) k := by
      simpa using ht_not_miss
    obtain ⟨A, hA_card, hA_sum⟩ :=
      lemmaQuadratic_aux (h : ℕ) k t hh2 hk ht_lo ht_hi ht_not_miss'
    exact ⟨A, hA_card, by simpa [Finset.pnatSumset_eq_nsmul] using hA_sum⟩

end MainLemmas

end Papers.arxiv_2510_23022
