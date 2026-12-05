module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Bertin, T. Zaïmi, "A
   characterization of the distances between Pisot numbers generating the same number field",
   arXiv:2503.21028, https://arxiv.org/abs/2503.21028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21028.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.Order.Hom.Set

/-!
# Increasing Enumeration and Difference Sets of Pisot Generators

Infinitude, strictly increasing enumeration `\theta_1 < \theta_2 < \cdots`, positive difference
set `D_K`, and consecutive difference set `C_K` for the set `\wp_K` of Pisot numbers generating a
real number field `K`, following Bertin and Zaïmi, *A characterization of the distances between
Pisot numbers generating the same number field* (`arXiv:2503.21028v1`, Section 1), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_21028.pisotSet_infinite`,
  `Papers.arxiv_2503_21028.pisotSet_nonempty`: every real number field `(K, σ₁)` contains
  infinitely many Pisot generators.
* `Papers.arxiv_2503_21028.pisotSeq`, `Papers.arxiv_2503_21028.pisotOrderIso`: the strictly
  increasing enumeration `ℕ → ℝ` (and order isomorphism `ℕ ≃o pisotSet K σ₁`) of `\wp_K`.
* `Papers.arxiv_2503_21028.pisotDiffSet`: the set `D_K = {\theta_n - \theta_m | n > m}` of
  positive differences between Pisot generators of `K`, together with the pointwise identities
  `(\wp_K - \wp_K) ∩ (0, ∞) = D_K`, `\wp_K - \wp_K = (-D_K) ∪ {0} ∪ D_K`, and `D_K ⊆ E_K`.
* `Papers.arxiv_2503_21028.consecutivePisotDiffs`: the set
  `C_K = {\theta_{n+1} - \theta_n | n ∈ ℕ}` of differences of consecutive elements of `\wp_K`.
* `Papers.arxiv_2503_21028.pisotSeq_rat`, `Papers.arxiv_2503_21028.pisotDiffSet_rat`,
  `Papers.arxiv_2503_21028.pisotSet_sub_pisotSet_rat`,
  `Papers.arxiv_2503_21028.consecutivePisotDiffs_rat`: explicit evaluations over `ℚ` and
  degree-`1` real number fields.

## Source correspondence

* `main.tex` (`arXiv:2503.21028v1`), Section 1 (`\theta_n`,
  `D_K`, Equation (1), `C_K`, and the rational case `K = ℚ`).

## Formalization Notes

None in this module.
-/

public section

open NumberField NumberField.InfinitePlace
open scoped IntermediateField NumberField Pointwise NNReal ENNReal

namespace Papers.arxiv_2503_21028

section Infinitude

private lemma exists_infinitePlace_ne_realPlace {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ w : InfinitePlace K, w ≠ realPlace σ₁ := by
  classical
  by_contra h
  push Not at h
  have hsum : ∑ w : InfinitePlace K, mult w = Module.finrank ℚ K :=
    NumberField.InfinitePlace.sum_mult_eq
  have hone : ∑ w : InfinitePlace K, mult w = 1 := by
    rw [Finset.sum_eq_single (realPlace σ₁)]
    · exact (realPlace_isReal σ₁).mult_eq_one
    · intro w _ hw
      exact False.elim (hw (h w))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  omega

private lemma exists_pisot_generator_of_two_le_finrank {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ α : 𝓞 K, 1 < σ₁ (α : K) ∧ ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (α : K) < 1 := by
  classical
  let w₁ : InfinitePlace K := realPlace σ₁
  obtain ⟨w₀, hw₀_ne⟩ := exists_infinitePlace_ne_realPlace σ₁ hd
  let f₀ : InfinitePlace K → ℝ≥0 := fun _ ↦ (1 / 2 : ℝ≥0)
  let B : ℝ≥0 := (NumberField.mixedEmbedding.minkowskiBound K ↑1).toNNReal + 1
  have hf₀_ne : ∀ w : InfinitePlace K, w ≠ w₁ → f₀ w ≠ 0 := by
    intro _ _
    norm_num [f₀]
  obtain ⟨g, hg_eq, hg_prod⟩ := NumberField.mixedEmbedding.adjust_f K (w₁ := w₁) B hf₀_ne
  have hvol :
      NumberField.mixedEmbedding.minkowskiBound K ↑1 <
        MeasureTheory.volume (NumberField.mixedEmbedding.convexBodyLT K g) := by
    rw [NumberField.mixedEmbedding.convexBodyLT_volume, hg_prod]
    have hlt_B : NumberField.mixedEmbedding.minkowskiBound K ↑1 < (B : ℝ≥0∞) := by
      have hne_top : NumberField.mixedEmbedding.minkowskiBound K ↑1 ≠ ⊤ :=
        (NumberField.mixedEmbedding.minkowskiBound_lt_top K ↑1).ne
      rw [← ENNReal.coe_toNNReal hne_top]
      exact ENNReal.coe_lt_coe.mpr (lt_add_one _)
    have hfac : (1 : ℝ≥0∞) ≤ NumberField.mixedEmbedding.convexBodyLTFactor K := by
      exact_mod_cast NumberField.mixedEmbedding.one_le_convexBodyLTFactor K
    calc NumberField.mixedEmbedding.minkowskiBound K ↑1
        < (B : ℝ≥0∞) := hlt_B
      _ = 1 * (B : ℝ≥0∞) := (one_mul _).symm
      _ ≤ NumberField.mixedEmbedding.convexBodyLTFactor K * (B : ℝ≥0∞) := by gcongr
  obtain ⟨α₀, hα₀_ne, hα₀_lt⟩ :=
    NumberField.mixedEmbedding.exists_ne_zero_mem_ringOfIntegers_lt K hvol
  let α : 𝓞 K := if 0 ≤ σ₁ (α₀ : K) then α₀ else -α₀
  have hα_ne : α ≠ 0 := by
    dsimp [α]
    split_ifs
    · exact hα₀_ne
    · exact neg_ne_zero.mpr hα₀_ne
  have hα_pos : 0 < σ₁ (α : K) := by
    have hσ_ne : σ₁ (α₀ : K) ≠ 0 := by
      intro h0
      apply hα₀_ne
      exact Subtype.ext (σ₁.injective (h0.trans (map_zero σ₁).symm))
    dsimp [α]
    split_ifs with hnonneg
    · exact lt_of_le_of_ne hnonneg hσ_ne.symm
    · push Not at hnonneg
      simp only [map_neg, Left.neg_pos_iff]
      exact hnonneg
  have hw_lt : ∀ w : InfinitePlace K, w ≠ w₁ → w (α : K) < 1 := by
    intro w hw
    have habs : w (α : K) = w (α₀ : K) := by
      dsimp [α]
      split_ifs
      · rfl
      · rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
        simp
    rw [habs]
    have hgw : (g w : ℝ) = 1 / 2 := by
      rw [hg_eq w hw]
      norm_num [f₀]
    linarith [hα₀_lt w, hgw]
  have hnorm_ge : (1 : ℝ) ≤ ((|Algebra.norm ℚ (α : K)| : ℚ) : ℝ) := by
    have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ α| :=
      Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hα_ne)
    have h2 : ((Algebra.norm ℤ α : ℤ) : ℚ) = Algebra.norm ℚ (α : K) :=
      Algebra.coe_norm_int α
    have h3 : (1 : ℝ) ≤ ((|Algebra.norm ℤ α| : ℤ) : ℝ) := by exact_mod_cast h1
    have h4 : (((|Algebra.norm ℤ α| : ℤ) : ℚ) : ℝ) = ((|Algebra.norm ℚ (α : K)| : ℚ) : ℝ) := by
      push_cast [h2]
      rfl
    rwa [← Rat.cast_intCast, h4] at h3
  have hother_lt : (∏ w ∈ Finset.univ.erase w₁, w (α : K) ^ mult w) < 1 := by
    have hw₀_mem : w₀ ∈ Finset.univ.erase w₁ :=
      Finset.mem_erase.mpr ⟨hw₀_ne, Finset.mem_univ w₀⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase w₁) _ hw₀_mem]
    have hw₀_pow_lt : w₀ (α : K) ^ mult w₀ < 1 :=
      pow_lt_one₀ (apply_nonneg w₀ _) (hw_lt w₀ hw₀_ne) NumberField.InfinitePlace.mult_ne_zero
    have hrest_le :
        (∏ w ∈ (Finset.univ.erase w₁).erase w₀, w (α : K) ^ mult w) ≤ 1 := by
      calc (∏ w ∈ (Finset.univ.erase w₁).erase w₀, w (α : K) ^ mult w)
          ≤ ∏ _w ∈ (Finset.univ.erase w₁).erase w₀, (1 : ℝ) := by
            gcongr with w hw
            have hne₁ : w ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
            exact pow_le_one₀ (apply_nonneg w _) (hw_lt w hne₁).le
        _ = 1 := Finset.prod_const_one
    calc w₀ (α : K) ^ mult w₀ * ∏ w ∈ (Finset.univ.erase w₁).erase w₀, w (α : K) ^ mult w
        ≤ w₀ (α : K) ^ mult w₀ * 1 :=
          mul_le_mul_of_nonneg_left hrest_le (by positivity)
      _ = w₀ (α : K) ^ mult w₀ := mul_one _
      _ < 1 := hw₀_pow_lt
  have hw₁_eq : w₁ (α : K) ^ mult w₁ = σ₁ (α : K) := by
    rw [(realPlace_isReal σ₁).mult_eq_one, pow_one, realPlace_apply, abs_of_pos hα_pos]
  have hprod :
      (1 : ℝ) ≤ σ₁ (α : K) * ∏ w ∈ Finset.univ.erase w₁, w (α : K) ^ mult w := by
    calc (1 : ℝ) ≤ ((|Algebra.norm ℚ (α : K)| : ℚ) : ℝ) := hnorm_ge
      _ = ∏ w : InfinitePlace K, w (α : K) ^ mult w :=
          (NumberField.InfinitePlace.prod_eq_abs_norm (α : K)).symm
      _ = w₁ (α : K) ^ mult w₁ * ∏ w ∈ Finset.univ.erase w₁, w (α : K) ^ mult w := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₁)]
      _ = σ₁ (α : K) * ∏ w ∈ Finset.univ.erase w₁, w (α : K) ^ mult w := by
          rw [hw₁_eq]
  have h1_lt : 1 < σ₁ (α : K) := by
    calc (1 : ℝ) ≤ σ₁ (α : K) * ∏ w ∈ Finset.univ.erase w₁, w (α : K) ^ mult w := hprod
      _ < σ₁ (α : K) * 1 := mul_lt_mul_of_pos_left hother_lt hα_pos
      _ = σ₁ (α : K) := mul_one _
  exact ⟨α, h1_lt, hw_lt⟩

/-- For any real number field `(K, σ₁)`, the set `pisotSet K σ₁` of Pisot generators of `K` is
infinite. -/
theorem pisotSet_infinite {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ) :
    (pisotSet K σ₁).Infinite := by
  have hd_pos : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt Module.finrank_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · rw [pisotSet_eq_rat_of_finrank_eq_one σ₁ hd1.symm, pisotSet_rat]
    let f : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ)
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have hnat : m + 2 = n + 2 := Nat.cast_injective hmn
      omega
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 2, by omega, rfl⟩
  · obtain ⟨α, h1_lt, hw_lt⟩ := exists_pisot_generator_of_two_le_finrank σ₁ hd2
    let f : ℕ → ℝ := fun k ↦ σ₁ (α : K) ^ (k + 1)
    have hf_strict : StrictMono f :=
      (pow_right_strictMono₀ h1_lt).comp (fun m n hmn ↦ Nat.add_lt_add_right hmn 1)
    refine (Set.infinite_range_of_injective hf_strict.injective).mono ?_
    rintro _ ⟨k, rfl⟩
    have hpow_eq : σ₁ (((α ^ (k + 1) : 𝓞 K) : K)) = f k := by
      simp [f]
    rw [← hpow_eq, mem_pisotSet_of_ringOfIntegers_iff]
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rw [hpow_eq]
      exact one_lt_pow₀ h1_lt (Nat.succ_ne_zero k)
    · simp only [map_pow]
      exact pow_lt_one₀ (apply_nonneg w _) (hw_lt w hw) (Nat.succ_ne_zero k)

/-- For any real number field `(K, σ₁)`, `pisotSet K σ₁` is nonempty. -/
theorem pisotSet_nonempty {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ) :
    (pisotSet K σ₁).Nonempty :=
  (pisotSet_infinite σ₁).nonempty

end Infinitude

/-- Every nonempty subset `S` of `pisotSet K σ₁` attains its infimum `sInf S` as a minimum. -/
theorem isLeast_csInf_of_subset_pisotSet {K : Type*} [Field K] [NumberField K] {σ₁ : K →+* ℝ}
    {S : Set ℝ} (hS : S ⊆ pisotSet K σ₁) (hne : S.Nonempty) :
    IsLeast S (sInf S) := by
  have ⟨b, hb⟩ := hne
  let T : Set ℝ := S ∩ Set.Iic b
  have hT_ne : T.Nonempty := ⟨b, hb, le_rfl⟩
  have hT_sub : T ⊆ pisotSet K σ₁ ∩ Set.Icc 1 b := by
    rintro x ⟨hxS, hxb⟩
    exact ⟨hS hxS, (one_lt_of_mem_pisotSet (hS hxS)).le, hxb⟩
  have hT_fin : T.Finite := (pisotSet_inter_Icc_finite 1 b).subset hT_sub
  have hT_bdd : BddBelow T := pisotSet_bddBelow.mono (Set.inter_subset_left.trans hS)
  have hT_least : IsLeast T (sInf T) := hT_fin.isClosed.isLeast_csInf hT_ne hT_bdd
  have hm_least : IsLeast S (sInf T) := by
    refine ⟨hT_least.1.1, fun x hxS ↦ ?_⟩
    rcases le_or_gt x b with hxb | hbx
    · exact hT_least.2 ⟨hxS, hxb⟩
    · exact hT_least.1.2.trans hbx.le
  have heq : sInf S = sInf T :=
    le_antisymm (csInf_le (pisotSet_bddBelow.mono hS) hm_least.1) (le_csInf hne hm_least.2)
  rwa [heq]

/-- For every real threshold `y`, `pisotSet K σ₁` contains elements strictly greater than `y`. -/
theorem pisotSet_inter_Ioi_nonempty {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ)
    (y : ℝ) :
    (pisotSet K σ₁ ∩ Set.Ioi y).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : pisotSet K σ₁ ⊆ pisotSet K σ₁ ∩ Set.Icc 1 y := by
    intro x hx
    refine ⟨hx, (one_lt_of_mem_pisotSet hx).le, ?_⟩
    by_contra hxy
    push Not at hxy
    have hmem : x ∈ pisotSet K σ₁ ∩ Set.Ioi y := ⟨hx, hxy⟩
    rw [hemp] at hmem
    exact hmem
  exact pisotSet_infinite σ₁ ((pisotSet_inter_Icc_finite 1 y).subset hsub)

/-- The strictly increasing enumeration `\theta_1 < \theta_2 < \cdots` (0-indexed in Lean as
`pisotSeq K σ₁ 0 < pisotSeq K σ₁ 1 < ⋯`) of `pisotSet K σ₁`. -/
noncomputable def pisotSeq (K : Type*) [Field K] [NumberField K] (σ₁ : K →+* ℝ) : ℕ → ℝ
  | 0 => sInf (pisotSet K σ₁)
  | n + 1 => sInf (pisotSet K σ₁ ∩ Set.Ioi (pisotSeq K σ₁ n))

section EnumerationAPI

variable {K : Type*} [Field K] [NumberField K]

/-- The initial term `pisotSeq K σ₁ 0` equals `sInf (pisotSet K σ₁)`. -/
theorem pisotSeq_zero_eq_sInf (σ₁ : K →+* ℝ) :
    pisotSeq K σ₁ 0 = sInf (pisotSet K σ₁) := by
  rfl

/-- Each successor term `pisotSeq K σ₁ (n + 1)` is the infimum of elements of `pisotSet K σ₁`
strictly exceeding `pisotSeq K σ₁ n`. -/
theorem pisotSeq_succ_eq_sInf (σ₁ : K →+* ℝ) (n : ℕ) :
    pisotSeq K σ₁ (n + 1) = sInf (pisotSet K σ₁ ∩ Set.Ioi (pisotSeq K σ₁ n)) := by
  rfl

/-- Every term of `pisotSeq K σ₁` belongs to `pisotSet K σ₁`. -/
theorem pisotSeq_mem (σ₁ : K →+* ℝ) (n : ℕ) :
    pisotSeq K σ₁ n ∈ pisotSet K σ₁ := by
  cases n with
  | zero =>
      exact (isLeast_csInf_of_subset_pisotSet Set.Subset.rfl (pisotSet_nonempty σ₁)).1
  | succ m =>
      exact (isLeast_csInf_of_subset_pisotSet Set.inter_subset_left
        (pisotSet_inter_Ioi_nonempty σ₁ (pisotSeq K σ₁ m))).1.1

/-- Every term of `pisotSeq K σ₁` is strictly greater than `1`. -/
theorem one_lt_pisotSeq (σ₁ : K →+* ℝ) (n : ℕ) :
    1 < pisotSeq K σ₁ n :=
  one_lt_of_mem_pisotSet (pisotSeq_mem σ₁ n)

/-- Every term of `pisotSeq K σ₁` is positive. -/
theorem pisotSeq_pos (σ₁ : K →+* ℝ) (n : ℕ) :
    0 < pisotSeq K σ₁ n :=
  zero_lt_one.trans (one_lt_pisotSeq σ₁ n)

/-- Each term of `pisotSeq K σ₁` is strictly less than the next term. -/
theorem pisotSeq_lt_succ (σ₁ : K →+* ℝ) (n : ℕ) :
    pisotSeq K σ₁ n < pisotSeq K σ₁ (n + 1) :=
  (isLeast_csInf_of_subset_pisotSet Set.inter_subset_left
    (pisotSet_inter_Ioi_nonempty σ₁ (pisotSeq K σ₁ n))).1.2

/-- The sequence `pisotSeq K σ₁` is strictly increasing. -/
theorem pisotSeq_strictMono (σ₁ : K →+* ℝ) :
    StrictMono (pisotSeq K σ₁) :=
  strictMono_nat_of_lt_succ (pisotSeq_lt_succ σ₁)

/-- `pisotSeq K σ₁ 0` is the least element of `pisotSet K σ₁`. -/
theorem pisotSeq_zero_le {σ₁ : K →+* ℝ} {x : ℝ} (hx : x ∈ pisotSet K σ₁) :
    pisotSeq K σ₁ 0 ≤ x :=
  (isLeast_csInf_of_subset_pisotSet Set.Subset.rfl (pisotSet_nonempty σ₁)).2 hx

/-- Any element of `pisotSet K σ₁` strictly greater than `pisotSeq K σ₁ n` is at least
`pisotSeq K σ₁ (n + 1)`. -/
theorem pisotSeq_succ_le_of_lt {σ₁ : K →+* ℝ} {n : ℕ} {x : ℝ}
    (hx : x ∈ pisotSet K σ₁) (hlt : pisotSeq K σ₁ n < x) :
    pisotSeq K σ₁ (n + 1) ≤ x :=
  (isLeast_csInf_of_subset_pisotSet Set.inter_subset_left
    (pisotSet_inter_Ioi_nonempty σ₁ (pisotSeq K σ₁ n))).2 ⟨hx, hlt⟩

/-- No element of `pisotSet K σ₁` lies strictly below `pisotSeq K σ₁ 0`. -/
theorem not_mem_pisotSet_of_lt_pisotSeq_zero {σ₁ : K →+* ℝ} {x : ℝ}
    (hx : x < pisotSeq K σ₁ 0) :
    x ∉ pisotSet K σ₁ :=
  fun hmem ↦ (pisotSeq_zero_le hmem).not_gt hx

/-- No element of `pisotSet K σ₁` lies strictly between `pisotSeq K σ₁ n` and
`pisotSeq K σ₁ (n + 1)`. -/
theorem not_mem_pisotSet_Ioo_pisotSeq_succ (σ₁ : K →+* ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (pisotSeq K σ₁ n) (pisotSeq K σ₁ (n + 1))) :
    x ∉ pisotSet K σ₁ :=
  fun hmem ↦ (pisotSeq_succ_le_of_lt hmem hx.1).not_gt hx.2

/-- The range of `pisotSeq K σ₁` is the entire set `pisotSet K σ₁`. -/
theorem range_pisotSeq (σ₁ : K →+* ℝ) :
    Set.range (pisotSeq K σ₁) = pisotSet K σ₁ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact pisotSeq_mem σ₁ n
  · intro x hx
    by_contra hnot
    have hlt_all : ∀ n : ℕ, pisotSeq K σ₁ n < x := by
      intro n
      induction n with
      | zero =>
          exact lt_of_le_of_ne (pisotSeq_zero_le hx) (fun heq ↦ hnot ⟨0, heq⟩)
      | succ m ih =>
          exact lt_of_le_of_ne (pisotSeq_succ_le_of_lt hx ih) (fun heq ↦ hnot ⟨m + 1, heq⟩)
    have hsub : Set.range (pisotSeq K σ₁) ⊆ pisotSet K σ₁ ∩ Set.Icc 1 x := by
      rintro _ ⟨n, rfl⟩
      exact ⟨pisotSeq_mem σ₁ n, (one_lt_pisotSeq σ₁ n).le, (hlt_all n).le⟩
    exact Set.infinite_range_of_injective (pisotSeq_strictMono σ₁).injective
      ((pisotSet_inter_Icc_finite 1 x).subset hsub)

end EnumerationAPI

/-- The canonical order isomorphism `ℕ ≃o pisotSet K σ₁` induced by `pisotSeq K σ₁`. -/
noncomputable def pisotOrderIso (K : Type*) [Field K] [NumberField K] (σ₁ : K →+* ℝ) :
    ℕ ≃o pisotSet K σ₁ :=
  StrictMono.orderIsoOfSurjective
    (fun n ↦ ⟨pisotSeq K σ₁ n, pisotSeq_mem σ₁ n⟩)
    (fun _ _ hmn ↦ pisotSeq_strictMono σ₁ hmn)
    (fun ⟨x, hx⟩ ↦ by
      rw [← range_pisotSeq σ₁] at hx
      obtain ⟨n, rfl⟩ := hx
      exact ⟨n, rfl⟩)

@[simp]
theorem coe_pisotOrderIso_apply {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ) (n : ℕ) :
    (pisotOrderIso K σ₁ n : ℝ) = pisotSeq K σ₁ n := by
  rfl

/-- Over `ℚ`, the `n`-th Pisot generator (0-indexed) is `n + 2`. -/
theorem pisotSeq_rat (n : ℕ) :
    pisotSeq ℚ (algebraMap ℚ ℝ) n = (n + 2 : ℝ) := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero, zero_add]
      refine le_antisymm ?_ ?_
      · refine pisotSeq_zero_le ?_
        rw [pisotSet_rat]
        exact ⟨2, le_rfl, by norm_num⟩
      · have hmem := pisotSeq_mem (K := ℚ) (algebraMap ℚ ℝ) 0
        rw [pisotSet_rat] at hmem
        obtain ⟨m, hm, hm_eq⟩ := hmem
        rw [← hm_eq]
        exact_mod_cast hm
  | succ k ih =>
      refine le_antisymm ?_ ?_
      · refine pisotSeq_succ_le_of_lt ?_ ?_
        · rw [pisotSet_rat]
          exact ⟨k + 3, by omega, by push_cast; ring⟩
        · rw [ih]
          push_cast
          linarith
      · have hmem := pisotSeq_mem (K := ℚ) (algebraMap ℚ ℝ) (k + 1)
        have hlt := pisotSeq_lt_succ (K := ℚ) (algebraMap ℚ ℝ) k
        rw [pisotSet_rat] at hmem
        obtain ⟨m, _, hm_eq⟩ := hmem
        rw [ih, ← hm_eq] at hlt
        have hlt_nat : k + 2 < m := by
          exact_mod_cast hlt
        rw [← hm_eq]
        have hle_nat : k + 1 + 2 ≤ m := by omega
        exact_mod_cast hle_nat

/-- For a degree-`1` real number field `(K, σ₁)`, `pisotSeq K σ₁ n = n + 2`. -/
theorem pisotSeq_eq_rat_of_finrank_eq_one {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ)
    (hd : Module.finrank ℚ K = 1) (n : ℕ) :
    pisotSeq K σ₁ n = (n + 2 : ℝ) := by
  have heq_seq : ∀ m : ℕ, pisotSeq K σ₁ m = pisotSeq ℚ (algebraMap ℚ ℝ) m := by
    intro m
    induction m with
    | zero =>
        rw [pisotSeq_zero_eq_sInf, pisotSeq_zero_eq_sInf, pisotSet_eq_rat_of_finrank_eq_one σ₁ hd]
    | succ k ih =>
        rw [pisotSeq_succ_eq_sInf, pisotSeq_succ_eq_sInf, ih,
          pisotSet_eq_rat_of_finrank_eq_one σ₁ hd]
  rw [heq_seq n, pisotSeq_rat]

/-- The set `D_K = {\theta_n - \theta_m | n > m}` of positive differences between elements of
`pisotSet K σ₁`. -/
def pisotDiffSet (K : Type*) [Field K] [NumberField K] (σ₁ : K →+* ℝ) : Set ℝ :=
  {x : ℝ | ∃ m n : ℕ, m < n ∧ pisotSeq K σ₁ n - pisotSeq K σ₁ m = x}

/-- The set `C_K = {\theta_{n+1} - \theta_n | n ∈ ℕ}` of differences of consecutive elements of
`pisotSet K σ₁`. -/
def consecutivePisotDiffs (K : Type*) [Field K] [NumberField K] (σ₁ : K →+* ℝ) : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, pisotSeq K σ₁ (n + 1) - pisotSeq K σ₁ n = x}

section DifferenceSets

variable {K : Type*} [Field K] [NumberField K]

@[simp, grind =]
theorem mem_pisotDiffSet_iff {σ₁ : K →+* ℝ} {x : ℝ} :
    x ∈ pisotDiffSet K σ₁ ↔ ∃ m n : ℕ, m < n ∧ pisotSeq K σ₁ n - pisotSeq K σ₁ m = x :=
  Iff.of_eq Set.mem_ofPred_eq

/-- Every element of `pisotDiffSet K σ₁` is strictly positive. -/
theorem pos_of_mem_pisotDiffSet {σ₁ : K →+* ℝ} {x : ℝ} (hx : x ∈ pisotDiffSet K σ₁) :
    0 < x := by
  rw [mem_pisotDiffSet_iff] at hx
  obtain ⟨m, n, hmn, rfl⟩ := hx
  exact sub_pos.mpr (pisotSeq_strictMono σ₁ hmn)

/-- `x` belongs to `pisotDiffSet K σ₁` if and only if `x = θ' - θ` for two elements
`θ < θ'` of `pisotSet K σ₁`. -/
theorem mem_pisotDiffSet_iff_exists_pisotSet {σ₁ : K →+* ℝ} {x : ℝ} :
    x ∈ pisotDiffSet K σ₁ ↔
      ∃ θ' ∈ pisotSet K σ₁, ∃ θ ∈ pisotSet K σ₁, θ < θ' ∧ θ' - θ = x := by
  rw [mem_pisotDiffSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, n, hmn, rfl⟩
    exact ⟨pisotSeq K σ₁ n, pisotSeq_mem σ₁ n, pisotSeq K σ₁ m, pisotSeq_mem σ₁ m,
      pisotSeq_strictMono σ₁ hmn, rfl⟩
  · rintro ⟨θ', hθ', θ, hθ, hlt, rfl⟩
    rw [← range_pisotSeq σ₁] at hθ' hθ
    obtain ⟨n, rfl⟩ := hθ'
    obtain ⟨m, rfl⟩ := hθ
    exact ⟨m, n, (pisotSeq_strictMono σ₁).lt_iff_lt.mp hlt, rfl⟩

/-- The difference `x - y` of any two elements `y < x` in `pisotSet K σ₁` lies in
`pisotDiffSet K σ₁`. -/
theorem sub_mem_pisotDiffSet {σ₁ : K →+* ℝ} {x y : ℝ}
    (hx : x ∈ pisotSet K σ₁) (hy : y ∈ pisotSet K σ₁) (hyx : y < x) :
    x - y ∈ pisotDiffSet K σ₁ :=
  mem_pisotDiffSet_iff_exists_pisotSet.mpr ⟨x, hx, y, hy, hyx, rfl⟩

/-- The positive part of the difference set `\wp_K - \wp_K` equals `D_K`:
`(\wp_K - \wp_K) ∩ (0, ∞) = D_K`. -/
theorem pisotSet_sub_pisotSet_inter_Ioi (σ₁ : K →+* ℝ) :
    (pisotSet K σ₁ - pisotSet K σ₁) ∩ Set.Ioi 0 = pisotDiffSet K σ₁ := by
  ext x
  rw [Set.mem_inter_iff, Set.mem_sub, Set.mem_Ioi, mem_pisotDiffSet_iff_exists_pisotSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨θ', hθ', θ, hθ, rfl⟩, hpos⟩
    exact ⟨θ', hθ', θ, hθ, sub_pos.mp hpos, rfl⟩
  · rintro ⟨θ', hθ', θ, hθ, hlt, rfl⟩
    exact ⟨⟨θ', hθ', θ, hθ, rfl⟩, sub_pos.mpr hlt⟩

/-- Decomposition of the full difference set `\wp_K - \wp_K`:
`\wp_K - \wp_K = (-D_K) ∪ {0} ∪ D_K`. -/
theorem pisotSet_sub_pisotSet_eq (σ₁ : K →+* ℝ) :
    pisotSet K σ₁ - pisotSet K σ₁ = -pisotDiffSet K σ₁ ∪ {0} ∪ pisotDiffSet K σ₁ := by
  ext x
  simp only [Set.mem_sub, Set.mem_union, Set.mem_neg, Set.mem_singleton_iff,
    mem_pisotDiffSet_iff_exists_pisotSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨θ', hθ', θ, hθ, rfl⟩
    rcases lt_trichotomy θ' θ with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨θ, hθ, θ', hθ', hlt, by ring⟩)
    · exact Or.inl (Or.inr (sub_self θ'))
    · exact Or.inr ⟨θ', hθ', θ, hθ, hgt, rfl⟩
  · rintro ((⟨θ', hθ', θ, hθ, _, hsub⟩ | rfl) | ⟨θ', hθ', θ, hθ, _, rfl⟩)
    · exact ⟨θ, hθ, θ', hθ', by linarith⟩
    · obtain ⟨θ₀, hθ₀⟩ := pisotSet_nonempty σ₁
      exact ⟨θ₀, hθ₀, θ₀, hθ₀, sub_self θ₀⟩
    · exact ⟨θ', hθ', θ, hθ, rfl⟩

/-- Equation (1): `D_K ⊆ E_K` (`pisotDiffSet K σ₁ ⊆ pisotDiffCandidates K σ₁`). -/
theorem pisotDiffSet_subset_candidates (σ₁ : K →+* ℝ) :
    pisotDiffSet K σ₁ ⊆ pisotDiffCandidates K σ₁ := by
  intro x hx
  rw [mem_pisotDiffSet_iff_exists_pisotSet] at hx
  obtain ⟨θ', hθ', θ, hθ, hlt, rfl⟩ := hx
  exact sub_mem_pisotDiffCandidates hθ' hθ hlt

@[simp, grind =]
theorem mem_consecutivePisotDiffs_iff {σ₁ : K →+* ℝ} {x : ℝ} :
    x ∈ consecutivePisotDiffs K σ₁ ↔
      ∃ n : ℕ, pisotSeq K σ₁ (n + 1) - pisotSeq K σ₁ n = x :=
  Iff.of_eq Set.mem_ofPred_eq

/-- Every consecutive gap `pisotSeq K σ₁ (n + 1) - pisotSeq K σ₁ n` belongs to
`consecutivePisotDiffs K σ₁`. -/
theorem pisotSeq_succ_sub_mem_consecutivePisotDiffs (σ₁ : K →+* ℝ) (n : ℕ) :
    pisotSeq K σ₁ (n + 1) - pisotSeq K σ₁ n ∈ consecutivePisotDiffs K σ₁ :=
  mem_consecutivePisotDiffs_iff.mpr ⟨n, rfl⟩

/-- Every consecutive difference belongs to `pisotDiffSet K σ₁` (`C_K ⊆ D_K`). -/
theorem consecutivePisotDiffs_subset_pisotDiffSet (σ₁ : K →+* ℝ) :
    consecutivePisotDiffs K σ₁ ⊆ pisotDiffSet K σ₁ := by
  intro x hx
  rw [mem_consecutivePisotDiffs_iff] at hx
  obtain ⟨n, rfl⟩ := hx
  exact mem_pisotDiffSet_iff.mpr ⟨n, n + 1, Nat.lt_succ_self n, rfl⟩

/-- Every consecutive difference belongs to `pisotDiffCandidates K σ₁` (`C_K ⊆ E_K`). -/
theorem consecutivePisotDiffs_subset_candidates (σ₁ : K →+* ℝ) :
    consecutivePisotDiffs K σ₁ ⊆ pisotDiffCandidates K σ₁ :=
  (consecutivePisotDiffs_subset_pisotDiffSet σ₁).trans (pisotDiffSet_subset_candidates σ₁)

/-- Every element of `consecutivePisotDiffs K σ₁` is strictly positive. -/
theorem pos_of_mem_consecutivePisotDiffs {σ₁ : K →+* ℝ} {x : ℝ}
    (hx : x ∈ consecutivePisotDiffs K σ₁) :
    0 < x :=
  pos_of_mem_pisotDiffSet (consecutivePisotDiffs_subset_pisotDiffSet σ₁ hx)

/-- The set `consecutivePisotDiffs K σ₁` is nonempty. -/
theorem consecutivePisotDiffs_nonempty (σ₁ : K →+* ℝ) :
    (consecutivePisotDiffs K σ₁).Nonempty :=
  ⟨pisotSeq K σ₁ 1 - pisotSeq K σ₁ 0, pisotSeq_succ_sub_mem_consecutivePisotDiffs σ₁ 0⟩

end DifferenceSets

section RationalAndRankOne

/-- Over `ℚ`, `D_ℚ` consists of the positive integers `n ≥ 1`. -/
theorem pisotDiffSet_rat :
    pisotDiffSet ℚ (algebraMap ℚ ℝ) = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = x} := by
  ext x
  rw [mem_pisotDiffSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, n, hmn, rfl⟩
    rw [pisotSeq_rat, pisotSeq_rat]
    refine ⟨n - m, by omega, ?_⟩
    rw [Nat.cast_sub hmn.le]
    ring
  · rintro ⟨n, hn, rfl⟩
    refine ⟨0, n, by omega, ?_⟩
    rw [pisotSeq_rat, pisotSeq_rat]
    simp

/-- Over `ℚ`, `\wp_ℚ - \wp_ℚ = ℤ` inside `ℝ`. -/
theorem pisotSet_sub_pisotSet_rat :
    pisotSet ℚ (algebraMap ℚ ℝ) - pisotSet ℚ (algebraMap ℚ ℝ) =
      Set.range (Int.cast : ℤ → ℝ) := by
  rw [pisotSet_sub_pisotSet_eq, pisotDiffSet_rat]
  ext x
  simp only [Set.mem_union, Set.mem_neg, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ((⟨n, _, hneg⟩ | rfl) | ⟨n, _, rfl⟩)
    · exact ⟨-(n : ℤ), by push_cast; linarith⟩
    · exact ⟨0, Int.cast_zero⟩
    · exact ⟨(n : ℤ), by simp⟩
  · rintro ⟨z, rfl⟩
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · refine Or.inl (Or.inl ⟨(-z).toNat, ?_, ?_⟩)
      · omega
      · have hz_eq : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
        exact_mod_cast hz_eq
    · exact Or.inl (Or.inr Int.cast_zero)
    · refine Or.inr ⟨z.toNat, ?_, ?_⟩
      · omega
      · have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
        exact_mod_cast hz_eq

/-- Over `ℚ`, `C_ℚ = {1}`. -/
theorem consecutivePisotDiffs_rat :
    consecutivePisotDiffs ℚ (algebraMap ℚ ℝ) = {1} := by
  ext x
  rw [mem_consecutivePisotDiffs_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    rw [pisotSeq_rat, pisotSeq_rat]
    push_cast
    ring
  · rintro rfl
    refine ⟨0, ?_⟩
    rw [pisotSeq_rat, pisotSeq_rat]
    norm_num

/-- For a degree-`1` real number field `(K, σ₁)`, `pisotDiffSet K σ₁` coincides with `D_ℚ`. -/
theorem pisotDiffSet_eq_rat_of_finrank_eq_one {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (hd : Module.finrank ℚ K = 1) :
    pisotDiffSet K σ₁ = pisotDiffSet ℚ (algebraMap ℚ ℝ) := by
  ext x
  simp only [mem_pisotDiffSet_iff, pisotSeq_eq_rat_of_finrank_eq_one σ₁ hd, pisotSeq_rat]

/-- For a degree-`1` real number field `(K, σ₁)`, `consecutivePisotDiffs K σ₁` coincides with
`C_ℚ`. -/
theorem consecutivePisotDiffs_eq_rat_of_finrank_eq_one {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (hd : Module.finrank ℚ K = 1) :
    consecutivePisotDiffs K σ₁ = consecutivePisotDiffs ℚ (algebraMap ℚ ℝ) := by
  ext x
  simp only [mem_consecutivePisotDiffs_iff, pisotSeq_eq_rat_of_finrank_eq_one σ₁ hd, pisotSeq_rat]

end RationalAndRankOne

end Papers.arxiv_2503_21028
