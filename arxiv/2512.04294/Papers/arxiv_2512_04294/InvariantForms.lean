module

/- Source paper attribution (adapted work): Mohsen Ben Abdallah and Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294 (https://arxiv.org/abs/2512.04294), DOI:
   10.1016/j.geomphys.2026.105833, Copyright © 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Adapted/modified into Lean 4 formalization; no endorsement implied. -/

public import PaperLib.RingTheory.LaurentSeries.Virasoro
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2512_04294.Bracket

/-!
# Modified Witt-Type Lie Superalgebra: Formal Witt Embedding, Perfectness, and Invariant Forms

Structural properties of the modified Witt-type Lie superalgebra `ModifiedWitt`:

1. **Embedding of `W₀` into `FormalWitt` and non-surjectivity of `ad_a`**:
   `evenToFormalWitt` maps `L_m ↦ FormalWitt.gen R m` and `G_n ↦ 0`, preserving the Lie bracket
   on `grading R 0` and acting injectively on `grading R 0`. Over any field `K`, for every
   `a ∈ grading K 0`, `⁅a, ·⁆` fails to be surjective on `grading K 0`.
2. **Perfectness and invariant bilinear forms**:
   Whenever `2` is invertible in `R`, `ModifiedWitt R` is perfect (`derivedSubmodule = ⊤`).
   Nevertheless, over any characteristic-zero field `K`, every invariant bilinear form on
   `ModifiedWitt K` vanishes identically, so no non-degenerate invariant bilinear form exists.

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.evenToFormalWitt`,
  `Papers.arxiv_2512_04294.ModifiedWitt.evenToFormalWitt_def`,
  `Papers.arxiv_2512_04294.ModifiedWitt.evenToFormalWitt_L`,
  `Papers.arxiv_2512_04294.ModifiedWitt.evenToFormalWitt_G`,
  `Papers.arxiv_2512_04294.ModifiedWitt.evenToFormalWitt_lie`,
  `Papers.arxiv_2512_04294.ModifiedWitt.coeff_evenToFormalWitt_toLaurent`,
  `Papers.arxiv_2512_04294.ModifiedWitt.evenToFormalWitt_injective_on_even`,
  `Papers.arxiv_2512_04294.ModifiedWitt.ad_even_not_surjective`: embedding of the even subalgebra
  into `FormalWitt` and non-surjectivity of the adjoint action on `grading K 0`.
- `Papers.arxiv_2512_04294.ModifiedWitt.derivedSubmodule_eq_top`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isInvariantBilinForm_eq_zero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_exists_nondegenerate_invariantBilinForm`:
  perfectness of `ModifiedWitt` and nonexistence of non-degenerate invariant bilinear forms.

## Source correspondence

- `main.tex`:
  - Section 3 and Section 6: `derivedSubmodule_eq_top`,
    `isInvariantBilinForm_eq_zero`, `not_exists_nondegenerate_invariantBilinForm`.
  - Section 4: `evenToFormalWitt`, `ad_even_not_surjective`.

## Formalization Notes

- In `\label{rem:yb}` (and Section 6), the source states that $W$ is not perfect
  ($[W, W] \subsetneq W$) when noting the nonexistence of a non-degenerate invariant bilinear form;
  `derivedSubmodule_eq_top` shows $[W, W] = W$ whenever $2$ is invertible, while
  `isInvariantBilinForm_eq_zero` confirms that no non-degenerate invariant bilinear form exists.
-/

@[expose] public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

section FormalWittEmbedding

open scoped LaurentSeries

private lemma toLaurent_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → FormalWitt R) :
    (∑ i ∈ s, f i).toLaurent = ∑ i ∈ s, (f i).toLaurent :=
  map_sum (FormalWitt.ofLaurentAddEquiv R).symm f s

/-- Canonical `R`-linear map from `ModifiedWitt R` into `FormalWitt R` sending `L R m` to
`FormalWitt.gen R m` and `G R n` to `0`. -/
noncomputable def evenToFormalWitt (R : Type*) [CommRing R] :
    ModifiedWitt R →ₗ[R] FormalWitt R :=
  liftLG (FormalWitt.gen R) (fun _ ↦ 0)

/-- Definitional unfolding of `evenToFormalWitt R`. -/
theorem evenToFormalWitt_def (R : Type*) [CommRing R] :
    evenToFormalWitt R = liftLG (FormalWitt.gen R) (fun _ ↦ 0) := rfl

/-- Evaluation of `evenToFormalWitt R` on the even generator `L R m`. -/
@[simp, grind =] theorem evenToFormalWitt_L {R : Type*} [CommRing R] (m : ℤ) :
    evenToFormalWitt R (L R m) = FormalWitt.gen R m := by
  simp [evenToFormalWitt_def]

/-- Evaluation of `evenToFormalWitt R` on the odd generator `G R n`. -/
@[simp, grind =] theorem evenToFormalWitt_G {R : Type*} [CommRing R] (n : ℤ) :
    evenToFormalWitt R (G R n) = 0 := by
  simp [evenToFormalWitt_def]

/-- On the even subalgebra `grading R 0`, `evenToFormalWitt R` preserves the Lie bracket. -/
theorem evenToFormalWitt_lie {R : Type*} [CommRing R] {x y : ModifiedWitt R}
    (hx : x ∈ grading R 0) (hy : y ∈ grading R 0) :
    evenToFormalWitt R ⁅x, y⁆ = ⁅evenToFormalWitt R x, evenToFormalWitt R y⁆ := by
  have hx1 : x.oddPart = 0 := mem_grading_zero_iff.mp hx
  have hy1 : y.oddPart = 0 := mem_grading_zero_iff.mp hy
  rw [eq_sum x, eq_sum y, hx1, hy1, Finsupp.sum_zero_index]
  simp only [add_zero, Finsupp.sum, sum_lie, lie_sum, smul_lie, lie_smul, lie_L_L, map_sum,
    map_smul, map_zsmul, evenToFormalWitt_L, FormalWitt.lie_gen, Int.cast_smul_eq_zsmul]

/-- Coefficient formula recovering `x.evenPart m` from `(evenToFormalWitt R x).toLaurent`. -/
theorem coeff_evenToFormalWitt_toLaurent {R : Type*} [CommRing R]
    (x : ModifiedWitt R) (m : ℤ) :
    (evenToFormalWitt R x).toLaurent.coeff (m + 1) = -x.evenPart m := by
  conv_lhs => rw [eq_sum x]
  simp only [Finsupp.sum, map_add, map_sum, map_smul, evenToFormalWitt_L, evenToFormalWitt_G,
    smul_zero, Finset.sum_const_zero, add_zero, toLaurent_finset_sum, FormalWitt.toLaurent_smul,
    FormalWitt.toLaurent_gen, HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_neg,
    HahnSeries.coeff_single, smul_eq_mul]
  rw [Finset.sum_eq_single m]
  · simp
  · intro i _ him
    rw [ite_eq_right (fun h : m + 1 = i + 1 ↦ him (by omega)), neg_zero, mul_zero]
  · intro hm
    simp [Finsupp.notMem_support_iff.mp hm]

/-- `evenToFormalWitt R` is injective on the even piece `grading R 0`. -/
theorem evenToFormalWitt_injective_on_even {R : Type*} [CommRing R] {x : ModifiedWitt R}
    (hx : x ∈ grading R 0) (h : evenToFormalWitt R x = 0) : x = 0 := by
  ext m
  · have hc := coeff_evenToFormalWitt_toLaurent x m
    rw [h, FormalWitt.toLaurent_zero, HahnSeries.coeff_zero] at hc
    rw [zero_evenPart, Finsupp.coe_zero, Pi.zero_apply]
    exact neg_eq_zero.mp hc.symm
  · rw [mem_grading_zero_iff.mp hx, zero_oddPart]

/-- Over any field `K`, the adjoint action `⁅a, ·⁆` of an even element `a ∈ grading K 0` is never
surjective onto `grading K 0`. -/
theorem ad_even_not_surjective {K : Type*} [Field K] {a : ModifiedWitt K}
    (ha : a ∈ grading K 0) :
    ¬ ∀ y ∈ grading K 0, ∃ x ∈ grading K 0, ⁅a, x⁆ = y := by
  intro hsurj
  by_cases ha0 : a = 0
  · obtain ⟨x, _, hx⟩ := hsurj (L K 0) (L_mem_zero 0)
    rw [ha0, zero_lie] at hx
    exact L_ne_zero 0 hx.symm
  · let f : K⸨X⸩ := (evenToFormalWitt K a).toLaurent
    have hf : f ≠ 0 := by
      intro h0
      exact ha0 (evenToFormalWitt_injective_on_even ha (FormalWitt.ext h0))
    have hsmul (r : K) (k : ℤ) (c : K) :
        r • HahnSeries.single k c = HahnSeries.single k (r * c) := by
      ext j
      by_cases hj : j = k <;> simp [hj]
    have hf_sum : f = ∑ m ∈ a.evenPart.support,
        HahnSeries.single (m + 1) (-a.evenPart m) := by
      dsimp [f]
      conv_lhs => rw [eq_sum a, mem_grading_zero_iff.mp ha, Finsupp.sum_zero_index, add_zero]
      simp only [Finsupp.sum, map_sum, map_smul, evenToFormalWitt_L, toLaurent_finset_sum,
        FormalWitt.toLaurent_smul, FormalWitt.toLaurent_gen, ← HahnSeries.single_neg, hsmul,
        mul_neg_one]
    let y : ModifiedWitt K :=
      ∑ m₁ ∈ a.evenPart.support, ∑ m₂ ∈ a.evenPart.support,
        (-(a.evenPart m₁ * a.evenPart m₂)) • L K (m₁ + m₂)
    have hy : y ∈ grading K 0 :=
      sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ Submodule.smul_mem _ _ (L_mem_zero _)
    have hy_laurent : (evenToFormalWitt K y).toLaurent =
        HahnSeries.single (-1) (1 : K) * f ^ 2 := by
      have hterm (m₁ m₂ : ℤ) :
          (evenToFormalWitt K ((-(a.evenPart m₁ * a.evenPart m₂)) • L K (m₁ + m₂))).toLaurent =
            HahnSeries.single (-1) (1 : K) *
              (HahnSeries.single (m₁ + 1) (-a.evenPart m₁) *
                HahnSeries.single (m₂ + 1) (-a.evenPart m₂)) := by
        simp only [map_smul, evenToFormalWitt_L, FormalWitt.toLaurent_smul,
          FormalWitt.toLaurent_gen, HahnSeries.single_mul_single, ← HahnSeries.single_neg, hsmul,
          mul_one, one_mul, neg_mul_neg]
        rw [show m₁ + m₂ + 1 = -1 + (m₁ + 1 + (m₂ + 1)) by omega]
      simp only [y, map_sum, toLaurent_finset_sum]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← hf_sum, sq]
    obtain ⟨x, hx, hax⟩ := hsurj y hy
    let g : K⸨X⸩ := (evenToFormalWitt K x).toLaurent
    have hcomm : f * LaurentSeries.derivative K g - g * LaurentSeries.derivative K f =
        HahnSeries.single (-1) (1 : K) * f ^ 2 := by
      have h1 := congrArg FormalWitt.toLaurent (evenToFormalWitt_lie ha hx)
      rw [hax, hy_laurent, FormalWitt.toLaurent_lie] at h1
      exact h1.symm
    have hderiv : LaurentSeries.derivative K (g * f⁻¹) = HahnSeries.single (-1) (1 : K) := by
      rw [LaurentSeries.derivative_mul, LaurentSeries.derivative_inv]
      have hsq : f ^ 2 ≠ 0 := pow_ne_zero 2 hf
      calc
        LaurentSeries.derivative K g * f⁻¹ +
            g * -(f⁻¹ ^ 2 * LaurentSeries.derivative K f)
            = (f * LaurentSeries.derivative K g - g * LaurentSeries.derivative K f) *
                (f ^ 2)⁻¹ := by
              field_simp [hf]
              ring
        _ = (HahnSeries.single (-1) (1 : K) * f ^ 2) * (f ^ 2)⁻¹ := by rw [hcomm]
        _ = HahnSeries.single (-1) (1 : K) := by rw [mul_assoc, mul_inv_cancel₀ hsq, mul_one]
    have hcoeff := congrArg (fun s : K⸨X⸩ ↦ s.coeff (-1)) hderiv
    rw [LaurentSeries.coeff_neg_one_derivative, HahnSeries.coeff_single_same] at hcoeff
    exact zero_ne_one hcoeff

end FormalWittEmbedding

section PerfectnessAndInvariantForms

/-- Whenever `2` is invertible in `R`, the modified Witt-type Lie superalgebra `ModifiedWitt R`
is perfect: `LieSuperalgebra.derivedSubmodule (grading R) = ⊤`. -/
theorem derivedSubmodule_eq_top {R : Type*} [CommRing R] [Invertible (2 : R)] :
    LieSuperalgebra.derivedSubmodule (grading R) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hL : ∀ m : ℤ, L R m ∈ LieSuperalgebra.derivedSubmodule (grading R) := fun m ↦ by
    have hmem : ⁅L R (m + 1), L R (-1)⁆ - ⁅L R m, L R 0⁆ ∈
        LieSuperalgebra.derivedSubmodule (grading R) :=
      sub_mem (LieSuperalgebra.bracket_mem_derivedSubmodule (grading R) _ _)
        (LieSuperalgebra.bracket_mem_derivedSubmodule (grading R) _ _)
    have heq : ⁅L R (m + 1), L R (-1)⁆ - ⁅L R m, L R 0⁆ = (2 : R) • L R m := by
      rw [lie_L_L, lie_L_L, show m + 1 + (-1) = m by omega, add_zero, ← sub_smul]
      congr 1; push_cast; ring
    rw [heq] at hmem
    simpa [smul_smul] using
      Submodule.smul_mem (LieSuperalgebra.derivedSubmodule (grading R)) (⅟(2 : R)) hmem
  have hG : ∀ n : ℤ, G R n ∈ LieSuperalgebra.derivedSubmodule (grading R) := fun n ↦ by
    have hmem : ⁅L R 1, G R (n - 1)⁆ - ⁅L R 0, G R n⁆ ∈
        LieSuperalgebra.derivedSubmodule (grading R) :=
      sub_mem (LieSuperalgebra.bracket_mem_derivedSubmodule (grading R) _ _)
        (LieSuperalgebra.bracket_mem_derivedSubmodule (grading R) _ _)
    have heq : ⁅L R 1, G R (n - 1)⁆ - ⁅L R 0, G R n⁆ = (2 : R) • G R n := by
      rw [lie_L_G, lie_L_G, show 1 + (n - 1) = n by omega, zero_add, ← sub_smul]
      congr 1; push_cast; ring
    rw [heq] at hmem
    simpa [smul_smul] using
      Submodule.smul_mem (LieSuperalgebra.derivedSubmodule (grading R)) (⅟(2 : R)) hmem
  rw [eq_sum x]
  exact add_mem
    (sum_mem fun m _ ↦ Submodule.smul_mem _ _ (hL m))
    (sum_mem fun n _ ↦ Submodule.smul_mem _ _ (hG n))

private lemma int_cast_ne_zero_of_ne_zero {K : Type*} [Field K] [CharZero K]
    {z : ℤ} (hz : z ≠ 0) : (z : K) ≠ 0 :=
  Int.cast_ne_zero.mpr hz

private lemma eq_zero_of_int_mul_eq_zero {K : Type*} [Field K] [CharZero K]
    {z : ℤ} (hz : z ≠ 0) {c : K} (h : (z : K) * c = 0) : c = 0 :=
  (mul_eq_zero.mp h).resolve_left (int_cast_ne_zero_of_ne_zero hz)

private lemma isInvariantBilinForm_L_G {K : Type*} [Field K] [CharZero K]
    {B : ModifiedWitt K →ₗ[K] ModifiedWitt K →ₗ[K] K} (hB : IsInvariantBilinForm B)
    (m q : ℤ) : B (L K m) (G K q) = 0 := by
  have hrel (a b c : ℤ) :
      ((a - b : ℤ) : K) * B (L K (a + b)) (G K c) =
        ((b - c - 1 : ℤ) : K) * B (L K a) (G K (b + c)) := by
    have h := hB (L K a) (L K b) (G K c)
    simpa [lie_L_L, lie_L_G, smul_eq_mul] using h
  have h1neg2 : B (L K 1) (G K (-2)) = 0 := by
    have h := hrel 1 1 (-3)
    norm_num at h
    exact h
  have h0neg1 : B (L K 0) (G K (-1)) = 0 := by
    have h := hrel 0 1 (-2)
    norm_num at h
    rw [h1neg2] at h
    have h2 : (2 : K) * B (L K 0) (G K (-1)) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  by_cases hmq : m + q + 1 = 0
  · have hq : q = -m - 1 := by omega
    subst hq
    by_cases hm0 : m = 0
    · subst hm0; exact h0neg1
    · have h := hrel 0 m (-m - 1)
      rw [zero_add, show m + (-m - 1) = -1 by omega, h0neg1, mul_zero] at h
      exact eq_zero_of_int_mul_eq_zero (by omega : 0 - m ≠ 0) h
  · have h := hrel m 0 q
    rw [add_zero, zero_add] at h
    have hmul : ((m + q + 1 : ℤ) : K) * B (L K m) (G K q) = 0 := by
      push_cast at h ⊢; linear_combination h
    exact eq_zero_of_int_mul_eq_zero hmq hmul

private lemma isInvariantBilinForm_L_L {K : Type*} [Field K] [CharZero K]
    {B : ModifiedWitt K →ₗ[K] ModifiedWitt K →ₗ[K] K} (hB : IsInvariantBilinForm B)
    (m n : ℤ) : B (L K m) (L K n) = 0 := by
  have hrel (a b c : ℤ) :
      ((a - b : ℤ) : K) * B (L K (a + b)) (L K c) =
        ((b - c : ℤ) : K) * B (L K a) (L K (b + c)) := by
    have h := hB (L K a) (L K b) (L K c)
    simpa [lie_L_L, smul_eq_mul] using h
  have h1neg1 : B (L K 1) (L K (-1)) = 0 := by
    have h := hrel 1 1 (-2)
    norm_num at h
    exact h
  have h00 : B (L K 0) (L K 0) = 0 := by
    have h := hrel 0 1 (-1)
    norm_num at h
    rw [h1neg1] at h
    have h2 : (2 : K) * B (L K 0) (L K 0) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  by_cases hmn : m + n = 0
  · have hn : n = -m := by omega
    subst hn
    by_cases hm0 : m = 0
    · subst hm0; exact h00
    · have h := hrel 0 m (-m)
      rw [zero_add, add_neg_cancel, h00, mul_zero] at h
      exact eq_zero_of_int_mul_eq_zero (by omega : 0 - m ≠ 0) h
  · have h := hrel m 0 n
    rw [add_zero, zero_add] at h
    have hmul : ((m + n : ℤ) : K) * B (L K m) (L K n) = 0 := by
      push_cast at h ⊢; linear_combination h
    exact eq_zero_of_int_mul_eq_zero hmn hmul

/-- Over any characteristic-zero field `K`, every invariant bilinear form on `ModifiedWitt K`
vanishes identically. -/
theorem isInvariantBilinForm_eq_zero {K : Type*} [Field K] [CharZero K]
    {B : ModifiedWitt K →ₗ[K] ModifiedWitt K →ₗ[K] K} (hB : IsInvariantBilinForm B) :
    B = 0 := by
  refine bilinearMap_ext_LG ?_ ?_ ?_ ?_
  · intro m n
    exact isInvariantBilinForm_L_L hB m n
  · intro m n
    exact isInvariantBilinForm_L_G hB m n
  · intro q m
    have h1 : ((q - 1 : ℤ) : K) * B (G K q) (L K m) = 0 := by
      have h := hB (L K q) (G K 0) (L K m)
      simpa [lie_L_G, lie_G_L, isInvariantBilinForm_L_G hB] using h
    have h2 : ((q + 1 : ℤ) : K) * B (G K q) (L K m) = 0 := by
      have h := hB (L K (q + 1)) (G K (-1)) (L K m)
      simpa [lie_L_G, lie_G_L, show q + 1 + (-1) = q by omega,
        isInvariantBilinForm_L_G hB] using h
    push_cast at h1 h2
    have htwo : (2 : K) * B (G K q) (L K m) = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  · intro r q
    have h0 : ((-r - 1 : ℤ) : K) * B (G K r) (G K q) = 0 := by
      have h := hB (L K 0) (G K r) (G K q)
      simpa [lie_L_G, lie_G_G] using h
    have h1 : ((1 - r : ℤ) : K) * B (G K r) (G K q) = 0 := by
      have h := hB (L K 1) (G K (r - 1)) (G K q)
      simpa [lie_L_G, lie_G_G, show 1 + (r - 1) = r by omega] using h
    push_cast at h0 h1
    have htwo : (2 : K) * B (G K r) (G K q) = 0 := by linear_combination h1 - h0
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Over any characteristic-zero field `K`, there is no non-degenerate invariant bilinear form on
`ModifiedWitt K`. -/
theorem not_exists_nondegenerate_invariantBilinForm {K : Type*} [Field K] [CharZero K] :
    ¬ ∃ B : ModifiedWitt K →ₗ[K] ModifiedWitt K →ₗ[K] K,
        IsInvariantBilinForm B ∧
          ∀ x : ModifiedWitt K, (∀ y : ModifiedWitt K, B x y = 0) → x = 0 := by
  rintro ⟨B, hB, hnd⟩
  have hB0 : B = 0 := isInvariantBilinForm_eq_zero hB
  have hL0 : L K 0 = 0 := hnd (L K 0) fun y ↦ by simp [hB0]
  exact L_ne_zero 0 hL0

end PerfectnessAndInvariantForms

end ModifiedWitt

end Papers.arxiv_2512_04294
