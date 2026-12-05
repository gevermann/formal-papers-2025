module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.MainDecompHelpers

/-!
# Negation-Pair Summation and Nine-Bucket Cube Decomposition

This module establishes the finite-sum identities needed to match the nine spectral buckets of the
Section 3 sextic Fourier extension proof, under standard Lean axioms:

1. **Opposite-pair grouping**: `sum_erase_zero_eq_sum_natAbs` and
   `sum_erase_zero_filter_ne_natAbs` group sums over negation-closed spectra into sums over
   positive magnitudes.
2. **Negation involution and filter symmetry**: `sum_neg_involution`,
   `sum_swap_filter_natAbs_ne`, and `sum_tripleDistinctSet_eq`.
3. **Nine-bucket cube decomposition**: `sum_cube_eq_nine_buckets` decomposes
   `(∑ k ∈ S', g k) ^ 3` into the nine spectral buckets of Section 3.

## Main declarations

- `Papers.arxiv_2510_20934.sum_erase_zero_eq_sum_natAbs`,
  `Papers.arxiv_2510_20934.sum_erase_zero_filter_ne_natAbs`,
  `Papers.arxiv_2510_20934.sum_neg_involution`,
  `Papers.arxiv_2510_20934.sum_swap_filter_natAbs_ne`,
  `Papers.arxiv_2510_20934.sum_tripleDistinctSet_eq`,
  `Papers.arxiv_2510_20934.sum_cube_eq_nine_buckets`.

## Source correspondence

Supports `SFE.tex` (`arXiv:2510.20934v1`), Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

/-- For a negation-closed finite set `S'`, summing over `S'.erase 0` groups into opposite pairs
over `(S'.image Int.natAbs).erase 0`. -/
theorem sum_erase_zero_eq_sum_natAbs {S' : Finset ℤ}
    (hneg : ∀ k ∈ S', -k ∈ S') (f : ℤ → ℝ) :
    ∑ n ∈ S'.erase 0, f n =
      ∑ k ∈ (S'.image Int.natAbs).erase 0, (f (k : ℤ) + f (-(k : ℤ))) := by
  classical
  let S₀ : Finset ℤ := S'.erase 0
  let K₀ : Finset ℕ := (S'.image Int.natAbs).erase 0
  have hbij : S₀ = K₀.biUnion (fun k ↦ ({(k : ℤ), -(k : ℤ)} : Finset ℤ)) := by
    ext n
    simp only [S₀, K₀, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hn0, hnS⟩
      refine ⟨n.natAbs, ⟨Int.natAbs_ne_zero.mpr hn0, n, hnS, rfl⟩, ?_⟩
      rcases Int.natAbs_eq n with h | h <;> [left; right] <;> omega
    · rintro ⟨k, ⟨hk0, x, hxS, hxk⟩, hnk⟩
      have hkx : (k : ℤ) = x ∨ (k : ℤ) = -x := by
        rcases Int.natAbs_eq x with h | h <;> [left; right] <;> omega
      have hkS : (k : ℤ) ∈ S' := hkx.elim (fun h ↦ h ▸ hxS) (fun h ↦ h ▸ hneg x hxS)
      rcases hnk with rfl | rfl
      · exact ⟨by omega, hkS⟩
      · exact ⟨by omega, hneg (k : ℤ) hkS⟩
  have hdisj : (K₀ : Set ℕ).PairwiseDisjoint (fun k ↦ ({(k : ℤ), -(k : ℤ)} : Finset ℤ)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;> omega
  change ∑ n ∈ S₀, f n = ∑ k ∈ K₀, (f (k : ℤ) + f (-(k : ℤ)))
  rw [hbij, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : (k : ℤ) ≠ -(k : ℤ) := by
    have := (Finset.mem_erase.mp hk).1
    omega
  rw [Finset.sum_pair hk0]

/-- Filtered opposite-pair grouping on `(S'.erase 0).filter (fun m ↦ m.natAbs ≠ d)`. -/
theorem sum_erase_zero_filter_ne_natAbs {S' : Finset ℤ}
    (hneg : ∀ k ∈ S', -k ∈ S') (d : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ d), f n =
      ∑ k ∈ ((S'.image Int.natAbs).erase 0).erase d, (f (k : ℤ) + f (-(k : ℤ))) := by
  classical
  have hf := sum_erase_zero_eq_sum_natAbs hneg
    (fun m ↦ if m.natAbs ≠ d then f m else 0)
  rw [← Finset.sum_filter] at hf
  rw [hf]
  have hite : ∀ k : ℕ,
      (if (k : ℤ).natAbs ≠ d then f (k : ℤ) else 0) +
        (if (-(k : ℤ)).natAbs ≠ d then f (-(k : ℤ)) else 0) =
      if k ≠ d then f (k : ℤ) + f (-(k : ℤ)) else 0 := fun k ↦ by
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    split_ifs <;> ring
  simp_rw [hite]
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp [Finset.mem_erase, and_comm]

/-- Partitioning `tripleDistinctSet S'` into zero-containing triples and all-nonzero triples for
any symmetric function `H : ℤ → ℤ → ℤ → ℝ`. -/
theorem sum_tripleDistinctSet_eq {S' : Finset ℤ} (h0 : (0 : ℤ) ∈ S')
    (H : ℤ → ℤ → ℤ → ℝ) (hH12 : ∀ a b c, H a b c = H b a c)
    (hH23 : ∀ a b c, H a b c = H a c b) :
    ∑ t ∈ tripleDistinctSet S', H t.1 t.2.1 t.2.2 =
      3 * ∑ n ∈ S'.erase 0, ∑ m ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n.natAbs), H 0 n m +
        ∑ t ∈ tripleDistinctSet (S'.erase 0), H t.1 t.2.1 t.2.2 := by
  classical
  let S₀ := S'.erase 0
  let T := tripleDistinctSet S'
  have hpart1 : ∑ t ∈ T, H t.1 t.2.1 t.2.2 =
      ∑ t ∈ T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 = 0), H t.1 t.2.1 t.2.2 +
        ∑ t ∈ T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0), H t.1 t.2.1 t.2.2 :=
    (Finset.sum_filter_add_sum_filter_not T (fun t : ℤ × ℤ × ℤ ↦ t.1 = 0) _).symm
  have hpart2 : ∑ t ∈ T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0), H t.1 t.2.1 t.2.2 =
      ∑ t ∈ (T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0)).filter (fun t : ℤ × ℤ × ℤ ↦ t.2.1 = 0),
          H t.1 t.2.1 t.2.2 +
        ∑ t ∈ (T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0)).filter (fun t : ℤ × ℤ × ℤ ↦ t.2.1 ≠ 0),
          H t.1 t.2.1 t.2.2 :=
    (Finset.sum_filter_add_sum_filter_not _ (fun t : ℤ × ℤ × ℤ ↦ t.2.1 = 0) _).symm
  have hpart3 :
      ∑ t ∈ (T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0)).filter (fun t : ℤ × ℤ × ℤ ↦ t.2.1 ≠ 0),
          H t.1 t.2.1 t.2.2 =
        ∑ t ∈ ((T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0)).filter
            (fun t : ℤ × ℤ × ℤ ↦ t.2.1 ≠ 0)).filter (fun t : ℤ × ℤ × ℤ ↦ t.2.2 = 0),
            H t.1 t.2.1 t.2.2 +
          ∑ t ∈ ((T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0)).filter
            (fun t : ℤ × ℤ × ℤ ↦ t.2.1 ≠ 0)).filter (fun t : ℤ × ℤ × ℤ ↦ t.2.2 ≠ 0),
            H t.1 t.2.1 t.2.2 :=
    (Finset.sum_filter_add_sum_filter_not _ (fun t : ℤ × ℤ × ℤ ↦ t.2.2 = 0) _).symm
  have hf1 : ∑ t ∈ T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 = 0), H t.1 t.2.1 t.2.2 =
      ∑ n ∈ S₀, ∑ m ∈ S₀.filter (fun m ↦ m.natAbs ≠ n.natAbs), H 0 n m := by
    rw [Finset.sum_sigma' (f := fun n m ↦ H 0 n m)]
    refine Finset.sum_bij (fun t _ ↦ ⟨t.2.1, t.2.2⟩) ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT, h1⟩
      rcases mem_tripleDistinctSet.mp htT with ⟨_, h2S, h3S, h12, h13, h23⟩
      rw [h1] at h12 h13
      have hn0 : t.2.1 ≠ 0 := fun h ↦ h12 (by simp [h])
      have hm0 : t.2.2 ≠ 0 := fun h ↦ h13 (by simp [h])
      exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hn0, h2S⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm0, h3S⟩, h23.symm⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      rcases Sigma.ext_iff.mp heq with ⟨ha, hb⟩
      exact Prod.ext (h1.trans h2.symm) (Prod.ext ha (eq_of_heq hb))
    · rintro ⟨n, m⟩ hnm
      rcases Finset.mem_sigma.mp hnm with ⟨hn, hm⟩
      rcases Finset.mem_erase.mp hn with ⟨hn0, hnS⟩
      rcases Finset.mem_filter.mp hm with ⟨hm0S, hmn⟩
      rcases Finset.mem_erase.mp hm0S with ⟨hm0, hmS⟩
      refine ⟨(0, n, m), Finset.mem_filter.mpr ⟨mem_tripleDistinctSet.mpr
        ⟨h0, hnS, hmS, by simpa using (Int.natAbs_ne_zero.mpr hn0).symm,
          by simpa using (Int.natAbs_ne_zero.mpr hm0).symm, hmn.symm⟩, rfl⟩, rfl⟩
    · intro t ht; rw [(Finset.mem_filter.mp ht).2]
  have hf2 :
      ∑ t ∈ (T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0)).filter (fun t : ℤ × ℤ × ℤ ↦ t.2.1 = 0),
          H t.1 t.2.1 t.2.2 =
        ∑ n ∈ S₀, ∑ m ∈ S₀.filter (fun m ↦ m.natAbs ≠ n.natAbs), H 0 n m := by
    rw [Finset.sum_sigma' (f := fun n m ↦ H 0 n m)]
    refine Finset.sum_bij (fun t _ ↦ ⟨t.1, t.2.2⟩) ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht1, h2⟩
      rcases Finset.mem_filter.mp ht1 with ⟨htT, _⟩
      rcases mem_tripleDistinctSet.mp htT with ⟨h1S, _, h3S, h12, h13, h23⟩
      rw [h2] at h12 h23
      have hn0 : t.1 ≠ 0 := fun h ↦ h12 (by simp [h])
      have hm0 : t.2.2 ≠ 0 := fun h ↦ h23 (by simp [h])
      exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hn0, h1S⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm0, h3S⟩, h13.symm⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      rcases Sigma.ext_iff.mp heq with ⟨ha, hb⟩
      exact Prod.ext ha (Prod.ext (h1.trans h2.symm) (eq_of_heq hb))
    · rintro ⟨n, m⟩ hnm
      rcases Finset.mem_sigma.mp hnm with ⟨hn, hm⟩
      rcases Finset.mem_erase.mp hn with ⟨hn0, hnS⟩
      rcases Finset.mem_filter.mp hm with ⟨hm0S, hmn⟩
      rcases Finset.mem_erase.mp hm0S with ⟨hm0, hmS⟩
      refine ⟨(n, 0, m), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_tripleDistinctSet.mpr
        ⟨hnS, h0, hmS, by simpa using Int.natAbs_ne_zero.mpr hn0, hmn.symm,
          by simpa using (Int.natAbs_ne_zero.mpr hm0).symm⟩, hn0⟩, rfl⟩, rfl⟩
    · intro t ht; rw [(Finset.mem_filter.mp ht).2, hH12]
  have hf3 :
      ∑ t ∈ ((T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0)).filter
          (fun t : ℤ × ℤ × ℤ ↦ t.2.1 ≠ 0)).filter (fun t : ℤ × ℤ × ℤ ↦ t.2.2 = 0),
          H t.1 t.2.1 t.2.2 =
        ∑ n ∈ S₀, ∑ m ∈ S₀.filter (fun m ↦ m.natAbs ≠ n.natAbs), H 0 n m := by
    rw [Finset.sum_sigma' (f := fun n m ↦ H 0 n m)]
    refine Finset.sum_bij (fun t _ ↦ ⟨t.1, t.2.1⟩) ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht12, h3⟩
      rcases Finset.mem_filter.mp ht12 with ⟨ht1, _⟩
      rcases Finset.mem_filter.mp ht1 with ⟨htT, _⟩
      rcases mem_tripleDistinctSet.mp htT with ⟨h1S, h2S, _, h12, h13, h23⟩
      rw [h3] at h13 h23
      have hn0 : t.1 ≠ 0 := fun h ↦ h13 (by simp [h])
      have hm0 : t.2.1 ≠ 0 := fun h ↦ h23 (by simp [h])
      exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hn0, h1S⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm0, h2S⟩, h12.symm⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      rcases Sigma.ext_iff.mp heq with ⟨ha, hb⟩
      exact Prod.ext ha (Prod.ext (eq_of_heq hb) (h1.trans h2.symm))
    · rintro ⟨n, m⟩ hnm
      rcases Finset.mem_sigma.mp hnm with ⟨hn, hm⟩
      rcases Finset.mem_erase.mp hn with ⟨hn0, hnS⟩
      rcases Finset.mem_filter.mp hm with ⟨hm0S, hmn⟩
      rcases Finset.mem_erase.mp hm0S with ⟨hm0, hmS⟩
      refine ⟨(n, m, 0), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_tripleDistinctSet.mpr
          ⟨hnS, hmS, h0, hmn.symm, by simpa using Int.natAbs_ne_zero.mpr hn0,
            by simpa using Int.natAbs_ne_zero.mpr hm0⟩, hn0⟩, hm0⟩, rfl⟩, rfl⟩
    · intro t ht
      rw [(Finset.mem_filter.mp ht).2, hH23, hH12]
  have hf4 :
      ((T.filter (fun t : ℤ × ℤ × ℤ ↦ t.1 ≠ 0)).filter
          (fun t : ℤ × ℤ × ℤ ↦ t.2.1 ≠ 0)).filter (fun t : ℤ × ℤ × ℤ ↦ t.2.2 ≠ 0) =
        tripleDistinctSet S₀ := by
    ext t
    simp only [T, S₀, Finset.mem_filter, mem_tripleDistinctSet, Finset.mem_erase]
    tauto
  rw [hpart1, hpart2, hpart3, hf1, hf2, hf3, hf4]
  ring

/-- Negation involution on `S'.erase 0` when `S'` is negation-closed. -/
theorem sum_neg_involution {S' : Finset ℤ} (hneg : ∀ k ∈ S', -k ∈ S') (f : ℤ → ℝ) :
    ∑ n ∈ S'.erase 0, f (-n) = ∑ n ∈ S'.erase 0, f n := by
  refine Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_erase.mp hn with ⟨hn0, hnS⟩
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hn0, hneg n hnS⟩
  · intro a _ b _ h; omega
  · intro b hb
    rcases Finset.mem_erase.mp hb with ⟨hb0, hbS⟩
    exact ⟨-b, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hb0, hneg b hbS⟩, neg_neg b⟩
  · intro _ _; rfl

/-- Swapping indices in the nested sum over `S₀` and `S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs)`. -/
theorem sum_swap_filter_natAbs_ne (S₀ : Finset ℤ) (f : ℤ → ℤ → ℝ) :
    ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs), f n₁ n₂ =
      ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs), f n₂ n₁ := by
  classical
  let tSet : ℤ → Finset ℤ := fun n₁ ↦ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs)
  change ∑ n₁ ∈ S₀, ∑ n₂ ∈ tSet n₁, f n₁ n₂ = ∑ n₁ ∈ S₀, ∑ n₂ ∈ tSet n₁, f n₂ n₁
  rw [Finset.sum_sigma' (s := S₀) (t := tSet) (f := f),
    Finset.sum_sigma' (s := S₀) (t := tSet) (f := fun a b ↦ f b a)]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨ha, hb⟩
    rcases Finset.mem_filter.mp hb with ⟨hbS, hba⟩
    exact Finset.mem_sigma.mpr ⟨hbS, Finset.mem_filter.mpr ⟨ha, hba.symm⟩⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    rcases Sigma.ext_iff.mp h with ⟨hb, ha⟩
    have ha' : a₁ = a₂ := eq_of_heq ha
    subst ha'; subst hb; rfl
  · rintro ⟨b, a⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hb, ha⟩
    rcases Finset.mem_filter.mp ha with ⟨haS, hab⟩
    exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨haS, Finset.mem_filter.mpr ⟨hb, hab.symm⟩⟩, rfl⟩
  · rintro ⟨a, b⟩ _; rfl

/-- Exact 9-bucket decomposition of `(∑ k ∈ S', g k) ^ 3` when `0 ∈ S'` and `S'` is
negation-closed. -/
theorem sum_cube_eq_nine_buckets {S' : Finset ℤ} (h0 : (0 : ℤ) ∈ S')
    (hneg : ∀ k ∈ S', -k ∈ S') (g : ℤ → ℝ) :
    (∑ k ∈ S', g k) ^ 3 =
      (∑ t ∈ tripleDistinctSet S', g t.1 * g t.2.1 * g t.2.2) +
      g 0 ^ 3 +
      (3 * ∑ n ∈ S'.erase 0, g n * g 0 ^ 2) +
      (3 * ∑ n ∈ S'.erase 0, g n * g (-n) * g 0) +
      (3 * ∑ n ∈ S'.erase 0, g n ^ 2 * g 0) +
      (∑ n ∈ S'.erase 0, g n ^ 3) +
      (3 * ∑ n ∈ S'.erase 0, g n ^ 2 * g (-n)) +
      (3 * ∑ n₁ ∈ S'.erase 0, ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        g n₁ * g n₂ * g (-n₂)) +
      (3 * ∑ n₁ ∈ S'.erase 0, ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        g n₁ ^ 2 * g n₂) := by
  classical
  let S₀ := S'.erase 0
  have hsplit : ∑ k ∈ S', g k = g 0 + ∑ n ∈ S₀, g n := by
    rw [← Finset.add_sum_erase S' g h0]
  have hsq : (∑ n ∈ S₀, g n) ^ 2 =
      (∑ n ∈ S₀, g n ^ 2) + (∑ n ∈ S₀, g n * g (-n)) +
        ∑ n ∈ S₀, ∑ m ∈ S₀.filter (fun m ↦ m.natAbs ≠ n.natAbs), g n * g m := by
    rw [pow_two, Finset.sum_mul]
    have hinner : ∀ n ∈ S₀, ∑ m ∈ S₀, g n * g m =
        g n ^ 2 + g n * g (-n) +
          ∑ m ∈ S₀.filter (fun m ↦ m.natAbs ≠ n.natAbs), g n * g m := by
      intro n hn
      rcases Finset.mem_erase.mp hn with ⟨hn0, hnS⟩
      have hpart := (Finset.sum_filter_add_sum_filter_not S₀
        (fun m ↦ m.natAbs ≠ n.natAbs) (fun m ↦ g n * g m)).symm
      have heq : S₀.filter (fun m ↦ ¬ m.natAbs ≠ n.natAbs) = {n, -n} := by
        ext m
        simp only [S₀, Finset.mem_filter, not_not, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, _⟩, hmabs⟩
          rcases Int.natAbs_eq_natAbs_iff.mp hmabs with rfl | rfl <;> [left; right] <;> rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨hn0, hnS⟩, rfl⟩
          · exact ⟨⟨neg_ne_zero.mpr hn0, hneg n hnS⟩, Int.natAbs_neg n⟩
      have hne : n ≠ -n := by omega
      rw [add_comm, hpart, heq, Finset.sum_pair hne]
      ring
    rw [Finset.sum_congr rfl fun n hn ↦ by rw [Finset.mul_sum, hinner n hn]]
    simp only [Finset.sum_add_distrib]
  have hcube0 : (∑ n ∈ S₀, g n) ^ 3 =
      (∑ t ∈ tripleDistinctSet S₀, g t.1 * g t.2.1 * g t.2.2) +
      (∑ n ∈ S₀, g n ^ 3) +
      (3 * ∑ n ∈ S₀, g n ^ 2 * g (-n)) +
      (3 * ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        g n₁ * g n₂ * g (-n₂)) +
      (3 * ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        g n₁ ^ 2 * g n₂) := by
    have hprod : (∑ n ∈ S₀, g n) ^ 3 = ∑ t ∈ S₀ ×ˢ S₀ ×ˢ S₀, g t.1 * g t.2.1 * g t.2.2 := by
      rw [pow_three, Finset.sum_product]; simp_rw [Finset.sum_product]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hprod]
    let P_all : ℤ × ℤ × ℤ → Prop := fun t ↦ t.1.natAbs = t.2.1.natAbs ∧ t.1.natAbs = t.2.2.natAbs
    let P_ab : ℤ × ℤ × ℤ → Prop := fun t ↦ t.1.natAbs = t.2.1.natAbs ∧ t.1.natAbs ≠ t.2.2.natAbs
    let P_ac : ℤ × ℤ × ℤ → Prop := fun t ↦ t.1.natAbs = t.2.2.natAbs ∧ t.1.natAbs ≠ t.2.1.natAbs
    let P_bc : ℤ × ℤ × ℤ → Prop := fun t ↦ t.2.1.natAbs = t.2.2.natAbs ∧ t.1.natAbs ≠ t.2.1.natAbs
    have hall : (S₀ ×ˢ S₀ ×ˢ S₀).filter P_all =
        S₀.biUnion (fun n ↦ ({(n, n, n), (n, n, -n), (n, -n, n), (n, -n, -n)} :
          Finset (ℤ × ℤ × ℤ))) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_insert,
        Finset.mem_singleton, P_all]
      constructor
      · rintro ⟨⟨h1, _, _⟩, h12, h13⟩
        refine ⟨t.1, h1, ?_⟩
        rcases Int.natAbs_eq_natAbs_iff.mp h12.symm with h2' | h2' <;>
          rcases Int.natAbs_eq_natAbs_iff.mp h13.symm with h3' | h3' <;>
          simp [Prod.ext_iff, h2', h3']
      · rintro ⟨n, hn, ht⟩
        have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
        have hns : -n ∈ S₀ := Finset.mem_erase.mpr
          ⟨neg_ne_zero.mpr hn0, hneg n (Finset.mem_erase.mp hn).2⟩
        rcases ht with rfl | rfl | rfl | rfl <;>
          refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> first | exact hn | exact hns | simp
    have hsum_all : ∑ t ∈ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_all, g t.1 * g t.2.1 * g t.2.2 =
        (∑ n ∈ S₀, g n ^ 3) + 3 * ∑ n ∈ S₀, g n ^ 2 * g (-n) := by
      rw [hall, Finset.sum_biUnion]
      · have hpair4 : ∀ n ∈ S₀,
            ∑ t ∈ ({(n, n, n), (n, n, -n), (n, -n, n), (n, -n, -n)} : Finset (ℤ × ℤ × ℤ)),
              g t.1 * g t.2.1 * g t.2.2 =
            g n ^ 3 + 2 * (g n ^ 2 * g (-n)) + g (-n) ^ 2 * g n := by
          intro n hn
          have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
          rw [Finset.sum_insert (by simp [Prod.ext_iff]; omega),
            Finset.sum_insert (by simp [Prod.ext_iff]; omega),
            Finset.sum_insert (by simp [Prod.ext_iff]; omega),
            Finset.sum_singleton]
          ring
        rw [Finset.sum_congr rfl hpair4]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hinv : ∑ n ∈ S₀, g (-n) ^ 2 * g n = ∑ n ∈ S₀, g n ^ 2 * g (-n) := by
          simpa [neg_neg] using sum_neg_involution hneg (fun n ↦ g n ^ 2 * g (-n))
        rw [hinv]; ring
      · intro n₁ _ n₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
        rcases ht₁ with rfl | rfl | rfl | rfl <;>
          rcases ht₂ with h | h | h | h <;>
          exact hne (congrArg Prod.fst h)
    have hsum_ab : ∑ t ∈ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_ab, g t.1 * g t.2.1 * g t.2.2 =
        (∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs), g n₁ ^ 2 * g n₂) +
          ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
            g n₁ * g n₂ * g (-n₂) := by
      have hbij_ab : (S₀ ×ˢ S₀ ×ˢ S₀).filter P_ab =
          (S₀.sigma (fun n₁ ↦ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs))).biUnion
            (fun p ↦ ({(p.1, p.1, p.2), (p.1, -p.1, p.2)} : Finset (ℤ × ℤ × ℤ))) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_sigma,
          Finset.mem_insert, Finset.mem_singleton, P_ab]
        constructor
        · rintro ⟨⟨h1, _, h3⟩, h12, h13⟩
          refine ⟨⟨t.1, t.2.2⟩, ⟨h1, h3, h13.symm⟩, ?_⟩
          rcases Int.natAbs_eq_natAbs_iff.mp h12.symm with h | h <;> [left; right] <;>
            simp [Prod.ext_iff, h]
        · rintro ⟨⟨n₁, n₂⟩, ⟨hn₁, hn₂, hne⟩, ht⟩
          have hns : -n₁ ∈ S₀ := Finset.mem_erase.mpr
            ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hn₁).1, hneg n₁ (Finset.mem_erase.mp hn₁).2⟩
          rcases ht with rfl | rfl <;> refine ⟨⟨hn₁, ?_, hn₂⟩, ?_, hne.symm⟩ <;>
            first | exact hn₁ | exact hns | simp
      rw [hbij_ab, Finset.sum_biUnion]
      · have hpair2 : ∀ p ∈ S₀.sigma (fun n₁ ↦ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs)),
            ∑ t ∈ ({(p.1, p.1, p.2), (p.1, -p.1, p.2)} : Finset (ℤ × ℤ × ℤ)),
              g t.1 * g t.2.1 * g t.2.2 =
            g p.1 ^ 2 * g p.2 + g p.1 * g (-p.1) * g p.2 := by
          intro p hp
          have hp0 : p.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).1).1
          rw [Finset.sum_pair (by simp [Prod.ext_iff]; omega)]
          ring
        rw [Finset.sum_congr rfl hpair2, Finset.sum_add_distrib,
          ← Finset.sum_sigma' (f := fun a b ↦ g a ^ 2 * g b),
          ← Finset.sum_sigma' (f := fun a b ↦ g a * g (-a) * g b)]
        congr 1
        rw [sum_swap_filter_natAbs_ne]
        refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ by ring
      · intro p₁ _ p₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
        rcases ht₁ with rfl | rfl <;> rcases ht₂ with h | h <;>
          exact hne (Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg (·.2.2) h)))
    have hsum_ac : ∑ t ∈ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_ac, g t.1 * g t.2.1 * g t.2.2 =
        (∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs), g n₁ ^ 2 * g n₂) +
          ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
            g n₁ * g n₂ * g (-n₂) := by
      rw [← hsum_ab]
      refine Finset.sum_bij (fun t _ ↦ (t.1, t.2.2, t.2.1)) ?_ ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htP, h13, h12⟩
        rcases Finset.mem_product.mp htP with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h3, h2⟩⟩,
          h13, h12⟩
      · intro a _ b _ h
        rcases Prod.mk.inj h with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h3, h2⟩
        exact Prod.ext h1 (Prod.ext h2 h3)
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htP, h12, h13⟩
        rcases Finset.mem_product.mp htP with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        exact ⟨(t.1, t.2.2, t.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨h1, Finset.mem_product.mpr ⟨h3, h2⟩⟩, h12, h13⟩, rfl⟩
      · intro _ _; ring
    have hsum_bc : ∑ t ∈ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_bc, g t.1 * g t.2.1 * g t.2.2 =
        (∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs), g n₁ ^ 2 * g n₂) +
          ∑ n₁ ∈ S₀, ∑ n₂ ∈ S₀.filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
            g n₁ * g n₂ * g (-n₂) := by
      have hswap : ∑ t ∈ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_bc, g t.1 * g t.2.1 * g t.2.2 =
          ∑ t ∈ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_ab, g t.1 * g t.2.1 * g t.2.2 := by
        refine Finset.sum_bij (fun t _ ↦ (t.2.1, t.2.2, t.1)) ?_ ?_ ?_ ?_
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htP, h23, h12⟩
          rcases Finset.mem_product.mp htP with ⟨h1, h23'⟩
          rcases Finset.mem_product.mp h23' with ⟨h2, h3⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, Finset.mem_product.mpr ⟨h3, h1⟩⟩,
            h23, h12.symm⟩
        · intro a _ b _ h
          rcases Prod.mk.inj h with ⟨h2, h31⟩
          rcases Prod.mk.inj h31 with ⟨h3, h1⟩
          exact Prod.ext h1 (Prod.ext h2 h3)
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htP, h12, h13⟩
          rcases Finset.mem_product.mp htP with ⟨h1, h23⟩
          rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
          exact ⟨(t.2.2, t.1, t.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨h3, Finset.mem_product.mpr ⟨h1, h2⟩⟩, h12, h13.symm⟩, rfl⟩
        · intro _ _; ring
      rw [hswap, hsum_ab]
    have hdisj_union : (S₀ ×ˢ S₀ ×ˢ S₀) =
        tripleDistinctSet S₀ ∪ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_all ∪
          (S₀ ×ˢ S₀ ×ˢ S₀).filter P_ab ∪ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_ac ∪
          (S₀ ×ˢ S₀ ×ˢ S₀).filter P_bc := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, mem_tripleDistinctSet, Finset.mem_product,
        P_all, P_ab, P_ac, P_bc]
      constructor
      · intro ⟨h1, h2, h3⟩
        by_cases h12 : t.1.natAbs = t.2.1.natAbs <;>
          by_cases h13 : t.1.natAbs = t.2.2.natAbs <;>
          by_cases h23 : t.2.1.natAbs = t.2.2.natAbs
        · left; left; left; right; exact ⟨⟨h1, h2, h3⟩, h12, h13⟩
        · exact absurd (h12.symm.trans h13) h23
        · exact absurd (h12.trans h23) h13
        · left; left; right; exact ⟨⟨h1, h2, h3⟩, h12, h13⟩
        · exact absurd (h13.trans h23.symm) h12
        · left; right; exact ⟨⟨h1, h2, h3⟩, h13, h12⟩
        · right; exact ⟨⟨h1, h2, h3⟩, h23, h12⟩
        · left; left; left; left; exact ⟨h1, h2, h3, h12, h13, h23⟩
      · rintro ((((⟨h1, h2, h3, _⟩ | ⟨⟨h1, h2, h3⟩, _⟩) | ⟨⟨h1, h2, h3⟩, _⟩) |
          ⟨⟨h1, h2, h3⟩, _⟩) | ⟨⟨h1, h2, h3⟩, _⟩) <;> exact ⟨h1, h2, h3⟩
    have hd1 : Disjoint (tripleDistinctSet S₀) ((S₀ ×ˢ S₀ ×ˢ S₀).filter P_all) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 ↦
        (mem_tripleDistinctSet.mp ht1).2.2.2.1 (Finset.mem_filter.mp ht2).2.1
    have hd2 : Disjoint (tripleDistinctSet S₀ ∪ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_all)
        ((S₀ ×ˢ S₀ ×ˢ S₀).filter P_ab) := by
      refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      rcases Finset.mem_union.mp ht1 with ht1 | ht1
      · exact (mem_tripleDistinctSet.mp ht1).2.2.2.1 (Finset.mem_filter.mp ht2).2.1
      · exact (Finset.mem_filter.mp ht2).2.2 (Finset.mem_filter.mp ht1).2.2
    have hd3 : Disjoint (tripleDistinctSet S₀ ∪ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_all ∪
        (S₀ ×ˢ S₀ ×ˢ S₀).filter P_ab) ((S₀ ×ˢ S₀ ×ˢ S₀).filter P_ac) := by
      refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      rcases Finset.mem_union.mp ht1 with ht1 | ht1
      · rcases Finset.mem_union.mp ht1 with ht1 | ht1
        · exact (mem_tripleDistinctSet.mp ht1).2.2.2.2.1 (Finset.mem_filter.mp ht2).2.1
        · exact (Finset.mem_filter.mp ht2).2.2 (Finset.mem_filter.mp ht1).2.1
      · exact (Finset.mem_filter.mp ht1).2.2 (Finset.mem_filter.mp ht2).2.1
    have hd4 : Disjoint (tripleDistinctSet S₀ ∪ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_all ∪
        (S₀ ×ˢ S₀ ×ˢ S₀).filter P_ab ∪ (S₀ ×ˢ S₀ ×ˢ S₀).filter P_ac)
        ((S₀ ×ˢ S₀ ×ˢ S₀).filter P_bc) := by
      refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      rcases Finset.mem_union.mp ht1 with ht1 | ht1
      · rcases Finset.mem_union.mp ht1 with ht1 | ht1
        · rcases Finset.mem_union.mp ht1 with ht1 | ht1
          · exact (mem_tripleDistinctSet.mp ht1).2.2.2.2.2 (Finset.mem_filter.mp ht2).2.1
          · exact (Finset.mem_filter.mp ht2).2.2 (Finset.mem_filter.mp ht1).2.1
        · exact (Finset.mem_filter.mp ht1).2.2
            ((Finset.mem_filter.mp ht1).2.1.trans (Finset.mem_filter.mp ht2).2.1)
      · exact (Finset.mem_filter.mp ht1).2.2
          ((Finset.mem_filter.mp ht1).2.1.trans (Finset.mem_filter.mp ht2).2.1.symm)
    rw [hdisj_union, Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2,
      Finset.sum_union hd1, hsum_all, hsum_ab, hsum_ac, hsum_bc]
    ring
  have hdist_g := sum_tripleDistinctSet_eq h0 (fun a b c ↦ g a * g b * g c)
    (fun a b c ↦ by ring) (fun a b c ↦ by ring)
  rw [hsplit]
  have hpoly : (g 0 + ∑ n ∈ S₀, g n) ^ 3 =
      g 0 ^ 3 + 3 * (∑ n ∈ S₀, g n) * g 0 ^ 2 + 3 * (∑ n ∈ S₀, g n) ^ 2 * g 0 +
        (∑ n ∈ S₀, g n) ^ 3 := by ring
  rw [hpoly, hsq, hcube0, hdist_g]
  dsimp only [S₀]
  have h1 : 3 * (∑ n ∈ S'.erase 0, g n) * g 0 ^ 2 = 3 * ∑ n ∈ S'.erase 0, g n * g 0 ^ 2 := by
    rw [mul_assoc, Finset.sum_mul]
  have h2 :
      3 * (∑ n ∈ S'.erase 0, g n ^ 2 + ∑ n ∈ S'.erase 0, g n * g (-n) +
          ∑ n ∈ S'.erase 0, ∑ m ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n.natAbs),
            g n * g m) * g 0 =
        3 * (∑ n ∈ S'.erase 0, g n ^ 2 * g 0) + 3 * (∑ n ∈ S'.erase 0, g n * g (-n) * g 0) +
          3 * ∑ n ∈ S'.erase 0, ∑ m ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n.natAbs),
            g 0 * g n * g m := by
    simp only [mul_add, add_mul, Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring))
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [h1, h2]
  ring

end Papers.arxiv_2510_20934
