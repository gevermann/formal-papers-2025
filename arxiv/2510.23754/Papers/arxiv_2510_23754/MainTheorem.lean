module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyali Chakraborty, Dorin Ervin Dutkay,
   "Some Plancherel identities for unbounded subsets of $\mathbb R$ in duality",
   arXiv:2510.23754, https://arxiv.org/abs/2510.23754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23754.ConverseTiling
public import Papers.arxiv_2510_23754.DirectSurjectivity

/-!
# Main Theorem: Plancherel Duality for Unbounded Tiling Sets in $\mathbb{R}$

Formalization of the headline equivalence (Theorem 1.8) in Chakraborty and Dutkay, *Some Plancherel
identities for unbounded subsets of $\mathbb R$ in duality* (`arXiv:2510.23754v2`, 2025,
revised `2026-03-04`), together with a non-degenerate unbounded open witness of infinite Lebesgue
measure, proved under standard Lean axioms:

* **Theorem 1.8** (`theorem_1_8`, `theorem_1_8_spectral`, `fourierEquivOfTilesSpaceBy`): for an
  open set $\Omega \subseteq \mathbb{R}$ and $p \in \mathbb{N}$ with $p \ge 2$, $\Omega$ tiles
  $\mathbb{R}$ by $\{0, 1, \dots, p - 1\}$ if and only if
  $(\Omega, p\,\mathrm{Leb}_{[-1/(2p), 1/(2p)] + \mathbb{Z}})$ is a spectral pair on $\mathbb{R}$.
* **Infinite-measure open witness** (`unboundedEvenUnion`, `isOpen_unboundedEvenUnion`,
  `volume_unboundedEvenUnion_eq_top`, `tilesSpaceBy_unboundedEvenUnion`,
  `hasSpectralPairMeasure_unboundedEvenUnion`): the open set
  $\Omega = \bigcup_{k \in \mathbb{Z}} (2k, 2k + 1)$ has infinite Lebesgue measure, tiles
  $\mathbb{R}$ by $\{0, 1\}$, and admits the spectral pair measure
  $2\,\mathrm{Leb}_{[-1/4, 1/4] + \mathbb{Z}}$.

## Main declarations

* `Papers.arxiv_2510_23754.theorem_1_8`
* `Papers.arxiv_2510_23754.theorem_1_8_spectral`
* `Papers.arxiv_2510_23754.fourierEquivOfTilesSpaceBy`
* `Papers.arxiv_2510_23754.unboundedEvenUnion`
* `Papers.arxiv_2510_23754.isOpen_unboundedEvenUnion`
* `Papers.arxiv_2510_23754.volume_unboundedEvenUnion_eq_top`
* `Papers.arxiv_2510_23754.tilesSpaceBy_unboundedEvenUnion`
* `Papers.arxiv_2510_23754.hasSpectralPairMeasure_unboundedEvenUnion`

## Source correspondence

* `Unbounded_revised_version.tex` (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`):
  * `\label{thm}`: `theorem_1_8`, `theorem_1_8_spectral`, `fourierEquivOfTilesSpaceBy`
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2510_23754

/-! ### 1. Theorem 1.8 -/

/-- **Theorem 1.8** (`\label{thm}`): let `Ω` be an open subset of `ℝ` and let `p ∈ ℕ` with
`p ≥ 2`. Then `Ω` tiles `ℝ` by `{0, 1, ..., p - 1}` if and only if `Ω` is a spectral set with pair
measure `μ = p * Leb_{[-1/(2p), 1/(2p)] + ℤ}`. -/
theorem theorem_1_8 {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p) :
    TilesSpaceBy Ω (digitSet p) ↔ HasSpectralPairMeasure Ω (dualBandMeasure p) := by
  refine ⟨fun htile ↦ hasSpectralPairMeasure_of_tilesSpaceBy_digitSet hopen hp htile,
    fun hspec ↦ ?_⟩
  have h214 := lemma_2_14_ii hopen hp hspec
  have hslice_tilde : TilesSpaceBy (periodSlice (periodCompletion Ω p) p)
      (Set.range (Int.cast : ℤ → ℝ)) :=
    h214.2.2 ▸ lemma_2_14_i hopen hp hspec
  have hspec_tilde : HasSpectralPairMeasure (periodCompletion Ω p) (dualBandMeasure p) :=
    hasSpectralPairMeasure_of_measurable_periodic_tile
      h214.1.measurableSet hp
      (fun k ↦ by rw [h214.2.1 k]) hslice_tilde
  exact tilesSpaceBy_digitSet_of_periodCompletion hopen hp hspec hspec_tilde

/-- **Theorem 1.8 (unbounded spectral set corollary)**: any open set `Ω ⊆ ℝ` tiling `ℝ` by
`{0, 1, ..., p - 1}` (`p ≥ 2`) is an unbounded spectral set in the sense of Definition 1.4
(`\label{defp1}`). -/
theorem theorem_1_8_spectral {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) :
    IsUnboundedSpectralSet Ω :=
  ((theorem_1_8 hopen hp).mp htile).isUnboundedSpectralSet

/-- Canonical unitary Fourier equivalence
`Lp ℂ 2 (volume.restrict Ω) ≃ₗᵢ[ℂ] Lp ℂ 2 (dualBandMeasure p)` arising from Theorem 1.8 whenever
`Ω ⊆ ℝ` is open and tiles `ℝ` by `{0, 1, ..., p - 1}` (`p ≥ 2`). -/
def fourierEquivOfTilesSpaceBy {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) :
    Lp ℂ 2 (volume.restrict Ω) ≃ₗᵢ[ℂ] Lp ℂ 2 (dualBandMeasure p) :=
  spectralPairFourierEquiv ((theorem_1_8 hopen hp).mp htile)

/-! ### 2. Non-degenerate infinite-measure open witness -/

section InfiniteMeasureWitness

/-- The unbounded open union of unit intervals `Ω = ⋃ k : ℤ, (2k, 2k + 1)`. -/
def unboundedEvenUnion : Set ℝ :=
  ⋃ k : ℤ, Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)

lemma unboundedEvenUnion_def :
    unboundedEvenUnion = ⋃ k : ℤ, Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by rfl

lemma mem_unboundedEvenUnion_iff {x : ℝ} :
    x ∈ unboundedEvenUnion ↔ ∃ k : ℤ, 2 * (k : ℝ) < x ∧ x < 2 * (k : ℝ) + 1 := by
  simp [unboundedEvenUnion]

/-- `unboundedEvenUnion` is open in `ℝ`. -/
theorem isOpen_unboundedEvenUnion : IsOpen unboundedEvenUnion :=
  isOpen_iUnion fun _ ↦ isOpen_Ioo

private lemma pairwiseDisjoint_evenIoo :
    Pairwise (Disjoint on fun k : ℤ ↦ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) := by
  intro k₁ k₂ hne
  change Disjoint (Set.Ioo (2 * (k₁ : ℝ)) (2 * (k₁ : ℝ) + 1))
    (Set.Ioo (2 * (k₂ : ℝ)) (2 * (k₂ : ℝ) + 1))
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (show k₁ + 1 ≤ k₂ by omega)
    linarith [hx₁.2, hx₂.1]
  · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (show k₂ + 1 ≤ k₁ by omega)
    linarith [hx₂.2, hx₁.1]

/-- `unboundedEvenUnion` has infinite Lebesgue measure (`volume unboundedEvenUnion = ⊤`). -/
theorem volume_unboundedEvenUnion_eq_top : volume unboundedEvenUnion = ⊤ := by
  rw [unboundedEvenUnion_def, measure_iUnion pairwiseDisjoint_evenIoo fun _ ↦ measurableSet_Ioo]
  simp_rw [Real.volume_Ioo, show ∀ k : ℤ, 2 * (k : ℝ) + 1 - 2 * (k : ℝ) = 1 from fun _ ↦ by ring,
    ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- `unboundedEvenUnion` tiles `ℝ` by `digitSet 2 = {0, 1}`. -/
theorem tilesSpaceBy_unboundedEvenUnion : TilesSpaceBy unboundedEvenUnion (digitSet 2) := by
  have hmeas : MeasurableSet unboundedEvenUnion := isOpen_unboundedEvenUnion.measurableSet
  refine ⟨hmeas, MeasurableSet.univ, countable_digitSet 2, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [mem_digitSet_iff] at ht₁ ht₂
    rcases ht₁ with ⟨d₁, hd₁, rfl⟩; rcases ht₂ with ⟨d₂, hd₂, rfl⟩
    have hd_ne : d₁ ≠ d₂ := fun h ↦ hne (congrArg Nat.cast h)
    have hdisj : Disjoint ((d₁ : ℝ) +ᵥ unboundedEvenUnion) ((d₂ : ℝ) +ᵥ unboundedEvenUnion) := by
      rw [Set.disjoint_left]; intro x hx₁ hx₂
      obtain ⟨y₁, hy₁, hyx₁⟩ := Set.mem_vadd_set.mp hx₁
      obtain ⟨y₂, hy₂, hyx₂⟩ := Set.mem_vadd_set.mp hx₂
      rw [mem_unboundedEvenUnion_iff] at hy₁ hy₂; simp only [vadd_eq_add] at hyx₁ hyx₂
      obtain ⟨k₁, hk₁_lo, hk₁_hi⟩ := hy₁; obtain ⟨k₂, hk₂_lo, hk₂_hi⟩ := hy₂
      have hd₁' : (d₁ : ℝ) = 0 ∨ (d₁ : ℝ) = 1 := by
        rcases (by omega : d₁ = 0 ∨ d₁ = 1) with rfl | rfl <;> simp
      have hd₂' : (d₂ : ℝ) = 0 ∨ (d₂ : ℝ) = 1 := by
        rcases (by omega : d₂ = 0 ∨ d₂ = 1) with rfl | rfl <;> simp
      rcases hd₁' with h0 | h1 <;> rcases hd₂' with h0' | h1'
      · exact hd_ne (Nat.cast_injective (h0.trans h0'.symm))
      · have hint : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith
        have hint' : (k₂ : ℝ) < (k₁ : ℝ) := by linarith
        have : k₁ < k₂ + 1 := by exact_mod_cast hint
        have : k₂ < k₁ := by exact_mod_cast hint'
        omega
      · have hint : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by linarith
        have hint' : (k₁ : ℝ) < (k₂ : ℝ) := by linarith
        have : k₂ < k₁ + 1 := by exact_mod_cast hint
        have : k₁ < k₂ := by exact_mod_cast hint'
        omega
      · exact hd_ne (Nat.cast_injective (h1.trans h1'.symm))
    rw [hdisj.inter_eq, measure_empty]
  · rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr (Set.subset_univ _), measure_empty], ?_⟩
    have hdiff :
        Set.univ \ ⋃ t ∈ digitSet 2, t +ᵥ unboundedEvenUnion ⊆ Set.range (Int.cast : ℤ → ℝ) := by
      intro x ⟨_, hxU⟩
      let m : ℤ := ⌊x⌋
      by_cases hxm : x = (m : ℝ)
      · exact ⟨m, hxm.symm⟩
      · exfalso; apply hxU
        have hm_lt : (m : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm hxm)
        have hm_hi : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
        rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk] at hm_lt hm_hi
          refine Set.mem_iUnion₂.mpr ⟨(0 : ℝ), mem_digitSet_iff.mpr ⟨0, by omega, by simp⟩,
            Set.mem_vadd_set.mpr ⟨x, mem_unboundedEvenUnion_iff.mpr ⟨k, ?_, ?_⟩,
              by simp [vadd_eq_add]⟩⟩
          · push_cast at hm_lt; linarith
          · push_cast at hm_hi; linarith
        · rw [hk] at hm_lt hm_hi
          refine Set.mem_iUnion₂.mpr ⟨(1 : ℝ), mem_digitSet_iff.mpr ⟨1, by omega, by simp⟩,
            Set.mem_vadd_set.mpr ⟨x - 1, mem_unboundedEvenUnion_iff.mpr ⟨k, ?_, ?_⟩,
              by simp [vadd_eq_add]⟩⟩
          · push_cast at hm_lt; linarith
          · push_cast at hm_hi; linarith
    exact measure_mono_null hdiff ((Set.countable_range _).measure_zero volume)

/-- By Theorem 1.8, `(unboundedEvenUnion, dualBandMeasure 2)` is a spectral pair on `ℝ` with
infinite-measure domain. -/
theorem hasSpectralPairMeasure_unboundedEvenUnion :
    HasSpectralPairMeasure unboundedEvenUnion (dualBandMeasure 2) :=
  (theorem_1_8 isOpen_unboundedEvenUnion le_rfl).mp tilesSpaceBy_unboundedEvenUnion

end InfiniteMeasureWitness

end Papers.arxiv_2510_23754
