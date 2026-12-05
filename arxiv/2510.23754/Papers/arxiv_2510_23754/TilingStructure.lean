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

public import Papers.arxiv_2510_23754.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Tiling Structure and Finite-Block Spectra for Unbounded Tiles in $\mathbb{R}$

Formalization of the periodic decomposition, fundamental slice properties, Jorgensen–Pedersen
spectral characterization, and finite-block spectral approximations for open sets $\Omega \subseteq
\mathbb{R}$ tiling $\mathbb{R}$ by $\{0, 1, \dots, p - 1\}$ ($p \ge 2$), proved under standard
Lean axioms:

* **Proposition 2.5** (`prop_2_5_i`, `prop_2_5_ii`, `prop_2_5_iii_tiles`,
  `prop_2_5_iii_congruent`, `prop_2_5_iii_spectrum`) and the unit-lattice Fuglede theorem
  (`unit_lattice_spectrum_of_tilesSpaceBy`).
* **Lemma 2.7** (`lemma_2_7`): Jorgensen–Pedersen Parseval criterion on $\mathbb{R}$.
* **Proposition 2.6** (`approxDomain_monotone`, `approxDomain_iUnion_ae_eq`,
  `approxDomain_tilesBy`, `approxDomain_hasSetSpectrum`, `prop_2_6_i`, `prop_2_6_ii`,
  `prop_2_6_iii`).

## Main declarations

* `Papers.arxiv_2510_23754.congruentModPeriod_Ico_of_tilesSpaceBy_int`,
  `Papers.arxiv_2510_23754.volume_eq_one_of_tilesSpaceBy_int`,
  `Papers.arxiv_2510_23754.unit_lattice_spectrum_of_tilesSpaceBy`
* `Papers.arxiv_2510_23754.prop_2_5_i`, `Papers.arxiv_2510_23754.prop_2_5_ii`,
  `Papers.arxiv_2510_23754.prop_2_5_iii_tiles`,
  `Papers.arxiv_2510_23754.prop_2_5_iii_congruent`,
  `Papers.arxiv_2510_23754.prop_2_5_iii_spectrum`
* `Papers.arxiv_2510_23754.lemma_2_7`
* `Papers.arxiv_2510_23754.approxDomain_monotone`,
  `Papers.arxiv_2510_23754.approxDomain_iUnion_ae_eq`,
  `Papers.arxiv_2510_23754.approxDomain_tilesBy`,
  `Papers.arxiv_2510_23754.approxDomain_hasSetSpectrum`,
  `Papers.arxiv_2510_23754.prop_2_6_i`, `Papers.arxiv_2510_23754.prop_2_6_ii`,
  `Papers.arxiv_2510_23754.prop_2_6_iii`

## Source correspondence

* `Unbounded_revised_version.tex` (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`):
  * `\label{thf1}` ($d = 1, A = [1]$): `unit_lattice_spectrum_of_tilesSpaceBy`
  * `\label{pr1}`: `prop_2_5_i`, `prop_2_5_ii`, `prop_2_5_iii_tiles`, `prop_2_5_iii_congruent`,
    `prop_2_5_iii_spectrum`
  * `\label{lemsp,eqsp}`: `lemma_2_7`
  * `\label{pr2}`: `approxDomain_monotone`, `approxDomain_iUnion_ae_eq`, `approxDomain_tilesBy`,
    `approxDomain_hasSetSpectrum`, `prop_2_6_i`, `prop_2_6_ii`, `prop_2_6_iii`
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2510_23754

/-! ### 1. Translation helpers and Proposition 2.5 -/

private lemma vadd_ae_eq_vadd {s₁ s₂ : Set ℝ} (hae : s₁ =ᵐ[volume] s₂) (a : ℝ) :
    (a +ᵥ s₁ : Set ℝ) =ᵐ[volume] (a +ᵥ s₂ : Set ℝ) := by
  have hs : ∀ u v : Set ℝ, (a +ᵥ u) \ (a +ᵥ v) = a +ᵥ (u \ v) := fun _ _ ↦ by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]; exact ae_eq_set.mp hae

private lemma pairwise_disjoint_Ico_int :
    Pairwise (Disjoint on fun m : ℤ ↦ Set.Ico (m : ℝ) ((m : ℝ) + 1)) := by
  intro m₁ m₂ hne; refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
    linarith [hx₁.2, hx₂.1]
  · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
    linarith [hx₂.2, hx₁.1]

private lemma iUnion_Ico_int_eq_univ : (⋃ m : ℤ, Set.Ico (m : ℝ) ((m : ℝ) + 1)) = univ := by
  ext x; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
  exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩

private lemma int_eq_digit_add_mul_period {p : ℕ} (hp : 0 < p) (m : ℤ) :
    ∃ (k : ℤ) (j : ℕ), j < p ∧ (m : ℝ) = (j : ℝ) + (k : ℝ) * (p : ℝ) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  refine ⟨m / (p : ℤ), (m % (p : ℤ)).toNat, ?_, ?_⟩
  · have := Int.emod_nonneg m hpZ.ne'; have := Int.emod_lt_of_pos m hpZ; omega
  · have hcast : (((p : ℤ) * (m / (p : ℤ)) + ((m % (p : ℤ)).toNat : ℤ) : ℤ) : ℝ) = (m : ℝ) :=
      congrArg Int.cast (by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg m hpZ.ne')]; exact Int.mul_ediv_add_emod m p)
    push_cast at hcast; linarith

private lemma vadd_period_ae_eq_of_isOpen {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) : ((p : ℝ) +ᵥ Ω) =ᵐ[volume] Ω := by
  have hsub1 : ((p : ℝ) +ᵥ Ω) \ Ω ⊆ univ \ ⋃ d ∈ digitSet p, d +ᵥ Ω := by
    intro x ⟨hxp, hxΩ⟩; refine ⟨mem_univ x, fun hxu ↦ ?_⟩
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hxu; obtain ⟨j, hjp, rfl⟩ := mem_digitSet_iff.mp hd
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [Nat.cast_zero, zero_vadd] at hxd; exact hxΩ hxd
    · obtain ⟨y, hyΩ, rfl⟩ := mem_vadd_set.mp hxp; obtain ⟨z, hzΩ, hzy⟩ := mem_vadd_set.mp hxd
      have hempty : ((0 : ℝ) +ᵥ Ω) ∩ (((p - j : ℕ) : ℝ) +ᵥ Ω) = ∅ :=
        (((hopen.vadd _).inter (hopen.vadd _)).measure_eq_zero_iff (μ := volume)).mp
          (htile.aedisjoint (zero_mem_digitSet (by omega))
            (mem_digitSet_iff.mpr ⟨p - j, Nat.sub_lt (by omega) hj0, rfl⟩)
            (Ne.symm (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hjp).ne')))
      have hz_mem : z ∈ ((0 : ℝ) +ᵥ Ω) ∩ (((p - j : ℕ) : ℝ) +ᵥ Ω) := by
        refine ⟨by simpa using hzΩ, mem_vadd_set.mpr ⟨y, hyΩ, ?_⟩⟩
        have : ((p - j : ℕ) : ℝ) = (p : ℝ) - (j : ℝ) := Nat.cast_sub hjp.le
        simp only [vadd_eq_add] at hzy ⊢; linarith
      rw [hempty] at hz_mem; exact hz_mem
  have hdiff1 : volume (((p : ℝ) +ᵥ Ω) \ Ω) = 0 := measure_mono_null hsub1 htile.volume_univ_sdiff
  have hdiff2 : volume (Ω \ ((p : ℝ) +ᵥ Ω)) = 0 := by
    let N : Set ℝ := ((p : ℝ) +ᵥ Ω) \ Ω
    have hbad : volume (((p : ℝ) +ᵥ (univ \ ⋃ d ∈ digitSet p, d +ᵥ Ω)) ∪
        ⋃ d ∈ digitSet p \ {(0 : ℝ)}, (d +ᵥ N) ∪ (((0 : ℝ) +ᵥ Ω) ∩ (d +ᵥ Ω))) = 0 :=
      measure_union_null (by rw [measure_vadd]; exact htile.volume_univ_sdiff)
        ((measure_biUnion_null_iff ((countable_digitSet p).mono sdiff_subset)).mpr fun d hd ↦
          measure_union_null (by rw [measure_vadd]; exact hdiff1)
            (htile.aedisjoint (zero_mem_digitSet (by omega)) hd.1 (Ne.symm hd.2)))
    refine measure_mono_null (fun x ⟨hxΩ, hxp⟩ ↦ ?_) hbad
    by_cases hxu : x - (p : ℝ) ∈ ⋃ d ∈ digitSet p, d +ᵥ Ω
    · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hxu
      obtain ⟨y, hyΩ, hyx⟩ := mem_vadd_set.mp hxd; simp only [vadd_eq_add] at hyx
      rcases eq_or_ne d 0 with rfl | hd0
      · exact absurd (mem_vadd_set.mpr ⟨y, hyΩ, by simp only [vadd_eq_add]; linarith⟩) hxp
      · refine Or.inr (mem_iUnion₂.mpr ⟨d, ⟨hd, hd0⟩, ?_⟩)
        by_cases hpy : (p : ℝ) + y ∈ Ω
        · exact Or.inr ⟨by simpa using hxΩ,
            mem_vadd_set.mpr ⟨(p : ℝ) + y, hpy, by simp only [vadd_eq_add]; linarith⟩⟩
        · exact Or.inl (mem_vadd_set.mpr ⟨(p : ℝ) + y,
            ⟨mem_vadd_set.mpr ⟨y, hyΩ, rfl⟩, hpy⟩, by simp only [vadd_eq_add]; linarith⟩)
    · exact Or.inl (mem_vadd_set.mpr ⟨x - (p : ℝ), ⟨mem_univ _, hxu⟩,
        by simp only [vadd_eq_add]; ring⟩)
  exact ae_eq_set.mpr ⟨hdiff1, hdiff2⟩

/-- **Proposition 2.5(i)**: An open set `Ω ⊆ ℝ` that tiles `ℝ` by `{0, 1, ..., p - 1}` (`2 ≤ p`)
is `pℤ`-invariant up to Lebesgue measure zero. -/
theorem prop_2_5_i {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) (k : ℤ) : ((k : ℝ) * (p : ℝ)) +ᵥ Ω =ᵐ[volume] Ω := by
  have hp1 := vadd_period_ae_eq_of_isOpen hopen hp htile
  have hnat : ∀ n : ℕ, ((n : ℝ) * (p : ℝ)) +ᵥ Ω =ᵐ[volume] Ω := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (((n + 1 : ℕ) : ℝ) * (p : ℝ)) +ᵥ Ω = ((n : ℝ) * (p : ℝ)) +ᵥ ((p : ℝ) +ᵥ Ω) by
        rw [vadd_vadd]; congr 1; push_cast; ring]
      exact (vadd_ae_eq_vadd hp1 _).trans ih
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · have h2 := vadd_ae_eq_vadd (hnat n) (((-n : ℤ) : ℝ) * (p : ℝ))
    rw [vadd_vadd, show (((-n : ℤ) : ℝ) * (p : ℝ)) + (n : ℝ) * (p : ℝ) = 0 by push_cast; ring,
      zero_vadd] at h2
    exact h2.symm

private lemma vadd_periodSlice_disjoint {Ω : Set ℝ} {p : ℕ} (hp : 0 < p) {k₁ k₂ : ℤ}
    (hne : k₁ ≠ k₂) :
    Disjoint (((k₁ : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p)
      (((k₂ : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p) := by
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨y₁, hy₁, rfl⟩ := mem_vadd_set.mp hx₁; obtain ⟨y₂, hy₂, heq⟩ := mem_vadd_set.mp hx₂
  rw [mem_periodSlice_iff] at hy₁ hy₂; simp only [vadd_eq_add] at heq
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    nlinarith

private lemma iUnion_vadd_periodSlice_ae_eq_of_isOpen {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ}
    (hp : 2 ≤ p) (htile : TilesSpaceBy Ω (digitSet p)) :
    (⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p) =ᵐ[volume] Ω := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun x ⟨hxU, hxΩ⟩ ↦ ?_)
      (measure_iUnion_null fun k : ℤ ↦ (ae_eq_set.mp (prop_2_5_i hopen hp htile k)).1)
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
    exact mem_iUnion.mpr ⟨k, vadd_set_mono (periodSlice_subset Ω p) hxk, hxΩ⟩
  · refine measure_mono_null (fun x ⟨hxΩ, hxU⟩ ↦ ?_)
      (measure_iUnion_null fun k : ℤ ↦ (ae_eq_set.mp (prop_2_5_i hopen hp htile k)).2)
    have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
    refine mem_iUnion.mpr ⟨⌊x / (p : ℝ)⌋, hxΩ, fun hxk ↦ hxU (mem_iUnion.mpr ⟨⌊x / (p : ℝ)⌋, ?_⟩)⟩
    obtain ⟨y, hyΩ, hyx⟩ := mem_vadd_set.mp hxk; simp only [vadd_eq_add] at hyx
    have := (le_div_iff₀ hp0).mp (Int.floor_le (x / (p : ℝ)))
    have := (div_lt_iff₀ hp0).mp (Int.lt_floor_add_one (x / (p : ℝ)))
    exact mem_vadd_set.mpr ⟨y, mem_periodSlice_iff.mpr ⟨hyΩ, by linarith, by linarith⟩,
      by simp only [vadd_eq_add]; linarith⟩

/-- **Proposition 2.5(ii)**: The fundamental slice `Ω₀ = Ω ∩ [0, p)` tiles `Ω` by `pℤ`, and
`Ω =ᵐ[volume] ⋃ k : ℤ, (k * p) +ᵥ Ω₀`. -/
theorem prop_2_5_ii {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) :
    TilesBy (periodSlice Ω p) Ω (periodLattice p) ∧
      Ω =ᵐ[volume] ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p := by
  have hae := iUnion_vadd_periodSlice_ae_eq_of_isOpen hopen hp htile
  refine ⟨⟨measurableSet_periodSlice hopen.measurableSet p, hopen.measurableSet,
    countable_periodLattice p, ?_, ?_⟩, hae.symm⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨k₁, rfl⟩ := mem_periodLattice_iff.mp ht₁
    obtain ⟨k₂, rfl⟩ := mem_periodLattice_iff.mp ht₂
    rw [(vadd_periodSlice_disjoint (by omega)
      (fun h ↦ hne (congrArg (fun k : ℤ ↦ (k : ℝ) * (p : ℝ)) h))).inter_eq, measure_empty]
  · have hbi : (⋃ t ∈ periodLattice p, t +ᵥ periodSlice Ω p) =
        ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p := by
      ext x; simp only [mem_iUnion, mem_periodLattice_iff]
      exact ⟨fun ⟨_, ⟨k, rfl⟩, hx⟩ ↦ ⟨k, hx⟩, fun ⟨k, hx⟩ ↦ ⟨_, ⟨k, rfl⟩, hx⟩⟩
    rw [hbi]; exact hae

/-- **Proposition 2.5(iii), tiling**: The fundamental slice `Ω₀ = Ω ∩ [0, p)` tiles `ℝ` by `ℤ`. -/
theorem prop_2_5_iii_tiles {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) :
    TilesSpaceBy (periodSlice Ω p) (Set.range (Int.cast : ℤ → ℝ)) := by
  let Ω₀ := periodSlice Ω p
  refine tilesSpaceBy_iff.mpr ⟨measurableSet_periodSlice hopen.measurableSet p, MeasurableSet.univ,
    countable_range _, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨m₁, rfl⟩ := ht₁; obtain ⟨m₂, rfl⟩ := ht₂
    have hm : m₁ ≠ m₂ := fun h ↦ hne (congrArg Int.cast h)
    obtain ⟨k₁, j₁, hj₁_lt, hm₁_eq⟩ := int_eq_digit_add_mul_period (by omega : 0 < p) m₁
    obtain ⟨k₂, j₂, hj₂_lt, hm₂_eq⟩ := int_eq_digit_add_mul_period (by omega : 0 < p) m₂
    rcases eq_or_ne j₁ j₂ with rfl | hjne
    · have hk_ne : k₁ ≠ k₂ := fun hk_eq ↦ hm <| Int.cast_injective (α := ℝ) <| by
        rw [hm₁_eq, hm₂_eq, hk_eq]
      have hdisj : Disjoint (((m₁ : ℝ) +ᵥ Ω₀)) (((m₂ : ℝ) +ᵥ Ω₀)) := by
        rw [hm₁_eq, hm₂_eq, ← vadd_vadd, ← vadd_vadd]
        refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        obtain ⟨u₁, hu₁, rfl⟩ := mem_vadd_set.mp hx₁
        obtain ⟨u₂, hu₂, heq⟩ := mem_vadd_set.mp hx₂; simp only [vadd_eq_add] at heq
        exact disjoint_left.mp (vadd_periodSlice_disjoint (by omega) hk_ne) hu₁
          ((by linarith : u₁ = u₂) ▸ hu₂)
      rw [hdisj.inter_eq, measure_empty]
    · refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
        (measure_union_null (measure_union_null
            (ae_eq_set.mp (vadd_ae_eq_vadd (prop_2_5_i hopen hp htile k₁) (j₁ : ℝ))).1
            (ae_eq_set.mp (vadd_ae_eq_vadd (prop_2_5_i hopen hp htile k₂) (j₂ : ℝ))).1)
          (htile.aedisjoint (mem_digitSet_iff.mpr ⟨j₁, hj₁_lt, rfl⟩)
            (mem_digitSet_iff.mpr ⟨j₂, hj₂_lt, rfl⟩) (Nat.cast_injective.ne_iff.mpr hjne)))
      rw [hm₁_eq, ← vadd_vadd] at hx₁; rw [hm₂_eq, ← vadd_vadd] at hx₂
      have hx₁' := vadd_set_mono (vadd_set_mono (periodSlice_subset Ω p)) hx₁
      have hx₂' := vadd_set_mono (vadd_set_mono (periodSlice_subset Ω p)) hx₂
      by_cases h1 : x ∈ (j₁ : ℝ) +ᵥ Ω
      · by_cases h2 : x ∈ (j₂ : ℝ) +ᵥ Ω
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Or.inr ⟨hx₂', h2⟩)
      · exact Or.inl (Or.inl ⟨hx₁', h1⟩)
  · have hbi : (⋃ t ∈ Set.range (Int.cast : ℤ → ℝ), t +ᵥ Ω₀) =
        ⋃ j ∈ Finset.range p, (j : ℝ) +ᵥ (⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ Ω₀) := by
      rw [biUnion_range]; ext x; simp only [mem_iUnion, mem_vadd_set, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨m, y, hy, rfl⟩
        obtain ⟨k, j, hj_lt, hm_eq⟩ := int_eq_digit_add_mul_period (by omega : 0 < p) m
        exact ⟨j, hj_lt, (k : ℝ) * (p : ℝ) + y, ⟨k, y, hy, rfl⟩,
          by simp only [vadd_eq_add]; linarith⟩
      · rintro ⟨j, _, _, ⟨k, y, hy, rfl⟩, rfl⟩
        exact ⟨k * (p : ℤ) + (j : ℤ), y, hy, by push_cast; simp only [vadd_eq_add]; ring⟩
    rw [hbi]
    have hae_slice := iUnion_vadd_periodSlice_ae_eq_of_isOpen hopen hp htile
    have hfp := (Finset.finite_toSet (Finset.range p)).countable
    refine (ae_eq_set.mpr ⟨?_, ?_⟩).trans htile.iUnion_ae_eq
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) ((measure_biUnion_null_iff hfp).mpr
        fun j _ ↦ (ae_eq_set.mp (vadd_ae_eq_vadd hae_slice (j : ℝ))).1)
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx1
      exact mem_iUnion₂.mpr ⟨j, hj, hxj, fun hxjΩ ↦ hx2 (mem_iUnion₂.mpr
        ⟨(j : ℝ), mem_digitSet_iff.mpr ⟨j, Finset.mem_range.mp hj, rfl⟩, hxjΩ⟩)⟩
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) ((measure_biUnion_null_iff hfp).mpr
        fun j _ ↦ (ae_eq_set.mp (vadd_ae_eq_vadd hae_slice (j : ℝ))).2)
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hx1; obtain ⟨j, hjp, rfl⟩ := mem_digitSet_iff.mp hd
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjp, hxd, fun hxU ↦ hx2
        (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjp, hxU⟩)⟩

/-! ### 2. Unit-lattice tiles: congruence mod `ℤ`, measure `1`, and spectrum `ℤ` -/

/-- Any measurable set `E ⊆ ℝ` that tiles `ℝ` by `ℤ` is congruent to `[0, 1)` modulo `ℤ`. -/
theorem congruentModPeriod_Ico_of_tilesSpaceBy_int {E : Set ℝ}
    (hE : TilesSpaceBy E (Set.range (Int.cast : ℤ → ℝ))) :
    CongruentModPeriod 1 E (Set.Ico 0 1) := by
  let E_part : ℤ → Set ℝ := fun k ↦ E ∩ Set.Ico (-(k : ℝ)) (-(k : ℝ) + 1)
  rw [congruentModPeriod_def]
  refine ⟨hE.measurableSet, measurableSet_Ico, E_part,
    fun _ ↦ hE.measurableSet.inter measurableSet_Ico, ?_, ?_, ?_, ?_⟩
  · intro j k hne
    have h0 : Disjoint (Set.Ico (-(j : ℝ)) (-(j : ℝ) + 1))
        (Set.Ico (-(k : ℝ)) (-(k : ℝ) + 1)) := by
      simpa using pairwise_disjoint_Ico_int (neg_injective.ne_iff.mpr hne)
    rw [(h0.mono inter_subset_right inter_subset_right).inter_eq, measure_empty]
  · have hunion : (⋃ k : ℤ, E_part k) = E := by
      ext x; simp only [E_part, mem_iUnion, mem_inter_iff, mem_Ico]
      exact ⟨fun ⟨_, hxE, _⟩ ↦ hxE, fun hxE ↦ ⟨-⌊x⌋, hxE,
        by push_cast; linarith [Int.floor_le x], by push_cast; linarith [Int.lt_floor_add_one x]⟩⟩
    rw [hunion]
  · intro j k hne
    have hsub : ∀ m : ℤ, (((1 : ℕ) : ℝ) * (m : ℝ)) +ᵥ E_part m ⊆ (m : ℝ) +ᵥ E := fun m ↦ by
      rw [Nat.cast_one, one_mul]; exact vadd_set_mono inter_subset_left
    exact measure_mono_null (inter_subset_inter (hsub j) (hsub k))
      (hE.aedisjoint ⟨j, rfl⟩ ⟨k, rfl⟩ (Int.cast_injective.ne_iff.mpr hne))
  · have hsub : (⋃ k : ℤ, (((1 : ℕ) : ℝ) * (k : ℝ)) +ᵥ E_part k) ⊆ Set.Ico 0 1 := by
      refine iUnion_subset fun k x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_vadd_set.mp hx
      simp only [E_part, mem_inter_iff, mem_Ico, Nat.cast_one, one_mul, vadd_eq_add] at hy ⊢
      exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
    have hsub2 : Set.Ico (0 : ℝ) 1 \ (⋃ k : ℤ, (((1 : ℕ) : ℝ) * (k : ℝ)) +ᵥ E_part k) ⊆
        univ \ ⋃ s ∈ Set.range (Int.cast : ℤ → ℝ), s +ᵥ E := by
      intro x ⟨hx01, hxU⟩; refine ⟨mem_univ x, fun hxt ↦ hxU ?_⟩
      obtain ⟨t, ⟨k, rfl⟩, hxk⟩ := mem_iUnion₂.mp hxt
      obtain ⟨y, hyE, rfl⟩ := mem_vadd_set.mp hxk; simp only [vadd_eq_add, mem_Ico] at hx01
      exact mem_iUnion.mpr ⟨k, mem_vadd_set.mpr ⟨y, ⟨hyE, by linarith, by linarith⟩,
        by simp only [Nat.cast_one, one_mul, vadd_eq_add]⟩⟩
    exact ae_eq_set.mpr ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp),
      measure_mono_null hsub2 hE.volume_univ_sdiff⟩

/-- Any measurable set `E ⊆ ℝ` that tiles `ℝ` by `ℤ` has Lebesgue measure `1`. -/
theorem volume_eq_one_of_tilesSpaceBy_int {E : Set ℝ}
    (hE : TilesSpaceBy E (Set.range (Int.cast : ℤ → ℝ))) : volume E = 1 := by
  rw [(congruentModPeriod_Ico_of_tilesSpaceBy_int hE).volume_eq, Real.volume_Ico]; simp

private lemma exp_neg_two_pi_mul_int (m : ℤ) :
    Complex.exp (↑(-2 * Real.pi * (m : ℝ)) * Complex.I) = 1 := by
  rw [show (↑(-2 * Real.pi * (m : ℝ)) * Complex.I : ℂ) = (-m : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-m)

private lemma fourier_indicator_add_int_eq_fourier_periodize {E : Set ℝ} (hE : MeasurableSet E)
    (hvol : volume E = 1) (t : ℝ) (k : ℤ) :
    𝓕 (E.indicator (1 : ℝ → ℂ)) (t + (k : ℝ)) =
      𝓕 ((Set.Ico 0 1).indicator (fun x : ℝ ↦ ∑' m : ℤ,
        E.indicator (1 : ℝ → ℂ) (x + (m : ℝ)) *
          Complex.exp (↑(-2 * Real.pi * t * (x + (m : ℝ))) * Complex.I))) (k : ℝ) := by
  let φ : ℝ → ℂ := fun y ↦ E.indicator (1 : ℝ → ℂ) y *
    Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I)
  let f : ℤ → ℝ → ℂ := fun m x ↦
    Complex.exp (↑(-2 * Real.pi * x * (k : ℝ)) * Complex.I) * φ (x + (m : ℝ))
  have hmeas_φ : Measurable φ :=
    (measurable_const.indicator hE).mul (Continuous.measurable (by fun_prop))
  have hnorm_f : ∀ (m : ℤ) (x : ℝ), ‖f m x‖ = E.indicator (1 : ℝ → ℝ) (x + (m : ℝ)) := fun m x ↦ by
    simp only [f, φ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
    by_cases hx : x + (m : ℝ) ∈ E <;> simp [hx]
  have hint_m : ∀ m : ℤ, Integrable (f m) (volume.restrict (Set.Ico 0 1)) := fun m ↦
    ((integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top)).integrable_indicator
      hE |>.comp_add_right (m : ℝ)).integrableOn.mono'
      (((Continuous.measurable (by fun_prop)).mul
        (hmeas_φ.comp (measurable_add_const _))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (hnorm_f m x).le)
  have hsum_norm : Summable fun m : ℤ ↦ ∫ x in Set.Ico 0 1, ‖f m x‖ := by
    have hpart : ∀ m : ℤ, ∫ x in Set.Ico 0 1, ‖f m x‖ =
        (volume (E ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1))).toReal := fun m ↦ by
      simp_rw [hnorm_f m]
      have hind : (fun x : ℝ ↦ E.indicator (1 : ℝ → ℝ) (x + (m : ℝ))) =
          ((fun x : ℝ ↦ x + (m : ℝ)) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) :=
        funext fun x ↦ by by_cases hx : x + (m : ℝ) ∈ E <;> simp [hx]
      have hpre : ((fun x : ℝ ↦ x + (m : ℝ)) ⁻¹' E) ∩ Set.Ico 0 1 =
          (fun x : ℝ ↦ x + (m : ℝ)) ⁻¹' (E ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1)) := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
      have hmeas_pre := hE.preimage (measurable_add_const (m : ℝ))
      rw [hind, integral_indicator_const (1 : ℝ) hmeas_pre, Measure.real_def,
        Measure.restrict_apply hmeas_pre, smul_eq_mul, mul_one, hpre,
        ← (measurePreserving_add_right volume (m : ℝ)).measure_preimage
          ((hE.inter measurableSet_Ico).nullMeasurableSet)]
    simp_rw [hpart]
    have hdisj : Pairwise (Disjoint on fun m : ℤ ↦ E ∩ Set.Ico (m : ℝ) ((m : ℝ) + 1)) := fun _ _ h ↦
      (pairwise_disjoint_Ico_int h).mono inter_subset_right inter_subset_right
    exact ENNReal.summable_toReal (by
      rw [← measure_iUnion hdisj fun _ ↦ hE.inter measurableSet_Ico, ← inter_iUnion,
        iUnion_Ico_int_eq_univ, inter_univ, hvol]; exact ENNReal.one_ne_top)
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hind_smul : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * (k : ℝ)) * Complex.I) •
      (Set.Ico 0 1).indicator (fun x : ℝ ↦ ∑' m : ℤ, φ (x + (m : ℝ))) v) =
      (Set.Ico 0 1).indicator (fun x : ℝ ↦ ∑' m : ℤ, f m x) := by
    ext v; by_cases hv : v ∈ Set.Ico (0 : ℝ) 1
    · rw [indicator_of_mem hv, indicator_of_mem hv, smul_eq_mul]
      by_cases hs : Summable fun m : ℤ ↦ φ (v + (m : ℝ))
      · exact (hs.tsum_mul_left _).symm
      · have hns : ¬ Summable fun m : ℤ ↦ f m v := fun h ↦ hs <| by
          simpa [f, ← mul_assoc, ← Complex.exp_add] using
            h.mul_left (Complex.exp (-(↑(-2 * Real.pi * v * (k : ℝ)) * Complex.I)))
        rw [tsum_eq_zero_of_not_summable hs, mul_zero, tsum_eq_zero_of_not_summable hns]
    · simp [hv]
  rw [hind_smul, integral_indicator measurableSet_Ico,
    ← integral_tsum_of_summable_integral_norm hint_m hsum_norm]
  have hterm : ∀ m : ℤ, ∫ x in Set.Ico 0 1, f m x =
      ∫ y in Set.Ico (m : ℝ) ((m : ℝ) + 1),
        Complex.exp (↑(-2 * Real.pi * y * (t + (k : ℝ))) * Complex.I) •
          E.indicator (1 : ℝ → ℂ) y := fun m ↦ by
    have hpre : (fun x : ℝ ↦ x + (m : ℝ)) ⁻¹' Set.Ico (m : ℝ) ((m : ℝ) + 1) = Set.Ico 0 1 := by
      ext x; simp only [mem_preimage, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp : MeasurePreserving (fun x : ℝ ↦ x + (m : ℝ))
        (volume.restrict (Set.Ico 0 1)) (volume.restrict (Set.Ico (m : ℝ) ((m : ℝ) + 1))) := by
      have h0 := (measurePreserving_add_right volume (m : ℝ)).restrict_preimage
        (s := Set.Ico (m : ℝ) ((m : ℝ) + 1)) measurableSet_Ico
      rwa [hpre] at h0
    rw [← hmp.integral_comp (MeasurableEquiv.addRight (m : ℝ)).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [f, φ, smul_eq_mul]
    have h1 : Complex.exp (↑(-2 * Real.pi * x * (k : ℝ)) * Complex.I) =
        Complex.exp (↑(-2 * Real.pi * (x + (m : ℝ)) * (k : ℝ)) * Complex.I) := by
      rw [show (↑(-2 * Real.pi * (x + (m : ℝ)) * (k : ℝ)) * Complex.I : ℂ) =
          ↑(-2 * Real.pi * x * (k : ℝ)) * Complex.I +
            ↑(-2 * Real.pi * ((m * k : ℤ) : ℝ)) * Complex.I by push_cast; ring,
        Complex.exp_add, exp_neg_two_pi_mul_int (m * k), mul_one]
    rw [h1, ← mul_assoc, mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hterm]
  have hint_all : Integrable (fun y : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * y * (t + (k : ℝ))) * Complex.I) •
        E.indicator (1 : ℝ → ℂ) y) volume :=
    ((integrableOn_const (C := (1 : ℝ))
      (hs := by rw [hvol]; exact ENNReal.one_ne_top)).integrable_indicator hE).mono'
      (((Continuous.measurable (by fun_prop)).mul
        (measurable_const.indicator hE)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        by_cases hy : y ∈ E <;> simp [hy])
  rw [← integral_iUnion (fun _ ↦ measurableSet_Ico) pairwise_disjoint_Ico_int hint_all.integrableOn,
    iUnion_Ico_int_eq_univ, Measure.restrict_univ]

/-- **One-dimensional unit-lattice Fuglede theorem (`\label{thf1}` for `d = 1, A = [1]`)**:
any measurable set `E ⊆ ℝ` that tiles `ℝ` by `ℤ` has Lebesgue measure `1` and spectrum `ℤ`. -/
theorem unit_lattice_spectrum_of_tilesSpaceBy {E : Set ℝ}
    (hE : TilesSpaceBy E (Set.range (Int.cast : ℤ → ℝ))) :
    HasSetSpectrum E (Set.range (Int.cast : ℤ → ℝ)) := by
  have hvol : volume E = 1 := volume_eq_one_of_tilesSpaceBy_int hE
  have hpos : 0 < volume E := by rw [hvol]; exact zero_lt_one
  have hlt : volume E < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  have hfin : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hlt⟩
  have hne : (volume.restrict E : Measure ℝ) ≠ 0 := by
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]; exact hpos.ne'
  rw [hasSetSpectrum_iff, and_iff_right hE.measurableSet, and_iff_right hpos, and_iff_right hlt,
    hasMeasureSpectrum_iff_tsum_norm_genFourierMeasure_sq hne]
  intro t
  rw [show (volume.restrict E).real Set.univ = 1 by
    rw [Measure.real_def, Measure.restrict_apply_univ, hvol, ENNReal.toReal_one], one_pow]
  let eZ : ℤ ≃ Set.range (Int.cast : ℤ → ℝ) := Equiv.ofInjective _ Int.cast_injective
  rw [← eZ.tsum_eq]
  have hfour_eq : ∀ k : ℤ,
      ‖genFourierMeasure (volume.restrict E) (t + (eZ k).1)‖ ^ 2 =
        ‖𝓕 (E.indicator (1 : ℝ → ℂ)) (t + (k : ℝ))‖ ^ 2 := fun k ↦ by
    change ‖genFourierMeasure (volume.restrict E) (t + (k : ℝ))‖ ^ 2 = _
    rw [genFourierMeasure_restrict_eq_fourier hE.measurableSet]
  simp_rw [hfour_eq]
  let φ : ℝ → ℂ := fun y ↦ E.indicator (1 : ℝ → ℂ) y *
    Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I)
  let g : ℝ → ℂ := fun x ↦ ∑' m : ℤ, φ (x + (m : ℝ))
  have hae_unique : ∀ᵐ x ∂(volume.restrict (Set.Ico 0 1)), ∃! m : ℤ, x + (m : ℝ) ∈ E := by
    have hbad : volume ((Set.Ico 0 1 \ ⋃ s ∈ Set.range (Int.cast : ℤ → ℝ), s +ᵥ E) ∪
        ⋃ p : ℤ × ℤ, if p.1 = p.2 then ∅
          else (((-p.1 : ℤ) : ℝ) +ᵥ E) ∩ (((-p.2 : ℤ) : ℝ) +ᵥ E)) = 0 := by
      refine measure_union_null (measure_mono_null (sdiff_subset_sdiff_left (subset_univ _))
        hE.volume_univ_sdiff) (measure_iUnion_null fun p : ℤ × ℤ ↦ ?_)
      split_ifs with heq
      · simp
      · exact hE.aedisjoint ⟨-p.1, rfl⟩ ⟨-p.2, rfl⟩
          (Int.cast_injective.ne_iff.mpr (neg_injective.ne_iff.mpr heq))
    rw [ae_restrict_iff' measurableSet_Ico]
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hbad)
    simp only [mem_ofPred_eq, Classical.not_imp] at hx; obtain ⟨hx01, hnot⟩ := hx
    by_cases hcov : x ∈ ⋃ s ∈ Set.range (Int.cast : ℤ → ℝ), s +ᵥ E
    · obtain ⟨s, ⟨n, rfl⟩, hxn⟩ := mem_iUnion₂.mp hcov
      obtain ⟨y, hyE, hyx⟩ := mem_vadd_set.mp hxn; simp only [vadd_eq_add] at hyx
      have hm₀ : x + ((-n : ℤ) : ℝ) ∈ E := by push_cast; convert hyE using 1; linarith
      have hnot_u : ¬ ∀ m : ℤ, x + (m : ℝ) ∈ E → m = -n := fun hu ↦ hnot ⟨-n, hm₀, hu⟩
      push Not at hnot_u; obtain ⟨m₁, hm₁, hm₁_ne⟩ := hnot_u
      refine Or.inr (mem_iUnion.mpr ⟨(-n, m₁), ?_⟩)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hm₁_ne))]
      exact ⟨mem_vadd_set.mpr ⟨x + ((-n : ℤ) : ℝ), hm₀,
          by simp only [vadd_eq_add, Int.cast_neg]; ring⟩,
        mem_vadd_set.mpr ⟨x + (m₁ : ℝ), hm₁, by simp only [vadd_eq_add, Int.cast_neg]; ring⟩⟩
    · exact Or.inl ⟨hx01, hcov⟩
  have hae_norm : ∀ᵐ x ∂(volume.restrict (Set.Ico 0 1)), ‖g x‖ = 1 := by
    filter_upwards [hae_unique] with x ⟨m₀, hm₀, huniq⟩
    rw [show g x = φ (x + (m₀ : ℝ)) from tsum_eq_single m₀ fun m hm ↦ by
      have : x + (m : ℝ) ∉ E := fun hmem ↦ hm (huniq m hmem); simp [φ, this]]
    dsimp only [φ]; rw [indicator_of_mem hm₀, Pi.one_apply, one_mul, Complex.norm_exp_ofReal_mul_I]
  have haesm_g : AEStronglyMeasurable g (volume.restrict (Set.Ico 0 1)) := by
    let eN : ℕ ≃ ℤ := Equiv.intEquivNat.symm
    have hφ_meas : Measurable φ :=
      (measurable_const.indicator hE.measurableSet).mul (Continuous.measurable (by fun_prop))
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N : ℕ ↦ fun x : ℝ ↦ ∑ n ∈ Finset.range N, φ (x + (eN n : ℝ)))
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦
        (hφ_meas.comp (measurable_add_const (eN n : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [hae_unique] with x ⟨m₀, _, huniq⟩
    have hsumm : Summable fun m : ℤ ↦ φ (x + (m : ℝ)) :=
      summable_of_ne_finset_zero (s := {m₀}) fun m hm ↦ by
        have : x + (m : ℝ) ∉ E := fun hmem ↦ Finset.mem_singleton.not.mp hm (huniq m hmem)
        simp [φ, this]
    change Tendsto (fun N ↦ ∑ n ∈ Finset.range N, φ (x + (eN n : ℝ))) atTop
      (𝓝 (∑' m : ℤ, φ (x + (m : ℝ))))
    rw [← eN.tsum_eq fun m ↦ φ (x + (m : ℝ))]
    exact (eN.summable_iff.mpr hsumm).hasSum.tendsto_sum_nat
  have hmem_g : MemLp g 2 (volume.restrict (Set.Icc 0 1)) := by
    have : Fact (volume (Set.Ico (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
    exact memLp_restrict_Ico_iff_Icc.mp (MemLp.of_bound haesm_g 1 (hae_norm.mono fun _ h ↦ h.le))
  have hparseval := tsum_norm_fourier_indicator_Icc_sq (p := 1) zero_lt_one hmem_g
  have hfour_term : ∀ k : ℤ,
      ‖𝓕 ((Set.Icc 0 1).indicator g) ((k : ℝ) / 1)‖ ^ 2 =
        ‖𝓕 (E.indicator (1 : ℝ → ℂ)) (t + (k : ℝ))‖ ^ 2 := fun k ↦ by
    rw [div_one, ← fourier_indicator_Ico_eq_fourier_indicator_Icc,
      fourier_indicator_add_int_eq_fourier_periodize hE.measurableSet hvol t k]
  simp_rw [hfour_term, div_one, one_mul] at hparseval
  rw [hparseval, ← Measure.restrict_congr_set Ico_ae_eq_Icc,
    integral_congr_ae (hae_norm.mono fun x hx ↦ show ‖g x‖ ^ 2 = (1 : ℝ) by rw [hx, one_pow]),
    setIntegral_const (1 : ℝ), smul_eq_mul, mul_one, Measure.real_def]
  simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- **Proposition 2.5(iii), congruence and measure**: `Ω₀ = Ω ∩ [0, p)` is congruent to `[0, 1)`
modulo `ℤ` and has Lebesgue measure `1`. -/
theorem prop_2_5_iii_congruent {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) :
    CongruentModPeriod 1 (periodSlice Ω p) (Set.Ico 0 1) ∧ volume (periodSlice Ω p) = 1 :=
  ⟨congruentModPeriod_Ico_of_tilesSpaceBy_int (prop_2_5_iii_tiles hopen hp htile),
    volume_eq_one_of_tilesSpaceBy_int (prop_2_5_iii_tiles hopen hp htile)⟩

/-- **Proposition 2.5(iii), spectrum**: `Ω₀ = Ω ∩ [0, p)` has spectrum `ℤ`. -/
theorem prop_2_5_iii_spectrum {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) :
    HasSetSpectrum (periodSlice Ω p) (Set.range (Int.cast : ℤ → ℝ)) :=
  unit_lattice_spectrum_of_tilesSpaceBy (prop_2_5_iii_tiles hopen hp htile)

/-! ### 3. Lemma 2.7 and Proposition 2.6 -/

/-- **Lemma 2.7**: A finite nonzero Borel measure `μ` on `ℝ` has spectrum `Λ` if and only if
`∑' l : Λ, ‖genFourierMeasure μ (t + l.1)‖ ^ 2 = (μ.real Set.univ) ^ 2` for every `t : ℝ`. -/
theorem lemma_2_7 {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) (Λ : Set ℝ) :
    HasMeasureSpectrum μ Λ ↔
      ∀ t : ℝ, ∑' l : Λ, ‖genFourierMeasure μ (t + l.1)‖ ^ 2 = (μ.real Set.univ) ^ 2 :=
  hasMeasureSpectrum_iff_tsum_norm_genFourierMeasure_sq hμ Λ

/-- The finite-block approximations `Ω_n = ⋃_{l ∈ {-n, ..., n}} (l * p + Ω₀)` are monotone. -/
theorem approxDomain_monotone (Ω : Set ℝ) (p : ℕ) : Monotone (approxDomain Ω p) := by
  intro n m hnm x hx; obtain ⟨l, hl, y, hy, rfl⟩ := mem_approxDomain_iff.mp hx
  rw [mem_symmIntervalFinset_iff] at hl
  exact mem_approxDomain_iff.mpr
    ⟨l, mem_symmIntervalFinset_iff.mpr ⟨by omega, by omega⟩, y, hy, rfl⟩

/-- When `Ω =ᵐ[volume] ⋃ k : ℤ, (k * p) +ᵥ Ω₀`, the increasing union `⋃ n : ℕ, Ω_n` equals `Ω`
up to Lebesgue measure zero. -/
theorem approxDomain_iUnion_ae_eq {Ω : Set ℝ} {p : ℕ}
    (hcover : Ω =ᵐ[volume] ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p) :
    (⋃ n : ℕ, approxDomain Ω p n) =ᵐ[volume] Ω := by
  have hunion : (⋃ n : ℕ, approxDomain Ω p n) =
      ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p := by
    ext x; simp only [mem_iUnion, mem_approxDomain_iff, mem_vadd_set]
    exact ⟨fun ⟨_, l, _, y, hy, h⟩ ↦ ⟨l, y, hy, h⟩,
      fun ⟨k, y, hy, h⟩ ↦ ⟨k.natAbs, k, mem_symmIntervalFinset_iff.mpr ⟨by omega, by omega⟩,
        y, hy, h⟩⟩
  rw [hunion]; exact hcover.symm

/-- Generalized **Proposition 2.6(ii)**: for any measurable `Ω` covered a.e. by `pℤ`-translates of
`Ω₀ = Ω ∩ [0, p)` (`2 ≤ p`), `Ω_n` tiles `Ω` by `p(2n + 1)ℤ`. -/
theorem approxDomain_tilesBy {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {p : ℕ} (hp : 2 ≤ p)
    (hcover : Ω =ᵐ[volume] ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p) (n : ℕ) :
    TilesBy (approxDomain Ω p n) Ω (periodLattice (p * (2 * n + 1))) := by
  let N : ℕ := 2 * n + 1
  refine ⟨measurableSet_approxDomain hΩ p n, hΩ, countable_periodLattice _, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨m₁, rfl⟩ := mem_periodLattice_iff.mp ht₁
    obtain ⟨m₂, rfl⟩ := mem_periodLattice_iff.mp ht₂
    have hm : m₁ ≠ m₂ := fun h ↦ hne (congrArg (fun m : ℤ ↦ (m : ℝ) * ((p * N : ℕ) : ℝ)) h)
    have hdisj : Disjoint (((m₁ : ℝ) * ((p * N : ℕ) : ℝ)) +ᵥ approxDomain Ω p n)
        (((m₂ : ℝ) * ((p * N : ℕ) : ℝ)) +ᵥ approxDomain Ω p n) := by
      refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨u₁, hu₁, rfl⟩ := mem_vadd_set.mp hx₁; obtain ⟨u₂, hu₂, heq⟩ := mem_vadd_set.mp hx₂
      obtain ⟨l₁, hl₁, y₁, hy₁, rfl⟩ := mem_approxDomain_iff.mp hu₁
      obtain ⟨l₂, hl₂, y₂, hy₂, rfl⟩ := mem_approxDomain_iff.mp hu₂
      rw [mem_symmIntervalFinset_iff] at hl₁ hl₂
      have hk_ne : m₁ * (N : ℤ) + l₁ ≠ m₂ * (N : ℤ) + l₂ := by
        rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
        · have : m₁ * (N : ℤ) + (N : ℤ) ≤ m₂ * (N : ℤ) := by nlinarith
          omega
        · exact absurd rfl hm
        · have : m₂ * (N : ℤ) + (N : ℤ) ≤ m₁ * (N : ℤ) := by nlinarith
          omega
      have h1 : ((m₁ : ℝ) * ((p * N : ℕ) : ℝ)) +ᵥ (((l₁ : ℝ) * (p : ℝ)) +ᵥ y₁) =
          (((m₁ * (N : ℤ) + l₁ : ℤ) : ℝ) * (p : ℝ)) +ᵥ y₁ := by
        simp only [vadd_eq_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring
      have h2 : ((m₂ : ℝ) * ((p * N : ℕ) : ℝ)) +ᵥ (((l₂ : ℝ) * (p : ℝ)) +ᵥ y₂) =
          (((m₂ * (N : ℤ) + l₂ : ℤ) : ℝ) * (p : ℝ)) +ᵥ y₂ := by
        simp only [vadd_eq_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring
      simp only [vadd_eq_add] at heq h1 h2; rw [h1, h2] at heq
      exact disjoint_left.mp (vadd_periodSlice_disjoint (by omega) hk_ne)
        (mem_vadd_set.mpr ⟨y₁, hy₁, rfl⟩)
        (mem_vadd_set.mpr ⟨y₂, hy₂, by simp only [vadd_eq_add]; exact heq⟩)
    rw [hdisj.inter_eq, measure_empty]
  · have hunion : (⋃ t ∈ periodLattice (p * N), t +ᵥ approxDomain Ω p n) =
        ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p := by
      ext x; simp only [mem_iUnion, mem_periodLattice_iff, mem_vadd_set,
        mem_approxDomain_iff, mem_symmIntervalFinset_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨m, rfl⟩, _, ⟨l, _, y, hy, rfl⟩, rfl⟩
        exact ⟨m * (N : ℤ) + l, y, hy, by
          simp only [vadd_eq_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring⟩
      · rintro ⟨k, y, hy, rfl⟩
        have hN : (0 : ℤ) < (N : ℤ) := by omega
        let q : ℤ := k / (N : ℤ); let r : ℤ := k % (N : ℤ)
        have hr0 := Int.emod_nonneg k hN.ne'; have hrN := Int.emod_lt_of_pos k hN
        have hcast : (((N : ℤ) * q + r : ℤ) : ℝ) = (k : ℝ) :=
          congrArg Int.cast (Int.mul_ediv_add_emod k N)
        push_cast at hcast
        by_cases hle : r ≤ (n : ℤ)
        · exact ⟨(q : ℝ) * ((p * N : ℕ) : ℝ), ⟨q, rfl⟩, (r : ℝ) * (p : ℝ) + y,
            ⟨r, ⟨by omega, hle⟩, y, hy, rfl⟩,
            by simp only [vadd_eq_add, Nat.cast_mul]; nlinarith [hcast]⟩
        · exact ⟨((q + 1 : ℤ) : ℝ) * ((p * N : ℕ) : ℝ), ⟨q + 1, rfl⟩,
            ((r - (N : ℤ)) : ℝ) * (p : ℝ) + y,
            ⟨r - (N : ℤ), ⟨by omega, by omega⟩, y, hy, by push_cast; ring⟩,
            by simp only [vadd_eq_add, Nat.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast]
               nlinarith [hcast]⟩
    rw [hunion]; exact hcover.symm

private def blockShiftFinset (p n : ℕ) : Finset ℝ :=
  (symmIntervalFinset n).image fun l : ℤ ↦ (l : ℝ) * (p : ℝ)

private lemma restrict_approxDomain_eq_conv {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {p : ℕ} (hp : 2 ≤ p)
    (n : ℕ) :
    volume.restrict (approxDomain Ω p n) =
      (volume.restrict (periodSlice Ω p)) ∗ diracComb (blockShiftFinset p n : Set ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hinj : Function.Injective fun l : ℤ ↦ (l : ℝ) * (p : ℝ) := fun _ _ h ↦
    Int.cast_injective (mul_right_cancel₀ hp0 h)
  have hfin₀ : IsFiniteMeasure (volume.restrict (periodSlice Ω p)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (periodSlice_subset_Ico Ω p)).trans_lt
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)⟩
  have hfin_ν : IsFiniteMeasure (diracComb (blockShiftFinset p n : Set ℝ)) := by
    rw [diracComb_finset_eq_sum_dirac]; infer_instance
  ext B hB
  rw [Measure.restrict_apply hB, Measure.conv]
  change volume (B ∩ approxDomain Ω p n) =
    (Measure.map (Prod.fst + Prod.snd)
      ((volume.restrict (periodSlice Ω p)).prod (diracComb (blockShiftFinset p n : Set ℝ)))) B
  have hpreB : MeasurableSet ((Prod.fst + Prod.snd : ℝ × ℝ → ℝ) ⁻¹' B) :=
    hB.preimage (measurable_fst.add measurable_snd)
  rw [Measure.map_apply (measurable_fst.add measurable_snd) hB, ← lintegral_indicator_one hpreB,
    lintegral_prod (fun z : ℝ × ℝ ↦ ((Prod.fst + Prod.snd : ℝ × ℝ → ℝ) ⁻¹' B).indicator
      (1 : ℝ × ℝ → ℝ≥0∞) z) (measurable_const.indicator hpreB).aemeasurable]
  have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, B.indicator 1 (x + y) ∂diracComb (blockShiftFinset p n : Set ℝ) =
      ∑ l ∈ symmIntervalFinset n, B.indicator 1 (x + (l : ℝ) * (p : ℝ)) := fun x ↦ by
    rw [lintegral_diracComb, tsum_fintype]
    change ∑ b : blockShiftFinset p n, B.indicator 1 (x + (b : ℝ)) = _
    rw [Finset.sum_coe_sort (blockShiftFinset p n) (fun a ↦ B.indicator 1 (x + a)),
      blockShiftFinset, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  have hpre_ind : ∀ x y : ℝ,
      ((Prod.fst + Prod.snd : ℝ × ℝ → ℝ) ⁻¹' B).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) =
        B.indicator 1 (x + y) := fun x y ↦ by by_cases h : x + y ∈ B <;> simp [h]
  simp_rw [hpre_ind, hinner]
  rw [lintegral_finsetSum (symmIntervalFinset n)
    (f := fun l x ↦ B.indicator 1 (x + (l : ℝ) * (p : ℝ)))
    fun l _ ↦ (measurable_const.indicator hB).comp (measurable_add_const _)]
  have hterm : ∀ l ∈ symmIntervalFinset n,
      ∫⁻ x in periodSlice Ω p, B.indicator 1 (x + (l : ℝ) * (p : ℝ)) =
        volume ((((l : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p) ∩ B) := fun l _ ↦ by
    have hind : (fun x : ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (x + (l : ℝ) * (p : ℝ))) =
        ((fun x : ℝ ↦ x + (l : ℝ) * (p : ℝ)) ⁻¹' B).indicator 1 :=
      funext fun x ↦ by by_cases hx : x + (l : ℝ) * (p : ℝ) ∈ B <;> simp [hx]
    have hpre : ((fun x : ℝ ↦ x + (l : ℝ) * (p : ℝ)) ⁻¹' B) ∩ periodSlice Ω p =
        (fun x : ℝ ↦ x + (l : ℝ) * (p : ℝ)) ⁻¹'
          ((((l : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p) ∩ B) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add, neg_add_eq_sub, add_sub_cancel_right]; tauto
    have hmeas_pre := hB.preimage (measurable_add_const ((l : ℝ) * (p : ℝ)))
    rw [hind, lintegral_indicator_one hmeas_pre, Measure.restrict_apply hmeas_pre, hpre,
      ← (measurePreserving_add_right volume ((l : ℝ) * (p : ℝ))).measure_preimage
        (((measurableSet_periodSlice hΩ p).const_vadd _).inter hB).nullMeasurableSet]
  rw [Finset.sum_congr rfl hterm]
  have hdisj : (symmIntervalFinset n : Set ℤ).PairwiseDisjoint
      fun l : ℤ ↦ (((l : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p) ∩ B := fun _ _ _ _ hne ↦
    (vadd_periodSlice_disjoint (by omega) hne).mono inter_subset_left inter_subset_left
  rw [← measure_biUnion_finset hdisj fun _ _ ↦
    ((measurableSet_periodSlice hΩ p).const_vadd _).inter hB, approxDomain_def, inter_comm B,
    iUnion₂_inter]

private lemma genFourierMeasure_blockComb_apply (p n : ℕ) (hp : 2 ≤ p) (ξ : ℝ) :
    genFourierMeasure (diracComb (blockShiftFinset p n : Set ℝ)) ξ =
      ∑ l ∈ symmIntervalFinset n, genPosExpChar (-ξ) ((l : ℝ) * (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hinj : Function.Injective fun l : ℤ ↦ (l : ℝ) * (p : ℝ) := fun _ _ h ↦
    Int.cast_injective (mul_right_cancel₀ hp0 h)
  have hsum : diracComb (blockShiftFinset p n : Set ℝ) =
      ∑ x ∈ blockShiftFinset p n, (1 : ℝ≥0∞) • Measure.dirac x := by
    rw [diracComb_finset_eq_sum_dirac]; simp
  rw [hsum, genFourierMeasure_finset_sum_dirac (blockShiftFinset p n) (fun _ : ℝ ↦ (1 : ℝ≥0∞))
    (fun _ _ ↦ ENNReal.one_ne_top) (fun x : ℝ ↦ x) ξ]
  simp only [ENNReal.toReal_one, Complex.ofReal_one, one_mul, blockShiftFinset]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

private lemma genFourierMeasure_blockComb_add_int (p n : ℕ) (hp : 2 ≤ p) (ξ : ℝ) (k : ℤ) :
    genFourierMeasure (diracComb (blockShiftFinset p n : Set ℝ)) (ξ + (k : ℝ)) =
      genFourierMeasure (diracComb (blockShiftFinset p n : Set ℝ)) ξ := by
  rw [genFourierMeasure_blockComb_apply p n hp, genFourierMeasure_blockComb_apply p n hp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [neg_add, genPosExpChar_add_left]
  simp_rw [genPosExpChar_def, RCLike.inner_apply, conj_trivial]
  rw [show (2 * Real.pi * Complex.I) * ((((l : ℝ) * (p : ℝ)) * (-(k : ℝ)) : ℝ) : ℂ) =
      ((-k * l * (p : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_symmIntervalFinset_zpow (n : ℕ) {u : ℂ} (hu : u ≠ 0) :
    ∑ l ∈ symmIntervalFinset n, u ^ l = u ^ (-(n : ℤ)) * ∑ r ∈ Finset.range (2 * n + 1), u ^ r := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun (l : ℤ) _ ↦ (l + (n : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro l hl; rw [mem_symmIntervalFinset_iff] at hl; rw [Finset.mem_range]; omega
  · intro l₁ hl₁ l₂ hl₂ heq; rw [mem_symmIntervalFinset_iff] at hl₁ hl₂; omega
  · intro r hr; rw [Finset.mem_range] at hr
    exact ⟨(r : ℤ) - (n : ℤ), mem_symmIntervalFinset_iff.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro l hl; rw [mem_symmIntervalFinset_iff] at hl
    have hcast : (((l + (n : ℤ)).toNat : ℕ) : ℤ) = l + (n : ℤ) := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, hcast, ← zpow_add₀ hu]; congr 1; ring

private lemma sum_norm_genFourierMeasure_blockComb_sq (p n : ℕ) (hp : 2 ≤ p) (t : ℝ) :
    ∑ j ∈ symmIntervalFinset n,
      ‖genFourierMeasure (diracComb (blockShiftFinset p n : Set ℝ))
        (t + (j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)))‖ ^ 2 =
      (2 * (n : ℝ) + 1) ^ 2 := by
  let N : ℕ := 2 * n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hN_cast : (N : ℝ) = 2 * (n : ℝ) + 1 := by simp [N]
  rw [← hN_cast]
  let z : ℤ → ℂ := fun j ↦ genPosExpChar (-(t + (j : ℝ) / ((p : ℝ) * (N : ℝ)))) (p : ℝ)
  have hz_ne : ∀ j : ℤ, z j ≠ 0 := fun j ↦ genPosExpChar_ne_zero _ _
  have hz_pow : ∀ (j l : ℤ), genPosExpChar (-(t + (j : ℝ) / ((p : ℝ) * (N : ℝ))))
      ((l : ℝ) * (p : ℝ)) = z j ^ l := fun j l ↦ by
    dsimp only [z]; rw [genPosExpChar_def, genPosExpChar_def, ← Complex.exp_int_mul]
    congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  have hnorm_j : ∀ j : ℤ,
      ‖genFourierMeasure (diracComb (blockShiftFinset p n : Set ℝ))
        (t + (j : ℝ) / ((p : ℝ) * (N : ℝ)))‖ ^ 2 =
        (∑ r₁ ∈ Finset.range N, ∑ r₂ ∈ Finset.range N, z j ^ ((r₁ : ℤ) - (r₂ : ℤ))).re := fun j ↦ by
    rw [genFourierMeasure_blockComb_apply p n hp]; simp_rw [hz_pow j]
    rw [sum_symmIntervalFinset_zpow n (hz_ne j), norm_mul, norm_zpow, norm_genPosExpChar,
      one_zpow, one_mul, ← Complex.normSq_eq_norm_sq,
      show Complex.normSq (∑ r ∈ Finset.range N, z j ^ r) =
        ((∑ r ∈ Finset.range N, z j ^ r) *
          starRingEnd ℂ (∑ r ∈ Finset.range N, z j ^ r)).re by
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring,
      Finset.sum_mul]
    simp_rw [map_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    congr 1
    have hconj : starRingEnd ℂ (z j ^ r₂) = (z j) ^ (-(r₂ : ℤ)) := by
      have hz_inv : star (z j) = (z j)⁻¹ := by
        rw [star_genPosExpChar, neg_neg]
        refine eq_inv_of_mul_eq_one_left ?_
        dsimp only [z]; rw [genPosExpChar_def, genPosExpChar_def, ← Complex.exp_add]
        convert Complex.exp_zero using 2
        simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
      have hpow_inv : (z j)⁻¹ ^ (r₂ : ℤ) = (z j) ^ (-(r₂ : ℤ)) := by
        rw [zpow_neg]; refine eq_inv_of_mul_eq_one_right ?_
        rw [← mul_zpow, mul_inv_cancel₀ (hz_ne j), one_zpow]
      rw [map_pow, ← Complex.star_def, hz_inv, ← zpow_natCast, hpow_inv]
    rw [hconj, ← zpow_natCast, ← zpow_add₀ (hz_ne j), sub_eq_add_neg]
  simp_rw [hnorm_j]; rw [← Complex.re_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := symmIntervalFinset n)]
  have horth : ∀ r₁ ∈ Finset.range N, ∀ r₂ ∈ Finset.range N,
      (∑ j ∈ symmIntervalFinset n, z j ^ ((r₁ : ℤ) - (r₂ : ℤ))).re =
        if r₁ = r₂ then (N : ℝ) else 0 := by
    intro r₁ hr₁ r₂ hr₂; rw [Finset.mem_range] at hr₁ hr₂
    rcases eq_or_ne r₁ r₂ with rfl | hne
    · simp [card_symmIntervalFinset, N]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      let d : ℤ := (r₁ : ℤ) - (r₂ : ℤ)
      let w : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((d : ℝ) / (N : ℝ)))
      change (∑ j ∈ symmIntervalFinset n, z j ^ d).re = 0
      have hfactor : ∀ j : ℤ, z j ^ d = (genPosExpChar (-t) (p : ℝ)) ^ d * w ^ j := fun j ↦ by
        have h1 : z j = genPosExpChar (-t) (p : ℝ) *
            Complex.exp (-(2 * Real.pi * Complex.I) * ((j : ℝ) / (N : ℝ))) := by
          dsimp only [z]; rw [neg_add, genPosExpChar_add_left]; congr 1
          rw [genPosExpChar_def]; congr 1
          simp only [RCLike.inner_apply, conj_trivial]
          rw [mul_neg, ← mul_div_assoc, mul_div_mul_left _ _ hp_pos.ne']
          push_cast; ring
        have h2 : Complex.exp (-(2 * Real.pi * Complex.I) * ((j : ℝ) / (N : ℝ))) ^ d = w ^ j := by
          dsimp only [w]; rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
          congr 1; push_cast; ring
        rw [h1, mul_zpow, h2]
      simp_rw [hfactor]; rw [← Finset.mul_sum]
      have hw1 : w ≠ 1 := by
        intro hw_eq; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hw_eq
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk' : -(d : ℝ) / (N : ℝ) = (k : ℝ) := by
          have hmul : (-(d : ℝ) / (N : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
              (k : ℂ) * (2 * Real.pi * Complex.I) := by convert hk using 1; push_cast; ring
          exact_mod_cast mul_right_cancel₀ hpi hmul
        have hd_eq : -d = k * (N : ℤ) := by exact_mod_cast (div_eq_iff hN_pos.ne').mp hk'
        dsimp only [d, N] at hd_eq hr₁ hr₂; push_cast at hd_eq
        rcases lt_trichotomy k 0 with hk | rfl | hk <;> [nlinarith; omega; nlinarith]
      have hwN : w ^ N = 1 := by
        dsimp only [w]; rw [← Complex.exp_nat_mul, show (N : ℂ) * (-(2 * Real.pi * Complex.I) *
          ((d : ℝ) / (N : ℝ))) = ((-d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          have hNC : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; rw [mul_left_comm, mul_div_cancel₀ _ hNC]; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-d)
      have hgeom := geom_sum_mul w N
      rw [hwN, sub_self] at hgeom
      have hzero : ∑ r ∈ Finset.range N, w ^ r = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw1)
      rw [sum_symmIntervalFinset_zpow n (Complex.exp_ne_zero _), hzero, mul_zero, mul_zero,
        Complex.zero_re]
  rw [Complex.re_sum]; simp_rw [Complex.re_sum (s := Finset.range N)]
  rw [Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ horth r₁ hr₁ r₂ hr₂]
  have hrow : ∀ r₁ ∈ Finset.range N,
      (∑ r₂ ∈ Finset.range N, if r₁ = r₂ then (N : ℝ) else 0) = (N : ℝ) := fun r₁ hr₁ ↦ by
    rw [Finset.sum_ite_eq (Finset.range N) r₁ (fun _ ↦ (N : ℝ)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hr₁ h)]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]

/-- Generalized **Proposition 2.6(iii)**: for any measurable `Ω` whose slice `Ω₀ = Ω ∩ [0, p)`
tiles `ℝ` by `ℤ` (`2 ≤ p`), `Ω_n` has spectrum `Λ_n = (p(2n + 1))⁻¹ {-n, ..., n} + ℤ`. -/
theorem approxDomain_hasSetSpectrum {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {p : ℕ} (hp : 2 ≤ p)
    (hslice : TilesSpaceBy (periodSlice Ω p) (Set.range (Int.cast : ℤ → ℝ))) (n : ℕ) :
    HasSetSpectrum (approxDomain Ω p n) (approxSpectrum p n) := by
  let N : ℕ := 2 * n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hN_cast : (N : ℝ) = 2 * (n : ℝ) + 1 := by simp [N]
  have hvol₀ : volume (periodSlice Ω p) = 1 := volume_eq_one_of_tilesSpaceBy_int hslice
  have hvol_n : volume (approxDomain Ω p n) = (N : ℕ) := by
    have hdisj : (symmIntervalFinset n : Set ℤ).PairwiseDisjoint
        fun l : ℤ ↦ ((l : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p := fun _ _ _ _ hne ↦
      vadd_periodSlice_disjoint (by omega) hne
    rw [approxDomain_def, measure_biUnion_finset hdisj fun _ _ ↦
      (measurableSet_periodSlice hΩ p).const_vadd _]
    simp_rw [measure_vadd, hvol₀]
    rw [Finset.sum_const, card_symmIntervalFinset, nsmul_eq_mul, mul_one]
  have hpos_n : 0 < volume (approxDomain Ω p n) := by rw [hvol_n]; exact Nat.cast_pos.mpr (by omega)
  have hlt_n : volume (approxDomain Ω p n) < ⊤ := by rw [hvol_n]; exact ENNReal.natCast_lt_top N
  have hfin_n : IsFiniteMeasure (volume.restrict (approxDomain Ω p n)) := ⟨by simpa using hlt_n⟩
  have hne_n : (volume.restrict (approxDomain Ω p n) : Measure ℝ) ≠ 0 := by
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]; exact hpos_n.ne'
  rw [hasSetSpectrum_iff, and_iff_right (measurableSet_approxDomain hΩ p n), and_iff_right hpos_n,
    and_iff_right hlt_n, lemma_2_7 hne_n]
  intro t
  rw [show (volume.restrict (approxDomain Ω p n)).real Set.univ = (N : ℝ) by
    rw [Measure.real_def, Measure.restrict_apply_univ, hvol_n]; simp]
  let freq : ℤ → ℝ := fun j ↦ t + (j : ℝ) / ((p : ℝ) * (N : ℝ))
  let specMap : symmIntervalFinset n × ℤ → ℝ :=
    fun jk ↦ (jk.1.1 : ℝ) / ((p : ℝ) * (N : ℝ)) + (jk.2 : ℝ)
  have hinj : Function.Injective specMap := by
    rintro ⟨⟨j₁, hj₁⟩, k₁⟩ ⟨⟨j₂, hj₂⟩, k₂⟩ heq
    simp only [specMap] at heq; rw [mem_symmIntervalFinset_iff] at hj₁ hj₂
    have hpN : (p : ℝ) * (N : ℝ) ≠ 0 := by positivity
    have hmul : (j₁ : ℝ) + (k₁ : ℝ) * ((p : ℝ) * (N : ℝ)) =
        (j₂ : ℝ) + (k₂ : ℝ) * ((p : ℝ) * (N : ℝ)) := by
      have h1 := congrArg (fun x : ℝ ↦ x * ((p : ℝ) * (N : ℝ))) heq
      field_simp at h1; linarith
    have hint : j₁ + k₁ * ((p : ℤ) * (N : ℤ)) = j₂ + k₂ * ((p : ℤ) * (N : ℤ)) := by
      exact_mod_cast hmul
    have hpN_ge : (N : ℤ) ≤ (p : ℤ) * (N : ℤ) := by nlinarith
    have hk_eq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exfalso; have h1 : (1 : ℤ) ≤ k₂ - k₁ := by omega
        have h2 : (p : ℤ) * (N : ℤ) ≤ (k₂ - k₁) * ((p : ℤ) * (N : ℤ)) := by nlinarith
        have h3 : j₁ - j₂ = (k₂ - k₁) * ((p : ℤ) * (N : ℤ)) := by linarith
        omega
      · rfl
      · exfalso; have h1 : (1 : ℤ) ≤ k₁ - k₂ := by omega
        have h2 : (p : ℤ) * (N : ℤ) ≤ (k₁ - k₂) * ((p : ℤ) * (N : ℤ)) := by nlinarith
        have h3 : j₂ - j₁ = (k₁ - k₂) * ((p : ℤ) * (N : ℤ)) := by linarith
        omega
    exact Prod.ext (Subtype.ext (by rw [hk_eq] at hint; linarith)) hk_eq
  have hrange : Set.range specMap = approxSpectrum p n := by
    ext ξ; simp only [mem_range, Prod.exists, Subtype.exists, specMap, mem_approxSpectrum_iff,
      hN_cast]
    exact ⟨fun ⟨j, hj, k, h⟩ ↦ ⟨j, hj, k, h.symm⟩, fun ⟨j, hj, k, h⟩ ↦ ⟨j, hj, k, h.symm⟩⟩
  let eSpec : symmIntervalFinset n × ℤ ≃ approxSpectrum p n :=
    (Equiv.ofInjective specMap hinj).trans (Equiv.subtypeEquivRight fun x ↦ by rw [← hrange])
  rw [← eSpec.tsum_eq]
  let μ₀ := volume.restrict (periodSlice Ω p)
  have hfin₀ : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, hvol₀]; exact ENNReal.one_lt_top⟩
  have hne₀ : μ₀ ≠ 0 := by
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ, hvol₀]; exact one_ne_zero
  let ν : Measure ℝ := diracComb (blockShiftFinset p n : Set ℝ)
  have hfin_ν : IsFiniteMeasure ν := by
    dsimp [ν]; rw [diracComb_finset_eq_sum_dirac]; infer_instance
  have hconv := restrict_approxDomain_eq_conv hΩ hp n
  have hspec₀ := (lemma_2_7 hne₀ _).mp
    (unit_lattice_spectrum_of_tilesSpaceBy hslice).hasMeasureSpectrum
  let eZ : ℤ ≃ Set.range (Int.cast : ℤ → ℝ) := Equiv.ofInjective _ Int.cast_injective
  let term : symmIntervalFinset n → ℤ → ℝ := fun j k ↦
    ‖genFourierMeasure ν (freq j.1)‖ ^ 2 * ‖genFourierMeasure μ₀ (freq j.1 + (eZ k).1)‖ ^ 2
  have hterm_jk : ∀ jk : symmIntervalFinset n × ℤ,
      ‖genFourierMeasure (volume.restrict (approxDomain Ω p n)) (t + (eSpec jk).1)‖ ^ 2 =
        Function.uncurry term jk := by
    rintro ⟨j, k⟩
    change ‖genFourierMeasure (volume.restrict (approxDomain Ω p n))
      (t + ((j.1 : ℝ) / ((p : ℝ) * (N : ℝ)) + (k : ℝ)))‖ ^ 2 = _
    rw [hconv, genFourierMeasure_conv, norm_mul, mul_pow, mul_comm]
    congr 1
    · rw [← add_assoc, genFourierMeasure_blockComb_add_int p n hp _ k]
    · congr 1
      change ‖genFourierMeasure μ₀ (t + ((j.1 : ℝ) / ((p : ℝ) * (N : ℝ)) + (k : ℝ)))‖ =
        ‖genFourierMeasure μ₀ (t + (j.1 : ℝ) / ((p : ℝ) * (N : ℝ)) + (k : ℝ))‖
      ring_nf
  simp_rw [hterm_jk]
  have hsum_k : ∀ j : symmIntervalFinset n,
      ∑' k : ℤ, ‖genFourierMeasure μ₀ (freq j.1 + (eZ k).1)‖ ^ 2 = 1 := fun j ↦ by
    rw [eZ.tsum_eq fun l : Set.range (Int.cast : ℤ → ℝ) ↦
      ‖genFourierMeasure μ₀ (freq j.1 + l.1)‖ ^ 2, hspec₀,
      show μ₀.real Set.univ = 1 by
        rw [Measure.real_def, Measure.restrict_apply_univ, hvol₀, ENNReal.toReal_one], one_pow]
  have htsum_j : ∀ j : symmIntervalFinset n,
      ∑' k : ℤ, term j k = ‖genFourierMeasure ν (freq j.1)‖ ^ 2 := fun j ↦ by
    dsimp only [term]; rw [tsum_mul_left, hsum_k j, mul_one]
  have hsumm_jk : Summable (Function.uncurry term) := by
    refine (summable_prod_of_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)).mpr ⟨fun j ↦ ?_, ?_⟩
    · have hs : Summable fun k : ℤ ↦ ‖genFourierMeasure μ₀ (freq j.1 + (eZ k).1)‖ ^ 2 := by
        by_contra hns
        have h0 := tsum_eq_zero_of_not_summable hns
        rw [hsum_k j] at h0; exact one_ne_zero h0
      exact hs.mul_left (‖genFourierMeasure ν (freq j.1)‖ ^ 2)
    · dsimp only [Function.uncurry, term]; simp_rw [tsum_mul_left, hsum_k, mul_one]
      exact (Finset.finite_toSet (symmIntervalFinset n)).summable
        (fun j : ℤ ↦ ‖genFourierMeasure ν (freq j)‖ ^ 2)
  rw [hsumm_jk.tsum_prod' fun j ↦ hsumm_jk.prod_factor j]
  dsimp only [Function.uncurry, term]; simp_rw [tsum_mul_left, hsum_k, mul_one]
  rw [tsum_fintype, Finset.sum_coe_sort (symmIntervalFinset n)
    (fun j : ℤ ↦ ‖genFourierMeasure ν (freq j)‖ ^ 2)]
  dsimp only [ν, freq]; rw [hN_cast]
  exact sum_norm_genFourierMeasure_blockComb_sq p n hp t

/-- **Proposition 2.6(i)**: For an open set `Ω ⊆ ℝ` tiling `ℝ` by `{0, ..., p - 1}` (`2 ≤ p`),
`Ω_n` is increasing in `n` and `⋃ n : ℕ, Ω_n =ᵐ[volume] Ω`. -/
theorem prop_2_6_i {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) :
    Monotone (approxDomain Ω p) ∧ (⋃ n : ℕ, approxDomain Ω p n) =ᵐ[volume] Ω :=
  ⟨approxDomain_monotone Ω p, approxDomain_iUnion_ae_eq (prop_2_5_ii hopen hp htile).2⟩

/-- **Proposition 2.6(ii)**: For an open set `Ω ⊆ ℝ` tiling `ℝ` by `{0, ..., p - 1}` (`2 ≤ p`),
`Ω_n` tiles `Ω` by `p(2n + 1)ℤ`. -/
theorem prop_2_6_ii {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) (n : ℕ) :
    TilesBy (approxDomain Ω p n) Ω (periodLattice (p * (2 * n + 1))) :=
  approxDomain_tilesBy hopen.measurableSet hp (prop_2_5_ii hopen hp htile).2 n

/-- **Proposition 2.6(iii)**: For an open set `Ω ⊆ ℝ` tiling `ℝ` by `{0, ..., p - 1}` (`2 ≤ p`),
`Ω_n` has spectrum `Λ_n = (p(2n + 1))⁻¹ {-n, ..., n} + ℤ`. -/
theorem prop_2_6_iii {Ω : Set ℝ} (hopen : IsOpen Ω) {p : ℕ} (hp : 2 ≤ p)
    (htile : TilesSpaceBy Ω (digitSet p)) (n : ℕ) :
    HasSetSpectrum (approxDomain Ω p n) (approxSpectrum p n) :=
  approxDomain_hasSetSpectrum hopen.measurableSet hp (prop_2_5_iii_tiles hopen hp htile) n

end Papers.arxiv_2510_23754
