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

public import PaperLib.Analysis.Fourier.SpectralMeasure.PairMeasure
public import PaperLib.Analysis.Fourier.SpectralMeasure.PeriodicDistribution

/-!
# Definitions and Shared Notation for Unbounded Spectral Pairs in $\mathbb{R}$

Core definitions, geometric set constructions, spectral band measures, and literature bridges
for Chakraborty and Dutkay, *Some Plancherel identities for unbounded subsets of $\mathbb R$ in
duality* (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`).

## Main declarations

* `Papers.arxiv_2510_23754.expChar1D`, `Papers.arxiv_2510_23754.translateFun`,
  `Papers.arxiv_2510_23754.CongruentModPeriod`, `Papers.arxiv_2510_23754.periodizeFun`
* `Papers.arxiv_2510_23754.digitFinset`, `Papers.arxiv_2510_23754.digitSet`,
  `Papers.arxiv_2510_23754.periodLattice`, `Papers.arxiv_2510_23754.periodSlice`,
  `Papers.arxiv_2510_23754.symmIntervalFinset`, `Papers.arxiv_2510_23754.approxDomain`,
  `Papers.arxiv_2510_23754.approxSpectrum`
* `Papers.arxiv_2510_23754.dualBandSet`, `Papers.arxiv_2510_23754.dualBandMeasure`,
  `Papers.arxiv_2510_23754.periodShiftUnion`,
  `Papers.arxiv_2510_23754.periodCompletionResidue`,
  `Papers.arxiv_2510_23754.periodCompletion`
* `Papers.arxiv_2510_23754.fugledeConjecture`, `Papers.arxiv_2510_23754.fugledeConjecture_def`

## Source correspondence

* `Unbounded_revised_version.tex` (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`):
  * Theorem 1.1 (`\label{th2.1}`): `expChar1D`
  * Definition 1.2 (`\label{defsp}`), Conjecture 1.3 (`\label{conFu}`): `fugledeConjecture`
  * Theorem 1.8 (`\label{thm}`): `dualBandSet`, `dualBandMeasure`
  * Definition 2.1 (`\label{tile}`): `translateFun`
  * Definition 2.2 (`\label{congset}`): `CongruentModPeriod`
  * Definition 2.4 (`\label{sha}`): `periodizeFun`
  * Proposition 2.5 (`\label{pr1}`): `digitFinset`, `digitSet`, `periodLattice`, `periodSlice`
  * Proposition 2.6 (`\label{pr2}`): `symmIntervalFinset`, `approxDomain`, `approxSpectrum`
  * Equation (2.7) (`\label{eq5.1}`), Lemma 2.13 (`\label{lem6}`), Lemma 2.14 (`\label{lem7}`):
    `periodShiftUnion`, `periodCompletionResidue`, `periodCompletion`
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2510_23754

/-! ### 1. Exponential characters, translations, congruence mod $p\mathbb{Z}$, and periodization -/

/-- One-dimensional exponential character `e_lam(x) = exp(2π i lam x)` on `ℝ`. -/
def expChar1D (lam x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * Complex.I) * (lam : ℂ) * (x : ℂ))

/-- Unfolding lemma for `expChar1D`. -/
theorem expChar1D_def (lam x : ℝ) :
    expChar1D lam x = Complex.exp ((2 * Real.pi * Complex.I) * (lam : ℂ) * (x : ℂ)) := by rfl

/-- Bridge between `expChar1D` and `MeasureTheory.genPosExpChar` on `ℝ`. -/
theorem expChar1D_eq_genPosExpChar (lam x : ℝ) :
    expChar1D lam x = genPosExpChar lam x := by
  rw [expChar1D_def, genPosExpChar_def, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  ring_nf

@[simp] theorem norm_expChar1D (lam x : ℝ) : ‖expChar1D lam x‖ = 1 := by
  rw [expChar1D_eq_genPosExpChar]; exact norm_genPosExpChar lam x

@[simp] theorem expChar1D_ne_zero (lam x : ℝ) : expChar1D lam x ≠ 0 := by
  rw [expChar1D_eq_genPosExpChar]; exact genPosExpChar_ne_zero lam x

@[simp] theorem expChar1D_zero_left (x : ℝ) : expChar1D 0 x = 1 := by
  rw [expChar1D_eq_genPosExpChar]; exact genPosExpChar_zero_left x

@[simp] theorem expChar1D_zero_right (lam : ℝ) : expChar1D lam 0 = 1 := by
  rw [expChar1D_eq_genPosExpChar]; exact genPosExpChar_zero_right lam

@[simp] theorem star_expChar1D (lam x : ℝ) : star (expChar1D lam x) = expChar1D (-lam) x := by
  rw [expChar1D_eq_genPosExpChar, expChar1D_eq_genPosExpChar]; exact star_genPosExpChar lam x

theorem expChar1D_add_left (lam₁ lam₂ x : ℝ) :
    expChar1D (lam₁ + lam₂) x = expChar1D lam₁ x * expChar1D lam₂ x := by
  simp only [expChar1D_eq_genPosExpChar]; exact genPosExpChar_add_left lam₁ lam₂ x

theorem expChar1D_add_right (lam x₁ x₂ : ℝ) :
    expChar1D lam (x₁ + x₂) = expChar1D lam x₁ * expChar1D lam x₂ := by
  simp only [expChar1D_eq_genPosExpChar]; exact genPosExpChar_add_right lam x₁ x₂

@[fun_prop] theorem continuous_expChar1D (lam : ℝ) : Continuous (expChar1D lam) := by
  have h : expChar1D lam = genPosExpChar lam := funext (expChar1D_eq_genPosExpChar lam)
  rw [h]; exact continuous_genPosExpChar lam

@[fun_prop] theorem measurable_expChar1D (lam : ℝ) : Measurable (expChar1D lam) :=
  (continuous_expChar1D lam).measurable

/-- Translation operator `(T_a f)(x) = f(x - a)` on functions `ℝ → ℂ`. -/
def translateFun (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f (x - a)

/-- Unfolding lemma for `translateFun`. -/
theorem translateFun_def (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : translateFun a f x = f (x - a) := by rfl

@[simp] theorem translateFun_apply (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    translateFun a f x = f (x - a) := by rfl

@[simp] theorem translateFun_zero (f : ℝ → ℂ) : translateFun 0 f = f := by
  ext x; simp

theorem translateFun_add (a b : ℝ) (f : ℝ → ℂ) :
    translateFun (a + b) f = translateFun a (translateFun b f) := by
  ext x; simp [sub_sub]

theorem translateFun_indicator (a : ℝ) (E : Set ℝ) :
    translateFun a (E.indicator (1 : ℝ → ℂ)) = (a +ᵥ E).indicator (1 : ℝ → ℂ) := by
  ext x; by_cases hx : x ∈ a +ᵥ E
  · have hx' : x - a ∈ E := by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, neg_add_eq_sub] using hx
    simp [hx, hx']
  · have hx' : x - a ∉ E := by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, neg_add_eq_sub] using hx
    simp [hx, hx']

/-- Two measurable subsets `E, F ⊆ ℝ` are **congruent modulo `pℤ`** if there exists a measurable
partition `{E_k : k ∈ ℤ}` of `E` up to Lebesgue measure zero such that `{p k + E_k : k ∈ ℤ}`
partitions `F` up to Lebesgue measure zero. -/
def CongruentModPeriod (p : ℕ) (E F : Set ℝ) : Prop :=
  MeasurableSet E ∧ MeasurableSet F ∧
    ∃ E_part : ℤ → Set ℝ,
      (∀ k : ℤ, MeasurableSet (E_part k)) ∧
      (∀ j k : ℤ, j ≠ k → volume (E_part j ∩ E_part k) = 0) ∧
      (⋃ k : ℤ, E_part k) =ᵐ[volume] E ∧
      (∀ j k : ℤ, j ≠ k →
        volume ((((p : ℝ) * (j : ℝ)) +ᵥ E_part j) ∩ (((p : ℝ) * (k : ℝ)) +ᵥ E_part k)) = 0) ∧
      (⋃ k : ℤ, ((p : ℝ) * (k : ℝ)) +ᵥ E_part k) =ᵐ[volume] F

/-- Unfolding lemma for `CongruentModPeriod`. -/
theorem congruentModPeriod_def (p : ℕ) (E F : Set ℝ) :
    CongruentModPeriod p E F = (MeasurableSet E ∧ MeasurableSet F ∧
      ∃ E_part : ℤ → Set ℝ,
        (∀ k : ℤ, MeasurableSet (E_part k)) ∧
        (∀ j k : ℤ, j ≠ k → volume (E_part j ∩ E_part k) = 0) ∧
        (⋃ k : ℤ, E_part k) =ᵐ[volume] E ∧
        (∀ j k : ℤ, j ≠ k →
          volume ((((p : ℝ) * (j : ℝ)) +ᵥ E_part j) ∩ (((p : ℝ) * (k : ℝ)) +ᵥ E_part k)) = 0) ∧
        (⋃ k : ℤ, ((p : ℝ) * (k : ℝ)) +ᵥ E_part k) =ᵐ[volume] F) := by rfl

/-- Sets congruent modulo `pℤ` have equal Lebesgue measure. -/
theorem CongruentModPeriod.volume_eq {p : ℕ} {E F : Set ℝ} (h : CongruentModPeriod p E F) :
    volume E = volume F := by
  rw [congruentModPeriod_def] at h
  rcases h with ⟨_, _, E_part, hmeas, hdisjE, hcovE, hdisjF, hcovF⟩
  have hdisjE' : Pairwise fun j k : ℤ ↦ AEDisjoint volume (E_part j) (E_part k) :=
    fun j k hne ↦ hdisjE j k hne
  have hdisjF' : Pairwise fun j k : ℤ ↦
      AEDisjoint volume (((p : ℝ) * (j : ℝ)) +ᵥ E_part j) (((p : ℝ) * (k : ℝ)) +ᵥ E_part k) :=
    fun j k hne ↦ hdisjF j k hne
  calc volume E = volume (⋃ k : ℤ, E_part k) := measure_congr hcovE.symm
    _ = ∑' k : ℤ, volume (E_part k) := measure_iUnion₀ hdisjE' fun k ↦ (hmeas k).nullMeasurableSet
    _ = ∑' k : ℤ, volume (((p : ℝ) * (k : ℝ)) +ᵥ E_part k) :=
        tsum_congr fun k ↦ (measure_vadd volume ((p : ℝ) * (k : ℝ)) (E_part k)).symm
    _ = volume (⋃ k : ℤ, ((p : ℝ) * (k : ℝ)) +ᵥ E_part k) :=
        (measure_iUnion₀ hdisjF' fun k ↦ ((hmeas k).const_vadd _).nullMeasurableSet).symm
    _ = volume F := measure_congr hcovF

/-- Unit-periodization `Per(f)(t) = ∑' k : ℤ, f (t + k)` of a function `f : ℝ → ℂ`. -/
def periodizeFun (f : ℝ → ℂ) (t : ℝ) : ℂ := ∑' k : ℤ, f (t + (k : ℝ))

/-- Unfolding lemma for `periodizeFun`. -/
theorem periodizeFun_def (f : ℝ → ℂ) (t : ℝ) :
    periodizeFun f t = ∑' k : ℤ, f (t + (k : ℝ)) := by rfl

@[simp] theorem periodizeFun_apply (f : ℝ → ℂ) (t : ℝ) :
    periodizeFun f t = ∑' k : ℤ, f (t + (k : ℝ)) := by rfl

/-- Unit-periodization is `1`-periodic. -/
theorem periodizeFun_add_one (f : ℝ → ℂ) (t : ℝ) :
    periodizeFun f (t + 1) = periodizeFun f t := by
  rw [periodizeFun_def, periodizeFun_def]
  have hshift : (fun k : ℤ ↦ f (t + 1 + (k : ℝ))) = fun k : ℤ ↦ f (t + ((k + 1 : ℤ) : ℝ)) := by
    ext k; push_cast; ring_nf
  rw [hshift]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ ↦ f (t + (k : ℝ)))

/-! ### 2. Digit sets, fundamental slices, and finite approximations -/

/-- The finite digit set `{0, 1, ..., p - 1}` in `ℝ` as a `Finset ℝ`. -/
def digitFinset (p : ℕ) : Finset ℝ :=
  (Finset.range p).image (Nat.cast : ℕ → ℝ)

/-- The finite digit set `{0, 1, ..., p - 1}` in `ℝ` as a `Set ℝ`. -/
def digitSet (p : ℕ) : Set ℝ := (digitFinset p : Set ℝ)

/-- Unfolding lemma for `digitFinset`. -/
theorem digitFinset_def (p : ℕ) :
    digitFinset p = (Finset.range p).image (Nat.cast : ℕ → ℝ) := by rfl

/-- Unfolding lemma for `digitSet`. -/
theorem digitSet_def (p : ℕ) : digitSet p = (digitFinset p : Set ℝ) := by rfl

@[simp] theorem mem_digitFinset_iff {p : ℕ} {x : ℝ} :
    x ∈ digitFinset p ↔ ∃ j < p, (j : ℝ) = x := by
  simp [digitFinset_def]

@[simp] theorem mem_digitSet_iff {p : ℕ} {x : ℝ} :
    x ∈ digitSet p ↔ ∃ j < p, (j : ℝ) = x := by
  simp [digitSet_def]

theorem zero_mem_digitSet {p : ℕ} (hp : 0 < p) : (0 : ℝ) ∈ digitSet p :=
  mem_digitSet_iff.mpr ⟨0, hp, Nat.cast_zero⟩

theorem card_digitFinset (p : ℕ) : (digitFinset p).card = p := by
  rw [digitFinset_def, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

theorem finite_digitSet (p : ℕ) : (digitSet p).Finite := by
  rw [digitSet_def]; exact (digitFinset p).finite_toSet

theorem countable_digitSet (p : ℕ) : (digitSet p).Countable :=
  (finite_digitSet p).countable

/-- The period lattice `pℤ = {k * p : k ∈ ℤ}` in `ℝ`. -/
def periodLattice (p : ℕ) : Set ℝ := Set.range fun k : ℤ ↦ (k : ℝ) * (p : ℝ)

@[simp] theorem mem_periodLattice_iff {p : ℕ} {x : ℝ} :
    x ∈ periodLattice p ↔ ∃ k : ℤ, (k : ℝ) * (p : ℝ) = x := by rfl

theorem countable_periodLattice (p : ℕ) : (periodLattice p).Countable := by
  rw [show periodLattice p = Set.range fun k : ℤ ↦ (k : ℝ) * (p : ℝ) by rfl]
  exact Set.countable_range _

/-- The fundamental period slice `Ω₀ = Ω ∩ [0, p)`. -/
def periodSlice (Ω : Set ℝ) (p : ℕ) : Set ℝ := Ω ∩ Set.Ico 0 (p : ℝ)

/-- Unfolding lemma for `periodSlice`. -/
theorem periodSlice_def (Ω : Set ℝ) (p : ℕ) : periodSlice Ω p = Ω ∩ Set.Ico 0 (p : ℝ) := by rfl

@[simp] theorem mem_periodSlice_iff {Ω : Set ℝ} {p : ℕ} {x : ℝ} :
    x ∈ periodSlice Ω p ↔ x ∈ Ω ∧ 0 ≤ x ∧ x < (p : ℝ) := by
  simp [periodSlice_def]

theorem periodSlice_subset (Ω : Set ℝ) (p : ℕ) : periodSlice Ω p ⊆ Ω := by
  rw [periodSlice_def]; exact Set.inter_subset_left

theorem periodSlice_subset_Ico (Ω : Set ℝ) (p : ℕ) : periodSlice Ω p ⊆ Set.Ico 0 (p : ℝ) := by
  rw [periodSlice_def]; exact Set.inter_subset_right

theorem measurableSet_periodSlice {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (p : ℕ) :
    MeasurableSet (periodSlice Ω p) := by
  rw [periodSlice_def]; exact hΩ.inter measurableSet_Ico

/-- The symmetric integer interval `L_n = {-n, -n + 1, ..., n - 1, n}`. -/
def symmIntervalFinset (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Unfolding lemma for `symmIntervalFinset`. -/
theorem symmIntervalFinset_def (n : ℕ) :
    symmIntervalFinset n = Finset.Icc (-(n : ℤ)) (n : ℤ) := by rfl

@[simp] theorem mem_symmIntervalFinset_iff {n : ℕ} {l : ℤ} :
    l ∈ symmIntervalFinset n ↔ -(n : ℤ) ≤ l ∧ l ≤ (n : ℤ) := by
  simp [symmIntervalFinset_def]

theorem zero_mem_symmIntervalFinset (n : ℕ) : (0 : ℤ) ∈ symmIntervalFinset n := by
  simp

theorem card_symmIntervalFinset (n : ℕ) : (symmIntervalFinset n).card = 2 * n + 1 := by
  rw [symmIntervalFinset_def, Int.card_Icc]
  omega

/-- The `n`-th finite-block approximation `Ω_n = ⋃_{l ∈ L_n} (l * p + Ω₀)` to `Ω`. -/
def approxDomain (Ω : Set ℝ) (p n : ℕ) : Set ℝ :=
  ⋃ l ∈ symmIntervalFinset n, ((l : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p

/-- Unfolding lemma for `approxDomain`. -/
theorem approxDomain_def (Ω : Set ℝ) (p n : ℕ) :
    approxDomain Ω p n =
      ⋃ l ∈ symmIntervalFinset n, ((l : ℝ) * (p : ℝ)) +ᵥ periodSlice Ω p := by rfl

theorem mem_approxDomain_iff {Ω : Set ℝ} {p n : ℕ} {x : ℝ} :
    x ∈ approxDomain Ω p n ↔
      ∃ l ∈ symmIntervalFinset n, ∃ y ∈ periodSlice Ω p, (l : ℝ) * (p : ℝ) + y = x := by
  simp [approxDomain_def, Set.mem_vadd_set]

theorem measurableSet_approxDomain {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (p n : ℕ) :
    MeasurableSet (approxDomain Ω p n) := by
  rw [approxDomain_def]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦ (measurableSet_periodSlice hΩ p).const_vadd _

theorem approxDomain_subset_Ico (Ω : Set ℝ) (p n : ℕ) :
    approxDomain Ω p n ⊆ Set.Ico (-(n : ℝ) * (p : ℝ)) (((n : ℝ) + 1) * (p : ℝ)) := by
  intro x hx
  obtain ⟨l, hl, y, hy, rfl⟩ := mem_approxDomain_iff.mp hx
  rw [mem_symmIntervalFinset_iff] at hl
  rw [mem_periodSlice_iff] at hy
  have hl1 : -(n : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.1
  have hl2 : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl.2
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

theorem volume_approxDomain_lt_top (Ω : Set ℝ) (p n : ℕ) :
    volume (approxDomain Ω p n) < ⊤ :=
  (measure_mono (approxDomain_subset_Ico Ω p n)).trans_lt
    (measure_Ico_lt_top.trans_eq (by simp))

/-- The candidate spectrum `Λ_n = {j / (p * (2n + 1)) + k : j ∈ L_n, k ∈ ℤ}` for `Ω_n`. -/
def approxSpectrum (p n : ℕ) : Set ℝ :=
  {ξ : ℝ | ∃ j ∈ symmIntervalFinset n, ∃ k : ℤ,
    ξ = (j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ)}

/-- Unfolding lemma for `approxSpectrum`. -/
theorem approxSpectrum_def (p n : ℕ) :
    approxSpectrum p n = {ξ : ℝ | ∃ j ∈ symmIntervalFinset n, ∃ k : ℤ,
      ξ = (j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ)} := by rfl

theorem mem_approxSpectrum_iff {p n : ℕ} {ξ : ℝ} :
    ξ ∈ approxSpectrum p n ↔ ∃ j ∈ symmIntervalFinset n, ∃ k : ℤ,
      ξ = (j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ) := by
  rw [approxSpectrum_def]; rfl

theorem countable_approxSpectrum (p n : ℕ) : (approxSpectrum p n).Countable := by
  have heq : approxSpectrum p n =
      ⋃ j ∈ symmIntervalFinset n, Set.range fun k : ℤ ↦
        (j : ℝ) / ((p : ℝ) * (2 * (n : ℝ) + 1)) + (k : ℝ) := by
    ext ξ; simp [mem_approxSpectrum_iff, eq_comm]
  rw [heq]
  exact (symmIntervalFinset n).countable_toSet.biUnion fun _ _ ↦ Set.countable_range _

/-! ### 3. Dual spectral band measure and period completion -/

/-- The dual spectral union `[-1/(2p), 1/(2p)] + ℤ` in `ℝ`. -/
def dualBandSet (p : ℕ) : Set ℝ :=
  ⋃ k : ℤ, (k : ℝ) +ᵥ Set.Icc (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ)))

/-- Unfolding lemma for `dualBandSet`. -/
theorem dualBandSet_def (p : ℕ) :
    dualBandSet p =
      ⋃ k : ℤ, (k : ℝ) +ᵥ Set.Icc (-(1 / (2 * (p : ℝ)))) (1 / (2 * (p : ℝ))) := by rfl

theorem mem_dualBandSet_iff {p : ℕ} {t : ℝ} :
    t ∈ dualBandSet p ↔
      ∃ k : ℤ, (k : ℝ) - 1 / (2 * (p : ℝ)) ≤ t ∧ t ≤ (k : ℝ) + 1 / (2 * (p : ℝ)) := by
  simp only [dualBandSet_def, Set.mem_iUnion, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub, Set.mem_Icc]
  exact exists_congr fun k ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem measurableSet_dualBandSet (p : ℕ) : MeasurableSet (dualBandSet p) := by
  rw [dualBandSet_def]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Icc.const_vadd _

/-- The dual spectral pair measure `μ = p * Leb_{[-1/(2p), 1/(2p)] + ℤ}` on `ℝ`. -/
def dualBandMeasure (p : ℕ) : Measure ℝ :=
  ENNReal.ofReal (p : ℝ) • (volume.restrict (dualBandSet p))

/-- Unfolding lemma for `dualBandMeasure`. -/
theorem dualBandMeasure_def (p : ℕ) :
    dualBandMeasure p = ENNReal.ofReal (p : ℝ) • (volume.restrict (dualBandSet p)) := by rfl

theorem dualBandMeasure_le_smul_volume (p : ℕ) :
    dualBandMeasure p ≤ ENNReal.ofReal (p : ℝ) • volume :=
  Measure.le_iff.mpr fun s _ ↦ by
    rw [dualBandMeasure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self

instance instIsLocallyFiniteMeasureDualBandMeasure (p : ℕ) :
    IsLocallyFiniteMeasure (dualBandMeasure p) := ⟨fun x ↦ by
  obtain ⟨U, hxU, hU⟩ := (inferInstance : IsLocallyFiniteMeasure (volume : Measure ℝ)).1 x
  refine ⟨U, hxU, ?_⟩
  rw [dualBandMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((Measure.restrict_le_self _).trans_lt hU)⟩

/-- The `pℤ`-periodic hull `Ω' = Ω + pℤ`. -/
def periodShiftUnion (Ω : Set ℝ) (p : ℕ) : Set ℝ :=
  ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ Ω

/-- Unfolding lemma for `periodShiftUnion`. -/
theorem periodShiftUnion_def (Ω : Set ℝ) (p : ℕ) :
    periodShiftUnion Ω p = ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ Ω := by rfl

theorem mem_periodShiftUnion_iff {Ω : Set ℝ} {p : ℕ} {x : ℝ} :
    x ∈ periodShiftUnion Ω p ↔ ∃ k : ℤ, ∃ y ∈ Ω, (k : ℝ) * (p : ℝ) + y = x := by
  simp [periodShiftUnion_def, Set.mem_vadd_set]

theorem subset_periodShiftUnion (Ω : Set ℝ) (p : ℕ) : Ω ⊆ periodShiftUnion Ω p := fun x hx ↦
  mem_periodShiftUnion_iff.mpr ⟨0, x, hx, by simp⟩

theorem isOpen_periodShiftUnion {Ω : Set ℝ} (hopen : IsOpen Ω) (p : ℕ) :
    IsOpen (periodShiftUnion Ω p) := by
  rw [periodShiftUnion_def]; exact isOpen_iUnion fun _ ↦ hopen.vadd _

/-- The complementary residue set `R = [0, 1) \ ((Ω₀' + ℤ) ∩ [0, 1))` where `Ω₀' = Ω' ∩ [0, p)`. -/
def periodCompletionResidue (Ω : Set ℝ) (p : ℕ) : Set ℝ :=
  Set.Ico (0 : ℝ) 1 \
    ((⋃ k : ℤ, (k : ℝ) +ᵥ periodSlice (periodShiftUnion Ω p) p) ∩ Set.Ico 0 1)

/-- Unfolding lemma for `periodCompletionResidue`. -/
theorem periodCompletionResidue_def (Ω : Set ℝ) (p : ℕ) :
    periodCompletionResidue Ω p =
      Set.Ico (0 : ℝ) 1 \
        ((⋃ k : ℤ, (k : ℝ) +ᵥ periodSlice (periodShiftUnion Ω p) p) ∩ Set.Ico 0 1) := by rfl

/-- The completed tiling set `Ω̃ = (Ω₀' ∪ R) + pℤ`. -/
def periodCompletion (Ω : Set ℝ) (p : ℕ) : Set ℝ :=
  ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ
    (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p)

/-- Unfolding lemma for `periodCompletion`. -/
theorem periodCompletion_def (Ω : Set ℝ) (p : ℕ) :
    periodCompletion Ω p =
      ⋃ k : ℤ, ((k : ℝ) * (p : ℝ)) +ᵥ
        (periodSlice (periodShiftUnion Ω p) p ∪ periodCompletionResidue Ω p) := by rfl

/-! ### 4. Introduction literature bridges -/

/-- Fuglede's conjecture in dimension `d` (Conjecture 1.3, `\label{conFu}`): a measurable subset
of `ℝ^d` of positive finite Lebesgue measure is a spectral set if and only if it is a
translational tile. -/
def fugledeConjecture (d : ℕ) : Prop := FugledeConjecture d

/-- Unfolding lemma for `fugledeConjecture`. -/
theorem fugledeConjecture_def (d : ℕ) : fugledeConjecture d = FugledeConjecture d := by rfl

end Papers.arxiv_2510_23754
