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
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Pointwise Set Equality Counterexamples for `arXiv:2510.23754v2`

Formal counterexamples demonstrating that the literal pointwise set inclusions and set equalities
stated in Proposition 2.5(i)--(ii) (`\label{pr1}`), Proposition 2.6(i) (`\label{pr2}`), and
Lemma 2.15 (`\label{lem8}`) of Chakraborty and Dutkay, *Some Plancherel identities for unbounded
subsets of $\mathbb R$ in duality* (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`), fail on
open sets in $\mathbb R$ unless understood up to Lebesgue null sets.

## Main declarations

* `Papers.arxiv_2510_23754.puncturedEvenIntervals`: the open set
  `Ω = (⋃ k : ℤ, (2k, 2k + 1)) \ {1 / 2}`.
* `Papers.arxiv_2510_23754.isOpen_puncturedEvenIntervals`: `Ω` is open in `ℝ`.
* `Papers.arxiv_2510_23754.tilesSpaceBy_puncturedEvenIntervals`: `Ω` tiles `ℝ` by `{0, 1}`.
* `Papers.arxiv_2510_23754.hasSpectralPairMeasure_puncturedEvenIntervals`:
  `(Ω, 2 Leb_{[-1/4, 1/4] + ℤ})` is a spectral pair.
* `Papers.arxiv_2510_23754.not_vadd_subset_puncturedEvenIntervals`: `2 + Ω ⊈ Ω`.
* `Papers.arxiv_2510_23754.puncturedEvenIntervals_ne_periodSlice_add`: `Ω ≠ Ω₀ + 2ℤ`.
* `Papers.arxiv_2510_23754.puncturedEvenIntervals_ne_iUnion_approxDomain`: `Ω ≠ ⋃ n, Ω_n`.
* `Papers.arxiv_2510_23754.puncturedEvenIntervals_ne_periodCompletion`: `Ω ≠ Ω̃`.

## Source correspondence

* `Unbounded_revised_version.tex` (`arXiv:2510.23754v2`, 2025, revised `2026-03-04`):
  * `\label{pr1}` (Proposition 2.5(i)--(ii)): `not_vadd_subset_puncturedEvenIntervals`,
    `puncturedEvenIntervals_ne_periodSlice_add`
  * `\label{pr2}` (Proposition 2.6(i)): `puncturedEvenIntervals_ne_iUnion_approxDomain`
  * `\label{lem8}` (Lemma 2.15): `puncturedEvenIntervals_ne_periodCompletion`

## Formalization notes

* In Proposition 2.5(i)--(ii) (`\label{pr1}`, `Unbounded_revised_version.tex`), the literal
  pointwise inclusion $\Omega + kp \subset \Omega$ for all $k \in \mathbb{Z}$ and literal set
  equality $\Omega = \Omega_0 + p\mathbb{Z}$ fail for $p = 2$ and the open set
  $\Omega = (\bigcup_{k \in \mathbb{Z}} (2k, 2k+1)) \setminus \{1/2\}$: $-3/2 \in \Omega$ while
  $-3/2 + 2 = 1/2 \notin \Omega$, and $5/2 \in \Omega \setminus (\Omega_0 + 2\mathbb{Z})$.
* In Proposition 2.6(i) (`\label{pr2}`, `Unbounded_revised_version.tex`), the literal pointwise
  union identity $\bigcup_{n \in \mathbb{N}} \Omega_n = \Omega$ fails for the same open set
  $\Omega$ with $p = 2$ since $\bigcup_{n \in \mathbb{N}} \Omega_n = \Omega_0 + 2\mathbb{Z}
  \ne \Omega$.
* In Lemma 2.15 (`\label{lem8}`, `Unbounded_revised_version.tex`), the literal set equality
  $\Omega = \tilde{\Omega} = (\Omega_0' \cup R) + p\mathbb{Z}$ fails for the same open set
  $\Omega$ with $p = 2$, as $1/2 \in \tilde{\Omega} \setminus \Omega$.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2510_23754

/-- The punctured open union of even unit intervals `Ω = (⋃ k : ℤ, (2k, 2k + 1)) \ {1 / 2}`. -/
def puncturedEvenIntervals : Set ℝ :=
  (⋃ k : ℤ, Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) \ ({1 / 2} : Set ℝ)

/-- Unfolding lemma for `puncturedEvenIntervals`. -/
theorem puncturedEvenIntervals_def :
    puncturedEvenIntervals =
      (⋃ k : ℤ, Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) \ ({1 / 2} : Set ℝ) := by rfl

private def evenHalfOpenIntervals : Set ℝ :=
  ⋃ k : ℤ, Set.Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 1)

private lemma measurableSet_evenHalfOpenIntervals : MeasurableSet evenHalfOpenIntervals :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

/-- The punctured open set `puncturedEvenIntervals` is open in `ℝ`. -/
theorem isOpen_puncturedEvenIntervals : IsOpen puncturedEvenIntervals :=
  (isOpen_iUnion fun _ ↦ isOpen_Ioo).sdiff isClosed_singleton

private lemma ae_eq_puncturedEvenIntervals :
    puncturedEvenIntervals =ᵐ[volume] evenHalfOpenIntervals := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun x hx ↦ ?_)
      ((Set.countable_singleton (1 / 2 : ℝ)).measure_zero volume),
    measure_mono_null (fun x hx ↦ ?_)
      (((Set.countable_singleton (1 / 2 : ℝ)).union
        (Set.countable_range fun k : ℤ ↦ 2 * (k : ℝ))).measure_zero volume)⟩
  · exfalso; apply hx.2
    obtain ⟨k, hk1, hk2⟩ := Set.mem_iUnion.mp hx.1.1
    exact Set.mem_iUnion.mpr ⟨k, hk1.le, hk2⟩
  · obtain ⟨k, hk1, hk2⟩ := Set.mem_iUnion.mp hx.1
    by_cases h12 : x = 1 / 2
    · exact Or.inl h12
    · refine Or.inr ⟨k, le_antisymm hk1 ?_⟩
      by_contra hgt; push Not at hgt
      exact hx.2 ⟨Set.mem_iUnion.mpr ⟨k, hgt, hk2⟩, fun hm ↦ h12 (Set.mem_singleton_iff.mp hm)⟩

private lemma tilesSpaceBy_evenHalfOpenIntervals :
    TilesSpaceBy evenHalfOpenIntervals (digitSet 2) := by
  rw [tilesSpaceBy_iff_sdiff_null]
  refine ⟨measurableSet_evenHalfOpenIntervals, countable_digitSet 2, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    have hempty : (t₁ +ᵥ evenHalfOpenIntervals) ∩ (t₂ +ᵥ evenHalfOpenIntervals) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_; rintro x ⟨hx₁, hx₂⟩
      obtain ⟨j₁, hj₁, rfl⟩ := mem_digitSet_iff.mp ht₁
      obtain ⟨j₂, hj₂, rfl⟩ := mem_digitSet_iff.mp ht₂
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hx₁ hx₂
      obtain ⟨k₁, hk₁1, hk₁2⟩ := Set.mem_iUnion.mp hx₁
      obtain ⟨k₂, hk₂1, hk₂2⟩ := Set.mem_iUnion.mp hx₂
      have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg Nat.cast h)
      have h1 : (2 * k₁ + (j₁ : ℤ) : ℝ) ≤ x := by push_cast; linarith
      have h2 : x < (2 * k₁ + (j₁ : ℤ) + 1 : ℝ) := by push_cast; linarith
      have h3 : (2 * k₂ + (j₂ : ℤ) : ℝ) ≤ x := by push_cast; linarith
      have h4 : x < (2 * k₂ + (j₂ : ℤ) + 1 : ℝ) := by push_cast; linarith
      have hlt1 : 2 * k₁ + (j₁ : ℤ) < 2 * k₂ + (j₂ : ℤ) + 1 := by exact_mod_cast h1.trans_lt h4
      have hlt2 : 2 * k₂ + (j₂ : ℤ) < 2 * k₁ + (j₁ : ℤ) + 1 := by exact_mod_cast h3.trans_lt h2
      omega
    rw [hempty, measure_empty]
  · suffices huniv : (⋃ t ∈ digitSet 2, t +ᵥ evenHalfOpenIntervals) = Set.univ by
      rw [huniv, Set.sdiff_self, measure_empty]
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let m : ℤ := ⌊x⌋; let k : ℤ := m / 2; let r : ℤ := m % 2
    have hm : 2 * k + r = m := by omega
    have hr0 : 0 ≤ r := Int.emod_nonneg m (by decide)
    have hr2 : r < 2 := Int.emod_lt_of_pos m (by decide)
    have hxlo : ((2 * k + r : ℤ) : ℝ) ≤ x := hm ▸ Int.floor_le x
    have hxhi : x < ((2 * k + r + 1 : ℤ) : ℝ) := by
      have h := Int.lt_floor_add_one x
      have hcast : ((m + 1 : ℤ) : ℝ) = ((2 * k + r + 1 : ℤ) : ℝ) := by
        exact_mod_cast congrArg (· + 1) hm.symm
      rw [← hcast]; push_cast at h ⊢; exact h
    refine ⟨(r.toNat : ℝ), mem_digitSet_iff.mpr ⟨r.toNat, by omega, rfl⟩, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    have hr_eq : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩ <;> (push_cast at hxlo hxhi; linarith)

/-- `puncturedEvenIntervals` tiles `ℝ` by `{0, 1}`. -/
theorem tilesSpaceBy_puncturedEvenIntervals :
    TilesSpaceBy puncturedEvenIntervals (digitSet 2) :=
  tilesSpaceBy_evenHalfOpenIntervals.congr_ae isOpen_puncturedEvenIntervals.measurableSet
    ae_eq_puncturedEvenIntervals.symm

/-! ### Spectral pair property for `evenHalfOpenIntervals` and `dualBandMeasure 2` -/

private def evenCellMode (j k : ℤ) (x : ℝ) : ℂ :=
  (Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1)).indicator
    (fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * y)) x

private def shiftedUnitChar (u : ℝ) (k : ℤ) (y : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) - u) * y)

private lemma norm_shiftedUnitChar (u : ℝ) (k : ℤ) (y : ℝ) : ‖shiftedUnitChar u k y‖ = 1 := by
  rw [shiftedUnitChar]
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((k : ℝ) - u) * y) using 2
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_intCast,
    Complex.ofReal_ofNat]; ring

private lemma enorm_cexp_real_I (r : ℝ) : ‖Complex.exp ((r : ℂ) * Complex.I)‖ₑ = 1 := by
  simp

private lemma memLp_shiftedUnitChar (u : ℝ) (k : ℤ) :
    MemLp (shiftedUnitChar u k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact MemLp.of_bound (by unfold shiftedUnitChar; fun_prop) 1
    (ae_of_all _ fun y ↦ (norm_shiftedUnitChar u k y).le)

private lemma integrable_evenCellMode (j k : ℤ) : Integrable (evenCellMode j k) volume := by
  rw [show evenCellMode j k = (Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1)).indicator
      (fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * y)) from rfl,
    integrable_indicator_iff measurableSet_Ico]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self

private lemma memLp_evenCellMode (j k : ℤ) : MemLp (evenCellMode j k) 2 volume := by
  rw [show evenCellMode j k = (Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1)).indicator
      (fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * y)) from rfl,
    memLp_indicator_iff_restrict measurableSet_Ico.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1))) := ⟨by simp⟩
  exact MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
    rw [show 2 * Real.pi * Complex.I * (k : ℝ) * (x : ℂ) =
        (((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I])

private lemma indicator_evenHalfOpen_evenCellMode (j k : ℤ) :
    evenHalfOpenIntervals.indicator (evenCellMode j k) = evenCellMode j k := by
  ext x; by_cases hx : x ∈ Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1)
  · have hxE : x ∈ evenHalfOpenIntervals := Set.mem_iUnion.mpr ⟨j, hx⟩
    simp [evenCellMode, hx, hxE]
  · simp [evenCellMode, hx]

private lemma fourier_evenCellMode_add_int (j k m : ℤ) (u : ℝ) :
    𝓕 (evenCellMode j k) (u + (m : ℝ)) =
      Complex.exp (-(4 * Real.pi * Complex.I * (u : ℂ) * (j : ℂ))) *
        𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ) := by
  rw [← fourier_indicator_Ico_eq_fourier_indicator_Icc]
  have h1 : 𝓕 (evenCellMode j k) (u + (m : ℝ)) =
      ∫ x in Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1),
        Complex.exp (-(2 * Real.pi * Complex.I) * ((u + (m : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (x : ℂ)) := by
    rw [Real.fourier_eq', ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1)
    · simp only [Set.indicator_of_mem hx, evenCellMode, RCLike.inner_apply, conj_trivial,
        smul_eq_mul]
      congr 2; push_cast; ring
    · simp [evenCellMode, hx]
  have h2 : 𝓕 ((Set.Ico (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ) =
      ∫ y in Set.Ico (0 : ℝ) 1, Complex.exp (-(2 * Real.pi * Complex.I) * ((m : ℝ) : ℂ) *
        (y : ℂ)) * shiftedUnitChar u k y := by
    rw [Real.fourier_eq', ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Set.Ico (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hy, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      congr 2; push_cast; ring
    · simp [Set.indicator_of_notMem hy]
  rw [h1, h2]
  have hmp := measurePreserving_add_right volume (2 * (j : ℝ))
  have hpre : (fun y : ℝ ↦ y + 2 * (j : ℝ)) ⁻¹' Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1) =
      Set.Ico (0 : ℝ) 1 := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hshift := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (2 * (j : ℝ)))
    (fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I) * ((u + (m : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * (x : ℂ)))
    (Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1))
  rw [hpre] at hshift
  rw [← hshift, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun y _ ↦ ?_
  have hphase : Complex.exp (((2 * (k - m) * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (2 * (k - m) * j)
  rw [← mul_one (Complex.exp (-(4 * Real.pi * Complex.I * (u : ℂ) * (j : ℂ))) *
    (Complex.exp (-(2 * Real.pi * Complex.I) * ((m : ℝ) : ℂ) * (y : ℂ)) *
      shiftedUnitChar u k y)), ← hphase]
  unfold shiftedUnitChar
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma integral_Icc_cexp_eq_zero {a b : ℝ} (hab : a ≤ b) {ω : ℝ} (hω : ω ≠ 0)
    (hper : Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (b : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (a : ℂ))) :
    (∫ x in Set.Icc a b, Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let c : ℂ := 2 * Real.pi * Complex.I * (ω : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hω)
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
      (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) x := by
    intro x _
    have hd := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c)
    have hval : (Complex.exp (c * (x : ℂ)) * c) / c =
        Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) :=
      mul_div_cancel_right₀ _ hc
    exact hval ▸ hd.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _), hper, sub_self]

private lemma integral_Icc_unit_exp_sub (k₁ k₂ : ℤ) :
    (∫ y in Set.Icc (0 : ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * ((k₂ : ℝ) - (k₁ : ℝ)) * y)) =
      if k₁ = k₂ then 1 else 0 := by
  by_cases hkk : k₁ = k₂
  · subst hkk; simp [Measure.real_def]
  · simp only [hkk, ↓reduceIte]
    have hzero := integral_Icc_cexp_eq_zero (a := 0) (b := 1) (ω := (k₂ : ℝ) - (k₁ : ℝ))
      zero_le_one (sub_ne_zero.mpr (Int.cast_injective.ne (Ne.symm hkk))) ?_
    · rw [← hzero]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      congr 1; push_cast; ring
    · have heq : 2 * Real.pi * Complex.I * (((k₂ : ℝ) - (k₁ : ℝ) : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
          ((k₂ - k₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      have heq0 :
          2 * Real.pi * Complex.I * (((k₂ : ℝ) - (k₁ : ℝ) : ℝ) : ℂ) * ((0 : ℝ) : ℂ) = 0 := by
        simp
      rw [heq, heq0, Complex.exp_int_mul_two_pi_mul_I (k₂ - k₁), Complex.exp_zero]

private lemma integral_Icc_quarter_exp_sub (j₁ j₂ : ℤ) :
    (2 : ℂ) * (∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
      Complex.exp (4 * Real.pi * Complex.I * (u : ℂ) * ((j₁ : ℂ) - (j₂ : ℂ)))) =
      if j₁ = j₂ then 1 else 0 := by
  by_cases hjj : j₁ = j₂
  · subst hjj; simp [Measure.real_def]; norm_num
  · simp only [hjj, ↓reduceIte]
    have h0 : (∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
        Complex.exp (2 * Real.pi * Complex.I * ((2 * ((j₁ : ℝ) - (j₂ : ℝ)) : ℝ) : ℂ) *
          (u : ℂ))) = 0 := by
      refine integral_Icc_cexp_eq_zero (by norm_num)
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Int.cast_injective.ne hjj))) ?_
      have heq : 2 * Real.pi * Complex.I * ((2 * ((j₁ : ℝ) - (j₂ : ℝ)) : ℝ) : ℂ) *
          ((1 / 4 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * ((2 * ((j₁ : ℝ) - (j₂ : ℝ)) : ℝ) : ℂ) *
            ((-1 / 4 : ℝ) : ℂ) + ((j₁ - j₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (j₁ - j₂), mul_one]
    have hcongr : (∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
        Complex.exp (4 * Real.pi * Complex.I * (u : ℂ) * ((j₁ : ℂ) - (j₂ : ℂ)))) = 0 := by
      rw [← h0]; refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      congr 1; push_cast; ring
    rw [hcongr, mul_zero]

private lemma tsum_star_fourier_Icc_mul {h₁ h₂ : ℝ → ℂ}
    (hmem₁ : MemLp h₁ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hmem₂ : MemLp h₂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (∑' m : ℤ, star (𝓕 ((Set.Icc (0 : ℝ) 1).indicator h₁) (m : ℝ)) *
      𝓕 ((Set.Icc (0 : ℝ) 1).indicator h₂) (m : ℝ)) =
      ∫ y in Set.Icc (0 : ℝ) 1, star (h₁ y) * h₂ y := by
  let F : (ℝ → ℂ) → ℤ → ℂ := fun h m ↦ 𝓕 ((Set.Icc (0 : ℝ) 1).indicator h) (m : ℝ)
  have hnorm : ∀ h, MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →
      (∑' m : ℤ, ‖F h m‖ ^ 2) = ∫ y in Set.Icc (0 : ℝ) 1, ‖h y‖ ^ 2 := fun h hm ↦ by
    simpa [F] using tsum_norm_fourier_indicator_Icc_sq zero_lt_one hm
  have hsum : ∀ h, MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →
      Summable fun m : ℤ ↦ ‖F h m‖ ^ 2 := fun h hm ↦ by
    simpa [F] using summable_norm_fourier_indicator_Icc_sq zero_lt_one hm
  have hF_add : ∀ a b, MemLp a 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →
      MemLp b 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) → ∀ m, F (a + b) m = F a m + F b m := by
    intro a b ha hb m; dsimp [F]
    have hind : (Set.Icc (0 : ℝ) 1).indicator (a + b) =
        (Set.Icc (0 : ℝ) 1).indicator a + (Set.Icc (0 : ℝ) 1).indicator b := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
    rw [hind]
    exact congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar
      (innerSL ℝ).continuous₂
      ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_Icc_of_memLp_two ha))
      ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_Icc_of_memLp_two hb))) (m : ℝ)
  have hF_smul : ∀ (c : ℂ) a m, F (c • a) m = c * F a m := by
    intro c a m; dsimp [F]
    have hind : (Set.Icc (0 : ℝ) 1).indicator (c • a) = c • (Set.Icc (0 : ℝ) 1).indicator a := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
    rw [hind]; exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ _ c) (m : ℝ)
  have hF_sub : ∀ a b, MemLp a 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →
      MemLp b 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) → ∀ m, F (a - b) m = F a m - F b m := by
    intro a b ha hb m
    rw [sub_eq_add_neg, ← neg_one_smul ℂ b, hF_add a _ ha (hb.const_smul (-1)), hF_smul]; ring
  have hsq : ∀ a : ℂ, ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := fun a ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hpol : ∀ z w : ℂ, (4 : ℂ) * (star z * w) = ((‖z + w‖ ^ 2 - ‖z - w‖ ^ 2 : ℝ) : ℂ) -
      Complex.I * ((‖z + Complex.I * w‖ ^ 2 - ‖z - Complex.I * w‖ ^ 2 : ℝ) : ℂ) := by
    intro z w; apply Complex.ext <;> simp [hsq] <;> ring
  have hp := hmem₁.add hmem₂
  have hm := hmem₁.sub hmem₂
  have hip := hmem₁.add (hmem₂.const_smul Complex.I)
  have him := hmem₁.sub (hmem₂.const_smul Complex.I)
  have hs1 := hsum _ hp; have hs2 := hsum _ hm; have hs3 := hsum _ hip; have hs4 := hsum _ him
  have h_lhs : (4 : ℂ) * ∑' m : ℤ, star (F h₁ m) * F h₂ m =
      ((∫ y in Set.Icc (0 : ℝ) 1, ‖(h₁ + h₂) y‖ ^ 2) -
        (∫ y in Set.Icc (0 : ℝ) 1, ‖(h₁ - h₂) y‖ ^ 2) : ℝ) -
      Complex.I * (((∫ y in Set.Icc (0 : ℝ) 1, ‖(h₁ + Complex.I • h₂) y‖ ^ 2) -
        (∫ y in Set.Icc (0 : ℝ) 1, ‖(h₁ - Complex.I • h₂) y‖ ^ 2) : ℝ) : ℂ) := by
    rw [← tsum_mul_left]
    have hcongr : (fun m : ℤ ↦ (4 : ℂ) * (star (F h₁ m) * F h₂ m)) = fun m : ℤ ↦
        (((‖F (h₁ + h₂) m‖ ^ 2 - ‖F (h₁ - h₂) m‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * ((‖F (h₁ + Complex.I • h₂) m‖ ^ 2 -
            ‖F (h₁ - Complex.I • h₂) m‖ ^ 2 : ℝ) : ℂ)) := funext fun m ↦ by
      rw [hF_add _ _ hmem₁ hmem₂, hF_sub _ _ hmem₁ hmem₂,
        hF_add _ _ hmem₁ (hmem₂.const_smul Complex.I),
        hF_sub _ _ hmem₁ (hmem₂.const_smul Complex.I), hF_smul]; exact hpol (F h₁ m) (F h₂ m)
    rw [hcongr, Summable.tsum_sub (Complex.summable_ofReal.mpr (hs1.sub hs2))
      ((Complex.summable_ofReal.mpr (hs3.sub hs4)).mul_left Complex.I), tsum_mul_left,
      ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, hs1.tsum_sub hs2, hs3.tsum_sub hs4,
      hnorm _ hp, hnorm _ hm, hnorm _ hip, hnorm _ him]
  have hint1 := (hp.integrable_norm_pow two_ne_zero).sub (hm.integrable_norm_pow two_ne_zero)
  have hint2 := (hip.integrable_norm_pow two_ne_zero).sub (him.integrable_norm_pow two_ne_zero)
  have hc1 : Complex.ofRealCLM
      (∫ y in Set.Icc (0 : ℝ) 1, (‖(h₁ + h₂) y‖ ^ 2 - ‖(h₁ - h₂) y‖ ^ 2)) =
      ∫ y in Set.Icc (0 : ℝ) 1,
        Complex.ofRealCLM (‖(h₁ + h₂) y‖ ^ 2 - ‖(h₁ - h₂) y‖ ^ 2) :=
    (Complex.ofRealCLM.integral_comp_comm hint1).symm
  have hc2 : Complex.ofRealCLM
      (∫ y in Set.Icc (0 : ℝ) 1, (‖(h₁ + Complex.I • h₂) y‖ ^ 2 - ‖(h₁ - Complex.I • h₂) y‖ ^ 2)) =
      ∫ y in Set.Icc (0 : ℝ) 1,
        Complex.ofRealCLM (‖(h₁ + Complex.I • h₂) y‖ ^ 2 - ‖(h₁ - Complex.I • h₂) y‖ ^ 2) :=
    (Complex.ofRealCLM.integral_comp_comm hint2).symm
  have hint1_c : Integrable
      (fun y : ℝ ↦ Complex.ofRealCLM (‖(h₁ + h₂) y‖ ^ 2 - ‖(h₁ - h₂) y‖ ^ 2))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    Complex.ofRealCLM.integrable_comp hint1
  have hint2_c : Integrable
      (fun y : ℝ ↦
        Complex.ofRealCLM (‖(h₁ + Complex.I • h₂) y‖ ^ 2 - ‖(h₁ - Complex.I • h₂) y‖ ^ 2))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    Complex.ofRealCLM.integrable_comp hint2
  have h_rhs : (4 : ℂ) * ∫ y in Set.Icc (0 : ℝ) 1, star (h₁ y) * h₂ y =
      ((∫ y in Set.Icc (0 : ℝ) 1, ‖(h₁ + h₂) y‖ ^ 2) -
        (∫ y in Set.Icc (0 : ℝ) 1, ‖(h₁ - h₂) y‖ ^ 2) : ℝ) -
      Complex.I * (((∫ y in Set.Icc (0 : ℝ) 1, ‖(h₁ + Complex.I • h₂) y‖ ^ 2) -
        (∫ y in Set.Icc (0 : ℝ) 1, ‖(h₁ - Complex.I • h₂) y‖ ^ 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_sub (hp.integrable_norm_pow two_ne_zero)
      (hm.integrable_norm_pow two_ne_zero), ← integral_sub (hip.integrable_norm_pow two_ne_zero)
      (him.integrable_norm_pow two_ne_zero), ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply,
      hc1, hc2, ← integral_const_mul, ← integral_sub hint1_c (hint2_c.const_mul Complex.I)]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    simpa [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hpol (h₁ y) (h₂ y)
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (h_lhs.trans h_rhs.symm)

private lemma norm_tsum_mul_sq_le {a b : ℤ → ℂ}
    (ha : Summable fun m : ℤ ↦ ‖a m‖ ^ 2) (hb : Summable fun m : ℤ ↦ ‖b m‖ ^ 2) :
    ‖∑' m : ℤ, a m * b m‖ ^ 2 ≤ (∑' m : ℤ, ‖a m‖ ^ 2) * (∑' m : ℤ, ‖b m‖ ^ 2) := by
  have hab : Summable fun m : ℤ ↦ ‖a m‖ * ‖b m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun m ↦ by nlinarith [two_mul_le_add_sq ‖a m‖ ‖b m‖]) ((ha.add hb).div_const 2)
  have h1 : ‖∑' m : ℤ, a m * b m‖ ≤ ∑' m : ℤ, ‖a m‖ * ‖b m‖ := by
    simpa [norm_mul] using norm_tsum_le_tsum_norm (hab.congr fun m ↦ (norm_mul _ _).symm)
  have h2 : (∑' m : ℤ, ‖a m‖ * ‖b m‖) ^ 2 ≤ (∑' m : ℤ, ‖a m‖ ^ 2) * (∑' m : ℤ, ‖b m‖ ^ 2) :=
    le_of_tendsto_of_tendsto (hab.hasSum.pow 2) (Filter.Tendsto.mul ha.hasSum hb.hasSum)
      (Eventually.of_forall fun s ↦
        Finset.sum_mul_sq_le_sq_mul_sq s (fun m ↦ ‖a m‖) (fun m ↦ ‖b m‖))
  exact (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))])).trans h2

private lemma summable_of_tsum_ofReal_ne_top {f : ℤ → ℝ} (hf : ∀ m : ℤ, 0 ≤ f m)
    (htop : (∑' m : ℤ, ENNReal.ofReal (f m)) ≠ ⊤) : Summable f := by
  by_contra hns; apply htop; refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have hnb : ¬ BddAbove (Set.range fun s : Finset ℤ ↦ ∑ m ∈ s, f m) := by
    rintro ⟨B, hB⟩
    exact hns (summable_of_sum_le hf fun s ↦ hB ⟨s, rfl⟩)
  rw [not_bddAbove_iff] at hnb; obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hnb (r : ℝ)
  calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (∑ m ∈ s, f m) := ENNReal.ofReal_le_ofReal hs.le
    _ = ∑ m ∈ s, ENNReal.ofReal (f m) := ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hf m
    _ ≤ ∑' m : ℤ, ENNReal.ofReal (f m) := sum_le_tsum s

private lemma dualBandSet_two_eq :
    dualBandSet 2 = ⋃ m : ℤ, (m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
  rw [dualBandSet_def]; congr 1 with m; norm_num

private lemma dualBandSet_two_disjoint :
    Pairwise (Disjoint on fun m : ℤ ↦ (m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4)) := by
  intro m₁ m₂ hne; rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, Set.mem_Icc] at ht₁ ht₂
  have hlt1 : m₁ < m₂ + 1 := by exact_mod_cast (by linarith : (m₁ : ℝ) < (m₂ : ℝ) + 1)
  have hlt2 : m₂ < m₁ + 1 := by exact_mod_cast (by linarith : (m₂ : ℝ) < (m₁ : ℝ) + 1)
  omega

private lemma integral_dualBandMeasure_two {G : ℝ → ℂ} (hG : Integrable G (dualBandMeasure 2)) :
    ∫ t, G t ∂(dualBandMeasure 2) =
      2 * ∑' m : ℤ, ∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), G (u + (m : ℝ)) := by
  rw [dualBandMeasure_def, integral_smul_measure, Complex.real_smul,
    ENNReal.toReal_ofReal (by norm_num)]
  push_cast
  have hGon : IntegrableOn G (⋃ m : ℤ, (m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4)) volume := by
    rw [← dualBandSet_two_eq]
    exact (integrable_smul_measure (by simp : (ENNReal.ofReal (2 : ℕ) : ℝ≥0∞) ≠ 0)
      ENNReal.ofReal_ne_top).mp (by simpa [dualBandMeasure_def] using hG)
  rw [dualBandSet_two_eq,
    integral_iUnion (fun _ ↦ measurableSet_Icc.const_vadd _) dualBandSet_two_disjoint hGon]
  congr 1; refine tsum_congr fun m ↦ ?_
  have hmp := measurePreserving_add_left volume (m : ℝ)
  have hpre : (fun u : ℝ ↦ (m : ℝ) + u) ⁻¹' ((m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4)) =
      Set.Icc (-1 / 4 : ℝ) (1 / 4) := by ext u; simp
  have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft (m : ℝ)) G
    ((m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4))
  rw [hpre] at h1
  rw [← h1]
  exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by rw [add_comm]

private lemma ae_zero_Icc_unit_of_fourier_zero {h : ℝ → ℂ}
    (hmem : MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hcoeff : ∀ k : ℤ, 𝓕 ((Set.Icc (0 : ℝ) 1).indicator h) (k : ℝ) = 0) :
    h =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
  have hsum := hasSum_fourier_series_Icc_L2 zero_lt_one hmem
  simp only [div_one, hcoeff, mul_zero, zero_smul] at hsum
  have htoLp : hmem.toLp h = 0 := hsum.unique hasSum_zero
  exact hmem.coeFn_toLp.symm.trans (by rw [htoLp]; exact Lp.coeFn_zero _ _ _)

private lemma inner_fourierModeIccLp_one (m : ℤ)
    (F : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⟪fourierModeIccLp 1 m, F⟫_ℂ = 𝓕 ((Set.Icc (0 : ℝ) 1).indicator (F : ℝ → ℂ)) (m : ℝ) := by
  rw [L2.inner_def]
  have hae : (fun y : ℝ ↦ ⟪(fourierModeIccLp 1 m : ℝ → ℂ) y, (F : ℝ → ℂ) y⟫_ℂ) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun y : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((m : ℝ) : ℂ) * (y : ℂ)) *
        (F : ℝ → ℂ) y := by
    filter_upwards [coeFn_fourierModeIccLp 1 m] with y hy
    rw [hy, Complex.ofReal_one, div_one, RCLike.inner_apply, mul_comm, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [integral_congr_ae hae, Real.fourier_eq', ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem hy, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 2; push_cast; ring
  · simp [Set.indicator_of_notMem hy]

private def dualBandFourierCLM :
    Lp ℂ 2 (volume.restrict evenHalfOpenIntervals) →L[ℂ] Lp ℂ 2 (dualBandMeasure 2) :=
  { toFun := fun u ↦
      Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (dualBandMeasure_le_smul_volume 2)
        (Lp.fourierTransformₗᵢ ℝ ℂ (extendZeroLp measurableSet_evenHalfOpenIntervals u))
    map_add' := fun u₁ u₂ ↦ by simp only [map_add]
    map_smul' := fun c u ↦ by
      simp only [map_smul, RingHom.id_apply]; apply Lp.ext
      set F := Lp.fourierTransformₗᵢ ℝ ℂ (extendZeroLp measurableSet_evenHalfOpenIntervals u)
      set R : Lp ℂ 2 volume →L[ℝ] Lp ℂ 2 (dualBandMeasure 2) :=
        Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (dualBandMeasure_le_smul_volume 2)
      have hac : dualBandMeasure 2 ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
        le_zero_iff.mp ((dualBandMeasure_le_smul_volume 2 s).trans (by simp [hs0]))
      have hsm : ((c • F : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[dualBandMeasure 2] c • (F : ℝ → ℂ) :=
        ae_iff.mpr (hac (ae_iff.mp (Lp.coeFn_smul c F)))
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
        (dualBandMeasure_le_smul_volume 2) (c • F), Lp.coeFn_smul c (R F),
        Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
          (dualBandMeasure_le_smul_volume 2) F, hsm] with x hx1 hx2 hx3 hx4
      rw [hx1, hx2, hx4, Pi.smul_apply, Pi.smul_apply, hx3]
    cont := (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (dualBandMeasure_le_smul_volume 2)).continuous.comp
      ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp
        (extendZeroLp measurableSet_evenHalfOpenIntervals).continuous) }

private def evenCellBasisVec (p : ℤ × ℤ) :
    Lp ℂ 2 (volume.restrict evenHalfOpenIntervals) :=
  ((memLp_evenCellMode p.1 p.2).restrict evenHalfOpenIntervals).toLp (evenCellMode p.1 p.2)

private lemma coeFn_dualBandFourierCLM_evenCellBasisVec (p : ℤ × ℤ) :
    (dualBandFourierCLM (evenCellBasisVec p) : ℝ → ℂ) =ᵐ[dualBandMeasure 2]
      𝓕 (evenCellMode p.1 p.2) := by
  have hext : extendZeroLp measurableSet_evenHalfOpenIntervals (evenCellBasisVec p) =
      (memLp_evenCellMode p.1 p.2).toLp (evenCellMode p.1 p.2) := by
    apply Lp.ext
    refine (coeFn_extendZeroLp measurableSet_evenHalfOpenIntervals (evenCellBasisVec p)).trans
      (EventuallyEq.trans ?_ (memLp_evenCellMode p.1 p.2).coeFn_toLp.symm)
    rw [← indicator_evenHalfOpen_evenCellMode p.1 p.2, Filter.EventuallyEq, ae_iff]
    have hsub : {x : ℝ | ¬ evenHalfOpenIntervals.indicator (evenCellBasisVec p) x =
        evenHalfOpenIntervals.indicator (evenCellMode p.1 p.2) x} =
        {x : ℝ | ¬ (evenCellBasisVec p : ℝ → ℂ) x = evenCellMode p.1 p.2 x} ∩
          evenHalfOpenIntervals := by ext x; by_cases hx : x ∈ evenHalfOpenIntervals <;> simp [hx]
    rw [hsub, ← Measure.restrict_apply' measurableSet_evenHalfOpenIntervals]
    exact ae_iff.mp ((memLp_evenCellMode p.1 p.2).restrict evenHalfOpenIntervals).coeFn_toLp
  have hac : dualBandMeasure 2 ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
    le_zero_iff.mp ((dualBandMeasure_le_smul_volume 2 s).trans (by simp [hs0]))
  change (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (dualBandMeasure_le_smul_volume 2)
    (Lp.fourierTransformₗᵢ ℝ ℂ
      (extendZeroLp measurableSet_evenHalfOpenIntervals (evenCellBasisVec p))) : ℝ → ℂ) =ᵐ[_] _
  rw [hext]
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (dualBandMeasure_le_smul_volume 2) _).trans
    (ae_iff.mpr (hac (ae_iff.mp (MeasureTheory.Integrable.coeFn_fourier_toLp
      (integrable_evenCellMode p.1 p.2) (memLp_evenCellMode p.1 p.2)))))

private lemma orthonormal_evenCellBasisVec : Orthonormal ℂ evenCellBasisVec := by
  rw [orthonormal_iff_ite]; rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩; rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪(evenCellBasisVec (j₁, k₁) : ℝ → ℂ) x,
      (evenCellBasisVec (j₂, k₂) : ℝ → ℂ) x⟫_ℂ) =ᵐ[volume.restrict evenHalfOpenIntervals]
      fun x : ℝ ↦ star (evenCellMode j₁ k₁ x) * evenCellMode j₂ k₂ x := by
    filter_upwards [((memLp_evenCellMode j₁ k₁).restrict evenHalfOpenIntervals).coeFn_toLp,
      ((memLp_evenCellMode j₂ k₂).restrict evenHalfOpenIntervals).coeFn_toLp] with x hx₁ hx₂
    dsimp only [evenCellBasisVec]
    rw [hx₁, hx₂, RCLike.inner_apply, mul_comm, ← Complex.star_def]
  rw [integral_congr_ae hae]
  by_cases hjj : j₁ = j₂
  · subst hjj; simp only [Prod.mk.injEq, true_and]
    have hsupp := Set.subset_iUnion (fun j : ℤ ↦ Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1)) j₁
    have hset : (∫ x in evenHalfOpenIntervals, star (evenCellMode j₁ k₁ x) * evenCellMode j₁ k₂ x) =
        ∫ x in Set.Ico (2 * (j₁ : ℝ)) (2 * (j₁ : ℝ) + 1),
          star (Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℝ) * x)) *
            Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℝ) * x) := by
      rw [← integral_indicator measurableSet_evenHalfOpenIntervals,
        ← integral_indicator measurableSet_Ico]; congr 1; ext x
      by_cases hx : x ∈ Set.Ico (2 * (j₁ : ℝ)) (2 * (j₁ : ℝ) + 1)
      · have hxE : x ∈ evenHalfOpenIntervals := hsupp hx
        simp only [evenCellMode, Set.indicator_of_mem hx, Set.indicator_of_mem hxE]
      · simp [evenCellMode, hx]
    rw [hset]
    have hmp := measurePreserving_add_right volume (2 * (j₁ : ℝ))
    have hpre : (fun y : ℝ ↦ y + 2 * (j₁ : ℝ)) ⁻¹' Set.Ico (2 * (j₁ : ℝ)) (2 * (j₁ : ℝ) + 1) =
        Set.Ico (0 : ℝ) 1 := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ico]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _) _ _, hpre,
      Measure.restrict_congr_set Ico_ae_eq_Icc, ← integral_Icc_unit_exp_sub k₁ k₂]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have harg : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (k₁ : ℝ) *
        ((y + 2 * (j₁ : ℝ) : ℝ) : ℂ)) +
        2 * Real.pi * Complex.I * (k₂ : ℝ) * ((y + 2 * (j₁ : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((k₂ : ℝ) - (k₁ : ℝ)) * (y : ℂ) +
          ((2 * (k₂ - k₁) * j₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (2 * (k₂ - k₁) * j₁), mul_one]
  · simp only [show (j₁, k₁) ≠ (j₂, k₂) from fun h ↦ hjj (Prod.mk.inj h).1, ↓reduceIte]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    by_cases hx₁ : x ∈ Set.Ico (2 * (j₁ : ℝ)) (2 * (j₁ : ℝ) + 1)
    · have hx₂ : x ∉ Set.Ico (2 * (j₂ : ℝ)) (2 * (j₂ : ℝ) + 1) := by
        rintro ⟨ha, hb⟩; rcases hx₁ with ⟨hc, hd⟩
        have hlt1 : 2 * j₁ < 2 * j₂ + 1 := by exact_mod_cast hc.trans_lt hb
        have hlt2 : 2 * j₂ < 2 * j₁ + 1 := by exact_mod_cast ha.trans_lt hd
        omega
      simp [evenCellMode, hx₂]
    · simp [evenCellMode, hx₁]

private lemma dense_span_evenCellBasisVec :
    (Submodule.span ℂ (Set.range evenCellBasisVec)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro u hu
  have horth : ∀ j k : ℤ, ⟪evenCellBasisVec (j, k), u⟫_ℂ = 0 := fun j k ↦
    (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨(j, k), rfl⟩)
  have hzero_j : ∀ j : ℤ,
      ∀ᵐ x ∂volume.restrict (Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1)), (u : ℝ → ℂ) x = 0 := by
    intro j; let h : ℝ → ℂ := fun y ↦ (u : ℝ → ℂ) (y + 2 * (j : ℝ))
    have hmp := measurePreserving_add_right volume (2 * (j : ℝ))
    have hpre : (fun y : ℝ ↦ y + 2 * (j : ℝ)) ⁻¹' Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1) =
        Set.Ico (0 : ℝ) 1 := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ico]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hsub := Set.subset_iUnion (fun i : ℤ ↦ Set.Ico (2 * (i : ℝ)) (2 * (i : ℝ) + 1)) j
    have hh_ico : MemLp h 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      have hcomp :=
        ((Lp.memLp u).mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving
          (hmp.restrict_preimage_emb (measurableEmbedding_addRight _) _)
      rwa [hpre] at hcomp
    have hh_icc : MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
    have hh_zero : h =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] 0 := by
      rw [Measure.restrict_congr_set Ico_ae_eq_Icc]
      refine (ae_zero_Icc_unit_of_fourier_zero hh_icc fun k ↦ ?_)
      have hind : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪v, (k : ℝ)⟫_ℝ) * Complex.I) •
          (Set.Ico (0 : ℝ) 1).indicator h v) =
          (Set.Ico (0 : ℝ) 1).indicator
            (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪v, (k : ℝ)⟫_ℝ) * Complex.I) • h v) := by
        ext v; by_cases hv : v ∈ Set.Ico (0 : ℝ) 1
        · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
        · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
      have hshift := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (2 * (j : ℝ)))
        (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (k : ℝ) *
          ((x - 2 * (j : ℝ) : ℝ) : ℂ)) * (u : ℝ → ℂ) x)
        (Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1))
      have hpre_eq : (∫ v in (fun y : ℝ ↦ y + 2 * (j : ℝ)) ⁻¹'
          Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1),
          Complex.exp (↑(-2 * Real.pi * ⟪v, (k : ℝ)⟫_ℝ) * Complex.I) • h v) =
          ∫ x in Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1),
            Complex.exp (-(2 * Real.pi * Complex.I) * (k : ℝ) *
              ((x - 2 * (j : ℝ) : ℝ) : ℂ)) * (u : ℝ → ℂ) x := by
        refine Eq.trans ?_ hshift
        refine setIntegral_congr_fun
          (measurableSet_Ico.preimage (measurable_add_const (2 * (j : ℝ)))) fun v _ ↦ ?_
        dsimp [h]; simp only [conj_trivial, add_sub_cancel_right]
        congr 1; congr 1; push_cast; ring
      rw [← fourier_indicator_Ico_eq_fourier_indicator_Icc, Real.fourier_eq', hind,
        integral_indicator measurableSet_Ico, ← hpre, hpre_eq]
      have h0 := horth j k; rw [L2.inner_def] at h0
      have hae : (fun x : ℝ ↦ ⟪(evenCellBasisVec (j, k) : ℝ → ℂ) x, (u : ℝ → ℂ) x⟫_ℂ) =ᵐ[
          volume.restrict evenHalfOpenIntervals]
          fun x : ℝ ↦ star (evenCellMode j k x) * (u : ℝ → ℂ) x := by
        filter_upwards [((memLp_evenCellMode j k).restrict evenHalfOpenIntervals).coeFn_toLp] with
          x hx
        dsimp only [evenCellBasisVec]; rw [hx, RCLike.inner_apply, mul_comm, ← Complex.star_def]
      rw [integral_congr_ae hae, ← integral_indicator measurableSet_evenHalfOpenIntervals] at h0
      have h0_ico : (∫ x in Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1),
          star (evenCellMode j k x) * (u : ℝ → ℂ) x) = 0 := by
        rw [← integral_indicator measurableSet_Ico, ← h0]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1)
        · have hxE : x ∈ evenHalfOpenIntervals := hsub hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxE]
        · rw [Set.indicator_of_notMem hx]
          symm
          exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by
            simp [evenCellMode, Set.indicator_of_notMem hx]
      rw [← h0_ico]; refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      simp only [evenCellMode, Set.indicator_of_mem hx, Complex.star_def, ← Complex.exp_conj]
      congr 1
      have harg : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (k : ℝ) * (x : ℂ)) =
          -(2 * Real.pi * Complex.I) * ((k : ℝ) : ℂ) * ((x - 2 * (j : ℝ) : ℝ) : ℂ) +
            ((-(2 * k * j) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-(2 * k * j)), mul_one]
    have hmp_sub := measurePreserving_add_right volume (-(2 * (j : ℝ)))
    have hpre_sub : (fun x : ℝ ↦ x + (-(2 * (j : ℝ)))) ⁻¹' Set.Ico (0 : ℝ) 1 =
        Set.Ico (2 * (j : ℝ)) (2 * (j : ℝ) + 1) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ico]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hae_comp := (hmp_sub.restrict_preimage_emb (measurableEmbedding_addRight _)
      (Set.Ico (0 : ℝ) 1)).quasiMeasurePreserving.ae_eq_comp hh_zero
    rw [hpre_sub] at hae_comp
    filter_upwards [hae_comp] with x hx
    simpa [h, sub_eq_add_neg] using hx
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (volume.restrict evenHalfOpenIntervals)).symm
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_evenHalfOpenIntervals]
  filter_upwards [ae_all_iff.mpr fun j : ℤ ↦
    (ae_restrict_iff' measurableSet_Ico).mp (hzero_j j)] with x hx hxE
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxE; exact hx j hj

private lemma tsum_enorm_fourier_shiftedUnitChar_sq (k : ℤ) (u : ℝ) :
    (∑' m : ℤ, ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)‖ₑ ^ 2) = 1 := by
  have hts := tsum_norm_fourier_indicator_Icc_sq zero_lt_one (memLp_shiftedUnitChar u k)
  have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, Real.volume_Icc]; norm_num
  simp only [one_mul, div_one, norm_shiftedUnitChar, one_pow, integral_const, smul_eq_mul] at hts
  have hts' :
      (∑' m : ℤ, ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)‖ ^ 2) = 1 := by
    linarith [show (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 by
      simp [Measure.real_def]]
  have hsumm := summable_norm_fourier_indicator_Icc_sq zero_lt_one (memLp_shiftedUnitChar u k)
  simp only [div_one] at hsumm
  have hcongr : (fun m : ℤ ↦
      ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)‖ₑ ^ 2) =
      fun m : ℤ ↦ ENNReal.ofReal
        (‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)‖ ^ 2) := funext fun m ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm, hts', ENNReal.ofReal_one]

private lemma orthonormal_dualBandFourier_evenCellBasisVec :
    Orthonormal ℂ (fun p ↦ dualBandFourierCLM (evenCellBasisVec p)) := by
  rw [orthonormal_iff_ite]; rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩; rw [L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪(dualBandFourierCLM (evenCellBasisVec (j₁, k₁)) : ℝ → ℂ) t,
      (dualBandFourierCLM (evenCellBasisVec (j₂, k₂)) : ℝ → ℂ) t⟫_ℂ) =ᵐ[dualBandMeasure 2]
      fun t : ℝ ↦ star (𝓕 (evenCellMode j₁ k₁) t) * 𝓕 (evenCellMode j₂ k₂) t := by
    filter_upwards [coeFn_dualBandFourierCLM_evenCellBasisVec (j₁, k₁),
      coeFn_dualBandFourierCLM_evenCellBasisVec (j₂, k₂)] with t ht₁ ht₂
    rw [ht₁, ht₂, RCLike.inner_apply, mul_comm, ← Complex.star_def]
  rw [integral_congr_ae hae, integral_dualBandMeasure_two ((L2.integrable_inner _ _).congr hae)]
  let f : ℤ → ℝ → ℂ := fun m u ↦
    Complex.exp (4 * Real.pi * Complex.I * (u : ℂ) * ((j₁ : ℂ) - (j₂ : ℂ))) *
      (star (𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₁)) (m : ℝ)) *
        𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₂)) (m : ℝ))
  have hprod : ∀ (m : ℤ) (u : ℝ),
      star (𝓕 (evenCellMode j₁ k₁) (u + (m : ℝ))) * 𝓕 (evenCellMode j₂ k₂) (u + (m : ℝ)) =
        f m u := fun m u ↦ by
    rw [fourier_evenCellMode_add_int j₁ k₁ m u, fourier_evenCellMode_add_int j₂ k₂ m u, star_mul]
    have harg : (starRingEnd ℂ) (-(4 * Real.pi * Complex.I * (u : ℂ) * (j₁ : ℂ))) +
        -(4 * Real.pi * Complex.I * (u : ℂ) * (j₂ : ℂ)) =
        4 * Real.pi * Complex.I * (u : ℂ) * ((j₁ : ℂ) - (j₂ : ℂ)) := by
      simp only [map_neg, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    dsimp [f]
    calc (starRingEnd ℂ) (𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₁)) (m : ℝ)) *
          (starRingEnd ℂ) (Complex.exp (-(4 * Real.pi * Complex.I * (u : ℂ) * (j₁ : ℂ)))) *
          (Complex.exp (-(4 * Real.pi * Complex.I * (u : ℂ) * (j₂ : ℂ))) *
            𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₂)) (m : ℝ))
      _ = (Complex.exp ((starRingEnd ℂ) (-(4 * Real.pi * Complex.I * (u : ℂ) * (j₁ : ℂ)))) *
            Complex.exp (-(4 * Real.pi * Complex.I * (u : ℂ) * (j₂ : ℂ)))) *
            ((starRingEnd ℂ) (𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₁)) (m : ℝ)) *
              𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₂)) (m : ℝ)) := by
          rw [← Complex.exp_conj]; ring
      _ = _ := by rw [← Complex.exp_add, harg]
  simp_rw [hprod]
  have hf_meas : ∀ m : ℤ, AEStronglyMeasurable (f m)
      (volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))) := fun m ↦
    ((continuous_star.comp ((VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (integrable_evenCellMode j₁ k₁)).comp
      (continuous_id.add continuous_const))).mul
      ((VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ (integrable_evenCellMode j₂ k₂)).comp
        (continuous_id.add continuous_const))).aestronglyMeasurable.congr
      (ae_of_all _ fun u ↦ hprod m u)
  have hf_sum : (∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖f m u‖ₑ) ≠ ⊤ := by
    have hpt : ∀ m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖f m u‖ₑ ≤
        ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
          (‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₁)) (m : ℝ)‖ₑ ^ 2 +
            ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₂)) (m : ℝ)‖ₑ ^ 2) / 2 := by
      intro m; refine setLIntegral_mono' measurableSet_Icc fun u _ ↦ ?_
      have h2 : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg z)]
      have hdiv : ∀ a : ℝ, ENNReal.ofReal (a / 2) = ENNReal.ofReal a / 2 := fun a ↦ by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
      rw [← ofReal_norm, h2, h2, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← hdiv]
      refine ENNReal.ofReal_le_ofReal ?_; dsimp [f]
      rw [norm_mul, show 4 * Real.pi * Complex.I * (u : ℂ) * ((j₁ : ℂ) - (j₂ : ℂ)) =
          (((4 * Real.pi * u * ((j₁ : ℝ) - (j₂ : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_conj]
      nlinarith [two_mul_le_add_sq
        ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₁)) (m : ℝ)‖
        ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₂)) (m : ℝ)‖]
    have hle : (∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖f m u‖ₑ) ≤
        ENNReal.ofReal (1 / 2) := by
      refine (tsum_le_tsum hpt).trans_eq ?_
      rw [← lintegral_tsum]
      · have h1 : ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ∑' m : ℤ,
            (‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₁)) (m : ℝ)‖ₑ ^ 2 +
              ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₂)) (m : ℝ)‖ₑ ^ 2) / 2 =
            ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), 1 := by
          refine setLIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
          simp_rw [ENNReal.div_eq_inv_mul]
          rw [ENNReal.tsum_mul_left, tsum_add, tsum_enorm_fourier_shiftedUnitChar_sq k₁ u,
            tsum_enorm_fourier_shiftedUnitChar_sq k₂ u, one_add_one_eq_two]
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        rw [h1, setLIntegral_const, Real.volume_Icc]; norm_num
      · intro m
        refine (((((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (integrable_evenCellMode j₁ k₁)).comp
          (continuous_id.add
            (continuous_const (y := (m : ℝ))))).aemeasurable.eNorm.pow_const 2).add
          (((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ (integrable_evenCellMode j₂ k₂)).comp
            (continuous_id.add
              (continuous_const (y := (m : ℝ))))).aemeasurable.eNorm.pow_const 2)).div_const
          2).congr (ae_of_all _ fun u ↦ ?_)
        have e1 : ‖𝓕 (evenCellMode j₁ k₁) (u + (m : ℝ))‖ₑ =
            ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₁)) (m : ℝ)‖ₑ := by
          rw [fourier_evenCellMode_add_int j₁ k₁ m u, eNorm_mul,
            show -(4 * Real.pi * Complex.I * (u : ℂ) * (j₁ : ℂ)) =
              (((-(4 * Real.pi * u * (j₁ : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            enorm_cexp_real_I, one_mul]
        have e2 : ‖𝓕 (evenCellMode j₂ k₂) (u + (m : ℝ))‖ₑ =
            ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k₂)) (m : ℝ)‖ₑ := by
          rw [fourier_evenCellMode_add_int j₂ k₂ m u, eNorm_mul,
            show -(4 * Real.pi * Complex.I * (u : ℂ) * (j₂ : ℂ)) =
              (((-(4 * Real.pi * u * (j₂ : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            enorm_cexp_real_I, one_mul]
        change (‖𝓕 (evenCellMode j₁ k₁) (u + (m : ℝ))‖ₑ ^ 2 +
          ‖𝓕 (evenCellMode j₂ k₂) (u + (m : ℝ))‖ₑ ^ 2) / 2 = _
        rw [e1, e2]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [← integral_tsum hf_meas hf_sum]
  have hinner : ∀ u : ℝ, (∑' m : ℤ, f m u) =
      Complex.exp (4 * Real.pi * Complex.I * (u : ℂ) * ((j₁ : ℂ) - (j₂ : ℂ))) *
        (if k₁ = k₂ then 1 else 0) := fun u ↦ by
    dsimp [f]
    have hts := tsum_star_fourier_Icc_mul (memLp_shiftedUnitChar u k₁)
      (memLp_shiftedUnitChar u k₂)
    simp only [Complex.star_def] at hts
    rw [tsum_mul_left]; congr 1
    rw [hts, ← integral_Icc_unit_exp_sub k₁ k₂]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    unfold shiftedUnitChar; rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  simp_rw [hinner]; rw [integral_mul_const, ← mul_assoc, integral_Icc_quarter_exp_sub j₁ j₂]
  by_cases hjj : j₁ = j₂ <;> by_cases hkk : k₁ = k₂ <;> simp [hjj, hkk]

private lemma ae_zero_Icc_quarter_of_fourier_zero {H : ℝ → ℂ}
    (hmem : MemLp H 2 (volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))))
    (horth : ∀ j : ℤ, ∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
      Complex.exp (4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ)) * H u = 0) :
    H =ᵐ[volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))] 0 := by
  let G : ℝ → ℂ := fun v ↦ H (v - 1 / 4)
  have hmp := measurePreserving_add_right volume (-1 / 4 : ℝ)
  have hpre : (fun v : ℝ ↦ v + (-1 / 4 : ℝ)) ⁻¹' Set.Icc (-1 / 4 : ℝ) (1 / 4) =
      Set.Icc (0 : ℝ) (1 / 2) := by
    ext v; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hG_mem : MemLp G 2 (volume.restrict (Set.Icc (0 : ℝ) (1 / 2))) := by
    have hcomp := hmem.comp_measurePreserving
      (hmp.restrict_preimage_emb (measurableEmbedding_addRight _) _)
    rw [hpre] at hcomp
    exact hcomp.ae_eq (ae_of_all _ fun v ↦ by dsimp only [Function.comp_def, G]; congr 1; ring)
  have hG_coeff : ∀ j : ℤ, 𝓕 ((Set.Icc (0 : ℝ) (1 / 2)).indicator G) ((j : ℝ) / (1 / 2)) = 0 := by
    intro j; rw [Real.fourier_eq', ← hpre]
    have hind : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪v, (j : ℝ) / (1 / 2)⟫_ℝ) * Complex.I) •
        ((fun v : ℝ ↦ v + (-1 / 4 : ℝ)) ⁻¹' Set.Icc (-1 / 4 : ℝ) (1 / 4)).indicator G v) =
        ((fun v : ℝ ↦ v + (-1 / 4 : ℝ)) ⁻¹' Set.Icc (-1 / 4 : ℝ) (1 / 4)).indicator
          (fun v : ℝ ↦
            Complex.exp (↑(-2 * Real.pi * ⟪v, (j : ℝ) / (1 / 2)⟫_ℝ) * Complex.I) • G v) := by
      ext v; by_cases hv : v + (-1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      · have hv' : v ∈ (fun v : ℝ ↦ v + (-1 / 4 : ℝ)) ⁻¹' Set.Icc (-1 / 4 : ℝ) (1 / 4) := hv
        rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv']
      · have hv' : v ∉ (fun v : ℝ ↦ v + (-1 / 4 : ℝ)) ⁻¹' Set.Icc (-1 / 4 : ℝ) (1 / 4) := hv
        rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv', smul_zero]
    have hshift := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (-1 / 4 : ℝ))
      (fun u : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (((j : ℝ) / (1 / 2) : ℝ) : ℂ) *
        ((u + 1 / 4 : ℝ) : ℂ)) * G (u + 1 / 4))
      (Set.Icc (-1 / 4 : ℝ) (1 / 4))
    have hpre_eq : (∫ x in (fun v : ℝ ↦ v + (-1 / 4 : ℝ)) ⁻¹' Set.Icc (-1 / 4 : ℝ) (1 / 4),
        Complex.exp (↑(-2 * Real.pi * ⟪x, (j : ℝ) / (1 / 2)⟫_ℝ) * Complex.I) • G x) =
        ∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
          Complex.exp (-(2 * Real.pi * Complex.I) * (((j : ℝ) / (1 / 2) : ℝ) : ℂ) *
            ((u + 1 / 4 : ℝ) : ℂ)) * G (u + 1 / 4) := by
      refine Eq.trans ?_ hshift
      refine setIntegral_congr_fun
        (measurableSet_Icc.preimage (measurable_add_const (-1 / 4 : ℝ))) fun x _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]; congr 1
      · congr 1; push_cast; ring
      · congr 1; ring
    have h0 := horth (-j)
    have hcongr : (∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
        Complex.exp (-(2 * Real.pi * Complex.I) * (((j : ℝ) / (1 / 2) : ℝ) : ℂ) *
          ((u + 1 / 4 : ℝ) : ℂ)) * G (u + 1 / 4)) =
        Complex.exp (-(Real.pi * Complex.I * (j : ℂ))) *
          ∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
            Complex.exp (4 * Real.pi * Complex.I * ((-j : ℤ) : ℝ) * (u : ℂ)) * H u := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      dsimp [G]; rw [add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hind, integral_indicator (measurableSet_Icc.preimage (measurable_add_const _)),
      hpre_eq, hcongr, h0, mul_zero]
  have hsum := hasSum_fourier_series_Icc_L2 (by norm_num : (0 : ℝ) < 1 / 2) hG_mem
  simp only [hG_coeff, mul_zero, zero_smul] at hsum
  have htoLp_zero : hG_mem.toLp G = 0 := hsum.unique hasSum_zero
  have hG_zero : G =ᵐ[volume.restrict (Set.Icc (0 : ℝ) (1 / 2))] 0 :=
    hG_mem.coeFn_toLp.symm.trans (by rw [htoLp_zero]; exact Lp.coeFn_zero _ _ _)
  rw [Filter.EventuallyEq, ae_iff] at hG_zero ⊢
  simp only [Pi.zero_apply] at hG_zero ⊢
  have hpre_set : (fun v : ℝ ↦ v + (-1 / 4 : ℝ)) ⁻¹' {u : ℝ | ¬ H u = 0} = {v : ℝ | ¬ G v = 0} := by
    ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, G, sub_eq_add_neg]; norm_num
  have hnull_H : NullMeasurableSet {u : ℝ | ¬ H u = 0}
      (volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))) :=
    (hmem.aestronglyMeasurable.nullMeasurableSet_eq_fun aestronglyMeasurable_const).compl
  have hm := (hmp.restrict_preimage_emb (measurableEmbedding_addRight (-1 / 4 : ℝ))
    (Set.Icc (-1 / 4 : ℝ) (1 / 4))).measure_preimage hnull_H
  rw [hpre, hpre_set, hG_zero] at hm
  exact hm.symm

private lemma ae_dualBandMeasure_two_imp {f g : ℝ → ℂ} (h : f =ᵐ[dualBandMeasure 2] g) :
    f =ᵐ[volume.restrict (dualBandSet 2)] g := by
  rw [Filter.EventuallyEq, ae_iff, dualBandMeasure_def, smul_apply, smul_eq_mul,
    mul_eq_zero] at h
  rw [Filter.EventuallyEq, ae_iff]
  exact h.resolve_left (by norm_num)

private lemma lintegral_sq_dualBandMeasure_two (f : ℝ → ℂ) :
    (∫⁻ t, ‖f t‖ₑ ^ 2 ∂(dualBandMeasure 2)) =
      2 * ∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖f (u + (m : ℝ))‖ₑ ^ 2 := by
  rw [dualBandMeasure_def, lintegral_smul_measure, smul_eq_mul, Nat.cast_ofNat,
    show ENNReal.ofReal 2 = 2 by norm_num, dualBandSet_two_eq,
    lintegral_iUnion (fun _ ↦ measurableSet_Icc.const_vadd _) dualBandSet_two_disjoint]
  congr 1; refine tsum_congr fun m ↦ ?_
  have hmp := measurePreserving_add_left volume (m : ℝ)
  rw [← lintegral_indicator (measurableSet_Icc.const_vadd _),
    ← lintegral_indicator measurableSet_Icc]
  have hcomp := (hmp.lintegral_comp_emb (measurableEmbedding_addLeft (m : ℝ))
    (fun x : ℝ ↦ ((m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4)).indicator
      (fun t ↦ ‖f t‖ₑ ^ 2) x)).symm
  refine hcomp.trans (lintegral_congr fun u ↦ ?_)
  by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
  · have hmu : (m : ℝ) + u ∈ (m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨u, hu, rfl⟩
    rw [Set.indicator_of_mem hmu, Set.indicator_of_mem hu, add_comm]
  · have hmu : (m : ℝ) + u ∉ (m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
      rintro ⟨v, hv, hvu⟩
      simp only [vadd_eq_add, add_right_inj] at hvu
      exact hu (hvu ▸ hv)
    rw [Set.indicator_of_notMem hmu, Set.indicator_of_notMem hu]

private lemma dense_span_dualBandFourier_evenCellBasisVec :
    (Submodule.span ℂ
      (Set.range fun p ↦ dualBandFourierCLM (evenCellBasisVec p))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro w hw
  have horth : ∀ j k : ℤ, ⟪dualBandFourierCLM (evenCellBasisVec (j, k)), w⟫_ℂ = 0 := fun j k ↦
    (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨(j, k), rfl⟩)
  let w₀ : ℝ → ℂ := (Lp.aestronglyMeasurable w).mk
  have hw_shift_meas : ∀ m : ℤ, AEStronglyMeasurable (fun u : ℝ ↦ (w : ℝ → ℂ) (u + (m : ℝ)))
      (volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))) := by
    intro m
    refine ((Lp.aestronglyMeasurable w).stronglyMeasurable_mk.comp_measurable
      (measurable_id.add_const (m : ℝ))).aestronglyMeasurable.congr ?_
    have hsub : (m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4) ⊆ dualBandSet 2 := by
      rw [dualBandSet_two_eq]; exact Set.subset_iUnion_of_subset m le_rfl
    have hae_vol : (w : ℝ → ℂ) =ᵐ[volume.restrict (dualBandSet 2)] w₀ :=
      ae_dualBandMeasure_two_imp (Lp.aestronglyMeasurable w).ae_eq_mk
    have hmp := measurePreserving_add_left volume (m : ℝ)
    have hpre : (fun u : ℝ ↦ (m : ℝ) + u) ⁻¹' ((m : ℝ) +ᵥ Set.Icc (-1 / 4 : ℝ) (1 / 4)) =
        Set.Icc (-1 / 4 : ℝ) (1 / 4) := by ext u; simp
    have hae_shift := (hmp.restrict_preimage_emb (measurableEmbedding_addLeft _)
      _).quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae_restrict_of_subset hsub hae_vol)
    rw [hpre] at hae_shift; filter_upwards [hae_shift] with u hu; simpa [add_comm] using hu.symm
  have hlint_eq := lintegral_sq_dualBandMeasure_two (w : ℝ → ℂ)
  have hw_tsum_lint : (∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
      ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2) ≠ ⊤ := by
    have hw_lint : (∫⁻ t, ‖(w : ℝ → ℂ) t‖ₑ ^ 2 ∂(dualBandMeasure 2)) < ⊤ := by
      have h := MemLp.eLpNorm_lt_top (Lp.memLp w)
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable w)] at h
      simpa using h
    rw [hlint_eq] at hw_lint; intro htop; rw [htop, ENNReal.mul_top (by norm_num)] at hw_lint
    exact lt_irrefl ⊤ hw_lint
  let H : ℤ → ℝ → ℂ := fun k u ↦
    ∑' m : ℤ, star (𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)) *
      (w : ℝ → ℂ) (u + (m : ℝ))
  have htsum_ae : ∀ᵐ u ∂volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4)),
      (∑' m : ℤ, ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2) ≠ ⊤ := by
    have hlt := ae_lt_top' (AEMeasurable.tsum fun m ↦ (hw_shift_meas m).eNorm.pow_const 2) (by
      rw [lintegral_tsum fun m ↦ (hw_shift_meas m).eNorm.pow_const 2]
      exact hw_tsum_lint)
    filter_upwards [hlt] with u hu; exact hu.ne
  have hH_zero_all : ∀ k : ℤ, H k =ᵐ[volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))] 0 := by
    intro k
    let g : ℤ → ℝ → ℂ := fun m u ↦
      star (𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)) *
        (w : ℝ → ℂ) (u + (m : ℝ))
    have hg_meas : ∀ m : ℤ, AEStronglyMeasurable (g m)
        (volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))) := fun m ↦
      ((continuous_star.comp ((VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ (integrable_evenCellMode 0 k)).comp
        (continuous_id.add continuous_const))).aestronglyMeasurable.congr
        (ae_of_all _ fun u ↦ by
          change star (𝓕 (evenCellMode 0 k) (u + (m : ℝ))) = _
          rw [fourier_evenCellMode_add_int 0 k m u]
          simp only [Int.cast_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul])).mul
        (hw_shift_meas m)
    have hg_sum_lint : (∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖g m u‖ₑ) ≠ ⊤ := by
      have hpt : ∀ m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖g m u‖ₑ ≤
          ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
            (‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)‖ₑ ^ 2 +
              ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2) / 2 := fun m ↦ by
        refine setLIntegral_mono' measurableSet_Icc fun u _ ↦ ?_
        have h2 : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z ↦ by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg z)]
        have hdiv : ∀ a : ℝ, ENNReal.ofReal (a / 2) = ENNReal.ofReal a / 2 := fun a ↦ by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
            show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
        rw [← ofReal_norm, h2, h2, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← hdiv]
        refine ENNReal.ofReal_le_ofReal ?_; dsimp [g]
        rw [norm_mul, ← Complex.star_def, norm_star]
        nlinarith [two_mul_le_add_sq
          ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)‖
          ‖(w : ℝ → ℂ) (u + (m : ℝ))‖]
      have hle : (∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖g m u‖ₑ) ≤
          (ENNReal.ofReal (1 / 2) + ∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
            ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2) / 2 := by
        calc _ ≤ ∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
                (‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)‖ₑ ^ 2 +
                  ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2) / 2 := tsum_le_tsum hpt
          _ = ∑' m : ℤ, ((∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
                ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)‖ₑ ^ 2) +
                ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
                  ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2) / 2 := by
              refine tsum_congr fun m ↦ ?_; simp_rw [ENNReal.div_eq_inv_mul]
              rw [lintegral_const_mul' _ _ (by norm_num),
                lintegral_add_right' _ ((hw_shift_meas m).eNorm.pow_const 2)]
          _ = _ := by
              simp_rw [ENNReal.div_eq_inv_mul]
              rw [ENNReal.tsum_mul_left, tsum_add]
              congr 1; congr 1; rw [← lintegral_tsum]
              · have h1 : ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), (∑' m : ℤ,
                    ‖𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ)‖ₑ ^ 2) =
                    ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), 1 :=
                  setLIntegral_congr_fun measurableSet_Icc fun u _ ↦
                    tsum_enorm_fourier_shiftedUnitChar_sq k u
                rw [h1, setLIntegral_const, Real.volume_Icc]; norm_num
              · intro m
                exact (((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
                  (innerSL ℝ).continuous₂ (integrable_evenCellMode 0 k)).comp
                  (continuous_id.add continuous_const)).aemeasurable.eNorm.pow_const 2).congr
                  (ae_of_all _ fun u ↦ by
                    have hf0 := fourier_evenCellMode_add_int 0 k m u
                    simp only [Int.cast_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at hf0
                    exact congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ 2) hf0)
      exact ne_top_of_le_ne_top (ENNReal.div_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hw_tsum_lint⟩) (by norm_num)) hle
    have hH_meas : AEStronglyMeasurable (H k)
        (volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))) :=
      AEStronglyMeasurable.tsum hg_meas
    have hH_mem : MemLp (H k) 2 (volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))) :=
      memLp_iff.mpr (by
          have hpt_sq : ∀ᵐ u ∂volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4)),
              ‖H k u‖ₑ ^ 2 ≤ ∑' m : ℤ, ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2 := by
            filter_upwards [htsum_ae] with u hu
            have hcongr : (fun m : ℤ ↦ ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2) =
                fun m : ℤ ↦ ENNReal.ofReal (‖(w : ℝ → ℂ) (u + (m : ℝ))‖ ^ 2) := funext fun m ↦ by
              rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            have hsumm_w := summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) (hcongr ▸ hu)
            have hsumm_c : Summable (fun m : ℤ ↦
                ‖star (𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k)) (m : ℝ))‖ ^ 2) := by
              simpa [norm_star, div_one] using
                summable_norm_fourier_indicator_Icc_sq zero_lt_one (memLp_shiftedUnitChar u k)
            have hts_c :
                (∑' m : ℤ,
                  ‖star (𝓕 ((Set.Icc (0 : ℝ) 1).indicator (shiftedUnitChar u k))
                    (m : ℝ))‖ ^ 2) = 1 := by
              have hts := tsum_norm_fourier_indicator_Icc_sq zero_lt_one (memLp_shiftedUnitChar u k)
              have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by
                rw [Measure.real_def, Real.volume_Icc]; norm_num
              simp only [one_mul, div_one, norm_shiftedUnitChar, one_pow, integral_const,
                smul_eq_mul] at hts
              simp only [norm_star]
              linarith [show (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 by
                simp [Measure.real_def]]
            have hcs := norm_tsum_mul_sq_le hsumm_c hsumm_w; rw [hts_c, one_mul] at hcs
            rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm_w,
              show ‖H k u‖ₑ ^ 2 = ENNReal.ofReal (‖H k u‖ ^ 2) by
                rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]]
            exact ENNReal.ofReal_le_ofReal hcs
          have hle_lint : (∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖H k u‖ₑ ^ 2) ≤
              ∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2 :=
            (lintegral_mono_ae hpt_sq).trans_eq
              (lintegral_tsum fun m ↦ (hw_shift_meas m).eNorm.pow_const 2)
          rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hH_meas]
          simpa using lt_of_le_of_lt hle_lint (lt_top_iff_ne_top.mpr hw_tsum_lint))
    refine ae_zero_Icc_quarter_of_fourier_zero hH_mem fun j ↦ ?_
    have h0 := horth j k; rw [L2.inner_def] at h0
    have hae : (fun t : ℝ ↦ ⟪(dualBandFourierCLM (evenCellBasisVec (j, k)) : ℝ → ℂ) t,
        (w : ℝ → ℂ) t⟫_ℂ) =ᵐ[dualBandMeasure 2]
        fun t : ℝ ↦ star (𝓕 (evenCellMode j k) t) * (w : ℝ → ℂ) t := by
      filter_upwards [coeFn_dualBandFourierCLM_evenCellBasisVec (j, k)] with t ht
      rw [ht, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    rw [integral_congr_ae hae,
      integral_dualBandMeasure_two ((L2.integrable_inner _ _).congr hae)] at h0
    have hterm : ∀ m : ℤ, (∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
        star (𝓕 (evenCellMode j k) (u + (m : ℝ))) * (w : ℝ → ℂ) (u + (m : ℝ))) =
        ∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
          Complex.exp (4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ)) * g m u := fun m ↦ by
      refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      rw [fourier_evenCellMode_add_int j k m u, star_mul]
      simp only [Complex.star_def, ← Complex.exp_conj]
      have harg : (starRingEnd ℂ) (-(4 * Real.pi * Complex.I * (u : ℂ) * (j : ℂ))) =
          4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ) := by
        simp only [map_neg, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      dsimp [g]; rw [harg]; push_cast; ring
    simp_rw [hterm] at h0
    have hmeas_j : ∀ m : ℤ, AEStronglyMeasurable
        (fun u : ℝ ↦ Complex.exp (4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ)) * g m u)
        (volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))) := fun m ↦
      (by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ))).aestronglyMeasurable.mul
        (hg_meas m)
    have hsum_j : (∑' m : ℤ, ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
        ‖Complex.exp (4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ)) * g m u‖ₑ) ≠ ⊤ := by
      have heq : (fun m : ℤ ↦ ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
          ‖Complex.exp (4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ)) * g m u‖ₑ) =
          fun m : ℤ ↦ ∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖g m u‖ₑ := funext fun m ↦ by
        refine setLIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
        rw [eNorm_mul, show 4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ) =
          (((4 * Real.pi * (j : ℝ) * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          enorm_cexp_real_I, one_mul]
      rw [heq]; exact hg_sum_lint
    rw [← integral_tsum hmeas_j hsum_j] at h0
    have hmul : (∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
        ∑' m : ℤ, Complex.exp (4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ)) * g m u) =
        ∫ u in Set.Icc (-1 / 4 : ℝ) (1 / 4),
          Complex.exp (4 * Real.pi * Complex.I * (j : ℝ) * (u : ℂ)) * H k u :=
      setIntegral_congr_fun measurableSet_Icc fun u _ ↦ tsum_mul_left
    rw [hmul] at h0; exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have horth_unit : Orthonormal ℂ (fourierModeIccLp (1 : ℝ)) := by
    rw [orthonormal_iff_ite]; intro m₁ m₂; rw [L2.inner_def]
    have hae : (fun y : ℝ ↦ ⟪(fourierModeIccLp 1 m₁ : ℝ → ℂ) y,
        (fourierModeIccLp 1 m₂ : ℝ → ℂ) y⟫_ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun y : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((m₂ : ℝ) - (m₁ : ℝ)) * y) := by
      filter_upwards [coeFn_fourierModeIccLp 1 m₁, coeFn_fourierModeIccLp 1 m₂] with y hy₁ hy₂
      rw [hy₁, hy₂, RCLike.inner_apply, mul_comm]
      simp only [← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      norm_num; ring
    rw [integral_congr_ae hae, integral_Icc_unit_exp_sub m₁ m₂]
  have hd_unit :
      (Submodule.span ℂ (Set.range (fourierModeIccLp (1 : ℝ)))).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro F hF
    have hzero := ae_zero_Icc_unit_of_fourier_zero (Lp.memLp F) fun m ↦ by
      rw [← inner_fourierModeIccLp_one]
      exact (Submodule.mem_orthogonal _ _).mp hF _ (Submodule.subset_span ⟨m, rfl⟩)
    apply Lp.ext; exact hzero.trans (Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).symm
  let b_unit : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    HilbertBasis.mk horth_unit hd_unit.ge
  have hw_ae_zero : ∀ᵐ u ∂volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4)),
      ∀ m : ℤ, (w : ℝ → ℂ) (u + (m : ℝ)) = 0 := by
    filter_upwards [htsum_ae, ae_all_iff.mpr hH_zero_all] with u hu hHu
    have hcongr : (fun m : ℤ ↦ ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2) =
        fun m : ℤ ↦ ENNReal.ofReal (‖(w : ℝ → ℂ) (u + (m : ℝ))‖ ^ 2) := funext fun m ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hsumm_w := summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) (hcongr ▸ hu)
    let c_seq : lp (fun _ : ℤ ↦ ℂ) 2 :=
      ⟨fun m ↦ (w : ℝ → ℂ) (u + (m : ℝ)), memℓp_gen (by simpa using hsumm_w)⟩
    let F_u := b_unit.repr.symm c_seq
    have hF_coeff : ∀ m : ℤ,
        𝓕 ((Set.Icc (0 : ℝ) 1).indicator (F_u : ℝ → ℂ)) (m : ℝ) = (w : ℝ → ℂ) (u + (m : ℝ)) := by
      intro m
      rw [← inner_fourierModeIccLp_one, show fourierModeIccLp 1 m = b_unit m by simp [b_unit],
        ← b_unit.repr_apply_apply]; simp [F_u, c_seq]
    have hFu_zero : F_u = 0 := by
      let G_u : ℝ → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (y : ℂ)) *
        (F_u : ℝ → ℂ) y
      have hGu_norm : ∀ y : ℝ, ‖G_u y‖ₑ = ‖(F_u : ℝ → ℂ) y‖ₑ := fun y ↦ by
        dsimp [G_u]; rw [eNorm_mul, show 2 * Real.pi * Complex.I * (u : ℂ) * (y : ℂ) =
          (((2 * Real.pi * u * y : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          enorm_cexp_real_I, one_mul]
      have hGu_meas : AEStronglyMeasurable G_u (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        (by fun_prop : Continuous fun y : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (y : ℂ))).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable F_u)
      have hGu_mem : MemLp G_u 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        memLp_iff.mpr (by
          rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hGu_meas]
          simp_rw [hGu_norm]
          rw [← eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable F_u)]
          exact MemLp.eLpNorm_lt_top (Lp.memLp F_u))
      have hGu_zero := ae_zero_Icc_unit_of_fourier_zero hGu_mem fun k ↦ by
        have hHk := hHu k; dsimp [H] at hHk; simp_rw [← hF_coeff] at hHk
        have hts := tsum_star_fourier_Icc_mul (memLp_shiftedUnitChar u k) (Lp.memLp F_u)
        have hint_eq : (∫ y in Set.Icc (0 : ℝ) 1, star (shiftedUnitChar u k y) * (F_u : ℝ → ℂ) y) =
            0 := hts.symm.trans hHk
        have hind : (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪y, (k : ℝ)⟫_ℝ) * Complex.I) •
            (Set.Icc (0 : ℝ) 1).indicator G_u y) =
            (Set.Icc (0 : ℝ) 1).indicator
              (fun y : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪y, (k : ℝ)⟫_ℝ) * Complex.I) • G_u y) := by
          ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_zero]
        rw [Real.fourier_eq', hind, integral_indicator measurableSet_Icc, ← hint_eq]
        refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
        dsimp [G_u, shiftedUnitChar]; rw [← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
        congr 2; simp only [conj_trivial, map_sub, map_mul, map_ofNat,
          map_intCast, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      apply Lp.ext; filter_upwards [hGu_zero,
        Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))] with y hy1 hy2
      dsimp [G_u] at hy1; rw [hy2]; exact (mul_eq_zero.mp hy1).resolve_left (Complex.exp_ne_zero _)
    intro m; have hm : b_unit.repr F_u m = (w : ℝ → ℂ) (u + (m : ℝ)) := by simp [F_u, c_seq]
    rw [hFu_zero, map_zero] at hm; exact hm.symm
  have hnorm_zero : (∫⁻ t, ‖(w : ℝ → ℂ) t‖ₑ ^ 2 ∂(dualBandMeasure 2)) = 0 := by
    rw [hlint_eq]; have hterm : ∀ m : ℤ,
        (∫⁻ u in Set.Icc (-1 / 4 : ℝ) (1 / 4), ‖(w : ℝ → ℂ) (u + (m : ℝ))‖ₑ ^ 2) = 0 := fun m ↦ by
      rw [lintegral_eq_zero_iff' ((hw_shift_meas m).eNorm.pow_const 2)]
      filter_upwards [hw_ae_zero] with u hu; simp [hu m]
    simp_rw [hterm, tsum_zero, mul_zero]
  have h0_ae : (w : ℝ → ℂ) =ᵐ[dualBandMeasure 2] 0 := by
    filter_upwards [(lintegral_eq_zero_iff'
      ((Lp.aestronglyMeasurable w).eNorm.pow_const 2)).mp hnorm_zero] with t ht
    simpa using ht
  apply Lp.ext; exact h0_ae.trans (Lp.coeFn_zero ℂ 2 (dualBandMeasure 2)).symm

private lemma hasSpectralPairMeasure_evenHalfOpenIntervals :
    HasSpectralPairMeasure evenHalfOpenIntervals (dualBandMeasure 2) := by
  let b₁ := HilbertBasis.mk orthonormal_evenCellBasisVec dense_span_evenCellBasisVec.ge
  let b₂ := HilbertBasis.mk orthonormal_dualBandFourier_evenCellBasisVec
    dense_span_dualBandFourier_evenCellBasisVec.ge
  let U : Lp ℂ 2 (volume.restrict evenHalfOpenIntervals) ≃ₗᵢ[ℂ] Lp ℂ 2 (dualBandMeasure 2) :=
    b₁.repr.trans b₂.repr.symm
  have heq : ∀ u, dualBandFourierCLM u = U u := fun u ↦ by
    have hu : u ∈ (Submodule.span ℂ (Set.range evenCellBasisVec)).topologicalClosure := by
      rw [dense_span_evenCellBasisVec]; trivial
    refine ContinuousLinearMap.eqOn_closure_span (f := dualBandFourierCLM)
      (g := U.toLinearIsometry.toContinuousLinearMap) (fun x hx ↦ ?_) hu
    rcases hx with ⟨p, rfl⟩
    change dualBandFourierCLM (evenCellBasisVec p) = b₂.repr.symm (b₁.repr (evenCellBasisVec p))
    have hb1 : b₁ p = evenCellBasisVec p := by simp [b₁]
    have hb2 : b₂ p = dualBandFourierCLM (evenCellBasisVec p) := by simp [b₂]
    rw [← hb2, ← b₂.repr.symm_apply_apply (b₂ p)]
    exact congrArg b₂.repr.symm (by rw [← hb1, b₁.repr_self, b₂.repr_self])
  rw [hasSpectralPairMeasure_iff]
  refine ⟨measurableSet_evenHalfOpenIntervals, inferInstance, ?_, ?_⟩
  · intro f hf₁ hf₂
    have hind_int : Integrable (evenHalfOpenIntervals.indicator f) volume :=
      (integrable_indicator_iff measurableSet_evenHalfOpenIntervals).mpr hf₁
    have hind_mem := (memLp_indicator_iff_restrict
      measurableSet_evenHalfOpenIntervals.nullMeasurableSet).mpr hf₂
    have hfour_vol : MemLp (𝓕 (evenHalfOpenIntervals.indicator f)) 2 volume :=
      (Lp.memLp (𝓕 (hind_mem.toLp (evenHalfOpenIntervals.indicator f)))).ae_eq
        (MeasureTheory.Integrable.coeFn_fourier_toLp hind_int hind_mem)
    refine ⟨(hfour_vol.smul_measure ENNReal.ofReal_ne_top).mono_measure
      (dualBandMeasure_le_smul_volume 2), ?_⟩
    have hext : extendZeroLp measurableSet_evenHalfOpenIntervals (hf₂.toLp f) =
        hind_mem.toLp (evenHalfOpenIntervals.indicator f) := by
      apply Lp.ext
      refine (coeFn_extendZeroLp measurableSet_evenHalfOpenIntervals (hf₂.toLp f)).trans
        (EventuallyEq.trans ?_ hind_mem.coeFn_toLp.symm)
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {x : ℝ | ¬ evenHalfOpenIntervals.indicator (hf₂.toLp f) x =
          evenHalfOpenIntervals.indicator f x} =
          {x : ℝ | ¬ (hf₂.toLp f : ℝ → ℂ) x = f x} ∩ evenHalfOpenIntervals := by
        ext x; by_cases hx : x ∈ evenHalfOpenIntervals <;> simp [hx]
      rw [hsub, ← Measure.restrict_apply' measurableSet_evenHalfOpenIntervals]
      exact ae_iff.mp hf₂.coeFn_toLp
    have hac : dualBandMeasure 2 ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
      le_zero_iff.mp ((dualBandMeasure_le_smul_volume 2 s).trans (by simp [hs0]))
    have hae_clm : (dualBandFourierCLM (hf₂.toLp f) : ℝ → ℂ) =ᵐ[dualBandMeasure 2]
        𝓕 (evenHalfOpenIntervals.indicator f) := by
      change (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (dualBandMeasure_le_smul_volume 2)
        (Lp.fourierTransformₗᵢ ℝ ℂ
          (extendZeroLp measurableSet_evenHalfOpenIntervals (hf₂.toLp f))) : ℝ → ℂ) =ᵐ[_] _
      rw [hext]; exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
        (dualBandMeasure_le_smul_volume 2) _).trans
        (ae_iff.mpr (hac (ae_iff.mp
          (MeasureTheory.Integrable.coeFn_fourier_toLp hind_int hind_mem))))
    have hnorm_lhs : ‖dualBandFourierCLM (hf₂.toLp f)‖ ^ 2 =
        ∫ t, ‖𝓕 (evenHalfOpenIntervals.indicator f) t‖ ^ 2 ∂(dualBandMeasure 2) := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      change Complex.reCLM (∫ t, ⟪(dualBandFourierCLM (hf₂.toLp f) : ℝ → ℂ) t,
        (dualBandFourierCLM (hf₂.toLp f) : ℝ → ℂ) t⟫_ℂ ∂(dualBandMeasure 2)) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_; filter_upwards [hae_clm] with t ht
      rw [ht, Complex.reCLM_apply, RCLike.inner_apply, RCLike.mul_conj]; norm_cast
    have hnorm_rhs : ‖hf₂.toLp f‖ ^ 2 = ∫ x in evenHalfOpenIntervals, ‖f x‖ ^ 2 ∂volume := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      change Complex.reCLM (∫ x in evenHalfOpenIntervals,
        ⟪(hf₂.toLp f : ℝ → ℂ) x, (hf₂.toLp f : ℝ → ℂ) x⟫_ℂ) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_; filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx, Complex.reCLM_apply, RCLike.inner_apply, RCLike.mul_conj]; norm_cast
    rw [← hnorm_lhs, ← hnorm_rhs, heq, U.norm_map]
  · let M : Submodule ℂ (Lp ℂ 2 (dualBandMeasure 2)) :=
      { carrier := {g : Lp ℂ 2 (dualBandMeasure 2) | ∃ f : ℝ → ℂ,
          IntegrableOn f evenHalfOpenIntervals volume ∧
          MemLp f 2 (volume.restrict evenHalfOpenIntervals) ∧
          (g : ℝ → ℂ) =ᵐ[dualBandMeasure 2] 𝓕 (evenHalfOpenIntervals.indicator f)}
        zero_mem' := ⟨0, integrableOn_zero, MemLp.zero, by
          have h0 : 𝓕 (evenHalfOpenIntervals.indicator (0 : ℝ → ℂ)) = 0 := by
            ext ξ; simp [Real.fourier_eq']
          rw [h0]; exact Lp.coeFn_zero _ _ _⟩
        add_mem' := by
          rintro g₁ g₂ ⟨f₁, hf₁1, hf₁2, hae₁⟩ ⟨f₂, hf₂1, hf₂2, hae₂⟩
          refine ⟨f₁ + f₂, hf₁1.add hf₂1, hf₁2.add hf₂2, ?_⟩
          have hfour_add : 𝓕 (evenHalfOpenIntervals.indicator (f₁ + f₂)) =
              𝓕 (evenHalfOpenIntervals.indicator f₁) + 𝓕 (evenHalfOpenIntervals.indicator f₂) := by
            ext ξ
            have h1 : Integrable (evenHalfOpenIntervals.indicator f₁) volume :=
              (integrable_indicator_iff measurableSet_evenHalfOpenIntervals).mpr hf₁1
            have h2 : Integrable (evenHalfOpenIntervals.indicator f₂) volume :=
              (integrable_indicator_iff measurableSet_evenHalfOpenIntervals).mpr hf₂1
            have hind_eq : evenHalfOpenIntervals.indicator (f₁ + f₂) =
                evenHalfOpenIntervals.indicator f₁ + evenHalfOpenIntervals.indicator f₂ := by
              ext x; by_cases hx : x ∈ evenHalfOpenIntervals <;> simp [hx]
            rw [hind_eq]
            exact congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar
              (innerSL ℝ).continuous₂ h1 h2) ξ
          rw [hfour_add]
          filter_upwards [Lp.coeFn_add g₁ g₂, hae₁, hae₂] with t ht h1 h2
          rw [ht, Pi.add_apply, Pi.add_apply, h1, h2]
        smul_mem' := by
          rintro c g ⟨f, hf1, hf2, hae⟩
          refine ⟨c • f, hf1.smul c, hf2.const_smul c, ?_⟩
          have hfour_smul : 𝓕 (evenHalfOpenIntervals.indicator (c • f)) =
              c • 𝓕 (evenHalfOpenIntervals.indicator f) := by
            ext ξ; simp only [Real.fourier_eq', Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            by_cases hx : x ∈ evenHalfOpenIntervals <;> simp [hx]; ring
          rw [hfour_smul]
          filter_upwards [Lp.coeFn_smul c g, hae] with t ht h1
          rw [ht, Pi.smul_apply, Pi.smul_apply, h1] }
    have hspan : Submodule.span ℂ
        (Set.range fun p ↦ dualBandFourierCLM (evenCellBasisVec p)) ≤ M := by
      rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩
      refine ⟨evenCellMode p.1 p.2, (integrable_evenCellMode p.1 p.2).integrableOn,
        (memLp_evenCellMode p.1 p.2).restrict _, ?_⟩
      rw [indicator_evenHalfOpen_evenCellMode]
      exact coeFn_dualBandFourierCLM_evenCellBasisVec p
    have htop : M.topologicalClosure = ⊤ :=
      top_unique (dense_span_dualBandFourier_evenCellBasisVec.symm.trans_le
        (Submodule.topologicalClosure_mono hspan))
    intro g
    have hg : g ∈ (M.topologicalClosure : Set (Lp ℂ 2 (dualBandMeasure 2))) := by
      rw [htop]; trivial
    rw [Submodule.topologicalClosure_coe] at hg
    exact hg

/-- `(puncturedEvenIntervals, dualBandMeasure 2)` forms a spectral pair on `ℝ`. -/
theorem hasSpectralPairMeasure_puncturedEvenIntervals :
    HasSpectralPairMeasure puncturedEvenIntervals (dualBandMeasure 2) :=
  hasSpectralPairMeasure_evenHalfOpenIntervals.congr_ae
    isOpen_puncturedEvenIntervals.measurableSet ae_eq_puncturedEvenIntervals.symm

/-! ### Counterexamples to literal pointwise set equalities -/

private lemma neg_three_halves_mem_puncturedEvenIntervals :
    (-3 / 2 : ℝ) ∈ puncturedEvenIntervals := by
  refine ⟨Set.mem_iUnion.mpr ⟨(-1 : ℤ), ?_, ?_⟩, ?_⟩ <;> norm_num

private lemma one_half_notMem_puncturedEvenIntervals :
    (1 / 2 : ℝ) ∉ puncturedEvenIntervals := by
  simp [puncturedEvenIntervals_def]

/-- Refutation of literal set inclusion `Ω + kp ⊆ Ω` in Proposition 2.5(i) (`\label{pr1}`):
`-3 / 2 ∈ Ω`, whereas `1 * 2 + (-3 / 2) = 1 / 2 ∉ Ω`. -/
theorem not_vadd_subset_puncturedEvenIntervals :
    ¬ (((1 : ℤ) : ℝ) * (2 : ℝ) +ᵥ puncturedEvenIntervals ⊆ puncturedEvenIntervals) := by
  intro hsub; apply one_half_notMem_puncturedEvenIntervals; apply hsub
  refine ⟨-3 / 2, neg_three_halves_mem_puncturedEvenIntervals, by norm_num⟩

/-- Refutation of literal set equality `Ω = Ω₀ + pℤ` in Proposition 2.5(ii) (`\label{pr1}`):
`5 / 2 ∈ Ω`, whereas `5 / 2 ∉ periodSlice Ω 2 + 2ℤ`. -/
theorem puncturedEvenIntervals_ne_periodSlice_add :
    puncturedEvenIntervals ≠
      ⋃ k : ℤ, ((k : ℝ) * (2 : ℝ)) +ᵥ periodSlice puncturedEvenIntervals 2 := by
  intro heq
  have h52 : (5 / 2 : ℝ) ∈ puncturedEvenIntervals := by
    refine ⟨Set.mem_iUnion.mpr ⟨(1 : ℤ), ?_, ?_⟩, ?_⟩ <;> norm_num
  rw [heq] at h52
  obtain ⟨k, y, hy, hky⟩ := by
    simpa only [Set.mem_iUnion, Set.mem_vadd_set, vadd_eq_add] using h52
  rw [mem_periodSlice_iff] at hy; norm_num at hy
  have hk_gt : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
  have hk_le : k ≤ (1 : ℤ) := by
    have : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    omega
  have hk1 : k = 1 := by omega
  subst hk1
  exact one_half_notMem_puncturedEvenIntervals ((by linarith : y = 1 / 2) ▸ hy.1)

/-- Refutation of literal pointwise set union `⋃ n, Ω_n = Ω` in Proposition 2.6(i) (`\label{pr2}`):
`⋃ n, approxDomain Ω 2 n = Ω₀ + 2ℤ ≠ Ω`. -/
theorem puncturedEvenIntervals_ne_iUnion_approxDomain :
    puncturedEvenIntervals ≠ ⋃ n : ℕ, approxDomain puncturedEvenIntervals 2 n := by
  have hunion : (⋃ n : ℕ, approxDomain puncturedEvenIntervals 2 n) =
      ⋃ k : ℤ, ((k : ℝ) * (2 : ℝ)) +ᵥ periodSlice puncturedEvenIntervals 2 := by
    ext x
    simp only [approxDomain_def, mem_symmIntervalFinset_iff, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, l, _, hx⟩ ↦ ⟨l, hx⟩, fun ⟨k, hx⟩ ↦ ⟨k.natAbs, k, by omega, hx⟩⟩
  rw [hunion]
  exact puncturedEvenIntervals_ne_periodSlice_add

/-- Refutation of literal set equality `Ω = Ω̃` in Lemma 2.15 (`\label{lem8}`):
`1 / 2 ∈ periodCompletion Ω 2`, whereas `1 / 2 ∉ Ω`. -/
theorem puncturedEvenIntervals_ne_periodCompletion :
    puncturedEvenIntervals ≠ periodCompletion puncturedEvenIntervals 2 := by
  intro heq; apply one_half_notMem_puncturedEvenIntervals
  rw [heq, periodCompletion_def]
  refine Set.mem_iUnion.mpr ⟨(0 : ℤ), 1 / 2, Or.inl ?_, by simp⟩
  rw [mem_periodSlice_iff]
  refine ⟨mem_periodShiftUnion_iff.mpr ⟨(1 : ℤ), -3 / 2,
    neg_three_halves_mem_puncturedEvenIntervals, by norm_num⟩, by norm_num, by norm_num⟩

end Papers.arxiv_2510_23754
