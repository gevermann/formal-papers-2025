module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ingrid Vukusic,
"A Lebesgue variant of the additive square problem", arXiv:2506.21200 (v1),
https://arxiv.org/abs/2506.21200. Original paper copyright (c) 2025 Ingrid Vukusic, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or copyright holder is implied. See Papers/arxiv-2506.21200/README.md.
-/

public import Papers.arxiv_2506_21200.ContinuityDichotomy

import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2506_21200.LebesgueDensity

/-!
# Inavoidability of Lebesgue Additive Squares (`arxiv-2506.21200`)

This module proves under standard Lean axioms that Lebesgue additive squares cannot be avoided by
Lebesgue measurable functions taking only finitely many real values: for every Lebesgue measurable
(`NullMeasurable`) function $f : \mathbb{R} \to \mathbb{R}$ whose range is finite, there exist
$x \in \mathbb{R}$ and $y > 0$ such that
$$\int_x^{x+y} f \, d\lambda = \int_{x+y}^{x+2y} f \, d\lambda.$$
Combining the intermediate-value continuity dichotomy with quantitative high-density interval
extraction from Lebesgue's density theorem, we first rule out `AvoidsLebesgueAdditiveSquares` for
functions valued in $[0, 1]$ whose zero fiber has positive Lebesgue measure, and then deduce the
general finite-range theorem by strong induction on alphabet size after null-fiber elimination and
min-max affine normalization. We conclude with a genuinely three-valued periodic measurable witness
(`periodicThreeStep`) and a bounded measurable counterexample (`Real.arctan`) demonstrating that
finiteness of the range cannot be weakened to boundedness.

## Main declarations

- `Papers.«arxiv-2506.21200».not_avoidsLebesgueAdditiveSquares_of_mem_Icc_of_preimage_zero_ne_zero`:
  no Lebesgue measurable function $f : \mathbb{R} \to [0, 1]$ with $\lambda(f^{-1}(\{0\})) \ne 0$
  satisfies `AvoidsLebesgueAdditiveSquares`.
- `Papers.«arxiv-2506.21200».not_avoidsLebesgueAdditiveSquares_of_mapsTo_finset`: no Lebesgue
  measurable function $f : \mathbb{R} \to \mathbb{R}$ taking values in a finite set
  $S : \mathrm{Finset}\ \mathbb{R}$ satisfies `AvoidsLebesgueAdditiveSquares`.
- `Papers.«arxiv-2506.21200».exists_intervalIntegral_eq_of_mapsTo_finset`: explicit finite-alphabet
  form producing $x \in \mathbb{R}$ and $y > 0$ with equal adjacent interval integrals.
- `Papers.«arxiv-2506.21200».exists_intervalIntegral_eq_of_finite_range`: every Lebesgue measurable
  (`NullMeasurable`) function $f : \mathbb{R} \to \mathbb{R}$ with finite range admits $x \in
  \mathbb{R}$ and $y > 0$ with $\int_x^{x+y} f = \int_{x+y}^{x+2y} f$.
- `Papers.«arxiv-2506.21200».not_avoidsLebesgueAdditiveSquares_of_finite_range`: negative answer to
  the Lebesgue additive square avoidance question for finite-range Lebesgue measurable functions.
- `Papers.«arxiv-2506.21200».exists_intervalIntegral_eq_of_measurable_of_finite_range`:
  specialization of `exists_intervalIntegral_eq_of_finite_range` to Borel measurable functions
  (`Measurable f`).
- `Papers.«arxiv-2506.21200».periodicThreeStep`: periodic three-valued Borel measurable function
  taking values `{0, 1, 2}` on fractional-part thirds, with
  `Papers.«arxiv-2506.21200».periodicThreeStep_def`,
  `Papers.«arxiv-2506.21200».periodicThreeStep_apply`, and intended-domain witness
  `Papers.«arxiv-2506.21200».periodicThreeStep_witness`.
- `Papers.«arxiv-2506.21200».exists_bounded_nullMeasurable_forall_intervalIntegral_ne`: sharpness of
  the finite-range hypothesis, witnessed by `Real.arctan`.

## Source correspondence

References to `addSquareLeb_arxiv.tex` (`arXiv:2506.21200v1`):
- Abstract (lines 76–80): `Papers.«arxiv-2506.21200».exists_intervalIntegral_eq_of_mapsTo_finset`.
- Section 1, `\label{eq:avoid_square}` (lines 112–121):
  `Papers.«arxiv-2506.21200».not_avoidsLebesgueAdditiveSquares_of_finite_range`,
  `Papers.«arxiv-2506.21200».not_avoidsLebesgueAdditiveSquares_of_mapsTo_finset`.
- Section 2, `\label{thm:lebSquares}` (lines 136–143):
  `Papers.«arxiv-2506.21200».exists_intervalIntegral_eq_of_finite_range`,
  `Papers.«arxiv-2506.21200».exists_intervalIntegral_eq_of_measurable_of_finite_range`.
- Section 2, normalized `[0, 1]` density-shift step in the proof of `\label{thm:lebSquares}`
  (lines 227–284):
  `Papers.«arxiv-2506.21200».not_avoidsLebesgueAdditiveSquares_of_mem_Icc_of_preimage_zero_ne_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_21200

open MeasureTheory

/-! ### Normalized `[0, 1]` density-shift obstruction -/

private lemma intervalIntegral_le_of_mem_Icc_of_preimage_zero_density {g : ℝ → ℝ}
    (hg_meas : NullMeasurable g volume)
    (hg_mem : ∀ t : ℝ, g t ∈ Set.Icc (0 : ℝ) 1)
    {a d ε : ℝ} (hd : 0 ≤ d)
    (hdens : d * (1 - ε) ≤ volume.real (g ⁻¹' {0} ∩ Set.Icc a (a + d))) :
    ∫ t in a..(a + d), g t ≤ ε * d := by
  have hg_bdd : Bornology.IsBounded (Set.range g) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr hg_mem)
  let I : Set ℝ := Set.Icc a (a + d)
  let A₁ : Set ℝ := g ⁻¹' {0}
  have hA₁ : NullMeasurableSet A₁ volume := hg_meas (measurableSet_singleton 0)
  let B : Set ℝ := toMeasurable volume A₁
  have hB : MeasurableSet B := measurableSet_toMeasurable volume A₁
  have hAB : A₁ ⊆ B := subset_toMeasurable volume A₁
  have hBA : B =ᵐ[volume] A₁ := hA₁.toMeasurable_ae_eq
  have hae_le : g ≤ᵐ[volume.restrict I] Bᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
    refine ae_restrict_of_ae (hBA.mono fun t ht ↦ ?_)
    by_cases htB : t ∈ B
    · have htA : g t = 0 := ht.mp htB
      simp [htB, htA]
    · simp [htB, (hg_mem t).2]
  have hg_intI : IntegrableOn g I volume :=
    integrableOn_Icc_of_nullMeasurable_of_isBounded hg_meas hg_bdd a (a + d)
  have h1_intI : IntegrableOn (Bᶜ.indicator fun _ ↦ (1 : ℝ)) I volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator hB.compl
  have hint_le : (∫ t in a..(a + d), g t) ≤ volume.real (I \ B) := by
    rw [intervalIntegral_eq_setIntegral_Icc_of_le (by linarith)]
    calc
      (∫ t in I, g t) ≤ ∫ t in I, Bᶜ.indicator (fun _ ↦ (1 : ℝ)) t :=
        integral_mono_ae hg_intI h1_intI hae_le
      _ = ∫ t in I ∩ Bᶜ, (1 : ℝ) := setIntegral_indicator hB.compl
      _ = volume.real (I \ B) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Set.sdiff_eq]
  have hIB_fin : volume (I ∩ B) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top).ne
  have hIdiff_fin : volume (I \ B) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_Icc_lt_top).ne
  have hpart : volume.real (I ∩ B) + volume.real (I \ B) = d := by
    have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff I hB (μ := volume))
    rw [ENNReal.toReal_add hIB_fin hIdiff_fin] at hsum
    have hvolI : (volume I).toReal = d := by
      simp only [I, Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal hd]
    simp only [measureReal_def]
    linarith
  have hmono : volume.real (A₁ ∩ I) ≤ volume.real (I ∩ B) := by
    refine measureReal_mono ?_ hIB_fin
    intro t ht
    exact ⟨ht.2, hAB ht.1⟩
  linarith

private lemma not_forall_intervalIntegral_gt_of_mem_Icc_of_preimage_zero_inter_Icc_ne_zero
    {g : ℝ → ℝ}
    (hg_meas : NullMeasurable g volume)
    (hg_mem : ∀ t : ℝ, g t ∈ Set.Icc (0 : ℝ) 1)
    (hg_zero : volume (g ⁻¹' {0} ∩ Set.Icc (0 : ℝ) 1) ≠ 0)
    (hgt : ∀ x y : ℝ, 0 < y → ∫ t in (x + y)..(x + 2 * y), g t < ∫ t in x..(x + y), g t) :
    False := by
  have hg_bdd : Bornology.IsBounded (Set.range g) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr hg_mem)
  have hg_int : ∀ p q : ℝ, IntervalIntegrable g volume p q :=
    intervalIntegrable_of_nullMeasurable_of_isBounded hg_meas hg_bdd
  have hg_nonneg : ∀ p q : ℝ, p ≤ q → 0 ≤ ∫ t in p..q, g t := fun p q hpq ↦
    intervalIntegral.integral_nonneg hpq fun t _ ↦ (hg_mem t).1
  let c : ℝ := ∫ t in (1 : ℝ)..2, g t
  have hc_pos : 0 < c := by
    have h23_nonneg : 0 ≤ ∫ t in (2 : ℝ)..3, g t := hg_nonneg 2 3 (by norm_num)
    have h23_lt : ∫ t in (2 : ℝ)..3, g t < c := by
      simpa only [c, show (1 : ℝ) + 1 = 2 by norm_num,
        show (1 : ℝ) + 2 * 1 = 3 by norm_num] using hgt 1 1 zero_lt_one
    linarith
  obtain ⟨x₀, hx₀, r, hr, hdens⟩ :=
    exists_mem_Ioo_and_pos_le_volumeReal_inter_Icc hg_zero
      (by positivity : 0 < c / 6) (by positivity : (0 : ℝ) < 1 / 4)
  let a : ℝ := x₀ - r
  let d : ℝ := 2 * r
  have hd_pos : 0 < d := by linarith [hr.1]
  have hd_lt : d < 1 / 2 := by linarith [hr.2]
  have ha_lt : a < 1 := by linarith [hx₀.2, hr.1]
  have hI₀ : ∫ t in a..(a + d), g t ≤ c / 6 * d := by
    refine intervalIntegral_le_of_mem_Icc_of_preimage_zero_density hg_meas hg_mem hd_pos.le ?_
    have hab : a + d = x₀ + r := by simp only [a, d]; ring
    simpa only [a, d, hab] using hdens
  have hshift : ∀ k : ℕ, ∫ t in (a + k * d)..(a + (k + 1 : ℕ) * d), g t ≤ c / 6 * d := by
    intro k
    induction k with
    | zero => simpa using hI₀
    | succ k ih =>
      have hk1 : a + ((k + 1 : ℕ) : ℝ) * d = (a + k * d) + d := by push_cast; ring
      have hk2 : a + ((k + 1 + 1 : ℕ) : ℝ) * d = (a + k * d) + 2 * d := by push_cast; ring
      have hgt_k := hgt (a + k * d) d hd_pos
      rw [← hk1, ← hk2] at hgt_k
      exact hgt_k.le.trans ih
  let k₀ : ℕ := ⌊(1 - a) / d⌋₊
  let N : ℕ := ⌈1 / d⌉₊ + 1
  have hk₀_le : a + k₀ * d ≤ 1 := by
    have hfl : (k₀ : ℝ) ≤ (1 - a) / d :=
      Nat.floor_le (div_nonneg (by linarith) hd_pos.le)
    have hmul : (k₀ : ℝ) * d ≤ 1 - a := (le_div_iff₀ hd_pos).mp hfl
    linarith
  have hk₀_gt : 1 < a + ((k₀ : ℝ) + 1) * d := by
    have hlt : (1 - a) / d < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one ((1 - a) / d)
    have hmul : 1 - a < ((k₀ : ℝ) + 1) * d := (div_lt_iff₀ hd_pos).mp hlt
    linarith
  have hceil_ge : 1 ≤ (⌈1 / d⌉₊ : ℝ) * d :=
    (div_le_iff₀ hd_pos).mp (Nat.le_ceil (1 / d))
  have hN_gt2 : 2 < a + ((k₀ + N : ℕ) : ℝ) * d := by
    have hexp : a + ((k₀ + N : ℕ) : ℝ) * d =
        (a + ((k₀ : ℝ) + 1) * d) + (⌈1 / d⌉₊ : ℝ) * d := by
      simp only [N]
      push_cast
      ring
    linarith
  let u : ℕ → ℝ := fun i ↦ a + ((k₀ + i : ℕ) : ℝ) * d
  have hc_le_u : c ≤ ∫ t in u 0..u N, g t := by
    have hu0 : u 0 ≤ 1 := by simpa [u] using hk₀_le
    have huN : 2 ≤ u N := by simpa [u] using hN_gt2.le
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hg_int (u 0) 1)
      (hg_int 1 (u N))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hg_int 1 2)
      (hg_int 2 (u N))
    have hleft_nn : 0 ≤ ∫ t in u 0..1, g t := hg_nonneg (u 0) 1 hu0
    have hright_nn : 0 ≤ ∫ t in 2..u N, g t := hg_nonneg 2 (u N) huN
    linarith
  have hu_le_N : ∫ t in u 0..u N, g t ≤ (N : ℝ) * (c / 6 * d) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals (fun i _ ↦ hg_int (u i) (u (i + 1)))]
    calc
      (∑ i ∈ Finset.range N, ∫ t in u i..u (i + 1), g t)
          ≤ ∑ _i ∈ Finset.range N, (c / 6 * d) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hui1 : u (i + 1) = a + ((k₀ + i + 1 : ℕ) : ℝ) * d := by
          simp only [u, Nat.add_assoc]
        rw [hui1]
        exact hshift (k₀ + i)
      _ = (N : ℝ) * (c / 6 * d) := by simp
  have hNd_lt : (N : ℝ) * d < 3 := by
    have hceil_lt : (⌈1 / d⌉₊ : ℝ) < 1 / d + 1 :=
      Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / d)
    have hN_lt : (N : ℝ) < 1 / d + 2 := by
      simp only [N]
      push_cast
      linarith
    have hmul : (N : ℝ) * d < (1 / d + 2) * d := mul_lt_mul_of_pos_right hN_lt hd_pos
    have hsimp : (1 / d + 2) * d = 1 + 2 * d := by field_simp [hd_pos.ne']
    linarith
  have hprod_lt : (N : ℝ) * (c / 6 * d) < c / 2 := by
    calc
      (N : ℝ) * (c / 6 * d) = (c / 6) * ((N : ℝ) * d) := by ring
      _ < (c / 6) * 3 := mul_lt_mul_of_pos_left hNd_lt (by positivity)
      _ = c / 2 := by ring
  linarith

private lemma not_forall_intervalIntegral_gt_of_mem_Icc_of_preimage_zero_ne_zero {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume)
    (hf_mem : ∀ t : ℝ, f t ∈ Set.Icc (0 : ℝ) 1)
    (hA₀ : volume (f ⁻¹' {0}) ≠ 0)
    (hgt : ∀ x y : ℝ, 0 < y → ∫ t in (x + y)..(x + 2 * y), f t < ∫ t in x..(x + y), f t) :
    False := by
  have hcover : f ⁻¹' {0} = ⋃ n : ℤ, f ⁻¹' {0} ∩ Set.Icc (n : ℝ) (n + 1) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ht ↦ ⟨⌊t⌋, ht, Int.floor_le t, (Int.lt_floor_add_one t).le⟩,
      fun ⟨_, ht, _⟩ ↦ ht⟩
  have hex_n : ∃ n : ℤ, volume (f ⁻¹' {0} ∩ Set.Icc (n : ℝ) (n + 1)) ≠ 0 := by
    by_contra! hall
    exact hA₀ (hcover ▸ measure_iUnion_null_iff.mpr hall)
  obtain ⟨n, hn⟩ := hex_n
  let g : ℝ → ℝ := fun t ↦ f (t + n)
  have hg_meas : NullMeasurable g volume :=
    hf_meas.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (n : ℝ)).quasiMeasurePreserving
  have hg_mem : ∀ t : ℝ, g t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ hf_mem (t + n)
  have hg_zero : volume (g ⁻¹' {0} ∩ Set.Icc (0 : ℝ) 1) ≠ 0 := by
    have hpre : (· + (n : ℝ)) ⁻¹' (f ⁻¹' {0} ∩ Set.Icc (n : ℝ) (n + 1)) =
        g ⁻¹' {0} ∩ Set.Icc (0 : ℝ) 1 := by
      ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Icc, g]
      exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, by linarith, by linarith⟩,
        fun ⟨h0, h1, h2⟩ ↦ ⟨h0, by linarith, by linarith⟩⟩
    rw [← hpre, measure_preimage_add_right]
    exact hn
  have hg_gt : ∀ x y : ℝ, 0 < y → ∫ t in (x + y)..(x + 2 * y), g t < ∫ t in x..(x + y), g t := by
    intro x y hy
    simp only [g]
    rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
    have h1 : x + y + (n : ℝ) = (x + n) + y := by ring
    have h2 : x + 2 * y + (n : ℝ) = (x + n) + 2 * y := by ring
    rw [h1, h2]
    exact hgt (x + n) y hy
  exact not_forall_intervalIntegral_gt_of_mem_Icc_of_preimage_zero_inter_Icc_ne_zero
    hg_meas hg_mem hg_zero hg_gt

/-- No Lebesgue measurable (`NullMeasurable`) function `f : ℝ → ℝ` valued in `[0, 1]` whose zero
preimage `f ⁻¹' {0}` has nonzero Lebesgue measure can avoid Lebesgue additive squares. -/
theorem not_avoidsLebesgueAdditiveSquares_of_mem_Icc_of_preimage_zero_ne_zero {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume)
    (hf_mem : ∀ t : ℝ, f t ∈ Set.Icc (0 : ℝ) 1)
    (hA₀ : volume (f ⁻¹' {0}) ≠ 0) :
    ¬ AvoidsLebesgueAdditiveSquares f := by
  intro havoid
  have hf_bdd : Bornology.IsBounded (Set.range f) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr hf_mem)
  rcases havoid.forall_lt_or_forall_gt hf_meas hf_bdd with hlt | hgt
  · let f' : ℝ → ℝ := fun t ↦ f (-t)
    have hmap_neg : Measure.map Neg.neg (volume : Measure ℝ) = volume := by
      have hmul := Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)
      have hfn : ((-1 : ℝ) * ·) = (Neg.neg : ℝ → ℝ) := funext neg_one_mul
      simpa only [hfn, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul] using hmul
    have hf'_meas : NullMeasurable f' volume :=
      hf_meas.comp_quasiMeasurePreserving (MeasurePreserving.quasiMeasurePreserving
        ⟨measurable_neg, hmap_neg⟩)
    have hf'_mem : ∀ t : ℝ, f' t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ hf_mem (-t)
    have hA₀' : volume (f' ⁻¹' {0}) ≠ 0 := by
      have hpre : f' ⁻¹' {0} = ((-1 : ℝ) * ·) ⁻¹' (f ⁻¹' {0}) := by
        ext t
        simp [f']
      rw [hpre, Real.volume_preimage_mul_left (by norm_num)]
      simpa using hA₀
    have hgt' : ∀ x y : ℝ, 0 < y →
        ∫ t in (x + y)..(x + 2 * y), f' t < ∫ t in x..(x + y), f' t := by
      intro x y hy
      simp only [f']
      rw [intervalIntegral.integral_comp_neg, intervalIntegral.integral_comp_neg]
      have h1 : -(x + y) = -(x + 2 * y) + y := by ring
      have h2 : -x = -(x + 2 * y) + 2 * y := by ring
      rw [h1, h2]
      exact hlt (-(x + 2 * y)) y hy
    exact not_forall_intervalIntegral_gt_of_mem_Icc_of_preimage_zero_ne_zero
      hf'_meas hf'_mem hA₀' hgt'
  · exact not_forall_intervalIntegral_gt_of_mem_Icc_of_preimage_zero_ne_zero
      hf_meas hf_mem hA₀ hgt

/-! ### Finite-alphabet induction and inavoidability of Lebesgue additive squares -/

/-- No Lebesgue measurable (`NullMeasurable`) function `f : ℝ → ℝ` taking values in a finite set
`S : Finset ℝ` can avoid Lebesgue additive squares. -/
theorem not_avoidsLebesgueAdditiveSquares_of_mapsTo_finset {S : Finset ℝ} {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume) (hfS : ∀ t : ℝ, f t ∈ S) :
    ¬ AvoidsLebesgueAdditiveSquares f := by
  classical
  have key : ∀ n : ℕ, ∀ {T : Finset ℝ} {g : ℝ → ℝ}, T.card = n →
      NullMeasurable g volume → (∀ t : ℝ, g t ∈ T) → ¬ AvoidsLebesgueAdditiveSquares g := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T g hcard hg_meas hgT hg_avoid
      by_cases hn1 : n ≤ 1
      · have hcard1 : T.card ≤ 1 := hcard ▸ hn1
        have hg_const : g = fun _ ↦ g 0 := by
          ext t
          exact Finset.card_le_one.mp hcard1 (g t) (hgT t) (g 0) (hgT 0)
        exact not_avoidsLebesgueAdditiveSquares_const (g 0) (hg_const ▸ hg_avoid)
      · have hn2 : 2 ≤ T.card := by omega
        by_cases hnull : ∃ v ∈ T, volume (g ⁻¹' {v}) = 0
        · obtain ⟨v, hvT, hv0⟩ := hnull
          let T' : Finset ℝ := T.erase v
          have hT'_card_lt : T'.card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hvT
          have hT'_pos : 0 < T'.card := by
            have herase : T'.card = T.card - 1 := Finset.card_erase_of_mem hvT
            omega
          obtain ⟨w, hwT'⟩ := Finset.card_pos.mp hT'_pos
          let g' : ℝ → ℝ := fun t ↦ if g t = v then w else g t
          have hae : g =ᵐ[volume] g' := by
            rw [Filter.EventuallyEq, ae_iff]
            refine measure_mono_null (fun t (ht : g t ≠ g' t) ↦ ?_) hv0
            change g t = v
            by_contra hgv
            exact ht (by simp only [g', hgv, ↓reduceIte])
          have hg'_meas : NullMeasurable g' volume := hg_meas.congr hae
          have hg'T' : ∀ t : ℝ, g' t ∈ T' := by
            intro t
            simp only [g']
            split_ifs with htv
            · exact hwT'
            · exact Finset.mem_erase.mpr ⟨htv, hgT t⟩
          exact ih T'.card hT'_card_lt rfl hg'_meas hg'T' (hg_avoid.congr_ae hae)
        · push Not at hnull
          have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
          let vmin : ℝ := T.min' hT_ne
          let vmax : ℝ := T.max' hT_ne
          have hlt : vmin < vmax := by
            refine lt_of_le_of_ne (T.min'_le vmax (T.max'_mem hT_ne)) fun heq ↦ ?_
            have hsub : T ⊆ {vmin} := by
              intro x hx
              rw [Finset.mem_singleton]
              linarith [T.min'_le x hx, T.le_max' x hx]
            have hle1 : T.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
            omega
          have hdiff_pos : 0 < vmax - vmin := sub_pos.mpr hlt
          let α : ℝ := (vmax - vmin)⁻¹
          let β : ℝ := -(α * vmin)
          let g₀ : ℝ → ℝ := fun t ↦ α * g t + β
          have hg_fin : (Set.range g).Finite :=
            T.finite_toSet.subset (Set.range_subset_iff.mpr hgT)
          have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
            intervalIntegrable_of_nullMeasurable_of_finite_range hg_meas hg_fin
          have hα_ne : α ≠ 0 := inv_ne_zero hdiff_pos.ne'
          have hg₀_avoid : AvoidsLebesgueAdditiveSquares g₀ :=
            hg_avoid.affine hg_int hα_ne
          have hg₀_meas : NullMeasurable g₀ volume := by
            have haff : Measurable fun y : ℝ ↦ α * y + β := by fun_prop
            exact fun _ hs ↦ hg_meas (haff hs)
          have hg₀_mem : ∀ t : ℝ, g₀ t ∈ Set.Icc (0 : ℝ) 1 := by
            intro t
            have hmin_le : vmin ≤ g t := T.min'_le (g t) (hgT t)
            have hmax_ge : g t ≤ vmax := T.le_max' (g t) (hgT t)
            have hg₀_eq : g₀ t = (g t - vmin) / (vmax - vmin) := by
              simp only [g₀, α, β]
              ring
            rw [hg₀_eq]
            exact ⟨div_nonneg (sub_nonneg.mpr hmin_le) hdiff_pos.le,
              (div_le_one hdiff_pos).mpr (sub_le_sub_right hmax_ge vmin)⟩
          have hg₀_zero : volume (g₀ ⁻¹' {0}) ≠ 0 := by
            refine fun h0 ↦ hnull vmin (T.min'_mem hT_ne) (measure_mono_null (fun t ht ↦ ?_) h0)
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht ⊢
            simp only [g₀, β, ht, add_neg_cancel]
          exact not_avoidsLebesgueAdditiveSquares_of_mem_Icc_of_preimage_zero_ne_zero
            hg₀_meas hg₀_mem hg₀_zero hg₀_avoid
  exact key S.card rfl hf_meas hfS

/-- For every Lebesgue measurable (`NullMeasurable`) function `f : ℝ → ℝ` taking values in a finite
set `S : Finset ℝ`, there exist `x ∈ ℝ` and `y > 0` such that the adjacent intervals `[x, x + y]`
and `[x + y, x + 2 * y]` have equal Lebesgue interval integrals. -/
theorem exists_intervalIntegral_eq_of_mapsTo_finset {S : Finset ℝ} {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume) (hfS : ∀ t : ℝ, f t ∈ S) :
    ∃ x y : ℝ, 0 < y ∧
      ∫ t in x..(x + y), f t = ∫ t in (x + y)..(x + 2 * y), f t := by
  have h := not_avoidsLebesgueAdditiveSquares_of_mapsTo_finset hf_meas hfS
  rw [avoidsLebesgueAdditiveSquares_iff] at h
  push Not at h
  exact h

/-- Every Lebesgue measurable (`NullMeasurable`) function `f : ℝ → ℝ` that takes only finitely many
real values admits `x ∈ ℝ` and `y > 0` such that
`∫ t in x..(x + y), f t = ∫ t in (x + y)..(x + 2 * y), f t`. -/
theorem exists_intervalIntegral_eq_of_finite_range {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume) (hf_fin : (Set.range f).Finite) :
    ∃ x y : ℝ, 0 < y ∧
      ∫ t in x..(x + y), f t = ∫ t in (x + y)..(x + 2 * y), f t :=
  exists_intervalIntegral_eq_of_mapsTo_finset hf_meas fun t ↦
    hf_fin.mem_toFinset.mpr ⟨t, rfl⟩

/-- No Lebesgue measurable (`NullMeasurable`) function `f : ℝ → ℝ` with finite range can avoid
Lebesgue additive squares. -/
theorem not_avoidsLebesgueAdditiveSquares_of_finite_range {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume) (hf_fin : (Set.range f).Finite) :
    ¬ AvoidsLebesgueAdditiveSquares f :=
  not_avoidsLebesgueAdditiveSquares_of_mapsTo_finset hf_meas fun t ↦
    hf_fin.mem_toFinset.mpr ⟨t, rfl⟩

/-- Every Borel measurable function `f : ℝ → ℝ` (`Measurable f`) that takes only finitely many real
values admits `x ∈ ℝ` and `y > 0` such that
`∫ t in x..(x + y), f t = ∫ t in (x + y)..(x + 2 * y), f t`. -/
theorem exists_intervalIntegral_eq_of_measurable_of_finite_range {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_fin : (Set.range f).Finite) :
    ∃ x y : ℝ, 0 < y ∧
      ∫ t in x..(x + y), f t = ∫ t in (x + y)..(x + 2 * y), f t :=
  exists_intervalIntegral_eq_of_finite_range hf_meas.nullMeasurable hf_fin

/-! ### Non-degenerate intended-domain witness and hypothesis sharpness -/

/-- Periodic three-valued step function on `ℝ` taking values `0`, `1`, and `2` on the fractional
part subintervals `[0, 1 / 3)`, `[1 / 3, 2 / 3)`, and `[2 / 3, 1)`. -/
noncomputable def periodicThreeStep (t : ℝ) : ℝ :=
  if Int.fract t < 1 / 3 then 0 else if Int.fract t < 2 / 3 then 1 else 2

/-- Definitional unfolding of `periodicThreeStep`. -/
theorem periodicThreeStep_def :
    periodicThreeStep =
      fun t ↦ if Int.fract t < 1 / 3 then 0 else if Int.fract t < 2 / 3 then 1 else 2 := by
  rfl

@[simp, grind =]
theorem periodicThreeStep_apply (t : ℝ) :
    periodicThreeStep t =
      if Int.fract t < 1 / 3 then 0 else if Int.fract t < 2 / 3 then 1 else 2 := by
  rfl

/-- `periodicThreeStep` is a non-constant three-valued Lebesgue measurable function with finite
range `{0, 1, 2}` satisfying `∫ t in 0..1, periodicThreeStep t = ∫ t in 1..2, periodicThreeStep t`
and witnessing `exists_intervalIntegral_eq_of_finite_range`. -/
theorem periodicThreeStep_witness :
    NullMeasurable periodicThreeStep volume ∧
      Set.range periodicThreeStep = {0, 1, 2} ∧
      (Set.range periodicThreeStep).Finite ∧
      (∫ t in (0 : ℝ)..1, periodicThreeStep t) = ∫ t in (1 : ℝ)..2, periodicThreeStep t ∧
      ∃ x y : ℝ, 0 < y ∧
        ∫ t in x..(x + y), periodicThreeStep t =
          ∫ t in (x + y)..(x + 2 * y), periodicThreeStep t := by
  have hmeas_borel : Measurable periodicThreeStep := by
    rw [periodicThreeStep_def]
    exact Measurable.ite (measurable_fract measurableSet_Iio) measurable_const
      (Measurable.ite (measurable_fract measurableSet_Iio) measurable_const measurable_const)
  have hmeas : NullMeasurable periodicThreeStep volume := hmeas_borel.nullMeasurable
  have hrange : Set.range periodicThreeStep = {0, 1, 2} := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rw [periodicThreeStep_apply]
      split_ifs <;> simp
    · rintro (rfl | rfl | rfl)
      · refine ⟨0, ?_⟩
        rw [periodicThreeStep_apply, Int.fract_zero]
        norm_num
      · refine ⟨1 / 2, ?_⟩
        have hf12 : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
          Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
        rw [periodicThreeStep_apply, hf12]
        norm_num
      · refine ⟨5 / 6, ?_⟩
        have hf56 : Int.fract (5 / 6 : ℝ) = 5 / 6 :=
          Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
        rw [periodicThreeStep_apply, hf56]
        norm_num
  have hfin : (Set.range periodicThreeStep).Finite := by
    rw [hrange]
    exact ((Set.finite_singleton (2 : ℝ)).insert 1).insert 0
  have hint_eq :
      (∫ t in (0 : ℝ)..1, periodicThreeStep t) = ∫ t in (1 : ℝ)..2, periodicThreeStep t := by
    have hper : ∀ t : ℝ, periodicThreeStep (t + 1) = periodicThreeStep t := fun t ↦ by
      simp only [periodicThreeStep_apply, Int.fract_add_one]
    calc
      (∫ t in (0 : ℝ)..1, periodicThreeStep t)
          = ∫ t in (0 : ℝ)..1, periodicThreeStep (t + 1) := by simp_rw [hper]
      _ = ∫ t in ((0 : ℝ) + 1)..((1 : ℝ) + 1), periodicThreeStep t :=
          intervalIntegral.integral_comp_add_right periodicThreeStep 1
      _ = ∫ t in (1 : ℝ)..2, periodicThreeStep t := by norm_num
  exact ⟨hmeas, hrange, hfin, hint_eq, exists_intervalIntegral_eq_of_finite_range hmeas hfin⟩

/-- The finite-range hypothesis `(Set.range f).Finite` in
`exists_intervalIntegral_eq_of_finite_range` cannot be weakened to boundedness
`Bornology.IsBounded (Set.range f)`: `Real.arctan` is a bounded Lebesgue measurable
(`NullMeasurable`) function for which no two adjacent intervals `[x, x + y]` and
`[x + y, x + 2 * y]` (`y > 0`) have equal Lebesgue interval integrals. -/
theorem exists_bounded_nullMeasurable_forall_intervalIntegral_ne :
    ∃ f : ℝ → ℝ, NullMeasurable f volume ∧ Bornology.IsBounded (Set.range f) ∧
      ∀ x y : ℝ, 0 < y →
        ∫ t in x..(x + y), f t ≠ ∫ t in (x + y)..(x + 2 * y), f t := by
  obtain ⟨hmeas, hbdd, havoid, _⟩ := arctan_avoidsLebesgueAdditiveSquares
  exact ⟨Real.arctan, hmeas, hbdd, avoidsLebesgueAdditiveSquares_iff.mp havoid⟩

end Papers.arxiv_2506_21200
