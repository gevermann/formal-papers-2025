module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09645.MellinDefs

import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Auxiliary Alternating Series `D_∞(z)` and Spectral Zero Locus

This module defines the paired alternating reciprocal series `altDigammaSeries` (`D_∞(z)`) from
Section 3 of Benoit Cloitre's *On the Orthorecursive Expansion of Unity* (`arXiv:2505.09645`),
together with its zero locus `orthorecursiveZeroSet` and minimal real-part abscissa
`orthorecursiveAlpha1`:
1. Normal convergence of the paired form `D_∞(z) = ∑_{k=0}^∞ (1 / (z - 2k) - 1 / (z - 2k - 1))`
   and conditional convergence `D_∞(z) = lim_{N → ∞} ∑_{j=0}^{N-1} (-1)^j / (z - j)` off `ℕ`.
2. Real and imaginary alternating series limits.
3. The identity `g^*(z) = 2z D_∞(z)` off `ℕ`, complex analyticity of `D_∞` on `ℂ \ ℕ`, Schwarz
   reflection `D_∞(z̄) = \overline{D_∞(z)}`, and the shift recurrence `D_∞(z) + D_∞(z - 1) = 1 / z`.
4. The genuine zero locus `orthorecursiveZeroSet` of `g^*` and its infimal real part
   `orthorecursiveAlpha1`.

## Main declarations

- `Papers.arxiv_2505_09645.altDigammaSeries`: paired alternating series `D_∞(z)`.
- `Papers.arxiv_2505_09645.tendsto_sum_altDigammaSeries`,
  `tendsto_sum_re_altDigammaSeries`, `tendsto_sum_im_altDigammaSeries`: conditional series and
  real/imaginary part decompositions.
- `Papers.arxiv_2505_09645.orthorecursiveMellin_eq_two_mul_altDigammaSeries`,
  `analyticAt_altDigammaSeries`, `altDigammaSeries_conj`, `altDigammaSeries_sub_one`.
- `Papers.arxiv_2505_09645.orthorecursiveZeroSet`, `orthorecursiveAlpha1`.

## Source correspondence

- Section 3: `altDigammaSeries`, `orthorecursiveMellin_eq_two_mul_altDigammaSeries`,
  `tendsto_sum_altDigammaSeries`, `tendsto_sum_re_altDigammaSeries`,
  `tendsto_sum_im_altDigammaSeries`, `altDigammaSeries_conj`, `altDigammaSeries_sub_one`,
  `orthorecursiveZeroSet`, `orthorecursiveAlpha1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Topology ComplexConjugate

namespace Papers.arxiv_2505_09645

/-- The paired alternating digamma series
`D_∞(z) := ∑_{k=0}^∞ (1 / (z - 2k) - 1 / (z - 2k - 1))` for `z ∉ ℕ`, taking the normal-form default
value `0` on `ℕ`. -/
def altDigammaSeries (z : ℂ) : ℂ := by
  classical
  exact if ∃ n : ℕ, z = (n : ℂ) then 0
    else ∑' k : ℕ, (1 / (z - 2 * (k : ℂ)) - 1 / (z - 2 * (k : ℂ) - 1))

/-- Definitional unfolding of `altDigammaSeries`. -/
theorem altDigammaSeries_def (z : ℂ) :
    altDigammaSeries z = by
      classical
      exact if ∃ n : ℕ, z = (n : ℂ) then 0
        else ∑' k : ℕ, (1 / (z - 2 * (k : ℂ)) - 1 / (z - 2 * (k : ℂ) - 1)) := (rfl)

@[simp, grind =]
theorem altDigammaSeries_natCast (n : ℕ) : altDigammaSeries (n : ℂ) = 0 := by
  rw [altDigammaSeries_def]
  split_ifs with hex
  · rfl
  · exact absurd ⟨n, rfl⟩ hex

@[simp]
theorem altDigammaSeries_zero : altDigammaSeries 0 = 0 := by simpa using altDigammaSeries_natCast 0

@[simp]
theorem altDigammaSeries_one : altDigammaSeries 1 = 0 := by simpa using altDigammaSeries_natCast 1

/-- Paired reciprocal series evaluation of `altDigammaSeries z` for `z ∉ ℕ`. -/
theorem altDigammaSeries_of_forall_ne_nat {z : ℂ} (hz : ∀ n : ℕ, z ≠ (n : ℂ)) :
    altDigammaSeries z =
      ∑' k : ℕ, (1 / (z - 2 * (k : ℂ)) - 1 / (z - 2 * (k : ℂ) - 1)) := by
  rw [altDigammaSeries_def]
  split_ifs with hex
  · rcases hex with ⟨n, hn⟩; exact absurd hn (hz n)
  · rfl

private theorem paired_term_eq_half_gauss_diff (z : ℂ) (k : ℕ) :
    1 / (z - 2 * (k : ℂ)) - 1 / (z - 2 * (k : ℂ) - 1) =
      (1 / 2 : ℂ) *
        ((1 / ((k : ℂ) + 1) - 1 / (-z / 2 + (k : ℂ))) -
          (1 / ((k : ℂ) + 1) - 1 / ((1 - z) / 2 + (k : ℂ)))) := by
  have h1 : 1 / (-z / 2 + (k : ℂ)) = -2 / (z - 2 * (k : ℂ)) := by
    rw [show -z / 2 + (k : ℂ) = -(z - 2 * (k : ℂ)) / 2 by ring, one_div, inv_div, div_neg,
      neg_div]
  have h2 : 1 / ((1 - z) / 2 + (k : ℂ)) = -2 / (z - 2 * (k : ℂ) - 1) := by
    rw [show (1 - z) / 2 + (k : ℂ) = -(z - 2 * (k : ℂ) - 1) / 2 by ring, one_div, inv_div,
      div_neg, neg_div]
  rw [h1, h2]; ring

/-- Summability of the paired summands `1 / (z - 2k) - 1 / (z - 2k - 1)` for every `z : ℂ`. -/
theorem summable_altDigammaPaired {z : ℂ} :
    Summable (fun k : ℕ ↦ (1 / (z - 2 * (k : ℂ)) - 1 / (z - 2 * (k : ℂ) - 1))) :=
  (((summable_gaussSeries (-z / 2)).sub
    (summable_gaussSeries ((1 - z) / 2))).mul_left (1 / 2 : ℂ)).congr fun k ↦
      (paired_term_eq_half_gauss_diff z k).symm

/-- Norm-summability of the paired summands of `altDigammaSeries`. -/
theorem summable_norm_altDigammaPaired {z : ℂ} :
    Summable (fun k : ℕ ↦ ‖1 / (z - 2 * (k : ℂ)) - 1 / (z - 2 * (k : ℂ) - 1)‖) :=
  summable_altDigammaPaired.norm

/-- Combined rational-term series representation
`D_∞(z) = ∑_{k=0}^∞ -1 / ((z - 2k)(z - 2k - 1))` for `z ∉ ℕ`. -/
theorem altDigammaSeries_eq_tsum_neg_div {z : ℂ} (hz : ∀ n : ℕ, z ≠ (n : ℂ)) :
    altDigammaSeries z =
      ∑' k : ℕ, -1 / ((z - 2 * (k : ℂ)) * (z - 2 * (k : ℂ) - 1)) := by
  rw [altDigammaSeries_of_forall_ne_nat hz]
  refine tsum_congr fun k ↦ ?_
  have h0 : z - 2 * (k : ℂ) ≠ 0 := fun h ↦ hz (2 * k) (by push_cast; linear_combination h)
  have h1 : z - 2 * (k : ℂ) - 1 ≠ 0 := fun h ↦ hz (2 * k + 1) (by push_cast; linear_combination h)
  rw [div_sub_div _ _ h0 h1]; ring

/-- Summability of `-1 / ((z - 2k)(z - 2k - 1))` for `z ∉ ℕ`. -/
theorem summable_altDigammaNegDiv {z : ℂ} (hz : ∀ n : ℕ, z ≠ (n : ℂ)) :
    Summable (fun k : ℕ ↦ -1 / ((z - 2 * (k : ℂ)) * (z - 2 * (k : ℂ) - 1))) := by
  refine (summable_altDigammaPaired (z := z)).congr fun k ↦ ?_
  have h0 : z - 2 * (k : ℂ) ≠ 0 := fun h ↦ hz (2 * k) (by push_cast; linear_combination h)
  have h1 : z - 2 * (k : ℂ) - 1 ≠ 0 := fun h ↦ hz (2 * k + 1) (by push_cast; linear_combination h)
  rw [div_sub_div _ _ h0 h1]; ring

/-- Unpaired conditional convergence `D_∞(z) = lim_{N → ∞} ∑_{j=0}^{N-1} (-1)^j / (z - j)` for all
`z ∉ ℕ`. -/
theorem tendsto_sum_altDigammaSeries {z : ℂ} (hz : ∀ n : ℕ, z ≠ (n : ℂ)) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (-1 : ℂ) ^ j / (z - (j : ℂ)))
      Filter.atTop (nhds (altDigammaSeries z)) := by
  have heven_eq (M : ℕ) :
      (∑ j ∈ Finset.range (2 * M), (-1 : ℂ) ^ j / (z - (j : ℂ))) =
        ∑ k ∈ Finset.range M, (1 / (z - 2 * (k : ℂ)) - 1 / (z - 2 * (k : ℂ) - 1)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        pow_mul, neg_one_sq, one_pow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      push_cast; ring
  have heven : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (2 * M), (-1 : ℂ) ^ j / (z - (j : ℂ)))
      atTop (𝓝 (altDigammaSeries z)) := by
    simp_rw [heven_eq, altDigammaSeries_of_forall_ne_nat hz]
    exact summable_altDigammaPaired.hasSum.tendsto_sum_nat
  have htail : Tendsto (fun M : ℕ ↦ 1 / (z - 2 * (M : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [one_div, norm_inv]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun M ↦ ?_)
      (tendsto_atTop_add_const_right atTop (-‖z‖)
        ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
          tendsto_natCast_atTop_atTop)))
    have htri := norm_sub_le_norm_add (2 * (M : ℂ)) (-z)
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_neg,
      show 2 * (M : ℂ) + -z = -(z - 2 * (M : ℂ)) by ring, norm_neg] at htri
    exact (sub_eq_add_neg (2 * (M : ℝ)) ‖z‖) ▸ htri
  have hodd : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (2 * M + 1), (-1 : ℂ) ^ j / (z - (j : ℂ)))
      atTop (𝓝 (altDigammaSeries z)) := by
    have hsum := heven.add htail; rw [add_zero] at hsum
    refine hsum.congr fun M ↦ ?_
    rw [Finset.sum_range_succ, pow_mul, neg_one_sq, one_pow]; push_cast; rfl
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := heven ε hε
  obtain ⟨M₁, hM₁⟩ := hodd ε hε
  refine ⟨2 * max M₀ M₁ + 1, fun N hN ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · rw [show N = 2 * (N / 2) by omega]; exact hM₀ (N / 2) (by omega)
  · rw [show N = 2 * (N / 2) + 1 by omega]; exact hM₁ (N / 2) (by omega)

/-- Separation of the real part of `D_∞(z)` as an alternating series for `z ∉ ℕ`. -/
theorem tendsto_sum_re_altDigammaSeries {z : ℂ} (hz : ∀ n : ℕ, z ≠ (n : ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∑ j ∈ Finset.range N,
          (-1 : ℝ) ^ j * (z.re - (j : ℝ)) / ((z.re - (j : ℝ)) ^ 2 + z.im ^ 2))
      Filter.atTop (nhds (altDigammaSeries z).re) := by
  refine (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_sum_altDigammaSeries hz)).congr fun N ↦ ?_
  simp only [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : (-1 : ℂ) ^ j / (z - (j : ℂ)) = (((-1 : ℝ) ^ j : ℝ) : ℂ) * (z - (j : ℂ))⁻¹ := by
    push_cast; rw [div_eq_mul_inv]
  rw [hcast, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply]
  simp only [sub_re, natCast_re, sub_im, natCast_im, sub_zero]; ring

/-- Separation of the imaginary part of `D_∞(z)` as an alternating series for `z ∉ ℕ`. -/
theorem tendsto_sum_im_altDigammaSeries {z : ℂ} (hz : ∀ n : ℕ, z ≠ (n : ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        -z.im * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((z.re - (j : ℝ)) ^ 2 + z.im ^ 2))
      Filter.atTop (nhds (altDigammaSeries z).im) := by
  refine (Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_sum_altDigammaSeries hz)).congr fun N ↦ ?_
  simp only [Function.comp_apply, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : (-1 : ℂ) ^ j / (z - (j : ℂ)) = (((-1 : ℝ) ^ j : ℝ) : ℂ) * (z - (j : ℂ))⁻¹ := by
    push_cast; rw [div_eq_mul_inv]
  rw [hcast, Complex.im_ofReal_mul, Complex.inv_im, Complex.normSq_apply]
  simp only [sub_re, natCast_re, sub_im, natCast_im, sub_zero]; ring

/-- Fundamental bridge `g^*(z) = 2z D_∞(z)` between the meromorphic Mellin transform and the
alternating reciprocal series off `ℕ`. -/
theorem orthorecursiveMellin_eq_two_mul_altDigammaSeries {z : ℂ} (hz : ∀ n : ℕ, z ≠ (n : ℂ)) :
    orthorecursiveMellin z = 2 * z * altDigammaSeries z := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hzn (n : ℕ) : z ≠ (n : ℂ) + 1 := by simpa using hz (n + 1)
  have hp1 (m : ℕ) : -z / 2 ≠ -(m : ℂ) := fun h ↦
    hz (2 * m) (by push_cast; linear_combination -2 * h)
  have hp2 (m : ℕ) : (1 - z) / 2 ≠ -(m : ℂ) := fun h ↦
    hz (2 * m + 1) (by push_cast; linear_combination -2 * h)
  rw [orthorecursiveMellin_eq_digamma hz0 hzn, digamma_eq_gaussSeries hp1,
    digamma_eq_gaussSeries hp2, altDigammaSeries_of_forall_ne_nat hz]
  have hsub :
      (-Real.eulerMascheroniConstant +
          ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (-z / 2 + (k : ℂ)))) -
        (-Real.eulerMascheroniConstant +
          ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((1 - z) / 2 + (k : ℂ)))) =
      (∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (-z / 2 + (k : ℂ)))) -
        ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((1 - z) / 2 + (k : ℂ))) := by ring
  rw [hsub, ← (summable_gaussSeries (-z / 2)).tsum_sub (summable_gaussSeries ((1 - z) / 2))]
  have htsum :
      (∑' k : ℕ, (1 / (z - 2 * (k : ℂ)) - 1 / (z - 2 * (k : ℂ) - 1))) =
        (1 / 2 : ℂ) *
          ∑' k : ℕ,
            ((1 / ((k : ℂ) + 1) - 1 / (-z / 2 + (k : ℂ))) -
              (1 / ((k : ℂ) + 1) - 1 / ((1 - z) / 2 + (k : ℂ)))) := by
    rw [← tsum_mul_left]; exact tsum_congr (paired_term_eq_half_gauss_diff z)
  rw [htsum]; ring

/-- `altDigammaSeries` is complex analytic on `ℂ \ ℕ`. -/
@[fun_prop]
theorem analyticAt_altDigammaSeries {z : ℂ} (hz : ∀ n : ℕ, z ≠ (n : ℂ)) :
    AnalyticAt ℂ altDigammaSeries z := by
  have hz2 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero (by simpa using hz 0)
  have han : AnalyticAt ℂ (fun w : ℂ ↦ orthorecursiveMellin w / (2 * w)) z :=
    (analyticAt_orthorecursiveMellin fun n ↦ by simpa using hz (n + 1)).div
      (analyticAt_const.mul analyticAt_id) hz2
  refine han.congr ?_
  filter_upwards [isOpen_forall_ne_natCast.mem_nhds hz] with w hw
  have hw2 : 2 * w ≠ 0 := mul_ne_zero two_ne_zero (by simpa using hw 0)
  rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hw, mul_div_cancel_left₀ _ hw2]

/-- Schwarz reflection / conjugation symmetry `D_∞(z̄) = \overline{D_∞(z)}`. -/
theorem altDigammaSeries_conj (z : ℂ) :
    altDigammaSeries (conj z) = conj (altDigammaSeries z) := by
  by_cases hz : ∃ n : ℕ, z = (n : ℂ)
  · rcases hz with ⟨n, rfl⟩; simp
  · push Not at hz
    have hzc : ∀ n : ℕ, conj z ≠ (n : ℂ) := fun n h ↦ hz n (by simpa using congrArg conj h)
    rw [altDigammaSeries_of_forall_ne_nat hzc, altDigammaSeries_of_forall_ne_nat hz, conj_tsum]
    exact tsum_congr fun k ↦ by simp [map_ofNat]

/-- Schwarz reflection / conjugation symmetry `g^*(z̄) = \overline{g^*(z)}`. -/
theorem orthorecursiveMellin_conj (z : ℂ) :
    orthorecursiveMellin (conj z) = conj (orthorecursiveMellin z) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [map_ofNat]
  · by_cases hzn : ∃ n : ℕ, z = (n : ℂ) + 1
    · rcases hzn with ⟨n, rfl⟩
      rw [show conj ((n : ℂ) + 1) = (n : ℂ) + 1 by simp, orthorecursiveMellin_nat_add_one, map_zero]
    · push Not at hzn
      have hz : ∀ n : ℕ, z ≠ (n : ℂ) := by
        rintro (_ | n)
        · simpa using hz0
        · simpa using hzn n
      have hzc : ∀ n : ℕ, conj z ≠ (n : ℂ) := fun n h ↦ hz n (by simpa using congrArg conj h)
      rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hzc,
        orthorecursiveMellin_eq_two_mul_altDigammaSeries hz, altDigammaSeries_conj]
      simp [map_ofNat]

/-- Downward shift functional equation `D_∞(z) + D_∞(z - 1) = 1 / z` for `z ∉ ℕ`. -/
theorem altDigammaSeries_sub_one {z : ℂ} (hz : ∀ n : ℕ, z ≠ (n : ℂ)) :
    altDigammaSeries z + altDigammaSeries (z - 1) = 1 / z := by
  have hz1 : ∀ n : ℕ, z - 1 ≠ (n : ℂ) := fun n h ↦
    hz (n + 1) (by push_cast; linear_combination h)
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j / (z - (j : ℂ)))
      atTop (𝓝 (altDigammaSeries z)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sum_altDigammaSeries hz)
  have hsum := ht1.add (tendsto_sum_altDigammaSeries hz1)
  have hconst :
      (fun N : ℕ ↦
          (∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j / (z - (j : ℂ))) +
            ∑ j ∈ Finset.range N, (-1 : ℂ) ^ j / (z - 1 - (j : ℂ))) =
        fun _ : ℕ ↦ 1 / z := by
    ext N
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.cast_zero, sub_zero]
    have hcancel :
        (∑ j ∈ Finset.range N, (-1 : ℂ) ^ (j + 1) / (z - ((j + 1 : ℕ) : ℂ))) =
          -∑ j ∈ Finset.range N, (-1 : ℂ) ^ j / (z - 1 - (j : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_neg_one, neg_div]; push_cast; congr 2; ring
    rw [hcancel]; ring
  rw [hconst] at hsum
  exact tendsto_nhds_unique hsum tendsto_const_nhds

/-- Upward shift functional equation `D_∞(z + 1) + D_∞(z) = 1 / (z + 1)` whenever `z + 1 ∉ ℕ`. -/
theorem altDigammaSeries_add_one {z : ℂ} (hz : ∀ n : ℕ, z + 1 ≠ (n : ℂ)) :
    altDigammaSeries (z + 1) + altDigammaSeries z = 1 / (z + 1) := by
  simpa [add_sub_cancel_right] using altDigammaSeries_sub_one hz

/-- The set of genuine complex zeros of `orthorecursiveMellin` (`g^*(z)`), i.e. points where
`orthorecursiveMellin` is analytic and vanishes (excluding the simple poles `{1, 2, 3, …}`). -/
def orthorecursiveZeroSet : Set ℂ :=
  {z : ℂ | AnalyticAt ℂ orthorecursiveMellin z ∧ orthorecursiveMellin z = 0}

/-- Definitional unfolding of `orthorecursiveZeroSet`. -/
theorem orthorecursiveZeroSet_def :
    orthorecursiveZeroSet =
      {z : ℂ | AnalyticAt ℂ orthorecursiveMellin z ∧ orthorecursiveMellin z = 0} := (rfl)

@[simp, grind =]
theorem mem_orthorecursiveZeroSet_iff {z : ℂ} :
    z ∈ orthorecursiveZeroSet ↔
      (∀ n : ℕ, z ≠ (n : ℂ) + 1) ∧ orthorecursiveMellin z = 0 := by
  rw [orthorecursiveZeroSet_def, Set.mem_ofPred_eq, analyticAt_orthorecursiveMellin_iff]

/-- Equivalence between genuine zeros of `g^*(z)` and zeros of `D_∞(z)` off `ℕ`. -/
theorem mem_orthorecursiveZeroSet_iff_altDigammaSeries {z : ℂ} :
    z ∈ orthorecursiveZeroSet ↔ (∀ n : ℕ, z ≠ (n : ℂ)) ∧ altDigammaSeries z = 0 := by
  rw [mem_orthorecursiveZeroSet_iff]
  constructor
  · rintro ⟨hzn, hm⟩
    have hz0 : z ≠ 0 := by
      rintro rfl; rw [orthorecursiveMellin_zero] at hm; norm_num at hm
    have hz : ∀ n : ℕ, z ≠ (n : ℂ) := by
      rintro (_ | n)
      · simpa using hz0
      · simpa using hzn n
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hz] at hm
    exact ⟨hz, (mul_eq_zero.mp hm).resolve_left (mul_ne_zero two_ne_zero hz0)⟩
  · rintro ⟨hz, hd⟩
    refine ⟨fun n ↦ by simpa using hz (n + 1), ?_⟩
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hz, hd, mul_zero]

/-- Conjugation symmetry of `orthorecursiveZeroSet`. -/
theorem conj_mem_orthorecursiveZeroSet_iff {z : ℂ} :
    conj z ∈ orthorecursiveZeroSet ↔ z ∈ orthorecursiveZeroSet := by
  rw [mem_orthorecursiveZeroSet_iff_altDigammaSeries,
    mem_orthorecursiveZeroSet_iff_altDigammaSeries, altDigammaSeries_conj, map_eq_zero]
  exact and_congr_left' ⟨fun h n hzn ↦ h n (by rw [hzn]; simp),
    fun h n hzn ↦ h n (by simpa using congrArg conj hzn)⟩

/-- The minimal real part `α₁ := inf {Re(z) : z ∈ orthorecursiveZeroSet}` among the genuine complex
zeros of `g^*(z)`. -/
def orthorecursiveAlpha1 : ℝ :=
  sInf (Complex.re '' orthorecursiveZeroSet)

/-- Definitional unfolding of `orthorecursiveAlpha1`. -/
theorem orthorecursiveAlpha1_def :
    orthorecursiveAlpha1 = sInf (Complex.re '' orthorecursiveZeroSet) := (rfl)

end Papers.arxiv_2505_09645
