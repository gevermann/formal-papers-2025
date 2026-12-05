module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.PrefactorLaurent
public import Papers.arxiv_2506_21120.PrefactorQuartic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Laurent Expansions and Connection Constants of the Prefactor ODE

This module formalizes the `O(Δ⁴)` / `O(Δ⁵)` connection formulas `\eqref{e:localU}` and
uniqueness for `(Λ₁, Λ₂)`, and the disproof of the printed `Λ₂` formula omitting `β²` from
Section 3.1 (lines 311–331) of Lustri, Aniceto, and Kevrekidis (`arXiv:2506.21120v1`),
while re-exporting `PrefactorSingularity`, `PrefactorLaurent`, and `PrefactorQuartic`.

## Main declarations

- `connection_constants`, `connection_constants_unique`, `printed_lambda2_ne_connection`:
  exact connection formulas `(K₁ U₁ + K₂ U₂)(z_s + Δ) = Λ₂ / Δ² + C₀ + C₂ Δ² + Λ₁ Δ³ + O(Δ⁴)`
  on `nhdsWithin 0 {0}ᶜ` (improving to `Λ₁ Δ³ + O(Δ⁵)` on `nhds 0` when `Λ₂ = 0`), uniqueness
  of `Λ₁ = 4i K₂ / (5 β³)` and `Λ₂ = (-i K₁ / 2 + 3π K₂) β²`, and proof that line 328 omits `β²`.

## Source correspondence

- `Main_ArXiv.tex`, Section 3.1 (`\eqref{e:Uasymp}`–line 331,
  lines 311–331).

## Formalization notes

- In `Main_ArXiv.tex` line 328, the singular connection constant is printed as
  `Λ₂ = -i K₁ / 2 + 3π K₂` omitting the factor `β²` from `\eqref{e:Uasymp}`;
  `connection_constants` and `printed_lambda2_ne_connection` verify the exact factor `β²`.
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

/-- Exact connection formulas near `z_s = i β π / 2` (`\eqref{e:localU}`, line 328 with corrected
`β²` on `Λ₂`): for `U = K₁ U₁ + K₂ U₂`, setting `Λ₁ = 4i K₂ / (5 β³)` and
`Λ₂ = (-i K₁ / 2 + 3π K₂) β²` gives `(K₁ U₁ + K₂ U₂)(z_s + Δ) = Λ₂ / Δ² + C₀ + C₂ Δ² + Λ₁ Δ³ +
O(Δ⁴)` on `nhdsWithin 0 {0}ᶜ`, and `(K₁ U₁ + K₂ U₂)(z_s + Δ) = Λ₁ Δ³ + O(Δ⁵)` on `nhds 0` when
`Λ₂ = 0`. -/
theorem connection_constants {μ : ℝ} (hμ : -1 / 4 < μ) (K₁ K₂ : ℂ) :
    let Λ₁ : ℂ := 4 * Complex.I * K₂ / (5 * (beta μ : ℂ) ^ 3)
    let Λ₂ : ℂ := (-Complex.I * K₁ / 2 + 3 * (Real.pi : ℂ) * K₂) * (beta μ : ℂ) ^ 2
    let C₀ : ℂ := -(K₁ + 6 * (Real.pi : ℂ) * Complex.I * K₂) * Complex.I / 12
    let C₂ : ℂ := (K₁ + 6 * (Real.pi : ℂ) * Complex.I * K₂) *
      (7 * Complex.I / (240 * (beta μ : ℂ) ^ 2))
    ((fun Δ : ℂ ↦
      (K₁ * prefactorU1C μ (singularityPoint μ 0 true 0 + Δ) +
        K₂ * prefactorU2C μ (singularityPoint μ 0 true 0 + Δ)) -
      (Λ₂ / Δ ^ 2 + C₀ + C₂ * Δ ^ 2 + Λ₁ * Δ ^ 3)) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ] fun Δ : ℂ ↦ Δ ^ 4) ∧
    (Λ₂ = 0 →
      (fun Δ : ℂ ↦
        (K₁ * prefactorU1C μ (singularityPoint μ 0 true 0 + Δ) +
          K₂ * prefactorU2C μ (singularityPoint μ 0 true 0 + Δ)) -
        Λ₁ * Δ ^ 3) =O[nhds 0] fun Δ : ℂ ↦ Δ ^ 5) := by
  intro Λ₁ Λ₂ C₀ C₂
  refine ⟨?_, ?_⟩
  · have hU1 := (prefactorU1C_laurent_quartic hμ).const_mul_left
      (K₁ + 6 * (Real.pi : ℂ) * Complex.I * K₂)
    have h5_to_4 : (fun Δ : ℂ ↦ Δ ^ 5) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ] fun Δ : ℂ ↦ Δ ^ 4 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with Δ hΔ
      rw [dist_zero_right] at hΔ
      rw [norm_pow, norm_pow, one_mul]
      exact pow_le_pow_of_le_one (norm_nonneg Δ) hΔ.le (by norm_num)
    have hcombo :=
      (((prefactorCombo_laurent_cubic hμ).mono nhdsWithin_le_nhds).trans h5_to_4).const_mul_left K₂
    have hsum := hU1.add hcombo
    convert hsum using 1
    ext Δ
    have hpole : (K₁ + 6 * (Real.pi : ℂ) * Complex.I * K₂) *
        (-(Complex.I * (beta μ : ℂ) ^ 2) / (2 * Δ ^ 2)) = Λ₂ / Δ ^ 2 := by
      by_cases hΔ0 : Δ = 0
      · simp [hΔ0]
      · dsimp [Λ₂]
        field_simp
        ring_nf
        rw [Complex.I_sq]
        ring
    dsimp [Λ₁, C₀, C₂]
    rw [← hpole]
    ring
  · intro hΛ₂
    have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
    have hb2 : (beta μ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hb
    have hlin : -Complex.I * K₁ / 2 + 3 * (Real.pi : ℂ) * K₂ = 0 :=
      (mul_eq_zero.mp hΛ₂).resolve_right hb2
    have hmul : 2 * Complex.I * (-Complex.I * K₁ / 2 + 3 * (Real.pi : ℂ) * K₂) = 0 := by
      rw [hlin, mul_zero]
    have hsum0 : K₁ + 6 * (Real.pi : ℂ) * Complex.I * K₂ = 0 := by
      rw [← hmul]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hK1 : K₁ = -(6 * (Real.pi : ℂ) * Complex.I * K₂) := by
      linear_combination hsum0
    convert (prefactorCombo_laurent_cubic hμ).const_mul_left K₂ using 1
    ext Δ
    rw [hK1]
    dsimp [Λ₁]
    ring

/-- Uniqueness of the connection constants `(Λ₁, Λ₂)` in `\eqref{e:localU}`: any pair `(Λ₁', Λ₂')`
matching the punctured-neighborhood `O(Δ⁴)` expansion must equal
`(4i K₂ / (5 β³), (-i K₁ / 2 + 3π K₂) β²)`. -/
theorem connection_constants_unique {μ : ℝ} (hμ : -1 / 4 < μ) (K₁ K₂ Λ₁' Λ₂' : ℂ) :
    let C₀ : ℂ := -(K₁ + 6 * (Real.pi : ℂ) * Complex.I * K₂) * Complex.I / 12
    let C₂ : ℂ := (K₁ + 6 * (Real.pi : ℂ) * Complex.I * K₂) *
      (7 * Complex.I / (240 * (beta μ : ℂ) ^ 2))
    (fun Δ : ℂ ↦
      (K₁ * prefactorU1C μ (singularityPoint μ 0 true 0 + Δ) +
        K₂ * prefactorU2C μ (singularityPoint μ 0 true 0 + Δ)) -
      (Λ₂' / Δ ^ 2 + C₀ + C₂ * Δ ^ 2 + Λ₁' * Δ ^ 3)) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ]
        (fun Δ : ℂ ↦ Δ ^ 4) →
    Λ₁' = 4 * Complex.I * K₂ / (5 * (beta μ : ℂ) ^ 3) ∧
      Λ₂' = (-Complex.I * K₁ / 2 + 3 * (Real.pi : ℂ) * K₂) * (beta μ : ℂ) ^ 2 := by
  intro C₀ C₂ h'
  set Λ₁ : ℂ := 4 * Complex.I * K₂ / (5 * (beta μ : ℂ) ^ 3)
  set Λ₂ : ℂ := (-Complex.I * K₁ / 2 + 3 * (Real.pi : ℂ) * K₂) * (beta μ : ℂ) ^ 2
  have h := (connection_constants hμ K₁ K₂).1
  have hdiff : (fun Δ : ℂ ↦ (Λ₂' - Λ₂) / Δ ^ 2 + (Λ₁' - Λ₁) * Δ ^ 3) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ]
      fun Δ : ℂ ↦ Δ ^ 4 := by
    convert h.sub h' using 1
    ext Δ
    dsimp [Λ₁, Λ₂, C₀, C₂]
    ring
  rw [Asymptotics.isBigO_iff] at hdiff
  obtain ⟨C, hbound⟩ := hdiff
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hbound
  have hpt : ∀ {t : ℝ}, 0 < t → t < r →
      ‖(Λ₂' - Λ₂) / (t : ℂ) ^ 2 + (Λ₁' - Λ₁) * (t : ℂ) ^ 3‖ ≤ C * t ^ 4 := by
    intro t ht_pos ht_lt
    have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {(0 : ℂ)}ᶜ := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact ht_lt
      · rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hle : ‖(Λ₂' - Λ₂) / (t : ℂ) ^ 2 + (Λ₁' - Λ₁) * (t : ℂ) ^ 3‖ ≤ C * ‖(t : ℂ) ^ 4‖ :=
      hr hmem
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at hle
    exact hle
  have h2_zero : Λ₂' - Λ₂ = 0 := by
    by_contra hne
    have hpos : 0 < ‖Λ₂' - Λ₂‖ := norm_pos_iff.mpr hne
    set M : ℝ := max C 0 + ‖Λ₁' - Λ₁‖ + 1
    have hM_pos : 0 < M := by positivity
    set t : ℝ := min (r / 2) (min 1 (‖Λ₂' - Λ₂‖ / (2 * M)))
    have ht_pos : 0 < t := lt_min (half_pos hr_pos) (lt_min one_pos (by positivity))
    have ht_lt : t < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have ht_le1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_leM : t ≤ ‖Λ₂' - Λ₂‖ / (2 * M) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmain := hpt ht_pos ht_lt
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hmul : ‖(Λ₂' - Λ₂) + (Λ₁' - Λ₁) * (t : ℂ) ^ 5‖ ≤ C * t ^ 6 := by
      have hid : (Λ₂' - Λ₂) + (Λ₁' - Λ₁) * (t : ℂ) ^ 5 =
          ((Λ₂' - Λ₂) / (t : ℂ) ^ 2 + (Λ₁' - Λ₁) * (t : ℂ) ^ 3) * (t : ℂ) ^ 2 := by
        field_simp
      rw [hid, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      calc
        ‖(Λ₂' - Λ₂) / (t : ℂ) ^ 2 + (Λ₁' - Λ₁) * (t : ℂ) ^ 3‖ * t ^ 2 ≤
            (C * t ^ 4) * t ^ 2 := mul_le_mul_of_nonneg_right hmain (pow_nonneg ht_pos.le 2)
        _ = C * t ^ 6 := by ring
    have htri : ‖Λ₂' - Λ₂‖ ≤ C * t ^ 6 + ‖Λ₁' - Λ₁‖ * t ^ 5 := by
      have h1 : ‖Λ₂' - Λ₂‖ ≤
          ‖(Λ₂' - Λ₂) + (Λ₁' - Λ₁) * (t : ℂ) ^ 5‖ + ‖(Λ₁' - Λ₁) * (t : ℂ) ^ 5‖ := by
        convert norm_sub_le ((Λ₂' - Λ₂) + (Λ₁' - Λ₁) * (t : ℂ) ^ 5)
          ((Λ₁' - Λ₁) * (t : ℂ) ^ 5) using 2
        ring
      have h5 : ‖(Λ₁' - Λ₁) * (t : ℂ) ^ 5‖ = ‖Λ₁' - Λ₁‖ * t ^ 5 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      linarith
    have h6_le : t ^ 6 ≤ t := pow_le_of_le_one ht_pos.le ht_le1 (by decide)
    have h5_le : t ^ 5 ≤ t := pow_le_of_le_one ht_pos.le ht_le1 (by decide)
    have hC_le : C * t ^ 6 ≤ max C 0 * t := by
      calc
        C * t ^ 6 ≤ max C 0 * t ^ 6 :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ht_pos.le 6)
        _ ≤ max C 0 * t := mul_le_mul_of_nonneg_left h6_le (le_max_right C 0)
    have h1_le : ‖Λ₁' - Λ₁‖ * t ^ 5 ≤ ‖Λ₁' - Λ₁‖ * t :=
      mul_le_mul_of_nonneg_left h5_le (norm_nonneg _)
    have hM_ge : C * t ^ 6 + ‖Λ₁' - Λ₁‖ * t ^ 5 ≤ M * t := by
      calc
        C * t ^ 6 + ‖Λ₁' - Λ₁‖ * t ^ 5 ≤ max C 0 * t + ‖Λ₁' - Λ₁‖ * t :=
          add_le_add hC_le h1_le
        _ = (max C 0 + ‖Λ₁' - Λ₁‖) * t := by ring
        _ ≤ (max C 0 + ‖Λ₁' - Λ₁‖ + 1) * t :=
          mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
        _ = M * t := rfl
    have hMt : M * t ≤ ‖Λ₂' - Λ₂‖ / 2 := by
      calc
        M * t ≤ M * (‖Λ₂' - Λ₂‖ / (2 * M)) := mul_le_mul_of_nonneg_left ht_leM hM_pos.le
        _ = ‖Λ₂' - Λ₂‖ / 2 := by field_simp
    linarith
  have h1_zero : Λ₁' - Λ₁ = 0 := by
    by_contra hne
    have hpos : 0 < ‖Λ₁' - Λ₁‖ := norm_pos_iff.mpr hne
    set M : ℝ := max C 0 + 1
    have hM_pos : 0 < M := by positivity
    set t : ℝ := min (r / 2) (‖Λ₁' - Λ₁‖ / (2 * M))
    have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by positivity)
    have ht_lt : t < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have ht_leM : t ≤ ‖Λ₁' - Λ₁‖ / (2 * M) := min_le_right _ _
    have hmain := hpt ht_pos ht_lt
    rw [h2_zero, zero_div, zero_add, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le] at hmain
    have ht3_pos : 0 < t ^ 3 := by positivity
    have hle : ‖Λ₁' - Λ₁‖ ≤ C * t := by
      have hmul : ‖Λ₁' - Λ₁‖ * t ^ 3 ≤ (C * t) * t ^ 3 := by
        calc
          ‖Λ₁' - Λ₁‖ * t ^ 3 ≤ C * t ^ 4 := hmain
          _ = (C * t) * t ^ 3 := by ring
      exact le_of_mul_le_mul_right hmul ht3_pos
    have hCM : C ≤ M := (le_max_left C 0).trans (by dsimp [M]; linarith)
    have hC_le : C * t ≤ M * t := mul_le_mul_of_nonneg_right hCM ht_pos.le
    have hMt : M * t ≤ ‖Λ₁' - Λ₁‖ / 2 := by
      calc
        M * t ≤ M * (‖Λ₁' - Λ₁‖ / (2 * M)) := mul_le_mul_of_nonneg_left ht_leM hM_pos.le
        _ = ‖Λ₁' - Λ₁‖ / 2 := by field_simp
    linarith
  exact ⟨sub_eq_zero.mp h1_zero, sub_eq_zero.mp h2_zero⟩

/-- Counterexample to the printed `Λ₂ = -i K₁ / 2 + 3π K₂` formula in line 328 of
`Main_ArXiv.tex`: whenever `μ ≠ 0` (`-1 / 4 < μ`) and `-i K₁ / 2 + 3π K₂ ≠ 0`, the printed
formula omits `β²` and differs from the true connection constant `(-i K₁ / 2 + 3π K₂) β²`. -/
theorem printed_lambda2_ne_connection {μ : ℝ} (hμ : -1 / 4 < μ) (hμ0 : μ ≠ 0) {K₁ K₂ : ℂ}
    (hK : -Complex.I * K₁ / 2 + 3 * (Real.pi : ℂ) * K₂ ≠ 0) :
    -Complex.I * K₁ / 2 + 3 * (Real.pi : ℂ) * K₂ ≠
      (-Complex.I * K₁ / 2 + 3 * (Real.pi : ℂ) * K₂) * (beta μ : ℂ) ^ 2 := by
  intro heq
  have hb2 : (beta μ : ℂ) ^ 2 = 1 + 4 * (μ : ℂ) := by
    exact_mod_cast beta_sq hμ.le
  have hdiff : (-Complex.I * K₁ / 2 + 3 * (Real.pi : ℂ) * K₂) * (4 * (μ : ℂ)) = 0 := by
    rw [hb2] at heq
    linear_combination -heq
  have h4μ : (4 * (μ : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hμ0)
  exact (mul_ne_zero hK h4μ) hdiff

end

end Papers.arxiv_2506_21120
