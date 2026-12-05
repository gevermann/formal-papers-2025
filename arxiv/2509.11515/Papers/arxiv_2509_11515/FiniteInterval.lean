module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import Papers.arxiv_2509_11515.AppendixInterval
public import Papers.arxiv_2509_11515.IntervalDefs
public import Papers.arxiv_2509_11515.IntervalFourier
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Periodic Interval Solvability and Kernel Approximation for Bi-Laplacian Equations with Transport

This module formalizes Section 4 (Theorems 3 and 4) of `arXiv:2509.11515` on the finite periodic
interval $I = [0, 2\pi]$ under standard Lean axioms. We construct the auxiliary solution operators
$\tau_{a,b}$ on $H^4(I)$ ($a > 0$, $b \ne 0$) and $\tau_{0,b}$ on the zero-mean periodic subspace
$H^4_0(I)$ ($a = 0$, $b \ne 0$, $(G, 1)_{L^2(I)} = 0$), prove unique solvability of the linear
auxiliary equation, establish the $H^4(I)$ graph-norm and contraction estimates, prove existence,
uniqueness, and nontriviality of stationary periodic solutions, and establish $H^4(I)$ convergence
of solutions for uniformly converging periodic kernel sequences $G_m \to G$ in $C(I)$.

## Main declarations

* `Papers.arxiv_2509_11515.intervalAuxMapPos`,
  `Papers.arxiv_2509_11515.intervalAuxMapZero`: auxiliary solution operators $\tau_{a,b}$
  (mapping into $H^4(I)$ for $a > 0$, $b \ne 0$) and $\tau_{0,b}$ (mapping into $H^4_0(I)$ for
  $a = 0$, $b \ne 0$, and zero-mean $G$).
* `Papers.arxiv_2509_11515.solvesIntervalAuxProblem_iff_eq_auxMapPos`,
  `Papers.arxiv_2509_11515.solvesIntervalAuxProblem_iff_eq_auxMapZero`,
  `Papers.arxiv_2509_11515.existsUnique_solvesIntervalAuxProblem_of_pos`,
  `Papers.arxiv_2509_11515.existsUnique_solvesIntervalAuxProblem_of_zero`: unique periodic
  solvability of the linear auxiliary problem and fixed-point characterizations.
* `Papers.arxiv_2509_11515.h4IntervalGraphNorm_sq_intervalAuxMapPos_le`,
  `Papers.arxiv_2509_11515.h4IntervalGraphNorm_intervalAuxMapPos_sub_le`,
  `Papers.arxiv_2509_11515.h4IntervalGraphNorm_sq_intervalAuxMapZero_le`,
  `Papers.arxiv_2509_11515.h4IntervalGraphNorm_intervalAuxMapZero_sub_le`: $H^4(I)$ graph-norm
  upper bounds and Lipschitz contraction bounds.
* `Papers.arxiv_2509_11515.solvesIntervalEquation_ne_zero`,
  `Papers.arxiv_2509_11515.existsUnique_isFixedPt_and_solvesIntervalEquation_of_pos`,
  `Papers.arxiv_2509_11515.existsUnique_solvesIntervalEquation_of_pos`,
  `Papers.arxiv_2509_11515.existsUnique_isFixedPt_and_solvesIntervalEquation_of_zero`,
  `Papers.arxiv_2509_11515.existsUnique_solvesIntervalEquation_of_zero`: Theorem 3 (Cases I and
  II, plus nontriviality).
* `Papers.arxiv_2509_11515.existsUnique_and_tendsto_solvesIntervalEquation_of_pos`,
  `Papers.arxiv_2509_11515.existsUnique_and_tendsto_solvesIntervalEquation_of_zero`: Theorem 4
  (existence in the sense of sequences and $H^4(I)$ / $H^4_0(I)$ convergence in Cases I and II).

## Source correspondence

* Auxiliary operators $\tau_{a,b}$ and $\tau_{0,b}$, Fourier representation, norm bound, and
  contraction (`nfnldbi.tex:865-953`):
  `intervalAuxMapPos`, `intervalAuxMapZero`, `solvesIntervalAuxProblem_iff_eq_auxMapPos`,
  `solvesIntervalAuxProblem_iff_eq_auxMapZero`, `h4IntervalGraphNorm_sq_intervalAuxMapPos_le`,
  `h4IntervalGraphNorm_intervalAuxMapPos_sub_le`, `h4IntervalGraphNorm_sq_intervalAuxMapZero_le`,
  `h4IntervalGraphNorm_intervalAuxMapZero_sub_le`.
* Theorem 3 (`nfnldbi.tex:470-501`, `954-961`):
  `existsUnique_isFixedPt_and_solvesIntervalEquation_of_pos`,
  `existsUnique_solvesIntervalEquation_of_pos`,
  `existsUnique_isFixedPt_and_solvesIntervalEquation_of_zero`,
  `existsUnique_solvesIntervalEquation_of_zero`, `solvesIntervalEquation_ne_zero`.
* Theorem 4 (`nfnldbi.tex:528-579`, `970-1062`):
  `existsUnique_and_tendsto_solvesIntervalEquation_of_pos`,
  `existsUnique_and_tendsto_solvesIntervalEquation_of_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology TopologicalSpace Set TauCeti
open scoped ENNReal NNReal

/-! ### Section 1: Auxiliary Operators $\tau_{a,b}$ and $\tau_{0,b}$ and Contraction -/

private theorem caratheodoryLipschitz_interval_l_pos
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) : 0 < l :=
  (isCaratheodoryLipschitz_iff.mp hF).2.2.2.2.2.2.1

private lemma enorm_div_le_div_enorm (z w : ℂ) : ‖z / w‖ₑ ≤ ‖z‖ₑ / ‖w‖ₑ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · change (‖z / w‖₊ : ℝ≥0∞) ≤ (‖z‖₊ : ℝ≥0∞) / (‖w‖₊ : ℝ≥0∞)
    rw [nnNorm_div, ENNReal.coe_div (nnNorm_ne_zero_iff.mpr hw)]

private lemma enorm_div_symbol_le (H : C(IntervalI, ℝ)) (a b : ℝ) (n : ℤ) :
    ‖intervalContFourierCoeff H n / intervalSymbol a b n‖ₑ ≤ intervalMultiplierNorm H a b ∧
    ‖(n : ℂ) ^ 4 * intervalContFourierCoeff H n / intervalSymbol a b n‖ₑ ≤
      intervalMultiplierNorm H a b := by
  rw [intervalMultiplierNorm_def]
  exact ⟨(enorm_div_le_div_enorm _ _).trans ((le_iSup
      (fun j : ℤ ↦ ‖intervalContFourierCoeff H j‖ₑ / ‖intervalSymbol a b j‖ₑ) n).trans
      (le_max_left _ _)),
    (enorm_div_le_div_enorm _ _).trans ((le_iSup (fun j : ℤ ↦
      ‖(j : ℂ) ^ 4 * intervalContFourierCoeff H j‖ₑ / ‖intervalSymbol a b j‖ₑ) n).trans
      (le_max_right _ _))⟩

private lemma symbol_ne_zero_or_fourierCoeff_eq_zero {G : C(IntervalI, ℝ)} {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤) (n : ℤ) :
    intervalSymbol a b n ≠ 0 ∨ intervalContFourierCoeff G n = 0 := by
  by_contra h; push Not at h
  have htop : ‖intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol a b n‖ₑ = ⊤ := by
    rw [h.1, eNorm_zero]; exact ENNReal.div_zero (eNorm_ne_zero.mpr h.2)
  have hle : ‖intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol a b n‖ₑ ≤
      intervalMultiplierNorm G a b := by
    rw [intervalMultiplierNorm_def]
    exact (le_iSup (fun k : ℤ ↦ ‖intervalContFourierCoeff G k‖ₑ / ‖intervalSymbol a b k‖ₑ)
      n).trans (le_max_left _ _)
  exact hN.not_ge (htop ▸ hle)

private def intervalAuxCoeff (G : C(IntervalI, ℝ)) (a b : ℝ)
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ) * intervalContFourierCoeff G n *
    intervalLpFourierCoeff f n / intervalSymbol a b n

private lemma intervalAuxCoeff_conj (G : C(IntervalI, ℝ)) (a b : ℝ)
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    intervalAuxCoeff G a b f (-n) = star (intervalAuxCoeff G a b f n) := by
  simp only [intervalAuxCoeff, intervalContFourierCoeff_neg_freq, intervalLpFourierCoeff_neg_freq,
    intervalSymbol_neg_freq, Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal]

private lemma weight_mul_norm_sq_intervalAuxCoeff_le {G : C(IntervalI, ℝ)} {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤)
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) (n : ℤ) :
    (1 + (n : ℝ) ^ 8) * ‖intervalAuxCoeff G a b f n‖ ^ 2 ≤
      4 * Real.pi * (intervalMultiplierNorm G a b).toReal ^ 2 *
        ‖intervalLpFourierCoeff f n‖ ^ 2 := by
  have hd := enorm_div_symbol_le G a b n
  have hd0 : ‖intervalContFourierCoeff G n / intervalSymbol a b n‖ ≤
      (intervalMultiplierNorm G a b).toReal := by
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hN.ne hd.1
  have hd4 : ‖(n : ℂ) ^ 4 * intervalContFourierCoeff G n / intervalSymbol a b n‖ ≤
      (intervalMultiplierNorm G a b).toReal := by
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hN.ne hd.2
  have hb0 : ‖intervalAuxCoeff G a b f n‖ ≤ Real.sqrt (2 * Real.pi) *
      (intervalMultiplierNorm G a b).toReal * ‖intervalLpFourierCoeff f n‖ := by
    rw [show intervalAuxCoeff G a b f n = (Real.sqrt (2 * Real.pi) : ℂ) *
        (intervalContFourierCoeff G n / intervalSymbol a b n) * intervalLpFourierCoeff f n by
      simp only [intervalAuxCoeff]; ring, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd0 (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hb4 : ‖(n : ℂ) ^ 4 * intervalAuxCoeff G a b f n‖ ≤ Real.sqrt (2 * Real.pi) *
      (intervalMultiplierNorm G a b).toReal * ‖intervalLpFourierCoeff f n‖ := by
    rw [show (n : ℂ) ^ 4 * intervalAuxCoeff G a b f n = (Real.sqrt (2 * Real.pi) : ℂ) *
        ((n : ℂ) ^ 4 * intervalContFourierCoeff G n / intervalSymbol a b n) *
        intervalLpFourierCoeff f n by simp only [intervalAuxCoeff]; ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd4 (Real.sqrt_nonneg _)) (norm_nonneg _)
  have h0 := pow_le_pow_left₀ (norm_nonneg _) hb0 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hb4 2
  have hn8 : ‖(n : ℂ) ^ 4 * intervalAuxCoeff G a b f n‖ ^ 2 =
      (n : ℝ) ^ 8 * ‖intervalAuxCoeff G a b f n‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_intCast, mul_pow, ← pow_mul,
      show 4 * 2 = 2 * 4 by norm_num, pow_mul, sq_abs]; ring
  rw [hn8] at h4
  calc (1 + (n : ℝ) ^ 8) * ‖intervalAuxCoeff G a b f n‖ ^ 2
      = ‖intervalAuxCoeff G a b f n‖ ^ 2 + (n : ℝ) ^ 8 * ‖intervalAuxCoeff G a b f n‖ ^ 2 := by
        ring
    _ ≤ 2 * Real.sqrt (2 * Real.pi) ^ 2 * (intervalMultiplierNorm G a b).toReal ^ 2 *
          ‖intervalLpFourierCoeff f n‖ ^ 2 := by linarith
    _ = 4 * Real.pi * (intervalMultiplierNorm G a b).toReal ^ 2 *
          ‖intervalLpFourierCoeff f n‖ ^ 2 := by rw [Real.sq_sqrt Real.two_pi_pos.le]; ring

private lemma summable_intervalAuxCoeff {G : C(IntervalI, ℝ)} {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤)
    (f : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 8) * ‖intervalAuxCoeff G a b f n‖ ^ 2 := by
  refine ((summable_norm_sq_intervalLpFourierCoeff f).mul_left
      (4 * Real.pi * (intervalMultiplierNorm G a b).toReal ^ 2)).of_nonneg_of_le
    (fun n ↦ ?_) (weight_mul_norm_sq_intervalAuxCoeff_le hN f)
  have hn8 : 0 ≤ (n : ℝ) ^ 8 := by rw [show (n : ℝ) ^ 8 = ((n : ℝ) ^ 4) ^ 2 by ring]; positivity
  exact mul_nonneg (by linarith) (sq_nonneg _)

private def intervalAuxMapOfLtTop {G : C(IntervalI, ℝ)} {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    Wkp (volume : Measure ℝ) openIntervalI 2 4 :=
  periodicH4OfCoeff (intervalAuxCoeff G a b (intervalNemytskiiLp hF v))
    (summable_intervalAuxCoeff hN (intervalNemytskiiLp hF v))
    (intervalAuxCoeff_conj G a b (intervalNemytskiiLp hF v))

private lemma intervalAuxMapOfLtTop_mem {G : C(IntervalI, ℝ)} {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    intervalAuxMapOfLtTop hF hN v ∈ periodicH4Submodule :=
  periodicH4OfCoeff_mem _ _

private lemma intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop {G : C(IntervalI, ℝ)}
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4)
    (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI 0 (intervalAuxMapOfLtTop hF hN v)) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * intervalContFourierCoeff G n *
        intervalLpFourierCoeff (intervalNemytskiiLp hF v) n / intervalSymbol a b n :=
  intervalLpFourierCoeff_periodicH4OfCoeff _ _ n

private lemma intervalLpFourierCoeff_four_intervalAuxMapOfLtTop {G : C(IntervalI, ℝ)}
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4)
    (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI 4 (intervalAuxMapOfLtTop hF hN v)) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * (n : ℂ) ^ 4 * intervalContFourierCoeff G n *
        intervalLpFourierCoeff (intervalNemytskiiLp hF v) n / intervalSymbol a b n := by
  rw [intervalLpFourierCoeff_wkpDerivL_four (intervalAuxMapOfLtTop_mem hF hN v) n,
    intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF hN v n]; ring

private lemma solvesIntervalAuxProblem_intervalAuxMapOfLtTop {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    SolvesIntervalAuxProblem a b G F v (intervalAuxMapOfLtTop hF hN v) := by
  rw [solvesIntervalAuxProblem_iff_fourierCoeff hG_per hF v (intervalAuxMapOfLtTop_mem hF hN v)]
  intro n; rw [intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF hN v n]
  rcases symbol_ne_zero_or_fourierCoeff_eq_zero hN n with hsym | hG0
  · exact mul_div_cancel₀ _ hsym
  · simp [hG0]

private lemma graphNorm_sq_le_of_fourierAuxCoeff {G : C(IntervalI, ℝ)} {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤)
    {w : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hw : w ∈ periodicH4Submodule)
    {g : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))}
    (hcoeff : ∀ n : ℤ,
      intervalLpFourierCoeff (wkpDerivL openIntervalI 0 w) n = intervalAuxCoeff G a b g n) :
    h4IntervalGraphNorm w ^ 2 ≤
      4 * Real.pi * (intervalMultiplierNorm G a b).toReal ^ 2 * ‖g‖ ^ 2 := by
  rw [h4IntervalGraphNorm_sq]
  refine hasSum_le (fun n ↦ ?_)
    ((sum_norm_sq_intervalLpFourierCoeff (wkpDerivL openIntervalI 0 w)).add
      (sum_norm_sq_intervalLpFourierCoeff (wkpDerivL openIntervalI 4 w)))
    ((sum_norm_sq_intervalLpFourierCoeff g).mul_left
      (4 * Real.pi * (intervalMultiplierNorm G a b).toReal ^ 2))
  rw [intervalLpFourierCoeff_wkpDerivL_four hw n, hcoeff n]
  have hn8 : ‖(n : ℂ) ^ 4 * intervalAuxCoeff G a b g n‖ ^ 2 =
      (n : ℝ) ^ 8 * ‖intervalAuxCoeff G a b g n‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_intCast, mul_pow, ← pow_mul,
      show 4 * 2 = 2 * 4 by norm_num, pow_mul, sq_abs]; ring
  rw [hn8, show ‖intervalAuxCoeff G a b g n‖ ^ 2 +
      (n : ℝ) ^ 8 * ‖intervalAuxCoeff G a b g n‖ ^ 2 =
    (1 + (n : ℝ) ^ 8) * ‖intervalAuxCoeff G a b g n‖ ^ 2 by ring]
  exact weight_mul_norm_sq_intervalAuxCoeff_le hN g n

private lemma h4IntervalGraphNorm_sq_intervalAuxMapOfLtTop_le {G : C(IntervalI, ℝ)}
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm (intervalAuxMapOfLtTop hF hN v) ^ 2 ≤
      4 * Real.pi * (intervalMultiplierNorm G a b).toReal ^ 2 * ‖intervalNemytskiiLp hF v‖ ^ 2 :=
  graphNorm_sq_le_of_fourierAuxCoeff hN (intervalAuxMapOfLtTop_mem hF hN v)
    (intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF hN v)

private lemma h4IntervalGraphNorm_intervalAuxMapOfLtTop_sub_le {G : C(IntervalI, ℝ)}
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (hN : intervalMultiplierNorm G a b < ⊤) (v₁ v₂ : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm (intervalAuxMapOfLtTop hF hN v₁ - intervalAuxMapOfLtTop hF hN v₂) ≤
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * l *
        h4IntervalGraphNorm (v₁ - v₂) := by
  set u₁ := intervalAuxMapOfLtTop hF hN v₁; set u₂ := intervalAuxMapOfLtTop hF hN v₂
  set f₁ := intervalNemytskiiLp hF v₁; set f₂ := intervalNemytskiiLp hF v₂
  have hsub_per : u₁ - u₂ ∈ periodicH4Submodule :=
    periodicH4Submodule.sub_mem (intervalAuxMapOfLtTop_mem hF hN v₁)
      (intervalAuxMapOfLtTop_mem hF hN v₂)
  have hsq : h4IntervalGraphNorm (u₁ - u₂) ^ 2 ≤
      (2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * ‖f₁ - f₂‖) ^ 2 := by
    rw [show (2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * ‖f₁ - f₂‖) ^ 2 =
        4 * Real.sqrt Real.pi ^ 2 * (intervalMultiplierNorm G a b).toReal ^ 2 * ‖f₁ - f₂‖ ^ 2 by
      ring, Real.sq_sqrt Real.pi_pos.le]
    refine graphNorm_sq_le_of_fourierAuxCoeff hN hsub_per fun n ↦ ?_
    rw [map_sub, intervalLpFourierCoeff_sub,
      intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF hN v₁ n,
      intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF hN v₂ n, intervalAuxCoeff,
      intervalLpFourierCoeff_sub]; ring
  have hnorm_le : h4IntervalGraphNorm (u₁ - u₂) ≤
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * ‖f₁ - f₂‖ :=
    (sq_le_sq₀ (h4IntervalGraphNorm_nonneg _) (by positivity)).mp hsq
  have hlip : ‖f₁ - f₂‖ ≤ l * h4IntervalGraphNorm (v₁ - v₂) :=
    (norm_intervalNemytskiiLp_sub_le hF v₁ v₂).trans
      ((by rw [← map_sub] : l * ‖wkpDerivL openIntervalI 0 v₁ - wkpDerivL openIntervalI 0 v₂‖ =
        l * ‖wkpDerivL openIntervalI 0 (v₁ - v₂)‖).trans_le
        (mul_le_mul_of_nonneg_left (norm_wkpDerivL_zero_le_h4IntervalGraphNorm (v₁ - v₂))
          (caratheodoryLipschitz_interval_l_pos hF).le))
  exact (hnorm_le.trans (mul_le_mul_of_nonneg_left hlip (by positivity))).trans_eq (by ring)

/-- Auxiliary solution operator $\tau_{a,b}$ in the noncritical periodic regime ($a > 0$,
$b \ne 0$), synthesizing the periodic Sobolev function whose $n$-th Fourier coefficient is
$\sqrt{2\pi}\,\frac{G_n F(v(\cdot), \cdot)_n}{n^4 - a - i b n}$. -/
def intervalAuxMapPos (G : C(IntervalI, ℝ)) {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ}
    {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ} (ha : 0 < a)
    (hb : b ≠ 0) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    Wkp (volume : Measure ℝ) openIntervalI 2 4 :=
  intervalAuxMapOfLtTop hF (intervalMultiplierNorm_lt_top_of_pos G ha hb) v

/-- Every value of `intervalAuxMapPos` belongs to $H^4(I)$. -/
theorem intervalAuxMapPos_mem (G : C(IntervalI, ℝ)) {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    intervalAuxMapPos G hF ha hb v ∈ periodicH4Submodule :=
  intervalAuxMapOfLtTop_mem hF (intervalMultiplierNorm_lt_top_of_pos G ha hb) v

/-- Discrete Fourier coefficient formula for the value of $\tau_{a,b} v$ ($a > 0$, $b \ne 0$). -/
theorem intervalLpFourierCoeff_zero_intervalAuxMapPos (G : C(IntervalI, ℝ))
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI 0 (intervalAuxMapPos G hF ha hb v)) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * intervalContFourierCoeff G n *
        intervalLpFourierCoeff (intervalNemytskiiLp hF v) n / intervalSymbol a b n :=
  intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF
    (intervalMultiplierNorm_lt_top_of_pos G ha hb) v n

/-- Discrete Fourier coefficient formula for the fourth weak derivative of $\tau_{a,b} v$
($a > 0$, $b \ne 0$). -/
theorem intervalLpFourierCoeff_four_intervalAuxMapPos (G : C(IntervalI, ℝ))
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI 4 (intervalAuxMapPos G hF ha hb v)) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * (n : ℂ) ^ 4 * intervalContFourierCoeff G n *
        intervalLpFourierCoeff (intervalNemytskiiLp hF v) n / intervalSymbol a b n :=
  intervalLpFourierCoeff_four_intervalAuxMapOfLtTop hF
    (intervalMultiplierNorm_lt_top_of_pos G ha hb) v n

/-- Squared $H^4(I)$ graph-norm bound for $\tau_{a,b}$ ($a > 0$, $b \ne 0$):
$\|\tau_{a,b} v\|_{H^4(I)}^2 \le 4\pi\,\mathcal{N}_{a,b}^2\,\|F(v(\cdot), \cdot)\|_{L^2(I)}^2$. -/
theorem h4IntervalGraphNorm_sq_intervalAuxMapPos_le (G : C(IntervalI, ℝ)) {F : ℝ → IntervalI → ℝ}
    {k : ℝ} {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm (intervalAuxMapPos G hF ha hb v) ^ 2 ≤
      4 * Real.pi * (intervalMultiplierNorm G a b).toReal ^ 2 * ‖intervalNemytskiiLp hF v‖ ^ 2 :=
  h4IntervalGraphNorm_sq_intervalAuxMapOfLtTop_le hF
    (intervalMultiplierNorm_lt_top_of_pos G ha hb) v

/-- Lipschitz contraction estimate in the $H^4(I)$ graph norm for $\tau_{a,b}$ ($a > 0$,
$b \ne 0$): $\|\tau_{a,b} v_1 - \tau_{a,b} v_2\|_{H^4(I)} \le
2\sqrt{\pi}\,\mathcal{N}_{a,b}\,l\,\|v_1 - v_2\|_{H^4(I)}$. -/
theorem h4IntervalGraphNorm_intervalAuxMapPos_sub_le (G : C(IntervalI, ℝ)) {F : ℝ → IntervalI → ℝ}
    {k : ℝ} {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (v₁ v₂ : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm (intervalAuxMapPos G hF ha hb v₁ - intervalAuxMapPos G hF ha hb v₂) ≤
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * l *
        h4IntervalGraphNorm (v₁ - v₂) :=
  h4IntervalGraphNorm_intervalAuxMapOfLtTop_sub_le hF
    (intervalMultiplierNorm_lt_top_of_pos G ha hb) v₁ v₂

/-- For periodic $G \in C(I)$ with $G(0) = G(2\pi)$ and $a > 0$, $b \ne 0$, a function
$u \in H^4(I)$ solves the linear auxiliary problem for $v$ if and only if $u = \tau_{a,b} v$. -/
theorem solvesIntervalAuxProblem_iff_eq_auxMapPos {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4)
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : u ∈ periodicH4Submodule) :
    SolvesIntervalAuxProblem a b G F v u ↔ u = intervalAuxMapPos G hF ha hb v := by
  refine ⟨fun hsol ↦ ?_, fun heq ↦ heq ▸ solvesIntervalAuxProblem_intervalAuxMapOfLtTop hG_per hF
    (intervalMultiplierNorm_lt_top_of_pos G ha hb) v⟩
  have hw_sol : SolvesIntervalAuxProblem a b G F v (intervalAuxMapPos G hF ha hb v) :=
    solvesIntervalAuxProblem_intervalAuxMapOfLtTop hG_per hF
      (intervalMultiplierNorm_lt_top_of_pos G ha hb) v
  refine intervalBiLaplacianTransportOp_injOn_of_pos ha hb hu
    (intervalAuxMapPos_mem G hF ha hb v) (Lp.ext_iff.mpr ?_)
  filter_upwards [solvesIntervalAuxProblem_iff.mp hsol, solvesIntervalAuxProblem_iff.mp hw_sol]
    with x hxu hxw using hxu.trans hxw.symm

/-- Unique solvability in $H^4(I)$ of the periodic linear auxiliary problem when $a > 0$,
$b \ne 0$, and $G(0) = G(2\pi)$. -/
theorem existsUnique_solvesIntervalAuxProblem_of_pos {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    ∃! u : Wkp (volume : Measure ℝ) openIntervalI 2 4,
      u ∈ periodicH4Submodule ∧ SolvesIntervalAuxProblem a b G F v u :=
  ⟨intervalAuxMapPos G hF ha hb v,
    ⟨intervalAuxMapPos_mem G hF ha hb v,
      (solvesIntervalAuxProblem_iff_eq_auxMapPos hG_per hF ha hb v
        (intervalAuxMapPos_mem G hF ha hb v)).mpr rfl⟩,
    fun _ ⟨hu_mem, hu_sol⟩ ↦
      (solvesIntervalAuxProblem_iff_eq_auxMapPos hG_per hF ha hb v hu_mem).mp hu_sol⟩

/-- Fixed-point characterization in $H^4(I)$ for $a > 0$, $b \ne 0$: $u \in H^4(I)$ solves the
periodic nonlinear integro-differential equation if and only if $u$ is a fixed point of
$\tau_{a,b}$. -/
theorem solvesIntervalEquation_iff_isFixedPt_auxMapPos {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) {u : Wkp (volume : Measure ℝ) openIntervalI 2 4}
    (hu : u ∈ periodicH4Submodule) :
    SolvesIntervalEquation a b G F u ↔ Function.IsFixedPt (intervalAuxMapPos G hF ha hb) u := by
  rw [solvesIntervalEquation_iff_aux,
    solvesIntervalAuxProblem_iff_eq_auxMapPos hG_per hF ha hb u hu, Function.IsFixedPt, eq_comm]

attribute [irreducible] intervalAuxMapPos

/-- Auxiliary solution operator $\tau_{0,b}$ in the critical zero-mean periodic regime ($a = 0$,
$b \ne 0$, $(G, 1)_{L^2(I)} = 0$), mapping into the constrained zero-mean periodic subspace
$H^4_0(I)$. -/
def intervalAuxMapZero {G : C(IntervalI, ℝ)} (horth : HasIntervalZeroMean G)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    Wkp (volume : Measure ℝ) openIntervalI 2 4 :=
  intervalAuxMapOfLtTop hF ((intervalMultiplierNorm_zero_lt_top_iff G hb).mpr horth) v

/-- Every value of `intervalAuxMapZero` belongs to the zero-mean periodic subspace $H^4_0(I)$. -/
theorem intervalAuxMapZero_mem {G : C(IntervalI, ℝ)} (horth : HasIntervalZeroMean G)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    intervalAuxMapZero horth hF hb v ∈ periodicH4ZeroMeanSubmodule := by
  rw [mem_periodicH4ZeroMeanSubmodule_iff_fourierCoeff_zero]
  have hN0 := (intervalMultiplierNorm_zero_lt_top_iff G hb).mpr horth
  refine ⟨intervalAuxMapOfLtTop_mem hF hN0 v, ?_⟩
  rw [intervalAuxMapZero, intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF hN0 v 0,
    (intervalContFourierCoeff_zero_eq_zero_iff G).mpr horth]; simp

/-- Discrete Fourier coefficient formula for the value of $\tau_{0,b} v$ ($a = 0$, $b \ne 0$,
zero-mean $G$). -/
theorem intervalLpFourierCoeff_zero_intervalAuxMapZero {G : C(IntervalI, ℝ)}
    (horth : HasIntervalZeroMean G) {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI 0 (intervalAuxMapZero horth hF hb v)) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * intervalContFourierCoeff G n *
        intervalLpFourierCoeff (intervalNemytskiiLp hF v) n / intervalSymbol 0 b n :=
  intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF
    ((intervalMultiplierNorm_zero_lt_top_iff G hb).mpr horth) v n

/-- Discrete Fourier coefficient formula for the fourth weak derivative of $\tau_{0,b} v$
($a = 0$, $b \ne 0$, zero-mean $G$). -/
theorem intervalLpFourierCoeff_four_intervalAuxMapZero {G : C(IntervalI, ℝ)}
    (horth : HasIntervalZeroMean G) {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) (n : ℤ) :
    intervalLpFourierCoeff (wkpDerivL openIntervalI 4 (intervalAuxMapZero horth hF hb v)) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * (n : ℂ) ^ 4 * intervalContFourierCoeff G n *
        intervalLpFourierCoeff (intervalNemytskiiLp hF v) n / intervalSymbol 0 b n :=
  intervalLpFourierCoeff_four_intervalAuxMapOfLtTop hF
    ((intervalMultiplierNorm_zero_lt_top_iff G hb).mpr horth) v n

/-- Squared $H^4(I)$ graph-norm bound for $\tau_{0,b}$ ($a = 0$, $b \ne 0$, zero-mean $G$):
$\|\tau_{0,b} v\|_{H^4(I)}^2 \le 4\pi\,\mathcal{N}_{0,b}^2\,\|F(v(\cdot), \cdot)\|_{L^2(I)}^2$. -/
theorem h4IntervalGraphNorm_sq_intervalAuxMapZero_le {G : C(IntervalI, ℝ)}
    (horth : HasIntervalZeroMean G) {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm (intervalAuxMapZero horth hF hb v) ^ 2 ≤
      4 * Real.pi * (intervalMultiplierNorm G 0 b).toReal ^ 2 * ‖intervalNemytskiiLp hF v‖ ^ 2 :=
  h4IntervalGraphNorm_sq_intervalAuxMapOfLtTop_le hF
    ((intervalMultiplierNorm_zero_lt_top_iff G hb).mpr horth) v

/-- Lipschitz contraction estimate in the $H^4(I)$ graph norm for $\tau_{0,b}$ ($a = 0$,
$b \ne 0$, zero-mean $G$): $\|\tau_{0,b} v_1 - \tau_{0,b} v_2\|_{H^4(I)} \le
2\sqrt{\pi}\,\mathcal{N}_{0,b}\,l\,\|v_1 - v_2\|_{H^4(I)}$. -/
theorem h4IntervalGraphNorm_intervalAuxMapZero_sub_le {G : C(IntervalI, ℝ)}
    (horth : HasIntervalZeroMean G) {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (v₁ v₂ : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    h4IntervalGraphNorm (intervalAuxMapZero horth hF hb v₁ - intervalAuxMapZero horth hF hb v₂) ≤
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm G 0 b).toReal * l *
        h4IntervalGraphNorm (v₁ - v₂) :=
  h4IntervalGraphNorm_intervalAuxMapOfLtTop_sub_le hF
    ((intervalMultiplierNorm_zero_lt_top_iff G hb).mpr horth) v₁ v₂

/-- For periodic zero-mean $G \in C(I)$ with $G(0) = G(2\pi)$, $(G, 1)_{L^2(I)} = 0$, and
$b \ne 0$, a function $u \in H^4_0(I)$ solves the linear auxiliary problem at $a = 0$ for $v$ if
and only if $u = \tau_{0,b} v$. -/
theorem solvesIntervalAuxProblem_iff_eq_auxMapZero {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) (horth : HasIntervalZeroMean G)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4)
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : u ∈ periodicH4ZeroMeanSubmodule) :
    SolvesIntervalAuxProblem 0 b G F v u ↔ u = intervalAuxMapZero horth hF hb v := by
  refine ⟨fun hsol ↦ ?_, fun heq ↦ heq ▸ solvesIntervalAuxProblem_intervalAuxMapOfLtTop hG_per hF
    ((intervalMultiplierNorm_zero_lt_top_iff G hb).mpr horth) v⟩
  have hw_sol : SolvesIntervalAuxProblem 0 b G F v (intervalAuxMapZero horth hF hb v) :=
    solvesIntervalAuxProblem_intervalAuxMapOfLtTop hG_per hF
      ((intervalMultiplierNorm_zero_lt_top_iff G hb).mpr horth) v
  refine intervalBiLaplacianTransportOp_zero_injOn_zeroMean hb hu
    (intervalAuxMapZero_mem horth hF hb v) (Lp.ext_iff.mpr ?_)
  filter_upwards [solvesIntervalAuxProblem_iff.mp hsol, solvesIntervalAuxProblem_iff.mp hw_sol]
    with x hxu hxw using hxu.trans hxw.symm

/-- Unique solvability in the constrained zero-mean periodic space $H^4_0(I)$ of the linear
auxiliary problem when $a = 0$, $b \ne 0$, $G(0) = G(2\pi)$, and $(G, 1)_{L^2(I)} = 0$. -/
theorem existsUnique_solvesIntervalAuxProblem_of_zero {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) (horth : HasIntervalZeroMean G)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (v : Wkp (volume : Measure ℝ) openIntervalI 2 4) :
    ∃! u : Wkp (volume : Measure ℝ) openIntervalI 2 4,
      u ∈ periodicH4ZeroMeanSubmodule ∧ SolvesIntervalAuxProblem 0 b G F v u :=
  ⟨intervalAuxMapZero horth hF hb v,
    ⟨intervalAuxMapZero_mem horth hF hb v,
      (solvesIntervalAuxProblem_iff_eq_auxMapZero hG_per horth hF hb v
        (intervalAuxMapZero_mem horth hF hb v)).mpr rfl⟩,
    fun _ ⟨hu_mem, hu_sol⟩ ↦
      (solvesIntervalAuxProblem_iff_eq_auxMapZero hG_per horth hF hb v hu_mem).mp hu_sol⟩

/-- Fixed-point characterization in $H^4_0(I)$ for $a = 0$, $b \ne 0$, and zero-mean $G$:
$u \in H^4_0(I)$ solves the periodic nonlinear integro-differential equation if and only if $u$
is a fixed point of $\tau_{0,b}$. -/
theorem solvesIntervalEquation_iff_isFixedPt_auxMapZero {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) (horth : HasIntervalZeroMean G)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : u ∈ periodicH4ZeroMeanSubmodule) :
    SolvesIntervalEquation 0 b G F u ↔ Function.IsFixedPt (intervalAuxMapZero horth hF hb) u := by
  rw [solvesIntervalEquation_iff_aux,
    solvesIntervalAuxProblem_iff_eq_auxMapZero hG_per horth hF hb u hu, Function.IsFixedPt,
    eq_comm]

attribute [irreducible] intervalAuxMapZero

/-! ### Section 2: Banach Contraction on Closed Periodic Subsets and Stationary Solvability -/

private theorem existsUnique_isFixedPt_of_closedSet_contraction
    {S : Set (Wkp (volume : Measure ℝ) openIntervalI 2 4)} (hS_closed : IsClosed S)
    (h0 : (0 : Wkp (volume : Measure ℝ) openIntervalI 2 4) ∈ S)
    (hS_sub_per : ∀ u v, u ∈ S → v ∈ S → u - v ∈ periodicH4Submodule)
    {T : Wkp (volume : Measure ℝ) openIntervalI 2 4 → Wkp (volume : Measure ℝ) openIntervalI 2 4}
    (hT_maps : ∀ u, u ∈ S → T u ∈ S) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hT_lip : ∀ u v, u ∈ S → v ∈ S →
      h4IntervalGraphNorm (T u - T v) ≤ q * h4IntervalGraphNorm (u - v)) :
    ∃! v : Wkp (volume : Measure ℝ) openIntervalI 2 4, v ∈ S ∧ Function.IsFixedPt T v := by
  let x : ℕ → Wkp (volume : Measure ℝ) openIntervalI 2 4 := fun n ↦ T^[n] 0
  have hx_mem (n : ℕ) : x n ∈ S := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [show x (n + 1) = T (x n) from Function.iterate_succ_apply' T n 0]
      exact hT_maps (x n) ih
  have hstep (n : ℕ) :
      h4IntervalGraphNorm (x (n + 1) - x n) ≤ h4IntervalGraphNorm (T 0) * q ^ n := by
    induction n with
      | zero =>
        simp only [x, zero_add, Function.iterate_zero, id_eq, Function.iterate_one, sub_zero,
          pow_zero, mul_one]; exact le_rfl
      | succ n ih =>
        calc h4IntervalGraphNorm (x (n + 2) - x (n + 1))
            = h4IntervalGraphNorm (T (x (n + 1)) - T (x n)) := by
              simp only [x, Function.iterate_succ_apply']
          _ ≤ q * h4IntervalGraphNorm (x (n + 1) - x n) :=
              hT_lip (x (n + 1)) (x n) (hx_mem (n + 1)) (hx_mem n)
          _ ≤ q * (h4IntervalGraphNorm (T 0) * q ^ n) := mul_le_mul_of_nonneg_left ih hq0
          _ = h4IntervalGraphNorm (T 0) * q ^ (n + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq x := by
    refine cauchySeq_of_le_geometric q (2 * h4IntervalGraphNorm (T 0)) hq1 fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact (norm_le_two_mul_h4IntervalGraphNorm
      (hS_sub_per _ _ (hx_mem (n + 1)) (hx_mem n))).trans
      ((mul_le_mul_of_nonneg_left (hstep n) (by norm_num)).trans_eq (by ring))
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_mem : v ∈ S := hS_closed.mem_of_tendsto hv_lim (Eventually.of_forall hx_mem)
  have hTv_lim : Tendsto (fun n : ℕ ↦ T (x n)) atTop (nhds (T v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).const_mul (2 * q))
    calc ‖T (x n) - T v‖
        ≤ 2 * h4IntervalGraphNorm (T (x n) - T v) := norm_le_two_mul_h4IntervalGraphNorm
          (hS_sub_per _ _ (hT_maps (x n) (hx_mem n)) (hT_maps v hv_mem))
      _ ≤ 2 * (q * h4IntervalGraphNorm (x n - v)) :=
          mul_le_mul_of_nonneg_left (hT_lip (x n) v (hx_mem n) hv_mem) (by norm_num)
      _ ≤ 2 * q * ‖x n - v‖ :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (h4IntervalGraphNorm_le_norm (x n - v)) hq0) (by norm_num)).trans_eq (by ring)
  have hshift : Tendsto (fun n : ℕ ↦ T (x n)) atTop (nhds v) := by
    rw [show (fun n : ℕ ↦ T (x n)) = fun n : ℕ ↦ x (n + 1) from
      funext fun n ↦ (Function.iterate_succ_apply' T n 0).symm]
    exact (tendsto_add_atTop_iff_nat 1).mpr hv_lim
  have hv_fix : Function.IsFixedPt T v := tendsto_nhds_unique hTv_lim hshift
  refine ⟨v, ⟨hv_mem, hv_fix⟩, fun w ⟨hw_mem, hw_fix⟩ ↦ ?_⟩
  have hle : h4IntervalGraphNorm (w - v) ≤ q * h4IntervalGraphNorm (w - v) := by
    calc h4IntervalGraphNorm (w - v)
        = h4IntervalGraphNorm (T w - T v) := by rw [hw_fix.eq, hv_fix.eq]
      _ ≤ q * h4IntervalGraphNorm (w - v) := hT_lip w v hw_mem hv_mem
  have hgn0 : h4IntervalGraphNorm (w - v) = 0 :=
    le_antisymm (by nlinarith [h4IntervalGraphNorm_nonneg (w - v)])
      (h4IntervalGraphNorm_nonneg (w - v))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    ((norm_le_two_mul_h4IntervalGraphNorm (hS_sub_per w v hw_mem hv_mem)).trans
      (by rw [hgn0]; norm_num)) (norm_nonneg _)))

/-- Nontriviality of periodic stationary solutions: if $G(0) = G(2\pi)$, $F$ satisfies
`IsCaratheodoryLipschitz`, $u$ solves the periodic nonlinear integro-differential equation, and
$G_n F(0, x)_n \ne 0$ for some $n \in \mathbb{Z}$, then $u \ne 0$. -/
theorem solvesIntervalEquation_ne_zero {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4} (hu : SolvesIntervalEquation a b G F u)
    (hnontriv : ∃ n : ℤ, intervalContFourierCoeff G n * intervalFourierCoeffOnI (F 0) n ≠ 0) :
    u ≠ 0 := by
  intro hu0; subst hu0
  obtain ⟨n, hn⟩ := hnontriv
  have hcoeff := (solvesIntervalAuxProblem_iff_fourierCoeff hG_per hF 0
    periodicH4Submodule.zero_mem).mp (solvesIntervalEquation_iff_aux.mp hu) n
  rw [map_zero, intervalLpFourierCoeff_zero, mul_zero,
    intervalLpFourierCoeff_intervalNemytskiiLp_zero hF n, mul_assoc] at hcoeff
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  exact hn ((mul_eq_zero.mp hcoeff.symm).resolve_left hsqrt_ne)

/-- Noncritical periodic solvability on $I = [0, 2\pi]$ ($a > 0$, $b \ne 0$): under
$G \in C(I)$ with $G(0) = G(2\pi)$, Carathéodory-Lipschitz $F$, and
$2\sqrt{\pi}\,\mathcal{N}_{a,b}\,l < 1$, the auxiliary operator $\tau_{a,b}$ admits a unique fixed
point $v \in H^4(I)$, which is the unique stationary solution in $H^4(I)$ and is nontrivial
whenever $G_n F(0, x)_n \ne 0$ for some $n \in \mathbb{Z}$. -/
theorem existsUnique_isFixedPt_and_solvesIntervalEquation_of_pos {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (ha : 0 < a) (hb : b ≠ 0)
    (hsmall : 2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * l < 1) :
    ∃ v : Wkp (volume : Measure ℝ) openIntervalI 2 4,
      (v ∈ periodicH4Submodule ∧
        Function.IsFixedPt (intervalAuxMapPos G hF ha hb) v ∧
        ∀ w, w ∈ periodicH4Submodule →
          Function.IsFixedPt (intervalAuxMapPos G hF ha hb) w → w = v) ∧
      (SolvesIntervalEquation a b G F v ∧
        ∀ w, w ∈ periodicH4Submodule → SolvesIntervalEquation a b G F w → w = v) ∧
      ((∃ n : ℤ, intervalContFourierCoeff G n * intervalFourierCoeffOnI (F 0) n ≠ 0) →
        v ≠ 0) := by
  have hq0 : 0 ≤ 2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * l :=
    mul_nonneg (by positivity) (caratheodoryLipschitz_interval_l_pos hF).le
  obtain ⟨v, ⟨hv_mem, hv_fix⟩, hv_uniq⟩ :=
    existsUnique_isFixedPt_of_closedSet_contraction isClosed_periodicH4Submodule
      periodicH4Submodule.zero_mem (fun _ _ hu hv ↦ periodicH4Submodule.sub_mem hu hv)
      (fun u _ ↦ intervalAuxMapPos_mem G hF ha hb u) hq0 hsmall
      (fun u w _ _ ↦ h4IntervalGraphNorm_intervalAuxMapPos_sub_le G hF ha hb u w)
  have hv_sol : SolvesIntervalEquation a b G F v :=
    (solvesIntervalEquation_iff_isFixedPt_auxMapPos hG_per hF ha hb hv_mem).mpr hv_fix
  exact ⟨v, ⟨hv_mem, hv_fix, fun w hw_mem hw_fix ↦ hv_uniq w ⟨hw_mem, hw_fix⟩⟩,
    ⟨hv_sol, fun w hw_mem hw_sol ↦ hv_uniq w ⟨hw_mem,
      (solvesIntervalEquation_iff_isFixedPt_auxMapPos hG_per hF ha hb hw_mem).mp hw_sol⟩⟩,
    solvesIntervalEquation_ne_zero hG_per hF hv_sol⟩

/-- Unique stationary solvability in $H^4(I)$ in the noncritical periodic regime $a > 0$,
$b \ne 0$ under $G(0) = G(2\pi)$ and $2\sqrt{\pi}\,\mathcal{N}_{a,b}\,l < 1$. -/
theorem existsUnique_solvesIntervalEquation_of_pos {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) {F : ℝ → IntervalI → ℝ} {k : ℝ}
    {h : IntervalI → ℝ} {l : ℝ} (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b : ℝ}
    (ha : 0 < a) (hb : b ≠ 0)
    (hsmall : 2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * l < 1) :
    ∃! u : Wkp (volume : Measure ℝ) openIntervalI 2 4,
      u ∈ periodicH4Submodule ∧ SolvesIntervalEquation a b G F u := by
  obtain ⟨v, ⟨hv_mem, -, -⟩, ⟨hv_sol, hv_uniq⟩, -⟩ :=
    existsUnique_isFixedPt_and_solvesIntervalEquation_of_pos hG_per hF ha hb hsmall
  exact ⟨v, ⟨hv_mem, hv_sol⟩, fun w ⟨hw_mem, hw_sol⟩ ↦ hv_uniq w hw_mem hw_sol⟩

/-- Critical periodic solvability on $I = [0, 2\pi]$ ($a = 0$, $b \ne 0$): under $G \in C(I)$ with
$G(0) = G(2\pi)$, zero-mean orthogonality $(G, 1)_{L^2(I)} = 0$, Carathéodory-Lipschitz $F$, and
$2\sqrt{\pi}\,\mathcal{N}_{0,b}\,l < 1$, the auxiliary operator $\tau_{0,b}$ admits a unique fixed
point $v \in H^4_0(I)$, which is the unique stationary solution in $H^4_0(I)$ and is nontrivial
whenever $G_n F(0, x)_n \ne 0$ for some $n \in \mathbb{Z}$. -/
theorem existsUnique_isFixedPt_and_solvesIntervalEquation_of_zero {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) (horth : HasIntervalZeroMean G)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (hsmall : 2 * Real.sqrt Real.pi * (intervalMultiplierNorm G 0 b).toReal * l < 1) :
    ∃ v : Wkp (volume : Measure ℝ) openIntervalI 2 4,
      (v ∈ periodicH4ZeroMeanSubmodule ∧
        Function.IsFixedPt (intervalAuxMapZero horth hF hb) v ∧
        ∀ w, w ∈ periodicH4ZeroMeanSubmodule →
          Function.IsFixedPt (intervalAuxMapZero horth hF hb) w → w = v) ∧
      (SolvesIntervalEquation 0 b G F v ∧
        ∀ w, w ∈ periodicH4ZeroMeanSubmodule → SolvesIntervalEquation 0 b G F w → w = v) ∧
      ((∃ n : ℤ, intervalContFourierCoeff G n * intervalFourierCoeffOnI (F 0) n ≠ 0) →
        v ≠ 0) := by
  have hq0 : 0 ≤ 2 * Real.sqrt Real.pi * (intervalMultiplierNorm G 0 b).toReal * l :=
    mul_nonneg (by positivity) (caratheodoryLipschitz_interval_l_pos hF).le
  obtain ⟨v, ⟨hv_mem, hv_fix⟩, hv_uniq⟩ :=
    existsUnique_isFixedPt_of_closedSet_contraction isClosed_periodicH4ZeroMeanSubmodule
      periodicH4ZeroMeanSubmodule.zero_mem
      (fun _ _ hu hv ↦
        periodicH4ZeroMeanSubmodule_le (periodicH4ZeroMeanSubmodule.sub_mem hu hv))
      (fun u _ ↦ intervalAuxMapZero_mem horth hF hb u) hq0 hsmall
      (fun u w _ _ ↦ h4IntervalGraphNorm_intervalAuxMapZero_sub_le horth hF hb u w)
  have hv_sol : SolvesIntervalEquation 0 b G F v :=
    (solvesIntervalEquation_iff_isFixedPt_auxMapZero hG_per horth hF hb hv_mem).mpr hv_fix
  exact ⟨v, ⟨hv_mem, hv_fix, fun w hw_mem hw_fix ↦ hv_uniq w ⟨hw_mem, hw_fix⟩⟩,
    ⟨hv_sol, fun w hw_mem hw_sol ↦ hv_uniq w
      ⟨hw_mem,
        (solvesIntervalEquation_iff_isFixedPt_auxMapZero hG_per horth hF hb hw_mem).mp hw_sol⟩⟩,
    solvesIntervalEquation_ne_zero hG_per hF hv_sol⟩

/-- Unique stationary solvability in the constrained zero-mean periodic space $H^4_0(I)$ in the
critical regime $a = 0$, $b \ne 0$ under $G(0) = G(2\pi)$, $(G, 1)_{L^2(I)} = 0$, and
$2\sqrt{\pi}\,\mathcal{N}_{0,b}\,l < 1$. -/
theorem existsUnique_solvesIntervalEquation_of_zero {G : C(IntervalI, ℝ)}
    (hG_per : G intervalLeft = G intervalRight) (horth : HasIntervalZeroMean G)
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {b : ℝ} (hb : b ≠ 0)
    (hsmall : 2 * Real.sqrt Real.pi * (intervalMultiplierNorm G 0 b).toReal * l < 1) :
    ∃! u : Wkp (volume : Measure ℝ) openIntervalI 2 4,
      u ∈ periodicH4ZeroMeanSubmodule ∧ SolvesIntervalEquation 0 b G F u := by
  obtain ⟨v, ⟨hv_mem, -, -⟩, ⟨hv_sol, hv_uniq⟩, -⟩ :=
    existsUnique_isFixedPt_and_solvesIntervalEquation_of_zero hG_per horth hF hb hsmall
  exact ⟨v, ⟨hv_mem, hv_sol⟩, fun w ⟨hw_mem, hw_sol⟩ ↦ hv_uniq w hw_mem hw_sol⟩

/-! ### Section 3: Kernel Approximation and Convergence in the Sense of Sequences -/

private theorem sqrt_two_pi_le_two_mul_sqrt_pi_interval :
    Real.sqrt (2 * Real.pi) ≤ 2 * Real.sqrt Real.pi := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  calc Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt Real.two_pi_pos.le
    _ ≤ 4 * Real.pi := by linarith [Real.pi_pos]
    _ = (2 * Real.sqrt Real.pi) ^ 2 := by rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring

private lemma norm_lp_le_of_fourierCoeff_add_le
    {w g₁ g₂ : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcoeff : ∀ n : ℤ, ‖intervalLpFourierCoeff w n‖ ≤
      α * ‖intervalLpFourierCoeff g₁ n‖ + β * ‖intervalLpFourierCoeff g₂ n‖) :
    ‖w‖ ≤ α * ‖g₁‖ + β * ‖g₂‖ := by
  set A := α * ‖g₁‖; set B := β * ‖g₂‖
  have hA_nn : 0 ≤ A := mul_nonneg hα (norm_nonneg g₁)
  have hB_nn : 0 ≤ B := mul_nonneg hβ (norm_nonneg g₂)
  refine (sq_le_sq₀ (norm_nonneg w) (add_nonneg hA_nn hB_nn)).mp ?_
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, zero_add]
    refine hasSum_le (fun n ↦ ?_) (sum_norm_sq_intervalLpFourierCoeff w)
      (by simpa only [B, mul_pow] using (sum_norm_sq_intervalLpFourierCoeff g₂).mul_left (β ^ 2))
    have hx0 : α * ‖intervalLpFourierCoeff g₁ n‖ = 0 := le_antisymm
      ((mul_le_mul_of_nonneg_left (norm_intervalLpFourierCoeff_le g₁ n) hα).trans_eq hA0.symm)
      (mul_nonneg hα (norm_nonneg _))
    have hn := hcoeff n; rw [hx0, zero_add] at hn
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (mul_pow _ _ 2)
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · rw [← hB0, add_zero]
      refine hasSum_le (fun n ↦ ?_) (sum_norm_sq_intervalLpFourierCoeff w) (by
        simpa only [A, mul_pow] using (sum_norm_sq_intervalLpFourierCoeff g₁).mul_left (α ^ 2))
      have hy0 : β * ‖intervalLpFourierCoeff g₂ n‖ = 0 := le_antisymm
        ((mul_le_mul_of_nonneg_left (norm_intervalLpFourierCoeff_le g₂ n) hβ).trans_eq hB0.symm)
        (mul_nonneg hβ (norm_nonneg _))
      have hn := hcoeff n; rw [hy0, add_zero] at hn
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (mul_pow _ _ 2)
    · have hs :=
        ((sum_norm_sq_intervalLpFourierCoeff g₁).mul_left ((A + B) / A * α ^ 2)).add
          ((sum_norm_sq_intervalLpFourierCoeff g₂).mul_left ((A + B) / B * β ^ 2))
      have hval : ((A + B) / A * α ^ 2) * ‖g₁‖ ^ 2 + ((A + B) / B * β ^ 2) * ‖g₂‖ ^ 2 =
          (A + B) ^ 2 := by
        have h1 : α ^ 2 * ‖g₁‖ ^ 2 = A ^ 2 := by simp only [A, mul_pow]
        have h2 : β ^ 2 * ‖g₂‖ ^ 2 = B ^ 2 := by simp only [B, mul_pow]
        calc ((A + B) / A * α ^ 2) * ‖g₁‖ ^ 2 + ((A + B) / B * β ^ 2) * ‖g₂‖ ^ 2
            = (A + B) / A * A ^ 2 + (A + B) / B * B ^ 2 := by rw [← h1, ← h2]; ring
          _ = (A + B) ^ 2 := by field_simp [hA_pos.ne', hB_pos.ne']
      rw [hval] at hs
      refine hasSum_le (fun n ↦ ?_) (sum_norm_sq_intervalLpFourierCoeff w) hs
      set u_n := α * ‖intervalLpFourierCoeff g₁ n‖
      set v_n := β * ‖intervalLpFourierCoeff g₂ n‖
      have hw_sq : ‖intervalLpFourierCoeff w n‖ ^ 2 ≤ (u_n + v_n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hcoeff n) 2
      have hmul : A * B * (u_n + v_n) ^ 2 ≤
          A * B * ((A + B) / A * u_n ^ 2 + (A + B) / B * v_n ^ 2) := by
        have hrhs : A * B * ((A + B) / A * u_n ^ 2 + (A + B) / B * v_n ^ 2) =
            B * (A + B) * u_n ^ 2 + A * (A + B) * v_n ^ 2 := by
          field_simp [hA_pos.ne', hB_pos.ne']
        rw [hrhs]; nlinarith [sq_nonneg (B * u_n - A * v_n)]
      exact hw_sq.trans ((le_of_mul_le_mul_left hmul (mul_pos hA_pos hB_pos)).trans_eq
        (by dsimp only [u_n, v_n]; ring))

private lemma norm_fourier_multiplier_sub_le
    {M₁ M₂ : ℤ → ℂ} {C₁ C₂ : ℝ≥0∞} (hC₁_lt : C₁ < ⊤) (hC₂_lt : C₂ < ⊤)
    (hM₁ : ∀ n : ℤ, ‖M₁ n‖ₑ ≤ C₁) (hM₂ : ∀ n : ℤ, ‖M₂ n‖ₑ ≤ C₂)
    {w₁ w₂ φ₁ φ₂ : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ))}
    (hw₁ : ∀ n : ℤ, intervalLpFourierCoeff w₁ n =
      (Real.sqrt (2 * Real.pi) : ℂ) * M₁ n * intervalLpFourierCoeff φ₁ n)
    (hw₂ : ∀ n : ℤ, intervalLpFourierCoeff w₂ n =
      (Real.sqrt (2 * Real.pi) : ℂ) * M₂ n * intervalLpFourierCoeff φ₂ n) :
    ‖w₁ - w₂‖ ≤ Real.sqrt (2 * Real.pi) * (⨆ n : ℤ, ‖M₁ n - M₂ n‖ₑ).toReal * ‖φ₂‖ +
      Real.sqrt (2 * Real.pi) * C₁.toReal * ‖φ₁ - φ₂‖ := by
  let D : ℝ≥0∞ := ⨆ n : ℤ, ‖M₁ n - M₂ n‖ₑ
  have hD_lt : D < ⊤ := lt_of_le_of_lt
    (iSup_le fun n ↦ eNorm_sub_le.trans (add_le_add (hM₁ n) (hM₂ n)))
    (ENNReal.add_lt_top.mpr ⟨hC₁_lt, hC₂_lt⟩)
  refine norm_lp_le_of_fourierCoeff_add_le (by positivity) (by positivity) fun n ↦ ?_
  have hsplit : intervalLpFourierCoeff (w₁ - w₂) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * (M₁ n - M₂ n) * intervalLpFourierCoeff φ₂ n +
        (Real.sqrt (2 * Real.pi) : ℂ) * M₁ n * intervalLpFourierCoeff (φ₁ - φ₂) n := by
    rw [intervalLpFourierCoeff_sub, hw₁ n, hw₂ n, intervalLpFourierCoeff_sub]; ring
  have hDn : ‖M₁ n - M₂ n‖ ≤ D.toReal := by
    simpa only [toReal_eNorm] using
      ENNReal.toReal_mono hD_lt.ne (le_iSup (fun k : ℤ ↦ ‖M₁ k - M₂ k‖ₑ) n)
  have hM₁n : ‖M₁ n‖ ≤ C₁.toReal := by
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hC₁_lt.ne (hM₁ n)
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDn (Real.sqrt_nonneg _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM₁n (Real.sqrt_nonneg _)) (norm_nonneg _)

private theorem tendsto_periodic_solutions_of_lt_top
    {G_seq : ℕ → C(IntervalI, ℝ)} {G : C(IntervalI, ℝ)}
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l) {a b ε : ℝ} (hε : 0 < ε)
    (hNm : ∀ m : ℕ, intervalMultiplierNorm (G_seq m) a b < ⊤)
    (hN : intervalMultiplierNorm G a b < ⊤)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm (G_seq m) a b).toReal * l ≤ 1 - ε)
    (hdiv0 : Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖intervalContFourierCoeff (G_seq m) n / intervalSymbol a b n -
        intervalContFourierCoeff G n / intervalSymbol a b n‖ₑ) atTop (nhds 0))
    (hdiv4 : Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖(n : ℂ) ^ 4 * intervalContFourierCoeff (G_seq m) n / intervalSymbol a b n -
        (n : ℂ) ^ 4 * intervalContFourierCoeff G n / intervalSymbol a b n‖ₑ) atTop (nhds 0))
    {u_seq : ℕ → Wkp (volume : Measure ℝ) openIntervalI 2 4}
    {u : Wkp (volume : Measure ℝ) openIntervalI 2 4}
    (hum_per : ∀ m : ℕ, u_seq m ∈ periodicH4Submodule) (hu_per : u ∈ periodicH4Submodule)
    (hum_fix : ∀ m : ℕ, intervalAuxMapOfLtTop hF (hNm m) (u_seq m) = u_seq m)
    (hu_fix : intervalAuxMapOfLtTop hF hN u = u) :
    Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4IntervalGraphNorm (u_seq m - u)) atTop (nhds 0) := by
  have hl_pos : 0 < l := caratheodoryLipschitz_interval_l_pos hF
  let φ_seq : ℕ → Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) :=
    fun m ↦ intervalNemytskiiLp hF (u_seq m)
  let φ : Lp ℝ 2 ((volume : Measure ℝ).restrict (openIntervalI : Set ℝ)) :=
    intervalNemytskiiLp hF u
  have htail_le (m : ℕ) :
      Real.sqrt (2 * Real.pi) * (intervalMultiplierNorm (G_seq m) a b).toReal * ‖φ_seq m - φ‖ ≤
        (1 - ε) * ‖wkpDerivL openIntervalI 0 (u_seq m - u)‖ := by
    have hφ_lip : ‖φ_seq m - φ‖ ≤ l * ‖wkpDerivL openIntervalI 0 (u_seq m - u)‖ := by
      simpa only [φ_seq, φ, map_sub] using norm_intervalNemytskiiLp_sub_le hF (u_seq m) u
    have hB_le :
        Real.sqrt (2 * Real.pi) * (intervalMultiplierNorm (G_seq m) a b).toReal * l ≤ 1 - ε :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right sqrt_two_pi_le_two_mul_sqrt_pi_interval ENNReal.toReal_nonneg)
        hl_pos.le).trans (hsmall m)
    exact (mul_le_mul_of_nonneg_left hφ_lip (by positivity)).trans
      ((by ring : Real.sqrt (2 * Real.pi) * (intervalMultiplierNorm (G_seq m) a b).toReal *
        (l * ‖wkpDerivL openIntervalI 0 (u_seq m - u)‖) =
        (Real.sqrt (2 * Real.pi) * (intervalMultiplierNorm (G_seq m) a b).toReal * l) *
          ‖wkpDerivL openIntervalI 0 (u_seq m - u)‖).trans_le
        (mul_le_mul_of_nonneg_right hB_le (norm_nonneg _)))
  have hL2_bound (m : ℕ) : ‖wkpDerivL openIntervalI 0 (u_seq m - u)‖ ≤
      (Real.sqrt (2 * Real.pi) / ε) * (⨆ n : ℤ,
        ‖intervalContFourierCoeff (G_seq m) n / intervalSymbol a b n -
          intervalContFourierCoeff G n / intervalSymbol a b n‖ₑ).toReal * ‖φ‖ := by
    have h1 := norm_fourier_multiplier_sub_le (hNm m) hN
      (fun n ↦ (enorm_div_symbol_le (G_seq m) a b n).1) (fun n ↦ (enorm_div_symbol_le G a b n).1)
      (w₁ := wkpDerivL openIntervalI 0 (u_seq m)) (w₂ := wkpDerivL openIntervalI 0 u)
      (φ₁ := φ_seq m) (φ₂ := φ)
      (fun n ↦ by
        conv_lhs => rw [← hum_fix m]
        rw [intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF (hNm m) (u_seq m) n]
        dsimp only [φ_seq]; ring)
      (fun n ↦ by
        conv_lhs => rw [← hu_fix]
        rw [intervalLpFourierCoeff_zero_intervalAuxMapOfLtTop hF hN u n]; dsimp only [φ]; ring)
    rw [← map_sub] at h1
    have heps : ε * ‖wkpDerivL openIntervalI 0 (u_seq m - u)‖ ≤
        Real.sqrt (2 * Real.pi) * (⨆ n : ℤ,
          ‖intervalContFourierCoeff (G_seq m) n / intervalSymbol a b n -
            intervalContFourierCoeff G n / intervalSymbol a b n‖ₑ).toReal * ‖φ‖ := by
      linarith [htail_le m]
    exact ((le_div_iff₀' hε).mpr heps).trans_eq (by ring)
  have hD4_bound (m : ℕ) : ‖wkpDerivL openIntervalI 4 (u_seq m - u)‖ ≤
      Real.sqrt (2 * Real.pi) * (⨆ n : ℤ,
        ‖(n : ℂ) ^ 4 * intervalContFourierCoeff (G_seq m) n / intervalSymbol a b n -
          (n : ℂ) ^ 4 * intervalContFourierCoeff G n / intervalSymbol a b n‖ₑ).toReal * ‖φ‖ +
        (1 - ε) * ‖wkpDerivL openIntervalI 0 (u_seq m - u)‖ := by
    have h1 := norm_fourier_multiplier_sub_le (hNm m) hN
      (fun n ↦ (enorm_div_symbol_le (G_seq m) a b n).2) (fun n ↦ (enorm_div_symbol_le G a b n).2)
      (w₁ := wkpDerivL openIntervalI 4 (u_seq m)) (w₂ := wkpDerivL openIntervalI 4 u)
      (φ₁ := φ_seq m) (φ₂ := φ)
      (fun n ↦ by
        conv_lhs => rw [← hum_fix m]
        rw [intervalLpFourierCoeff_four_intervalAuxMapOfLtTop hF (hNm m) (u_seq m) n]
        dsimp only [φ_seq]; ring)
      (fun n ↦ by
        conv_lhs => rw [← hu_fix]
        rw [intervalLpFourierCoeff_four_intervalAuxMapOfLtTop hF hN u n]; dsimp only [φ]; ring)
    rw [← map_sub] at h1; linarith [htail_le m]
  have hdiv0_r : Tendsto (fun m : ℕ ↦ (⨆ n : ℤ,
      ‖intervalContFourierCoeff (G_seq m) n / intervalSymbol a b n -
        intervalContFourierCoeff G n / intervalSymbol a b n‖ₑ).toReal) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiv0
  have hdiv4_r : Tendsto (fun m : ℕ ↦ (⨆ n : ℤ,
      ‖(n : ℂ) ^ 4 * intervalContFourierCoeff (G_seq m) n / intervalSymbol a b n -
        (n : ℂ) ^ 4 * intervalContFourierCoeff G n / intervalSymbol a b n‖ₑ).toReal)
      atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiv4
  have hL2_tendsto : Tendsto (fun m : ℕ ↦ ‖wkpDerivL openIntervalI 0 (u_seq m - u)‖)
      atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hL2_bound ?_
    simpa using (hdiv0_r.const_mul (Real.sqrt (2 * Real.pi) / ε)).mul_const ‖φ‖
  have hD4_tendsto : Tendsto (fun m : ℕ ↦ ‖wkpDerivL openIntervalI 4 (u_seq m - u)‖)
      atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hD4_bound ?_
    simpa using ((hdiv4_r.const_mul (Real.sqrt (2 * Real.pi))).mul_const ‖φ‖).add
      (hL2_tendsto.const_mul (1 - ε))
  have hsq_tendsto : Tendsto (fun m : ℕ ↦
      ‖wkpDerivL openIntervalI 0 (u_seq m - u)‖ ^ 2 +
        ‖wkpDerivL openIntervalI 4 (u_seq m - u)‖ ^ 2) atTop (nhds 0) := by
    simpa using (hL2_tendsto.pow 2).add (hD4_tendsto.pow 2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  have hgn_tendsto : Tendsto (fun m : ℕ ↦ h4IntervalGraphNorm (u_seq m - u)) atTop (nhds 0) :=
    hsqrt.congr fun m ↦ (h4IntervalGraphNorm_def (u_seq m - u)).symm
  exact ⟨(tendsto_periodicH4_iff_graphNorm hum_per hu_per).mpr hgn_tendsto, hgn_tendsto⟩

/-- Existence of periodic solutions in the sense of sequences and $H^4(I)$ convergence in the
noncritical regime $a > 0$, $b \ne 0$: if $G_m \to G$ in $C(I)$ with $G_m(0) = G_m(2\pi)$ and
$2\sqrt{\pi}\,\mathcal{N}_{a,b,m}\,l \le 1 - \varepsilon$ ($\varepsilon > 0$), then each
approximate equation admits a unique solution $u_m \in H^4(I)$, the limiting equation admits a
unique solution $u \in H^4(I)$, $u_m \to u$ in $H^4(I)$, and nontriviality holds under the
corresponding Fourier-coefficient conditions. -/
theorem existsUnique_and_tendsto_solvesIntervalEquation_of_pos
    {G_seq : ℕ → C(IntervalI, ℝ)} {G : C(IntervalI, ℝ)}
    (hGm_per : ∀ m : ℕ, G_seq m intervalLeft = G_seq m intervalRight)
    (hG_conv : Tendsto G_seq atTop (nhds G))
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    {a b ε : ℝ} (ha : 0 < a) (hb : b ≠ 0) (hε : 0 < ε)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm (G_seq m) a b).toReal * l ≤ 1 - ε) :
    ∃ (u_seq : ℕ → Wkp (volume : Measure ℝ) openIntervalI 2 4)
      (u : Wkp (volume : Measure ℝ) openIntervalI 2 4),
      (∀ m : ℕ, u_seq m ∈ periodicH4Submodule ∧
        SolvesIntervalEquation a b (G_seq m) F (u_seq m) ∧
        ∀ w, w ∈ periodicH4Submodule → SolvesIntervalEquation a b (G_seq m) F w → w = u_seq m) ∧
      (u ∈ periodicH4Submodule ∧ SolvesIntervalEquation a b G F u ∧
        ∀ w, w ∈ periodicH4Submodule → SolvesIntervalEquation a b G F w → w = u) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4IntervalGraphNorm (u_seq m - u)) atTop (nhds 0) ∧
      (∀ m : ℕ,
        (∃ n : ℤ, intervalContFourierCoeff (G_seq m) n * intervalFourierCoeffOnI (F 0) n ≠ 0) →
          u_seq m ≠ 0) ∧
      ((∃ n : ℤ, intervalContFourierCoeff G n * intervalFourierCoeffOnI (F 0) n ≠ 0) →
        u ≠ 0) := by
  obtain ⟨hG_per, hdiv0, hdiv4, -, -, hN, hsmall_G⟩ :=
    tendsto_intervalMultiplier_of_pos hGm_per hG_conv ha hb hsmall
  have hex_m (m : ℕ) := existsUnique_isFixedPt_and_solvesIntervalEquation_of_pos (hGm_per m) hF
    ha hb (by linarith [hsmall m])
  obtain ⟨u, ⟨hu_per, hu_fix, -⟩, ⟨hu_sol, hu_uniq⟩, hu_ne⟩ :=
    existsUnique_isFixedPt_and_solvesIntervalEquation_of_pos hG_per hF ha hb (by linarith)
  let u_seq : ℕ → Wkp (volume : Measure ℝ) openIntervalI 2 4 := fun m ↦ (hex_m m).choose
  have hu_seq_spec (m : ℕ) := (hex_m m).choose_spec
  have hum_fix_lt (m : ℕ) :
      intervalAuxMapOfLtTop hF (intervalMultiplierNorm_lt_top_of_pos (G_seq m) ha hb) (u_seq m) =
        u_seq m := by
    have hf := (hu_seq_spec m).1.2.1; rwa [Function.IsFixedPt, intervalAuxMapPos] at hf
  have hu_fix_lt : intervalAuxMapOfLtTop hF hN u = u := by
    have hf := hu_fix; rwa [Function.IsFixedPt, intervalAuxMapPos] at hf
  obtain ⟨htend, hgn⟩ := tendsto_periodic_solutions_of_lt_top hF hε
    (fun m ↦ intervalMultiplierNorm_lt_top_of_pos (G_seq m) ha hb) hN hsmall hdiv0 hdiv4
    (fun m ↦ (hu_seq_spec m).1.1) hu_per hum_fix_lt hu_fix_lt
  exact ⟨u_seq, u,
    fun m ↦ ⟨(hu_seq_spec m).1.1, (hu_seq_spec m).2.1.1, (hu_seq_spec m).2.1.2⟩,
    ⟨hu_per, hu_sol, hu_uniq⟩, htend, hgn, fun m ↦ (hu_seq_spec m).2.2, hu_ne⟩

/-- Existence of periodic solutions in the sense of sequences and $H^4_0(I)$ convergence in the
critical regime $a = 0$, $b \ne 0$: if $G_m \to G$ in $C(I)$ with $G_m(0) = G_m(2\pi)$,
$(G_m, 1)_{L^2(I)} = 0$, and $2\sqrt{\pi}\,\mathcal{N}_{0,b,m}\,l \le 1 - \varepsilon$
($\varepsilon > 0$), then each approximate equation admits a unique solution $u_m \in H^4_0(I)$,
the limiting equation admits a unique solution $u \in H^4_0(I)$, $u_m \to u$ in $H^4_0(I)$, and
nontriviality holds under the corresponding Fourier-coefficient conditions. -/
theorem existsUnique_and_tendsto_solvesIntervalEquation_of_zero
    {G_seq : ℕ → C(IntervalI, ℝ)} {G : C(IntervalI, ℝ)}
    (hGm_per : ∀ m : ℕ, G_seq m intervalLeft = G_seq m intervalRight)
    (hG_conv : Tendsto G_seq atTop (nhds G))
    (horth : ∀ m : ℕ, HasIntervalZeroMean (G_seq m))
    {F : ℝ → IntervalI → ℝ} {k : ℝ} {h : IntervalI → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz intervalMeasure F k h l)
    {b ε : ℝ} (hb : b ≠ 0) (hε : 0 < ε)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm (G_seq m) 0 b).toReal * l ≤ 1 - ε) :
    ∃ (u_seq : ℕ → Wkp (volume : Measure ℝ) openIntervalI 2 4)
      (u : Wkp (volume : Measure ℝ) openIntervalI 2 4),
      (∀ m : ℕ, u_seq m ∈ periodicH4ZeroMeanSubmodule ∧
        SolvesIntervalEquation 0 b (G_seq m) F (u_seq m) ∧
        ∀ w, w ∈ periodicH4ZeroMeanSubmodule →
          SolvesIntervalEquation 0 b (G_seq m) F w → w = u_seq m) ∧
      (u ∈ periodicH4ZeroMeanSubmodule ∧ SolvesIntervalEquation 0 b G F u ∧
        ∀ w, w ∈ periodicH4ZeroMeanSubmodule → SolvesIntervalEquation 0 b G F w → w = u) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4IntervalGraphNorm (u_seq m - u)) atTop (nhds 0) ∧
      (∀ m : ℕ,
        (∃ n : ℤ, intervalContFourierCoeff (G_seq m) n * intervalFourierCoeffOnI (F 0) n ≠ 0) →
          u_seq m ≠ 0) ∧
      ((∃ n : ℤ, intervalContFourierCoeff G n * intervalFourierCoeffOnI (F 0) n ≠ 0) →
        u ≠ 0) := by
  obtain ⟨hG_per, hG_orth, hdiv0, hdiv4, -, -, hN, hsmall_G⟩ :=
    tendsto_intervalMultiplier_of_zero hGm_per hG_conv horth hb hsmall
  have hex_m (m : ℕ) := existsUnique_isFixedPt_and_solvesIntervalEquation_of_zero (hGm_per m)
    (horth m) hF hb (by linarith [hsmall m])
  obtain ⟨u, ⟨hu_zm, hu_fix, -⟩, ⟨hu_sol, hu_uniq⟩, hu_ne⟩ :=
    existsUnique_isFixedPt_and_solvesIntervalEquation_of_zero hG_per hG_orth hF hb (by linarith)
  let u_seq : ℕ → Wkp (volume : Measure ℝ) openIntervalI 2 4 := fun m ↦ (hex_m m).choose
  have hu_seq_spec (m : ℕ) := (hex_m m).choose_spec
  have hum_fix_lt (m : ℕ) :
      intervalAuxMapOfLtTop hF
        ((intervalMultiplierNorm_zero_lt_top_iff (G_seq m) hb).mpr (horth m)) (u_seq m) =
        u_seq m := by
    have hf := (hu_seq_spec m).1.2.1; rwa [Function.IsFixedPt, intervalAuxMapZero] at hf
  have hu_fix_lt : intervalAuxMapOfLtTop hF hN u = u := by
    have hf := hu_fix; rwa [Function.IsFixedPt, intervalAuxMapZero] at hf
  obtain ⟨htend, hgn⟩ := tendsto_periodic_solutions_of_lt_top hF hε
    (fun m ↦ (intervalMultiplierNorm_zero_lt_top_iff (G_seq m) hb).mpr (horth m)) hN hsmall
    hdiv0 hdiv4 (fun m ↦ periodicH4ZeroMeanSubmodule_le (hu_seq_spec m).1.1)
    (periodicH4ZeroMeanSubmodule_le hu_zm) hum_fix_lt hu_fix_lt
  exact ⟨u_seq, u,
    fun m ↦ ⟨(hu_seq_spec m).1.1, (hu_seq_spec m).2.1.1, (hu_seq_spec m).2.1.2⟩,
    ⟨hu_zm, hu_sol, hu_uniq⟩, htend, hgn, fun m ↦ (hu_seq_spec m).2.2, hu_ne⟩

end Papers.arxiv_2509_11515
