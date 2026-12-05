module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2503_16239.GTOI

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Second Divided Differences and GTOI Telescoping Identities (Lemma 5)

This module formalizes Section 6.2 (Lemma 5) of Shih-Yu Chang, *Generalized Double Operator
Integrals: Finite Dimensions* (`arXiv:2503.16239v1`):

1. `secondDividedDiff f (z₀, z₁, z₂)` defined via nested analytic difference quotients, together
   with joint analyticity (`analyticAt_secondDividedDiff`) and the factorization identity
   `(z₀ - z₁) * secondDividedDiff f (z₀, z₁, z₂) = dividedDiff f (z₀, z₂) - dividedDiff f (z₁, z₂)`
   (`sub_mul_secondDividedDiff`).
2. Spectral-factor multiplication identities (`spectralFactor_mul_self_matrix`,
   `self_matrix_mul_spectralFactor`) and coordinate-multiplication formulas for `gtoi`.
3. Left- and right-slot telescoping identities (`gdoi_dividedDiff_sub_left`,
   `gdoi_dividedDiff_sub_right`) expressing differences of divided-difference GDOIs as GTOIs.

## Main declarations

* `Papers.arxiv_2503_16239.secondDividedDiff`,
  `Papers.arxiv_2503_16239.analyticAt_secondDividedDiff`,
  `Papers.arxiv_2503_16239.sub_mul_secondDividedDiff`: second divided difference and
  factorization.
* `Papers.arxiv_2503_16239.spectralFactor_mul_self_matrix`,
  `Papers.arxiv_2503_16239.self_matrix_mul_spectralFactor`: matrix multiplication against spectral
  factors.
* `Papers.arxiv_2503_16239.dividedDiff_symm`,
  `Papers.arxiv_2503_16239.gdoi_dividedDiff_sub_left`,
  `Papers.arxiv_2503_16239.gdoi_dividedDiff_sub_right`: Lemma 5 telescoping identities.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex`:
  - Section 6, Lemma 5 (`\label{lma: telescope propt}`, lines 1434–1461).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix Topology MeasureTheory
open scoped BigOperators

section TelescopeProperty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second divided difference `f^{[2]}(z₀, z₁, z₂) := dividedDiff (fun w ↦ dividedDiff f (w, z₂))
(z₀, z₁)`. -/
noncomputable def secondDividedDiff (f : ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  dividedDiff (fun w ↦ dividedDiff f (w, p.2.2)) (p.1, p.2.1)

/-- Definitional unfolding of `Papers.arxiv_2503_16239.secondDividedDiff`. -/
theorem secondDividedDiff_def (f : ℂ → ℂ) (z₀ z₁ z₂ : ℂ) :
    secondDividedDiff f (z₀, z₁, z₂) =
      dividedDiff (fun w ↦ dividedDiff f (w, z₂)) (z₀, z₁) := rfl

private lemma convex_three_ball {R : ℝ} {z₀ z₁ z₂ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R) (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) R)
    (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) R) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₀) ∈
      Metric.ball (0 : ℂ) R := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  rw [Metric.mem_ball, dist_zero_right] at hz₀ hz₁ hz₂ ⊢
  have hw_lt : ‖((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₀‖ < R := by
    calc
      ‖((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₀‖
          ≤ (1 - s) * ‖z₁‖ + s * ‖z₀‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hs1, Real.norm_of_nonneg hs0]
      _ < (1 - s) * R + s * R := by
          rcases eq_or_lt_of_le hs0 with rfl | hspos
          · simp [hz₁]
          · rcases eq_or_lt_of_le hs1 with h10 | hs1pos
            · have hseq : s = 1 := by linarith
              subst hseq; simp [hz₀]
            · exact add_lt_add (mul_lt_mul_of_pos_left hz₁ hs1pos)
                (mul_lt_mul_of_pos_left hz₀ hspos)
      _ = R := by ring
  calc
    ‖((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * (((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₀)‖
        ≤ (1 - t) * ‖z₂‖ + t * ‖((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₀‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    _ < (1 - t) * R + t * R := by
        rcases eq_or_lt_of_le ht0 with rfl | htpos
        · simp [hz₂]
        · rcases eq_or_lt_of_le ht1 with h10 | ht1pos
          · have hteq : t = 1 := by linarith
            subst hteq
            simpa using hw_lt
          · exact add_lt_add (mul_lt_mul_of_pos_left hz₂ ht1pos)
              (mul_lt_mul_of_pos_left hw_lt htpos)
    _ = R := by ring

/-- Joint analyticity of `secondDividedDiff f` on `Metric.ball 0 R × Metric.ball 0 R ×
Metric.ball 0 R` when `f` is analytic on `Metric.ball 0 R`. -/
theorem analyticAt_secondDividedDiff {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {z₀ z₁ z₂ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R) (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) R)
    (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) R) :
    AnalyticAt ℂ (secondDividedDiff f) (z₀, z₁, z₂) := by
  let K : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by simp
  let φc : ℝ → ℂ := fun t ↦ (max 0 (min 1 t) : ℝ)
  have hφc_cont : Continuous φc :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφcK : ∀ t : ℝ, φc t ∈ K := fun t ↦
    ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  let D1 : ℂ × ℂ → ℂ := fun p ↦ deriv (fun w ↦ dividedDiff f (w, p.2)) p.1
  have hD1_an : ∀ w₀ ∈ Metric.ball (0 : ℂ) R, ∀ w₂ ∈ Metric.ball (0 : ℂ) R,
      AnalyticAt ℂ D1 (w₀, w₂) := by
    intro w₀ hw₀ w₂ hw₂
    let Δ := analyticAt_dividedDiff hf hw₀ hw₂
    refine ((ContinuousLinearMap.apply ℂ ℂ (1, 0) :
        (ℂ × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ).analyticAt (fderiv ℂ (dividedDiff f) (w₀, w₂))).comp
      Δ.fderiv |>.congr ?_
    obtain ⟨r, hr, hU⟩ := Δ.exists_ball_analyticOnNhd
    filter_upwards [Metric.ball_mem_nhds (w₀, w₂) hr] with p hp
    have hline : HasDerivAt (fun w : ℂ ↦ (w, p.2)) (1, 0) p.1 :=
      HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
    exact ((hU p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv.symm
  let F : (ℂ × ℂ × ℂ) × ℂ → ℂ := fun x ↦ D1 ((1 - x.2) * x.1.2.1 + x.2 * x.1.1, x.1.2.2)
  have hF : ∀ y ∈ K, AnalyticAt ℂ F ((z₀, z₁, z₂), y) := by
    rintro y ⟨s, hs, rfl⟩
    have hmem : ((1 - (s : ℂ)) * z₁ + (s : ℂ) * z₀) ∈ Metric.ball (0 : ℂ) R := by
      have hc := convex_three_ball hz₀ hz₁ hz₂ hs ⟨zero_le_one, le_rfl⟩
      simpa only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one,
        one_mul, Complex.ofReal_sub] using hc
    have hmap : AnalyticAt ℂ (fun x : (ℂ × ℂ × ℂ) × ℂ ↦
        ((1 - x.2) * x.1.2.1 + x.2 * x.1.1, x.1.2.2)) ((z₀, z₁, z₂), (s : ℂ)) := by
      have hx0 : AnalyticAt ℂ (fun x : (ℂ × ℂ × ℂ) × ℂ ↦ x.1.1) ((z₀, z₁, z₂), (s : ℂ)) :=
        analyticAt_fst.comp analyticAt_fst
      have hx1 : AnalyticAt ℂ (fun x : (ℂ × ℂ × ℂ) × ℂ ↦ x.1.2.1) ((z₀, z₁, z₂), (s : ℂ)) :=
        analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
      have hx2 : AnalyticAt ℂ (fun x : (ℂ × ℂ × ℂ) × ℂ ↦ x.1.2.2) ((z₀, z₁, z₂), (s : ℂ)) :=
        analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
      have hy : AnalyticAt ℂ (fun x : (ℂ × ℂ × ℂ) × ℂ ↦ x.2) ((z₀, z₁, z₂), (s : ℂ)) :=
        analyticAt_snd
      exact (((analyticAt_const.sub hy).mul hx1).add (hy.mul hx0)).prod hx2
    exact (hD1_an _ hmem z₂ hz₂).comp_of_eq hmap rfl
  have han := TauCeti.analyticAt_integral_smul (V := ℂ × ℂ × ℂ) (Y := ℂ) (E := ℂ)
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) hK hφc_cont hφcK hF hg
  refine han.congr (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [secondDividedDiff, dividedDiff_def, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hmin : max 0 (min 1 s) = s := by
    rw [min_eq_right hs.2, max_eq_right hs.1.le]
  simp only [one_smul, F, D1, φc, hmin, Complex.ofReal_sub, Complex.ofReal_one]

/-- Algebraic factorization `(z₀ - z₁) * secondDividedDiff f (z₀, z₁, z₂) =
dividedDiff f (z₀, z₂) - dividedDiff f (z₁, z₂)` whenever `z₀, z₁, z₂ ∈ Metric.ball 0 R` and
`f` is analytic on `Metric.ball 0 R`. -/
theorem sub_mul_secondDividedDiff {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {z₀ z₁ z₂ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R) (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) R)
    (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) R) :
    (z₀ - z₁) * secondDividedDiff f (z₀, z₁, z₂) =
      dividedDiff f (z₀, z₂) - dividedDiff f (z₁, z₂) := by
  let g : ℂ → ℂ := fun w ↦ dividedDiff f (w, z₂)
  have hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R) := fun w hw ↦
    (analyticAt_dividedDiff hf hw hz₂).comp₂ analyticAt_id analyticAt_const
  exact sub_mul_dividedDiff hg hz₀ hz₁

/-- Multiplying `spectralFactor X lam q` on the right by `X` shifts the nilpotent power. -/
theorem spectralFactor_mul_self_matrix (X : Matrix ι ι ℂ) (lam : ℂ) (q : ℕ) :
    spectralFactor X lam q * X =
      lam • spectralFactor X lam q + spectralFactor X lam (q + 1) := by
  have hmulN : spectralNilp X lam * X = lam • spectralNilp X lam + (spectralNilp X lam) ^ 2 := by
    have hcomm : Commute (spectralProj X lam) (X - lam • (1 : Matrix ι ι ℂ)) :=
      (commute_self_spectralProj X lam).symm.sub_right (Commute.one_right _ |>.smul_right _)
    calc
      spectralNilp X lam * X
          = spectralNilp X lam * ((X - lam • (1 : Matrix ι ι ℂ)) + lam • (1 : Matrix ι ι ℂ)) := by
            rw [sub_add_cancel]
      _ = spectralNilp X lam * (X - lam • (1 : Matrix ι ι ℂ)) + lam • spectralNilp X lam := by
            rw [mul_add, mul_smul_comm, mul_one]
      _ = ((X - lam • (1 : Matrix ι ι ℂ)) * spectralProj X lam) *
            (X - lam • (1 : Matrix ι ι ℂ)) + lam • spectralNilp X lam := by
            rw [spectralNilp_eq_sub_smul_mul_spectralProj]
      _ = ((X - lam • (1 : Matrix ι ι ℂ)) * (X - lam • (1 : Matrix ι ι ℂ))) *
            spectralProj X lam + lam • spectralNilp X lam := by
            rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc]
      _ = ((X - lam • (1 : Matrix ι ι ℂ)) * spectralProj X lam) *
            ((X - lam • (1 : Matrix ι ι ℂ)) * spectralProj X lam) + lam • spectralNilp X lam := by
            have hid : (X - lam • (1 : Matrix ι ι ℂ)) * spectralProj X lam *
                ((X - lam • (1 : Matrix ι ι ℂ)) * spectralProj X lam) =
                (X - lam • (1 : Matrix ι ι ℂ)) * (X - lam • (1 : Matrix ι ι ℂ)) *
                  spectralProj X lam := by
              calc _ = (X - lam • (1 : Matrix ι ι ℂ)) * (spectralProj X lam *
                      (X - lam • (1 : Matrix ι ι ℂ))) * spectralProj X lam := by
                    simp only [Matrix.mul_assoc]
                _ = (X - lam • (1 : Matrix ι ι ℂ)) * ((X - lam • (1 : Matrix ι ι ℂ)) *
                      spectralProj X lam) * spectralProj X lam := by rw [hcomm.eq]
                _ = (X - lam • (1 : Matrix ι ι ℂ)) * (X - lam • (1 : Matrix ι ι ℂ)) *
                      (spectralProj X lam * spectralProj X lam) := by simp only [Matrix.mul_assoc]
                _ = _ := by rw [spectralProj_mul_self X lam]
            rw [hid]
      _ = lam • spectralNilp X lam + (spectralNilp X lam) ^ 2 := by
            rw [← spectralNilp_eq_sub_smul_mul_spectralProj, ← sq, add_comm]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [spectralFactor_zero, spectralFactor_of_ne_zero, spectralProj_mul_eq]
  · rw [spectralFactor_of_ne_zero _ _ hq, spectralFactor_of_ne_zero _ _ (Nat.succ_ne_zero q)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    rw [pow_succ, mul_assoc, hmulN, mul_add, mul_smul_comm, ← pow_succ, ← pow_add]

/-- Multiplying `spectralFactor X lam q` on the left by `X` shifts the nilpotent power. -/
theorem self_matrix_mul_spectralFactor (X : Matrix ι ι ℂ) (lam : ℂ) (q : ℕ) :
    X * spectralFactor X lam q =
      lam • spectralFactor X lam q + spectralFactor X lam (q + 1) := by
  have hcomm : Commute X (spectralFactor X lam q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · rw [spectralFactor_zero]; exact commute_self_spectralProj X lam
    · rw [spectralFactor_of_ne_zero _ _ hq]
      have hcommN : Commute X (spectralNilp X lam) := by
        rw [spectralNilp_def]
        exact (commute_self_spectralProj X lam).mul_right (commute_self_nilpotentPart X)
      exact hcommN.pow_right q
  rw [hcomm.eq, spectralFactor_mul_self_matrix]

omit [Fintype ι] [DecidableEq ι] in
private lemma shifted_deriv_sum_eq_mul_shift {m : ℕ} (a : ℕ → ℂ) (lam : ℂ)
    (M : ℕ → Matrix ι ι ℂ) (hMm : M m = 0) :
    (∑ q ∈ Finset.range (m + 1),
      (lam • (a q / (q.factorial : ℂ)) +
        if q = 0 then 0 else ((q : ℂ) * a (q - 1)) / (q.factorial : ℂ)) • M q) =
      ∑ q ∈ Finset.range m, (a q / (q.factorial : ℂ)) • (lam • M q + M (q + 1)) := by
  have ha_split : ∀ q,
      (lam * (a q / (q.factorial : ℂ)) +
        if q = 0 then 0 else ((q : ℂ) * a (q - 1)) / (q.factorial : ℂ)) • M q =
      (a q / (q.factorial : ℂ)) • (lam • M q) +
        (if q = 0 then (0 : Matrix ι ι ℂ) else (a (q - 1) / ((q - 1).factorial : ℂ)) • M q) := by
    intro q
    rw [add_smul, smul_smul, mul_comm lam, ← smul_smul]
    congr 1
    rcases q with _ | k
    · simp
    · have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ k
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hfac]
      congr 1
      field_simp [hk1]
  simp_rw [smul_eq_mul] at ha_split ⊢
  simp_rw [ha_split, Finset.sum_add_distrib]
  have h1 : (∑ q ∈ Finset.range (m + 1), (a q / (q.factorial : ℂ)) • (lam • M q)) =
      ∑ q ∈ Finset.range m, (a q / (q.factorial : ℂ)) • (lam • M q) := by
    rw [Finset.sum_range_succ, hMm, smul_zero, smul_zero, add_zero]
  have h2 : (∑ q ∈ Finset.range (m + 1),
        if q = 0 then (0 : Matrix ι ι ℂ) else (a (q - 1) / ((q - 1).factorial : ℂ)) • M q) =
      ∑ q ∈ Finset.range m, (a q / (q.factorial : ℂ)) • M (q + 1) := by
    rw [Finset.sum_range_succ']
    simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← smul_add]

private lemma gtoi_mul_fst_eq_left (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ)
    (hβ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
      AnalyticAt ℂ β (lam₁, lam₂, lam₃)) :
    gtoi (fun p ↦ p.1 * β p) X₁ X₂ X₃ Y₁ Y₂ = gtoi β X₁ X₂ X₃ (X₁ * Y₁) Y₂ := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gtoi_eq_sum_of_le (fun p ↦ p.1 * β p) X₁ X₂ X₃ Y₁ Y₂
    (M₁ := fun lam ↦ nilpotencyClass (spectralNilp X₁ lam) + 1)
    (M₂ := fun lam ↦ nilpotencyClass (spectralNilp X₂ lam))
    (M₃ := fun lam ↦ nilpotencyClass (spectralNilp X₃ lam))
    (fun _ _ ↦ Nat.le_succ _) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)]
  rw [gtoi_def]
  refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
    Finset.sum_congr rfl fun lam₃ hl₃ ↦ ?_
  let m₁ := nilpotencyClass (spectralNilp X₁ lam₁)
  have han := hβ lam₁ hl₁ lam₂ hl₂ lam₃ hl₃
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
  let F := ((q₂.factorial : ℂ) * (q₃.factorial : ℂ))⁻¹
  let M (q₁ : ℕ) : Matrix ι ι ℂ :=
    spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ * spectralFactor X₃ lam₃ q₃
  have hMm : M m₁ = 0 := by
    dsimp only [M, m₁]
    rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₁ lam₁ le_rfl]
    simp
  have hshift := shifted_deriv_sum_eq_mul_shift
    (fun q₁ ↦ trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ * F) lam₁ M hMm
  calc
    (∑ q₁ ∈ Finset.range (m₁ + 1),
      (trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ p.1 * β p) lam₁ lam₂ lam₃ /
        ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) • M q₁)
        = ∑ q₁ ∈ Finset.range (m₁ + 1),
            (lam₁ * (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ * F / (q₁.factorial : ℂ)) +
              if q₁ = 0 then 0 else ((q₁ : ℂ) *
                (trivarPartialDeriv (q₁ - 1) q₂ q₃ β lam₁ lam₂ lam₃ * F)) / (q₁.factorial : ℂ)) •
              M q₁ := by
            refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
            rw [trivarPartialDeriv_mul_fst han]
            congr 1
            split_ifs with hq
            · simp [F, div_eq_mul_inv]; ring
            · simp only [F, div_eq_mul_inv]; ring
    _ = ∑ q₁ ∈ Finset.range m₁,
          (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ * F / (q₁.factorial : ℂ)) •
            (lam₁ • M q₁ + M (q₁ + 1)) := by
          simpa only [smul_eq_mul] using hshift
    _ = ∑ q₁ ∈ Finset.range m₁,
          (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * (X₁ * Y₁) * spectralFactor X₂ lam₂ q₂ * Y₂ *
              spectralFactor X₃ lam₃ q₃) := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          congr 1
          · simp only [F, div_eq_mul_inv]; ring
          · have hmul : spectralFactor X₁ lam₁ q₁ * (X₁ * Y₁) * spectralFactor X₂ lam₂ q₂ * Y₂ *
                spectralFactor X₃ lam₃ q₃ = lam₁ • M q₁ + M (q₁ + 1) := by
              rw [← mul_assoc (spectralFactor X₁ lam₁ q₁) X₁ Y₁,
                spectralFactor_mul_self_matrix]
              simp only [M, add_mul, smul_mul_assoc]
            exact hmul.symm

private lemma gtoi_mul_snd_eq_left_right (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ)
    (hβ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
      AnalyticAt ℂ β (lam₁, lam₂, lam₃)) :
    gtoi (fun p ↦ p.2.1 * β p) X₁ X₂ X₃ Y₁ Y₂ = gtoi β X₁ X₂ X₃ (Y₁ * X₂) Y₂ := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gtoi_eq_sum_of_le (fun p ↦ p.2.1 * β p) X₁ X₂ X₃ Y₁ Y₂
    (M₁ := fun lam ↦ nilpotencyClass (spectralNilp X₁ lam))
    (M₂ := fun lam ↦ nilpotencyClass (spectralNilp X₂ lam) + 1)
    (M₃ := fun lam ↦ nilpotencyClass (spectralNilp X₃ lam))
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ Nat.le_succ _) (fun _ _ ↦ le_rfl)]
  rw [gtoi_def]
  refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
    Finset.sum_congr rfl fun lam₃ hl₃ ↦ ?_
  let m₂ := nilpotencyClass (spectralNilp X₂ lam₂)
  have han := hβ lam₁ hl₁ lam₂ hl₂ lam₃ hl₃
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
  let F := ((q₁.factorial : ℂ) * (q₃.factorial : ℂ))⁻¹
  let M (q₂ : ℕ) : Matrix ι ι ℂ :=
    spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ * spectralFactor X₃ lam₃ q₃
  have hMm : M m₂ = 0 := by
    dsimp only [M, m₂]
    rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₂ lam₂ le_rfl]
    simp
  have hshift := shifted_deriv_sum_eq_mul_shift
    (fun q₂ ↦ trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ * F) lam₂ M hMm
  calc
    (∑ q₂ ∈ Finset.range (m₂ + 1),
      (trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ p.2.1 * β p) lam₁ lam₂ lam₃ /
        ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) • M q₂)
        = ∑ q₂ ∈ Finset.range (m₂ + 1),
            (lam₂ * (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ * F / (q₂.factorial : ℂ)) +
              if q₂ = 0 then 0 else ((q₂ : ℂ) *
                (trivarPartialDeriv q₁ (q₂ - 1) q₃ β lam₁ lam₂ lam₃ * F)) / (q₂.factorial : ℂ)) •
              M q₂ := by
            refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
            rw [trivarPartialDeriv_mul_snd han]
            congr 1
            split_ifs with hq
            · simp [F, div_eq_mul_inv]; ring
            · simp only [F, div_eq_mul_inv]; ring
    _ = ∑ q₂ ∈ Finset.range m₂,
          (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ * F / (q₂.factorial : ℂ)) •
            (lam₂ • M q₂ + M (q₂ + 1)) := by
          simpa only [smul_eq_mul] using hshift
    _ = ∑ q₂ ∈ Finset.range m₂,
          (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * (Y₁ * X₂) * spectralFactor X₂ lam₂ q₂ * Y₂ *
              spectralFactor X₃ lam₃ q₃) := by
          refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          congr 1
          · simp only [F, div_eq_mul_inv]; ring
          · have hmul : spectralFactor X₁ lam₁ q₁ * (Y₁ * X₂) * spectralFactor X₂ lam₂ q₂ * Y₂ *
                spectralFactor X₃ lam₃ q₃ = lam₂ • M q₂ + M (q₂ + 1) := by
              have hassoc : spectralFactor X₁ lam₁ q₁ * (Y₁ * X₂) * spectralFactor X₂ lam₂ q₂ =
                  spectralFactor X₁ lam₁ q₁ * Y₁ * (X₂ * spectralFactor X₂ lam₂ q₂) := by
                simp only [mul_assoc]
              rw [hassoc, self_matrix_mul_spectralFactor]
              simp only [M, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
            exact hmul.symm

private lemma analyticAt_bivar_of_trivar_trd {β : ℂ × ℂ × ℂ → ℂ} {z₁ z₂ z₃ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂, z₃)) (q₃ : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ iteratedDeriv q₃ (fun w₃ ↦ β (p.1, p.2, w₃)) z₃) (z₁, z₂) := by
  let L : (Fin 3 → ℂ) →L[ℂ] ℂ × ℂ × ℂ :=
    { toFun := fun z ↦ (z 0, z 1, z 2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2)) }
  have hβ3 : AnalyticAt ℂ (fun z : Fin 3 → ℂ ↦ β (z 0, z 1, z 2)) ![z₁, z₂, z₃] :=
    hβ.comp_of_eq (L.analyticAt ![z₁, z₂, z₃]) rfl
  have hm := analyticAt_multivarPartialDeriv ![0, 0, q₃] hβ3
  let M : ℂ × ℂ →L[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun p ↦ p.1 • Pi.single 0 1 + p.2 • Pi.single 1 1
      map_add' := fun a b ↦ by simp [add_smul]; abel
      map_smul' := fun c a ↦ by simp [smul_smul, smul_add]
      cont := ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const)) }
  have hM : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ ![p.1, p.2, z₃]) (z₁, z₂) := by
    have hfun : (fun p : ℂ × ℂ ↦ ![p.1, p.2, z₃]) =
        fun p ↦ M p + (z₃ • Pi.single (M := fun _ : Fin 3 ↦ ℂ) 2 1) := by
      ext p i; fin_cases i <;> simp [M]
    rw [hfun]
    exact (M.analyticAt (z₁, z₂)).add analyticAt_const
  refine (hm.comp_of_eq hM rfl).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [multivarPartialDeriv_three_eq_trivarPartialDeriv, trivarPartialDeriv_def]
  simp

private lemma trivarPartialDeriv_mul_trd {q₁ q₂ q₃ : ℕ} {β : ℂ × ℂ × ℂ → ℂ} {z₁ z₂ z₃ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂, z₃)) :
    trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ p.2.2 * β p) z₁ z₂ z₃ =
      z₃ * trivarPartialDeriv q₁ q₂ q₃ β z₁ z₂ z₃ +
        if q₃ = 0 then 0 else (q₃ : ℂ) * trivarPartialDeriv q₁ q₂ (q₃ - 1) β z₁ z₂ z₃ := by
  obtain ⟨r, hr, hU⟩ := hβ.exists_ball_analyticOnNhd
  have h1 : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦
        iteratedDeriv q₃ (fun w₃ ↦ w₃ * β (w₁, w₂, w₃)) z₃) z₂) =ᶠ[𝓝 z₁]
      fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦
        z₃ * iteratedDeriv q₃ (fun w₃ ↦ β (w₁, w₂, w₃)) z₃ +
          if q₃ = 0 then 0 else
            (q₃ : ℂ) * iteratedDeriv (q₃ - 1) (fun w₃ ↦ β (w₁, w₂, w₃)) z₃) z₂ := by
    filter_upwards [Metric.ball_mem_nhds z₁ hr] with w₁ hw₁
    have h2 : (fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦ w₃ * β (w₁, w₂, w₃)) z₃) =ᶠ[𝓝 z₂]
        fun w₂ ↦ z₃ * iteratedDeriv q₃ (fun w₃ ↦ β (w₁, w₂, w₃)) z₃ +
          if q₃ = 0 then 0 else
            (q₃ : ℂ) * iteratedDeriv (q₃ - 1) (fun w₃ ↦ β (w₁, w₂, w₃)) z₃ := by
      filter_upwards [Metric.ball_mem_nhds z₂ hr] with w₂ hw₂
      have hpt : (w₁, w₂, z₃) ∈ Metric.ball (z₁, z₂, z₃) r := by
        simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hw₁ hw₂ ⊢
        exact ⟨hw₁, hw₂, by simpa using hr⟩
      have hslice : AnalyticAt ℂ (fun w₃ ↦ β (w₁, w₂, w₃)) z₃ :=
        (hU _ hpt).comp_of_eq (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
      change iteratedDeriv q₃ (fun w₃ ↦ id w₃ * β (w₁, w₂, w₃)) z₃ = _
      rw [iteratedDeriv_fun_mul (analyticAt_id.contDiffAt) hslice.contDiffAt]
      rcases q₃ with _ | m
      · simp
      · rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hdrop : (∑ k ∈ Finset.range m,
            ((m + 1).choose (k + 1 + 1) : ℂ) * iteratedDeriv (k + 1 + 1) id z₃ *
              iteratedDeriv (m + 1 - (k + 1 + 1)) (fun w₃ ↦ β (w₁, w₂, w₃)) z₃) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [iteratedDeriv_id]
        rw [hdrop]
        simp [iteratedDeriv_id]; ring
    exact h2.iteratedDeriv_eq q₂
  have h1' : trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ p.2.2 * β p) z₁ z₂ z₃ =
      bivarPartialDeriv q₁ q₂ (fun p : ℂ × ℂ ↦
        z₃ * iteratedDeriv q₃ (fun w₃ ↦ β (p.1, p.2, w₃)) z₃ +
          if q₃ = 0 then 0 else
            (q₃ : ℂ) * iteratedDeriv (q₃ - 1) (fun w₃ ↦ β (p.1, p.2, w₃)) z₃) z₁ z₂ :=
    h1.iteratedDeriv_eq q₁
  rw [h1']
  have hA := analyticAt_bivar_of_trivar_trd hβ q₃
  rcases q₃ with _ | m
  · simp only [↓reduceIte, add_zero]
    rw [bivarPartialDeriv_const_mul, trivarPartialDeriv_eq_bivarPartialDeriv]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hB := analyticAt_bivar_of_trivar_trd hβ m
    rw [bivarPartialDeriv_linear_comb hA hB, trivarPartialDeriv_eq_bivarPartialDeriv,
      trivarPartialDeriv_eq_bivarPartialDeriv]

private lemma gtoi_mul_trd_eq_right (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ)
    (hβ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
      AnalyticAt ℂ β (lam₁, lam₂, lam₃)) :
    gtoi (fun p ↦ p.2.2 * β p) X₁ X₂ X₃ Y₁ Y₂ = gtoi β X₁ X₂ X₃ Y₁ (Y₂ * X₃) := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gtoi_eq_sum_of_le (fun p ↦ p.2.2 * β p) X₁ X₂ X₃ Y₁ Y₂
    (M₁ := fun lam ↦ nilpotencyClass (spectralNilp X₁ lam))
    (M₂ := fun lam ↦ nilpotencyClass (spectralNilp X₂ lam))
    (M₃ := fun lam ↦ nilpotencyClass (spectralNilp X₃ lam) + 1)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ Nat.le_succ _)]
  rw [gtoi_def]
  refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
    Finset.sum_congr rfl fun lam₃ hl₃ ↦ ?_
  let m₃ := nilpotencyClass (spectralNilp X₃ lam₃)
  have han := hβ lam₁ hl₁ lam₂ hl₂ lam₃ hl₃
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  let F := ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))⁻¹
  let M (q₃ : ℕ) : Matrix ι ι ℂ :=
    spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ * spectralFactor X₃ lam₃ q₃
  have hMm : M m₃ = 0 := by
    dsimp only [M, m₃]
    rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₃ lam₃ le_rfl, mul_zero]
  have hshift := shifted_deriv_sum_eq_mul_shift
    (fun q₃ ↦ trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ * F) lam₃ M hMm
  calc
    (∑ q₃ ∈ Finset.range (m₃ + 1),
      (trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ p.2.2 * β p) lam₁ lam₂ lam₃ /
        ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) • M q₃)
        = ∑ q₃ ∈ Finset.range (m₃ + 1),
            (lam₃ * (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ * F / (q₃.factorial : ℂ)) +
              if q₃ = 0 then 0 else ((q₃ : ℂ) *
                (trivarPartialDeriv q₁ q₂ (q₃ - 1) β lam₁ lam₂ lam₃ * F)) / (q₃.factorial : ℂ)) •
              M q₃ := by
            refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
            rw [trivarPartialDeriv_mul_trd han]
            congr 1
            split_ifs with hq
            · simp [F, div_eq_mul_inv]; ring
            · simp only [F, div_eq_mul_inv]; ring
    _ = ∑ q₃ ∈ Finset.range m₃,
          (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ * F / (q₃.factorial : ℂ)) •
            (lam₃ • M q₃ + M (q₃ + 1)) := by
          simpa only [smul_eq_mul] using hshift
    _ = ∑ q₃ ∈ Finset.range m₃,
          (trivarPartialDeriv q₁ q₂ q₃ β lam₁ lam₂ lam₃ /
            ((q₁.factorial : ℂ) * (q₂.factorial : ℂ) * (q₃.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * (Y₂ * X₃) *
              spectralFactor X₃ lam₃ q₃) := by
          refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
          congr 1
          · simp only [F, div_eq_mul_inv]; ring
          · have hmul : spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * (Y₂ * X₃) *
                spectralFactor X₃ lam₃ q₃ = lam₃ • M q₃ + M (q₃ + 1) := by
              have hassoc : spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ *
                    (Y₂ * X₃) * spectralFactor X₃ lam₃ q₃ =
                  spectralFactor X₁ lam₁ q₁ * Y₁ * spectralFactor X₂ lam₂ q₂ * Y₂ *
                    (X₃ * spectralFactor X₃ lam₃ q₃) := by
                simp only [mul_assoc]
              rw [hassoc, self_matrix_mul_spectralFactor]
              simp only [M, mul_add, mul_smul_comm]
            exact hmul.symm

private lemma gtoi_mul_snd_eq_right (β : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ Y₁ Y₂ : Matrix ι ι ℂ)
    (hβ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, ∀ lam₃ ∈ eigFinset X₃,
      AnalyticAt ℂ β (lam₁, lam₂, lam₃)) :
    gtoi (fun p ↦ p.2.1 * β p) X₁ X₂ X₃ Y₁ Y₂ = gtoi β X₁ X₂ X₃ Y₁ (X₂ * Y₂) := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  rw [gtoi_mul_snd_eq_left_right β X₁ X₂ X₃ Y₁ Y₂ hβ, gtoi_def, gtoi_def]
  refine Finset.sum_congr rfl fun lam₁ _ ↦ Finset.sum_congr rfl fun lam₂ _ ↦
    Finset.sum_congr rfl fun lam₃ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦
      Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₃ _ ↦ ?_
  have hcomm : Commute X₂ (spectralFactor X₂ lam₂ q₂) := by
    rcases eq_or_ne q₂ 0 with rfl | hq
    · rw [spectralFactor_zero]; exact commute_self_spectralProj X₂ lam₂
    · rw [spectralFactor_of_ne_zero _ _ hq, spectralNilp_def]
      exact ((commute_self_spectralProj X₂ lam₂).mul_right
        (commute_self_nilpotentPart X₂)).pow_right q₂
  simp only [mul_assoc, hcomm.eq]

/-- Left-slot telescoping identity (Lemma 5): for `f` analytic on
`Metric.ball 0 R` and `A, B, X` with spectra in `Metric.ball 0 R`,
`gdoi (dividedDiff f) A X Y - gdoi (dividedDiff f) B X Y =`
`gtoi (secondDividedDiff f) A B X (A - B) Y`. -/
theorem gdoi_dividedDiff_sub_left {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {A B X : Matrix ι ι ℂ}
    (hA : ∀ lam ∈ eigFinset A, lam ∈ Metric.ball (0 : ℂ) R)
    (hB : ∀ lam ∈ eigFinset B, lam ∈ Metric.ball (0 : ℂ) R)
    (hX : ∀ lam ∈ eigFinset X, lam ∈ Metric.ball (0 : ℂ) R)
    (Y : Matrix ι ι ℂ) :
    gdoi (dividedDiff f) A X Y - gdoi (dividedDiff f) B X Y =
      gtoi (secondDividedDiff f) A B X (A - B) Y := by
  have han : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B, ∀ l₃ ∈ eigFinset X,
      AnalyticAt ℂ (secondDividedDiff f) (l₁, l₂, l₃) := fun l₁ hl₁ l₂ hl₂ l₃ hl₃ ↦
    analyticAt_secondDividedDiff hf (hA l₁ hl₁) (hB l₂ hl₂) (hX l₃ hl₃)
  have han₁ : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B, ∀ l₃ ∈ eigFinset X,
      AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ p.1 * secondDividedDiff f p) (l₁, l₂, l₃) :=
    fun l₁ hl₁ l₂ hl₂ l₃ hl₃ ↦
      (analyticAt_fst.comp analyticAt_id).mul (han l₁ hl₁ l₂ hl₂ l₃ hl₃)
  have han₂ : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B, ∀ l₃ ∈ eigFinset X,
      AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ p.2.1 * secondDividedDiff f p) (l₁, l₂, l₃) :=
    fun l₁ hl₁ l₂ hl₂ l₃ hl₃ ↦
      (analyticAt_fst.comp analyticAt_snd).mul (han l₁ hl₁ l₂ hl₂ l₃ hl₃)
  have hlin := gtoi_linear_comb A B X 1 Y 1 (-1) han₁ han₂
  have heq_sym : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B, ∀ l₃ ∈ eigFinset X,
      (fun p : ℂ × ℂ × ℂ ↦ (1 : ℂ) * (p.1 * secondDividedDiff f p) +
        (-1 : ℂ) * (p.2.1 * secondDividedDiff f p)) =ᶠ[𝓝 (l₁, l₂, l₃)]
      fun p : ℂ × ℂ × ℂ ↦ dividedDiff f (p.1, p.2.2) - dividedDiff f (p.2.1, p.2.2) := by
    intro l₁ hl₁ l₂ hl₂ l₃ hl₃
    have hnb : (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R) ∈
        𝓝 (l₁, l₂, l₃) :=
      (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds
        ⟨hA l₁ hl₁, hB l₂ hl₂, hX l₃ hl₃⟩
    filter_upwards [hnb] with p hp
    have hfac := sub_mul_secondDividedDiff hf hp.1 hp.2.1 hp.2.2
    linear_combination hfac
  have hcongr :
      gtoi (fun p : ℂ × ℂ × ℂ ↦ (1 : ℂ) * (p.1 * secondDividedDiff f p) +
          (-1 : ℂ) * (p.2.1 * secondDividedDiff f p)) A B X 1 Y =
        gtoi (fun p : ℂ × ℂ × ℂ ↦
          dividedDiff f (p.1, p.2.2) - dividedDiff f (p.2.1, p.2.2)) A B X 1 Y := by
    rw [gtoi_def, gtoi_def]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ Finset.sum_congr rfl fun l₂ hl₂ ↦
      Finset.sum_congr rfl fun l₃ hl₃ ↦ Finset.sum_congr rfl fun q₁ _ ↦
        Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₃ _ ↦ ?_
    have hev := heq_sym l₁ hl₁ l₂ hl₂ l₃ hl₃
    rw [nhds_prod_eq] at hev
    obtain ⟨p₁, hp₁, p₂₃, hp₂₃, h123⟩ := Filter.eventually_prod_iff.mp hev
    rw [nhds_prod_eq] at hp₂₃
    obtain ⟨p₂, hp₂, p₃, hp₃, h23⟩ := Filter.eventually_prod_iff.mp hp₂₃
    have h_outer : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦
          (1 : ℂ) * (w₁ * secondDividedDiff f (w₁, w₂, w₃)) +
            (-1 : ℂ) * (w₂ * secondDividedDiff f (w₁, w₂, w₃))) l₃) l₂) =ᶠ[𝓝 l₁]
        fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦
          dividedDiff f (w₁, w₃) - dividedDiff f (w₂, w₃)) l₃) l₂ := by
      filter_upwards [hp₁] with w₁ hw₁
      have h_mid : (fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦
            (1 : ℂ) * (w₁ * secondDividedDiff f (w₁, w₂, w₃)) +
              (-1 : ℂ) * (w₂ * secondDividedDiff f (w₁, w₂, w₃))) l₃) =ᶠ[𝓝 l₂]
          fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦
            dividedDiff f (w₁, w₃) - dividedDiff f (w₂, w₃)) l₃ := by
        filter_upwards [hp₂] with w₂ hw₂
        have h_in : (fun w₃ ↦ (1 : ℂ) * (w₁ * secondDividedDiff f (w₁, w₂, w₃)) +
              (-1 : ℂ) * (w₂ * secondDividedDiff f (w₁, w₂, w₃))) =ᶠ[𝓝 l₃]
            fun w₃ ↦ dividedDiff f (w₁, w₃) - dividedDiff f (w₂, w₃) := by
          filter_upwards [hp₃] with w₃ hw₃
          exact h123 hw₁ (h23 hw₂ hw₃)
        exact h_in.iteratedDeriv_eq q₃
      exact h_mid.iteratedDeriv_eq q₂
    have ht : trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ (1 : ℂ) * (p.1 * secondDividedDiff f p) +
          (-1 : ℂ) * (p.2.1 * secondDividedDiff f p)) l₁ l₂ l₃ =
        trivarPartialDeriv q₁ q₂ q₃ (fun p ↦
          dividedDiff f (p.1, p.2.2) - dividedDiff f (p.2.1, p.2.2)) l₁ l₂ l₃ :=
      h_outer.iteratedDeriv_eq q₁
    rw [ht]
  have hlin_dd :
      gtoi (fun p : ℂ × ℂ × ℂ ↦
          dividedDiff f (p.1, p.2.2) - dividedDiff f (p.2.1, p.2.2)) A B X 1 Y =
        gdoi (dividedDiff f) A X Y - gdoi (dividedDiff f) B X Y := by
    have heq : (fun p : ℂ × ℂ × ℂ ↦ dividedDiff f (p.1, p.2.2) - dividedDiff f (p.2.1, p.2.2)) =
        fun p ↦ (1 : ℂ) * dividedDiff f (p.1, p.2.2) +
          (-1 : ℂ) * dividedDiff f (p.2.1, p.2.2) := by ext p; ring
    have ha1 : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B, ∀ l₃ ∈ eigFinset X,
        AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ dividedDiff f (p.1, p.2.2)) (l₁, l₂, l₃) :=
      fun l₁ hl₁ _ _ l₃ hl₃ ↦
        (analyticAt_dividedDiff hf (hA l₁ hl₁) (hX l₃ hl₃)).comp_of_eq
          (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)) rfl
    have ha2 : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B, ∀ l₃ ∈ eigFinset X,
        AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ dividedDiff f (p.2.1, p.2.2)) (l₁, l₂, l₃) :=
      fun _ _ l₂ hl₂ l₃ hl₃ ↦
        (analyticAt_dividedDiff hf (hB l₂ hl₂) (hX l₃ hl₃)).comp_of_eq analyticAt_snd rfl
    rw [heq, gtoi_linear_comb A B X 1 Y 1 (-1) ha1 ha2, gtoi_of_indep_snd, gtoi_of_indep_fst]
    simp [sub_eq_add_neg]
  calc
    gdoi (dividedDiff f) A X Y - gdoi (dividedDiff f) B X Y
        = gtoi (fun p : ℂ × ℂ × ℂ ↦
            dividedDiff f (p.1, p.2.2) - dividedDiff f (p.2.1, p.2.2)) A B X 1 Y :=
          hlin_dd.symm
    _ = gtoi (fun p : ℂ × ℂ × ℂ ↦ (1 : ℂ) * (p.1 * secondDividedDiff f p) +
          (-1 : ℂ) * (p.2.1 * secondDividedDiff f p)) A B X 1 Y := hcongr.symm
    _ = gtoi (secondDividedDiff f) A B X (A - B) Y := by
          rw [hlin, gtoi_mul_fst_eq_left _ A B X 1 Y han,
            gtoi_mul_snd_eq_left_right _ A B X 1 Y han, mul_one, one_mul, one_smul,
            neg_one_smul, ← sub_eq_add_neg, gtoi_sub_left]

/-- Symmetry of the first divided difference: `dividedDiff f (z₁, z₂) = dividedDiff f (z₂, z₁)`. -/
theorem dividedDiff_symm (f : ℂ → ℂ) (z₁ z₂ : ℂ) :
    dividedDiff f (z₁, z₂) = dividedDiff f (z₂, z₁) := by
  rw [dividedDiff_def, dividedDiff_def]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun t : ℝ ↦ deriv f (((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁)) 1
  rw [sub_zero, sub_self] at h
  refine h.symm.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
  congr 1; push_cast; ring

/-- Right-slot telescoping identity (companion to Lemma 5 for continuity of divided differences):
`gdoi (dividedDiff f) A B₁ Y - gdoi (dividedDiff f) A B₂ Y =`
`gtoi (fun p ↦ secondDividedDiff f (p.2.1, p.2.2, p.1)) A B₁ B₂ Y (B₁ - B₂)`. -/
theorem gdoi_dividedDiff_sub_right {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) {A B₁ B₂ : Matrix ι ι ℂ}
    (hA : ∀ lam ∈ eigFinset A, lam ∈ Metric.ball (0 : ℂ) R)
    (hB₁ : ∀ lam ∈ eigFinset B₁, lam ∈ Metric.ball (0 : ℂ) R)
    (hB₂ : ∀ lam ∈ eigFinset B₂, lam ∈ Metric.ball (0 : ℂ) R)
    (Y : Matrix ι ι ℂ) :
    gdoi (dividedDiff f) A B₁ Y - gdoi (dividedDiff f) A B₂ Y =
      gtoi (fun p ↦ secondDividedDiff f (p.2.1, p.2.2, p.1)) A B₁ B₂ Y (B₁ - B₂) := by
  let β2 : ℂ × ℂ × ℂ → ℂ := fun p ↦ secondDividedDiff f (p.2.1, p.2.2, p.1)
  let L : (ℂ × ℂ × ℂ) →L[ℂ] (ℂ × ℂ × ℂ) :=
    { toFun := fun p ↦ (p.2.1, p.2.2, p.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst) }
  have han : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B₁, ∀ l₃ ∈ eigFinset B₂,
      AnalyticAt ℂ β2 (l₁, l₂, l₃) := fun l₁ hl₁ l₂ hl₂ l₃ hl₃ ↦
    (analyticAt_secondDividedDiff hf (hB₁ l₂ hl₂) (hB₂ l₃ hl₃) (hA l₁ hl₁)).comp_of_eq
      (L.analyticAt (l₁, l₂, l₃)) rfl
  have han₁ : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B₁, ∀ l₃ ∈ eigFinset B₂,
      AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ p.2.1 * β2 p) (l₁, l₂, l₃) :=
    fun l₁ hl₁ l₂ hl₂ l₃ hl₃ ↦
      (analyticAt_fst.comp analyticAt_snd).mul (han l₁ hl₁ l₂ hl₂ l₃ hl₃)
  have han₂ : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B₁, ∀ l₃ ∈ eigFinset B₂,
      AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ p.2.2 * β2 p) (l₁, l₂, l₃) :=
    fun l₁ hl₁ l₂ hl₂ l₃ hl₃ ↦
      (analyticAt_snd.comp analyticAt_snd).mul (han l₁ hl₁ l₂ hl₂ l₃ hl₃)
  have hlin := gtoi_linear_comb A B₁ B₂ Y 1 1 (-1) han₁ han₂
  have heq_sym : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B₁, ∀ l₃ ∈ eigFinset B₂,
      (fun p : ℂ × ℂ × ℂ ↦ (1 : ℂ) * (p.2.1 * β2 p) + (-1 : ℂ) * (p.2.2 * β2 p)) =ᶠ[𝓝 (l₁, l₂, l₃)]
      fun p : ℂ × ℂ × ℂ ↦ dividedDiff f (p.1, p.2.1) - dividedDiff f (p.1, p.2.2) := by
    intro l₁ hl₁ l₂ hl₂ l₃ hl₃
    have hnb : (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R) ∈
        𝓝 (l₁, l₂, l₃) :=
      (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds
        ⟨hA l₁ hl₁, hB₁ l₂ hl₂, hB₂ l₃ hl₃⟩
    filter_upwards [hnb] with p hp
    have hfac := sub_mul_secondDividedDiff hf hp.2.1 hp.2.2 hp.1
    rw [dividedDiff_symm f p.2.1 p.1, dividedDiff_symm f p.2.2 p.1] at hfac
    linear_combination hfac
  have hcongr :
      gtoi (fun p : ℂ × ℂ × ℂ ↦ (1 : ℂ) * (p.2.1 * β2 p) + (-1 : ℂ) * (p.2.2 * β2 p))
          A B₁ B₂ Y 1 =
        gtoi (fun p : ℂ × ℂ × ℂ ↦
          dividedDiff f (p.1, p.2.1) - dividedDiff f (p.1, p.2.2)) A B₁ B₂ Y 1 := by
    rw [gtoi_def, gtoi_def]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ Finset.sum_congr rfl fun l₂ hl₂ ↦
      Finset.sum_congr rfl fun l₃ hl₃ ↦ Finset.sum_congr rfl fun q₁ _ ↦
        Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₃ _ ↦ ?_
    have hev := heq_sym l₁ hl₁ l₂ hl₂ l₃ hl₃
    rw [nhds_prod_eq] at hev
    obtain ⟨p₁, hp₁, p₂₃, hp₂₃, h123⟩ := Filter.eventually_prod_iff.mp hev
    rw [nhds_prod_eq] at hp₂₃
    obtain ⟨p₂, hp₂, p₃, hp₃, h23⟩ := Filter.eventually_prod_iff.mp hp₂₃
    have h_outer : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦
          (1 : ℂ) * (w₂ * β2 (w₁, w₂, w₃)) + (-1 : ℂ) * (w₃ * β2 (w₁, w₂, w₃))) l₃) l₂) =ᶠ[𝓝 l₁]
        fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦
          dividedDiff f (w₁, w₂) - dividedDiff f (w₁, w₃)) l₃) l₂ := by
      filter_upwards [hp₁] with w₁ hw₁
      have h_mid : (fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦
            (1 : ℂ) * (w₂ * β2 (w₁, w₂, w₃)) + (-1 : ℂ) * (w₃ * β2 (w₁, w₂, w₃))) l₃) =ᶠ[𝓝 l₂]
          fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦
            dividedDiff f (w₁, w₂) - dividedDiff f (w₁, w₃)) l₃ := by
        filter_upwards [hp₂] with w₂ hw₂
        have h_in : (fun w₃ ↦ (1 : ℂ) * (w₂ * β2 (w₁, w₂, w₃)) +
              (-1 : ℂ) * (w₃ * β2 (w₁, w₂, w₃))) =ᶠ[𝓝 l₃]
            fun w₃ ↦ dividedDiff f (w₁, w₂) - dividedDiff f (w₁, w₃) := by
          filter_upwards [hp₃] with w₃ hw₃
          exact h123 hw₁ (h23 hw₂ hw₃)
        exact h_in.iteratedDeriv_eq q₃
      exact h_mid.iteratedDeriv_eq q₂
    have ht : trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ (1 : ℂ) * (p.2.1 * β2 p) +
          (-1 : ℂ) * (p.2.2 * β2 p)) l₁ l₂ l₃ =
        trivarPartialDeriv q₁ q₂ q₃ (fun p ↦
          dividedDiff f (p.1, p.2.1) - dividedDiff f (p.1, p.2.2)) l₁ l₂ l₃ :=
      h_outer.iteratedDeriv_eq q₁
    rw [ht]
  have hlin_dd :
      gtoi (fun p : ℂ × ℂ × ℂ ↦
          dividedDiff f (p.1, p.2.1) - dividedDiff f (p.1, p.2.2)) A B₁ B₂ Y 1 =
        gdoi (dividedDiff f) A B₁ Y - gdoi (dividedDiff f) A B₂ Y := by
    have heq : (fun p : ℂ × ℂ × ℂ ↦ dividedDiff f (p.1, p.2.1) - dividedDiff f (p.1, p.2.2)) =
        fun p ↦ (1 : ℂ) * dividedDiff f (p.1, p.2.1) +
          (-1 : ℂ) * dividedDiff f (p.1, p.2.2) := by ext p; ring
    have ha1 : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B₁, ∀ l₃ ∈ eigFinset B₂,
        AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ dividedDiff f (p.1, p.2.1)) (l₁, l₂, l₃) :=
      fun l₁ hl₁ l₂ hl₂ _ _ ↦
        (analyticAt_dividedDiff hf (hA l₁ hl₁) (hB₁ l₂ hl₂)).comp_of_eq
          (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl
    have ha2 : ∀ l₁ ∈ eigFinset A, ∀ l₂ ∈ eigFinset B₁, ∀ l₃ ∈ eigFinset B₂,
        AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ ↦ dividedDiff f (p.1, p.2.2)) (l₁, l₂, l₃) :=
      fun l₁ hl₁ _ _ l₃ hl₃ ↦
        (analyticAt_dividedDiff hf (hA l₁ hl₁) (hB₂ l₃ hl₃)).comp_of_eq
          (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)) rfl
    rw [heq, gtoi_linear_comb A B₁ B₂ Y 1 1 (-1) ha1 ha2, gtoi_of_indep_trd,
      gtoi_of_indep_snd_eq, mul_one]
    simp [sub_eq_add_neg]
  calc
    gdoi (dividedDiff f) A B₁ Y - gdoi (dividedDiff f) A B₂ Y
        = gtoi (fun p : ℂ × ℂ × ℂ ↦
            dividedDiff f (p.1, p.2.1) - dividedDiff f (p.1, p.2.2)) A B₁ B₂ Y 1 :=
          hlin_dd.symm
    _ = gtoi (fun p : ℂ × ℂ × ℂ ↦
          (1 : ℂ) * (p.2.1 * β2 p) + (-1 : ℂ) * (p.2.2 * β2 p)) A B₁ B₂ Y 1 := hcongr.symm
    _ = gtoi β2 A B₁ B₂ Y (B₁ - B₂) := by
          rw [hlin, gtoi_mul_snd_eq_right _ A B₁ B₂ Y 1 han,
            gtoi_mul_trd_eq_right _ A B₁ B₂ Y 1 han, mul_one, one_mul, one_smul, neg_one_smul,
            ← sub_eq_add_neg, gtoi_sub_right]

end TelescopeProperty

end Papers.arxiv_2503_16239
