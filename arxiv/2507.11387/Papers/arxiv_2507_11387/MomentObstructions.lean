module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Fourier Divergence Obstructions for `α ≥ 2`

Genuine-carrier divergence proofs showing `fourierSqEDist (n + α) μ ν = ⊤` whenever `α ≥ 2`
and the means of `μ, ν ∈ 𝒫_1(ℝⁿ)` differ (Section 7.1.3 of `arXiv:2507.11387v1`, under standard
Lean axioms; see `ProuhetTarryEscott` for the Section 6.2 `(s - n) / 2 ∈ ℕ` moment-threshold
sharpness counterexamples).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_2507_11387

section Helpers
private lemma fourierSqEDist_top_of_dyadic_box_lower {n : ℕ} [NeZero n] {s e c δ : ℝ}
    (i₀ : Fin n) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) (hes : e ≤ s - n)
    (k₀ : ℕ) {μ ν : ProbMeasure n}
    (hbd : ∀ (k : ℕ) (ξ : EuclidVec n), (3 / 4 : ℝ) * (2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ)) ≤ ξ i₀ →
      ξ i₀ ≤ (2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ)) →
      (∀ i, i ≠ i₀ → 0 ≤ ξ i ∧ ξ i ≤ δ * (2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ))) →
      c * ((2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ))) ^ e ≤ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2) :
    fourierSqEDist s μ ν = ⊤ := by
  let r (k : ℕ) : ℝ := (2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ))
  let a (k : ℕ) (i : Fin n) : ℝ := if i = i₀ then (3 / 4 : ℝ) * r k else 0
  let b (k : ℕ) (i : Fin n) : ℝ := if i = i₀ then r k else δ * r k
  let D (k : ℕ) : Set (EuclidVec n) := WithLp.ofLp ⁻¹' Icc (a k) (b k)
  have hDm (k : ℕ) : MeasurableSet (D k) :=
    measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have hDlt {j₁ j₂ : ℕ} (hlt : j₁ < j₂) : Disjoint (D j₁) (D j₂) :=
    disjoint_left.mpr fun ξ h1 h2 ↦ by
      have hle : r j₂ ≤ r j₁ / 2 := (zpow_le_zpow_right₀ one_le_two (by omega :
        -((j₂ + k₀ : ℕ) : ℤ) ≤ -((j₁ + k₀ : ℕ) : ℤ) - 1)).trans_eq
        (by rw [zpow_sub₀ two_ne_zero, zpow_one])
      linarith [show 0 < r j₁ by positivity, show (3 / 4 : ℝ) * r j₁ ≤ ξ i₀ from by
        simpa [a] using h1.1 i₀, show ξ i₀ ≤ r j₂ from by simpa [b] using h2.2 i₀]
  have hvol (k : ℕ) : volume (D k) = ENNReal.ofReal ((1 / 4 : ℝ) * δ ^ (n - 1) * r k ^ n) := by
    rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Finset.prod_congr rfl fun i hi ↦
        show ENNReal.ofReal (b k i - a k i) = ENNReal.ofReal (δ * r k) by
          simp [a, b, (Finset.mem_erase.mp hi).1], Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
      show b k i₀ - a k i₀ = (1 / 4 : ℝ) * r k by simp only [a, b, ↓reduceIte]; ring,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow]
    congr 1; rw [mul_assoc, mul_left_comm (r k), ← pow_succ', Nat.sub_add_cancel (NeZero.pos n)]
    ring
  let c₀ : ℝ := c * (√(n : ℝ)) ^ (-s) * ((1 / 4 : ℝ) * δ ^ (n - 1))
  have hc₀ : 0 < c₀ := by have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n); positivity
  have hDl (k : ℕ) : ENNReal.ofReal c₀ ≤
      ∫⁻ ξ in D k, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) := by
    have hrk : 0 < r k := by positivity
    refine (show ENNReal.ofReal c₀ ≤
        ∫⁻ _ in D k, ENNReal.ofReal (c * r k ^ e * (√(n : ℝ) * r k) ^ (-s)) by
      rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow (Real.sqrt_nonneg n) hrk.le, ← Real.rpow_natCast (r k) n]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← show c₀ * r k ^ (e + (-s) + (n : ℝ)) = c * r k ^ e * ((√(n : ℝ)) ^ (-s) *
          r k ^ (-s)) * ((1 / 4 : ℝ) * δ ^ (n - 1) * r k ^ (n : ℝ)) by
        rw [Real.rpow_add hrk, Real.rpow_add hrk]; dsimp only [c₀]; ring]
      exact le_mul_of_one_le_right hc₀.le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hrk
        (zpow_le_one_of_nonpos₀ one_le_two (by omega)) (by linarith))
    ).trans (setLIntegral_mono' (hDm k) fun ξ hξ ↦ ?_)
    have h0lo : (3 / 4 : ℝ) * r k ≤ ξ i₀ := by simpa [a] using hξ.1 i₀
    have h0hi : ξ i₀ ≤ r k := by simpa [b] using hξ.2 i₀
    have hξ1 (i) (hne : i ≠ i₀) : 0 ≤ ξ i := by simpa [a, hne] using hξ.1 i
    have hξ2 (i) (hne : i ≠ i₀) : ξ i ≤ δ * r k := by simpa [b, hne] using hξ.2 i
    have hnorm : ‖ξ‖ ≤ √(n : ℝ) * r k := le_of_sq_le_sq (by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      refine (Finset.sum_le_sum (g := fun _ ↦ r k ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
      obtain ⟨h0, h1⟩ : 0 ≤ ξ i ∧ ξ i ≤ r k := by
        by_cases he : i = i₀
        · exact ⟨by rw [he]; linarith, by rw [he]; exact h0hi⟩
        · exact ⟨hξ1 i he, (hξ2 i he).trans (mul_le_of_le_one_left hrk.le hδ1)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact pow_le_pow_left₀ h0 h1 2) (by positivity)
    have hξp : 0 < ‖ξ‖ := ((mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hrk).trans_le h0lo).trans_le
      ((le_abs_self _).trans (PiLp.norm_apply_le ξ i₀))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_rpow_of_pos hξp, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (hbd k ξ h0lo h0hi fun i hne ↦
      ⟨hξ1 i hne, hξ2 i hne⟩) (Real.rpow_le_rpow_of_nonpos hξp hnorm (neg_nonpos.mpr hs))
      (by positivity) (sq_nonneg _))
  rw [fourierSqEDist_def]
  exact top_unique (((ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc₀).ne' :
    (∑' _ : ℕ, ENNReal.ofReal c₀) = ⊤).symm.trans_le ((tsum_le_tsum hDl).trans_eq
    (lintegral_iUnion₀ (fun k ↦ (hDm k).nullMeasurableSet) (fun _ _ h ↦
      ((lt_or_gt_of_ne h).elim hDlt fun h' ↦ (hDlt h').symm).aedisjoint) _).symm)).trans
    (setLIntegral_le_lintegral _ _))
end Helpers

/-! ### Section 7.1.3: `α ≥ 2` Mean-Mismatch Divergence -/

section Sec713AlphaGeTwo

/-- Whenever `μ, ν ∈ 𝒫_1(ℝⁿ)` (`n ≥ 1`) have distinct means, `fourierSqEDist (n + α) μ ν = ⊤`
for every `α ≥ 2` (showing `fourierSqEDist (n + α)` diverges genuinely off the equal-mean
moment fiber). -/
theorem fourierSqEDist_ge_two_of_mean_ne_top {n : ℕ} [NeZero n] {α : ℝ} (hα : 2 ≤ α)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν)
    (hmean : (∫ x, x ∂(μ : Measure (EuclidVec n))) ≠ ∫ y, y ∂(ν : Measure (EuclidVec n))) :
    fourierSqEDist ((n : ℝ) + α) μ ν = ⊤ := by
  have hid (ρ : ProbMeasure n) (hρ : HasRealMoment 1 ρ) :
      Integrable (fun x : EuclidVec n ↦ x) (ρ : Measure (EuclidVec n)) :=
    (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa using hasRealMoment_iff.mp hρ)
  have hinner_int (ρ : ProbMeasure n) (hρ : HasRealMoment 1 ρ) (ξ : EuclidVec n) :
      Integrable (fun x : EuclidVec n ↦ ⟪x, ξ⟫) (ρ : Measure (EuclidVec n)) :=
    ((hid ρ hρ).norm.const_mul ‖ξ‖).mono' (by fun_prop) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm x ξ)
  have hinner_val (ρ : ProbMeasure n) (hρ : HasRealMoment 1 ρ) (ξ : EuclidVec n) :
      ∫ x : EuclidVec n, ⟪x, ξ⟫ ∂(ρ : Measure (EuclidVec n)) =
        ⟪∫ x, x ∂(ρ : Measure (EuclidVec n)), ξ⟫ := by
    have h := (innerSL ℝ ξ).integral_comp_comm (hid ρ hρ)
    simp only [innerSL_apply_apply] at h
    calc ∫ x : EuclidVec n, ⟪x, ξ⟫ ∂(ρ : Measure (EuclidVec n))
        = ∫ x : EuclidVec n, ⟪ξ, x⟫ ∂(ρ : Measure (EuclidVec n)) :=
          integral_congr_ae (.of_forall fun x ↦ real_inner_comm ξ x)
      _ = ⟪ξ, ∫ x : EuclidVec n, x ∂(ρ : Measure (EuclidVec n))⟫ := h
      _ = ⟪∫ x : EuclidVec n, x ∂(ρ : Measure (EuclidVec n)), ξ⟫ := real_inner_comm _ _
  let rem (ρ : ProbMeasure n) (ξ : EuclidVec n) : ℂ :=
    ∫ x : EuclidVec n, (Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1 +
      ((⟪x, ξ⟫ : ℂ) * Complex.I)) ∂(ρ : Measure (EuclidVec n))
  have hrem_eq (ρ : ProbMeasure n) (hρ : HasRealMoment 1 ρ) (ξ : EuclidVec n) :
      charFunNeg ρ ξ = 1 - ((⟪∫ x, x ∂(ρ : Measure (EuclidVec n)), ξ⟫ : ℂ) * Complex.I) +
        rem ρ ξ := by
    have hexp_int : Integrable (fun x : EuclidVec n ↦ Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)))
        (ρ : Measure (EuclidVec n)) :=
      .of_bound (by fun_prop) 1 (.of_forall fun x ↦ by
        rw [show -((⟪x, ξ⟫ : ℂ) * Complex.I) = ((-⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    have hlin_int : Integrable (fun x : EuclidVec n ↦ (⟪x, ξ⟫ : ℂ) * Complex.I)
        (ρ : Measure (EuclidVec n)) :=
      ((hinner_int ρ hρ ξ).ofReal (𝕜 := ℂ)).mul_const Complex.I
    have hofReal : ∫ x : EuclidVec n, (⟪x, ξ⟫ : ℂ) ∂(ρ : Measure (EuclidVec n)) =
        ((∫ x, ⟪x, ξ⟫ ∂(ρ : Measure (EuclidVec n)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hinner_int ρ hρ ξ)
    have hint_sub : Integrable (fun x : EuclidVec n ↦
        Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1) (ρ : Measure (EuclidVec n)) :=
      hexp_int.sub (integrable_const 1)
    have hsub_eq : ∫ x : EuclidVec n, (Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1)
        ∂(ρ : Measure (EuclidVec n)) =
        (∫ x : EuclidVec n, Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I))
          ∂(ρ : Measure (EuclidVec n))) - 1 :=
      (integral_sub hexp_int (integrable_const (1 : ℂ))).trans (by
        rw [integral_const, probReal_univ, one_smul])
    have hrem_val : rem ρ ξ = charFunNeg ρ ξ - 1 +
        ((⟪∫ x, x ∂(ρ : Measure (EuclidVec n)), ξ⟫ : ℂ) * Complex.I) := by
      dsimp only [rem]
      rw [integral_add hint_sub hlin_int, hsub_eq, ← charFunNeg_apply, integral_mul_const,
        hofReal, hinner_val ρ hρ ξ]
    rw [hrem_val]; ring
  have hrem_tendsto (ρ : ProbMeasure n) (hρ : HasRealMoment 1 ρ) :
      Tendsto (fun ξ : EuclidVec n ↦ ‖ξ‖⁻¹ * ‖rem ρ ξ‖) (𝓝 0) (𝓝 0) := by
    let F : EuclidVec n → EuclidVec n → ℂ := fun ξ x ↦
      ((‖ξ‖⁻¹ : ℝ) : ℂ) * (Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1 +
        ((⟪x, ξ⟫ : ℂ) * Complex.I))
    have hF_bd (ξ x : EuclidVec n) : ‖F ξ x‖ ≤ 2 * ‖x‖ := by
      dsimp only [F]
      rcases eq_or_ne ξ 0 with rfl | hξ
      · rw [norm_zero, inv_zero, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
      · have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have h1 : ‖Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1‖ ≤ |⟪x, ξ⟫| := by
          rw [show -((⟪x, ξ⟫ : ℂ) * Complex.I) = Complex.I * ((-⟪x, ξ⟫ : ℝ) : ℂ) by
            push_cast; ring]
          exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -⟪x, ξ⟫)).trans_eq
            (by rw [Real.norm_eq_abs, abs_neg])
        have h2 : ‖Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1 +
            ((⟪x, ξ⟫ : ℂ) * Complex.I)‖ ≤ 2 * (‖x‖ * ‖ξ‖) := by
          calc ‖Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1 + ((⟪x, ξ⟫ : ℂ) * Complex.I)‖
              ≤ ‖Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1‖ +
                  ‖((⟪x, ξ⟫ : ℂ) * Complex.I)‖ := norm_add_le _ _
            _ ≤ |⟪x, ξ⟫| + |⟪x, ξ⟫| := add_le_add h1 (by
                rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs])
            _ = 2 * |⟪x, ξ⟫| := by ring
            _ ≤ 2 * (‖x‖ * ‖ξ‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x ξ) zero_le_two
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hξ0.le)]
        calc ‖ξ‖⁻¹ * ‖Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1 +
              ((⟪x, ξ⟫ : ℂ) * Complex.I)‖
            ≤ ‖ξ‖⁻¹ * (2 * (‖x‖ * ‖ξ‖)) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hξ0.le)
          _ = (2 * ‖x‖) * (‖ξ‖⁻¹ * ‖ξ‖) := by ring
          _ = 2 * ‖x‖ := by rw [inv_mul_cancel₀ hξ0.ne', mul_one]
    have hF_lim (x : EuclidVec n) : Tendsto (fun ξ : EuclidVec n ↦ F ξ x) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ξ ↦ ‖x‖ ^ 2 * ‖ξ‖) ?_ ?_
      · refine eventually_of_mem (Metric.ball_mem_nhds (0 : EuclidVec n)
            (by positivity : (0 : ℝ) < 1 / (‖x‖ + 1))) fun ξ hξ ↦ ?_
        have hξ_lt : ‖ξ‖ < 1 / (‖x‖ + 1) := by
          rw [Metric.mem_ball, dist_zero_right] at hξ; exact hξ
        have hinner_le : |⟪x, ξ⟫| ≤ 1 := by
          calc |⟪x, ξ⟫| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
            _ ≤ ‖x‖ * (1 / (‖x‖ + 1)) := mul_le_mul_of_nonneg_left hξ_lt.le (norm_nonneg x)
            _ ≤ 1 := by
                rw [mul_one_div, div_le_one (by positivity)]
                linarith [norm_nonneg x]
        have hx_le : ‖-((⟪x, ξ⟫ : ℂ) * Complex.I)‖ ≤ 1 := by
          rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          exact hinner_le
        have hrem_sq := Complex.norm_exp_sub_one_sub_id_le hx_le
        rw [sub_neg_eq_add] at hrem_sq
        dsimp only [F]
        rcases eq_or_ne ξ 0 with rfl | hξ0
        · rw [norm_zero, inv_zero, Complex.ofReal_zero, zero_mul, norm_zero, mul_zero]
        · have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hξp.le)]
          have hnorm_sq : ‖-((⟪x, ξ⟫ : ℂ) * Complex.I)‖ ^ 2 ≤ (‖x‖ * ‖ξ‖) ^ 2 := by
            rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2
          calc ‖ξ‖⁻¹ * ‖Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I)) - 1 +
                ((⟪x, ξ⟫ : ℂ) * Complex.I)‖
              ≤ ‖ξ‖⁻¹ * (‖x‖ * ‖ξ‖) ^ 2 :=
                mul_le_mul_of_nonneg_left (hrem_sq.trans hnorm_sq) (inv_nonneg.mpr hξp.le)
            _ = ‖x‖ ^ 2 * ‖ξ‖ * (‖ξ‖⁻¹ * ‖ξ‖) := by ring
            _ = ‖x‖ ^ 2 * ‖ξ‖ := by rw [inv_mul_cancel₀ hξp.ne', mul_one]
      · have hcont_rhs : Continuous (fun ξ : EuclidVec n ↦ ‖x‖ ^ 2 * ‖ξ‖) := by fun_prop
        simpa only [norm_zero, mul_zero] using hcont_rhs.tendsto 0
    have h_int_lim :
        Tendsto (fun ξ : EuclidVec n ↦ ∫ x, F ξ x ∂(ρ : Measure (EuclidVec n))) (𝓝 0)
          (𝓝 (∫ _, (0 : ℂ) ∂(ρ : Measure (EuclidVec n)))) :=
      tendsto_integral_filter_of_dominated_convergence (fun x : EuclidVec n ↦ 2 * ‖x‖)
        (.of_forall fun ξ ↦
          (by dsimp only [F]; fun_prop : Continuous fun x ↦ F ξ x).aestronglyMeasurable)
        (.of_forall fun ξ ↦ .of_forall fun x ↦ hF_bd ξ x)
        ((hid ρ hρ).norm.const_mul 2)
        (.of_forall hF_lim)
    rw [integral_zero] at h_int_lim
    have h_eq (ξ : EuclidVec n) :
        ∫ x, F ξ x ∂(ρ : Measure (EuclidVec n)) = ((‖ξ‖⁻¹ : ℝ) : ℂ) * rem ρ ξ := by
      dsimp only [F, rem]; rw [integral_const_mul]
    have h_norm := (h_int_lim.congr h_eq).norm.congr fun ξ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ))]
    simpa only [norm_zero] using h_norm
  let w : EuclidVec n :=
    (∫ x, x ∂(μ : Measure (EuclidVec n))) - ∫ y, y ∂(ν : Measure (EuclidVec n))
  have hcf_sub (ξ : EuclidVec n) :
      charFunNeg μ ξ - charFunNeg ν ξ =
        rem μ ξ - rem ν ξ - ((⟪w, ξ⟫ : ℂ) * Complex.I) := by
    rw [hrem_eq μ hμ ξ, hrem_eq ν hν ξ]
    dsimp only [w]
    rw [inner_sub_left]
    push_cast; ring
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hmean
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, w i₀ ≠ 0 := by
    by_contra! h; exact hw_ne (PiLp.ext h)
  let c : ℝ := |w i₀|
  have hc : 0 < c := abs_pos.mpr hi₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let ε : ℝ := c / (8 * √(n : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hrem_tendsto μ hμ (Iio_mem_nhds hε))
  obtain ⟨η₂, hη₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hrem_tendsto ν hν (Iio_mem_nhds hε))
  let η : ℝ := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one
    (div_pos hη (by positivity : (0 : ℝ) < √(n : ℝ) + 1)) (by norm_num : (1 / 2 : ℝ) < 1)
  let S : ℝ := ∑ i : Fin n, |w i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ : ℝ := min 1 (c / (4 * (S + 1)))
  refine fourierSqEDist_top_of_dyadic_box_lower i₀ (e := 2) (c := (c / 4) ^ 2) (δ := δ)
    (by positivity) (lt_min zero_lt_one (by positivity)) (min_le_left _ _)
    (by positivity) (by linarith) k₀ fun k ξ h0lo h0hi hξi ↦ ?_
  let r : ℝ := (2 : ℝ) ^ (-((k + k₀ : ℕ) : ℤ))
  have hr : 0 < r := by positivity
  have hnorm_le : ‖ξ‖ ≤ √(n : ℝ) * r := le_of_sq_le_sq (by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine (Finset.sum_le_sum (g := fun _ ↦ r ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
    obtain ⟨h0, h1⟩ : 0 ≤ ξ i ∧ ξ i ≤ r := by
      by_cases he : i = i₀
      · exact ⟨by rw [he]; linarith, by rw [he]; exact h0hi⟩
      · exact ⟨(hξi i he).1, (hξi i he).2.trans (mul_le_of_le_one_left hr.le (min_le_left _ _))⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact pow_le_pow_left₀ h0 h1 2) (by positivity)
  have hξ_pos : 0 < ‖ξ‖ := ((mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hr).trans_le h0lo).trans_le
    ((le_abs_self _).trans (PiLp.norm_apply_le ξ i₀))
  have hr_lt : r ≤ (1 / 2 : ℝ) ^ k₀ := (zpow_le_zpow_right₀ one_le_two
    (by omega : -((k + k₀ : ℕ) : ℤ) ≤ -(k₀ : ℤ))).trans_eq
    (by rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div])
  have hξ_lt_η : ‖ξ‖ < η := by
    calc ‖ξ‖ ≤ √(n : ℝ) * r := hnorm_le
      _ ≤ (√(n : ℝ) + 1) * (1 / 2 : ℝ) ^ k₀ :=
          mul_le_mul (by linarith) hr_lt hr.le (by positivity)
      _ < (√(n : ℝ) + 1) * (η / (√(n : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hk₀ (by positivity)
      _ = η := mul_div_cancel₀ _ (by positivity)
  have hrem_μ : ‖rem μ ξ‖ ≤ (c / 8) * r := by
    have h1 : ‖ξ‖⁻¹ * ‖rem μ ξ‖ < ε := hball₁ (Metric.mem_ball.mpr
      (by rw [dist_zero_right]; exact hξ_lt_η.trans_le (min_le_left _ _)))
    calc ‖rem μ ξ‖ = ‖ξ‖ * (‖ξ‖⁻¹ * ‖rem μ ξ‖) := (mul_inv_cancel_left₀ hξ_pos.ne' _).symm
      _ ≤ (√(n : ℝ) * r) * ε := mul_le_mul hnorm_le h1.le (by positivity) (by positivity)
      _ = r * (c * √(n : ℝ) / (8 * √(n : ℝ))) := by dsimp only [ε]; ring
      _ = (c / 8) * r := by
          rw [mul_div_mul_right c 8 (Real.sqrt_pos.mpr hn_pos).ne', mul_comm]
  have hrem_ν : ‖rem ν ξ‖ ≤ (c / 8) * r := by
    have h1 : ‖ξ‖⁻¹ * ‖rem ν ξ‖ < ε := hball₂ (Metric.mem_ball.mpr
      (by rw [dist_zero_right]; exact hξ_lt_η.trans_le (min_le_right _ _)))
    calc ‖rem ν ξ‖ = ‖ξ‖ * (‖ξ‖⁻¹ * ‖rem ν ξ‖) := (mul_inv_cancel_left₀ hξ_pos.ne' _).symm
      _ ≤ (√(n : ℝ) * r) * ε := mul_le_mul hnorm_le h1.le (by positivity) (by positivity)
      _ = r * (c * √(n : ℝ) / (8 * √(n : ℝ))) := by dsimp only [ε]; ring
      _ = (c / 8) * r := by
          rw [mul_div_mul_right c 8 (Real.sqrt_pos.mpr hn_pos).ne', mul_comm]
  have hab : |∑ i ∈ Finset.univ.erase i₀, w i * ξ i| ≤ (c / 4) * r := by
    calc |∑ i ∈ Finset.univ.erase i₀, w i * ξ i|
        ≤ ∑ i ∈ Finset.univ.erase i₀, |w i| * (δ * r) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ by
            have h := hξi i (Finset.mem_erase.mp hi).1; rw [abs_mul, abs_of_nonneg h.1]
            exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
      _ ≤ (S + 1) * (c / (4 * (S + 1)) * r) := by
          rw [← Finset.sum_mul]
          have hle : ∑ i ∈ Finset.univ.erase i₀, |w i| ≤ S :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = (c * (S + 1) / (4 * (S + 1))) * r := by ring
      _ = (c / 4) * r := by rw [mul_div_mul_right c 4 (by linarith)]
  have hinner_eq : ⟪w, ξ⟫ = w i₀ * ξ i₀ + ∑ i ∈ Finset.univ.erase i₀, w i * ξ i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, mul_comm (ξ _)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hlo : c * ξ i₀ ≤ |⟪w, ξ⟫| + |∑ i ∈ Finset.univ.erase i₀, w i * ξ i| := by
    have h1 : |w i₀ * ξ i₀| = c * ξ i₀ := by
      rw [abs_mul, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ 3 / 4 * r).trans h0lo)]
    calc c * ξ i₀ = |⟪w, ξ⟫ - ∑ i ∈ Finset.univ.erase i₀, w i * ξ i| := by
          rw [hinner_eq, add_sub_cancel_right, h1]
      _ ≤ |⟪w, ξ⟫| + |∑ i ∈ Finset.univ.erase i₀, w i * ξ i| := abs_sub _ _
  have hinner_lb : (c / 2) * r ≤ |⟪w, ξ⟫| := by
    have hcx : (3 / 4 : ℝ) * c * r ≤ c * ξ i₀ := by nlinarith
    linarith
  have hdiff_lb : (c / 4) * r ≤ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ := by
    have hrev := norm_sub_norm_le (((⟪w, ξ⟫ : ℂ) * Complex.I)) (rem μ ξ - rem ν ξ)
    rw [norm_sub_rev (((⟪w, ξ⟫ : ℂ) * Complex.I)), ← hcf_sub ξ,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hrev
    have hrem_bd : ‖rem μ ξ - rem ν ξ‖ ≤ (c / 4) * r :=
      (norm_sub_le _ _).trans (by linarith)
    linarith
  calc (c / 4) ^ 2 * r ^ (2 : ℝ) = ((c / 4) * r) ^ 2 := by rw [Real.rpow_two]; ring
    _ ≤ ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdiff_lb 2

/-- For `n ≥ 1`, `α ≥ 2`, `N ≥ 1`, and any sample tuple `x : Fin N → EuclidVec n` with nonzero
sample mean, `fourierSqEDist (n + α) (empiricalMeasureN x) (stdGaussianProb n) = ⊤`. -/
theorem fourierSqEDist_ge_two_empirical_stdGaussian_top {N n : ℕ} [NeZero N] [NeZero n]
    {α : ℝ} (hα : 2 ≤ α) (x : Fin N → EuclidVec n)
    (hx : (N : ℝ)⁻¹ • ∑ i : Fin N, x i ≠ 0) :
    fourierSqEDist ((n : ℝ) + α) (empiricalMeasureN x) (stdGaussianProb n) = ⊤ := by
  have hmean_emp : ∫ y, y ∂(empiricalMeasureN x : Measure (EuclidVec n)) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, x i :=
    integral_empiricalMeasureN x
      (stronglyMeasurable_id : StronglyMeasurable (fun y : EuclidVec n ↦ y))
  have hmean_std : ∫ y, y ∂(stdGaussianProb n : Measure (EuclidVec n)) = 0 := by
    rw [stdGaussianProb_toMeasure, ProbabilityTheory.integral_id_stdGaussian]
  exact fourierSqEDist_ge_two_of_mean_ne_top hα
    (hasRealMoment_empiricalMeasureN 1 zero_le_one x)
    (stdGaussianProb_hasRealMoment n zero_lt_one)
    (by rw [hmean_emp, hmean_std]; exact hx)
end Sec713AlphaGeTwo

end Papers.arxiv_2507_11387
